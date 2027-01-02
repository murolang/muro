// Minimal GPU/WGSL boundary glue for examples/cross_backend_sort.muro.
//
// Tested, not certified at backend crossings (tracked in issue #679 after #673).
// Built inside the wgpu crate emitted by `mix muro.emit --backend wgsl --out DIR`.
// Contains no sorting, comparison, swap, pass-counter, or checksum logic:
// opens a wgpu adapter, decodes the variable-length MCS1 v1 wire state frame,
// invokes Muro-emitted `cross_backend_sort::passVec` once (which dispatches
// `kernels/passVec.wgsl` through the emitted `device` session state machine),
// and encodes the resulting state back to wire bytes.

const HEADER_LEN: usize = 20;
const WIRE_MAGIC: &[u8; 4] = b"MCS1";
const WIRE_VERSION: u32 = 1;
const MAX_ARRAY_LEN: u32 = 1024;
const MAX_PASS: u32 = 1_000_000;
const MAX_WIRE_LEN: usize = HEADER_LEN + 4 * (MAX_ARRAY_LEN as usize);

#[derive(Clone, Debug, PartialEq, Eq)]
struct WireState {
    len: u32,
    pass: u32,
    checksum: u32,
    elems: Vec<u32>,
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn decode_hex(s: &str) -> Result<Vec<u8>, String> {
    let bytes = s.as_bytes();
    if !bytes.len().is_multiple_of(2)
        || bytes.len() < 2 * HEADER_LEN
        || bytes.len() > 2 * MAX_WIRE_LEN
    {
        return Err(format!("invalid hex wire length {}", bytes.len()));
    }
    let blen = bytes.len() / 2;
    let mut out = Vec::with_capacity(blen);
    for i in 0..blen {
        let hi = hex_nibble(bytes[2 * i]).ok_or_else(|| "invalid hex digit".to_string())?;
        let lo = hex_nibble(bytes[2 * i + 1]).ok_or_else(|| "invalid hex digit".to_string())?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn encode_hex(raw: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(2 * raw.len());
    for &b in raw {
        s.push(DIGITS[(b >> 4) as usize] as char);
        s.push(DIGITS[(b & 0x0F) as usize] as char);
    }
    s
}

fn read_u32_le(raw: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([raw[off], raw[off + 1], raw[off + 2], raw[off + 3]])
}

fn decode_wire(raw: &[u8]) -> Result<WireState, String> {
    if raw.len() < HEADER_LEN {
        return Err("truncated wire header".to_string());
    }
    if &raw[0..4] != WIRE_MAGIC {
        return Err("bad wire magic".to_string());
    }
    let version = read_u32_le(raw, 4);
    if version != WIRE_VERSION {
        return Err(format!("unsupported wire version {version}"));
    }
    let len = read_u32_le(raw, 8);
    let pass = read_u32_le(raw, 12);
    let checksum = read_u32_le(raw, 16);
    if len > MAX_ARRAY_LEN {
        return Err(format!("array length out of range {len}"));
    }
    if pass > MAX_PASS {
        return Err(format!("pass counter out of range {pass}"));
    }
    let expected_len = HEADER_LEN + 4 * (len as usize);
    if raw.len() != expected_len {
        return Err(format!(
            "wire byte length {} does not match len={len}",
            raw.len()
        ));
    }
    let mut elems = Vec::with_capacity(len as usize);
    for i in 0..(len as usize) {
        elems.push(read_u32_le(raw, HEADER_LEN + 4 * i));
    }
    Ok(WireState {
        len,
        pass,
        checksum,
        elems,
    })
}

fn encode_wire(st: &WireState) -> Result<Vec<u8>, String> {
    if st.len > MAX_ARRAY_LEN || st.pass > MAX_PASS || st.elems.len() != st.len as usize {
        return Err("state field out of range".to_string());
    }
    let mut raw = Vec::with_capacity(HEADER_LEN + 4 * st.elems.len());
    raw.extend_from_slice(WIRE_MAGIC);
    raw.extend_from_slice(&WIRE_VERSION.to_le_bytes());
    raw.extend_from_slice(&st.len.to_le_bytes());
    raw.extend_from_slice(&st.pass.to_le_bytes());
    raw.extend_from_slice(&st.checksum.to_le_bytes());
    for &v in &st.elems {
        raw.extend_from_slice(&v.to_le_bytes());
    }
    Ok(raw)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("gpu_hop: usage: gpu_hop <wire_hex>");
        std::process::exit(1);
    }

    let raw_in = match decode_hex(&args[1]) {
        Ok(r) => r,
        Err(msg) => {
            eprintln!("gpu_hop: {msg}");
            std::process::exit(1);
        }
    };
    let in_st = match decode_wire(&raw_in) {
        Ok(s) => s,
        Err(msg) => {
            eprintln!("gpu_hop: {msg}");
            std::process::exit(1);
        }
    };

    let echo = match encode_wire(&in_st) {
        Ok(raw) => encode_hex(&raw),
        Err(msg) => {
            eprintln!("gpu_hop: {msg}");
            std::process::exit(1);
        }
    };
    println!("DECODED_IN {echo}");

    let Some(gpu) = cross_backend_sort::Gpu::open() else {
        eprintln!("skipped: no adapter found");
        std::process::exit(2);
    };

    let m = (in_st.len as usize) + 3;
    let mut xs = Vec::with_capacity(m);
    xs.push(in_st.len);
    xs.push(in_st.pass);
    xs.push(in_st.checksum);
    xs.extend_from_slice(&in_st.elems);

    let ys: Vec<u32> = (0..(m as u32)).collect();

    let out = match cross_backend_sort::passVec(&gpu, in_st.len, in_st.pass, &xs, &ys) {
        Ok(v) => v,
        Err(err) => {
            eprintln!("gpu_hop: wgpu error: {err}");
            std::process::exit(1);
        }
    };

    if out.len() != m {
        eprintln!("gpu_hop: expected {m} lanes, got {}", out.len());
        std::process::exit(1);
    }
    if out[0] != in_st.len || out[1] > MAX_PASS {
        eprintln!(
            "gpu_hop: invalid output header len={} pass={}",
            out[0], out[1]
        );
        std::process::exit(1);
    }

    let out_st = WireState {
        len: out[0],
        pass: out[1],
        checksum: out[2],
        elems: out[3..].to_vec(),
    };

    let out_hex = match encode_wire(&out_st) {
        Ok(raw) => encode_hex(&raw),
        Err(msg) => {
            eprintln!("gpu_hop: {msg}");
            std::process::exit(1);
        }
    };
    println!("PASS {out_hex}");
    println!("ENCODED_OUT {out_hex}");
}
