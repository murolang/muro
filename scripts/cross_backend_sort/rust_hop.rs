// Minimal Rust boundary glue for examples/cross_backend_sort.muro.
//
// Tested, not certified at backend crossings (tracked in issue #679 after #673).
// Contains no sorting, comparison, swap, pass-counter, or checksum logic:
// decodes the variable-length MCS1 v1 wire state frame, invokes Muro-emitted
// passVec once along with bannerWord, phaseName, and phaseOfPass, prints the
// hop line, and encodes the resulting state back to wire bytes.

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
    elems: ::std::vec::Vec<u32>,
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn decode_hex(s: &str) -> Result<::std::vec::Vec<u8>, String> {
    let bytes = s.as_bytes();
    if bytes.len() % 2 != 0 || bytes.len() < 2 * HEADER_LEN || bytes.len() > 2 * MAX_WIRE_LEN {
        return Err(format!("invalid hex wire length {}", bytes.len()));
    }
    let blen = bytes.len() / 2;
    let mut out = ::std::vec::Vec::with_capacity(blen);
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
    let mut elems = ::std::vec::Vec::with_capacity(len as usize);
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

fn encode_wire(st: &WireState) -> Result<::std::vec::Vec<u8>, String> {
    if st.len > MAX_ARRAY_LEN || st.pass > MAX_PASS || st.elems.len() != st.len as usize {
        return Err("state field out of range".to_string());
    }
    let mut raw = ::std::vec::Vec::with_capacity(HEADER_LEN + 4 * st.elems.len());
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

fn mk_vec(vals: &[u32]) -> Vec {
    let mut res = vnil();
    for (k, &v) in vals.iter().rev().enumerate() {
        res = vcons(k as u64, muro__erase(v), res);
    }
    res
}

fn read_state_vec(v: &Vec, expected_len: u32) -> Result<WireState, String> {
    let expected_lanes = (expected_len as usize) + 3;
    let mut cur = v;
    let mut lanes = ::std::vec::Vec::with_capacity(expected_lanes);
    while let Some(node) = &cur.0 {
        let muro__node_Vec::vcons(_, elem, next) = &**node;
        let word: u32 = muro__try_reveal::<u32>(elem)
            .ok_or_else(|| "Vec element was not u32".to_string())?;
        lanes.push(word);
        cur = next;
    }
    if lanes.len() != expected_lanes || lanes[0] != expected_len || lanes[1] > MAX_PASS {
        return Err("invalid emitted passVec output".to_string());
    }
    Ok(WireState {
        len: lanes[0],
        pass: lanes[1],
        checksum: lanes[2],
        elems: lanes[3..].to_vec(),
    })
}

fn format_elems(elems: &[u32]) -> String {
    let parts: ::std::vec::Vec<String> = elems.iter().map(|v| v.to_string()).collect();
    format!("[{}]", parts.join(", "))
}

fn run() -> Result<(), String> {
    let args: ::std::vec::Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        return Err("usage: rust_hop <wire_hex>".to_string());
    }
    let raw_in = decode_hex(&args[1])?;
    let in_st = decode_wire(&raw_in)?;

    let echo = encode_hex(&encode_wire(&in_st)?);
    println!("DECODED_IN {echo}");

    let m = (in_st.len as usize) + 3;
    let mut xs_words = ::std::vec::Vec::with_capacity(m);
    xs_words.push(in_st.len);
    xs_words.push(in_st.pass);
    xs_words.push(in_st.checksum);
    xs_words.extend_from_slice(&in_st.elems);

    let ys_words: ::std::vec::Vec<u32> = (0..(m as u32)).collect();

    let xs = mk_vec(&xs_words);
    let ys = mk_vec(&ys_words);
    let out = passVec(in_st.len, in_st.pass, xs, ys);
    let out_st = read_state_vec(&out, in_st.len)?;

    let out_hex = encode_hex(&encode_wire(&out_st)?);
    let banner = bannerWord();
    let pname = phaseName(phaseOfPass(in_st.pass));
    println!(
        "PASS {out_hex} {} pass {} on Rust (phase={}, len={}, checksum={}): {}",
        banner.as_str(),
        out_st.pass,
        pname.as_str(),
        out_st.len,
        out_st.checksum,
        format_elems(&out_st.elems)
    );
    println!("ENCODED_OUT {out_hex}");
    Ok(())
}

fn main() {
    if let Err(msg) = run() {
        eprintln!("rust_hop: {msg}");
        std::process::exit(1);
    }
}
