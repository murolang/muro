// Minimal GPU/WGSL boundary glue for examples/cross_backend_hello.muro.
//
// Tested, not certified (tracked in issue #679 after #673).
// Built inside the wgpu crate emitted by `mix muro.emit --backend wgsl --out DIR`.
// Contains no step logic: opens a wgpu adapter, decodes the 20-byte first-order
// wire state, invokes Muro-emitted `cross_backend_hello::stepVec` (which runs
// `kernels/stepVec.wgsl` through the emitted `device` session state machine),
// and encodes the resulting state back to wire bytes.

const WIRE_LEN: usize = 20;
const HEX_LEN: usize = 40;
const WIRE_MAGIC: &[u8; 4] = b"MCH1";
const WIRE_VERSION: u32 = 1;
const MAX_EXACT_F32_INT: u32 = 16_777_215;
const MAX_PHASE: u32 = 3;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct WireState {
    step: u32,
    phase: u32,
    checksum: u32,
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn decode_hex(s: &str) -> Result<[u8; WIRE_LEN], String> {
    let bytes = s.as_bytes();
    if bytes.len() != HEX_LEN {
        return Err(format!("invalid hex wire length {}", bytes.len()));
    }
    let mut out = [0u8; WIRE_LEN];
    for i in 0..WIRE_LEN {
        let hi = hex_nibble(bytes[2 * i]).ok_or_else(|| "invalid hex digit".to_string())?;
        let lo = hex_nibble(bytes[2 * i + 1]).ok_or_else(|| "invalid hex digit".to_string())?;
        out[i] = (hi << 4) | lo;
    }
    Ok(out)
}

fn encode_hex(raw: &[u8; WIRE_LEN]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(HEX_LEN);
    for &b in raw {
        s.push(DIGITS[(b >> 4) as usize] as char);
        s.push(DIGITS[(b & 0x0F) as usize] as char);
    }
    s
}

fn decode_wire(raw: &[u8; WIRE_LEN]) -> Result<WireState, String> {
    if &raw[0..4] != WIRE_MAGIC {
        return Err("bad wire magic".to_string());
    }
    let version = u32::from_le_bytes([raw[4], raw[5], raw[6], raw[7]]);
    if version != WIRE_VERSION {
        return Err(format!("unsupported wire version {version}"));
    }
    let step = u32::from_le_bytes([raw[8], raw[9], raw[10], raw[11]]);
    let phase = u32::from_le_bytes([raw[12], raw[13], raw[14], raw[15]]);
    let checksum = u32::from_le_bytes([raw[16], raw[17], raw[18], raw[19]]);
    if step > MAX_EXACT_F32_INT || phase > MAX_PHASE || checksum > MAX_EXACT_F32_INT {
        return Err("wire field out of range".to_string());
    }
    Ok(WireState {
        step,
        phase,
        checksum,
    })
}

fn encode_wire(st: WireState) -> Result<[u8; WIRE_LEN], String> {
    if st.step > MAX_EXACT_F32_INT || st.phase > MAX_PHASE || st.checksum > MAX_EXACT_F32_INT {
        return Err("state field out of range".to_string());
    }
    let mut raw = [0u8; WIRE_LEN];
    raw[0..4].copy_from_slice(WIRE_MAGIC);
    raw[4..8].copy_from_slice(&WIRE_VERSION.to_le_bytes());
    raw[8..12].copy_from_slice(&st.step.to_le_bytes());
    raw[12..16].copy_from_slice(&st.phase.to_le_bytes());
    raw[16..20].copy_from_slice(&st.checksum.to_le_bytes());
    Ok(raw)
}

fn f32_to_exact_u32(f: f32) -> Result<u32, String> {
    let bits = f.to_bits();
    if bits == 0 {
        return Ok(0);
    }
    if (bits >> 31) != 0 || ((bits >> 23) & 0xFF) == 0xFF {
        return Err(format!("non-finite or negative f32 bits 0x{bits:08x}"));
    }
    if !(0.0..=(MAX_EXACT_F32_INT as f32)).contains(&f) {
        return Err(format!("f32 value out of exact integer range: {f}"));
    }
    let iv = f as u32;
    if (iv as f32).to_bits() != bits {
        return Err(format!("non-integer f32 value: {f}"));
    }
    Ok(iv)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "--probe" {
        if cross_backend_hello::Gpu::open().is_none() {
            eprintln!("skipped: no adapter found");
            std::process::exit(2);
        }
        return;
    }

    if args.len() != 3 {
        eprintln!("gpu_hop: usage: gpu_hop <wire_hex> <steps>");
        std::process::exit(1);
    }

    let raw_in = match decode_hex(&args[1]) {
        Ok(r) => r,
        Err(msg) => {
            eprintln!("gpu_hop: {msg}");
            std::process::exit(1);
        }
    };
    let mut st = match decode_wire(&raw_in) {
        Ok(s) => s,
        Err(msg) => {
            eprintln!("gpu_hop: {msg}");
            std::process::exit(1);
        }
    };
    let steps: u32 = match args[2].parse() {
        Ok(n) if (1..=10_000).contains(&n) => n,
        _ => {
            eprintln!("gpu_hop: invalid step count");
            std::process::exit(1);
        }
    };

    let echo = match encode_wire(st) {
        Ok(raw) => encode_hex(&raw),
        Err(msg) => {
            eprintln!("gpu_hop: {msg}");
            std::process::exit(1);
        }
    };
    println!("DECODED_IN {echo}");

    let Some(gpu) = cross_backend_hello::Gpu::open() else {
        eprintln!("skipped: no adapter found");
        std::process::exit(2);
    };

    let sel = [0.0f32, 1.0f32, 2.0f32];
    for k in 1..=steps {
        let xs = [st.step as f32, st.phase as f32, st.checksum as f32];
        let out = match cross_backend_hello::stepVec(&gpu, &xs, &sel) {
            Ok(v) => v,
            Err(err) => {
                eprintln!("gpu_hop: wgpu error: {err}");
                std::process::exit(1);
            }
        };
        if out.len() != 3 {
            eprintln!("gpu_hop: expected 3 lanes, got {}", out.len());
            std::process::exit(1);
        }
        let next_step = match f32_to_exact_u32(out[0]) {
            Ok(v) => v,
            Err(msg) => {
                eprintln!("gpu_hop: {msg}");
                std::process::exit(1);
            }
        };
        let next_phase = match f32_to_exact_u32(out[1]) {
            Ok(v) if v <= MAX_PHASE => v,
            Ok(v) => {
                eprintln!("gpu_hop: phase out of range: {v}");
                std::process::exit(1);
            }
            Err(msg) => {
                eprintln!("gpu_hop: {msg}");
                std::process::exit(1);
            }
        };
        let next_checksum = match f32_to_exact_u32(out[2]) {
            Ok(v) => v,
            Err(msg) => {
                eprintln!("gpu_hop: {msg}");
                std::process::exit(1);
            }
        };
        st = WireState {
            step: next_step,
            phase: next_phase,
            checksum: next_checksum,
        };
        let step_hex = match encode_wire(st) {
            Ok(raw) => encode_hex(&raw),
            Err(msg) => {
                eprintln!("gpu_hop: {msg}");
                std::process::exit(1);
            }
        };
        println!("STEP {k} {step_hex}");
    }

    let final_hex = match encode_wire(st) {
        Ok(raw) => encode_hex(&raw),
        Err(msg) => {
            eprintln!("gpu_hop: {msg}");
            std::process::exit(1);
        }
    };
    println!("ENCODED_OUT {final_hex}");
}
