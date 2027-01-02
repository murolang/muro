defmodule Muro.Emit.WgslHost do
  @moduledoc false

  # The wgpu crate for one book. The session types come from
  # `Muro.Emit.Rust.Session` and `Muro.IR.Session.machine`; this module
  # only binds those steps to buffer creation, upload, dispatch, poll,
  # map, and drop. `last_nonzero_for_test` is the argument-order probe.
  # It is not a language monoid and not a kernel of the book.

  alias Muro.Emit.Name
  alias Muro.Emit.Rust.Session
  alias Muro.IR.Session, as: IR

  @expected [
    {"send", "u64"},
    {"send", "u64"},
    {"send", "()"},
    {"recv", "()"},
    {"recv", "u64"},
    {"send", "()"}
  ]

  @rust_kw ~w(
    as async await break const continue crate dyn else enum extern false
    fn for if impl in let loop match mod move mut pub ref return self Self
    static struct super trait true type unsafe use where while abstract
    become box do final macro override priv typeof unsized virtual yield
    try gen union
  )

  # WebGPU `maxComputeWorkgroupsPerDimension`. The shader rebuilds the
  # linear group as `group.y * MAX + group.x` and rejects `muro_g >= groups`
  # before `muro_g * WORKGROUP`, which wraps in u32 at 2^32 groups.
  @wg 64
  @max_groups 65_535

  @doc false
  def workgroup_size, do: @wg

  @doc false
  def max_groups_per_dim, do: @max_groups

  @doc false
  def groups_of(n) when is_integer(n) and n >= 0 do
    q = div(n, @wg)
    if rem(n, @wg) == 0, do: q, else: q + 1
  end

  @doc false
  def dispatch_shape(groups) when is_integer(groups) and groups >= 0 do
    cond do
      groups == 0 ->
        {:ok, 0, 1}

      groups <= @max_groups ->
        {:ok, groups, 1}

      true ->
        y = div(groups, @max_groups) + if rem(groups, @max_groups) == 0, do: 0, else: 1
        if y > @max_groups, do: :error, else: {:ok, @max_groups, y}
    end
  end

  @doc false
  def linear_group(gy, gx) when is_integer(gy) and gy >= 0 and is_integer(gx) and gx >= 0 do
    gy * @max_groups + gx
  end

  @doc false
  def linear_index(gy, gx, lid)
      when is_integer(gy) and gy >= 0 and is_integer(gx) and gx >= 0 and is_integer(lid) and
             lid >= 0 do
    linear_group(gy, gx) * @wg + lid
  end

  @doc false
  def checked_arena_words(n, arena_words)
      when is_integer(n) and n >= 0 and is_integer(arena_words) and arena_words >= 0 do
    cond do
      arena_words == 0 -> {:ok, 0}
      n * arena_words > 4_294_967_295 -> :error
      true -> {:ok, n * arena_words}
    end
  end

  def cargo(stem) when is_binary(stem) do
    """
    [package]
    name = "#{package(stem)}"
    version = "0.0.0"
    edition = "2021"
    rust-version = "1.87"
    publish = false

    [dependencies]
    pollster = "=0.4.0"
    wgpu = "=31.0.1"
    """
  end

  def lib(book, stem, ks) when is_list(book) and is_binary(stem) and is_list(ks) do
    case layout(book, stem) do
      {:ok, lay} ->
        session = Session.render(book, stem)

        if session == "" do
          "compile_error!(\"session device was not emitted\");\n"
        else
          body(stem, lay, ks, session)
        end

      {:error, msg} ->
        "compile_error!(#{inspect(to_string(msg))});\n"
    end
  end

  defp body(stem, lay, ks, session) do
    pkg = package(stem)
    refused = Enum.filter(ks, &(&1.status == :refused))
    accepted = Enum.filter(ks, &(&1.status == :ok))
    {structs, struct_names} = assign_host_structs(accepted)
    op = "fn op(a: u32, b: u32) -> u32 {\n    if (b == 0u) { return a; }\n    return b;\n}\n"
    last = Muro.Emit.Wgsl.emit_schedule_for_test(op, "0u")

    [
      Muro.Emit.Wgsl.trust_line(),
      docs(pkg),
      allows(),
      refused_comments(refused),
      "#[allow(clippy::all, unused, non_snake_case)]\n" <> session,
      runtime(lay),
      f32_helpers(accepted),
      wide_helpers(accepted),
      host_struct_defs(structs, struct_names),
      vm_bc_lookup(accepted),
      kernels(accepted, struct_names),
      last_nonzero(last),
      ""
    ]
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n\n")
  end

  defp docs(pkg) do
    """
    //! WGSL compute kernels and the `device` session, bound to wgpu.
    //!
    //! ```compile_fail
    //! fn read_before_wait(s: #{pkg}::AfterLaunch<'_>) {
    //!     let _ = s.read();
    //! }
    //! ```
    //!
    //! ```compile_fail
    //! fn double_free(s: #{pkg}::AfterRead<'_>) {
    //!     let done = s.free();
    //!     let _ = done.free();
    //! }
    //! ```
    //!
    //! ```compile_fail
    //! fn use_after_free(s: #{pkg}::AfterRead<'_>) {
    //!     let done = s.free();
    //!     let _ = done.read();
    //! }
    //! ```
    """
  end

  defp allows do
    "#![allow(non_snake_case, non_camel_case_types, clippy::type_complexity)]\n"
  end

  defp refused_comments(ks) do
    Enum.map_join(ks, "\n", fn %{name: name, reason: reason} ->
      "// refused #{one(name)}: #{one(reason)}"
    end)
  end

  defp one(s), do: s |> to_string() |> String.replace(~r/\s+/, " ") |> String.trim()

  defp runtime(lay) do
    [s0, s1, s2, s3, s4, s5] = Enum.map(lay.states, & &1.rust)
    m = lay.mod
    done = lay.done
    start = lay.type

    """
    /// The open device. `open` prints the adapter it bound.
    #[derive(Debug)]
    pub struct Gpu {
        device: wgpu::Device,
        queue: wgpu::Queue,
        name: String,
        device_type: String,
        backend: String,
    }

    impl Gpu {
        /// Open one adapter. `None` means the platform offered none.
        pub fn open() -> Option<Self> {
            pollster::block_on(Self::open_async())
        }

        async fn open_async() -> Option<Self> {
            let instance = wgpu::Instance::default();
            let adapter = instance
                .request_adapter(&wgpu::RequestAdapterOptions {
                    power_preference: wgpu::PowerPreference::HighPerformance,
                    ..wgpu::RequestAdapterOptions::default()
                })
                .await
                .ok()?;
            let (device, queue) = adapter
                .request_device(&wgpu::DeviceDescriptor::default())
                .await
                .ok()?;
            let info = adapter.get_info();
            let gpu = Self {
                device,
                queue,
                name: info.name,
                device_type: device_type_name(info.device_type).to_string(),
                backend: backend_name(info.backend).to_string(),
            };
            println!("{}", gpu.report());
            Some(gpu)
        }

        /// `adapter`, `device_type`, and `backend`, one per line.
        pub fn report(&self) -> String {
            let mut out = String::new();
            out.push_str("adapter: ");
            out.push_str(&self.name);
            out.push('\\n');
            out.push_str("device_type: ");
            out.push_str(&self.device_type);
            out.push('\\n');
            out.push_str("backend: ");
            out.push_str(&self.backend);
            out
        }

        /// Borrow the underlying wgpu device for persistent batched dispatches.
        pub fn wgpu_device(&self) -> &wgpu::Device {
            &self.device
        }

        /// Borrow the underlying wgpu queue for persistent batched dispatches.
        pub fn wgpu_queue(&self) -> &wgpu::Queue {
            &self.queue
        }

        /// Adapter device type name (`Cpu`, `IntegratedGpu`, `DiscreteGpu`, ...).
        pub fn device_type(&self) -> &str {
            &self.device_type
        }

        /// Active graphics/compute backend name (`Vulkan`, `Metal`, `Dx12`, `Gl`, ...).
        pub fn backend(&self) -> &str {
            &self.backend
        }
    }

    fn device_type_name(kind: wgpu::DeviceType) -> &'static str {
        match kind {
            wgpu::DeviceType::Other => "Other",
            wgpu::DeviceType::IntegratedGpu => "IntegratedGpu",
            wgpu::DeviceType::DiscreteGpu => "DiscreteGpu",
            wgpu::DeviceType::VirtualGpu => "VirtualGpu",
            wgpu::DeviceType::Cpu => "Cpu",
        }
    }

    fn backend_name(kind: wgpu::Backend) -> &'static str {
        match kind {
            wgpu::Backend::Noop => "Noop",
            wgpu::Backend::Vulkan => "Vulkan",
            wgpu::Backend::Metal => "Metal",
            wgpu::Backend::Dx12 => "Dx12",
            wgpu::Backend::Gl => "Gl",
            wgpu::Backend::BrowserWebGpu => "BrowserWebGpu",
        }
    }

    #[derive(Clone, Copy)]
    enum Kind {
        Element,
        Reduce,
        Scan,
    }

    struct Job {
        kind: Kind,
        shader: &'static str,
        shader_add: Option<&'static str>,
        n: u32,
        out_len: u32,
        arena_words: u32,
        identity: u32,
        scalars: Vec<u32>,
        inputs: Vec<Vec<u32>>,
    }

    #[derive(Clone, Copy)]
    enum Slot {
        Uniform(usize),
        Input(usize),
        Output,
        Scratch(usize),
        VmBc,
        VmStatus,
    }

    struct Pass {
        add: bool,
        n: u32,
        groups: u32,
        slots: Vec<Slot>,
    }

    struct Resources {
        uniforms: Vec<wgpu::Buffer>,
        inputs: Vec<wgpu::Buffer>,
        output: wgpu::Buffer,
        staging: wgpu::Buffer,
        scratch: Vec<wgpu::Buffer>,
        vm_bc: Option<wgpu::Buffer>,
        vm_status: Option<wgpu::Buffer>,
        vm_status_staging: Option<wgpu::Buffer>,
        pipeline: wgpu::ComputePipeline,
        pipeline_add: Option<wgpu::ComputePipeline>,
        passes: Vec<Pass>,
    }

    #[derive(Debug)]
    pub enum GpuError {
        Submit,
        Poll,
        Map,
        Dispatch,
    }

    impl std::fmt::Display for GpuError {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str(match self {
                GpuError::Submit => "submit failed",
                GpuError::Poll => "poll failed",
                GpuError::Map => "map failed",
                GpuError::Dispatch => "dispatch exceeds the workgroup limit",
            })
        }
    }

    impl std::error::Error for GpuError {}

    const WORKGROUP: u32 = #{@wg};
    const MAX_GROUPS: u32 = #{@max_groups};
    const POLL_STEP_MS: u64 = 200;
    const POLL_BUDGET_MS: u64 = 30_000;
    const VM_STEP_BUDGET_CPU: u32 = 2_000_000;
    const VM_STEP_BUDGET_GPU: u32 = 131_072;

    fn vm_step_budget(device_type: &str) -> u32 {
        if let Ok(s) = std::env::var("MURO_VM_STEP_BUDGET") {
            if let Ok(v) = s.parse::<u32>() {
                if v > 0 {
                    return v;
                }
            }
        }
        if device_type == "Cpu" {
            VM_STEP_BUDGET_CPU
        } else {
            VM_STEP_BUDGET_GPU
        }
    }

    fn job_vm_spec(job: &Job, device_type: &str, backend: &str) -> Option<VmSpec> {
        if !matches!(job.kind, Kind::Element) {
            return None;
        }
        let spec = vm_spec_for_shader(job.shader)?;
        if spec.vm_bc.is_empty() {
            return None;
        }
        if spec.shader_vm.is_none() {
            return Some(spec);
        }
        if let Ok(s) = std::env::var("MURO_WGSL_USE_VM") {
            if s == "1" {
                return Some(spec);
            }
            if s == "0" {
                return None;
            }
        }
        if device_type == "Cpu" || backend == "Gl" {
            Some(spec)
        } else {
            None
        }
    }

    fn job_use_vm(job: &Job, device_type: &str, backend: &str) -> bool {
        job_vm_spec(job, device_type, backend).is_some()
    }

    fn job_arena_words(job: &Job, device_type: &str, backend: &str) -> u32 {
        job_vm_spec(job, device_type, backend).map_or(job.arena_words, |s| s.vm_arena_words)
    }

    fn job_shader(job: &Job, device_type: &str, backend: &str) -> &'static str {
        job_vm_spec(job, device_type, backend)
            .and_then(|s| s.shader_vm)
            .unwrap_or(job.shader)
    }

    fn div_ceil(n: u32) -> u32 {
        let q = n / WORKGROUP;
        let r = n % WORKGROUP;
        if r == 0 { q } else { q + 1 }
    }

    fn dispatch_shape(groups: u32) -> Result<(u32, u32), GpuError> {
        if groups == 0 {
            return Ok((0, 1));
        }
        if groups <= MAX_GROUPS {
            return Ok((groups, 1));
        }
        let y = groups.div_ceil(MAX_GROUPS);
        if y > MAX_GROUPS {
            Err(GpuError::Dispatch)
        } else {
            Ok((MAX_GROUPS, y))
        }
    }

    fn poll_step() -> std::time::Duration {
        std::time::Duration::from_millis(POLL_STEP_MS)
    }

    fn poll_wait(
        device: &wgpu::Device,
        submission: Option<wgpu::SubmissionIndex>,
    ) -> Result<(), GpuError> {
        let step = poll_step();
        let mut waited = 0u64;
        loop {
            let index = submission.clone();
            match device.poll(wgpu::PollType::Wait {
                submission_index: index,
                timeout: Some(step),
            }) {
                Ok(status) if status.wait_finished() => return Ok(()),
                Ok(_) => {
                    std::thread::sleep(step);
                    waited += POLL_STEP_MS;
                    if waited >= POLL_BUDGET_MS {
                        return Err(GpuError::Poll);
                    }
                }
                Err(wgpu::PollError::Timeout) => {
                    waited += POLL_STEP_MS;
                    if waited >= POLL_BUDGET_MS {
                        return Err(GpuError::Poll);
                    }
                }
                Err(wgpu::PollError::WrongSubmissionIndex(_, _)) | Err(wgpu::PollError::CantWait) => {
                    return Err(GpuError::Poll);
                }
            }
        }
    }

    fn checked_arena_words(n: u32, arena_words: u32) -> Result<u64, GpuError> {
        if arena_words == 0 {
            return Ok(0);
        }
        let total_words = n.checked_mul(arena_words).ok_or(GpuError::Dispatch)?;
        let total_u64 = u64::from(total_words);
        total_u64.checked_mul(4).ok_or(GpuError::Dispatch)?;
        Ok(total_u64)
    }

    fn plan(job: &Job, device_type: &str, backend: &str) -> (Vec<Pass>, Vec<u64>) {
        match job.kind {
            Kind::Element => {
                let mut slots = vec![Slot::Uniform(0)];
                for i in 0..job.inputs.len() {
                    slots.push(Slot::Input(i));
                }
                slots.push(Slot::Output);
                let mut sizes = Vec::new();
                let active_arena = job_arena_words(job, device_type, backend);
                if active_arena > 0 {
                    let arena_total_words = checked_arena_words(job.n, active_arena)
                        .expect("arena word count fits in u32");
                    slots.push(Slot::Scratch(0));
                    sizes.push(arena_total_words);
                }
                if job_use_vm(job, device_type, backend) {
                    slots.push(Slot::VmBc);
                    slots.push(Slot::VmStatus);
                }
                let pass = Pass {
                    add: false,
                    n: job.n,
                    groups: div_ceil(job.n),
                    slots,
                };
                (vec![pass], sizes)
            }
            Kind::Reduce => plan_reduce(job.n),
            Kind::Scan => plan_scan(job.n),
        }
    }

    fn plan_reduce(n: u32) -> (Vec<Pass>, Vec<u64>) {
        let mut count = n;
        let mut src = Slot::Input(0);
        let mut passes = Vec::new();
        let mut sizes = Vec::new();
        loop {
            let groups = div_ceil(count);
            let dst = if groups == 1 {
                Slot::Output
            } else {
                let i = sizes.len();
                sizes.push(u64::from(groups));
                Slot::Scratch(i)
            };
            let idx = passes.len();
            passes.push(Pass {
                add: false,
                n: count,
                groups,
                slots: vec![Slot::Uniform(idx), src, dst],
            });
            if groups == 1 {
                break;
            }
            src = dst;
            count = groups;
        }
        (passes, sizes)
    }

    fn plan_scan(n: u32) -> (Vec<Pass>, Vec<u64>) {
        let mut passes = Vec::new();
        let mut sizes = Vec::new();
        scan_into(n, Slot::Input(0), Slot::Output, &mut passes, &mut sizes);
        (passes, sizes)
    }

    fn scan_into(
        n: u32,
        src: Slot,
        dst: Slot,
        passes: &mut Vec<Pass>,
        sizes: &mut Vec<u64>,
    ) {
        let groups = div_ceil(n);
        let sums_at = sizes.len();
        sizes.push(u64::from(groups));
        let sums = Slot::Scratch(sums_at);
        let idx = passes.len();
        passes.push(Pass {
            add: false,
            n,
            groups,
            slots: vec![Slot::Uniform(idx), src, dst, sums],
        });
        if groups > 1 {
            let scanned_at = sizes.len();
            sizes.push(u64::from(groups));
            let scanned = Slot::Scratch(scanned_at);
            scan_into(groups, sums, scanned, passes, sizes);
            let idx = passes.len();
            passes.push(Pass {
                add: true,
                n,
                groups,
                slots: vec![Slot::Uniform(idx), scanned, dst],
            });
        }
    }

    fn uniform_bytes(job: &Job, n: u32) -> Vec<u8> {
        let mut words = vec![n];
        match job.kind {
            Kind::Element => words.extend(job.scalars.iter().copied()),
            Kind::Reduce | Kind::Scan => words.push(job.identity),
        }
        while words.len() % 4 != 0 {
            words.push(0);
        }
        le_words(&words)
    }

    fn le_words(words: &[u32]) -> Vec<u8> {
        let mut out = Vec::with_capacity(words.len() * 4);
        for w in words {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out
    }

    fn buffer(device: &wgpu::Device, label: &str, elems: u64, usage: wgpu::BufferUsages) -> wgpu::Buffer {
        let size = elems
            .max(1)
            .checked_mul(4)
            .expect("buffer byte size fits in u64");
        device.create_buffer(&wgpu::BufferDescriptor {
            label: Some(label),
            size,
            usage,
            mapped_at_creation: false,
        })
    }

    // The derived layout keeps only buffers the entry point reads or writes.
    // An inlined map that ignores its vector still declares that binding, and
    // the host still binds it. An explicit layout lists every declared binding,
    // including one the shader does not touch.
    fn pipeline(
        device: &wgpu::Device,
        source: &str,
        entry: &str,
        kind: Kind,
        slots: usize,
        has_arena: bool,
        has_vm: bool,
    ) -> wgpu::ComputePipeline {
        let entries: Vec<wgpu::BindGroupLayoutEntry> = (0..slots)
            .map(|index| wgpu::BindGroupLayoutEntry {
                binding: u32::try_from(index).expect("binding index"),
                visibility: wgpu::ShaderStages::COMPUTE,
                ty: binding_ty(kind, index, slots, has_arena, has_vm),
                count: None,
            })
            .collect();
        let bind_group_layout = device.create_bind_group_layout(&wgpu::BindGroupLayoutDescriptor {
            label: Some(entry),
            entries: &entries,
        });
        let layout = device.create_pipeline_layout(&wgpu::PipelineLayoutDescriptor {
            label: Some(entry),
            bind_group_layouts: &[Some(&bind_group_layout)],
            immediate_size: 0,
        });
        let module = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some(entry),
            source: wgpu::ShaderSource::Wgsl(source.into()),
        });
        device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
            label: Some(entry),
            layout: Some(&layout),
            module: &module,
            entry_point: Some(entry),
            compilation_options: Default::default(),
            cache: None,
        })
    }

    fn binding_ty(
        kind: Kind,
        index: usize,
        slots: usize,
        has_arena: bool,
        has_vm: bool,
    ) -> wgpu::BindingType {
        if index == 0 {
            wgpu::BindingType::Buffer {
                ty: wgpu::BufferBindingType::Uniform,
                has_dynamic_offset: false,
                min_binding_size: None,
            }
        } else {
            // Element kernels: inputs are read-only; output, arena, and vm_status are
            // read_write; vm_bc is read-only.
            // Reduce and both scan shaders: binding 1 is read, and the rest are written.
            let read_only = match kind {
                Kind::Element => {
                    if has_vm {
                        index + 2 == slots || index + 4 < slots
                    } else if has_arena {
                        index + 2 < slots
                    } else {
                        index + 1 != slots
                    }
                }
                Kind::Reduce | Kind::Scan => index == 1,
            };
            wgpu::BindingType::Buffer {
                ty: wgpu::BufferBindingType::Storage { read_only },
                has_dynamic_offset: false,
                min_binding_size: None,
            }
        }
    }

    impl Resources {
        fn build(gpu: &Gpu, job: &Job) -> Self {
            let device = &gpu.device;
            let device_type = &gpu.device_type;
            let backend = &gpu.backend;
            let (passes, sizes) = plan(job, device_type, backend);
            let storage = wgpu::BufferUsages::STORAGE;
            let inputs = job
                .inputs
                .iter()
                .map(|data| {
                    let elems = u64::try_from(data.len()).expect("input length fits in u64");
                    buffer(device, "input", elems, storage | wgpu::BufferUsages::COPY_DST)
                })
                .collect();
            let output = buffer(
                device,
                "output",
                u64::from(job.out_len),
                storage | wgpu::BufferUsages::COPY_SRC,
            );
            let staging = buffer(
                device,
                "staging",
                u64::from(job.out_len),
                wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            );
            let scratch = sizes
                .iter()
                .map(|elems| buffer(device, "scratch", *elems, storage))
                .collect();
            let vm_spec = job_vm_spec(job, device_type, backend);
            let has_vm = vm_spec.is_some();
            let vm_bc = vm_spec.map(|spec| {
                let bc_size = u64::try_from(spec.vm_bc.len().max(4)).expect("vm_bc size");
                device.create_buffer(&wgpu::BufferDescriptor {
                    label: Some("vm_bc"),
                    size: bc_size,
                    usage: storage | wgpu::BufferUsages::COPY_DST,
                    mapped_at_creation: false,
                })
            });
            let vm_status = if has_vm {
                Some(device.create_buffer(&wgpu::BufferDescriptor {
                    label: Some("vm_status"),
                    size: 12,
                    usage: storage | wgpu::BufferUsages::COPY_DST | wgpu::BufferUsages::COPY_SRC,
                    mapped_at_creation: false,
                }))
            } else {
                None
            };
            let vm_status_staging = if has_vm {
                Some(device.create_buffer(&wgpu::BufferDescriptor {
                    label: Some("vm_status_staging"),
                    size: 4,
                    usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
                    mapped_at_creation: false,
                }))
            } else {
                None
            };
            let uniforms = passes
                .iter()
                .map(|pass| {
                    let bytes = uniform_bytes(job, pass.n);
                    device.create_buffer(&wgpu::BufferDescriptor {
                        label: Some("uniform"),
                        size: u64::try_from(bytes.len()).expect("uniform size"),
                        usage: wgpu::BufferUsages::UNIFORM | wgpu::BufferUsages::COPY_DST,
                        mapped_at_creation: false,
                    })
                })
                .collect();
            let active_arena = job_arena_words(job, device_type, backend);
            let has_arena = matches!(job.kind, Kind::Element) && active_arena > 0;
            let (entry, slots) = match job.kind {
                Kind::Element => (
                    "main",
                    2 + job.inputs.len() + usize::from(has_arena) + if has_vm { 2 } else { 0 },
                ),
                Kind::Reduce => ("reduce_tile", 3),
                Kind::Scan => ("scan_tile", 4),
            };
            let active_shader = job_shader(job, device_type, backend);
            let pipe = pipeline(device, active_shader, entry, job.kind, slots, has_arena, has_vm);
            let pipeline_add = job
                .shader_add
                .map(|src| pipeline(device, src, "scan_add", Kind::Scan, 3, false, false));
            Self {
                uniforms,
                inputs,
                output,
                staging,
                scratch,
                vm_bc,
                vm_status,
                vm_status_staging,
                pipeline: pipe,
                pipeline_add,
                passes,
            }
        }
    }

    fn upload(
        queue: &wgpu::Queue,
        res: &Resources,
        job: &Job,
        device_type: &str,
        backend: &str,
    ) {
        for (buf, data) in res.inputs.iter().zip(job.inputs.iter()) {
            queue.write_buffer(buf, 0, &le_words(data));
        }
        for (buf, pass) in res.uniforms.iter().zip(res.passes.iter()) {
            queue.write_buffer(buf, 0, &uniform_bytes(job, pass.n));
        }
        if let (Some(ref bc_buf), Some(spec)) = (&res.vm_bc, job_vm_spec(job, device_type, backend)) {
            queue.write_buffer(bc_buf, 0, spec.vm_bc);
        }
        if let Some(ref st_buf) = res.vm_status {
            let budget = vm_step_budget(device_type);
            queue.write_buffer(st_buf, 0, &le_words(&[0, 0, budget]));
        }
    }

    fn slot(res: &Resources, slot: Slot) -> &wgpu::Buffer {
        match slot {
            Slot::Uniform(i) => &res.uniforms[i],
            Slot::Input(i) => &res.inputs[i],
            Slot::Output => &res.output,
            Slot::Scratch(i) => &res.scratch[i],
            Slot::VmBc => res.vm_bc.as_ref().expect("vm_bc buffer"),
            Slot::VmStatus => res.vm_status.as_ref().expect("vm_status buffer"),
        }
    }

    fn encode(gpu: &Gpu, res: &Resources) -> Result<Option<wgpu::SubmissionIndex>, GpuError> {
        let mut encoder = gpu.device.create_command_encoder(&wgpu::CommandEncoderDescriptor {
            label: Some("muro"),
        });
        let mut kept = Vec::new();
        for pass in &res.passes {
            let pipe = if pass.add {
                res.pipeline_add.as_ref().expect("scan add pipeline")
            } else {
                &res.pipeline
            };
            let bg = {
                let layout = pipe.get_bind_group_layout(0);
                let entries: Vec<wgpu::BindGroupEntry> = pass
                    .slots
                    .iter()
                    .enumerate()
                    .map(|(i, s)| wgpu::BindGroupEntry {
                        binding: u32::try_from(i).expect("binding index"),
                        resource: slot(res, *s).as_entire_binding(),
                    })
                    .collect();
                gpu.device.create_bind_group(&wgpu::BindGroupDescriptor {
                    label: Some("muro"),
                    layout: &layout,
                    entries: &entries,
                })
            };
            {
                let mut compute = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor {
                    label: Some("muro"),
                    timestamp_writes: None,
                });
                compute.set_pipeline(pipe);
                compute.set_bind_group(0, &bg, &[]);
                let (gx, gy) = dispatch_shape(pass.groups)?;
                compute.dispatch_workgroups(gx, gy, 1);
            }
            kept.push(bg);
        }
        if let (Some(ref st_buf), Some(ref st_stg)) = (&res.vm_status, &res.vm_status_staging) {
            encoder.copy_buffer_to_buffer(st_buf, 4, st_stg, 0, 4);
        } else {
            let bytes = u64::from(res_out_len(res)) * 4;
            encoder.copy_buffer_to_buffer(&res.output, 0, &res.staging, 0, bytes);
        }
        let submitted = gpu.queue.submit([encoder.finish()]);
        drop(kept);
        match submitted {
            Some(index) => Ok(Some(index)),
            None if gpu.backend == "BrowserWebGpu" => Ok(None),
            None => Err(GpuError::Submit),
        }
    }

    fn wait_all(
        gpu: &Gpu,
        res: &Resources,
        submission: Option<wgpu::SubmissionIndex>,
    ) -> Result<(), GpuError> {
        poll_wait(&gpu.device, submission)?;
        if let (Some(ref st_buf), Some(ref st_stg)) = (&res.vm_status, &res.vm_status_staging) {
            let budget = vm_step_budget(&gpu.device_type);
            loop {
                let pending = map_read(&gpu.device, st_stg)?[0];
                if pending == 0 {
                    break;
                }
                gpu.queue.write_buffer(st_buf, 0, &le_words(&[1, 0, budget]));
                let next_sub = encode(gpu, res)?;
                poll_wait(&gpu.device, next_sub)?;
            }
            let mut encoder = gpu.device.create_command_encoder(&wgpu::CommandEncoderDescriptor {
                label: Some("muro"),
            });
            let bytes = u64::from(res_out_len(res)) * 4;
            encoder.copy_buffer_to_buffer(&res.output, 0, &res.staging, 0, bytes);
            let copy_sub = match gpu.queue.submit([encoder.finish()]) {
                Some(index) => Some(index),
                None if gpu.backend == "BrowserWebGpu" => None,
                None => return Err(GpuError::Submit),
            };
            poll_wait(&gpu.device, copy_sub)?;
        }
        Ok(())
    }

    fn res_out_len(res: &Resources) -> u32 {
        let bytes = res.staging.size();
        u32::try_from(bytes / 4).expect("staging length")
    }

    fn map_read(device: &wgpu::Device, staging: &wgpu::Buffer) -> Result<Vec<u32>, GpuError> {
        let slice = staging.slice(..);
        let (tx, rx) = std::sync::mpsc::channel();
        slice.map_async(wgpu::MapMode::Read, move |status| {
            let _ = tx.send(status);
        });
        let step = poll_step();
        let mut waited = 0u64;
        let status = loop {
            match rx.try_recv() {
                Ok(status) => break status,
                Err(std::sync::mpsc::TryRecvError::Disconnected) => return Err(GpuError::Map),
                Err(std::sync::mpsc::TryRecvError::Empty) => {
                    let poll_ok = match device.poll(wgpu::PollType::Wait {
                        submission_index: None,
                        timeout: Some(step),
                    }) {
                        Err(wgpu::PollError::Timeout) => false,
                        Ok(_) => true,
                        Err(wgpu::PollError::WrongSubmissionIndex(_, _))
                        | Err(wgpu::PollError::CantWait) => return Err(GpuError::Poll),
                    };
                    match rx.try_recv() {
                        Ok(status) => break status,
                        Err(std::sync::mpsc::TryRecvError::Disconnected) => return Err(GpuError::Map),
                        Err(std::sync::mpsc::TryRecvError::Empty) => {
                            if poll_ok {
                                std::thread::sleep(step);
                            }
                            waited += POLL_STEP_MS;
                            if waited >= POLL_BUDGET_MS {
                                return Err(GpuError::Map);
                            }
                        }
                    }
                }
            }
        };
        if status.is_err() {
            return Err(GpuError::Map);
        }
        let view = match slice.get_mapped_range() {
            Ok(view) => view,
            Err(_) => {
                staging.unmap();
                return Err(GpuError::Map);
            }
        };
        let mut words = Vec::with_capacity(view.len() / 4);
        for chunk in view.chunks_exact(4) {
            let mut bytes = [0u8; 4];
            bytes.copy_from_slice(chunk);
            words.push(u32::from_le_bytes(bytes));
        }
        drop(view);
        staging.unmap();
        Ok(words)
    }

    fn run(gpu: &Gpu, job: Job) -> Result<Vec<u32>, GpuError> {
        let active_arena = job_arena_words(&job, &gpu.device_type, &gpu.backend);
        if active_arena > 0 {
            checked_arena_words(job.n, active_arena)?;
        }
        let out_len = job.out_len;
        let count = u64::from(job.n);
        let ready = Ready::begin(gpu, job);
        let copied = ready.alloc(count);
        let armed = copied.copy_in(count);
        let launched = armed.launch()?;
        let waited = launched.wait()?;
        let (after, words) = waited.read()?;
        let done = after.free();
        done.finish();
        assert_eq!(words.len(), usize::try_from(out_len).expect("out_len"), "read length");
        Ok(words)
    }

    /// Alloc. The session is at its first send.
    #[must_use = "the device session still owes a step"]
    pub struct Ready<'a> {
        gpu: &'a Gpu,
        job: Job,
        sess: #{m}::#{s0},
    }

    impl<'a> Ready<'a> {
        fn begin(gpu: &'a Gpu, job: Job) -> Self {
            Self {
                gpu,
                job,
                sess: #{m}::#{start}::start(),
            }
        }

        /// Create the buffers. `count` is the dispatch length.
        pub fn alloc(self, count: u64) -> Copied<'a> {
            let Ready { gpu, job, sess } = self;
            let sess = sess.send(&count);
            let resources = Resources::build(gpu, &job);
            Copied { gpu, job, sess, resources }
        }
    }

    /// Copy in. The session is at its second send.
    #[must_use = "the device session still owes a step"]
    pub struct Copied<'a> {
        gpu: &'a Gpu,
        job: Job,
        sess: #{m}::#{s1},
        resources: Resources,
    }

    impl<'a> Copied<'a> {
        /// Write the inputs and the uniforms.
        pub fn copy_in(self, count: u64) -> Armed<'a> {
            let Copied { gpu, job, sess, resources } = self;
            let sess = sess.send(&count);
            upload(&gpu.queue, &resources, &job, &gpu.device_type, &gpu.backend);
            Armed { gpu, job, sess, resources }
        }
    }

    /// Launch. The session is at its third send.
    #[must_use = "the device session still owes a step"]
    pub struct Armed<'a> {
        gpu: &'a Gpu,
        job: Job,
        sess: #{m}::#{s2},
        resources: Resources,
    }

    impl<'a> Armed<'a> {
        /// Encode every pass, copy the output to the staging buffer, and submit.
        pub fn launch(self) -> Result<AfterLaunch<'a>, GpuError> {
            let Armed { gpu, job, sess, resources } = self;
            let sess = sess.send(&());
            match encode(gpu, &resources) {
                Ok(submission) => Ok(AfterLaunch {
                    gpu,
                    job,
                    sess,
                    resources,
                    submission,
                }),
                Err(err) => {
                    drop((resources, sess, job));
                    Err(err)
                }
            }
        }
    }

    /// The submission is in flight. `wait` is the next step. `read` is not.
    #[must_use = "the device session still owes a step"]
    pub struct AfterLaunch<'a> {
        gpu: &'a Gpu,
        job: Job,
        sess: #{m}::#{s3},
        resources: Resources,
        submission: Option<wgpu::SubmissionIndex>,
    }

    impl<'a> AfterLaunch<'a> {
        /// Poll until the submission finishes. A timeout or a backend that
        /// cannot wait is an error. The loop does not wait forever.
        pub fn wait(self) -> Result<AfterWait<'a>, GpuError> {
            let AfterLaunch {
                gpu,
                job,
                sess,
                resources,
                submission,
            } = self;
            let sess = sess.recv(&());
            match wait_all(gpu, &resources, submission) {
                Ok(()) => Ok(AfterWait {
                    gpu,
                    job,
                    sess,
                    resources,
                }),
                Err(err) => {
                    drop((resources, sess, job));
                    Err(err)
                }
            }
        }
    }

    /// The device is idle. `read` maps the staging buffer.
    #[must_use = "the device session still owes a step"]
    pub struct AfterWait<'a> {
        gpu: &'a Gpu,
        job: Job,
        sess: #{m}::#{s4},
        resources: Resources,
    }

    impl<'a> AfterWait<'a> {
        /// Map the staging buffer and copy the words out.
        pub fn read(self) -> Result<(AfterRead<'a>, Vec<u32>), GpuError> {
            let AfterWait {
                gpu,
                job,
                sess,
                resources,
            } = self;
            let count = u64::from(job.out_len);
            let sess = sess.recv(&count);
            match map_read(&gpu.device, &resources.staging) {
                Ok(words) => Ok((
                    AfterRead {
                        gpu,
                        job,
                        sess,
                        resources,
                    },
                    words,
                )),
                Err(err) => {
                    drop((resources, sess, job));
                    Err(err)
                }
            }
        }
    }

    /// The words have been read. `free` drops the buffers. `read` is not offered again.
    #[must_use = "the device session still owes a step"]
    pub struct AfterRead<'a> {
        gpu: &'a Gpu,
        job: Job,
        sess: #{m}::#{s5},
        resources: Resources,
    }

    impl<'a> AfterRead<'a> {
        /// Drop the buffers.
        pub fn free(self) -> Freed {
            let AfterRead { gpu, job, sess, resources } = self;
            let _ = (gpu.report(), job.out_len);
            drop(resources);
            let sess = sess.send(&());
            Freed { sess }
        }
    }

    /// The session can only be closed.
    #[must_use = "a finished session is closed with finish()"]
    pub struct Freed {
        sess: #{m}::#{done},
    }

    impl Freed {
        /// Close the session.
        pub fn finish(self) {
            self.sess.finish();
        }
    }
    """
  end

  defp vm_bc_lookup(ks) do
    bc_arms =
      for %{name: name, vm_bc: words} <- ks, is_list(words) and words != [] do
        "        #{inspect(name)} => include_bytes!(\"../kernels/#{name}.bc\"),"
      end

    wgsl_arms =
      for %{name: name, vm_bc: words} = k <- ks, is_list(words) and words != [] do
        file = if is_binary(Map.get(k, :wgsl_vm)), do: "#{name}_vm.wgsl", else: "#{name}.wgsl"
        "        #{inspect(name)} => Some(include_str!(\"../kernels/#{file}\")),"
      end

    spec_arms =
      for %{name: name, vm_bc: words} = k <- ks, is_list(words) and words != [] do
        vm_shader =
          if is_binary(Map.get(k, :wgsl_vm)) do
            "Some(include_str!(\"../kernels/#{name}_vm.wgsl\"))"
          else
            "None"
          end

        arena_w = Map.get(k, :arena_words, 0)
        vm_arena_w = Map.get(k, :vm_arena_words, arena_w)

        """
            if shader == include_str!("../kernels/#{name}.wgsl") {
                return Some(VmSpec {
                    shader_vm: #{vm_shader},
                    vm_bc: include_bytes!("../kernels/#{name}.bc"),
                    vm_arena_words: #{vm_arena_w},
                });
            }
        """
        |> String.trim_trailing()
      end

    bc_body =
      if bc_arms == [] do
        "    let _ = name;\n    &[]"
      else
        "    match name {\n#{Enum.join(bc_arms, "\n")}\n        _ => &[],\n    }"
      end

    wgsl_body =
      if wgsl_arms == [] do
        "    let _ = name;\n    None"
      else
        "    match name {\n#{Enum.join(wgsl_arms, "\n")}\n        _ => None,\n    }"
      end

    spec_body =
      if spec_arms == [] do
        "    let _ = shader;\n    None"
      else
        Enum.join(spec_arms, "\n") <> "\n    None"
      end

    """
    #[allow(dead_code)]
    #[derive(Clone, Copy)]
    struct VmSpec {
        shader_vm: Option<&'static str>,
        vm_bc: &'static [u8],
        vm_arena_words: u32,
    }

    #[allow(dead_code)]
    fn vm_spec_for_shader(shader: &str) -> Option<VmSpec> {
    #{spec_body}
    }

    /// Read-only VM bytecode bytes for a structured bytecode kernel, or `&[]` for direct WGSL.
    pub fn kernel_vm_bc(name: &str) -> &'static [u8] {
    #{bc_body}
    }

    /// Compact VM WGSL shader source for a structured bytecode kernel, or `None` for direct-only WGSL.
    pub fn kernel_vm_wgsl(name: &str) -> Option<&'static str> {
    #{wgsl_body}
    }
    """
  end

  defp kernels(ks, struct_names) do
    Enum.map_join(ks, "\n\n", &kernel(&1, struct_names))
  end

  @host_type_reserved MapSet.new(
                        @rust_kw ++
                          ~w(
                            Gpu GpuError Ready Copied Armed AfterLaunch AfterWait AfterRead Freed
                            Job VmSpec Kind Slot Pass Resources
                            Result Option Vec String Box Clone Copy Debug PartialEq Eq Default
                            Some None Ok Err From Into TryFrom TryInto Send Sync Drop
                            Fn FnMut FnOnce Iterator IntoIterator
                            bool char str i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize
                            f16 f32 f64 f128 std core alloc wgpu pollster muro__sessions
                          )
                      )

  @host_reserved MapSet.new(~w(
                   gpu muro_n muro_job muro_v muro_item run
                   f32_word f32_words word_f32 words_f32
                   u64_words words_u64 i64_words words_i64
                   Ok Err Some None
                   WORKGROUP MAX_GROUPS POLL_STEP_MS POLL_BUDGET_MS
                   VM_STEP_BUDGET_CPU VM_STEP_BUDGET_GPU vm_step_budget
                   vm_spec_for_shader job_vm_spec job_use_vm job_arena_words job_shader
                   kernel_vm_bc kernel_vm_wgsl
                   LAST_NONZERO_FOR_TEST LAST_NONZERO_SCAN_FOR_TEST
                   LAST_NONZERO_SCAN_ADD_FOR_TEST
                 ))

  defp kernel(k, struct_names) do
    {params, rust_by_id} = assign_host_params(k.sig)
    args = Enum.map_join(params, ", ", &sig_arg(&1, struct_names))
    ret = rust_ret(k, struct_names)
    name = rfn(k.name)
    pre = pre_checks(k, params)
    n_src = n_expr(k, rust_by_id)
    early = early_return(k)
    kind = kind_name(k.form)
    entry_inputs = input_vec(k, rust_by_id, struct_names)
    scalars = scalar_vec(params)

    add =
      if k.wgsl_add do
        "Some(include_str!(\"../kernels/#{k.name}_add.wgsl\"))"
      else
        "None"
      end

    arena_w = Map.get(k, :arena_words, 0)

    finish = rust_finish(k, struct_names)
    allow_args = if length(params) >= 7, do: "#[allow(clippy::too_many_arguments)]\n", else: ""

    """
    #{allow_args}pub fn #{name}(gpu: &Gpu#{if args == "", do: "", else: ", " <> args}) -> #{ret} {
    #{pre}
    #{n_src}
    #{early}
        let muro_job = Job {
            kind: Kind::#{kind},
            shader: include_str!("../kernels/#{k.name}.wgsl"),
            shader_add: #{add},
            n: muro_n,
            out_len: #{out_len(k)},
            arena_words: #{arena_w},
            identity: #{k.identity || 0},
            scalars: vec![#{scalars}],
            inputs: vec![#{entry_inputs}],
        };
    #{finish}
    }
    """
  end

  defp assign_host_params(sig) do
    {params, _taken} =
      Enum.map_reduce(sig, @host_reserved, fn entry, taken ->
        rust = fresh_rparam(rparam_base(entry.name), 0, taken)
        {Map.put(entry, :rust, rust), MapSet.put(taken, rust)}
      end)

    rust_by_id = Map.new(params, &{&1.id, &1.rust})
    {params, rust_by_id}
  end

  defp rparam_base("_"), do: "arg"

  defp rparam_base(name) do
    base = rfn(name)
    if base == "_", do: "arg", else: base
  end

  defp fresh_rparam(base, 0, taken) do
    if MapSet.member?(taken, base), do: fresh_rparam(base, 1, taken), else: base
  end

  defp fresh_rparam(base, i, taken) do
    cand = "#{base}_#{i}"
    if MapSet.member?(taken, cand), do: fresh_rparam(base, i + 1, taken), else: cand
  end

  defp sig_arg(%{role: :word, kind: :f32, rust: rust}, _sn), do: "#{rust}: f32"
  defp sig_arg(%{role: :word, kind: :u64, rust: rust}, _sn), do: "#{rust}: u64"
  defp sig_arg(%{role: :word, kind: :i64, rust: rust}, _sn), do: "#{rust}: i64"
  defp sig_arg(%{role: :word, kind: :nat, rust: rust}, _sn), do: "#{rust}: u32"
  defp sig_arg(%{role: :word, rust: rust}, _sn), do: "#{rust}: u32"

  defp sig_arg(%{role: :vec, kind: kind, rust: rust}, sn),
    do: "#{rust}: &[#{host_field_ty(kind, sn)}]"

  defp sig_arg(%{role: :vec, rust: rust}, _sn), do: "#{rust}: &[u32]"
  defp sig_arg(%{role: :nat, rust: rust}, _sn), do: "#{rust}: u64"

  defp rust_ret(%{out: :scalar, elem: :f32}, _sn), do: "Result<f32, GpuError>"
  defp rust_ret(%{out: :scalar}, _sn), do: "Result<u32, GpuError>"
  defp rust_ret(%{elem: elem}, sn), do: "Result<Vec<#{host_field_ty(elem, sn)}>, GpuError>"
  defp rust_ret(_, _sn), do: "Result<Vec<u32>, GpuError>"

  defp rust_finish(%{out: :scalar, elem: :f32}, _sn),
    do: "    Ok(word_f32(run(gpu, muro_job)?[0]))"

  defp rust_finish(%{out: :scalar}, _sn), do: "    Ok(run(gpu, muro_job)?[0])"
  defp rust_finish(%{elem: :f32}, _sn), do: "    run(gpu, muro_job).map(words_f32)"
  defp rust_finish(%{elem: :u64}, _sn), do: "    run(gpu, muro_job).map(words_u64)"
  defp rust_finish(%{elem: :i64}, _sn), do: "    run(gpu, muro_job).map(words_i64)"

  defp rust_finish(%{elem: :wbool}, _sn),
    do: "    run(gpu, muro_job).map(|ws| ws.into_iter().map(|w| w != 0).collect())"

  defp rust_finish(%{elem: {:struct, name, _, _}}, sn) do
    rs = rstruct(name, sn)

    "    run(gpu, muro_job).map(|ws| ws.chunks_exact(#{rs}::WORDS).map(#{rs}::from_words).collect())"
  end

  defp rust_finish(%{elem: {:opt, _} = elem}, sn) do
    w = elem_words(elem)
    from_expr = host_field_from_words("c", 0, elem, sn)
    "    run(gpu, muro_job).map(|ws| ws.chunks_exact(#{w}).map(|c| #{from_expr}).collect())"
  end

  defp rust_finish(%{elem: {:pair, _, _} = elem}, sn) do
    w = elem_words(elem)
    from_expr = host_field_from_words("c", 0, elem, sn)
    "    run(gpu, muro_job).map(|ws| ws.chunks_exact(#{w}).map(|c| #{from_expr}).collect())"
  end

  defp rust_finish(_, _sn), do: "    run(gpu, muro_job)"

  defp n_expr(%{dispatch: {:input, id}, name: kname}, rust_by_id) do
    src = Map.fetch!(rust_by_id, id)
    "    let muro_n = u32::try_from(#{src}.len()).expect(\"#{kname}: length fits in u32\");"
  end

  defp n_expr(%{dispatch: {:nat, id}, name: kname}, rust_by_id) do
    src = Map.fetch!(rust_by_id, id)
    "    let muro_n = u32::try_from(#{src}).expect(\"#{kname}: length fits in u32\");"
  end

  defp early_return(%{out: :scalar, identity: ident, form: :reduce}) do
    "    if muro_n == 0 {\n        return Ok(#{ident});\n    }"
  end

  defp early_return(%{out: :vec}) do
    "    if muro_n == 0 {\n        return Ok(Vec::new());\n    }"
  end

  defp early_return(_), do: "    if muro_n == 0 {\n        return Ok(Vec::new());\n    }"

  defp out_len(%{form: :reduce}), do: "1"

  defp out_len(%{elem: elem}) do
    w = elem_words(elem)

    if w == 1,
      do: "muro_n",
      else: "muro_n.checked_mul(#{w}).expect(\"output word count fits in u32\")"
  end

  defp out_len(_), do: "muro_n"

  defp elem_words(:u64), do: 2
  defp elem_words(:i64), do: 2
  defp elem_words({:opt, _} = ty), do: Muro.Emit.Wgsl.Structured.type_words(ty)
  defp elem_words({:struct, _, _, _} = ty), do: Muro.Emit.Wgsl.Structured.type_words(ty)
  defp elem_words({:pair, _, _} = ty), do: Muro.Emit.Wgsl.Structured.type_words(ty)
  defp elem_words(_), do: 1

  defp kind_name(:element), do: "Element"
  defp kind_name(:reduce), do: "Reduce"
  defp kind_name(:scan), do: "Scan"

  defp pre_checks(k, params) do
    uploaded_ids = k.input_ids |> Map.values() |> MapSet.new()

    case k.dispatch do
      {:input, disp_id} ->
        disp_entry = Enum.find(params, &(&1.id == disp_id))

        params
        |> Enum.flat_map(fn
          %{role: :vec, id: id} when id == disp_id ->
            []

          %{role: :vec, id: id, rust: rust, len_ref: len_ref} ->
            if MapSet.member?(uploaded_ids, id) or
                 (not is_nil(len_ref) and len_ref == disp_entry.len_ref) do
              [
                "    assert_eq!(#{rust}.len(), #{disp_entry.rust}.len(), \"#{k.name}: input lengths differ\");"
              ]
            else
              ["    let _ = #{rust};"]
            end

          %{role: :nat, rust: rust} ->
            ["    let _ = #{rust};"]

          _ ->
            []
        end)
        |> Enum.join("\n")

      {:nat, disp_id} ->
        uploaded_vecs =
          Enum.filter(params, fn entry ->
            entry.role == :vec and MapSet.member?(uploaded_ids, entry.id)
          end)

        params
        |> Enum.flat_map(fn
          %{role: :nat, id: id} when id == disp_id ->
            []

          %{role: :nat, rust: rust} ->
            ["    let _ = #{rust};"]

          %{role: :vec, id: id, rust: rust, len_ref: len_ref} ->
            if MapSet.member?(uploaded_ids, id) do
              []
            else
              case Enum.find(uploaded_vecs, &(not is_nil(&1.len_ref) and &1.len_ref == len_ref)) do
                %{rust: peer} ->
                  [
                    "    assert_eq!(#{rust}.len(), #{peer}.len(), \"#{k.name}: input lengths differ\");"
                  ]

                nil ->
                  ["    let _ = #{rust};"]
              end
            end

          _ ->
            []
        end)
        |> Enum.join("\n")
    end
  end

  # A repeated source name is one upload. The shader binds it once.
  # Each unique combinator input uploads the innermost parameter of that name.
  defp input_vec(k, rust_by_id, struct_names) do
    k.spec.inputs
    |> Enum.uniq_by(&elem(&1, 0))
    |> Enum.map_join(", ", fn {name, kind} ->
      id = Map.fetch!(k.input_ids, name)
      src = Map.fetch!(rust_by_id, id)

      cond do
        kind == :u8 ->
          "#{src}.iter().map(|w| w & 255).collect()"

        kind == :f32 ->
          "f32_words(#{src})"

        kind == :u64 ->
          "u64_words(#{src})"

        kind == :i64 ->
          "i64_words(#{src})"

        kind == :wbool ->
          "#{src}.iter().map(|&b| u32::from(b)).collect()"

        match?({:struct, _, _, _}, kind) ->
          {:struct, sname, _, _} = kind
          rs = rstruct(sname, struct_names)

          "{ let mut muro_v = Vec::with_capacity(#{src}.len().checked_mul(#{rs}::WORDS).expect(\"input word count fits in usize\")); for muro_item in #{src} { muro_item.to_words(&mut muro_v); } muro_v }"

        match?({:opt, _}, kind) or match?({:pair, _, _}, kind) ->
          w = elem_words(kind)
          push = host_field_to_words("muro_item", kind, "muro_v", "&mut muro_v", 0)

          "{ let mut muro_v = Vec::with_capacity(#{src}.len().checked_mul(#{w}).expect(\"input word count fits in usize\")); for &muro_item in #{src} { #{push} } muro_v }"

        true ->
          "#{src}.to_vec()"
      end
    end)
  end

  defp scalar_vec(params) do
    params
    |> Enum.filter(&(&1.role == :word))
    |> Enum.flat_map(fn %{rust: src, kind: kind} ->
      cond do
        kind == :u8 ->
          ["#{src} & 255"]

        kind == :f32 ->
          ["f32_word(#{src})"]

        kind == :u64 ->
          ["(#{src} & 0xFFFF_FFFF) as u32", "(#{src} >> 32) as u32"]

        kind == :i64 ->
          ["((#{src} as u64) & 0xFFFF_FFFF) as u32", "((#{src} as u64) >> 32) as u32"]

        true ->
          [src]
      end
    end)
    |> Enum.join(", ")
  end

  defp wide_helpers(ks) do
    u64_in = Enum.any?(ks, &Enum.any?(&1.spec.inputs, fn {_, kind} -> kind == :u64 end))
    u64_out = Enum.any?(ks, &(&1.elem == :u64 and &1.out != :scalar))
    i64_in = Enum.any?(ks, &Enum.any?(&1.spec.inputs, fn {_, kind} -> kind == :i64 end))
    i64_out = Enum.any?(ks, &(&1.elem == :i64 and &1.out != :scalar))

    []
    |> helper(u64_in, """
    fn u64_words(xs: &[u64]) -> Vec<u32> {
        let mut out = Vec::with_capacity(xs.len() * 2);
        for &x in xs {
            out.push((x & 0xFFFF_FFFF) as u32);
            out.push((x >> 32) as u32);
        }
        out
    }
    """)
    |> helper(u64_out, """
    fn words_u64(words: Vec<u32>) -> Vec<u64> {
        words
            .chunks_exact(2)
            .map(|c| u64::from(c[0]) | (u64::from(c[1]) << 32))
            .collect()
    }
    """)
    |> helper(i64_in, """
    fn i64_words(xs: &[i64]) -> Vec<u32> {
        let mut out = Vec::with_capacity(xs.len() * 2);
        for &x in xs {
            let b = x.to_le_bytes();
            out.push(u32::from_le_bytes([b[0], b[1], b[2], b[3]]));
            out.push(u32::from_le_bytes([b[4], b[5], b[6], b[7]]));
        }
        out
    }
    """)
    |> helper(i64_out, """
    fn words_i64(words: Vec<u32>) -> Vec<i64> {
        words
            .chunks_exact(2)
            .map(|c| {
                let lo = c[0].to_le_bytes();
                let hi = c[1].to_le_bytes();
                i64::from_le_bytes([lo[0], lo[1], lo[2], lo[3], hi[0], hi[1], hi[2], hi[3]])
            })
            .collect()
    }
    """)
    |> Enum.join("\n")
  end

  defp assign_host_structs(ks) do
    structs =
      ks
      |> Enum.flat_map(&Map.get(&1, :host_structs, []))
      |> Enum.uniq_by(& &1.name)

    {struct_names, _taken} =
      Enum.reduce(structs, {%{}, @host_type_reserved}, fn %{name: name}, {acc, taken} ->
        rust = fresh_rparam(rstruct_base(name), 0, taken)
        {Map.put(acc, name, rust), MapSet.put(taken, rust)}
      end)

    {structs, struct_names}
  end

  defp host_struct_defs(structs, struct_names) do
    Enum.map_join(structs, "\n\n", &emit_host_struct(&1, struct_names))
  end

  defp emit_host_struct(%{name: name, fields: fields, words: words}, struct_names) do
    rs = rstruct(name, struct_names)

    derives =
      if Enum.all?(fields, fn {_fname, fty} -> type_supports_eq?(fty) end) do
        "#[derive(Clone, Copy, Debug, PartialEq, Eq)]"
      else
        "#[derive(Clone, Copy, Debug, PartialEq)]"
      end

    {field_decls, to_lines, from_inits, _off, _taken} =
      fields
      |> Enum.with_index()
      |> Enum.reduce({[], [], [], 0, MapSet.new()}, fn {{fname, fty}, i},
                                                       {fd, tl, fi, off, taken} ->
        rf = fresh_rparam(rfield(fname, i), 0, taken)
        rty = host_field_ty(fty, struct_names)
        fw = Muro.Emit.Wgsl.Structured.type_words(fty)
        to_expr = host_field_to_words("self.#{rf}", fty)
        from_expr = host_field_from_words("words", off, fty, struct_names)

        {fd ++ ["    pub #{rf}: #{rty},"], tl ++ [to_expr],
         fi ++ ["            #{rf}: #{from_expr},"], off + fw, MapSet.put(taken, rf)}
      end)

    """
    #{derives}
    pub struct #{rs} {
    #{Enum.join(field_decls, "\n")}
    }

    impl #{rs} {
        pub const WORDS: usize = #{words};

        pub fn to_words(&self, out: &mut Vec<u32>) {
    #{Enum.map_join(to_lines, "\n", &"        #{&1}")}
        }

        pub fn from_words(words: &[u32]) -> Self {
            Self {
    #{Enum.join(from_inits, "\n")}
            }
        }
    }
    """
  end

  defp type_supports_eq?(:f32), do: false
  defp type_supports_eq?({:pair, a, b}), do: type_supports_eq?(a) and type_supports_eq?(b)

  defp type_supports_eq?({:struct, _, _, fields}),
    do: Enum.all?(fields, fn {_fname, fty} -> type_supports_eq?(fty) end)

  defp type_supports_eq?(_), do: true

  defp host_field_ty(:f32, _sn), do: "f32"
  defp host_field_ty(:u64, _sn), do: "u64"
  defp host_field_ty(:i64, _sn), do: "i64"
  defp host_field_ty(:wbool, _sn), do: "bool"
  defp host_field_ty({:opt, k}, _sn) when k in [:u8, :u32], do: "Option<u32>"
  defp host_field_ty({:opt, :u64}, _sn), do: "Option<u64>"
  defp host_field_ty({:opt, :i64}, _sn), do: "Option<i64>"
  defp host_field_ty({:pair, a, b}, sn), do: "(#{host_field_ty(a, sn)}, #{host_field_ty(b, sn)})"
  defp host_field_ty({:struct, name, _, _}, sn), do: rstruct(name, sn)
  defp host_field_ty(_, _sn), do: "u32"

  defp host_field_to_words(ex, ty, vec \\ "out", vec_ref \\ "out", depth \\ 0)

  defp host_field_to_words(ex, :u8, vec, _vec_ref, _depth), do: "#{vec}.push(#{ex} & 255);"

  defp host_field_to_words(ex, :f32, vec, _vec_ref, _depth),
    do: "#{vec}.push(u32::from_le_bytes(#{ex}.to_le_bytes()));"

  defp host_field_to_words(ex, :wbool, vec, _vec_ref, _depth),
    do: "#{vec}.push(u32::from(#{ex}));"

  defp host_field_to_words(ex, :u64, vec, _vec_ref, _depth) do
    "#{vec}.push((#{ex} & 0xFFFF_FFFF) as u32); #{vec}.push((#{ex} >> 32) as u32);"
  end

  defp host_field_to_words(ex, :i64, vec, _vec_ref, _depth) do
    "{ let b = #{ex}.to_le_bytes(); #{vec}.push(u32::from_le_bytes([b[0], b[1], b[2], b[3]])); #{vec}.push(u32::from_le_bytes([b[4], b[5], b[6], b[7]])); }"
  end

  defp host_field_to_words(ex, {:opt, :u8}, vec, _vec_ref, _depth) do
    "match #{ex} { Some(v) => { #{vec}.push(1); #{vec}.push(v & 255); } None => { #{vec}.push(0); #{vec}.push(0); } }"
  end

  defp host_field_to_words(ex, {:opt, :u32}, vec, _vec_ref, _depth) do
    "match #{ex} { Some(v) => { #{vec}.push(1); #{vec}.push(v); } None => { #{vec}.push(0); #{vec}.push(0); } }"
  end

  defp host_field_to_words(ex, {:opt, :u64}, vec, _vec_ref, _depth) do
    "match #{ex} { Some(v) => { #{vec}.push(1); #{vec}.push((v & 0xFFFF_FFFF) as u32); #{vec}.push((v >> 32) as u32); } None => { #{vec}.push(0); #{vec}.push(0); #{vec}.push(0); } }"
  end

  defp host_field_to_words(ex, {:opt, :i64}, vec, _vec_ref, _depth) do
    "match #{ex} { Some(v) => { #{vec}.push(1); let b = v.to_le_bytes(); #{vec}.push(u32::from_le_bytes([b[0], b[1], b[2], b[3]])); #{vec}.push(u32::from_le_bytes([b[4], b[5], b[6], b[7]])); } None => { #{vec}.push(0); #{vec}.push(0); #{vec}.push(0); } }"
  end

  defp host_field_to_words(ex, {:pair, a, b}, vec, vec_ref, depth) do
    va = "muro_p#{depth}_0"
    vb = "muro_p#{depth}_1"
    ta = host_field_to_words(va, a, vec, vec_ref, depth + 1)
    tb = host_field_to_words(vb, b, vec, vec_ref, depth + 1)
    "{ let (#{va}, #{vb}) = #{ex}; #{ta} #{tb} }"
  end

  defp host_field_to_words(ex, {:struct, _, _, _}, _vec, vec_ref, _depth),
    do: "#{ex}.to_words(#{vec_ref});"

  defp host_field_to_words(ex, _, vec, _vec_ref, _depth), do: "#{vec}.push(#{ex});"

  defp host_field_from_words(ws, off, :u8, _sn), do: "#{ws}[#{off}] & 255"

  defp host_field_from_words(ws, off, :f32, _sn),
    do: "f32::from_le_bytes(#{ws}[#{off}].to_le_bytes())"

  defp host_field_from_words(ws, off, :wbool, _sn), do: "#{ws}[#{off}] != 0"

  defp host_field_from_words(ws, off, :u64, _sn) do
    "u64::from(#{ws}[#{off}]) | (u64::from(#{ws}[#{off + 1}]) << 32)"
  end

  defp host_field_from_words(ws, off, :i64, _sn) do
    "{ let lo = #{ws}[#{off}].to_le_bytes(); let hi = #{ws}[#{off + 1}].to_le_bytes(); i64::from_le_bytes([lo[0], lo[1], lo[2], lo[3], hi[0], hi[1], hi[2], hi[3]]) }"
  end

  defp host_field_from_words(ws, off, {:opt, :u8}, _sn) do
    "if #{ws}[#{off}] != 0 { Some(#{ws}[#{off + 1}] & 255) } else { None }"
  end

  defp host_field_from_words(ws, off, {:opt, :u32}, _sn) do
    "if #{ws}[#{off}] != 0 { Some(#{ws}[#{off + 1}]) } else { None }"
  end

  defp host_field_from_words(ws, off, {:opt, :u64}, _sn) do
    "if #{ws}[#{off}] != 0 { Some(u64::from(#{ws}[#{off + 1}]) | (u64::from(#{ws}[#{off + 2}]) << 32)) } else { None }"
  end

  defp host_field_from_words(ws, off, {:opt, :i64}, _sn) do
    "if #{ws}[#{off}] != 0 { let lo = #{ws}[#{off + 1}].to_le_bytes(); let hi = #{ws}[#{off + 2}].to_le_bytes(); Some(i64::from_le_bytes([lo[0], lo[1], lo[2], lo[3], hi[0], hi[1], hi[2], hi[3]])) } else { None }"
  end

  defp host_field_from_words(ws, off, {:pair, a, b}, sn) do
    wa = Muro.Emit.Wgsl.Structured.type_words(a)
    "(#{host_field_from_words(ws, off, a, sn)}, #{host_field_from_words(ws, off + wa, b, sn)})"
  end

  defp host_field_from_words(ws, off, {:struct, name, _, _} = ty, sn) do
    rs = rstruct(name, sn)
    fw = Muro.Emit.Wgsl.Structured.type_words(ty)
    "#{rs}::from_words(&#{ws}[#{off}..#{off + fw}])"
  end

  defp host_field_from_words(ws, off, _, _sn), do: "#{ws}[#{off}]"

  defp rstruct(name, struct_names) do
    Map.fetch!(struct_names, name)
  end

  defp rstruct_base(name) do
    base = String.replace(name, ~r/[^A-Za-z0-9_]/, "_")
    base = if base == "" or base == "_", do: "S", else: base
    base = if base =~ ~r/^[0-9]/, do: "S_" <> base, else: base
    if base in @rust_kw, do: base <> "_S", else: base
  end

  defp rfield(name, idx) do
    base = String.replace(name, ~r/[^A-Za-z0-9_]/, "_")

    cond do
      base == "" or base == "_" -> "f#{idx}"
      base =~ ~r/^[0-9]/ -> "f_#{base}"
      base in @rust_kw -> "#{base}_f"
      true -> base
    end
  end

  # Byte copy between f32 and the u32 job. Emitted only when a kernel uses it.
  defp f32_helpers(ks) do
    word_in = Enum.any?(ks, &Enum.any?(&1.scalars, fn {_, kind} -> kind == :f32 end))
    vec_in = Enum.any?(ks, &Enum.any?(&1.spec.inputs, fn {_, kind} -> kind == :f32 end))
    word_out = Enum.any?(ks, &(&1.elem == :f32 and &1.out == :scalar))
    vec_out = Enum.any?(ks, &(&1.elem == :f32 and &1.out != :scalar))

    []
    |> helper(word_in or vec_in, """
    fn f32_word(x: f32) -> u32 {
        u32::from_le_bytes(x.to_le_bytes())
    }
    """)
    |> helper(word_out or vec_out, """
    fn word_f32(w: u32) -> f32 {
        f32::from_le_bytes(w.to_le_bytes())
    }
    """)
    |> helper(vec_in, """
    fn f32_words(xs: &[f32]) -> Vec<u32> {
        xs.iter().copied().map(f32_word).collect()
    }
    """)
    |> helper(vec_out, """
    fn words_f32(words: Vec<u32>) -> Vec<f32> {
        words.into_iter().map(word_f32).collect()
    }
    """)
    |> Enum.join("\n")
  end

  defp helper(parts, false, _src), do: parts
  defp helper(parts, true, src), do: parts ++ [src]

  defp last_nonzero(sch) do
    """
    // Test-only. `last nonzero` is associative and not commutative, and the
    // checker has no evidence form for it. These entries exist so a test can
    // run the reduce and scan schedules with that operator. They are not
    // book kernels. The identity literal is baked into the shader.
    const LAST_NONZERO_FOR_TEST: &str = r##"#{sch.reduce}"##;
    const LAST_NONZERO_SCAN_FOR_TEST: &str = r##"#{sch.scan_tile}"##;
    const LAST_NONZERO_SCAN_ADD_FOR_TEST: &str = r##"#{sch.scan_add}"##;

    /// Rightmost nonzero word, through the reduce schedule. Test entry only.
    pub fn last_nonzero_for_test(gpu: &Gpu, xs: &[u32]) -> Result<u32, GpuError> {
        let n = u32::try_from(xs.len()).expect("last_nonzero_for_test: length fits in u32");
        if n == 0 {
            return Ok(0);
        }
        let job = Job {
            kind: Kind::Reduce,
            shader: LAST_NONZERO_FOR_TEST,
            shader_add: None,
            n,
            out_len: 1,
            arena_words: 0,
            identity: 0,
            scalars: Vec::new(),
            inputs: vec![xs.to_vec()],
        };
        Ok(run(gpu, job)?[0])
    }

    /// Inclusive scan of `last nonzero`. Test entry only.
    pub fn last_nonzero_scan_for_test(gpu: &Gpu, xs: &[u32]) -> Result<Vec<u32>, GpuError> {
        let n = u32::try_from(xs.len()).expect("last_nonzero_scan_for_test: length fits in u32");
        if n == 0 {
            return Ok(Vec::new());
        }
        let job = Job {
            kind: Kind::Scan,
            shader: LAST_NONZERO_SCAN_FOR_TEST,
            shader_add: Some(LAST_NONZERO_SCAN_ADD_FOR_TEST),
            n,
            out_len: n,
            arena_words: 0,
            identity: 0,
            scalars: Vec::new(),
            inputs: vec![xs.to_vec()],
        };
        run(gpu, job)
    }
    """
  end

  defp layout(book, stem) do
    case Muro.Emit.JS.Session.prepare(book, stem <> ".muro", []) do
      {:ok, nil} ->
        {:error, "the state machine cannot represent session device"}

      {:ok, image} ->
        case Enum.find(image.sessions, &(&1.name == "device")) do
          nil ->
            {:error, "session device is not in the book"}

          sess ->
            case IR.machine(sess,
                   prefix: "rust",
                   templates: IR.protocols(image),
                   duals: image.duals
                 ) do
              {:ok, machine} -> claim(machine)
              {:error, msg} -> {:error, msg}
            end
        end
    end
  end

  defp claim(machine) do
    used = Session.reserved()
    {ty, used} = Name.claim(Session.camel(machine.name), used)

    {states, used} =
      Enum.map_reduce(Enum.sort_by(machine.states, & &1.id), used, fn st, used ->
        {sn, used} = Name.claim(ty <> st.label, used)
        method = if st.kind in [:send, :dsend, :esend], do: "send", else: "recv"
        {%{id: st.id, rust: sn, method: method, payload: payload(st.ty)}, used}
      end)

    {done, _} = Name.claim(ty <> "Done", used)
    got = Enum.map(states, &{&1.method, &1.payload})

    if got == @expected do
      {:ok, %{mod: Name.gen("sessions"), type: ty, states: states, done: done}}
    else
      {:error, "session device steps are #{inspect(got)}"}
    end
  end

  defp payload(:nat), do: "u64"
  defp payload(:unit), do: "()"
  defp payload(other), do: "unsupported #{inspect(other)}"

  @doc false
  def package_name(stem) when is_binary(stem), do: package(stem)

  defp package(stem) do
    name =
      stem
      |> String.replace("-", "_")
      |> String.replace(~r/[^A-Za-z0-9_]/, "_")

    name = if name =~ ~r/^[0-9]/, do: "k_" <> name, else: name
    if name in @rust_kw, do: name <> "_k", else: name
  end

  defp rfn(name) do
    name =
      name
      |> String.replace(~r/[^A-Za-z0-9_]/, "_")
      |> then(fn n -> if n =~ ~r/^[0-9]/, do: "k_" <> n, else: n end)

    cond do
      name == "_" -> "k__"
      name in @rust_kw -> name <> "_k"
      true -> name
    end
  end
end
