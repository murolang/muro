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
    op = "fn op(a: u32, b: u32) -> u32 {\n    if (b == 0u) { return a; }\n    return b;\n}\n"
    last = Muro.Emit.Wgsl.emit_schedule_for_test(op, "0u").reduce

    [
      docs(pkg),
      refused_comments(refused),
      "#[allow(clippy::all, unused, non_snake_case)]\n" <> session,
      runtime(lay),
      kernels(accepted),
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
                .request_adapter(&wgpu::RequestAdapterOptions::default())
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
        pipeline: wgpu::ComputePipeline,
        pipeline_add: Option<wgpu::ComputePipeline>,
        passes: Vec<Pass>,
    }

    fn div_ceil(n: u32) -> u32 {
        n.div_ceil(64)
    }

    fn plan(job: &Job) -> (Vec<Pass>, Vec<u32>) {
        match job.kind {
            Kind::Element => {
                let mut slots = vec![Slot::Uniform(0)];
                for i in 0..job.inputs.len() {
                    slots.push(Slot::Input(i));
                }
                slots.push(Slot::Output);
                let pass = Pass {
                    add: false,
                    n: job.n,
                    groups: div_ceil(job.n),
                    slots,
                };
                (vec![pass], Vec::new())
            }
            Kind::Reduce => plan_reduce(job.n),
            Kind::Scan => plan_scan(job.n),
        }
    }

    fn plan_reduce(n: u32) -> (Vec<Pass>, Vec<u32>) {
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
                sizes.push(groups);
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

    fn plan_scan(n: u32) -> (Vec<Pass>, Vec<u32>) {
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
        sizes: &mut Vec<u32>,
    ) {
        let groups = div_ceil(n);
        let sums_at = sizes.len();
        sizes.push(groups);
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
            sizes.push(groups);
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

    fn buffer(device: &wgpu::Device, label: &str, elems: u32, usage: wgpu::BufferUsages) -> wgpu::Buffer {
        device.create_buffer(&wgpu::BufferDescriptor {
            label: Some(label),
            size: u64::from(elems.max(1)) * 4,
            usage,
            mapped_at_creation: false,
        })
    }

    fn pipeline(device: &wgpu::Device, source: &str, entry: &str) -> wgpu::ComputePipeline {
        let module = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some(entry),
            source: wgpu::ShaderSource::Wgsl(source.into()),
        });
        device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
            label: Some(entry),
            layout: None,
            module: &module,
            entry_point: Some(entry),
            compilation_options: Default::default(),
            cache: None,
        })
    }

    impl Resources {
        fn build(device: &wgpu::Device, job: &Job) -> Self {
            let (passes, sizes) = plan(job);
            let storage = wgpu::BufferUsages::STORAGE;
            let inputs = job
                .inputs
                .iter()
                .map(|data| {
                    let elems = u32::try_from(data.len()).expect("input length fits in u32");
                    buffer(device, "input", elems, storage | wgpu::BufferUsages::COPY_DST)
                })
                .collect();
            let output = buffer(
                device,
                "output",
                job.out_len,
                storage | wgpu::BufferUsages::COPY_SRC,
            );
            let staging = buffer(
                device,
                "staging",
                job.out_len,
                wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            );
            let scratch = sizes
                .iter()
                .map(|elems| buffer(device, "scratch", *elems, storage))
                .collect();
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
            let entry = match job.kind {
                Kind::Element => "main",
                Kind::Reduce => "reduce_tile",
                Kind::Scan => "scan_tile",
            };
            let pipe = pipeline(device, job.shader, entry);
            let pipeline_add = job
                .shader_add
                .map(|src| pipeline(device, src, "scan_add"));
            Self {
                uniforms,
                inputs,
                output,
                staging,
                scratch,
                pipeline: pipe,
                pipeline_add,
                passes,
            }
        }
    }

    fn upload(queue: &wgpu::Queue, res: &Resources, job: &Job) {
        for (buf, data) in res.inputs.iter().zip(job.inputs.iter()) {
            queue.write_buffer(buf, 0, &le_words(data));
        }
        for (buf, pass) in res.uniforms.iter().zip(res.passes.iter()) {
            queue.write_buffer(buf, 0, &uniform_bytes(job, pass.n));
        }
    }

    fn slot(res: &Resources, slot: Slot) -> &wgpu::Buffer {
        match slot {
            Slot::Uniform(i) => &res.uniforms[i],
            Slot::Input(i) => &res.inputs[i],
            Slot::Output => &res.output,
            Slot::Scratch(i) => &res.scratch[i],
        }
    }

    fn encode(gpu: &Gpu, res: &Resources) -> Option<wgpu::SubmissionIndex> {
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
                compute.dispatch_workgroups(pass.groups, 1, 1);
            }
            kept.push(bg);
        }
        let bytes = u64::from(res_out_len(res)) * 4;
        encoder.copy_buffer_to_buffer(&res.output, 0, &res.staging, 0, bytes);
        let index = gpu.queue.submit([encoder.finish()]);
        drop(kept);
        index
    }

    fn res_out_len(res: &Resources) -> u32 {
        let bytes = res.staging.size();
        u32::try_from(bytes / 4).expect("staging length")
    }

    fn map_read(device: &wgpu::Device, staging: &wgpu::Buffer) -> Vec<u32> {
        let slice = staging.slice(..);
        slice.map_async(wgpu::MapMode::Read, |status| {
            status.expect("map the staging buffer");
        });
        device
            .poll(wgpu::PollType::Wait {
                submission_index: None,
                timeout: None,
            })
            .expect("poll the mapped buffer");
        let view = slice.get_mapped_range().expect("mapped range");
        let mut words = Vec::with_capacity(view.len() / 4);
        for chunk in view.chunks_exact(4) {
            let bytes = [chunk[0], chunk[1], chunk[2], chunk[3]];
            words.push(u32::from_le_bytes(bytes));
        }
        drop(view);
        staging.unmap();
        words
    }

    fn run(gpu: &Gpu, job: Job) -> Vec<u32> {
        let out_len = job.out_len;
        let count = u64::from(job.n);
        let ready = Ready::begin(gpu, job);
        let copied = ready.alloc(count);
        let armed = copied.copy_in(count);
        let launched = armed.launch();
        let waited = launched.wait();
        let (after, words) = waited.read();
        let done = after.free();
        done.finish();
        assert_eq!(words.len(), usize::try_from(out_len).expect("out_len"), "read length");
        words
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
            let resources = Resources::build(&gpu.device, &job);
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
            upload(&gpu.queue, &resources, &job);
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
        pub fn launch(self) -> AfterLaunch<'a> {
            let Armed { gpu, job, sess, resources } = self;
            let sess = sess.send(&());
            let submission = encode(gpu, &resources);
            AfterLaunch { gpu, job, sess, resources, submission }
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
        /// Poll until the submission finishes.
        pub fn wait(self) -> AfterWait<'a> {
            let AfterLaunch { gpu, job, sess, resources, submission } = self;
            let sess = sess.recv(&());
            gpu.device
                .poll(wgpu::PollType::Wait {
                    submission_index: submission,
                    timeout: None,
                })
                .expect("wait for the compute submission");
            AfterWait { gpu, job, sess, resources }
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
        pub fn read(self) -> (AfterRead<'a>, Vec<u32>) {
            let AfterWait { gpu, job, sess, resources } = self;
            let count = u64::from(job.out_len);
            let sess = sess.recv(&count);
            let words = map_read(&gpu.device, &resources.staging);
            (AfterRead { gpu, job, sess, resources }, words)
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

  defp kernels(ks) do
    Enum.map_join(ks, "\n\n", &kernel/1)
  end

  defp kernel(k) do
    args = Enum.map_join(k.sig, ", ", &sig_arg/1)
    ret = if k.out == :scalar, do: "u32", else: "Vec<u32>"
    name = rfn(k.name)
    n_src = n_expr(k)
    early = early_return(k)
    kind = kind_name(k.form)
    entry_inputs = input_vec(k)
    scalars = scalar_vec(k)

    add =
      if k.wgsl_add do
        "Some(include_str!(\"../kernels/#{k.name}_add.wgsl\"))"
      else
        "None"
      end

    finish =
      if k.out == :scalar do
        "    run(gpu, job)[0]"
      else
        "    run(gpu, job)"
      end

    """
    pub fn #{name}(gpu: &Gpu#{if args == "", do: "", else: ", " <> args}) -> #{ret} {
    #{length_asserts(k)}
    #{n_src}
    #{early}
        let job = Job {
            kind: Kind::#{kind},
            shader: include_str!("../kernels/#{k.name}.wgsl"),
            shader_add: #{add},
            n,
            out_len: #{out_len(k)},
            identity: #{k.identity || 0},
            scalars: vec![#{scalars}],
            inputs: vec![#{entry_inputs}],
        };
    #{finish}
    }
    """
  end

  defp sig_arg({:word, name}), do: "#{rfn(name)}: u32"
  defp sig_arg({:vec, name}), do: "#{rfn(name)}: &[u32]"
  defp sig_arg({:nat, name}), do: "#{rfn(name)}: u64"

  defp n_expr(%{dispatch: {:input, name}, name: kname}) do
    "    let n = u32::try_from(#{rfn(name)}.len()).expect(\"#{kname}: length fits in u32\");"
  end

  defp n_expr(%{dispatch: {:nat, name}, name: kname}) do
    "    let n = u32::try_from(#{rfn(name)}).expect(\"#{kname}: length fits in u32\");"
  end

  defp early_return(%{out: :scalar, identity: ident, form: :reduce}) do
    "    if n == 0 {\n        return #{ident};\n    }"
  end

  defp early_return(%{out: :vec}) do
    "    if n == 0 {\n        return Vec::new();\n    }"
  end

  defp early_return(_), do: "    if n == 0 {\n        return Vec::new();\n    }"

  defp out_len(%{form: :reduce}), do: "1"
  defp out_len(_), do: "n"

  defp kind_name(:element), do: "Element"
  defp kind_name(:reduce), do: "Reduce"
  defp kind_name(:scan), do: "Scan"

  defp length_asserts(%{dispatch: {:input, name}, sig: sig, name: kname}) do
    sig
    |> Enum.flat_map(fn
      {:vec, other} when other != name ->
        [
          "    assert_eq!(#{rfn(other)}.len(), #{rfn(name)}.len(), \"#{kname}: input lengths differ\");"
        ]

      _ ->
        []
    end)
    |> Enum.join("\n")
  end

  defp length_asserts(_), do: ""

  defp input_vec(k) do
    Enum.map_join(k.spec.inputs, ", ", fn {name, kind} ->
      src = rfn(name)
      if kind == :u8, do: "#{src}.iter().map(|w| w & 255).collect()", else: "#{src}.to_vec()"
    end)
  end

  defp scalar_vec(k) do
    Enum.map_join(k.scalars, ", ", fn {name, kind} ->
      src = rfn(name)
      if kind == :u8, do: "#{src} & 255", else: src
    end)
  end

  defp last_nonzero(shader) do
    """
    // Test-only. `last nonzero` is associative and not commutative, and the
    // checker has no evidence form for it. This entry exists so a test can
    // run the reduce schedule with that operator. It is not a book kernel.
    const LAST_NONZERO_FOR_TEST: &str = r##"#{shader}"##;

    /// Rightmost nonzero word, through the reduce schedule. Test entry only.
    pub fn last_nonzero_for_test(gpu: &Gpu, xs: &[u32]) -> u32 {
        let n = u32::try_from(xs.len()).expect("last_nonzero_for_test: length fits in u32");
        if n == 0 {
            return 0;
        }
        let job = Job {
            kind: Kind::Reduce,
            shader: LAST_NONZERO_FOR_TEST,
            shader_add: None,
            n,
            out_len: 1,
            identity: 0,
            scalars: Vec::new(),
            inputs: vec![xs.to_vec()],
        };
        run(gpu, job)[0]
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

    if name in @rust_kw, do: name <> "_k", else: name
  end
end
