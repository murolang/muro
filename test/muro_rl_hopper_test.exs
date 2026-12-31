defmodule Muro.RlHopperTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 180_000

  @book_path "examples/rl_hopper.muro"
  @scale 1_099_511_627_776

  @evidence_defs ~w(
    notB-inv xorB-self sNeg-mkS-false mulS-sq-nonneg addS-nonneg mulPosU64S-nonneg
    ctrlCostVec3-nonneg ctrlCostVec3-zero clampUnitS-le-scale
    finishStep-reward-eq stepCont-reward-eq
    finishStep-step-inc stepCont-step-inc
    finishStep-healthy-eq stepCont-healthy-eq
    stepDiscrete-eq-stepCont stepDiscrete-reward-eq stepDiscrete-step-inc stepDiscrete-healthy-eq
    init-is-healthy unhealthy-low-z andB-false-right unhealthy-steep-pitch
    mul-exact-eq div-exact-eq sqrt-exact-eq
    sincos-zero-eq sincos-halfpi-eq
    imp-lim-zero-eq imp-lim-full-eq imp-lim-mid-eq
    ldlt-ident-eq ldlt-coupled-eq fk-init-torso-z-eq fk-init-ankle-z-eq
  )

  # Recorded from Gymnasium 1.4.0 / MuJoCo 4.2.0 Hopper-v5 (seed 0, RNG 2026).
  # Stays healthy for steps 1..24 and becomes unhealthy (rooty <= -0.2) on step 25.
  @cont_init_qpos [
    0.001369616873215,
    1.247697867137639,
    -0.004590264760638,
    -0.004834723644715,
    0.003132702392003,
    0.004127555772777
  ]
  @cont_init_qvel [
    0.001066357757672,
    0.00229496560984,
    0.000436249914654,
    0.004350724237878,
    0.003158535541215,
    -0.004972614998299
  ]
  @cont_steps [
    {
      [-0.642130372649128, 0.279826331430309, -0.06546319771303],
      [
        0.001157602083124,
        1.247419882555274,
        -0.007808081645286,
        -0.008515117163663,
        0.003027572975303,
        0.003779774695955
      ],
      [
        -0.053647289941709,
        -0.072053090419241,
        -0.802339452079515,
        -0.923698812852264,
        -0.025319553917004,
        -0.08214872622626
      ],
      0.973003231617229,
      true
    },
    {
      [-0.258998945783904, -0.290165331380698, 0.58103649170653],
      [
        0.000578162784599,
        1.246472842134694,
        -0.016041059355018,
        -0.017292838946111,
        0.001215154438763,
        0.006565899788212
      ],
      [
        -0.091160959608377,
        -0.165041145894356,
        -1.255379387026919,
        -1.270326591206423,
        -0.427326366992236,
        0.777562155007405
      ],
      0.92708120790613,
      true
    },
    {
      [0.810287673354348, -0.645293616353903, 0.305569605370264],
      [
        -0.000199800517791,
        1.244827673710248,
        -0.023556823454731,
        -0.022381676200695,
        -0.006147630610645,
        0.01465510170275
      ],
      [
        -0.103307429634414,
        -0.246287662784993,
        -0.624380445869048,
        -0.003528525066173,
        -1.412131493333657,
        1.244052886591224
      ],
      0.901588244452648,
      true
    },
    {
      [-0.403394465288861, 0.933924400324781, 0.839700321074556],
      [
        -0.00062259025325,
        1.242397501421322,
        -0.028507753218868,
        -0.025280027695706,
        -0.012430515995933,
        0.029144262964483
      ],
      [
        -0.00258177823603,
        -0.360773900229105,
        -0.613446744248479,
        -0.719942758096874,
        -0.159731076146297,
        2.377034093540761
      ],
      0.945411244558281,
      true
    },
    {
      [0.271741608289303, 0.505464194158173, 0.030307392644704],
      [
        -0.00033338912965,
        1.2391771153546,
        -0.03106085620316,
        -0.029670668496945,
        -0.011118311464946,
        0.048100026050222
      ],
      [
        0.074763810362578,
        -0.444246853826079,
        -0.025565156697802,
        -0.378035062245841,
        0.487170491294289,
        2.361999609806504
      ],
      1.035819884358662,
      true
    },
    {
      [0.65179051675114, -0.103238909199794, -0.322375093372476],
      [
        0.000361497228897,
        1.235358837320646,
        -0.028389857105669,
        -0.028792944489911,
        -0.008004609757763,
        0.065065244981008
      ],
      [
        0.098960548722806,
        -0.51042524560638,
        0.692568517214804,
        0.596222720564561,
        0.291497319882017,
        1.879922782812569
      ],
      1.086321379967448,
      true
    },
    {
      [-0.444201568999682, -0.547333886313193, 0.051633686690497],
      [
        0.000781151814818,
        1.230974670207272,
        -0.026115071665131,
        -0.026380350514008,
        -0.008423734875434,
        0.080533225852423
      ],
      [
        0.00607472879186,
        -0.585492297824146,
        -0.122896803512971,
        0.007553152453864,
        -0.395619458875114,
        1.98687387544248
      ],
      1.05195726778555,
      true
    },
    {
      [-0.138175878631137, 0.326361240945191, -0.974319035266387],
      [
        0.000855534726355,
        1.226078453212116,
        -0.027054798426029,
        -0.027225947985676,
        -0.009468501567095,
        0.090690855321023
      ],
      [
        0.012545755802663,
        -0.638562226944633,
        -0.11187374941926,
        -0.218683055083924,
        0.133642717918155,
        0.55434231575523
      ],
      1.008222962126643,
      true
    },
    {
      [-0.104596196922558, -0.269638397735217, -0.609204800256892],
      [
        0.000755045376467,
        1.220789361056795,
        -0.029017844251132,
        -0.029418244095817,
        -0.009657863473464,
        0.091609228299988
      ],
      [
        -0.033701098486517,
        -0.652484530957853,
        -0.395560813420036,
        -0.331654727566249,
        -0.197748474493268,
        -0.377309035419234
      ],
      0.986984055545364,
      true
    },
    {
      [0.189731742012106, -0.129373688098711, -0.4000169925097],
      [
        0.00053788468445,
        1.215919744894423,
        -0.031804662679724,
        -0.030928807902569,
        -0.01228889856045,
        0.085260067812637
      ],
      [
        -0.021671945291893,
        -0.569366857054419,
        -0.301003162148297,
        -0.045539669859286,
        -0.456158469180059,
        -1.201073983626646
      ],
      0.972642164218509,
      true
    },
    {
      [-0.581167757527561, 0.749248114384359, 0.594924631042865],
      [
        0.000816964467787,
        1.211775624427385,
        -0.035518706586985,
        -0.035259057392917,
        -0.012497564262823,
        0.077366635347297
      ],
      [
        0.092183606483166,
        -0.464746760431496,
        -0.626384102418627,
        -1.03645093367801,
        0.400514988843045,
        -0.776882040771652
      ],
      1.033631908901166,
      true
    },
    {
      [0.213419353369958, -0.309798842665416, 0.893639581959297],
      [
        0.001733350163124,
        1.208498560984579,
        -0.040372650434311,
        -0.042317411112817,
        -0.011993363457581,
        0.074825015965256
      ],
      [
        0.136952657642373,
        -0.35366872953933,
        -0.588150735939596,
        -0.728639314059181,
        -0.273831570891589,
        0.138989553667366
      ],
      1.113608097071454,
      true
    },
    {
      [0.126754749005091, -0.134474520760096, 0.800899198008444],
      [
        0.003062070543013,
        1.206121229938781,
        -0.04496673311004,
        -0.047515608826065,
        -0.015864181547418,
        0.078987119504332
      ],
      [
        0.195237515274536,
        -0.240737588900246,
        -0.560798429735702,
        -0.571201292197554,
        -0.693465232834767,
        0.900577250863705
      ],
      1.165414457797617,
      true
    },
    {
      [-0.361316392196275, 0.391989740267567, -0.37235934547526],
      [
        0.004794302977633,
        1.204506936105841,
        -0.05053586932486,
        -0.054444165983198,
        -0.019443556495237,
        0.082836176505284
      ],
      [
        0.236703674872012,
        -0.168364357825413,
        -0.829779711498162,
        -1.15936236817873,
        -0.198008005104246,
        0.072690188578756
      ],
      1.216106197353606,
      true
    },
    {
      [-0.4768939073764, 0.401681779001711, -0.544216042185285],
      [
        0.006774112024832,
        1.20331357174796,
        -0.058751382707927,
        -0.066698107222792,
        -0.018773404341479,
        0.079422280195618
      ],
      [
        0.257120018290599,
        -0.136081707575946,
        -1.221922800459457,
        -1.902323271427692,
        0.36905414812583,
        -0.914607532994881
      ],
      1.246791183748823,
      true
    },
    {
      [-0.013779354030238, 0.160056906041112, -0.622187270491083],
      [
        0.008885418642385,
        1.202238999957546,
        -0.068368199023419,
        -0.082009337016043,
        -0.014949761147186,
        0.068036793684329
      ],
      [
        0.269608524875333,
        -0.138202604557261,
        -1.18044292416666,
        -1.924604575222858,
        0.590699697110189,
        -1.920441857292366
      ],
      1.263500402110713,
      true
    },
    {
      [0.462481316716889, 0.096966129249261, 0.243006519251875],
      [
        0.011225083136481,
        1.201404172361593,
        -0.075311766251924,
        -0.094729231352581,
        -0.009969467219243,
        0.054361283855643
      ],
      [
        0.309862101494322,
        -0.058129348110572,
        -0.546580305621758,
        -1.253665129007482,
        0.674031759812712,
        -1.443886224738201
      ],
      1.292175718195072,
      true
    },
    {
      [-0.25571136640634, -0.159613480158732, -0.010340644165888],
      [
        0.013419226181635,
        1.201234344217066,
        -0.081115273159864,
        -0.106078589049895,
        -0.004856290825248,
        0.044086519981582
      ],
      [
        0.23904016041075,
        0.010205268762347,
        -0.903465503826481,
        -1.583355378286523,
        0.603564922494572,
        -1.127348618113613
      ],
      1.274176908949444,
      true
    },
    {
      [-0.06005817518766, 0.351278445699246, 0.154355008992398],
      [
        0.015445357432496,
        1.201466878769472,
        -0.08779442224011,
        -0.119227298413215,
        0.001743535813247,
        0.036455552880515
      ],
      [
        0.245942797040621,
        0.044919496769423,
        -0.856329404974734,
        -1.681607438617166,
        0.840731838085843,
        -0.760263203570223
      ],
      1.253115577357973,
      true
    },
    {
      [-0.167458714015067, -0.996395292786362, 0.588062121551008],
      [
        0.016873122180838,
        1.201848450784239,
        -0.097617781202506,
        -0.133119262854223,
        0.003246143723792,
        0.03453987714266
      ],
      [
        0.112080982383039,
        0.04691805809495,
        -1.601761685566092,
        -1.79174162394618,
        -0.467307279803538,
        0.268364105901907
      ],
      1.177103930483614,
      true
    },
    {
      [0.038768442288671, -0.34691067237746, -8.9955177612e-05],
      [
        0.017534912188208,
        1.20225787665355,
        -0.110933170473882,
        -0.146968992532036,
        -0.002078966803209,
        0.037452133668675
      ],
      [
        0.053389111966834,
        0.052987516396543,
        -1.72667893980056,
        -1.67085661669177,
        -0.86354244253331,
        0.460001355082634
      ],
      1.082601900906322,
      true
    },
    {
      [-0.813108133010764, 0.809408145106706, 0.979472335169007],
      [
        0.018364801342457,
        1.202577380033887,
        -0.126817338614527,
        -0.16563984606667,
        -0.004977662605895,
        0.045695132564727
      ],
      [
        0.155841944808141,
        0.032452793252697,
        -2.244831324391212,
        -2.996906706752342,
        0.131831828149362,
        1.587395122665764
      ],
      1.10146049184448,
      true
    },
    {
      [-0.882529564968834, -0.283537562817237, 0.460129155638167],
      [
        0.01934835920374,
        1.202667283712894,
        -0.149665463742281,
        -0.194638254953402,
        -0.005390373681602,
        0.060524714285566
      ],
      [
        0.089982628583609,
        -0.011828969457403,
        -3.468016212902219,
        -4.250852624110094,
        -0.234191146710106,
        2.118548152004396
      ],
      1.121873761837985,
      true
    },
    {
      [-0.371523737564235, 0.134099516728898, -0.16685807536994],
      [
        0.020075129050245,
        1.202409222924508,
        -0.178919495674342,
        -0.230798905178124,
        -0.006499774648418,
        0.075973353267337
      ],
      [
        0.091394705982721,
        -0.055435229148405,
        -3.844798425054736,
        -4.788206550488231,
        -0.042037436039866,
        1.74741442958898
      ],
      1.090662376627789,
      true
    },
    {
      [0.54842431526175, 0.916928801928068, 0.776790852633353],
      [
        0.021668486679064,
        1.202128377301989,
        -0.20497037034827,
        -0.2664608904523,
        -0.003045342007852,
        0.092951461713258
      ],
      [
        0.308550296465969,
        -0.007847465893333,
        -2.668666396451978,
        -4.1305018393045,
        0.898977447109347,
        2.486419858601034
      ],
      0.197424771916315,
      false
    }
  ]

  # Recorded from Gymnasium 1.4.0 / MuJoCo 4.2.0 Hopper-v5 (seed 100, discrete {-1, 0, +1}^3).
  @disc_init_qpos [
    0.00334981630502,
    1.250965540269679,
    -0.002111367583088,
    -0.004570484293058,
    0.004736543951062,
    0.000964717040647
  ]
  @disc_init_qvel [
    0.002902631644187,
    0.004103393812955,
    0.001881544475917,
    -0.003100085266123,
    0.004814789806273,
    -0.002152599499824
  ]
  @disc_steps [
    {
      [1, -1, 1],
      [
        0.003254399678113,
        1.250611680634725,
        0.000234932945,
        0.001287849062365,
        -0.001351987551067,
        0.006928327541113
      ],
      [
        -0.044788056774598,
        -0.092422017546985,
        0.268946328942874,
        1.07654458206624,
        -1.492822693512397,
        1.495455377577491
      ],
      0.985072921636603,
      true
    },
    {
      [1, 1, 1],
      [
        0.003354187930287,
        1.249388495501959,
        0.002726095766915,
        0.007185210314422,
        -0.007988523434725,
        0.024319955603439
      ],
      [
        0.072333025952244,
        -0.212954530215802,
        0.403023665869884,
        0.460107299400667,
        -0.172484215770278,
        2.850275190578244
      ],
      1.009473531521749,
      true
    },
    {
      [0, 0, -1],
      [
        0.003759638913655,
        1.247494669007975,
        0.004564949605942,
        0.009212556232851,
        -0.008921379762586,
        0.04131397513487
      ],
      [
        0.031109862154489,
        -0.260596657956801,
        0.091492845164144,
        0.089235461823636,
        -0.064641324355349,
        1.399583616906682
      ],
      1.049681372920984,
      true
    },
    {
      [0, 0, 1],
      [
        0.004063444803456,
        1.244980718503092,
        0.004681159678694,
        0.009121523052604,
        -0.009664469872038,
        0.058221546616972
      ],
      [
        0.045843143754957,
        -0.367932756198606,
        -0.043555048799826,
        -0.088148282628038,
        -0.122772078953698,
        2.825240748218931
      ],
      1.036975736225103,
      true
    },
    {
      [1, 0, 0],
      [
        0.004422644076353,
        1.2417251000841,
        0.004241494237574,
        0.008313434840238,
        -0.010626951416259,
        0.080741999864477
      ],
      [
        0.044207108787513,
        -0.445983376098574,
        -0.062008963168247,
        -0.108500280451657,
        -0.11830052977949,
        2.804840416597205
      ],
      1.043899909112229,
      true
    },
    {
      [0, 0, 1],
      [
        0.004854162391034,
        1.237727136587363,
        0.003580198381023,
        0.007217686264086,
        -0.011836344478038,
        0.108840992344812
      ],
      [
        0.063969886327237,
        -0.553491603607098,
        -0.09600686270491,
        -0.155559989992069,
        -0.184402438094436,
        4.217970617105224
      ],
      1.05293978933508,
      true
    },
    {
      [-1, -1, 0],
      [
        0.004629956276853,
        1.233044748793488,
        -0.004009536216375,
        0.000604474166969,
        -0.018204001972675,
        0.142808639589867
      ],
      [
        -0.119672956369743,
        -0.61864538314148,
        -1.799189080069526,
        -1.496377996566032,
        -1.406684177372062,
        4.273405435250095
      ],
      0.969974235727345,
      true
    },
    {
      [1, 0, -1],
      [
        0.003892899135958,
        1.228056737375994,
        -0.013700192201781,
        -0.005507289531905,
        -0.029741150306076,
        0.170749537075923
      ],
      [
        -0.053542772316661,
        -0.575822546249194,
        -0.630875687445017,
        -0.03115560605105,
        -1.517128045817332,
        2.622122537977501
      ],
      0.905867857388193,
      true
    },
    {
      [-1, -1, -1],
      [
        0.002630511266996,
        1.223826616962026,
        -0.026105026524305,
        -0.011028907076642,
        -0.046562446560136,
        0.185446269033588
      ],
      [
        -0.265834799985664,
        -0.495867538138529,
        -2.471611648287904,
        -1.344685049273115,
        -2.675082071190678,
        1.075755995841163
      ],
      0.839201516379669,
      true
    },
    {
      [1, 0, -1],
      [
        0.0007415602334,
        1.220084099196857,
        -0.041348447193654,
        -0.015859482202984,
        -0.068340167439796,
        0.187467875822553
      ],
      [
        -0.207831615257549,
        -0.446762208205461,
        -1.33779665035233,
        0.13595508515427,
        -2.764346464966412,
        -0.554579477307494
      ],
      0.761881120800553,
      true
    }
  ]

  # Out-of-range actions (|a_i| > 1): torques clamp to [-1, 1] while control cost uses raw action.
  @oob_action_cases [
    {
      [2.5, -3.0, 1.5],
      [
        0.001268280988213,
        1.247328064241177,
        -0.00210511397714,
        0.001269343228291,
        -0.002984310310851,
        0.010066040084239
      ],
      [
        -0.037883069607719,
        -0.094964549455884,
        0.419121551496342,
        1.271434027257186,
        -1.509943285384521,
        1.490379034618188
      ],
      0.96983301437483,
      0.98433301437483,
      true
    },
    {
      [-1.75, 0.4, 2.25],
      [
        0.001172427599655,
        1.247295129059248,
        -0.009449281519619,
        -0.010696391689516,
        0.00304697532823,
        0.00991659442545
      ],
      [
        -0.050011180263644,
        -0.103505335841983,
        -1.212441028818149,
        -1.468234360493386,
        -0.021090847723207,
        1.450177581554438
      ],
      0.967066340805045,
      0.973191340805045,
      true
    }
  ]

  # Wrapped angles beyond +-pi, +-2*pi, and +-3*pi.
  @wrapped_angle_cases [
    {
      [0.15, 1.35, 3.85, -0.35, -0.4, 0.15],
      [0.5, -0.3, 1.2, -0.8, 0.6, -0.4],
      [0.6, -0.4, 0.8],
      [
        0.154075168284208,
        1.34736446223191,
        3.861731852131963,
        -0.352687748908609,
        -0.397805532711907,
        0.151458478589491
      ],
      [
        0.518704075685087,
        -0.358912836713554,
        1.732382660334441,
        0.126793274048965,
        -0.050659305336547,
        0.763213955350316
      ],
      0.508236035526025,
      false
    },
    {
      [0.15, 0.55, 3.85, -0.35, -0.4, 0.15],
      [0.5, -0.8, 1.2, -0.8, 0.6, -0.4],
      [0.6, -0.4, 0.8],
      [
        0.154075168284208,
        0.54336446223191,
        3.861731852131963,
        -0.352687748908609,
        -0.397805532711907,
        0.151458478589491
      ],
      [
        0.518704075685087,
        -0.858912836713554,
        1.732382660334442,
        0.126793274048966,
        -0.050659305336547,
        0.763213955350316
      ],
      0.508236035526025,
      false
    },
    {
      [-0.2, 1.4, -10.5, -0.3, -0.4, -0.25],
      [-0.4, 0.2, -1.5, 0.9, -0.7, 0.5],
      [-0.7, 0.5, -0.3],
      [
        -0.203276295838585,
        1.401325009950139,
        -10.514326947777535,
        -0.297137314740135,
        -0.40247037500849,
        -0.247851828866386
      ],
      [
        -0.418998126928193,
        0.130999463412653,
        -2.080980003769767,
        -0.183037378314103,
        0.081244157590313,
        0.037651552025566
      ],
      -0.410366979823169,
      false
    },
    {
      [0.0, 1.5, 7.15, -3.2, 0.35, 1.1],
      [0.25, -0.1, 0.8, -1.2, 1.1, 0.2],
      [0.3, -0.8, 0.5],
      [
        0.004558305030272,
        1.494086268775486,
        7.181363352282833,
        -3.172802146218537,
        0.334115606865072,
        1.08187400420415
      ],
      [
        0.804882157759329,
        -1.241078360799871,
        6.318960716958078,
        6.908898085833616,
        -4.29913593344833,
        -4.102730176857519
      ],
      0.568808128784005,
      false
    }
  ]

  # Active capsule-capsule self-collision cases covering all three non-adjacent pairs:
  # (1, 3) torso-leg, (1, 4) torso-foot, and (2, 4) thigh-foot.
  @self_collision_cases [
    {
      "torso_leg",
      [
        0.568570227520953,
        0.519854785215009,
        -2.28532222233347,
        -2.192846511185427,
        -1.909741139164074,
        0.365962526591921
      ],
      [
        0.826590284784875,
        -1.141482021809253,
        3.129936109341048,
        2.464531210959278,
        -3.056090357207395,
        0.23299269239924
      ],
      [-0.696504104046749, 0.156305457278846, -0.498579048522406],
      [
        0.575673790264933,
        0.510225622391951,
        -2.263622110553184,
        -2.176910607644903,
        -1.93299287780214,
        0.364933998567834
      ],
      [
        0.96323835812568,
        -1.21912465905742,
        2.567874851736391,
        1.656354122627705,
        -2.560170620357168,
        -0.489061392633087
      ],
      0.887187212566966,
      false
    },
    {
      "torso_foot",
      [
        -0.229520584303841,
        0.311590726121757,
        -2.324994073798933,
        -0.831610255462231,
        -2.463564693967109,
        0.724114162637832
      ],
      [
        1.002540073467893,
        -6.029434572642604,
        -8.471788371199999,
        -0.065868755832755,
        -10.807515136431345,
        -1.097434113817553
      ],
      [-0.082273660344373, -0.208586011836422, 0.620900928470429],
      [
        -0.221083252554007,
        0.263706779340611,
        -2.391203643218713,
        -0.830904272196496,
        -2.548063728083801,
        0.719399232096547
      ],
      [
        0.799056026854225,
        -5.492459060250425,
        -6.835554200223259,
        0.990584024294057,
        -8.979513657078215,
        0.2366854815262
      ],
      1.054230673686771,
      false
    },
    {
      "thigh_foot",
      [0.0, 1.25, 0.0, 0.0, -2.7, -0.8],
      [0.0, 0.0, 0.0, 0.0, -3.0, 0.0],
      [0.0, -1.0, 0.0],
      [
        0.003638528806646,
        1.250398861105957,
        0.003639423546326,
        -0.002910704578124,
        -2.711410064344862,
        -0.799159007634248
      ],
      [
        0.812048253489949,
        0.077935388376227,
        0.8104348936631,
        -0.648352326186109,
        -0.191034967574972,
        0.18591587248416
      ],
      1.453816100830706,
      true
    }
  ]

  setup_all do
    {:ok, src} = Muro.emit_file(@book_path, RlHopperEmittedTestMod)
    [{mod, _}] = Code.compile_string(src)
    %{mod: mod, src: src}
  end

  test "rl_hopper.muro checks at default fuel with zero axioms, zero holes, and erased evidence",
       %{src: src} do
    assert Muro.check_file(@book_path) == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, parsed} = Muro.Parser.parse(File.read!(@book_path))
    refute Enum.any?(parsed, &(&1[:kind] == :axiom))
    refute has_hole?(parsed)

    for name <- @evidence_defs do
      defn = Enum.find(parsed, &(&1[:name] == name))
      assert %{mode: :evidence, body: body} = defn, "missing evidence #{name}"
      assert body != nil
      refute src =~ "def #{String.replace(name, "-", "_")}"
    end
  end

  test "emitted Elixir matches real MuJoCo 4.2.0 Hopper-v5 on recorded continuous and discrete rollouts",
       %{mod: mod} do
    # 1. Continuous random [-1, 1]^3 rollout (25 steps = 100 RK4 substeps, crosses health boundary)
    s0 = {:hopperState, to_vec6(@cont_init_qpos), to_vec6(@cont_init_qvel), 0}

    {_, max_dq, max_dv, max_dr} =
      @cont_steps
      |> Enum.with_index(1)
      |> Enum.reduce({s0, 0.0, 0.0, 0.0}, fn {{act, q_ref, v_ref, r_ref, h_ref}, step_idx},
                                             {st, mdq, mdv, mdr} ->
        {:hopperStepOut, {:hopperState, q_got, v_got, st_idx} = st_next, r_got, h_got} =
          mod.stepCont(st, to_vec3(act))

        assert st_idx == step_idx
        assert h_got == h_ref
        dq = max_abs_diff(vec6_to_floats(q_got), q_ref)
        dv = max_abs_diff(vec6_to_floats(v_got), v_ref)
        dr = abs(sint_to_float(r_got) - r_ref)
        {st_next, max(mdq, dq), max(mdv, dv), max(mdr, dr)}
      end)

    assert max_dq < 1.0e-8, "25-step continuous max|dq| = #{max_dq}"
    assert max_dv < 1.0e-7, "25-step continuous max|dv| = #{max_dv}"
    assert max_dr < 1.0e-8, "25-step continuous max|dr| = #{max_dr}"

    # 2. Discrete random {-1, 0, +1}^3 rollout (10 steps = 40 RK4 substeps)
    sd0 = {:hopperState, to_vec6(@disc_init_qpos), to_vec6(@disc_init_qvel), 0}

    {_, max_ddq, max_ddv, max_ddr} =
      @disc_steps
      |> Enum.with_index(1)
      |> Enum.reduce({sd0, 0.0, 0.0, 0.0}, fn {{act_i, q_ref, v_ref, r_ref, h_ref}, step_idx},
                                              {st, mdq, mdv, mdr} ->
        {:hopperStepOut, {:hopperState, q_got, v_got, st_idx} = st_next, r_got, h_got} =
          mod.stepDiscrete(st, to_action(act_i))

        assert st_idx == step_idx
        assert h_got == h_ref
        dq = max_abs_diff(vec6_to_floats(q_got), q_ref)
        dv = max_abs_diff(vec6_to_floats(v_got), v_ref)
        dr = abs(sint_to_float(r_got) - r_ref)
        {st_next, max(mdq, dq), max(mdv, dv), max(mdr, dr)}
      end)

    assert max_ddq < 1.0e-8, "10-step discrete max|dq| = #{max_ddq}"
    assert max_ddv < 1.0e-7, "10-step discrete max|dv| = #{max_ddv}"
    assert max_ddr < 1.0e-8, "10-step discrete max|dr| = #{max_ddr}"
  end

  test "physics sanity: free fall, floor contact, joint limits, health boundaries, and reward formula",
       %{mod: mod} do
    # Free fall from rest: RK4 over h = 0.002s drops z by 0.5 * 9.81 * 0.002^2 = 1.962e-5 m
    zero3 = to_vec3([0.0, 0.0, 0.0])
    {:qv6, q1, v1} = mod.substepHopper(mod.initQpos(), mod.v6Zero(), zero3)
    assert_in_delta Enum.at(vec6_to_floats(q1), 1) - 1.25, -0.5 * 9.81 * 0.002 * 0.002, 1.0e-9
    assert_in_delta Enum.at(vec6_to_floats(v1), 1), -9.81 * 0.002, 1.0e-8

    # Ground contact: deep foot penetration (z = 0.8) produces strong upward acceleration
    q_pen = to_vec6([0.0, 0.8, 0.0, 0.0, 0.0, 0.0])
    {:qv6, _q_con, v_con} = mod.substepHopper(q_pen, mod.v6Zero(), zero3)
    assert Enum.at(vec6_to_floats(v_con), 1) > 0.2

    # Joint limit: thigh past upper limit (+0.3 > 0) produces restoring negative velocity
    q_lim = to_vec6([0.0, 1.4, 0.0, 0.3, 0.0, 0.0])
    {:qv6, _q_l, v_l} = mod.substepHopper(q_lim, mod.v6Zero(), zero3)
    assert Enum.at(vec6_to_floats(v_l), 3) < -0.5

    # Exact Gymnasium strict health predicate boundaries: z > 0.7, |rooty| < 0.2, |s[2:]| < 100
    assert mod.isHealthyHopper(mod.initQpos(), mod.v6Zero()) == true
    assert mod.isHealthyHopper(to_vec6([0.0, 0.7, 0.0, 0.0, 0.0, 0.0]), mod.v6Zero()) == false
    assert mod.isHealthyHopper(to_vec6([0.0, 0.7001, 0.0, 0.0, 0.0, 0.0]), mod.v6Zero()) == true
    assert mod.isHealthyHopper(to_vec6([0.0, 1.25, 0.2, 0.0, 0.0, 0.0]), mod.v6Zero()) == false
    assert mod.isHealthyHopper(to_vec6([0.0, 1.25, -0.2, 0.0, 0.0, 0.0]), mod.v6Zero()) == false
    assert mod.isHealthyHopper(to_vec6([0.0, 1.25, 0.1999, 0.0, 0.0, 0.0]), mod.v6Zero()) == true

    assert mod.isHealthyHopper(
             mod.initQpos(),
             to_vec6([100.0, 0.0, 0.0, 0.0, 0.0, 0.0])
           ) == false

    assert mod.isHealthyHopper(
             mod.initQpos(),
             to_vec6([-99.99, 0.0, 0.0, 0.0, 0.0, 0.0])
           ) == true

    # Exact Gymnasium reward formula: (x_after - x_before)/0.008 + healthy - 0.001 * sum(a_i^2)
    act = [0.5, -0.25, 1.0]
    s0 = mod.initHopperState()

    {:hopperStepOut, {:hopperState, q_after, _v_after, 1}, rew, h_flag} =
      mod.stepCont(s0, to_vec3(act))

    assert h_flag == true
    x_after = Enum.at(vec6_to_floats(q_after), 0)
    ctrl_cost = 0.001 * Enum.reduce(act, 0.0, fn a, acc -> acc + a * a end)
    assert_in_delta sint_to_float(rew), x_after / 0.008 + 1.0 - ctrl_cost, 1.0e-9
  end

  test "all three capsule-capsule self-collision pairs match real MuJoCo 4.2.0", %{mod: mod} do
    for {label, qb, vb, act, q_ref, v_ref, r_ref, h_ref} <- @self_collision_cases do
      s0 = {:hopperState, to_vec6(qb), to_vec6(vb), 0}

      {:hopperStepOut, {:hopperState, q_got, v_got, 1}, r_got, h_got} =
        mod.stepCont(s0, to_vec3(act))

      assert h_got == h_ref, "health mismatch on self-collision #{label}"
      assert max_abs_diff(vec6_to_floats(q_got), q_ref) < 1.0e-8, "q mismatch on #{label}"
      assert max_abs_diff(vec6_to_floats(v_got), v_ref) < 1.0e-7, "v mismatch on #{label}"
      assert_in_delta sint_to_float(r_got), r_ref, 1.0e-8
    end
  end

  test "out-of-range continuous actions clamp actuator torque while charging unclamped control cost",
       %{mod: mod} do
    s0 = {:hopperState, to_vec6(@cont_init_qpos), to_vec6(@cont_init_qvel), 0}

    for {act, q_ref, v_ref, r_raw_ref, r_clp_ref, h_ref} <- @oob_action_cases do
      clamped = Enum.map(act, &max(-1.0, min(1.0, &1)))

      {:hopperStepOut, {:hopperState, q_raw, v_raw, 1}, r_raw, h_raw} =
        mod.stepCont(s0, to_vec3(act))

      {:hopperStepOut, {:hopperState, q_clp, v_clp, 1}, r_clp, h_clp} =
        mod.stepCont(s0, to_vec3(clamped))

      assert q_raw == q_clp
      assert v_raw == v_clp
      assert h_raw == h_ref
      assert h_clp == h_ref

      assert max_abs_diff(vec6_to_floats(q_raw), q_ref) < 1.0e-9
      assert max_abs_diff(vec6_to_floats(v_raw), v_ref) < 1.0e-8
      assert_in_delta sint_to_float(r_raw), r_raw_ref, 1.0e-9
      assert_in_delta sint_to_float(r_clp), r_clp_ref, 1.0e-9

      expected_delta =
        -0.001 *
          (Enum.reduce(act, 0.0, fn a, acc -> acc + a * a end) -
             Enum.reduce(clamped, 0.0, fn a, acc -> acc + a * a end))

      assert_in_delta sint_to_float(r_raw) - sint_to_float(r_clp), expected_delta, 1.0e-9
    end
  end

  test "wrapped angles beyond +-pi match real MuJoCo 4.2.0 and preserve 2*pi rooty periodicity",
       %{mod: mod} do
    for th <- [-10.5, -4.2, -3.5, 3.5, 3.85, 7.15, 12.7] do
      {:sinCos, s_got, c_got} = mod.sinCosQ40(to_sint(th))
      assert_in_delta sint_to_float(s_got), :math.sin(th), 1.0e-10
      assert_in_delta sint_to_float(c_got), :math.cos(th), 1.0e-10
    end

    two_pi = 2.0 * :math.pi()

    for {q_before, v_before, act, q_ref, v_ref, r_ref, h_ref} <- @wrapped_angle_cases do
      s0 = {:hopperState, to_vec6(q_before), to_vec6(v_before), 0}

      {:hopperStepOut, {:hopperState, q_got, v_got, 1}, r_got, h_got} =
        mod.stepCont(s0, to_vec3(act))

      q_flts = vec6_to_floats(q_got)
      v_flts = vec6_to_floats(v_got)

      assert h_got == h_ref
      assert max_abs_diff(q_flts, q_ref) < 1.0e-9
      assert max_abs_diff(v_flts, v_ref) < 1.0e-8
      assert_in_delta sint_to_float(r_got), r_ref, 1.0e-9

      # Shifting rooty by multiples of 2*pi shifts only post-step rooty identically.
      rooty = Enum.at(q_before, 2)
      k_wrap = round(rooty / two_pi)
      shift = k_wrap * two_pi
      q_mod = List.replace_at(q_before, 2, rooty - shift)
      s_mod = {:hopperState, to_vec6(q_mod), to_vec6(v_before), 0}

      {:hopperStepOut, {:hopperState, q_mgot, v_mgot, 1}, _r_mgot, _h_mgot} =
        mod.stepCont(s_mod, to_vec3(act))

      q_mflts = vec6_to_floats(q_mgot) |> List.update_at(2, &(&1 + shift))
      v_mflts = vec6_to_floats(v_mgot)

      assert max_abs_diff(q_flts, q_mflts) < 1.0e-9
      assert max_abs_diff(v_flts, v_mflts) < 1.0e-8
    end
  end

  test "emits Python and Go cleanly and WGSL cleanly marks Q40 runs outside the U32/F32 fragment" do
    assert {:ok, closed} = Muro.Load.file(@book_path, [])
    erased = closed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    assert {:ok, py_src, pyi_src} = Muro.Emit.Python.render(erased, "rl_hopper")
    assert byte_size(py_src) > 10_000
    assert byte_size(pyi_src) > 1_000

    assert {:ok, go_src} = Muro.Emit.Go.render(erased, "rl_hopper")
    assert byte_size(go_src) > 10_000

    assert {:ok, wgsl_text} = Muro.emit_wgsl(@book_path)
    assert byte_size(wgsl_text) > 0
    refute wgsl_text =~ "@compute"

    assert {:ok, rs_src} = Muro.Emit.Rust.render(erased, "rl_hopper")
    assert byte_size(rs_src) > 10_000
  end

  test "rl_hopper_numeric.muro and rl_hopper_synth_policy.muro check at default fuel with zero axioms, zero holes, and erased evidence" do
    numeric_path = "examples/rl_hopper_numeric.muro"
    policy_path = "examples/rl_hopper_synth_policy.muro"

    assert Muro.check_file(numeric_path) == :ok
    assert Muro.Check.axiom_lines() == []
    assert Muro.check_file(policy_path) == :ok
    assert Muro.Check.axiom_lines() == []

    # Numeric synthesis selector routes rl_hopper_numeric.muro automatically to Numeric procedure.
    assert {:ok, Muro.Synth.Procedure.Numeric, book} =
             Muro.Synth.Procedure.select_book(numeric_path, Muro.Check.default_fuel())

    assert Muro.Synth.Numeric.Host.q40_numeric_book?(book)

    assert {:ok, pol_parsed} = Muro.Parser.parse(File.read!(policy_path))
    refute Enum.any?(pol_parsed, &(&1[:kind] == :axiom))
    refute has_hole?(pol_parsed)

    {:ok, pol_src} = Muro.emit_file(policy_path, RlHopperPolicyEmittedTestMod)
    [{pmod, _}] = Code.compile_string(pol_src)

    for name <- ~w(
          policy-eq-eval closedLoop-eq-step closedLoop-reward-eq
          closedLoop-healthy-eq closedLoop-step-inc closedLoopSummary-eq
          origin-action-eq
          policy-witness-1-eq policy-witness-2-eq policy-witness-3-eq policy-witness-4-eq
          witness-step1-summary-eq
        ) do
      defn = Enum.find(pol_parsed, &(&1[:name] == name))
      assert %{mode: :evidence, body: body} = defn, "missing evidence #{name}"
      assert body != nil
      refute pol_src =~ "def #{String.replace(name, "-", "_")}"
    end

    for name <- ~w(synthAxis0Prog synthAxis1Prog synthAxis2Prog synthPolicyProg stepWitnessState) do
      assert Enum.any?(pol_parsed, &(&1[:name] == name)), "missing run #{name}"
    end

    # Committed policy book definition names match `HopperCegis.render_policy_book/5`.
    assert {:ok, host} = Muro.Synth.Numeric.Host.open(numeric_path)

    committed_pol =
      {:q40_policy,
       [
         {:branch, {[{0, 1_099_511_627_776}, {4, -274_877_906_944}, {8, -549_755_813_888}], 0},
          {:leaf, 1}, {:leaf, 2}},
         {:branch, {[{1, 1_099_511_627_776}, {7, 1_099_511_627_776}], 0}, {:leaf, 2}, {:leaf, 0}},
         {:branch, {[{0, 893_353_197_568}, {3, 137_438_953_472}], -73_322_994_987}, {:leaf, 0},
          {:leaf, 2}}
       ]}

    elx_witness = Muro.Synth.Numeric.HopperCegis.verify_winner_on_elixir(host, committed_pol, 5)

    rendered_from_host =
      Muro.Synth.Numeric.HopperCegis.render_policy_book(
        host,
        "examples",
        committed_pol,
        %{
          total_steps: 1_193_289,
          wall_ms: 405_310,
          steps_per_sec: 2954,
          considered: 1325,
          cex_count: 8,
          verify_count: 32,
          target_horizon: 1000,
          min_steps: 583,
          mean_steps: 963.28,
          min_return: 1569.39,
          mean_return: 2063.04,
          mean_dx: 8.818,
          origin_act0: elx_witness.origin_act0,
          witness_coords: elx_witness.witness_coords,
          witness_healthy: elx_witness.witness_healthy,
          witness_ret_q40: elx_witness.witness_ret_q40,
          branch_witnesses: elx_witness.branch_witnesses,
          threads: 2
        },
        "mix muro.synth examples/rl_hopper_numeric.muro --on numeric --out examples/rl_hopper_synth_policy.muro"
      )

    assert rendered_from_host == File.read!(policy_path)

    # Emitted deployed policy stays healthy for 100 steps from initHopperState with forward progress.
    s0 = pmod.initHopperState()
    assert pmod.policy(s0) == pmod.evalPolicy(pmod.synthPolicyProg(), s0)

    {s_end, ret_sum, healthy_cnt, acts} =
      Enum.reduce(1..100, {s0, 0.0, 0, MapSet.new()}, fn _, {st, r_acc, h_cnt, seen} ->
        act = pmod.policy(st)
        out = pmod.closedLoopStep(st)
        assert out == pmod.stepDiscrete(st, act)
        {:hopperStepOut, st2, r_s, h_b} = out
        {st2, r_acc + sint_to_float(r_s), h_cnt + if(h_b, do: 1, else: 0), MapSet.put(seen, act)}
      end)

    assert healthy_cnt == 100
    assert ret_sum > 120.0
    {:hopperState, q_end, _v_end, 100} = s_end
    assert Enum.at(vec6_to_floats(q_end), 0) > 0.2
    assert MapSet.size(acts) >= 4
  end

  test "Host.open/2 and Procedure.Numeric.evaluate/2 support Q40 numeric books consistently" do
    numeric_path = "examples/rl_hopper_numeric.muro"
    assert {:ok, host} = Muro.Synth.Numeric.Host.open(numeric_path)
    assert host.mode == :q40
    assert host.num_dims == 11
    assert host.state_dims == 12
    assert host.horizon == 1000
    assert host.init_radius_q40 == 5_497_558_139
    assert host.scale == @scale
    assert host.init_state_name == "initHopperState"
    assert length(host.actions) == 27
    assert length(host.lifting_laws) == 3

    const_pol = {:q40_policy, [{:leaf, 1}, {:leaf, 1}, {:leaf, 1}]}

    assert {:out_of_fuel, %{candidate: ^const_pol}} =
             Muro.Synth.Procedure.Numeric.evaluate(const_pol, %{
               host: host,
               fuel: 0,
               horizon: 3
             })

    assert {:ok, %{agrees: true, certified: false, fuel_left: 0}} =
             Muro.Synth.Procedure.Numeric.evaluate(const_pol, %{
               host: host,
               fuel: 3,
               horizon: 3
             })
  end

  @tag timeout: 180_000
  test "HopperRunner, HopperCegis, and CLI Q40 synth work bounded, support --out/--json, and handle storage errors cleanly" do
    numeric_path = "examples/rl_hopper_numeric.muro"

    # 1. Direct HopperRunner 0-ULP startup and batch evaluation on the numeric book itself.
    assert {:ok, runner} =
             Muro.Synth.Numeric.HopperRunner.start(numeric_path,
               threads: 2,
               verify_elixir: true
             )

    try do
      pol_const = {:q40_policy, [{:leaf, 2}, {:leaf, 1}, {:leaf, 2}]}

      pol_branch =
        {:q40_policy,
         [{:branch, {[{0, @scale}], 0}, {:leaf, 1}, {:leaf, 2}}, {:leaf, 0}, {:leaf, 2}]}

      origin = runner.host.init_coords
      shifted = List.update_at(origin, 1, &(&1 + 1_000_000))

      assert {:ok, batch} =
               Muro.Synth.Numeric.HopperRunner.eval_batch(
                 runner,
                 [pol_const, pol_branch],
                 [origin, shifted],
                 10
               )

      assert batch.steps_executed > 0
      assert length(batch.results) == 2

      for res <- batch.results do
        assert res.min_steps in 0..10
        assert length(res.fail_obs_q40) == 11
        assert length(res.final_coords_q40) == 12
      end
    after
      Muro.Synth.Numeric.HopperRunner.stop(runner)
    end

    # 2. CLI Q40 smoke run writing into a nonexistent nested --out directory with --json.
    dir = tmp_dir("q40_cli")
    nested_out = Path.join([dir, "new_parent", "sub", "hopper_smoke.muro"])
    refute File.exists?(Path.dirname(nested_out))

    assert {:exit, 1, "", report} =
             Muro.CLI.Synth.run(
               [numeric_path, "--on", "numeric", "--out", nested_out, "--json"],
               horizon: 20,
               max_rounds: 1,
               max_ms: 3_000,
               verify_starts: 4
             )

    assert File.regular?(nested_out)
    payload = report |> Enum.join("\n") |> JSON.decode!()
    assert payload["status"] == "policy"
    assert payload["note"] == "homomorphism is not derivable"
    assert payload["certificate"] == nil
    assert is_binary(payload["program"])
    assert payload["considered"] > 0

    # `HopperCegis` already gated `nested_out` on `Muro.check_file/2` at default fuel
    # inside `Path.dirname(nested_out)` before writing it.
    rendered = File.read!(nested_out)
    refute rendered =~ "6319.51"
    assert {:ok, parsed_smoke} = Muro.Parser.parse(rendered)
    refute Enum.any?(parsed_smoke, &(&1[:kind] == :axiom))
    refute has_hole?(parsed_smoke)
    assert Muro.Check.axiom_lines() == []

    # 3. Unwritable --out parent directory returns clean exit 2 instead of File.Error.
    blocker = Path.join(dir, "blocker_file")
    File.write!(blocker, "not a directory")
    unwritable_out = Path.join(blocker, "out.muro")

    assert {:exit, 2, "", err_lines} =
             Muro.CLI.Synth.run(
               [numeric_path, "--on", "numeric", "--out", unwritable_out],
               horizon: 10,
               max_rounds: 0,
               max_depth: 0,
               max_ms: 1_000,
               verify_starts: 2
             )

    assert Enum.join(err_lines, "\n") =~ "could not write"
  end

  @tag timeout: 120_000
  test "Q40 numeric synth is book-driven on a non-Hopper 2D environment and handles unhealthy step-1 witnesses cleanly" do
    dir = tmp_dir("q40_generic")
    mini_book = Path.join(dir, "mini_q40.muro")
    mini_out = Path.join([dir, "out", "mini_policy.muro"])

    File.write!(mini_book, mini_q40_book_source(always_unhealthy?: false))
    assert Muro.check_file(mini_book) == :ok

    assert {:ok, Muro.Synth.Procedure.Numeric, parsed_book} =
             Muro.Synth.Procedure.select_book(mini_book, Muro.Check.default_fuel())

    assert Muro.Synth.Numeric.Host.q40_numeric_book?(parsed_book)
    assert {:ok, host} = Muro.Synth.Numeric.Host.open(mini_book)
    assert host.mode == :q40
    assert host.num_dims == 2
    assert host.state_dims == 2
    assert host.horizon == 8
    assert host.init_state_name == "initState"
    assert host.actions == ["actDec", "actInc"]

    assert {:exit, 1, "", report} =
             Muro.CLI.Synth.run(
               [mini_book, "--on", "numeric", "--out", mini_out, "--json"],
               max_rounds: 1,
               max_ms: 2_000,
               verify_starts: 4
             )

    payload = report |> Enum.join("\n") |> JSON.decode!()
    assert payload["status"] == "policy"
    assert is_binary(payload["program"])
    assert Muro.check_file(mini_out) == :ok
    assert Muro.Check.axiom_lines() == []

    # Direct HopperCegis.run storage-error and max_depth: 0 checks.
    blocker = Path.join(dir, "blocker_file")
    File.write!(blocker, "not a directory")

    assert {:error, :storage, storage_msg} =
             Muro.Synth.Numeric.HopperCegis.run(mini_book,
               anchor: blocker,
               max_rounds: 0,
               max_depth: 0,
               max_ms: 1_000,
               verify_starts: 2
             )

    assert storage_msg =~ "could not write"

    assert {:ok, res_d0} =
             Muro.Synth.Numeric.HopperCegis.run(mini_book,
               anchor: dir,
               max_rounds: 1,
               max_depth: 0,
               max_ms: 2_000,
               verify_starts: 2
             )

    assert res_d0.status == :policy
    assert Muro.Synth.Numeric.HopperRunner.policy_size(res_d0.program) == 0

    # Degenerate environment where step 1 is always unhealthy must not raise MatchError.
    degen_book = Path.join(dir, "degen_q40.muro")
    File.write!(degen_book, mini_q40_book_source(always_unhealthy?: true))
    assert Muro.check_file(degen_book) == :ok

    assert {:ok, degen_res} =
             Muro.Synth.Numeric.HopperCegis.run(degen_book,
               anchor: dir,
               max_rounds: 0,
               max_depth: 0,
               max_ms: 1_000,
               verify_starts: 2
             )

    assert degen_res.status == :policy
    assert degen_res.book =~ "mkStepSummary wfalse"
  end

  @tag timeout: 120_000
  test "HopperCegis enforces max_depth 1 and default 2, prunes safely on verify_starts, and HopperRunner handles empty starts and concurrent compiles" do
    alias Muro.Synth.Numeric.{HopperCegis, HopperRunner}

    # Unit checks for signed 1% return floor and pruning acceptance predicate.
    assert HopperCegis.prune_return_floor(1_000) == 990
    assert HopperCegis.prune_return_floor(0) == 0
    assert HopperCegis.prune_return_floor(-1_000) == -1_010
    assert HopperCegis.prune_return_floor(-50) == -50

    base_tie = %{
      min_steps: 0,
      mean_steps: 4.5,
      min_return_q40: -2 * @scale,
      mean_return_q40: 3 * @scale
    }

    assert HopperCegis.prune_acceptable?(base_tie, base_tie)

    refute HopperCegis.prune_acceptable?(
             %{base_tie | mean_steps: 1.5, mean_return_q40: -@scale},
             base_tie
           )

    refute HopperCegis.prune_acceptable?(
             %{base_tie | mean_return_q40: 2 * @scale},
             base_tie
           )

    assert HopperCegis.prune_acceptable?(
             %{base_tie | min_return_q40: round(-2.01 * @scale)},
             base_tie
           )

    refute HopperCegis.prune_acceptable?(
             %{base_tie | min_return_q40: round(-2.05 * @scale)},
             base_tie
           )

    dir = tmp_dir("q40_depth_prune_runner")
    region_book = Path.join(dir, "region3_q40.muro")
    File.write!(region_book, region3_q40_book_source(negative_reward?: false))
    assert Muro.check_file(region_book) == :ok

    # 1. max_depth: 1 must never produce depth > 1 even across 60 mutation rounds on a 3-region book.
    assert {:ok, res_d1} =
             HopperCegis.run(region_book,
               anchor: dir,
               max_depth: 1,
               max_rounds: 60,
               max_ms: 4_000,
               verify_starts: 12,
               threads: 1
             )

    assert res_d1.status == :policy
    assert HopperRunner.policy_depth(res_d1.program) <= 1

    # 2. Default max_depth (2) must never produce depth > 2 (no depth-3 trees via child deadbands).
    assert {:ok, res_d2} =
             HopperCegis.run(region_book,
               anchor: dir,
               max_rounds: 60,
               max_ms: 4_000,
               verify_starts: 12,
               threads: 1
             )

    assert res_d2.status == :policy
    assert HopperRunner.policy_depth(res_d2.program) <= 2

    # 3. Runner empty starts refusal + concurrent uncached first-compile safety.
    cache_root = Path.join(dir, "isolated_runner_cache")
    pol_leaf = {:q40_policy, [{:leaf, 1}]}

    concurrent_results =
      1..4
      |> Enum.map(fn _ ->
        Task.async(fn ->
          case HopperRunner.start(region_book,
                 threads: 1,
                 verify_elixir: false,
                 cache_root: cache_root
               ) do
            {:ok, r} ->
              try do
                {:ok, ev} = HopperRunner.eval_batch(r, [pol_leaf], [[0]], 4)
                {:ok, r.bin_path, length(ev.results)}
              after
                HopperRunner.stop(r)
              end

            err ->
              err
          end
        end)
      end)
      |> Task.await_many(60_000)

    assert Enum.all?(concurrent_results, &match?({:ok, _, 1}, &1))
    {:ok, bin_path, 1} = hd(concurrent_results)

    # No stray temporary build directories left behind in the cache dir.
    cache_subdir = Path.dirname(bin_path)
    assert File.regular?(bin_path)
    assert File.ls!(cache_subdir) == ["q40_eval"]

    assert {:ok, runner} =
             HopperRunner.start(region_book,
               threads: 1,
               verify_elixir: false,
               cache_root: cache_root
             )

    try do
      # Empty starts returns a clear error instead of panicking in Rust, and the port stays usable.
      assert {:error, empty_msg} = HopperRunner.eval_batch(runner, [pol_leaf], [], 4)
      assert empty_msg =~ "at least one start"

      assert {:ok, after_err} = HopperRunner.eval_batch(runner, [pol_leaf], [[0]], 4)
      assert length(after_err.results) == 1

      # 4. Pruning preserves multi-region trees when min_steps ties at 0 (mean_steps / mean_return matter)
      #    and evaluates against the full verify_starts list.
      thr_lo = round(-0.3 * @scale)
      thr_hi = round(0.3 * @scale)

      pol_region3 =
        {:q40_policy,
         [
           {:branch, {[{0, @scale}], thr_lo}, {:leaf, 2},
            {:branch, {[{0, @scale}], thr_hi}, {:leaf, 1}, {:leaf, 0}}}
         ]}

      # Start [5.0] is always unhealthy at step 1 so min_steps == 0 for every policy,
      # while [-0.5], [0.0], and [0.5] each require a distinct branch of `pol_region3`.
      verify_starts = [
        [round(5.0 * @scale)],
        [round(-0.5 * @scale)],
        [0],
        [round(0.5 * @scale)]
      ]

      {pruned_keep, pruned_res} =
        HopperCegis.prune_policy_with_runner(runner, pol_region3, verify_starts, 4)

      assert pruned_res.min_steps == 0
      assert pruned_res.mean_steps >= 3.0
      assert HopperRunner.policy_depth(pruned_keep) == 2

      # A genuinely redundant branch collapses cleanly.
      pol_redundant =
        {:q40_policy, [{:branch, {[{0, @scale}], 0}, {:leaf, 1}, {:leaf, 1}}]}

      {pruned_red, _} =
        HopperCegis.prune_policy_with_runner(runner, pol_redundant, [[0]], 4)

      assert pruned_red == {:q40_policy, [{:leaf, 1}]}
    after
      HopperRunner.stop(runner)
    end

    # 5. Pruning with negative min_return_q40 simplifies redundant branches cleanly.
    neg_book = Path.join(dir, "region3_neg_q40.muro")
    File.write!(neg_book, region3_q40_book_source(negative_reward?: true))
    assert Muro.check_file(neg_book) == :ok

    assert {:ok, neg_runner} =
             HopperRunner.start(neg_book,
               threads: 1,
               verify_elixir: false,
               cache_root: cache_root
             )

    try do
      pol_redundant_neg =
        {:q40_policy, [{:branch, {[{0, @scale}], 0}, {:leaf, 1}, {:leaf, 1}}]}

      {pruned_neg, neg_res} =
        HopperCegis.prune_policy_with_runner(neg_runner, pol_redundant_neg, [[0]], 4)

      assert neg_res.min_return_q40 < 0
      assert pruned_neg == {:q40_policy, [{:leaf, 1}]}
    after
      HopperRunner.stop(neg_runner)
    end
  end

  defp region3_q40_book_source(negative_reward?: neg_reward?) do
    rew_ok =
      if neg_reward?,
        do: "sInt wtrue (toU64 1099511627776)",
        else: "sInt wfalse (toU64 1099511627776)"

    rew_bad =
      if neg_reward?,
        do: "sInt wtrue (toU64 2199023255552)",
        else: "sZero"

    """
    import "std:word.muro"

    unboxed data SInt : Type where
      sInt : Π (+neg : WBool) → Π (+mg : U64) → SInt

    def SCALE_U : run internal U64 := toU64 1099511627776
    def sZero : run SInt := sInt wfalse (toU64 0)
    def sOne : run SInt := sInt wfalse SCALE_U

    def notB : run Π (a : WBool) → WBool :=
      λ (a : WBool) →
        match a motive (λ _ → WBool)
          | wtrue => wfalse
          | wfalse => wtrue

    def xorB : run Π (a : WBool) → Π (b : WBool) → WBool :=
      λ (a : WBool) → λ (b : WBool) →
        match a motive (λ _ → WBool)
          | wtrue => notB b
          | wfalse => b

    def mkS : run Π (neg : WBool) → Π (+mg : U64) → SInt :=
      λ (neg : WBool) → λ (+mg : U64) →
        match (eqi mg (toU64 0)) motive (λ _ → SInt)
          | wtrue => sInt wfalse (toU64 0)
          | wfalse => sInt neg mg

    def negS : run Π (v : SInt) → SInt :=
      λ (v : SInt) →
        match v motive (λ _ → SInt)
          | sInt neg mg =>
              (match (eqi mg (toU64 0)) motive (λ _ → SInt)
                | wtrue => sInt wfalse (toU64 0)
                | wfalse => sInt (notB neg) mg)

    def isNegS : run Π (v : SInt) → WBool :=
      λ (v : SInt) →
        match v motive (λ _ → WBool)
          | sInt neg mg =>
              (match neg motive (λ _ → WBool)
                | wtrue => notB (eqi mg (toU64 0))
                | wfalse => wfalse)

    def addS : run Π (a : SInt) → Π (b : SInt) → SInt :=
      λ (a : SInt) → λ (b : SInt) →
        match a motive (λ _ → SInt)
          | sInt na ma =>
              (match b motive (λ _ → SInt)
                | sInt nb mb =>
                    (match (xorB na nb) motive (λ _ → SInt)
                      | wtrue =>
                          (match (lei mb ma) motive (λ _ → SInt)
                            | wtrue => mkS na (subi ma mb)
                            | wfalse => mkS nb (subi mb ma))
                      | wfalse => mkS na (addi ma mb)))

    def subS : run Π (a : SInt) → Π (b : SInt) → SInt :=
      λ (a : SInt) → λ (b : SInt) → addS a (negS b)

    def mulS : run Π (+a : SInt) → Π (+b : SInt) → SInt :=
      λ (+a : SInt) → λ (+b : SInt) →
        match a motive (λ _ → SInt)
          | sInt na ma =>
              (match b motive (λ _ → SInt)
                | sInt nb mb =>
                    mkS (xorB na nb) (muli (shri ma 20) (shri mb 20)))

    def ltS : run Π (+a : SInt) → Π (+b : SInt) → WBool :=
      λ (+a : SInt) → λ (+b : SInt) → isNegS (subS a b)

    data Action : Type where
      actDec  : Action
      actZero : Action
      actInc  : Action

    unboxed data RegionState : Type where
      regionState : Π (+p : SInt) → Π (+st : U64) → RegionState

    unboxed data RegionStepOut : Type where
      regionStepOut : Π (+s : RegionState) → Π (+r : SInt) → Π (+h : WBool) → RegionStepOut

    def State : spec Type := RegionState

    def num-dims : run Nat := 1
    def horizon : run Nat := 4
    def init-radius-q40 : run U64 := toU64 1099511627776
    def initState : run RegionState := regionState sZero (toU64 0)

    def stepOutState : run Π (o : RegionStepOut) → RegionState :=
      λ (o : RegionStepOut) → match o motive (λ _ → RegionState) | regionStepOut s _ _ => s

    def stepOutReward : run Π (o : RegionStepOut) → SInt :=
      λ (o : RegionStepOut) → match o motive (λ _ → SInt) | regionStepOut _ r _ => r

    def stepOutHealthy : run Π (o : RegionStepOut) → WBool :=
      λ (o : RegionStepOut) → match o motive (λ _ → WBool) | regionStepOut _ _ h => h

    def obsAt : run Π (+s : RegionState) → Π (d : Nat) → SInt :=
      λ (+s : RegionState) → λ (_ : Nat) →
        match s motive (λ _ → SInt)
          | regionState p _ => p

    def step : run Π (+s : RegionState) → Π (+a : Action) → RegionStepOut :=
      λ (+s : RegionState) → λ (+a : Action) →
        match s motive (λ _ → RegionStepOut)
          | regionState p st =>
              (λ (+ok : WBool) →
                match ok motive (λ _ → RegionStepOut)
                  | wtrue => regionStepOut (regionState p (addi st (toU64 1))) (#{rew_ok}) wtrue
                  | wfalse => regionStepOut (regionState p (addi st (toU64 1))) (#{rew_bad}) wfalse)
              (match (ltS (sInt wfalse (toU64 2199023255552)) p) motive (λ _ → WBool)
                | wtrue => wfalse
                | wfalse =>
                    (match (ltS p (sInt wtrue (toU64 329853488333))) motive (λ _ → WBool)
                      | wtrue =>
                          (match a motive (λ _ → WBool)
                            | actDec => wfalse
                            | actZero => wfalse
                            | actInc => wtrue)
                      | wfalse =>
                          (match (ltS p (sInt wfalse (toU64 329853488333))) motive (λ _ → WBool)
                            | wtrue =>
                                (match a motive (λ _ → WBool)
                                  | actDec => wfalse
                                  | actZero => wtrue
                                  | actInc => wfalse)
                            | wfalse =>
                                (match a motive (λ _ → WBool)
                                  | actDec => wtrue
                                  | actZero => wfalse
                                  | actInc => wfalse))))

    data LinTermList : Type where
      ltnil  : LinTermList
      ltcons : Nat → SInt → LinTermList → LinTermList

    data LinFeat : Type where
      linFeat : LinTermList → SInt → LinFeat

    def evalLinSum : run Π (terms : LinTermList) → Π (+s : RegionState) → SInt :=
      λ (terms : LinTermList) → λ (+s : RegionState) →
        match terms motive (λ _ → SInt)
          | ltnil => sZero
          | ltcons d w rest => addS (mulS w (obsAt s d)) (evalLinSum rest s)

    def evalLinFeat : run Π (f : LinFeat) → Π (+s : RegionState) → WBool :=
      λ (f : LinFeat) → λ (+s : RegionState) →
        match f motive (λ _ → WBool)
          | linFeat terms thr => ltS (evalLinSum terms s) thr

    data AxisProg : Type where
      aLeaf   : Action → AxisProg
      aBranch : LinFeat → AxisProg → AxisProg → AxisProg

    data PolicyProg : Type where
      mkPolicyProg : AxisProg → PolicyProg

    def evalAxis : run Π (p : AxisProg) → Π (+s : RegionState) → Action :=
      λ (p : AxisProg) → λ (+s : RegionState) →
        match p motive (λ _ → Action)
          | aLeaf a => a
          | aBranch f yes no =>
              match (evalLinFeat f s) motive (λ _ → Action)
                | wtrue => evalAxis yes s
                | wfalse => evalAxis no s

    def evalPolicy : run Π (p : PolicyProg) → Π (+s : RegionState) → Action :=
      λ (p : PolicyProg) → λ (+s : RegionState) →
        match p motive (λ _ → Action)
          | mkPolicyProg ax => evalAxis ax s

    def stepWithProg : run Π (p : PolicyProg) → Π (+s : RegionState) → RegionStepOut :=
      λ (p : PolicyProg) → λ (+s : RegionState) →
        step s (evalPolicy p s)
    """
  end

  defp mini_q40_book_source(always_unhealthy?: unhealthy?) do
    health_expr = if unhealthy?, do: "wfalse", else: "lti mag (toU64 2199023255552)"

    """
    import "std:word.muro"

    unboxed data SInt : Type where
      sInt : Π (+neg : WBool) → Π (+mg : U64) → SInt

    def SCALE_U : run internal U64 := toU64 1099511627776
    def sZero : run SInt := sInt wfalse (toU64 0)
    def sOne : run SInt := sInt wfalse SCALE_U

    def notB : run Π (a : WBool) → WBool :=
      λ (a : WBool) →
        match a motive (λ _ → WBool)
          | wtrue => wfalse
          | wfalse => wtrue

    def xorB : run Π (a : WBool) → Π (b : WBool) → WBool :=
      λ (a : WBool) → λ (b : WBool) →
        match a motive (λ _ → WBool)
          | wtrue => notB b
          | wfalse => b

    def mkS : run Π (neg : WBool) → Π (+mg : U64) → SInt :=
      λ (neg : WBool) → λ (+mg : U64) →
        match (eqi mg (toU64 0)) motive (λ _ → SInt)
          | wtrue => sInt wfalse (toU64 0)
          | wfalse => sInt neg mg

    def negS : run Π (v : SInt) → SInt :=
      λ (v : SInt) →
        match v motive (λ _ → SInt)
          | sInt neg mg =>
              (match (eqi mg (toU64 0)) motive (λ _ → SInt)
                | wtrue => sInt wfalse (toU64 0)
                | wfalse => sInt (notB neg) mg)

    def isNegS : run Π (v : SInt) → WBool :=
      λ (v : SInt) →
        match v motive (λ _ → WBool)
          | sInt neg mg =>
              (match neg motive (λ _ → WBool)
                | wtrue => notB (eqi mg (toU64 0))
                | wfalse => wfalse)

    def addS : run Π (a : SInt) → Π (b : SInt) → SInt :=
      λ (a : SInt) → λ (b : SInt) →
        match a motive (λ _ → SInt)
          | sInt na ma =>
              (match b motive (λ _ → SInt)
                | sInt nb mb =>
                    (match (xorB na nb) motive (λ _ → SInt)
                      | wtrue =>
                          (match (lei mb ma) motive (λ _ → SInt)
                            | wtrue => mkS na (subi ma mb)
                            | wfalse => mkS nb (subi mb ma))
                      | wfalse => mkS na (addi ma mb)))

    def subS : run Π (a : SInt) → Π (b : SInt) → SInt :=
      λ (a : SInt) → λ (b : SInt) → addS a (negS b)

    def mulS : run Π (+a : SInt) → Π (+b : SInt) → SInt :=
      λ (+a : SInt) → λ (+b : SInt) →
        match a motive (λ _ → SInt)
          | sInt na ma =>
              (match b motive (λ _ → SInt)
                | sInt nb mb =>
                    mkS (xorB na nb) (muli (shri ma 20) (shri mb 20)))

    def ltS : run Π (+a : SInt) → Π (+b : SInt) → WBool :=
      λ (+a : SInt) → λ (+b : SInt) → isNegS (subS a b)

    data Action : Type where
      actDec : Action
      actInc : Action

    unboxed data MiniState : Type where
      miniState : Π (+p : SInt) → Π (+v : SInt) → Π (+st : U64) → MiniState

    unboxed data MiniStepOut : Type where
      miniStepOut : Π (+s : MiniState) → Π (+r : SInt) → Π (+h : WBool) → MiniStepOut

    def State : spec Type := MiniState

    def num-dims : run Nat := 2
    def horizon : run Nat := 8
    def init-radius-q40 : run U64 := toU64 10995116277
    def initState : run MiniState := miniState sZero sZero (toU64 0)

    def stepOutState : run Π (o : MiniStepOut) → MiniState :=
      λ (o : MiniStepOut) → match o motive (λ _ → MiniState) | miniStepOut s _ _ => s

    def stepOutReward : run Π (o : MiniStepOut) → SInt :=
      λ (o : MiniStepOut) → match o motive (λ _ → SInt) | miniStepOut _ r _ => r

    def stepOutHealthy : run Π (o : MiniStepOut) → WBool :=
      λ (o : MiniStepOut) → match o motive (λ _ → WBool) | miniStepOut _ _ h => h

    def obsAt : run Π (+s : MiniState) → Π (d : Nat) → SInt :=
      λ (+s : MiniState) → λ (d : Nat) →
        match s motive (λ _ → SInt)
          | miniState p v _ =>
              match d motive (λ _ → SInt)
                | 0 => p
                | suc _ => v

    def step : run Π (+s : MiniState) → Π (+a : Action) → MiniStepOut :=
      λ (+s : MiniState) → λ (+a : Action) →
        match s motive (λ _ → MiniStepOut)
          | miniState p v st =>
              (λ (+dv : SInt) →
                (λ (+v2 : SInt) →
                  (λ (+p2 : SInt) →
                    match p2 motive (λ _ → MiniStepOut)
                      | sInt _ mag =>
                          miniStepOut (miniState p2 v2 (addi st (toU64 1))) sOne (#{health_expr}))
                  (addS p v2))
                (addS v dv))
              (match a motive (λ _ → SInt)
                | actDec => sInt wtrue (toU64 109951162777)
                | actInc => sInt wfalse (toU64 109951162777))

    data LinTermList : Type where
      ltnil  : LinTermList
      ltcons : Nat → SInt → LinTermList → LinTermList

    data LinFeat : Type where
      linFeat : LinTermList → SInt → LinFeat

    def evalLinSum : run Π (terms : LinTermList) → Π (+s : MiniState) → SInt :=
      λ (terms : LinTermList) → λ (+s : MiniState) →
        match terms motive (λ _ → SInt)
          | ltnil => sZero
          | ltcons d w rest => addS (mulS w (obsAt s d)) (evalLinSum rest s)

    def evalLinFeat : run Π (f : LinFeat) → Π (+s : MiniState) → WBool :=
      λ (f : LinFeat) → λ (+s : MiniState) →
        match f motive (λ _ → WBool)
          | linFeat terms thr => ltS (evalLinSum terms s) thr

    data AxisProg : Type where
      aLeaf   : Action → AxisProg
      aBranch : LinFeat → AxisProg → AxisProg → AxisProg

    data PolicyProg : Type where
      mkPolicyProg : AxisProg → PolicyProg

    def evalAxis : run Π (p : AxisProg) → Π (+s : MiniState) → Action :=
      λ (p : AxisProg) → λ (+s : MiniState) →
        match p motive (λ _ → Action)
          | aLeaf a => a
          | aBranch f yes no =>
              match (evalLinFeat f s) motive (λ _ → Action)
                | wtrue => evalAxis yes s
                | wfalse => evalAxis no s

    def evalPolicy : run Π (p : PolicyProg) → Π (+s : MiniState) → Action :=
      λ (p : PolicyProg) → λ (+s : MiniState) →
        match p motive (λ _ → Action)
          | mkPolicyProg ax => evalAxis ax s

    def stepWithProg : run Π (p : PolicyProg) → Π (+s : MiniState) → MiniStepOut :=
      λ (p : PolicyProg) → λ (+s : MiniState) →
        step s (evalPolicy p s)
    """
  end

  defp tmp_dir(prefix) do
    dir =
      Path.join(
        System.tmp_dir!(),
        "muro_#{prefix}_#{System.unique_integer([:positive])}_#{System.system_time(:nanosecond)}"
      )

    File.rm_rf!(dir)
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp to_sint(x) do
    k = round(x * @scale)
    if k < 0, do: {:sInt, true, -k}, else: {:sInt, false, k}
  end

  defp sint_to_float({:sInt, false, m}), do: m / @scale
  defp sint_to_float({:sInt, true, m}), do: -m / @scale

  defp to_vec6(xs), do: List.to_tuple([:vec6 | Enum.map(xs, &to_sint/1)])
  defp to_vec3(xs), do: List.to_tuple([:vec3 | Enum.map(xs, &to_sint/1)])

  defp to_torque(-1), do: :tNeg
  defp to_torque(0), do: :tZero
  defp to_torque(1), do: :tPos

  defp to_action(xs), do: List.to_tuple([:mkAct | Enum.map(xs, &to_torque/1)])

  defp vec6_to_floats(v) do
    v |> Tuple.to_list() |> tl() |> Enum.map(&sint_to_float/1)
  end

  defp max_abs_diff(a, b) do
    Enum.zip(a, b) |> Enum.map(fn {x, y} -> abs(x - y) end) |> Enum.max()
  end

  defp has_hole?(:hole), do: true
  defp has_hole?(list) when is_list(list), do: Enum.any?(list, &has_hole?/1)
  defp has_hole?(tuple) when is_tuple(tuple), do: tuple |> Tuple.to_list() |> has_hole?()
  defp has_hole?(map) when is_map(map), do: map |> Map.values() |> has_hole?()
  defp has_hole?(_), do: false
end
