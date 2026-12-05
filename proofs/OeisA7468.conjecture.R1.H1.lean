import OMAReductions.R_OeisA7468_conjecture_R1

/-! The first 5,050 primes are packed in 16-bit entries. Above 223 and below
224 squared, testing coprimality with 223 factorial decides primality.
Lean verifies the pack and the intervening composites with that test, then
computes the prime block sums through index 100. -/

namespace OMA.PrimeBlocks
-- Each group stores its first prime and packs the differences from it.
private def packed : ℕ → ℕ × ℕ
  | 0 => (2, 0x4d53148d1945d134350b414ff3e4ef3b4e738ce1374d1314c32fcbd2ccb12aca52849b25493224872047d1bc6b1a46518c5f15c5113447114410ec390cc2d0a42708c1d06c150440f02c090140300400)
  | 1 => (313, 0x6598c6117a5c96c5a15c569545394a5213e4c9304b1264811e4611242102400fa3d0ea390d2340c42f8ba2c8ae2989a25894240882087e1e0761b06a180581504c118420f0360b828090220601201000)
  | 2 => (727, 0x6d1aa6a192631865f9785c96e5b1685595053944509384c930499244791a43908400fa3d0f0388dc358d2328c02e0b42809c26896220842087e1c0661906017854148460f02e0a822078180400c01800)
  | 3 => (1171, 0x701ba6d9b46b9aa671986418c6117e5e9745a160551485093e4f1384d92c4811a4611443106409003f0ee390d2328c42f89c25894220842087e1e0761c06c1a858138420f03a0d02e0a81e0581002800)
  | 4 => (1621, 0x7f1ec7a9de751d2739cc701ba6c1a266196631865f97a5e1745b9665814a521384d9244791843102400fc3e8f63c0e2348ca2f8b42a0a62889c228841f8781c066190581384c120300b82a0901001800)
  | 5 => (2131, 0x83a047d9ea799de739cc701aa691a267198641865d15a559505213c4d9324911e4610c419023f0fa3d8f0388dc360d2340ca2d0b2298a2270962388a220781c06c1a85a1484c12030078160300a01800)
  | 6 => (2659, 0x7f1f8779ce731c26b9a869198649865f97a5b16858156551384d9304a9264610c408fa3d0ee390dc328c6300b82c8ae280902388a210821d86c1785a148481183c0d8340c0280881e070180480c01000)
  | 7 => (3169, 0x7d9ea769d4739c6701bc6d9a86799c649866117a5d1725b1685995c5594a5092c4a92649120461083d0ee378dc330ca300be2c8ae288a0268962408a210821985a160541483c0d0300a0220581203000)
  | 8 => (3673, 0x86a107e1e6791e0749cc721c66d9aa691a2659906017a5e1625715a5514e529484f1264490e409003e8f63d0ee3a8d8340cc2f8b42c8ae28096250821f0781a860178581083c0d82e0901c0601201000)
  | 9 => (4217, 0x85a04801fa7e1e6769ce721be6e1b26c1aa699a4651825f1765b95e5614c529324b92c4a1224510a420f63c0ea398e0338cc300b42b89c2488c2107a1e06e14048108380d82c0a824068180380c00800)
  | 10 => (4759, 0x89a2086a0a822027d9de769d8751c26d9ae6919c6618a611685895c55954521424f92c49118421063f0fa3d0f03a8e4358d2340c6300b82c8ae2b0a025890208761c0661203a0d82a0a0220781c06000)
  | 11 => (5323, 0x83a08811f87c9ea791de751cc721aa691a26798a6117a5c96e5a15a5414e529485113e4f12c431023e8f63c0ea340cc318c42e0b42c8a02709a2507e1e0761c86c1805e16854130461003a0701802800)
  | 12 => (5851, 0x8420a811fe7f1f67b1e6779d8749cc709c06d1aa691a2671966317a5c96e5a1605715a509384b12446918439063e8f03b8e4378d8328c4300ba2c8a027088208661604c120340b81e070120400a01800)
  | 13 => (6389, 0x91a428f23a8c22e8420a819fe7b9e2781da751c46f1b86d9b26799464988619765d15c5614a5013a4e12e4b12247110439083e0e6368d2300bc2d8b42b8a42889e230841985c150500f83c0982002000)
  | 14 => (6977, 0x922468f23a8d2308a2228721282a007f9f87d1e2781da721b86c9a0621765d164589585314a501324510e429043f0f23b0ea398d8348c82d8ae26096240841f866170501083e0c82a090180500e01800)
  | 15 => (7573, 0x9323e89a2086a1082204809fc7c1e6781d26f1b66d1a46197a5e16c5a1625694e521364c9304b1264610c400fa3d0dc360ba2e0b42a09a258902087e1d8721b0641804c118420c022078120400a01000)
  | 16 => (8167, 0x8d22888a1c8520e82a027f9f67c1e0769ce731c86e9b06b99e6598c5e1745c9685895a5392c4991845108419003f0de370d2328c42e8a2258902087e1f0781a8661804c11842100360d02a0600c01000)
  | 17 => (8737, 0x8fa2c88a20872087e1f67a9e4761d2739c26f1b46a1a467990631865d16e5894a509384c930491144490e421063a8e8388d6330c4300ba270962087e1f0701986417854148461082e0a8180400a01000)
  | 18 => (9319, 0x86a14822027f9f27b1e4761d4739c2701ae6a1a4679926417a5c96859956529444e1364c12c4991a430e8390dc358ca300b22b0a0268942408e1e0761c8701986417854138480e834078180581201000)
  | 19 => (9859, 0x9625694a3e8ea38872147f9f2791de769d8739c66f1ba6b99e671986418a611805b160539424f9364c12c4911a461123f0f43c0ea3a0dc348d0328b42c896250721b05a14848118400c02a0701803000)
  | 20 => (10463, 0x9c26c9825e952529223487212832047f9ee799dc769be6e1ac6a9a46518e63186601765c1505193e4d1224510e429043e0f6390e0330c8308bc2c0a8290962408a2187e1a060110420c8260901803800)
  | 21 => (11093, 0x9fa729c26097a54932488d21c8420c7e1f47b9e6729c86c9aa669946398c6197a5d962579585293e4c92c48914411023b0e4380da338c22e8b42a0a427896248781a0541404e110420e0260681805000)
  | 22 => (11743, 0x9122e88a1a85a0e821fe7f1f27c1e4751cc719a46899e659905e1725b96c59962529484c92c4a926431083d0ee390e2360d2318c42f8b82d0a62809a2407c1e060168581504e118400e82e0a02408800)
  | 23 => (12329, 0x90a3a8d230832007d1ee7b1e0759ce711b26b19e66988601765c1685594a5113e4e1344891c46910410fe3e0f0380da350d2318bc2d8ae2a0a227896240801e86c1a05c150501203e0c8300b01203800)
  | 24 => (12911, 0x932408da2e8a222872127f9fa7d1e8799d6721ac6a9a468192639825f164571525293e4d13245110429043f0f83c0ec360d2318c02f0b62608a2107e1e8621805c168481103e0e0300a81e0300801800)
  | 25 => (13513, 0x9da528fa3a8e22e8821a822047c9f0799e4719c2691a26619062986611725b96c5a15a5213e4f12647914430fa3d8f43b8d8348d0318c42e0b42c8ae2a0a6270881e0721a8641504e100360a01802800)
  | 26 => (14149, 0x972569424c91a3e8e23489a16821fc7e1ea791e0779d86f1ba6799c661926418a611805c9625514a4e12c4a9204691243906408fc3c0ee370c6300b22b8ac26890210661905e1203a0c01c0600a01000)
  | 27 => (14759, 0x8f23a8c22a8921c84a1081a007f9f87d1e2769d4729b86c9ac679926197c5e9745a95c5594c5113e4e92e49910408fe380d2318c02f0b42a8a422884200781b86c17054120440f836098180500c02000)
  | 28 => (15349, 0x8ea348ba288721a852107f9da751cc719c06e9b66a1a267190619846017e5e94e529424f9384b12a499244610e408fc3a8e8370d2328c02c8a2250901f0761c0661785a138400d02a0881c0600c02800)
  | 29 => (15923, 0xaa28aa127e9da7097a548ea348ba2a84a10831fe7e1f27b9e8729be6e1b66a9a06698c5e95e5614a519344c92c4990e42908410da360cc2f0b42b8a829096248902308a2186e1504e110320c02403800)
  | 30 => (16607, 0x9c25a9625492246902308a212811fe7d1ec799d66f9b86c9aa699a4679946097c5d97459150529445013a4a12646914441083b0e0378d8330b427098230861e86017056150420d8320b02a0681803000)
  | 31 => (17239, 0x9c26496256932388a2268820a7f9fc7c9ea769d46f1ba6b9a468984601725a166559545394a4e12c4610e408fc3e8f43b8e8390d2330c02d0b22889a258942408a1e0701985e160521383c0d83404800)
  | 32 => (17881, 0x8ba2888a14822047c9ea799d8731c06c1ae6a9a466196611785d1725815c559505293e4d92c4810c418fc3e8f63c0ee360d0310b42c8a8298a2280841b06a190601684e1303a0c02a0a01e0701602800)
  | 33 => (18443, 0xb92e2b42caaeab8a9a849fa7c9da72982529323a8da2e86212811f8771da759d4721aa6818c5a162579585293a4c92c48114439023e0ec390da308ae258902306e188601404e1283c0c8260480e02000)
  | 34 => (19207, 0x92a3a8b22888a20852087f9f67b1ea781da71992631865e1725b16056950539444b1264691443908419003e8f03a8e2378dc360d6348c42e0b42b8ac2987e1c066178521083c0d02a078180300601000)
  | 35 => (19801, 0x9424c8e22e8b22888a1c8520e829f0799d4731c06c1ae689905f9785d1685715a559485093c4e1324b120439063e8f6390de370d2310c02f8b22b0a2280942207e1d870168581083c0d02a0a01203000)
  | 36 => (20399, 0xa52789c26c9aa669925a922468d2308921c84a0a7e1f47c9e8781da729c266998619765d1685895e57158531404f9344991a420f23c0e4350c8308a426096240861e86e1b0541404e0b02a0800c02000)
  | 37 => (21061, 0x9624c92a2c8a2268721a8420e811fc7d9f27c1d4739cc721ba6d9b06b9aa691965d166569545414a5093e4f11e46106409003f0de360d02e8a628096210821f8761b066180581484e0f02e0a01c01800)
  | 38 => (21673, 0x97a5c9625692a3e8b208811f2799e4781da731c8709b66d1a4689966418a6197a5b96c599625514a5113e4c12043908400ee370d0318be2e8b22a0a6250902087e1c8641785413842100360a01c02800)
  | 39 => (22283, 0xa528e9fa709aa52932429023a85a10831f87d1ee799d4729c86f1b66c9aa6819e6618c609705a164589525414a489204710a411023e0e4368c8318ba2a8a4278961f8721b062158541083c0601402000)
  | 40 => (22961, 0x9e26c97a5a96254932429023a89218801f2799d6721b6669986317a5d16e5a15e5414c5293e4d122428f83c8f03b0e4350ce318b62a89c2287e1e06e198621805c1404e110420f0380c82a0800c00800)
  | 41 => (23599, 0x86a1682a027f9fc7e1f27b1e4779d8739c26f1ae6a1a4661926297e5e9745994a4f9384d92c4992046112439023a8e8390dc358ca2f8ae2a0a2268942408e1e05a1604e12046100220781c0600a01000)
  | 42 => (24151, 0xbd2e2b5ac4af2b8aca9ea4a88a0a769a26495a468ba228721483a087f1e0761cc6e9a46418c5f9785b9665714a5093e491204390c419003c0e4378dc340ba2c8a62086418058138480d02e0781c04800)
  | 43 => (24917, 0xa5a94a12709b25e8aa2888a1c86212829fa7b9ec769c8709b86c1aa6999462186609805615052946501384b910428fe3f0f63b0e6348cc320c22d0aa2708c1e0741c8601203e0f0360c8240680600800)
  | 44 => (25583, 0x9b25e96252932428ea2e862128420c811f4759ca6f9b66c9a46819e639825c1685915e57150529404c9224710a421023b0da360d22f0b42c0a427896218781b860168541283c0e0320981a0501201800)
  | 45 => (26209, 0x9da709925c9423e8e2268420a822027f1f87d9ec7a9e4779da761cc6d9b06a1a26117e5b1605714a4c12448118438fa3c0e4378d6340c62f8b82c8a22508a208701b064160540e8360d02a0a01c04800)
  | 46 => (26849, 0xacaa8a9a949fa789da609624c91a428c22e89206801e8781c26c9b06b1a666994621865a95c5594a49916411023f8f2390e0368d4348c22d8a828890228841b86819862138480d82c0a8200780e03000)
  | 47 => (27541, 0xa026e98a468ea388ba2c88a1c842047f9ea799de731c86e9aa6919c659926417a5e168581564d9324791a4510c419023f0fa3b8e8388de348d0328c6310c02809c25894210701a85a130460a82802800)
  | 48 => (28183, 0x98a5e932408ea3888a1c84208809f8799e0779da749cc701bc6d9b46a1a46799863186611785b96c599625394a4f13649918421003e8f6390e2370d2330a8298881f87c1c86a190601782e0901c04800)
  | 49 => (28807, 0x9f2769ba689725294246912408b21c8520e821f87c1ea781ce6f1b46a19e64990629805d16e5a15a5514a511424f126439003f0e2370d8358d2328ac2688e1f8781c866178481003c0d0240780a01800)
  | 50 => (29453, 0xb62ccb12aeab2a8a6a94a428aa127e9f26a97a52902308ba18849fa7b9da751d06b1aa6919e6698e6017c5b95e541344c92c4810e420e6368d8348bc2d0b027892218801e0741c8541384a0c01e05000)
  | 51 => (30187, 0xa829aa628ea32829da6e9a25292a408ea1c83a08811fe7d9ea791da739c8709bc659865d1725b9605594a509364c93046918418f43c0d8330ca2d0a0268882107e1e06a15052120420d8240601002800)
  | 52 => (30869, 0xa2284a0a6c99260962108320a819fe7a1d4741ca711c26d9986498e619805f17a5c16a5895e511404e9384d1224711a4590e3f8fc378d4348c8308b62a8a4258901c86c19850120440f82a0600c00800)
  | 53 => (31531, 0xaaaa0a5292a32829d26498a4c92a388ba2888a1a8521083a087c9f0779d8731c26e9b06a9785a160559484f93c4790c418f03b8dc348c6310c02f8a8270882107e1d8701804c118340a8240400c02800)
  | 54 => (32233, 0x95a3a8e2348b22688a1a811e6791e0769cc719a4679906117a5e1725895a55150529484c12c4a91243908408f63a8d2340c42f8b42c8a825090228882087e1e06c1785a1604c118421001c0601201000)
  | 55 => (32833, 0xa1a7c9d27094a449023a8ba2083a08812027f9f27c1e4779d4721c6679865e9725b9665715a5213e4f11e46112408fa3c0ee370d8330c42f8b4298a026896228881f06c1a8641504e130360900a01800)
  | 56 => (33487, 0xa3a82a027c8fa3a8a222882147f9e0769c6709bc6d1a865992601785c96c55954511424d9304791a4610e421063f0ea388d8300a02689623888210821f8721c0661905e168521303c0b82a0881001800)
  | 57 => (34147, 0x98a58942468fa2c88a1c8520e821f87d9e4749cc721bc6e9b46498c619745b96c5896055150511424d92446912400ea378dc358cc2f8b42b0a62709a258881f8781c8701a85411842100240600c02800)
  | 58 => (34759, 0xacab0a9a98a5288a0a7a9ba5c94a448e2348ba288520a821fc7c9ec751ce6e99c6418a6197e5c9665815c5514a511424d92c4992443108378cc328be2d0a02688a1f0761c05a160541483c0c01601000)
  | 59 => (35461, 0xaf2b2a929ea22869f26e9925e962408b22889a2286a1482a047f1f67a9d8739c26d9b468998649865e9785c95c55954541364a9244790e430d83489c23888210821c06c1484c120461083c0c02e07800)
  | 60 => (36187, 0x9ba5e9725894a509123e8ca2885a0e829fe7e1f07a9e4749c8709ba6919c6418c601785d16c58956551504d9324911e46918439083d8ca310ba2989c268841f8781c06a16852130400d82a0781601000)
  | 61 => (36821, 0xa829ca5a829ca6c96a4c9022e8921e8721881a047d1ec7a1e6721c46c1a66498c5f17a5c168579524f92e4a114428f03b0e4368c8318c02d8b0278981f87a1b86c1986217050138420e0320901a03000)
  | 62 => (37501, 0xae2b0aaaa4a6a8ca226a992468e22888a1a7f9f07b1ea799d2739c870996631845e9725a1605694a4e1364a91a460f6360c6300be2889c2508e210761a85a1604e120461083c0c02e0901c0400a01800)
  | 63 => (38201, 0xa829aa528a9fa789b25a93a468da2488a188420a801fe7e9f27b1dc759d4711c26d9ac66998649885c16e5a1645592c411023f0f83d8e6300b02a896210801f8781d06618856140480f0260901e04800)
  | 64 => (38891, 0xa2a769b26a992608ea308a224842067e9ec789e0771d4711c26c1aa6999a649685795c55952541464f9344b1224410e428f83c8e4378d8350ce318bc270982588420066158501103e0a8200781a03000)
  | 65 => (39551, 0xa5a829fa729aa6496a5890a408f2308921e862007a1e6781ce729b66c1ac691926097a57950531464f9384c9284892045914438f83c0e4368d2318b62c0a827898200781d06c14048110380781203000)
  | 66 => (40231, 0xb3ac4afab8a829aa32889f26e9aa6898a569424c91a3a8b21c85210821fc779d4749ce661966317a5b9685815a521384b12a4811443106400fc3c0e4328c6310c0270821f8781c03a0d02e0580a01800)
  | 67 => (40961, 0xa2a88a0a7c9e26a9324690a308ba2888a12819fa7b1e2711c26d9ac6a9a4631865f174549404d12e4a11a4410e429043f0f23c0e4378da360c82f0b62d0aa270981e0741805a1584e0f8380c82003000)
  | 68 => (41617, 0x98a5e97250912408ea348ca288720a809e4761d2721c66f1aa659926418c5f96e5b160559545414a511364991e46114439063d8ea3a0e2310c02e0a026890238781c066118400d02a0881e0600a01000)
  | 69 => (42239, 0x96a5893a468ba2a89216842007e1f27a1e0759d0739ca709bc6d9ac6699464974579525314a4f926439043f0f83a8e4380de368d4330c6308aa2a0a427898230861e06e1885c150440f0360b02a04800)
  | 70 => (42853, 0xbd2f2ba2e2b5ad4b42b2ac298a1a7a9d25c95a4c8fa2e89a228821a779d4749cc6d9ae68998601725895c541444c92a461083e8f0358d2318c42e0a6280962207e1c86c1905a1504c118300b80a01800)
  | 71 => (43613, 0xa428ea2a849f26094a4e932408da2e88a06811fe7e9f27a1dc769ca6f9b86b1a067998651805e9765a1645795c5494a5012c459143f8f02f0b42c0ae2a8a8290922306c1a062138380c0260901403800)
  | 72 => (44273, 0xacaaeaa29aa3a849f26c99a5e94a428ea3688a18832047e1f47c9e0751c86d9ac6a99e669805e9765c1685795c5613a4c9224510e42104408f63a8e4380da348b42c0901d06e1b0621504e0500801800)
  | 73 => (44971, 0xb5ad0b0abeae2b0a7a94a0a749aa6895a4a91a3a8ca288520e821fe751ce721ba6c1a2659865d1725b9665715a541424f9364912045106388dc348d02f8a8298a027096250701a85a1482a0901003000)
  | 74 => (45707, 0xb92deb72c0ad2a2a12829da6c96a5894a3c8da348aa1282a007b1e0771da741be6e1b26a98c621826016e58958559404e91a441083f0f63c8ec2e8b42889c248861f8781d0721b8480f0380c82c07800)
  | 75 => (46451, 0xad2aea9aa0a7294a0a7c9825e9624e8da22879fa789d4709b66a9a0669925f17a5c16e5a1645013e4c92c4a114440fc3c0ec398e4350c6300bc2d8a82588c2287a1d06c188480f0380c0260681401800)
  | 76 => (47147, 0xa528aa12789da5494a4e8ea368d22a8a216801fe7e9ec789dc739c46f1b2699a0631825f1765b9685895e561384991c4410e410f23c0ea360ce330c02a8a2270962488c2107a1a05a1283c0a80e00800)
  | 77 => (47809, 0xb3acaac2aaa9aa0a7a98a3a809d25c962569323e8ca20852107e1f67a9d8739c26d9ae671846017a5c962571424e1364b11a439083c0dc358d02b0a82809a2388a2087c1b066178480f0300881c02800)
  | 78 => (48533, 0x93a4c922408ea248620c7f9f87d1f2799dc759ca721b86919e5d96457952541465113a4892047114428fe3e0f63a8e4380da320c624890230801d072168561383c0e0260780801800)
  | _ => (0, 0)

private def lookup (i : ℕ) : ℕ :=
  let (anchor, offsets) := packed (i / 64)
  anchor + (offsets >>> (10 * (i % 64))) % 1024

private def factorial223 : ℕ := 249873185435436430377698987059663362395086628984728391823112288166942630559511819124255704981537449930570629002821280463185334406128048989132838398791636205678208673855202473444935869602342296488442348182529563060454306401874514103425982529680729837954985416328663177512069858595443931833472658803081894351725778122546461871134622081830651613340173985723024483556319497604300800000000000000000000000000000000000000000000000000000

private theorem factorial223_eq : factorial223 = Nat.factorial 223 := by decide +kernel

private def fastPrime (n : ℕ) : Bool :=
  if n ≤ 223 then decide n.Prime else n.gcd factorial223 == 1

private theorem fastPrime_iff {n : ℕ} (hn : n < 50176) : fastPrime n = true ↔ n.Prime := by
  by_cases hs : n ≤ 223
  · simp [fastPrime, hs]
  · rw [fastPrime, if_neg hs, beq_iff_eq, factorial223_eq]
    change n.Coprime (Nat.factorial 223) ↔ n.Prime
    rw [Nat.coprime_factorial_iff (by omega : n ≠ 1)]
    constructor
    · intro h
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (n := n) (by omega) hnp
      have hfac : 224 ≤ n.minFac := by omega
      have hlarge := Nat.mul_le_mul hfac hfac
      rw [pow_two] at hsq
      omega
    · intro hp
      rw [hp.minFac_eq]
      omega

private def adjacent (i : ℕ) : Bool :=
  let a := lookup i
  let b := lookup (i+1)
  decide (a < b ∧ b < 50176) && fastPrime b &&
    (List.range (b-a-1)).all (fun j => !fastPrime (a+1+j))

private def Good (l r : ℕ) : Prop := ∀ i, l ≤ i → i < r → adjacent i = true

private theorem batch {l r : ℕ}
    (h : (List.range (r-l)).all (fun j => adjacent (l+j)) = true) : Good l r := by
  intro i hl hr
  have hi := List.all_eq_true.mp h (i-l) (List.mem_range.mpr (by omega))
  rwa [show l+(i-l)=i by omega] at hi

private theorem join {l m r : ℕ} (ha : Good l m) (hb : Good m r) : Good l r := by
  intro i hl hr
  rcases lt_or_ge i m with hi|hi
  · exact ha i hl hi
  · exact hb i hi hr

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c0 : Good 0 64 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c64 : Good 64 128 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c128 : Good 128 192 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c192 : Good 192 256 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c256 : Good 256 320 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c320 : Good 320 384 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c384 : Good 384 448 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c448 : Good 448 512 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c512 : Good 512 576 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c576 : Good 576 640 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c640 : Good 640 704 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c704 : Good 704 768 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c768 : Good 768 832 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c832 : Good 832 896 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c896 : Good 896 960 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c960 : Good 960 1024 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c1024 : Good 1024 1088 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c1088 : Good 1088 1152 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c1152 : Good 1152 1216 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c1216 : Good 1216 1280 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c1280 : Good 1280 1344 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c1344 : Good 1344 1408 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c1408 : Good 1408 1472 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c1472 : Good 1472 1536 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c1536 : Good 1536 1600 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c1600 : Good 1600 1664 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c1664 : Good 1664 1728 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c1728 : Good 1728 1792 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c1792 : Good 1792 1856 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c1856 : Good 1856 1920 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c1920 : Good 1920 1984 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c1984 : Good 1984 2048 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c2048 : Good 2048 2112 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c2112 : Good 2112 2176 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c2176 : Good 2176 2240 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c2240 : Good 2240 2304 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c2304 : Good 2304 2368 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c2368 : Good 2368 2432 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c2432 : Good 2432 2496 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c2496 : Good 2496 2560 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c2560 : Good 2560 2624 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c2624 : Good 2624 2688 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c2688 : Good 2688 2752 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c2752 : Good 2752 2816 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c2816 : Good 2816 2880 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c2880 : Good 2880 2944 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c2944 : Good 2944 3008 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c3008 : Good 3008 3072 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c3072 : Good 3072 3136 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c3136 : Good 3136 3200 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c3200 : Good 3200 3264 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c3264 : Good 3264 3328 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c3328 : Good 3328 3392 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c3392 : Good 3392 3456 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c3456 : Good 3456 3520 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c3520 : Good 3520 3584 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c3584 : Good 3584 3648 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c3648 : Good 3648 3712 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c3712 : Good 3712 3776 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c3776 : Good 3776 3840 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c3840 : Good 3840 3904 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c3904 : Good 3904 3968 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c3968 : Good 3968 4032 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c4032 : Good 4032 4096 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c4096 : Good 4096 4160 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c4160 : Good 4160 4224 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c4224 : Good 4224 4288 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c4288 : Good 4288 4352 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c4352 : Good 4352 4416 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c4416 : Good 4416 4480 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c4480 : Good 4480 4544 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c4544 : Good 4544 4608 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c4608 : Good 4608 4672 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c4672 : Good 4672 4736 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c4736 : Good 4736 4800 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c4800 : Good 4800 4864 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c4864 : Good 4864 4928 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c4928 : Good 4928 4992 := batch (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem c4992 : Good 4992 5049 := batch (by decide +kernel)
private theorem allGood : Good 0 5049 := (join (join (join (join (join (join (join c0 c64) (join c128 c192)) (join (join c256 c320) (join c384 c448))) (join (join (join c512 c576) (join c640 c704)) (join (join c768 c832) (join c896 c960)))) (join (join (join (join c1024 c1088) (join c1152 c1216)) (join (join c1280 c1344) (join c1408 c1472))) (join (join (join c1536 c1600) (join c1664 c1728)) (join (join c1792 c1856) (join c1920 c1984))))) (join (join (join (join (join c2048 c2112) (join c2176 c2240)) (join (join c2304 c2368) (join c2432 c2496))) (join (join (join c2560 c2624) (join c2688 c2752)) (join (join c2816 c2880) (join c2944 c3008)))) (join (join (join (join c3072 c3136) (join c3200 c3264)) (join (join c3328 c3392) (join c3456 c3520))) (join (join (join c3584 c3648) (join c3712 c3776)) (join (join c3840 c3904) (join c3968 c4032)))))) (join (join (join (join c4096 c4160) (join c4224 c4288)) (join (join c4352 c4416) (join c4480 c4544))) (join (join (join c4608 c4672) (join c4736 c4800)) (join (join c4864 c4928) c4992))))

private theorem correct (i : ℕ) (hi : i < 5050) : i.nth Nat.Prime = lookup i := by
  induction i with
  | zero => rw [Nat.nth_prime_zero_eq_two]; decide
  | succ i ih =>
    have h := allGood i (Nat.zero_le _) (by omega)
    obtain ⟨⟨⟨hlt, hbound⟩, hprime⟩, hs⟩ := (show
        ((lookup i < lookup (i+1) ∧ lookup (i+1) < 50176) ∧
          fastPrime (lookup (i+1)) = true) ∧
        (List.range (lookup (i+1) - lookup i - 1)).all
          (fun j => !fastPrime (lookup i + 1 + j)) = true by
      simpa only [adjacent, Bool.and_eq_true, decide_eq_true_eq] using h)
    have hp := (fastPrime_iff hbound).1 hprime
    have hi' := ih (by omega)
    have hinc : i.nth Nat.Prime < (i+1).nth Nat.Prime :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    rw [hi'] at hinc
    apply le_antisymm
    · by_contra! hlt'
      exact hlt.not_ge (hi' ▸ Nat.le_nth_of_lt_nth_succ hlt' hp)
    · by_contra! hlt'
      let q := (i+1).nth Nat.Prime
      have hq : q.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
      have hpast : lookup i < q := hinc
      have hbefore : q < lookup (i+1) := hlt'
      have eq : lookup i + 1 + (q - lookup i - 1) = q := by omega
      have mem : q - lookup i - 1 < lookup (i+1) - lookup i - 1 := by omega
      have hx := List.all_eq_true.mp hs _ (List.mem_range.mpr mem)
      have hqbound : q < 50176 := hbefore.trans hbound
      have hfast : fastPrime q = true := (fastPrime_iff hqbound).2 hq
      simp [eq, hfast] at hx

private def blockSum (n : ℕ) : ℕ :=
  ((List.range n).map fun i => lookup (n*(n-1)/2+i)).sum

private theorem block_eq (n : ℕ) (hn : n ≤ 100) : OeisA7468.a n = blockSum n := by
  have hrange : (List.range n).toFinset = Finset.range n := by ext; simp
  unfold blockSum
  rw [← List.sum_toFinset _ List.nodup_range, hrange]
  apply Finset.sum_congr rfl
  intro i hi
  have him := Finset.mem_range.mp hi
  have hb := Nat.mul_le_mul hn (show n-1 ≤ 99 by omega)
  exact correct _ (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem square_check : ∀ n : Fin 101, 0 < n.val →
    (blockSum n.val).sqrt ^ 2 = blockSum n.val → n.val = 38 := by decide +kernel
end OMA.PrimeBlocks

theorem OMA.solution : OMA.R_OeisA7468_conjecture_R1.H1 := by
  intro n hn hN hsq
  rw [OMA.PrimeBlocks.block_eq n hN] at hsq
  apply OMA.PrimeBlocks.square_check ⟨n,by omega⟩ hn
  obtain ⟨k,hk⟩ := hsq
  rw [hk]
  simp [pow_two]
