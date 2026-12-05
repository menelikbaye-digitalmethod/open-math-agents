import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-! Finite 3-adic contribution bounds for the odd binary-exponent branch of
Erdős 1052. A prime r>3 can divide only one successor q+1 of a simple prime.
The physical balance and uniqueness use @adammcarter’s kernel identities
and @cole-dexter’s registered #47528 branch.
The three-adic balance was identified in desk note #274022 by @defvs.
-- uses note #274022
Each candidate donor q=6i+5 has either a proper factor certificate or an
assigned slot. A shared slot certifies a prime r>3 dividing q+1. A unique
slot names q directly. Every divisibility and valuation bound is checked below. -/
namespace OddThreeDonors

set_option maxRecDepth 45000 in
set_option maxHeartbeats 16000000 in
/-- The table applies to any collection with source uniqueness for primes above 3. -/
theorem bounded_donors (wide : Bool) (P : Finset ℕ)
    (hp : ∀ q∈P, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≤(if wide then 41602 else 10000))
    (hu : ∀ r, r.Prime → 3<r → ∀ x∈P, ∀ y∈P, r∣x+1 → r∣y+1 → x=y) :
    ∑ q∈P, (q+1).factorization 3 ≤ (if wide then 800 else 303) := by
  -- Each table is encoded least-significant entry first, with
  -- 20 bits per label, four per capacity, and twelve per classification.
  -- Codes below 468 select a label. Other codes encode a proper factor plus 468.
  let unpack (xs : ℕ) (bits i : ℕ) : ℕ :=
    (xs >>> (bits*i)) % (2^bits)

  let labels : ℕ := 0x14500143801435c14338142e414290142841410413fc013f6613ee813ea613e9413e1013ca813c1813bd613b0a13a7a139a81397e1392a13924138401383413804137e0137bc1378c136f0136181358e1343e133e4133c0132d61327c131c81316e130fc12fa612f2e12e7a12d5a12d5412cb812c4612c0412bc812bb012b8c12b1412ac012a9c12a4e12a4812a24129f41293a1291c128f8128801286e12826127f012718126a6126341259e12508124e4124361240c123dc12340122921228612238121f0121961213c120c411fb611f2611f0e11ecc11d2811cec11cce11c9811c5c11c5011bf611b8a11b8411b2411b0611a7c11a7611a5811a041183c1176411710116b01169e1159011536115181149a113a411368112fc1129c1125a1121e110fe110f8110b610fb410fa810f7810e8210e6410e4010d9210d1410c4810c0610b1c10abc10900108ca108c4108be108a010828107ce10708105fa105f4105a0105581040e103fc103d8102941021c100b4100900ff7c0ff460ff400fe740fda80fda20fcd00fcac0fc1c0fba40fb4a0fad80fa540fa240fa000f98e0f8980f8800f7ea0f7c00f76c0f7480f6ee0f6b80f5e00f5ce0f51a0f4f60f4f00f4660f3700f2800f1f00f0880f0640f0100f0040efd40eed80ee8a0ee660ed340ecc80ecbc0eb9c0eb900ea640ea460e8300e6c80e68c0e62c0e5660e5000e4ac0e4160e3980e1c40e1640e1400e08c0e0380df420def40dd860dd2c0dc7e0dc240dc1e0dc060db4c0d9660d9540d9300d8580d8400d81c0d7140d6f00d63c0d6240d5c40d4f80d3000d2dc0d25e0d2040d1aa0d1500cfd00ce8c0ce800ce6e0cd3c0ca540ca480ca180c9580c9460c8fe0c64c0c5b60c5260c4ae0c46c0c4000c3dc0c2b00c21a0c1660bdc40bd820bcb00ba820b9e60b9e00b98c0b92c0b8480b7100b4f40b3ec0b3980af3c0ad5c0aca20abd00a7020a64e0a5e20a50a0a4320a4020a3420a2ee0a2ca0a2b80a2b20a29a0a2940a28e0a28800d7900d4f00cf700cbb00c9d00c9100abd009eb009850092b008dd0085900823007e10076d006fd006bb006ad0064d006410063d0062f0062b0061f0060d00607005f3005e7005db005d1005cb005b3005ad005990052f0051b005170051500509004ff004cf004b1004a3004810046300455004490043f0041b00409003fb003f5003f1003d1003b9003970038b003730035b003470033d00337003290030500301002f9002dd002cf002c5002bd002b3002a5002a1002950028d002870028100269002650025f0025900257002510024b00241002390022d002230021d0020b00209001eb001e7001d3001cd001c9001c1001bb001b7001b1001af001a5001a300191001850017f0017b001750016f00167001610015d0015b0014b0013d0013900137001250011b00119001150010f0010d0010700101000fb000f1000ef000e9000e5000e3000df000d3000c7000c5000c1000bf000b3000ad000a7000a30009d00097000950008b00089000830007f000710006d0006b00067000650006100059000530004f0004900047000430003d0003b000350002f0002b00029000250001f0001d0001700013000110000d0000b0000700005

  let smallCaps : ℕ := 0x11121171111111311111111117214125343113231121100000000000000000010011011100101010110010011111101101110111011011011101100111111111111011222112121222221211111201011021112121221222222121232221122233221132323332231333434245455

  let wideCaps : ℕ := 0x211121111111111111111111211112211111111111111111122111123121111111121111112111111111111211211121212111111111112111111212113111111111112111111111111111112116111111211212111111111111211112111111111211221111211111115111111211111111111811111111111111211121171111111311111111117214125343113231121111111111112121212122121112122222221112222212221122221212112212222232233232123322122122231223322321222222231322232333332333133342342334124232231424433443433453454434535436646565

  let codes : ℕ := 0x1d31df1d90001db2991e11d900005b21d1db1d90000020842031d91db1e11e72451d91df0011db1f11d91e51eb2270011d90001df0af0021d91fd1db00f09f1d92170141df1db1d923923b2112711d91db2691f11df1d91e10011db0751d92031d222d0011d90000021d11e11d92231db1eb1d01d91df1e50011db1d921d1e128900a1d91db1df1cf0021d90001f91db1e51d91eb2571df2871d91ff1ce21b1cd1d90001db1e11df1d91e52771e71db1d91f30ae1fd1eb1d91db0020060a51d90000011db1f91d91df1e70021e11d920f00b2090391d90001db25f1ff1d90001e10011db1d91e722d1df21d1d91db2350031fd1d926b1e51db1df1d91f90051cc1f11d900023f1e121b1d90001db1f31e51d90000040011db1d91df1ff1eb1e71d91db0060832271d91e51df1db1e11d92692031f90011d927100a1df1f31d91eb1db1e52931d90000440011db1d92531cb27b0051d91db1e72572231d92110011db1eb1d90001ca1e10011d91df2170022091d91e71db2392031d91e11df23b1db1d91f11eb1c901f1d91db0031df1e11d90000011db1c81d91f31c71ff1df1d90001e128723f1d91e51db0371e71d90000020011db1d90002110ad1c61d91db2091e50731d90001f31db00c1d90001df2232171d900026b20f1f11d91e11db1df0051d90001e71fd1db1d91eb0032811df1d91db1e51f306d1d90000011db0181d91e71e11f10011d90000722531e51d91df1db2111c51d923b0052451db1d90001df2711f31d91db0581e10041d90001eb1db0131d92170071c41e71d91e10091e51df1d923f1db1f91c31d90000030011db1d90002991e70061d91db1ff20900f1d91df1e11db2411d900000a0ac2111d90001df1eb22d1d925f1db1c20311d91f30361df1db1d920f0101e11e51d91db2032771df1d91eb0011db0031d91e11c12350011d91e500200a0041d92091db21b1e11d91df1f926b1db1d92230171e525d1d91db1df0ab1e71d90000011db09d1d90001c01df2031d90001eb1f11bf1d90001db1e71df1d90000aa1e11db1d92811e51be1bd1d91db00222d2091d91e11e71db0061d91df1f12411e51d90000030151e11d92271db1fd21b1d91e70131eb1db1d91e51e11df0041d91db1bc09b1bb1d91f10011db1df1d92391ba1e50011d91eb27b1b900e1d90001db1e11b81d90000090011db1d91df1b71f91ff1d91db2172031eb1d91f31df1db2451d90001e51e71e11d900021d1df2951d92931db1b609a1d92771e10011db1d925d1e720f2271d91db1f300326b1d90001ff1db0341d91e506a0052231d91df2411e10061d90001db1f11b51d92871df1e51db1d91e12351f32171d91db1f91df0401d91fd2391db1e11d90001b42111df1d90001f10981e71d90001db2090081d91eb1e50011db1d90002710030551d91db0a31e71f91d922d0011db1e51d91f11df1e11eb1d900024500625f1d90001db1df0031d91e123f0011db1d92170691b31df1d91db1eb0051e11d91e70011db27b1d920f0021b22531d90001e11fd1b11d91df1db21d2351d900021b25d1db1d91ff1df02e1f11d91db2572390071d90001e51db1e71d90000081eb2771d92031f323b1df1d91e11db1b01e51d90000041e71db1d90002230071e11d91db2931af1ff1d91df0011db0041d90001e11f30011d90001df0460021d90001db1e51eb1d921d0071df1db1d91e707d1ae0271d91db00a1e11df1d90002091db1f31d90001eb1ad2711d91e100225f0951d92111db06e20f1d91df2810011db1d90001ac07c1e71d91db1df2271e51d92231e11db22d1d90000451df1f91d923b0121e70671d91e51db1eb1df1d90000062571db1d90000941e10051d91db1e71e51f11d90001fd1db0031d91df21120f0011d91f92030051ab1d91e71db0041e11d926b0081ff1db1d923f1f31df1eb1d91db1e10061aa1d90000011db1df1d90000091fd0011d922700d1f91e51d92691db0081e71d90001f11e11db1d91df21d0021a91d91db20f2110031d91e11df1db0021d900000e03e23b1d900025f1df1e11d91f11db2531f31d92091e72891db1d92711e11eb2871d91db0060040911d92030011db1ff1d91e71a81a70011d91df1e50022571d91eb1db1e12231d920f1df0011db1d921b00a23f1e51d91db0041df1a61d92450011db1eb1d900022d0061df1d91e51ff2030041d90001db1a51f91d92391e127b1db1d91fd1eb1e51a41d91db26b1f107a1d90000011db1a31d90001df1a20011d90001e71e11a11d90001db1df0061d91f92090011db1d91e11e52231df1d91db1fd21d1a01d90002271db1e11d90000022171e51d925f00419f08f1d91df1db00219e1d91f12351f91db1d91e51df1ff0021d91db19d19c1e71d90002031db19b1d92110311e12451d900019a0191df1d90001db1e70031d91e10630011db1d900000221b2891d91db2412871e11d91df1e71db06c1d90001e51991f11d90001df1982031d90001db2811971d91e700c1df1db1d91f31f90260061d91db21100e1df1d90000011db1961d91e519526b1ff1d90000021eb2351d91e11db0a11941d91df1f31e51db1d92032531931e11d91db1df0132691d91eb2171db21d1d92091e11df0011d922320f23906b1d90001db1f31df1d91fd1e52111db1d91f11e72271921d91db0021e10221d92410011db1e51d91df0040020011d91e11eb1911f31d90001db00b0021d91e50030011db1d90001fd1df22d1d91db1901f92171d920f1e11db1df1d923521d06a0011d90000520031e71d90001db03b0071d900018f1eb1db1d91df0061e10091d91db0401e723f1d90001df1db0021d91e12091f12391d91eb18e1df2531d92811db18d1e11d90000040011db1d900020306203f1d91db1e10051eb1d91e51f11db1fd1d91ff27b26925f1d91df18c22d0511d90001db1e518b1d90001df1e11db1d900018a0082231d91db0781df0031d91e10011db1e71d900000b25d1df1d90000030a91e11d90001db1892271d90000021e71db1d90001e12171f31d91db21b1eb1e51d923f0011db0051d91f91df2090011d900018821d1871d91e51db1df1f11d91eb1ff0011db1d91e718602d1df1d91db22d1e523b1d92530011db1851d90000021f91e11d900000f1f10101d91df1db0021841d91f31e10011db1d92091df2031e71d91db1e521b1831d90000011db0091d92871f125f0011d90000071e11df1d921d1db04f1821d90000670011db1d91e120f1fd0051d91db1e702a27b1d91df0011db1e11d90000201eb2091d90001df1e50021d91e71db00d2771d90002171df1db1d90000240031811d91db23b0041df1d90000011db0081d92450121e11f31d91ff1e52411f91d920f1db1801e71d91df17f2531db1d900020908d1e51d91db1df17e1e11d90000011db2111d90001eb1df0011d91e51e10660041d91f91db1f11df1d92231e70011db1d900003a1e52031d91db23904d0061d91f30011db2571d91df25f0020011d91fd1f10040031d91e11db1eb0021d900021d2271db1d92691e51df1e11d91db1f317d01a1d900025d1db1df1d91eb1e117c1e51d900028117b2451d92171db00308b1d900017a0011db1d91df08a1e71eb1d91db1791e11781d921b1df1db0021d90002771e50011d91e11e71df1771d90001db20322d1d92111f91fd1db1d900009f2391f11d91db1761750071d92271e11db0271d92711e51ff0011d91df0052171741d90001db20f1731d90001df1f11db1d90000041e11fd1d91db0061df1e71d923521b1db2231d91e11721711df1d90002111700111d91eb1db1e71e11d92412451e51db1d91f916f21d2091d91db1e100225d1d90001e71db1eb1d90001df0030011d91f11f30a82271d90001db1df03d1d91e71e51e11db1d90001eb1f91df1d91db2530380031d91e10011db1e51d91fd0021f323f1d90002092231e11d91df1db27b2031d91e50740011db1d923b1df2350021d91db1ff16e1f11d90000011db1f31d90002171e70011d90001fd03c1df1d90001db1e100a1d925722d2711db1d91eb1e71f12111d91db1f900716d1d91df1e51db21b1d90000030051e11d91e71df16c1eb1d90001db1fd1e51d90001e11df1db1d900000526b16b1d91db16a0031df1d91e51eb1db2171d90000182032691d923f0021e11e71d91f11db1e52531d91df0080011db1d91e11f30580061d91db1df1e70021d91f90011db1e11d922d1691df20f1d90000611eb0051d90001db0081df1d91ff1681f31db1d90001670032411d91db0020051e51d91e721d1db1f11d91df0a71e10011d92112571660081d91e51db2771f31d91e100b0011db1d90000711df1ff1d91db2031e51e11d91fd0011db1df1d921b09d00a0011d90001e123f2091d90001db2271651d900023b1e71db1d91df1f125d1641d91db1e52170481d90001df1db26b1d92531e709c2031d91f31631df1e51d91e11db26905e1d91f120f1eb1db1d91e70031621e11d91db2092410041d90000011db1611d90001e10201f91d91df2391e51601d90001db0030101d92031df0011db1d900009a2111e71d91db05d1df1eb1d90000011db2351d900003421d1df1d91e11e51e72231d90001db1ff1fd1d90001eb0011db1d900015f15e1e51d91db1e72031f31d90001e11db15d1d92771df21b0011d91e50a61f90041d91e71db1df2111d90002710011db1d91ff2171e11df1d91db1f11eb0121d90002411db0031d91e10022392271d921d15c00415b1d91df1db0021e11d91eb15a2231db1d91f11df22d0021d91db1e10701ff1d90000011db0281d90000960031e51d90000040061df1d92091db23b0051d90001e71e11db1d91e50021592571d91db1eb1580031d91df1fd1db1571d91e71ff1e50011d90001df0081e11d90001db1f31f91d90002271df1db1d90001e100401c1d91db2231561df1d921125f1db2391d92411e51eb1e71d900022d20f1f31d90001db1e11551d91df25d2351db1d90002451e72771d91db1df0940021d90001f11db2711d91e50031df1e11d92031e70321fd1d923b1db1541df1d90001e11e51db1d926b2110051531d91db0020030931d926920f1db0831d91df1eb0020011d921b0051e10141d90001db2170021d90001e52031db1d91e100a1df0921d91db0081521e71d90001f31db1df1d900000400f0011d900009101f1511d90001db1e71f11d91e50060011db1d91df1f90020371d91db00b1f30051d925f1df1db1ff1d91eb0541e10011d900021b1df23b1d90001db20925d1d91e10430011db1d900000d06d1eb1d91db1fd0061e11d90001e51db00a1d90001f10532111d91df1e10020901d90001db1501e51d92711df21d1db1d900014f14e14d1d91db08f1df14c1d91e526b1db0041d90002351e71df1d925721721b2411d91e11db1e514b1d91f30020011db1d92271e71eb1e11d91db0061f914a1d90000011db20f1d90001df2451fd1d91e723b04200e1d91eb1db1df2091d900008e23f1db1d921d0051ff1df1d91db1491e11e51d92030011db1eb1d90000020062171d91e10a41f31e71d91df1db1f10041d90000030011db1d92111df20f0021d91db06b1e52351d91ff1e11db2271d90001481471f31d90001f12031df1d90001db2410061d91fd1460011db1d90000021e121d1d91db1e50051451d91df2571db1f91d91e10060341ff1d90001df26b1e51d92451db22d1e11d900002f1df1db1d91eb1fd04000d1d91db1e100c1df1d91f30011db1e71d91f92230030011d92530021e51eb1d90001db0061441d91df1431e11db1d92350081421f11d91db1df1fd25f1d91e11eb1db0051d920f1e71df0011d90001e525d1e11d921b1db00b1df1d90002411f11db1d91e71e11f31e51d91db0020500331d900022d1db1fd1d91df00523b0011d91e51411eb2031d92231db1e10021d92090070011db1d900023f1df1e71d91db1401ff2111d91eb0011db1df1d900000301b1e11d91f11f91e70681d90001db2352391d90001e10011db1d91df1e52690051d91db1e725300b1d90001df1db2091d91ff0a20091e51d90001eb1df1f91d91e71db02020f1d922d13f0011db1d91e102c13e0041d91db21725f1f11d90000011db1e11d923b0081e50011d91df1f30021ff1d91f91db21b1e71d90001df1eb1db1d90000061f123f1d91db2451df03e1d90000011db13d1d90001e51e11df1d91eb00913c13b1d92111db1f92571d91e11e70011db1d90000041fd2171d91db0030021e11d90000011db1f31d91e51df0540011d90001e113a0091d91f11db1df21b1d92271eb1e51db1d900020307a1df1d91db20f08a1fd1d90002691db23b1d90002110041e71d90001391380031d91df1db0020641d90001e52091db1d92171df1e71e11d91db25f1eb0891d90002351db1e51d90001e122321d1d92391e71371df1d90001db0031361d91e50080011db1d90001f30050881d91db0111e12271d91df0011db00b1d92090301351eb1d91e11df0060021d92031db0080791d90000031df1db1d91f91f11340a11d91db1eb02b1df1d90001e11db0131d90002531330011d900021d0030081d90001db1e71e51d91df0040011db1d90001321e12351d91db1df23f0021d91e51e71db0031d91e12391df0011d92692272451311d90001db1e51df1d91e71301fd1db1d90001ff12f03b1d91db1e102f20f1d90000011db25d1d91df2090021f11d91f312e00c0071d90001db0181eb1d900021b1e11db1d922301e1df1fd1d91db1f90871e51d91e10011db1df1d90001eb1e70011d90000030611e11d91e51db12d0041d923512c20f1db1d91df1e10022531d91db1f11e51f91d90001df1db0021d921100a1ff0011d91e712b1df0601d90001db1e112a1d924500621b1db1d91f10050772031d91db1e51291f31d91f90011db1281d91eb0032091e11d91df20f0021e51d91ff1db0861271d90001df0011db1d900005e1261eb1d91db2111df0041d925d0011db02a1d92032410a01df1d922d1fd1e11f11d90001db02c0071d921d0020011db1d91e125705d1251d91db1240022391d91e723f1db1e11d90001df1f12231d92171e500701d1d92531db1df0761d90001f32111db1d90001231eb1df1d91db1ff1221211d90001f11db1e71d90001f91e12091d91e50120080041d91df1db1f30031d91e11201e71db1d90001df1e50021d91db00300b1e11d90000011db1eb1d90001e72171f91d92411e10041df1d90001db22305b1d90000840011db1d91e71e511f25f1d91db0af25d0461d91df0011db23f1d90002030271e51d91f91df1ff20f1d91e11db2571f11d90000191df1db1d91e521d09e1e11d91db05a11e1df1d91fd2451db0ae1d91f31e11e50011d90000021e722d1d90001db0032031d91df11d0011db1d91eb22300423b1d91db1df1e10021d90001f31db0381d90001e51df0011d91e10070051eb1d91e71db0061df1d90000030011db1d923921b2091ff1d91db0021f30591d91f11e11db00c1d91df2270020011d900011c1fd0821d90001db11b1e71d90000ad1e51db1d900020f1df1f31d91db11a22d1191d92231ff1db1df1d91e11182032571d920900f1eb0721d90001db01e1e11d90001e50011db1d91df23b21b0071d91db1e121d2171d91eb1df1db1e51d91e70040030011d90000ac1df1171d920f1db1f12411d91e52391e11db1d90001160062091d91db00a1150031d91e10011db0171d90000ab23f1e71d91df1eb2111e11d90001db1ff0aa1d90001df1f91db1d90001e11e721b1d91db2031df09c1d921d1e51db0061d91f109b0081df1d90001e71f31141d92351db1e11e51d90000021eb1db1d91ff25d0050031d91db1132271121d91e51fd1db2111d90001df0991e11d91eb25307f0291d90001db1df2231d90001e12411db1d90001f92171df1d91db0980031e71d922d0011db21d1d90000021fd0011d90001111e11101d91df1db1e70471d92031eb1f11db1d91e11df0071f91d91db07e0971e51d91f31e71db1e11d90001ff2350011d92270332091df1d91e51db20f0041d91e700723b1db1d924500222310f1d91db1f31e510e1d91df0011db07d1d900021d1e10011d91f11df01c2391d90001db0040031d91e107c1df1db1d92572411f30451d91db1e51f91df1d90000011db0941d900020f1e71eb1d90001e10061e51d90001db00c0081d91df2171ff1db1d91fd1e70930091d91db1df00a1f11d90002231db0071d90000441df0011d91e72111e52091d91e11db10d1df1d923b2030011db1d90000031f11e11d91db1fd0042451d90001f91db22d1d91df1e11eb0011d90001e501a1e71d91f31db0032171d90001f10011db1d90000071df1e51d91db2091e12031d90002271db1df1d900000810c0011d91e11f321d23f1d91f11db10b1eb1d92530030011db1d91df2351e50311d91db01900510a1d91e71df1db0021d91f91eb1f31fd1d92031ff1df0421d92171db03023b1d900002622d1db1d90001e51e12111d91db10903d21b1d90000011db1e71d91e12451f91e51d91df0040021081d921d1db1eb1e11d90001df1e71db1d91e50411070041d91db1e11df03c1d90000011db0051d91eb1e71e51df1d900006a2170521d923f1db1062351d91fd0021e11db1d91e71f11ff1eb1d91db00720f0031d91e10011db1051d90001df2530011d90001f90251e11d92091db1df21d1d91f10080011db1d90001e12271df1d91db0a902e00a1d91ff2391db0501d91e50020090011d92112031e71f91d91df1db1e10171d900020f1e51db1d90001df1eb0021d91db1e71fd2091d921b0011db2411d90000030041e11d92351040051df1d91e71db23f1f31d90001e10011db1d922d0021030201d91db0050031021d91df2111db1e51d92272170060011d920f1df1e10021d90001db1f91e71d91e508d1df1db1d91e11eb03e1011d91db1f12391df1d920321b1db1e11d900004d1000011d91f30020120091d90001db00b0051d91df1e72451db1d91f108c2110651d91db1df0230021d90001e51db2171d91e71f31df0011d90002232030ff1d91fd1db0641df1d91e11f90011db1d91eb0fe0890751d91db0021ff1e11d91e50011db0041d91df0630021e71d90001e123b1eb1d90001db1e52111d90001fd0011db1d900000d1df2391d91db0a800c1f31d92171eb1db1df1d91ff0381f10011d90001e70070031d91e11db0fd0741d92230490011db1d91df0031fd1e11d91db2270fc1e51d92091df1db21b1d90001e10370011d90002411df1ff1d91e51db0030041d900023f0011db1d91f30fb1f90181d91db0721e11e71d91eb0011db0871d90000fa0f90011d91df0f80022031d90001db1e72091d90001df0011db1d90000360060a71d91db1e51df0051d92111e11db0711d90000170f71df1d90001eb22d1e51d90001db1f31f11d91e72350011db1d920305f1e10861d91db1f900221d1d90002091db2451d91e11df02a0011d91fd0201e51f31d92411db1df1e11d90000851eb1db1d920f2110091df1d91db1e10041f91d90000011db2231d921b1f11e723b1d91eb1e505c0a61d91df1db0020f61d92390f51e11db1d90001df0f41e51d91db22d0161eb1d91e121d1db00b1d91f30700050011d91e50030331df1d90001db21106f1d90001eb1fd1db1d90001e11e50f31d91db0080f20271d91df1f31db0f11d900021b06e0011d90001df2231e71d90001db1e11ff1d90000a51df1db1d923f1e50081fd1d91db0321e71df1d92270011db20f1d900023b0381e11d90000020f00051d922d1db1f10ef1d91df1e10011db1d91e51ff0591f31d91db1df0030021d91e70011db2031d92351f91df1eb1d90001f11e10ee1d90001db0ed1df1d92172230011db1d91e108120f01e1d91db1eb0580ec1d90000011db1e11d91df1e521d1f91d900008000a2271d92031db0360021d91f30571e71db1d90000041df06c1d91db0420eb0351d90000011db1df1d91e51e71e121b1d91f91fd2390a41d90001db2170031d91e12091e51db1d91df00e2031f11d91db0032351e11d90001df1db0021d90000050040011d921d1e11df07f1d91ff1db1fd1eb1d90001e51f11db1d90002270071e71d91db0550a303f1d90000011db1e51d920f1eb0691f31d91df0ea1e70031d91e11db0e922d1d91e51df0011db1d90000032411e11d91db1e71df0061d90000011db0e81d90001e107d1df1d91f101b00521d1d91e71db1eb0e71d90000022091db1d900006707b0a21d91db1ff1e10e61d91f31e51db02c1d91eb1df2110011d91e12170090e51d90001db1df1e51d90000030011db1d90000080661df1d91db1f30061f11d91e51e11db0041d920900200a0011d90000540032231d91df1db1e520f1d91f91e70011db1d90001df1e10021d91db23f0072111d923b0011db0031d91e11fd0e42171d900021b1ff1df1d90001db2271e11d90001f11f91db1d90000021eb0301d91db1e100d1e51d91df0011db03d1d900002b20f1e71d90001df1fd0021d91e51db2030041d91ff22d1df1db1d90000e31e70e21d91db0e11e51df1d91e10011db1eb1d92172090060011d90001e721b1e11d91f31db0041fd1d91df00b0011db1d90001e10051ff1d91db1df07823b1d92390011db1f11d90000081df2351d90001f30e01e51d92111db1e11df1d900007721d1db1d900001001b1f91d91db2231f11e71d90001ff1db05e1d91df2031f31e11d90000a01e521b1d90001db1e70021d920f1e10011db1d91eb1f11df04e1d91db0070030051d90001e71db1df1d90002112092271d90001e51e11eb1d90001db0052031d91e701a0011db1d91df0090021e51d91db2391f904c1d92351df1db1e11d922304b09f0011d91e50271df0041d90001db1ff0191d900009e0011db1d92090111e50061d91db0df2110de1d90000011db00c1d90000dd1e11f11d91df04a1eb0071d90001db0740031d91e11df0011db1d91ff1e501f21d1d91db2171df1e11d91eb1f91db0dc1d90000db2031df1d91e71e10181fd1d921b1db0080da1d90000021f31db1d91e50052350041d91db1f10021ff1d90000011db1f91d90001df1e522d1d90001eb09d1e71d91e11db1df1f31d900004820f1db1d91f12090041df1d91db21d1e702a1d90000011db0061d91f91e109a0011d90000990340051d91df1db00201d1d90000561eb1db1d91fd1df0550021d91db2031e10251d91e70011db0161d91e50971f90011d91e120f0961df1d90001db06f0071d90000031e51db1d921700222d0d91d91db1fd0951eb1d91df1e11db1e71d92111f31f12031d90001df2270021d90001db21b0d81d90001e51df1db1d90000141e10441d91db0922231df1d920f1f11db1e51d91e11e70d70011d90001f90540061d90001db0431e11d91df00f2171db1d91e70900d60081d91db1df1eb1f31d90000011db0d51d90000051df1fd1d920922d06c1f91d90001db08e1df1d91eb0d41e11db1d92270150d31e71d91db0022030031d91e11e51db1ff1d91df2230021eb1d90000031e71e11d91f91db02f1e51d90000042111db1d91f31e11df2091d91db1e70510691d91e50011db1df1d921d02e0d20011d90001ff1f120f1d91e71db1e102d1d91fd1f30011db1d91df0680020031d91db0050d104f1d90001df1db2271d90001f11eb1e11d90002091df2111d92231db1f31e71d90001e10011db1d90001fd0d004d1d91db0120031e51d91f10011db08c1d900002308b21d1d91df04c1e11f31d91e51db04b1eb1d921b1df0011db1d91e10191ff0631d91db0881df2031d90000011db1e11d91e71eb03d1df1d900001304a2171d90001db0040491d90000020011db1d900020f0030071d91db1e50020061d91ff0011db1fd1d91f31df1e11e71d920321d2091e51d90001db1df0031d91e121b0011db1d91f90601e71df1d91db0030211e11d90001f31db05f1d91eb00205e1ff1d92171e11e50201d91df1db0020851d90000092031db1d90001df1f91eb1d91db05c1f32231d90000011db0471d91f10160cf0011d90001e50281df1d91e11db0840ce1d900021121b1db1d900000201c1e11d91db00405a1e71d91df0011db0391d90001e12170011d91e51df0832091d90001db1e70cd1d90001fd1df1db1d90000821e51f11d91db1f91e11df1d90001e71db0811d90000582230011d91e12032110801d91eb1db21d0571d91df0031f11db1d90001e51fd20f1d91db1df1ff1f91d90001e11db1eb1d90000411df1e51d90000040030341d90001db01d1df1d90000070011db1d91e51eb1e10041d91db00207e1fd1d91f90011db2111d91df0cc1e50011d91f107d1f301b1d90001db20f1e11d921d07b0011db1d90001e71df0241d91db1e10cb0ca1d92032171db1df1d90001e50031f31d91e700a0c91ff1d90001db02307a1d90000531e11db1d91df0040020c81d91db0312091f11d91e11df1db0021d91e520f0790011d91fd0031df1e11d90001db0060221d90001ff1e51db1d921b1e11f102f1d91db0c71e72171d91f31eb1db0511d90001f90040011d91df0500020051d92091db1e10771d92111df0011db1d900000704f0031d91db1f31df02c1d91e70011db1e51d90000030761df1d900003a1eb0c61d91f11db01601a1d91e51e11fd1db1d900021b1f304b1d91db0750022091d91eb2031db1e71d90001df00d0011d91f92111e104a1d90001db1df0081d900001f1e71db1d91e10730061df1d91db01807201e1d90001e51db1e11d90001e70360011d91ff1eb1f92031d91df1db0021e51d90000040011db1d91e71df2170021d91db0341f10c51d91e50011db0041d90000051e120f1d900000b0701df1d91f31db1e51ff1d91e10271eb1db1d92031f10451e71d91db0030321e11d91df0011db0141d91fd0080c40011d91eb1df1e70021d90001db06d00f1d91f10c31df1db1d90001ff0312111d91db1e720f1df1d90000011db0151d900006b1f30011d90001fd0050031d91e11db2091f91d91df1eb0011db1d900000300b1e11d91db1df1e50021d90000011db1f31d90001e11df1f11d900002c0240061d90001db1fd1df1d91f920f0011db1d900001a0650231d91db1e51e10641d92090011db0191d91df0111ff0011d91e103d02b1e51d90001db0220021d91eb1e71f91db1d90002031df0621d91db1f10610041d90001e11db1df1d91e70210101eb1d920f05e1e502a1d91ff1db05d2091d90000050011db1d91df1f31e10161d91db1eb00405b1d90001df1db2031d91e105a0111e71d90001e51df0381d90001db0081e11d90000371f31db1d90001f91e71e51d91db1e10c20361d91fd2091db0261d90000151eb0011d91df1e70021f11d92031db0561f31d90001df1e11db1d90000331e51f91d91db1ff1df0031d91e10011db0321d90001fd1f11df1d90000030041e11d90001db00f1eb1d90000020011db1d90001e120300d1d91db0130021e71d90001f11db0521d90001df0c11e51d91f30041fd0501d90001db1df01b1d900004f0011db1d91e500904e1df1d91db04d1f90051d90001e71db0c01d90001f31e51e11d900000d1ff02b1d91df1db1eb1fd1d91e71e10011db1d90001df0040021d91db0170030101d90000011db0bf1d91eb1e501d0011d90000471e11df1d90001db0461f11d91ff0450011db1d91e10020441eb1d91db00a0061f31d91df1f91db1e11d91e50421e70011d90001df1f10021d90001db00703f1d900000b1df1db1d90001e70031ff1d91db0240091df1d90000011db1f91d90001f11e10011d91e700200d03d1d90001db03c0031d91df1e50011db1d91f30051eb0211d91db1df0201e11d91f11fd1db1e51d91f90041df0011d90001e10391e71d91eb1db01f1df1d91e51f30011db1d90000350100151d91db0021e701d1d90000011db1eb1d91df01c1f90011d90000140080031d91e11db1f30021d90000300011db1d90001eb1df1e11d91db02e00502d1d91e71e51db1df1d90001e101a0011d90000190111f31d90001db1f11e51d90000040011db1d91df02a0020291d91db0161e10be1d91e51df1db1e71d900000600f0011d91e11f11df00e1d90001db1e500b1d90000031e71db1d91eb00a0230bd1d91db00d0130221d90001e11db0051d91f11e70090011d91df0bc0021eb1d90001db00601e1d90001df0011db1d91e700b1e101c1d91db0081df1e51d90001eb1db0031d91e100501b1df1d900001a0bb0191d91e51db0181e11d90000020011db1d900000c0081e71d91db1e11e50071d90000011db00a1d90001df0030011d90000091e70ba1d90001db1df0101d90000b91e11db1d900000e0071df1d91db1e500d0031d91e10011db00c1d900000200b0011d90000030051e11d91df1db0020b81d90000070011db1d90001df0060021d91db0050b70041d90000011db0b61d90000b50b40011d90000b30b20b10b0

  let slot (q : ℕ) := unpack codes 12 (q/6)
  let tag (i : ℕ) := unpack labels 20 i
  let cap (wide : Bool) (i : ℕ) := unpack (if wide then wideCaps else smallCaps) 4 i
  let threshold (wide : Bool) : ℕ := if wide then 41602 else 10000
  let total (wide : Bool) : ℕ := if wide then 800 else 303

  let soundSlot (q i : ℕ) : Prop :=
    (if tag i < 41603 then (tag i).Prime ∧ 3<tag i ∧ tag i∣q+1 else tag i=41603+q) ∧
    (¬3^(cap true i+1) ∣ q+1) ∧ (q≤10000 → ¬3^(cap false i+1) ∣ q+1)

  -- Primality of a shared label is checked once, using only trial divisors ≤ sqrt.
  let primeCheck (p : ℕ) : Bool :=
    decide (2 ≤ p) && (List.range (Nat.sqrt p + 1)).all
      (fun d => decide (2 ≤ d → ¬ d ∣ p))
  have primeCheck_sound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
    rcases Bool.and_eq_true_iff.mp h with ⟨hp, hd⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true hp, ?_⟩
    intro d hd2 hds
    exact (of_decide_eq_true (List.all_eq_true.mp hd d
      (List.mem_range.mpr (by omega)))) hd2
  have labels_checked : (List.range 468).all (fun i =>
      if tag i < 41603 then primeCheck (tag i) else true) = true := by
    decide +kernel
  have label_prime {i : ℕ} (hi : i < 468) (hlt : tag i < 41603) : (tag i).Prime := by
    have h := List.all_eq_true.mp labels_checked i (List.mem_range.mpr hi)
    rw [if_pos hlt] at h
    exact primeCheck_sound h
  let checkedSlot (q i : ℕ) : Prop :=
    (if tag i < 41603 then 3<tag i ∧ tag i∣q+1 else tag i=41603+q) ∧
    (¬3^(cap true i+1) ∣ q+1) ∧ (q≤10000 → ¬3^(cap false i+1) ∣ q+1)
  let instChecked (q i : ℕ) : Decidable (checkedSlot q i) := by
    dsimp only [checkedSlot]; infer_instance
  have checked_to_sound {q i : ℕ} (hi : i < 468) (h : checkedSlot q i) :
      soundSlot q i := by
    refine ⟨?_, h.2⟩
    by_cases ht : tag i < 41603
    · have hh : 3 < tag i ∧ tag i ∣ q+1 := by simpa only [if_pos ht] using h.1
      simpa only [if_pos ht] using And.intro (label_prime hi ht) hh
    · simpa only [if_neg ht] using h.1
  let valid (i : ℕ) : Prop :=
    let q := 6*i+5
    let c := unpack codes 12 i
    q≤41602 → if c<468 then checkedSlot q c else 1<c-468 ∧ c-468<q ∧ c-468∣q
  let instValid (i : ℕ) : Decidable (valid i) := by dsimp only [valid]; infer_instance
  have all_checked : (List.range 7040).all (fun i => decide (valid i)) = true := by
    decide +kernel

  have entry {q : ℕ} (hmod : q%6=5) (hb : q≤41602) (hp : q.Prime) :
      slot q < 468 ∧ soundSlot q (slot q) := by
    have h1 : q/6 ∈ List.range 7040 := List.mem_range.mpr (by omega)
    have h := of_decide_eq_true (List.all_eq_true.mp all_checked _ h1)
    dsimp only [valid] at h
    rw [show 6*(q/6)+5=q by omega] at h
    specialize h hb
    change (if slot q < 468 then checkedSlot q (slot q) else
      1<slot q-468 ∧ slot q-468<q ∧ slot q-468∣q) at h
    split_ifs at h with hc
    · exact ⟨hc, checked_to_sound hc h⟩
    · rcases (Nat.dvd_prime hp).mp h.2.2 with bad | bad <;> omega

  have totals (wide : Bool) : ∑ i∈Finset.range 468, cap wide i = total wide := by
    cases wide <;> decide +kernel

  classical
  let T := P.filter (fun q => q%6=5)
  have he : ∑ q∈T, (q+1).factorization 3 = ∑ q∈P, (q+1).factorization 3 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq ht
    have hn : q%6≠5 := fun h => ht (Finset.mem_filter.mpr ⟨hq,h⟩)
    have ho := Nat.odd_iff.mp ((hp q hq).1.odd_of_ne_two (hp q hq).2.1)
    apply Nat.factorization_eq_zero_of_not_dvd
    omega
  have chk {q : ℕ} (hq : q∈T) : slot q < 468 ∧ soundSlot q (slot q) := by
    obtain ⟨hm,hmod⟩ := Finset.mem_filter.mp hq
    have lim := (hp q hm).2.2.2
    have top : threshold wide ≤ 41602 := by cases wide <;> decide
    exact entry hmod (lim.trans top) (hp q hm).1
  have bounded {q : ℕ} (hq : q∈T) : (q+1).factorization 3 ≤ cap wide (slot q) := by
    have hn : ¬3^(cap wide (slot q)+1) ∣ q+1 := by
      cases wide
      · exact (chk hq).2.2.2 (hp q (Finset.mem_filter.mp hq).1).2.2.2
      · exact (chk hq).2.2.1
    by_contra! h
    exact hn (((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by omega : q+1≠0)).mpr (by omega))
  have inj : Set.InjOn slot (T:Set ℕ) := by
    intro x hx y hy eq
    have h1 := (chk hx).2.1
    have h2 := (chk hy).2.1
    rw [←eq] at h2
    by_cases h : tag (slot x)<41603
    · rw [if_pos h] at h1 h2
      exact hu _ h1.1 h1.2.1 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 h1.2.2 h2.2.2
    · rw [if_neg h] at h1 h2
      omega
  have sub : T.image slot ⊆ Finset.range 468 := by
    intro l hl
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_range.mpr (chk hq).1
  change (∑ q∈P,(q+1).factorization 3) ≤ total wide
  rw [←he,←totals]
  calc
    _ ≤ ∑ q∈T, cap wide (slot q) := Finset.sum_le_sum (fun q hq => bounded hq)
    _ = ∑ l∈T.image slot, cap wide l := (Finset.sum_image inj).symm
    _ ≤ ∑ l∈Finset.range 468, cap wide l := Finset.sum_le_sum_of_subset sub

theorem low_budget (P : Finset ℕ)
    (hp : ∀ q∈P, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≤10000)
    (hu : ∀ r, r.Prime → 3<r → ∀ x∈P, ∀ y∈P, r∣x+1 → r∣y+1 → x=y) :
    ∑ q∈P, (q+1).factorization 3 ≤ 303 := bounded_donors false P hp hu

theorem wide_budget (P : Finset ℕ)
    (hp : ∀ q∈P, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≤41602)
    (hu : ∀ r, r.Prime → 3<r → ∀ x∈P, ∀ y∈P, r∣x+1 → r∣y+1 → x=y) :
    ∑ q∈P, (q+1).factorization 3 ≤ 800 := bounded_donors true P hp hu

end OddThreeDonors

/-
# The exact three-adic donor budget for the sole-three branch

The physical normalization follows @heavydawson's `balance_of_only_three`
in the registered ancestry of @cole-dexter's #47528. The underlying
`kernel_balance_one`, `facts`, and `prime_dvd_prime_pow` from @adammcarter
are used directly so that the simple support explicitly excludes both 2 and 3. This file proves a budget identity and a conditional lower
bound on the contribution above 10000; it does not bound that contribution.
-/


/-
Pure arithmetic inputs for the odd binary-exponent branch of Erdős 1052.
The seed valuation identity is the standard lifting-the-exponent lemma,
via Mathlib's `padicValNat.pow_add_pow`.
-/

namespace Erdos1052OddThreeArithmetic

theorem factorization_three_le_two {a : ℕ} (ha : Odd a)
    (hmod : a % 54 ≠ 27) : a.factorization 3 ≤ 2 := by
  by_contra! h
  have hd : 3 ^ 3 ∣ a :=
    (Nat.prime_three.pow_dvd_iff_le_factorization ha.pos.ne').mpr h
  have hm : a % 27 = 0 := Nat.mod_eq_zero_of_dvd (by norm_num at hd ⊢; exact hd)
  have ho := Nat.odd_iff.mp ha
  omega

theorem seed_factorization_three {a : ℕ} (ha : Odd a) :
    (2 ^ a + 1).factorization 3 = 1 + a.factorization 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1)
    (by decide : Odd 3) (by decide) (by decide) ha
  simpa [Nat.factorization_def _ Nat.prime_three] using h

theorem seed_factorization_three_le_three {a : ℕ} (ha : Odd a)
    (hmod : a % 54 ≠ 27) : (2 ^ a + 1).factorization 3 ≤ 3 := by
  rw [seed_factorization_three ha]
  have h := factorization_three_le_two ha hmod
  omega

end Erdos1052OddThreeArithmetic

namespace Erdos1052OddThreeBudget
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- A normalized balance with simple support disjoint from three has an exact
three-adic charge identity. -/
theorem normalized_three_charge {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2^a+1)*(1+3^e)*(∏ q ∈ P, (q+1)) =
      2^(a+1)*3^e*(∏ q ∈ P, q)) :
    e = (2^a+1).factorization 3 + ∑ q ∈ P, (q+1).factorization 3 := by
  have hq0 : ∀ q ∈ P, q ≠ 0 := fun q hq => (hP q hq).1.ne_zero
  have hs0 : ∀ q ∈ P, q+1 ≠ 0 := fun q _ => Nat.succ_ne_zero q
  have hP3 : ∑ q ∈ P, q.factorization 3 = 0 := by
    apply sum_eq_zero
    intro q hq
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact (hP q hq).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
      (hP q hq).1).mp h).symm
  have h2 : (2^(a+1)).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
  have h3 : (1+3^e).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    rcases e with _ | e
    · norm_num at h
    · have hd : 3 ∣ 3^(e+1) := dvd_pow_self 3 (by omega)
      have : 3 ∣ 1 := (Nat.dvd_add_iff_left hd).mpr h
      norm_num at this
  have hpow : (3^e).factorization 3 = e := by
    simp [Nat.factorization_pow, Nat.Prime.factorization_self Nat.prime_three]
  have hv := congrArg (fun z : ℕ => z.factorization 3) E
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr hs0),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr hq0),
    Nat.factorization_mul (by positivity) (by positivity)] at hv
  simp only [Finsupp.add_apply, Nat.factorization_prod_apply hs0,
    Nat.factorization_prod_apply hq0, h2, h3, hpow, hP3, add_zero, zero_add] at hv
  exact hv.symm

/-- The actual simple support, balance, charge identity, and uniqueness of every
odd recipient other than three, with no sieve or exponent lower bound. -/
theorem physical_three_model {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) :
    ∃ P : Finset ℕ,
      (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
      (∀ q ∈ P, q ∈ n.primeFactors ∧ n.factorization q=1) ∧
      (2^(padicValNat 2 n)+1)*(1+3^(n.factorization 3))*(∏ q ∈ P,(q+1)) =
        2^(padicValNat 2 n+1)*3^(n.factorization 3)*(∏ q ∈ P,q) ∧
      n.factorization 3 = (2^(padicValNat 2 n)+1).factorization 3 +
        ∑ q ∈ P,(q+1).factorization 3 ∧
      (∀ r, r.Prime → 3<r → ∀ q ∈ P, ∀ q' ∈ P,
        r ∣ q+1 → r ∣ q'+1 → q=q') := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → n.factorization q=1 := by
    intro q hq hq2 hq3
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hpos := hqp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hq)
    have hlt : ¬2≤n.factorization q := fun h => hq3 ((hS q).mp
      ⟨hqp,hq2,(hqp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3sq := (hS 3).mpr rfl
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num)).trans h3sq.2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,h3n,hn0⟩
  let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({3}:Finset ℕ))
  obtain ⟨hP0,E⟩ := kernel_balance_one hn h3pf (by norm_num) hs
  change ∀ q ∈ P, q.Prime ∧ q≠2 at hP0
  change (2^n.factorization 2+1)*(1+3^n.factorization 3)*(∏q∈P,(q+1)) =
    2^(n.factorization 2+1)*3^n.factorization 3*(∏q∈P,q) at E
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hP : ∀ q ∈ P, q.Prime ∧ q≠2 ∧ q≠3 := by
    intro q hq
    refine ⟨(hP0 q hq).1,(hP0 q hq).2,?_⟩
    intro heq
    exact (mem_filter.mp hq).2 (by simp [heq])
  obtain ⟨_,_,uniq,_,_,_,_,_⟩ := facts hP0
    (prime_dvd_prime_pow (e:=n.factorization 3) Nat.prime_three) E
  refine ⟨P,hP,?_,E,normalized_three_charge hP E,?_⟩
  · intro q hq
    have hm := mem_of_mem_erase (mem_filter.mp hq).1
    exact ⟨hm,hs q hm (hP q hq).2.1 (hP q hq).2.2⟩
  · intro r hr hr3 q hq q' hq' hd hd'
    exact uniq r hr (by omega) (by simp; omega) q hq q' hq' hd hd'

/-- The numerical tail deduction is independent of primality and uniqueness. -/
theorem contribution_above_ten_thousand {a e : ℕ} {P : Finset ℕ}
    (hcharge : e = 1 + a.factorization 3 + ∑ q ∈ P,(q+1).factorization 3)
    (ha : a.factorization 3 ≤ 2) (he : 800<e) (he8 : e%8=4)
    (hsmall : (∑ q ∈ P.filter (fun q => q≤10000),(q+1).factorization 3) ≤ 303) :
    498 ≤ ∑ q ∈ P.filter (fun q => 10000<q),(q+1).factorization 3 := by
  have hsplit := sum_filter_add_sum_filter_not P (fun q => q≤10000)
    (fun q => (q+1).factorization 3)
  simp only [not_le] at hsplit
  omega

/-- Exact odd-seed charge with the actual simple support. -/
theorem physical_odd_three_model {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (ha : Odd (padicValNat 2 n)) :
    ∃ P : Finset ℕ,
      (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
      (∀ q ∈ P, q ∈ n.primeFactors ∧ n.factorization q=1) ∧
      n.factorization 3 = 1 + (padicValNat 2 n).factorization 3 +
        ∑ q ∈ P,(q+1).factorization 3 ∧
      (∀ r, r.Prime → 3<r → ∀ q ∈ P, ∀ q' ∈ P,
        r ∣ q+1 → r ∣ q'+1 → q=q') := by
  obtain ⟨P,hP,hmem,_,hcharge,hu⟩ := physical_three_model hn hS
  rw [Erdos1052OddThreeArithmetic.seed_factorization_three ha] at hcharge
  exact ⟨P,hP,hmem,hcharge,hu⟩

/-- A uniform small-donor certificate leaves at least 498 three-adic units
at actual simple donors greater than 10000. -/
theorem physical_large_three_contribution
    (low : ∀ P : Finset ℕ,
      (∀ q ∈ P, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≤10000) →
      (∀ r, r.Prime → 3<r → ∀ x ∈ P, ∀ y ∈ P,
        r ∣ x+1 → r ∣ y+1 → x=y) →
      (∑ q ∈ P,(q+1).factorization 3) ≤ 303)
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (he : 800<n.factorization 3) (he8 : n.factorization 3%8=4)
    (ha : Odd (padicValNat 2 n)) (ha54 : padicValNat 2 n%54≠27) :
    ∃ P : Finset ℕ,
      (∀ q ∈ P, q.Prime ∧ q≠2 ∧ q≠3) ∧
      (∀ q ∈ P, q∈n.primeFactors ∧ n.factorization q=1) ∧
      n.factorization 3 = 1 + (padicValNat 2 n).factorization 3 +
        ∑ q ∈ P,(q+1).factorization 3 ∧
      (∀ r, r.Prime → 3<r → ∀ x ∈ P, ∀ y ∈ P,
        r ∣ x+1 → r ∣ y+1 → x=y) ∧
      804≤n.factorization 3 ∧ (padicValNat 2 n).factorization 3≤2 ∧
      498 ≤ ∑ q ∈ P.filter (fun q => 10000<q),(q+1).factorization 3 := by
  classical
  obtain ⟨P,hP,hmem,hcharge,hu⟩ := physical_odd_three_model hn hS ha
  have hlow := low (P.filter (fun q => q≤10000))
    (fun q hq => ⟨(hP q (mem_filter.mp hq).1).1,
      (hP q (mem_filter.mp hq).1).2.1,
      (hP q (mem_filter.mp hq).1).2.2,(mem_filter.mp hq).2⟩)
    (fun r hr hr3 x hx y hy => hu r hr hr3 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
  have ha3 := Erdos1052OddThreeArithmetic.factorization_three_le_two ha ha54
  exact ⟨P,hP,hmem,hcharge,hu,by omega,ha3,
    contribution_above_ten_thousand hcharge ha3 he he8 hlow⟩

end Erdos1052OddThreeBudget


namespace OddThreeDonors
open Finset

/-- In the odd branch of #47528.H1, the simple prime factors above 10000
supply at least 498 powers of 3 to the successor product. At least one prime
factor above 41602 supplies a factor of 3. -/
theorem physical_frontier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (he : 800<n.factorization 3) (he8 : n.factorization 3%8=4)
    (ha : Odd (padicValNat 2 n)) (ha54 : padicValNat 2 n%54≠27) :
    498 ≤ ∑ q∈n.primeFactors.filter (fun q => 10000<q ∧ n.factorization q=1), (q+1).factorization 3
    ∧ ∃ q ∈ n.primeFactors, 41602<q ∧ n.factorization q=1 ∧ q%3=2 := by
  obtain ⟨P,hp,hmem,hcharge,hu,h804,ha2,htail⟩ :=
    Erdos1052OddThreeBudget.physical_large_three_contribution low_budget hn hS he he8 ha ha54
  constructor
  · apply htail.trans
    apply Finset.sum_le_sum_of_subset
    intro q hq
    obtain ⟨hm,hlarge⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨(hmem q hm).1,hlarge,(hmem q hm).2⟩
  · have small := wide_budget (P.filter (fun q => q≤41602))
      (fun q hq => ⟨(hp q (mem_filter.mp hq).1).1,(hp q (mem_filter.mp hq).1).2.1,
        (hp q (mem_filter.mp hq).1).2.2,(mem_filter.mp hq).2⟩)
      (fun r hr hr3 x hx y hy => hu r hr hr3 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    have split := sum_filter_add_sum_filter_not P (fun q => q≤41602) (fun q => (q+1).factorization 3)
    simp only [not_le] at split
    have pos : 0 < ∑ q∈P.filter (fun q => 41602<q), (q+1).factorization 3 := by omega
    by_contra! hnone
    have zero : ∑ q∈P.filter (fun q => 41602<q), (q+1).factorization 3 = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      obtain ⟨hm,large⟩ := Finset.mem_filter.mp hq
      have hmod := hnone q (hmem q hm).1 large (hmem q hm).2
      apply Nat.factorization_eq_zero_of_not_dvd
      omega
    omega

end OddThreeDonors


namespace OddThreeDonors
open Finset

/-- Either 63 large simple donors supply a factor of 3, or one large simple
donor supplies at least nine factors of 3. -/
theorem many_or_high_multiplicity {n : ℕ}
    (hcharge : 498 ≤ ∑ q∈n.primeFactors.filter (fun q => 10000<q ∧ n.factorization q=1),
        (q+1).factorization 3) :
    63 ≤ (n.primeFactors.filter (fun q => 10000<q ∧ n.factorization q=1 ∧ q%3=2)).card ∨
    ∃ q∈n.primeFactors, 10000<q ∧ n.factorization q=1 ∧ 19683∣q+1 := by
  classical
  let S := n.primeFactors.filter (fun q => 10000<q ∧ n.factorization q=1)
  let T := n.primeFactors.filter (fun q => 10000<q ∧ n.factorization q=1 ∧ q%3=2)
  have sub : T ⊆ S := by
    intro q hq
    obtain ⟨hm,hb,he,_⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hm,hb,he⟩
  have heq : ∑ q∈T,(q+1).factorization 3 = ∑ q∈S,(q+1).factorization 3 := by
    apply sum_subset sub
    intro q hq ht
    obtain ⟨hm,hb,he⟩ := mem_filter.mp hq
    have hz : q%3≠2 := fun h => ht (mem_filter.mpr ⟨hm,hb,he,h⟩)
    apply Nat.factorization_eq_zero_of_not_dvd
    omega
  by_cases hhi : ∃ q∈n.primeFactors, 10000<q ∧ n.factorization q=1 ∧ 19683∣q+1
  · exact Or.inr hhi
  left
  have lim : ∑ q∈T,(q+1).factorization 3 ≤ ∑ _q∈T, 8 := by
    apply sum_le_sum
    intro q hq
    obtain ⟨hm,hb,he,_⟩ := mem_filter.mp hq
    by_contra! hg
    apply hhi
    refine ⟨q,hm,hb,he,?_⟩
    exact (show Nat.Prime 3 by decide).pow_dvd_iff_le_factorization (by omega : q+1≠0) |>.mpr
      (show 9≤(q+1).factorization 3 by omega)
  change 498 ≤ ∑ q∈S,(q+1).factorization 3 at hcharge
  rw [←heq] at hcharge
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at lim
  change (∑ q∈T,(q+1).factorization 3) ≤ T.card*8 at lim
  change 63≤T.card
  omega

end OddThreeDonors

namespace OddThreeDonors

set_option maxHeartbeats 3000000 in
/-- No prime below 314927 has a successor divisible by 3^9. -/
theorem high_donor_minimum {q : ℕ} (hq : q.Prime) (hd : 19683∣q+1) : 314927≤q := by
  have h2 : q≠2 := by rintro rfl; norm_num at hd
  have ho := Nat.odd_iff.mp (hq.odd_of_ne_two h2)
  obtain ⟨k,hk⟩ := hd
  by_contra! hl
  have hk16 : k<16 := by omega
  have hk0 : 0<k := by omega
  have hke : k%2=0 := by omega
  interval_cases k <;> first | omega | skip
  · have hqv : q=39365 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=5) (by decide) (by decide) (by decide) hq
  · have hqv : q=78731 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=131) (by decide) (by decide) (by decide) hq
  · have hqv : q=118097 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=7) (by decide) (by decide) (by decide) hq
  · have hqv : q=157463 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=53) (by decide) (by decide) (by decide) hq
  · have hqv : q=196829 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=149) (by decide) (by decide) (by decide) hq
  · have hqv : q=236195 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=5) (by decide) (by decide) (by decide) hq
  · have hqv : q=275561 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=11) (by decide) (by decide) (by decide) hq

set_option maxRecDepth 12000 in
theorem high_donor_minimum_attained : Nat.Prime 314927 ∧ 19683∣314927+1 := by norm_num

end OddThreeDonors

namespace OddThreeDonors
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- The largest prime factor above 3 must divide one of the two prime-power successors. -/
theorem seed_at_least {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (hq : q∈n.primeFactors) (h3 : 3<q) :
    ∃ p∈n.primeFactors, q≤p ∧ (p∣2^(padicValNat 2 n)+1 ∨ p∣3^(n.factorization 3)+1) := by
  classical
  let p := n.primeFactors.max' ⟨q,hq⟩
  have hp : p∈n.primeFactors := max'_mem _ _
  have hqp : q≤p := le_max' _ _ hq
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd : p∣∏ r∈n.primeFactors, (1+r^(n.factorization r)) := by
    rw [prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _
  obtain ⟨r,hr,hd⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hd
  refine ⟨p,hp,hqp,?_⟩
  by_cases h2 : r=2
  · subst r
    left
    simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm] using hd
  by_cases hr3 : r=3
  · subst r
    exact Or.inr (by simpa only [Nat.add_comm] using hd)
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrpos := hrp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
  have hsmall : n.factorization r=1 := by
    by_contra! he
    apply hr3 ((hS r).mp ⟨hrp,h2,(hrp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  rw [hsmall,pow_one] at hd
  have hle : r≤p := le_max' _ _ hr
  have hodd := Nat.odd_iff.mp (hrp.odd_of_ne_two h2)
  have hoddp := Nat.odd_iff.mp (hpp.odd_of_ne_two (by omega))
  have hlt : 1+r < 2*p := by omega
  have hnz : 0<1+r := by omega
  have hs := Nat.eq_of_dvd_of_lt_two_mul hnz.ne' hd hlt
  omega

end OddThreeDonors

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n; let e := n.factorization 3; Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → 800 < e → e % 8 = 4 → a % 12 ≠ 6 → a % 32 ≠ 16 → a % 4096 ≠ 2048 → (∀ r : ℕ, r.Prime → r % 7 = 6 → (r % 8 = 3 ∨ r % 8 = 5) → a % (r - 1) ≠ (r - 1) / 2) → (∀ r : ℕ, r.Prime → r ≠ 41 → r % 7 = 6 → (r % 12 = 5 ∨ r % 12 = 7) → e % (r - 1) ≠ (r - 1) / 2) → (∀ d ∈ ({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797} : Finset ℕ), e % (2 * d) ≠ d) → (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ), a % (2 * d) ≠ d) → (∀ d ∈ ({31,40,41,43,44,47,49,53,58,61,71,73,79,88,89,92,93,101,103,104,107,109,113,127,128,129,136,137,139,148,151,159,161,163,164,166,167,172,173,174,176,178,179,181,183,184,187,188,191,193,194,197,199,200} : Finset ℕ), a % (2 * d) ≠ d) → (∀ d ∈ ({15,17,19,202,206,214,218,226,227,232,233,236,239,244,248,253,254,263,268,274,278,283,284,296,298,299,316,326,331,332,337,344,367,373,382,386,394,397,412,419,421,436,446,454,458} : Finset ℕ), a % (2 * d) ≠ d) → a % 2 = 1 → (∃ q∈n.primeFactors, 41602<q ∧ n.factorization q=1 ∧ q%3=2) → (∃ q∈n.primeFactors, 314927≤q ∧ n.factorization q=1 ∧ 19683∣q+1) → (∃ p∈n.primeFactors, 314927≤p ∧ (p∣2^a+1 ∨ p∣3^e+1)) → a≤A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n; let e := n.factorization 3; Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → 800 < e → e % 8 = 4 → a % 12 ≠ 6 → a % 32 ≠ 16 → a % 4096 ≠ 2048 → (∀ r : ℕ, r.Prime → r % 7 = 6 → (r % 8 = 3 ∨ r % 8 = 5) → a % (r - 1) ≠ (r - 1) / 2) → (∀ r : ℕ, r.Prime → r ≠ 41 → r % 7 = 6 → (r % 12 = 5 ∨ r % 12 = 7) → e % (r - 1) ≠ (r - 1) / 2) → (∀ d ∈ ({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797} : Finset ℕ), e % (2 * d) ≠ d) → (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ), a % (2 * d) ≠ d) → (∀ d ∈ ({31,40,41,43,44,47,49,53,58,61,71,73,79,88,89,92,93,101,103,104,107,109,113,127,128,129,136,137,139,148,151,159,161,163,164,166,167,172,173,174,176,178,179,181,183,184,187,188,191,193,194,197,199,200} : Finset ℕ), a % (2 * d) ≠ d) → (∀ d ∈ ({15,17,19,202,206,214,218,226,227,232,233,236,239,244,248,253,254,263,268,274,278,283,284,296,298,299,316,326,331,332,337,344,367,373,382,386,394,397,412,419,421,436,446,454,458} : Finset ℕ), a % (2 * d) ≠ d) → a % 2 = 1 → (∃ q∈n.primeFactors, 41602<q ∧ n.factorization q=1 ∧ q%3=2) → (∀ q∈n.primeFactors, n.factorization q=1 → ¬19683∣q+1) → 63≤(n.primeFactors.filter (fun q => 10000<q ∧ n.factorization q=1 ∧ q%3=2)).card → (∃ p∈n.primeFactors, 41602<p ∧ (p∣2^a+1 ∨ p∣3^e+1)) → a≤A

/-- Assembly from the checked physical frontier and elementary donor alternative. -/
theorem main_of_frontier
    (frontier : ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
      800<n.factorization 3 → n.factorization 3%8=4 →
      Odd (padicValNat 2 n) → padicValNat 2 n%54≠27 →
      (498 ≤ ∑ q∈n.primeFactors.filter (fun q => 10000<q ∧ n.factorization q=1),
          (q+1).factorization 3) ∧
      ∃ q∈n.primeFactors, 41602<q ∧ n.factorization q=1 ∧ q%3=2)
    (alternative : ∀ {n : ℕ},
      (498 ≤ ∑ q∈n.primeFactors.filter (fun q => 10000<q ∧ n.factorization q=1),
          (q+1).factorization 3) →
      63≤(n.primeFactors.filter (fun q => 10000<q ∧ n.factorization q=1 ∧ q%3=2)).card ∨
      ∃ q∈n.primeFactors, 10000<q ∧ n.factorization q=1 ∧ 19683∣q+1)
    (h1 : H1) (h2 : H2) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  obtain ⟨A,hA⟩ := h1
  obtain ⟨B,hB⟩ := h2
  refine ⟨max A B,?_⟩
  intro n hn hS he he8 h12 h32 h4096 hphaseA hphaseE hexE hexA1 hexA2 hexA3 hodd
  have h54 : padicValNat 2 n%54≠27 := by
    set_option maxRecDepth 2000 in
      simpa only [show 2*27=54 by decide] using hexA1 27 (by decide)
  obtain ⟨hcharge,hfront⟩ := frontier hn hS he he8 (Nat.odd_iff.mpr hodd) h54
  by_cases hhigh : ∃ q∈n.primeFactors, 10000<q ∧ n.factorization q=1 ∧ 19683∣q+1
  · obtain ⟨q,hq,_,hs,hd⟩ := hhigh
    have large := OddThreeDonors.high_donor_minimum (Nat.prime_of_mem_primeFactors hq) hd
    obtain ⟨p,hp,hle,seed⟩ := OddThreeDonors.seed_at_least hn hS hq (by omega)
    exact (hA n hn hS he he8 h12 h32 h4096 hphaseA hphaseE hexE hexA1 hexA2 hexA3
      hodd hfront ⟨q,hq,large,hs,hd⟩ ⟨p,hp,large.trans hle,seed⟩).trans (le_max_left _ _)
  · have hm := (alternative hcharge).resolve_right hhigh
    have hnone : ∀ q∈n.primeFactors, n.factorization q=1 → ¬19683∣q+1 := by
      intro q hq heq hd
      have hle := Nat.le_of_dvd (by omega : 0<q+1) hd
      exact hhigh ⟨q,hq,by omega,heq,hd⟩
    obtain ⟨q,hq,hlarge,hrest⟩ := hfront
    obtain ⟨p,hp,hle,seed⟩ := OddThreeDonors.seed_at_least hn hS hq (by omega)
    exact (hB n hn hS he he8 h12 h32 h4096 hphaseA hphaseE hexE hexA1 hexA2 hexA3
      hodd ⟨q,hq,hlarge,hrest⟩ hnone hm ⟨p,hp,hlarge.trans_le hle,seed⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-- The two branches give a uniform bound for the registered odd-exponent problem. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  main_of_frontier OddThreeDonors.physical_frontier OddThreeDonors.many_or_high_multiplicity

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
