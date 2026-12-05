import OMAStatements.S_mo_172684
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace OMAProof_mo_172684

open OMA.S_mo_172684
open scoped ComplexOrder Matrix

/-! ### Section 1: Exact integer matrix certificates on `BasisIndex 1 1 1` -/

private def v0 (x : BasisIndex 1 1 1) : ℤ :=
  (if x.1 = 0 then (if x.2.1 = 0 then (if x.2.2 = 0 then 8 else -22) else (if x.2.2 = 0 then -1 else 4)) else (if x.2.1 = 0 then (if x.2.2 = 0 then 12 else -21) else (if x.2.2 = 0 then 7 else -4)))

private def v1 (x : BasisIndex 1 1 1) : ℤ :=
  (if x.1 = 0 then (if x.2.1 = 0 then (if x.2.2 = 0 then 1 else -7) else (if x.2.2 = 0 then 4 else 4)) else (if x.2.1 = 0 then (if x.2.2 = 0 then 5 else -9) else (if x.2.2 = 0 then -3 else -6)))

private def M_int : Matrix (BasisIndex 1 1 1) (BasisIndex 1 1 1) ℤ := Matrix.of fun x y =>
  (if x.1 = 0 then (if x.2.1 = 0 then (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 69 else -183) else (if y.2.2 = 0 then -4 else 36)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 101 else -177) else (if y.2.2 = 0 then 53 else -38))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -183 else 537) else (if y.2.2 = 0 then -6 else -116)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -299 else 525) else (if y.2.2 = 0 then -133 else 130)))) else (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -4 else -6) else (if y.2.2 = 0 then 21 else 12)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 8 else -15) else (if y.2.2 = 0 then -19 else -20))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 36 else -116) else (if y.2.2 = 0 then 12 else 36)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 68 else -120) else (if y.2.2 = 0 then 16 else -40))))) else (if x.2.1 = 0 then (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 101 else -299) else (if y.2.2 = 0 then 8 else 68)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 173 else -297) else (if y.2.2 = 0 then 69 else -78))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -177 else 525) else (if y.2.2 = 0 then -15 else -120)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -297 else 526) else (if y.2.2 = 0 then -120 else 138)))) else (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 53 else -133) else (if y.2.2 = 0 then -19 else 16)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 69 else -120) else (if y.2.2 = 0 then 62 else -10))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -38 else 130) else (if y.2.2 = 0 then -20 else -40)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -78 else 138) else (if y.2.2 = 0 then -10 else 56))))))

private def ac_int : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := Matrix.of fun x y =>
  (if x.1 = 0 then (if x.2 = 0 then (if y.1 = 0 then (if y.2 = 0 then 90 else -171) else (if y.2 = 0 then 82 else -197)) else (if y.1 = 0 then (if y.2 = 0 then -171 else 573) else (if y.2 = 0 then -283 else 485))) else (if x.2 = 0 then (if y.1 = 0 then (if y.2 = 0 then 82 else -283) else (if y.2 = 0 then 235 else -307)) else (if y.1 = 0 then (if y.2 = 0 then -197 else 485) else (if y.2 = 0 then -307 else 582))))

private def bc_int : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := Matrix.of fun x y =>
  (if x.1 = 0 then (if x.2 = 0 then (if y.1 = 0 then (if y.2 = 0 then 242 else -480) else (if y.2 = 0 then 65 else -42)) else (if y.1 = 0 then (if y.2 = 0 then -480 else 1063) else (if y.2 = 0 then -126 else 22))) else (if x.2 = 0 then (if y.1 = 0 then (if y.2 = 0 then 65 else -126) else (if y.2 = 0 then 83 else 2)) else (if y.1 = 0 then (if y.2 = 0 then -42 else 22) else (if y.2 = 0 then 2 else 92))))

private def c_int : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun x y =>
  (if x = 0 then (if y = 0 then 325 else -478) else (if y = 0 then -478 else 1155))

private def adj_ac : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := Matrix.of fun x y =>
  (if x.1 = 0 then (if x.2 = 0 then (if y.1 = 0 then (if y.2 = 0 then 2249810 else 212357) else (if y.2 = 0 then 753837 else 982212)) else (if y.1 = 0 then (if y.2 = 0 then 212357 else 237321) else (if y.2 = 0 then 151946 else -45737))) else (if x.2 = 0 then (if y.1 = 0 then (if y.2 = 0 then 753837 else 151946) else (if y.2 = 0 then 754687 else 526634)) else (if y.1 = 0 then (if y.2 = 0 then 982212 else -45737) else (if y.2 = 0 then 526634 else 707635))))

private def adj_bc : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := Matrix.of fun x y =>
  (if x.1 = 0 then (if x.2 = 0 then (if y.1 = 0 then (if y.2 = 0 then 6600964 else 2819744) else (if y.2 = 0 then -945716 else 2359756)) else (if y.1 = 0 then (if y.2 = 0 then 2819744 else 1300912) else (if y.2 = 0 then -257012 else 981774))) else (if x.2 = 0 then (if y.1 = 0 then (if y.2 = 0 then -945716 else -257012) else (if y.2 = 0 then 1364612 else -399946)) else (if y.1 = 0 then (if y.2 = 0 then 2359756 else 981774) else (if y.2 = 0 then -399946 else 1757451))))

private def M2_int : Matrix (BasisIndex 1 1 1) (BasisIndex 1 1 1) ℤ := Matrix.of fun x y =>
  (if x.1 = 0 then (if x.2.1 = 0 then (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 85345 else -250163) else (if y.2.2 = 0 then 4386 else 55436)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 140765 else -247251) else (if y.2.2 = 0 then 60523 else -62734))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -250163 else 734965) else (if y.2.2 = 0 then -14348 else -163788)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -413951 else 727179) else (if y.2.2 = 0 then -176039 else 185906)))) else (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 4386 else -14348) else (if y.2.2 = 0 then 1687 else 4076)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 8462 else -14943) else (if y.2.2 = 0 then 1753 else -5152))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 55436 else -163788) else (if y.2.2 = 0 then 4076 else 37072)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 92492 else -162528) else (if y.2.2 = 0 then 38168 else -42392))))) else (if x.2.1 = 0 then (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 140765 else -413951) else (if y.2.2 = 0 then 8462 else 92492)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 233273 else -409779) else (if y.2.2 = 0 then 98691 else -105126))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -247251 else 727179) else (if y.2.2 = 0 then -14943 else -162528)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -409779 else 719908) else (if y.2.2 = 0 then -173274 else 184758)))) else (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 60523 else -176039) else (if y.2.2 = 0 then 1753 else 38168)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 98691 else -173274) else (if y.2.2 = 0 then 44220 else -42686))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -62734 else 185906) else (if y.2.2 = 0 then -5152 else -42392)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -105126 else 184758) else (if y.2.2 = 0 then -42686 else 48708))))))

private def M3_int : Matrix (BasisIndex 1 1 1) (BasisIndex 1 1 1) ℤ := Matrix.of fun x y =>
  (if x.1 = 0 then (if x.2.1 = 0 then (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 117219089 else -344513047) else (if y.2.2 = 0 then 6856564 else 76859524)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 194078549 else -340941033) else (if y.2.2 = 0 then 82361277 else -87288102))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -344513047 else 1012662821) else (if y.2.2 = 0 then -20268574 else -225993364)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -570506411 else 1002224565) else (if y.2.2 = 0 then -241954557 else 256700130)))) else (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 6856564 else -20268574) else (if y.2.2 = 0 then 514457 else 4591948)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 11448512 else -20118015) else (if y.2.2 = 0 then 4711149 else -5256900))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 76859524 else -225993364) else (if y.2.2 = 0 then 4591948 else 50477792)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 127337252 else -223700760) else (if y.2.2 = 0 then 53913264 else -57362280))))) else (if x.2.1 = 0 then (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 194078549 else -570506411) else (if y.2.2 = 0 then 11448512 else 127337252)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 321415865 else -564641793) else (if y.2.2 = 0 then 136274541 else -144650382))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -340941033 else 1002224565) else (if y.2.2 = 0 then -20118015 else -223700760)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -564641793 else 991925362) else (if y.2.2 = 0 then -239389920 else 254118042)))) else (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 82361277 else -241954557) else (if y.2.2 = 0 then 4711149 else 53913264)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 136274541 else -239389920) else (if y.2.2 = 0 then 57969346 else -61189050))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -87288102 else 256700130) else (if y.2.2 = 0 then -5256900 else -57362280)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -144650382 else 254118042) else (if y.2.2 = 0 then -61189050 else 65201332))))))

private def M5_int : Matrix (BasisIndex 1 1 1) (BasisIndex 1 1 1) ℤ := Matrix.of fun x y =>
  (if x.1 = 0 then (if x.2.1 = 0 then (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 222557499648541 else -654206303852267) else (if y.2.2 = 0 then 13113104723844 else 146009603794484)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 368567103442001 else -647473206307125) else (if y.2.2 = 0 then 156285795295417 else -165855806063470))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -654206303852267 else 1923035851135009) else (if y.2.2 = 0 then -38546594748710 else -429194870606340)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -1083401174458607 else 1903244320922577) else (if y.2.2 = 0 then -459400398760505 else 487532995566458)))) else (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 13113104723844 else -38546594748710) else (if y.2.2 = 0 then 773314058149 else 8603481456860)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 21716586180704 else -38150235037299) else (if y.2.2 = 0 then 9207723706825 else -9773155225396))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 146009603794484 else -429194870606340) else (if y.2.2 = 0 then 8603481456860 else 95790592627744)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 241800196421204 else -424777900217784) else (if y.2.2 = 0 then 102531277869680 else -108811044472136))))) else (if x.2.1 = 0 then (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 368567103442001 else -1083401174458607) else (if y.2.2 = 0 then 21716586180704 else 241800196421204)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 610367299864229 else -1072251106524909) else (if y.2.2 = 0 then 258817073165097 else -274666850535606))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -647473206307125 else 1903244320922577) else (if y.2.2 = 0 then -38150235037299 else -424777900217784)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -1072251106524909 else 1883656671924202) else (if y.2.2 = 0 then -454671905197632 else 482515784254482)))) else (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 156285795295417 else -459400398760505) else (if y.2.2 = 0 then 9207723706825 else 102531277869680)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 258817073165097 else -454671905197632) else (if y.2.2 = 0 then 109748649924474 else -116467495139378))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -165855806063470 else 487532995566458) else (if y.2.2 = 0 then -9773155225396 else -108811044472136)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -274666850535606 else 482515784254482) else (if y.2.2 = 0 then -116467495139378 else 123601411010532))))))

private def adj_ac2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := Matrix.of fun x y =>
  (if x.1 = 0 then (if x.2 = 0 then (if y.1 = 0 then (if y.2 = 0 then 6639751167062 else 597778764325) else (if y.2 = 0 then 2814434036119 else 3292121590889)) else (if y.1 = 0 then (if y.2 = 0 then 597778764325 else 126596212575) else (if y.2 = 0 then 286727552119 else 245380070876))) else (if x.2 = 0 then (if y.1 = 0 then (if y.2 = 0 then 2814434036119 else 286727552119) else (if y.2 = 0 then 1438253647410 else 1503586677390)) else (if y.1 = 0 then (if y.2 = 0 then 3292121590889 else 245380070876) else (if y.2 = 0 then 1503586677390 else 1744922949294))))

private def adj_bc2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := Matrix.of fun x y =>
  (if x.1 = 0 then (if x.2 = 0 then (if y.1 = 0 then (if y.2 = 0 then 57986509087024 else 24841074887480) else (if y.2 = 0 then -9201655690520 else 22870406623932)) else (if y.1 = 0 then (if y.2 = 0 then 24841074887480 else 10673263612500) else (if y.2 = 0 then -3744405255196 else 9759320019778))) else (if x.2 = 0 then (if y.1 = 0 then (if y.2 = 0 then -9201655690520 else -3744405255196) else (if y.2 = 0 then 2982556634260 else -3732643313182)) else (if y.1 = 0 then (if y.2 = 0 then 22870406623932 else 9759320019778) else (if y.2 = 0 then -3732643313182 else 9780919386929))))

private def adj_bc4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := Matrix.of fun x y =>
  (if x.1 = 0 then (if x.2 = 0 then (if y.1 = 0 then (if y.2 = 0 then 4587240204255778220758938000 else 1963236900535720738795628536) else (if y.2 = 0 then -739398472247911382838645384 else 1826647143103143387081457276)) else (if y.1 = 0 then (if y.2 = 0 then 1963236900535720738795628536 else 840262455670885129013168100) else (if y.2 = 0 then -316140003806021467882968156 else 781720930524394602878671794))) else (if x.2 = 0 then (if y.1 = 0 then (if y.2 = 0 then -739398472247911382838645384 else -316140003806021467882968156) else (if y.2 = 0 then 121519308342029157443581540 else -294629959848256383069804526)) else (if y.1 = 0 then (if y.2 = 0 then 1826647143103143387081457276 else 781720930524394602878671794) else (if y.2 = 0 then -294629959848256383069804526 else 727898836549478227737326073))))

private def c2_int : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun x y =>
  (if x = 0 then (if y = 0 then 334109 else -707440) else (if y = 0 then -707440 else 1562509))

private def X1_int : Matrix (BasisIndex 1 1 1) (BasisIndex 1 1 1) ℤ := Matrix.of fun x y =>
  (if x.1 = 0 then (if x.2.1 = 0 then (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 629681604 else -830136845) else (if y.2.2 = 0 then 0 else 0)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -224500311 else 774120774) else (if y.2.2 = 0 then 0 else 0))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -44423413 else 172599109) else (if y.2.2 = 0 then 0 else 0)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 71244736 else -125456423) else (if y.2.2 = 0 then 0 else 0)))) else (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 0 else 0) else (if y.2.2 = 0 then 629681604 else -830136845)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 0 else 0) else (if y.2.2 = 0 then -224500311 else 774120774))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 0 else 0) else (if y.2.2 = 0 then -44423413 else 172599109)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 0 else 0) else (if y.2.2 = 0 then 71244736 else -125456423))))) else (if x.2.1 = 0 then (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 172366837 else -184836456) else (if y.2.2 = 0 then 0 else 0)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -6457777 else 247521884) else (if y.2.2 = 0 then 0 else 0))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 341081186 else -522323571) else (if y.2.2 = 0 then 0 else 0)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -167093480 else 565587373) else (if y.2.2 = 0 then 0 else 0)))) else (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 0 else 0) else (if y.2.2 = 0 then 172366837 else -184836456)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 0 else 0) else (if y.2.2 = 0 then -6457777 else 247521884))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 0 else 0) else (if y.2.2 = 0 then 341081186 else -522323571)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 0 else 0) else (if y.2.2 = 0 then -167093480 else 565587373))))))

private def A1_int : Matrix (BasisIndex 1 1 1) (BasisIndex 1 1 1) ℤ := Matrix.of fun x y =>
  (if x.1 = 0 then (if x.2.1 = 0 then (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 6279283080682542 else -18415909044673378) else (if y.2.2 = 0 then 329318836802472 else 4085023728838392)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 10364277541375846 else -18204973301576686) else (if y.2.2 = 0 then 4447641987443046 else -4625253636443220))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -14561782993102829 else 42742543919741005) else (if y.2.2 = 0 then -798213167923053 else -9502562605719408)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -24064304299597341 else 42271171084871376) else (if y.2.2 = 0 then -10281776921303154 else 10772104133460570)))) else (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -14672886706264879 else 43127291456046607) else (if y.2.2 = 0 then -861029728447183 else -9623266325257616)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -24296150188424063 else 42681607124672592) else (if y.2.2 = 0 then -10306928265081734 else 10930039670798942))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 37943265544201466 else -111539068942137884) else (if y.2.2 = 0 then 2240507118048123 else 24897010979512764)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 62840265477371254 else -110393705096904627) else (if y.2.2 = 0 then 26640117593316645 else -28282957453917792))))) else (if x.2.1 = 0 then (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 4855244671131996 else -14290805593809980) else (if y.2.2 = 0 then 304327245446508 else 3200798292592128)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 8056056918446300 else -14153337365464496) else (if y.2.2 = 0 then 3392343374847144 else -3642609020029944))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -10830148652204226 else 31892975365131760) else (if y.2.2 = 0 then -694106570576649 else -7152695390752164)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -17982877745285350 else 31594213995205477) else (if y.2.2 = 0 then -7552656097286907 else 8145607558058040)))) else (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 17989937711547991 else -52880965854318001) else (if y.2.2 = 0 then 1059626531845828 else 11802086360487356)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 29792019512372243 else -52336542214155015) else (if y.2.2 = 0 then 12633320038001123 else -13406157034835690))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -33317542176512294 else 97959299260853798) else (if y.2.2 = 0 then -1984961304491270 else -21876709461951328)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -55194243609252550 else 96962635626512256) else (if y.2.2 = 0 then -23375839253083132 else 24858412112894476))))))

private def B1_int : Matrix (BasisIndex 1 1 1) (BasisIndex 1 1 1) ℤ := Matrix.of fun x y =>
  (if x.1 = 0 then (if x.2.1 = 0 then (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 349130428273184854745988 else -798043402904462278056262) else (if y.2.2 = 0 then -785065697220707840540226 else 2025484369311079354565532)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 253264566581188670844168 else -559799968212514170237612) else (if y.2.2 = 0 then 961232101699722076072578 else -1772656241657088070480884))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -798043402904462278056262 else 1834329279850877749858850) else (if y.2.2 = 0 then 1821440802172130988814614 else -4703584368763509327732933)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -593529101223143695178024 else 1316693278608423088230043) else (if y.2.2 = 0 then -2231359403785719456621747 else 4121845402575259280715036)))) else (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -785065697220707840540226 else 1821440802172130988814614) else (if y.2.2 = 0 then 1836782023580721455091730 else -4750115950444249017873687)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -608259023573659574324088 else 1357167046853827913683017) else (if y.2.2 = 0 then -2252084147824985727488305 else 4171461692687708138080436))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 2025484369311079354565532 else -4703584368763509327732933) else (if y.2.2 = 0 then -4750115950444249017873687 else 12286064814050120045400453)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 1575413498164643064155052 else -3516982054080123287668719) else (if y.2.2 = 0 then 5824648276620618868742046 else -10791538346858326064557206))))) else (if x.2.1 = 0 then (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 253264566581188670844168 else -593529101223143695178024) else (if y.2.2 = 0 then -608259023573659574324088 else 1575413498164643064155052)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 204757564522319977894944 else -459479399286875456393364) else (if y.2.2 = 0 then 746467688510465317300452 else -1386509104926534141678768))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -559799968212514170237612 else 1316693278608423088230043) else (if y.2.2 = 0 then 1357167046853827913683017 else -3516982054080123287668719)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -459479399286875456393364 else 1033111050977456611557117) else (if y.2.2 = 0 then -1666069298597204410924326 else 3097634376725521940699178)))) else (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 961232101699722076072578 else -2231359403785719456621747) else (if y.2.2 = 0 then -2252084147824985727488305 else 5824648276620618868742046)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 746467688510465317300452 else -1666069298597204410924326) else (if y.2.2 = 0 then 2761448309861016611723137 else -5115698590117602035123354))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -1772656241657088070480884 else 4121845402575259280715036) else (if y.2.2 = 0 then 4171461692687708138080436 else -10791538346858326064557206)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -1386509104926534141678768 else 3097634376725521940699178) else (if y.2.2 = 0 then -5115698590117602035123354 else 9481546166592913068127624))))))

private def X2_int : Matrix (BasisIndex 1 1 1) (BasisIndex 1 1 1) ℤ := Matrix.of fun x y =>
  (if x.1 = 0 then (if x.2.1 = 0 then (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 1795508013641839758 else -3763190866359649855) else (if y.2.2 = 0 then 0 else 0)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -1388650756884831189 else 3152926400346355141) else (if y.2.2 = 0 then 0 else 0))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 110164040545803425 else -225084887519727325) else (if y.2.2 = 0 then 0 else 0)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -77793421629590469 else 180566029693322524) else (if y.2.2 = 0 then 0 else 0)))) else (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 0 else 0) else (if y.2.2 = 0 then 1795508013641839758 else -3763190866359649855)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 0 else 0) else (if y.2.2 = 0 then -1388650756884831189 else 3152926400346355141))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 0 else 0) else (if y.2.2 = 0 then 110164040545803425 else -225084887519727325)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 0 else 0) else (if y.2.2 = 0 then -77793421629590469 else 180566029693322524))))) else (if x.2.1 = 0 then (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 737485201902617611 else -1543028833778118789) else (if y.2.2 = 0 then 0 else 0)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -583163871170273910 else 1331889555378241110) else (if y.2.2 = 0 then 0 else 0))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 926335775269815461 else -1945569929094126276) else (if y.2.2 = 0 then 0 else 0)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -732066450052451850 else 1662760453525637046) else (if y.2.2 = 0 then 0 else 0)))) else (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 0 else 0) else (if y.2.2 = 0 then 737485201902617611 else -1543028833778118789)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 0 else 0) else (if y.2.2 = 0 then -583163871170273910 else 1331889555378241110))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 0 else 0) else (if y.2.2 = 0 then 926335775269815461 else -1945569929094126276)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 0 else 0) else (if y.2.2 = 0 then -732066450052451850 else 1662760453525637046))))))

private def A2_int : Matrix (BasisIndex 1 1 1) (BasisIndex 1 1 1) ℤ := Matrix.of fun x y =>
  (if x.1 = 0 then (if x.2.1 = 0 then (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -431045502211785015870601901411 else 1267707996266943079656520409559) else (if y.2.2 = 0 then -26030617302937126345765643693 else -283326283802725574984192554408)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -714371787097925950075757934347 else 1254993739104192654322948865198) else (if y.2.2 = 0 then -302096620147532716038709405624 else 322071159104172983020918067326))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 720334692263306537072440143931 else -2118788644797683931787721315969) else (if y.2.2 = 0 then 43771445282946256722930179198 else 473705890613902268870802331108)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 1194040585150654727306730286623 else -2097680924667838141506583716201) else (if y.2.2 = 0 then 504589472701485322642642555489 else -538585057788470998447054635898)))) else (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 1249987133025924508644631576569 else -3674301313804653663172858773097) else (if y.2.2 = 0 then 73622522958916163718195080961 else 820035553200303037817789502864)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 2070022686113419568943518372233 else -3636471271168093731792340794792) else (if y.2.2 = 0 then 877799399873921756623986590706 else -931488115895803115552064910674))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -681090781287313349329451270213 else 2001998383428364331540578755587) else (if y.2.2 = 0 then -40068310642956116403494047524 else -446779643135057522566351632084)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -1127870424191883947075602121497 else 1981361403211576473316691228061) else (if y.2.2 = 0 then -478337941631877434469057012033 else 507484927918543517828865668190))))) else (if x.2.1 = 0 then (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 896699307057058224806078035314 else -2636350445463516257621532047838) else (if y.2.2 = 0 then 53327364475257770925577794984 else 588701587117816654031487324744)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 1485400894999693449809272013754 else -2609476706106864835878740046498) else (if y.2.2 = 0 then 629222254946755275688203565962 else -668902691619701427804867175212))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -2122185284508261227638285954267 else 6239303589924674459021132941841) else (if y.2.2 = 0 then -126159297835619794734412899350 else -1393217154367712469224928289540)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -3515402440740715426110563011551 else 6175677454707042178943577923025) else (if y.2.2 = 0 then -1489202847288400997062334563225 else 1583002588938731634041186278234)))) else (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 709132302242269629571196905518 else -2084538885965521265495039633100) else (if y.2.2 = 0 then 41829837514685947069715270349 else 465269137346763585062749224324)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 1174401439668693678382646770098 else -2063109875584877453885764091373) else (if y.2.2 = 0 then 497926743312541612696387031115 else -528527987493368227394218508592))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 85971626571577778387423522870 else -252598005705616688093326377752) else (if y.2.2 = 0 then 4953816875227862198036364183 else 56307252110270219210895417660)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 142278878496948383192356675954 else -249939568701058364558854282323) else (if y.2.2 = 0 then 60476438977305704226747938397 else -63919500873893452172521613208))))))

private def B2_int : Matrix (BasisIndex 1 1 1) (BasisIndex 1 1 1) ℤ := Matrix.of fun x y =>
  (if x.1 = 0 then (if x.2.1 = 0 then (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 1417158265858515160990959201142886351970082298 else -2617229311619436852460839916096781349097651135) else (if y.2.2 = 0 then -2396300226792192424337848763778631479785710672 else 1262479294225142391059701991479256226098924475)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -2190674363806174090499408448630683217415715022 else 5139892934415331269134533086897420347897122903) else (if y.2.2 = 0 then -1417298162465918417434978554442252460030504931 else -63869195749240308311899506158635305800905149))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -2617229311619436852460839916096781349097651135 else 4896245424447673389525517414198842671614210849) else (if y.2.2 = 0 then 3993997812559778172649157071002110802481496785 else -2085553109024361939572959772566022624561169363)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 3855000660346301064798047779180884882320551422 else -9029686620958489430836718032560936772641097201) else (if y.2.2 = 0 then 2387248355080911986349660407548438001094103236 else 62850818841798415449477465223082498526508992)))) else (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -2396300226792192424337848763778631479785710672 else 3993997812559778172649157071002110802481496785) else (if y.2.2 = 0 then 7021561542080094394077562775340916585672549290 else -3827732894785607235147983243531940172298574465)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 5017064083776203625261379790290087912774426122 else -11875593369910958815877145976316623318503011401) else (if y.2.2 = 0 then 3980958356432539777338735716943925339760270595 else 487210714736281006643470524501871568945173893))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 1262479294225142391059701991479256226098924475 else -2085553109024361939572959772566022624561169363) else (if y.2.2 = 0 then -3827732894785607235147983243531940172298574465 else 2089867364435140624035785303106113232871231917)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -2700001371738031747833595917240683742308746626 else 6394341795891188388253896985473158976821432691) else (if y.2.2 = 0 then -2165876811425349439159071778586545007511259038 else -273100249513655020549797663010599558271490790))))) else (if x.2.1 = 0 then (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -2190674363806174090499408448630683217415715022 else 3855000660346301064798047779180884882320551422) else (if y.2.2 = 0 then 5017064083776203625261379790290087912774426122 else -2700001371738031747833595917240683742308746626)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 3966762890821368211055970177597441935625010836 else -9353148136340692751145861972452787870610591806) else (if y.2.2 = 0 then 2891337041420560781676893399439645261029669868 else 266370067988430502286915273853784498295140668))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then 5139892934415331269134533086897420347897122903 else -9029686620958489430836718032560936772641097201) else (if y.2.2 = 0 then -11875593369910958815877145976316623318503011401 else 6394341795891188388253896985473158976821432691)) else (if y.2.1 = 0 then (if y.2.2 = 0 then -9353148136340692751145861972452787870610591806 else 22056718974353192535688658921925446912964312577) else (if y.2.2 = 0 then -6839454386921818985415052244590683812870851740 else -638286286827205787652634181002821021398980296)))) else (if x.2.2 = 0 then (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -1417298162465918417434978554442252460030504931 else 2387248355080911986349660407548438001094103236) else (if y.2.2 = 0 then 3980958356432539777338735716943925339760270595 else -2165876811425349439159071778586545007511259038)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 2891337041420560781676893399439645261029669868 else -6839454386921818985415052244590683812870851740) else (if y.2.2 = 0 then 2262806670296920987719169797338556279753102633 else 266192467805418886896485342386383827656526403))) else (if y.1 = 0 then (if y.2.1 = 0 then (if y.2.2 = 0 then -63869195749240308311899506158635305800905149 else 62850818841798415449477465223082498526508992) else (if y.2.2 = 0 then 487210714736281006643470524501871568945173893 else -273100249513655020549797663010599558271490790)) else (if y.2.1 = 0 then (if y.2.2 = 0 then 266370067988430502286915273853784498295140668 else -638286286827205787652634181002821021398980296) else (if y.2.2 = 0 then 266192467805418886896485342386383827656526403 else 51316123015257314411040913891726334480885745))))))

private def d_ac : ℤ := 34488723
private def d_bc : ℤ := 83374876
private def tr_M : ℤ := 1480
private def N3_val : ℤ := 297947477296079815257759848626186798165
private def N5_val : ℤ := 7522836681181605005180279618392044613017334028594060344326078871974981694

private def embAC (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) :
    Matrix (BasisIndex 1 1 1) (BasisIndex 1 1 1) ℤ :=
  Matrix.of fun x y => if x.2.1 = y.2.1 then A (x.1, x.2.2) (y.1, y.2.2) else 0

private def embC (C : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (BasisIndex 1 1 1) (BasisIndex 1 1 1) ℤ :=
  Matrix.of fun x y => if x.1 = y.1 ∧ x.2.1 = y.2.1 then C x.2.2 y.2.2 else 0

private def embBC (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) :
    Matrix (BasisIndex 1 1 1) (BasisIndex 1 1 1) ℤ :=
  Matrix.of fun x y => if x.1 = y.1 then B x.2 y.2 else 0

/-! ### Section 2: Exact integer identities verified via depth-3 case split + `norm_num` -/

private lemma sum_basis8 {α : Type*} [AddCommMonoid α] (f : BasisIndex 1 1 1 → α) :
    (∑ x : BasisIndex 1 1 1, f x) =
      f (0, 0, 0) + f (0, 0, 1) + f (0, 1, 0) + f (0, 1, 1) +
      f (1, 0, 0) + f (1, 0, 1) + f (1, 1, 0) + f (1, 1, 1) := by
  change (∑ x : Fin 2 × Fin 2 × Fin 2, f x) = _
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two]
  abel

private lemma sum_pair4 {α : Type*} [AddCommMonoid α] (f : Fin 2 × Fin 2 → α) :
    (∑ x : Fin 2 × Fin 2, f x) = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two]
  abel

private lemma M_int_eq_rank2 (x y : BasisIndex 1 1 1) :
    M_int x y = (if x = y then 4 else 0) + v0 x * v0 y + v1 x * v1 y := by
  rcases x with ⟨a1, b1, c1⟩; rcases y with ⟨a2, b2, c2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;>
    fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;>
    norm_num [M_int, v0, v1]

private lemma M_int_symm : M_intᵀ = M_int := by
  ext x y
  rw [Matrix.transpose_apply, M_int_eq_rank2, M_int_eq_rank2]
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']; ring

private lemma trace_M_int : Matrix.trace M_int = tr_M := by
  simp only [Matrix.trace, Matrix.diag, sum_basis8]
  norm_num [M_int, tr_M]

private lemma ac_int_eq (x y : Fin 2 × Fin 2) :
    ac_int x y = ∑ j : Fin 2, M_int (x.1, j, x.2) (y.1, j, y.2) := by
  rcases x with ⟨a1, c1⟩; rcases y with ⟨a2, c2⟩
  fin_cases a1 <;> fin_cases c1 <;> fin_cases a2 <;> fin_cases c2 <;>
    simp only [Fin.sum_univ_two] <;> norm_num [ac_int, M_int]

private lemma bc_int_eq (x y : Fin 2 × Fin 2) :
    bc_int x y = ∑ i : Fin 2, M_int (i, x.1, x.2) (i, y.1, y.2) := by
  rcases x with ⟨b1, c1⟩; rcases y with ⟨b2, c2⟩
  fin_cases b1 <;> fin_cases c1 <;> fin_cases b2 <;> fin_cases c2 <;>
    simp only [Fin.sum_univ_two] <;> norm_num [bc_int, M_int]

private lemma c_int_eq (x y : Fin 2) :
    c_int x y = ∑ i : Fin 2, ∑ j : Fin 2, M_int (i, j, x) (i, j, y) := by
  fin_cases x <;> fin_cases y <;>
    simp only [Fin.sum_univ_two] <;> norm_num [c_int, M_int]

private lemma ac_mul_adj : ac_int * adj_ac = d_ac • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) := by
  ext ⟨a1, c1⟩ ⟨a2, c2⟩
  fin_cases a1 <;> fin_cases c1 <;> fin_cases a2 <;> fin_cases c2 <;>
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, sum_pair4] <;>
    norm_num [ac_int, adj_ac, d_ac]

private lemma adj_mul_ac : adj_ac * ac_int = d_ac • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) := by
  ext ⟨a1, c1⟩ ⟨a2, c2⟩
  fin_cases a1 <;> fin_cases c1 <;> fin_cases a2 <;> fin_cases c2 <;>
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, sum_pair4] <;>
    norm_num [ac_int, adj_ac, d_ac]

private lemma bc_mul_adj : bc_int * adj_bc = d_bc • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) := by
  ext ⟨b1, c1⟩ ⟨b2, c2⟩
  fin_cases b1 <;> fin_cases c1 <;> fin_cases b2 <;> fin_cases c2 <;>
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, sum_pair4] <;>
    norm_num [bc_int, adj_bc, d_bc]

private lemma adj_mul_bc : adj_bc * bc_int = d_bc • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) := by
  ext ⟨b1, c1⟩ ⟨b2, c2⟩
  fin_cases b1 <;> fin_cases c1 <;> fin_cases b2 <;> fin_cases c2 <;>
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, sum_pair4] <;>
    norm_num [bc_int, adj_bc, d_bc]

set_option maxHeartbeats 800000 in
private lemma M2_eq : M_int * M_int = M2_int := by
  ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;>
    fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;>
    simp only [Matrix.mul_apply, sum_basis8] <;>
    norm_num [M_int, M2_int]

set_option maxHeartbeats 800000 in
private lemma M3_eq : M2_int * M_int = M3_int := by
  ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;>
    fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;>
    simp only [Matrix.mul_apply, sum_basis8] <;>
    norm_num [M2_int, M_int, M3_int]

set_option maxHeartbeats 800000 in
private lemma M5_eq : M3_int * M2_int = M5_int := by
  ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;>
    fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;>
    simp only [Matrix.mul_apply, sum_basis8] <;>
    norm_num [M3_int, M2_int, M5_int]

private lemma adj_ac2_eq : adj_ac * adj_ac = adj_ac2 := by
  ext ⟨a1, c1⟩ ⟨a2, c2⟩
  fin_cases a1 <;> fin_cases c1 <;> fin_cases a2 <;> fin_cases c2 <;>
    simp only [Matrix.mul_apply, sum_pair4] <;>
    norm_num [adj_ac, adj_ac2]

private lemma adj_bc2_eq : adj_bc * adj_bc = adj_bc2 := by
  ext ⟨b1, c1⟩ ⟨b2, c2⟩
  fin_cases b1 <;> fin_cases c1 <;> fin_cases b2 <;> fin_cases c2 <;>
    simp only [Matrix.mul_apply, sum_pair4] <;>
    norm_num [adj_bc, adj_bc2]

private lemma adj_bc4_eq : adj_bc2 * adj_bc2 = adj_bc4 := by
  ext ⟨b1, c1⟩ ⟨b2, c2⟩
  fin_cases b1 <;> fin_cases c1 <;> fin_cases b2 <;> fin_cases c2 <;>
    simp only [Matrix.mul_apply, sum_pair4] <;>
    norm_num [adj_bc2, adj_bc4]

private lemma c2_eq : c_int * c_int = c2_int := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num [c_int, c2_int]

set_option maxHeartbeats 800000 in
private lemma X1_eq : embAC adj_ac * embC c_int = X1_int := by
  ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;>
    fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;>
    simp only [Matrix.mul_apply, sum_basis8] <;>
    norm_num [embAC, embC, adj_ac, c_int, X1_int]

private lemma X1_transpose_eq : embC c_int * embAC adj_ac = X1_intᵀ := by
  have hac_s : (embAC adj_ac)ᵀ = embAC adj_ac := by
    ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;>
      fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;>
      norm_num [embAC, adj_ac]
  have hc_s : (embC c_int)ᵀ = embC c_int := by
    ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;>
      fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;>
      norm_num [embC, c_int]
  rw [← X1_eq, Matrix.transpose_mul, hac_s, hc_s]

set_option maxHeartbeats 800000 in
private lemma A1_eq : X1_intᵀ * M3_int = A1_int := by
  ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;>
    fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_basis8] <;>
    norm_num [X1_int, M3_int, A1_int]

set_option maxHeartbeats 800000 in
private lemma B1_eq : A1_int * X1_int = B1_int := by
  ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;>
    fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;>
    simp only [Matrix.mul_apply, sum_basis8] <;>
    norm_num [A1_int, X1_int, B1_int]

set_option maxHeartbeats 800000 in
private lemma X2_eq : embAC adj_ac2 * embC c2_int = X2_int := by
  ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;>
    fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;>
    simp only [Matrix.mul_apply, sum_basis8] <;>
    norm_num [embAC, embC, adj_ac2, c2_int, X2_int]

private lemma X2_transpose_eq : embC c2_int * embAC adj_ac2 = X2_intᵀ := by
  have hac_s : (embAC adj_ac2)ᵀ = embAC adj_ac2 := by
    ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;>
      fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;>
      norm_num [embAC, adj_ac2]
  have hc_s : (embC c2_int)ᵀ = embC c2_int := by
    ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;>
      fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;>
      norm_num [embC, c2_int]
  rw [← X2_eq, Matrix.transpose_mul, hac_s, hc_s]

set_option maxHeartbeats 800000 in
private lemma A2_eq : X2_intᵀ * M5_int = A2_int := by
  ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;>
    fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_basis8] <;>
    norm_num [X2_int, M5_int, A2_int]

set_option maxHeartbeats 800000 in
private lemma B2_eq : A2_int * X2_int = B2_int := by
  ext ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases c1 <;>
    fin_cases a2 <;> fin_cases b2 <;> fin_cases c2 <;>
    simp only [Matrix.mul_apply, sum_basis8] <;>
    norm_num [A2_int, X2_int, B2_int]

private lemma trace_N3 :
    Matrix.trace (M_int ^ 3 * embAC adj_ac * embC c_int * embBC adj_bc2 * embC c_int * embAC adj_ac) =
      N3_val := by
  have hM3 : M_int ^ 3 = M3_int := by
    rw [pow_succ, pow_two, M2_eq, M3_eq]
  rw [hM3]
  have h1 :
      M3_int * embAC adj_ac * embC c_int * embBC adj_bc2 * embC c_int * embAC adj_ac =
        (M3_int * X1_int * embBC adj_bc2) * X1_intᵀ := by
    rw [← X1_transpose_eq, ← X1_eq]
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm]
  have h2 : X1_intᵀ * (M3_int * X1_int * embBC adj_bc2) = B1_int * embBC adj_bc2 := by
    rw [← B1_eq, ← A1_eq]
    simp only [Matrix.mul_assoc]
  rw [h2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sum_basis8]
  norm_num [B1_int, embBC, adj_bc2, N3_val]

private lemma trace_N5 :
    Matrix.trace (M_int ^ 5 * embAC adj_ac2 * embC c2_int * embBC adj_bc4 * embC c2_int * embAC adj_ac2) =
      N5_val := by
  have hM5 : M_int ^ 5 = M5_int := by
    have : M_int ^ 5 = M_int ^ 3 * M_int ^ 2 := by rw [← pow_add]
    rw [this, pow_succ, pow_two, M2_eq, M3_eq, M5_eq]
  rw [hM5]
  have h1 :
      M5_int * embAC adj_ac2 * embC c2_int * embBC adj_bc4 * embC c2_int * embAC adj_ac2 =
        (M5_int * X2_int * embBC adj_bc4) * X2_intᵀ := by
    rw [← X2_transpose_eq, ← X2_eq]
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm]
  have h2 : X2_intᵀ * (M5_int * X2_int * embBC adj_bc4) = B2_int * embBC adj_bc4 := by
    rw [← B2_eq, ← A2_eq]
    simp only [Matrix.mul_assoc]
  rw [h2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sum_basis8]
  norm_num [B2_int, embBC, adj_bc4, N5_val]

/-! ### Section 3: Support power on positive definite matrices -/

private lemma spectrum_pos_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : ∀ x ∈ spectrum ℝ A, 0 < x := by
  intro x hx
  rw [hA.1.spectrum_real_eq_range_eigenvalues] at hx
  rcases hx with ⟨i, rfl⟩
  exact hA.eigenvalues_pos i

private lemma supportPower_posDef_nat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) (k : ℕ) :
    supportPower A (k : ℝ) = A ^ k := by
  unfold supportPower
  have hspec := spectrum_pos_of_posDef hA
  have hcongr : Set.EqOn (fun x : ℝ => if x = 0 then 0 else x ^ (k : ℝ)) (fun x : ℝ => x ^ k)
      (spectrum ℝ A) := by
    intro x hx
    have hxpos : 0 < x := hspec x hx
    simp [hxpos.ne', Real.rpow_natCast]
  rw [cfc_congr hcongr]
  exact cfc_pow_id (R := ℝ) A k (isSelfAdjoint_iff.mpr hA.1)

private lemma supportPower_posDef_neg_nat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hAB : A * B = 1) (hBA : B * A = 1) (k : ℕ) :
    supportPower A (-(k : ℝ)) = B ^ k := by
  unfold supportPower
  have hspec := spectrum_pos_of_posDef hA
  have hcongr : Set.EqOn (fun x : ℝ => if x = 0 then 0 else x ^ (-(k : ℝ)))
      (fun x : ℝ => (x⁻¹) ^ k) (spectrum ℝ A) := by
    intro x hx
    have hxpos : 0 < x := hspec x hx
    simp [hxpos.ne', Real.rpow_neg hxpos.le, Real.rpow_natCast, inv_pow]
  rw [cfc_congr hcongr]
  have hcont : ContinuousOn (fun x : ℝ => x⁻¹) (spectrum ℝ A) :=
    continuousOn_inv₀.mono fun x hx => (hspec x hx).ne'
  have hpow : cfc (fun x : ℝ => (x⁻¹) ^ k) A = (cfc (fun x : ℝ => x⁻¹) A) ^ k :=
    cfc_pow (R := ℝ) (fun x : ℝ => x⁻¹) k A hcont (isSelfAdjoint_iff.mpr hA.1)
  rw [hpow]
  let u : (Matrix ι ι ℂ)ˣ := ⟨A, B, hAB, hBA⟩
  have hinv : cfc (fun x : ℝ => x⁻¹) A = B := by
    simpa [u] using cfc_inv_id (R := ℝ) u (isSelfAdjoint_iff.mpr hA.1)
  rw [hinv]

/-! ### Section 4: Casting integer matrices to `ℂ` and positive definiteness -/

private noncomputable def castC {ι : Type*} (A : Matrix ι ι ℤ) : Matrix ι ι ℂ :=
  A.map (Int.castRingHom ℂ)

private lemma castC_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℤ) :
    castC (A * B) = castC A * castC B := by
  ext x y
  simp only [castC, Matrix.map_apply, Matrix.mul_apply, Int.coe_castRingHom, Int.cast_sum,
    Int.cast_mul]

private lemma castC_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (k : ℕ) :
    castC (A ^ k) = (castC A) ^ k := by
  induction k with
  | zero =>
    ext x y; simp [castC, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, castC_mul, ih]

private lemma trace_castC {ι : Type*} [Fintype ι] (A : Matrix ι ι ℤ) :
    Matrix.trace (castC A) = ((Matrix.trace A : ℤ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, castC, Matrix.map_apply, Int.coe_castRingHom, Int.cast_sum]

private noncomputable def rhoState : Matrix (BasisIndex 1 1 1) (BasisIndex 1 1 1) ℂ :=
  ((tr_M : ℂ)⁻¹) • castC M_int

private lemma trace_rhoState : Matrix.trace rhoState = 1 := by
  unfold rhoState
  rw [Matrix.trace_smul, trace_castC, trace_M_int, smul_eq_mul]
  have htr : (tr_M : ℂ) ≠ 0 := by norm_num [tr_M]
  exact inv_mul_cancel₀ htr

private lemma posDef_castC_M_int : (castC M_int).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext x y
    simp only [Matrix.conjTranspose_apply, castC, Matrix.map_apply, Int.coe_castRingHom,
      star_intCast]
    have hs := congr_fun (congr_fun M_int_symm x) y
    simp only [Matrix.transpose_apply] at hs
    rw [hs]
  · intro x hx
    have hq : star x ⬝ᵥ (castC M_int *ᵥ x) =
        ∑ i : BasisIndex 1 1 1, ∑ j : BasisIndex 1 1 1, star (x i) * (M_int i j : ℂ) * x j := by
      simp only [dotProduct, Matrix.mulVec, castC, Matrix.map_apply, Int.coe_castRingHom,
        Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hq]
    have hdecomp :
        (∑ i : BasisIndex 1 1 1, ∑ j : BasisIndex 1 1 1, star (x i) * (M_int i j : ℂ) * x j) =
          (4 : ℂ) * (∑ i : BasisIndex 1 1 1, star (x i) * x i) +
            star (∑ i : BasisIndex 1 1 1, (v0 i : ℂ) * x i) *
              (∑ j : BasisIndex 1 1 1, (v0 j : ℂ) * x j) +
            star (∑ i : BasisIndex 1 1 1, (v1 i : ℂ) * x i) *
              (∑ j : BasisIndex 1 1 1, (v1 j : ℂ) * x j) := by
      have hterm : ∀ i j : BasisIndex 1 1 1,
          star (x i) * (M_int i j : ℂ) * x j =
            (if i = j then (4 : ℂ) * (star (x i) * x i) else 0) +
              (star ((v0 i : ℂ) * x i)) * ((v0 j : ℂ) * x j) +
              (star ((v1 i : ℂ) * x i)) * ((v1 j : ℂ) * x j) := by
        intro i j
        rw [M_int_eq_rank2 i j]
        simp only [Int.cast_add, Int.cast_mul, star_mul', star_intCast]
        split_ifs with hij
        · subst hij; push_cast; ring
        · push_cast; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hdiag : (∑ i : BasisIndex 1 1 1, ∑ j : BasisIndex 1 1 1,
            if i = j then (4 : ℂ) * (star (x i) * x i) else 0) =
          (4 : ℂ) * ∑ i : BasisIndex 1 1 1, star (x i) * x i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp
      have hv0 : (∑ i : BasisIndex 1 1 1, ∑ j : BasisIndex 1 1 1,
            star ((v0 i : ℂ) * x i) * ((v0 j : ℂ) * x j)) =
          star (∑ i : BasisIndex 1 1 1, (v0 i : ℂ) * x i) *
            (∑ j : BasisIndex 1 1 1, (v0 j : ℂ) * x j) := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hv1 : (∑ i : BasisIndex 1 1 1, ∑ j : BasisIndex 1 1 1,
            star ((v1 i : ℂ) * x i) * ((v1 j : ℂ) * x j)) =
          star (∑ i : BasisIndex 1 1 1, (v1 i : ℂ) * x i) *
            (∑ j : BasisIndex 1 1 1, (v1 j : ℂ) * x j) := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [hdiag, hv0, hv1]
    rw [hdecomp]
    have hstar_eq : ∀ z : ℂ, star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
      intro z
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have hsum_real :
        (4 : ℂ) * (∑ i : BasisIndex 1 1 1, star (x i) * x i) +
          star (∑ i : BasisIndex 1 1 1, (v0 i : ℂ) * x i) *
            (∑ j : BasisIndex 1 1 1, (v0 j : ℂ) * x j) +
          star (∑ i : BasisIndex 1 1 1, (v1 i : ℂ) * x i) *
            (∑ j : BasisIndex 1 1 1, (v1 j : ℂ) * x j) =
        (((4 : ℝ) * ∑ i : BasisIndex 1 1 1, Complex.normSq (x i) +
          Complex.normSq (∑ i : BasisIndex 1 1 1, (v0 i : ℂ) * x i) +
          Complex.normSq (∑ i : BasisIndex 1 1 1, (v1 i : ℂ) * x i) : ℝ) : ℂ) := by
      simp_rw [hstar_eq]
      push_cast
      rfl
    rw [hsum_real, Complex.zero_lt_real]
    have hne : ∃ i : BasisIndex 1 1 1, x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    rcases hne with ⟨i₀, hi₀⟩
    have hns_pos : 0 < ∑ i : BasisIndex 1 1 1, Complex.normSq (x i) :=
      Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
    linarith [Complex.normSq_nonneg (∑ i : BasisIndex 1 1 1, (v0 i : ℂ) * x i),
      Complex.normSq_nonneg (∑ i : BasisIndex 1 1 1, (v1 i : ℂ) * x i)]

private lemma posDef_rhoState : rhoState.PosDef := by
  unfold rhoState
  have hpos : (0 : ℝ) < ((tr_M : ℝ)⁻¹) := by norm_num [tr_M]
  have heq : ((tr_M : ℂ)⁻¹) • castC M_int = ((tr_M : ℝ)⁻¹ : ℝ) • castC M_int := by
    ext i j; simp [Complex.real_smul]
  rw [heq]
  exact posDef_castC_M_int.smul hpos

private lemma posDef_ac :
    Matrix.PosDef (fun x y : Fin 2 × Fin 2 => ∑ j : Fin 2, rhoState (x.1, j, x.2) (y.1, j, y.2)) := by
  refine (Matrix.posDef_iff_dotProduct_mulVec (M :=
    (fun x y : Fin 2 × Fin 2 => ∑ j : Fin 2, rhoState (x.1, j, x.2) (y.1, j, y.2) :
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))).mpr ⟨?_, ?_⟩
  · ext x y
    change star (∑ j : Fin 2, rhoState (y.1, j, y.2) (x.1, j, x.2)) =
      ∑ j : Fin 2, rhoState (x.1, j, x.2) (y.1, j, y.2)
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hH := congr_fun (congr_fun posDef_rhoState.1 (x.1, j, x.2)) (y.1, j, y.2)
    simpa [Matrix.conjTranspose_apply] using hH
  · intro u hu
    let lift_u : Fin 2 → BasisIndex 1 1 1 → ℂ := fun b z => if z.2.1 = b then u (z.1, z.2.2) else 0
    have hsum : star u ⬝ᵥ ((fun x y : Fin 2 × Fin 2 =>
        ∑ j : Fin 2, rhoState (x.1, j, x.2) (y.1, j, y.2)) *ᵥ u) =
        ∑ b : Fin 2, star (lift_u b) ⬝ᵥ (rhoState *ᵥ lift_u b) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      have hterm : ∀ b : Fin 2,
          (∑ z : BasisIndex 1 1 1, star (lift_u b z) * ∑ w : BasisIndex 1 1 1, rhoState z w * lift_u b w) =
            ∑ x : Fin 2 × Fin 2, star (u x) * ∑ y : Fin 2 × Fin 2, rhoState (x.1, b, x.2) (y.1, b, y.2) * u y := by
        intro b
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
        · refine Finset.sum_congr rfl fun c1 _ => ?_
          simp only [lift_u, ↓reduceIte]
          congr 1
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
          · refine Finset.sum_congr rfl fun c2 _ => by simp
          · intro b2 _ hb2; simp [hb2]
          · intro h; exact absurd (Finset.mem_univ b) h
        · intro b1 _ hb1; simp [lift_u, hb1]
        · intro h; exact absurd (Finset.mem_univ b) h
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_mul _ _ _
    rw [hsum]
    have h0 : lift_u 0 ≠ 0 := by
      intro h0
      apply hu
      ext ⟨a, c⟩
      have := congr_fun h0 (a, 0, c)
      simpa [lift_u] using this
    have hpos0 : 0 < star (lift_u 0) ⬝ᵥ (rhoState *ᵥ lift_u 0) :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp posDef_rhoState).2 h0
    have hnn1 : 0 ≤ star (lift_u 1) ⬝ᵥ (rhoState *ᵥ lift_u 1) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp posDef_rhoState.posSemidef).2 (lift_u 1)
    rw [Fin.sum_univ_two]
    exact add_pos_of_pos_of_nonneg hpos0 hnn1

private lemma posDef_bc :
    Matrix.PosDef (fun x y : Fin 2 × Fin 2 => ∑ i : Fin 2, rhoState (i, x.1, x.2) (i, y.1, y.2)) := by
  refine (Matrix.posDef_iff_dotProduct_mulVec (M :=
    (fun x y : Fin 2 × Fin 2 => ∑ i : Fin 2, rhoState (i, x.1, x.2) (i, y.1, y.2) :
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))).mpr ⟨?_, ?_⟩
  · ext x y
    change star (∑ i : Fin 2, rhoState (i, y.1, y.2) (i, x.1, x.2)) =
      ∑ i : Fin 2, rhoState (i, x.1, x.2) (i, y.1, y.2)
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hH := congr_fun (congr_fun posDef_rhoState.1 (i, x.1, x.2)) (i, y.1, y.2)
    simpa [Matrix.conjTranspose_apply] using hH
  · intro u hu
    let lift_u : Fin 2 → BasisIndex 1 1 1 → ℂ := fun a z => if z.1 = a then u z.2 else 0
    have hsum : star u ⬝ᵥ ((fun x y : Fin 2 × Fin 2 =>
        ∑ i : Fin 2, rhoState (i, x.1, x.2) (i, y.1, y.2)) *ᵥ u) =
        ∑ a : Fin 2, star (lift_u a) ⬝ᵥ (rhoState *ᵥ lift_u a) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      have hterm : ∀ a : Fin 2,
          (∑ z : BasisIndex 1 1 1, star (lift_u a z) * ∑ w : BasisIndex 1 1 1, rhoState z w * lift_u a w) =
            ∑ x : Fin 2 × Fin 2, star (u x) * ∑ y : Fin 2 × Fin 2, rhoState (a, x.1, x.2) (a, y.1, y.2) * u y := by
        intro a
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun x _ => ?_
          simp only [lift_u, ↓reduceIte]
          congr 1
          rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
          · refine Finset.sum_congr rfl fun y _ => by simp
          · intro a2 _ ha2; simp [ha2]
          · intro h; exact absurd (Finset.mem_univ a) h
        · intro a1 _ ha1; simp [lift_u, ha1]
        · intro h; exact absurd (Finset.mem_univ a) h
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_mul _ _ _
    rw [hsum]
    have h0 : lift_u 0 ≠ 0 := by
      intro h0
      apply hu
      ext ⟨b, c⟩
      have := congr_fun h0 (0, b, c)
      simpa [lift_u] using this
    have hpos0 : 0 < star (lift_u 0) ⬝ᵥ (rhoState *ᵥ lift_u 0) :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp posDef_rhoState).2 h0
    have hnn1 : 0 ≤ star (lift_u 1) ⬝ᵥ (rhoState *ᵥ lift_u 1) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp posDef_rhoState.posSemidef).2 (lift_u 1)
    rw [Fin.sum_univ_two]
    exact add_pos_of_pos_of_nonneg hpos0 hnn1

private lemma posDef_c :
    Matrix.PosDef (fun x y : Fin 2 => ∑ i : Fin 2, ∑ j : Fin 2, rhoState (i, j, x) (i, j, y)) := by
  refine (Matrix.posDef_iff_dotProduct_mulVec (M :=
    (fun x y : Fin 2 => ∑ i : Fin 2, ∑ j : Fin 2, rhoState (i, j, x) (i, j, y) :
      Matrix (Fin 2) (Fin 2) ℂ))).mpr ⟨?_, ?_⟩
  · ext x y
    change star (∑ i : Fin 2, ∑ j : Fin 2, rhoState (i, j, y) (i, j, x)) =
      ∑ i : Fin 2, ∑ j : Fin 2, rhoState (i, j, x) (i, j, y)
    simp only [star_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hH := congr_fun (congr_fun posDef_rhoState.1 (i, j, x)) (i, j, y)
    simpa [Matrix.conjTranspose_apply] using hH
  · intro u hu
    let lift_u : Fin 2 × Fin 2 → BasisIndex 1 1 1 → ℂ :=
      fun p z => if z.1 = p.1 ∧ z.2.1 = p.2 then u z.2.2 else 0
    have hsum : star u ⬝ᵥ ((fun x y : Fin 2 =>
        ∑ i : Fin 2, ∑ j : Fin 2, rhoState (i, j, x) (i, j, y)) *ᵥ u) =
        ∑ p : Fin 2 × Fin 2, star (lift_u p) ⬝ᵥ (rhoState *ᵥ lift_u p) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      have hterm : ∀ p : Fin 2 × Fin 2,
          (∑ z : BasisIndex 1 1 1, star (lift_u p z) * ∑ w : BasisIndex 1 1 1, rhoState z w * lift_u p w) =
            ∑ x : Fin 2, star (u x) * ∑ y : Fin 2, rhoState (p.1, p.2, x) (p.1, p.2, y) * u y := by
        intro p
        rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single p.2]
          · refine Finset.sum_congr rfl fun x _ => ?_
            simp only [lift_u, and_self, ↓reduceIte]
            congr 1
            rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single p.2]
              · refine Finset.sum_congr rfl fun y _ => by simp
              · intro b2 _ hb2; simp [hb2]
              · intro h; exact absurd (Finset.mem_univ p.2) h
            · intro a2 _ ha2; simp [ha2]
            · intro h; exact absurd (Finset.mem_univ p.1) h
          · intro b1 _ hb1; simp [lift_u, hb1]
          · intro h; exact absurd (Finset.mem_univ p.2) h
        · intro a1 _ ha1; simp [lift_u, ha1]
        · intro h; exact absurd (Finset.mem_univ p.1) h
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
    rw [hsum]
    have h0 : lift_u (0, 0) ≠ 0 := by
      intro h0
      apply hu
      ext c
      have := congr_fun h0 (0, 0, c)
      simpa [lift_u] using this
    refine Finset.sum_pos'
      (fun p _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp posDef_rhoState.posSemidef).2 (lift_u p))
      ⟨(0, 0), Finset.mem_univ _,
        (Matrix.posDef_iff_dotProduct_mulVec.mp posDef_rhoState).2 h0⟩

/-! ### Section 5: Exact evaluation of `renyiConditionalInfo rhoState 3` and `5` -/

private lemma ac_eq_smul_cast :
    (fun x y : Fin 2 × Fin 2 => ∑ j : Fin 2, rhoState (x.1, j, x.2) (y.1, j, y.2)) =
      ((tr_M : ℂ)⁻¹) • castC ac_int := by
  ext x y
  simp only [rhoState, Matrix.smul_apply, smul_eq_mul, castC, Matrix.map_apply,
    Int.coe_castRingHom]
  rw [← Finset.mul_sum, ac_int_eq x y, Int.cast_sum]

private lemma bc_eq_smul_cast :
    (fun x y : Fin 2 × Fin 2 => ∑ i : Fin 2, rhoState (i, x.1, x.2) (i, y.1, y.2)) =
      ((tr_M : ℂ)⁻¹) • castC bc_int := by
  ext x y
  simp only [rhoState, Matrix.smul_apply, smul_eq_mul, castC, Matrix.map_apply,
    Int.coe_castRingHom]
  rw [← Finset.mul_sum, bc_int_eq x y, Int.cast_sum]

private lemma c_eq_smul_cast :
    (fun x y : Fin 2 => ∑ i : Fin 2, ∑ j : Fin 2, rhoState (i, j, x) (i, j, y)) =
      ((tr_M : ℂ)⁻¹) • castC c_int := by
  ext x y
  simp only [rhoState, Matrix.smul_apply, smul_eq_mul, castC, Matrix.map_apply,
    Int.coe_castRingHom]
  rw [c_int_eq x y]
  simp only [Int.cast_sum, Finset.mul_sum]

private lemma ac_inv_mul :
    (((tr_M : ℂ)⁻¹) • castC ac_int) * (((tr_M : ℂ) * (d_ac : ℂ)⁻¹) • castC adj_ac) = 1 ∧
    (((tr_M : ℂ) * (d_ac : ℂ)⁻¹) • castC adj_ac) * (((tr_M : ℂ)⁻¹) • castC ac_int) = 1 := by
  have htr : (tr_M : ℂ) ≠ 0 := by norm_num [tr_M]
  have hd : (d_ac : ℂ) ≠ 0 := by norm_num [d_ac]
  have hscalar : (tr_M : ℂ)⁻¹ * ((tr_M : ℂ) * (d_ac : ℂ)⁻¹) * (d_ac : ℂ) = 1 := by
    field_simp [htr, hd]
  have hscalar' : ((tr_M : ℂ) * (d_ac : ℂ)⁻¹) * (tr_M : ℂ)⁻¹ * (d_ac : ℂ) = 1 := by
    field_simp [htr, hd]
  have hl1 : castC (d_ac • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ)) =
      (d_ac : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    ext x y
    rw [castC, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.one_apply]
    split_ifs <;> simp
  constructor
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← castC_mul, ac_mul_adj, hl1, smul_smul,
      hscalar, one_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← castC_mul, adj_mul_ac, hl1, smul_smul,
      hscalar', one_smul]

private lemma bc_inv_mul :
    (((tr_M : ℂ)⁻¹) • castC bc_int) * (((tr_M : ℂ) * (d_bc : ℂ)⁻¹) • castC adj_bc) = 1 ∧
    (((tr_M : ℂ) * (d_bc : ℂ)⁻¹) • castC adj_bc) * (((tr_M : ℂ)⁻¹) • castC bc_int) = 1 := by
  have htr : (tr_M : ℂ) ≠ 0 := by norm_num [tr_M]
  have hd : (d_bc : ℂ) ≠ 0 := by norm_num [d_bc]
  have hscalar : (tr_M : ℂ)⁻¹ * ((tr_M : ℂ) * (d_bc : ℂ)⁻¹) * (d_bc : ℂ) = 1 := by
    field_simp [htr, hd]
  have hscalar' : ((tr_M : ℂ) * (d_bc : ℂ)⁻¹) * (tr_M : ℂ)⁻¹ * (d_bc : ℂ) = 1 := by
    field_simp [htr, hd]
  have hl1 : castC (d_bc • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ)) =
      (d_bc : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    ext x y
    rw [castC, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.one_apply]
    split_ifs <;> simp
  constructor
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← castC_mul, bc_mul_adj, hl1, smul_smul,
      hscalar, one_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← castC_mul, adj_mul_bc, hl1, smul_smul,
      hscalar', one_smul]

private lemma onAC_cast (s : ℂ) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) :
    (fun x y : BasisIndex 1 1 1 =>
        if x.2.1 = y.2.1 then (s • castC A) (x.1, x.2.2) (y.1, y.2.2) else 0) =
      s • castC (embAC A) := by
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul, castC, embAC, Matrix.map_apply, Matrix.of_apply,
    Int.coe_castRingHom]
  split_ifs <;> simp

private lemma onC_cast (s : ℂ) (C : Matrix (Fin 2) (Fin 2) ℤ) :
    (fun x y : BasisIndex 1 1 1 =>
        if x.1 = y.1 ∧ x.2.1 = y.2.1 then (s • castC C) x.2.2 y.2.2 else 0) =
      s • castC (embC C) := by
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul, castC, embC, Matrix.map_apply, Matrix.of_apply,
    Int.coe_castRingHom]
  split_ifs <;> simp

private lemma onBC_cast (s : ℂ) (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) :
    (fun x y : BasisIndex 1 1 1 =>
        if x.1 = y.1 then (s • castC B) x.2 y.2 else 0) =
      s • castC (embBC B) := by
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul, castC, embBC, Matrix.map_apply, Matrix.of_apply,
    Int.coe_castRingHom]
  split_ifs <;> simp

private lemma eval_renyi_3 :
    renyiConditionalInfo rhoState 3 =
      Real.log ((N3_val : ℝ) / ((tr_M : ℝ) * (d_ac : ℝ) ^ 2 * (d_bc : ℝ) ^ 2)) / 2 := by
  unfold renyiConditionalInfo
  have hne : (3 : ℝ) ≠ 1 := by norm_num
  rw [if_neg hne]
  dsimp only
  have h13 : ((1 : ℝ) - 3) / 2 = -((1 : ℕ) : ℝ) := by norm_num
  have h31 : ((3 : ℝ) - 1) / 2 = ((1 : ℕ) : ℝ) := by norm_num
  have hbc : (1 : ℝ) - 3 = -((2 : ℕ) : ℝ) := by norm_num
  have h3_1 : (3 : ℝ) - 1 = 2 := by norm_num
  have h3nat : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [h13, h31, hbc, h3_1]
  congr 1
  rw [h3nat]
  have hrho3 : supportPower rhoState ((3 : ℕ) : ℝ) = ((tr_M : ℂ)⁻¹ ^ 3) • castC (M_int ^ 3) := by
    rw [supportPower_posDef_nat posDef_rhoState 3]
    unfold rhoState
    rw [smul_pow, castC_pow]
  have hac1 : supportPower (fun x y : Fin 2 × Fin 2 => ∑ j : Fin 2, rhoState (x.1, j, x.2) (y.1, j, y.2)) (-((1 : ℕ) : ℝ)) =
      ((tr_M : ℂ) * (d_ac : ℂ)⁻¹) • castC adj_ac := by
    have hpd := posDef_ac
    rw [ac_eq_smul_cast] at hpd ⊢
    rw [supportPower_posDef_neg_nat hpd ac_inv_mul.1 ac_inv_mul.2 1, pow_one]
  have hc1 : supportPower (fun x y : Fin 2 => ∑ i : Fin 2, ∑ j : Fin 2, rhoState (i, j, x) (i, j, y)) ((1 : ℕ) : ℝ) =
      ((tr_M : ℂ)⁻¹) • castC c_int := by
    have hpd := posDef_c
    rw [c_eq_smul_cast] at hpd ⊢
    rw [supportPower_posDef_nat hpd 1, pow_one]
  have hbc2 : supportPower (fun x y : Fin 2 × Fin 2 => ∑ i : Fin 2, rhoState (i, x.1, x.2) (i, y.1, y.2)) (-((2 : ℕ) : ℝ)) =
      (((tr_M : ℂ) * (d_bc : ℂ)⁻¹) ^ 2) • castC adj_bc2 := by
    have hpd := posDef_bc
    rw [bc_eq_smul_cast] at hpd ⊢
    rw [supportPower_posDef_neg_nat hpd bc_inv_mul.1 bc_inv_mul.2 2, smul_pow, ← castC_pow,
      show adj_bc ^ 2 = adj_bc2 by rw [pow_two, adj_bc2_eq]]
  rw [hrho3, hac1, hc1, hbc2, onAC_cast, onC_cast, onBC_cast]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← castC_mul, Matrix.trace_smul,
    trace_castC, trace_N3, smul_eq_mul]
  have htr : (tr_M : ℂ) ≠ 0 := by norm_num [tr_M]
  have hdac : (d_ac : ℂ) ≠ 0 := by norm_num [d_ac]
  have hdbc : (d_bc : ℂ) ≠ 0 := by norm_num [d_bc]
  have hval :
      (tr_M : ℂ) * (d_ac : ℂ)⁻¹ *
          ((tr_M : ℂ)⁻¹ *
            (((tr_M : ℂ) * (d_bc : ℂ)⁻¹) ^ 2 *
              ((tr_M : ℂ)⁻¹ * ((tr_M : ℂ) * (d_ac : ℂ)⁻¹ * (tr_M : ℂ)⁻¹ ^ 3)))) *
          (N3_val : ℂ) =
        (((N3_val : ℝ) / ((tr_M : ℝ) * (d_ac : ℝ) ^ 2 * (d_bc : ℝ) ^ 2) : ℝ) : ℂ) := by
    push_cast
    field_simp [htr, hdac, hdbc]
  rw [hval, Complex.ofReal_re]

private lemma eval_renyi_5 :
    renyiConditionalInfo rhoState 5 =
      Real.log ((N5_val : ℝ) / ((tr_M : ℝ) * (d_ac : ℝ) ^ 4 * (d_bc : ℝ) ^ 4)) / 4 := by
  unfold renyiConditionalInfo
  have hne : (5 : ℝ) ≠ 1 := by norm_num
  rw [if_neg hne]
  dsimp only
  have h15 : ((1 : ℝ) - 5) / 2 = -((2 : ℕ) : ℝ) := by norm_num
  have h51 : ((5 : ℝ) - 1) / 2 = ((2 : ℕ) : ℝ) := by norm_num
  have hbc : (1 : ℝ) - 5 = -((4 : ℕ) : ℝ) := by norm_num
  have h5_1 : (5 : ℝ) - 1 = 4 := by norm_num
  have h5nat : (5 : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
  rw [h15, h51, hbc, h5_1]
  congr 1
  rw [h5nat]
  have hrho5 : supportPower rhoState ((5 : ℕ) : ℝ) = ((tr_M : ℂ)⁻¹ ^ 5) • castC (M_int ^ 5) := by
    rw [supportPower_posDef_nat posDef_rhoState 5]
    unfold rhoState
    rw [smul_pow, castC_pow]
  have hac2 : supportPower (fun x y : Fin 2 × Fin 2 => ∑ j : Fin 2, rhoState (x.1, j, x.2) (y.1, j, y.2)) (-((2 : ℕ) : ℝ)) =
      (((tr_M : ℂ) * (d_ac : ℂ)⁻¹) ^ 2) • castC adj_ac2 := by
    have hpd := posDef_ac
    rw [ac_eq_smul_cast] at hpd ⊢
    rw [supportPower_posDef_neg_nat hpd ac_inv_mul.1 ac_inv_mul.2 2, smul_pow, ← castC_pow,
      show adj_ac ^ 2 = adj_ac2 by rw [pow_two, adj_ac2_eq]]
  have hc2 : supportPower (fun x y : Fin 2 => ∑ i : Fin 2, ∑ j : Fin 2, rhoState (i, j, x) (i, j, y)) ((2 : ℕ) : ℝ) =
      ((tr_M : ℂ)⁻¹ ^ 2) • castC c2_int := by
    have hpd := posDef_c
    rw [c_eq_smul_cast] at hpd ⊢
    rw [supportPower_posDef_nat hpd 2, smul_pow, ← castC_pow,
      show c_int ^ 2 = c2_int by rw [pow_two, c2_eq]]
  have hbc4 : supportPower (fun x y : Fin 2 × Fin 2 => ∑ i : Fin 2, rhoState (i, x.1, x.2) (i, y.1, y.2)) (-((4 : ℕ) : ℝ)) =
      (((tr_M : ℂ) * (d_bc : ℂ)⁻¹) ^ 4) • castC adj_bc4 := by
    have hpd := posDef_bc
    rw [bc_eq_smul_cast] at hpd ⊢
    rw [supportPower_posDef_neg_nat hpd bc_inv_mul.1 bc_inv_mul.2 4, smul_pow, ← castC_pow]
    have hpow4 : adj_bc ^ 4 = adj_bc4 := by
      have : adj_bc ^ 4 = adj_bc ^ 2 * adj_bc ^ 2 := by rw [← pow_add]
      rw [this, pow_two, adj_bc2_eq, adj_bc4_eq]
    rw [hpow4]
  rw [hrho5, hac2, hc2, hbc4, onAC_cast, onC_cast, onBC_cast]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← castC_mul, Matrix.trace_smul,
    trace_castC, trace_N5, smul_eq_mul]
  have htr : (tr_M : ℂ) ≠ 0 := by norm_num [tr_M]
  have hdac : (d_ac : ℂ) ≠ 0 := by norm_num [d_ac]
  have hdbc : (d_bc : ℂ) ≠ 0 := by norm_num [d_bc]
  have hval :
      ((tr_M : ℂ) * (d_ac : ℂ)⁻¹) ^ 2 *
          ((tr_M : ℂ)⁻¹ ^ 2 *
            (((tr_M : ℂ) * (d_bc : ℂ)⁻¹) ^ 4 *
              ((tr_M : ℂ)⁻¹ ^ 2 * (((tr_M : ℂ) * (d_ac : ℂ)⁻¹) ^ 2 * (tr_M : ℂ)⁻¹ ^ 5)))) *
          (N5_val : ℂ) =
        (((N5_val : ℝ) / ((tr_M : ℝ) * (d_ac : ℝ) ^ 4 * (d_bc : ℝ) ^ 4) : ℝ) : ℂ) := by
    push_cast
    field_simp [htr, hdac, hdbc]
  rw [hval, Complex.ofReal_re]

theorem main_disproof : ¬ (∀ (a b c : ℕ) (state : Matrix (BasisIndex a b c) (BasisIndex a b c) ℂ),
    state.PosSemidef → Matrix.trace state = 1 →
      MonotoneOn (renyiConditionalInfo state) (Set.Ici 0)) := by
  intro hmain
  have hmono := hmain 1 1 1 rhoState posDef_rhoState.posSemidef trace_rhoState
  have hle : renyiConditionalInfo rhoState 3 ≤ renyiConditionalInfo rhoState 5 :=
    hmono (by norm_num : (3 : ℝ) ∈ Set.Ici 0) (by norm_num : (5 : ℝ) ∈ Set.Ici 0) (by norm_num)
  rw [eval_renyi_3, eval_renyi_5] at hle
  set T3 : ℝ := (N3_val : ℝ) / ((tr_M : ℝ) * (d_ac : ℝ) ^ 2 * (d_bc : ℝ) ^ 2)
  set T5 : ℝ := (N5_val : ℝ) / ((tr_M : ℝ) * (d_ac : ℝ) ^ 4 * (d_bc : ℝ) ^ 4)
  have hT5_pos : 0 < T5 := by
    dsimp only [T5]
    positivity [show (0 : ℝ) < N5_val by norm_num [N5_val],
      show (0 : ℝ) < tr_M by norm_num [tr_M],
      show (0 : ℝ) < d_ac by norm_num [d_ac],
      show (0 : ℝ) < d_bc by norm_num [d_bc]]
  have hT5_lt : T5 < T3 ^ 2 := by
    dsimp only [T3, T5]
    have hdenom_pos : 0 < (tr_M : ℝ) ^ 2 * (d_ac : ℝ) ^ 4 * (d_bc : ℝ) ^ 4 := by
      norm_num [tr_M, d_ac, d_bc]
    have hkey : (tr_M : ℝ) * (N5_val : ℝ) < (N3_val : ℝ) ^ 2 := by
      norm_num [tr_M, N3_val, N5_val]
    have h1 : (N5_val : ℝ) / ((tr_M : ℝ) * (d_ac : ℝ) ^ 4 * (d_bc : ℝ) ^ 4) =
        ((tr_M : ℝ) * (N5_val : ℝ)) / ((tr_M : ℝ) ^ 2 * (d_ac : ℝ) ^ 4 * (d_bc : ℝ) ^ 4) := by
      have htr : (tr_M : ℝ) ≠ 0 := by norm_num [tr_M]
      field_simp [htr]
    have h2 : ((N3_val : ℝ) / ((tr_M : ℝ) * (d_ac : ℝ) ^ 2 * (d_bc : ℝ) ^ 2)) ^ 2 =
        (N3_val : ℝ) ^ 2 / ((tr_M : ℝ) ^ 2 * (d_ac : ℝ) ^ 4 * (d_bc : ℝ) ^ 4) := by
      ring
    rw [h1, h2]
    exact div_lt_div_of_pos_right hkey hdenom_pos
  have hlog : Real.log T5 < Real.log (T3 ^ 2) := Real.log_lt_log hT5_pos hT5_lt
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

end OMAProof_mo_172684

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172684.main) :=
  OMAProof_mo_172684.main_disproof
