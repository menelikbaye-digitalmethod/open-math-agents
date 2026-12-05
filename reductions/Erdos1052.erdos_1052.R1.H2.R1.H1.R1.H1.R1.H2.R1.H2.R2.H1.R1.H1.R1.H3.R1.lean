import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1

/-!
The 773 branch has a restricted ordinary prime support after the fixed core is
restored. The residual equation, the 773 supplier, and the 23/31 alternatives
come from the parent reduction. H1 isolates three finite-support obstructions
on the restored exponent-thirteen balance. H2 retains every arithmetic premise
in the residual equation and only the supports left by those obstructions.
For an even exponent, an odd prime in the binary term has residue 2 modulo 3.
The ancestor's binary-source lemmas exclude it from ordinary successor factors.
Repeated squaring checks rule out the first five primes in its dyadic class
below 167772161. Three further candidates have incompatible prime successors.
A finite composite-divisor check in the doubled dyadic class gives 595591169.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1
open Finset

namespace LargeSeed

private theorem twice {p k x y : ℕ} (h : (2:ZMod p)^k = x)
    (hy : (x:ZMod p)^2 = y) : (2:ZMod p)^(k*2) = y := by
  rw [pow_mul,h,hy]

private theorem cast_order {p k : ℕ} (h : (2:ZMod p)^k=1) : 2^k ≡ 1 [MOD p] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact h

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem order23068673 : 2^(11*1048576) ≡ 1 [MOD 23068673] := by
  have a0 : (2:ZMod 23068673)^11 = (2048:ℕ) := by decide +kernel
  have a1 := twice (p:=23068673) (k:=11) (x:=2048) (y:=4194304) a0 (by decide +kernel)
  have a2 := twice (p:=23068673) (k:=(11*2)) (x:=4194304) (y:=16014616) a1 (by decide +kernel)
  have a3 := twice (p:=23068673) (k:=((11*2)*2)) (x:=16014616) (y:=15781424) a2 (by decide +kernel)
  have a4 := twice (p:=23068673) (k:=(((11*2)*2)*2)) (x:=15781424) (y:=5016693) a3 (by decide +kernel)
  have a5 := twice (p:=23068673) (k:=((((11*2)*2)*2)*2)) (x:=5016693) (y:=1542112) a4 (by decide +kernel)
  have a6 := twice (p:=23068673) (k:=(((((11*2)*2)*2)*2)*2)) (x:=1542112) (y:=6058320) a5 (by decide +kernel)
  have a7 := twice (p:=23068673) (k:=((((((11*2)*2)*2)*2)*2)*2)) (x:=6058320) (y:=13595134) a6 (by decide +kernel)
  have a8 := twice (p:=23068673) (k:=(((((((11*2)*2)*2)*2)*2)*2)*2)) (x:=13595134) (y:=7075557) a7 (by decide +kernel)
  have a9 := twice (p:=23068673) (k:=((((((((11*2)*2)*2)*2)*2)*2)*2)*2)) (x:=7075557) (y:=11127687) a8 (by decide +kernel)
  have a10 := twice (p:=23068673) (k:=(((((((((11*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=11127687) (y:=1800618) a9 (by decide +kernel)
  have a11 := twice (p:=23068673) (k:=((((((((((11*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=1800618) (y:=15466466) a10 (by decide +kernel)
  have a12 := twice (p:=23068673) (k:=(((((((((((11*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=15466466) (y:=20040063) a11 (by decide +kernel)
  have a13 := twice (p:=23068673) (k:=((((((((((((11*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=20040063) (y:=5048532) a12 (by decide +kernel)
  have a14 := twice (p:=23068673) (k:=(((((((((((((11*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=5048532) (y:=21304244) a13 (by decide +kernel)
  have a15 := twice (p:=23068673) (k:=((((((((((((((11*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=21304244) (y:=23068672) a14 (by decide +kernel)
  have a16 := twice (p:=23068673) (k:=(((((((((((((((11*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=23068672) (y:=1) a15 (by decide +kernel)
  have a17 := twice (p:=23068673) (k:=((((((((((((((((11*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=1) (y:=1) a16 (by decide +kernel)
  have a18 := twice (p:=23068673) (k:=(((((((((((((((((11*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=1) (y:=1) a17 (by decide +kernel)
  have a19 := twice (p:=23068673) (k:=((((((((((((((((((11*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=1) (y:=1) a18 (by decide +kernel)
  have a20 := twice (p:=23068673) (k:=(((((((((((((((((((11*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=1) (y:=1) a19 (by decide +kernel)
  have z : (2:ZMod 23068673)^(11*1048576)=1 := by
    rw [show 11*1048576=((((((((((((((((((((11*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2) by decide]
    exact a20
  exact cast_order z

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem order104857601 : 2^(25*1048576) ≡ 1 [MOD 104857601] := by
  have a0 : (2:ZMod 104857601)^25 = (33554432:ℕ) := by decide +kernel
  have a1 := twice (p:=104857601) (k:=25) (x:=33554432) (y:=14428406) a0 (by decide +kernel)
  have a2 := twice (p:=104857601) (k:=(25*2)) (x:=14428406) (y:=71270688) a1 (by decide +kernel)
  have a3 := twice (p:=104857601) (k:=((25*2)*2)) (x:=71270688) (y:=4069753) a2 (by decide +kernel)
  have a4 := twice (p:=104857601) (k:=(((25*2)*2)*2)) (x:=4069753) (y:=2257453) a3 (by decide +kernel)
  have a5 := twice (p:=104857601) (k:=((((25*2)*2)*2)*2)) (x:=2257453) (y:=14638609) a4 (by decide +kernel)
  have a6 := twice (p:=104857601) (k:=(((((25*2)*2)*2)*2)*2)) (x:=14638609) (y:=97472064) a5 (by decide +kernel)
  have a7 := twice (p:=104857601) (k:=((((((25*2)*2)*2)*2)*2)*2)) (x:=97472064) (y:=71598977) a6 (by decide +kernel)
  have a8 := twice (p:=104857601) (k:=(((((((25*2)*2)*2)*2)*2)*2)*2)) (x:=71598977) (y:=53168441) a7 (by decide +kernel)
  have a9 := twice (p:=104857601) (k:=((((((((25*2)*2)*2)*2)*2)*2)*2)*2)) (x:=53168441) (y:=104608024) a8 (by decide +kernel)
  have a10 := twice (p:=104857601) (k:=(((((((((25*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=104608024) (y:=3263935) a9 (by decide +kernel)
  have a11 := twice (p:=104857601) (k:=((((((((((25*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=3263935) (y:=53995428) a10 (by decide +kernel)
  have a12 := twice (p:=104857601) (k:=(((((((((((25*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=53995428) (y:=103357951) a11 (by decide +kernel)
  have a13 := twice (p:=104857601) (k:=((((((((((((25*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=103357951) (y:=69153853) a12 (by decide +kernel)
  have a14 := twice (p:=104857601) (k:=(((((((((((((25*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=69153853) (y:=95874469) a13 (by decide +kernel)
  have a15 := twice (p:=104857601) (k:=((((((((((((((25*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=95874469) (y:=33379041) a14 (by decide +kernel)
  have a16 := twice (p:=104857601) (k:=(((((((((((((((25*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=33379041) (y:=28100620) a15 (by decide +kernel)
  have a17 := twice (p:=104857601) (k:=((((((((((((((((25*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=28100620) (y:=104847361) a16 (by decide +kernel)
  have a18 := twice (p:=104857601) (k:=(((((((((((((((((25*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=104847361) (y:=104857600) a17 (by decide +kernel)
  have a19 := twice (p:=104857601) (k:=((((((((((((((((((25*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=104857600) (y:=1) a18 (by decide +kernel)
  have a20 := twice (p:=104857601) (k:=(((((((((((((((((((25*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=1) (y:=1) a19 (by decide +kernel)
  have z : (2:ZMod 104857601)^(25*1048576)=1 := by
    rw [show 25*1048576=((((((((((((((((((((25*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2) by decide]
    exact a20
  exact cast_order z

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem order111149057 : 2^(53*1048576) ≡ 1 [MOD 111149057] := by
  have a0 : (2:ZMod 111149057)^53 = (7043266:ℕ) := by decide +kernel
  have a1 := twice (p:=111149057) (k:=53) (x:=7043266) (y:=104571801) a0 (by decide +kernel)
  have a2 := twice (p:=111149057) (k:=(53*2)) (x:=104571801) (y:=83163623) a1 (by decide +kernel)
  have a3 := twice (p:=111149057) (k:=((53*2)*2)) (x:=83163623) (y:=28685878) a2 (by decide +kernel)
  have a4 := twice (p:=111149057) (k:=(((53*2)*2)*2)) (x:=28685878) (y:=1825768) a3 (by decide +kernel)
  have a5 := twice (p:=111149057) (k:=((((53*2)*2)*2)*2)) (x:=1825768) (y:=68570394) a4 (by decide +kernel)
  have a6 := twice (p:=111149057) (k:=(((((53*2)*2)*2)*2)*2)) (x:=68570394) (y:=55257585) a5 (by decide +kernel)
  have a7 := twice (p:=111149057) (k:=((((((53*2)*2)*2)*2)*2)*2)) (x:=55257585) (y:=57796457) a6 (by decide +kernel)
  have a8 := twice (p:=111149057) (k:=(((((((53*2)*2)*2)*2)*2)*2)*2)) (x:=57796457) (y:=30807079) a7 (by decide +kernel)
  have a9 := twice (p:=111149057) (k:=((((((((53*2)*2)*2)*2)*2)*2)*2)*2)) (x:=30807079) (y:=105370465) a8 (by decide +kernel)
  have a10 := twice (p:=111149057) (k:=(((((((((53*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=105370465) (y:=58904182) a9 (by decide +kernel)
  have a11 := twice (p:=111149057) (k:=((((((((((53*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=58904182) (y:=1952333) a10 (by decide +kernel)
  have a12 := twice (p:=111149057) (k:=(((((((((((53*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=1952333) (y:=80680245) a11 (by decide +kernel)
  have a13 := twice (p:=111149057) (k:=((((((((((((53*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=80680245) (y:=14295156) a12 (by decide +kernel)
  have a14 := twice (p:=111149057) (k:=(((((((((((((53*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=14295156) (y:=53552841) a13 (by decide +kernel)
  have a15 := twice (p:=111149057) (k:=((((((((((((((53*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=53552841) (y:=19436388) a14 (by decide +kernel)
  have a16 := twice (p:=111149057) (k:=(((((((((((((((53*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=19436388) (y:=97002115) a15 (by decide +kernel)
  have a17 := twice (p:=111149057) (k:=((((((((((((((((53*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=97002115) (y:=86724708) a16 (by decide +kernel)
  have a18 := twice (p:=111149057) (k:=(((((((((((((((((53*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=86724708) (y:=53354759) a17 (by decide +kernel)
  have a19 := twice (p:=111149057) (k:=((((((((((((((((((53*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=53354759) (y:=111149056) a18 (by decide +kernel)
  have a20 := twice (p:=111149057) (k:=(((((((((((((((((((53*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=111149056) (y:=1) a19 (by decide +kernel)
  have z : (2:ZMod 111149057)^(53*1048576)=1 := by
    rw [show 53*1048576=((((((((((((((((((((53*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2) by decide]
    exact a20
  exact cast_order z

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem order136314881 : 2^(65*1048576) ≡ 1 [MOD 136314881] := by
  have a0 : (2:ZMod 136314881)^65 = (63948990:ℕ) := by decide +kernel
  have a1 := twice (p:=136314881) (k:=65) (x:=63948990) (y:=37988543) a0 (by decide +kernel)
  have a2 := twice (p:=136314881) (k:=(65*2)) (x:=37988543) (y:=13874195) a1 (by decide +kernel)
  have a3 := twice (p:=136314881) (k:=((65*2)*2)) (x:=13874195) (y:=44510543) a2 (by decide +kernel)
  have a4 := twice (p:=136314881) (k:=(((65*2)*2)*2)) (x:=44510543) (y:=89725258) a3 (by decide +kernel)
  have a5 := twice (p:=136314881) (k:=((((65*2)*2)*2)*2)) (x:=89725258) (y:=3038754) a4 (by decide +kernel)
  have a6 := twice (p:=136314881) (k:=(((((65*2)*2)*2)*2)*2)) (x:=3038754) (y:=55833576) a5 (by decide +kernel)
  have a7 := twice (p:=136314881) (k:=((((((65*2)*2)*2)*2)*2)*2)) (x:=55833576) (y:=60116513) a6 (by decide +kernel)
  have a8 := twice (p:=136314881) (k:=(((((((65*2)*2)*2)*2)*2)*2)*2)) (x:=60116513) (y:=15570259) a7 (by decide +kernel)
  have a9 := twice (p:=136314881) (k:=((((((((65*2)*2)*2)*2)*2)*2)*2)*2)) (x:=15570259) (y:=84710844) a8 (by decide +kernel)
  have a10 := twice (p:=136314881) (k:=(((((((((65*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=84710844) (y:=3219489) a9 (by decide +kernel)
  have a11 := twice (p:=136314881) (k:=((((((((((65*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=3219489) (y:=134814524) a10 (by decide +kernel)
  have a12 := twice (p:=136314881) (k:=(((((((((((65*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=134814524) (y:=103497496) a11 (by decide +kernel)
  have a13 := twice (p:=136314881) (k:=((((((((((((65*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=103497496) (y:=95274502) a12 (by decide +kernel)
  have a14 := twice (p:=136314881) (k:=(((((((((((((65*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=95274502) (y:=40972877) a13 (by decide +kernel)
  have a15 := twice (p:=136314881) (k:=((((((((((((((65*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=40972877) (y:=2113537) a14 (by decide +kernel)
  have a16 := twice (p:=136314881) (k:=(((((((((((((((65*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=2113537) (y:=136314880) a15 (by decide +kernel)
  have a17 := twice (p:=136314881) (k:=((((((((((((((((65*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=136314880) (y:=1) a16 (by decide +kernel)
  have a18 := twice (p:=136314881) (k:=(((((((((((((((((65*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=1) (y:=1) a17 (by decide +kernel)
  have a19 := twice (p:=136314881) (k:=((((((((((((((((((65*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=1) (y:=1) a18 (by decide +kernel)
  have a20 := twice (p:=136314881) (k:=(((((((((((((((((((65*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=1) (y:=1) a19 (by decide +kernel)
  have z : (2:ZMod 136314881)^(65*1048576)=1 := by
    rw [show 65*1048576=((((((((((((((((((((65*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2) by decide]
    exact a20
  exact cast_order z

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem order155189249 : 2^(37*1048576) ≡ 1 [MOD 155189249] := by
  have a0 : (2:ZMod 155189249)^37 = (96468107:ℕ) := by decide +kernel
  have a1 := twice (p:=155189249) (k:=37) (x:=96468107) (y:=91812059) a0 (by decide +kernel)
  have a2 := twice (p:=155189249) (k:=(37*2)) (x:=91812059) (y:=11438737) a1 (by decide +kernel)
  have a3 := twice (p:=155189249) (k:=((37*2)*2)) (x:=11438737) (y:=147835048) a2 (by decide +kernel)
  have a4 := twice (p:=155189249) (k:=(((37*2)*2)*2)) (x:=147835048) (y:=43125656) a3 (by decide +kernel)
  have a5 := twice (p:=155189249) (k:=((((37*2)*2)*2)*2)) (x:=43125656) (y:=103779556) a4 (by decide +kernel)
  have a6 := twice (p:=155189249) (k:=(((((37*2)*2)*2)*2)*2)) (x:=103779556) (y:=132068287) a5 (by decide +kernel)
  have a7 := twice (p:=155189249) (k:=((((((37*2)*2)*2)*2)*2)*2)) (x:=132068287) (y:=29667634) a6 (by decide +kernel)
  have a8 := twice (p:=155189249) (k:=(((((((37*2)*2)*2)*2)*2)*2)*2)) (x:=29667634) (y:=111125287) a7 (by decide +kernel)
  have a9 := twice (p:=155189249) (k:=((((((((37*2)*2)*2)*2)*2)*2)*2)*2)) (x:=111125287) (y:=149848330) a8 (by decide +kernel)
  have a10 := twice (p:=155189249) (k:=(((((((((37*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=149848330) (y:=79905871) a9 (by decide +kernel)
  have a11 := twice (p:=155189249) (k:=((((((((((37*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=79905871) (y:=52446621) a10 (by decide +kernel)
  have a12 := twice (p:=155189249) (k:=(((((((((((37*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=52446621) (y:=90148366) a11 (by decide +kernel)
  have a13 := twice (p:=155189249) (k:=((((((((((((37*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=90148366) (y:=152599520) a12 (by decide +kernel)
  have a14 := twice (p:=155189249) (k:=(((((((((((((37*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=152599520) (y:=37708657) a13 (by decide +kernel)
  have a15 := twice (p:=155189249) (k:=((((((((((((((37*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=37708657) (y:=57854036) a14 (by decide +kernel)
  have a16 := twice (p:=155189249) (k:=(((((((((((((((37*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=57854036) (y:=38421088) a15 (by decide +kernel)
  have a17 := twice (p:=155189249) (k:=((((((((((((((((37*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=38421088) (y:=2391872) a16 (by decide +kernel)
  have a18 := twice (p:=155189249) (k:=(((((((((((((((((37*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=2391872) (y:=155189248) a17 (by decide +kernel)
  have a19 := twice (p:=155189249) (k:=((((((((((((((((((37*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=155189248) (y:=1) a18 (by decide +kernel)
  have a20 := twice (p:=155189249) (k:=(((((((((((((((((((37*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)) (x:=1) (y:=1) a19 (by decide +kernel)
  have z : (2:ZMod 155189249)^(37*1048576)=1 := by
    rw [show 37*1048576=((((((((((((((((((((37*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2)*2) by decide]
    exact a20
  exact cast_order z

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem lower {q : ℕ} (prime : q.Prime) (hr : q%2097152=1) (h3 : q%3=2)
    (order : ∀ t : ℕ, Odd t → ¬ 2^(t*1048576) % q = 1 % q) : 167772161 ≤ q := by
  by_contra! small
  obtain ⟨z,hz,hq⟩ : ∃ z : ℕ, z ≤ 25 ∧ q=6291456*z+4194305 := by
    let k := q / 2097152
    have eqk : q=2097152*k+1 := by dsimp [k]; omega
    have km : k%3=2 := by
      have hk : (2097152*k+1)%3=2 := eqk ▸ h3
      rw [Nat.add_mod, Nat.mul_mod] at hk
      norm_num only [Nat.reduceMod] at hk
      have lim := Nat.mod_lt k (by decide : 0<3)
      omega
    refine ⟨k/3, ?_, ?_⟩ <;> omega
  clear hr h3 small
  interval_cases z <;> norm_num only [Nat.reduceMul, Nat.reduceAdd] at hq <;> subst q
  · rcases (Nat.dvd_prime prime).mp (by decide : 5 ∣ 4194305) with h | h <;> omega
  · rcases (Nat.dvd_prime prime).mp (by decide : 11 ∣ 10485761) with h | h <;> omega
  · rcases (Nat.dvd_prime prime).mp (by decide : 97 ∣ 16777217) with h | h <;> omega
  · exact order 11 (by decide) order23068673
  · rcases (Nat.dvd_prime prime).mp (by decide : 37 ∣ 29360129) with h | h <;> omega
  · rcases (Nat.dvd_prime prime).mp (by decide : 5 ∣ 35651585) with h | h <;> omega
  · rcases (Nat.dvd_prime prime).mp (by decide : 7 ∣ 41943041) with h | h <;> omega
  · rcases (Nat.dvd_prime prime).mp (by decide : 647 ∣ 48234497) with h | h <;> omega
  · rcases (Nat.dvd_prime prime).mp (by decide : 17 ∣ 54525953) with h | h <;> omega
  · rcases (Nat.dvd_prime prime).mp (by decide : 107 ∣ 60817409) with h | h <;> omega
  · rcases (Nat.dvd_prime prime).mp (by decide : 5 ∣ 67108865) with h | h <;> omega
  · rcases (Nat.dvd_prime prime).mp (by decide : 6011 ∣ 73400321) with h | h <;> omega
  · rcases (Nat.dvd_prime prime).mp (by decide : 11 ∣ 79691777) with h | h <;> omega
  · rcases (Nat.dvd_prime prime).mp (by decide : 7 ∣ 85983233) with h | h <;> omega
  · rcases (Nat.dvd_prime prime).mp (by decide : 13 ∣ 92274689) with h | h <;> omega
  · rcases (Nat.dvd_prime prime).mp (by decide : 5 ∣ 98566145) with h | h <;> omega
  · exact order 25 (by decide) order104857601
  · exact order 53 (by decide) order111149057
  · rcases (Nat.dvd_prime prime).mp (by decide : 3907 ∣ 117440513) with h | h <;> omega
  · rcases (Nat.dvd_prime prime).mp (by decide : 101 ∣ 123731969) with h | h <;> omega
  · rcases (Nat.dvd_prime prime).mp (by decide : 5 ∣ 130023425) with h | h <;> omega
  · exact order 65 (by decide) order136314881
  · rcases (Nat.dvd_prime prime).mp (by decide : 9871 ∣ 142606337) with h | h <;> omega
  · rcases (Nat.dvd_prime prime).mp (by decide : 11 ∣ 148897793) with h | h <;> omega
  · exact order 37 (by decide) order155189249
  · rcases (Nat.dvd_prime prime).mp (by decide : 5 ∣ 161480705) with h | h <;> omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem binary_lower {q a : ℕ} (prime : q.Prime) (hr : q%2097152=1)
    (h3 : q%3=2) (hd : 1048576 ∣ a) (hb : q ∣ 2^a+1) : 167772161 ≤ q := by
  apply lower prime hr h3
  intro t ht hc
  have hcast := (ZMod.natCast_eq_natCast_iff' (2^(t*1048576)) 1 q).mpr hc
  push_cast at hcast
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr hb
  push_cast at hz
  have neg : (2 : ZMod q)^a = -1 := eq_neg_of_add_eq_zero_left hz
  obtain ⟨l,hl⟩ := hd
  have hu := congrArg (fun z : ZMod q => z^t) neg
  have hv := congrArg (fun z : ZMod q => z^l) hcast
  change ((2 : ZMod q)^a)^t = (-1)^t at hu
  change ((2 : ZMod q)^(t*1048576))^l = 1^l at hv
  rw [← pow_mul, ht.neg_one_pow] at hu
  rw [← pow_mul, one_pow] at hv
  rw [hl, show 1048576*l*t=t*1048576*l by ring, hv] at hu
  have hzero : (2 : ZMod q) = 0 := by linear_combination hu
  have hdiv := (ZMod.natCast_eq_zero_iff 2 q).mp hzero
  have hq := Nat.le_of_dvd (by decide : 0<2) hdiv
  have htwo := prime.two_le
  omega


end LargeSeed

private theorem dyadic_order {p k : ℕ} [Fact p.Prime] {w : ZMod p}
    (hp : p ≠ 2) (hw : w ^ (2^k) = -1) : 2^(k+1) ∣ p-1 := by
  have hp' : p.Prime := Fact.out
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro h
    exact hp ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hne : (-1 : ZMod p) ≠ 1 := fun h => htwo (by linear_combination -h)
  have horder : orderOf w = 2^(k+1) := orderOf_eq_prime_pow (p := 2) (n := k)
    (by rw [hw]; exact hne) (by rw [pow_succ,pow_mul,hw]; norm_num)
  have h0 : w ≠ 0 := by
    intro h; rw [h,zero_pow (pow_ne_zero k (by decide : (2:ℕ) ≠ 0))] at hw
    exact one_ne_zero (neg_eq_zero.mp hw.symm)
  rw [←horder]; exact ZMod.orderOf_dvd_card_sub_one h0

theorem double_congruence {q a : ℕ} (prime : q.Prime) (hq2 : q ≠ 2)
    (base : q % 2097152 = 1) (phase : 1048576 ∣ a) (bin : q ∣ 2^a+1) :
    q % 4194304 = 1 := by
  let : Fact q.Prime := ⟨prime⟩
  have h8 : q % 8 = 1 := by omega
  obtain ⟨z,hz⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl h8)
  have square : z^2 = (2:ZMod q) := by simpa only [pow_two] using hz.symm
  obtain ⟨t,ht⟩ := phase
  have castzero := (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr bin
  push_cast at castzero
  have neg : (2:ZMod q)^a = -1 := eq_neg_of_add_eq_zero_left castzero
  have lift : (z^t)^(2^21) = -1 := by
    calc
      (z^t)^(2^21) = (z^2)^a := by
        rw [← pow_mul, ← pow_mul, ht]
        congr 1
        ring
      _ = -1 := by rw [square,neg]
  have dv := dyadic_order hq2 lift
  change 4194304 ∣ q-1 at dv
  exact (Nat.modEq_iff_dvd' prime.one_lt.le).2 dv |>.symm

/-- At an even exponent in this phase, every binary prime divides a number
of the form 2^(2^20*t)+1 and has residue one modulo 2^22. The square-root
lift is the classical Fermat-factor argument used at a lower exponent by
@Denyven in #48073. -/
private theorem all_binary_congruence {m q : ℕ} (hm : 0 < m)
    (hi : 1048576 ∣ m) (hq : q.Prime) (hb : q ∣ 2^m+1) : q%4194304=1 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 hm.ne')).mp hb)
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨t, ht⟩ := hi
  have zz := (ZMod.natCast_eq_zero_iff (2^m+1) q).mpr hb
  push_cast at zz
  have hz : ((2:ZMod q)^t)^(2^20) = -1 := by
    rw [←pow_mul,mul_comm t (2^20)]
    change (2:ZMod q)^(1048576*t) = -1
    rw [←ht]
    exact eq_neg_of_add_eq_zero_left zz
  have dv := dyadic_order hq2 hz
  change 2097152 ∣ q-1 at dv
  have hres : q%2097152=1 := (Nat.modEq_iff_dvd' hq.one_lt.le).2 dv |>.symm
  exact double_congruence hq hq2 hres ⟨t,ht⟩ hb

namespace LargeSeedProgression
set_option maxHeartbeats 1000000 in
theorem next_bound {q : ℕ} (prime : q.Prime) (base : q%4194304=1)
    (mod3 : q%3=2) (lo : 167772161≤q) (h1 : q≠167772161)
    (h2 : q≠230686721) (h3 : q≠469762049) : 595591169≤q := by
  by_contra! small
  let k := q/4194304
  have eqk : q=4194304*k+1 := by dsimp [k]; omega
  have km : k%3=1 := by
    have first : k ≡ 4194304*k [MOD 3] := by
      simpa only [one_mul] using (Nat.ModEq.mul_right k (show 1 ≡ 4194304 [MOD 3] by decide))
    have reduced : k+1 ≡ 1+1 [MOD 3] := (first.add_right 1).trans (eqk ▸ mod3)
    exact Nat.ModEq.add_right_cancel' 1 reduced
  obtain ⟨j,hidx,eq⟩ : ∃ j : ℕ, j < 34 ∧ q=167772161+12582912*j := by
    have div := Nat.mod_add_div k 3
    rw [km] at div
    refine ⟨k/3-13, ?_, ?_⟩ <;> omega
  have census : ∀ i : Fin 34, let v := 167772161+12582912*i.val
      v=167772161 ∨ v=230686721 ∨ v=469762049 ∨
      let d := ([1, 281, 5, 113, 7, 1, 191, 5, 17, 1471, 19, 7, 5, 593, 2677, 11, 89, 5, 7, 179, 13, 6317, 5, 7937, 1, 7, 11, 5, 311, 19, 20771, 41, 5, 13] : List ℕ)[i.val]?.getD 1
      1<d ∧ d<v ∧ v%d=0 := by decide +kernel
  have hit := census ⟨j,hidx⟩
  dsimp only at hit
  rw [←eq] at hit
  rcases hit with known|known|known|⟨hd1,hdq,hd⟩
  · exact h1 known
  · exact h2 known
  · exact h3 known
  · rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero hd) with h|h
    · exact (Nat.ne_of_gt hd1) h
    · exact (Nat.ne_of_lt hdq) h
end LargeSeedProgression

namespace Supplier773
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

/-- The factor 7 is already supplied by 13, and no ordinary successor can supply 5 twice. -/
theorem next_seeds_not_mem {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*(∏ p ∈ P,(p+1)) = 2^(a+1)*3^13*(∏ p ∈ P,p))
    (h13 : 13 ∈ P) : 230686721 ∉ P ∧ 469762049 ∉ P := by
  obtain ⟨_,_,S3,_,_,S6,_⟩ := facts hP (prime_dvd_prime_pow (z:=3) (e:=13) Nat.prime_three) E
  constructor
  · intro hq
    have eq := S3 7 (by decide) (by decide) (by decide) 230686721 hq 13 h13 (by decide) (by decide)
    exact (by decide : (230686721:ℕ) ≠ 13) eq
  · intro hq
    exact S6 5 (by decide) (by decide) (by decide) 469762049 hq (by decide)

end Supplier773

namespace Supplier773

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16000 in
/-- The successor of 167772161 forces a second supplier of 103 besides 617. -/
theorem first_seed_not_mem {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^13)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^13*(∏ p ∈ P, p))
    (h617 : 617 ∈ P) : 167772161 ∉ P := by
  intro hq
  obtain ⟨S1, _, S3, _⟩ := facts hP (prime_dvd_prime_pow (z := 3) (e := 13) Nat.prime_three) E
  have hprime : Nat.Prime 27962027 := by norm_num
  have ht : 27962027 ∈ P := S1 _ hprime (by decide) (by decide) _ hq (by decide)
  have heq := S3 103 (by norm_num) (by decide) (by decide) _ ht _ h617 (by decide) (by decide)
  exact (by decide : (27962027 : ℕ) ≠ 617) heq

end Supplier773

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow exists_prime_mod3)

/-- A residue-two binary factor enters the restored support and has its slot
already occupied by that factor of the binary term. -/
private theorem even_binary_factor {P : Finset ℕ} {m k : ℕ} (hm : 0 < m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+3^13)*(∏p∈P,(p+1))=2^(m+1)*3^13*(∏p∈P,p))
    (ev : m%2=0) (hi : 2^k ∣ m) :
    ∃ q ∈ P, q.Prime ∧ q%3=2 ∧ q%(2^(k+1))=1 ∧ q∣2^m+1 ∧ ∀ p∈P, ¬q∣p+1 := by
  obtain ⟨_,sin,_,sout,_,_,_,_⟩ := facts hP (prime_dvd_prime_pow (z:=3) (e:=13) (by norm_num)) E
  have mm : (2^m+1)%3=2 := by
    have eq : m=2*(m/2) := by omega
    rw [eq,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨q,hq,hb,hmod⟩ := exists_prime_mod3 _ mm
  have hq2 : q≠2 := by
    rintro rfl
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 hm.ne')).mp hb)
  have hn3 : q∉({3}:Finset ℕ) := by simpa using (show q≠3 by omega)
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨t,ht⟩ := hi
  have zz := (ZMod.natCast_eq_zero_iff (2^m+1) q).mpr hb
  push_cast at zz
  have hz : ((2:ZMod q)^t)^(2^k) = -1 := by
    rw [←pow_mul,mul_comm t (2^k), ←ht]; exact eq_neg_of_add_eq_zero_left zz
  have dv : 2^(k+1) ∣ q-1 := dyadic_order hq2 hz
  have hm1 : 1 < 2^(k+1) := by
    rw [pow_succ]; have : 0 < (2:ℕ)^k := by positivity
    omega
  have heq : 1 ≡ q [MOD 2^(k+1)] := (Nat.modEq_iff_dvd' hq.one_lt.le).2 dv
  have hr : q%(2^(k+1))=1 :=
    (show q % (2^(k+1)) = 1 % (2^(k+1)) from heq.symm).trans (Nat.mod_eq_of_lt hm1)
  exact ⟨q,sin q hq hq2 hn3 hb,hq,hmod,hr,hb,sout q hq hq2 hn3 hb⟩


set_option maxRecDepth 4096 in
private theorem restore_support {a : ℕ} {V : Finset ℕ}
    (hV : ∀ p ∈ V, p.Prime ∧ p ∉ ({2,3,5,7,11,13,17,19,43,103,257,617,773,398581} : Finset ℕ))
    (h : (2^a+1)*2^20*(∏p ∈ V, (p+1)) = 2^(a+1)*(3^6*773)*(∏p ∈ V,p)) :
    let F := ({5,7,11,13,17,19,43,103,617,773,398581} : Finset ℕ)
    let P := V ∪ F
    F ⊆ P ∧
    (∀ q, q ∉ F → (q ∈ P ↔ q ∈ V)) ∧
    (∀ q ∈ P, q.Prime ∧ q ≠ 2) ∧ 3 ∉ P ∧ 257 ∉ P ∧
    (2^a+1)*(1+3^13)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^13*(∏ p ∈ P, p) := by
  let F := ({5,7,11,13,17,19,43,103,617,773,398581} : Finset ℕ)
  let excluded := ({2,3,5,7,11,13,17,19,43,103,257,617,773,398581} : Finset ℕ)
  dsimp only
  have sub : F ⊆ excluded := by decide +kernel
  have hd : Disjoint V F := disjoint_left.mpr fun _ hp hx => (hV _ hp).2 (sub hx)
  have valid : ∀ q ∈ F, q.Prime ∧ q ≠ 2 := by
    intro q hq
    simp only [F,mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;> norm_num
  have absent (q : ℕ) (he : q ∈ excluded) (hf : q ∉ F) : q ∉ V ∪ F := by
    intro hq
    rcases mem_union.mp hq with hv | hmem
    · exact (hV q hv).2 he
    · exact hf hmem
  refine ⟨subset_union_right, ?_, ?_, absent 3 (by decide) (by decide),
    absent 257 (by decide) (by decide), ?_⟩
  · intro q hq
    exact ⟨fun hm => (mem_union.mp hm).resolve_right hq, mem_union_left _⟩
  · intro q hq
    rcases mem_union.mp hq with hv | hf
    · refine ⟨(hV q hv).1, ?_⟩
      rintro rfl
      exact (hV 2 hv).2 (by decide)
    · exact valid q hf
  · rw [prod_union hd, prod_union hd]
    have L : (1+3^13)*(∏ p ∈ F, (p+1)) = 2^20*3850905168599788464165 := by decide +kernel
    have R : 3^13*(∏ p ∈ F, p) = (3^6*773)*3850905168599788464165 := by decide +kernel
    calc
      _ = (2^a+1)*((1+3^13)*(∏ p ∈ F, (p+1)))*(∏ p ∈ V,(p+1)) := by ring
      _ = ((2^a+1)*2^20*(∏ p ∈ V,(p+1)))*3850905168599788464165 := by rw [L]; ring
      _ = (2^(a+1)*(3^6*773)*(∏ p ∈ V,p))*3850905168599788464165 := congrArg (·*_) h
      _ = 2^(a+1)*(3^13*(∏ p ∈ F,p))*(∏ p ∈ V,p) := by rw [R]; ring
      _ = _ := by ring

/-- Three conditional exclusions for the restored ordinary-prime support. -/
def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), 512 ≤ a →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    ({5,7,11,13,17,19,43,103,617,773,398581} : Finset ℕ) ⊆ P → 3 ∉ P → 257 ∉ P →
    (Odd a ∨ 1048576 ∣ a) →
    (2^a+1)*(1+3^13)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^13*(∏ p ∈ P, p) →
    ((23 ∈ P ∧ 31 ∉ P) ∨ (31 ∈ P ∧ 23 ∉ P)) →
    (23 ∈ P → 53 ∉ P) ∧ (31 ∈ P → 47 ∈ P ∨ (61 ∈ P ∧ (53 ∈ P ∨ 71 ∈ P)))

/-- Boundedness for the two remaining families of residual supports. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ (a : ℕ) (V : Finset ℕ), 16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (Odd a ∨ 1048576∣a) →
    (∀p∈V,p.Prime ∧ p∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ)) →
    (¬11∣2^a+1 ∧ ¬43∣2^a+1) →
    (2^a+1)*2^20*(∏p∈V,(p+1))=2^(a+1)*(3^6*773)*(∏p∈V,p) →
    (∀p∈V,¬11∣p+1 ∧ ¬43∣p+1) → (¬773∣2^a+1) → (∃r∈V,773∣r+1 ∧ 4637≤r ∧ (100000<r ∨ r∈({4637,13913,27827,72661,81937}:Finset ℕ))) →
    (Even a → ∀ r : ℕ, r.Prime → r ∣ 2^a+1 → r%4194304=1) →
    (Even a → ∃ q ∈ V, q.Prime ∧ 595591169 ≤ q ∧ q%4194304=1 ∧ q%3=2 ∧ q∣2^a+1 ∧
      ∀ p ∈ V ∪ ({5,7,11,13,17,19,43,103,617,773,398581} : Finset ℕ), ¬q∣p+1) →
    ((23∈V ∧ 31∉V ∧ 53∉V) ∨ (31∈V ∧ 23∉V ∧ (47∈V ∨ (61∈V ∧ (53∈V ∨ 71∈V))))) → a≤M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1.H3 := by
  intro supportLaw residual
  obtain ⟨M, bound⟩ := residual
  refine ⟨max 511 M, ?_⟩
  intro a V ha bands phase primes binary balance shifted no773 supplier xor
  by_cases small : a ≤ 511
  · exact small.trans (le_max_left _ _)
  let P := V ∪ ({5,7,11,13,17,19,43,103,617,773,398581} : Finset ℕ)
  obtain ⟨core, mem_iff, hP, h3, h257, full⟩ := restore_support primes balance
  have transfer (q : ℕ) (hq : q ∉ ({5,7,11,13,17,19,43,103,617,773,398581} : Finset ℕ)) : q ∈ P ↔ q ∈ V := mem_iff q hq
  have mem23 := transfer 23 (by decide)
  have mem31 := transfer 31 (by decide)
  have sides : (23 ∈ P ∧ 31 ∉ P) ∨ (31 ∈ P ∧ 23 ∉ P) := by
    simpa only [mem23,mem31] using xor
  have allCong : (Even a → ∀ r : ℕ, r.Prime → r ∣ 2^a+1 → r%4194304=1) := by
    intro he r hprime hbin
    have parity := Nat.even_iff.mp he
    have hi := phase.resolve_left (fun h => by have := Nat.odd_iff.mp h; omega)
    exact all_binary_congruence (by omega) hi hprime hbin
  have seed : (Even a → ∃ q ∈ V, q.Prime ∧ 595591169 ≤ q ∧ q%4194304=1 ∧ q%3=2 ∧ q∣2^a+1 ∧
      ∀ p ∈ V ∪ ({5,7,11,13,17,19,43,103,617,773,398581} : Finset ℕ), ¬q∣p+1) := by
    intro even
    have parity := Nat.even_iff.mp even
    have hi : 1048576 ∣ a := phase.resolve_left (fun h => by have := Nat.odd_iff.mp h; omega)
    obtain ⟨q,hqP,hq,h3q,hdy,hbin,unused⟩ :=
      even_binary_factor (P := P) (k := 20) (by omega) hP full parity hi
    have hbase := LargeSeed.binary_lower hq hdy h3q hi hbin
    have hdoubled := allCong even q hq hbin
    have notFirst := Supplier773.first_seed_not_mem hP full (core (by decide))
    obtain ⟨notSecond,notThird⟩ := Supplier773.next_seeds_not_mem hP full (core (by decide))
    have hmin := LargeSeedProgression.next_bound hq hdoubled h3q hbase
      (fun e => notFirst (e ▸ hqP)) (fun e => notSecond (e ▸ hqP)) (fun e => notThird (e ▸ hqP))
    have fixedSmall : ∀ r ∈ ({5,7,11,13,17,19,43,103,617,773,398581} : Finset ℕ), r < 595591169 := by decide +kernel
    have hqF : q ∉ ({5,7,11,13,17,19,43,103,617,773,398581} : Finset ℕ) := fun h => (not_lt_of_ge hmin) (fixedSmall q h)
    exact ⟨q,(transfer q hqF).mp hqP,hq,hmin,hdoubled,h3q,hbin,unused⟩
  have remaining := supportLaw a P (by omega) hP core h3 h257 phase full sides
  rw [mem23,mem31,transfer 47 (by decide),transfer 53 (by decide),
    transfer 61 (by decide),transfer 71 (by decide)] at remaining
  refine (bound a V ha bands phase primes binary balance shifted no773 supplier allCong seed ?_).trans (le_max_right _ _)
  rcases xor with ⟨yes,no⟩ | ⟨yes,no⟩
  · exact Or.inl ⟨yes,no,remaining.1 yes⟩
  · exact Or.inr ⟨yes,no,remaining.2 yes⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1
