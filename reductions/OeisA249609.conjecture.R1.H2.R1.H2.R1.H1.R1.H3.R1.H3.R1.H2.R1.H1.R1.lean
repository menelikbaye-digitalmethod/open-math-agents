import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

namespace PascalCompleteLowColumns
open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

private lemma extend_pow_mod {n r d m s : ℕ} (b : ℕ) (h : 2^n ≡ r [MOD d])
    (hm : n+n+b = m) (hs : (r*r*2^b)%d = s) : 2^m ≡ s [MOD d] := by
  subst m s
  rw [pow_add, pow_add]
  exact ((h.mul h).mul (Nat.ModEq.refl _)).trans (Nat.mod_modEq _ _).symm


set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private lemma falling21 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    ([(false, 0), (false, 2432902008176640000), (true, 1237940030532432238137524224), (false, 13803759753640703999), (true, 1237940026414449029748135424), (false, 8037811822645051775), (true, 1237940035685400756951517024), (false, 1206647803780373359), (true, 1237940038974046631737733584), (false, 63030812099294895), (true, 1237940039275237975033612774), (false, 1307535010540394), (true, 1237940039285244689716224694), (false, 11310276995380), (true, 1237940039285379518787939724), (false, 40171771629), (true, 1237940039285380273226843404), (false, 53327945), (true, 1237940039285380274897867374), (false, 20614), (true, 1237940039285380274899124014), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 21 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899124014) 20614) 1237940039285380274897867374) 53327945) 1237940039285380273226843404) 40171771629) 1237940039285379518787939724) 11310276995380) 1237940039285244689716224694) 1307535010540394) 1237940039275237975033612774) 63030812099294895) 1237940038974046631737733584) 1206647803780373359) 1237940035685400756951517024) 8037811822645051775) 1237940026414449029748135424) 13803759753640703999) 1237940030532432238137524224) 2432902008176640000) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        rw [f21]
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring

private lemma period21 : 2^321489000 ≡ 1 [MOD 194896477400625] := by
  have h1 : 2^1 ≡ 2 [MOD 194896477400625] := by decide
  have h2 : 2^2 ≡ 4 [MOD 194896477400625] := extend_pow_mod 0 h1 (by decide) (by decide)
  have h4 : 2^4 ≡ 16 [MOD 194896477400625] := extend_pow_mod 0 h2 (by decide) (by decide)
  have h9 : 2^9 ≡ 512 [MOD 194896477400625] := extend_pow_mod 1 h4 (by decide) (by decide)
  have h19 : 2^19 ≡ 524288 [MOD 194896477400625] := extend_pow_mod 1 h9 (by decide) (by decide)
  have h38 : 2^38 ≡ 274877906944 [MOD 194896477400625] := extend_pow_mod 0 h19 (by decide) (by decide)
  have h76 : 2^76 ≡ 168219080945386 [MOD 194896477400625] := extend_pow_mod 0 h38 (by decide) (by decide)
  have h153 : 2^153 ≡ 105260737835492 [MOD 194896477400625] := extend_pow_mod 1 h76 (by decide) (by decide)
  have h306 : 2^306 ≡ 134783495847064 [MOD 194896477400625] := extend_pow_mod 0 h153 (by decide) (by decide)
  have h613 : 2^613 ≡ 3368542810817 [MOD 194896477400625] := extend_pow_mod 1 h306 (by decide) (by decide)
  have h1226 : 2^1226 ≡ 49596330575614 [MOD 194896477400625] := extend_pow_mod 0 h613 (by decide) (by decide)
  have h2452 : 2^2452 ≡ 20462013665746 [MOD 194896477400625] := extend_pow_mod 0 h1226 (by decide) (by decide)
  have h4905 : 2^4905 ≡ 115658740263032 [MOD 194896477400625] := extend_pow_mod 1 h2452 (by decide) (by decide)
  have h9811 : 2^9811 ≡ 145749962096048 [MOD 194896477400625] := extend_pow_mod 1 h4905 (by decide) (by decide)
  have h19622 : 2^19622 ≡ 42226353719554 [MOD 194896477400625] := extend_pow_mod 0 h9811 (by decide) (by decide)
  have h39244 : 2^39244 ≡ 163962929280166 [MOD 194896477400625] := extend_pow_mod 0 h19622 (by decide) (by decide)
  have h78488 : 2^78488 ≡ 127945409892556 [MOD 194896477400625] := extend_pow_mod 0 h39244 (by decide) (by decide)
  have h156977 : 2^156977 ≡ 84852451765022 [MOD 194896477400625] := extend_pow_mod 1 h78488 (by decide) (by decide)
  have h313954 : 2^313954 ≡ 104503647004234 [MOD 194896477400625] := extend_pow_mod 0 h156977 (by decide) (by decide)
  have h627908 : 2^627908 ≡ 72717070301131 [MOD 194896477400625] := extend_pow_mod 0 h313954 (by decide) (by decide)
  have h1255816 : 2^1255816 ≡ 100889117644786 [MOD 194896477400625] := extend_pow_mod 0 h627908 (by decide) (by decide)
  have h2511632 : 2^2511632 ≡ 25391338273921 [MOD 194896477400625] := extend_pow_mod 0 h1255816 (by decide) (by decide)
  have h5023265 : 2^5023265 ≡ 160044683874107 [MOD 194896477400625] := extend_pow_mod 1 h2511632 (by decide) (by decide)
  have h10046531 : 2^10046531 ≡ 86251607669273 [MOD 194896477400625] := extend_pow_mod 1 h5023265 (by decide) (by decide)
  have h20093062 : 2^20093062 ≡ 60952880403529 [MOD 194896477400625] := extend_pow_mod 0 h10046531 (by decide) (by decide)
  have h40186125 : 2^40186125 ≡ 110505277848932 [MOD 194896477400625] := extend_pow_mod 1 h20093062 (by decide) (by decide)
  have h80372250 : 2^80372250 ≡ 63866781948124 [MOD 194896477400625] := extend_pow_mod 0 h40186125 (by decide) (by decide)
  have h160744500 : 2^160744500 ≡ 68786992023751 [MOD 194896477400625] := extend_pow_mod 0 h80372250 (by decide) (by decide)
  have h321489000 : 2^321489000 ≡ 1 [MOD 194896477400625] := extend_pow_mod 0 h160744500 (by decide) (by decide)
  exact h321489000

private lemma lift21 (i : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (1496345 + 30618000*(i%21))).descFactorial 21 / 194896477400625)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (1496345 + 30618000*i)).choose 21) = true := by
  apply (periodic_column (t := 90) (l := 321489000) (d := 194896477400625) (z := 18)
    (ds := ([(false, 0), (false, 2432902008176640000), (true, 1237940030532432238137524224), (false, 13803759753640703999), (true, 1237940026414449029748135424), (false, 8037811822645051775), (true, 1237940035685400756951517024), (false, 1206647803780373359), (true, 1237940038974046631737733584), (false, 63030812099294895), (true, 1237940039275237975033612774), (false, 1307535010540394), (true, 1237940039285244689716224694), (false, 11310276995380), (true, 1237940039285379518787939724), (false, 40171771629), (true, 1237940039285380273226843404), (false, 53327945), (true, 1237940039285380274897867374), (false, 20614), (true, 1237940039285380274899124014), (false, 0)] : List (Bool × ℕ))) (by omega) (by decide) period21 (by decide)
    (fun e => by rw [pow_add]; exact falling21 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (1496345+30618000*i-90) % (321489000+321489000) + 90 = (1496345 + 30618000*(i%21)) by omega]
  exact hc


set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private lemma falling22 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 22 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123993) 25024) 1237940039285380274897434459) 79721795) 1237940039285380272106956538) 75289668849) 1237940039285378675180735494) 27188611869880) 1237940039285007173899321693) 4154823851430524) 1237940039247779739812264479) 276019109275035345) 1237940037650399577652540768) 7744654310169576799) 1237940010345796877563676464) 83637381699544802975) 1237939857620400754202048128) 284093315901811468799) 1237939740653477411682740224) 186244810780170239999) 1237939988194438103189684224) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        have f22 := lift 21 _ f21 (by decide)
        rw [f22]
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring

private lemma period22 : 2^3536379000 ≡ 1 [MOD 2143861251406875] := by
  have h1 : 2^1 ≡ 2 [MOD 2143861251406875] := by decide
  have h3 : 2^3 ≡ 8 [MOD 2143861251406875] := extend_pow_mod 1 h1 (by decide) (by decide)
  have h6 : 2^6 ≡ 64 [MOD 2143861251406875] := extend_pow_mod 0 h3 (by decide) (by decide)
  have h13 : 2^13 ≡ 8192 [MOD 2143861251406875] := extend_pow_mod 1 h6 (by decide) (by decide)
  have h26 : 2^26 ≡ 67108864 [MOD 2143861251406875] := extend_pow_mod 0 h13 (by decide) (by decide)
  have h52 : 2^52 ≡ 215877124556746 [MOD 2143861251406875] := extend_pow_mod 0 h26 (by decide) (by decide)
  have h105 : 2^105 ≡ 680527474943282 [MOD 2143861251406875] := extend_pow_mod 1 h52 (by decide) (by decide)
  have h210 : 2^210 ≡ 1306930185054649 [MOD 2143861251406875] := extend_pow_mod 0 h105 (by decide) (by decide)
  have h421 : 2^421 ≡ 285612542990777 [MOD 2143861251406875] := extend_pow_mod 1 h210 (by decide) (by decide)
  have h843 : 2^843 ≡ 757874810142458 [MOD 2143861251406875] := extend_pow_mod 1 h421 (by decide) (by decide)
  have h1686 : 2^1686 ≡ 2059930823014 [MOD 2143861251406875] := extend_pow_mod 0 h843 (by decide) (by decide)
  have h3372 : 2^3372 ≡ 1691054616605446 [MOD 2143861251406875] := extend_pow_mod 0 h1686 (by decide) (by decide)
  have h6745 : 2^6745 ≡ 666225584445332 [MOD 2143861251406875] := extend_pow_mod 1 h3372 (by decide) (by decide)
  have h13490 : 2^13490 ≡ 861858843406474 [MOD 2143861251406875] := extend_pow_mod 0 h6745 (by decide) (by decide)
  have h26980 : 2^26980 ≡ 937230640585801 [MOD 2143861251406875] := extend_pow_mod 0 h13490 (by decide) (by decide)
  have h53960 : 2^53960 ≡ 2109871223157226 [MOD 2143861251406875] := extend_pow_mod 0 h26980 (by decide) (by decide)
  have h107921 : 2^107921 ≡ 2025774398552027 [MOD 2143861251406875] := extend_pow_mod 1 h53960 (by decide) (by decide)
  have h215843 : 2^215843 ≡ 342830697314333 [MOD 2143861251406875] := extend_pow_mod 1 h107921 (by decide) (by decide)
  have h431686 : 2^431686 ≡ 2004936898796764 [MOD 2143861251406875] := extend_pow_mod 0 h215843 (by decide) (by decide)
  have h863373 : 2^863373 ≡ 162480021607142 [MOD 2143861251406875] := extend_pow_mod 1 h431686 (by decide) (by decide)
  have h1726747 : 2^1726747 ≡ 1885577319826328 [MOD 2143861251406875] := extend_pow_mod 1 h863373 (by decide) (by decide)
  have h3453495 : 2^3453495 ≡ 1428009070670918 [MOD 2143861251406875] := extend_pow_mod 1 h1726747 (by decide) (by decide)
  have h6906990 : 2^6906990 ≡ 1411114860599599 [MOD 2143861251406875] := extend_pow_mod 0 h3453495 (by decide) (by decide)
  have h13813980 : 2^13813980 ≡ 142323190559551 [MOD 2143861251406875] := extend_pow_mod 0 h6906990 (by decide) (by decide)
  have h27627960 : 2^27627960 ≡ 875502428775976 [MOD 2143861251406875] := extend_pow_mod 0 h13813980 (by decide) (by decide)
  have h55255921 : 2^55255921 ≡ 1024884472637027 [MOD 2143861251406875] := extend_pow_mod 1 h27627960 (by decide) (by decide)
  have h110511843 : 2^110511843 ≡ 593439602956208 [MOD 2143861251406875] := extend_pow_mod 1 h55255921 (by decide) (by decide)
  have h221023687 : 2^221023687 ≡ 686020193258528 [MOD 2143861251406875] := extend_pow_mod 1 h110511843 (by decide) (by decide)
  have h442047375 : 2^442047375 ≡ 405571136803568 [MOD 2143861251406875] := extend_pow_mod 1 h221023687 (by decide) (by decide)
  have h884094750 : 2^884094750 ≡ 1508393614446874 [MOD 2143861251406875] := extend_pow_mod 0 h442047375 (by decide) (by decide)
  have h1768189500 : 2^1768189500 ≡ 2017751766030001 [MOD 2143861251406875] := extend_pow_mod 0 h884094750 (by decide) (by decide)
  have h3536379000 : 2^3536379000 ≡ 1 [MOD 2143861251406875] := extend_pow_mod 0 h1768189500 (by decide) (by decide)
  exact h3536379000

private lemma lift22 (i : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (1496345 + 30618000*(i%231))).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (1496345 + 30618000*i)).choose 22) = true := by
  apply (periodic_column (t := 90) (l := 3536379000) (d := 2143861251406875) (z := 19)
    (ds := ([(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)] : List (Bool × ℕ))) (by omega) (by decide) period22 (by decide)
    (fun e => by rw [pow_add]; exact falling22 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (1496345+30618000*i-90) % (3536379000+3536379000) + 90 = (1496345 + 30618000*(i%231)) by omega]
  exact hc


set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private lemma falling23 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    ([(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 23 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123971) 30106) 1237940039285380274896883909) 116896625) 1237940039285380270353077026) 136717357941) 1237940039285377018808020794) 62382416421940) 1237940039284409024438184311) 12363045847086206) 1237940039156373615080792929) 1103230881185949735) 1237940031577979173601763156) 43714229649594412831) 1237939839963402053832986864) 720308216440924653695) 1237938017598003364216382656) 4280722865357147142911) 1237933490600527571830426624) 6756146673770930687999) 1237935890808600939444404224) 1124000727777607680000) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        have f22 := lift 21 _ f21 (by decide)
        have f23 := lift 22 _ f22 (by decide)
        rw [f23]
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring

private lemma period23 : 2^3536379000 ≡ 1 [MOD 49308808782358125] := by
  have h1 : 2^1 ≡ 2 [MOD 49308808782358125] := by decide
  have h3 : 2^3 ≡ 8 [MOD 49308808782358125] := extend_pow_mod 1 h1 (by decide) (by decide)
  have h6 : 2^6 ≡ 64 [MOD 49308808782358125] := extend_pow_mod 0 h3 (by decide) (by decide)
  have h13 : 2^13 ≡ 8192 [MOD 49308808782358125] := extend_pow_mod 1 h6 (by decide) (by decide)
  have h26 : 2^26 ≡ 67108864 [MOD 49308808782358125] := extend_pow_mod 0 h13 (by decide) (by decide)
  have h52 : 2^52 ≡ 4503599627370496 [MOD 49308808782358125] := extend_pow_mod 0 h26 (by decide) (by decide)
  have h105 : 2^105 ≡ 11399833731977657 [MOD 49308808782358125] := extend_pow_mod 1 h52 (by decide) (by decide)
  have h210 : 2^210 ≡ 14170097693495899 [MOD 49308808782358125] := extend_pow_mod 0 h105 (by decide) (by decide)
  have h421 : 2^421 ≡ 34587392565500777 [MOD 49308808782358125] := extend_pow_mod 1 h210 (by decide) (by decide)
  have h843 : 2^843 ≡ 15764903569990583 [MOD 49308808782358125] := extend_pow_mod 1 h421 (by decide) (by decide)
  have h1686 : 2^1686 ≡ 36447701204739889 [MOD 49308808782358125] := extend_pow_mod 0 h843 (by decide) (by decide)
  have h3372 : 2^3372 ≡ 10266499622232946 [MOD 49308808782358125] := extend_pow_mod 0 h1686 (by decide) (by decide)
  have h6745 : 2^6745 ≡ 28536421852734707 [MOD 49308808782358125] := extend_pow_mod 1 h3372 (by decide) (by decide)
  have h13490 : 2^13490 ≡ 11581165100440849 [MOD 49308808782358125] := extend_pow_mod 0 h6745 (by decide) (by decide)
  have h26980 : 2^26980 ≡ 7368814394806426 [MOD 49308808782358125] := extend_pow_mod 0 h13490 (by decide) (by decide)
  have h53960 : 2^53960 ≡ 21404622485819101 [MOD 49308808782358125] := extend_pow_mod 0 h26980 (by decide) (by decide)
  have h107921 : 2^107921 ≡ 36327554421062027 [MOD 49308808782358125] := extend_pow_mod 1 h53960 (by decide) (by decide)
  have h215843 : 2^215843 ≡ 15349859457162458 [MOD 49308808782358125] := extend_pow_mod 1 h107921 (by decide) (by decide)
  have h431686 : 2^431686 ≡ 42738300675527389 [MOD 49308808782358125] := extend_pow_mod 0 h215843 (by decide) (by decide)
  have h863373 : 2^863373 ≡ 28032676289896517 [MOD 49308808782358125] := extend_pow_mod 1 h431686 (by decide) (by decide)
  have h1726747 : 2^1726747 ≡ 49050524850777578 [MOD 49308808782358125] := extend_pow_mod 1 h863373 (by decide) (by decide)
  have h3453495 : 2^3453495 ≡ 22866621584739668 [MOD 49308808782358125] := extend_pow_mod 1 h1726747 (by decide) (by decide)
  have h6906990 : 2^6906990 ≡ 3554976112006474 [MOD 49308808782358125] := extend_pow_mod 0 h3453495 (by decide) (by decide)
  have h13813980 : 2^13813980 ≡ 45163409470103926 [MOD 49308808782358125] := extend_pow_mod 0 h6906990 (by decide) (by decide)
  have h27627960 : 2^27627960 ≡ 5163224931589726 [MOD 49308808782358125] := extend_pow_mod 0 h13813980 (by decide) (by decide)
  have h55255921 : 2^55255921 ≡ 48189832003588277 [MOD 49308808782358125] := extend_pow_mod 1 h27627960 (by decide) (by decide)
  have h110511843 : 2^110511843 ≡ 7025023357176833 [MOD 49308808782358125] := extend_pow_mod 1 h55255921 (by decide) (by decide)
  have h221023687 : 2^221023687 ≡ 15693048953106653 [MOD 49308808782358125] := extend_pow_mod 1 h110511843 (by decide) (by decide)
  have h442047375 : 2^442047375 ≡ 41138934913534193 [MOD 49308808782358125] := extend_pow_mod 1 h221023687 (by decide) (by decide)
  have h884094750 : 2^884094750 ≡ 29378589882736249 [MOD 49308808782358125] := extend_pow_mod 0 h442047375 (by decide) (by decide)
  have h1768189500 : 2^1768189500 ≡ 40607254291353751 [MOD 49308808782358125] := extend_pow_mod 0 h884094750 (by decide) (by decide)
  have h3536379000 : 2^3536379000 ≡ 1 [MOD 49308808782358125] := extend_pow_mod 0 h1768189500 (by decide) (by decide)
  exact h3536379000

private lemma lift23 (i : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (1496345 + 30618000*(i%231))).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (1496345 + 30618000*i)).choose 23) = true := by
  apply (periodic_column (t := 90) (l := 3536379000) (d := 49308808782358125) (z := 19)
    (ds := ([(false, 0), (false, 1124000727777607680000), (true, 1237935890808600939444404224), (false, 6756146673770930687999), (true, 1237933490600527571830426624), (false, 4280722865357147142911), (true, 1237938017598003364216382656), (false, 720308216440924653695), (true, 1237939839963402053832986864), (false, 43714229649594412831), (true, 1237940031577979173601763156), (false, 1103230881185949735), (true, 1237940039156373615080792929), (false, 12363045847086206), (true, 1237940039284409024438184311), (false, 62382416421940), (true, 1237940039285377018808020794), (false, 136717357941), (true, 1237940039285380270353077026), (false, 116896625), (true, 1237940039285380274896883909), (false, 30106), (true, 1237940039285380274899123971), (false, 0)] : List (Bool × ℕ))) (by omega) (by decide) period23 (by decide)
    (fun e => by rw [pow_add]; exact falling23 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (1496345+30618000*i-90) % (3536379000+3536379000) + 90 = (1496345 + 30618000*(i%231)) by omega]
  exact hc


set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private lemma falling24 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    ([(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)] : List (Bool × ℕ)).foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 24 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123948) 35925) 1237940039285380274896191448) 168423870) 1237940039285380267664454628) 241276443495) 1237940039285373874308788128) 137272511800830) 1237940039282974228860479668) 34701806448704205) 1237940038872023560597810168) 4070384057007569520) 1237940006203668906324919228) 220984454979433717395) 1237938834536120113161491728) 5304713715525445812975) 1237921450509025222949347648) 50779532534302850198975) 1237835033974624357446139648) 157375898285941510732799) 1237780499435104208038580224) 96538966652493066239999) 1237914187268641389922484224) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        have f22 := lift 21 _ f21 (by decide)
        have f23 := lift 22 _ f22 (by decide)
        have f24 := lift 23 _ f23 (by decide)
        rw [f24]
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring

private lemma period24 : 2^10609137000 ≡ 1 [MOD 147926426347074375] := by
  have h1 : 2^1 ≡ 2 [MOD 147926426347074375] := by decide
  have h2 : 2^2 ≡ 4 [MOD 147926426347074375] := extend_pow_mod 0 h1 (by decide) (by decide)
  have h4 : 2^4 ≡ 16 [MOD 147926426347074375] := extend_pow_mod 0 h2 (by decide) (by decide)
  have h9 : 2^9 ≡ 512 [MOD 147926426347074375] := extend_pow_mod 1 h4 (by decide) (by decide)
  have h19 : 2^19 ≡ 524288 [MOD 147926426347074375] := extend_pow_mod 1 h9 (by decide) (by decide)
  have h39 : 2^39 ≡ 549755813888 [MOD 147926426347074375] := extend_pow_mod 1 h19 (by decide) (by decide)
  have h79 : 2^79 ≡ 29410845393253088 [MOD 147926426347074375] := extend_pow_mod 1 h39 (by decide) (by decide)
  have h158 : 2^158 ≡ 125178641986126369 [MOD 147926426347074375] := extend_pow_mod 0 h79 (by decide) (by decide)
  have h316 : 2^316 ≡ 96505350061060411 [MOD 147926426347074375] := extend_pow_mod 0 h158 (by decide) (by decide)
  have h632 : 2^632 ≡ 27220201829247046 [MOD 147926426347074375] := extend_pow_mod 0 h316 (by decide) (by decide)
  have h1264 : 2^1264 ≡ 103480214828465491 [MOD 147926426347074375] := extend_pow_mod 0 h632 (by decide) (by decide)
  have h2529 : 2^2529 ≡ 132896754000410912 [MOD 147926426347074375] := extend_pow_mod 1 h1264 (by decide) (by decide)
  have h5058 : 2^5058 ≡ 38190920705924869 [MOD 147926426347074375] := extend_pow_mod 0 h2529 (by decide) (by decide)
  have h10117 : 2^10117 ≡ 128988182431860572 [MOD 147926426347074375] := extend_pow_mod 1 h5058 (by decide) (by decide)
  have h20235 : 2^20235 ≡ 50299243849612493 [MOD 147926426347074375] := extend_pow_mod 1 h10117 (by decide) (by decide)
  have h40470 : 2^40470 ≡ 6954548214007549 [MOD 147926426347074375] := extend_pow_mod 0 h20235 (by decide) (by decide)
  have h80941 : 2^80941 ≡ 57884432259203552 [MOD 147926426347074375] := extend_pow_mod 1 h40470 (by decide) (by decide)
  have h161882 : 2^161882 ≡ 129496523206500454 [MOD 147926426347074375] := extend_pow_mod 0 h80941 (by decide) (by decide)
  have h323765 : 2^323765 ≡ 32270106774230357 [MOD 147926426347074375] := extend_pow_mod 1 h161882 (by decide) (by decide)
  have h647530 : 2^647530 ≡ 119962032728839324 [MOD 147926426347074375] := extend_pow_mod 0 h323765 (by decide) (by decide)
  have h1295060 : 2^1295060 ≡ 98366306652436351 [MOD 147926426347074375] := extend_pow_mod 0 h647530 (by decide) (by decide)
  have h2590121 : 2^2590121 ≡ 89051317663462277 [MOD 147926426347074375] := extend_pow_mod 1 h1295060 (by decide) (by decide)
  have h5180242 : 2^5180242 ≡ 128627378063174104 [MOD 147926426347074375] := extend_pow_mod 0 h2590121 (by decide) (by decide)
  have h10360485 : 2^10360485 ≡ 60384472830848132 [MOD 147926426347074375] := extend_pow_mod 1 h5180242 (by decide) (by decide)
  have h20720970 : 2^20720970 ≡ 73456865382795049 [MOD 147926426347074375] := extend_pow_mod 0 h10360485 (by decide) (by decide)
  have h41441941 : 2^41441941 ≡ 127048785178114802 [MOD 147926426347074375] := extend_pow_mod 1 h20720970 (by decide) (by decide)
  have h82883882 : 2^82883882 ≡ 107780176246067329 [MOD 147926426347074375] := extend_pow_mod 0 h41441941 (by decide) (by decide)
  have h165767765 : 2^165767765 ≡ 102033579871047857 [MOD 147926426347074375] := extend_pow_mod 1 h82883882 (by decide) (by decide)
  have h331535531 : 2^331535531 ≡ 90323320644158648 [MOD 147926426347074375] := extend_pow_mod 1 h165767765 (by decide) (by decide)
  have h663071062 : 2^663071062 ≡ 87569471233284154 [MOD 147926426347074375] := extend_pow_mod 0 h331535531 (by decide) (by decide)
  have h1326142125 : 2^1326142125 ≡ 126013629678652682 [MOD 147926426347074375] := extend_pow_mod 1 h663071062 (by decide) (by decide)
  have h2652284250 : 2^2652284250 ≡ 64184807846753749 [MOD 147926426347074375] := extend_pow_mod 0 h1326142125 (by decide) (by decide)
  have h5304568500 : 2^5304568500 ≡ 139224871856070001 [MOD 147926426347074375] := extend_pow_mod 0 h2652284250 (by decide) (by decide)
  have h10609137000 : 2^10609137000 ≡ 1 [MOD 147926426347074375] := extend_pow_mod 0 h5304568500 (by decide) (by decide)
  exact h10609137000

private lemma lift24 (i : ℕ)
    (hc : (Nat.digits 2 ((2 ^ (1496345 + 30618000*(i%693))).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0) :
    OeisA249609.isEvil ((2 ^ (1496345 + 30618000*i)).choose 24) = true := by
  apply (periodic_column (t := 90) (l := 10609137000) (d := 147926426347074375) (z := 22)
    (ds := ([(false, 0), (true, 1237914187268641389922484224), (false, 96538966652493066239999), (true, 1237780499435104208038580224), (false, 157375898285941510732799), (true, 1237835033974624357446139648), (false, 50779532534302850198975), (true, 1237921450509025222949347648), (false, 5304713715525445812975), (true, 1237938834536120113161491728), (false, 220984454979433717395), (true, 1237940006203668906324919228), (false, 4070384057007569520), (true, 1237940038872023560597810168), (false, 34701806448704205), (true, 1237940039282974228860479668), (false, 137272511800830), (true, 1237940039285373874308788128), (false, 241276443495), (true, 1237940039285380267664454628), (false, 168423870), (true, 1237940039285380274896191448), (false, 35925), (true, 1237940039285380274899123948), (false, 0)] : List (Bool × ℕ))) (by omega) (by decide) period24 (by decide)
    (fun e => by rw [pow_add]; exact falling24 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [show (1496345+30618000*i-90) % (10609137000+10609137000) + 90 = (1496345 + 30618000*(i%693)) by omega]
  exact hc

/-- The four fixed columns cover 642 residue classes of exponent indices modulo 693. -/
theorem covered
    (f21 : ∀ j ∈ ([0, 1, 2, 5, 9, 14, 15, 18] : List ℕ), (Nat.digits 2 ((2 ^ (1496345+30618000*j)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0)
    (f22 : ∀ j ∈ ([3, 4, 6, 8, 10, 12, 13, 17, 19, 20, 24, 28, 29, 32, 34, 37, 48, 49, 52, 53, 54, 55, 59, 66, 67, 69, 71, 74, 75, 76, 87, 96, 97, 101, 103, 108, 111, 112, 113, 115, 118, 124, 125, 130, 132, 133, 134, 137, 142, 150, 151, 153, 154, 155, 157, 158, 159, 160, 163, 164, 166, 171, 172, 174, 178, 179, 181, 184, 188, 196, 197, 199, 200, 201, 206, 209, 216, 217, 218, 220, 221, 222, 223, 227, 229, 230] : List ℕ), (Nat.digits 2 ((2 ^ (1496345+30618000*j)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0)
    (f23 : ∀ j ∈ ([7, 16, 27, 31, 45, 58, 61, 62, 70, 80, 82, 91, 92, 104, 122, 129, 136, 139, 143, 145, 146, 175, 176, 180, 185, 187, 213] : List ℕ), (Nat.digits 2 ((2 ^ (1496345+30618000*j)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0)
    (f24 : ∀ j ∈ ([11, 38, 40, 46, 83, 90, 116, 117, 121, 138, 167, 192, 202, 208, 226, 256, 264, 304, 310, 326, 348, 369, 398, 423, 424, 436, 439, 500, 503, 535, 545, 562, 571, 629, 654, 655, 657, 667, 688] : List ℕ), (Nat.digits 2 ((2 ^ (1496345+30618000*j)).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0)
    (i : ℕ) (hi : i%693 ∉ ([25, 33, 41, 50, 73, 79, 88, 94, 95, 100, 109, 193, 195, 205, 214, 242, 269, 271, 272, 277, 281, 314, 319, 321, 325, 331, 340, 347, 352, 426, 433, 445, 457, 473, 487, 495, 502, 508, 512, 541, 550, 552, 556, 557, 578, 579, 583, 600, 664, 670, 676] : List ℕ)) :
    ∃ j ∈ List.range' 1 (2^(1496345+30618000*i)), OeisA249609.isEvil ((2^(1496345+30618000*i)).choose j) = true := by
  have partition : ∀ r : Fin 693, r.val ∉ ([25, 33, 41, 50, 73, 79, 88, 94, 95, 100, 109, 193, 195, 205, 214, 242, 269, 271, 272, 277, 281, 314, 319, 321, 325, 331, 340, 347, 352, 426, 433, 445, 457, 473, 487, 495, 502, 508, 512, 541, 550, 552, 556, 557, 578, 579, 583, 600, 664, 670, 676] : List ℕ) → r.val%21 ∈ ([0, 1, 2, 5, 9, 14, 15, 18] : List ℕ) ∨ r.val%231 ∈ ([3, 4, 6, 8, 10, 12, 13, 17, 19, 20, 24, 28, 29, 32, 34, 37, 48, 49, 52, 53, 54, 55, 59, 66, 67, 69, 71, 74, 75, 76, 87, 96, 97, 101, 103, 108, 111, 112, 113, 115, 118, 124, 125, 130, 132, 133, 134, 137, 142, 150, 151, 153, 154, 155, 157, 158, 159, 160, 163, 164, 166, 171, 172, 174, 178, 179, 181, 184, 188, 196, 197, 199, 200, 201, 206, 209, 216, 217, 218, 220, 221, 222, 223, 227, 229, 230] : List ℕ) ∨ r.val%231 ∈ ([7, 16, 27, 31, 45, 58, 61, 62, 70, 80, 82, 91, 92, 104, 122, 129, 136, 139, 143, 145, 146, 175, 176, 180, 185, 187, 213] : List ℕ) ∨ r.val%693 ∈ ([11, 38, 40, 46, 83, 90, 116, 117, 121, 138, 167, 192, 202, 208, 226, 256, 264, 304, 310, 326, 348, 369, 398, 423, 424, 436, 439, 500, 503, 535, 545, 562, 571, 629, 654, 655, 657, 667, 688] : List ℕ) := by decide +kernel
  have choice := partition ⟨i%693, Nat.mod_lt _ (by decide)⟩ hi
  simp only [Nat.mod_mod_of_dvd _ (by decide : 21 ∣ 693), Nat.mod_mod_of_dvd _ (by decide : 231 ∣ 693), Nat.mod_mod] at choice
  rcases choice with h | h | h | h
  · exact witness _ 21 (by decide) (le_trans (by decide : 21 ≤ 2^5) (Nat.pow_le_pow_right (by decide) (by omega))) (lift21 i (f21 _ h))
  · exact witness _ 22 (by decide) (le_trans (by decide : 22 ≤ 2^5) (Nat.pow_le_pow_right (by decide) (by omega))) (lift22 i (f22 _ h))
  · exact witness _ 23 (by decide) (le_trans (by decide : 23 ≤ 2^5) (Nat.pow_le_pow_right (by decide) (by omega))) (lift23 i (f23 _ h))
  · exact witness _ 24 (by decide) (le_trans (by decide : 24 ≤ 2^5) (Nat.pow_le_pow_right (by decide) (by omega))) (lift24 i (f24 _ h))

end PascalCompleteLowColumns


namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop := (∀ r ∈ ([1496345, 32114345, 62732345, 154586345, 277058345, 430148345, 460766345, 552620345] : List ℕ), (Nat.digits 2 ((2 ^ r).descFactorial 21 / 194896477400625)).count 1 % 2 = 0) ∧
  (∀ r ∈ ([185204345, 522002345, 736328345, 858800345, 1134362345, 1593632345, 1685486345, 2022284345, 2052902345, 2175374345, 2297846345, 3400094345, 3461330345, 3522566345, 3828746345, 4043072345, 4073690345, 4594196345, 4686050345, 4808522345, 5022848345, 5329028345, 5451500345, 5635208345, 6033242345, 6400658345, 6614984345, 6676220345] : List ℕ), (Nat.digits 2 ((2 ^ r).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0) ∧
  (∀ r ∈ ([1777340345, 1899812345, 3185768345, 4471724345, 5359646345, 5727062345, 6523130345] : List ℕ), (Nat.digits 2 ((2 ^ r).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0) ∧
  (∀ r ∈ ([1409924345, 3553184345, 5880152345, 6921164345, 7839704345, 8084648345, 9493076345, 10656560345, 12983528345, 17484374345, 19260218345, 20056286345] : List ℕ), (Nat.digits 2 ((2 ^ r).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0)

def H2 : Prop := ∀ q : ℕ, q % 9450 = 461 → (q/9450)%693 ∈ ([25, 33, 41, 50, 73, 79, 88, 94, 95, 100, 109, 193, 195, 205, 214, 242, 269, 271, 272, 277, 281, 314, 319, 321, 325, 331, 340, 347, 352, 426, 433, 445, 457, 473, 487, 495, 502, 508, 512, 541, 550, 552, 556, 557, 578, 579, 583, 600, 664, 670, 676] : List ℕ) →
  ∃ k ∈ List.range' 1 (2 ^ (3240*q+2705)), OeisA249609.isEvil ((2 ^ (3240*q+2705)).choose k) = true

def H3 : Prop := (∀ r ∈ ([123968345, 246440345, 307676345, 399530345, 613856345, 889418345, 1624250345, 2114138345, 2665262345, 2940824345, 3093914345, 3155150345, 4104308345, 4196162345, 4349252345, 4624814345, 4716668345, 4747286345, 4900376345, 5084084345, 5237174345, 5757680345, 6002624345, 6125096345, 6308804345, 6645602345, 6798692345, 6829310345] : List ℕ), (Nat.digits 2 ((2 ^ r).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0) ∧
  (∀ r ∈ ([491384345, 950654345, 1869194345, 2144756345, 2450936345, 2512172345, 2787734345, 3951218345, 4165544345, 4379870345, 5665826345] : List ℕ), (Nat.digits 2 ((2 ^ r).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0) ∧
  (∀ r ∈ ([338294345, 1226216345, 2542790345, 3583802345, 5114702345, 6370040345, 11299538345, 12952910345, 13350944345, 16382126345, 16688306345, 17208812345, 20025668345] : List ℕ), (Nat.digits 2 ((2 ^ r).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0)

def H4 : Prop := (∀ r ∈ ([93350345, 368912345, 583238345, 981272345, 1042508345, 1471160345, 1501778345, 1654868345, 1807958345, 2267228345, 2328464345, 2971442345, 3308240345, 3430712345, 3614420345, 3798128345, 3981836345, 4839140345, 4869758345, 4992230345, 5267792345, 5482118345, 5543354345, 6094478345, 6155714345, 6737456345, 6768074345, 6951782345, 7013018345, 7043636345] : List ℕ), (Nat.digits 2 ((2 ^ r).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0) ∧
  (∀ r ∈ ([215822345, 828182345, 1379306345, 2818352345, 3736892345, 4257398345, 4441106345, 5390264345, 5512736345] : List ℕ), (Nat.digits 2 ((2 ^ r).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0) ∧
  (∀ r ∈ ([1164980345, 2757116345, 3706274345, 4226780345, 6186332345, 9309368345, 9982964345, 12187460345, 13442798345, 15310496345, 15402350345, 20117522345, 20423702345, 21066680345] : List ℕ), (Nat.digits 2 ((2 ^ r).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro gI remaining gJ gK q hq
  by_cases hr : (q/9450)%693 ∈ ([25, 33, 41, 50, 73, 79, 88, 94, 95, 100, 109, 193, 195, 205, 214, 242, 269, 271, 272, 277, 281, 314, 319, 321, 325, 331, 340, 347, 352, 426, 433, 445, 457, 473, 487, 495, 502, 508, 512, 541, 550, 552, 556, 557, 578, 579, 583, 600, 664, 670, 676] : List ℕ)
  · exact remaining q hq hr
  have he : 3240*q+2705 = 1496345+30618000*(q/9450) := by omega
  rw [he]
  have low21 : ∀ j ∈ ([0, 1, 2, 5, 9, 14, 15, 18] : List ℕ), (Nat.digits 2 ((2 ^ (1496345+30618000*j)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
    have table : ([0, 1, 2, 5, 9, 14, 15, 18] : List ℕ).all (fun (j : ℕ) => decide ((1496345+30618000*j) ∈ ([1496345, 32114345, 62732345, 154586345, 277058345, 430148345, 460766345, 552620345] : List ℕ))) = true := by decide +kernel
    intro j hj
    have route : (1496345+30618000*j) ∈ ([1496345, 32114345, 62732345, 154586345, 277058345, 430148345, 460766345, 552620345] : List ℕ) := of_decide_eq_true (List.all_eq_true.mp table j hj)
    exact gI.1 (1496345+30618000*j) route
  have low22 : ∀ j ∈ ([3, 4, 6, 8, 10, 12, 13, 17, 19, 20, 24, 28, 29, 32, 34, 37, 48, 49, 52, 53, 54, 55, 59, 66, 67, 69, 71, 74, 75, 76, 87, 96, 97, 101, 103, 108, 111, 112, 113, 115, 118, 124, 125, 130, 132, 133, 134, 137, 142, 150, 151, 153, 154, 155, 157, 158, 159, 160, 163, 164, 166, 171, 172, 174, 178, 179, 181, 184, 188, 196, 197, 199, 200, 201, 206, 209, 216, 217, 218, 220, 221, 222, 223, 227, 229, 230] : List ℕ), (Nat.digits 2 ((2 ^ (1496345+30618000*j)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
    have table : ([3, 4, 6, 8, 10, 12, 13, 17, 19, 20, 24, 28, 29, 32, 34, 37, 48, 49, 52, 53, 54, 55, 59, 66, 67, 69, 71, 74, 75, 76, 87, 96, 97, 101, 103, 108, 111, 112, 113, 115, 118, 124, 125, 130, 132, 133, 134, 137, 142, 150, 151, 153, 154, 155, 157, 158, 159, 160, 163, 164, 166, 171, 172, 174, 178, 179, 181, 184, 188, 196, 197, 199, 200, 201, 206, 209, 216, 217, 218, 220, 221, 222, 223, 227, 229, 230] : List ℕ).all (fun (j : ℕ) => decide ((1496345+30618000*j) ∈ ([185204345, 522002345, 736328345, 858800345, 1134362345, 1593632345, 1685486345, 2022284345, 2052902345, 2175374345, 2297846345, 3400094345, 3461330345, 3522566345, 3828746345, 4043072345, 4073690345, 4594196345, 4686050345, 4808522345, 5022848345, 5329028345, 5451500345, 5635208345, 6033242345, 6400658345, 6614984345, 6676220345] : List ℕ) ∨ (1496345+30618000*j) ∈ ([123968345, 246440345, 307676345, 399530345, 613856345, 889418345, 1624250345, 2114138345, 2665262345, 2940824345, 3093914345, 3155150345, 4104308345, 4196162345, 4349252345, 4624814345, 4716668345, 4747286345, 4900376345, 5084084345, 5237174345, 5757680345, 6002624345, 6125096345, 6308804345, 6645602345, 6798692345, 6829310345] : List ℕ) ∨ (1496345+30618000*j) ∈ ([93350345, 368912345, 583238345, 981272345, 1042508345, 1471160345, 1501778345, 1654868345, 1807958345, 2267228345, 2328464345, 2971442345, 3308240345, 3430712345, 3614420345, 3798128345, 3981836345, 4839140345, 4869758345, 4992230345, 5267792345, 5482118345, 5543354345, 6094478345, 6155714345, 6737456345, 6768074345, 6951782345, 7013018345, 7043636345] : List ℕ))) = true := by decide +kernel
    intro j hj
    have route : (1496345+30618000*j) ∈ ([185204345, 522002345, 736328345, 858800345, 1134362345, 1593632345, 1685486345, 2022284345, 2052902345, 2175374345, 2297846345, 3400094345, 3461330345, 3522566345, 3828746345, 4043072345, 4073690345, 4594196345, 4686050345, 4808522345, 5022848345, 5329028345, 5451500345, 5635208345, 6033242345, 6400658345, 6614984345, 6676220345] : List ℕ) ∨ (1496345+30618000*j) ∈ ([123968345, 246440345, 307676345, 399530345, 613856345, 889418345, 1624250345, 2114138345, 2665262345, 2940824345, 3093914345, 3155150345, 4104308345, 4196162345, 4349252345, 4624814345, 4716668345, 4747286345, 4900376345, 5084084345, 5237174345, 5757680345, 6002624345, 6125096345, 6308804345, 6645602345, 6798692345, 6829310345] : List ℕ) ∨ (1496345+30618000*j) ∈ ([93350345, 368912345, 583238345, 981272345, 1042508345, 1471160345, 1501778345, 1654868345, 1807958345, 2267228345, 2328464345, 2971442345, 3308240345, 3430712345, 3614420345, 3798128345, 3981836345, 4839140345, 4869758345, 4992230345, 5267792345, 5482118345, 5543354345, 6094478345, 6155714345, 6737456345, 6768074345, 6951782345, 7013018345, 7043636345] : List ℕ) := of_decide_eq_true (List.all_eq_true.mp table j hj)
    rcases route with h | h | h
    · exact gI.2.1 (1496345+30618000*j) h
    · exact gJ.1 (1496345+30618000*j) h
    · exact gK.1 (1496345+30618000*j) h
  have low23 : ∀ j ∈ ([7, 16, 27, 31, 45, 58, 61, 62, 70, 80, 82, 91, 92, 104, 122, 129, 136, 139, 143, 145, 146, 175, 176, 180, 185, 187, 213] : List ℕ), (Nat.digits 2 ((2 ^ (1496345+30618000*j)).descFactorial 23 / 49308808782358125)).count 1 % 2 = 0 := by
    have table : ([7, 16, 27, 31, 45, 58, 61, 62, 70, 80, 82, 91, 92, 104, 122, 129, 136, 139, 143, 145, 146, 175, 176, 180, 185, 187, 213] : List ℕ).all (fun (j : ℕ) => decide ((1496345+30618000*j) ∈ ([1777340345, 1899812345, 3185768345, 4471724345, 5359646345, 5727062345, 6523130345] : List ℕ) ∨ (1496345+30618000*j) ∈ ([491384345, 950654345, 1869194345, 2144756345, 2450936345, 2512172345, 2787734345, 3951218345, 4165544345, 4379870345, 5665826345] : List ℕ) ∨ (1496345+30618000*j) ∈ ([215822345, 828182345, 1379306345, 2818352345, 3736892345, 4257398345, 4441106345, 5390264345, 5512736345] : List ℕ))) = true := by decide +kernel
    intro j hj
    have route : (1496345+30618000*j) ∈ ([1777340345, 1899812345, 3185768345, 4471724345, 5359646345, 5727062345, 6523130345] : List ℕ) ∨ (1496345+30618000*j) ∈ ([491384345, 950654345, 1869194345, 2144756345, 2450936345, 2512172345, 2787734345, 3951218345, 4165544345, 4379870345, 5665826345] : List ℕ) ∨ (1496345+30618000*j) ∈ ([215822345, 828182345, 1379306345, 2818352345, 3736892345, 4257398345, 4441106345, 5390264345, 5512736345] : List ℕ) := of_decide_eq_true (List.all_eq_true.mp table j hj)
    rcases route with h | h | h
    · exact gI.2.2.1 (1496345+30618000*j) h
    · exact gJ.2.1 (1496345+30618000*j) h
    · exact gK.2.1 (1496345+30618000*j) h
  have low24 : ∀ j ∈ ([11, 38, 40, 46, 83, 90, 116, 117, 121, 138, 167, 192, 202, 208, 226, 256, 264, 304, 310, 326, 348, 369, 398, 423, 424, 436, 439, 500, 503, 535, 545, 562, 571, 629, 654, 655, 657, 667, 688] : List ℕ), (Nat.digits 2 ((2 ^ (1496345+30618000*j)).descFactorial 24 / 147926426347074375)).count 1 % 2 = 0 := by
    have table : ([11, 38, 40, 46, 83, 90, 116, 117, 121, 138, 167, 192, 202, 208, 226, 256, 264, 304, 310, 326, 348, 369, 398, 423, 424, 436, 439, 500, 503, 535, 545, 562, 571, 629, 654, 655, 657, 667, 688] : List ℕ).all (fun (j : ℕ) => decide ((1496345+30618000*j) ∈ ([1409924345, 3553184345, 5880152345, 6921164345, 7839704345, 8084648345, 9493076345, 10656560345, 12983528345, 17484374345, 19260218345, 20056286345] : List ℕ) ∨ (1496345+30618000*j) ∈ ([338294345, 1226216345, 2542790345, 3583802345, 5114702345, 6370040345, 11299538345, 12952910345, 13350944345, 16382126345, 16688306345, 17208812345, 20025668345] : List ℕ) ∨ (1496345+30618000*j) ∈ ([1164980345, 2757116345, 3706274345, 4226780345, 6186332345, 9309368345, 9982964345, 12187460345, 13442798345, 15310496345, 15402350345, 20117522345, 20423702345, 21066680345] : List ℕ))) = true := by decide +kernel
    intro j hj
    have route : (1496345+30618000*j) ∈ ([1409924345, 3553184345, 5880152345, 6921164345, 7839704345, 8084648345, 9493076345, 10656560345, 12983528345, 17484374345, 19260218345, 20056286345] : List ℕ) ∨ (1496345+30618000*j) ∈ ([338294345, 1226216345, 2542790345, 3583802345, 5114702345, 6370040345, 11299538345, 12952910345, 13350944345, 16382126345, 16688306345, 17208812345, 20025668345] : List ℕ) ∨ (1496345+30618000*j) ∈ ([1164980345, 2757116345, 3706274345, 4226780345, 6186332345, 9309368345, 9982964345, 12187460345, 13442798345, 15310496345, 15402350345, 20117522345, 20423702345, 21066680345] : List ℕ) := of_decide_eq_true (List.all_eq_true.mp table j hj)
    rcases route with h | h | h
    · exact gI.2.2.2 (1496345+30618000*j) h
    · exact gJ.2.2 (1496345+30618000*j) h
    · exact gK.2.2 (1496345+30618000*j) h
  exact PascalCompleteLowColumns.covered low21 low22 low23 low24 _ hr

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
