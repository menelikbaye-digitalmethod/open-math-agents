import OMAReductions.R_oeis_a230516_R1

-- Credit: @manolosake

private def divisorBound : ℕ := 1220136825991110068701238785423046926253574342803192842192413588385845373153881997605496447502203281863013616477148203584163378722078177200480785205159329285477907571939330603772960859086270429174547882424912726344305670173270769461062802310452644218878789465754777149863494367781037644274033827365397471386477878495438489595537537990423241061271326984327745715546309977202781014561081188373709531016356324432987029563896628911658974769572087926928871281780070265174507768410719624390394322536422605234945850129918571501248706961568141625359056693423813008856249246891564126775654481886506593847951775360894005745238940335798476363944905313062323749066445048824665075946735862074637925184200459369692981022263971952597190945217823331756934581508552332820762820023402626907898342451712006207714640979456116127629145951237229913340169552363850942885592018727433795173014586357570828355780158735432768888680120399882384702151467605445407663535984174430480128938313896881639487469658817504506926365338175055478128640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem divisorBound_eq : divisorBound = (500 : ℕ).factorial := by
  decide +kernel

private def primeCert (p : ℕ) : Prop :=
  (p ≤ 500 ∧ p.Prime) ∨ (2 ≤ p ∧ p ≤ 250000 ∧ Nat.Coprime p divisorBound)

private instance (p : ℕ) : Decidable (primeCert p) := by
  unfold primeCert
  infer_instance

private theorem primeCert_sound {p : ℕ} (h : primeCert p) : p.Prime := by
  rcases h with ⟨_, hp⟩ | ⟨hlo, hhi, hc⟩
  · exact hp
  by_contra hnot
  have hs := Nat.minFac_sq_le_self (show 0 < p by omega) hnot
  have hle : p.minFac ≤ 500 := by
    by_contra! hlarge
    have hbound := Nat.pow_le_pow_left (show 501 ≤ p.minFac by omega) 2
    norm_num at hbound
    omega
  have hp := Nat.minFac_prime (show p ≠ 1 by omega)
  have hdiv : p.minFac ∣ divisorBound := by
    rw [divisorBound_eq]
    exact Nat.dvd_factorial hp.pos hle
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc (Nat.minFac_dvd p) hdiv)

open OMA.S_oeis_a230516

private def twinCert (x : ℕ) : Prop := primeCert (x ^ 2 + x - 1) ∧ primeCert (x ^ 2 + x + 1)

private instance (x : ℕ) : Decidable (twinCert x) := by
  unfold twinCert
  infer_instance

private theorem twinCert_sound {x : ℕ} (h : twinCert x) : IsTwinPair x :=
  ⟨primeCert_sound h.1, primeCert_sound h.2⟩

private def certifiedInputs : List ℕ := [2, 3, 5, 6, 8, 15, 20, 21, 24, 38, 41, 50, 54, 59, 66, 89, 101, 131, 138, 141, 153, 155, 164, 176, 188, 203, 206, 209, 215, 218, 231, 236, 246, 288, 290, 309, 314, 351, 378, 395, 405, 453, 455]

set_option maxRecDepth 6000 in
private theorem certifiedInputs_checked : ∀ p ∈ certifiedInputs, twinCert p := by
  decide +kernel

private theorem certifiedInput_sound {p : ℕ} (hp : p ∈ certifiedInputs) : IsTwinPair p :=
  twinCert_sound (certifiedInputs_checked p hp)

private def certificate (n : ℕ) (v : ℕ × ℕ × ℕ) : Prop :=
  0 < v.1 ∧ v.1 ≤ v.2.1 ∧ v.2.1 ≤ v.2.2 ∧ v.1 + v.2.1 + v.2.2 = n ∧
    v.1 ∈ certifiedInputs ∧ v.2.1 ∈ certifiedInputs ∧ v.2.2 ∈ certifiedInputs

private instance (n : ℕ) (v : ℕ × ℕ × ℕ) : Decidable (certificate n v) := by
  unfold certificate
  infer_instance

private theorem applyBlock {start count : ℕ} (xs : List (ℕ × ℕ × ℕ))
    (hcheck : ∀ i : Fin count, certificate (start + i.val + 1) (xs[i.val]?.getD (0, 0, 0)))
    (n : ℕ) (hlo : start < n) (hhi : n ≤ start + count) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c := by
  let i : Fin count := ⟨n - start - 1, by omega⟩
  have hi : start + i.val + 1 = n := by dsimp [i]; omega
  have hc : certificate n (xs[i.val]?.getD (0, 0, 0)) := hi ▸ hcheck i
  obtain ⟨ha, hab, hbc, hs, hsa, hsb, hsc⟩ := hc
  exact ⟨_, _, _, ha, hab, hbc, hs, certifiedInput_sound hsa, certifiedInput_sound hsb, certifiedInput_sound hsc⟩

set_option maxRecDepth 6000 in
private theorem block0 (n : ℕ) (hl : 5 < n) (hh : n ≤ 30) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 5) (count := 25) [(2, 2, 2), (2, 2, 3), (2, 3, 3), (3, 3, 3), (2, 3, 5), (3, 3, 5), (2, 5, 5), (3, 5, 5), (2,
    6, 6), (5, 5, 5), (5, 5, 6), (5, 6, 6), (6, 6, 6), (3, 8, 8), (6, 6, 8), (5, 8, 8), (6, 8,
    8), (2, 6, 15), (8, 8, 8), (2, 8, 15), (3, 8, 15), (6, 6, 15), (5, 8, 15), (6, 8, 15), (2,
    8, 20)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block1 (n : ℕ) (hl : 30 < n) (hh : n ≤ 55) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 30) (count := 25) [(8, 8, 15), (2, 15, 15), (3, 15, 15), (6, 8, 20), (5, 15, 15), (6, 15, 15), (2, 15, 20), (8,
    15, 15), (3, 15, 21), (5, 15, 20), (6, 15, 20), (2, 20, 20), (3, 20, 20), (2, 21, 21), (15,
    15, 15), (6, 20, 20), (5, 21, 21), (8, 20, 20), (8, 20, 21), (15, 15, 20), (15, 15, 21), (8,
    20, 24), (5, 24, 24), (6, 24, 24), (15, 20, 20)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block2 (n : ℕ) (hl : 55 < n) (hh : n ≤ 80) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 55) (count := 25) [(15, 20, 21), (15, 21, 21), (5, 15, 38), (15, 20, 24), (20, 20, 20), (20, 20, 21), (20, 21,
    21), (21, 21, 21), (20, 20, 24), (20, 21, 24), (21, 21, 24), (5, 24, 38), (20, 24, 24), (21,
    24, 24), (8, 24, 38), (6, 24, 41), (24, 24, 24), (15, 20, 38), (15, 21, 38), (5, 20, 50),
    (15, 20, 41), (15, 24, 38), (2, 38, 38), (3, 38, 38), (21, 21, 38)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block3 (n : ℕ) (hl : 80 < n) (hh : n ≤ 105) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 80) (count := 25) [(5, 38, 38), (6, 38, 38), (21, 24, 38), (8, 38, 38), (3, 41, 41), (24, 24, 38), (5, 41, 41),
    (6, 41, 41), (24, 24, 41), (8, 41, 41), (15, 38, 38), (21, 21, 50), (2, 41, 50), (15, 38,
    41), (21, 24, 50), (20, 38, 38), (21, 38, 38), (24, 24, 50), (20, 38, 41), (24, 38, 38), (6,
    41, 54), (20, 41, 41), (21, 41, 41), (21, 24, 59), (5, 50, 50)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block4 (n : ℕ) (hl : 105 < n) (hh : n ≤ 130) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 105) (count := 25) [(24, 41, 41), (3, 50, 54), (8, 50, 50), (21, 38, 50), (2, 54, 54), (20, 41, 50), (21, 41,
    50), (5, 54, 54), (38, 38, 38), (15, 50, 50), (8, 54, 54), (38, 38, 41), (5, 54, 59), (15,
    50, 54), (38, 41, 41), (21, 50, 50), (2, 54, 66), (41, 41, 41), (24, 50, 50), (21, 50, 54),
    (38, 38, 50), (2, 59, 66), (20, 54, 54), (38, 41, 50), (38, 38, 54)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block5 (n : ℕ) (hl : 130 < n) (hh : n ≤ 155) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 130) (count := 25) [(6, 59, 66), (41, 41, 50), (38, 41, 54), (21, 54, 59), (38, 38, 59), (41, 41, 54), (24, 54,
    59), (38, 50, 50), (21, 59, 59), (8, 66, 66), (41, 50, 50), (38, 50, 54), (21, 21, 101),
    (24, 54, 66), (41, 50, 54), (38, 54, 54), (38, 50, 59), (41, 41, 66), (41, 54, 54), (50, 50,
    50), (38, 54, 59), (20, 66, 66), (21, 66, 66), (50, 50, 54), (3, 21, 131)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block6 (n : ℕ) (hl : 155 < n) (hh : n ≤ 180) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 155) (count := 25) [(38, 59, 59), (41, 50, 66), (50, 54, 54), (41, 59, 59), (5, 66, 89), (41, 54, 66), (54, 54,
    54), (50, 54, 59), (21, 54, 89), (38, 38, 89), (41, 59, 66), (54, 54, 59), (50, 59, 59),
    (21, 59, 89), (38, 66, 66), (41, 41, 89), (54, 59, 59), (41, 66, 66), (54, 54, 66), (50, 59,
    66), (21, 66, 89), (59, 59, 59), (6, 41, 131), (54, 59, 66), (2, 89, 89)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block7 (n : ℕ) (hl : 180 < n) (hh : n ≤ 205) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 180) (count := 25) [(3, 89, 89), (50, 66, 66), (5, 89, 89), (59, 59, 66), (6, 41, 138), (54, 66, 66), (20, 66,
    101), (21, 66, 101), (41, 59, 89), (5, 54, 131), (59, 66, 66), (2, 89, 101), (15, 89, 89),
    (2, 54, 138), (5, 89, 101), (41, 66, 89), (54, 54, 89), (66, 66, 66), (21, 89, 89), (3, 66,
    131), (41, 59, 101), (24, 89, 89), (6, 66, 131), (2, 101, 101), (50, 66, 89)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block8 (n : ℕ) (hl : 205 < n) (hh : n ≤ 230) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 205) (count := 25) [(21, 54, 131), (59, 59, 89), (6, 101, 101), (54, 66, 89), (8, 101, 101), (21, 89, 101), (15,
    66, 131), (41, 41, 131), (59, 66, 89), (8, 66, 141), (38, 89, 89), (15, 101, 101), (21, 66,
    131), (41, 89, 89), (41, 41, 138), (66, 66, 89), (20, 101, 101), (21, 101, 101), (20, 66,
    138), (5, 89, 131), (24, 101, 101), (20, 66, 141), (50, 89, 89), (2, 89, 138), (3, 89, 138)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block9 (n : ℕ) (hl : 230 < n) (hh : n ≤ 255) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 230) (count := 25) [(41, 89, 101), (54, 89, 89), (66, 66, 101), (2, 101, 131), (3, 101, 131), (6, 89, 141), (59,
    89, 89), (6, 101, 131), (54, 54, 131), (38, 101, 101), (21, 89, 131), (3, 101, 138), (41,
    101, 101), (66, 89, 89), (6, 101, 138), (54, 54, 138), (15, 101, 131), (21, 89, 138), (59,
    89, 101), (8, 101, 141), (54, 66, 131), (50, 101, 101), (21, 101, 131), (15, 101, 138), (41,
    59, 155)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block10 (n : ℕ) (hl : 255 < n) (hh : n ≤ 280) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 255) (count := 25) [(54, 101, 101), (15, 101, 141), (38, 89, 131), (20, 101, 138), (21, 101, 138), (59, 101,
    101), (20, 101, 141), (66, 66, 131), (2, 131, 131), (3, 131, 131), (24, 101, 141), (89, 89,
    89), (66, 101, 101), (15, 101, 153), (8, 131, 131), (2, 131, 138), (3, 131, 138), (41, 101,
    131), (54, 89, 131), (6, 131, 138), (20, 101, 155), (15, 131, 131), (2, 138, 138), (89, 89,
    101), (41, 101, 138)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block11 (n : ℕ) (hl : 280 < n) (hh : n ≤ 305) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 280) (count := 25) [(5, 138, 138), (20, 131, 131), (21, 131, 131), (8, 138, 138), (3, 141, 141), (24, 131, 131),
    (5, 141, 141), (6, 141, 141), (20, 131, 138), (21, 131, 138), (89, 101, 101), (20, 131,
    141), (24, 131, 138), (15, 138, 141), (41, 101, 153), (20, 138, 138), (21, 138, 138), (66,
    101, 131), (20, 138, 141), (38, 131, 131), (59, 101, 141), (20, 141, 141), (101, 101, 101),
    (20, 131, 153), (66, 101, 138)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block12 (n : ℕ) (hl : 305 < n) (hh : n ≤ 330) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 305) (count := 25) [(24, 141, 141), (38, 131, 138), (66, 101, 141), (89, 89, 131), (41, 131, 138), (5, 153,
    153), (50, 131, 131), (41, 131, 141), (38, 138, 138), (21, 141, 153), (54, 131, 131), (41,
    138, 138), (24, 141, 153), (50, 131, 138), (38, 141, 141), (59, 131, 131), (50, 131, 141),
    (54, 131, 138), (38, 131, 155), (41, 131, 153), (50, 138, 138), (21, 153, 153), (66, 131,
    131), (50, 138, 141), (54, 138, 138)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block13 (n : ℕ) (hl : 330 < n) (hh : n ≤ 355) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 330) (count := 25) [(59, 131, 141), (50, 141, 141), (101, 101, 131), (50, 131, 153), (59, 138, 138), (54, 141,
    141), (41, 141, 155), (59, 138, 141), (20, 155, 164), (101, 101, 138), (59, 141, 141), (66,
    138, 138), (101, 101, 141), (38, 153, 153), (66, 138, 141), (38, 153, 155), (41, 153, 153),
    (66, 141, 141), (41, 153, 155), (59, 138, 153), (89, 131, 131), (59, 138, 155), (59, 141,
    153), (59, 131, 164), (101, 101, 153)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block14 (n : ℕ) (hl : 355 < n) (hh : n ≤ 380) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 355) (count := 25) [(50, 153, 153), (66, 138, 153), (89, 131, 138), (66, 138, 155), (54, 153, 153), (89, 131,
    141), (54, 153, 155), (101, 131, 131), (54, 155, 155), (89, 138, 138), (38, 164, 164), (59,
    153, 155), (89, 138, 141), (59, 155, 155), (101, 131, 138), (89, 141, 141), (66, 153, 153),
    (101, 131, 141), (66, 153, 155), (89, 131, 155), (66, 155, 155), (101, 138, 138), (50, 164,
    164), (50, 153, 176), (101, 138, 141)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block15 (n : ℕ) (hl : 380 < n) (hh : n ≤ 405) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 380) (count := 25) [(41, 164, 176), (89, 138, 155), (101, 141, 141), (89, 131, 164), (101, 131, 153), (24, 153,
    209), (101, 131, 155), (59, 153, 176), (21, 153, 215), (38, 176, 176), (89, 138, 164), (101,
    138, 153), (131, 131, 131), (101, 138, 155), (89, 153, 153), (101, 131, 164), (89, 153,
    155), (54, 141, 203), (89, 155, 155), (131, 131, 138), (54, 141, 206), (50, 176, 176), (131,
    131, 141), (54, 141, 209), (41, 176, 188)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block16 (n : ℕ) (hl : 405 < n) (hh : n ≤ 430) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 405) (count := 25) [(89, 153, 164), (131, 138, 138), (89, 155, 164), (101, 153, 155), (131, 138, 141), (101,
    155, 155), (6, 203, 203), (131, 141, 141), (138, 138, 138), (131, 131, 153), (54, 153, 209),
    (138, 138, 141), (101, 153, 164), (66, 138, 215), (138, 141, 141), (15, 203, 203), (131,
    138, 153), (141, 141, 141), (131, 138, 155), (131, 141, 153), (131, 131, 164), (131, 141,
    155), (66, 153, 209), (138, 138, 153), (101, 153, 176)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block17 (n : ℕ) (hl : 430 < n) (hh : n ≤ 455) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 430) (count := 25) [(138, 138, 155), (138, 141, 153), (131, 138, 164), (138, 141, 155), (141, 141, 153), (131,
    141, 164), (131, 153, 153), (131, 131, 176), (131, 153, 155), (138, 138, 164), (131, 155,
    155), (66, 188, 188), (138, 141, 164), (138, 153, 153), (131, 138, 176), (138, 153, 155),
    (141, 153, 153), (138, 155, 155), (141, 153, 155), (131, 155, 164), (141, 155, 155), (138,
    138, 176), (101, 176, 176), (24, 215, 215), (138, 153, 164)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block18 (n : ℕ) (hl : 455 < n) (hh : n ≤ 480) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 455) (count := 25) [(50, 203, 203), (138, 155, 164), (141, 153, 164), (153, 153, 153), (141, 155, 164), (153,
    153, 155), (131, 155, 176), (153, 155, 155), (138, 138, 188), (155, 155, 155), (138, 164,
    164), (138, 153, 176), (89, 176, 203), (141, 164, 164), (153, 153, 164), (131, 164, 176),
    (153, 155, 164), (24, 218, 231), (155, 155, 164), (131, 141, 203), (15, 215, 246), (101,
    188, 188), (138, 164, 176), (138, 153, 188), (89, 188, 203)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block19 (n : ℕ) (hl : 480 < n) (hh : n ≤ 505) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 480) (count := 25) [(153, 164, 164), (153, 153, 176), (155, 164, 164), (153, 155, 176), (141, 141, 203), (155,
    155, 176), (131, 153, 203), (141, 141, 206), (131, 155, 203), (138, 176, 176), (141, 141,
    209), (164, 164, 164), (141, 176, 176), (153, 153, 188), (155, 164, 176), (153, 155, 188),
    (141, 153, 203), (155, 155, 188), (141, 155, 203), (141, 153, 206), (89, 206, 206), (138,
    176, 188), (141, 153, 209), (164, 164, 176), (153, 176, 176)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block20 (n : ℕ) (hl : 505 < n) (hh : n ≤ 530) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 505) (count := 25) [(138, 153, 215), (155, 176, 176), (141, 164, 203), (153, 153, 203), (131, 176, 203), (153,
    155, 203), (153, 153, 206), (155, 155, 203), (138, 188, 188), (153, 153, 209), (164, 176,
    176), (141, 188, 188), (141, 141, 236), (155, 176, 188), (141, 176, 203), (153, 153, 215),
    (131, 188, 203), (141, 176, 206), (153, 153, 218), (131, 188, 206), (141, 176, 209), (141,
    155, 231), (176, 176, 176), (153, 188, 188), (141, 153, 236)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block21 (n : ℕ) (hl : 530 < n) (hh : n ≤ 555) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 530) (count := 25) [(155, 188, 188), (141, 188, 203), (138, 164, 231), (155, 176, 203), (141, 188, 206), (141,
    164, 231), (131, 203, 203), (141, 188, 209), (153, 155, 231), (164, 188, 188), (138, 188,
    215), (153, 153, 236), (164, 176, 203), (138, 203, 203), (138, 176, 231), (155, 188, 203),
    (141, 203, 203), (141, 176, 231), (155, 188, 206), (138, 206, 206), (89, 231, 231), (176,
    188, 188), (141, 206, 206), (153, 155, 246), (164, 188, 203)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block22 (n : ℕ) (hl : 555 < n) (hh : n ≤ 580) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 555) (count := 25) [(138, 209, 209), (138, 188, 231), (164, 188, 206), (153, 203, 203), (141, 188, 231), (155,
    203, 203), (153, 203, 206), (101, 231, 231), (188, 188, 188), (153, 206, 206), (89, 231,
    246), (176, 188, 203), (153, 206, 209), (50, 231, 288), (164, 203, 203), (153, 209, 209),
    (138, 203, 231), (164, 203, 206), (153, 206, 215), (138, 206, 231), (164, 206, 206), (153,
    209, 215), (138, 209, 231), (188, 188, 203), (153, 209, 218)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block23 (n : ℕ) (hl : 580 < n) (hh : n ≤ 605) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 580) (count := 25) [(141, 209, 231), (176, 203, 203), (153, 215, 215), (138, 215, 231), (176, 203, 206), (153,
    215, 218), (138, 218, 231), (176, 206, 206), (153, 218, 218), (141, 218, 231), (176, 206,
    209), (155, 206, 231), (131, 231, 231), (188, 203, 203), (155, 209, 231), (141, 209, 246),
    (188, 203, 206), (164, 203, 231), (153, 215, 231), (188, 206, 206), (155, 215, 231), (153,
    218, 231), (188, 206, 209), (155, 218, 231), (138, 231, 236)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block24 (n : ℕ) (hl : 605 < n) (hh : n ≤ 630) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 605) (count := 25) [(188, 209, 209), (188, 188, 231), (141, 231, 236), (203, 203, 203), (164, 215, 231), (66,
    236, 309), (203, 203, 206), (164, 218, 231), (153, 215, 246), (203, 206, 206), (176, 209,
    231), (155, 231, 231), (206, 206, 206), (155, 218, 246), (153, 231, 236), (203, 209, 209),
    (176, 215, 231), (131, 246, 246), (206, 209, 209), (176, 218, 231), (164, 231, 231), (209,
    209, 209), (188, 209, 231), (138, 203, 288), (206, 209, 215)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block25 (n : ℕ) (hl : 630 < n) (hh : n ≤ 655) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 630) (count := 25) [(164, 231, 236), (155, 231, 246), (203, 215, 215), (188, 215, 231), (153, 236, 246), (206,
    215, 215), (188, 218, 231), (176, 231, 231), (209, 215, 215), (203, 206, 231), (164, 231,
    246), (206, 218, 218), (203, 209, 231), (138, 218, 288), (215, 215, 215), (206, 209, 231),
    (155, 246, 246), (215, 215, 218), (203, 215, 231), (188, 231, 231), (215, 218, 218), (203,
    218, 231), (176, 231, 246), (218, 218, 218), (206, 218, 231)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block26 (n : ℕ) (hl : 655 < n) (hh : n ≤ 680) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 655) (count := 25) [(164, 246, 246), (203, 218, 236), (209, 218, 231), (153, 218, 288), (188, 236, 236), (215,
    215, 231), (138, 236, 288), (209, 218, 236), (215, 218, 231), (203, 231, 231), (215, 215,
    236), (218, 218, 231), (206, 231, 231), (215, 218, 236), (203, 231, 236), (209, 231, 231),
    (218, 218, 236), (206, 231, 236), (155, 231, 288), (203, 236, 236), (209, 231, 236), (215,
    231, 231), (206, 236, 236), (215, 218, 246), (218, 231, 231)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block27 (n : ℕ) (hl : 680 < n) (hh : n ≤ 705) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 680) (count := 25) [(209, 236, 236), (215, 231, 236), (206, 231, 246), (176, 218, 290), (218, 231, 236), (209,
    231, 246), (215, 236, 236), (206, 236, 246), (155, 246, 288), (218, 236, 236), (209, 236,
    246), (215, 231, 246), (231, 231, 231), (188, 218, 288), (203, 246, 246), (188, 218, 290),
    (215, 236, 246), (231, 231, 236), (203, 206, 290), (218, 236, 246), (209, 246, 246), (176,
    236, 290), (231, 236, 236), (164, 231, 309), (206, 209, 290)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block28 (n : ℕ) (hl : 705 < n) (hh : n ≤ 730) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 705) (count := 25) [(203, 215, 288), (215, 246, 246), (236, 236, 236), (203, 218, 288), (218, 246, 246), (131,
    290, 290), (188, 236, 288), (231, 236, 246), (138, 288, 288), (209, 218, 288), (138, 288,
    290), (141, 288, 288), (236, 236, 246), (141, 288, 290), (215, 215, 290), (215, 218, 288),
    (188, 246, 288), (231, 246, 246), (218, 218, 288), (206, 231, 288), (218, 218, 290), (203,
    236, 288), (236, 246, 246), (153, 288, 288), (206, 236, 288)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block29 (n : ℕ) (hl : 730 < n) (hh : n ≤ 755) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 730) (count := 25) [(155, 288, 288), (206, 236, 290), (209, 236, 288), (215, 231, 288), (155, 290, 290), (215,
    231, 290), (203, 246, 288), (246, 246, 246), (215, 236, 288), (164, 288, 288), (215, 236,
    290), (218, 236, 288), (209, 246, 288), (164, 290, 290), (209, 246, 290), (206, 231, 309),
    (215, 218, 314), (203, 236, 309), (215, 246, 288), (231, 231, 288), (215, 246, 290), (176,
    288, 288), (203, 236, 314), (176, 288, 290), (231, 236, 288)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block30 (n : ℕ) (hl : 755 < n) (hh : n ≤ 780) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 755) (count := 25) [(176, 290, 290), (231, 236, 290), (203, 246, 309), (141, 309, 309), (236, 236, 288), (164,
    288, 309), (236, 236, 290), (164, 290, 309), (188, 288, 288), (231, 246, 288), (188, 288,
    290), (231, 246, 290), (188, 290, 290), (141, 314, 314), (236, 246, 288), (153, 309, 309),
    (236, 246, 290), (155, 309, 309), (89, 290, 395), (176, 290, 309), (231, 236, 309), (138,
    288, 351), (155, 309, 314), (203, 288, 288), (246, 246, 288)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block31 (n : ℕ) (hl : 780 < n) (hh : n ≤ 805) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 780) (count := 25) [(203, 288, 290), (206, 288, 288), (203, 290, 290), (206, 288, 290), (209, 288, 288), (206,
    290, 290), (209, 288, 290), (206, 231, 351), (209, 290, 290), (188, 288, 314), (215, 288,
    288), (164, 314, 314), (215, 288, 290), (218, 288, 288), (215, 290, 290), (218, 288, 290),
    (215, 231, 351), (218, 290, 290), (176, 309, 314), (203, 288, 309), (246, 246, 309), (203,
    290, 309), (206, 288, 309), (176, 314, 314), (206, 290, 309)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block32 (n : ℕ) (hl : 805 < n) (hh : n ≤ 830) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 805) (count := 25) [(188, 309, 309), (231, 288, 288), (209, 290, 309), (231, 288, 290), (206, 290, 314), (231,
    290, 290), (236, 288, 288), (209, 290, 314), (236, 288, 290), (218, 288, 309), (236, 290,
    290), (218, 290, 309), (153, 314, 351), (215, 290, 314), (218, 288, 314), (203, 309, 309),
    (246, 288, 288), (236, 236, 351), (246, 288, 290), (138, 309, 378), (246, 290, 290), (209,
    309, 309), (231, 288, 309), (206, 309, 314), (231, 290, 309)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block33 (n : ℕ) (hl : 830 < n) (hh : n ≤ 855) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 830) (count := 25) [(203, 314, 314), (209, 309, 314), (215, 309, 309), (206, 314, 314), (236, 290, 309), (218,
    309, 309), (209, 314, 314), (215, 309, 314), (215, 246, 378), (236, 290, 314), (218, 309,
    314), (203, 288, 351), (246, 288, 309), (203, 290, 351), (246, 290, 309), (218, 314, 314),
    (206, 290, 351), (246, 288, 314), (231, 309, 309), (246, 290, 314), (164, 309, 378), (138,
    309, 405), (188, 314, 351), (236, 309, 309), (153, 351, 351)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block34 (n : ℕ) (hl : 855 < n) (hh : n ≤ 880) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 855) (count := 25) [(215, 290, 351), (155, 351, 351), (54, 351, 453), (231, 314, 314), (131, 351, 378), (176,
    290, 395), (89, 378, 395), (203, 309, 351), (288, 288, 288), (176, 236, 453), (288, 288,
    290), (138, 351, 378), (288, 290, 290), (246, 309, 314), (290, 290, 290), (206, 314, 351),
    (231, 290, 351), (164, 314, 395), (246, 314, 314), (215, 309, 351), (66, 405, 405), (236,
    290, 351), (176, 351, 351), (89, 395, 395), (215, 314, 351)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block35 (n : ℕ) (hl : 880 < n) (hh : n ≤ 905) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 880) (count := 25) [(215, 288, 378), (153, 351, 378), (218, 314, 351), (155, 351, 378), (288, 288, 309), (218,
    290, 378), (288, 290, 309), (203, 290, 395), (290, 290, 309), (288, 288, 314), (231, 309,
    351), (288, 290, 314), (164, 351, 378), (290, 290, 314), (203, 314, 378), (231, 314, 351),
    (141, 378, 378), (206, 314, 378), (231, 290, 378), (215, 290, 395), (236, 314, 351), (215,
    309, 378), (218, 290, 395), (236, 290, 378), (203, 351, 351)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block36 (n : ℕ) (hl : 905 < n) (hh : n ≤ 930) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 905) (count := 25) [(288, 309, 309), (215, 314, 378), (290, 309, 309), (153, 378, 378), (218, 314, 378), (288,
    309, 314), (246, 288, 378), (290, 309, 314), (246, 290, 378), (206, 314, 395), (288, 314,
    314), (215, 351, 351), (290, 314, 314), (215, 309, 395), (218, 351, 351), (131, 395, 395),
    (176, 351, 395), (231, 314, 378), (215, 314, 395), (206, 314, 405), (153, 378, 395), (309,
    309, 309), (236, 314, 378), (288, 290, 351), (24, 453, 453)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block37 (n : ℕ) (hl : 930 < n) (hh : n ≤ 955) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 930) (count := 25) [(290, 290, 351), (309, 309, 314), (231, 351, 351), (188, 351, 395), (206, 351, 378), (153,
    378, 405), (309, 314, 314), (236, 351, 351), (246, 288, 405), (231, 314, 395), (131, 405,
    405), (314, 314, 314), (153, 395, 395), (188, 378, 378), (155, 395, 395), (203, 290, 453),
    (218, 351, 378), (246, 351, 351), (176, 378, 395), (290, 309, 351), (141, 405, 405), (206,
    351, 395), (288, 314, 351), (288, 288, 378), (290, 314, 351)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block38 (n : ℕ) (hl : 955 < n) (hh : n ≤ 980) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 955) (count := 25) [(288, 290, 378), (153, 351, 453), (290, 290, 378), (203, 378, 378), (231, 351, 378), (188,
    378, 395), (206, 378, 378), (153, 405, 405), (218, 351, 395), (209, 378, 378), (176, 395,
    395), (59, 453, 455), (164, 351, 453), (309, 309, 351), (203, 314, 453), (215, 378, 378),
    (66, 453, 453), (288, 290, 395), (309, 314, 351), (246, 351, 378), (203, 378, 395), (290,
    309, 378), (188, 395, 395), (314, 314, 351), (288, 314, 378)] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block39 (n : ℕ) (hl : 980 < n) (hh : n ≤ 1000) :
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c :=
  applyBlock (start := 980) (count := 20) [(288, 288, 405), (290, 314, 378), (288, 290, 405), (153, 378, 453), (290, 290, 405), (176,
    405, 405), (231, 378, 378), (215, 378, 395), (206, 378, 405), (288, 351, 351), (218, 378,
    395), (290, 351, 351), (203, 395, 395), (290, 309, 395), (89, 453, 453), (309, 309, 378),
    (288, 314, 395), (188, 405, 405), (209, 395, 395), (231, 314, 455)] (by decide +kernel) n hl hh

theorem OMA.solution : OMA.R_oeis_a230516_R1.H1 := by
  intro n hn hn1000
  by_cases h0 : n ≤ 30
  · exact block0 n (by omega) h0
  by_cases h1 : n ≤ 55
  · exact block1 n (by omega) h1
  by_cases h2 : n ≤ 80
  · exact block2 n (by omega) h2
  by_cases h3 : n ≤ 105
  · exact block3 n (by omega) h3
  by_cases h4 : n ≤ 130
  · exact block4 n (by omega) h4
  by_cases h5 : n ≤ 155
  · exact block5 n (by omega) h5
  by_cases h6 : n ≤ 180
  · exact block6 n (by omega) h6
  by_cases h7 : n ≤ 205
  · exact block7 n (by omega) h7
  by_cases h8 : n ≤ 230
  · exact block8 n (by omega) h8
  by_cases h9 : n ≤ 255
  · exact block9 n (by omega) h9
  by_cases h10 : n ≤ 280
  · exact block10 n (by omega) h10
  by_cases h11 : n ≤ 305
  · exact block11 n (by omega) h11
  by_cases h12 : n ≤ 330
  · exact block12 n (by omega) h12
  by_cases h13 : n ≤ 355
  · exact block13 n (by omega) h13
  by_cases h14 : n ≤ 380
  · exact block14 n (by omega) h14
  by_cases h15 : n ≤ 405
  · exact block15 n (by omega) h15
  by_cases h16 : n ≤ 430
  · exact block16 n (by omega) h16
  by_cases h17 : n ≤ 455
  · exact block17 n (by omega) h17
  by_cases h18 : n ≤ 480
  · exact block18 n (by omega) h18
  by_cases h19 : n ≤ 505
  · exact block19 n (by omega) h19
  by_cases h20 : n ≤ 530
  · exact block20 n (by omega) h20
  by_cases h21 : n ≤ 555
  · exact block21 n (by omega) h21
  by_cases h22 : n ≤ 580
  · exact block22 n (by omega) h22
  by_cases h23 : n ≤ 605
  · exact block23 n (by omega) h23
  by_cases h24 : n ≤ 630
  · exact block24 n (by omega) h24
  by_cases h25 : n ≤ 655
  · exact block25 n (by omega) h25
  by_cases h26 : n ≤ 680
  · exact block26 n (by omega) h26
  by_cases h27 : n ≤ 705
  · exact block27 n (by omega) h27
  by_cases h28 : n ≤ 730
  · exact block28 n (by omega) h28
  by_cases h29 : n ≤ 755
  · exact block29 n (by omega) h29
  by_cases h30 : n ≤ 780
  · exact block30 n (by omega) h30
  by_cases h31 : n ≤ 805
  · exact block31 n (by omega) h31
  by_cases h32 : n ≤ 830
  · exact block32 n (by omega) h32
  by_cases h33 : n ≤ 855
  · exact block33 n (by omega) h33
  by_cases h34 : n ≤ 880
  · exact block34 n (by omega) h34
  by_cases h35 : n ≤ 905
  · exact block35 n (by omega) h35
  by_cases h36 : n ≤ 930
  · exact block36 n (by omega) h36
  by_cases h37 : n ≤ 955
  · exact block37 n (by omega) h37
  by_cases h38 : n ≤ 980
  · exact block38 n (by omega) h38
  exact block39 n (by omega) hn1000
