import OMAReductions.R_oeis_a230254_R1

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

private def certificate (n p : ℕ) : Prop :=
  p ≤ n ∧ 2 ∣ (p + 1) * (n - p) ∧ primeCert p ∧ primeCert (((p + 1) * (n - p)) / 2 + 1)

private instance (n : ℕ) (v : ℕ) : Decidable (certificate n v) := by
  unfold certificate
  infer_instance

private theorem applyBlock {start count : ℕ} (xs : List (ℕ))
    (hcheck : ∀ i : Fin count, certificate (start + i.val + 1) (xs[i.val]?.getD 0))
    (n : ℕ) (hlo : start < n) (hhi : n ≤ start + count) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime := by
  let i : Fin count := ⟨n - start - 1, by omega⟩
  have hi : start + i.val + 1 = n := by dsimp [i]; omega
  have hc : certificate n (xs[i.val]?.getD 0) := hi ▸ hcheck i
  obtain ⟨hb, hd, hp, hq⟩ := hc
  exact ⟨_, _, Nat.add_sub_of_le hb, primeCert_sound hp, hd, primeCert_sound hq⟩

set_option maxRecDepth 6000 in
private theorem block0 (n : ℕ) (hl : 3 < n) (hh : n ≤ 28) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 3) (count := 25) [3, 3, 2, 5, 3, 3, 2, 3, 3, 11, 2, 5, 7, 3, 3, 5, 7, 3, 2, 3, 3, 5, 2, 5, 11] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block1 (n : ℕ) (hl : 28 < n) (hh : n ≤ 53) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 28) (count := 25) [3, 2, 5, 3, 3, 7, 7, 3, 5, 3, 3, 19, 5, 2, 11, 3, 29, 2, 3, 11, 11, 2, 3, 7, 3] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block2 (n : ℕ) (hl : 53 < n) (hh : n ≤ 78) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 53) (count := 25) [2, 5, 3, 3, 11, 3, 47, 13, 11, 11, 7, 5, 2, 7, 3, 5, 2, 3, 3, 11, 2, 5, 7, 3, 3] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block3 (n : ℕ) (hl : 78 < n) (hh : n ≤ 103) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 78) (count := 25) [5, 7, 3, 19, 11, 3, 5, 2, 11, 11, 3, 47, 7, 3, 3, 2, 5, 23, 5, 3, 3, 7, 3, 2, 13] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block4 (n : ℕ) (hl : 103 < n) (hh : n ≤ 128) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 103) (count := 25) [7, 59, 2, 5, 3, 5, 2, 11, 7, 11, 3, 5, 3, 3, 11, 3, 47, 5, 2, 3, 19, 19, 11, 5, 3] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block5 (n : ℕ) (hl : 128 < n) (hh : n ≤ 153) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 128) (count := 25) [5, 2, 3, 11, 11, 2, 17, 11, 3, 3, 11, 79, 3, 2, 3, 3, 5, 7, 17, 11, 3, 2, 5, 23, 11] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block6 (n : ℕ) (hl : 153 < n) (hh : n ≤ 178) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 153) (count := 25) [2, 7, 3, 5, 3, 3, 7, 3, 2, 13, 11, 47, 19, 5, 3, 13, 7, 3, 7, 23, 47, 7, 3, 3, 23] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block7 (n : ℕ) (hl : 178 < n) (hh : n ≤ 203) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 178) (count := 25) [3, 59, 11, 2, 11, 7, 5, 2, 5, 11, 3, 2, 17, 3, 11, 3, 5, 7, 3, 11, 7, 7, 3, 19, 3] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block8 (n : ℕ) (hl : 203 < n) (hh : n ≤ 228) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 203) (count := 25) [47, 5, 2, 3, 23, 5, 2, 5, 3, 3, 7, 5, 11, 11, 3, 3, 7, 7, 2, 13, 3, 5, 2, 3, 11] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block9 (n : ℕ) (hl : 228 < n) (hh : n ≤ 253) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 228) (count := 25) [5, 19, 3, 11, 3, 2, 5, 3, 29, 31, 7, 59, 5, 3, 41, 11, 7, 2, 5, 3, 5, 2, 5, 3, 11] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block10 (n : ℕ) (hl : 253 < n) (hh : n ≤ 278) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 253) (count := 25) [2, 5, 7, 3, 11, 7, 7, 5, 7, 3, 3, 7, 2, 5, 11, 7, 107, 17, 7, 3, 2, 5, 3, 11, 19] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block11 (n : ℕ) (hl : 278 < n) (hh : n ≤ 303) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 278) (count := 25) [5, 7, 3, 2, 23, 3, 59, 7, 3, 3, 5, 2, 3, 19, 11, 2, 7, 3, 5, 11, 3, 47, 11, 3, 3] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block12 (n : ℕ) (hl : 303 < n) (hh : n ≤ 328) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 303) (count := 25) [11, 7, 2, 5, 11, 3, 2, 3, 3, 29, 7, 17, 7, 5, 3, 7, 19, 11, 11, 3, 3, 19, 2, 5, 43] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block13 (n : ℕ) (hl : 328 < n) (hh : n ≤ 353) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 328) (count := 25) [3, 47, 7, 3, 3, 2, 5, 11, 5, 19, 3, 59, 3, 11, 11, 3, 5, 11, 7, 3, 5, 2, 5, 7, 3] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block14 (n : ℕ) (hl : 353 < n) (hh : n ≤ 378) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 353) (count := 25) [47, 5, 19, 3, 11, 5, 359, 5, 2, 11, 7, 7, 2, 5, 11, 3, 7, 11, 3, 13, 3, 47, 19, 5, 3] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block15 (n : ℕ) (hl : 378 < n) (hh : n ≤ 403) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 378) (count := 25) [5, 7, 3, 2, 3, 11, 17, 2, 3, 19, 3, 47, 11, 11, 11, 7, 5, 3, 13, 131, 23, 79, 3, 2, 13] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block16 (n : ℕ) (hl : 403 < n) (hh : n ≤ 428) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 403) (count := 25) [19, 5, 2, 3, 3, 5, 2, 17, 7, 3, 2, 5, 3, 3, 59, 13, 59, 5, 2, 11, 7, 17, 71, 17, 11] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block17 (n : ℕ) (hl : 428 < n) (hh : n ≤ 453) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 428) (count := 25) [3, 2, 3, 3, 41, 3, 5, 11, 5, 179, 5, 7, 3, 2, 3, 3, 5, 3, 5, 23, 17, 2, 7, 11, 29] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block18 (n : ℕ) (hl : 453 < n) (hh : n ≤ 478) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 453) (count := 25) [7, 17, 3, 7, 3, 11, 79, 13, 2, 11, 11, 5, 11, 3, 71, 11, 79, 3, 7, 3, 2, 7, 3, 11, 11] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block19 (n : ℕ) (hl : 478 < n) (hh : n ≤ 503) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 478) (count := 25) [3, 107, 5, 7, 11, 19, 7, 2, 5, 3, 5, 2, 3, 11, 13, 2, 5, 43, 11, 3, 5, 7, 3, 2, 11] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block20 (n : ℕ) (hl : 503 < n) (hh : n ≤ 528) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 503) (count := 25) [83, 7, 2, 3, 23, 3, 47, 7, 3, 3, 2, 5, 47, 11, 3, 3, 7, 5, 3, 13, 7, 107, 2, 3, 3] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block21 (n : ℕ) (hl : 528 < n) (hh : n ≤ 553) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 528) (count := 25) [7, 47, 5, 31, 3, 3, 7, 19, 3, 11, 7, 47, 5, 2, 71, 31, 5, 3, 5, 3, 3, 2, 3, 71, 11] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block22 (n : ℕ) (hl : 553 < n) (hh : n ≤ 578) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 553) (count := 25) [2, 137, 11, 3, 23, 5, 7, 3, 7, 11, 3, 17, 7, 3, 11, 5, 2, 5, 19, 11, 2, 7, 11, 7, 3] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block23 (n : ℕ) (hl : 578 < n) (hh : n ≤ 603) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 578) (count := 25) [3, 7, 7, 23, 11, 3, 5, 2, 5, 3, 5, 2, 5, 7, 3, 11, 79, 3, 5, 19, 3, 59, 5, 7, 3] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block24 (n : ℕ) (hl : 603 < n) (hh : n ≤ 628) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 603) (count := 25) [7, 5, 2, 13, 11, 3, 47, 3, 11, 11, 2, 5, 7, 3, 3, 13, 19, 3, 43, 11, 23, 5, 2, 3, 19] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block25 (n : ℕ) (hl : 628 < n) (hh : n ≤ 653) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 628) (count := 25) [5, 179, 5, 3, 11, 11, 17, 71, 7, 83, 11, 19, 3, 3, 11, 3, 17, 2, 3, 3, 5, 19, 3, 11, 3] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block26 (n : ℕ) (hl : 653 < n) (hh : n ≤ 678) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 653) (count := 25) [3, 5, 3, 11, 23, 7, 47, 7, 2, 3, 11, 7, 2, 5, 11, 5, 107, 5, 11, 13, 2, 5, 7, 5, 11] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block27 (n : ℕ) (hl : 678 < n) (hh : n ≤ 703) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 678) (count := 25) [7, 7, 5, 2, 3, 23, 7, 3, 11, 19, 3, 2, 17, 7, 3, 2, 7, 11, 13, 19, 5, 59, 5, 2, 11] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block28 (n : ℕ) (hl : 703 < n) (hh : n ≤ 728) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 703) (count := 25) [7, 29, 7, 3, 23, 5, 2, 11, 23, 43, 2, 5, 3, 3, 11, 3, 419, 7, 3, 11, 43, 5, 2, 11, 3] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block29 (n : ℕ) (hl : 728 < n) (hh : n ≤ 753) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 728) (count := 25) [3, 2, 5, 3, 23, 7, 137, 7, 11, 3, 5, 19, 47, 23, 3, 3, 5, 2, 3, 11, 3, 2, 5, 3, 23] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block30 (n : ℕ) (hl : 753 < n) (hh : n ≤ 778) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 753) (count := 25) [2, 5, 167, 7, 3, 17, 19, 5, 11, 11, 3, 5, 7, 5, 3, 5, 2, 11, 7, 19, 3, 5, 11, 3, 11] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block31 (n : ℕ) (hl : 778 < n) (hh : n ≤ 803) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 778) (count := 25) [3, 107, 11, 2, 29, 7, 5, 3, 5, 3, 17, 127, 7, 3, 19, 3, 5, 23, 5, 11, 5, 67, 3, 2, 3] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block32 (n : ℕ) (hl : 803 < n) (hh : n ≤ 828) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 803) (count := 25) [11, 37, 3, 3, 11, 3, 2, 7, 3, 3, 7, 37, 3, 5, 71, 17, 7, 3, 2, 23, 23, 29, 2, 5, 11] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block33 (n : ℕ) (hl : 828 < n) (hh : n ≤ 853) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 828) (count := 25) [5, 19, 3, 7, 11, 2, 7, 3, 3, 19, 5, 59, 17, 11, 11, 11, 5, 11, 7, 11, 3, 7, 3, 3, 13] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block34 (n : ℕ) (hl : 853 < n) (hh : n ≤ 878) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 853) (count := 25) [2, 5, 47, 3, 59, 13, 7, 11, 2, 3, 3, 7, 2, 47, 23, 3, 2, 7, 7, 3, 7, 17, 3, 5, 31] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block35 (n : ℕ) (hl : 878 < n) (hh : n ≤ 903) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 878) (count := 25) [3, 47, 29, 2, 11, 23, 29, 2, 5, 83, 7, 7, 3, 7, 19, 3, 5, 3, 3, 11, 5, 179, 5, 7, 3] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block36 (n : ℕ) (hl : 903 < n) (hh : n ≤ 928) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 903) (count := 25) [71, 7, 23, 5, 3, 5, 7, 5, 11, 11, 3, 5, 7, 11, 3, 11, 19, 5, 2, 19, 11, 7, 3, 5, 11] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block37 (n : ℕ) (hl : 928 < n) (hh : n ≤ 953) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 928) (count := 25) [17, 47, 7, 7, 3, 2, 5, 3, 5, 3, 3, 7, 3, 3, 19, 47, 17, 43, 3, 11, 5, 2, 11, 11, 3] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block38 (n : ℕ) (hl : 953 < n) (hh : n ≤ 978) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 953) (count := 25) [2, 5, 3, 5, 11, 3, 59, 11, 7, 29, 31, 7, 2, 5, 3, 3, 2, 19, 83, 31, 2, 17, 7, 3, 3] (by decide +kernel) n hl hh

set_option maxRecDepth 6000 in
private theorem block39 (n : ℕ) (hl : 978 < n) (hh : n ≤ 1000) :
    ∃ p q : ℕ, p + q = n ∧ p.Prime ∧ 2 ∣ (p + 1) * q ∧ ((p + 1) * q / 2 + 1).Prime :=
  applyBlock (start := 978) (count := 22) [7, 59, 11, 2, 13, 11, 17, 7, 11, 31, 3, 2, 11, 3, 29, 2, 5, 3, 17, 11, 3, 19] (by decide +kernel) n hl hh

theorem OMA.solution : OMA.R_oeis_a230254_R1.H1 := by
  intro n hn hn1000
  by_cases h0 : n ≤ 28
  · exact block0 n (by omega) h0
  by_cases h1 : n ≤ 53
  · exact block1 n (by omega) h1
  by_cases h2 : n ≤ 78
  · exact block2 n (by omega) h2
  by_cases h3 : n ≤ 103
  · exact block3 n (by omega) h3
  by_cases h4 : n ≤ 128
  · exact block4 n (by omega) h4
  by_cases h5 : n ≤ 153
  · exact block5 n (by omega) h5
  by_cases h6 : n ≤ 178
  · exact block6 n (by omega) h6
  by_cases h7 : n ≤ 203
  · exact block7 n (by omega) h7
  by_cases h8 : n ≤ 228
  · exact block8 n (by omega) h8
  by_cases h9 : n ≤ 253
  · exact block9 n (by omega) h9
  by_cases h10 : n ≤ 278
  · exact block10 n (by omega) h10
  by_cases h11 : n ≤ 303
  · exact block11 n (by omega) h11
  by_cases h12 : n ≤ 328
  · exact block12 n (by omega) h12
  by_cases h13 : n ≤ 353
  · exact block13 n (by omega) h13
  by_cases h14 : n ≤ 378
  · exact block14 n (by omega) h14
  by_cases h15 : n ≤ 403
  · exact block15 n (by omega) h15
  by_cases h16 : n ≤ 428
  · exact block16 n (by omega) h16
  by_cases h17 : n ≤ 453
  · exact block17 n (by omega) h17
  by_cases h18 : n ≤ 478
  · exact block18 n (by omega) h18
  by_cases h19 : n ≤ 503
  · exact block19 n (by omega) h19
  by_cases h20 : n ≤ 528
  · exact block20 n (by omega) h20
  by_cases h21 : n ≤ 553
  · exact block21 n (by omega) h21
  by_cases h22 : n ≤ 578
  · exact block22 n (by omega) h22
  by_cases h23 : n ≤ 603
  · exact block23 n (by omega) h23
  by_cases h24 : n ≤ 628
  · exact block24 n (by omega) h24
  by_cases h25 : n ≤ 653
  · exact block25 n (by omega) h25
  by_cases h26 : n ≤ 678
  · exact block26 n (by omega) h26
  by_cases h27 : n ≤ 703
  · exact block27 n (by omega) h27
  by_cases h28 : n ≤ 728
  · exact block28 n (by omega) h28
  by_cases h29 : n ≤ 753
  · exact block29 n (by omega) h29
  by_cases h30 : n ≤ 778
  · exact block30 n (by omega) h30
  by_cases h31 : n ≤ 803
  · exact block31 n (by omega) h31
  by_cases h32 : n ≤ 828
  · exact block32 n (by omega) h32
  by_cases h33 : n ≤ 853
  · exact block33 n (by omega) h33
  by_cases h34 : n ≤ 878
  · exact block34 n (by omega) h34
  by_cases h35 : n ≤ 903
  · exact block35 n (by omega) h35
  by_cases h36 : n ≤ 928
  · exact block36 n (by omega) h36
  by_cases h37 : n ≤ 953
  · exact block37 n (by omega) h37
  by_cases h38 : n ≤ 978
  · exact block38 n (by omega) h38
  exact block39 n (by omega) hn1000
