import OMAStatements.S_mo_423766

open Filter

namespace SmoothGap

private noncomputable def primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

private theorem primeAt_strictMono : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem primeAt_prime (i : ℕ) : (primeAt i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem primeAt_nine : primeAt 9 = 29 := by
  have h : Nat.count Nat.Prime 29 = 9 := by decide
  simpa only [primeAt, h] using (Nat.nth_count (p := Nat.Prime)
    (n := 29) (by decide : Nat.Prime 29))

private theorem log_primeAt_lower (i : ℕ) : (1 / 2 : ℝ) < Real.log (primeAt i) := by
  have h : (2 : ℝ) ≤ primeAt i := by exact_mod_cast (primeAt_prime i).two_le
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h
  linarith [Real.log_two_gt_d9]

private theorem log_primeAt_large (i : ℕ) (hi : 9 ≤ i) : 3 < Real.log (primeAt i) := by
  have h : (29 : ℝ) ≤ primeAt i := by
    exact_mod_cast (primeAt_nine ▸ primeAt_strictMono.monotone hi)
  have he : Real.exp 3 < 29 := by
    have hpow := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le
      (by decide : (3 : ℕ) ≠ 0)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  rw [← Real.log_exp 3]
  exact Real.log_lt_log (Real.exp_pos _) (he.trans_le h)

private theorem reconstruct {n : ℕ} (hn : n ≠ 0)
    (hs : n ∈ Nat.smoothNumbers (primeAt 63 + 1)) :
    (∏ i : Fin 64, primeAt i.val ^ n.factorization (primeAt i.val)) = n := by
  classical
  let f : Fin 64 → ℕ := fun i => primeAt i.val
  have hsupport : n.factorization.support ⊆ Finset.univ.image f := by
    intro p hp
    rw [Nat.support_factorization] at hp
    have hprime := (Nat.mem_primeFactors.mp hp).1
    have hdvd := (Nat.mem_primeFactors.mp hp).2.1
    have hle : p ≤ primeAt 63 := by
      have := Nat.mem_smoothNumbers'.mp hs p hprime hdvd
      omega
    have heq : primeAt (Nat.count Nat.Prime p) = p := Nat.nth_count hprime
    have hindex : Nat.count Nat.Prime p ≤ 63 := by
      by_contra! h
      exact (not_lt_of_ge hle) (heq ▸ primeAt_strictMono h)
    exact Finset.mem_image.mpr ⟨⟨Nat.count Nat.Prime p, by omega⟩, Finset.mem_univ _, heq⟩
  have hinj : Function.Injective f := fun _ _ h =>
    Fin.ext (primeAt_strictMono.injective h)
  change (∏ i : Fin 64, f i ^ n.factorization (f i)) = n
  calc
    _ = ∏ p ∈ Finset.univ.image f, p ^ n.factorization p :=
      (Finset.prod_image (f := fun p => p ^ n.factorization p) hinj.injOn).symm
    _ = n.factorization.prod (fun p k => p ^ k) :=
      (Finsupp.prod_of_support_subset _ hsupport _ (fun _ _ => pow_zero _)).symm
    _ = n := Nat.prod_factorization_pow_eq_self hn

private theorem exponent_bound {n : ℕ} (hn : n ≠ 0)
    (hs : n ∈ Nat.smoothNumbers (primeAt 63 + 1)) (i : Fin 64) :
    (n.factorization (primeAt i.val) : ℝ) * Real.log (primeAt i.val) ≤ Real.log n := by
  have hpow : primeAt i.val ^ n.factorization (primeAt i.val) ≤ n := by
    calc
      _ ≤ ∏ j : Fin 64, primeAt j.val ^ n.factorization (primeAt j.val) := by
        apply Finset.single_le_prod' (a := i) _ (Finset.mem_univ i)
        intro j _
        exact one_le_pow₀ (by have := (primeAt_prime j.val).two_le; omega)
      _ = n := reconstruct hn hs
  have hp : (0 : ℝ) < primeAt i.val := by exact_mod_cast (primeAt_prime i.val).pos
  have h : (primeAt i.val : ℝ) ^ n.factorization (primeAt i.val) ≤ (n : ℝ) := by
    exact_mod_cast hpow
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos hp _) h

private noncomputable def grid (m : ℕ) (i : ℕ) : ℝ :=
  (4 * m : ℕ) + (i : ℝ) / (4 * m : ℝ) ^ 63

private theorem grid_lower (m i : ℕ) : (4 * m : ℝ) ≤ grid m i := by
  simp only [grid, Nat.cast_mul, Nat.cast_ofNat]
  exact le_add_of_nonneg_right (by positivity)

private theorem grid_le {m : ℕ} (hm : 0 < m) {i : ℕ} (hi : i ≤ (4 * m) ^ 64) :
    grid m i ≤ 8 * m := by
  have hb : (0 : ℝ) < 4 * m := by positivity
  have hc : (i : ℝ) ≤ (4 * m : ℝ) ^ 64 := by exact_mod_cast hi
  have hd : (i : ℝ) / (4 * m : ℝ) ^ 63 ≤ 4 * m := by
    apply (div_le_iff₀ (pow_pos hb _)).2
    simpa only [← pow_succ'] using hc
  simp only [grid, Nat.cast_mul, Nat.cast_ofNat]
  linarith

private theorem interval_upper {m : ℕ} (hm : 0 < m) (i : ℕ) :
    Real.exp (grid m i) + Real.exp (grid m i) / Real.log (Real.exp (grid m i)) ^ 63 ≤
      Real.exp (grid m (i + 1)) := by
  have hb : (0 : ℝ) < 4 * m := by positivity
  have hg := grid_lower m i
  have heq : grid m (i + 1) = grid m i + 1 / (4 * m : ℝ) ^ 63 := by
    simp only [grid, Nat.cast_add, Nat.cast_one]
    ring
  rw [Real.log_exp, heq, Real.exp_add]
  have hd : (1 : ℝ) / grid m i ^ 63 ≤ 1 / (4 * m : ℝ) ^ 63 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hb _) (pow_le_pow_left₀ hb.le hg _)
  have he := Real.add_one_le_exp (1 / (4 * m : ℝ) ^ 63)
  calc
    _ = Real.exp (grid m i) * (1 + 1 / grid m i ^ 63) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

private theorem grid_mono {m : ℕ} (hm : 0 < m) : Monotone (grid m) := by
  intro i j hij
  have hb : (0 : ℝ) < 4 * m := by positivity
  have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  unfold grid
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hij' (pow_pos hb 63).le)

private theorem box_card_lt {m : ℕ} (hm : 0 < m) :
    (17 * m) ^ 9 * (3 * m) ^ 55 < (4 * m) ^ 64 := by
  rw [mul_pow, mul_pow, mul_pow]
  have hc : 17 ^ 9 * 3 ^ 55 < (4 : ℕ) ^ 64 := by decide
  have hh := Nat.mul_lt_mul_of_pos_right hc (pow_pos hm 64)
  calc
    17 ^ 9 * m ^ 9 * (3 ^ 55 * m ^ 55) =
        (17 ^ 9 * 3 ^ 55) * m ^ (9 + 55) := by rw [pow_add]; ac_rfl
    _ < (4 : ℕ) ^ 64 * m ^ 64 := hh

end SmoothGap

open SmoothGap

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423766.main) := by
  classical
  intro h
  change ∀ d : ℕ, 2 ≤ d → ∀ᶠ x : ℝ in atTop,
    ∃ n ∈ Nat.smoothNumbers (Nat.nth Nat.Prime (d - 1) + 1),
      (n : ℝ) ∈ Set.Ico x (x + x / Real.log x ^ (d - 1)) at h
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp (h 64 (by decide))
  obtain ⟨m, hm⟩ := exists_nat_gt (max a 0)
  have hmR : (0 : ℝ) < m := (le_max_right a 0).trans_lt hm
  have hmpos : 0 < m := by exact_mod_cast hmR
  have hstart : ∀ i, a ≤ Real.exp (grid m i) := by
    intro i
    have hma : a < (m : ℝ) := (le_max_left a 0).trans_lt hm
    linarith [Real.add_one_le_exp (grid m i), grid_lower m i]
  -- Each proposed interval fits inside its own logarithmic grid cell.
  have hw : ∀ i : Fin ((4 * m) ^ 64), ∃ n : ℕ,
      n ∈ Nat.smoothNumbers (primeAt 63 + 1) ∧
        Real.exp (grid m i.val) ≤ (n : ℝ) ∧ (n : ℝ) < Real.exp (grid m (i.val + 1)) := by
    intro i
    obtain ⟨n, hn, hx⟩ := ha _ (hstart i.val)
    exact ⟨n, hn, hx.1, hx.2.trans_le (interval_upper hmpos _)⟩
  choose n hns hnlow hnhigh using hw
  have hnzero (i) : n i ≠ 0 := by
    have hp := (Real.exp_pos (grid m i.val)).trans_le (hnlow i)
    exact_mod_cast (ne_of_gt hp)
  have hnlog (i) : Real.log (n i) ≤ 8 * m := by
    have h := Real.log_lt_log (by exact_mod_cast Nat.pos_of_ne_zero (hnzero i)) (hnhigh i)
    rw [Real.log_exp] at h
    exact h.le.trans (grid_le hmpos (Nat.succ_le_of_lt i.isLt))
  have hinj : Function.Injective n := by
    intro i j heq
    by_contra hne
    have distinct {s t : Fin ((4 * m) ^ 64)} (hst : s < t) : n s ≠ n t := by
      have hgrid := grid_mono hmpos (show s.val + 1 ≤ t.val from hst)
      have hh := (hnhigh s).trans_le ((Real.exp_le_exp.mpr hgrid).trans (hnlow t))
      exact_mod_cast hh.ne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact distinct hij heq
    · exact distinct hji heq.symm
  have small (i) (j : Fin 9) : (n i).factorization (primeAt j.val) < 17 * m := by
    have h := (exponent_bound (hnzero i) (hns i) (Fin.castAdd 55 j)).trans (hnlog i)
    change ((n i).factorization (primeAt j.val) : ℝ) * Real.log (primeAt j.val) ≤ 8 * m at h
    have hl := log_primeAt_lower j.val
    have hx : ((n i).factorization (primeAt j.val) : ℝ) < 17 * (m : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hl.le
        (show (0 : ℝ) ≤ ((n i).factorization (primeAt j.val) : ℝ) by positivity)
      linarith
    exact_mod_cast hx
  have large (i) (j : Fin 55) : (n i).factorization (primeAt (9 + j.val)) < 3 * m := by
    have h := (exponent_bound (hnzero i) (hns i) (Fin.natAdd 9 j)).trans (hnlog i)
    change ((n i).factorization (primeAt (9 + j.val)) : ℝ) *
      Real.log (primeAt (9 + j.val)) ≤ 8 * m at h
    have hl := log_primeAt_large (9 + j.val) (by omega)
    have hx : ((n i).factorization (primeAt (9 + j.val)) : ℝ) < 3 * (m : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hl.le
        (show (0 : ℝ) ≤ ((n i).factorization (primeAt (9 + j.val)) : ℝ) by positivity)
      linarith
    exact_mod_cast hx
  -- The exponent vectors would inject the cells into a strictly smaller box.
  let f : Fin ((4 * m) ^ 64) → (Fin 9 → Fin (17 * m)) × (Fin 55 → Fin (3 * m)) :=
    fun i => (fun j => ⟨_, small i j⟩, fun j => ⟨_, large i j⟩)
  have hf : Function.Injective f := by
    intro i j heq
    apply hinj
    rw [← reconstruct (hnzero i) (hns i), ← reconstruct (hnzero j) (hns j)]
    apply Finset.prod_congr rfl
    intro k _
    congr 1
    refine Fin.addCases (m := 9) (n := 55) ?_ ?_ k
    · intro a
      exact congrArg (fun p => (p.1 a).val) heq
    · intro a
      exact congrArg (fun p => (p.2 a).val) heq
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hcard
  exact (not_lt_of_ge hcard) (box_card_lt hmpos)
