import OMAStatements.S_aist_optimal_komlos_constant

-- Problem: Optimal constant in the Komlós vector-balancing theorem
-- Upstream: formal-conjectures statements/aist-optimal-komlos-constant.lean:0 (declaration OMA.S_aist_optimal_komlos_constant.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Proof: Upper bound K < 69013/10000 via Akbas-Sra epigraph lifting + Gaussian comparison + certified Taylor bound at C0 = 690129/100000;
--        Lower bound K >= 1 + sqrt 2 via Kunisky binary-tree construction.

section Section_Part1

open MeasureTheory Real Set Filter Topology OMA.S_aist_optimal_komlos_constant

namespace KomlosPart1

/-! ## Part I: Kunisky's binary-tree lower bound (`∀ K < 1 + √2, ¬ Balances K`) -/

/-- Recursive construction of Kunisky's depth-`d` binary tree of unit vectors:
`2^d` coordinates (`Fin (2^d)`) and `2^d - 1` vectors, each of squared Euclidean norm `≤ 1`,
such that every `±1` signing achieves a coordinate sum `≥ (1 + √2) * (1 - (1 / √2)^d)`. -/
lemma kunisky_tree_exact (d : ℕ) :
    ∃ (n : ℕ) (v : Fin n → Fin (2 ^ d) → ℝ),
      (∀ i, ∑ j, v i j ^ 2 ≤ 1) ∧
      ∀ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
        ∃ j : Fin (2 ^ d), (1 + Real.sqrt 2) * (1 - (1 / Real.sqrt 2) ^ d) ≤ ∑ i, ε i * v i j := by
  induction d with
  | zero =>
    refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun ε _ => ⟨⟨0, by norm_num⟩, ?_⟩⟩
    simp
  | succ d ih =>
    rcases ih with ⟨n, v, hnorm, hsum⟩
    -- Build n' = n + n + 1 vectors on Fin (2 ^ (d + 1)) ≃ Fin (2 ^ d) ⊕ Fin (2 ^ d)
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    let eCoord : Fin (2 ^ (d + 1)) ≃ Fin (2 ^ d) ⊕ Fin (2 ^ d) :=
      (finCongr hpow).trans finSumFinEquiv.symm
    let eVec : Fin (n + n + 1) ≃ (Fin n ⊕ Fin n) ⊕ Fin 1 :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin 1)))
    let r : ℝ := (1 / Real.sqrt 2) ^ (d + 1)
    let v' : Fin (n + n + 1) → Fin (2 ^ (d + 1)) → ℝ := fun i j =>
      match eVec i, eCoord j with
      | Sum.inl (Sum.inl iL), Sum.inl jL => v iL jL
      | Sum.inl (Sum.inr iR), Sum.inr jR => v iR jR
      | Sum.inr _, Sum.inl _ => r
      | Sum.inr _, Sum.inr _ => -r
      | _, _ => 0
    refine ⟨n + n + 1, v', ?_, ?_⟩
    · intro i
      rw [← Equiv.sum_comp eCoord.symm]
      simp only [v', Equiv.apply_symm_apply]
      cases hvi : eVec i with
      | inl s =>
        cases s with
        | inl iL =>
          rw [Fintype.sum_sum_type]
          simp only [zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, add_zero]
          exact hnorm iL
        | inr iR =>
          rw [Fintype.sum_sum_type]
          simp only [zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, zero_add]
          exact hnorm iR
      | inr u =>
        rw [Fintype.sum_sum_type]
        simp only [neg_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hr_sq : r ^ 2 = (1 / 2 : ℝ) ^ (d + 1) := by
          have hr_eq : r = ((Real.sqrt 2)⁻¹) ^ (d + 1) := by simp [r]
          rw [hr_eq, ← pow_mul, mul_comm (d + 1) 2, pow_mul, inv_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
        rw [hr_sq]
        have hcalc : (2 ^ d : ℝ) * (1 / 2 : ℝ) ^ (d + 1) + (2 ^ d : ℝ) * (1 / 2 : ℝ) ^ (d + 1) = 1 := by
          rw [← two_mul, ← mul_assoc, pow_succ', one_div, inv_pow]
          have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
          field_simp [h2]
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcalc.le
    · intro ε hε
      let iRoot : Fin (n + n + 1) := eVec.symm (Sum.inr 0)
      have hε_root : ε iRoot = 1 ∨ ε iRoot = -1 := hε iRoot
      have hstep_id : (1 + Real.sqrt 2) * (1 - (1 / Real.sqrt 2) ^ (d + 1)) =
          (1 + Real.sqrt 2) * (1 - (1 / Real.sqrt 2) ^ d) + r := by
        have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        simp only [r, pow_succ]
        have h1 : (1 + Real.sqrt 2) * (1 - 1 / Real.sqrt 2) = 1 / Real.sqrt 2 := by
          field_simp [hsq]; nlinarith [hsq2]
        linear_combination (1 / Real.sqrt 2) ^ d * h1
      rcases hε_root with hpos | hneg
      · -- Root sign is +1: pick the left subtree!
        let εL : Fin n → ℝ := fun iL => ε (eVec.symm (Sum.inl (Sum.inl iL)))
        have hεL : ∀ iL, εL iL = 1 ∨ εL iL = -1 := fun iL => hε _
        obtain ⟨jL, hjL⟩ := hsum εL hεL
        refine ⟨eCoord.symm (Sum.inl jL), ?_⟩
        rw [← Equiv.sum_comp eVec.symm]
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one]
        simp only [v', Equiv.apply_symm_apply, mul_zero, Finset.sum_const_zero, add_zero]
        have hroot_eq : ε (eVec.symm (Sum.inr 0)) * r = r := by
          change ε iRoot * r = r; rw [hpos, one_mul]
        rw [hroot_eq, hstep_id]
        exact add_le_add hjL le_rfl
      · -- Root sign is -1: pick the right subtree!
        let εR : Fin n → ℝ := fun iR => ε (eVec.symm (Sum.inl (Sum.inr iR)))
        have hεR : ∀ iR, εR iR = 1 ∨ εR iR = -1 := fun iR => hε _
        obtain ⟨jR, hjR⟩ := hsum εR hεR
        refine ⟨eCoord.symm (Sum.inr jR), ?_⟩
        rw [← Equiv.sum_comp eVec.symm]
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one]
        simp only [v', Equiv.apply_symm_apply, mul_zero, Finset.sum_const_zero, zero_add]
        have hroot_eq : ε (eVec.symm (Sum.inr 0)) * -r = r := by
          change ε iRoot * -r = r; rw [hneg]; ring
        rw [hroot_eq, hstep_id]
        exact add_le_add hjR le_rfl

theorem kunisky_lower_bound : ∀ K : ℝ, K < 1 + Real.sqrt 2 → ¬ Balances K := by
  intro K hK hBal
  have hpos : 0 < 1 + Real.sqrt 2 := by positivity
  have hlt1 : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr two_pos)]
    have h1 : (1 : ℝ) < 2 := by norm_num
    simpa using Real.sqrt_lt_sqrt (by norm_num) h1
  have hgap : 0 < (1 + Real.sqrt 2 - K) / (1 + Real.sqrt 2) := div_pos (by linarith) hpos
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hgap hlt1
  obtain ⟨n, v, hnorm, hsum⟩ := kunisky_tree_exact d
  obtain ⟨ε, hε_sign, hε_bound⟩ := hBal (2 ^ d) n v hnorm
  obtain ⟨j, hj⟩ := hsum ε hε_sign
  have h1 : K < (1 + Real.sqrt 2) * (1 - (1 / Real.sqrt 2) ^ d) := by
    rw [lt_div_iff₀ hpos] at hd
    linarith
  have h2 : ∑ i, ε i * v i j ≤ K := (le_abs_self _).trans (hε_bound j)
  linarith

/-! ## Part III: H3 Numerical Enclosure (`G(π / C₀) ≤ 1` at `C₀ = 690129 / 100000`) -/

/-- Alternating Taylor bounds for `Real.exp (-x)` on `x ≥ 0`:
for even `2k`, `exp(-x) ≤ ∑_{j < 2k+1} (-x)^j / j!`; for odd `2k+1`, `∑_{j < 2k+2} (-x)^j / j! ≤ exp(-x)`. -/
lemma exp_neg_alternating_bounds (m : ℕ) :
    ∀ x : ℝ, 0 ≤ x →
      (Even m → Real.exp (-x) ≤ ∑ j ∈ Finset.range (m + 1), (-x) ^ j / (j.factorial : ℝ)) ∧
      (Odd m → ∑ j ∈ Finset.range (m + 1), (-x) ^ j / (j.factorial : ℝ) ≤ Real.exp (-x)) := by
  induction m with
  | zero =>
    intro x hx
    refine ⟨fun _ => ?_, fun hodd => by simp at hodd⟩
    have h1 : ∑ j ∈ Finset.range (0 + 1), (-x) ^ j / (j.factorial : ℝ) = 1 := by simp
    rw [h1]
    exact Real.exp_le_one_iff.mpr (by linarith)
  | succ m ih =>
    intro x hx
    let P : ℝ → ℝ := fun t => ∑ j ∈ Finset.range (m + 2), (-t) ^ j / (j.factorial : ℝ)
    let Q : ℝ → ℝ := fun t => ∑ j ∈ Finset.range (m + 1), (-t) ^ j / (j.factorial : ℝ)
    have hP_deriv : ∀ t : ℝ, HasDerivAt P (-Q t) t := by
      intro t
      have hterm : ∀ j : ℕ, HasDerivAt (fun s : ℝ => (-s) ^ j / (j.factorial : ℝ))
          (if j = 0 then 0 else -((-t) ^ (j - 1) / ((j - 1).factorial : ℝ))) t := by
        intro j
        cases j with
        | zero =>
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
          exact hasDerivAt_const t (1 : ℝ)
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hd1 : HasDerivAt (fun s : ℝ => (-s) ^ (k + 1)) (-((k + 1 : ℝ) * (-t) ^ k)) t := by
            have h := (hasDerivAt_pow (k + 1) (-t)).comp t (hasDerivAt_neg t)
            refine h.congr_deriv ?_; push_cast; ring
          have hd2 := hd1.div_const ((k + 1).factorial : ℝ)
          refine hd2.congr_deriv ?_
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hf : (k.factorial : ℝ) ≠ 0 := by positivity
          push_cast; field_simp [hk, hf]
      have hsum_d := HasDerivAt.fun_sum (u := Finset.range (m + 2)) (fun j _ => hterm j)
      refine hsum_d.congr_deriv ?_
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel, Finset.sum_neg_distrib]
      rfl
    have hP0 : P 0 = 1 := by
      simp only [P]
      rw [Finset.sum_range_succ']
      simp [zero_pow (Nat.succ_ne_zero _)]
    have hdiff_deriv : ∀ t : ℝ, HasDerivAt (fun s => P s - Real.exp (-s)) (-Q t - Real.exp (-t) * -1) t := by
      intro t
      exact (hP_deriv t).sub ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))
    constructor
    · intro heven
      have hodd_m : Odd m := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
      have hmono := monotoneOn_of_deriv_nonneg (f := fun t => P t - Real.exp (-t)) (convex_Ici (0 : ℝ))
        (fun t _ => (hdiff_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hdiff_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Ici] at ht
          rw [(hdiff_deriv t).deriv]
          have hle := (ih t ht.le).2 hodd_m
          simp only [Q]; linarith)
      have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
      simp only [hP0, neg_zero, Real.exp_zero, sub_self] at h
      linarith
    · intro hodd
      have heven_m : Even m := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      have hanti := antitoneOn_of_deriv_nonpos (f := fun t => P t - Real.exp (-t)) (convex_Ici (0 : ℝ))
        (fun t _ => (hdiff_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hdiff_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Ici] at ht
          rw [(hdiff_deriv t).deriv]
          have hle := (ih t ht.le).1 heven_m
          simp only [Q]; linarith)
      have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
      simp only [hP0, neg_zero, Real.exp_zero, sub_self] at h
      linarith

/-- Polynomial integral: `∫ y in (0 : ℝ)..1, (1 - y)^2 * y^(2*j) = 2 / ((2*j+1)*(2*j+2)*(2*j+3))`. -/
lemma integral_one_sub_sq_mul_pow (j : ℕ) :
    ∫ y in (0 : ℝ)..1, (1 - y) ^ 2 * y ^ (2 * j) =
      2 / (((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 3 : ℕ) : ℝ)) := by
  have hexp : ∀ y : ℝ, (1 - y) ^ 2 * y ^ (2 * j) = y ^ (2 * j) - 2 * y ^ (2 * j + 1) + y ^ (2 * j + 2) := by
    intro y; ring
  simp_rw [hexp]
  have hi1 : IntervalIntegrable (fun y : ℝ => y ^ (2 * j)) volume 0 1 := (continuous_id.pow _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun y : ℝ => 2 * y ^ (2 * j + 1)) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun y : ℝ => y ^ (2 * j + 2)) volume 0 1 := (continuous_id.pow _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  have h1 : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((2 * j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have h3 : ((2 * j + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast
  field_simp [h1, h2, h3]
  ring

/-- Integration-by-parts identity for Akbas–Sra `G(k)`. -/
lemma G_eq_integral_unit {k : ℝ} :
    (1 / 12 : ℝ) * ∫ t in (0 : ℝ)..6,
        (6 - t) * ((4 / Real.sqrt (2 * Real.pi)) * ∫ s in (0 : ℝ)..(k * t / 2), Real.exp (-s ^ 2 / 2)) =
      (18 * k / Real.sqrt (2 * Real.pi)) *
        ∫ y in (0 : ℝ)..1, (1 - y) ^ 2 * Real.exp (-(9 * k ^ 2 / 2) * y ^ 2) := by
  let V : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..(k * t / 2), Real.exp (-s ^ 2 / 2)
  have hV_deriv : ∀ t : ℝ, HasDerivAt V ((k / 2) * Real.exp (-(k * t / 2) ^ 2 / 2)) t := by
    intro t
    have hcont : Continuous (fun s : ℝ => Real.exp (-s ^ 2 / 2)) :=
      Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const 2)
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 (k * t / 2))
      (hcont.stronglyMeasurableAtFilter volume (𝓝 (k * t / 2)))
      hcont.continuousAt
    have h2 : HasDerivAt (fun x : ℝ => k * x / 2) (k / 2) t := by
      have := ((hasDerivAt_id t).const_mul k).div_const 2
      refine this.congr_deriv ?_; ring
    refine (h1.comp t h2).congr_deriv ?_; ring
  have hF_deriv : ∀ t : ℝ, HasDerivAt (fun x => (-(6 - x) ^ 2 / 2) * V x)
      ((6 - t) * V t - (k / 4) * (6 - t) ^ 2 * Real.exp (-(k * t / 2) ^ 2 / 2)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => -(6 - x) ^ 2 / 2) (6 - t) t := by
      have ha : HasDerivAt (fun x : ℝ => 6 - x) (-1) t := by
        have h := (hasDerivAt_const t (6 : ℝ)).sub (hasDerivAt_id t)
        exact h.congr_deriv (by norm_num)
      have hb := ((ha.pow 2).neg).div_const 2
      refine hb.congr_deriv ?_; ring
    refine (h1.mul (hV_deriv t)).congr_deriv ?_; ring
  have hcont1 : Continuous (fun t : ℝ => (6 - t) * V t) :=
    (continuous_const.sub continuous_id).mul (continuous_iff_continuousAt.mpr fun t => (hV_deriv t).continuousAt)
  have hcont2 : Continuous (fun t : ℝ => (k / 4) * (6 - t) ^ 2 * Real.exp (-(k * t / 2) ^ 2 / 2)) :=
    (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).mul
      (Real.continuous_exp.comp (((((continuous_const.mul continuous_id).div_const 2).pow 2).neg).div_const 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 6)
    (fun t _ => hF_deriv t) ((hcont1.sub hcont2).intervalIntegrable 0 6)
  have hzero_rhs : (-(6 - 6) ^ 2 / 2) * V 6 - (-(6 - 0) ^ 2 / 2) * V 0 = 0 := by
    simp [V]
  rw [hzero_rhs, intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 6) (hcont2.intervalIntegrable 0 6)] at hftc
  have hibp : ∫ t in (0 : ℝ)..6, (6 - t) * V t =
      (k / 4) * ∫ t in (0 : ℝ)..6, (6 - t) ^ 2 * Real.exp (-(k * t / 2) ^ 2 / 2) := by
    have heq : (fun t : ℝ => (k / 4) * (6 - t) ^ 2 * Real.exp (-(k * t / 2) ^ 2 / 2)) =
        fun t => (k / 4) * ((6 - t) ^ 2 * Real.exp (-(k * t / 2) ^ 2 / 2)) := by ext t; ring
    rw [heq, intervalIntegral.integral_const_mul] at hftc
    linarith
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ => (6 - t) ^ 2 * Real.exp (-(k * t / 2) ^ 2 / 2)) (a := (0 : ℝ)) (b := 1) (c := 6) (by norm_num)
  have hscaled : ∫ t in (0 : ℝ)..6, (6 - t) ^ 2 * Real.exp (-(k * t / 2) ^ 2 / 2) =
      216 * ∫ y in (0 : ℝ)..1, (1 - y) ^ 2 * Real.exp (-(9 * k ^ 2 / 2) * y ^ 2) := by
    have h6 : (6 : ℝ) * 0 = 0 ∧ (6 : ℝ) * 1 = 6 := by norm_num
    rw [h6.1, h6.2, smul_eq_mul] at hsub
    have hpt : (fun y : ℝ => (6 - 6 * y) ^ 2 * Real.exp (-(k * (6 * y) / 2) ^ 2 / 2)) =
        fun y => 36 * ((1 - y) ^ 2 * Real.exp (-(9 * k ^ 2 / 2) * y ^ 2)) := by
      ext y
      have hexp_eq : -(k * (6 * y) / 2) ^ 2 / 2 = -(9 * k ^ 2 / 2) * y ^ 2 := by ring
      rw [hexp_eq]; ring
    rw [hpt, intervalIntegral.integral_const_mul] at hsub
    linarith
  have hpull_c : (fun t : ℝ => (6 - t) * ((4 / Real.sqrt (2 * Real.pi)) * V t)) =
      fun t => (4 / Real.sqrt (2 * Real.pi)) * ((6 - t) * V t) := by ext t; ring
  change (1 / 12 : ℝ) * ∫ t in (0 : ℝ)..6, (6 - t) * ((4 / Real.sqrt (2 * Real.pi)) * V t) = _
  rw [hpull_c, intervalIntegral.integral_const_mul, hibp, hscaled]
  ring

/-- H3: Certified numerical bound `G(π / C₀) ≤ 1` at `C₀ = 690129 / 100000`. -/
theorem scalar_bound_C0 :
    let C₀ : ℝ := 690129 / 100000
    (1 / 12 : ℝ) * ∫ t in (0 : ℝ)..6,
        (6 - t) * ((4 / Real.sqrt (2 * Real.pi)) * ∫ s in (0 : ℝ)..(Real.pi * t / (2 * C₀)), Real.exp (-s ^ 2 / 2)) ≤ 1 := by
  intro C₀
  simp_rw [show ∀ t : ℝ, Real.pi * t / (2 * C₀) = (Real.pi / C₀) * t / 2 from fun t => by ring]
  rw [G_eq_integral_unit]
  set z : ℝ := 9 * (Real.pi / C₀) ^ 2 / 2 with hz_def
  have hz_nn : 0 ≤ z := by positivity
  -- Bound exp (-z * y^2) by its degree-8 alternating Taylor polynomial on y ∈ [0, 1]
  have hpoly_le : ∫ y in (0 : ℝ)..1, (1 - y) ^ 2 * Real.exp (-z * y ^ 2) ≤
      ∑ j ∈ Finset.range 9, (-z) ^ j / (j.factorial : ℝ) *
        (2 / (((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 3 : ℕ) : ℝ))) := by
    have hpt : ∀ y ∈ uIcc (0 : ℝ) 1, (1 - y) ^ 2 * Real.exp (-z * y ^ 2) ≤
        ∑ j ∈ Finset.range 9, ((-z) ^ j / (j.factorial : ℝ)) * ((1 - y) ^ 2 * y ^ (2 * j)) := by
      intro y _
      have hexp := (exp_neg_alternating_bounds 8 (z * y ^ 2) (by positivity)).1 (by decide)
      have harg : -z * y ^ 2 = -(z * y ^ 2) := by ring
      rw [harg]
      have hmul := mul_le_mul_of_nonneg_left hexp (sq_nonneg (1 - y))
      rw [Finset.mul_sum] at hmul
      refine hmul.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
      have hpow : (-(z * y ^ 2)) ^ j = (-z) ^ j * y ^ (2 * j) := by
        rw [show -(z * y ^ 2) = (-z) * y ^ 2 by ring, mul_pow, ← pow_mul, mul_comm 2 j]
      rw [hpow]; ring
    have hiL : IntervalIntegrable (fun y : ℝ => (1 - y) ^ 2 * Real.exp (-z * y ^ 2)) volume 0 1 :=
      (((continuous_const.sub continuous_id).pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))).intervalIntegrable 0 1
    have hiR : ∀ j ∈ Finset.range 9,
        IntervalIntegrable (fun y : ℝ => ((-z) ^ j / (j.factorial : ℝ)) * ((1 - y) ^ 2 * y ^ (2 * j))) volume 0 1 :=
      fun j _ => (continuous_const.mul (((continuous_const.sub continuous_id).pow 2).mul (continuous_id.pow _))).intervalIntegrable 0 1
    calc ∫ y in (0 : ℝ)..1, (1 - y) ^ 2 * Real.exp (-z * y ^ 2)
        ≤ ∫ y in (0 : ℝ)..1, ∑ j ∈ Finset.range 9, ((-z) ^ j / (j.factorial : ℝ)) * ((1 - y) ^ 2 * y ^ (2 * j)) :=
          intervalIntegral.integral_mono_on (by norm_num) hiL (IntervalIntegrable.sum (Finset.range 9) hiR)
            (fun y hy => hpt y (by rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]))
      _ = ∑ j ∈ Finset.range 9, ∫ y in (0 : ℝ)..1, ((-z) ^ j / (j.factorial : ℝ)) * ((1 - y) ^ 2 * y ^ (2 * j)) :=
          intervalIntegral.integral_finsetSum hiR
      _ = ∑ j ∈ Finset.range 9, (-z) ^ j / (j.factorial : ℝ) *
            (2 / (((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 3 : ℕ) : ℝ))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [intervalIntegral.integral_const_mul, integral_one_sub_sq_mul_pow j]
  -- Enclose z using Real.pi_gt_d6 and Real.pi_lt_d6
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  set zlo : ℝ := 9 * (3141592 / 1000000 / C₀) ^ 2 / 2
  set zhi : ℝ := 9 * (3141593 / 1000000 / C₀) ^ 2 / 2
  have hz_lo : zlo ≤ z := by
    rw [hz_def]; simp only [zlo, C₀]
    have h1 : (3141592 / 1000000 : ℝ) / (690129 / 100000) ≤ Real.pi / (690129 / 100000) := by linarith
    have h2 : 0 ≤ (3141592 / 1000000 : ℝ) / (690129 / 100000) := by positivity
    nlinarith
  have hz_hi : z ≤ zhi := by
    rw [hz_def]; simp only [zhi, C₀]
    have h1 : Real.pi / (690129 / 100000) ≤ (3141593 / 1000000 : ℝ) / (690129 / 100000) := by linarith
    have h2 : 0 ≤ Real.pi / (690129 / 100000) := by positivity
    nlinarith
  have hzlo_nn : 0 ≤ zlo := by positivity
  -- Expand the 9-term sum and bound each even term above by zhi^j, each odd term above by -zlo^j
  have hsum_aux : ∀ (a b t : ℝ), 0 ≤ a → a ≤ t → t ≤ b →
      ∑ j ∈ Finset.range 9, (-t) ^ j / (j.factorial : ℝ) *
          (2 / (((2 * j + 1 : ℕ) : ℝ) * ((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 3 : ℕ) : ℝ))) ≤
        1 / 3 - a / 30 + b ^ 2 / 210 - a ^ 3 / 1512 + b ^ 4 / 11880 -
          a ^ 5 / 102960 + b ^ 6 / 982800 - a ^ 7 / 10281600 + b ^ 8 / 117210240 := by
    intro a b t ha hat htb
    have ht_nn : 0 ≤ t := ha.trans hat
    have hp1 : a ≤ t := hat
    have hp2 : t ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ht_nn htb 2
    have hp3 : a ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ ha hat 3
    have hp4 : t ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ht_nn htb 4
    have hp5 : a ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ ha hat 5
    have hp6 : t ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ ht_nn htb 6
    have hp7 : a ^ 7 ≤ t ^ 7 := pow_le_pow_left₀ ha hat 7
    have hp8 : t ^ 8 ≤ b ^ 8 := pow_le_pow_left₀ ht_nn htb 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hn2 : (-t) ^ 2 = t ^ 2 := by ring
    have hn3 : (-t) ^ 3 = -(t ^ 3) := by ring
    have hn4 : (-t) ^ 4 = t ^ 4 := by ring
    have hn5 : (-t) ^ 5 = -(t ^ 5) := by ring
    have hn6 : (-t) ^ 6 = t ^ 6 := by ring
    have hn7 : (-t) ^ 7 = -(t ^ 7) := by ring
    have hn8 : (-t) ^ 8 = t ^ 8 := by ring
    norm_num [Nat.factorial]
    rw [hn3, hn5, hn7]
    linarith [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8]
  have hsum_le := hsum_aux zlo zhi z hzlo_nn hz_lo hz_hi
  set S_hi : ℝ := 1 / 3 - zlo / 30 + zhi ^ 2 / 210 - zlo ^ 3 / 1512 + zhi ^ 4 / 11880 -
      zlo ^ 5 / 102960 + zhi ^ 6 / 982800 - zlo ^ 7 / 10281600 + zhi ^ 8 / 117210240
  have hS_hi_pos : 0 ≤ S_hi := by simp only [S_hi, zlo, zhi, C₀]; norm_num
  have hcoef_pos : 0 ≤ 18 * (Real.pi / C₀) / Real.sqrt (2 * Real.pi) := by positivity
  have hbound1 : 18 * (Real.pi / C₀) / Real.sqrt (2 * Real.pi) *
      ∫ y in (0 : ℝ)..1, (1 - y) ^ 2 * Real.exp (-z * y ^ 2) ≤
      18 * (Real.pi / C₀) / Real.sqrt (2 * Real.pi) * S_hi :=
    mul_le_mul_of_nonneg_left (hpoly_le.trans hsum_le) hcoef_pos
  -- Square the RHS: (18 * (π / C₀) / √(2π) * S_hi)^2 = (162 * π / C₀^2) * S_hi^2 < 1!
  have hsq_lt : (18 * (Real.pi / C₀) / Real.sqrt (2 * Real.pi) * S_hi) ^ 2 ≤ 1 := by
    have hsq_eq : (18 * (Real.pi / C₀) / Real.sqrt (2 * Real.pi) * S_hi) ^ 2 =
        (162 * Real.pi / C₀ ^ 2) * S_hi ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hC0_ne : C₀ ≠ 0 := by positivity
      field_simp [hpi_ne, hC0_ne]; ring
    rw [hsq_eq]
    have hnum : (162 * (3141593 / 1000000 : ℝ) / C₀ ^ 2) * S_hi ^ 2 ≤ 1 := by
      simp only [S_hi, zlo, zhi, C₀]; norm_num
    have hmono : (162 * Real.pi / C₀ ^ 2) * S_hi ^ 2 ≤ (162 * (3141593 / 1000000 : ℝ) / C₀ ^ 2) * S_hi ^ 2 := by
      have h1 : 162 * Real.pi / C₀ ^ 2 ≤ 162 * (3141593 / 1000000 : ℝ) / C₀ ^ 2 := by
        apply div_le_div_of_nonneg_right (by linarith) (by positivity)
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    exact hmono.trans hnum
  have hRHS_le : 18 * (Real.pi / C₀) / Real.sqrt (2 * Real.pi) * S_hi ≤ 1 := by
    nlinarith [mul_nonneg hcoef_pos hS_hi_pos]
  exact hbound1.trans hRHS_le

end KomlosPart1

end Section_Part1

section Section_Part2A

open MeasureTheory Complex Real Set Filter Topology

namespace KomlosPart2A

lemma integral_div_sq_add_sq_real {R a : ℝ} (ha : 0 < a) :
    ∫ x in (-R)..R, a / (x ^ 2 + a ^ 2) = 2 * Real.arctan (R / a) := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun t => Real.arctan (t / a)) (a / (x ^ 2 + a ^ 2)) x := by
    intro x
    have hd : HasDerivAt (fun t => t / a) (1 / a) x := by
      simpa using (hasDerivAt_id x).div_const a
    refine ((Real.hasDerivAt_arctan (x / a)).comp x hd).congr_deriv ?_
    have hden1 : 1 + (x / a) ^ 2 ≠ 0 := by positivity
    have hden2 : x ^ 2 + a ^ 2 ≠ 0 := by positivity
    have ha' : a ≠ 0 := ha.ne'
    field_simp [ha', hden1, hden2]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h1 x)]
  · rw [neg_div, Real.arctan_neg]; ring
  · apply Continuous.intervalIntegrable
    exact continuous_const.div (continuous_id.pow 2 |>.add continuous_const)
      (fun x => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos ha)))

lemma integral_mul_div_sq_add_sq_odd {R a : ℝ} (ha : 0 < a) :
    ∫ x in (-R)..R, x / (x ^ 2 + a ^ 2) = 0 := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun t => (1 / 2 : ℝ) * Real.log (t ^ 2 + a ^ 2))
      (x / (x ^ 2 + a ^ 2)) x := by
    intro x
    have hpos : x ^ 2 + a ^ 2 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos ha))
    have hd1 : HasDerivAt (fun t => t ^ 2 + a ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).add_const (a ^ 2))
    refine ((hd1.log hpos).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h1 x)]
  · simp
  · apply Continuous.intervalIntegrable
    exact continuous_id.div (continuous_id.pow 2 |>.add continuous_const)
      (fun x => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos ha)))

lemma integral_div_sq_add_sq_y {y₁ y₂ b R : ℝ} (hR : 0 < R) :
    ∫ y in y₁..y₂, R / (R ^ 2 + (y - b) ^ 2) =
      Real.arctan ((y₂ - b) / R) - Real.arctan ((y₁ - b) / R) := by
  have h1 : ∀ y : ℝ, HasDerivAt (fun t => Real.arctan ((t - b) / R))
      (R / (R ^ 2 + (y - b) ^ 2)) y := by
    intro y
    have hd : HasDerivAt (fun t => (t - b) / R) (1 / R) y := by
      simpa using ((hasDerivAt_id y).sub_const b).div_const R
    refine ((Real.hasDerivAt_arctan ((y - b) / R)).comp y hd).congr_deriv ?_
    have hden1 : 1 + ((y - b) / R) ^ 2 ≠ 0 := by positivity
    have hden2 : R ^ 2 + (y - b) ^ 2 ≠ 0 := by positivity
    have hR' : R ≠ 0 := hR.ne'
    field_simp [hR', hden1, hden2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h1 y)]
  apply Continuous.intervalIntegrable
  exact continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
    (fun y => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg (y - b))))

/-- Counterclockwise boundary integral of `f : ℂ → ℂ` around `[-R, R] × [y₁, y₂]`. -/
noncomputable def rectInt (f : ℂ → ℂ) (R y₁ y₂ : ℝ) : ℂ :=
  (((∫ x in (-R)..R, f ((x : ℂ) + (y₁ : ℂ) * I)) -
    ∫ x in (-R)..R, f ((x : ℂ) + (y₂ : ℂ) * I)) +
      I • ∫ y in y₁..y₂, f ((R : ℂ) + (y : ℂ) * I)) -
    I • ∫ y in y₁..y₂, f ((-R : ℂ) + (y : ℂ) * I)

lemma rectInt_const_mul (c : ℂ) (f : ℂ → ℂ) (R y₁ y₂ : ℝ) :
    rectInt (fun z => c * f z) R y₁ y₂ = c * rectInt f R y₁ y₂ := by
  simp only [rectInt, intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

lemma rectInt_add {f g : ℂ → ℂ} {R y₁ y₂ : ℝ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y₁ : ℂ) * I)) volume (-R) R)
    (hg1 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (y₁ : ℂ) * I)) volume (-R) R)
    (hf2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y₂ : ℂ) * I)) volume (-R) R)
    (hg2 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (y₂ : ℂ) * I)) volume (-R) R)
    (hf3 : IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + (y : ℂ) * I)) volume y₁ y₂)
    (hg3 : IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + (y : ℂ) * I)) volume y₁ y₂)
    (hf4 : IntervalIntegrable (fun y : ℝ => f ((-R : ℂ) + (y : ℂ) * I)) volume y₁ y₂)
    (hg4 : IntervalIntegrable (fun y : ℝ => g ((-R : ℂ) + (y : ℂ) * I)) volume y₁ y₂) :
    rectInt (fun z => f z + g z) R y₁ y₂ = rectInt f R y₁ y₂ + rectInt g R y₁ y₂ := by
  simp only [rectInt, intervalIntegral.integral_add hf1 hg1, intervalIntegral.integral_add hf2 hg2,
    intervalIntegral.integral_add hf3 hg3, intervalIntegral.integral_add hf4 hg4, smul_eq_mul]
  ring

lemma rectInt_congr {f g : ℂ → ℂ} {R y₁ y₂ : ℝ}
    (h1 : ∀ x ∈ uIcc (-R) R, f ((x : ℂ) + (y₁ : ℂ) * I) = g ((x : ℂ) + (y₁ : ℂ) * I))
    (h2 : ∀ x ∈ uIcc (-R) R, f ((x : ℂ) + (y₂ : ℂ) * I) = g ((x : ℂ) + (y₂ : ℂ) * I))
    (h3 : ∀ y ∈ uIcc y₁ y₂, f ((R : ℂ) + (y : ℂ) * I) = g ((R : ℂ) + (y : ℂ) * I))
    (h4 : ∀ y ∈ uIcc y₁ y₂, f ((-R : ℂ) + (y : ℂ) * I) = g ((-R : ℂ) + (y : ℂ) * I)) :
    rectInt f R y₁ y₂ = rectInt g R y₁ y₂ := by
  simp only [rectInt, intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2,
    intervalIntegral.integral_congr h3, intervalIntegral.integral_congr h4]

lemma rectInt_eq_zero_off_countable {f : ℂ → ℂ} {R y₁ y₂ : ℝ} {s : Set ℂ}
    (hs : s.Countable)
    (hcont : ContinuousOn f (uIcc (-R) R ×ℂ uIcc y₁ y₂))
    (hdiff : ∀ z ∈ (Ioo (min (-R) R) (max (-R) R) ×ℂ Ioo (min y₁ y₂) (max y₁ y₂)) \ s,
      DifferentiableAt ℂ f z) :
    rectInt f R y₁ y₂ = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    f ((-R : ℂ) + (y₁ : ℂ) * I) ((R : ℂ) + (y₂ : ℂ) * I) s hs
    (by simpa using hcont) (by simpa using hdiff)
  simpa [rectInt] using h

lemma rectInt_inv_sub_I_mul {R y₁ y₂ b : ℝ}
    (hR : 0 < R) (hy₁ : y₁ < b) (hy₂ : b < y₂) :
    rectInt (fun z => (z - (b : ℂ) * I)⁻¹) R y₁ y₂ = 2 * (Real.pi : ℂ) * I := by
  have hbot : ∫ x in (-R)..R, ((x : ℂ) + (y₁ : ℂ) * I - (b : ℂ) * I)⁻¹ =
      ((2 * Real.arctan (R / (b - y₁)) : ℝ) : ℂ) * I := by
    have hpos : 0 < b - y₁ := sub_pos.mpr hy₁
    have hpt : ∀ x : ℝ, ((x : ℂ) + (y₁ : ℂ) * I - (b : ℂ) * I)⁻¹ =
        ((x / (x ^ 2 + (b - y₁) ^ 2) : ℝ) : ℂ) +
          (((b - y₁) / (x ^ 2 + (b - y₁) ^ 2) : ℝ) : ℂ) * I := by
      intro x
      have hden : (x ^ 2 + (b - y₁) ^ 2 : ℝ) ≠ 0 :=
        ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hpos))
      apply inv_eq_of_mul_eq_one_right
      push_cast
      have hcalc : ((x : ℂ) + (y₁ : ℂ) * I - (b : ℂ) * I) *
          ((x : ℂ) / ((x : ℂ) ^ 2 + ((b : ℂ) - (y₁ : ℂ)) ^ 2) +
            ((b : ℂ) - (y₁ : ℂ)) / ((x : ℂ) ^ 2 + ((b : ℂ) - (y₁ : ℂ)) ^ 2) * I) =
          ((x : ℂ) ^ 2 + ((b : ℂ) - (y₁ : ℂ)) ^ 2) / ((x : ℂ) ^ 2 + ((b : ℂ) - (y₁ : ℂ)) ^ 2) := by
        ring_nf; simp [Complex.I_sq]; ring
      rw [hcalc, div_self]
      exact_mod_cast hden
    simp_rw [hpt]
    have hi1 : IntervalIntegrable (fun x : ℝ => ((x / (x ^ 2 + (b - y₁) ^ 2) : ℝ) : ℂ)) volume (-R) R :=
      (Complex.continuous_ofReal.comp (continuous_id.div (continuous_id.pow 2 |>.add continuous_const)
        (fun x => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hpos))))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x : ℝ => (((b - y₁) / (x ^ 2 + (b - y₁) ^ 2) : ℝ) : ℂ) * I) volume (-R) R :=
      ((Complex.continuous_ofReal.comp (continuous_const.div (continuous_id.pow 2 |>.add continuous_const)
        (fun x => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hpos))))).mul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    rw [integral_mul_div_sq_add_sq_odd hpos, integral_div_sq_add_sq_real hpos]
    simp
  have htop : ∫ x in (-R)..R, ((x : ℂ) + (y₂ : ℂ) * I - (b : ℂ) * I)⁻¹ =
      -(((2 * Real.arctan (R / (y₂ - b)) : ℝ) : ℂ) * I) := by
    have hpos : 0 < y₂ - b := sub_pos.mpr hy₂
    have hpt : ∀ x : ℝ, ((x : ℂ) + (y₂ : ℂ) * I - (b : ℂ) * I)⁻¹ =
        ((x / (x ^ 2 + (y₂ - b) ^ 2) : ℝ) : ℂ) +
          ((-(y₂ - b) / (x ^ 2 + (y₂ - b) ^ 2) : ℝ) : ℂ) * I := by
      intro x
      have hden : (x ^ 2 + (y₂ - b) ^ 2 : ℝ) ≠ 0 :=
        ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hpos))
      apply inv_eq_of_mul_eq_one_right
      push_cast
      have hcalc : ((x : ℂ) + (y₂ : ℂ) * I - (b : ℂ) * I) *
          ((x : ℂ) / ((x : ℂ) ^ 2 + ((y₂ : ℂ) - (b : ℂ)) ^ 2) +
            (-((y₂ : ℂ) - (b : ℂ))) / ((x : ℂ) ^ 2 + ((y₂ : ℂ) - (b : ℂ)) ^ 2) * I) =
          ((x : ℂ) ^ 2 + ((y₂ : ℂ) - (b : ℂ)) ^ 2) / ((x : ℂ) ^ 2 + ((y₂ : ℂ) - (b : ℂ)) ^ 2) := by
        ring_nf; simp [Complex.I_sq]; ring
      rw [hcalc, div_self]
      exact_mod_cast hden
    simp_rw [hpt]
    have hi1 : IntervalIntegrable (fun x : ℝ => ((x / (x ^ 2 + (y₂ - b) ^ 2) : ℝ) : ℂ)) volume (-R) R :=
      (Complex.continuous_ofReal.comp (continuous_id.div (continuous_id.pow 2 |>.add continuous_const)
        (fun x => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hpos))))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x : ℝ => ((-(y₂ - b) / (x ^ 2 + (y₂ - b) ^ 2) : ℝ) : ℂ) * I) volume (-R) R :=
      ((Complex.continuous_ofReal.comp (continuous_const.div (continuous_id.pow 2 |>.add continuous_const)
        (fun x => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hpos))))).mul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    rw [integral_mul_div_sq_add_sq_odd hpos]
    have hneg : ∫ x in (-R)..R, -(y₂ - b) / (x ^ 2 + (y₂ - b) ^ 2) =
        -(∫ x in (-R)..R, (y₂ - b) / (x ^ 2 + (y₂ - b) ^ 2)) := by
      simp_rw [neg_div, intervalIntegral.integral_neg]
    rw [hneg, integral_div_sq_add_sq_real hpos]
    simp
  have hvert : (I • (∫ y in y₁..y₂, ((R : ℂ) + (y : ℂ) * I - (b : ℂ) * I)⁻¹)) -
      (I • (∫ y in y₁..y₂, ((-R : ℂ) + (y : ℂ) * I - (b : ℂ) * I)⁻¹)) =
      ((2 * (Real.arctan ((y₂ - b) / R) - Real.arctan ((y₁ - b) / R)) : ℝ) : ℂ) * I := by
    have hiR : IntervalIntegrable (fun y : ℝ => ((R : ℂ) + (y : ℂ) * I - (b : ℂ) * I)⁻¹) volume y₁ y₂ := by
      apply Continuous.intervalIntegrable
      apply Continuous.inv₀
      · continuity
      · intro y h; have hre := congr_arg Complex.re h; simp at hre; linarith
    have hiL : IntervalIntegrable (fun y : ℝ => ((-R : ℂ) + (y : ℂ) * I - (b : ℂ) * I)⁻¹) volume y₁ y₂ := by
      apply Continuous.intervalIntegrable
      apply Continuous.inv₀
      · continuity
      · intro y h; have hre := congr_arg Complex.re h; simp at hre; linarith
    rw [smul_eq_mul, smul_eq_mul, ← mul_sub, ← intervalIntegral.integral_sub hiR hiL]
    have hpt : ∀ y : ℝ, ((R : ℂ) + (y : ℂ) * I - (b : ℂ) * I)⁻¹ -
        ((-R : ℂ) + (y : ℂ) * I - (b : ℂ) * I)⁻¹ =
        ((2 * (R / (R ^ 2 + (y - b) ^ 2)) : ℝ) : ℂ) := by
      intro y
      have h1 : (R : ℂ) + (y : ℂ) * I - (b : ℂ) * I ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      have h2 : (-R : ℂ) + (y : ℂ) * I - (b : ℂ) * I ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      have h3 : (R : ℂ) ^ 2 + ((y : ℂ) - (b : ℂ)) ^ 2 ≠ 0 := by
        have : (R ^ 2 + (y - b) ^ 2 : ℝ) ≠ 0 :=
          ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (sq_nonneg (y - b)))
        exact_mod_cast this
      push_cast
      rw [inv_sub_inv h1 h2, ← mul_div_assoc, div_eq_div_iff (mul_ne_zero h1 h2) h3]
      ring_nf; simp [Complex.I_sq]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, integral_div_sq_add_sq_y hR]
    ring
  unfold rectInt
  set A1 := ∫ x in (-R)..R, ((x : ℂ) + (y₁ : ℂ) * I - (b : ℂ) * I)⁻¹
  set A2 := ∫ x in (-R)..R, ((x : ℂ) + (y₂ : ℂ) * I - (b : ℂ) * I)⁻¹
  set B1 := I • ∫ y in y₁..y₂, ((R : ℂ) + (y : ℂ) * I - (b : ℂ) * I)⁻¹
  set B2 := I • ∫ y in y₁..y₂, ((-R : ℂ) + (y : ℂ) * I - (b : ℂ) * I)⁻¹
  have hrearr : (A1 - A2 + B1) - B2 = (A1 - A2) + (B1 - B2) := by ring
  rw [hrearr, hbot, htop, hvert]
  have ha1 : Real.arctan (R / (b - y₁)) + Real.arctan ((b - y₁) / R) = Real.pi / 2 := by
    have hpos : 0 < (b - y₁) / R := div_pos (sub_pos.mpr hy₁) hR
    have := Real.arctan_inv_of_pos hpos
    rw [inv_div] at this
    linarith
  have ha2 : Real.arctan (R / (y₂ - b)) + Real.arctan ((y₂ - b) / R) = Real.pi / 2 := by
    have hpos : 0 < (y₂ - b) / R := div_pos (sub_pos.mpr hy₂) hR
    have := Real.arctan_inv_of_pos hpos
    rw [inv_div] at this
    linarith
  have hneg_y1 : Real.arctan ((y₁ - b) / R) = -Real.arctan ((b - y₁) / R) := by
    rw [← Real.arctan_neg]; congr 1; ring
  have hsum : 2 * Real.arctan (R / (b - y₁)) + 2 * Real.arctan (R / (y₂ - b)) +
      2 * (Real.arctan ((y₂ - b) / R) - Real.arctan ((y₁ - b) / R)) = 2 * Real.pi := by
    rw [hneg_y1]; linarith
  have hsumC : ((2 * Real.arctan (R / (b - y₁)) : ℝ) : ℂ) +
      ((2 * Real.arctan (R / (y₂ - b)) : ℝ) : ℂ) +
      ((2 * (Real.arctan ((y₂ - b) / R) - Real.arctan ((y₁ - b) / R)) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) := by
    exact_mod_cast hsum
  calc ((2 * Real.arctan (R / (b - y₁)) : ℝ) : ℂ) * I -
        -(((2 * Real.arctan (R / (y₂ - b)) : ℝ) : ℂ) * I) +
        ((2 * (Real.arctan ((y₂ - b) / R) - Real.arctan ((y₁ - b) / R)) : ℝ) : ℂ) * I
      = (((2 * Real.arctan (R / (b - y₁)) : ℝ) : ℂ) +
          ((2 * Real.arctan (R / (y₂ - b)) : ℝ) : ℂ) +
          ((2 * (Real.arctan ((y₂ - b) / R) - Real.arctan ((y₁ - b) / R)) : ℝ) : ℂ)) * I := by ring
    _ = 2 * (Real.pi : ℂ) * I := by rw [hsumC]

/-- Helper: `rectInt` of a function with one simple pole at `b * I` inside `[-R, R] × [y₁, y₂]`. -/
lemma rectInt_single_pole {f h : ℂ → ℂ} {R y₁ y₂ b : ℝ}
    (hR : 0 < R) (hy₁ : y₁ < b) (hy₂ : b < y₂)
    (hh_diff : ∀ z ∈ uIcc (-R) R ×ℂ uIcc y₁ y₂, DifferentiableAt ℂ h z)
    (hf_eq : ∀ z ∈ uIcc (-R) R ×ℂ uIcc y₁ y₂, z ≠ (b : ℂ) * I →
      f z = dslope h ((b : ℂ) * I) z + h ((b : ℂ) * I) * (z - (b : ℂ) * I)⁻¹) :
    rectInt f R y₁ y₂ = 2 * (Real.pi : ℂ) * I * h ((b : ℂ) * I) := by
  set z₀ : ℂ := (b : ℂ) * I
  set g : ℂ → ℂ := dslope h z₀
  have hrect_sub : ∀ z ∈ Ioo (min (-R) R) (max (-R) R) ×ℂ Ioo (min y₁ y₂) (max y₁ y₂),
      z ∈ uIcc (-R) R ×ℂ uIcc y₁ y₂ := by
    intro z hz
    exact ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hg_cont : ContinuousOn g (uIcc (-R) R ×ℂ uIcc y₁ y₂) := by
    intro z hz
    by_cases hne : z = z₀
    · subst hne
      exact (continuousAt_dslope_same.mpr (hh_diff z₀ hz)).continuousWithinAt
    · have hev : g =ᶠ[𝓝 z] fun w => (h w - h z₀) / (w - z₀) := by
        filter_upwards [isOpen_ne.mem_nhds hne] with w hw
        simp [g, dslope_of_ne _ hw, slope_def_field]
      have hd := (((hh_diff z hz).sub (differentiableAt_const _)).div
        (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hne)).congr_of_eventuallyEq hev
      exact hd.continuousAt.continuousWithinAt
  have hg_diff : ∀ z ∈ (Ioo (min (-R) R) (max (-R) R) ×ℂ Ioo (min y₁ y₂) (max y₁ y₂)) \ {z₀},
      DifferentiableAt ℂ g z := by
    intro z hz
    have hne : z ≠ z₀ := hz.2
    have hev : g =ᶠ[𝓝 z] fun w => (h w - h z₀) / (w - z₀) := by
      filter_upwards [isOpen_ne.mem_nhds hne] with w hw
      simp [g, dslope_of_ne _ hw, slope_def_field]
    exact (((hh_diff z (hrect_sub z hz.1)).sub (differentiableAt_const _)).div
      (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hne)).congr_of_eventuallyEq hev
  have hg_zero : rectInt g R y₁ y₂ = 0 :=
    rectInt_eq_zero_off_countable (Set.countable_singleton z₀) hg_cont hg_diff
  have hy_le : y₁ ≤ y₂ := (hy₁.trans hy₂).le
  have hR_le : -R ≤ R := by linarith
  have hmem1 : ∀ x ∈ uIcc (-R) R, ((x : ℂ) + (y₁ : ℂ) * I) ∈ uIcc (-R) R ×ℂ uIcc y₁ y₂ := by
    intro x hx; exact ⟨by simpa using hx, by simp [uIcc_of_le hy_le, hy_le]⟩
  have hmem2 : ∀ x ∈ uIcc (-R) R, ((x : ℂ) + (y₂ : ℂ) * I) ∈ uIcc (-R) R ×ℂ uIcc y₁ y₂ := by
    intro x hx; exact ⟨by simpa using hx, by simp [uIcc_of_le hy_le, hy_le]⟩
  have hmem3 : ∀ y ∈ uIcc y₁ y₂, ((R : ℂ) + (y : ℂ) * I) ∈ uIcc (-R) R ×ℂ uIcc y₁ y₂ := by
    intro y hy; exact ⟨by simp [uIcc_of_le hR_le, hR_le], by simpa using hy⟩
  have hmem4 : ∀ y ∈ uIcc y₁ y₂, ((-R : ℂ) + (y : ℂ) * I) ∈ uIcc (-R) R ×ℂ uIcc y₁ y₂ := by
    intro y hy; exact ⟨by simp [uIcc_of_le hR_le, hR_le], by simpa using hy⟩
  have hcongr : rectInt f R y₁ y₂ = rectInt (fun z => g z + h z₀ * (z - z₀)⁻¹) R y₁ y₂ := by
    refine rectInt_congr ?_ ?_ ?_ ?_
    · intro x hx; exact hf_eq _ (hmem1 x hx) (fun hc => by have := congr_arg Complex.im hc; simp [z₀] at this; linarith)
    · intro x hx; exact hf_eq _ (hmem2 x hx) (fun hc => by have := congr_arg Complex.im hc; simp [z₀] at this; linarith)
    · intro y hy; exact hf_eq _ (hmem3 y hy) (fun hc => by have := congr_arg Complex.re hc; simp [z₀] at this; linarith)
    · intro y hy; exact hf_eq _ (hmem4 y hy) (fun hc => by have := congr_arg Complex.re hc; simp [z₀] at this; linarith)
  have hgi1 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (y₁ : ℂ) * I)) volume (-R) R :=
    (hg_cont.comp (by fun_prop) hmem1).intervalIntegrable
  have hgi2 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (y₂ : ℂ) * I)) volume (-R) R :=
    (hg_cont.comp (by fun_prop) hmem2).intervalIntegrable
  have hgi3 : IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + (y : ℂ) * I)) volume y₁ y₂ :=
    (hg_cont.comp (by fun_prop) hmem3).intervalIntegrable
  have hgi4 : IntervalIntegrable (fun y : ℝ => g ((-R : ℂ) + (y : ℂ) * I)) volume y₁ y₂ :=
    (hg_cont.comp (by fun_prop) hmem4).intervalIntegrable
  have hpi1 : IntervalIntegrable (fun x : ℝ => h z₀ * ((x : ℂ) + (y₁ : ℂ) * I - z₀)⁻¹) volume (-R) R :=
    (continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun x hc => by
      have := congr_arg Complex.im hc; simp [z₀] at this; linarith))).intervalIntegrable _ _
  have hpi2 : IntervalIntegrable (fun x : ℝ => h z₀ * ((x : ℂ) + (y₂ : ℂ) * I - z₀)⁻¹) volume (-R) R :=
    (continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun x hc => by
      have := congr_arg Complex.im hc; simp [z₀] at this; linarith))).intervalIntegrable _ _
  have hpi3 : IntervalIntegrable (fun y : ℝ => h z₀ * ((R : ℂ) + (y : ℂ) * I - z₀)⁻¹) volume y₁ y₂ :=
    (continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y hc => by
      have := congr_arg Complex.re hc; simp [z₀] at this; linarith))).intervalIntegrable _ _
  have hpi4 : IntervalIntegrable (fun y : ℝ => h z₀ * ((-R : ℂ) + (y : ℂ) * I - z₀)⁻¹) volume y₁ y₂ :=
    (continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y hc => by
      have := congr_arg Complex.re hc; simp [z₀] at this; linarith))).intervalIntegrable _ _
  rw [hcongr, rectInt_add hgi1 hpi1 hgi2 hpi2 hgi3 hpi3 hgi4 hpi4, hg_zero, zero_add,
    rectInt_const_mul, rectInt_inv_sub_I_mul hR hy₁ hy₂]
  ring

/-- Eq. (2.15): `∫ ξ, cos (ξ * L) / (ξ^2 + 1/4) = 2π exp(-|L|/2)`. -/
lemma cauchy_fourier_identity (L : ℝ) :
    ∫ ξ : ℝ, Real.cos (ξ * L) / (ξ ^ 2 + 1 / 4) = 2 * Real.pi * Real.exp (-|L| / 2) := by
  suffices hnonneg : ∀ a : ℝ, 0 ≤ a →
      ∫ ξ : ℝ, Real.cos (ξ * a) / (ξ ^ 2 + 1 / 4) = 2 * Real.pi * Real.exp (-a / 2) by
    have h1 := hnonneg |L| (abs_nonneg L)
    rw [← h1]
    congr 1; ext ξ
    rcases le_or_gt 0 L with hL | hL
    · rw [abs_of_nonneg hL]
    · rw [abs_of_neg hL, mul_neg, Real.cos_neg]
  intro a ha
  let f : ℂ → ℂ := fun z => Complex.exp (I * (a : ℂ) * z) / (z ^ 2 + (1 / 4 : ℂ))
  let h : ℂ → ℂ := fun z => Complex.exp (I * (a : ℂ) * z) / (z + ((1 / 2 : ℝ) : ℂ) * I)
  have hrect : ∀ R : ℝ, 1 ≤ R →
      rectInt f R 0 R = ((2 * Real.pi * Real.exp (-a / 2) : ℝ) : ℂ) := by
    intro R hR
    have hRpos : 0 < R := by linarith
    have hval := rectInt_single_pole (f := f) (h := h) hRpos
      (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (1 / 2 : ℝ) < R)
      (fun z hz => by
        have him : 0 ≤ z.im := (uIcc_of_le hRpos.le ▸ hz.2).1
        refine (((differentiableAt_const _).mul differentiableAt_id).cexp).div
          (differentiableAt_id.add (differentiableAt_const _)) ?_
        intro hc; have := congr_arg Complex.im hc; simp at this; linarith)
      (fun z hz hne => by
        simp only [dslope_of_ne _ hne, slope_def_field]
        have h1 : z - ((1 / 2 : ℝ) : ℂ) * I ≠ 0 := sub_ne_zero.mpr hne
        have hcancel : (h z - h (((1 / 2 : ℝ) : ℂ) * I)) / (z - ((1 / 2 : ℝ) : ℂ) * I) +
            h (((1 / 2 : ℝ) : ℂ) * I) * (z - ((1 / 2 : ℝ) : ℂ) * I)⁻¹ =
            h z / (z - ((1 / 2 : ℝ) : ℂ) * I) := by
          rw [sub_div, div_eq_mul_inv (h (((1 / 2 : ℝ) : ℂ) * I)), sub_add_cancel]
        rw [hcancel]
        simp only [f, h]
        have hfac : z ^ 2 + (1 / 4 : ℂ) = (z - ((1 / 2 : ℝ) : ℂ) * I) * (z + ((1 / 2 : ℝ) : ℂ) * I) := by
          push_cast; ring_nf; simp [Complex.I_sq]; ring
        rw [hfac, div_div, mul_comm (z + _)])
    rw [hval]
    simp only [h]
    have harg : I * (a : ℂ) * (((1 / 2 : ℝ) : ℂ) * I) = ((-a / 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; simp [Complex.I_sq]; ring
    have hden : ((1 / 2 : ℝ) : ℂ) * I + ((1 / 2 : ℝ) : ℂ) * I = I := by push_cast; ring
    rw [harg, hden, ← Complex.ofReal_exp, div_I]
    push_cast; ring_nf; simp [Complex.I_sq]
  have hbound_f : ∀ z : ℂ, 0 ≤ z.im → 1 ≤ ‖z‖ → ‖f z‖ ≤ 1 / (‖z‖ ^ 2 - 1 / 4) := by
    intro z hz hzn
    have hnum : ‖Complex.exp (I * (a : ℂ) * z)‖ ≤ 1 := by
      rw [Complex.norm_exp]
      have hre : (I * (a : ℂ) * z).re = -a * z.im := by simp [Complex.mul_re]
      rw [hre]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hden_ge : ‖z‖ ^ 2 - 1 / 4 ≤ ‖z ^ 2 + (1 / 4 : ℂ)‖ := by
      have h1 := norm_sub_norm_le (z ^ 2) (-(1 / 4 : ℂ))
      simp only [sub_neg_eq_add, norm_neg, norm_pow] at h1
      have hq : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      linarith
    have hpos : 0 < ‖z‖ ^ 2 - 1 / 4 := by nlinarith
    simp only [f, norm_div]
    exact (div_le_div_of_nonneg_right hnum (norm_nonneg _)).trans (one_div_le_one_div_of_le hpos hden_ge)
  have hrat_lim : Tendsto (fun R : ℝ => R / (R ^ 2 - 1 / 4)) atTop (𝓝 0) := by
    have h2 : (fun R : ℝ => R / (R ^ 2 - 1 / 4)) =ᶠ[atTop] fun R => (1 / R) / (1 - 1 / (4 * R ^ 2)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hR0 : R ≠ 0 := by linarith
      field_simp [hR0]
    rw [tendsto_congr' h2]
    have hnum : Tendsto (fun R : ℝ => (1 : ℝ) / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hden : Tendsto (fun R : ℝ => 1 - 1 / (4 * R ^ 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 4)))
    have hq : Tendsto (fun R : ℝ => (1 / R) / (1 - 1 / (4 * R ^ 2))) atTop (𝓝 (0 / (1 - 0))) :=
      hnum.div hden (by norm_num)
    simpa using hq
  have htop_lim : Tendsto (fun R : ℝ => ∫ x in (-R)..R, f ((x : ℂ) + (R : ℂ) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R => 2 * (R / (R ^ 2 - 1 / 4))) ?_ (by simpa using hrat_lim.const_mul 2)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have h1 : ∀ x ∈ Set.uIoc (-R) R, ‖f ((x : ℂ) + (R : ℂ) * I)‖ ≤ 1 / (R ^ 2 - 1 / 4) := by
      intro x _
      have hzn : R ≤ ‖(x : ℂ) + (R : ℂ) * I‖ := by
        have := Complex.abs_im_le_norm ((x : ℂ) + (R : ℂ) * I)
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add] at this
        exact (le_abs_self R).trans this
      exact (hbound_f _ (by simp; linarith) (by linarith)).trans
        (one_div_le_one_div_of_le (by nlinarith) (by nlinarith))
    exact (intervalIntegral.norm_integral_le_of_norm_le_const h1).trans_eq (by
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ R - -R)]; ring)
  have hright_lim : Tendsto (fun R : ℝ => I • ∫ y in (0 : ℝ)..R, f ((R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R => R / (R ^ 2 - 1 / 4)) ?_ hrat_lim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    rw [norm_smul, Complex.norm_I, one_mul]
    have h1 : ∀ y ∈ Set.uIoc (0 : ℝ) R, ‖f ((R : ℂ) + (y : ℂ) * I)‖ ≤ 1 / (R ^ 2 - 1 / 4) := by
      intro y hy
      rw [uIoc_of_le (by linarith : (0 : ℝ) ≤ R)] at hy
      have hzn : R ≤ ‖(R : ℂ) + (y : ℂ) * I‖ := by
        have := Complex.abs_re_le_norm ((R : ℂ) + (y : ℂ) * I)
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero] at this
        exact (le_abs_self R).trans this
      exact (hbound_f _ (by simp [hy.1.le]) (by linarith)).trans
        (one_div_le_one_div_of_le (by nlinarith) (by nlinarith))
    exact (intervalIntegral.norm_integral_le_of_norm_le_const h1).trans_eq (by
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ R - 0)]; ring)
  have hleft_lim : Tendsto (fun R : ℝ => I • ∫ y in (0 : ℝ)..R, f ((-R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R => R / (R ^ 2 - 1 / 4)) ?_ hrat_lim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    rw [norm_smul, Complex.norm_I, one_mul]
    have h1 : ∀ y ∈ Set.uIoc (0 : ℝ) R, ‖f ((-R : ℂ) + (y : ℂ) * I)‖ ≤ 1 / (R ^ 2 - 1 / 4) := by
      intro y hy
      rw [uIoc_of_le (by linarith : (0 : ℝ) ≤ R)] at hy
      have hzn : R ≤ ‖(-R : ℂ) + (y : ℂ) * I‖ := by
        have := Complex.abs_re_le_norm ((-R : ℂ) + (y : ℂ) * I)
        simp only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, abs_neg] at this
        exact (le_abs_self R).trans this
      exact (hbound_f _ (by simp [hy.1.le]) (by linarith)).trans
        (one_div_le_one_div_of_le (by nlinarith) (by nlinarith))
    exact (intervalIntegral.norm_integral_le_of_norm_le_const h1).trans_eq (by
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ R - 0)]; ring)
  have hbot_lim : Tendsto (fun R : ℝ => ∫ x in (-R)..R, f (x : ℂ)) atTop
      (𝓝 ((2 * Real.pi * Real.exp (-a / 2) : ℝ) : ℂ)) := by
    have heq : (fun R : ℝ => ∫ x in (-R)..R, f (x : ℂ)) =ᶠ[atTop]
        fun R => ((2 * Real.pi * Real.exp (-a / 2) : ℝ) : ℂ) +
          (∫ x in (-R)..R, f ((x : ℂ) + (R : ℂ) * I)) -
          (I • ∫ y in (0 : ℝ)..R, f ((R : ℂ) + (y : ℂ) * I)) +
          (I • ∫ y in (0 : ℝ)..R, f ((-R : ℂ) + (y : ℂ) * I)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hr := hrect R hR
      simp only [rectInt, ofReal_zero, zero_mul, add_zero] at hr
      linear_combination hr
    rw [tendsto_congr' heq]
    simpa using (((tendsto_const_nhds.add htop_lim).sub hright_lim).add hleft_lim)
  have hf_int : Integrable (fun x : ℝ => f (x : ℂ)) volume := by
    have hdom : Integrable (fun x : ℝ => (1 : ℝ) / (x ^ 2 + 1 / 4)) volume := by
      have h2 := (integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).const_mul (4 : ℝ)
      convert h2 using 1; ext x; field_simp; ring
    refine hdom.mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun x => ?_)
    · refine ((continuous_const.mul Complex.continuous_ofReal).cexp).div
        ((Complex.continuous_ofReal.pow 2).add continuous_const) (fun x => ?_)
      have h1 : (x : ℂ) ^ 2 + (1 / 4 : ℂ) = ((x ^ 2 + 1 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [h1]
      exact_mod_cast (ne_of_gt (by positivity : (0 : ℝ) < x ^ 2 + 1 / 4))
    · simp only [f, norm_div]
      have hnum : ‖Complex.exp (I * (a : ℂ) * (x : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      have hden : ‖(x : ℂ) ^ 2 + (1 / 4 : ℂ)‖ = x ^ 2 + 1 / 4 := by
        have h1 : (x : ℂ) ^ 2 + (1 / 4 : ℂ) = ((x ^ 2 + 1 / 4 : ℝ) : ℂ) := by push_cast; ring
        rw [h1, Complex.norm_of_nonneg (by positivity)]
      rw [hnum, hden]
  have hfull : ∫ x : ℝ, f (x : ℂ) = ((2 * Real.pi * Real.exp (-a / 2) : ℝ) : ℂ) :=
    tendsto_nhds_unique (intervalIntegral_tendsto_integral hf_int tendsto_neg_atTop_atBot tendsto_id) hbot_lim
  have hre_eq := congr_arg Complex.re hfull
  rw [Complex.ofReal_re] at hre_eq
  rw [← hre_eq, show (∫ x : ℝ, f (x : ℂ)).re = ∫ x : ℝ, (f (x : ℂ)).re from
    (Complex.reCLM.integral_comp_comm hf_int).symm]
  congr 1; ext ξ
  simp only [f]
  have hden : (ξ : ℂ) ^ 2 + (1 / 4 : ℂ) = ((ξ ^ 2 + 1 / 4 : ℝ) : ℂ) := by push_cast; ring
  have harg : I * (a : ℂ) * (ξ : ℂ) = ((ξ * a : ℝ) : ℂ) * I := by push_cast; ring
  rw [hden, harg, div_ofReal_re, Complex.exp_ofReal_mul_I_re]

/-- Appendix A.2 eq. (A.1): `∫ u, exp(I*ω*u) / (sinh u ^ 2 + sin θ ^ 2) = (2π / sin(2θ)) * (sinh((π/2 - θ)ω) / sinh(πω/2))`. -/
lemma rect_sinh_integral {θ ω : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) (hω : 0 < ω) :
    ∫ u : ℝ, Complex.exp (I * (ω : ℂ) * (u : ℂ)) / (Complex.sinh (u : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2) =
      (((2 * Real.pi / Real.sin (2 * θ)) *
        (Real.sinh ((Real.pi / 2 - θ) * ω) / Real.sinh (Real.pi * ω / 2)) : ℝ) : ℂ) := by
  have hsin2 : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin2' : ((Real.sin (2 * θ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsin2.ne'
  have hsin2C : (I * ((Real.sin (2 * θ) : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero hsin2'
  let f : ℂ → ℂ := fun z => Complex.exp (I * (ω : ℂ) * z) / (Complex.sinh z ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2)
  let S : ℂ → ℂ := dslope Complex.sinh 0
  have hS_diff : ∀ w : ℂ, DifferentiableAt ℂ S w := by
    have hdiffOn : DifferentiableOn ℂ S Set.univ :=
      (Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).mpr
        Complex.differentiable_sinh.differentiableOn
    intro w; exact (hdiffOn w (Set.mem_univ w)).differentiableAt Filter.univ_mem
  have hS_zero : S 0 = 1 := by
    simp [S, dslope_same, Complex.deriv_sinh]
  have hS_ne_of_im : ∀ w : ℂ, |w.im| < Real.pi → S w ≠ 0 := by
    intro w hw
    by_cases h0 : w = 0
    · simp [h0, hS_zero]
    · simp only [S, dslope_of_ne _ h0, slope_def_field, sub_zero, Complex.sinh_zero]
      refine div_ne_zero ?_ h0
      intro hs
      rw [Complex.sinh, div_eq_zero_iff] at hs
      rcases hs with hs | h2
      · have he1 : Complex.exp w = Complex.exp (-w) := sub_eq_zero.mp hs
        have he2 : Complex.exp (2 * w) = 1 := by
          calc Complex.exp (2 * w) = Complex.exp (w + w) := by congr 1; ring
            _ = Complex.exp w * Complex.exp w := Complex.exp_add w w
            _ = Complex.exp w * Complex.exp (-w) := by rw [he1]
            _ = Complex.exp (w + -w) := (Complex.exp_add w (-w)).symm
            _ = 1 := by simp
        rw [Complex.exp_eq_one_iff] at he2
        rcases he2 with ⟨k, hk⟩
        have hw_eq : w = (k : ℂ) * (Real.pi : ℂ) * I := by
          have : (2 : ℂ) * w = (2 : ℂ) * ((k : ℂ) * (Real.pi : ℂ) * I) := by linear_combination hk
          exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) this
        have him := congr_arg Complex.im hw_eq
        simp at him
        have hk0 : k = 0 := by
          have hlt : |(k : ℝ)| * Real.pi < 1 * Real.pi := by
            rw [← abs_of_pos Real.pi_pos, ← abs_mul, one_mul, ← him, abs_of_pos Real.pi_pos]; exact hw
          have hklt : |(k : ℝ)| < 1 := lt_of_mul_lt_mul_right hlt Real.pi_pos.le
          have hkb : -1 < k ∧ k < 1 := abs_lt.mp (by exact_mod_cast hklt)
          omega
        simp [hk0] at hw_eq
        exact h0 hw_eq
      · norm_num at h2
  have hpf : ∀ z : ℂ, Complex.sinh z ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2 =
      Complex.sinh (z - (θ : ℂ) * I) * Complex.sinh (z + (θ : ℂ) * I) := by
    intro z
    rw [Complex.sinh_sub, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
    have hsc := Complex.cosh_sq_sub_sinh_sq z
    have htr := Complex.sin_sq_add_cos_sq (θ : ℂ)
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cos] at *
    have h1 : (Complex.sinh z * ↑(Real.cos θ) - Complex.cosh z * (↑(Real.sin θ) * I)) *
        (Complex.sinh z * ↑(Real.cos θ) + Complex.cosh z * (↑(Real.sin θ) * I)) =
        Complex.sinh z ^ 2 * ↑(Real.cos θ) ^ 2 + Complex.cosh z ^ 2 * ↑(Real.sin θ) ^ 2 := by
      ring_nf; simp [Complex.I_sq]
    rw [h1]
    linear_combination -Complex.sinh z ^ 2 * htr - ((Real.sin θ : ℂ) ^ 2) * hsc
  have hnum_pf : ∀ z : ℂ, Complex.sinh (z + (θ : ℂ) * I) * Complex.cosh (z - (θ : ℂ) * I) -
      Complex.cosh (z + (θ : ℂ) * I) * Complex.sinh (z - (θ : ℂ) * I) =
      I * ((Real.sin (2 * θ) : ℝ) : ℂ) := by
    intro z
    have h1 := (Complex.sinh_sub (z + (θ : ℂ) * I) (z - (θ : ℂ) * I)).symm
    have harg : (z + (θ : ℂ) * I) - (z - (θ : ℂ) * I) = ((2 * θ : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [harg, Complex.sinh_mul_I, ← Complex.ofReal_sin] at h1
    linear_combination h1
  have hshift_sinh : ∀ z : ℂ, Complex.sinh (z + (θ : ℂ) * I) =
      -Complex.sinh (z - ((Real.pi - θ : ℝ) : ℂ) * I) := by
    intro z
    have harg : z + (θ : ℂ) * I = (z - ((Real.pi - θ : ℝ) : ℂ) * I) + (Real.pi : ℂ) * I := by
      push_cast; ring
    rw [harg, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
      Complex.sin_pi, Complex.cos_pi]; ring
  have hshift_cosh : ∀ z : ℂ, Complex.cosh (z + (θ : ℂ) * I) =
      -Complex.cosh (z - ((Real.pi - θ : ℝ) : ℂ) * I) := by
    intro z
    have harg : z + (θ : ℂ) * I = (z - ((Real.pi - θ : ℝ) : ℂ) * I) + (Real.pi : ℂ) * I := by
      push_cast; ring
    rw [harg, Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
      Complex.sin_pi, Complex.cos_pi]; ring
  let h₁ : ℂ → ℂ := fun z =>
    Complex.exp (I * (ω : ℂ) * z) * Complex.cosh (z - (θ : ℂ) * I) /
      (I * ((Real.sin (2 * θ) : ℝ) : ℂ) * S (z - (θ : ℂ) * I))
  let h₂ : ℂ → ℂ := fun z =>
    -(Complex.exp (I * (ω : ℂ) * z) * Complex.cosh (z - ((Real.pi - θ : ℝ) : ℂ) * I)) /
      (I * ((Real.sin (2 * θ) : ℝ) : ℂ) * S (z - ((Real.pi - θ : ℝ) : ℂ) * I))
  let f₁ : ℂ → ℂ := fun z =>
    Complex.exp (I * (ω : ℂ) * z) * Complex.cosh (z - (θ : ℂ) * I) /
      (I * ((Real.sin (2 * θ) : ℝ) : ℂ) * Complex.sinh (z - (θ : ℂ) * I))
  let f₂ : ℂ → ℂ := fun z =>
    -(Complex.exp (I * (ω : ℂ) * z) * Complex.cosh (z - ((Real.pi - θ : ℝ) : ℂ) * I)) /
      (I * ((Real.sin (2 * θ) : ℝ) : ℂ) * Complex.sinh (z - ((Real.pi - θ : ℝ) : ℂ) * I))
  have hrect : ∀ R : ℝ, 1 ≤ R →
      rectInt f R 0 Real.pi =
      2 * (Real.pi : ℂ) * I * (h₁ ((θ : ℂ) * I) + h₂ (((Real.pi - θ : ℝ) : ℂ) * I)) := by
    intro R hR
    have hRpos : 0 < R := by linarith
    have hstrip : ∀ z ∈ uIcc (-R) R ×ℂ uIcc (0 : ℝ) Real.pi, 0 ≤ z.im ∧ z.im ≤ Real.pi := by
      intro z hz
      have := hz.2; rw [uIcc_of_le Real.pi_pos.le] at this; exact this
    have hS1_ne : ∀ z ∈ uIcc (-R) R ×ℂ uIcc (0 : ℝ) Real.pi, S (z - (θ : ℂ) * I) ≠ 0 := by
      intro z hz
      have ⟨h0, h1⟩ := hstrip z hz
      refine hS_ne_of_im _ ?_
      simp [abs_lt]; constructor <;> linarith
    have hS2_ne : ∀ z ∈ uIcc (-R) R ×ℂ uIcc (0 : ℝ) Real.pi, S (z - ((Real.pi - θ : ℝ) : ℂ) * I) ≠ 0 := by
      intro z hz
      have ⟨h0, h1⟩ := hstrip z hz
      refine hS_ne_of_im _ ?_
      simp [abs_lt]; constructor <;> linarith
    have hr1 := rectInt_single_pole (f := f₁) (h := h₁) hRpos hθ0 (by linarith : θ < Real.pi)
      (fun z hz => by
        refine (((((differentiableAt_const _).mul differentiableAt_id).cexp).mul
          (Complex.differentiable_cosh.differentiableAt.comp z
            (differentiableAt_id.sub (differentiableAt_const _))))).div
          ((differentiableAt_const _).mul ((hS_diff _).comp z
            (differentiableAt_id.sub (differentiableAt_const _))))
          (mul_ne_zero hsin2C (hS1_ne z hz)))
      (fun z hz hne => by
        simp only [dslope_of_ne _ hne, slope_def_field]
        have h1 : z - (θ : ℂ) * I ≠ 0 := sub_ne_zero.mpr hne
        have hcancel : (h₁ z - h₁ ((θ : ℂ) * I)) / (z - (θ : ℂ) * I) +
            h₁ ((θ : ℂ) * I) * (z - (θ : ℂ) * I)⁻¹ = h₁ z / (z - (θ : ℂ) * I) := by
          rw [sub_div, div_eq_mul_inv (h₁ ((θ : ℂ) * I)), sub_add_cancel]
        rw [hcancel]
        simp only [f₁, h₁]
        have hSw : S (z - (θ : ℂ) * I) = Complex.sinh (z - (θ : ℂ) * I) / (z - (θ : ℂ) * I) := by
          simp only [S, dslope_of_ne _ h1, slope_def_field, sub_zero, Complex.sinh_zero]
        rw [hSw, div_div, mul_assoc (I * ((Real.sin (2 * θ) : ℝ) : ℂ)), div_mul_cancel₀ _ h1])
    have hr2 := rectInt_single_pole (f := f₂) (h := h₂) hRpos
      (by linarith : (0 : ℝ) < Real.pi - θ) (by linarith : Real.pi - θ < Real.pi)
      (fun z hz => by
        refine ((((differentiableAt_const _).mul differentiableAt_id).cexp).mul
          (Complex.differentiable_cosh.differentiableAt.comp z
            (differentiableAt_id.sub (differentiableAt_const _)))).neg.div
          ((differentiableAt_const _).mul ((hS_diff _).comp z
            (differentiableAt_id.sub (differentiableAt_const _))))
          (mul_ne_zero hsin2C (hS2_ne z hz)))
      (fun z hz hne => by
        simp only [dslope_of_ne _ hne, slope_def_field]
        have h1 : z - ((Real.pi - θ : ℝ) : ℂ) * I ≠ 0 := sub_ne_zero.mpr hne
        have hcancel : (h₂ z - h₂ (((Real.pi - θ : ℝ) : ℂ) * I)) / (z - ((Real.pi - θ : ℝ) : ℂ) * I) +
            h₂ (((Real.pi - θ : ℝ) : ℂ) * I) * (z - ((Real.pi - θ : ℝ) : ℂ) * I)⁻¹ =
            h₂ z / (z - ((Real.pi - θ : ℝ) : ℂ) * I) := by
          rw [sub_div, div_eq_mul_inv (h₂ (((Real.pi - θ : ℝ) : ℂ) * I)), sub_add_cancel]
        rw [hcancel]
        simp only [f₂, h₂]
        have hSw : S (z - ((Real.pi - θ : ℝ) : ℂ) * I) =
            Complex.sinh (z - ((Real.pi - θ : ℝ) : ℂ) * I) / (z - ((Real.pi - θ : ℝ) : ℂ) * I) := by
          simp only [S, dslope_of_ne _ h1, slope_def_field, sub_zero, Complex.sinh_zero]
        rw [hSw, div_div, mul_assoc (I * ((Real.sin (2 * θ) : ℝ) : ℂ)), div_mul_cancel₀ _ h1])
    -- On the boundary of the rectangle, f = f₁ + f₂
    have hf_split : ∀ z ∈ uIcc (-R) R ×ℂ uIcc (0 : ℝ) Real.pi,
        z ≠ (θ : ℂ) * I → z ≠ ((Real.pi - θ : ℝ) : ℂ) * I → f z = f₁ z + f₂ z := by
      intro z hz hne1 hne2
      have hsh1 : Complex.sinh (z - (θ : ℂ) * I) ≠ 0 := by
        intro hc; apply hS1_ne z hz
        simp only [S, dslope_of_ne _ (sub_ne_zero.mpr hne1), slope_def_field, sub_zero, Complex.sinh_zero, hc, zero_div]
      have hsh2 : Complex.sinh (z - ((Real.pi - θ : ℝ) : ℂ) * I) ≠ 0 := by
        intro hc; apply hS2_ne z hz
        simp only [S, dslope_of_ne _ (sub_ne_zero.mpr hne2), slope_def_field, sub_zero, Complex.sinh_zero, hc, zero_div]
      have hsh_plus : Complex.sinh (z + (θ : ℂ) * I) ≠ 0 := by
        rw [hshift_sinh]; exact neg_ne_zero.mpr hsh2
      simp only [f, f₁, f₂]
      rw [hpf z]
      have hcs : Complex.cosh (z - ((Real.pi - θ : ℝ) : ℂ) * I) /
          Complex.sinh (z - ((Real.pi - θ : ℝ) : ℂ) * I) =
          Complex.cosh (z + (θ : ℂ) * I) / Complex.sinh (z + (θ : ℂ) * I) := by
        rw [hshift_cosh, hshift_sinh, neg_div_neg_eq]
      have hsum_frac : Complex.cosh (z - (θ : ℂ) * I) / Complex.sinh (z - (θ : ℂ) * I) -
          Complex.cosh (z + (θ : ℂ) * I) / Complex.sinh (z + (θ : ℂ) * I) =
          I * ((Real.sin (2 * θ) : ℝ) : ℂ) /
            (Complex.sinh (z - (θ : ℂ) * I) * Complex.sinh (z + (θ : ℂ) * I)) := by
        rw [div_sub_div _ _ hsh1 hsh_plus, ← hnum_pf z]; ring
      have := hsum_frac
      rw [← hcs] at this
      have hnum_eq : Complex.exp (I * (ω : ℂ) * z) * Complex.cosh (z - (θ : ℂ) * I) /
            (I * ((Real.sin (2 * θ) : ℝ) : ℂ) * Complex.sinh (z - (θ : ℂ) * I)) +
          -(Complex.exp (I * (ω : ℂ) * z) * Complex.cosh (z - ((Real.pi - θ : ℝ) : ℂ) * I)) /
            (I * ((Real.sin (2 * θ) : ℝ) : ℂ) * Complex.sinh (z - ((Real.pi - θ : ℝ) : ℂ) * I)) =
          (Complex.exp (I * (ω : ℂ) * z) / (I * ((Real.sin (2 * θ) : ℝ) : ℂ))) *
            (Complex.cosh (z - (θ : ℂ) * I) / Complex.sinh (z - (θ : ℂ) * I) -
             Complex.cosh (z - ((Real.pi - θ : ℝ) : ℂ) * I) /
               Complex.sinh (z - ((Real.pi - θ : ℝ) : ℂ) * I)) := by
        field_simp [hsin2C, hsh1, hsh2]; ring
      rw [hnum_eq, this]
      field_simp [Complex.I_ne_zero, hsin2', hsh1, hsh_plus]
    have hcongr : rectInt f R 0 Real.pi = rectInt (fun z => f₁ z + f₂ z) R 0 Real.pi := by
      have hRle : -R ≤ R := by linarith
      refine rectInt_congr ?_ ?_ ?_ ?_
      · intro x hx; exact hf_split _ ⟨by simpa using hx, by simp [Real.pi_pos.le]⟩
          (fun hc => by have := congr_arg Complex.im hc; simp at this; linarith)
          (fun hc => by have := congr_arg Complex.im hc; simp at this; linarith)
      · intro x hx; exact hf_split _ ⟨by simpa using hx, by simp [Real.pi_pos.le]⟩
          (fun hc => by have := congr_arg Complex.im hc; simp at this; linarith)
          (fun hc => by have := congr_arg Complex.im hc; simp at this; linarith)
      · intro y hy; exact hf_split _ ⟨by simp [uIcc_of_le hRle, hRle], by simpa using hy⟩
          (fun hc => by have := congr_arg Complex.re hc; simp at this; linarith)
          (fun hc => by have := congr_arg Complex.re hc; simp at this; linarith)
      · intro y hy; exact hf_split _ ⟨by simp [uIcc_of_le hRle, hRle], by simpa using hy⟩
          (fun hc => by have := congr_arg Complex.re hc; simp at this; linarith)
          (fun hc => by have := congr_arg Complex.re hc; simp at this; linarith)
    have hci : ∀ (g : ℂ → ℂ), (∀ z ∈ uIcc (-R) R ×ℂ uIcc (0 : ℝ) Real.pi,
        z ≠ (θ : ℂ) * I → z ≠ ((Real.pi - θ : ℝ) : ℂ) * I → ContinuousAt g z) →
        IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (0 : ℂ) * I)) volume (-R) R ∧
        IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (Real.pi : ℂ) * I)) volume (-R) R ∧
        IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + (y : ℂ) * I)) volume 0 Real.pi ∧
        IntervalIntegrable (fun y : ℝ => g ((-R : ℂ) + (y : ℂ) * I)) volume 0 Real.pi := by
      intro g hgc
      have hRle : -R ≤ R := by linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (ContinuousOn.comp (t := uIcc (-R) R ×ℂ uIcc (0 : ℝ) Real.pi \ {(θ : ℂ) * I, ((Real.pi - θ : ℝ) : ℂ) * I})
          (fun z hz => (hgc z hz.1 (fun h => hz.2 (Or.inl h)) (fun h => hz.2 (Or.inr h))).continuousWithinAt)
          (by fun_prop) (fun x hx => ⟨⟨by simpa using hx, by simp [Real.pi_pos.le]⟩, by
            rintro (hc | hc) <;> (have := congr_arg Complex.im hc; simp at this; linarith)⟩)).intervalIntegrable
      · exact (ContinuousOn.comp (t := uIcc (-R) R ×ℂ uIcc (0 : ℝ) Real.pi \ {(θ : ℂ) * I, ((Real.pi - θ : ℝ) : ℂ) * I})
          (fun z hz => (hgc z hz.1 (fun h => hz.2 (Or.inl h)) (fun h => hz.2 (Or.inr h))).continuousWithinAt)
          (by fun_prop) (fun x hx => ⟨⟨by simpa using hx, by simp [Real.pi_pos.le]⟩, by
            rintro (hc | hc) <;> (have := congr_arg Complex.im hc; simp at this; linarith)⟩)).intervalIntegrable
      · exact (ContinuousOn.comp (t := uIcc (-R) R ×ℂ uIcc (0 : ℝ) Real.pi \ {(θ : ℂ) * I, ((Real.pi - θ : ℝ) : ℂ) * I})
          (fun z hz => (hgc z hz.1 (fun h => hz.2 (Or.inl h)) (fun h => hz.2 (Or.inr h))).continuousWithinAt)
          (by fun_prop) (fun y hy => ⟨⟨by simp [uIcc_of_le hRle, hRle], by simpa using hy⟩, by
            rintro (hc | hc) <;> (have := congr_arg Complex.re hc; simp at this; linarith)⟩)).intervalIntegrable
      · exact (ContinuousOn.comp (t := uIcc (-R) R ×ℂ uIcc (0 : ℝ) Real.pi \ {(θ : ℂ) * I, ((Real.pi - θ : ℝ) : ℂ) * I})
          (fun z hz => (hgc z hz.1 (fun h => hz.2 (Or.inl h)) (fun h => hz.2 (Or.inr h))).continuousWithinAt)
          (by fun_prop) (fun y hy => ⟨⟨by simp [uIcc_of_le hRle, hRle], by simpa using hy⟩, by
            rintro (hc | hc) <;> (have := congr_arg Complex.re hc; simp at this; linarith)⟩)).intervalIntegrable
    have hf1_int := hci f₁ (fun z hz hne1 _ => by
      have hsh1 : Complex.sinh (z - (θ : ℂ) * I) ≠ 0 := by
        intro hc; apply hS1_ne z hz; simp [S, dslope_of_ne _ (sub_ne_zero.mpr hne1), slope_def_field, hc]
      exact ((((continuousAt_const.mul continuousAt_id).cexp).mul
        (Complex.continuous_cosh.continuousAt.comp (continuousAt_id.sub continuousAt_const)))).div
        (continuousAt_const.mul (Complex.continuous_sinh.continuousAt.comp (continuousAt_id.sub continuousAt_const)))
        (mul_ne_zero hsin2C hsh1))
    have hf2_int := hci f₂ (fun z hz _ hne2 => by
      have hsh2 : Complex.sinh (z - ((Real.pi - θ : ℝ) : ℂ) * I) ≠ 0 := by
        intro hc; apply hS2_ne z hz
        simp only [S, dslope_of_ne _ (sub_ne_zero.mpr hne2), slope_def_field, sub_zero, Complex.sinh_zero, hc, zero_div]
      exact ((((continuousAt_const.mul continuousAt_id).cexp).mul
        (Complex.continuous_cosh.continuousAt.comp (continuousAt_id.sub continuousAt_const)))).neg.div
        (continuousAt_const.mul (Complex.continuous_sinh.continuousAt.comp (continuousAt_id.sub continuousAt_const)))
        (mul_ne_zero hsin2C hsh2))
    rw [hcongr, rectInt_add hf1_int.1 hf2_int.1 hf1_int.2.1 hf2_int.2.1
      hf1_int.2.2.1 hf2_int.2.2.1 hf1_int.2.2.2 hf2_int.2.2.2, hr1, hr2]
    ring
  -- Simplify the RHS residue sum and relate top edge to bottom edge
  have hres_val : 2 * (Real.pi : ℂ) * I * (h₁ ((θ : ℂ) * I) + h₂ (((Real.pi - θ : ℝ) : ℂ) * I)) =
      (((2 * Real.pi / Real.sin (2 * θ)) * (Real.exp (-θ * ω) - Real.exp (-(Real.pi - θ) * ω)) : ℝ) : ℂ) := by
    simp only [h₁, h₂, sub_self, Complex.cosh_zero, hS_zero, mul_one]
    have ha1 : I * (ω : ℂ) * ((θ : ℂ) * I) = ((-θ * ω : ℝ) : ℂ) := by
      push_cast; ring_nf; simp [Complex.I_sq]
    have ha2 : I * (ω : ℂ) * (((Real.pi - θ : ℝ) : ℂ) * I) = ((-(Real.pi - θ) * ω : ℝ) : ℂ) := by
      push_cast; ring_nf; simp [Complex.I_sq]
    rw [ha1, ha2, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    have hsin2' : ((Real.sin (2 * θ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsin2.ne'
    push_cast
    field_simp [Complex.I_ne_zero, hsin2']
    ring
  have htop_rel : ∀ x : ℝ, f ((x : ℂ) + (Real.pi : ℂ) * I) = ((Real.exp (-Real.pi * ω) : ℝ) : ℂ) * f (x : ℂ) := by
    intro x
    simp only [f]
    have hs : Complex.sinh ((x : ℂ) + (Real.pi : ℂ) * I) = -Complex.sinh (x : ℂ) := by
      rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, Complex.sin_pi, Complex.cos_pi]; ring
    have he : Complex.exp (I * (ω : ℂ) * ((x : ℂ) + (Real.pi : ℂ) * I)) =
        ((Real.exp (-Real.pi * ω) : ℝ) : ℂ) * Complex.exp (I * (ω : ℂ) * (x : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [hs, neg_sq, he, mul_div_assoc]
  -- Bound vertical edges using ‖sinh (±R + y * I)‖ ≥ |sinh R|
  have hsinh_norm : ∀ (x y : ℝ), Real.sinh x ^ 2 ≤ ‖Complex.sinh ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 := by
    intro x y
    rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, Complex.sq_norm]
    simp only [Complex.normSq_apply, add_re, mul_re, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_mul, add_im, mul_im, zero_add]
    have hsc := Real.cosh_sq_sub_sinh_sq x
    have htr := Real.sin_sq_add_cos_sq y
    nlinarith [sq_nonneg (Real.sin y)]
  have hbound_vert : ∀ (x y : ℝ), 2 ≤ |x| → 0 ≤ y →
      ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ 1 / (Real.sinh x ^ 2 - 1) := by
    intro x y hx hy
    have hsh_ge : 2 ≤ |Real.sinh x| := by
      have h1 : 2 ≤ Real.sinh 2 := by
        rw [Real.sinh_eq]
        have h2 : (7 : ℝ) ≤ Real.exp 2 := by
          have := Real.exp_one_gt_d9
          have hsq : (2.7 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by nlinarith
          rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; linarith
        have h3 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        linarith
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hx
        rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx0)]
        exact h1.trans (Real.sinh_le_sinh.mpr hx)
      · rw [abs_of_neg hx0] at hx
        rw [← abs_neg (Real.sinh x), ← Real.sinh_neg, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by linarith))]
        exact h1.trans (Real.sinh_le_sinh.mpr hx)
    have hsq_ge : 4 ≤ Real.sinh x ^ 2 := by nlinarith [sq_abs (Real.sinh x)]
    have hden_ge : Real.sinh x ^ 2 - 1 ≤ ‖Complex.sinh ((x : ℂ) + (y : ℂ) * I) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2‖ := by
      have h1 := norm_sub_norm_le (Complex.sinh ((x : ℂ) + (y : ℂ) * I) ^ 2) (-(((Real.sin θ : ℝ) : ℂ) ^ 2))
      simp only [sub_neg_eq_add, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
      have hsn := hsinh_norm x y
      have hsin_le : Real.sin θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
      linarith
    have hnum : ‖Complex.exp (I * (ω : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      have hre : (I * (ω : ℂ) * ((x : ℂ) + (y : ℂ) * I)).re = -ω * y := by
        simp [Complex.mul_re]
      rw [hre]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    simp only [f, norm_div]
    exact (div_le_div_of_nonneg_right hnum (norm_nonneg _)).trans
      (one_div_le_one_div_of_le (by linarith) hden_ge)
  have hsinh_lim : Tendsto (fun R : ℝ => Real.pi / (Real.sinh R ^ 2 - 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have hsh : Tendsto Real.sinh atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      use max 1 (Real.log (2 * max b 1 + 2))
      intro x hx
      have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
      have hx2 : Real.log (2 * max b 1 + 2) ≤ x := (le_max_right _ _).trans hx
      have hexp : 2 * max b 1 + 2 ≤ Real.exp x := by
        calc 2 * max b 1 + 2 = Real.exp (Real.log (2 * max b 1 + 2)) :=
              (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp x := Real.exp_le_exp.mpr hx2
      have hneg : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [Real.sinh_eq]
      have hb : b ≤ max b 1 := le_max_left _ _
      linarith
    exact ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsh).atTop_add tendsto_const_nhds
  have hright_lim : Tendsto (fun R : ℝ => I • ∫ y in (0 : ℝ)..Real.pi, f ((R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R => Real.pi / (Real.sinh R ^ 2 - 1)) ?_ hsinh_lim
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    rw [norm_smul, Complex.norm_I, one_mul]
    have h1 : ∀ y ∈ uIoc (0 : ℝ) Real.pi, ‖f ((R : ℂ) + (y : ℂ) * I)‖ ≤ 1 / (Real.sinh R ^ 2 - 1) := by
      intro y hy
      rw [uIoc_of_le Real.pi_pos.le] at hy
      exact hbound_vert R y (by rw [abs_of_nonneg (by linarith)]; linarith) hy.1.le
    exact (intervalIntegral.norm_integral_le_of_norm_le_const h1).trans_eq (by
      rw [sub_zero, abs_of_pos Real.pi_pos]; ring)
  have hleft_lim : Tendsto (fun R : ℝ => I • ∫ y in (0 : ℝ)..Real.pi, f ((-R : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R => Real.pi / (Real.sinh R ^ 2 - 1)) ?_ hsinh_lim
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    rw [norm_smul, Complex.norm_I, one_mul]
    have h1 : ∀ y ∈ uIoc (0 : ℝ) Real.pi, ‖f ((-R : ℂ) + (y : ℂ) * I)‖ ≤ 1 / (Real.sinh R ^ 2 - 1) := by
      intro y hy
      rw [uIoc_of_le Real.pi_pos.le] at hy
      have := hbound_vert (-R) y (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith) hy.1.le
      rw [Real.sinh_neg, neg_sq] at this
      simpa using this
    exact (intervalIntegral.norm_integral_le_of_norm_le_const h1).trans_eq (by
      rw [sub_zero, abs_of_pos Real.pi_pos]; ring)
  have hfac_ne : (1 - ((Real.exp (-Real.pi * ω) : ℝ) : ℂ)) ≠ 0 := by
    have hlt : Real.exp (-Real.pi * ω) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have : (1 - Real.exp (-Real.pi * ω) : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have hbot_lim : Tendsto (fun R : ℝ => ∫ x in (-R)..R, f (x : ℂ)) atTop
      (𝓝 (((2 * Real.pi / Real.sin (2 * θ)) *
        (Real.sinh ((Real.pi / 2 - θ) * ω) / Real.sinh (Real.pi * ω / 2)) : ℝ) : ℂ)) := by
    have hgoal_eq : (((2 * Real.pi / Real.sin (2 * θ)) *
        (Real.sinh ((Real.pi / 2 - θ) * ω) / Real.sinh (Real.pi * ω / 2)) : ℝ) : ℂ) =
        (((2 * Real.pi / Real.sin (2 * θ)) * (Real.exp (-θ * ω) - Real.exp (-(Real.pi - θ) * ω)) : ℝ) : ℂ) /
          (1 - ((Real.exp (-Real.pi * ω) : ℝ) : ℂ)) := by
      have hreal : (2 * Real.pi / Real.sin (2 * θ)) *
          (Real.sinh ((Real.pi / 2 - θ) * ω) / Real.sinh (Real.pi * ω / 2)) =
          ((2 * Real.pi / Real.sin (2 * θ)) * (Real.exp (-θ * ω) - Real.exp (-(Real.pi - θ) * ω))) /
            (1 - Real.exp (-Real.pi * ω)) := by
        rw [Real.sinh_eq, Real.sinh_eq]
        have h1 : Real.exp (Real.pi * ω / 2) - Real.exp (-(Real.pi * ω / 2)) ≠ 0 := by
          have : Real.exp (-(Real.pi * ω / 2)) < Real.exp (Real.pi * ω / 2) :=
            Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
          linarith
        have h2 : 1 - Real.exp (-Real.pi * ω) ≠ 0 := by
          have : Real.exp (-Real.pi * ω) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
          linarith
        rw [mul_div_assoc (2 * Real.pi / Real.sin (2 * θ)) (Real.exp (-θ * ω) - Real.exp (-(Real.pi - θ) * ω))]
        congr 1
        rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_div_iff h1 h2]
        have he1 : Real.exp ((Real.pi / 2 - θ) * ω) * Real.exp (-Real.pi * ω) =
            Real.exp (-((Real.pi / 2 - θ) * ω)) * Real.exp (-2 * θ * ω) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have ha : Real.exp (-θ * ω) * Real.exp (Real.pi * ω / 2) = Real.exp ((Real.pi / 2 - θ) * ω) := by
          rw [← Real.exp_add]; congr 1; ring
        have hb : Real.exp (-(Real.pi - θ) * ω) * Real.exp (Real.pi * ω / 2) =
            Real.exp (-((Real.pi / 2 - θ) * ω)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hc : Real.exp (-θ * ω) * Real.exp (-(Real.pi * ω / 2)) =
            Real.exp (-((Real.pi / 2 - θ) * ω)) * Real.exp (-2 * θ * ω) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hd : Real.exp (-(Real.pi - θ) * ω) * Real.exp (-(Real.pi * ω / 2)) =
            Real.exp (-((Real.pi / 2 - θ) * ω)) * Real.exp (-Real.pi * ω) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        linarith
      exact_mod_cast hreal
    rw [hgoal_eq]
    have heq : (fun R : ℝ => ∫ x in (-R)..R, f (x : ℂ)) =ᶠ[atTop]
        fun R => ((((2 * Real.pi / Real.sin (2 * θ)) *
            (Real.exp (-θ * ω) - Real.exp (-(Real.pi - θ) * ω)) : ℝ) : ℂ) -
          (I • ∫ y in (0 : ℝ)..Real.pi, f ((R : ℂ) + (y : ℂ) * I)) +
          (I • ∫ y in (0 : ℝ)..Real.pi, f ((-R : ℂ) + (y : ℂ) * I))) /
          (1 - ((Real.exp (-Real.pi * ω) : ℝ) : ℂ)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hr := hrect R hR
      rw [hres_val] at hr
      simp only [rectInt, ofReal_zero, zero_mul, add_zero, htop_rel, intervalIntegral.integral_const_mul] at hr
      apply eq_div_of_mul_eq hfac_ne
      linear_combination hr
    rw [tendsto_congr' heq]
    simpa using (((tendsto_const_nhds.sub hright_lim).add hleft_lim).div_const _)
  have hf_int : Integrable (fun u : ℝ => f (u : ℂ)) volume := by
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
    have hdom : Integrable (fun u : ℝ => (1 : ℝ) / (u ^ 2 + Real.sin θ ^ 2)) volume := by
      have h1 := (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hsin_pos.ne')).const_mul (Real.sin θ ^ 2)⁻¹
      convert h1 using 1
      ext u; field_simp [hsin_pos.ne']; ring
    refine hdom.mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun u => ?_)
    · refine ((continuous_const.mul Complex.continuous_ofReal).cexp).div
        (((Complex.continuous_sinh.comp Complex.continuous_ofReal).pow 2).add continuous_const) (fun u => ?_)
      have h1 : Complex.sinh (u : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2 =
          ((Real.sinh u ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sinh]; push_cast; ring
      rw [h1]
      have hpos : 0 < Real.sinh u ^ 2 + Real.sin θ ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hsin_pos)
      exact_mod_cast hpos.ne'
    · simp only [f, norm_div]
      have hnum : ‖Complex.exp (I * (ω : ℂ) * (u : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      have hden : ‖Complex.sinh (u : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2‖ =
          Real.sinh u ^ 2 + Real.sin θ ^ 2 := by
        have h1 : Complex.sinh (u : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2 =
            ((Real.sinh u ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_sinh]; push_cast; ring
        rw [h1, Complex.norm_of_nonneg (by positivity)]
      rw [hnum, hden]
      have hsu : |u| ≤ |Real.sinh u| := by
        have hpos : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := by
          intro t ht
          have hmv := monotoneOn_of_deriv_nonneg (f := fun s => Real.sinh s - s) (convex_Ici (0 : ℝ))
            (Real.continuous_sinh.sub continuous_id).continuousOn
            (Real.differentiable_sinh.sub differentiable_id).differentiableOn (fun y _ => by
              have hd : HasDerivAt (fun s => Real.sinh s - s) (Real.cosh y - 1) y :=
                (Real.hasDerivAt_sinh y).sub (hasDerivAt_id y)
              rw [hd.deriv]; linarith [Real.one_le_cosh y])
          have := hmv (Set.mem_Ici.mpr le_rfl) ht ht
          simpa using this
        rcases le_or_gt 0 u with hu | hu
        · rw [abs_of_nonneg hu, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hu)]; exact hpos u hu
        · rw [abs_of_neg hu, ← abs_neg (Real.sinh u), ← Real.sinh_neg,
            abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by linarith))]
          exact hpos (-u) (by linarith)
      have hsq : u ^ 2 ≤ Real.sinh u ^ 2 := sq_le_sq.mpr hsu
      exact one_div_le_one_div_of_le (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hsin_pos))
        (by linarith)
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral hf_int tendsto_neg_atTop_atBot tendsto_id) hbot_lim

/-- Auxiliary: `|u| ≤ |Real.sinh u|` for all `u : ℝ`. -/
lemma abs_le_abs_sinh (u : ℝ) : |u| ≤ |Real.sinh u| := by
  have hpos : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := by
    intro t ht
    have hmv := monotoneOn_of_deriv_nonneg (f := fun s => Real.sinh s - s) (convex_Ici (0 : ℝ))
      (Real.continuous_sinh.sub continuous_id).continuousOn
      (Real.differentiable_sinh.sub differentiable_id).differentiableOn (fun y _ => by
        have hd : HasDerivAt (fun s => Real.sinh s - s) (Real.cosh y - 1) y :=
          (Real.hasDerivAt_sinh y).sub (hasDerivAt_id y)
        rw [hd.deriv]; linarith [Real.one_le_cosh y])
    have := hmv (Set.mem_Ici.mpr le_rfl) ht ht
    simpa using this
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hu)]; exact hpos u hu
  · rw [abs_of_neg hu, ← abs_neg (Real.sinh u), ← Real.sinh_neg,
      abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by linarith))]
    exact hpos (-u) (by linarith)

/-- Differentiating eq. (A.1) in `θ`: exact evaluation of `∫ u, exp(I*2b*u) / (sinh u ^ 2 + sin θ ^ 2)^2`. -/
lemma rect_sinh_sq_integral {θ b : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) (hb : 0 < b) :
    (((2 / Real.pi) * Real.sin θ ^ 3 * Real.cos θ ^ 3 : ℝ) : ℂ) *
      ∫ u : ℝ, Complex.exp (I * ((2 * b : ℝ) : ℂ) * (u : ℂ)) /
        (Complex.sinh (u : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2) ^ 2 =
      (((Real.cos (2 * θ) * Real.sinh (b * (Real.pi - 2 * θ)) +
        b * Real.sin (2 * θ) * Real.cosh (b * (Real.pi - 2 * θ))) / Real.sinh (Real.pi * b) : ℝ) : ℂ) := by
  set ω : ℝ := 2 * b
  have hω : 0 < ω := by positivity
  set ε : ℝ := min (θ / 2) ((Real.pi / 2 - θ) / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  set s : Set ℝ := Ioo (θ - ε) (θ + ε)
  have hs_nhds : s ∈ 𝓝 θ := Ioo_mem_nhds (by linarith) (by linarith)
  have hs_sub : ∀ t ∈ s, θ / 2 < t ∧ t < (θ + Real.pi / 2) / 2 := by
    intro t ht
    have h1 : ε ≤ θ / 2 := min_le_left _ _
    have h2 : ε ≤ (Real.pi / 2 - θ) / 2 := min_le_right _ _
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs_sin_ge : ∀ t ∈ s, Real.sin (θ / 2) ≤ Real.sin t := by
    intro t ht
    have ⟨ht1, ht2⟩ := hs_sub t ht
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) ht1.le
  have hsin_half_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  let F : ℝ → ℝ → ℂ := fun t u =>
    Complex.exp (I * (ω : ℂ) * (u : ℂ)) / (Complex.sinh (u : ℂ) ^ 2 + ((Real.sin t : ℝ) : ℂ) ^ 2)
  let F' : ℝ → ℝ → ℂ := fun t u =>
    -(Complex.exp (I * (ω : ℂ) * (u : ℂ)) * ((Real.sin (2 * t) : ℝ) : ℂ)) /
      (Complex.sinh (u : ℂ) ^ 2 + ((Real.sin t : ℝ) : ℂ) ^ 2) ^ 2
  have hden_real : ∀ (t u : ℝ), Complex.sinh (u : ℂ) ^ 2 + ((Real.sin t : ℝ) : ℂ) ^ 2 =
      ((Real.sinh u ^ 2 + Real.sin t ^ 2 : ℝ) : ℂ) := by
    intro t u; rw [← Complex.ofReal_sinh]; push_cast; ring
  have hden_pos : ∀ t ∈ s, ∀ u : ℝ, 0 < Real.sinh u ^ 2 + Real.sin t ^ 2 := by
    intro t ht u
    have hst : 0 < Real.sin t := lt_of_lt_of_le hsin_half_pos (hs_sin_ge t ht)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hst)
  have hbound_int : Integrable (fun u : ℝ => (1 : ℝ) / (Real.sin (θ / 2) ^ 2 * (u ^ 2 + Real.sin (θ / 2) ^ 2))) volume := by
    have h1 := (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hsin_half_pos.ne')).const_mul
      (Real.sin (θ / 2) ^ 4)⁻¹
    convert h1 using 1
    ext u; field_simp [hsin_half_pos.ne']; ring
  have hF_meas : ∀ᶠ t in 𝓝 θ, AEStronglyMeasurable (F t) volume := by
    filter_upwards [hs_nhds] with t ht
    refine Continuous.aestronglyMeasurable ?_
    refine ((continuous_const.mul Complex.continuous_ofReal).cexp).div
      (((Complex.continuous_sinh.comp Complex.continuous_ofReal).pow 2).add continuous_const) (fun u => ?_)
    rw [hden_real]; exact_mod_cast (hden_pos t ht u).ne'
  have hF_int : Integrable (F θ) volume := by
    have hθs : θ ∈ s := ⟨by linarith, by linarith⟩
    have hdom : Integrable (fun u : ℝ => (1 : ℝ) / (u ^ 2 + Real.sin (θ / 2) ^ 2)) volume := by
      have h1 := (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hsin_half_pos.ne')).const_mul
        (Real.sin (θ / 2) ^ 2)⁻¹
      convert h1 using 1; ext u; field_simp [hsin_half_pos.ne']; ring
    refine hdom.mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun u => ?_)
    · refine ((continuous_const.mul Complex.continuous_ofReal).cexp).div
        (((Complex.continuous_sinh.comp Complex.continuous_ofReal).pow 2).add continuous_const) (fun u => ?_)
      rw [hden_real]; exact_mod_cast (hden_pos θ hθs u).ne'
    · simp only [F, norm_div, hden_real]
      have hnum : ‖Complex.exp (I * (ω : ℂ) * (u : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      rw [hnum, Complex.norm_of_nonneg (hden_pos θ hθs u).le]
      have hsq : u ^ 2 ≤ Real.sinh u ^ 2 := sq_le_sq.mpr (abs_le_abs_sinh u)
      have hst : Real.sin (θ / 2) ^ 2 ≤ Real.sin θ ^ 2 := by
        have := hs_sin_ge θ hθs; nlinarith
      exact one_div_le_one_div_of_le (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hsin_half_pos))
        (by linarith)
  have hF'_meas : AEStronglyMeasurable (F' θ) volume := by
    have hθs : θ ∈ s := ⟨by linarith, by linarith⟩
    refine Continuous.aestronglyMeasurable ?_
    refine ((((continuous_const.mul Complex.continuous_ofReal).cexp).mul continuous_const).neg).div
      ((((Complex.continuous_sinh.comp Complex.continuous_ofReal).pow 2).add continuous_const).pow 2) (fun u => ?_)
    rw [hden_real]; exact pow_ne_zero 2 (by exact_mod_cast (hden_pos θ hθs u).ne')
  have hF'_bound : ∀ᵐ u ∂volume, ∀ t ∈ s, ‖F' t u‖ ≤ 1 / (Real.sin (θ / 2) ^ 2 * (u ^ 2 + Real.sin (θ / 2) ^ 2)) := by
    refine ae_of_all _ fun u t ht => ?_
    simp only [F', norm_div, norm_neg, norm_mul, norm_pow, hden_real]
    have hnum1 : ‖Complex.exp (I * (ω : ℂ) * (u : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hnum2 : ‖((Real.sin (2 * t) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _
    rw [hnum1, one_mul, Complex.norm_of_nonneg (hden_pos t ht u).le]
    have hsq : u ^ 2 ≤ Real.sinh u ^ 2 := sq_le_sq.mpr (abs_le_abs_sinh u)
    have hst : Real.sin (θ / 2) ^ 2 ≤ Real.sin t ^ 2 := by
      have := hs_sin_ge t ht; nlinarith
    have hden1 : Real.sin (θ / 2) ^ 2 ≤ Real.sinh u ^ 2 + Real.sin t ^ 2 := by nlinarith [sq_nonneg (Real.sinh u)]
    have hden2 : u ^ 2 + Real.sin (θ / 2) ^ 2 ≤ Real.sinh u ^ 2 + Real.sin t ^ 2 := by linarith
    have hprod : Real.sin (θ / 2) ^ 2 * (u ^ 2 + Real.sin (θ / 2) ^ 2) ≤ (Real.sinh u ^ 2 + Real.sin t ^ 2) ^ 2 := by
      nlinarith [sq_pos_of_pos hsin_half_pos, add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hsin_half_pos)]
    exact (div_le_div_of_nonneg_right hnum2 (sq_nonneg _)).trans
      (one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hsin_half_pos)
        (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hsin_half_pos))) hprod)
  have hF_deriv : ∀ᵐ u ∂volume, ∀ t ∈ s, HasDerivAt (fun x => F x u) (F' t u) t := by
    refine ae_of_all _ fun u t ht => ?_
    have hden_ne : Complex.sinh (u : ℂ) ^ 2 + ((Real.sin t : ℝ) : ℂ) ^ 2 ≠ 0 := by
      rw [hden_real]; exact_mod_cast (hden_pos t ht u).ne'
    have hd_sin : HasDerivAt (fun x : ℝ => ((Real.sin x : ℝ) : ℂ) ^ 2) ((Real.sin (2 * t) : ℝ) : ℂ) t := by
      have h1 : HasDerivAt (fun x : ℝ => Real.sin x ^ 2) (Real.sin (2 * t)) t := by
        have h2 := (Real.hasDerivAt_sin t).pow 2
        refine h2.congr_deriv ?_
        rw [Real.sin_two_mul]; ring
      simpa [Complex.ofReal_pow] using h1.ofReal_comp
    have hd_den : HasDerivAt (fun x : ℝ => Complex.sinh (u : ℂ) ^ 2 + ((Real.sin x : ℝ) : ℂ) ^ 2)
        ((Real.sin (2 * t) : ℝ) : ℂ) t := by
      simpa using hd_sin.const_add (Complex.sinh (u : ℂ) ^ 2)
    have hd_inv := hd_den.inv hden_ne
    have hd_F := hd_inv.const_mul (Complex.exp (I * (ω : ℂ) * (u : ℂ)))
    refine (hd_F.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [F, div_eq_mul_inv])).congr_deriv ?_
    simp only [F']; ring
  have hmain_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int
    hF'_meas hF'_bound hbound_int hF_deriv).2
  -- Compute derivative of the closed-form RHS on s
  let rhsR : ℝ → ℝ := fun t =>
    (2 * Real.pi / Real.sin (2 * t)) * (Real.sinh ((Real.pi / 2 - t) * ω) / Real.sinh (Real.pi * ω / 2))
  have heq_s : (fun t => ∫ u : ℝ, F t u) =ᶠ[𝓝 θ] fun t => (rhsR t : ℂ) := by
    filter_upwards [hs_nhds] with t ht
    have ⟨ht1, ht2⟩ := hs_sub t ht
    exact rect_sinh_integral (by linarith) (by linarith) hω
  have hsin2_pos : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsh_pos : 0 < Real.sinh (Real.pi * ω / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have hrhs_derivR : HasDerivAt rhsR
      (-(2 * Real.pi / Real.sinh (Real.pi * ω / 2)) *
        ((2 * Real.cos (2 * θ) * Real.sinh ((Real.pi / 2 - θ) * ω) +
          ω * Real.sin (2 * θ) * Real.cosh ((Real.pi / 2 - θ) * ω)) / Real.sin (2 * θ) ^ 2)) θ := by
    have hd1 : HasDerivAt (fun t : ℝ => 2 * Real.pi / Real.sin (2 * t))
        (-(2 * Real.pi * (2 * Real.cos (2 * θ))) / Real.sin (2 * θ) ^ 2) θ := by
      have ha : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (2 * Real.cos (2 * θ)) θ := by
        have := (Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)
        refine this.congr_deriv ?_; ring
      have hb := ha.inv hsin2_pos.ne'
      have hc := hb.const_mul (2 * Real.pi)
      refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [div_eq_mul_inv])).congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun t : ℝ => Real.sinh ((Real.pi / 2 - t) * ω) / Real.sinh (Real.pi * ω / 2))
        ((-ω * Real.cosh ((Real.pi / 2 - θ) * ω)) / Real.sinh (Real.pi * ω / 2)) θ := by
      have ha : HasDerivAt (fun t : ℝ => (Real.pi / 2 - t) * ω) (-ω) θ := by
        have := ((hasDerivAt_const θ (Real.pi / 2)).sub (hasDerivAt_id θ)).mul_const ω
        refine this.congr_deriv ?_; ring
      have hb := ((Real.hasDerivAt_sinh ((Real.pi / 2 - θ) * ω)).comp θ ha).div_const (Real.sinh (Real.pi * ω / 2))
      refine hb.congr_deriv ?_; ring
    refine (hd1.mul hd2).congr_deriv ?_
    field_simp [hsin2_pos.ne', hsh_pos.ne']
    ring
  have hrhs_derivC : HasDerivAt (fun t : ℝ => (rhsR t : ℂ))
      ((-(2 * Real.pi / Real.sinh (Real.pi * ω / 2)) *
        ((2 * Real.cos (2 * θ) * Real.sinh ((Real.pi / 2 - θ) * ω) +
          ω * Real.sin (2 * θ) * Real.cosh ((Real.pi / 2 - θ) * ω)) / Real.sin (2 * θ) ^ 2) : ℝ) : ℂ) θ :=
    hrhs_derivR.ofReal_comp
  have hderiv_eq := (hmain_deriv.congr_of_eventuallyEq heq_s.symm).unique hrhs_derivC
  -- Factor out `-sin(2θ)` from `∫ u, F' θ u`
  have hpull : ∫ u : ℝ, F' θ u = -((Real.sin (2 * θ) : ℝ) : ℂ) *
      ∫ u : ℝ, Complex.exp (I * ((2 * b : ℝ) : ℂ) * (u : ℂ)) /
        (Complex.sinh (u : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2) ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext u; simp only [F', ω]; ring
  rw [hpull] at hderiv_eq
  have hsin2_neC : ((Real.sin (2 * θ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsin2_pos.ne'
  have hint_eq : ∫ u : ℝ, Complex.exp (I * ((2 * b : ℝ) : ℂ) * (u : ℂ)) /
        (Complex.sinh (u : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2) ^ 2 =
      (((2 * Real.pi / Real.sinh (Real.pi * ω / 2)) *
        ((2 * Real.cos (2 * θ) * Real.sinh ((Real.pi / 2 - θ) * ω) +
          ω * Real.sin (2 * θ) * Real.cosh ((Real.pi / 2 - θ) * ω)) / Real.sin (2 * θ) ^ 3) : ℝ) : ℂ) := by
    have hmul : -((Real.sin (2 * θ) : ℝ) : ℂ) *
        (((2 * Real.pi / Real.sinh (Real.pi * ω / 2)) *
          ((2 * Real.cos (2 * θ) * Real.sinh ((Real.pi / 2 - θ) * ω) +
            ω * Real.sin (2 * θ) * Real.cosh ((Real.pi / 2 - θ) * ω)) / Real.sin (2 * θ) ^ 3) : ℝ) : ℂ) =
        ((-(2 * Real.pi / Real.sinh (Real.pi * ω / 2)) *
          ((2 * Real.cos (2 * θ) * Real.sinh ((Real.pi / 2 - θ) * ω) +
            ω * Real.sin (2 * θ) * Real.cosh ((Real.pi / 2 - θ) * ω)) / Real.sin (2 * θ) ^ 2) : ℝ) : ℂ) := by
      have hreal : -Real.sin (2 * θ) * ((2 * Real.pi / Real.sinh (Real.pi * ω / 2)) *
          ((2 * Real.cos (2 * θ) * Real.sinh ((Real.pi / 2 - θ) * ω) +
            ω * Real.sin (2 * θ) * Real.cosh ((Real.pi / 2 - θ) * ω)) / Real.sin (2 * θ) ^ 3)) =
          -(2 * Real.pi / Real.sinh (Real.pi * ω / 2)) *
            ((2 * Real.cos (2 * θ) * Real.sinh ((Real.pi / 2 - θ) * ω) +
              ω * Real.sin (2 * θ) * Real.cosh ((Real.pi / 2 - θ) * ω)) / Real.sin (2 * θ) ^ 2) := by
        field_simp [hsin2_pos.ne']
      exact_mod_cast hreal
    exact mul_left_cancel₀ (neg_ne_zero.mpr hsin2_neC) (hderiv_eq.trans hmul.symm)
  rw [hint_eq, ← Complex.ofReal_mul]
  congr 1
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsh_eq : Real.pi * ω / 2 = Real.pi * b := by simp only [ω]; ring
  have harg_eq : (Real.pi / 2 - θ) * ω = b * (Real.pi - 2 * θ) := by simp only [ω]; ring
  have hsc : Real.sin θ * Real.cos θ = Real.sin (2 * θ) / 2 := by
    rw [Real.sin_two_mul]; ring
  have hsc3 : Real.sin θ ^ 3 * Real.cos θ ^ 3 = Real.sin (2 * θ) ^ 3 / 8 := by
    calc Real.sin θ ^ 3 * Real.cos θ ^ 3 = (Real.sin θ * Real.cos θ) ^ 3 := by ring
      _ = (Real.sin (2 * θ) / 2) ^ 3 := by rw [hsc]
      _ = Real.sin (2 * θ) ^ 3 / 8 := by ring
  rw [hsh_eq, harg_eq]
  have hshb : Real.sinh (Real.pi * b) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  calc (2 / Real.pi) * Real.sin θ ^ 3 * Real.cos θ ^ 3 *
        ((2 * Real.pi / Real.sinh (Real.pi * b)) *
          ((2 * Real.cos (2 * θ) * Real.sinh (b * (Real.pi - 2 * θ)) +
            ω * Real.sin (2 * θ) * Real.cosh (b * (Real.pi - 2 * θ))) / Real.sin (2 * θ) ^ 3))
      = (2 / Real.pi) * (Real.sin θ ^ 3 * Real.cos θ ^ 3) *
        ((2 * Real.pi / Real.sinh (Real.pi * b)) *
          ((2 * Real.cos (2 * θ) * Real.sinh (b * (Real.pi - 2 * θ)) +
            2 * b * Real.sin (2 * θ) * Real.cosh (b * (Real.pi - 2 * θ))) / Real.sin (2 * θ) ^ 3)) := by
        simp only [ω]; ring
    _ = (2 / Real.pi) * (Real.sin (2 * θ) ^ 3 / 8) *
        ((2 * Real.pi / Real.sinh (Real.pi * b)) *
          ((2 * Real.cos (2 * θ) * Real.sinh (b * (Real.pi - 2 * θ)) +
            2 * b * Real.sin (2 * θ) * Real.cosh (b * (Real.pi - 2 * θ))) / Real.sin (2 * θ) ^ 3)) := by
        rw [hsc3]
    _ = (Real.cos (2 * θ) * Real.sinh (b * (Real.pi - 2 * θ)) +
          b * Real.sin (2 * θ) * Real.cosh (b * (Real.pi - 2 * θ))) / Real.sinh (Real.pi * b) := by
        field_simp [hpi_ne, hsin2_pos.ne', hshb]
        ring

/-- Change-of-variables integrand for Lemma 2.7: `A δ ξ` written as an integral over `(-(π-δ)/2, (π-δ)/2)`. -/
noncomputable def cosineA (δ ξ : ℝ) : ℂ :=
  ∫ x in (-(Real.pi - δ) / 2)..((Real.pi - δ) / 2),
    (((2 / Real.pi) * (Real.cos (x + δ / 2) * Real.cos (x - δ / 2)) : ℝ) : ℂ) *
      Complex.exp (I * ((2 * ξ * Real.log (Real.cos (x + δ / 2) / Real.cos (x - δ / 2)) : ℝ) : ℂ))

/-- Closed form of Lemma 2.7 eq. (2.12). -/
noncomputable def cosineAClosed (δ ξ : ℝ) : ℝ :=
  if ξ = 0 then (1 - δ / Real.pi) * Real.cos δ + Real.sin δ / Real.pi
  else
    let b := 2 * |ξ|
    (Real.cos δ * Real.sinh (b * (Real.pi - δ)) +
      b * Real.sin δ * Real.cosh (b * (Real.pi - δ))) / Real.sinh (Real.pi * b)

/-- Helper for change of variables `φ θ u = arctan (tanh u / tan θ)`. -/
noncomputable def covPhi (θ u : ℝ) : ℝ := Real.arctan (Real.tanh u / Real.tan θ)
noncomputable def covPhiDeriv (θ u : ℝ) : ℝ := Real.sin θ * Real.cos θ / (Real.sinh u ^ 2 + Real.sin θ ^ 2)

lemma covPhi_trig_id {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) (u : ℝ) :
    1 + (Real.tanh u / Real.tan θ) ^ 2 =
      (Real.sinh u ^ 2 + Real.sin θ ^ 2) / (Real.sin θ ^ 2 * Real.cosh u ^ 2) := by
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hsc := Real.cosh_sq_sub_sinh_sq u
  have htr := Real.sin_sq_add_cos_sq θ
  rw [Real.tanh_eq_sinh_div_cosh, Real.tan_eq_sin_div_cos]
  field_simp [hsinθ.ne', hcosθ.ne', hch]
  nlinarith

lemma covPhi_hasDerivAt {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) (u : ℝ) :
    HasDerivAt (covPhi θ) (covPhiDeriv θ u) u := by
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hden : 0 < Real.sinh u ^ 2 + Real.sin θ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hsinθ)
  have hd_tanh : HasDerivAt Real.tanh (1 / Real.cosh u ^ 2) u := by
    have h1 : HasDerivAt (fun t => Real.sinh t / Real.cosh t)
        ((Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u) / Real.cosh u ^ 2) u :=
      (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) hch
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall Real.tanh_eq_sinh_div_cosh)).congr_deriv ?_
    have := Real.cosh_sq_sub_sinh_sq u
    congr 1; nlinarith
  have hd_div := hd_tanh.div_const (Real.tan θ)
  refine ((Real.hasDerivAt_arctan (Real.tanh u / Real.tan θ)).comp u hd_div).congr_deriv ?_
  rw [covPhi_trig_id hθ0 hθ1 u, Real.tan_eq_sin_div_cos]
  simp only [covPhiDeriv]
  field_simp [hsinθ.ne', hcosθ.ne', hch, hden.ne']

lemma covPhi_cos_identities {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) (u : ℝ) :
    Real.cos (covPhi θ u + θ) / Real.cos (covPhi θ u - θ) = Real.exp (-2 * u) ∧
    Real.cos (covPhi θ u + θ) * Real.cos (covPhi θ u - θ) * covPhiDeriv θ u =
      Real.sin θ ^ 3 * Real.cos θ ^ 3 / (Real.sinh u ^ 2 + Real.sin θ ^ 2) ^ 2 := by
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hden : 0 < Real.sinh u ^ 2 + Real.sin θ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hsinθ)
  have hsqrt_id : Real.sqrt (1 + (Real.tanh u / Real.tan θ) ^ 2) =
      Real.sqrt (Real.sinh u ^ 2 + Real.sin θ ^ 2) / (Real.sin θ * Real.cosh u) := by
    rw [covPhi_trig_id hθ0 hθ1 u, Real.sqrt_div hden.le]
    have h1 : Real.sin θ ^ 2 * Real.cosh u ^ 2 = (Real.sin θ * Real.cosh u) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (mul_pos hsinθ (Real.cosh_pos u)).le]
  have hsq : Real.sqrt (Real.sinh u ^ 2 + Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hden).ne'
  have hcos_plus : Real.cos (covPhi θ u + θ) =
      Real.sin θ * Real.cos θ * Real.exp (-u) / Real.sqrt (Real.sinh u ^ 2 + Real.sin θ ^ 2) := by
    simp only [covPhi]
    rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan, hsqrt_id]
    have hexp : Real.cosh u - Real.sinh u = Real.exp (-u) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [Real.tanh_eq_sinh_div_cosh, Real.tan_eq_sin_div_cos]
    field_simp [hsinθ.ne', hcosθ.ne', hch, hsq]
    nlinarith [hexp]
  have hcos_minus : Real.cos (covPhi θ u - θ) =
      Real.sin θ * Real.cos θ * Real.exp u / Real.sqrt (Real.sinh u ^ 2 + Real.sin θ ^ 2) := by
    simp only [covPhi]
    rw [Real.cos_sub, Real.cos_arctan, Real.sin_arctan, hsqrt_id]
    have hexp : Real.cosh u + Real.sinh u = Real.exp u := by rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [Real.tanh_eq_sinh_div_cosh, Real.tan_eq_sin_div_cos]
    field_simp [hsinθ.ne', hcosθ.ne', hch, hsq]
    nlinarith [hexp]
  constructor
  · rw [hcos_plus, hcos_minus, div_div_div_cancel_right₀ hsq]
    have he : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    field_simp [hsinθ.ne', hcosθ.ne', he]
    rw [← Real.exp_add]; congr 1; ring
  · rw [hcos_plus, hcos_minus]
    simp only [covPhiDeriv]
    have hsq2 : Real.sqrt (Real.sinh u ^ 2 + Real.sin θ ^ 2) ^ 2 = Real.sinh u ^ 2 + Real.sin θ ^ 2 :=
      Real.sq_sqrt hden.le
    have he : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
    have hlhs : (Real.sin θ * Real.cos θ * Real.exp (-u) / Real.sqrt (Real.sinh u ^ 2 + Real.sin θ ^ 2)) *
        (Real.sin θ * Real.cos θ * Real.exp u / Real.sqrt (Real.sinh u ^ 2 + Real.sin θ ^ 2)) *
        (Real.sin θ * Real.cos θ / (Real.sinh u ^ 2 + Real.sin θ ^ 2)) =
        (Real.sin θ ^ 3 * Real.cos θ ^ 3 * (Real.exp (-u) * Real.exp u)) /
        (Real.sqrt (Real.sinh u ^ 2 + Real.sin θ ^ 2) ^ 2 * (Real.sinh u ^ 2 + Real.sin θ ^ 2)) := by
      field_simp [hsq, hden.ne']
    rw [hlhs, he, hsq2]; ring

/-- Lemma 2.7 eq. (2.12): `cosineA δ ξ = (cosineAClosed δ ξ : ℂ)` for `0 < δ < π`. -/
lemma cosine_transform_formula {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < Real.pi) (ξ : ℝ) :
    cosineA δ ξ = (cosineAClosed δ ξ : ℂ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [cosineA, cosineAClosed, ↓reduceIte, mul_zero, zero_mul, ofReal_zero, Complex.exp_zero, mul_one]
    rw [intervalIntegral.integral_ofReal]
    congr 1
    have htrig : ∀ x : ℝ, (2 / Real.pi) * (Real.cos (x + δ / 2) * Real.cos (x - δ / 2)) =
        (1 / Real.pi) * (Real.cos δ + Real.cos (2 * x)) := by
      intro x
      have h1 := Real.cos_add (x + δ / 2) (x - δ / 2)
      have h2 := Real.cos_sub (x + δ / 2) (x - δ / 2)
      have hadd : (x + δ / 2) + (x - δ / 2) = 2 * x := by ring
      have hsub : (x + δ / 2) - (x - δ / 2) = δ := by ring
      rw [hadd] at h1
      rw [hsub] at h2
      rw [show (2 / Real.pi) * (Real.cos (x + δ / 2) * Real.cos (x - δ / 2)) =
        (1 / Real.pi) * (2 * (Real.cos (x + δ / 2) * Real.cos (x - δ / 2))) by ring]
      congr 1; linarith
    simp_rw [htrig]
    have hd : ∀ x : ℝ, HasDerivAt (fun t => (1 / Real.pi) * (t * Real.cos δ + Real.sin (2 * t) / 2))
        ((1 / Real.pi) * (Real.cos δ + Real.cos (2 * x))) x := by
      intro x
      have h1 : HasDerivAt (fun t => t * Real.cos δ) (Real.cos δ) x := by
        simpa using (hasDerivAt_id x).mul_const (Real.cos δ)
      have h2 : HasDerivAt (fun t => Real.sin (2 * t) / 2) (Real.cos (2 * x)) x := by
        have ha := ((Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).div_const 2
        refine ha.congr_deriv ?_; ring
      exact (h1.add h2).const_mul (1 / Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((continuous_const.mul (continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _)]
    have hsin_top : Real.sin (2 * ((Real.pi - δ) / 2)) = Real.sin δ := by
      have : 2 * ((Real.pi - δ) / 2) = Real.pi - δ := by ring
      rw [this, Real.sin_pi_sub]
    have hsin_bot : Real.sin (2 * (-(Real.pi - δ) / 2)) = -Real.sin δ := by
      have : 2 * (-(Real.pi - δ) / 2) = -(Real.pi - δ) := by ring
      rw [this, Real.sin_neg, Real.sin_pi_sub]
    rw [hsin_top, hsin_bot]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]; ring
  · set θ : ℝ := δ / 2 with hθ_def
    have hθ0 : 0 < θ := by linarith
    have hθ1 : θ < Real.pi / 2 := by linarith
    have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
    have htanθ : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ1
    have hden_pos : ∀ u : ℝ, 0 < Real.sinh u ^ 2 + Real.sin θ ^ 2 := fun u =>
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hsinθ)
    let G : ℝ → ℂ := fun x =>
      (((2 / Real.pi) * (Real.cos (x + θ) * Real.cos (x - θ)) : ℝ) : ℂ) *
        Complex.exp (I * ((2 * ξ * Real.log (Real.cos (x + θ) / Real.cos (x - θ)) : ℝ) : ℂ))
    have hφ_in_open : ∀ u : ℝ, covPhi θ u ∈ Ioo (-(Real.pi / 2 - θ)) (Real.pi / 2 - θ) := by
      intro u
      have ht1 : Real.tanh u < 1 := by
        rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos u), Real.sinh_eq, Real.cosh_eq]
        linarith [Real.exp_pos (-u)]
      have ht2 : -1 < Real.tanh u := by
        rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos u), Real.sinh_eq, Real.cosh_eq]
        linarith [Real.exp_pos u]
      have harctan_hi : Real.arctan (1 / Real.tan θ) = Real.pi / 2 - θ := by
        rw [one_div, ← Real.tan_pi_div_two_sub θ, Real.arctan_tan (by linarith) (by linarith)]
      have harctan_lo : Real.arctan (-1 / Real.tan θ) = -(Real.pi / 2 - θ) := by
        rw [neg_div, Real.arctan_neg, harctan_hi]
      exact ⟨harctan_lo ▸ Real.arctan_strictMono (div_lt_div_of_pos_right ht2 htanθ),
             harctan_hi ▸ Real.arctan_strictMono (div_lt_div_of_pos_right ht1 htanθ)⟩
    have hG_cont : ContinuousOn G (Ioo (-(Real.pi / 2 - θ)) (Real.pi / 2 - θ)) := by
      intro x hx
      have hcp : 0 < Real.cos (x + θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hcm : 0 < Real.cos (x - θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hc1 : ContinuousAt (fun t : ℝ => Real.cos (t + θ)) x :=
        (Real.continuous_cos.comp (continuous_id.add continuous_const)).continuousAt
      have hc2 : ContinuousAt (fun t : ℝ => Real.cos (t - θ)) x :=
        (Real.continuous_cos.comp (continuous_id.sub continuous_const)).continuousAt
      have hpart1 : ContinuousAt (fun t : ℝ => (((2 / Real.pi) * (Real.cos (t + θ) * Real.cos (t - θ)) : ℝ) : ℂ)) x :=
        Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul (hc1.mul hc2))
      have hlog : ContinuousAt (fun t : ℝ => Real.log (Real.cos (t + θ) / Real.cos (t - θ))) x :=
        (hc1.div hc2 hcm.ne').log (div_pos hcp hcm).ne'
      have hpart2 : ContinuousAt (fun t : ℝ =>
          Complex.exp (I * ((2 * ξ * Real.log (Real.cos (t + θ) / Real.cos (t - θ)) : ℝ) : ℂ))) x :=
        Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
          (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul hlog)))
      exact (hpart1.mul hpart2).continuousWithinAt
    have hcomp_R : ∀ R : ℝ, 0 ≤ R →
        ∫ x in covPhi θ (-R)..covPhi θ R, G x =
        ∫ u in (-R)..R, (((2 / Real.pi) * Real.sin θ ^ 3 * Real.cos θ ^ 3 : ℝ) : ℂ) *
          (Complex.exp (I * ((-4 * ξ : ℝ) : ℂ) * (u : ℂ)) /
            (Complex.sinh (u : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2) ^ 2) := by
      intro R hR
      have hφ_le : covPhi θ (-R) ≤ covPhi θ R := by
        have ht : Real.tanh (-R) ≤ Real.tanh R := by
          rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg]
          have hsn : 0 ≤ Real.sinh R := Real.sinh_nonneg_iff.mpr hR
          have hch : 0 < Real.cosh R := Real.cosh_pos R
          linarith [div_nonneg hsn hch.le, neg_div (Real.cosh R) (Real.sinh R)]
        exact Real.arctan_mono (div_le_div_of_nonneg_right ht htanθ.le)
      have hG_sub : ContinuousOn G (uIcc (covPhi θ (-R)) (covPhi θ R)) := by
        refine hG_cont.mono fun x hx => ?_
        rw [uIcc_of_le hφ_le] at hx
        exact ⟨lt_of_lt_of_le (hφ_in_open (-R)).1 hx.1, lt_of_le_of_lt hx.2 (hφ_in_open R).2⟩
      have hG_img : ContinuousOn G (covPhi θ '' uIcc (-R) R) :=
        hG_cont.mono (by rintro _ ⟨u, _, rfl⟩; exact hφ_in_open u)
      have hderiv_cont : ContinuousOn (covPhiDeriv θ) (uIcc (-R) R) :=
        (continuous_const.div ((Real.continuous_sinh.pow 2).add continuous_const)
          (fun u => (hden_pos u).ne')).continuousOn
      have hcomp_re := intervalIntegral.integral_comp_mul_deriv' (f := covPhi θ) (f' := covPhiDeriv θ)
        (g := fun x => (G x).re) (a := -R) (b := R)
        (fun u _ => covPhi_hasDerivAt hθ0 hθ1 u) hderiv_cont
        (Complex.continuous_re.comp_continuousOn hG_img)
      have hcomp_im := intervalIntegral.integral_comp_mul_deriv' (f := covPhi θ) (f' := covPhiDeriv θ)
        (g := fun x => (G x).im) (a := -R) (b := R)
        (fun u _ => covPhi_hasDerivAt hθ0 hθ1 u) hderiv_cont
        (Complex.continuous_im.comp_continuousOn hG_img)
      have hcomp : ∫ u in (-R)..R, ((covPhiDeriv θ u : ℝ) : ℂ) * G (covPhi θ u) =
          ∫ x in covPhi θ (-R)..covPhi θ R, G x := by
        have hLHS_int : IntervalIntegrable (fun u => ((covPhiDeriv θ u : ℝ) : ℂ) * G (covPhi θ u)) volume (-R) R := by
          refine ContinuousOn.intervalIntegrable ?_
          refine (Complex.continuous_ofReal.comp_continuousOn hderiv_cont).mul ?_
          exact hG_cont.comp (fun u _ => (covPhi_hasDerivAt hθ0 hθ1 u).continuousAt.continuousWithinAt)
            (fun u _ => hφ_in_open u)
        have hRHS_int : IntervalIntegrable G volume (covPhi θ (-R)) (covPhi θ R) := hG_sub.intervalIntegrable
        apply Complex.ext
        · rw [← Complex.reCLM_apply, ← Complex.reCLM_apply,
            ← Complex.reCLM.intervalIntegral_comp_comm hLHS_int,
            ← Complex.reCLM.intervalIntegral_comp_comm hRHS_int]
          simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, smul_eq_mul, Function.comp_apply, mul_comm] using hcomp_re
        · rw [← Complex.imCLM_apply, ← Complex.imCLM_apply,
            ← Complex.imCLM.intervalIntegral_comp_comm hLHS_int,
            ← Complex.imCLM.intervalIntegral_comp_comm hRHS_int]
          simpa only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, smul_eq_mul, Function.comp_apply, mul_comm] using hcomp_im
      rw [← hcomp]
      apply intervalIntegral.integral_congr
      intro u _
      have ⟨hrat, hprd⟩ := covPhi_cos_identities hθ0 hθ1 u
      simp only [G, hrat, Real.log_exp]
      have hdenC : Complex.sinh (u : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2 =
          ((Real.sinh u ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sinh]; push_cast; ring
      rw [hdenC]
      have hre_mul : (((2 / Real.pi) * (Real.cos (covPhi θ u + θ) * Real.cos (covPhi θ u - θ)) : ℝ) : ℂ) *
          ((covPhiDeriv θ u : ℝ) : ℂ) =
          (((2 / Real.pi) * Real.sin θ ^ 3 * Real.cos θ ^ 3 : ℝ) : ℂ) /
            (((Real.sinh u ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) ^ 2) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_div]
        congr 1
        calc (2 / Real.pi) * (Real.cos (covPhi θ u + θ) * Real.cos (covPhi θ u - θ)) * covPhiDeriv θ u
            = (2 / Real.pi) * (Real.cos (covPhi θ u + θ) * Real.cos (covPhi θ u - θ) * covPhiDeriv θ u) := by ring
          _ = (2 / Real.pi) * (Real.sin θ ^ 3 * Real.cos θ ^ 3 / (Real.sinh u ^ 2 + Real.sin θ ^ 2) ^ 2) := by rw [hprd]
          _ = (2 / Real.pi) * Real.sin θ ^ 3 * Real.cos θ ^ 3 / (Real.sinh u ^ 2 + Real.sin θ ^ 2) ^ 2 := by ring
      have hexp_eq : I * ((2 * ξ * (-2 * u) : ℝ) : ℂ) = I * ((-4 * ξ : ℝ) : ℂ) * (u : ℂ) := by
        push_cast; ring
      rw [hexp_eq]
      calc (covPhiDeriv θ u : ℂ) * ((((2 / Real.pi) * (Real.cos (covPhi θ u + θ) * Real.cos (covPhi θ u - θ)) : ℝ) : ℂ) *
            Complex.exp (I * ((-4 * ξ : ℝ) : ℂ) * (u : ℂ)))
          = ((((2 / Real.pi) * (Real.cos (covPhi θ u + θ) * Real.cos (covPhi θ u - θ)) : ℝ) : ℂ) * (covPhiDeriv θ u : ℂ)) *
            Complex.exp (I * ((-4 * ξ : ℝ) : ℂ) * (u : ℂ)) := by ring
        _ = ((((2 / Real.pi) * Real.sin θ ^ 3 * Real.cos θ ^ 3 : ℝ) : ℂ) /
              (((Real.sinh u ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) ^ 2)) *
            Complex.exp (I * ((-4 * ξ : ℝ) : ℂ) * (u : ℂ)) := by rw [hre_mul]
        _ = (((2 / Real.pi) * Real.sin θ ^ 3 * Real.cos θ ^ 3 : ℝ) : ℂ) *
            (Complex.exp (I * ((-4 * ξ : ℝ) : ℂ) * (u : ℂ)) /
              (((Real.sinh u ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) ^ 2)) := by ring
    have hφ_top : Tendsto (covPhi θ) atTop (𝓝 (Real.pi / 2 - θ)) := by
      have htanh_top : Tendsto Real.tanh atTop (𝓝 1) := by
        have h1 : Real.tanh =ᶠ[atTop] fun u => (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)) := by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with u _
          rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
          have he : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
          have h2 : Real.exp (-u) = Real.exp u * Real.exp (-2 * u) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h2]; field_simp [he]
        rw [tendsto_congr' h1]
        have h0 : Tendsto (fun u : ℝ => Real.exp (-2 * u)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
        have hq : Tendsto (fun u : ℝ => (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u))) atTop (𝓝 ((1 - 0) / (1 + 0))) :=
          (tendsto_const_nhds.sub h0).div (tendsto_const_nhds.add h0) (by norm_num)
        simpa using hq
      have harctan_hi : Real.arctan (1 / Real.tan θ) = Real.pi / 2 - θ := by
        rw [one_div, ← Real.tan_pi_div_two_sub θ, Real.arctan_tan (by linarith) (by linarith)]
      rw [← harctan_hi]
      exact (Real.continuous_arctan.continuousAt.tendsto).comp (htanh_top.div_const _)
    have hφ_bot : Tendsto (fun R => covPhi θ (-R)) atTop (𝓝 (-(Real.pi / 2 - θ))) := by
      have heq : (fun R => covPhi θ (-R)) = fun R => -covPhi θ R := by
        ext R; simp only [covPhi, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg, neg_div, Real.arctan_neg]
      rw [heq]; exact hφ_top.neg
    have hG_Ioo : IntegrableOn G (Ioo (-(Real.pi / 2 - θ)) (Real.pi / 2 - θ)) volume := by
      refine (integrableOn_const (C := (2 / Real.pi : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono'
        (hG_cont.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
      simp only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexp : ‖Complex.exp (I * ((2 * ξ * Real.log (Real.cos (x + θ) / Real.cos (x - θ)) : ℝ) : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      rw [hexp, mul_one, abs_of_pos (div_pos two_pos Real.pi_pos)]
      have h1 : |Real.cos (x + θ)| ≤ 1 := Real.abs_cos_le_one _
      have h2 : |Real.cos (x - θ)| ≤ 1 := Real.abs_cos_le_one _
      have h12 : |Real.cos (x + θ)| * |Real.cos (x - θ)| ≤ 1 := mul_le_one₀ h1 (abs_nonneg _) h2
      nlinarith [div_pos two_pos Real.pi_pos]
    have hLHS_lim : Tendsto (fun R => ∫ x in covPhi θ (-R)..covPhi θ R, G x) atTop
        (𝓝 (∫ x in (-(Real.pi / 2 - θ))..(Real.pi / 2 - θ), G x)) := by
      have hdom_ind : Integrable ((Ioo (-(Real.pi / 2 - θ)) (Real.pi / 2 - θ)).indicator (fun _ => (2 / Real.pi : ℝ))) volume :=
        (integrableOn_const (C := (2 / Real.pi : ℝ)) (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
      have hlim_ind : Tendsto (fun R : ℝ => ∫ x, (Ioc (covPhi θ (-R)) (covPhi θ R)).indicator G x) atTop
          (𝓝 (∫ x, (Ioo (-(Real.pi / 2 - θ)) (Real.pi / 2 - θ)).indicator G x)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          ((Ioo (-(Real.pi / 2 - θ)) (Real.pi / 2 - θ)).indicator (fun _ => (2 / Real.pi : ℝ))) ?_ ?_ hdom_ind ?_
        · refine Eventually.of_forall fun R => ?_
          have hsub : Ioc (covPhi θ (-R)) (covPhi θ R) ⊆ Ioo (-(Real.pi / 2 - θ)) (Real.pi / 2 - θ) := by
            intro x hx
            exact ⟨lt_trans (hφ_in_open (-R)).1 hx.1, lt_of_le_of_lt hx.2 (hφ_in_open R).2⟩
          exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
            ((hG_cont.mono hsub).aestronglyMeasurable measurableSet_Ioc)
        · refine Eventually.of_forall fun R => ae_of_all _ fun x => ?_
          by_cases hx : x ∈ Ioc (covPhi θ (-R)) (covPhi θ R)
          · have hx_oo : x ∈ Ioo (-(Real.pi / 2 - θ)) (Real.pi / 2 - θ) :=
              ⟨lt_trans (hφ_in_open (-R)).1 hx.1, lt_of_le_of_lt hx.2 (hφ_in_open R).2⟩
            rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx_oo]
            simp only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hexp : ‖Complex.exp (I * ((2 * ξ * Real.log (Real.cos (x + θ) / Real.cos (x - θ)) : ℝ) : ℂ))‖ = 1 := by
              rw [Complex.norm_exp]; simp [Complex.mul_re]
            rw [hexp, mul_one, abs_of_pos (div_pos two_pos Real.pi_pos)]
            have h12 : |Real.cos (x + θ)| * |Real.cos (x - θ)| ≤ 1 :=
              mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
            nlinarith [div_pos two_pos Real.pi_pos]
          · rw [Set.indicator_of_notMem hx, norm_zero]
            exact Set.indicator_nonneg (fun _ _ => (div_pos two_pos Real.pi_pos).le) x
        · refine ae_of_all _ fun x => ?_
          by_cases hx : x ∈ Ioo (-(Real.pi / 2 - θ)) (Real.pi / 2 - θ)
          · rw [Set.indicator_of_mem hx]
            have hev1 : ∀ᶠ R in atTop, covPhi θ (-R) < x := hφ_bot.eventually (gt_mem_nhds hx.1)
            have hev2 : ∀ᶠ R in atTop, x < covPhi θ R := hφ_top.eventually (lt_mem_nhds hx.2)
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hev1, hev2] with R hR1 hR2
            exact (Set.indicator_of_mem (show x ∈ Ioc (covPhi θ (-R)) (covPhi θ R) from ⟨hR1, hR2.le⟩) G).symm
          · rw [Set.indicator_of_notMem hx]
            refine tendsto_const_nhds.congr' (Eventually.of_forall fun R => ?_)
            have hnot : x ∉ Ioc (covPhi θ (-R)) (covPhi θ R) := fun hc =>
              hx ⟨lt_trans (hφ_in_open (-R)).1 hc.1, lt_of_le_of_lt hc.2 (hφ_in_open R).2⟩
            exact (Set.indicator_of_notMem hnot G).symm
      rw [MeasureTheory.integral_indicator measurableSet_Ioo,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : -(Real.pi / 2 - θ) ≤ Real.pi / 2 - θ)] at hlim_ind
      refine hlim_ind.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have hφ_le : covPhi θ (-R) ≤ covPhi θ R := by
        have ht : Real.tanh (-R) ≤ Real.tanh R := by
          rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg]
          have hsn : 0 ≤ Real.sinh R := Real.sinh_nonneg_iff.mpr hR
          have hch : 0 < Real.cosh R := Real.cosh_pos R
          linarith [div_nonneg hsn hch.le, neg_div (Real.cosh R) (Real.sinh R)]
        exact Real.arctan_mono (div_le_div_of_nonneg_right ht htanθ.le)
      rw [MeasureTheory.integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hφ_le]
    let H : ℝ → ℂ := fun u => Complex.exp (I * ((-4 * ξ : ℝ) : ℂ) * (u : ℂ)) /
      (Complex.sinh (u : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2) ^ 2
    have hH_int : Integrable H volume := by
      have hdom : Integrable (fun u : ℝ => (1 : ℝ) / (Real.sin θ ^ 2 * (u ^ 2 + Real.sin θ ^ 2))) volume := by
        have h1 := (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hsinθ.ne')).const_mul (Real.sin θ ^ 4)⁻¹
        convert h1 using 1; ext u; field_simp [hsinθ.ne']; ring
      refine hdom.mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun u => ?_)
      · refine ((continuous_const.mul Complex.continuous_ofReal).cexp).div
          ((((Complex.continuous_sinh.comp Complex.continuous_ofReal).pow 2).add continuous_const).pow 2) (fun u => ?_)
        have hdenC : Complex.sinh (u : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2 =
            ((Real.sinh u ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) := by rw [← Complex.ofReal_sinh]; push_cast; ring
        rw [hdenC]; exact pow_ne_zero 2 (by exact_mod_cast (hden_pos u).ne')
      · simp only [H, norm_div, norm_pow]
        have hnum : ‖Complex.exp (I * ((-4 * ξ : ℝ) : ℂ) * (u : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp [Complex.mul_re]
        have hdenC : ‖Complex.sinh (u : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2‖ = Real.sinh u ^ 2 + Real.sin θ ^ 2 := by
          have h1 : Complex.sinh (u : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2 =
              ((Real.sinh u ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) := by rw [← Complex.ofReal_sinh]; push_cast; ring
          rw [h1, Complex.norm_of_nonneg (hden_pos u).le]
        rw [hnum, hdenC]
        have hsq : u ^ 2 ≤ Real.sinh u ^ 2 := sq_le_sq.mpr (abs_le_abs_sinh u)
        have hprod : Real.sin θ ^ 2 * (u ^ 2 + Real.sin θ ^ 2) ≤ (Real.sinh u ^ 2 + Real.sin θ ^ 2) ^ 2 := by
          nlinarith [sq_pos_of_pos hsinθ, sq_nonneg (Real.sinh u)]
        exact one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hsinθ)
          (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hsinθ))) hprod
    have hRHS_lim : Tendsto (fun R => ∫ u in (-R)..R, (((2 / Real.pi) * Real.sin θ ^ 3 * Real.cos θ ^ 3 : ℝ) : ℂ) * H u)
        atTop (𝓝 ((((2 / Real.pi) * Real.sin θ ^ 3 * Real.cos θ ^ 3 : ℝ) : ℂ) * ∫ u : ℝ, H u)) := by
      simp_rw [intervalIntegral.integral_const_mul]
      exact (intervalIntegral_tendsto_integral hH_int tendsto_neg_atTop_atBot tendsto_id).const_mul _
    have hA_eq : cosineA δ ξ = (((2 / Real.pi) * Real.sin θ ^ 3 * Real.cos θ ^ 3 : ℝ) : ℂ) * ∫ u : ℝ, H u := by
      have heq_lims : Tendsto (fun R => ∫ x in covPhi θ (-R)..covPhi θ R, G x) atTop
          (𝓝 ((((2 / Real.pi) * Real.sin θ ^ 3 * Real.cos θ ^ 3 : ℝ) : ℂ) * ∫ u : ℝ, H u)) := by
        refine hRHS_lim.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        exact (hcomp_R R hR).symm
      have huniq := tendsto_nhds_unique hLHS_lim heq_lims
      have hlo : -(Real.pi - δ) / 2 = -(Real.pi / 2 - θ) := by linarith
      have hhi : (Real.pi - δ) / 2 = Real.pi / 2 - θ := by linarith
      simpa only [cosineA, G, hθ_def, hlo, hhi] using huniq
    have hH_abs : ∫ u : ℝ, H u = ∫ u : ℝ, Complex.exp (I * ((2 * (2 * |ξ|) : ℝ) : ℂ) * (u : ℂ)) /
        (Complex.sinh (u : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2) ^ 2 := by
      rcases lt_or_gt_of_ne hξ with hneg | hpos
      · congr 1; ext u; simp only [H]
        rw [abs_of_neg hneg]; congr 2; push_cast; ring
      · have hH_neg_int : Integrable (fun u : ℝ => H (-u)) volume := hH_int.comp_neg
        have hlim1 := intervalIntegral_tendsto_integral hH_int tendsto_neg_atTop_atBot tendsto_id
        have hlim2 := intervalIntegral_tendsto_integral hH_neg_int tendsto_neg_atTop_atBot tendsto_id
        have hlim_eq : (fun R : ℝ => ∫ u in (-R)..R, H (-u)) = fun R => ∫ u in (-R)..R, H u := by
          ext R; rw [intervalIntegral.integral_comp_neg]; simp
        have hneg_int : ∫ u : ℝ, H (-u) = ∫ u : ℝ, H u := tendsto_nhds_unique hlim2 (hlim_eq ▸ hlim1)
        rw [← hneg_int]
        congr 1; ext u; simp only [H]
        rw [abs_of_pos hpos, Complex.ofReal_neg, Complex.sinh_neg, neg_sq]
        congr 2; push_cast; ring
    rw [hA_eq, hH_abs]
    have hb_pos : 0 < 2 * |ξ| := mul_pos two_pos (abs_pos.mpr hξ)
    have hsq := rect_sinh_sq_integral hθ0 hθ1 hb_pos
    have h2θ : 2 * θ = δ := by linarith
    rw [h2θ] at hsq
    simpa only [cosineAClosed, hξ, ↓reduceIte] using hsq

end KomlosPart2A

end Section_Part2A

section Section_Part2B

open MeasureTheory Complex Real Set Filter Topology

namespace KomlosPart2B

/-- Closed form of Lemma 2.7 eq. (2.12). -/
noncomputable def cosineAClosed (δ ξ : ℝ) : ℝ :=
  if ξ = 0 then (1 - δ / Real.pi) * Real.cos δ + Real.sin δ / Real.pi
  else
    let b := 2 * |ξ|
    (Real.cos δ * Real.sinh (b * (Real.pi - δ)) +
      b * Real.sin δ * Real.cosh (b * (Real.pi - δ))) / Real.sinh (Real.pi * b)

/-- Elementary inequality `sinh y ≤ y * cosh y` for `y ≥ 0`. -/
lemma sinh_le_mul_cosh {y : ℝ} (hy : 0 ≤ y) : Real.sinh y ≤ y * Real.cosh y := by
  have hmv := monotoneOn_of_deriv_nonneg (f := fun t => t * Real.cosh t - Real.sinh t)
    (convex_Ici (0 : ℝ))
    ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
    ((differentiable_id.mul Real.differentiable_cosh).sub Real.differentiable_sinh).differentiableOn
    (fun t ht => by
      have hd : HasDerivAt (fun s => s * Real.cosh s - Real.sinh s) (t * Real.sinh t) t := by
        have h1 := ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
        refine h1.congr_deriv ?_; simp only [id_eq]; ring
      rw [hd.deriv]
      have ht0 : 0 ≤ t := by
        rw [interior_Ici] at ht; exact ht.le
      exact mul_nonneg ht0 (Real.sinh_nonneg_iff.mpr ht0))
  have h := hmv (Set.mem_Ici.mpr le_rfl) hy hy
  simp only [zero_mul, Real.sinh_zero, sub_self] at h
  linarith

/-- Key trig inequality (eq. 2.14): `0 ≤ δ * (π - δ) * cos δ - (π - 2 * δ) * sin δ` on `[0, π/2]`. -/
lemma trig_ineq_214 {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ Real.pi / 2) :
    0 ≤ δ * (Real.pi - δ) * Real.cos δ - (Real.pi - 2 * δ) * Real.sin δ := by
  let f : ℝ → ℝ := fun t => t * (Real.pi - t) * Real.cos t - (Real.pi - 2 * t) * Real.sin t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f ((2 - t * (Real.pi - t)) * Real.sin t) t := by
    intro t
    have hd1 : HasDerivAt (fun s => s * (Real.pi - s)) (Real.pi - 2 * t) t := by
      have h := (hasDerivAt_id t).mul ((hasDerivAt_const t Real.pi).sub (hasDerivAt_id t))
      refine h.congr_deriv ?_; simp only [Pi.sub_apply, id_eq]; ring
    have hd2 : HasDerivAt (fun s => s * (Real.pi - s) * Real.cos s)
        ((Real.pi - 2 * t) * Real.cos t - t * (Real.pi - t) * Real.sin t) t := by
      have h := hd1.mul (Real.hasDerivAt_cos t)
      refine h.congr_deriv ?_; ring
    have hd3 : HasDerivAt (fun s => (Real.pi - 2 * s) * Real.sin s)
        ((-2) * Real.sin t + (Real.pi - 2 * t) * Real.cos t) t := by
      have ha : HasDerivAt (fun s => Real.pi - 2 * s) (-2) t := by
        have h := (hasDerivAt_const t Real.pi).sub ((hasDerivAt_id t).const_mul 2)
        refine h.congr_deriv ?_; ring
      have h := ha.mul (Real.hasDerivAt_sin t)
      refine h.congr_deriv ?_; ring
    refine (hd2.sub hd3).congr_deriv ?_; ring
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hrad_pos : 0 < (Real.pi / 2) ^ 2 - 2 := by nlinarith
  set δ₀ : ℝ := Real.pi / 2 - Real.sqrt ((Real.pi / 2) ^ 2 - 2) with hδ₀_def
  have hsq_lt : Real.sqrt ((Real.pi / 2) ^ 2 - 2) < Real.pi / 2 := by
    rw [Real.sqrt_lt' (by linarith)]; linarith
  have hδ₀_pos : 0 < δ₀ := by linarith
  have hδ₀_lt : δ₀ < Real.pi / 2 := by linarith [Real.sqrt_pos.mpr hrad_pos]
  have hquad : ∀ t : ℝ, 2 - t * (Real.pi - t) = (Real.pi / 2 - t) ^ 2 - ((Real.pi / 2) ^ 2 - 2) := by
    intro t; ring
  have hsq_eq : Real.sqrt ((Real.pi / 2) ^ 2 - 2) ^ 2 = (Real.pi / 2) ^ 2 - 2 :=
    Real.sq_sqrt hrad_pos.le
  rcases le_or_gt δ δ₀ with hle | hgt
  · have hmono := monotoneOn_of_deriv_nonneg (f := f) (convex_Icc 0 δ₀)
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hf_deriv t).deriv, hquad t]
        have h1 : Real.sqrt ((Real.pi / 2) ^ 2 - 2) ≤ Real.pi / 2 - t := by linarith [ht.2]
        have h2 : 0 ≤ (Real.pi / 2 - t) ^ 2 - ((Real.pi / 2) ^ 2 - 2) := by
          nlinarith [Real.sqrt_nonneg ((Real.pi / 2) ^ 2 - 2), hsq_eq]
        have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2])
        exact mul_nonneg h2 hsin)
    have h0 : f 0 ≤ f δ := hmono ⟨le_rfl, hδ₀_pos.le⟩ ⟨hδ0, hle⟩ hδ0
    have hf0 : f 0 = 0 := by simp [f]
    linarith
  · have hanti := antitoneOn_of_deriv_nonpos (f := f) (convex_Icc δ₀ (Real.pi / 2))
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hf_deriv t).deriv, hquad t]
        have h1 : Real.pi / 2 - t ≤ Real.sqrt ((Real.pi / 2) ^ 2 - 2) := by linarith [ht.1]
        have h2 : (Real.pi / 2 - t) ^ 2 - ((Real.pi / 2) ^ 2 - 2) ≤ 0 := by
          nlinarith [Real.sqrt_nonneg ((Real.pi / 2) ^ 2 - 2), hsq_eq, ht.2]
        have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
        exact mul_nonpos_of_nonpos_of_nonneg h2 hsin)
    have h1 : f (Real.pi / 2) ≤ f δ := hanti ⟨hgt.le, hδ1⟩ ⟨hδ₀_lt.le, le_rfl⟩ hδ1
    have hf1 : f (Real.pi / 2) = 0 := by
      simp only [f, Real.cos_pi_div_two, mul_zero, zero_sub]
      have : Real.pi - 2 * (Real.pi / 2) = 0 := by ring
      rw [this, zero_mul, neg_zero]
    linarith

/-- Lemma 2.7 eq. (2.13): `exp (-(1 + 4 * ξ^2) * δ^2 / 2) ≤ cosineAClosed δ ξ` for `0 ≤ δ ≤ π/2`. -/
lemma cosine_transform_lower_bound {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ Real.pi / 2) (ξ : ℝ) :
    Real.exp (-(1 + 4 * ξ ^ 2) * δ ^ 2 / 2) ≤ cosineAClosed δ ξ := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [cosineAClosed, ↓reduceIte, sq, mul_zero, add_zero]
    let N : ℝ → ℝ := fun t => (1 - t / Real.pi) * Real.cos t + Real.sin t / Real.pi
    have hN_pos : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < N t := by
      intro t ht
      have h1 : 0 < 1 - t / Real.pi := by
        rw [sub_pos, div_lt_one Real.pi_pos]; linarith [ht.2, Real.pi_pos]
      have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2⟩
      have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])
      by_cases ht2 : t = Real.pi / 2
      · subst ht2; simp only [N, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_add]
        exact one_div_pos.mpr Real.pi_pos
      · have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_ne ht.2 ht2⟩
        have h2 : 0 ≤ Real.sin t / Real.pi := div_nonneg hsin Real.pi_pos.le
        linarith [mul_pos h1 hcos_pos]
    have hN_deriv : ∀ t : ℝ, HasDerivAt N (-(1 - t / Real.pi) * Real.sin t) t := by
      intro t
      have ha : HasDerivAt (fun s => 1 - s / Real.pi) (-(1 / Real.pi)) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const Real.pi)
        refine h.congr_deriv ?_; ring
      have hb := ha.mul (Real.hasDerivAt_cos t)
      have hc := (Real.hasDerivAt_sin t).div_const Real.pi
      refine (hb.add hc).congr_deriv ?_; ring
    let g : ℝ → ℝ := fun t => Real.log (N t) + t ^ 2 / 2
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2), HasDerivAt g (-(1 - t / Real.pi) * Real.sin t / N t + t) t := by
      intro t ht
      have hd1 := (hN_deriv t).log (hN_pos t ht).ne'
      have hd2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have h := (hasDerivAt_pow 2 t).div_const 2
        refine h.congr_deriv ?_; ring
      exact hd1.add hd2
    have hmono := monotoneOn_of_deriv_nonneg (f := g) (convex_Icc (0 : ℝ) (Real.pi / 2))
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' : t ∈ Icc (0 : ℝ) (Real.pi / 2) := interior_subset ht
        rw [(hg_deriv t ht').deriv]
        have hNp : 0 < N t := hN_pos t ht'
        have htr := trig_ineq_214 ht'.1 ht'.2
        rw [show -(1 - t / Real.pi) * Real.sin t / N t + t = t - (1 - t / Real.pi) * Real.sin t / N t by ring,
          sub_nonneg, div_le_iff₀ hNp]
        have hpi : 0 < Real.pi := Real.pi_pos
        have hmul : (Real.pi - t) * Real.sin t ≤ t * ((Real.pi - t) * Real.cos t + Real.sin t) := by linarith
        have heq1 : (1 - t / Real.pi) * Real.sin t = ((Real.pi - t) * Real.sin t) / Real.pi := by
          field_simp [hpi.ne']
        have heq2 : t * N t = (t * ((Real.pi - t) * Real.cos t + Real.sin t)) / Real.pi := by
          simp only [N]; field_simp [hpi.ne']
        rw [heq1, heq2]
        exact div_le_div_of_nonneg_right hmul hpi.le)
    have h0 : g 0 ≤ g δ := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hδ0, hδ1⟩ hδ0
    have hg0 : g 0 = 0 := by simp [g, N]
    rw [hg0] at h0
    have hlog : -(δ ^ 2 / 2) ≤ Real.log (N δ) := by simp only [g] at h0; linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (hN_pos δ ⟨hδ0, hδ1⟩)] at hexp
    have harg : -1 * (δ * δ) / 2 = -(δ ^ 2 / 2) := by ring
    rw [harg]; exact hexp
  · simp only [cosineAClosed, hξ, ↓reduceIte]
    set b : ℝ := 2 * |ξ| with hb_def
    have hb_pos : 0 < b := mul_pos two_pos (abs_pos.mpr hξ)
    have hshb_pos : 0 < Real.sinh (Real.pi * b) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hb_pos)
    let N : ℝ → ℝ := fun t =>
      Real.cos t * Real.sinh (b * (Real.pi - t)) + b * Real.sin t * Real.cosh (b * (Real.pi - t))
    have hN_pos : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < N t := by
      intro t ht
      have harg : 0 < b * (Real.pi - t) := mul_pos hb_pos (by linarith [ht.2, Real.pi_pos])
      have hsh : 0 < Real.sinh (b * (Real.pi - t)) := Real.sinh_pos_iff.mpr harg
      have hch : 0 < Real.cosh (b * (Real.pi - t)) := Real.cosh_pos _
      have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2⟩
      have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])
      by_cases ht2 : t = Real.pi / 2
      · subst ht2; simp only [N, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, zero_add, mul_one]
        exact mul_pos hb_pos hch
      · have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_ne ht.2 ht2⟩
        linarith [mul_pos hcos_pos hsh, mul_nonneg (mul_nonneg hb_pos.le hsin) hch.le]
    have hN_deriv : ∀ t : ℝ, HasDerivAt N (-(1 + b ^ 2) * Real.sin t * Real.sinh (b * (Real.pi - t))) t := by
      intro t
      have ha : HasDerivAt (fun s => b * (Real.pi - s)) (-b) t := by
        have h := ((hasDerivAt_const t Real.pi).sub (hasDerivAt_id t)).const_mul b
        refine h.congr_deriv ?_; ring
      have hd_sh : HasDerivAt (fun s => Real.sinh (b * (Real.pi - s))) (-b * Real.cosh (b * (Real.pi - t))) t := by
        refine ((Real.hasDerivAt_sinh (b * (Real.pi - t))).comp t ha).congr_deriv ?_; ring
      have hd_ch : HasDerivAt (fun s => Real.cosh (b * (Real.pi - s))) (-b * Real.sinh (b * (Real.pi - t))) t := by
        refine ((Real.hasDerivAt_cosh (b * (Real.pi - t))).comp t ha).congr_deriv ?_; ring
      have hd1 := (Real.hasDerivAt_cos t).mul hd_sh
      have hd2 := ((Real.hasDerivAt_sin t).const_mul b).mul hd_ch
      refine (hd1.add hd2).congr_deriv ?_; ring
    let g : ℝ → ℝ := fun t => Real.log (N t / Real.sinh (Real.pi * b)) + (1 + b ^ 2) * t ^ 2 / 2
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2),
        HasDerivAt g (-(1 + b ^ 2) * Real.sin t * Real.sinh (b * (Real.pi - t)) / N t + (1 + b ^ 2) * t) t := by
      intro t ht
      have hNp : 0 < N t := hN_pos t ht
      have hd1 := ((hN_deriv t).div_const (Real.sinh (Real.pi * b))).log (div_pos hNp hshb_pos).ne'
      have hd2 : HasDerivAt (fun s : ℝ => (1 + b ^ 2) * s ^ 2 / 2) ((1 + b ^ 2) * t) t := by
        have h := ((hasDerivAt_pow 2 t).const_mul (1 + b ^ 2)).div_const 2
        refine h.congr_deriv ?_; ring
      refine (hd1.add hd2).congr_deriv ?_
      field_simp [hNp.ne', hshb_pos.ne']
    have hmono := monotoneOn_of_deriv_nonneg (f := g) (convex_Icc (0 : ℝ) (Real.pi / 2))
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' : t ∈ Icc (0 : ℝ) (Real.pi / 2) := interior_subset ht
        rw [(hg_deriv t ht').deriv]
        have hNp : 0 < N t := hN_pos t ht'
        have hpi_t : 0 < Real.pi - t := by linarith [ht'.2, Real.pi_pos]
        have harg : 0 < b * (Real.pi - t) := mul_pos hb_pos hpi_t
        have hsh_pos : 0 < Real.sinh (b * (Real.pi - t)) := Real.sinh_pos_iff.mpr harg
        have hsin_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht'.1 (by linarith [ht'.2])
        have hsh_le : Real.sinh (b * (Real.pi - t)) ≤ b * (Real.pi - t) * Real.cosh (b * (Real.pi - t)) :=
          sinh_le_mul_cosh harg.le
        have htr := trig_ineq_214 ht'.1 ht'.2
        -- Show sin t * sinh(b(π-t)) ≤ t * N t
        have hkey : Real.sin t * Real.sinh (b * (Real.pi - t)) ≤ t * N t := by
          have h1 : (Real.pi - t) * (t * N t) =
              t * (Real.pi - t) * Real.cos t * Real.sinh (b * (Real.pi - t)) +
              t * Real.sin t * (b * (Real.pi - t) * Real.cosh (b * (Real.pi - t))) := by
            simp only [N]; ring
          have h2 : t * (Real.pi - t) * Real.cos t * Real.sinh (b * (Real.pi - t)) +
              t * Real.sin t * Real.sinh (b * (Real.pi - t)) ≤ (Real.pi - t) * (t * N t) := by
            rw [h1]
            have := mul_le_mul_of_nonneg_left hsh_le (mul_nonneg ht'.1 hsin_nn)
            linarith
          have h3 : (Real.pi - t) * (Real.sin t * Real.sinh (b * (Real.pi - t))) ≤
              t * (Real.pi - t) * Real.cos t * Real.sinh (b * (Real.pi - t)) +
              t * Real.sin t * Real.sinh (b * (Real.pi - t)) := by
            have := mul_le_mul_of_nonneg_right htr hsh_pos.le
            linarith
          exact le_of_mul_le_mul_left (h3.trans h2) hpi_t
        have h1b : 0 < 1 + b ^ 2 := by positivity
        have hmul : (1 + b ^ 2) * (Real.sin t * Real.sinh (b * (Real.pi - t))) ≤ (1 + b ^ 2) * t * N t := by
          nlinarith
        have hdiv : (1 + b ^ 2) * Real.sin t * Real.sinh (b * (Real.pi - t)) / N t ≤ (1 + b ^ 2) * t := by
          rw [div_le_iff₀ hNp]; linarith
        have hneg_eq : -(1 + b ^ 2) * Real.sin t * Real.sinh (b * (Real.pi - t)) / N t =
            -((1 + b ^ 2) * Real.sin t * Real.sinh (b * (Real.pi - t)) / N t) := by ring
        linarith)
    have h0 : g 0 ≤ g δ := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hδ0, hδ1⟩ hδ0
    have hg0 : g 0 = 0 := by
      simp only [g, N, Real.cos_zero, Real.sin_zero, sub_zero, mul_zero, zero_mul, add_zero, one_mul,
        mul_comm b Real.pi, div_self hshb_pos.ne', Real.log_one, sq, zero_div]
    rw [hg0] at h0
    have hlog : -((1 + b ^ 2) * δ ^ 2 / 2) ≤ Real.log (N δ / Real.sinh (Real.pi * b)) := by
      simp only [g] at h0; linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (div_pos (hN_pos δ ⟨hδ0, hδ1⟩) hshb_pos)] at hexp
    have harg : -(1 + 4 * ξ ^ 2) * δ ^ 2 / 2 = -((1 + b ^ 2) * δ ^ 2 / 2) := by
      have : b ^ 2 = 4 * ξ ^ 2 := by rw [hb_def]; ring_nf; rw [sq_abs]
      rw [this]; ring
    rw [harg]; exact hexp

/-- Eq. (2.16) RHS: `(1 / (2π)) * ∫ ξ, exp(-(1 + 4 ξ^2) r^2 / 2) / (ξ^2 + 1/4) = 1 - (2/√(2π)) ∫_0^r exp(-s^2/2)`. -/
lemma gaussian_tail_identity {r : ℝ} (hr : 0 ≤ r)
    (hcauchy0 : ∫ ξ : ℝ, (1 : ℝ) / (ξ ^ 2 + 1 / 4) = 2 * Real.pi) :
    (1 / (2 * Real.pi)) * ∫ ξ : ℝ, Real.exp (-(1 + 4 * ξ ^ 2) * r ^ 2 / 2) / (ξ ^ 2 + 1 / 4) =
      1 - (2 / Real.sqrt (2 * Real.pi)) * ∫ s in (0 : ℝ)..r, Real.exp (-s ^ 2 / 2) := by
  let F : ℝ → ℝ := fun t => (1 / (2 * Real.pi)) * ∫ ξ : ℝ, Real.exp (-(1 + 4 * ξ ^ 2) * t ^ 2 / 2) / (ξ ^ 2 + 1 / 4)
  let G : ℝ → ℝ := fun t => 1 - (2 / Real.sqrt (2 * Real.pi)) * ∫ s in (0 : ℝ)..t, Real.exp (-s ^ 2 / 2)
  have hdom0 : Integrable (fun ξ : ℝ => (1 : ℝ) / (ξ ^ 2 + 1 / 4)) volume := by
    have h := (integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).const_mul (4 : ℝ)
    convert h using 1; ext ξ; field_simp; ring
  have hF_cont : Continuous F := by
    refine continuous_const.mul (continuous_of_dominated (bound := fun ξ => 1 / (ξ ^ 2 + 1 / 4)) ?_ ?_ hdom0 ?_)
    · intro t
      refine Continuous.aestronglyMeasurable ?_
      exact (Real.continuous_exp.comp (((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).neg.mul
        continuous_const).div_const 2)).div ((continuous_id.pow 2).add continuous_const)
        (fun ξ => ne_of_gt (by positivity))
    · intro t
      refine ae_of_all _ fun ξ => ?_
      have hpos : 0 < ξ ^ 2 + 1 / 4 := by positivity
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hpos)]
      refine div_le_div_of_nonneg_right ?_ hpos.le
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ, sq_nonneg t])
    · refine ae_of_all _ fun ξ => ?_
      exact (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2)).div_const 2)).div_const _
  have hG_cont : Continuous G := by
    refine continuous_const.sub (continuous_const.mul ?_)
    exact intervalIntegral.continuous_primitive (fun a b =>
      (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const 2)).intervalIntegrable a b) 0
  have hF_deriv : ∀ t : ℝ, 0 < t → HasDerivAt F (-(2 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2)) t := by
    intro t ht
    set s : Set ℝ := Ioo (t / 2) (2 * t)
    have hs_nhds : s ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    let K : ℝ → ℝ → ℝ := fun x ξ => Real.exp (-(1 + 4 * ξ ^ 2) * x ^ 2 / 2) / (ξ ^ 2 + 1 / 4)
    let K' : ℝ → ℝ → ℝ := fun x ξ => -4 * x * Real.exp (-(1 + 4 * ξ ^ 2) * x ^ 2 / 2)
    have hK_meas : ∀ᶠ x in 𝓝 t, AEStronglyMeasurable (K x) volume :=
      Eventually.of_forall fun x => (Continuous.aestronglyMeasurable (by
        exact (Real.continuous_exp.comp (((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).neg.mul
          continuous_const).div_const 2)).div ((continuous_id.pow 2).add continuous_const)
          (fun ξ => ne_of_gt (by positivity))))
    have hK_int : Integrable (K t) volume := by
      refine hdom0.mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun ξ => ?_)
      · exact (Real.continuous_exp.comp (((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).neg.mul
          continuous_const).div_const 2)).div ((continuous_id.pow 2).add continuous_const)
          (fun ξ => ne_of_gt (by positivity))
      · have hpos : 0 < ξ ^ 2 + 1 / 4 := by positivity
        rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hpos)]
        exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ, sq_nonneg t])) hpos.le
    have hK'_meas : AEStronglyMeasurable (K' t) volume :=
      Continuous.aestronglyMeasurable (continuous_const.mul (Real.continuous_exp.comp
        (((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).neg.mul continuous_const).div_const 2)))
    have hbound_int : Integrable (fun ξ : ℝ => 8 * t * Real.exp (-(t ^ 2 / 2) * ξ ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < t ^ 2 / 2)).const_mul (8 * t)
    have hK'_bound : ∀ᵐ ξ ∂volume, ∀ x ∈ s, ‖K' x ξ‖ ≤ 8 * t * Real.exp (-(t ^ 2 / 2) * ξ ^ 2) := by
      refine ae_of_all _ fun ξ x hx => ?_
      simp only [K', Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      have hx0 : 0 < x := by linarith [hx.1]
      have hx1 : x ≤ 2 * t := hx.2.le
      rw [abs_of_pos (by positivity : (0 : ℝ) < 4), abs_of_pos hx0]
      have hexp : Real.exp (-(1 + 4 * ξ ^ 2) * x ^ 2 / 2) ≤ Real.exp (-(t ^ 2 / 2) * ξ ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hx2 : t ^ 2 / 4 ≤ x ^ 2 := by nlinarith [hx.1]
        nlinarith [sq_nonneg ξ, sq_nonneg x]
      nlinarith [Real.exp_pos (-(t ^ 2 / 2) * ξ ^ 2)]
    have hK_deriv : ∀ᵐ ξ ∂volume, ∀ x ∈ s, HasDerivAt (fun y => K y ξ) (K' x ξ) x := by
      refine ae_of_all _ fun ξ x _ => ?_
      have hpos : ξ ^ 2 + 1 / 4 ≠ 0 := ne_of_gt (by positivity)
      have ha : HasDerivAt (fun y : ℝ => -(1 + 4 * ξ ^ 2) * y ^ 2 / 2) (-(1 + 4 * ξ ^ 2) * x) x := by
        have h := ((hasDerivAt_pow 2 x).const_mul (-(1 + 4 * ξ ^ 2))).div_const 2
        refine h.congr_deriv ?_; ring
      have hb := ((Real.hasDerivAt_exp _).comp x ha).div_const (ξ ^ 2 + 1 / 4)
      refine hb.congr_deriv ?_
      simp only [K']
      field_simp [hpos]; ring
    have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hK_meas hK_int
      hK'_meas hK'_bound hbound_int hK_deriv).2
    have hd_F := hd_int.const_mul (1 / (2 * Real.pi))
    refine hd_F.congr_deriv ?_
    have heval : ∫ ξ : ℝ, K' t ξ = -4 * t * Real.exp (-t ^ 2 / 2) * Real.sqrt (Real.pi / (2 * t ^ 2)) := by
      have hsplit : ∀ ξ : ℝ, K' t ξ = (-4 * t * Real.exp (-t ^ 2 / 2)) * Real.exp (-(2 * t ^ 2) * ξ ^ 2) := by
        intro ξ; simp only [K']
        rw [mul_assoc (-4 * t), ← Real.exp_add]; congr 2; ring
      simp_rw [hsplit]
      rw [MeasureTheory.integral_const_mul, integral_gaussian]
    rw [heval]
    have hsq1 : Real.sqrt (Real.pi / (2 * t ^ 2)) = Real.sqrt (Real.pi / 2) / t := by
      rw [show Real.pi / (2 * t ^ 2) = (Real.pi / 2) / t ^ 2 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq ht.le]
    have hsq2 : Real.sqrt (Real.pi / 2) * Real.sqrt (2 * Real.pi) = Real.pi := by
      rw [← Real.sqrt_mul (by positivity)]
      have : Real.pi / 2 * (2 * Real.pi) = Real.pi ^ 2 := by ring
      rw [this, Real.sqrt_sq Real.pi_pos.le]
    rw [hsq1]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsq2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hpi, ht.ne', hsq2pi]
    nlinarith [hsq2]
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (-(2 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2)) t := by
    intro t
    have h1 := intervalIntegral.integral_hasDerivAt_right
      ((Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const 2)).intervalIntegrable 0 t)
      ((Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const 2)).stronglyMeasurableAtFilter volume (𝓝 t))
      (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const 2)).continuousAt
    have h2 := (hasDerivAt_const t (1 : ℝ)).sub (h1.const_mul (2 / Real.sqrt (2 * Real.pi)))
    refine h2.congr_deriv ?_
    simp only [Function.comp_apply, Pi.neg_apply, Pi.pow_apply, id_eq]; ring
  -- F - G is continuous on [0, r] and has derivative 0 on (0, r), with F 0 = G 0 = 1
  have hFG_eq : ∀ t ∈ Icc (0 : ℝ) r, F t - G t = F 0 - G 0 := by
    have hmono1 := monotoneOn_of_deriv_nonneg (f := F - G) (convex_Icc (0 : ℝ) r)
      (hF_cont.sub hG_cont).continuousOn
      (fun t ht => by
        rw [interior_Icc] at ht
        exact ((hF_deriv t ht.1).sub (hG_deriv t)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        have hd := (hF_deriv t ht.1).sub (hG_deriv t)
        rw [hd.deriv]; ring_nf; exact le_rfl)
    have hmono2 := antitoneOn_of_deriv_nonpos (f := F - G) (convex_Icc (0 : ℝ) r)
      (hF_cont.sub hG_cont).continuousOn
      (fun t ht => by
        rw [interior_Icc] at ht
        exact ((hF_deriv t ht.1).sub (hG_deriv t)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        have hd := (hF_deriv t ht.1).sub (hG_deriv t)
        rw [hd.deriv]; ring_nf; exact le_rfl)
    intro t ht
    exact le_antisymm (hmono2 ⟨le_rfl, hr⟩ ht ht.1) (hmono1 ⟨le_rfl, hr⟩ ht ht.1)
  have h0 : F 0 = G 0 := by
    simp only [F, G, intervalIntegral.integral_same, mul_zero, sub_zero]
    have hsimp : (fun ξ : ℝ => Real.exp (-(1 + 4 * ξ ^ 2) * (0 : ℝ) ^ 2 / 2) / (ξ ^ 2 + 1 / 4)) =
        fun ξ : ℝ => (1 : ℝ) / (ξ ^ 2 + 1 / 4) := by ext ξ; simp
    rw [hsimp, hcauchy0]
    field_simp [Real.pi_pos.ne']
  have hfinal := hFG_eq r ⟨hr, le_rfl⟩
  linarith

end KomlosPart2B

end Section_Part2B

section Section_Part2C

open MeasureTheory Complex Real Set Filter Topology

namespace KomlosPart2C

noncomputable def qC (C x : ℝ) : ℝ :=
  if |x| < C then C⁻¹ * Real.cos (Real.pi * x / (2 * C)) ^ 2 else 0

noncomputable def pC {d : ℕ} (C : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, qC C (x i)

noncomputable def cosineA (δ ξ : ℝ) : ℂ :=
  ∫ x in (-(Real.pi - δ) / 2)..((Real.pi - δ) / 2),
    (((2 / Real.pi) * (Real.cos (x + δ / 2) * Real.cos (x - δ / 2)) : ℝ) : ℂ) *
      Complex.exp (I * ((2 * ξ * Real.log (Real.cos (x + δ / 2) / Real.cos (x - δ / 2)) : ℝ) : ℂ))

noncomputable def cosineAClosed (δ ξ : ℝ) : ℝ :=
  if ξ = 0 then (1 - δ / Real.pi) * Real.cos δ + Real.sin δ / Real.pi
  else
    let b := 2 * |ξ|
    (Real.cos δ * Real.sinh (b * (Real.pi - δ)) +
      b * Real.sin δ * Real.cosh (b * (Real.pi - δ))) / Real.sinh (Real.pi * b)

lemma qC_nonneg {C : ℝ} (hC : 0 < C) (x : ℝ) : 0 ≤ qC C x := by
  unfold qC; split_ifs
  · positivity
  · exact le_rfl

lemma qC_pos {C x : ℝ} (hC : 0 < C) (hx : |x| < C) : 0 < qC C x := by
  unfold qC; rw [if_pos hx]
  have hlt : |Real.pi * x / (2 * C)| < Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < 2 * C)]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]
  have hcos : 0 < Real.cos (Real.pi * x / (2 * C)) :=
    Real.cos_pos_of_mem_Ioo (abs_lt.mp hlt)
  positivity

lemma qC_neg (C x : ℝ) : qC C (-x) = qC C x := by
  unfold qC
  simp only [abs_neg, mul_neg, neg_div, Real.cos_neg]

lemma qC_integrable {C : ℝ} (hC : 0 < C) : Integrable (qC C) volume := by
  have heq : qC C = (Ioo (-C) C).indicator (fun x => C⁻¹ * Real.cos (Real.pi * x / (2 * C)) ^ 2) := by
    ext x; simp only [qC, Set.indicator_apply, Set.mem_Ioo, abs_lt]
  rw [heq]
  have hon : IntegrableOn (fun x => C⁻¹ * Real.cos (Real.pi * x / (2 * C)) ^ 2) (Ioo (-C) C) volume := by
    refine (integrableOn_const (C := C⁻¹) (hs := measure_Ioo_lt_top.ne)).mono'
      ((continuous_const.mul ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const _)).pow 2)).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : Real.cos (Real.pi * x / (2 * C)) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    nlinarith [inv_pos.mpr hC]
  exact hon.integrable_indicator measurableSet_Ioo

lemma qC_integral {C : ℝ} (hC : 0 < C) : ∫ x : ℝ, qC C x = 1 := by
  have heq : qC C = (Ioo (-C) C).indicator (fun x => C⁻¹ * Real.cos (Real.pi * x / (2 * C)) ^ 2) := by
    ext x; simp only [qC, Set.indicator_apply, Set.mem_Ioo, abs_lt]
  rw [heq, MeasureTheory.integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -C ≤ C)]
  have hd : ∀ x : ℝ, HasDerivAt (fun t => t / (2 * C) + Real.sin (Real.pi * t / C) / (2 * Real.pi))
      (C⁻¹ * Real.cos (Real.pi * x / (2 * C)) ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun t => t / (2 * C)) (1 / (2 * C)) x := by
      simpa using (hasDerivAt_id x).div_const (2 * C)
    have h2 : HasDerivAt (fun t => Real.sin (Real.pi * t / C) / (2 * Real.pi))
        (Real.cos (Real.pi * x / C) / (2 * C)) x := by
      have ha : HasDerivAt (fun t => Real.pi * t / C) (Real.pi / C) x := by
        simpa using ((hasDerivAt_id x).const_mul Real.pi).div_const C
      have hb := ((Real.hasDerivAt_sin (Real.pi * x / C)).comp x ha).div_const (2 * Real.pi)
      refine hb.congr_deriv ?_
      field_simp [Real.pi_pos.ne', hC.ne']
    refine (h1.add h2).congr_deriv ?_
    have hcos2 : Real.cos (Real.pi * x / C) = 2 * Real.cos (Real.pi * x / (2 * C)) ^ 2 - 1 := by
      have harg : Real.pi * x / C = 2 * (Real.pi * x / (2 * C)) := by ring
      rw [harg, Real.cos_two_mul]
    rw [hcos2]
    field_simp [hC.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((continuous_const.mul ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const _)).pow 2)).intervalIntegrable _ _)]
  have hs1 : Real.sin (Real.pi * C / C) = 0 := by rw [mul_div_cancel_right₀ _ hC.ne', Real.sin_pi]
  have hs2 : Real.sin (Real.pi * -C / C) = 0 := by
    rw [mul_neg, neg_div, mul_div_cancel_right₀ _ hC.ne', Real.sin_neg, Real.sin_pi, neg_zero]
  rw [hs1, hs2]
  field_simp [hC.ne']; ring

lemma pC_nonneg {d : ℕ} {C : ℝ} (hC : 0 < C) (x : Fin d → ℝ) : 0 ≤ pC C x :=
  Finset.prod_nonneg fun i _ => qC_nonneg hC (x i)

lemma pC_integrable {d : ℕ} {C : ℝ} (hC : 0 < C) : Integrable (pC C : (Fin d → ℝ) → ℝ) volume := by
  have hpi : (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) := rfl
  rw [hpi]
  exact Integrable.fintype_prod (f := fun (_ : Fin d) => qC C) (fun _ => qC_integrable hC)

lemma pC_integral {d : ℕ} {C : ℝ} (hC : 0 < C) : ∫ x : Fin d → ℝ, pC C x = 1 := by
  have hpi : (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) := rfl
  rw [hpi]
  change ∫ x : Fin d → ℝ, ∏ i : Fin d, qC C (x i) ∂Measure.pi (fun _ => volume) = 1
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  simp [qC_integral hC]

/-- 1D complex overlap kernel for Proposition 2.6. -/
noncomputable def overlap1D (C h ξ x : ℝ) : ℂ :=
  if |x| < C ∧ |x - h| < C then
    ((Real.sqrt (qC C x * qC C (x - h)) : ℝ) : ℂ) *
      Complex.exp (I * ((ξ * Real.log (qC C x / qC C (x - h)) : ℝ) : ℂ))
  else 0

lemma norm_overlap1D_le {C : ℝ} (hC : 0 < C) (h ξ x : ℝ) :
    ‖overlap1D C h ξ x‖ ≤ (qC C x + qC C (x - h)) / 2 := by
  unfold overlap1D
  split_ifs with hmem
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hexp : ‖Complex.exp (I * ((ξ * Real.log (qC C x / qC C (x - h)) : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [hexp, mul_one]
    have ha := qC_nonneg hC x
    have hb := qC_nonneg hC (x - h)
    have hsq : Real.sqrt (qC C x * qC C (x - h)) ^ 2 ≤ ((qC C x + qC C (x - h)) / 2) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg ha hb)]
      nlinarith [sq_nonneg (qC C x - qC C (x - h))]
    nlinarith [Real.sqrt_nonneg (qC C x * qC C (x - h)), add_nonneg ha hb]
  · rw [norm_zero]; linarith [qC_nonneg hC x, qC_nonneg hC (x - h)]

lemma overlap1D_aestronglyMeasurable {C : ℝ} (hC : 0 < C) (h ξ : ℝ) :
    AEStronglyMeasurable (overlap1D C h ξ) volume := by
  have hS : MeasurableSet {x : ℝ | |x| < C ∧ |x - h| < C} :=
    (isOpen_lt continuous_abs continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const) |>.measurableSet
  have heq : overlap1D C h ξ = {x : ℝ | |x| < C ∧ |x - h| < C}.indicator
      (fun x => ((Real.sqrt (qC C x * qC C (x - h)) : ℝ) : ℂ) *
        Complex.exp (I * ((ξ * Real.log (qC C x / qC C (x - h)) : ℝ) : ℂ))) := by
    ext x; simp [overlap1D, Set.indicator_apply]
  rw [heq]
  refine (aestronglyMeasurable_indicator_iff hS).mpr ?_
  have hcont : ContinuousOn (fun x => ((Real.sqrt (qC C x * qC C (x - h)) : ℝ) : ℂ) *
      Complex.exp (I * ((ξ * Real.log (qC C x / qC C (x - h)) : ℝ) : ℂ))) {x : ℝ | |x| < C ∧ |x - h| < C} := by
    intro x hx
    have hq1_ev : qC C =ᶠ[𝓝 x] fun t => C⁻¹ * Real.cos (Real.pi * t / (2 * C)) ^ 2 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx.1] with t ht
      simp [qC, ht]
    have hq2_ev : (fun t => qC C (t - h)) =ᶠ[𝓝 x] fun t => C⁻¹ * Real.cos (Real.pi * (t - h) / (2 * C)) ^ 2 := by
      filter_upwards [(isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds hx.2] with t ht
      change |t - h| < C at ht
      simp [qC, ht]
    have hq1_c : ContinuousAt (qC C) x :=
      (continuous_const.mul ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const _)).pow 2)).continuousAt.congr hq1_ev.symm
    have hq2_c : ContinuousAt (fun t => qC C (t - h)) x :=
      (continuous_const.mul ((Real.continuous_cos.comp ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _)).pow 2)).continuousAt.congr hq2_ev.symm
    have hp1 : 0 < qC C x := qC_pos hC hx.1
    have hp2 : 0 < qC C (x - h) := qC_pos hC hx.2
    have hpart1 : ContinuousAt (fun t => ((Real.sqrt (qC C t * qC C (t - h)) : ℝ) : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt.comp (Real.continuous_sqrt.continuousAt.comp (hq1_c.mul hq2_c))
    have hpart2 : ContinuousAt (fun t => Complex.exp (I * ((ξ * Real.log (qC C t / qC C (t - h)) : ℝ) : ℂ))) x :=
      Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul
          ((hq1_c.div hq2_c hp2.ne').log (div_pos hp1 hp2).ne'))))
    exact (hpart1.mul hpart2).continuousWithinAt
  exact hcont.aestronglyMeasurable hS

lemma overlap1D_integrable {C : ℝ} (hC : 0 < C) (h ξ : ℝ) :
    Integrable (overlap1D C h ξ) volume := by
  have hdom : Integrable (fun x : ℝ => (qC C x + qC C (x - h)) / 2) volume :=
    ((qC_integrable hC).add ((qC_integrable hC).comp_sub_right h)).div_const 2
  exact hdom.mono' (overlap1D_aestronglyMeasurable hC h ξ) (ae_of_all _ (norm_overlap1D_le hC h ξ))

/-- Key 1D identity: `∫ x, overlap1D C h ξ x = cosineAClosed (π * |h| / (2 * C)) ξ` for `|h| ≤ C`. -/
lemma integral_overlap1D {C h : ℝ} (hC : 0 < C) (hh : |h| ≤ C) (ξ : ℝ)
    (hcosA : ∀ {δ : ℝ}, 0 < δ → δ < Real.pi → ∀ ζ : ℝ, cosineA δ ζ = (cosineAClosed δ ζ : ℂ)) :
    ∫ x : ℝ, overlap1D C h ξ x = (cosineAClosed (Real.pi * |h| / (2 * C)) ξ : ℂ) := by
  suffices hpos_case : ∀ h' : ℝ, 0 ≤ h' → h' ≤ C →
      ∫ x : ℝ, overlap1D C h' ξ x = (cosineAClosed (Real.pi * h' / (2 * C)) ξ : ℂ) by
    rcases le_or_gt 0 h with hh0 | hh0
    · rw [abs_of_nonneg hh0]; exact hpos_case h hh0 (by rwa [abs_of_nonneg hh0] at hh)
    · have hnh : 0 ≤ -h := by linarith
      have hnhC : -h ≤ C := by rw [abs_of_neg hh0] at hh; exact hh
      have hint1 := overlap1D_integrable hC h ξ
      have hint2 : Integrable (fun x => overlap1D C h ξ (-x)) volume := hint1.comp_neg
      have h1 : (fun R : ℝ => ∫ x in (-R)..R, overlap1D C h ξ (-x)) = fun R => ∫ x in (-R)..R, overlap1D C h ξ x := by
        ext R; rw [intervalIntegral.integral_comp_neg]; simp
      have heq_neg : ∫ x : ℝ, overlap1D C h ξ (-x) = ∫ x : ℝ, overlap1D C h ξ x :=
        tendsto_nhds_unique
          (intervalIntegral_tendsto_integral hint2 tendsto_neg_atTop_atBot tendsto_id)
          (h1 ▸ intervalIntegral_tendsto_integral hint1 tendsto_neg_atTop_atBot tendsto_id)
      have hpt : (fun x : ℝ => overlap1D C h ξ (-x)) = overlap1D C (-h) ξ := by
        ext x
        simp only [overlap1D, abs_neg, qC_neg]
        have harg : -x - h = -(x - -h) := by ring
        rw [harg, abs_neg, qC_neg]
      rw [abs_of_neg hh0, ← heq_neg, hpt]
      exact hpos_case (-h) hnh hnhC
  intro h' hh0 hhC
  by_cases hh_zero : h' = 0
  · subst hh_zero
    have hpt : overlap1D C 0 ξ = fun x => ((qC C x : ℝ) : ℂ) := by
      ext x; simp only [overlap1D, sub_zero, and_self]
      by_cases hx : |x| < C
      · rw [if_pos hx]
        have hqp := qC_pos hC hx
        rw [div_self hqp.ne', Real.log_one, mul_zero, ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
          Real.sqrt_mul_self hqp.le]
      · rw [if_neg hx]; simp [qC, hx]
    rw [hpt]
    change ∫ x : ℝ, Complex.ofRealCLM (qC C x) = _
    rw [Complex.ofRealCLM.integral_comp_comm (qC_integrable hC), qC_integral hC]
    have hclosed0 : cosineAClosed (Real.pi * 0 / (2 * C)) ξ = 1 := by
      simp only [mul_zero, zero_div, cosineAClosed]
      split_ifs with hξ
      · simp
      · have hb : 0 < 2 * |ξ| := mul_pos two_pos (abs_pos.mpr hξ)
        have hsh : Real.sinh (Real.pi * (2 * |ξ|)) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hb)).ne'
        simp only [Real.cos_zero, Real.sin_zero, sub_zero, one_mul, mul_zero, zero_mul, add_zero,
          mul_comm (2 * |ξ|) Real.pi, div_self hsh]
    rw [hclosed0]; simp
  · have hh_pos : 0 < h' := lt_of_le_of_ne hh0 (Ne.symm hh_zero)
    set δ : ℝ := Real.pi * h' / (2 * C) with hδ_def
    have hδ0 : 0 < δ := by positivity
    have hδ_le : δ ≤ Real.pi / 2 := by
      rw [hδ_def, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.pi_pos]
    have hδ1 : δ < Real.pi := by linarith [Real.pi_pos]
    rw [← hcosA hδ0 hδ1 ξ]
    have hS : {x : ℝ | |x| < C ∧ |x - h'| < C} = Ioo (h' - C) C := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_Ioo, abs_lt]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨by linarith, h1.2⟩
      · intro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, ⟨by linarith, by linarith⟩⟩
    have hind : overlap1D C h' ξ = (Ioo (h' - C) C).indicator (overlap1D C h' ξ) := by
      ext x
      by_cases hx : x ∈ Ioo (h' - C) C
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        have hnot : ¬(|x| < C ∧ |x - h'| < C) := fun hc => hx (hS ▸ hc)
        simp [overlap1D, hnot]
    rw [hind, MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : h' - C ≤ C)]
    -- Change of variables x = (2 * C / π) * u + h' / 2
    set c : ℝ := 2 * C / Real.pi with hc_def
    have hc_pos : 0 < c := by positivity
    have hsub := intervalIntegral.integral_comp_mul_add (f := overlap1D C h' ξ)
      (a := -(Real.pi - δ) / 2) (b := (Real.pi - δ) / 2) hc_pos.ne' (h' / 2)
    have hlo : c * (-(Real.pi - δ) / 2) + h' / 2 = h' - C := by
      rw [hc_def, hδ_def]; field_simp [Real.pi_pos.ne', hC.ne']; ring
    have hhi : c * ((Real.pi - δ) / 2) + h' / 2 = C := by
      rw [hc_def, hδ_def]; field_simp [Real.pi_pos.ne', hC.ne']; ring
    rw [hlo, hhi] at hsub
    have hpull : ∫ x in (h' - C)..C, overlap1D C h' ξ x =
        ((c : ℝ) : ℂ) * ∫ u in (-(Real.pi - δ) / 2)..((Real.pi - δ) / 2),
          overlap1D C h' ξ (c * u + h' / 2) := by
      rw [hsub, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne',
        Complex.ofReal_one, one_mul]
    rw [hpull, ← intervalIntegral.integral_const_mul]
    unfold cosineA
    -- Pointwise equality on the open interval (-(π - δ)/2, (π - δ)/2)
    have hae : ∀ u ∈ Ioo (-(Real.pi - δ) / 2) ((Real.pi - δ) / 2),
        ((c : ℝ) : ℂ) * overlap1D C h' ξ (c * u + h' / 2) =
        (((2 / Real.pi) * (Real.cos (u + δ / 2) * Real.cos (u - δ / 2)) : ℝ) : ℂ) *
          Complex.exp (I * ((2 * ξ * Real.log (Real.cos (u + δ / 2) / Real.cos (u - δ / 2)) : ℝ) : ℂ)) := by
      intro u hu
      have harg1 : Real.pi * (c * u + h' / 2) / (2 * C) = u + δ / 2 := by
        rw [hc_def, hδ_def]; field_simp [Real.pi_pos.ne', hC.ne']
      have harg2 : Real.pi * (c * u + h' / 2 - h') / (2 * C) = u - δ / 2 := by
        rw [hc_def, hδ_def]; field_simp [Real.pi_pos.ne', hC.ne']; ring
      have hmem1 : |c * u + h' / 2| < C := by
        rw [abs_lt]; constructor
        · have : h' - C < c * u + h' / 2 := by
            rw [← hlo]; linarith [mul_lt_mul_of_pos_left hu.1 hc_pos]
          linarith
        · rw [← hhi]; linarith [mul_lt_mul_of_pos_left hu.2 hc_pos]
      have hmem2 : |c * u + h' / 2 - h'| < C := by
        rw [abs_lt]; constructor
        · have : h' - C < c * u + h' / 2 := by
            rw [← hlo]; linarith [mul_lt_mul_of_pos_left hu.1 hc_pos]
          linarith
        · have : c * u + h' / 2 < C := by
            rw [← hhi]; linarith [mul_lt_mul_of_pos_left hu.2 hc_pos]
          linarith
      have hcp : 0 < Real.cos (u + δ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hcm : 0 < Real.cos (u - δ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩
      simp only [overlap1D, hmem1, hmem2, and_self, ↓reduceIte, qC, harg1, harg2]
      have hsq : Real.sqrt (C⁻¹ * Real.cos (u + δ / 2) ^ 2 * (C⁻¹ * Real.cos (u - δ / 2) ^ 2)) =
          C⁻¹ * (Real.cos (u + δ / 2) * Real.cos (u - δ / 2)) := by
        have heq : C⁻¹ * Real.cos (u + δ / 2) ^ 2 * (C⁻¹ * Real.cos (u - δ / 2) ^ 2) =
            (C⁻¹ * (Real.cos (u + δ / 2) * Real.cos (u - δ / 2))) ^ 2 := by ring
        rw [heq, Real.sqrt_sq (by positivity)]
      have hlog : Real.log (C⁻¹ * Real.cos (u + δ / 2) ^ 2 / (C⁻¹ * Real.cos (u - δ / 2) ^ 2)) =
          2 * Real.log (Real.cos (u + δ / 2) / Real.cos (u - δ / 2)) := by
        rw [mul_div_mul_left _ _ (inv_ne_zero hC.ne'), ← div_pow, Real.log_pow]
        norm_num
      rw [hsq, hlog, ← mul_assoc, ← Complex.ofReal_mul]
      congr 1
      · congr 1; rw [hc_def]; field_simp [hC.ne', Real.pi_pos.ne']
      · congr 2; push_cast; ring
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hae

/-- Elementary scalar identity: `√(a * b) * exp(-|log (a / b)| / 2) = min a b` for `a, b > 0`. -/
lemma sqrt_mul_exp_neg_abs_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a * b) * Real.exp (-|Real.log (a / b)| / 2) = min a b := by
  rcases le_or_gt a b with hab | hab
  · rw [min_eq_left hab]
    have hlog_le : Real.log (a / b) ≤ 0 := Real.log_nonpos (div_pos ha hb).le ((div_le_one hb).mpr hab)
    rw [abs_of_nonpos hlog_le, neg_neg]
    have hhalf : Real.exp (Real.log (a / b) / 2) = Real.sqrt (a / b) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos ha hb)]; ring_nf
    rw [hhalf, ← Real.sqrt_mul (mul_nonneg ha.le hb.le)]
    have heq : a * b * (a / b) = a ^ 2 := by field_simp [hb.ne']
    rw [heq, Real.sqrt_sq ha.le]
  · rw [min_eq_right hab.le]
    have hlog_ge : 0 ≤ Real.log (a / b) := Real.log_nonneg ((one_le_div hb).mpr hab.le)
    rw [abs_of_nonneg hlog_ge]
    have hhalf : Real.exp (-Real.log (a / b) / 2) = Real.sqrt (b / a) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hb ha), Real.log_div hb.ne' ha.ne',
        Real.log_div ha.ne' hb.ne']; ring_nf
    rw [hhalf, ← Real.sqrt_mul (mul_nonneg ha.le hb.le)]
    have heq : a * b * (b / a) = b ^ 2 := by field_simp [ha.ne']
    rw [heq, Real.sqrt_sq hb.le]

/-- Proposition 2.6 (Gaussian comparison for the product-cosine density). -/
theorem prop_gaussian_comparison {d : ℕ} {C : ℝ} (hC : 0 < C)
    (h : Fin d → ℝ) (hh : ∀ i, |h i| ≤ C)
    (hcosA : ∀ {δ : ℝ}, 0 < δ → δ < Real.pi → ∀ ξ : ℝ, cosineA δ ξ = (cosineAClosed δ ξ : ℂ))
    (hcosLB : ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ Real.pi / 2 → ∀ ξ : ℝ,
      Real.exp (-(1 + 4 * ξ ^ 2) * δ ^ 2 / 2) ≤ cosineAClosed δ ξ)
    (hcauchy : ∀ L : ℝ, ∫ ξ : ℝ, Real.cos (ξ * L) / (ξ ^ 2 + 1 / 4) = 2 * Real.pi * Real.exp (-|L| / 2))
    (hgauss : ∀ {r : ℝ}, 0 ≤ r →
      (1 / (2 * Real.pi)) * ∫ ξ : ℝ, Real.exp (-(1 + 4 * ξ ^ 2) * r ^ 2 / 2) / (ξ ^ 2 + 1 / 4) =
        1 - (2 / Real.sqrt (2 * Real.pi)) * ∫ s in (0 : ℝ)..r, Real.exp (-s ^ 2 / 2)) :
    ∫ x : Fin d → ℝ, |pC C x - pC C (x - h)| ≤
      (4 / Real.sqrt (2 * Real.pi)) *
        ∫ s in (0 : ℝ)..(Real.pi * Real.sqrt (∑ i : Fin d, h i ^ 2) / (2 * C)), Real.exp (-s ^ 2 / 2) := by
  -- Step 1: Define the 2-variable complex kernel F (x, ξ)
  let F : (Fin d → ℝ) → ℝ → ℂ := fun x ξ =>
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ((∏ i : Fin d, overlap1D C (h i) ξ (x i)) / (((ξ ^ 2 + 1 / 4 : ℝ) : ℂ)))
  -- Step 2: Show uncurry F is integrable on (Fin d → ℝ) × ℝ
  have hdom_x : Integrable (fun x : Fin d → ℝ => ∏ i : Fin d, ((qC C (x i) + qC C (x i - h i)) / 2)) volume := by
    have hpi : (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) := rfl
    rw [hpi]
    exact Integrable.fintype_prod (f := fun i t => (qC C t + qC C (t - h i)) / 2)
      (fun i => ((qC_integrable hC).add ((qC_integrable hC).comp_sub_right (h i))).div_const 2)
  have hdom_xi : Integrable (fun ξ : ℝ => (1 / (2 * Real.pi)) * (1 / (ξ ^ 2 + 1 / 4))) volume := by
    have h1 := (integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).const_mul (4 : ℝ)
    have h2 : Integrable (fun ξ : ℝ => (1 : ℝ) / (ξ ^ 2 + 1 / 4)) volume := by
      convert h1 using 1; ext ξ; field_simp; ring
    exact h2.const_mul (1 / (2 * Real.pi))
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) := by
    -- Show measurability directly via Measurable (products, indicators, continuous functions)
    have hq_meas : Measurable (qC C) := by
      have heq : qC C = (Ioo (-C) C).indicator (fun x => C⁻¹ * Real.cos (Real.pi * x / (2 * C)) ^ 2) := by
        ext x; simp only [qC, Set.indicator_apply, Set.mem_Ioo, abs_lt]
      rw [heq]
      exact (continuous_const.mul ((Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).div_const _)).pow 2)).measurable.indicator measurableSet_Ioo
    have hov_meas : ∀ i : Fin d, Measurable (fun p : (Fin d → ℝ) × ℝ => overlap1D C (h i) p.2 (p.1 i)) := by
      intro i
      have hS : MeasurableSet {p : (Fin d → ℝ) × ℝ | |p.1 i| < C ∧ |p.1 i - h i| < C} :=
        (isOpen_lt (continuous_abs.comp ((continuous_apply i).comp continuous_fst)) continuous_const).inter
          (isOpen_lt (continuous_abs.comp (((continuous_apply i).comp continuous_fst).sub continuous_const))
            continuous_const) |>.measurableSet
      have heq : (fun p : (Fin d → ℝ) × ℝ => overlap1D C (h i) p.2 (p.1 i)) =
          {p : (Fin d → ℝ) × ℝ | |p.1 i| < C ∧ |p.1 i - h i| < C}.indicator
            (fun p => ((Real.sqrt (qC C (p.1 i) * qC C (p.1 i - h i)) : ℝ) : ℂ) *
              Complex.exp (I * ((p.2 * Real.log (qC C (p.1 i) / qC C (p.1 i - h i)) : ℝ) : ℂ))) := by
        ext p; simp [overlap1D, Set.indicator_apply]
      rw [heq]
      refine Measurable.indicator ?_ hS
      have hm1 : Measurable (fun p : (Fin d → ℝ) × ℝ => qC C (p.1 i)) :=
        hq_meas.comp ((measurable_pi_apply i).comp measurable_fst)
      have hm2 : Measurable (fun p : (Fin d → ℝ) × ℝ => qC C (p.1 i - h i)) :=
        hq_meas.comp (((measurable_pi_apply i).comp measurable_fst).sub measurable_const)
      refine (Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp (hm1.mul hm2))).mul ?_
      exact Complex.measurable_exp.comp (measurable_const.mul
        (Complex.measurable_ofReal.comp (measurable_snd.mul (Real.measurable_log.comp (hm1.div hm2)))))
    have hprod_meas : Measurable (fun p : (Fin d → ℝ) × ℝ => ∏ i : Fin d, overlap1D C (h i) p.2 (p.1 i)) :=
      Finset.measurable_prod Finset.univ fun i _ => hov_meas i
    have hden_meas : Measurable (fun p : (Fin d → ℝ) × ℝ => (((p.2 ^ 2 + 1 / 4 : ℝ) : ℂ))) :=
      Complex.measurable_ofReal.comp ((measurable_snd.pow_const 2).add measurable_const)
    exact (measurable_const.mul (hprod_meas.div hden_meas)).aestronglyMeasurable
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (MeasureTheory.Integrable.mul_prod hdom_x hdom_xi).mono' hF_meas (ae_of_all _ fun ⟨x, ξ⟩ => ?_)
    simp only [Function.uncurry, F, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_one, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
      abs_of_pos (by positivity : 0 < ξ ^ 2 + 1 / 4), norm_prod]
    have hprod_le : ∏ i : Fin d, ‖overlap1D C (h i) ξ (x i)‖ ≤
        ∏ i : Fin d, ((qC C (x i) + qC C (x i - h i)) / 2) :=
      Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => norm_overlap1D_le hC (h i) ξ (x i))
    have hxi_pos : 0 < (1 / (2 * Real.pi)) * (1 / (ξ ^ 2 + 1 / 4)) := by positivity
    calc (1 / (2 * Real.pi)) * ((∏ i : Fin d, ‖overlap1D C (h i) ξ (x i)‖) / (ξ ^ 2 + 1 / 4))
        = (∏ i : Fin d, ‖overlap1D C (h i) ξ (x i)‖) * ((1 / (2 * Real.pi)) * (1 / (ξ ^ 2 + 1 / 4))) := by ring
      _ ≤ (∏ i : Fin d, ((qC C (x i) + qC C (x i - h i)) / 2)) *
          ((1 / (2 * Real.pi)) * (1 / (ξ ^ 2 + 1 / 4))) :=
        mul_le_mul_of_nonneg_right hprod_le hxi_pos.le
  -- Step 3: For each x, ∫ ξ, (F x ξ).re = min (pC C x) (pC C (x - h))
  have hinner_x : ∀ x : Fin d → ℝ, (∫ ξ : ℝ, F x ξ).re = min (pC C x) (pC C (x - h)) := by
    intro x
    by_cases hall : ∀ i : Fin d, |x i| < C ∧ |x i - h i| < C
    · have hp1 : 0 < pC C x := Finset.prod_pos fun i _ => qC_pos hC (hall i).1
      have hp2 : 0 < pC C (x - h) := Finset.prod_pos fun i _ => qC_pos hC (hall i).2
      have hprod_eq : ∀ ξ : ℝ, ∏ i : Fin d, overlap1D C (h i) ξ (x i) =
          ((Real.sqrt (pC C x * pC C (x - h)) : ℝ) : ℂ) *
            Complex.exp (I * ((ξ * Real.log (pC C x / pC C (x - h)) : ℝ) : ℂ)) := by
        intro ξ
        have hpt : ∀ i : Fin d, overlap1D C (h i) ξ (x i) =
            ((Real.sqrt (qC C (x i) * qC C (x i - h i)) : ℝ) : ℂ) *
              Complex.exp (I * ((ξ * Real.log (qC C (x i) / qC C (x i - h i)) : ℝ) : ℂ)) :=
          fun i => by simp [overlap1D, hall i]
        simp_rw [hpt, Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Complex.exp_sum]
        congr 1
        · congr 1
          have hsq_p : ∏ i : Fin d, Real.sqrt (qC C (x i) * qC C (x i - h i)) =
              Real.sqrt (∏ i : Fin d, (qC C (x i) * qC C (x i - h i))) := by
            apply (sq_eq_sq₀ (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
            rw [← Finset.prod_pow, Real.sq_sqrt (Finset.prod_nonneg fun i _ =>
              mul_nonneg (qC_nonneg hC _) (qC_nonneg hC _))]
            exact Finset.prod_congr rfl fun i _ => Real.sq_sqrt (mul_nonneg (qC_nonneg hC _) (qC_nonneg hC _))
          rw [hsq_p, Finset.prod_mul_distrib]; rfl
        · congr 1
          rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← Finset.mul_sum]
          have hlog_p : ∑ i : Fin d, Real.log (qC C (x i) / qC C (x i - h i)) =
              Real.log (pC C x / pC C (x - h)) := by
            rw [← Real.log_prod (fun i _ => (div_pos (qC_pos hC (hall i).1) (qC_pos hC (hall i).2)).ne'),
              Finset.prod_div_distrib]; rfl
          rw [hlog_p]
      have hFx_int : Integrable (fun ξ : ℝ => F x ξ) volume := by
        refine (hdom_xi.const_mul (Real.sqrt (pC C x * pC C (x - h)))).mono' ?_ (ae_of_all _ fun ξ => ?_)
        · have heq : (fun ξ : ℝ => F x ξ) = fun ξ =>
              ((1 / (2 * Real.pi) : ℝ) : ℂ) *
                ((((Real.sqrt (pC C x * pC C (x - h)) : ℝ) : ℂ) *
                  Complex.exp (I * ((ξ * Real.log (pC C x / pC C (x - h)) : ℝ) : ℂ))) /
                  (((ξ ^ 2 + 1 / 4 : ℝ) : ℂ))) := by ext ξ; simp only [F, hprod_eq]
          rw [heq]
          refine Continuous.aestronglyMeasurable ?_
          refine continuous_const.mul ((continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))))).div
            (Complex.continuous_ofReal.comp ((continuous_id.pow 2).add continuous_const))
            (fun ξ => by exact_mod_cast (ne_of_gt (by positivity : (0 : ℝ) < ξ ^ 2 + 1 / 4))))
        · simp only [F, hprod_eq, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos, abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_pos (by positivity : 0 < ξ ^ 2 + 1 / 4)]
          have hexp : ‖Complex.exp (I * ((ξ * Real.log (pC C x / pC C (x - h)) : ℝ) : ℂ))‖ = 1 := by
            rw [Complex.norm_exp]; simp [Complex.mul_re]
          rw [hexp, mul_one]; norm_num; ring_nf; exact le_rfl
      rw [show (∫ ξ : ℝ, F x ξ).re = ∫ ξ : ℝ, (F x ξ).re from (Complex.reCLM.integral_comp_comm hFx_int).symm]
      have hre_pt : ∀ ξ : ℝ, (F x ξ).re = (Real.sqrt (pC C x * pC C (x - h)) * (1 / (2 * Real.pi))) *
          (Real.cos (ξ * Real.log (pC C x / pC C (x - h))) / (ξ ^ 2 + 1 / 4)) := by
        intro ξ
        simp only [F, hprod_eq]
        have harg : I * ((ξ * Real.log (pC C x / pC C (x - h)) : ℝ) : ℂ) =
            ((ξ * Real.log (pC C x / pC C (x - h)) : ℝ) : ℂ) * I := by ring
        rw [harg, mul_div_assoc, ← mul_assoc, ← Complex.ofReal_mul]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofReal_re,
          Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
        ring
      simp_rw [hre_pt]
      rw [MeasureTheory.integral_const_mul, hcauchy (Real.log (pC C x / pC C (x - h)))]
      have hcancel : Real.sqrt (pC C x * pC C (x - h)) * (1 / (2 * Real.pi)) *
          (2 * Real.pi * Real.exp (-|Real.log (pC C x / pC C (x - h))| / 2)) =
          Real.sqrt (pC C x * pC C (x - h)) * Real.exp (-|Real.log (pC C x / pC C (x - h))| / 2) := by
        field_simp [Real.pi_pos.ne']
      rw [hcancel, sqrt_mul_exp_neg_abs_log_div hp1 hp2]
    · push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      have hF0 : ∀ ξ : ℝ, F x ξ = 0 := by
        intro ξ
        have hov0 : overlap1D C (h i₀) ξ (x i₀) = 0 := by
          unfold overlap1D; rw [if_neg (fun hc => not_le.mpr hc.2 (hi₀ hc.1))]
        have hp0 : ∏ i : Fin d, overlap1D C (h i) ξ (x i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) hov0
        simp [F, hp0]
      have hmin0 : min (pC C x) (pC C (x - h)) = 0 := by
        by_cases h1 : |x i₀| < C
        · have h2 : ¬|x i₀ - h i₀| < C := not_lt.mpr (hi₀ h1)
          have hq0 : qC C (x i₀ - h i₀) = 0 := by simp [qC, h2]
          have hp0 : pC C (x - h) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) (by simpa using hq0)
          rw [hp0, min_eq_right (pC_nonneg hC x)]
        · have hq0 : qC C (x i₀) = 0 := by simp [qC, h1]
          have hp0 : pC C x = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hq0
          rw [hp0, min_eq_left (pC_nonneg hC (x - h))]
      simp [hF0, hmin0]
  -- Step 4: Swap order of integration via Fubini
  have hFubini : ∫ x : Fin d → ℝ, ∫ ξ : ℝ, F x ξ = ∫ ξ : ℝ, ∫ x : Fin d → ℝ, F x ξ :=
    MeasureTheory.integral_integral_swap hF_int
  have hLHS_eq : ∫ x : Fin d → ℝ, min (pC C x) (pC C (x - h)) = (∫ x : Fin d → ℝ, ∫ ξ : ℝ, F x ξ).re := by
    have hint_outer : Integrable (fun x : Fin d → ℝ => ∫ ξ : ℝ, F x ξ) volume := hF_int.integral_prod_left
    rw [show (∫ x : Fin d → ℝ, ∫ ξ : ℝ, F x ξ).re = ∫ x : Fin d → ℝ, (∫ ξ : ℝ, F x ξ).re from
      (Complex.reCLM.integral_comp_comm hint_outer).symm]
    exact MeasureTheory.integral_congr_ae (ae_of_all _ fun x => (hinner_x x).symm)
  -- Step 5: Evaluate inner x-integral for each ξ via product factorization
  have hinner_xi : ∀ ξ : ℝ, ∫ x : Fin d → ℝ, F x ξ =
      (((1 / (2 * Real.pi)) * ((∏ i : Fin d, cosineAClosed (Real.pi * |h i| / (2 * C)) ξ) / (ξ ^ 2 + 1 / 4)) : ℝ) : ℂ) := by
    intro ξ
    simp only [F]
    have hpull : (fun x : Fin d → ℝ => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ((∏ i : Fin d, overlap1D C (h i) ξ (x i)) / (((ξ ^ 2 + 1 / 4 : ℝ) : ℂ)))) =
        fun x => (((1 / (2 * Real.pi) / (ξ ^ 2 + 1 / 4) : ℝ) : ℂ)) *
          ∏ i : Fin d, overlap1D C (h i) ξ (x i) := by
      ext x; push_cast; ring
    rw [hpull, MeasureTheory.integral_const_mul]
    have hpi : (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) := rfl
    rw [hpi, MeasureTheory.integral_fintype_prod_eq_prod]
    have hfac : ∀ i : Fin d, ∫ t : ℝ, overlap1D C (h i) ξ t = (cosineAClosed (Real.pi * |h i| / (2 * C)) ξ : ℂ) :=
      fun i => integral_overlap1D hC (hh i) ξ hcosA
    simp_rw [hfac, ← Complex.ofReal_prod, ← Complex.ofReal_mul]
    congr 1; ring
  have hRHS_eq : (∫ ξ : ℝ, ∫ x : Fin d → ℝ, F x ξ).re =
      (1 / (2 * Real.pi)) * ∫ ξ : ℝ, (∏ i : Fin d, cosineAClosed (Real.pi * |h i| / (2 * C)) ξ) / (ξ ^ 2 + 1 / 4) := by
    rw [show (∫ ξ : ℝ, ∫ x : Fin d → ℝ, F x ξ).re = ∫ ξ : ℝ, (∫ x : Fin d → ℝ, F x ξ).re from
      (Complex.reCLM.integral_comp_comm hF_int.integral_prod_right).symm]
    simp_rw [hinner_xi, Complex.ofReal_re]
    exact MeasureTheory.integral_const_mul _ _
  -- Step 6: Apply Lemma 2.7 lower bound pointwise in ξ
  set r : ℝ := Real.pi * Real.sqrt (∑ i : Fin d, h i ^ 2) / (2 * C) with hr_def
  have hr_nn : 0 ≤ r := by positivity
  have hr_sq : ∑ i : Fin d, (Real.pi * |h i| / (2 * C)) ^ 2 = r ^ 2 := by
    have h1 : ∀ i : Fin d, (Real.pi * |h i| / (2 * C)) ^ 2 = (Real.pi / (2 * C)) ^ 2 * h i ^ 2 := by
      intro i; rw [mul_div_right_comm, mul_pow, sq_abs]
    simp_rw [h1, ← Finset.mul_sum]
    rw [hr_def, mul_div_right_comm, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  have hprod_ge : ∀ ξ : ℝ, Real.exp (-(1 + 4 * ξ ^ 2) * r ^ 2 / 2) ≤
      ∏ i : Fin d, cosineAClosed (Real.pi * |h i| / (2 * C)) ξ := by
    intro ξ
    have hle_i : ∀ i : Fin d, Real.exp (-(1 + 4 * ξ ^ 2) * (Real.pi * |h i| / (2 * C)) ^ 2 / 2) ≤
        cosineAClosed (Real.pi * |h i| / (2 * C)) ξ := by
      intro i
      refine hcosLB (by positivity) ?_ ξ
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [hh i, Real.pi_pos]
    have hprod_exp : Real.exp (-(1 + 4 * ξ ^ 2) * r ^ 2 / 2) =
        ∏ i : Fin d, Real.exp (-(1 + 4 * ξ ^ 2) * (Real.pi * |h i| / (2 * C)) ^ 2 / 2) := by
      rw [← Real.exp_sum, ← hr_sq]
      congr 1
      rw [Finset.mul_sum, Finset.sum_div]
    rw [hprod_exp]
    exact Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) (fun i _ => hle_i i)
  have hint_RHS_real : Integrable (fun ξ : ℝ =>
      (∏ i : Fin d, cosineAClosed (Real.pi * |h i| / (2 * C)) ξ) / (ξ ^ 2 + 1 / 4)) volume := by
    have hint_C : Integrable (fun ξ : ℝ => ∫ x : Fin d → ℝ, F x ξ) volume := hF_int.integral_prod_right
    have hint_re : Integrable (fun ξ : ℝ => (∫ x : Fin d → ℝ, F x ξ).re) volume :=
      Complex.reCLM.integrable_comp hint_C
    have heq : (fun ξ : ℝ => (∫ x : Fin d → ℝ, F x ξ).re) = fun ξ =>
        (1 / (2 * Real.pi)) * ((∏ i : Fin d, cosineAClosed (Real.pi * |h i| / (2 * C)) ξ) / (ξ ^ 2 + 1 / 4)) := by
      ext ξ; rw [hinner_xi ξ, Complex.ofReal_re]
    rw [heq] at hint_re
    convert hint_re.const_mul (2 * Real.pi) using 1
    ext ξ; field_simp [Real.pi_pos.ne']
  have hint_exp : Integrable (fun ξ : ℝ => Real.exp (-(1 + 4 * ξ ^ 2) * r ^ 2 / 2) / (ξ ^ 2 + 1 / 4)) volume := by
    have h1 := (integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).const_mul (4 : ℝ)
    have hdom : Integrable (fun ξ : ℝ => (1 : ℝ) / (ξ ^ 2 + 1 / 4)) volume := by
      convert h1 using 1; ext ξ; field_simp; ring
    refine hdom.mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun ξ => ?_)
    · exact (Real.continuous_exp.comp (((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).neg.mul
        continuous_const).div_const 2)).div ((continuous_id.pow 2).add continuous_const)
        (fun ξ => ne_of_gt (by positivity))
    · have hpos : 0 < ξ ^ 2 + 1 / 4 := by positivity
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hpos)]
      exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ, sq_nonneg r])) hpos.le
  have hmin_ge : 1 - (2 / Real.sqrt (2 * Real.pi)) * ∫ s in (0 : ℝ)..r, Real.exp (-s ^ 2 / 2) ≤
      ∫ x : Fin d → ℝ, min (pC C x) (pC C (x - h)) := by
    rw [hLHS_eq, hFubini, hRHS_eq, ← hgauss hr_nn]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact MeasureTheory.integral_mono hint_exp hint_RHS_real (fun ξ =>
      div_le_div_of_nonneg_right (hprod_ge ξ) (by positivity))
  -- Step 7: Convert ∫ min to ∫ |p - p(· - h)| via |a - b| = a + b - 2 * min a b
  have hp_shift_int : Integrable (fun x : Fin d → ℝ => pC C (x - h)) volume :=
    (pC_integrable hC).comp_sub_right h
  have hp_shift_val : ∫ x : Fin d → ℝ, pC C (x - h) = 1 := by
    rw [MeasureTheory.integral_sub_right_eq_self (pC C) h, pC_integral hC]
  have hmin_int : Integrable (fun x : Fin d → ℝ => min (pC C x) (pC C (x - h))) volume :=
    (pC_integrable hC).inf hp_shift_int
  have hadd_int : Integrable (fun x : Fin d → ℝ => pC C x + pC C (x - h)) volume :=
    (pC_integrable hC).add hp_shift_int
  have h2min_int : Integrable (fun x : Fin d → ℝ => 2 * min (pC C x) (pC C (x - h))) volume :=
    hmin_int.const_mul 2
  have habs_eq : (fun x : Fin d → ℝ => |pC C x - pC C (x - h)|) =
      fun x => (pC C x + pC C (x - h)) - 2 * min (pC C x) (pC C (x - h)) := by
    ext x
    rcases le_or_gt (pC C x) (pC C (x - h)) with hle | hgt
    · rw [min_eq_left hle, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right hgt.le, abs_of_pos (by linarith)]; ring
  rw [habs_eq, MeasureTheory.integral_sub hadd_int h2min_int,
    MeasureTheory.integral_add (pC_integrable hC) hp_shift_int, MeasureTheory.integral_const_mul,
    pC_integral hC, hp_shift_val]
  have h4 : (4 / Real.sqrt (2 * Real.pi)) * ∫ s in (0 : ℝ)..r, Real.exp (-s ^ 2 / 2) =
      2 * ((2 / Real.sqrt (2 * Real.pi)) * ∫ s in (0 : ℝ)..r, Real.exp (-s ^ 2 / 2)) := by ring
  linarith [hmin_ge, h4]

end KomlosPart2C

end Section_Part2C

section Section_Part4

open MeasureTheory Real Set Filter Topology

namespace KomlosPart4

/-- Barycenter of a measurable set `C` under measure `ν`. -/
noncomputable def barycenter {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) (C : Set E) : E :=
  (ν.real C)⁻¹ • ∫ y in C, y ∂ν

/-- Integrated translation loss `D_C(u) = (1 / (12 ν(C))) ∫_0^6 (6 - t) ν(C △ (C - t u)) dt`. -/
noncomputable def shiftLoss {E : Type} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] (ν : Measure E) (C : Set E) (u : E) : ℝ :=
  (1 / (12 * ν.real C)) *
    ∫ t in (0 : ℝ)..6, (6 - t) * ν.real (symmDiff C ((fun y => y + t • u) ⁻¹' C))

/-- Base case (`m = 0`) of Lemma 2.5: the barycenter of a nonempty open convex set of finite positive mass lies in `C`. -/
lemma barycenter_mem_of_open_convex {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) (C : Set E)
    (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
    (hν_pos : 0 < ν C) (hν_fin : ν C ≠ ⊤)
    (hInt : IntegrableOn id C ν) :
    barycenter ν C ∈ C := by
  by_contra hnot
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hC_conv hC_open hnot
  have hν_real_pos : 0 < ν.real C := ENNReal.toReal_pos hν_pos.ne' hν_fin
  -- Compute f (barycenter ν C) = (ν.real C)⁻¹ * ∫ y in C, f y ∂ν
  have hf_bary : f (barycenter ν C) = (ν.real C)⁻¹ * ∫ y in C, f y ∂ν := by
    simp only [barycenter, map_smul, smul_eq_mul]
    congr 1
    exact (f.integral_comp_comm hInt).symm
  -- Show ∫ y in C, (f y - f (barycenter ν C)) ∂ν > 0
  have hInt_f : IntegrableOn f C ν := f.integrable_comp hInt
  have hInt_c : IntegrableOn (fun _ : E => f (barycenter ν C)) C ν :=
    integrableOn_const (hs := hν_fin)
  have hInt_diff : IntegrableOn (fun y : E => f y - f (barycenter ν C)) C ν :=
    hInt_f.sub hInt_c
  have hdiff_pos : 0 < ∫ y in C, (f y - f (barycenter ν C)) ∂ν := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hInt_diff]
    · have hsub : C ⊆ Function.support (fun y : E => f y - f (barycenter ν C)) ∩ C := by
        intro y hy
        exact ⟨sub_ne_zero.mpr (hf y hy).ne', hy⟩
      exact lt_of_lt_of_le hν_pos (measure_mono hsub)
    · filter_upwards [ae_restrict_mem hC_open.measurableSet] with y hy
      exact sub_nonneg.mpr (hf y hy).le
  have hsub_val : ∫ y in C, (f y - f (barycenter ν C)) ∂ν =
      (∫ y in C, f y ∂ν) - ν.real C * f (barycenter ν C) := by
    rw [integral_sub hInt_f hInt_c, setIntegral_const, smul_eq_mul]
  rw [hsub_val, hf_bary, mul_inv_cancel_left₀ hν_real_pos.ne', sub_self] at hdiff_pos
  exact lt_irrefl 0 hdiff_pos

/-- Elementary 1D fact: any convex subset `J ⊆ (-3, 3)` with `volume J > 2` contains `-1` or `1`. -/
lemma mem_neg_one_or_one_of_convex_measure_gt_two {J : Set ℝ}
    (hJ_sub : J ⊆ Ioo (-3 : ℝ) 3) (hJ_conv : Convex ℝ J) (hJ_gt : (2 : ENNReal) < volume J) :
    (-1 : ℝ) ∈ J ∨ (1 : ℝ) ∈ J := by
  by_contra h
  push Not at h
  rcases h with ⟨hneg, hpos⟩
  -- J cannot meet two of (-3, -1), (-1, 1), (1, 3)
  have hsub : J ⊆ Ioo (-3 : ℝ) (-1) ∨ J ⊆ Ioo (-1 : ℝ) 1 ∨ J ⊆ Ioo (1 : ℝ) 3 := by
    by_cases hA : ∃ x ∈ J, x < -1
    · left
      rcases hA with ⟨x₀, hx₀, hx₀_lt⟩
      intro x hx
      have h1 : -3 < x := (hJ_sub hx).1
      have h2 : x < -1 := by
        by_contra hge; push Not at hge
        have hgt : -1 < x := lt_of_le_of_ne hge (fun hc => hneg (hc ▸ hx))
        have hmem : (-1 : ℝ) ∈ Icc x₀ x := ⟨hx₀_lt.le, hgt.le⟩
        exact hneg (hJ_conv.ordConnected.out hx₀ hx hmem)
      exact ⟨h1, h2⟩
    · by_cases hB : ∃ x ∈ J, x < 1
      · right; left
        rcases hB with ⟨x₀, hx₀, hx₀_lt⟩
        intro x hx
        have hge1 : -1 ≤ x := by by_contra hlt; push Not at hlt; exact hA ⟨x, hx, hlt⟩
        have hgt1 : -1 < x := lt_of_le_of_ne hge1 (fun hc => hneg (hc ▸ hx))
        have hlt2 : x < 1 := by
          by_contra hge; push Not at hge
          have hgt : 1 < x := lt_of_le_of_ne hge (fun hc => hpos (hc ▸ hx))
          have hmem : (1 : ℝ) ∈ Icc x₀ x := ⟨hx₀_lt.le, hgt.le⟩
          exact hpos (hJ_conv.ordConnected.out hx₀ hx hmem)
        exact ⟨hgt1, hlt2⟩
      · right; right
        intro x hx
        have hge1 : 1 ≤ x := by by_contra hlt; push Not at hlt; exact hB ⟨x, hx, hlt⟩
        have hgt1 : 1 < x := lt_of_le_of_ne hge1 (fun hc => hpos (hc ▸ hx))
        exact ⟨hgt1, (hJ_sub hx).2⟩
  have hle2 : volume J ≤ 2 := by
    rcases hsub with hs | hs | hs
    · calc volume J ≤ volume (Ioo (-3 : ℝ) (-1)) := measure_mono hs
        _ = ENNReal.ofReal ((-1) - (-3)) := Real.volume_Ioo
        _ = 2 := by norm_num
    · calc volume J ≤ volume (Ioo (-1 : ℝ) 1) := measure_mono hs
        _ = ENNReal.ofReal (1 - (-1)) := Real.volume_Ioo
        _ = 2 := by norm_num
    · calc volume J ≤ volume (Ioo (1 : ℝ) 3) := measure_mono hs
        _ = ENNReal.ofReal (3 - 1) := Real.volume_Ioo
        _ = 2 := by norm_num
  exact not_le_of_gt hJ_gt hle2

/-- Key 1D Tonelli identity on `(-3, 3)²` for even measurable `g : ℝ → ENNReal`:
`∫⁻ s₁ in (-3, 3), ∫⁻ s₂ in (-3, 3), g (s₂ - s₁) = 2 * ∫⁻ t in (0, 6), ENNReal.ofReal (6 - t) * g t`. -/
lemma lintegral_square_sub_even {g : ℝ → ENNReal} (hg_meas : Measurable g)
    (hg_even : ∀ r : ℝ, g (-r) = g r) :
    ∫⁻ s₁ in Ioo (-3 : ℝ) 3, ∫⁻ s₂ in Ioo (-3 : ℝ) 3, g (s₂ - s₁) =
      2 * ∫⁻ t in Ioo (0 : ℝ) 6, ENNReal.ofReal (6 - t) * g t := by
  -- Step 1: Split inner integral at s₁ into Ioo (-3) s₁ and Ioo s₁ 3 (point {s₁} has measure 0)
  have hsplit : ∀ s₁ ∈ Ioo (-3 : ℝ) 3,
      ∫⁻ s₂ in Ioo (-3 : ℝ) 3, g (s₂ - s₁) =
        (∫⁻ s₂ in Ioo (-3 : ℝ) s₁, g (s₂ - s₁)) + (∫⁻ s₂ in Ioo s₁ 3, g (s₂ - s₁)) := by
    intro s₁ hs₁
    have hdisj : Disjoint (Ioo (-3 : ℝ) s₁) (Ioo s₁ 3) :=
      Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_gt h1.2 h2.1
    have hunion : Ioo (-3 : ℝ) 3 = (Ioo (-3 : ℝ) s₁ ∪ Ioo s₁ 3) ∪ {s₁} := by
      ext x
      simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · intro hx
        rcases lt_trichotomy x s₁ with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨hx.1, hlt⟩)
        · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨hgt, hx.2⟩)
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl)
        · exact ⟨h1, h2.trans hs₁.2⟩
        · exact ⟨hs₁.1.trans h1, h2⟩
        · exact hs₁
    have hdisj_pt : Disjoint (Ioo (-3 : ℝ) s₁ ∪ Ioo s₁ 3) {s₁} :=
      Set.disjoint_singleton_right.mpr (by rintro (h | h); exact h.2.ne rfl; exact h.1.ne' rfl)
    rw [hunion, lintegral_union (measurableSet_singleton s₁) hdisj_pt,
      setLIntegral_measure_zero ({s₁} : Set ℝ) _ (measure_singleton s₁), add_zero,
      lintegral_union measurableSet_Ioo hdisj]
  rw [setLIntegral_congr_fun measurableSet_Ioo hsplit,
    lintegral_add_left (by
      -- measurability of s₁ ↦ ∫⁻ s₂ in Ioo (-3) s₁, g (s₂ - s₁)
      have hm : Measurable (fun p : ℝ × ℝ => (Ioo (-3 : ℝ) p.1).indicator (fun s₂ => g (s₂ - p.1)) p.2) := by
        have hS : MeasurableSet {p : ℝ × ℝ | -3 < p.2 ∧ p.2 < p.1} :=
          (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_fst) |>.measurableSet
        have heq : (fun p : ℝ × ℝ => (Ioo (-3 : ℝ) p.1).indicator (fun s₂ => g (s₂ - p.1)) p.2) =
            {p : ℝ × ℝ | -3 < p.2 ∧ p.2 < p.1}.indicator (fun p => g (p.2 - p.1)) := by
          ext ⟨s₁, s₂⟩; simp [Set.indicator_apply]
        rw [heq]
        exact (hg_meas.comp (measurable_snd.sub measurable_fst)).indicator hS
      have heq_f : (fun s₁ : ℝ => ∫⁻ s₂ in Ioo (-3 : ℝ) s₁, g (s₂ - s₁)) =
          fun s₁ => ∫⁻ s₂, (Ioo (-3 : ℝ) s₁).indicator (fun s₂ => g (s₂ - s₁)) s₂ := by
        ext s₁; rw [lintegral_indicator measurableSet_Ioo]
      rw [heq_f]
      exact hm.lintegral_prod_right')]
  -- Step 2: Show the two triangles have equal integral (via Tonelli swap + hg_even)
  have htri_eq : ∫⁻ s₁ in Ioo (-3 : ℝ) 3, ∫⁻ s₂ in Ioo (-3 : ℝ) s₁, g (s₂ - s₁) =
      ∫⁻ s₁ in Ioo (-3 : ℝ) 3, ∫⁻ s₂ in Ioo s₁ 3, g (s₂ - s₁) := by
    let F : ℝ × ℝ → ENNReal :=
      {p : ℝ × ℝ | p.1 ∈ Ioo (-3 : ℝ) 3 ∧ p.2 ∈ Ioo (-3 : ℝ) 3 ∧ p.2 < p.1}.indicator
        (fun p => g (p.2 - p.1))
    have hS : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioo (-3 : ℝ) 3 ∧ p.2 ∈ Ioo (-3 : ℝ) 3 ∧ p.2 < p.1} := by
      have heq : {p : ℝ × ℝ | p.1 ∈ Ioo (-3 : ℝ) 3 ∧ p.2 ∈ Ioo (-3 : ℝ) 3 ∧ p.2 < p.1} =
          (Prod.fst ⁻¹' Ioo (-3 : ℝ) 3) ∩ ((Prod.snd ⁻¹' Ioo (-3 : ℝ) 3) ∩ {p : ℝ × ℝ | p.2 < p.1}) := by
        ext p; simp [and_assoc]
      rw [heq]
      exact (measurableSet_Ioo.preimage measurable_fst).inter
        ((measurableSet_Ioo.preimage measurable_snd).inter (isOpen_lt continuous_snd continuous_fst).measurableSet)
    have hF_meas : Measurable F := (hg_meas.comp (measurable_snd.sub measurable_fst)).indicator hS
    have hL : ∫⁻ s₁ in Ioo (-3 : ℝ) 3, ∫⁻ s₂ in Ioo (-3 : ℝ) s₁, g (s₂ - s₁) =
        ∫⁻ s₁, ∫⁻ s₂, F (s₁, s₂) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      congr 1; ext s₁
      by_cases h1 : s₁ ∈ Ioo (-3 : ℝ) 3
      · rw [Set.indicator_of_mem h1, ← lintegral_indicator measurableSet_Ioo]
        congr 1; ext s₂
        simp only [F, Set.indicator_apply, Set.mem_Ioo]
        by_cases h2 : -3 < s₂ ∧ s₂ < s₁
        · have h2' : -3 < s₂ ∧ s₂ < 3 := ⟨h2.1, h2.2.trans h1.2⟩
          rw [if_pos h2, if_pos ⟨h1, h2', h2.2⟩]
        · rw [if_neg h2, if_neg (fun hc => h2 ⟨hc.2.1.1, hc.2.2⟩)]
      · rw [Set.indicator_of_notMem h1]
        have h0 : ∀ s₂, F (s₁, s₂) = 0 := fun s₂ => Set.indicator_of_notMem (fun hc => h1 hc.1) _
        simp [h0]
    have hR : ∫⁻ s₂, ∫⁻ s₁, F (s₁, s₂) =
        ∫⁻ s₂ in Ioo (-3 : ℝ) 3, ∫⁻ s₁ in Ioo s₂ 3, g (s₁ - s₂) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      congr 1; ext s₂
      by_cases h2 : s₂ ∈ Ioo (-3 : ℝ) 3
      · rw [Set.indicator_of_mem h2, ← lintegral_indicator measurableSet_Ioo]
        congr 1; ext s₁
        simp only [F, Set.indicator_apply, Set.mem_Ioo]
        by_cases h1 : s₂ < s₁ ∧ s₁ < 3
        · have h1' : -3 < s₁ ∧ s₁ < 3 := ⟨h2.1.trans h1.1, h1.2⟩
          rw [if_pos ⟨h1', h2, h1.1⟩, if_pos h1]
          rw [← hg_even (s₁ - s₂)]; congr 1; ring
        · rw [if_neg (fun hc => h1 ⟨hc.2.2, hc.1.2⟩), if_neg h1]
      · rw [Set.indicator_of_notMem h2]
        have h0 : ∀ s₁, F (s₁, s₂) = 0 := fun s₁ => Set.indicator_of_notMem (fun hc => h2 hc.2.1) _
        simp [h0]
    rw [hL, lintegral_lintegral_swap (f := fun s₁ s₂ => F (s₁, s₂)) hF_meas.aemeasurable, hR]
  rw [htri_eq, ← two_mul]
  congr 1
  -- Step 3: Evaluate ∫⁻ s₁ in (-3, 3), ∫⁻ s₂ in (s₁, 3), g (s₂ - s₁) = ∫⁻ t in (0, 6), ofReal (6 - t) * g t
  have hshift : ∀ s₁ : ℝ, ∫⁻ s₂ in Ioo s₁ 3, g (s₂ - s₁) = ∫⁻ t in Ioo (0 : ℝ) (3 - s₁), g t := by
    intro s₁
    have h1 := lintegral_add_right_eq_self (μ := volume) (fun t => (Ioo (0 : ℝ) (3 - s₁)).indicator g t) (-s₁)
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, ← h1]
    congr 1; ext s₂
    simp only [Set.indicator_apply, Set.mem_Ioo]
    by_cases h : s₁ < s₂ ∧ s₂ < 3
    · have h' : 0 < s₂ + -s₁ ∧ s₂ + -s₁ < 3 - s₁ := ⟨by linarith, by linarith⟩
      rw [if_pos h, if_pos h', sub_eq_add_neg]
    · have h' : ¬(0 < s₂ + -s₁ ∧ s₂ + -s₁ < 3 - s₁) := fun hc => h ⟨by linarith, by linarith⟩
      rw [if_neg h, if_neg h']
  simp_rw [hshift]
  let H : ℝ × ℝ → ENNReal :=
    {p : ℝ × ℝ | p.1 ∈ Ioo (-3 : ℝ) 3 ∧ 0 < p.2 ∧ p.2 < 3 - p.1}.indicator (fun p => g p.2)
  have hSH : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioo (-3 : ℝ) 3 ∧ 0 < p.2 ∧ p.2 < 3 - p.1} := by
    have heq : {p : ℝ × ℝ | p.1 ∈ Ioo (-3 : ℝ) 3 ∧ 0 < p.2 ∧ p.2 < 3 - p.1} =
        (Prod.fst ⁻¹' Ioo (-3 : ℝ) 3) ∩ ({p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | p.2 < 3 - p.1}) := by
      ext p; simp [and_assoc]
    rw [heq]
    exact (measurableSet_Ioo.preimage measurable_fst).inter
      ((isOpen_lt continuous_const continuous_snd).measurableSet.inter
        (isOpen_lt continuous_snd (continuous_const.sub continuous_fst)).measurableSet)
  have hH_meas : Measurable H := (hg_meas.comp measurable_snd).indicator hSH
  have hL2 : ∫⁻ s₁ in Ioo (-3 : ℝ) 3, ∫⁻ t in Ioo (0 : ℝ) (3 - s₁), g t =
      ∫⁻ s₁, ∫⁻ t, H (s₁, t) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1; ext s₁
    by_cases h1 : s₁ ∈ Ioo (-3 : ℝ) 3
    · rw [Set.indicator_of_mem h1, ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext t
      simp only [H, Set.indicator_apply, Set.mem_Ioo]
      by_cases h2 : 0 < t ∧ t < 3 - s₁
      · rw [if_pos h2, if_pos ⟨h1, h2⟩]
      · rw [if_neg h2, if_neg (fun hc => h2 hc.2)]
    · rw [Set.indicator_of_notMem h1]
      have h0 : ∀ t, H (s₁, t) = 0 := fun t => Set.indicator_of_notMem (fun hc => h1 hc.1) _
      simp [h0]
  have hR2 : ∫⁻ t, ∫⁻ s₁, H (s₁, t) = ∫⁻ t in Ioo (0 : ℝ) 6, ENNReal.ofReal (6 - t) * g t := by
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1; ext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 6
    · rw [Set.indicator_of_mem ht]
      have hslice : (fun s₁ : ℝ => H (s₁, t)) = (Ioo (-3 : ℝ) (3 - t)).indicator (fun _ => g t) := by
        ext s₁
        simp only [H, Set.indicator_apply, Set.mem_setOf_eq, Set.mem_Ioo]
        by_cases hs : -3 < s₁ ∧ s₁ < 3 - t
        · have hs' : (-3 < s₁ ∧ s₁ < 3) ∧ 0 < t ∧ t < 3 - s₁ :=
            ⟨⟨hs.1, by linarith [ht.1]⟩, ht.1, by linarith⟩
          rw [if_pos hs', if_pos hs]
        · have hs' : ¬((-3 < s₁ ∧ s₁ < 3) ∧ 0 < t ∧ t < 3 - s₁) :=
            fun hc => hs ⟨hc.1.1, by linarith⟩
          rw [if_neg hs', if_neg hs]
      rw [hslice, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, mul_comm]
      congr 2; ring
    · rw [Set.indicator_of_notMem ht]
      have h0 : ∀ s₁, H (s₁, t) = 0 := fun s₁ => by
        dsimp only [H]
        exact Set.indicator_of_notMem
          (fun (h : (s₁, t) ∈ {p : ℝ × ℝ | p.1 ∈ Ioo (-3 : ℝ) 3 ∧ 0 < p.2 ∧ p.2 < 3 - p.1}) =>
            ht ⟨h.2.1, by linarith [h.1.1, h.2.2]⟩) _
      simp [h0]
  rw [hL2, lintegral_lintegral_swap (f := fun s₁ t => H (s₁, t)) hH_meas.aemeasurable, hR2]

/-- Helper: if `I ⊆ Ioo (-3) 3` has `h < (volume I).toReal` (`0 ≤ h`), then `∃ α ∈ I, ∃ β ∈ I, h < β - α`. -/
lemma exists_pair_sub_gt_of_lt_volume_toReal {I : Set ℝ} {h : ℝ}
    (hI_sub : I ⊆ Ioo (-3 : ℝ) 3) (hh0 : 0 ≤ h) (hh : h < (volume I).toReal) :
    ∃ α ∈ I, ∃ β ∈ I, h < β - α := by
  have hne : I.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measure_empty, ENNReal.toReal_zero] at hh
    linarith
  have hbdd_lo : BddBelow I := ⟨-3, fun x hx => (hI_sub hx).1.le⟩
  have hbdd_hi : BddAbove I := ⟨3, fun x hx => (hI_sub hx).2.le⟩
  set a := sInf I
  set b := sSup I
  have hsub_Icc : I ⊆ Icc a b := fun x hx => ⟨csInf_le hbdd_lo hx, le_csSup hbdd_hi hx⟩
  have hvol_le : volume I ≤ ENNReal.ofReal (b - a) := by
    calc volume I ≤ volume (Icc a b) := measure_mono hsub_Icc
      _ = ENNReal.ofReal (b - a) := Real.volume_Icc
  have ha_le_b : a ≤ b := by
    rcases hne with ⟨x, hx⟩
    exact (csInf_le hbdd_lo hx).trans (le_csSup hbdd_hi hx)
  have hba_gt : h < b - a := by
    have h1 : (volume I).toReal ≤ (ENNReal.ofReal (b - a)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr ha_le_b)] at h1
    linarith
  set δ := (b - a - h) / 4 with hδ_def
  have hδ : 0 < δ := by linarith [hδ_def]
  obtain ⟨α, hαI, hα_lt⟩ := exists_lt_of_csInf_lt hne (by linarith : a < a + δ)
  obtain ⟨β, hβI, hβ_gt⟩ := exists_lt_of_lt_csSup hne (by linarith : b - δ < b)
  exact ⟨α, hαI, β, hβI, by linarith [hδ_def]⟩

/-- Helper: `volume (symmDiff (Ioo 0 a) (Ioo 0 b)) = ENNReal.ofReal |a - b|` for `a, b ≥ 0`. -/
lemma volume_symmDiff_Ioo_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume (symmDiff (Ioo (0 : ℝ) a) (Ioo (0 : ℝ) b)) = ENNReal.ofReal |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [symmDiff_comm, abs_sub_comm]
    exact this hb ha (le_of_not_ge hab)
  rw [symmDiff_of_le (Ioo_subset_Ioo_right hab),
    measure_diff (Ioo_subset_Ioo_right hab) measurableSet_Ioo.nullMeasurableSet measure_Ioo_lt_top.ne,
    Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_zero,
    ← ENNReal.ofReal_sub _ ha, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]

/-- Helper: `ν (C ∩ D)` and `ν (symmDiff C D)` relation when `ν D = ν C < ⊤`. -/
lemma measure_symmDiff_add_two_inter {E : Type} [MeasurableSpace E]
    (ν : Measure E) {C D : Set E} (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hEq : ν D = ν C) (hFin : ν C ≠ ⊤) :
    ν.real (C ∩ D) = ν.real C - (1 / 2 : ℝ) * ν.real (symmDiff C D) := by
  have h1 : ν (C \ D) + ν (C ∩ D) = ν C := measure_diff_add_inter C hD
  have h2 : ν (D \ C) + ν (C ∩ D) = ν C := by
    rw [inter_comm, measure_diff_add_inter D hC, hEq]
  have hdisj : Disjoint (C \ D) (D \ C) :=
    Set.disjoint_left.mpr fun x h1 h2 => h1.2 h2.1
  have hsd : ν (symmDiff C D) = ν (C \ D) + ν (D \ C) := by
    rw [Set.symmDiff_def, measure_union hdisj (hD.diff hC)]
  have hCD_fin : ν (C ∩ D) ≠ ⊤ := ne_top_of_le_ne_top hFin (measure_mono inter_subset_left)
  have hCmD_fin : ν (C \ D) ≠ ⊤ := ne_top_of_le_ne_top hFin (measure_mono diff_subset)
  have hDmC_fin : ν (D \ C) ≠ ⊤ := ne_top_of_le_ne_top (hEq ▸ hFin) (measure_mono diff_subset)
  have hr1 : ν.real (C \ D) + ν.real (C ∩ D) = ν.real C := by
    simpa [Measure.real, ENNReal.toReal_add hCmD_fin hCD_fin] using congr_arg ENNReal.toReal h1
  have hr2 : ν.real (D \ C) + ν.real (C ∩ D) = ν.real C := by
    simpa [Measure.real, ENNReal.toReal_add hDmC_fin hCD_fin] using congr_arg ENNReal.toReal h2
  have hrsd : ν.real (symmDiff C D) = ν.real (C \ D) + ν.real (D \ C) := by
    simpa [Measure.real, ENNReal.toReal_add hCmD_fin hDmC_fin] using congr_arg ENNReal.toReal hsd
  linarith

/-- Helper: translation invariance `Measure.map (· + v) ν = ν` gives `ν ((· + v) ⁻¹' S) = ν S`. -/
lemma measure_preimage_add_right {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} {v : E} (hinv : Measure.map (fun y => y + v) ν = ν)
    {S : Set E} (hS : MeasurableSet S) :
    ν ((fun y => y + v) ⁻¹' S) = ν S := by
  have hm : Measurable (fun y : E => y + v) := (continuous_id.add continuous_const).measurable
  rw [← Measure.map_apply hm hS, hinv]

/-- Helper: Bochner integral change of variables for `Measure.map (· + v) ν = ν`. -/
lemma integral_add_right_of_map_eq {E F : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ν : Measure E} {v : E} (hinv : Measure.map (fun y => y + v) ν = ν) (f : E → F) :
    ∫ y, f (y + v) ∂ν = ∫ x, f x ∂ν := by
  have hme : MeasurableEmbedding (fun y : E => y + v) :=
    (Homeomorph.addRight v).measurableEmbedding
  have h1 := hme.integral_map (μ := ν) (g := f)
  rw [hinv] at h1
  exact h1.symm

/-- Helper: `lintegral` change of variables for `Measure.map (· + v) ν = ν`. -/
lemma lintegral_add_right_of_map_eq {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} {v : E} (hinv : Measure.map (fun y => y + v) ν = ν) (f : E → ENNReal) :
    ∫⁻ y, f (y + v) ∂ν = ∫⁻ x, f x ∂ν := by
  have hme : MeasurableEmbedding (fun y : E => y + v) :=
    (Homeomorph.addRight v).measurableEmbedding
  have h1 := hme.lintegral_map (μ := ν) (f := f)
  rw [hinv] at h1
  exact h1.symm

/-- Lemma 2.5 (Akbas–Sra): signing from integrated translation loss via recursive open-convex epigraph lifting. -/
theorem epigraph_signing_induction :
    ∀ (m : ℕ) (E : Type)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
      (ν : Measure E) [SigmaFinite ν]
      (C : Set E) (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
      (hν_pos : 0 < ν C) (hν_fin : ν C ≠ ⊤)
      (hInt : IntegrableOn id C ν)
      (u : Fin m → E)
      (hinv : ∀ (j : Fin m) (t : ℝ), Measure.map (fun y => y + t • u j) ν = ν)
      (hD : ∀ j : Fin m, shiftLoss ν C (u j) ≤ 1),
    ∃ ε : Fin m → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      barycenter ν C + ∑ j, ε j • u j ∈ C := by
  intro m
  induction m with
  | zero =>
    intro E _ _ _ _ _ _ ν _ C hC_open hC_conv hν_pos hν_fin hInt u _ _
    refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact barycenter_mem_of_open_convex ν C hC_open hC_conv hν_pos hν_fin hInt
  | succ m ih =>
    intro E _ _ _ _ _ _ ν _ C hC_open hC_conv hν_pos hν_fin hInt u hinv hD
    set u₀ : E := u (Fin.last m)
    have hinv₀ : ∀ t : ℝ, Measure.map (fun y => y + t • u₀) ν = ν := hinv (Fin.last m)
    have hD₀ : shiftLoss ν C u₀ ≤ 1 := hD (Fin.last m)
    have hν_real_pos : 0 < ν.real C := ENNReal.toReal_pos hν_pos.ne' hν_fin
    -- Define fiber J y, fiber length lenENN / len, lifted set T, and lifted measure nuT
    let J : E → Set ℝ := fun y => {s : ℝ | s ∈ Ioo (-3 : ℝ) 3 ∧ y + s • u₀ ∈ C}
    let lenENN : E → ENNReal := fun y => volume (J y)
    let len : E → ℝ := fun y => (lenENN y).toReal
    let T : Set (E × ℝ) := {p : E × ℝ | 0 < p.2 ∧ p.2 < len p.1}
    let nuT : Measure (E × ℝ) := ν.prod volume
    have hJ_sub : ∀ y : E, J y ⊆ Ioo (-3 : ℝ) 3 := fun y _ hs => hs.1
    have hJ_open : ∀ y : E, IsOpen (J y) := fun y =>
      isOpen_Ioo.inter (hC_open.preimage (continuous_const.add (continuous_id.smul continuous_const)))
    have hJ_conv : ∀ y : E, Convex ℝ (J y) := by
      intro y s₁ hs₁ s₂ hs₂ a b ha hb hab
      refine ⟨convex_Ioo (-3 : ℝ) 3 hs₁.1 hs₂.1 ha hb hab, ?_⟩
      have heq : y + (a * s₁ + b * s₂) • u₀ = a • (y + s₁ • u₀) + b • (y + s₂ • u₀) := by
        have hy : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
        calc y + (a * s₁ + b * s₂) • u₀
            = (a • y + b • y) + ((a * s₁) • u₀ + (b * s₂) • u₀) := by rw [hy, add_smul]
          _ = a • (y + s₁ • u₀) + b • (y + s₂ • u₀) := by
              rw [smul_add, smul_add, smul_smul, smul_smul]; abel
      rw [show a • s₁ + b • s₂ = a * s₁ + b * s₂ by rfl, heq]
      exact hC_conv hs₁.2 hs₂.2 ha hb hab
    have hlen_le6 : ∀ y : E, lenENN y ≤ 6 := fun y => by
      calc lenENN y ≤ volume (Ioo (-3 : ℝ) 3) := measure_mono (hJ_sub y)
        _ = ENNReal.ofReal (3 - (-3)) := Real.volume_Ioo
        _ = 6 := by norm_num
    have hlen_ne_top : ∀ y : E, lenENN y ≠ ⊤ := fun y =>
      ne_top_of_le_ne_top (by norm_num) (hlen_le6 y)
    have hlen_ofReal : ∀ y : E, ENNReal.ofReal (len y) = lenENN y := fun y =>
      ENNReal.ofReal_toReal (hlen_ne_top y)
    have hlen_nn : ∀ y : E, 0 ≤ len y := fun y => ENNReal.toReal_nonneg
    have hlen_real_le6 : ∀ y : E, len y ≤ 6 := fun y => by
      have := ENNReal.toReal_mono (by norm_num : (6 : ENNReal) ≠ ⊤) (hlen_le6 y)
      simpa using this
    -- Step 1: T is open and convex
    have hT_open : IsOpen T := by
      rw [isOpen_iff_mem_nhds]
      rintro ⟨y₀, h₀⟩ ⟨hh₀_pos, hh₀_lt⟩
      dsimp only at hh₀_pos hh₀_lt
      set mid : ℝ := (h₀ + len y₀) / 2 with hmid_def
      have hmid_lt : mid < len y₀ := by linarith [hmid_def]
      obtain ⟨α, hαJ, β, hβJ, hβα⟩ := exists_pair_sub_gt_of_lt_volume_toReal (hJ_sub y₀) (by linarith [hmid_def]) hmid_lt
      let U : Set E := {y : E | y + α • u₀ ∈ C} ∩ {y : E | y + β • u₀ ∈ C}
      have hU_open : IsOpen U :=
        (hC_open.preimage (continuous_id.add continuous_const)).inter
          (hC_open.preimage (continuous_id.add continuous_const))
      have hU_mem : y₀ ∈ U := ⟨hαJ.2, hβJ.2⟩
      have hV_mem : h₀ ∈ Ioo (0 : ℝ) mid := ⟨hh₀_pos, by linarith [hmid_def]⟩
      refine Filter.mem_of_superset ((hU_open.prod isOpen_Ioo).mem_nhds ⟨hU_mem, hV_mem⟩) ?_
      rintro ⟨y, h⟩ ⟨hyU, hhV⟩
      refine ⟨hhV.1, ?_⟩
      have hαy : α ∈ J y := ⟨hαJ.1, hyU.1⟩
      have hβy : β ∈ J y := ⟨hβJ.1, hyU.2⟩
      have hsub : Ioo α β ⊆ J y := fun s hs =>
        (hJ_conv y).ordConnected.out hαy hβy ⟨hs.1.le, hs.2.le⟩
      have hvol : ENNReal.ofReal (β - α) ≤ lenENN y := by
        rw [← Real.volume_Ioo]; exact measure_mono hsub
      have hle : β - α ≤ len y := by
        have := ENNReal.toReal_mono (hlen_ne_top y) hvol
        rwa [ENNReal.toReal_ofReal (by linarith [hh₀_pos, hh₀_lt, hβα, hmid_def])] at this
      linarith [hhV.2]
    have hT_conv : Convex ℝ T := by
      rintro ⟨y₁, h₁⟩ ⟨hh₁_pos, hh₁_lt⟩ ⟨y₂, h₂⟩ ⟨hh₂_pos, hh₂_lt⟩ a b ha hb hab
      dsimp only at hh₁_pos hh₁_lt hh₂_pos hh₂_lt
      have hpos_comb : 0 < a * h₁ + b * h₂ := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith
        · nlinarith
      refine ⟨hpos_comb, ?_⟩
      obtain ⟨α₁, hα₁, β₁, hβ₁, h1_gt⟩ := exists_pair_sub_gt_of_lt_volume_toReal (hJ_sub y₁) hh₁_pos.le hh₁_lt
      obtain ⟨α₂, hα₂, β₂, hβ₂, h2_gt⟩ := exists_pair_sub_gt_of_lt_volume_toReal (hJ_sub y₂) hh₂_pos.le hh₂_lt
      set α := a * α₁ + b * α₂
      set β := a * β₁ + b * β₂
      have hα_mem : α ∈ J (a • y₁ + b • y₂) := by
        refine ⟨convex_Ioo (-3 : ℝ) 3 hα₁.1 hα₂.1 ha hb hab, ?_⟩
        have heq : (a • y₁ + b • y₂) + α • u₀ = a • (y₁ + α₁ • u₀) + b • (y₂ + α₂ • u₀) := by
          simp only [α, smul_add, add_smul, smul_smul]; abel
        rw [heq]; exact hC_conv hα₁.2 hα₂.2 ha hb hab
      have hβ_mem : β ∈ J (a • y₁ + b • y₂) := by
        refine ⟨convex_Ioo (-3 : ℝ) 3 hβ₁.1 hβ₂.1 ha hb hab, ?_⟩
        have heq : (a • y₁ + b • y₂) + β • u₀ = a • (y₁ + β₁ • u₀) + b • (y₂ + β₂ • u₀) := by
          simp only [β, smul_add, add_smul, smul_smul]; abel
        rw [heq]; exact hC_conv hβ₁.2 hβ₂.2 ha hb hab
      have hsub : Ioo α β ⊆ J (a • y₁ + b • y₂) := fun s hs =>
        (hJ_conv (a • y₁ + b • y₂)).ordConnected.out hα_mem hβ_mem ⟨hs.1.le, hs.2.le⟩
      have hβα : a * h₁ + b * h₂ < β - α := by
        have hdiff : β - α = a * (β₁ - α₁) + b * (β₂ - α₂) := by ring
        rw [hdiff]
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith
        · nlinarith
      have hvol : ENNReal.ofReal (β - α) ≤ lenENN (a • y₁ + b • y₂) := by
        rw [← Real.volume_Ioo]; exact measure_mono hsub
      have hle : β - α ≤ len (a • y₁ + b • y₂) := by
        have := ENNReal.toReal_mono (hlen_ne_top _) hvol
        rwa [ENNReal.toReal_ofReal (by linarith [hpos_comb, hβα])] at this
      exact lt_of_lt_of_le hβα hle
    -- Step 2: Measurability of indC and lenENN
    let SC : Set (E × ℝ) := {p : E × ℝ | p.2 ∈ Ioo (-3 : ℝ) 3 ∧ p.1 + p.2 • u₀ ∈ C}
    have hSC_open : IsOpen SC :=
      (isOpen_Ioo.preimage continuous_snd).inter
        (hC_open.preimage (continuous_fst.add (continuous_snd.smul continuous_const)))
    let indC : E × ℝ → ENNReal := SC.indicator 1
    have hindC_meas : Measurable indC := measurable_const.indicator hSC_open.measurableSet
    have hlen_eq_lint : ∀ y : E, lenENN y = ∫⁻ s : ℝ, indC (y, s) := by
      intro y
      have hslice : ∀ s : ℝ, indC (y, s) = (J y).indicator 1 s := by
        intro s
        dsimp only [indC]
        by_cases hs : s ∈ J y
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (y, s) ∈ SC from hs)]; rfl
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (y, s) ∉ SC from hs)]
      calc lenENN y = ∫⁻ s : ℝ, (J y).indicator 1 s := (lintegral_indicator_one (hJ_open y).measurableSet).symm
        _ = ∫⁻ s : ℝ, indC (y, s) := lintegral_congr fun s => (hslice s).symm
    have hlenENN_meas : Measurable lenENN := by
      rw [show lenENN = fun y => ∫⁻ s : ℝ, indC (y, s) from funext hlen_eq_lint]
      exact hindC_meas.lintegral_prod_right'
    have hlen_meas : Measurable len := hlenENN_meas.ennreal_toReal
    -- Step 3: Mass of T is 6 * ν C
    have hnuT_T : nuT T = 6 * ν C := by
      rw [Measure.prod_apply hT_open.measurableSet]
      have hslice : ∀ y : E, volume (Prod.mk y ⁻¹' T) = lenENN y := by
        intro y
        have : Prod.mk y ⁻¹' T = Ioo (0 : ℝ) (len y) := by ext h; simp [T]
        rw [this, Real.volume_Ioo, sub_zero, hlen_ofReal]
      simp_rw [hslice, hlen_eq_lint]
      rw [lintegral_lintegral_swap (f := fun y s => indC (y, s)) hindC_meas.aemeasurable]
      have hinner : ∀ s : ℝ, ∫⁻ y : E, indC (y, s) ∂ν = (Ioo (-3 : ℝ) 3).indicator (fun _ => ν C) s := by
        intro s
        by_cases hs : s ∈ Ioo (-3 : ℝ) 3
        · rw [Set.indicator_of_mem hs]
          have hmeas_pre : MeasurableSet ((fun y : E => y + s • u₀) ⁻¹' C) :=
            (hC_open.preimage (continuous_id.add continuous_const)).measurableSet
          calc ∫⁻ y : E, indC (y, s) ∂ν
              = ∫⁻ y : E, ((fun y : E => y + s • u₀) ⁻¹' C).indicator 1 y ∂ν := by
                refine lintegral_congr fun y => ?_
                by_cases hy : y + s • u₀ ∈ C <;> simp [indC, SC, hs.1, hs.2, hy]
            _ = ν ((fun y : E => y + s • u₀) ⁻¹' C) := lintegral_indicator_one hmeas_pre
            _ = ν C := measure_preimage_add_right (hinv₀ s) hC_open.measurableSet
        · rw [Set.indicator_of_notMem hs]
          have heq : ∀ y : E, indC (y, s) = 0 := fun y => Set.indicator_of_notMem (fun h => hs h.1) _
          simp [heq]
      simp_rw [hinner]
      rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
      have h6 : ENNReal.ofReal ((3 : ℝ) - (-3)) = 6 := by norm_num
      rw [h6, mul_comm]
    have hnuT_pos : 0 < nuT T := by rw [hnuT_T]; exact ENNReal.mul_pos (by norm_num) hν_pos.ne'
    have hnuT_fin : nuT T ≠ ⊤ := by rw [hnuT_T]; exact ENNReal.mul_ne_top (by norm_num) hν_fin
    have hnuT_real : nuT.real T = 6 * ν.real C := by
      simp [Measure.real, hnuT_T, ENNReal.toReal_mul]
    -- Step 4: Integrability of id on T
    have hInt_T_snd : IntegrableOn Prod.snd T nuT := by
      refine (integrableOn_const (C := (6 : ℝ)) (hs := hnuT_fin)).mono'
        continuous_snd.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hT_open.measurableSet] with p hp
      rw [Real.norm_eq_abs, abs_of_pos hp.1]
      exact hp.2.le.trans (hlen_real_le6 p.1)
    have hInt_T_fst : IntegrableOn Prod.fst T nuT := by
      refine ⟨continuous_fst.aestronglyMeasurable, ?_⟩
      change ∫⁻ p in T, ‖p.1‖ₑ ∂nuT < ⊤
      rw [← lintegral_indicator hT_open.measurableSet]
      have hmeas_ind : Measurable (T.indicator (fun p : E × ℝ => ‖p.1‖ₑ)) :=
        continuous_fst.enorm.measurable.indicator hT_open.measurableSet
      dsimp only [nuT]
      rw [lintegral_prod _ hmeas_ind.aemeasurable]
      have hinner : ∀ y : E, ∫⁻ h : ℝ, T.indicator (fun p : E × ℝ => ‖p.1‖ₑ) (y, h) = ‖y‖ₑ * lenENN y := by
        intro y
        have heq : (fun h : ℝ => T.indicator (fun p : E × ℝ => ‖p.1‖ₑ) (y, h)) =
            (Ioo (0 : ℝ) (len y)).indicator (fun _ => ‖y‖ₑ) := by
          ext h; simp [T, Set.indicator_apply]
        rw [heq, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
          sub_zero, hlen_ofReal]
      simp_rw [hinner, hlen_eq_lint]
      have hpull : ∀ y : E, ‖y‖ₑ * ∫⁻ s : ℝ, indC (y, s) = ∫⁻ s : ℝ, ‖y‖ₑ * indC (y, s) := by
        intro y
        have hm_s : Measurable (fun s : ℝ => indC (y, s)) :=
          hindC_meas.comp (measurable_const.prodMk measurable_id)
        exact (lintegral_const_mul ‖y‖ₑ hm_s).symm
      simp_rw [hpull]
      have hm_sw : Measurable (Function.uncurry fun (y : E) (s : ℝ) => ‖y‖ₑ * indC (y, s)) :=
        continuous_fst.enorm.measurable.mul hindC_meas
      rw [lintegral_lintegral_swap (f := fun (y : E) (s : ℝ) => ‖y‖ₑ * indC (y, s)) hm_sw.aemeasurable]
      have hbound_s : ∀ s : ℝ, ∫⁻ y : E, ‖y‖ₑ * indC (y, s) ∂ν ≤
          (Ioo (-3 : ℝ) 3).indicator (fun _ => (∫⁻ x in C, ‖x‖ₑ ∂ν) + ENNReal.ofReal (3 * ‖u₀‖) * ν C) s := by
        intro s
        by_cases hs : s ∈ Ioo (-3 : ℝ) 3
        · rw [Set.indicator_of_mem hs]
          have heq : (fun y : E => ‖y‖ₑ * indC (y, s)) =
              fun y => ((fun z => z + s • u₀) ⁻¹' C).indicator (fun z => ‖z‖ₑ) y := by
            ext y
            by_cases hy : y + s • u₀ ∈ C <;> simp [indC, SC, hs.1, hs.2, hy]
          rw [heq]
          have hsub_s : ∫⁻ y : E, ((fun z => z + s • u₀) ⁻¹' C).indicator (fun z => ‖z‖ₑ) y ∂ν =
              ∫⁻ x : E, C.indicator (fun z => ‖z - s • u₀‖ₑ) x ∂ν := by
            calc ∫⁻ y : E, ((fun z => z + s • u₀) ⁻¹' C).indicator (fun z => ‖z‖ₑ) y ∂ν
                = ∫⁻ y : E, C.indicator (fun z => ‖z - s • u₀‖ₑ) (y + s • u₀) ∂ν := by
                  refine lintegral_congr fun y => ?_
                  by_cases hy : y + s • u₀ ∈ C <;> simp [hy]
              _ = ∫⁻ x : E, C.indicator (fun z => ‖z - s • u₀‖ₑ) x ∂ν :=
                  lintegral_add_right_of_map_eq (hinv₀ s) _
          rw [hsub_s, lintegral_indicator hC_open.measurableSet]
          have htri : ∀ x : E, ‖x - s • u₀‖ₑ ≤ ‖x‖ₑ + ENNReal.ofReal (3 * ‖u₀‖) := by
            intro x
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have h1 : ‖x - s • u₀‖ ≤ ‖x‖ + ‖s • u₀‖ := norm_sub_le x (s • u₀)
            have h2 : ‖s • u₀‖ = |s| * ‖u₀‖ := norm_smul s u₀
            have h3 : |s| ≤ 3 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
            nlinarith [norm_nonneg u₀]
          calc ∫⁻ x in C, ‖x - s • u₀‖ₑ ∂ν
              ≤ ∫⁻ x in C, (‖x‖ₑ + ENNReal.ofReal (3 * ‖u₀‖)) ∂ν := lintegral_mono htri
            _ = (∫⁻ x in C, ‖x‖ₑ ∂ν) + ENNReal.ofReal (3 * ‖u₀‖) * ν C := by
                rw [lintegral_add_right _ measurable_const, setLIntegral_const]
        · rw [Set.indicator_of_notMem hs]
          have h0 : ∀ y : E, ‖y‖ₑ * indC (y, s) = 0 := fun y => by
            rw [show indC (y, s) = 0 from Set.indicator_of_notMem (fun h => hs h.1) _, mul_zero]
          simp [h0]
      have hfin_C : ∫⁻ x in C, ‖x‖ₑ ∂ν < ⊤ := hInt.2
      calc ∫⁻ s : ℝ, ∫⁻ y : E, ‖y‖ₑ * indC (y, s) ∂ν
          ≤ ∫⁻ s : ℝ, (Ioo (-3 : ℝ) 3).indicator (fun _ => (∫⁻ x in C, ‖x‖ₑ ∂ν) + ENNReal.ofReal (3 * ‖u₀‖) * ν C) s :=
            lintegral_mono hbound_s
        _ = ((∫⁻ x in C, ‖x‖ₑ ∂ν) + ENNReal.ofReal (3 * ‖u₀‖) * ν C) * 6 := by
            rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
            have h6 : ENNReal.ofReal ((3 : ℝ) - (-3)) = 6 := by norm_num
            rw [h6]
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hfin_C, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν_fin.lt_top⟩)
            (by norm_num)
    have hInt_T : IntegrableOn id T nuT := hInt_T_fst.prodMk hInt_T_snd
    -- Step 5: Compute first coordinate of barycenter nuT T = barycenter ν C
    have hbary_fst : (barycenter nuT T).1 = barycenter ν C := by
      have hint_fst_eq : ∫ p in T, p.1 ∂nuT = (6 : ℝ) • ∫ x in C, x ∂ν := by
        rw [← integral_indicator hT_open.measurableSet]
        have hF_int : Integrable (T.indicator (fun p : E × ℝ => p.1)) nuT :=
          hInt_T_fst.integrable_indicator hT_open.measurableSet
        rw [integral_prod _ hF_int]
        have hinner : ∀ y : E, ∫ h : ℝ, T.indicator (fun p : E × ℝ => p.1) (y, h) = (len y) • y := by
          intro y
          have heq : (fun h : ℝ => T.indicator (fun p : E × ℝ => p.1) (y, h)) =
              (Ioo (0 : ℝ) (len y)).indicator (fun _ => y) := by
            ext h; simp [T, Set.indicator_apply]
          rw [heq, integral_indicator measurableSet_Ioo, setIntegral_const, Measure.real,
            Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (hlen_nn y)]
        simp_rw [hinner]
        -- Express (len y) • y as ∫ s, SC.indicator (fun p => p.1) (y, s) and swap via Fubini
        have hG_int : Integrable (SC.indicator (fun p : E × ℝ => p.1)) nuT := by
          refine ⟨(continuous_fst.aestronglyMeasurable).indicator hSC_open.measurableSet, ?_⟩
          change ∫⁻ p : E × ℝ, ‖SC.indicator (fun q : E × ℝ => q.1) p‖ₑ ∂nuT < ⊤
          have heq_n : (fun p : E × ℝ => ‖SC.indicator (fun q : E × ℝ => q.1) p‖ₑ) =
              fun p => ‖p.1‖ₑ * indC p := by
            ext p; by_cases hp : p ∈ SC <;> simp [indC, hp]
          have hm_prod : Measurable (fun p : E × ℝ => ‖p.1‖ₑ * indC p) :=
            continuous_fst.enorm.measurable.mul hindC_meas
          dsimp only [nuT]
          rw [heq_n, lintegral_prod _ hm_prod.aemeasurable]
          -- Reuse the exact finiteness bound from hInt_T_fst
          have hfin_T : ∫⁻ p in T, ‖p.1‖ₑ ∂nuT < ⊤ := hInt_T_fst.2
          have hm_T : Measurable (T.indicator (fun p : E × ℝ => ‖p.1‖ₑ)) :=
            continuous_fst.enorm.measurable.indicator hT_open.measurableSet
          dsimp only [nuT] at hfin_T
          rw [← lintegral_indicator hT_open.measurableSet,
            lintegral_prod _ hm_T.aemeasurable] at hfin_T
          have hinner_eq : ∀ y : E, ∫⁻ h : ℝ, T.indicator (fun p : E × ℝ => ‖p.1‖ₑ) (y, h) =
              ∫⁻ s : ℝ, ‖y‖ₑ * indC (y, s) := by
            intro y
            have heq : (fun h : ℝ => T.indicator (fun p : E × ℝ => ‖p.1‖ₑ) (y, h)) =
                (Ioo (0 : ℝ) (len y)).indicator (fun _ => ‖y‖ₑ) := by
              ext h; simp [T, Set.indicator_apply]
            have hm_s : Measurable (fun s : ℝ => indC (y, s)) :=
              hindC_meas.comp (measurable_const.prodMk measurable_id)
            rw [heq, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
              sub_zero, hlen_ofReal, hlen_eq_lint, lintegral_const_mul ‖y‖ₑ hm_s]
          simp_rw [← hinner_eq]
          exact hfin_T
        have hlen_y : ∀ y : E, (len y) • y = ∫ s : ℝ, SC.indicator (fun p : E × ℝ => p.1) (y, s) := by
          intro y
          have heq : (fun s : ℝ => SC.indicator (fun p : E × ℝ => p.1) (y, s)) =
              (J y).indicator (fun _ => y) := by
            ext s
            by_cases hs : s ∈ J y
            · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (y, s) ∈ SC from hs)]
            · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (y, s) ∉ SC from hs)]
          rw [heq, integral_indicator (hJ_open y).measurableSet, setIntegral_const, Measure.real]
        simp_rw [hlen_y]
        rw [integral_integral_swap (f := fun y s => SC.indicator (fun p : E × ℝ => p.1) (y, s)) hG_int]
        have hinner_s : ∀ s : ℝ, ∫ y : E, SC.indicator (fun p : E × ℝ => p.1) (y, s) ∂ν =
            (Ioo (-3 : ℝ) 3).indicator (fun s => (∫ x in C, x ∂ν) - (s * ν.real C) • u₀) s := by
          intro s
          by_cases hs : s ∈ Ioo (-3 : ℝ) 3
          · rw [Set.indicator_of_mem hs]
            have heq : (fun y : E => SC.indicator (fun p : E × ℝ => p.1) (y, s)) =
                fun y => ((fun z => z + s • u₀) ⁻¹' C).indicator id y := by
              ext y
              by_cases hy : y + s • u₀ ∈ C <;> simp [SC, hs.1, hs.2, hy]
            rw [heq]
            have hsub_s : ∫ y : E, ((fun z => z + s • u₀) ⁻¹' C).indicator id y ∂ν =
                ∫ x : E, C.indicator (fun z => z - s • u₀) x ∂ν := by
              calc ∫ y : E, ((fun z => z + s • u₀) ⁻¹' C).indicator id y ∂ν
                  = ∫ y : E, C.indicator (fun z => z - s • u₀) (y + s • u₀) ∂ν := by
                    congr 1; ext y
                    by_cases hy : y + s • u₀ ∈ C <;> simp [hy]
                _ = ∫ x : E, C.indicator (fun z => z - s • u₀) x ∂ν :=
                    integral_add_right_of_map_eq (hinv₀ s) _
            rw [hsub_s, integral_indicator hC_open.measurableSet,
              integral_sub (f := fun x : E => x) (g := fun _ => s • u₀) hInt (integrableOn_const (hs := hν_fin)),
              setIntegral_const, smul_smul, mul_comm]
          · rw [Set.indicator_of_notMem hs]
            have h0 : ∀ y : E, SC.indicator (fun p : E × ℝ => p.1) (y, s) = 0 := fun y =>
              Set.indicator_of_notMem (fun h => hs h.1) _
            simp [h0]
        simp_rw [hinner_s]
        rw [integral_indicator measurableSet_Ioo,
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3)]
        have hi1 : IntervalIntegrable (fun _ : ℝ => ∫ x in C, x ∂ν) volume (-3) 3 :=
          intervalIntegrable_const
        have hi2 : IntervalIntegrable (fun s : ℝ => (s * ν.real C) • u₀) volume (-3) 3 :=
          ((continuous_id.mul continuous_const).smul continuous_const).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const,
          intervalIntegral.integral_smul_const, intervalIntegral.integral_mul_const]
        have hs0 : ∫ s in (-3 : ℝ)..3, s = 0 := by
          rw [integral_id]; norm_num
        rw [hs0, zero_mul, zero_smul, sub_zero]
        norm_num
      simp only [barycenter, Prod.smul_fst]
      have hproj : (∫ p in T, p ∂nuT).1 = ∫ p in T, p.1 ∂nuT :=
        ((ContinuousLinearMap.fst ℝ E ℝ).integral_comp_comm hInt_T).symm
      rw [hproj, hint_fst_eq, hnuT_real, smul_smul]
      congr 1
      field_simp [hν_real_pos.ne']
    -- Step 6: Compute second coordinate of barycenter nuT T = 3 - shiftLoss ν C u₀ ≥ 2
    have hbary_snd_ge : 2 ≤ (barycenter nuT T).2 := by
      -- First compute ∫ p in T, p.2 ∂nuT = (1/2) * ∫ y, (len y)^2 ∂ν
      have hint_snd : ∫ p in T, p.2 ∂nuT = (1 / 2 : ℝ) * (∫⁻ y : E, lenENN y ^ 2 ∂ν).toReal := by
        rw [← integral_indicator hT_open.measurableSet,
          integral_prod _ (hInt_T_snd.integrable_indicator hT_open.measurableSet)]
        have hinner : ∀ y : E, ∫ h : ℝ, T.indicator (fun p : E × ℝ => p.2) (y, h) = len y ^ 2 / 2 := by
          intro y
          have heq : (fun h : ℝ => T.indicator (fun p : E × ℝ => p.2) (y, h)) =
              (Ioo (0 : ℝ) (len y)).indicator (fun h => h) := by
            ext h; simp [T, Set.indicator_apply]
          rw [heq, integral_indicator measurableSet_Ioo,
            ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (hlen_nn y), integral_id]
          ring
        simp_rw [hinner]
        have hsq_eq : (fun y : E => len y ^ 2 / 2) = fun y => (1 / 2 : ℝ) * (lenENN y ^ 2).toReal := by
          ext y; simp only [len, ENNReal.toReal_pow]; ring
        rw [hsq_eq, MeasureTheory.integral_const_mul]
        congr 1
        have hfin_sq : ∫⁻ y : E, lenENN y ^ 2 ∂ν ≠ ⊤ := by
          have hle : ∀ y : E, lenENN y ^ 2 ≤ 6 * lenENN y := fun y => by
            rw [sq]; exact mul_le_mul' (hlen_le6 y) le_rfl
          have hlt : ∫⁻ y : E, lenENN y ^ 2 ∂ν ≤ 6 * (6 * ν C) := by
            calc ∫⁻ y : E, lenENN y ^ 2 ∂ν
                ≤ ∫⁻ y : E, 6 * lenENN y ∂ν := lintegral_mono hle
              _ = 6 * ∫⁻ y : E, lenENN y ∂ν := lintegral_const_mul 6 hlenENN_meas
              _ = 6 * (6 * ν C) := by
                  have : ∫⁻ y : E, lenENN y ∂ν = nuT T := by
                    rw [Measure.prod_apply hT_open.measurableSet]
                    congr 1; ext y
                    have : Prod.mk y ⁻¹' T = Ioo (0 : ℝ) (len y) := by ext h; simp [T]
                    rw [this, Real.volume_Ioo, sub_zero, hlen_ofReal]
                  rw [this, hnuT_T]
          exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (by norm_num) hν_fin)) hlt
        exact integral_toReal (hlenENN_meas.pow_const 2).aemeasurable
          (ae_of_all _ fun y => lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top (hlen_ne_top y)))
      -- Now evaluate ∫⁻ y, lenENN y ^ 2 ∂ν via Tonelli + lintegral_square_sub_even
      let g : ℝ → ENNReal := fun r => ν (C ∩ ((fun y => y + r • u₀) ⁻¹' C))
      have hg_meas : Measurable g := by
        have hS2 : MeasurableSet {p : ℝ × E | p.2 ∈ C ∧ p.2 + p.1 • u₀ ∈ C} :=
          (hC_open.preimage continuous_snd).inter
            (hC_open.preimage (continuous_snd.add (continuous_fst.smul continuous_const))) |>.measurableSet
        have heq : g = fun r => ∫⁻ y : E, {p : ℝ × E | p.2 ∈ C ∧ p.2 + p.1 • u₀ ∈ C}.indicator 1 (r, y) ∂ν := by
          ext r
          calc g r
              = ∫⁻ y : E, (C ∩ ((fun y => y + r • u₀) ⁻¹' C)).indicator 1 y ∂ν :=
                (lintegral_indicator_one (hC_open.measurableSet.inter
                  (hC_open.preimage (continuous_id.add continuous_const)).measurableSet)).symm
            _ = ∫⁻ y : E, {p : ℝ × E | p.2 ∈ C ∧ p.2 + p.1 • u₀ ∈ C}.indicator 1 (r, y) ∂ν := by
                refine lintegral_congr fun y => ?_
                by_cases h1 : y ∈ C <;> by_cases h2 : y + r • u₀ ∈ C <;> simp [h1, h2]
        rw [heq]
        exact (measurable_const.indicator hS2).lintegral_prod_right'
      have hg_even : ∀ r : ℝ, g (-r) = g r := by
        intro r
        simp only [g]
        have h1 : C ∩ ((fun y => y + (-r) • u₀) ⁻¹' C) =
            (fun y => y + (-r) • u₀) ⁻¹' (C ∩ ((fun y => y + r • u₀) ⁻¹' C)) := by
          ext y; simp [add_assoc, ← add_smul, and_comm]
        rw [h1]
        exact measure_preimage_add_right (hinv₀ (-r))
          (hC_open.measurableSet.inter (hC_open.preimage (continuous_id.add continuous_const)).measurableSet)
      have hlen_sq_eq : ∫⁻ y : E, lenENN y ^ 2 ∂ν =
          2 * ∫⁻ t in Ioo (0 : ℝ) 6, ENNReal.ofReal (6 - t) * g t := by
        rw [← lintegral_square_sub_even hg_meas hg_even]
        have hsq_lint : ∀ y : E, lenENN y ^ 2 = ∫⁻ s₁ in Ioo (-3 : ℝ) 3, ∫⁻ s₂ in Ioo (-3 : ℝ) 3,
            indC (y, s₁) * indC (y, s₂) := by
          intro y
          have h1 : ∀ s₁ : ℝ, ∫⁻ s₂ in Ioo (-3 : ℝ) 3, indC (y, s₁) * indC (y, s₂) =
              indC (y, s₁) * lenENN y := by
            intro s₁
            have hm2 : Measurable (fun s₂ : ℝ => indC (y, s₂)) :=
              hindC_meas.comp (measurable_const.prodMk measurable_id)
            rw [lintegral_const_mul _ hm2]
            congr 1
            have heq : ∫⁻ s₂ in Ioo (-3 : ℝ) 3, indC (y, s₂) = ∫⁻ s₂, indC (y, s₂) := by
              rw [← lintegral_indicator measurableSet_Ioo]
              congr 1; ext s₂
              by_cases hs : s₂ ∈ Ioo (-3 : ℝ) 3
              · simp [Set.indicator_of_mem hs]
              · rw [Set.indicator_of_notMem hs]; exact (Set.indicator_of_notMem (fun h => hs h.1) _).symm
            rw [heq, ← hlen_eq_lint y]
          simp_rw [h1]
          have hm1 : Measurable (fun s₁ : ℝ => indC (y, s₁)) :=
            hindC_meas.comp (measurable_const.prodMk measurable_id)
          rw [lintegral_mul_const (lenENN y) hm1]
          have heq : ∫⁻ s₁ in Ioo (-3 : ℝ) 3, indC (y, s₁) = ∫⁻ s₁, indC (y, s₁) := by
            rw [← lintegral_indicator measurableSet_Ioo]
            congr 1; ext s₁
            by_cases hs : s₁ ∈ Ioo (-3 : ℝ) 3
            · simp [Set.indicator_of_mem hs]
            · rw [Set.indicator_of_notMem hs]; exact (Set.indicator_of_notMem (fun h => hs h.1) _).symm
          rw [heq, ← hlen_eq_lint y, sq]
        simp_rw [hsq_lint]
        -- Swap y with (s₁, s₂) via two Tonelli swaps
        have hm3 : Measurable (fun p : E × (ℝ × ℝ) => indC (p.1, p.2.1) * indC (p.1, p.2.2)) :=
          (hindC_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
            (hindC_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
        have hswap1 : ∫⁻ y : E, (∫⁻ s₁ in Ioo (-3 : ℝ) 3, ∫⁻ s₂ in Ioo (-3 : ℝ) 3, indC (y, s₁) * indC (y, s₂)) ∂ν =
            ∫⁻ s₁ in Ioo (-3 : ℝ) 3, ∫⁻ y : E, (∫⁻ s₂ in Ioo (-3 : ℝ) 3, indC (y, s₁) * indC (y, s₂)) ∂ν := by
          have hm2 : Measurable (Function.uncurry fun (y : E) (s₁ : ℝ) =>
              ∫⁻ s₂ in Ioo (-3 : ℝ) 3, indC (y, s₁) * indC (y, s₂)) := by
            have hre : (Function.uncurry fun (y : E) (s₁ : ℝ) =>
                  ∫⁻ s₂ in Ioo (-3 : ℝ) 3, indC (y, s₁) * indC (y, s₂)) =
                fun p : E × ℝ => ∫⁻ s₂, (Ioo (-3 : ℝ) 3).indicator (fun s₂ => indC (p.1, p.2) * indC (p.1, s₂)) s₂ := by
              ext ⟨y, s₁⟩; exact (lintegral_indicator measurableSet_Ioo _).symm
            rw [hre]
            have hm_in : Measurable (fun q : (E × ℝ) × ℝ =>
                (Ioo (-3 : ℝ) 3).indicator (fun s₂ => indC (q.1.1, q.1.2) * indC (q.1.1, s₂)) q.2) := by
              have heq_i : (fun q : (E × ℝ) × ℝ =>
                  (Ioo (-3 : ℝ) 3).indicator (fun s₂ => indC (q.1.1, q.1.2) * indC (q.1.1, s₂)) q.2) =
                  (Set.univ ×ˢ Ioo (-3 : ℝ) 3).indicator (fun q => indC (q.1.1, q.1.2) * indC (q.1.1, q.2)) := by
                ext ⟨⟨y, s₁⟩, s₂⟩; simp [Set.indicator_apply]
              rw [heq_i]
              exact ((hindC_meas.comp measurable_fst).mul
                (hindC_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).indicator
                (MeasurableSet.univ.prod measurableSet_Ioo)
            exact hm_in.lintegral_prod_right'
          exact lintegral_lintegral_swap (f := fun (y : E) (s₁ : ℝ) =>
            ∫⁻ s₂ in Ioo (-3 : ℝ) 3, indC (y, s₁) * indC (y, s₂)) hm2.aemeasurable
        rw [hswap1]
        refine setLIntegral_congr_fun measurableSet_Ioo fun s₁ hs₁ => ?_
        have hm_y2 : Measurable (Function.uncurry fun (y : E) (s₂ : ℝ) => indC (y, s₁) * indC (y, s₂)) :=
          (hindC_meas.comp (measurable_fst.prodMk measurable_const)).mul hindC_meas
        rw [lintegral_lintegral_swap (f := fun (y : E) (s₂ : ℝ) => indC (y, s₁) * indC (y, s₂)) hm_y2.aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Ioo fun s₂ hs₂ => ?_
        have hpt : (fun y : E => indC (y, s₁) * indC (y, s₂)) =
            ((fun y => y + s₁ • u₀) ⁻¹' (C ∩ ((fun z => z + (s₂ - s₁) • u₀) ⁻¹' C))).indicator 1 := by
          ext y
          have harg : y + s₁ • u₀ + (s₂ - s₁) • u₀ = y + s₂ • u₀ := by
            rw [add_assoc, ← add_smul, add_sub_cancel]
          by_cases h1 : y + s₁ • u₀ ∈ C <;> by_cases h2 : y + s₂ • u₀ ∈ C <;>
            simp [indC, SC, hs₁.1, hs₁.2, hs₂.1, hs₂.2, harg, h1, h2]
        have hS_meas : MeasurableSet ((fun y : E => y + s₁ • u₀) ⁻¹' (C ∩ ((fun z : E => z + (s₂ - s₁) • u₀) ⁻¹' C))) :=
          ((hC_open.inter (hC_open.preimage (continuous_id.add continuous_const))).preimage
            (continuous_id.add continuous_const)).measurableSet
        calc ∫⁻ y : E, indC (y, s₁) * indC (y, s₂) ∂ν
            = ∫⁻ y : E, ((fun y : E => y + s₁ • u₀) ⁻¹' (C ∩ ((fun z : E => z + (s₂ - s₁) • u₀) ⁻¹' C))).indicator 1 y ∂ν :=
              lintegral_congr (congr_fun hpt)
          _ = ν ((fun y : E => y + s₁ • u₀) ⁻¹' (C ∩ ((fun z : E => z + (s₂ - s₁) • u₀) ⁻¹' C))) :=
              lintegral_indicator_one hS_meas
          _ = g (s₂ - s₁) :=
              measure_preimage_add_right (hinv₀ s₁)
                (hC_open.measurableSet.inter (hC_open.preimage (continuous_id.add continuous_const)).measurableSet)
      -- Convert hlen_sq_eq to reals and relate to shiftLoss ν C u₀
      have hg_le : ∀ t : ℝ, g t ≤ ν C := fun t => measure_mono inter_subset_left
      have hg_fin : ∀ t : ℝ, g t ≠ ⊤ := fun t => ne_top_of_le_ne_top hν_fin (hg_le t)
      have hint_g_eq : (∫⁻ t in Ioo (0 : ℝ) 6, ENNReal.ofReal (6 - t) * g t).toReal =
          ∫ t in (0 : ℝ)..6, (6 - t) * (g t).toReal := by
        have hm_fg : Measurable (fun t : ℝ => ENNReal.ofReal (6 - t) * g t) :=
          (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).mul hg_meas
        have h1 := integral_toReal (μ := volume.restrict (Ioo (0 : ℝ) 6)) hm_fg.aemeasurable
          (ae_of_all _ fun t => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr (hg_fin t)))
        rw [← h1, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6),
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [ht.2])]
      have hgt_rel : ∀ t : ℝ, (g t).toReal =
          ν.real C - (1 / 2 : ℝ) * ν.real (symmDiff C ((fun y => y + t • u₀) ⁻¹' C)) := by
        intro t
        have hD_meas : MeasurableSet ((fun y => y + t • u₀) ⁻¹' C) :=
          (hC_open.preimage (continuous_id.add continuous_const)).measurableSet
        exact measure_symmDiff_add_two_inter ν hC_open.measurableSet hD_meas
          (measure_preimage_add_right (hinv₀ t) hC_open.measurableSet) hν_fin
      have hsd_int : IntervalIntegrable (fun t : ℝ => (6 - t) * ν.real (symmDiff C ((fun y => y + t • u₀) ⁻¹' C)))
          volume 0 6 := by
        have hge_int : IntervalIntegrable (fun t : ℝ => (6 - t) * (g t).toReal) volume 0 6 := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
          refine (integrableOn_const (C := 6 * ν.real C) (hs := measure_Ioo_lt_top.ne)).mono'
            (((measurable_const.sub measurable_id).mul hg_meas.ennreal_toReal).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [ht.2]) ENNReal.toReal_nonneg)]
          have hle : (g t).toReal ≤ ν.real C := ENNReal.toReal_mono hν_fin (hg_le t)
          nlinarith [ht.1, ht.2, ENNReal.toReal_nonneg (a := g t)]
        have hc_int : IntervalIntegrable (fun t : ℝ => (6 - t) * ν.real C) volume 0 6 :=
          ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 6
        have heq : (fun t : ℝ => (6 - t) * ν.real (symmDiff C ((fun y => y + t • u₀) ⁻¹' C))) =
            fun t => 2 * ((6 - t) * ν.real C - (6 - t) * (g t).toReal) := by
          ext t; rw [hgt_rel t]; ring
        rw [heq]
        exact (hc_int.sub hge_int).const_mul 2
      have hbary_snd_val : (barycenter nuT T).2 = 3 - shiftLoss ν C u₀ := by
        simp only [barycenter, Prod.smul_snd, smul_eq_mul]
        have hproj : (∫ p in T, p ∂nuT).2 = ∫ p in T, p.2 ∂nuT :=
          ((ContinuousLinearMap.snd ℝ E ℝ).integral_comp_comm hInt_T).symm
        rw [hproj, hint_snd, hlen_sq_eq, ENNReal.toReal_mul, ENNReal.toReal_ofNat, hint_g_eq, hnuT_real]
        simp_rw [hgt_rel]
        have hsplit_int : ∫ t in (0 : ℝ)..6, (6 - t) * (ν.real C - (1 / 2 : ℝ) * ν.real (symmDiff C ((fun y => y + t • u₀) ⁻¹' C))) =
            (∫ t in (0 : ℝ)..6, (6 - t) * ν.real C) -
              (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..6, (6 - t) * ν.real (symmDiff C ((fun y => y + t • u₀) ⁻¹' C)) := by
          have heq : (fun t : ℝ => (6 - t) * (ν.real C - (1 / 2 : ℝ) * ν.real (symmDiff C ((fun y => y + t • u₀) ⁻¹' C)))) =
              fun t => (6 - t) * ν.real C - (1 / 2 : ℝ) * ((6 - t) * ν.real (symmDiff C ((fun y => y + t • u₀) ⁻¹' C))) := by
            ext t; ring
          have hc_int : IntervalIntegrable (fun t : ℝ => (6 - t) * ν.real C) volume 0 6 :=
            ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 6
          rw [heq, intervalIntegral.integral_sub hc_int (hsd_int.const_mul (1 / 2)),
            intervalIntegral.integral_const_mul]
        have hpoly : ∫ t in (0 : ℝ)..6, (6 - t) * ν.real C = 18 * ν.real C := by
          have h6 : ∫ x in (0 : ℝ)..6, (6 - x) = 18 := by
            rw [intervalIntegral.integral_sub (f := fun _ => (6 : ℝ)) (g := fun x => x)
              intervalIntegrable_const (continuous_id.intervalIntegrable 0 6),
              intervalIntegral.integral_const, integral_id]
            norm_num
          rw [intervalIntegral.integral_mul_const, h6]
        rw [hsplit_int, hpoly]
        simp only [shiftLoss]
        field_simp [hν_real_pos.ne']; ring
      linarith [hbary_snd_val, hD₀]
    -- Step 7: Contraction of shiftLoss for all w = (u j.castSucc, 0)
    let uT : Fin m → E × ℝ := fun j => (u j.castSucc, 0)
    have hinv_T : ∀ (j : Fin m) (t : ℝ), Measure.map (fun p : E × ℝ => p + t • uT j) nuT = nuT := by
      intro j t
      have heq : (fun p : E × ℝ => p + t • uT j) = Prod.map (fun y : E => y + t • u j.castSucc) id := by
        ext ⟨y, h⟩ <;> simp [uT]
      have hf_meas : Measurable (fun y : E => y + t • u j.castSucc) :=
        (continuous_id.add continuous_const).measurable
      dsimp only [nuT]
      rw [heq, ← Measure.map_prod_map ν volume hf_meas measurable_id,
        hinv j.castSucc t, Measure.map_id]
    have hD_T : ∀ j : Fin m, shiftLoss nuT T (uT j) ≤ 1 := by
      intro j
      refine le_trans ?_ (hD j.castSucc)
      -- Pointwise inequality for each t: nuT (T △ (T - t uT_j)) ≤ 6 * ν (C △ (C - t u_j))
      have hsd_le : ∀ t : ℝ, nuT (symmDiff T ((fun p : E × ℝ => p + t • uT j) ⁻¹' T)) ≤
          6 * ν (symmDiff C ((fun y : E => y + t • u j.castSucc) ⁻¹' C)) := by
        intro t
        set w : E := t • u j.castSucc
        have hTw_open : IsOpen ((fun p : E × ℝ => p + t • uT j) ⁻¹' T) :=
          hT_open.preimage (continuous_id.add continuous_const)
        have hCw_open : IsOpen ((fun y : E => y + w) ⁻¹' C) :=
          hC_open.preimage (continuous_id.add continuous_const)
        rw [Measure.prod_apply (hT_open.measurableSet.symmDiff hTw_open.measurableSet)]
        have hslice : ∀ y : E, volume (Prod.mk y ⁻¹' symmDiff T ((fun p : E × ℝ => p + t • uT j) ⁻¹' T)) =
            ENNReal.ofReal |len y - len (y + w)| := by
          intro y
          have hpre : Prod.mk y ⁻¹' symmDiff T ((fun p : E × ℝ => p + t • uT j) ⁻¹' T) =
              symmDiff (Ioo (0 : ℝ) (len y)) (Ioo (0 : ℝ) (len (y + w))) := by
            ext h; simp [T, uT, w, Set.mem_symmDiff]
          rw [hpre, volume_symmDiff_Ioo_zero (hlen_nn y) (hlen_nn (y + w))]
        simp_rw [hslice]
        -- Bound |len y - len (y + w)| ≤ volume (symmDiff (J y) (J (y + w)))
        have hdiff_le : ∀ y : E, ENNReal.ofReal |len y - len (y + w)| ≤
            ∫⁻ s in Ioo (-3 : ℝ) 3, (symmDiff C ((fun z : E => z + w) ⁻¹' C)).indicator 1 (y + s • u₀) := by
          intro y
          have hJ_symm : volume (symmDiff (J y) (J (y + w))) =
              ∫⁻ s in Ioo (-3 : ℝ) 3, (symmDiff C ((fun z : E => z + w) ⁻¹' C)).indicator 1 (y + s • u₀) := by
            have heq : (symmDiff (J y) (J (y + w))).indicator (1 : ℝ → ENNReal) =
                (Ioo (-3 : ℝ) 3).indicator (fun s => (symmDiff C ((fun z : E => z + w) ⁻¹' C)).indicator 1 (y + s • u₀)) := by
              ext s
              by_cases hs : s ∈ Ioo (-3 : ℝ) 3
              · rw [Set.indicator_of_mem hs]
                have hcomm : y + w + s • u₀ = y + s • u₀ + w := add_right_comm y w (s • u₀)
                by_cases h1 : y + s • u₀ ∈ C <;> by_cases h2 : y + s • u₀ + w ∈ C <;>
                  simp [Set.mem_symmDiff, J, hs.1, hs.2, hcomm, h1, h2]
              · have hnot : s ∉ symmDiff (J y) (J (y + w)) := by
                  rintro (⟨h1, _⟩ | ⟨h2, _⟩)
                  · exact hs h1.1
                  · exact hs h2.1
                rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hs]
            rw [← lintegral_indicator_one ((hJ_open y).measurableSet.symmDiff (hJ_open (y + w)).measurableSet),
              heq, lintegral_indicator measurableSet_Ioo]
          rw [← hJ_symm]
          have hsub1 : J y ⊆ J (y + w) ∪ symmDiff (J y) (J (y + w)) := fun s hs => by
            by_cases h2 : s ∈ J (y + w)
            · exact Or.inl h2
            · exact Or.inr (Or.inl ⟨hs, h2⟩)
          have hsub2 : J (y + w) ⊆ J y ∪ symmDiff (J y) (J (y + w)) := fun s hs => by
            by_cases h1 : s ∈ J y
            · exact Or.inl h1
            · exact Or.inr (Or.inr ⟨hs, h1⟩)
          have hle1 : lenENN y ≤ lenENN (y + w) + volume (symmDiff (J y) (J (y + w))) :=
            (measure_mono hsub1).trans (measure_union_le _ _)
          have hle2 : lenENN (y + w) ≤ lenENN y + volume (symmDiff (J y) (J (y + w))) :=
            (measure_mono hsub2).trans (measure_union_le _ _)
          have hsd_fin : volume (symmDiff (J y) (J (y + w))) ≠ ⊤ :=
            ne_top_of_le_ne_top (by norm_num : (6 : ENNReal) ≠ ⊤)
              (measure_mono (fun s hs => by rcases hs with ⟨h1, _⟩ | ⟨h2, _⟩; exact h1.1; exact h2.1) |>.trans
                (by rw [Real.volume_Ioo]; norm_num))
          have hr1 : len y - len (y + w) ≤ (volume (symmDiff (J y) (J (y + w)))).toReal := by
            have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hlen_ne_top _, hsd_fin⟩) hle1
            rw [ENNReal.toReal_add (hlen_ne_top _) hsd_fin] at this; linarith
          have hr2 : len (y + w) - len y ≤ (volume (symmDiff (J y) (J (y + w)))).toReal := by
            have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hlen_ne_top _, hsd_fin⟩) hle2
            rw [ENNReal.toReal_add (hlen_ne_top _) hsd_fin] at this; linarith
          have habs : |len y - len (y + w)| ≤ (volume (symmDiff (J y) (J (y + w)))).toReal :=
            abs_le.mpr ⟨by linarith, hr1⟩
          calc ENNReal.ofReal |len y - len (y + w)|
              ≤ ENNReal.ofReal (volume (symmDiff (J y) (J (y + w)))).toReal := ENNReal.ofReal_le_ofReal habs
            _ = volume (symmDiff (J y) (J (y + w))) := ENNReal.ofReal_toReal hsd_fin
        calc ∫⁻ y : E, ENNReal.ofReal |len y - len (y + w)| ∂ν
            ≤ ∫⁻ y : E, (∫⁻ s in Ioo (-3 : ℝ) 3, (symmDiff C ((fun z : E => z + w) ⁻¹' C)).indicator 1 (y + s • u₀)) ∂ν :=
              lintegral_mono hdiff_le
          _ = ∫⁻ s in Ioo (-3 : ℝ) 3, ∫⁻ y : E, (symmDiff C ((fun z : E => z + w) ⁻¹' C)).indicator 1 (y + s • u₀) ∂ν := by
              have hm : Measurable (Function.uncurry fun (y : E) (s : ℝ) =>
                  (symmDiff C ((fun z : E => z + w) ⁻¹' C)).indicator (1 : E → ENNReal) (y + s • u₀)) :=
                (measurable_const.indicator (hC_open.measurableSet.symmDiff hCw_open.measurableSet)).comp
                  (measurable_fst.add (measurable_snd.smul measurable_const))
              exact lintegral_lintegral_swap (f := fun (y : E) (s : ℝ) =>
                (symmDiff C ((fun z : E => z + w) ⁻¹' C)).indicator (1 : E → ENNReal) (y + s • u₀)) hm.aemeasurable
          _ = ∫⁻ s in Ioo (-3 : ℝ) 3, ν (symmDiff C ((fun z : E => z + w) ⁻¹' C)) := by
              refine setLIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
              rw [lintegral_add_right_of_map_eq (hinv₀ s),
                lintegral_indicator_one (hC_open.measurableSet.symmDiff hCw_open.measurableSet)]
          _ = 6 * ν (symmDiff C ((fun z : E => z + w) ⁻¹' C)) := by
              rw [setLIntegral_const, Real.volume_Ioo, mul_comm]; congr 1; norm_num
      -- Integrate the pointwise inequality over t ∈ (0, 6)
      have hsd_real_le : ∀ t : ℝ, nuT.real (symmDiff T ((fun p : E × ℝ => p + t • uT j) ⁻¹' T)) ≤
          6 * ν.real (symmDiff C ((fun y : E => y + t • u j.castSucc) ⁻¹' C)) := by
        intro t
        have hfin_sd : ν (symmDiff C ((fun y : E => y + t • u j.castSucc) ⁻¹' C)) ≠ ⊤ := by
          have hsub : symmDiff C ((fun y : E => y + t • u j.castSucc) ⁻¹' C) ⊆
              C ∪ ((fun y : E => y + t • u j.castSucc) ⁻¹' C) := symmDiff_subset_union
          have hle : ν (symmDiff C ((fun y : E => y + t • u j.castSucc) ⁻¹' C)) ≤ ν C + ν C := by
            calc _ ≤ ν (C ∪ ((fun y : E => y + t • u j.castSucc) ⁻¹' C)) := measure_mono hsub
              _ ≤ ν C + ν ((fun y : E => y + t • u j.castSucc) ⁻¹' C) := measure_union_le _ _
              _ = ν C + ν C := by rw [measure_preimage_add_right (hinv j.castSucc t) hC_open.measurableSet]
          exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hν_fin, hν_fin⟩) hle
        have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfin_sd) (hsd_le t)
        simpa [Measure.real, ENNReal.toReal_mul] using h
      -- Measurability & integrability of both sides on (0, 6)
      have hInt_sd : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
          (μ : Measure F) [SigmaFinite μ] (S : Set F) (hSo : IsOpen S) (hSf : μ S ≠ ⊤) (v : F)
          (hinv_v : ∀ t : ℝ, Measure.map (fun y => y + t • v) μ = μ),
          IntervalIntegrable (fun t : ℝ => (6 - t) * μ.real (symmDiff S ((fun y => y + t • v) ⁻¹' S))) volume 0 6 := by
        intro F _ _ _ _ μ _ S hSo hSf v hinv_v
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
        have hS_sd_meas : Measurable (fun t : ℝ => μ (symmDiff S ((fun y => y + t • v) ⁻¹' S))) := by
          have hM1 : MeasurableSet {p : ℝ × F | p.2 ∈ S} := (hSo.preimage continuous_snd).measurableSet
          have hM2 : MeasurableSet {p : ℝ × F | p.2 + p.1 • v ∈ S} :=
            (hSo.preimage (continuous_snd.add (continuous_fst.smul continuous_const))).measurableSet
          have heq : (fun t : ℝ => μ (symmDiff S ((fun y => y + t • v) ⁻¹' S))) =
              fun t => ∫⁻ y : F, (symmDiff {p : ℝ × F | p.2 ∈ S} {p : ℝ × F | p.2 + p.1 • v ∈ S}).indicator 1 (t, y) ∂μ := by
            ext t
            calc μ (symmDiff S ((fun y => y + t • v) ⁻¹' S))
                = ∫⁻ y : F, (symmDiff S ((fun y => y + t • v) ⁻¹' S)).indicator 1 y ∂μ :=
                  (lintegral_indicator_one (hSo.measurableSet.symmDiff
                    (hSo.preimage (continuous_id.add continuous_const)).measurableSet)).symm
              _ = ∫⁻ y : F, (symmDiff {p : ℝ × F | p.2 ∈ S} {p : ℝ × F | p.2 + p.1 • v ∈ S}).indicator 1 (t, y) ∂μ := by
                  refine lintegral_congr fun y => ?_
                  by_cases h1 : y ∈ S <;> by_cases h2 : y + t • v ∈ S <;>
                    simp [Set.indicator_apply, Set.mem_symmDiff, h1, h2]
          rw [heq]
          exact (measurable_const.indicator (hM1.symmDiff hM2)).lintegral_prod_right'
        refine (integrableOn_const (C := 6 * (2 * μ.real S)) (hs := measure_Ioo_lt_top.ne)).mono'
          (((measurable_const.sub measurable_id).mul hS_sd_meas.ennreal_toReal).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hnn : 0 ≤ μ.real (symmDiff S ((fun y => y + t • v) ⁻¹' S)) := ENNReal.toReal_nonneg
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [ht.2]) hnn)]
        have hle : μ.real (symmDiff S ((fun y => y + t • v) ⁻¹' S)) ≤ 2 * μ.real S := by
          have h1 : μ (symmDiff S ((fun y => y + t • v) ⁻¹' S)) ≤ μ S + μ S := by
            calc _ ≤ μ (S ∪ ((fun y => y + t • v) ⁻¹' S)) := measure_mono symmDiff_subset_union
              _ ≤ μ S + μ ((fun y => y + t • v) ⁻¹' S) := measure_union_le _ _
              _ = μ S + μ S := by rw [measure_preimage_add_right (hinv_v t) hSo.measurableSet]
          have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hSf, hSf⟩) h1
          rw [ENNReal.toReal_add hSf hSf] at h2
          simpa [Measure.real, two_mul] using h2
        nlinarith [ht.1, ht.2, hnn]
      have hint_L := hInt_sd (E × ℝ) nuT T hT_open hnuT_fin (uT j) (hinv_T j)
      have hint_R := hInt_sd E ν C hC_open hν_fin (u j.castSucc) (hinv j.castSucc)
      have hmono_int : ∫ t in (0 : ℝ)..6, (6 - t) * nuT.real (symmDiff T ((fun p : E × ℝ => p + t • uT j) ⁻¹' T)) ≤
          6 * ∫ t in (0 : ℝ)..6, (6 - t) * ν.real (symmDiff C ((fun y : E => y + t • u j.castSucc) ⁻¹' C)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by norm_num) hint_L (hint_R.const_mul 6) fun t ht => ?_
        have := mul_le_mul_of_nonneg_left (hsd_real_le t) (by linarith [ht.2] : 0 ≤ 6 - t)
        linarith
      simp only [shiftLoss, hnuT_real]
      have hfac_eq : 1 / (12 * (6 * ν.real C)) *
          (6 * ∫ t in (0 : ℝ)..6, (6 - t) * ν.real (symmDiff C ((fun y : E => y + t • u j.castSucc) ⁻¹' C))) =
          1 / (12 * ν.real C) *
            ∫ t in (0 : ℝ)..6, (6 - t) * ν.real (symmDiff C ((fun y : E => y + t • u j.castSucc) ⁻¹' C)) := by
        field_simp [hν_real_pos.ne']
      calc 1 / (12 * (6 * ν.real C)) *
            ∫ t in (0 : ℝ)..6, (6 - t) * nuT.real (symmDiff T ((fun p : E × ℝ => p + t • uT j) ⁻¹' T))
          ≤ 1 / (12 * (6 * ν.real C)) *
            (6 * ∫ t in (0 : ℝ)..6, (6 - t) * ν.real (symmDiff C ((fun y : E => y + t • u j.castSucc) ⁻¹' C))) :=
            mul_le_mul_of_nonneg_left hmono_int (by positivity)
        _ = 1 / (12 * ν.real C) *
            ∫ t in (0 : ℝ)..6, (6 - t) * ν.real (symmDiff C ((fun y : E => y + t • u j.castSucc) ⁻¹' C)) := hfac_eq
    -- Step 8: Apply IH on T and recover the last sign ε_m ∈ {-1, 1}
    obtain ⟨ε', hε'_sign, hmem_T⟩ := ih (E × ℝ) nuT T hT_open hT_conv hnuT_pos hnuT_fin hInt_T uT hinv_T hD_T
    set y : E := barycenter ν C + ∑ j : Fin m, ε' j • u j.castSucc
    have hy_fst : (barycenter nuT T + ∑ j : Fin m, ε' j • uT j).1 = y := by
      simp [y, uT, hbary_fst, Prod.fst_sum]
    have hy_snd : (barycenter nuT T + ∑ j : Fin m, ε' j • uT j).2 = (barycenter nuT T).2 := by
      simp [uT, Prod.snd_sum]
    have hlen_gt_2 : (2 : ENNReal) < volume (J y) := by
      have hlt : 2 < len y := by
        have hmem_lt : (barycenter nuT T + ∑ j : Fin m, ε' j • uT j).2 <
            len (barycenter nuT T + ∑ j : Fin m, ε' j • uT j).1 := hmem_T.2
        rw [hy_fst, hy_snd] at hmem_lt
        exact lt_of_le_of_lt hbary_snd_ge hmem_lt
      change (2 : ENNReal) < lenENN y
      rw [← hlen_ofReal y]
      have h2 : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
      rw [h2]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt
    have hsign_last : (-1 : ℝ) ∈ J y ∨ (1 : ℝ) ∈ J y :=
      mem_neg_one_or_one_of_convex_measure_gt_two (hJ_sub y) (hJ_conv y) hlen_gt_2
    rcases hsign_last with hneg | hpos
    · refine ⟨Fin.snoc ε' (-1), ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · right; simp
        · intro i; simpa using hε'_sign i
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [← add_assoc]
        exact hneg.2
    · refine ⟨Fin.snoc ε' 1, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · left; simp
        · intro i; simpa using hε'_sign i
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [← add_assoc]
        exact hpos.2

end KomlosPart4

end Section_Part4

section Section_Part5

open MeasureTheory Real Set Filter Topology OMA.S_aist_optimal_komlos_constant

namespace KomlosPart5

/-- 1D cosine-squared density on `(-C, C)` (matches `part2c_prop26`). -/
noncomputable def qC (C t : ℝ) : ℝ :=
  if |t| < C then (1 / C) * (Real.cos (Real.pi * t / (2 * C))) ^ 2 else 0

/-- Product density on `ℝ^d` (matches `part2c_prop26`). -/
noncomputable def pC {d : ℕ} (C : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, qC C (x i)

/-- Barycenter (matches `part4_lemma25`). -/
noncomputable def barycenter {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) (C : Set E) : E :=
  (ν.real C)⁻¹ • ∫ y in C, y ∂ν

/-- Shift loss (matches `part4_lemma25`). -/
noncomputable def shiftLoss {E : Type} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] (ν : Measure E) (C : Set E) (u : E) : ℝ :=
  (1 / (12 * ν.real C)) *
    ∫ t in (0 : ℝ)..6, (6 - t) * ν.real (symmDiff C ((fun y => y + t • u) ⁻¹' C))

/-- Exponential measure `e^{-z} dz` on `ℝ`. -/
noncomputable def expMeas : Measure ℝ :=
  volume.withDensity (fun z => ENNReal.ofReal (Real.exp (-z)))

lemma sigmaFinite_expMeas : SigmaFinite expMeas := by
  refine ⟨⟨{
    set := fun n : ℕ => Icc (-(n : ℝ)) n
    set_mem := fun _ => trivial
    finite := fun n => by
      rw [expMeas, withDensity_apply _ measurableSet_Icc]
      calc ∫⁻ z in Icc (-(n : ℝ)) n, ENNReal.ofReal (Real.exp (-z))
          ≤ ∫⁻ z in Icc (-(n : ℝ)) n, ENNReal.ofReal (Real.exp n) := by
            refine setLIntegral_mono' measurableSet_Icc fun z hz => ?_
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hz.1]))
        _ = ENNReal.ofReal (Real.exp n) * volume (Icc (-(n : ℝ)) n) := setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top
    spanning := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact ⟨n, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  }⟩⟩

/-- Tail measure of `expMeas` on `(a, ∞)`. -/
lemma expMeas_Ioi (a : ℝ) : expMeas (Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
  let s : ℕ → Set ℝ := fun n => Ioo a (a + (n : ℝ) + 1)
  have hs_mono : Monotone s := fun i j hij z hz => by
    have hij' : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    exact ⟨hz.1, by linarith [hz.2]⟩
  have hs_union : ⋃ n : ℕ, s n = Ioi a := by
    ext z
    simp only [Set.mem_iUnion, s, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨n, h1, _⟩; exact h1
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_gt (z - a)
      exact ⟨n, hz, by linarith⟩
  have hval : ∀ n : ℕ, expMeas (s n) = ENNReal.ofReal (Real.exp (-a) - Real.exp (-(a + (n : ℝ) + 1))) := by
    intro n
    rw [expMeas, withDensity_apply _ measurableSet_Ioo]
    have hle : a ≤ a + (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hint : IntegrableOn (fun z : ℝ => Real.exp (-z)) (Ioo a (a + (n : ℝ) + 1)) volume :=
      (Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z => (Real.exp_pos _).le),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := a + (n : ℝ) + 1)
      (f := fun z : ℝ => -Real.exp (-z)) (f' := fun z : ℝ => Real.exp (-z))
      (fun z _ => by
        have h : HasDerivAt (fun w : ℝ => -Real.exp (-w)) (-(Real.exp (-z) * -1)) z :=
          ((Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)).neg
        refine h.congr_deriv ?_; ring)
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)
    rw [hftc]; congr 1; ring
  have hmeas_sup : expMeas (Ioi a) = ⨆ n : ℕ, expMeas (s n) := by
    let f : ℕ → ℝ → ENNReal := fun n z => (s n).indicator 1 z
    have hfm : ∀ n, Measurable (f n) := fun n => measurable_const.indicator measurableSet_Ioo
    have hfmono : Monotone f := fun i j hij z => by
      by_cases hz : z ∈ s i
      · simp [f, hz, hs_mono hij hz]
      · simp [f, hz]
    have hsup_ind : (fun z : ℝ => ⨆ n : ℕ, f n z) = (Ioi a).indicator 1 := by
      ext z
      by_cases hz : z ∈ Ioi a
      · rw [Set.indicator_of_mem hz]
        apply le_antisymm
        · refine iSup_le fun n => ?_
          by_cases hzn : z ∈ s n <;> simp [f, hzn]
        · have hmem : z ∈ ⋃ n, s n := hs_union.symm ▸ hz
          rcases Set.mem_iUnion.mp hmem with ⟨n, hzn⟩
          calc (1 : ENNReal) = f n z := by simp [f, hzn]
            _ ≤ ⨆ k, f k z := le_iSup (fun k => f k z) n
      · rw [Set.indicator_of_notMem hz]
        have hzero : ∀ n, f n z = 0 := fun n =>
          Set.indicator_of_notMem (fun h => hz (hs_union ▸ Set.mem_iUnion.mpr ⟨n, h⟩)) _
        simp [hzero]
    calc expMeas (Ioi a)
        = ∫⁻ z, (Ioi a).indicator 1 z ∂expMeas := (lintegral_indicator_one measurableSet_Ioi).symm
      _ = ∫⁻ z, ⨆ n : ℕ, f n z ∂expMeas := by rw [← hsup_ind]
      _ = ⨆ n : ℕ, ∫⁻ z, f n z ∂expMeas := lintegral_iSup hfm hfmono
      _ = ⨆ n : ℕ, expMeas (s n) := by
          congr 1; ext n; exact lintegral_indicator_one measurableSet_Ioo
  have htend1 : Tendsto (fun n : ℕ => expMeas (s n)) atTop (𝓝 (⨆ n : ℕ, expMeas (s n))) :=
    tendsto_atTop_iSup fun i j hij => measure_mono (hs_mono hij)
  have htend_arg : Tendsto (fun n : ℕ => -(a + (n : ℝ) + 1)) atTop atBot := by
    rw [Filter.tendsto_atBot]
    intro M
    obtain ⟨N, hN⟩ := exists_nat_gt (-M - a)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have htend_exp : Tendsto (fun n : ℕ => Real.exp (-(a + (n : ℝ) + 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp htend_arg
  have htend2 : Tendsto (fun n : ℕ => expMeas (s n)) atTop (𝓝 (ENNReal.ofReal (Real.exp (-a)))) := by
    simp_rw [hval]
    have hsub : Tendsto (fun n : ℕ => Real.exp (-a) - Real.exp (-(a + (n : ℝ) + 1))) atTop (𝓝 (Real.exp (-a))) := by
      simpa using tendsto_const_nhds.sub htend_exp
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
  rw [hmeas_sup]
  exact tendsto_nhds_unique htend1 htend2

/-- Symmetric difference measure of two half-lines `(a, ∞)` and `(b, ∞)` under `expMeas`. -/
lemma expMeas_symmDiff_Ioi (a b : ℝ) :
    expMeas (symmDiff (Ioi a) (Ioi b)) = ENNReal.ofReal |Real.exp (-a) - Real.exp (-b)| := by
  have hle_case : ∀ u v : ℝ, u ≤ v →
      expMeas (symmDiff (Ioi u) (Ioi v)) = ENNReal.ofReal (Real.exp (-u) - Real.exp (-v)) := by
    intro u v huv
    have hsd : symmDiff (Ioi u) (Ioi v) = Ioc u v := by
      ext z
      simp only [Set.mem_symmDiff, Set.mem_Ioi, Set.mem_Ioc]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, le_of_not_gt h2⟩
        · linarith
      · rintro ⟨h1, h2⟩
        exact Or.inl ⟨h1, not_lt.mpr h2⟩
    have hunion : Ioi u = Ioc u v ∪ Ioi v := by
      ext z; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro h; by_cases hv : z ≤ v; exact Or.inl ⟨h, hv⟩; exact Or.inr (lt_of_not_ge hv)
      · rintro (⟨h, _⟩ | h); exact h; linarith
    have hdisj : Disjoint (Ioc u v) (Ioi v) := Set.disjoint_left.mpr fun z h1 h2 => not_lt.mpr h1.2 h2
    have hadd : expMeas (Ioi u) = expMeas (Ioc u v) + expMeas (Ioi v) := by
      rw [hunion, measure_union hdisj measurableSet_Ioi]
    rw [expMeas_Ioi u, expMeas_Ioi v] at hadd
    rw [hsd]
    have hsub : ENNReal.ofReal (Real.exp (-u) - Real.exp (-v)) + ENNReal.ofReal (Real.exp (-v)) =
        ENNReal.ofReal (Real.exp (-u)) := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (Real.exp_pos _).le]
      ring_nf
    exact ENNReal.add_left_inj ENNReal.ofReal_ne_top |>.mp (hadd.symm.trans hsub.symm)
  rcases le_total a b with hab | hba
  · rw [hle_case a b hab, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
  · rw [symmDiff_comm, hle_case b a hba, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]

/-- First-moment tail bound under `expMeas`: `∫⁻ z in Ioi a, |z| ∂expMeas ≤ (|a| + 1) e^{-a}`. -/
lemma lintegral_abs_expMeas_Ioi (a : ℝ) :
    ∫⁻ z in Ioi a, ENNReal.ofReal |z| ∂expMeas ≤ ENNReal.ofReal ((|a| + 1) * Real.exp (-a)) := by
  have h1 : ∫⁻ z in Ioi a, ENNReal.ofReal |z| ∂expMeas ≤
      ∫⁻ z in Ioi a, (ENNReal.ofReal |a| + ENNReal.ofReal (z - a)) ∂expMeas := by
    refine setLIntegral_mono' measurableSet_Ioi fun z hz => ?_
    rw [← ENNReal.ofReal_add (abs_nonneg a) (sub_nonneg.mpr hz.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |z| = |a + (z - a)| := by ring_nf
      _ ≤ |a| + |z - a| := abs_add_le _ _
      _ = |a| + (z - a) := by rw [abs_of_nonneg (sub_nonneg.mpr hz.le)]
  have h2 : ∫⁻ z in Ioi a, (ENNReal.ofReal |a| + ENNReal.ofReal (z - a)) ∂expMeas =
      ENNReal.ofReal |a| * expMeas (Ioi a) + ∫⁻ z in Ioi a, ENNReal.ofReal (z - a) ∂expMeas := by
    rw [lintegral_add_left measurable_const, setLIntegral_const]
  -- Bound ∫⁻ z in Ioi a, (z - a) ∂expMeas ≤ exp(-a) via monotone exhaustion
  have h3 : ∫⁻ z in Ioi a, ENNReal.ofReal (z - a) ∂expMeas ≤ ENNReal.ofReal (Real.exp (-a)) := by
    let g : ℕ → ℝ → ENNReal := fun n z =>
      (Ioo a (a + (n : ℝ) + 1)).indicator (fun w => ENNReal.ofReal (w - a)) z
    have hg_meas : ∀ n, Measurable (g n) := fun n =>
      (ENNReal.measurable_ofReal.comp (measurable_id.sub measurable_const)).indicator measurableSet_Ioo
    have hg_mono : Monotone g := fun i j hij z => by
      have hij' : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
      by_cases hz : z ∈ Ioo a (a + (i : ℝ) + 1)
      · have hz' : z ∈ Ioo a (a + (j : ℝ) + 1) := ⟨hz.1, by linarith [hz.2]⟩
        simp [g, hz, hz']
      · simp [g, hz]
    have hg_sup : (fun z => ⨆ n, g n z) = (Ioi a).indicator (fun w => ENNReal.ofReal (w - a)) := by
      ext z
      by_cases hz : z ∈ Ioi a
      · rw [Set.indicator_of_mem hz]
        apply le_antisymm
        · refine iSup_le fun n => ?_
          by_cases hzn : z ∈ Ioo a (a + (n : ℝ) + 1)
          · simp [g, hzn]
          · simp [g, hzn]
        · obtain ⟨n, hn⟩ := exists_nat_gt (z - a)
          have hzn : z ∈ Ioo a (a + (n : ℝ) + 1) := ⟨hz, by linarith⟩
          calc ENNReal.ofReal (z - a) = g n z := by simp [g, hzn]
            _ ≤ ⨆ k, g k z := le_iSup (fun k => g k z) n
      · rw [Set.indicator_of_notMem hz]
        have hzero : ∀ n, g n z = 0 := fun n =>
          Set.indicator_of_notMem (fun h => hz h.1) _
        simp [hzero]
    rw [← lintegral_indicator measurableSet_Ioi, ← hg_sup, lintegral_iSup hg_meas hg_mono]
    refine iSup_le fun n => ?_
    rw [lintegral_indicator measurableSet_Ioo]
    have hm_exp : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (-z))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp continuous_neg).measurable
    have hm_sub : Measurable (fun z : ℝ => ENNReal.ofReal (z - a)) :=
      ENNReal.measurable_ofReal.comp (measurable_id.sub measurable_const)
    rw [expMeas, restrict_withDensity measurableSet_Ioo,
      lintegral_withDensity_eq_lintegral_mul _ hm_exp hm_sub]
    have hle : a ≤ a + (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hprod_eq : ∀ z ∈ Ioo a (a + (n : ℝ) + 1),
        ENNReal.ofReal (Real.exp (-z)) * ENNReal.ofReal (z - a) =
          ENNReal.ofReal (Real.exp (-z) * (z - a)) := fun z _ =>
      (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
    simp only [Pi.mul_apply]
    rw [setLIntegral_congr_fun measurableSet_Ioo hprod_eq]
    have hcont : Continuous (fun z : ℝ => Real.exp (-z) * (z - a)) :=
      (Real.continuous_exp.comp continuous_neg).mul (continuous_id.sub continuous_const)
    have hint : IntegrableOn (fun z : ℝ => Real.exp (-z) * (z - a)) (Ioo a (a + (n : ℝ) + 1)) volume :=
      hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hz.1.le)),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := a + (n : ℝ) + 1)
      (f := fun z : ℝ => -((z - a) + 1) * Real.exp (-z))
      (fun z _ => by
        have h1 : HasDerivAt (fun w : ℝ => -((w - a) + 1)) (-1) z := by
          have ha := ((hasDerivAt_id z).sub (hasDerivAt_const z a)).add (hasDerivAt_const z 1)
          exact ha.neg.congr_deriv (by ring)
        have h2 : HasDerivAt (fun w : ℝ => Real.exp (-w)) (-Real.exp (-z)) z := by
          have hb := (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
          exact hb.congr_deriv (by ring)
        exact (h1.mul h2).congr_deriv (by ring))
      (hcont.intervalIntegrable _ _)
    rw [hftc]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpos_tail : 0 ≤ ((n : ℝ) + 2) * Real.exp (-(a + (n : ℝ) + 1)) := by positivity
    have hsimp : -((a + (n : ℝ) + 1 - a) + 1) * Real.exp (-(a + (n : ℝ) + 1)) - -((a - a) + 1) * Real.exp (-a) =
        Real.exp (-a) - ((n : ℝ) + 2) * Real.exp (-(a + (n : ℝ) + 1)) := by ring
    linarith
  calc ∫⁻ z in Ioi a, ENNReal.ofReal |z| ∂expMeas
      ≤ ENNReal.ofReal |a| * expMeas (Ioi a) + ∫⁻ z in Ioi a, ENNReal.ofReal (z - a) ∂expMeas := h1.trans_eq h2
    _ ≤ ENNReal.ofReal |a| * ENNReal.ofReal (Real.exp (-a)) + ENNReal.ofReal (Real.exp (-a)) := by
        rw [expMeas_Ioi a]; exact add_le_add le_rfl h3
    _ = ENNReal.ofReal ((|a| + 1) * Real.exp (-a)) := by
        rw [← ENNReal.ofReal_mul (abs_nonneg a),
          ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg a) (Real.exp_pos _).le) (Real.exp_pos _).le]
        congr 1; ring

/-- Convexity of `-log (cos θ)` on `(-π/2, π/2)`. -/
lemma convexOn_neg_log_cos :
    ConvexOn ℝ (Ioo (-(Real.pi / 2)) (Real.pi / 2)) (fun θ : ℝ => -Real.log (Real.cos θ)) := by
  have hd1 : ∀ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (fun t : ℝ => -Real.log (Real.cos t)) (Real.sin θ / Real.cos θ) θ := by
    intro θ hθ
    have hpos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
    have h := ((Real.hasDerivAt_cos θ).log hpos.ne').neg
    refine h.congr_deriv ?_; ring
  have hd2 : ∀ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (deriv (fun t : ℝ => -Real.log (Real.cos t))) (1 / Real.cos θ ^ 2) θ := by
    intro θ hθ
    have hpos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
    have hev : deriv (fun t : ℝ => -Real.log (Real.cos t)) =ᶠ[𝓝 θ] (fun t => Real.sin t / Real.cos t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
      exact (hd1 t ht).deriv
    have hdiv : HasDerivAt (fun t : ℝ => Real.sin t / Real.cos t) (1 / Real.cos θ ^ 2) θ := by
      have h := (Real.hasDerivAt_sin θ).div (Real.hasDerivAt_cos θ) hpos.ne'
      refine h.congr_deriv ?_
      have hpyth : Real.cos θ * Real.cos θ - Real.sin θ * -Real.sin θ = 1 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [hpyth]
    exact hdiv.congr_of_eventuallyEq hev
  refine convexOn_of_deriv2_nonneg (convex_Ioo _ _) ?_ ?_ ?_ ?_
  · intro θ hθ; exact (hd1 θ hθ).continuousAt.continuousWithinAt
  · intro θ hθ; rw [interior_Ioo] at hθ; exact (hd1 θ hθ).differentiableAt.differentiableWithinAt
  · intro θ hθ; rw [interior_Ioo] at hθ; exact (hd2 θ hθ).differentiableAt.differentiableWithinAt
  · intro θ hθ
    rw [interior_Ioo] at hθ
    change 0 ≤ deriv (deriv (fun t : ℝ => -Real.log (Real.cos t))) θ
    rw [(hd2 θ hθ).deriv]
    positivity

/-- Elementary inequality: for `0 < u ≤ 1`, `(|-log u| + 1) * u ≤ 2`. -/
lemma neg_log_mul_le_two {u : ℝ} (hu_pos : 0 < u) (hu_le : u ≤ 1) :
    (|-Real.log u| + 1) * u ≤ 2 := by
  have hlog_nonpos : Real.log u ≤ 0 := Real.log_nonpos hu_pos.le hu_le
  rw [abs_of_nonneg (by linarith : 0 ≤ -Real.log u)]
  have hinv_pos : 0 < u⁻¹ := inv_pos.mpr hu_pos
  have hlog_inv : -Real.log u = Real.log (u⁻¹) := by rw [Real.log_inv]
  have hle : Real.log (u⁻¹) ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
  have hmul : (-Real.log u) * u ≤ 1 - u := by
    rw [hlog_inv]
    have h := mul_le_mul_of_nonneg_right hle hu_pos.le
    rwa [sub_mul, inv_mul_cancel₀ hu_pos.ne', one_mul] at h
  linarith

/-- Main upper-bound theorem: instantiating Akbas–Sra Lemma 2.5 on the epigraph of the
product cosine-squared density `pC C₀` at `C₀ = 690129 / 100000` yields `Balances C₀`. -/
theorem balances_C0
    (hpC_nonneg : ∀ {d : ℕ} {C : ℝ}, 0 < C → ∀ x : Fin d → ℝ, 0 ≤ pC C x)
    (hpC_int : ∀ {d : ℕ} {C : ℝ}, 0 < C → Integrable (pC C : (Fin d → ℝ) → ℝ) volume)
    (hpC_val : ∀ {d : ℕ} {C : ℝ}, 0 < C → ∫ x : Fin d → ℝ, pC C x = 1)
    (hprop : ∀ {d : ℕ} {C : ℝ} (hC : 0 < C) {h : Fin d → ℝ} (hh : ∀ i, |h i| ≤ C),
      ∫ x : Fin d → ℝ, |pC C x - pC C (x - h)| ≤
        (4 / Real.sqrt (2 * Real.pi)) *
          ∫ s in (0 : ℝ)..(Real.pi * Real.sqrt (∑ i : Fin d, h i ^ 2) / (2 * C)),
            Real.exp (-s ^ 2 / 2))
    (hscalar :
      let C₀ : ℝ := 690129 / 100000
      (1 / 12 : ℝ) * ∫ t in (0 : ℝ)..6,
        (6 - t) * ((4 / Real.sqrt (2 * Real.pi)) *
          ∫ s in (0 : ℝ)..(Real.pi * t / (2 * C₀)), Real.exp (-s ^ 2 / 2)) ≤ 1)
    (hind : ∀ (m : ℕ) (E : Type)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
      (ν : Measure E) [SigmaFinite ν] (C : Set E),
      IsOpen C → Convex ℝ C → 0 < ν C → ν C ≠ ⊤ → IntegrableOn id C ν →
      ∀ u : Fin m → E,
        (∀ j (t : ℝ), Measure.map (fun y => y + t • u j) ν = ν) →
        (∀ j, shiftLoss ν C (u j) ≤ 1) →
        ∃ ε : Fin m → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧ barycenter ν C + ∑ j, ε j • u j ∈ C) :
    Balances (690129 / 100000) := by
  intro d n v hv_norm
  set C₀ : ℝ := 690129 / 100000 with hC₀_def
  have hC₀ : 0 < C₀ := by positivity
  have h6_le_C₀ : (6 : ℝ) ≤ C₀ := by rw [hC₀_def]; norm_num
  have h1_le_C₀ : (1 : ℝ) ≤ C₀ := by rw [hC₀_def]; norm_num
  letI : SigmaFinite expMeas := sigmaFinite_expMeas
  let ν₀ : Measure ((Fin d → ℝ) × ℝ) := (volume : Measure (Fin d → ℝ)).prod expMeas
  let Q : Set (Fin d → ℝ) := {x | ∀ i : Fin d, |x i| < C₀}
  let Cset : Set ((Fin d → ℝ) × ℝ) := {p | p.1 ∈ Q ∧ -Real.log (pC C₀ p.1) < p.2}
  -- Helper facts about Q and pC C₀ on Q
  have hQ_open : IsOpen Q := by
    have hEq : Q = ⋂ i : Fin d, {x : Fin d → ℝ | |x i| < C₀} := by ext x; simp [Q]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp (continuous_apply i)) continuous_const
  have hQ_conv : Convex ℝ Q := by
    intro x hx y hy a b ha hb hab i
    simp only [Q, Set.mem_setOf_eq] at hx hy ⊢
    calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * C₀ + b * C₀ := by
          by_cases ha0 : a = 0
          · have hb1 : b = 1 := by linarith
            rw [ha0, hb1]; simpa using hy i
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have h1 : a * |x i| < a * C₀ := mul_lt_mul_of_pos_left (hx i) ha_pos
            have h2 : b * |y i| ≤ b * C₀ := mul_le_mul_of_nonneg_left (hy i).le hb
            linarith
      _ = C₀ := by rw [← add_mul, hab, one_mul]
  have hpC_pos_Q : ∀ x ∈ Q, 0 < pC C₀ x := by
    intro x hx
    refine Finset.prod_pos fun i _ => ?_
    have hxi : |x i| < C₀ := hx i
    simp only [qC, hxi, ↓reduceIte]
    have harg : Real.pi * x i / (2 * C₀) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      rcases abs_lt.mp hxi with ⟨h1, h2⟩
      constructor
      · rw [show -(Real.pi / 2) = Real.pi * (-C₀) / (2 * C₀) by field_simp [hC₀.ne']]
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h1 Real.pi_pos) (by positivity)
      · rw [show Real.pi / 2 = Real.pi * C₀ / (2 * C₀) by field_simp [hC₀.ne']]
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h2 Real.pi_pos) (by positivity)
    exact mul_pos (by positivity) (sq_pos_of_pos (Real.cos_pos_of_mem_Ioo harg))
  have hpC_zero_notQ : ∀ x, x ∉ Q → pC C₀ x = 0 := by
    intro x hx
    simp only [Q, Set.mem_setOf_eq, not_forall] at hx
    obtain ⟨i₀, hi₀⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [qC, hi₀])
  have hpC_le_one : ∀ x : Fin d → ℝ, pC C₀ x ≤ 1 := by
    intro x
    refine Finset.prod_le_one (fun i _ => ?_) (fun i _ => ?_)
    · by_cases h : |x i| < C₀ <;> simp [qC, h] <;> positivity
    · by_cases h : |x i| < C₀
      · simp only [qC, h, ↓reduceIte]
        have hc1 : Real.cos (Real.pi * x i / (2 * C₀)) ^ 2 ≤ 1 := Real.cos_sq_le_one _
        have hinv : 1 / C₀ ≤ 1 := (div_le_one hC₀).mpr h1_le_C₀
        nlinarith [sq_nonneg (Real.cos (Real.pi * x i / (2 * C₀)))]
      · simp [qC, h]
  have hpC_cont_Q : ContinuousOn (pC C₀) Q := by
    refine continuousOn_finset_prod Finset.univ fun i _ => ?_
    have hcont : ContinuousOn (fun x : Fin d → ℝ => (1 / C₀) * Real.cos (Real.pi * x i / (2 * C₀)) ^ 2) Q :=
      (continuous_const.mul ((Real.continuous_cos.comp
        ((continuous_const.mul (continuous_apply i)).div_const _)).pow 2)).continuousOn
    refine hcont.congr fun x hx => ?_
    simp [qC, hx i]
  -- Step 1: Cset is open
  have hCset_open : IsOpen Cset := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨x₀, z₀⟩ ⟨hx₀, hz₀⟩
    have hp_at : ContinuousAt (fun p : (Fin d → ℝ) × ℝ => pC C₀ p.1) (x₀, z₀) :=
      (hpC_cont_Q.continuousAt (hQ_open.mem_nhds hx₀)).comp continuous_fst.continuousAt
    have hcont_at : ContinuousAt (fun p : (Fin d → ℝ) × ℝ => -Real.log (pC C₀ p.1)) (x₀, z₀) :=
      (hp_at.log (hpC_pos_Q x₀ hx₀).ne').neg
    have hopen1 : ∀ᶠ p : (Fin d → ℝ) × ℝ in 𝓝 (x₀, z₀), p.1 ∈ Q :=
      (hQ_open.preimage continuous_fst).mem_nhds hx₀
    have hopen2 : ∀ᶠ p : (Fin d → ℝ) × ℝ in 𝓝 (x₀, z₀), -Real.log (pC C₀ p.1) < p.2 := by
      have hdiff : ContinuousAt (fun p : (Fin d → ℝ) × ℝ => p.2 - (-Real.log (pC C₀ p.1))) (x₀, z₀) :=
        continuous_snd.continuousAt.sub hcont_at
      have hpos : (0 : ℝ) < z₀ - (-Real.log (pC C₀ x₀)) := by linarith
      filter_upwards [hdiff.eventually (isOpen_Ioi.mem_nhds hpos)] with p hp
      have hp' : (0 : ℝ) < p.2 - (-Real.log (pC C₀ p.1)) := hp
      linarith
    filter_upwards [hopen1, hopen2] with p hp1 hp2 using ⟨hp1, hp2⟩
  -- Step 2: Cset is convex
  have hCset_conv : Convex ℝ Cset := by
    rintro ⟨x, z₁⟩ ⟨hx, hz₁⟩ ⟨y, z₂⟩ ⟨hy, hz₂⟩ a b ha hb hab
    have hxy_Q : a • x + b • y ∈ Q := hQ_conv hx hy ha hb hab
    refine ⟨hxy_Q, ?_⟩
    have hlog_eq : ∀ w ∈ Q, -Real.log (pC C₀ w) =
        ∑ i : Fin d, (Real.log C₀ + 2 * (-Real.log (Real.cos (Real.pi * w i / (2 * C₀))))) := by
      intro w hw
      have hpos_i : ∀ i : Fin d, qC C₀ (w i) ≠ 0 := by
        intro i
        have hwi : |w i| < C₀ := hw i
        simp only [qC, hwi, ↓reduceIte]
        have harg : Real.pi * w i / (2 * C₀) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
          rcases abs_lt.mp hwi with ⟨h1, h2⟩
          constructor
          · rw [show -(Real.pi / 2) = Real.pi * (-C₀) / (2 * C₀) by field_simp [hC₀.ne']]
            exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h1 Real.pi_pos) (by positivity)
          · rw [show Real.pi / 2 = Real.pi * C₀ / (2 * C₀) by field_simp [hC₀.ne']]
            exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h2 Real.pi_pos) (by positivity)
        exact (mul_pos (by positivity) (sq_pos_of_pos (Real.cos_pos_of_mem_Ioo harg))).ne'
      rw [pC, Real.log_prod (fun i _ => hpos_i i), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hwi : |w i| < C₀ := hw i
      simp only [qC, hwi, ↓reduceIte]
      have harg : Real.pi * w i / (2 * C₀) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        rcases abs_lt.mp hwi with ⟨h1, h2⟩
        constructor
        · rw [show -(Real.pi / 2) = Real.pi * (-C₀) / (2 * C₀) by field_simp [hC₀.ne']]
          exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h1 Real.pi_pos) (by positivity)
        · rw [show Real.pi / 2 = Real.pi * C₀ / (2 * C₀) by field_simp [hC₀.ne']]
          exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h2 Real.pi_pos) (by positivity)
      have hcpos : 0 < Real.cos (Real.pi * w i / (2 * C₀)) := Real.cos_pos_of_mem_Ioo harg
      rw [Real.log_mul (by positivity) (sq_pos_of_pos hcpos).ne', one_div, Real.log_inv, Real.log_pow]
      push_cast; ring
    have hlog_le : -Real.log (pC C₀ (a • x + b • y)) ≤ a * (-Real.log (pC C₀ x)) + b * (-Real.log (pC C₀ y)) := by
      rw [hlog_eq _ hxy_Q, hlog_eq x hx, hlog_eq y hy, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have harg_x : Real.pi * x i / (2 * C₀) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        rcases abs_lt.mp (hx i) with ⟨h1, h2⟩
        constructor
        · rw [show -(Real.pi / 2) = Real.pi * (-C₀) / (2 * C₀) by field_simp [hC₀.ne']]
          exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h1 Real.pi_pos) (by positivity)
        · rw [show Real.pi / 2 = Real.pi * C₀ / (2 * C₀) by field_simp [hC₀.ne']]
          exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h2 Real.pi_pos) (by positivity)
      have harg_y : Real.pi * y i / (2 * C₀) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        rcases abs_lt.mp (hy i) with ⟨h1, h2⟩
        constructor
        · rw [show -(Real.pi / 2) = Real.pi * (-C₀) / (2 * C₀) by field_simp [hC₀.ne']]
          exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h1 Real.pi_pos) (by positivity)
        · rw [show Real.pi / 2 = Real.pi * C₀ / (2 * C₀) by field_simp [hC₀.ne']]
          exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h2 Real.pi_pos) (by positivity)
      have hlin : Real.pi * (a • x + b • y) i / (2 * C₀) =
          a • (Real.pi * x i / (2 * C₀)) + b • (Real.pi * y i / (2 * C₀)) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hlin]
      have hconv := convexOn_neg_log_cos.2 harg_x harg_y ha hb hab
      simp only [smul_eq_mul] at hconv ⊢
      have hconst : Real.log C₀ = a * Real.log C₀ + b * Real.log C₀ := by
        rw [← add_mul, hab, one_mul]
      linarith
    have hstrict : a * (-Real.log (pC C₀ x)) + b * (-Real.log (pC C₀ y)) < a * z₁ + b * z₂ := by
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; simpa using hz₂
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * (-Real.log (pC C₀ x)) < a * z₁ := mul_lt_mul_of_pos_left hz₁ ha_pos
        have h2 : b * (-Real.log (pC C₀ y)) ≤ b * z₂ := mul_le_mul_of_nonneg_left hz₂.le hb
        linarith
    exact lt_of_le_of_lt hlog_le hstrict
  -- Step 3: ν₀ Cset = 1
  have hslice_Cset : ∀ x : Fin d → ℝ, expMeas (Prod.mk x ⁻¹' Cset) = ENNReal.ofReal (pC C₀ x) := by
    intro x
    by_cases hx : x ∈ Q
    · have hpre : Prod.mk x ⁻¹' Cset = Ioi (-Real.log (pC C₀ x)) := by
        ext z; simp [Cset, hx]
      rw [hpre, expMeas_Ioi, neg_neg, Real.exp_log (hpC_pos_Q x hx)]
    · have hpre : Prod.mk x ⁻¹' Cset = ∅ := by
        ext z; simp [Cset, hx]
      rw [hpre, measure_empty, hpC_zero_notQ x hx, ENNReal.ofReal_zero]
  have hν₀_Cset : ν₀ Cset = 1 := by
    dsimp only [ν₀]
    rw [Measure.prod_apply hCset_open.measurableSet]
    simp_rw [hslice_Cset]
    rw [← ofReal_integral_eq_lintegral_ofReal (hpC_int hC₀) (ae_of_all _ (hpC_nonneg hC₀)),
      hpC_val hC₀, ENNReal.ofReal_one]
  have hν₀_pos : 0 < ν₀ Cset := by rw [hν₀_Cset]; norm_num
  have hν₀_fin : ν₀ Cset ≠ ⊤ := by rw [hν₀_Cset]; exact ENNReal.one_ne_top
  have hν₀_real : ν₀.real Cset = 1 := by simp [Measure.real, hν₀_Cset]
  -- Step 4: IntegrableOn id Cset ν₀
  have hInt_fst : IntegrableOn Prod.fst Cset ν₀ := by
    refine (integrableOn_const (C := C₀) (hs := hν₀_fin)).mono' continuous_fst.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hCset_open.measurableSet] with p hp
    rw [pi_norm_le_iff_of_nonneg hC₀.le]
    intro i
    exact (hp.1 i).le
  have hInt_snd : IntegrableOn Prod.snd Cset ν₀ := by
    refine ⟨continuous_snd.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hQ_vol_fin : volume Q < ⊤ := by
      have hQ_eq : Q = Set.univ.pi (fun _ : Fin d => Ioo (-C₀) C₀) := by
        ext x; simp [Q, abs_lt]
      rw [hQ_eq]
      change Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) (Set.univ.pi (fun _ : Fin d => Ioo (-C₀) C₀)) < ⊤
      rw [Measure.pi_pi]
      refine ENNReal.prod_lt_top fun _ _ => measure_Ioo_lt_top
    have hlint_le : ∫⁻ p in Cset, ‖p.2‖ₑ ∂ν₀ ≤ 2 * volume Q := by
      have heq_ind : ∫⁻ p in Cset, ‖p.2‖ₑ ∂ν₀ =
          ∫⁻ p, Cset.indicator (fun q : (Fin d → ℝ) × ℝ => ENNReal.ofReal |q.2|) p ∂ν₀ := by
        rw [← lintegral_indicator hCset_open.measurableSet]
        refine lintegral_congr fun p => ?_
        by_cases hp : p ∈ Cset <;> simp [hp, Real.enorm_eq_ofReal_abs]
      rw [heq_ind]
      dsimp only [ν₀]
      have hm : Measurable (fun p : (Fin d → ℝ) × ℝ =>
          Cset.indicator (fun q : (Fin d → ℝ) × ℝ => ENNReal.ofReal |q.2|) p) :=
        (ENNReal.measurable_ofReal.comp (continuous_abs.comp continuous_snd).measurable).indicator
          hCset_open.measurableSet
      rw [lintegral_prod _ hm.aemeasurable]
      calc ∫⁻ x : Fin d → ℝ, ∫⁻ z : ℝ, Cset.indicator (fun q => ENNReal.ofReal |q.2|) (x, z) ∂expMeas
          ≤ ∫⁻ x : Fin d → ℝ, Q.indicator (fun _ => (2 : ENNReal)) x := by
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ Q
            · rw [Set.indicator_of_mem hx]
              have hslice_eq : (fun z : ℝ => Cset.indicator (fun q => ENNReal.ofReal |q.2|) (x, z)) =
                  (Ioi (-Real.log (pC C₀ x))).indicator (fun z => ENNReal.ofReal |z|) := by
                ext z; by_cases hz : -Real.log (pC C₀ x) < z <;> simp [Cset, hx, hz]
              rw [hslice_eq, lintegral_indicator measurableSet_Ioi]
              calc ∫⁻ z in Ioi (-Real.log (pC C₀ x)), ENNReal.ofReal |z| ∂expMeas
                  ≤ ENNReal.ofReal ((|-Real.log (pC C₀ x)| + 1) * Real.exp (-(-Real.log (pC C₀ x)))) :=
                    lintegral_abs_expMeas_Ioi _
                _ = ENNReal.ofReal ((|-Real.log (pC C₀ x)| + 1) * pC C₀ x) := by
                    rw [neg_neg, Real.exp_log (hpC_pos_Q x hx)]
                _ ≤ ENNReal.ofReal 2 :=
                    ENNReal.ofReal_le_ofReal (neg_log_mul_le_two (hpC_pos_Q x hx) (hpC_le_one x))
                _ = 2 := by norm_num
            · rw [Set.indicator_of_notMem hx]
              have hzero : ∀ z : ℝ, Cset.indicator (fun q => ENNReal.ofReal |q.2|) (x, z) = 0 := fun z =>
                Set.indicator_of_notMem (fun h => hx h.1) _
              simp [hzero]
        _ = 2 * volume Q := by rw [lintegral_indicator hQ_open.measurableSet, setLIntegral_const]
    exact lt_of_le_of_lt hlint_le (ENNReal.mul_lt_top (by norm_num) hQ_vol_fin)
  have hInt_id : IntegrableOn id Cset ν₀ := hInt_fst.prodMk hInt_snd
  -- Step 5: (barycenter ν₀ Cset).1 = 0 by reflection symmetry x ↦ -x
  have hbary_fst : (barycenter ν₀ Cset).1 = 0 := by
    have hproj : (barycenter ν₀ Cset).1 = ∫ p in Cset, p.1 ∂ν₀ := by
      simp only [barycenter, hν₀_real, inv_one, one_smul]
      exact ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) ℝ).integral_comp_comm hInt_id).symm
    rw [hproj]
    let neg1 : (Fin d → ℝ) × ℝ → (Fin d → ℝ) × ℝ := Prod.map Neg.neg id
    have hmp : MeasurePreserving neg1 ν₀ ν₀ :=
      (Measure.measurePreserving_neg (volume : Measure (Fin d → ℝ))).prod (MeasurePreserving.id expMeas)
    have hpre_Cset : neg1 ⁻¹' Cset = Cset := by
      ext ⟨x, z⟩
      have hneg_Q : (-x) ∈ Q ↔ x ∈ Q := by simp [Q, abs_neg]
      have hneg_pC : pC C₀ (-x) = pC C₀ x := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [qC, Pi.neg_apply, abs_neg]
        by_cases h : |x i| < C₀
        · simp only [h, ↓reduceIte]
          rw [show Real.pi * -x i / (2 * C₀) = -(Real.pi * x i / (2 * C₀)) by ring, Real.cos_neg]
        · simp [h]
      simp [neg1, Cset, hneg_Q, hneg_pC]
    have hself : ∫ p in Cset, p.1 ∂ν₀ = -(∫ p in Cset, p.1 ∂ν₀) := by
      have hmap_eq : ∫ p in Cset, p.1 ∂ν₀ = ∫ p in neg1 ⁻¹' Cset, (neg1 p).1 ∂ν₀ := by
        have h1 : ∫ p, Cset.indicator Prod.fst p ∂ν₀ = ∫ p, Cset.indicator Prod.fst (neg1 p) ∂ν₀ := by
          have hmeas_map : AEStronglyMeasurable (Cset.indicator Prod.fst) (Measure.map neg1 ν₀) := by
            rw [hmp.map_eq]
            exact (hInt_fst.integrable_indicator hCset_open.measurableSet).aestronglyMeasurable
          conv_lhs => rw [← hmp.map_eq]
          rw [integral_map (continuous_neg.prodMap continuous_id).measurable.aemeasurable hmeas_map]
        rw [integral_indicator hCset_open.measurableSet] at h1
        rw [h1]
        have heq_ind : (fun p => Cset.indicator Prod.fst (neg1 p)) =
            (neg1 ⁻¹' Cset).indicator (fun p => (neg1 p).1) := by
          ext p; by_cases hp : neg1 p ∈ Cset <;> simp [hp]
        rw [heq_ind, hpre_Cset, integral_indicator hCset_open.measurableSet]
      calc ∫ p in Cset, p.1 ∂ν₀
          = ∫ p in neg1 ⁻¹' Cset, (neg1 p).1 ∂ν₀ := hmap_eq
        _ = ∫ p in Cset, -p.1 ∂ν₀ := by rw [hpre_Cset]; rfl
        _ = -(∫ p in Cset, p.1 ∂ν₀) := integral_neg _
    ext i
    have hi := congr_fun hself i
    simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
    linarith
  -- Step 6: Translation invariance of ν₀ along (w, 0)
  have hinv_ν₀ : ∀ (w : Fin d → ℝ) (t : ℝ), Measure.map (fun p : (Fin d → ℝ) × ℝ => p + t • (w, (0 : ℝ))) ν₀ = ν₀ := by
    intro w t
    have heq : (fun p : (Fin d → ℝ) × ℝ => p + t • (w, (0 : ℝ))) = Prod.map (fun x : Fin d → ℝ => x + t • w) id := by
      ext ⟨x, z⟩ <;> simp
    have hf_meas : Measurable (fun x : Fin d → ℝ => x + t • w) :=
      (continuous_id.add continuous_const).measurable
    dsimp only [ν₀]
    rw [heq, ← Measure.map_prod_map volume expMeas hf_meas measurable_id,
      (measurePreserving_add_right (volume : Measure (Fin d → ℝ)) (t • w)).map_eq, Measure.map_id]
  -- Step 7: Symmetric difference measure equals L¹ distance of pC C₀
  have hsd_eq_L1 : ∀ w : Fin d → ℝ,
      ν₀.real (symmDiff Cset ((fun p : (Fin d → ℝ) × ℝ => p + (w, (0 : ℝ))) ⁻¹' Cset)) =
        ∫ x : Fin d → ℝ, |pC C₀ x - pC C₀ (x + w)| := by
    intro w
    have hCw_open : IsOpen ((fun p : (Fin d → ℝ) × ℝ => p + (w, (0 : ℝ))) ⁻¹' Cset) :=
      hCset_open.preimage (continuous_id.add continuous_const)
    have hslice_sd : ∀ x : Fin d → ℝ,
        expMeas (Prod.mk x ⁻¹' symmDiff Cset ((fun p : (Fin d → ℝ) × ℝ => p + (w, (0 : ℝ))) ⁻¹' Cset)) =
          ENNReal.ofReal |pC C₀ x - pC C₀ (x + w)| := by
      intro x
      by_cases hx : x ∈ Q <;> by_cases hxw : x + w ∈ Q
      · have hpre : Prod.mk x ⁻¹' symmDiff Cset ((fun p : (Fin d → ℝ) × ℝ => p + (w, (0 : ℝ))) ⁻¹' Cset) =
            symmDiff (Ioi (-Real.log (pC C₀ x))) (Ioi (-Real.log (pC C₀ (x + w)))) := by
          ext z; simp [Set.mem_symmDiff, Cset, hx, hxw]
        rw [hpre, expMeas_symmDiff_Ioi, neg_neg, neg_neg,
          Real.exp_log (hpC_pos_Q x hx), Real.exp_log (hpC_pos_Q (x + w) hxw)]
      · have hpre : Prod.mk x ⁻¹' symmDiff Cset ((fun p : (Fin d → ℝ) × ℝ => p + (w, (0 : ℝ))) ⁻¹' Cset) =
            Ioi (-Real.log (pC C₀ x)) := by
          ext z; simp [Set.mem_symmDiff, Cset, hx, hxw]
        rw [hpre, expMeas_Ioi, neg_neg, Real.exp_log (hpC_pos_Q x hx),
          hpC_zero_notQ (x + w) hxw, sub_zero, abs_of_pos (hpC_pos_Q x hx)]
      · have hpre : Prod.mk x ⁻¹' symmDiff Cset ((fun p : (Fin d → ℝ) × ℝ => p + (w, (0 : ℝ))) ⁻¹' Cset) =
            Ioi (-Real.log (pC C₀ (x + w))) := by
          ext z; simp [Set.mem_symmDiff, Cset, hx, hxw]
        rw [hpre, expMeas_Ioi, neg_neg, Real.exp_log (hpC_pos_Q (x + w) hxw),
          hpC_zero_notQ x hx, zero_sub, abs_neg, abs_of_pos (hpC_pos_Q (x + w) hxw)]
      · have hpre : Prod.mk x ⁻¹' symmDiff Cset ((fun p : (Fin d → ℝ) × ℝ => p + (w, (0 : ℝ))) ⁻¹' Cset) = ∅ := by
          ext z; simp [Set.mem_symmDiff, Cset, hx, hxw]
        rw [hpre, measure_empty, hpC_zero_notQ x hx, hpC_zero_notQ (x + w) hxw, sub_self, abs_zero,
          ENNReal.ofReal_zero]
    have hmeas_sd : ν₀ (symmDiff Cset ((fun p : (Fin d → ℝ) × ℝ => p + (w, (0 : ℝ))) ⁻¹' Cset)) =
        ENNReal.ofReal (∫ x : Fin d → ℝ, |pC C₀ x - pC C₀ (x + w)|) := by
      dsimp only [ν₀]
      rw [Measure.prod_apply (hCset_open.measurableSet.symmDiff hCw_open.measurableSet)]
      simp_rw [hslice_sd]
      have hint_abs : Integrable (fun x : Fin d → ℝ => |pC C₀ x - pC C₀ (x + w)|) volume :=
        ((hpC_int hC₀).sub ((hpC_int hC₀).comp_add_right w)).abs
      exact (ofReal_integral_eq_lintegral_ofReal hint_abs (ae_of_all _ fun x => abs_nonneg _)).symm
    rw [Measure.real, hmeas_sd, ENNReal.toReal_ofReal (integral_nonneg fun x => abs_nonneg _)]
  -- Step 8: shiftLoss ν₀ Cset (v j, 0) ≤ 1 for all j
  let u : Fin n → (Fin d → ℝ) × ℝ := fun j => (v j, 0)
  have hD : ∀ j : Fin n, shiftLoss ν₀ Cset (u j) ≤ 1 := by
    intro j
    simp only [shiftLoss, hν₀_real, mul_one]
    -- Pointwise bound on t ∈ [0, 6] via Prop 2.6
    have hpt_le : ∀ t ∈ Icc (0 : ℝ) 6,
        (6 - t) * ν₀.real (symmDiff Cset ((fun p : (Fin d → ℝ) × ℝ => p + t • u j) ⁻¹' Cset)) ≤
          (6 - t) * ((4 / Real.sqrt (2 * Real.pi)) *
            ∫ s in (0 : ℝ)..(Real.pi * t / (2 * C₀)), Real.exp (-s ^ 2 / 2)) := by
      intro t ht
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [ht.2])
      have hshift_eq : (fun p : (Fin d → ℝ) × ℝ => p + t • u j) =
          fun p => p + (t • v j, (0 : ℝ)) := by ext ⟨x, z⟩ <;> simp [u]
      rw [hshift_eq, hsd_eq_L1 (t • v j)]
      let h : Fin d → ℝ := -(t • v j)
      have hsub_eq : (fun x : Fin d → ℝ => |pC C₀ x - pC C₀ (x + t • v j)|) =
          fun x => |pC C₀ x - pC C₀ (x - h)| := by
        ext x; simp [h, sub_neg_eq_add]
      rw [hsub_eq]
      have hv_coord : ∀ i : Fin d, |v j i| ≤ 1 := by
        intro i
        have hsq : v j i ^ 2 ≤ 1 :=
          (Finset.single_le_sum (fun k _ => sq_nonneg (v j k)) (Finset.mem_univ i)).trans (hv_norm j)
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hh_bound : ∀ i : Fin d, |h i| ≤ C₀ := by
        intro i
        simp only [h, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, abs_neg, abs_mul, abs_of_nonneg ht.1]
        have h1 : t * |v j i| ≤ t * 1 := mul_le_mul_of_nonneg_left (hv_coord i) ht.1
        linarith [ht.2, h6_le_C₀]
      have hnorm_h : Real.sqrt (∑ i : Fin d, h i ^ 2) ≤ t := by
        have hsum_le : ∑ i : Fin d, h i ^ 2 ≤ t ^ 2 := by
          have heq_sq : ∀ i : Fin d, h i ^ 2 = t ^ 2 * v j i ^ 2 := by
            intro i; simp only [h, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
          simp_rw [heq_sq, ← Finset.mul_sum]
          nlinarith [hv_norm j, sq_nonneg t]
        calc Real.sqrt (∑ i : Fin d, h i ^ 2) ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt hsum_le
          _ = t := Real.sqrt_sq ht.1
      have hprop_j := hprop hC₀ hh_bound
      refine hprop_j.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have ha_le : Real.pi * Real.sqrt (∑ i : Fin d, h i ^ 2) / (2 * C₀) ≤ Real.pi * t / (2 * C₀) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_h Real.pi_pos.le) (by positivity)
      have ha_nn : 0 ≤ Real.pi * Real.sqrt (∑ i : Fin d, h i ^ 2) / (2 * C₀) := by positivity
      have hcont_g : Continuous (fun s : ℝ => Real.exp (-s ^ 2 / 2)) :=
        Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const 2)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_g.intervalIntegrable 0 (Real.pi * Real.sqrt (∑ i : Fin d, h i ^ 2) / (2 * C₀)))
        (hcont_g.intervalIntegrable (Real.pi * Real.sqrt (∑ i : Fin d, h i ^ 2) / (2 * C₀)) (Real.pi * t / (2 * C₀)))]
      have htail_nn : 0 ≤ ∫ s in (Real.pi * Real.sqrt (∑ i : Fin d, h i ^ 2) / (2 * C₀))..(Real.pi * t / (2 * C₀)),
          Real.exp (-s ^ 2 / 2) :=
        intervalIntegral.integral_nonneg ha_le fun s _ => (Real.exp_pos _).le
      linarith
    -- Integrability of LHS and RHS on [0, 6]
    have hInt_L : IntervalIntegrable
        (fun t : ℝ => (6 - t) * ν₀.real (symmDiff Cset ((fun p : (Fin d → ℝ) × ℝ => p + t • u j) ⁻¹' Cset)))
        volume 0 6 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
      have hsd_meas : Measurable (fun t : ℝ => ν₀ (symmDiff Cset ((fun p : (Fin d → ℝ) × ℝ => p + t • u j) ⁻¹' Cset))) := by
        have hM1 : MeasurableSet {q : ℝ × ((Fin d → ℝ) × ℝ) | q.2 ∈ Cset} :=
          (hCset_open.preimage continuous_snd).measurableSet
        have hM2 : MeasurableSet {q : ℝ × ((Fin d → ℝ) × ℝ) | q.2 + q.1 • u j ∈ Cset} :=
          (hCset_open.preimage (continuous_snd.add (continuous_fst.smul continuous_const))).measurableSet
        have heq : (fun t : ℝ => ν₀ (symmDiff Cset ((fun p : (Fin d → ℝ) × ℝ => p + t • u j) ⁻¹' Cset))) =
            fun t => ∫⁻ p, (symmDiff {q : ℝ × ((Fin d → ℝ) × ℝ) | q.2 ∈ Cset}
              {q : ℝ × ((Fin d → ℝ) × ℝ) | q.2 + q.1 • u j ∈ Cset}).indicator 1 (t, p) ∂ν₀ := by
          ext t
          calc ν₀ (symmDiff Cset ((fun p => p + t • u j) ⁻¹' Cset))
              = ∫⁻ p, (symmDiff Cset ((fun p => p + t • u j) ⁻¹' Cset)).indicator 1 p ∂ν₀ :=
                (lintegral_indicator_one (hCset_open.measurableSet.symmDiff
                  (hCset_open.preimage (continuous_id.add continuous_const)).measurableSet)).symm
            _ = ∫⁻ p, (symmDiff {q : ℝ × ((Fin d → ℝ) × ℝ) | q.2 ∈ Cset}
                  {q : ℝ × ((Fin d → ℝ) × ℝ) | q.2 + q.1 • u j ∈ Cset}).indicator 1 (t, p) ∂ν₀ := by
                refine lintegral_congr fun p => ?_
                by_cases h1 : p ∈ Cset <;> by_cases h2 : p + t • u j ∈ Cset <;>
                  simp [Set.mem_symmDiff, h1, h2]
        rw [heq]
        exact (measurable_const.indicator (hM1.symmDiff hM2)).lintegral_prod_right'
      refine (integrableOn_const (C := 12) (hs := measure_Ioo_lt_top.ne)).mono'
        (((measurable_const.sub measurable_id).mul hsd_meas.ennreal_toReal).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hnn : 0 ≤ ν₀.real (symmDiff Cset ((fun p => p + t • u j) ⁻¹' Cset)) := ENNReal.toReal_nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [ht.2]) hnn)]
      have hle2 : ν₀.real (symmDiff Cset ((fun p => p + t • u j) ⁻¹' Cset)) ≤ 2 := by
        have h1 : ν₀ (symmDiff Cset ((fun p => p + t • u j) ⁻¹' Cset)) ≤ ν₀ Cset + ν₀ Cset := by
          calc _ ≤ ν₀ (Cset ∪ ((fun p => p + t • u j) ⁻¹' Cset)) := measure_mono symmDiff_subset_union
            _ ≤ ν₀ Cset + ν₀ ((fun p => p + t • u j) ⁻¹' Cset) := measure_union_le _ _
            _ = ν₀ Cset + ν₀ Cset := by
                have hmp : Measure.map (fun p : (Fin d → ℝ) × ℝ => p + t • u j) ν₀ = ν₀ := hinv_ν₀ (v j) t
                have hf_meas : Measurable (fun p : (Fin d → ℝ) × ℝ => p + t • u j) :=
                  (continuous_id.add continuous_const).measurable
                rw [← Measure.map_apply hf_meas hCset_open.measurableSet, hmp]
        rw [hν₀_Cset] at h1
        have h2 := ENNReal.toReal_mono (by norm_num : (1 : ENNReal) + 1 ≠ ⊤) h1
        rw [ENNReal.toReal_add ENNReal.one_ne_top ENNReal.one_ne_top, ENNReal.toReal_one] at h2
        rw [Measure.real]; linarith
      nlinarith [ht.1, ht.2, hnn]
    have hInt_R : IntervalIntegrable
        (fun t : ℝ => (6 - t) * ((4 / Real.sqrt (2 * Real.pi)) *
          ∫ s in (0 : ℝ)..(Real.pi * t / (2 * C₀)), Real.exp (-s ^ 2 / 2))) volume 0 6 := by
      have hcont_g : Continuous (fun s : ℝ => Real.exp (-s ^ 2 / 2)) :=
        Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const 2)
      have hcont_V : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..(Real.pi * t / (2 * C₀)), Real.exp (-s ^ 2 / 2)) := by
        rw [continuous_iff_continuousAt]
        intro t
        have h1 := intervalIntegral.integral_hasDerivAt_right
          (hcont_g.intervalIntegrable 0 (Real.pi * t / (2 * C₀)))
          (hcont_g.stronglyMeasurableAtFilter volume (𝓝 (Real.pi * t / (2 * C₀))))
          hcont_g.continuousAt
        have h2 : HasDerivAt (fun x : ℝ => Real.pi * x / (2 * C₀)) (Real.pi / (2 * C₀)) t := by
          have := ((hasDerivAt_id t).const_mul Real.pi).div_const (2 * C₀)
          exact this.congr_deriv (by ring)
        exact (h1.comp t h2).continuousAt
      exact ((continuous_const.sub continuous_id).mul (continuous_const.mul hcont_V)).intervalIntegrable 0 6
    have hint_mono : ∫ t in (0 : ℝ)..6,
        (6 - t) * ν₀.real (symmDiff Cset ((fun p : (Fin d → ℝ) × ℝ => p + t • u j) ⁻¹' Cset)) ≤
        ∫ t in (0 : ℝ)..6, (6 - t) * ((4 / Real.sqrt (2 * Real.pi)) *
          ∫ s in (0 : ℝ)..(Real.pi * t / (2 * C₀)), Real.exp (-s ^ 2 / 2)) :=
      intervalIntegral.integral_mono_on (by norm_num) hInt_L hInt_R hpt_le
    calc (1 / 12 : ℝ) * ∫ t in (0 : ℝ)..6,
            (6 - t) * ν₀.real (symmDiff Cset ((fun p : (Fin d → ℝ) × ℝ => p + t • u j) ⁻¹' Cset))
        ≤ (1 / 12 : ℝ) * ∫ t in (0 : ℝ)..6,
            (6 - t) * ((4 / Real.sqrt (2 * Real.pi)) *
              ∫ s in (0 : ℝ)..(Real.pi * t / (2 * C₀)), Real.exp (-s ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hint_mono (by positivity)
      _ ≤ 1 := hscalar
  -- Step 9: Invoke Lemma 2.5 epigraph induction and read off coordinate bounds!
  obtain ⟨ε, hε_sign, hε_mem⟩ :=
    hind n ((Fin d → ℝ) × ℝ) ν₀ Cset hCset_open hCset_conv hν₀_pos hν₀_fin hInt_id u
      (fun j t => hinv_ν₀ (v j) t) hD
  refine ⟨ε, hε_sign, fun i => ?_⟩
  have hmem_Q : (barycenter ν₀ Cset + ∑ j : Fin n, ε j • u j).1 ∈ Q := hε_mem.1
  have hcoord : (barycenter ν₀ Cset + ∑ j : Fin n, ε j • u j).1 i = ∑ j : Fin n, ε j * v j i := by
    rw [Prod.fst_add, hbary_fst, zero_add, Prod.fst_sum]
    simp [u, Finset.sum_apply]
  rw [← hcoord]
  exact (hmem_Q i).le

end KomlosPart5

end Section_Part5

theorem OMA.solution : type_of% @OMA.S_aist_optimal_komlos_constant.main := by
  have hcauchy0 : ∫ ξ : ℝ, (1 : ℝ) / (ξ ^ 2 + 1 / 4) = 2 * Real.pi := by
    have h := KomlosPart2A.cauchy_fourier_identity 0
    simpa using h
  have hpC_eq : ∀ {d : ℕ} {C : ℝ}, KomlosPart5.pC (d := d) C = KomlosPart2C.pC C := by
    intro d C; ext x
    simp [KomlosPart5.pC, KomlosPart2C.pC, KomlosPart5.qC, KomlosPart2C.qC, one_div]
  have hbal : OMA.S_aist_optimal_komlos_constant.Balances (690129 / 100000) := by
    refine KomlosPart5.balances_C0 ?_ ?_ ?_ ?_ KomlosPart1.scalar_bound_C0
      KomlosPart4.epigraph_signing_induction
    · intro d C hC x; rw [hpC_eq]; exact KomlosPart2C.pC_nonneg hC x
    · intro d C hC; rw [hpC_eq]; exact KomlosPart2C.pC_integrable hC
    · intro d C hC; rw [hpC_eq]; exact KomlosPart2C.pC_integral hC
    · intro d C hC h hh
      simp_rw [hpC_eq]
      exact KomlosPart2C.prop_gaussian_comparison hC h hh
        (fun hδ0 hδ1 ξ => KomlosPart2A.cosine_transform_formula hδ0 hδ1 ξ)
        (fun hδ0 hδ1 ξ => KomlosPart2B.cosine_transform_lower_bound hδ0 hδ1 ξ)
        KomlosPart2A.cauchy_fourier_identity
        (fun hr => KomlosPart2B.gaussian_tail_identity hr hcauchy0)
  exact ⟨⟨690129 / 100000, by norm_num, hbal⟩, KomlosPart1.kunisky_lower_bound⟩
