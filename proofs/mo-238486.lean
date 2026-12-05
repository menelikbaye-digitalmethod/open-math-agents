import OMAStatements.S_mo_238486

/-!
# Proof of MathOverflow 238486: Concentration of U-statistics for exchangeable distributions

We prove both parts of `OMA.S_mo_238486.main`:
1. An explicit exchangeable counterexample (`Ω = Bool` uniform, constant sequence `w_i = ±1`,
   `h(x, y) = (clamp x + clamp y) / 2`) showing `E[U_m] = 0` and `|U_m - E[U_m]| = 1`
   everywhere, refuting the de Finetti concentration claim for all `m ≥ 6`.
2. Hoeffding's concentration inequality for order-2 i.i.d. U-statistics via permutation
   averaging over `Equiv.Perm (Fin m)`, disjoint-pair `HasSubgaussianMGF` via
   `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`, and finite Jensen's inequality
   (`Real.convexOn_exp.map_sum_le`).
-/

open MeasureTheory ProbabilityTheory Real

namespace OMA.P_mo_238486

open OMA.S_mo_238486

private lemma card_filter_lt (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)).card = Nat.choose m 2 := by
  let offLt := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)
  let offGt := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1)
  let offNe := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2)
  have hswap : offLt.card = offGt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [offLt, offGt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1
    · intro q hq
      simp only [offGt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(q.2, q.1), by simp [offLt, hq], rfl⟩
  have hunion : offLt ∪ offGt = offNe := by
    ext p
    simp only [Finset.mem_union, offLt, offGt, offNe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (ne_iff_lt_or_gt).symm
  have hdisj : Disjoint offLt offGt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [offLt, offGt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hne_card : offNe.card = m * m - m := by
    let diag := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2)
    have hcomp : offNe ∪ diag = Finset.univ := by
      ext p
      simp only [Finset.mem_union, offNe, diag, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact ne_or_eq p.1 p.2
    have hdisj' : Disjoint offNe diag := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [offNe, diag, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1 h2
    have hdiag : diag.card = m := by
      have : diag.card = (Finset.univ : Finset (Fin m)).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
        · intro i _
          exact ⟨(i, i), by simp [diag], rfl⟩
      simpa using this
    have htot : offNe.card + diag.card = m * m := by
      rw [← Finset.card_union_of_disjoint hdisj', hcomp, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
    omega
  have h2lt : 2 * offLt.card = m * (m - 1) := by
    have hsum : offLt.card + offGt.card = offNe.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hmul : m * (m - 1) = m * m - m := by
      cases m with
      | zero => simp
      | succ n =>
        rw [Nat.succ_sub_one, Nat.mul_succ]
        omega
    omega
  have hch : 2 * Nat.choose m 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ m * (m - 1) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · have : 2 * k + 1 - 1 = 2 * k := by omega
        rw [this]
        exact ⟨(2 * k + 1) * k, by ring⟩
    exact Nat.mul_div_cancel' heven
  have h2eq : 2 * offLt.card = 2 * Nat.choose m 2 := h2lt.trans hch.symm
  exact Nat.mul_left_cancel (by norm_num) h2eq

private lemma part1_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (w : ℕ → Ω → ℝ) (h : ℝ → ℝ → ℝ),
      (∀ i, Measurable (w i)) ∧
      ExchangeableSeq P w ∧
      Measurable (Function.uncurry h) ∧
      (∀ x y, h x y = h y x) ∧
      (∀ x y, |h x y| ≤ 1) ∧
      (∀ m ≥ 2,
        let U := uStat m h (fun i : Fin m => w i.val)
        (∫ ω, U ω ∂P) = 0 ∧
        P.real {ω | (1 : ℝ) ≤ |U ω - ∫ ω', U ω' ∂P|} = 1) ∧
      (∀ m ≥ 6,
        let U := uStat m h (fun i : Fin m => w i.val)
        2 * Real.exp (-(m : ℝ) * (1 : ℝ) ^ 2 / (8 * (1 : ℝ) ^ 2)) <
          P.real {ω | (1 : ℝ) ≤ |U ω - ∫ ω', U ω' ∂P|}) := by
  let P : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true +
    (1 / 2 : ENNReal) • Measure.dirac false
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem,
      Set.mem_univ, mul_one, ENNReal.add_halves]⟩
  let w : ℕ → Bool → ℝ := fun _ b => if b then 1 else -1
  let h : ℝ → ℝ → ℝ := fun x y => (max (-1) (min 1 x) + max (-1) (min 1 y)) / 2
  refine ⟨Bool, inferInstance, P, hP, w, h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact Measurable.of_discrete
  · intro m σ; rfl
  · have hunc : Function.uncurry h =
        fun p : ℝ × ℝ => (max (-1) (min 1 p.1) + max (-1) (min 1 p.2)) / 2 := rfl
    rw [hunc]
    fun_prop
  · intro x y; simp only [h]; ring
  · intro x y
    have hb : ∀ z : ℝ, |max (-1 : ℝ) (min 1 z)| ≤ 1 := fun z => by
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    rw [show h x y = (max (-1) (min 1 x) + max (-1) (min 1 y)) / 2 from rfl, abs_div,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    linarith [abs_add_le (max (-1 : ℝ) (min 1 x)) (max (-1 : ℝ) (min 1 y)), hb x, hb y]
  · have hU_eq : ∀ m ≥ 2, ∀ b : Bool,
        uStat m h (fun i : Fin m => w i.val) b = if b then 1 else -1 := by
      intro m hm b
      have hterm : ∀ p : Fin m × Fin m, h (w p.1.val b) (w p.2.val b) = if b then 1 else -1 := by
        intro p
        cases b <;> norm_num [w, h]
      simp only [uStat]
      rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_const, nsmul_eq_mul,
        card_filter_lt]
      have hpos : (Nat.choose m 2 : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos hm).ne'
      field_simp [hpos]
    have hint : ∀ m ≥ 2, (∫ b, uStat m h (fun i : Fin m => w i.val) b ∂P) = 0 := by
      intro m hm
      have hcongr : uStat m h (fun i : Fin m => w i.val) = fun b => if b then 1 else -1 :=
        funext (hU_eq m hm)
      rw [hcongr]
      have hint1 : Integrable (fun b : Bool => if b then (1 : ℝ) else -1)
          ((1 / 2 : ENNReal) • Measure.dirac true) :=
        (integrable_dirac (by norm_num)).smul_measure (by simp)
      have hint2 : Integrable (fun b : Bool => if b then (1 : ℝ) else -1)
          ((1 / 2 : ENNReal) • Measure.dirac false) :=
        (integrable_dirac (by norm_num)).smul_measure (by simp)
      rw [show P = (1 / 2 : ENNReal) • Measure.dirac true +
          (1 / 2 : ENNReal) • Measure.dirac false from rfl,
        integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      simp
    intro m hm
    refine ⟨hint m hm, ?_⟩
    rw [hint m hm]
    have hset : {b : Bool | (1 : ℝ) ≤ |uStat m h (fun i : Fin m => w i.val) b - 0|} = Set.univ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, sub_zero, hU_eq m hm]
      cases b <;> norm_num
    rw [hset, probReal_univ]
  · intro m hm
    have hset : {b : Bool | (1 : ℝ) ≤
        |uStat m h (fun i : Fin m => w i.val) b - ∫ b', uStat m h (fun i : Fin m => w i.val) b' ∂P|} =
        Set.univ := by
      have hm2 : 2 ≤ m := by omega
      ext b
      have hU : uStat m h (fun i : Fin m => w i.val) b = if b then 1 else -1 := by
        have hterm : ∀ p : Fin m × Fin m, h (w p.1.val b) (w p.2.val b) = if b then 1 else -1 := by
          intro p; cases b <;> norm_num [w, h]
        simp only [uStat]
        rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_const, nsmul_eq_mul,
          card_filter_lt]
        have hpos : (Nat.choose m 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm2).ne'
        field_simp [hpos]
      have hi : (∫ b', uStat m h (fun i : Fin m => w i.val) b' ∂P) = 0 := by
        have hcongr : uStat m h (fun i : Fin m => w i.val) = fun b => if b then 1 else -1 := by
          ext b'
          have hterm : ∀ p : Fin m × Fin m, h (w p.1.val b') (w p.2.val b') = if b' then 1 else -1 := by
            intro p; cases b' <;> norm_num [w, h]
          simp only [uStat]
          rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_const, nsmul_eq_mul,
            card_filter_lt]
          have hpos : (Nat.choose m 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm2).ne'
          field_simp [hpos]
        rw [hcongr]
        have hint1 : Integrable (fun b : Bool => if b then (1 : ℝ) else -1)
            ((1 / 2 : ENNReal) • Measure.dirac true) :=
          (integrable_dirac (by norm_num)).smul_measure (by simp)
        have hint2 : Integrable (fun b : Bool => if b then (1 : ℝ) else -1)
            ((1 / 2 : ENNReal) • Measure.dirac false) :=
          (integrable_dirac (by norm_num)).smul_measure (by simp)
        rw [show P = (1 / 2 : ENNReal) • Measure.dirac true +
            (1 / 2 : ENNReal) • Measure.dirac false from rfl,
          integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
          integral_dirac, integral_dirac]
        simp
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [hU, hi, sub_zero]
      cases b <;> norm_num
    dsimp only
    rw [hset, probReal_univ]
    have hexp_gt : (2 : ℝ) < Real.exp (3 / 4) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 4) 4
      have hnum : (2 : ℝ) < ∑ i ∈ Finset.range 4, (3 / 4 : ℝ) ^ i / (Nat.factorial i) := by
        simp [Finset.sum_range_succ, Nat.factorial]
        norm_num
      linarith
    have hle : -(m : ℝ) * (1 : ℝ) ^ 2 / (8 * (1 : ℝ) ^ 2) ≤ -(3 / 4 : ℝ) := by
      have hm_real : (6 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hexp_le : 2 * Real.exp (-(m : ℝ) * (1 : ℝ) ^ 2 / (8 * (1 : ℝ) ^ 2)) ≤
        2 * Real.exp (-(3 / 4 : ℝ)) := by
      gcongr
    have hlt1 : 2 * Real.exp (-(3 / 4 : ℝ)) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      exact hexp_gt
    linarith

private def pairIdx {m : ℕ} (σ : Equiv.Perm (Fin m)) (r : Fin (m / 2)) : Fin m × Fin m :=
  (σ ⟨2 * r.val, by omega⟩, σ ⟨2 * r.val + 1, by omega⟩)

private lemma pairIdx_ne {m : ℕ} (σ : Equiv.Perm (Fin m)) (r : Fin (m / 2)) :
    (pairIdx σ r).1 ≠ (pairIdx σ r).2 := by
  intro h
  have := σ.injective h
  simp only [Fin.mk.injEq] at this
  omega

private lemma perm_avg_identity {m : ℕ} (hm : 2 ≤ m) (f : Fin m → Fin m → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    ((Nat.factorial m : ℝ)⁻¹ * ((m / 2 : ℕ) : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin m), ∑ r : Fin (m / 2), f (pairIdx σ r).1 (pairIdx σ r).2 =
      ((Nat.choose m 2 : ℝ)⁻¹) *
        ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2), f p.1 p.2 := by
  let offLt := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)
  let offNe := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2)
  have hfiber : ∀ (r : Fin (m / 2)) (p q : Fin m × Fin m), p.1 ≠ p.2 → q.1 ≠ q.2 →
      ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => pairIdx σ r = p)).card =
      ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => pairIdx σ r = q)).card := by
    intro r p q hp hq
    let τ₁ := Equiv.swap p.1 q.1
    let τ₂ := Equiv.swap (τ₁ p.2) q.2
    let τ := τ₂ * τ₁
    have hτ1 : τ p.1 = q.1 := by
      have hne1 : τ₁ p.1 = q.1 := Equiv.swap_apply_left _ _
      have hne2 : q.1 ≠ τ₁ p.2 := by
        intro heq
        have heq' : τ₁.symm q.1 = p.2 := heq ▸ Equiv.symm_apply_apply τ₁ p.2
        rw [Equiv.symm_swap, Equiv.swap_apply_right] at heq'
        exact hp heq'
      simp only [τ, Equiv.Perm.mul_apply, hne1]
      exact Equiv.swap_apply_of_ne_of_ne hne2 hq
    have hτ2 : τ p.2 = q.2 := by
      simp only [τ, Equiv.Perm.mul_apply]
      exact Equiv.swap_apply_left _ _
    refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      ext
      · simp only [pairIdx, Equiv.Perm.mul_apply]
        have h1 : σ ⟨2 * r.val, by omega⟩ = p.1 := by simpa [pairIdx] using congrArg Prod.fst hσ
        rw [h1, hτ1]
      · simp only [pairIdx, Equiv.Perm.mul_apply]
        have h2 : σ ⟨2 * r.val + 1, by omega⟩ = p.2 := by simpa [pairIdx] using congrArg Prod.snd hσ
        rw [h2, hτ2]
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨τ⁻¹ * σ, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext
      · simp only [pairIdx, Equiv.Perm.mul_apply]
        have h1 : σ ⟨2 * r.val, by omega⟩ = q.1 := by simpa [pairIdx] using congrArg Prod.fst hσ
        rw [h1, ← hτ1]
        exact congrArg Fin.val (Equiv.symm_apply_apply τ p.1)
      · simp only [pairIdx, Equiv.Perm.mul_apply]
        have h2 : σ ⟨2 * r.val + 1, by omega⟩ = q.2 := by simpa [pairIdx] using congrArg Prod.snd hσ
        rw [h2, ← hτ2]
        exact congrArg Fin.val (Equiv.symm_apply_apply τ p.2)
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hr_const : ∀ r : Fin (m / 2),
      ∑ σ : Equiv.Perm (Fin m), f (pairIdx σ r).1 (pairIdx σ r).2 =
        (((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
          (fun σ => pairIdx σ r = (i₀, i₁))).card : ℝ) * ∑ p ∈ offNe, f p.1 p.2 := by
    intro r
    have hpart : ∑ σ : Equiv.Perm (Fin m), f (pairIdx σ r).1 (pairIdx σ r).2 =
        ∑ p ∈ offNe, ∑ σ ∈ Finset.univ.filter (fun σ => pairIdx σ r = p), f p.1 p.2 := by
      have hsub : ∑ σ : Equiv.Perm (Fin m), f (pairIdx σ r).1 (pairIdx σ r).2 =
          ∑ p ∈ offNe, ∑ σ ∈ Finset.univ.filter (fun σ => pairIdx σ r = p),
            f (pairIdx σ r).1 (pairIdx σ r).2 := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ ?_
          · ext σ
            simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
            exact ⟨pairIdx σ r, by simp [offNe, pairIdx_ne σ r], rfl⟩
          · intro σ _; rfl
        · intro p _ q _ hpq
          rw [Function.onFun, Finset.disjoint_left]
          intro σ h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hpq (h1.2.symm.trans h2.2)
      rw [hsub]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun σ hσ => ?_
      simp only [Finset.mem_filter] at hσ
      rw [hσ.2]
    rw [hpart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [offNe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.sum_const, nsmul_eq_mul, hfiber r p (i₀, i₁) hp hi01]
  have hcount : ∀ r : Fin (m / 2),
      (((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
          (fun σ => pairIdx σ r = (i₀, i₁))).card : ℝ) * (2 * (Nat.choose m 2 : ℝ)) =
        (Nat.factorial m : ℝ) := by
    intro r
    have hcard_offNe : offNe.card = 2 * Nat.choose m 2 := by
      have : offNe.card = 2 * offLt.card := by
        have := hr_const r
        have hsum_one : (∑ p ∈ offNe, (1 : ℕ)) = 2 * offLt.card := by
          have hunion : offLt ∪ (offNe.filter fun p => p.2 < p.1) = offNe := by
            ext p
            simp only [Finset.mem_union, offLt, offNe, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (h | h)
              · exact ne_of_lt h
              · exact h.1
            · intro hp
              rcases lt_or_gt_of_ne hp with h | h
              · exact Or.inl h
              · exact Or.inr ⟨hp, h⟩
          have hdisj : Disjoint offLt (offNe.filter fun p => p.2 < p.1) := by
            rw [Finset.disjoint_left]
            intro p h1 h2
            simp only [offLt, offNe, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact lt_asymm h1 h2.2
          have hswap : (offNe.filter fun p => p.2 < p.1).card = offLt.card := by
            refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
            · intro p hp
              simp only [offNe, offLt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              exact hp.2
            · intro p₁ _ p₂ _ h
              exact Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1
            · intro q hq
              simp only [offLt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
              exact ⟨(q.2, q.1), by simp [offNe, hq, (ne_of_lt hq).symm], rfl⟩
          rw [Finset.sum_const, smul_eq_mul, mul_one, ← hunion,
            Finset.card_union_of_disjoint hdisj, hswap, two_mul]
        simpa using hsum_one
      rw [this, card_filter_lt]
    have hnat : ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
          (fun σ => pairIdx σ r = (i₀, i₁))).card * offNe.card = Nat.factorial m := by
      have htot := Finset.card_biUnion (s := offNe)
        (t := fun p => (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => pairIdx σ r = p))
        (by
          intro p _ q _ hpq
          rw [Function.onFun, Finset.disjoint_left]
          intro σ h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hpq (h1.2.symm.trans h2.2))
      have huniv : offNe.biUnion (fun p =>
          (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => pairIdx σ r = p)) =
          Finset.univ := by
        ext σ
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨pairIdx σ r, by simp [offNe, pairIdx_ne σ r], rfl⟩
      rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at htot
      rw [htot, Finset.sum_congr rfl fun p hp => ?_]
      · rw [Finset.sum_const, smul_eq_mul, mul_comm]
      · simp only [offNe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact (hfiber r (i₀, i₁) p hi01 hp).symm
    rw [hcard_offNe] at hnat
    exact_mod_cast hnat
  have hsymm_sum : ∑ p ∈ offNe, f p.1 p.2 = 2 * ∑ p ∈ offLt, f p.1 p.2 := by
    let offGt := offNe.filter fun p => p.2 < p.1
    have hunion : offLt ∪ offGt = offNe := by
      ext p
      simp only [Finset.mem_union, offLt, offGt, offNe, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | h)
        · exact ne_of_lt h
        · exact h.1
      · intro hp
        rcases lt_or_gt_of_ne hp with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hp, h⟩
    have hdisj : Disjoint offLt offGt := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [offLt, offGt, offNe, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2.2
    have hswap_sum : ∑ p ∈ offGt, f p.1 p.2 = ∑ p ∈ offLt, f p.1 p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [offGt, offLt, offNe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.2
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1
      · intro q hq
        simp only [offLt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨(q.2, q.1), by simp [offGt, offNe, hq, (ne_of_lt hq).symm], rfl⟩
      · intro p _; exact hf p.1 p.2
    rw [← hunion, Finset.sum_union hdisj, hswap_sum, two_mul]
  rw [Finset.sum_comm]
  have hk_ne : ((m / 2 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < m / 2 := by omega
    exact_mod_cast this.ne'
  have hfact_ne : (Nat.factorial m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos m).ne'
  have hch_ne : (Nat.choose m 2 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hm).ne'
  have hterm : ∀ r : Fin (m / 2),
      ∑ σ : Equiv.Perm (Fin m), f (pairIdx σ r).1 (pairIdx σ r).2 =
        ((Nat.factorial m : ℝ) / (Nat.choose m 2 : ℝ)) * ∑ p ∈ offLt, f p.1 p.2 := by
    intro r
    rw [hr_const r, hsymm_sum]
    have hc := hcount r
    field_simp [hch_ne]
    rw [← hc]
    ring
  rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hfact_ne, hk_ne, hch_ne]
  rfl

private lemma pair_map_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 2 ≤ m)
    {w : Fin m → Ω → α} (hw_meas : ∀ i, Measurable (w i))
    (hw_indep : iIndepFun w P) (hw_ident : ∀ i, IdentDistrib (w i) (w ⟨0, by omega⟩) P P)
    {i j : Fin m} (hij : i ≠ j) :
    P.map (fun ω => (w i ω, w j ω)) =
      P.map (fun ω => (w ⟨0, by omega⟩ ω, w ⟨1, by omega⟩ ω)) := by
  have hi01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  rw [(hw_indep.indepFun hij).map_prod_eq_prod_map_map (hw_meas i).aemeasurable (hw_meas j).aemeasurable,
    (hw_indep.indepFun hi01).map_prod_eq_prod_map_map
      (hw_meas ⟨0, by omega⟩).aemeasurable (hw_meas ⟨1, by omega⟩).aemeasurable,
    (hw_ident i).map_eq, (hw_ident j).map_eq, (hw_ident ⟨1, by omega⟩).map_eq]

private lemma part2_iid_hoeffding {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) (hm : 2 ≤ m) (B : ℝ) (hB : 0 < B)
    (w : Fin m → Ω → α) (hw_meas : ∀ i, Measurable (w i))
    (hw_indep : iIndepFun w P)
    (hw_ident : ∀ i, IdentDistrib (w i) (w ⟨0, by omega⟩) P P)
    (h : α → α → ℝ) (hh_meas : Measurable (Function.uncurry h))
    (hh_symm : ∀ x y, h x y = h y x) (hh_bdd : ∀ x y, |h x y| ≤ B)
    (t : ℝ) (ht : 0 ≤ t) :
    P.real {ω | t ≤ |uStat m h w ω - ∫ ω', uStat m h w ω' ∂P|} ≤
      2 * Real.exp (-((m / 2 : ℕ) : ℝ) * t ^ 2 / (2 * B ^ 2)) ∧
    P.real {ω | t ≤ |uStat m h w ω - ∫ ω', uStat m h w ω' ∂P|} ≤
      2 * Real.exp (-(m : ℝ) * t ^ 2 / (8 * B ^ 2)) := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let μ₀ : ℝ := ∫ ω, h (w i₀ ω) (w i₁ ω) ∂P
  have hpair_meas : ∀ i j : Fin m, Measurable (fun ω => h (w i ω) (w j ω)) := fun i j =>
    hh_meas.comp ((hw_meas i).prodMk (hw_meas j))
  have hpair_int : ∀ i j : Fin m, Integrable (fun ω => h (w i ω) (w j ω)) P := fun i j =>
    Integrable.of_mem_Icc (-B) B (hpair_meas i j).aemeasurable
      (ae_of_all _ fun ω => abs_le.mp (hh_bdd (w i ω) (w j ω)))
  have hpair_exp : ∀ i j : Fin m, i ≠ j → ∫ ω, h (w i ω) (w j ω) ∂P = μ₀ := by
    intro i j hij
    have hmap := pair_map_eq hm hw_meas hw_indep hw_ident hij
    have heq1 : ∫ ω, h (w i ω) (w j ω) ∂P =
        ∫ p : α × α, Function.uncurry h p ∂(P.map (fun ω => (w i ω, w j ω))) := by
      rw [integral_map ((hw_meas i).prodMk (hw_meas j)).aemeasurable hh_meas.aestronglyMeasurable]
      rfl
    have heq2 : μ₀ =
        ∫ p : α × α, Function.uncurry h p ∂(P.map (fun ω => (w i₀ ω, w i₁ ω))) := by
      rw [integral_map ((hw_meas i₀).prodMk (hw_meas i₁)).aemeasurable hh_meas.aestronglyMeasurable]
      rfl
    rw [heq1, hmap, ← heq2]
  have hU_exp : ∫ ω, uStat m h w ω ∂P = μ₀ := by
    simp only [uStat, integral_const_mul]
    rw [integral_finsetSum _ fun p _ => hpair_int p.1 p.2]
    have hsum : ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        ∫ ω, h (w p.1 ω) (w p.2 ω) ∂P = (Nat.choose m 2 : ℝ) * μ₀ := by
      rw [Finset.sum_congr rfl fun p hp => ?_]
      · rw [Finset.sum_const, nsmul_eq_mul, card_filter_lt]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact hpair_exp p.1 p.2 hp.ne
    rw [hsum]
    have hch_ne : (Nat.choose m 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
    field_simp [hch_ne]
  let k : ℕ := m / 2
  have hk_pos : 0 < k := by dsimp [k]; omega
  let cB : NNReal := ⟨B ^ 2, sq_nonneg B⟩
  have hY_subG : ∀ (σ : Equiv.Perm (Fin m)) (r : Fin k),
      HasSubgaussianMGF (fun ω => h (w (pairIdx σ r).1 ω) (w (pairIdx σ r).2 ω) - μ₀) cB P := by
    intro σ r
    have hmem : ∀ᵐ ω ∂P, h (w (pairIdx σ r).1 ω) (w (pairIdx σ r).2 ω) - μ₀ ∈
        Set.Icc (-B - μ₀) (B - μ₀) := by
      filter_upwards with ω
      have hb := abs_le.mp (hh_bdd (w (pairIdx σ r).1 ω) (w (pairIdx σ r).2 ω))
      constructor <;> linarith
    have hint0 : P[fun ω => h (w (pairIdx σ r).1 ω) (w (pairIdx σ r).2 ω) - μ₀] = 0 := by
      rw [integral_sub (hpair_int _ _) (integrable_const _),
        hpair_exp _ _ (pairIdx_ne σ r), integral_const, probReal_univ, smul_eq_mul, one_mul,
        sub_self]
    have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      ((hpair_meas _ _).sub_const μ₀).aemeasurable hmem hint0
    have hc_eq : (‖(B - μ₀) - (-B - μ₀)‖₊ / 2) ^ 2 = cB := by
      apply Subtype.ext
      change ((‖(B - μ₀) - (-B - μ₀)‖₊ / 2 : NNReal) : ℝ) ^ 2 = B ^ 2
      rw [NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs,
        show (B - μ₀) - (-B - μ₀) = 2 * B by ring, abs_of_pos (by positivity)]
      ring
    rwa [hc_eq] at hsg
  have hsum_subG : ∀ (σ : Equiv.Perm (Fin m)) (S : Finset (Fin k)),
      HasSubgaussianMGF (fun ω => ∑ r ∈ S, (h (w (pairIdx σ r).1 ω) (w (pairIdx σ r).2 ω) - μ₀))
        (S.card * cB) P := by
    intro σ S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact HasSubgaussianMGF.fun_zero
    | insert r S hrs ih =>
      have hcard : (insert r S).card = S.card + 1 := Finset.card_insert_of_notMem hrs
      have heq : (fun ω => ∑ s ∈ insert r S,
            (h (w (pairIdx σ s).1 ω) (w (pairIdx σ s).2 ω) - μ₀)) =
          fun ω => (h (w (pairIdx σ r).1 ω) (w (pairIdx σ r).2 ω) - μ₀) +
            ∑ s ∈ S, (h (w (pairIdx σ s).1 ω) (w (pairIdx σ s).2 ω) - μ₀) := by
        ext ω; exact Finset.sum_insert hrs
      rw [heq, hcard, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (S.card * cB) cB]
      let T₁ : Finset (Fin m) := {(pairIdx σ r).1, (pairIdx σ r).2}
      let T₂ : Finset (Fin m) := S.biUnion fun s => {(pairIdx σ s).1, (pairIdx σ s).2}
      have hdisj : Disjoint T₁ T₂ := by
        rw [Finset.disjoint_left]
        intro idx h1 h2
        simp only [T₁, T₂, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion] at h1 h2
        rcases h2 with ⟨s, hs, hs1 | hs2⟩ <;> rcases h1 with h1a | h1b
        · have : ⟨2 * r.val, by omega⟩ = (⟨2 * s.val, by omega⟩ : Fin m) :=
            σ.injective (h1a.symm.trans hs1)
          have hrs' : r = s := Fin.ext (by simp only [Fin.mk.injEq] at this; omega)
          exact hrs (hrs' ▸ hs)
        · have : ⟨2 * r.val + 1, by omega⟩ = (⟨2 * s.val, by omega⟩ : Fin m) :=
            σ.injective (h1b.symm.trans hs1)
          simp only [Fin.mk.injEq] at this; omega
        · have : ⟨2 * r.val, by omega⟩ = (⟨2 * s.val + 1, by omega⟩ : Fin m) :=
            σ.injective (h1a.symm.trans hs2)
          simp only [Fin.mk.injEq] at this; omega
        · have : ⟨2 * r.val + 1, by omega⟩ = (⟨2 * s.val + 1, by omega⟩ : Fin m) :=
            σ.injective (h1b.symm.trans hs2)
          have hrs' : r = s := Fin.ext (by simp only [Fin.mk.injEq] at this; omega)
          exact hrs (hrs' ▸ hs)
      have hindep_tuple := hw_indep.indepFun_finset T₁ T₂ hdisj hw_meas
      let φ₁ : (T₁ → α) → ℝ := fun f =>
        h (f ⟨(pairIdx σ r).1, by simp [T₁]⟩) (f ⟨(pairIdx σ r).2, by simp [T₁]⟩) - μ₀
      let φ₂ : (T₂ → α) → ℝ := fun f =>
        ∑ s : S, (h (f ⟨(pairIdx σ s.1).1, by
            simp only [T₂, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨s.1, s.2, Or.inl rfl⟩⟩)
          (f ⟨(pairIdx σ s.1).2, by
            simp only [T₂, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨s.1, s.2, Or.inr rfl⟩⟩) - μ₀)
      have hp1 : Measurable (fun f : T₁ → α =>
          (f ⟨(pairIdx σ r).1, by simp [T₁]⟩, f ⟨(pairIdx σ r).2, by simp [T₁]⟩)) :=
        (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      have hm1 : Measurable φ₁ := (hh_meas.comp hp1).sub_const μ₀
      have hp2 : ∀ s : S, Measurable (fun f : T₂ → α =>
          (f ⟨(pairIdx σ s.1).1, by
              simp only [T₂, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨s.1, s.2, Or.inl rfl⟩⟩,
           f ⟨(pairIdx σ s.1).2, by
              simp only [T₂, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨s.1, s.2, Or.inr rfl⟩⟩)) := fun _ =>
        (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      have hm2 : Measurable φ₂ :=
        Finset.measurable_sum _ fun s _ => (hh_meas.comp (hp2 s)).sub_const μ₀
      have hindep_pair :
          (fun ω => h (w (pairIdx σ r).1 ω) (w (pairIdx σ r).2 ω) - μ₀) ⟂ᵢ[P]
          (fun ω => ∑ s ∈ S, (h (w (pairIdx σ s).1 ω) (w (pairIdx σ s).2 ω) - μ₀)) := by
        have hcomp := hindep_tuple.comp hm1 hm2
        convert hcomp using 1
        · ext ω; rfl
        · ext ω
          exact (Finset.sum_coe_sort S fun s =>
            h (w (pairIdx σ s).1 ω) (w (pairIdx σ s).2 ω) - μ₀).symm
      exact (hY_subG σ r).add_of_indepFun ih hindep_pair
  let V : Equiv.Perm (Fin m) → Ω → ℝ := fun σ ω =>
    (k : ℝ)⁻¹ * ∑ r : Fin k, (h (w (pairIdx σ r).1 ω) (w (pairIdx σ r).2 ω) - μ₀)
  let cVk : NNReal := ⟨B ^ 2 / k, by positivity⟩
  have hV_subG : ∀ σ : Equiv.Perm (Fin m),
      HasSubgaussianMGF (V σ) cVk P := by
    intro σ
    have hsg := (hsum_subG σ Finset.univ).const_mul (k : ℝ)⁻¹
    rw [Finset.card_univ, Fintype.card_fin] at hsg
    have hc_eq : (⟨((k : ℝ)⁻¹) ^ 2, sq_nonneg _⟩ * (↑k * cB) : NNReal) = cVk := by
      apply Subtype.ext
      change ((k : ℝ)⁻¹) ^ 2 * ((k : ℝ) * B ^ 2) = B ^ 2 / (k : ℝ)
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk_pos.ne'
      field_simp [hk_ne]
    simpa only [hc_eq] using hsg
  let Z : Ω → ℝ := fun ω => uStat m h w ω - ∫ ω', uStat m h w ω' ∂P
  have hZ_avg : ∀ ω, Z ω =
      ((Nat.factorial m : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin m), V σ ω := by
    intro ω
    have hperm := perm_avg_identity hm (fun i j => h (w i ω) (w j ω) - μ₀)
      (fun i j => by rw [hh_symm (w i ω) (w j ω)])
    have hU_sub : uStat m h w ω - μ₀ =
        ((Nat.choose m 2 : ℝ)⁻¹) *
          ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
            (h (w p.1 ω) (w p.2 ω) - μ₀) := by
      simp only [uStat, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_filter_lt]
      have hch_ne : (Nat.choose m 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
      field_simp [hch_ne]
    rw [show Z ω = uStat m h w ω - μ₀ by dsimp only [Z]; rw [hU_exp], hU_sub, ← hperm]
    simp only [V, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun r _ => by ring
  have hZ_meas : Measurable Z := by
    have hu : Measurable (uStat m h w) := by
      unfold uStat
      exact (Finset.measurable_sum _ fun p _ => hpair_meas p.1 p.2).const_mul _
    exact hu.sub_const _
  have hZ_bdd : ∀ ω, |Z ω| ≤ 2 * B := by
    intro ω
    have hU_bdd : |uStat m h w ω| ≤ B := by
      simp only [uStat, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Nat.choose m 2 : ℝ)⁻¹)]
      have hsum_bdd : |∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
          h (w p.1 ω) (w p.2 ω)| ≤ (Nat.choose m 2 : ℝ) * B := by
        calc
          |∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
              h (w p.1 ω) (w p.2 ω)|
              ≤ ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
                  |h (w p.1 ω) (w p.2 ω)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2), B :=
                Finset.sum_le_sum fun p _ => hh_bdd _ _
          _ = (Nat.choose m 2 : ℝ) * B := by
                rw [Finset.sum_const, nsmul_eq_mul, card_filter_lt]
      have hch_pos : 0 < (Nat.choose m 2 : ℝ) := by exact_mod_cast Nat.choose_pos hm
      calc
        (Nat.choose m 2 : ℝ)⁻¹ * |∑ p ∈ _, _|
            ≤ (Nat.choose m 2 : ℝ)⁻¹ * ((Nat.choose m 2 : ℝ) * B) :=
              mul_le_mul_of_nonneg_left hsum_bdd (by positivity)
        _ = B := by field_simp [hch_pos.ne']
    have hμ_bdd : |μ₀| ≤ B := by
      calc
        |μ₀| ≤ ∫ ω', |h (w i₀ ω') (w i₁ ω')| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _, B ∂P := integral_mono (hpair_int i₀ i₁).abs (integrable_const B)
            (fun ω' => hh_bdd _ _)
        _ = B := by simp [integral_const]
    calc
      |Z ω| = |uStat m h w ω - μ₀| := by dsimp only [Z]; rw [hU_exp]
      _ ≤ |uStat m h w ω| + |μ₀| := abs_sub _ _
      _ ≤ B + B := add_le_add hU_bdd hμ_bdd
      _ = 2 * B := by ring
  have hint_Z : ∀ s : ℝ, Integrable (fun ω => Real.exp (s * Z ω)) P := fun s =>
    Integrable.of_mem_Icc (Real.exp (-(|s| * (2 * B)))) (Real.exp (|s| * (2 * B)))
      (hZ_meas.const_mul s).exp.aemeasurable
      (ae_of_all _ fun ω => by
        have habs : |s * Z ω| ≤ |s| * (2 * B) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hZ_bdd ω) (abs_nonneg s)
        have hle := abs_le.mp habs
        exact Set.mem_Icc.mpr ⟨Real.exp_le_exp.mpr hle.1, Real.exp_le_exp.mpr hle.2⟩)
  have hZ_subG : HasSubgaussianMGF Z cVk P :=
    { integrable_exp_mul := hint_Z
      mgf_le := fun s => by
        let N : ℝ := (Nat.factorial m : ℝ)
        have hN_pos : 0 < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
        have hsum_w : ∑ _ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), N⁻¹ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [N]
          field_simp [hN_pos.ne']
        have hjensen : ∀ ω, Real.exp (s * Z ω) ≤
            ∑ σ : Equiv.Perm (Fin m), N⁻¹ * Real.exp (s * V σ ω) := by
          intro ω
          have hcv := convexOn_exp.map_sum_le
            (t := Finset.univ) (w := fun _ : Equiv.Perm (Fin m) => N⁻¹) (p := fun σ => s * V σ ω)
            (fun _ _ => by positivity) hsum_w (fun _ _ => Set.mem_univ _)
          simp only [smul_eq_mul] at hcv
          refine le_trans (le_of_eq ?_) hcv
          congr 1
          rw [hZ_avg ω, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => by ring
        calc
          mgf Z P s = ∫ ω, Real.exp (s * Z ω) ∂P := rfl
          _ ≤ ∫ ω, ∑ σ : Equiv.Perm (Fin m), N⁻¹ * Real.exp (s * V σ ω) ∂P := by
                refine integral_mono (hint_Z s) ?_ hjensen
                exact integrable_finsetSum _ fun σ _ =>
                  ((hV_subG σ).integrable_exp_mul s).const_mul _
          _ = ∑ σ : Equiv.Perm (Fin m), N⁻¹ * mgf (V σ) P s := by
                rw [integral_finsetSum _ fun σ _ => ((hV_subG σ).integrable_exp_mul s).const_mul _]
                simp_rw [integral_const_mul]
                rfl
          _ ≤ ∑ _ : Equiv.Perm (Fin m), N⁻¹ * Real.exp (cVk * s ^ 2 / 2) :=
                Finset.sum_le_sum fun σ _ =>
                  mul_le_mul_of_nonneg_left ((hV_subG σ).mgf_le s) (by positivity)
          _ = Real.exp (cVk * s ^ 2 / 2) := by
                rw [← Finset.sum_mul, hsum_w, one_mul] }
  have hsub_union : {ω | t ≤ |Z ω|} ⊆ {ω | t ≤ Z ω} ∪ {ω | t ≤ -Z ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_total 0 (Z ω) with h0 | h0
    · left; rwa [abs_of_nonneg h0] at hω
    · right; rwa [abs_of_nonpos h0] at hω
  have hbound1 : P.real {ω | t ≤ |Z ω|} ≤ 2 * Real.exp (-((k : ℝ) * t ^ 2 / (2 * B ^ 2))) := by
    have h1 := (hZ_subG.measure_ge_le ht)
    have h2 := (hZ_subG.neg.measure_ge_le ht)
    have heq_exp : -t ^ 2 / (2 * (cVk : ℝ)) =
        -((k : ℝ) * t ^ 2 / (2 * B ^ 2)) := by
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk_pos.ne'
      rw [show (cVk : ℝ) = B ^ 2 / k from rfl]
      field_simp [hk_ne, hB.ne']
    rw [heq_exp] at h1 h2
    calc
      P.real {ω | t ≤ |Z ω|}
          ≤ P.real ({ω | t ≤ Z ω} ∪ {ω | t ≤ -Z ω}) := measureReal_mono hsub_union
      _ ≤ P.real {ω | t ≤ Z ω} + P.real {ω | t ≤ -Z ω} := measureReal_union_le _ _
      _ ≤ Real.exp (-((k : ℝ) * t ^ 2 / (2 * B ^ 2))) +
            Real.exp (-((k : ℝ) * t ^ 2 / (2 * B ^ 2))) := add_le_add h1 h2
      _ = 2 * Real.exp (-((k : ℝ) * t ^ 2 / (2 * B ^ 2))) := by ring
  have hdiv : -((k : ℝ) * t ^ 2 / (2 * B ^ 2)) = -(k : ℝ) * t ^ 2 / (2 * B ^ 2) := by ring
  have hbound1' : P.real {ω | t ≤ |Z ω|} ≤ 2 * Real.exp (-(k : ℝ) * t ^ 2 / (2 * B ^ 2)) := by
    simpa [hdiv] using hbound1
  have hk_ge : (m : ℝ) ≤ 4 * (k : ℝ) := by
    have hnat : m ≤ 4 * k := by dsimp [k]; omega
    exact_mod_cast hnat
  have hbound2 : 2 * Real.exp (-(k : ℝ) * t ^ 2 / (2 * B ^ 2)) ≤
      2 * Real.exp (-(m : ℝ) * t ^ 2 / (8 * B ^ 2)) := by
    have hmul : (m : ℝ) * t ^ 2 ≤ 4 * (k : ℝ) * t ^ 2 :=
      mul_le_mul_of_nonneg_right hk_ge (sq_nonneg t)
    have hdiv' : ((m : ℝ) * t ^ 2) / (8 * B ^ 2) ≤ ((k : ℝ) * t ^ 2) / (2 * B ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        (m : ℝ) * t ^ 2 * (2 * B ^ 2)
            ≤ (4 * (k : ℝ) * t ^ 2) * (2 * B ^ 2) := mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = (k : ℝ) * t ^ 2 * (8 * B ^ 2) := by ring
    have hneg : -(k : ℝ) * t ^ 2 / (2 * B ^ 2) ≤ -(m : ℝ) * t ^ 2 / (8 * B ^ 2) := by
      calc
        -(k : ℝ) * t ^ 2 / (2 * B ^ 2)
            = -(((k : ℝ) * t ^ 2) / (2 * B ^ 2)) := by ring
        _ ≤ -(((m : ℝ) * t ^ 2) / (8 * B ^ 2)) := neg_le_neg hdiv'
        _ = -(m : ℝ) * t ^ 2 / (8 * B ^ 2) := by ring
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) (by norm_num)
  exact ⟨hbound1', hbound1'.trans hbound2⟩

end OMA.P_mo_238486

theorem OMA.solution : type_of% @OMA.S_mo_238486.main :=
  ⟨OMA.P_mo_238486.part1_counterexample, OMA.P_mo_238486.part2_iid_hoeffding⟩
