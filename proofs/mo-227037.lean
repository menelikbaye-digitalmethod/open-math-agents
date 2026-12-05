import OMAStatements.S_mo_227037

/-!
Proof. Write K for the step of the pair chain and μ(i, j) = π_i P_ij. For a function f on pairs,
(K f)(i, j) = g(j) with g(j) = sum over l of P_jl f(j, l). Detailed balance gives
sum over i of π_i P_ij = π_j, so ‖K f‖² = sum over j of π_j g(j)², while
‖f‖² = sum over j of π_j (sum over l of P_jl f(j, l)²). By convexity of the square,
g(j)² ≤ sum over l of P_jl f(j, l)², so every quotient is at most 1.

If k ≥ 2, fix a state a and let f(i, j) = h(i) with h(i) = [i = a] - π_a. Then f has mean zero,
(K f)(i, j) = h(j), and both ‖K f‖² and ‖f‖² equal sum over j of π_j h(j)², which is positive. So
the quotient 1 is attained, the supremum is 1 and the gap is 0.

If k = 1 the only pair has mass 1, a mean-zero f vanishes there, every quotient is 0 and the gap
is 1.
-/

theorem marg {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → ℝ)
    (hrow : ∀ i, ∑ j, P i j = 1) (hrev : ∀ i j, π i * P i j = π j * P j i) (j : Fin k) :
    ∑ i, π i * P i j = π j := by
  rw [Finset.sum_congr rfl fun i _ => hrev i j, ← Finset.mul_sum, hrow, mul_one]

theorem step_apply {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (f : Fin k × Fin k → ℝ)
    (e : Fin k × Fin k) :
    ∑ d, OMA.S_mo_227037.pairStep P e d * f d = ∑ l, P e.2 l * f (e.2, l) := by
  rw [Fintype.sum_prod_type]
  simp [OMA.S_mo_227037.pairStep, ite_mul, Finset.sum_ite_eq]

theorem num_eq {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → ℝ)
    (hrow : ∀ i, ∑ j, P i j = 1) (hrev : ∀ i j, π i * P i j = π j * P j i)
    (f : Fin k × Fin k → ℝ) :
    ∑ e : Fin k × Fin k, π e.1 * P e.1 e.2 * (∑ d, OMA.S_mo_227037.pairStep P e d * f d) ^ 2 =
      ∑ j, π j * (∑ l, P j l * f (j, l)) ^ 2 := by
  simp_rw [step_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← marg P π hrow hrev j, Finset.sum_mul]

theorem den_eq {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (π : Fin k → ℝ)
    (f : Fin k × Fin k → ℝ) :
    ∑ e : Fin k × Fin k, π e.1 * P e.1 e.2 * f e ^ 2 = ∑ j, π j * ∑ l, P j l * f (j, l) ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem jensen {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (f : Fin k × Fin k → ℝ) (j : Fin k) :
    (∑ l, P j l * f (j, l)) ^ 2 ≤ ∑ l, P j l * f (j, l) ^ 2 := by
  have h := (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le (t := Finset.univ) (w := fun l => P j l)
    (p := fun l => f (j, l)) (fun l _ => hP j l) (hrow j) (fun _ _ => Set.mem_univ _)
  simpa [smul_eq_mul] using h

theorem OMA.solution : type_of% @OMA.S_mo_227037.main := by
  intro k hk P π γ hP hrow hπ hmass hrev _
  have hle : ∀ f : Fin k × Fin k → ℝ,
      ∑ e : Fin k × Fin k, π e.1 * P e.1 e.2 * (∑ d, OMA.S_mo_227037.pairStep P e d * f d) ^ 2 ≤
      ∑ e : Fin k × Fin k, π e.1 * P e.1 e.2 * f e ^ 2 := by
    intro f
    rw [num_eq P π hrow hrev, den_eq]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (jensen P hP hrow f j) (hπ j).le
  have hD0 : ∀ f : Fin k × Fin k → ℝ, 0 ≤ ∑ e : Fin k × Fin k, π e.1 * P e.1 e.2 * f e ^ 2 :=
    fun f => Finset.sum_nonneg fun e _ => mul_nonneg (mul_nonneg (hπ _).le (hP _ _)) (sq_nonneg _)
  unfold OMA.S_mo_227037.multRevGap
  by_cases h1 : k = 1
  · subst h1
    rw [if_pos rfl]
    have hπ0 : π 0 = 1 := by simpa using hmass
    have hP0 : P 0 0 = 1 := by simpa using hrow 0
    have hS : {r : ℝ | ∃ f : Fin 1 × Fin 1 → ℝ, (∑ i : Fin 1 × Fin 1, π i.1 * P i.1 i.2 * f i) = 0 ∧
        r = (∑ i : Fin 1 × Fin 1, π i.1 * P i.1 i.2 *
          (∑ j, OMA.S_mo_227037.pairStep P i j * f j) ^ 2) /
          (∑ i : Fin 1 × Fin 1, π i.1 * P i.1 i.2 * (f i) ^ 2)} = {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨f, hc, rfl⟩
        have hf : f (0, 0) = 0 := by
          simpa [Fintype.sum_prod_type, hπ0, hP0] using hc
        simp [Fintype.sum_prod_type, hf]
      · rintro rfl
        exact ⟨fun _ => 0, by simp, by simp⟩
    rw [hS, csSup_singleton]
    norm_num
  · rw [if_neg h1]
    have hk2 : 2 ≤ k := by omega
    let a : Fin k := ⟨0, by omega⟩
    let b : Fin k := ⟨1, by omega⟩
    have hab : b ≠ a := by simp [a, b, Fin.ext_iff]
    let g : Fin k → ℝ := fun i => (if i = a then 1 else 0) - π a
    have hsup : sSup {r : ℝ | ∃ f : Fin k × Fin k → ℝ,
        (∑ i : Fin k × Fin k, π i.1 * P i.1 i.2 * f i) = 0 ∧
        r = (∑ i : Fin k × Fin k, π i.1 * P i.1 i.2 *
          (∑ j, OMA.S_mo_227037.pairStep P i j * f j) ^ 2) /
          (∑ i : Fin k × Fin k, π i.1 * P i.1 i.2 * (f i) ^ 2)} = 1 := by
      apply IsGreatest.csSup_eq
      constructor
      · refine ⟨fun e => g e.1, ?_, ?_⟩
        · rw [Fintype.sum_prod_type]
          have : ∀ i, ∑ j, π i * P i j * g i = π i * g i := fun i => by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hrow, mul_one]
          simp only [this]
          simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass]
          simp
        · have hT : 0 < ∑ j, π j * g j ^ 2 := by
            have hb : 0 < π b * g b ^ 2 := by
              have : g b = -π a := by simp [g, hab]
              rw [this, neg_sq]
              exact mul_pos (hπ b) (pow_pos (hπ a) 2)
            exact lt_of_lt_of_le hb (Finset.single_le_sum
              (f := fun j => π j * g j ^ 2) (fun j _ => mul_nonneg (hπ j).le (sq_nonneg _))
              (Finset.mem_univ b))
          have hN : ∑ e : Fin k × Fin k, π e.1 * P e.1 e.2 *
              (∑ d, OMA.S_mo_227037.pairStep P e d * g d.1) ^ 2 = ∑ j, π j * g j ^ 2 := by
            rw [num_eq P π hrow hrev (fun e => g e.1)]
            refine Finset.sum_congr rfl fun j _ => ?_
            show π j * (∑ l, P j l * g j) ^ 2 = _
            rw [← Finset.sum_mul, hrow, one_mul]
          have hD : ∑ e : Fin k × Fin k, π e.1 * P e.1 e.2 * g e.1 ^ 2 = ∑ j, π j * g j ^ 2 := by
            rw [den_eq P π (fun e => g e.1)]
            refine Finset.sum_congr rfl fun j _ => ?_
            show π j * ∑ l, P j l * g j ^ 2 = _
            rw [← Finset.sum_mul, hrow, one_mul]
          rw [hN, hD, div_self hT.ne']
      · rintro r ⟨f, -, rfl⟩
        exact div_le_one_of_le₀ (hle f) (hD0 f)
    rw [hsup]
    norm_num
