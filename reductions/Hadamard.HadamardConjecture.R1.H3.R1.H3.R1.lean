import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1

/-!
# Scarpis orders and symmetric designs in the remaining odd Hadamard case

The Scarpis–Đoković construction gives a matrix of order q(q+1) from the
Paley matrix of order q+1. See https://arxiv.org/abs/1601.00635.
The other branch asks for incidence blocks whose sizes and intersections
are exactly the parameters of a symmetric Hadamard design.
-/

open scoped BigOperators

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1

/-- Scarpis–Đoković over finite fields of prime-power order 3 modulo 4. -/
def H1 : Prop :=
  ∀ q : ℕ, IsPrimePow q → q % 4 = 3 →
    ∃ M, Hadamard.IsHadamard' (n := q * (q + 1)) M

/-- Symmetric designs at the remaining orders. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → k ≠ 23 → k ≠ 29 →
    ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4 * k = q * (q + 1)) →
    ∃ blocks : Fin (4 * k - 1) → Finset (Fin (4 * k - 1)),
      (∀ i, (blocks i).card = 2 * k - 1) ∧
      (∀ i j, i ≠ j → ((blocks i) ∩ (blocks j)).card = k - 1)

theorem hadamard_of_design {k : ℕ} (hk : 0 < k)
    (blocks : Fin (4 * k - 1) → Finset (Fin (4 * k - 1)))
    (hsize : ∀ j, (blocks j).card = 2 * k - 1)
    (hinter : ∀ j l, j ≠ l → ((blocks j) ∩ (blocks l)).card = k - 1) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * k) M := by
  let v := 4 * k - 1
  let indicator (B : Finset (Fin v)) (x : Fin v) : ℝ :=
    if x ∈ B then 1 else 0

  let sign (B : Finset (Fin v)) (x : Fin v) : ℝ :=
    2 * indicator B x - 1

  have sum_indicator (B : Finset (Fin v)) :
      (∑ x : Fin v, indicator B x) = B.card := by
    simp [indicator]

  have indicator_mul (B C : Finset (Fin v)) (x : Fin v) :
      indicator B x * indicator C x = indicator (B ∩ C) x := by
    by_cases hx : x ∈ B <;> by_cases hy : x ∈ C <;> simp [indicator, hx, hy]

  have sum_sign (B : Finset (Fin v)) :
      (∑ x : Fin v, sign B x) = 2 * (B.card : ℝ) - v := by
    simp [sign, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_indicator]

  have sum_sign_mul (B C : Finset (Fin v)) :
      (∑ x : Fin v, sign B x * sign C x) =
        4 * ((B ∩ C).card : ℝ) - 2 * (B.card : ℝ) - 2 * (C.card : ℝ) + v := by
    have h (x : Fin v) : sign B x * sign C x =
        4 * (indicator B x * indicator C x) - 2 * indicator B x - 2 * indicator C x + 1 := by
      unfold sign
      ring
    simp_rw [h, indicator_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_indicator]
    simp
  have hfour : (v : ℝ) = 4 * (k : ℝ) - 1 := by
    dsimp [v]
    rw [Nat.cast_sub (by omega : 1 ≤ 4 * k)]
    push_cast
    ring
  have htwo : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
    push_cast
    ring
  have hone : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    norm_num
  have hcard : Fintype.card (Option (Fin v)) = 4 * k := by
    simp [v]
    omega
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let A : Matrix (Option (Fin v)) (Option (Fin v)) ℝ := fun i j =>
    match i, j with
    | some x, some y => sign (blocks y) x
    | _, _ => 1
  have hA (i j : Option (Fin v)) : A i j ∈ ({1, -1} : Finset ℝ) := by
    rcases i with _ | i <;> rcases j with _ | j <;> simp [A]
    by_cases h : i ∈ blocks j <;> norm_num [sign, indicator, h]
  have hdot (i j : Option (Fin v)) :
      (∑ x : Option (Fin v), A x i * A x j) = if i = j then ((4 * k : ℕ) : ℝ) else 0 := by
    rw [Fintype.sum_option]
    rcases i with _ | i <;> rcases j with _ | j
    · simp [A, hfour]
    · simp [A, sum_sign, hsize, hfour, htwo]
      ring
    · simp [A, sum_sign, hsize, hfour, htwo]
      ring
    · simp only [A, one_mul, Option.some.injEq]
      rw [sum_sign_mul, hsize, hsize, htwo, hfour]
      by_cases h : i = j
      · subst j
        simp [hsize, htwo]
        ring
      · rw [if_neg h, hinter _ _ h, hone]
        ring
  let M : Matrix (Fin (4 * k)) (Fin (4 * k)) ℝ := A.submatrix e e
  refine ⟨M, fun i j => hA (e i) (e j), ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  change (∑ x, A (e x) (e i) * A (e x) (e j)) = _
  rw [e.sum_comp (fun x => A x (e i) * A x (e j)), hdot, ← Matrix.diagonal_natCast]
  simp [Matrix.diagonal_apply, e.injective.eq_iff]

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1.H3 := by
  intro scarpis designs k hk h23 h29 h4 h2
  by_cases h : ∃ q : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4 * k = q * (q + 1)
  · obtain ⟨q, hq, hc, order⟩ := h
    rw [order]
    exact scarpis q hq hc
  · obtain ⟨B, sizes, intersections⟩ := designs k hk h23 h29 h4 h2 h
    exact hadamard_of_design hk.pos B sizes intersections

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1
