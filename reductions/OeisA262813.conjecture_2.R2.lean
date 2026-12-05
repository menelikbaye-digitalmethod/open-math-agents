import FormalConjectures.OEIS.«262813»

-- Reduction OeisA262813.conjecture_2.R2 of Sums of a cube, a square, and a positive triangular number — conjecture 2
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA262813_conjecture_2_R2

open OeisA262813 Finset

/-- Completing the square gives the norm u² + 2v² = 8m + 1.
The square indicators account for v = 0 and for the excluded z = 0. -/
def H1 : Prop :=
  ∀ m : ℕ, (2 : ℤ) * ((∑ y ∈ Finset.range (m + 1), ∑ z ∈ Finset.Ico 1 (m + 1),
        if y ^ 2 + Nat.triangular z = m then 1 else 0 : ℕ) : ℤ) =
    (∑ d ∈ (8 * m + 1).divisors, ZMod.χ₈' (d : ZMod 8)) +
      (if IsSquare (8 * m + 1) then 1 else 0) -
      2 * (if IsSquare m then 1 else 0)

/-- A lower bound for the corrected character sum over cubic shifts. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ∉ singletons →
    (4 : ℤ) ≤ (∑ x ∈ ((Finset.range (n + 1)).filter (fun x => x ^ 3 ≤ n)),
      let m := n - x ^ 3
      (∑ d ∈ (8 * m + 1).divisors, ZMod.χ₈' (d : ZMod 8)) +
      (if IsSquare (8 * m + 1) then 1 else 0) -
      2 * (if IsSquare m then 1 else 0))

lemma le_triangular_index (z : ℕ) : z ≤ Nat.triangular z := by
  cases z with
  | zero => decide
  | succ k =>
    unfold Nat.triangular
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
    nlinarith

lemma truncate_binary_fiber (m n : ℕ) (hmn : m ≤ n) :
    (∑ y ∈ Finset.range (n + 1), ∑ z ∈ Finset.Ico 1 (n + 1),
      if y ^ 2 + Nat.triangular z = m then 1 else 0) =
    (∑ y ∈ Finset.range (m + 1), ∑ z ∈ Finset.Ico 1 (m + 1),
      if y ^ 2 + Nat.triangular z = m then 1 else 0) := by
  calc
    _ = ∑ y ∈ Finset.range (m + 1), ∑ z ∈ Finset.Ico 1 (n + 1),
          if y ^ 2 + Nat.triangular z = m then 1 else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ n + 1))
      intro y _ hy
      simp only [Finset.mem_range, not_lt] at hy
      apply Finset.sum_eq_zero
      intro z _
      apply if_neg
      have : y ≤ y ^ 2 := Nat.le_self_pow (by decide) _
      omega
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      symm
      apply Finset.sum_subset (fun z hz ↦ Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hz).1, lt_of_lt_of_le (Finset.mem_Ico.mp hz).2 (by omega)⟩)
      intro z hz hzm
      simp only [Finset.mem_Ico] at hz hzm
      apply if_neg
      have := le_triangular_index z
      omega

lemma count_by_cubes (n : ℕ) :
    OeisA262813.a n =
      ∑ x ∈ (Finset.range (n + 1)).filter (fun x ↦ x ^ 3 ≤ n),
        ∑ y ∈ Finset.range (n - x ^ 3 + 1), ∑ z ∈ Finset.Ico 1 (n - x ^ 3 + 1),
          if y ^ 2 + Nat.triangular z = n - x ^ 3 then 1 else 0 := by
  rw [OeisA262813.a, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ^ 3 ≤ n
  · rw [if_pos hx, ← truncate_binary_fiber (n - x ^ 3) n (Nat.sub_le ..)]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    simp only [beq_iff_eq]
    simp only [show (x ^ 3 + y ^ 2 + Nat.triangular z = n) ↔
      y ^ 2 + Nat.triangular z = n - x ^ 3 by omega]
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro z _
    apply if_neg
    simp only [beq_iff_eq]
    omega

set_option maxRecDepth 10000 in
lemma seven_character_sums (n : ℕ) (h : n ∈ ({1, 9, 21, 35, 98, 152, 306} : Finset ℕ)) :
    (∑ x ∈ (Finset.range (n + 1)).filter (fun x => x ^ 3 ≤ n),
      let m := n - x ^ 3
      (∑ d ∈ (8 * m + 1).divisors, ZMod.χ₈' (d : ZMod 8)) +
        (if IsSquare (8 * m + 1) then 1 else 0) -
        2 * (if IsSquare m then 1 else 0)) = 2 := by
  simp only [mem_insert, mem_singleton] at h
  rcases h with h | h | h | h | h | h | h <;> subst h <;> decide +kernel

lemma twice_count (h : H1) (n : ℕ) : (2 : ℤ) * (a n : ℤ) = (∑ x ∈ ((Finset.range (n + 1)).filter (fun x => x ^ 3 ≤ n)),
      let m := n - x ^ 3
      (∑ d ∈ (8 * m + 1).divisors, ZMod.χ₈' (d : ZMod 8)) +
      (if IsSquare (8 * m + 1) then 1 else 0) -
      2 * (if IsSquare m then 1 else 0)) := by
  rw [count_by_cubes, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => h (n - x ^ 3)

theorem main : H1 → H2 → type_of% @OeisA262813.conjecture_2 := by
  intro h1 h2 n hn
  have h := twice_count h1 n
  constructor
  · intro hsingle
    by_contra hnot
    have hlarge := h2 n hn hnot
    rw [← h, hsingle] at hlarge
    norm_num at hlarge
  · intro hmem
    have htwo := seven_character_sums n hmem
    omega

end OMA.R_OeisA262813_conjecture_2_R2
