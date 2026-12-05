import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R1

/-! Count singular polynomial evaluation matrices on tuples from the marked strip. -/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical Finset

/-- The incidence estimate in determinant form. Lift a point to all monomials
of bidegree at most (r-1,r-1). Count singular square evaluation matrices
with ordered rows sampled from the marked strip. -/
def H1 : Prop :=
  ∀ β : ℝ, 0 < β → ∃ r : ℕ, 0 < r ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ (n : ℕ) (A : Fin 4 → Finset ℝ²) (k : Fin 4), N ≤ n →
      (Finset.univ.biUnion A).card ≤ n →
      NonCollinearFor 5 ((Finset.univ.biUnion A : Finset ℝ²) : Set ℝ²) →
      (∀ i j, i < j → ∀ p ∈ A i, ∀ q ∈ A j, p 0 < q 0) →
      β * (n : ℝ)^2 ≤ (((A 0 ×ˢ A 3).filter fun e =>
        (∃ p ∈ A 1, p ∈ line[ℝ, e.1, e.2]) ∧
        (∃ q ∈ A 2, q ∈ line[ℝ, e.1, e.2])).card : ℝ) →
      ε * (n : ℝ)^(r*r) ≤
        ((Finset.univ.filter fun t : (Fin r × Fin r) → ↥(A k) =>
          (Matrix.of fun i (j : Fin r × Fin r) =>
            (t i).val 0 ^ j.1.val * (t i).val 1 ^ j.2.val).det = 0).card : ℝ)

/-- Count singular tuples by the first row in the span of the preceding rows.
A proper row span has a nonzero annihilator, giving a polynomial of degree
at most twice the side length of the monomial box. -/
def H2 : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (n : ℕ) (S : Finset ℝ²), S.card ≤ n → 0 < n →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 2*r ∧
      ((Finset.univ.filter fun t : (Fin r × Fin r) → ↥S =>
        (Matrix.of fun i (j : Fin r × Fin r) =>
          (t i).val 0 ^ j.1.val * (t i).val 1 ^ j.2.val).det = 0).card : ℝ) ≤
        (r*r : ℕ) * (n : ℝ)^(r*r-1) *
          (S.filter fun p => eval (fun i => p i) F = 0).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R1.H2 := by
  intro hinc hcount β hβ
  obtain ⟨r, hr, ε, hε, N, h⟩ := hinc β hβ
  have hm : 0 < r*r := Nat.mul_pos hr hr
  have hmr : 0 < ((r*r : ℕ) : ℝ) := by exact_mod_cast hm
  refine ⟨2*r, ε / (r*r : ℕ), div_pos hε hmr, max N 1, ?_⟩
  intro n A k hn hcard hnc hord hd
  have hn' : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn)
  have hs : A k ⊆ Finset.univ.biUnion A :=
    Finset.subset_biUnion_of_mem A (Finset.mem_univ k)
  obtain ⟨F, hf, hdeg, hub⟩ := hcount r hr n (A k) ((Finset.card_le_card hs).trans hcard) hn'
  have hb := (h n A k ((le_max_left N 1).trans hn) hcard hnc hord hd).trans hub
  have he : r*r-1+1 = r*r := by omega
  rw [← he, pow_succ] at hb
  simp only [he] at hb
  have hpow : 0 < (n : ℝ)^(r*r-1) := by positivity
  refine ⟨F, hf, hdeg, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hmr]
  apply le_of_mul_le_mul_right _ hpow
  linarith only [hb]

end OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R1_H2_R1
