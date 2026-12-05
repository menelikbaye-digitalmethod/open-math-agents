import OMAStatements.S_arxiv_1809_03462
import Mathlib

-- Lemma 7 of arXiv:1809.03462. Strong induction on r. Writing c_n for the central binomial
-- coefficient and C_n for the Catalan number, the recursion reduces to
-- 2 * sum_{i+j=n} C_i c_j = c_{n+1}, which follows from c_j = (j+1) C_j, the symmetry of the
-- antidiagonal and the Catalan convolution.

namespace OMA.Proof_arxiv_1809_03462

open Finset

theorem key (n : ℕ) :
    2 * ∑ ij ∈ antidiagonal n, catalan ij.1 * Nat.centralBinom ij.2 = Nat.centralBinom (n + 1) := by
  have h1 : ∑ ij ∈ antidiagonal n, catalan ij.1 * Nat.centralBinom ij.2
      = ∑ ij ∈ antidiagonal n, (ij.2 + 1) * (catalan ij.1 * catalan ij.2) := by
    apply sum_congr rfl
    intro ij _
    rw [← succ_mul_catalan_eq_centralBinom]; ring
  have h2 : ∑ ij ∈ antidiagonal n, catalan ij.1 * Nat.centralBinom ij.2
      = ∑ ij ∈ antidiagonal n, (ij.1 + 1) * (catalan ij.1 * catalan ij.2) := by
    rw [h1, ← Finset.Nat.sum_antidiagonal_swap]
    apply sum_congr rfl
    intro ij _
    simp only [Prod.fst_swap, Prod.snd_swap]; ring
  calc 2 * ∑ ij ∈ antidiagonal n, catalan ij.1 * Nat.centralBinom ij.2
      = ∑ ij ∈ antidiagonal n, (ij.2 + 1) * (catalan ij.1 * catalan ij.2)
        + ∑ ij ∈ antidiagonal n, (ij.1 + 1) * (catalan ij.1 * catalan ij.2) := by
        rw [two_mul]; nth_rw 1 [h1]; rw [h2]
    _ = ∑ ij ∈ antidiagonal n, (n + 2) * (catalan ij.1 * catalan ij.2) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro ij h
        have := mem_antidiagonal.mp h
        rw [← this]; ring
    _ = (n + 1 + 1) * catalan (n + 1) := by rw [← mul_sum, catalan_succ']
    _ = Nat.centralBinom (n + 1) := succ_mul_catalan_eq_centralBinom (n + 1)

theorem main_proof : ∀ p : ℕ → ℝ, p 1 = 1 →
    (∀ r : ℕ, 2 ≤ r → p r = ∑ k ∈ Finset.Icc 1 (r - 1), p (r - k) * OMA.S_arxiv_1809_03462.w k) →
    ∀ r : ℕ, 1 ≤ r → p r = ((2 * r - 2).choose (r - 1) : ℝ) / 4 ^ (r - 1) := by
  intro p h1 hrec r hr
  have hc : ∀ j : ℕ, (2 * (j + 1) - 2).choose (j + 1 - 1) = Nat.centralBinom j := by
    intro j
    rw [Nat.centralBinom_eq_two_mul_choose]
    have : 2 * (j + 1) - 2 = 2 * j := by omega
    rw [this, Nat.add_sub_cancel]
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    obtain rfl | hr2 := eq_or_lt_of_le hr
    · simp [h1]
    · obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
      rw [hrec _ (by omega)]
      have hI : Finset.Icc 1 (n + 2 - 1) = Finset.Ico 1 (n + 2) := by
        ext x; simp only [mem_Icc, mem_Ico]; omega
      rw [hI, sum_Ico_eq_sum_range]
      have hterm : ∀ k ∈ range (n + 2 - 1),
          p (n + 2 - (1 + k)) * OMA.S_arxiv_1809_03462.w (1 + k)
            = 2 * ((catalan k : ℝ) * (Nat.centralBinom (n - k) : ℝ)) / 4 ^ (n + 1) := by
        intro k hk
        have hk' : k ≤ n := by have := mem_range.mp hk; omega
        obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
        have e1 : k + d + 2 - (1 + k) = d + 1 := by omega
        have e2 : k + d - k = d := by omega
        rw [e1, e2, ih (d + 1) (by omega) (by omega), add_comm 1 k]
        unfold OMA.S_arxiv_1809_03462.w
        rw [hc, hc, ← succ_mul_catalan_eq_centralBinom k]
        have e3 : (4 : ℝ) ^ (k + d + 1) = 4 ^ (d + 1 - 1) * 4 ^ (k + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [e3]
        push_cast
        field_simp
      rw [sum_congr rfl hterm, ← sum_div, ← mul_sum]
      have hk := key n
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * Nat.centralBinom j)]
        at hk
      have hk' : (2 : ℝ) * ∑ k ∈ range (n + 2 - 1), ((catalan k : ℝ) * (Nat.centralBinom (n - k) : ℝ))
          = (Nat.centralBinom (n + 1) : ℝ) := by
        exact_mod_cast hk
      have e4 : (2 * (n + 2) - 2).choose (n + 2 - 1) = Nat.centralBinom (n + 1) := hc (n + 1)
      rw [hk', e4]
      rfl

end OMA.Proof_arxiv_1809_03462

open OMA.Proof_arxiv_1809_03462 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03462.main := main_proof
