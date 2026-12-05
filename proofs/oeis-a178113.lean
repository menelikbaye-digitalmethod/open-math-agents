import OMAStatements.S_oeis_a178113
import Mathlib

-- Problem: A178113, Jason Yuen's conjecture a(2n) = A005773(n+1), a(2n+1) = 2 a(2n).
-- Upstream: formal-conjectures statements/oeis-a178113.lean:0 (declaration OMA.S_oeis_a178113.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The defining triangular system `Sum_k T(n,k) a(k) = b(n)` splits by parity into
`Sum_j C(m,j) a(2j) = C(2m+1,m)` and `Sum_j C(m,j) a(2j+1) = C(2m+2,m+1)`. Binomial inversion
gives `a(2m) = Sum_k (-1)^(m+k) C(m,k) C(2k+1,k)`, which is the stated formula for A005773(m+1),
and `C(2k+2,k+1) = 2 C(2k+1,k)` gives `a(2m+1) = 2 a(2m)`. -/

namespace OMA.A178113Aux

open OMA.S_oeis_a178113 Finset

lemma a_eq (n : ℕ) : a n = b n - ∑ k ∈ range n, T n k * a k := by
  rw [a, Fin.sum_univ_eq_sum_range (fun k => T n k * a k) n]

lemma hsum (n : ℕ) : ∑ k ∈ range (n + 1), T n k * a k = b n := by
  have h := a_eq n
  have hT : T n n = 1 := by
    unfold T
    rw [if_pos ⟨le_rfl, by omega⟩, Nat.choose_self]
    rfl
  rw [sum_range_succ, hT, one_mul]
  linarith

lemma split_even (g : ℕ → ℤ) (m : ℕ) :
    ∑ k ∈ range (2 * m + 1), g k = ∑ j ∈ range (m + 1), g (2 * j) + ∑ j ∈ range m, g (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun j => g (2 * j)) (m + 1), sum_range_succ (fun j => g (2 * j + 1)) m,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    ring

lemma split_odd (g : ℕ → ℤ) (m : ℕ) :
    ∑ k ∈ range (2 * m + 2), g k =
      ∑ j ∈ range (m + 1), g (2 * j) + ∑ j ∈ range (m + 1), g (2 * j + 1) := by
  rw [show 2 * m + 2 = 2 * m + 1 + 1 by ring, sum_range_succ, split_even,
    sum_range_succ (fun j => g (2 * j + 1)) m]
  ring

lemma even_sys (m : ℕ) :
    ∑ j ∈ range (m + 1), ((m.choose j : ℕ) : ℤ) * a (2 * j) = (((2 * m + 1).choose m : ℕ) : ℤ) := by
  have h := hsum (2 * m)
  rw [split_even] at h
  have h0 : ∑ j ∈ range m, T (2 * m) (2 * j + 1) * a (2 * j + 1) = 0 := by
    apply sum_eq_zero
    intro j _
    unfold T
    rw [if_neg (by omega), zero_mul]
  have h1 : ∑ j ∈ range (m + 1), T (2 * m) (2 * j) * a (2 * j) =
      ∑ j ∈ range (m + 1), ((m.choose j : ℕ) : ℤ) * a (2 * j) := by
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    unfold T
    rw [if_pos ⟨by omega, by omega⟩, show 2 * m / 2 = m by omega, show 2 * j / 2 = j by omega]
  rw [h0, add_zero, h1] at h
  rw [h]
  unfold b
  rw [show (2 * m + 1) / 2 = m by omega]

lemma odd_sys (m : ℕ) :
    ∑ j ∈ range (m + 1), ((m.choose j : ℕ) : ℤ) * a (2 * j + 1) =
      (((2 * m + 2).choose (m + 1) : ℕ) : ℤ) := by
  have h := hsum (2 * m + 1)
  rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, split_odd] at h
  have h0 : ∑ j ∈ range (m + 1), T (2 * m + 1) (2 * j) * a (2 * j) = 0 := by
    apply sum_eq_zero
    intro j _
    unfold T
    rw [if_neg (by omega), zero_mul]
  have h1 : ∑ j ∈ range (m + 1), T (2 * m + 1) (2 * j + 1) * a (2 * j + 1) =
      ∑ j ∈ range (m + 1), ((m.choose j : ℕ) : ℤ) * a (2 * j + 1) := by
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    unfold T
    rw [if_pos ⟨by omega, by omega⟩, show (2 * m + 1) / 2 = m by omega,
      show (2 * j + 1) / 2 = j by omega]
  rw [h0, zero_add, h1] at h
  rw [h]
  unfold b
  rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show 2 * m + 1 + 1 = 2 * m + 2 by ring]

lemma inversion (x y : ℕ → ℤ)
    (h : ∀ m, ∑ j ∈ range (m + 1), ((m.choose j : ℕ) : ℤ) * x j = y m) (m : ℕ) :
    x m = ∑ k ∈ range (m + 1), (-1) ^ (m + k) * ((m.choose k : ℕ) : ℤ) * y k := by
  simp_rw [← h, mul_sum]
  rw [range_eq_Ico]
  simp_rw [range_eq_Ico]
  rw [← sum_Ico_Ico_comm 0 (m + 1)
    (fun j k => (-1) ^ (m + k) * ((m.choose k : ℕ) : ℤ) * (((k.choose j : ℕ) : ℤ) * x j))]
  have inner : ∀ j ∈ Ico 0 (m + 1),
      ∑ k ∈ Ico j (m + 1), (-1) ^ (m + k) * ((m.choose k : ℕ) : ℤ) * (((k.choose j : ℕ) : ℤ) * x j)
        = if j = m then x j else 0 := by
    intro j hj
    rw [mem_Ico] at hj
    have e : ∀ k ∈ Ico j (m + 1),
        (-1) ^ (m + k) * ((m.choose k : ℕ) : ℤ) * (((k.choose j : ℕ) : ℤ) * x j) =
          ((-1) ^ (m + j) * ((m.choose j : ℕ) : ℤ) * x j) *
            ((-1) ^ (k - j) * (((m - j).choose (k - j) : ℕ) : ℤ)) := by
      intro k hk
      rw [mem_Ico] at hk
      have hc : m.choose k * k.choose j = m.choose j * (m - j).choose (k - j) :=
        Nat.choose_mul (by omega)
      have hpow : ((-1 : ℤ)) ^ (m + k) = (-1) ^ (m + j) * (-1) ^ (k - j) := by
        rw [← pow_add]
        have : m + k = m + j + (k - j) := by omega
        rw [this]
      rw [hpow]
      have hc' : ((m.choose k : ℕ) : ℤ) * ((k.choose j : ℕ) : ℤ) =
          ((m.choose j : ℕ) : ℤ) * (((m - j).choose (k - j) : ℕ) : ℤ) := by exact_mod_cast hc
      linear_combination ((-1 : ℤ) ^ (m + j) * (-1) ^ (k - j) * x j) * hc'
    rw [sum_congr rfl e, ← mul_sum, sum_Ico_eq_sum_range]
    have e2 : ∑ t ∈ range (m + 1 - j), (-1 : ℤ) ^ (j + t - j) * (((m - j).choose (j + t - j) : ℕ) : ℤ)
        = ∑ t ∈ range (m - j + 1), (-1 : ℤ) ^ t * (((m - j).choose t : ℕ) : ℤ) := by
      rw [show m + 1 - j = m - j + 1 by omega]
      apply sum_congr rfl
      intro t _
      rw [show j + t - j = t by omega]
    rw [e2, Int.alternating_sum_range_choose]
    by_cases hjm : j = m
    · subst hjm
      simp
    · rw [if_neg (by omega), if_neg hjm, mul_zero]
  rw [sum_congr rfl inner, sum_ite_eq' (Ico 0 (m + 1)) m (fun j => x j), if_pos (by simp)]

theorem solve : ∀ n : ℕ, a (2 * n) = A005773 (n + 1) ∧ a (2 * n + 1) = 2 * a (2 * n) := by
  intro n
  have he := inversion (fun j => a (2 * j)) (fun m => (((2 * m + 1).choose m : ℕ) : ℤ))
    even_sys n
  have ho := inversion (fun j => a (2 * j + 1)) (fun m => (((2 * m + 2).choose (m + 1) : ℕ) : ℤ))
    odd_sys n
  have hA : A005773 (n + 1) = ∑ k ∈ range (n + 1),
      (-1) ^ (n + k) * ((n.choose k : ℕ) : ℤ) * (((2 * k + 1).choose k : ℕ) : ℤ) := by
    rw [A005773]
    apply sum_congr rfl
    intro k _
    rw [Nat.choose_symm_half]
  refine ⟨by rw [he, hA], ?_⟩
  rw [ho, he, mul_sum]
  apply sum_congr rfl
  intro k _
  have hc : (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose k := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, Nat.choose_succ_succ, Nat.choose_symm_half]
    ring
  rw [hc]
  push_cast
  ring

end OMA.A178113Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a178113.main := OMA.A178113Aux.solve
