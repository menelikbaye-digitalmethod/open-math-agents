import OMAReductions.R_arxiv_1906_05798_R1
import Mathlib

-- Step arxiv-1906.05798.R1.H1: hypothesis H1 of reduction arxiv-1906.05798.R1
-- Credit: @shenxicao
-- With at most one distinct prime factor, alpha1 = alpha2 = 1 is forced, so sigma(n) = n.
-- For n > 1 the divisor 1 makes sigma(n) at least n + 1; for n = 1, omega(1) = 0 leaves no room.

open ArithmeticFunction OMA.S_arxiv_1906_05798

theorem OMA.solution : OMA.R_arxiv_1906_05798_R1.H1 := by
  rintro n - hω ⟨hpos, a₁, a₂, h1, h2, hmax, heq⟩
  have hm1 := le_max_left a₁ a₂
  have hm2 := le_max_right a₁ a₂
  have ha1 : a₁ = 1 := by omega
  have ha2 : a₂ = 1 := by omega
  subst ha1 ha2
  simp only [one_mul] at heq
  rcases Nat.lt_or_ge 1 n with hn | hn
  · have hsum : sigma 1 n = ∑ d ∈ n.properDivisors, d + n := by
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have h1mem : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr hn
    have hge : 1 ≤ ∑ d ∈ n.properDivisors, d := Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) h1mem
    omega
  · have : n = 1 := by omega
    subst this
    simp at hmax
