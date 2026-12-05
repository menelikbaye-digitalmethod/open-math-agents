import OMAReductions.R_OeisA238568_conjecture_3_R1
import Mathlib.NumberTheory.Chebyshev

/-!
# A von Mangoldt estimate for Sun's shifted prime-counting values

For each n, count the distinct sampled integers with von Mangoldt weights.
A prime power contributes the logarithm of its prime base. The same weight
on all composite integers in the ambient interval is exactly the increment
of the Chebyshev function ψ − θ. If the sampled mass exceeds that increment,
at least one sampled integer must be prime.

The first hypothesis is a correlation estimate on the sampled values. The
second only concerns proper prime powers near a square and can be studied
independently of how the sample occupies the interval. The threshold
n log(2)/2 permits both numerical inequalities to be tested exactly by
multiplying prime bases and comparing the squared products with 2^n.

For H2, write u = n² + π(n(n−1)) and h = ⌊√u⌋ − n. Chebyshev's
prime-counting bound gives h = o(n). For large n each prime in (n,n+h]
divides the binomial coefficient (n+h choose h), whose logarithm is o(n)
by the bound h log(e(n+h)/h). This bounds the prime-square contribution
apart from the possible endpoint n². All powers with exponent at least
three contribute O(u^(1/3) (log u)^2), also o(n). Thus H2 eventually
holds; a proof for all n > 100 still needs an effective cutoff and the
intervening finite range.
-/

namespace OMA.R_OeisA238568_conjecture_3_R1_H2_R2

open Finset ArithmeticFunction

/-- A lower bound on the von Mangoldt mass of the distinct sampled values. -/
def H1 : Prop := ∀ n : ℕ, 100 < n →
  let S := (Ico 1 n).image (fun k => n^2 + Nat.primeCounting (k*n) - 1)
  (n : ℝ) * Real.log 2 / 2 < ∑ m ∈ S, vonMangoldt m

/-- An upper bound on the contribution of all proper prime powers in the
ambient interval [n², n² + π(n(n−1))]. -/
def H2 : Prop := ∀ n : ℕ, 100 < n →
  let l : ℕ := n^2 - 1
  let u : ℕ := n^2 + Nat.primeCounting (n*(n-1))
  (Chebyshev.psi u - Chebyshev.theta u) - (Chebyshev.psi l - Chebyshev.theta l)
    ≤ (n : ℝ) * Real.log 2 / 2

lemma composite_mass {l u : ℕ} (hlu : l ≤ u) (S : Finset ℕ)
    (hS : ∀ m ∈ S, l < m ∧ m ≤ u ∧ ¬m.Prime) :
    ∑ m ∈ S, vonMangoldt m ≤
      (Chebyshev.psi u - Chebyshev.theta u) - (Chebyshev.psi l - Chebyshev.theta l) := by
  classical
  let A := (Ioc 0 l).filter (fun m : ℕ => ¬m.Prime)
  let B := (Ioc 0 u).filter (fun m : ℕ => ¬m.Prime)
  have dis : Disjoint S A := by
    apply Finset.disjoint_left.mpr
    intro m hm ha
    exact (Nat.not_le_of_lt (hS m hm).1) (mem_Ioc.mp (mem_filter.mp ha).1).2
  have incl : S ∪ A ⊆ B := by
    intro m hm
    apply mem_filter.mpr
    rcases mem_union.mp hm with hs | ha
    · obtain ⟨h₁,h₂,h₃⟩ := hS m hs
      exact ⟨mem_Ioc.mpr ⟨by omega, h₂⟩, h₃⟩
    · obtain ⟨hi,hp⟩ := mem_filter.mp ha
      obtain ⟨pos,le⟩ := mem_Ioc.mp hi
      exact ⟨mem_Ioc.mpr ⟨pos, le.trans hlu⟩, hp⟩
  have bound := sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => vonMangoldt m)
    incl (fun _ _ _ => vonMangoldt_nonneg)
  rw [sum_union dis] at bound
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.psi_sub_theta_eq_sum_not_prime]
  simpa only [Nat.floor_natCast] using (le_sub_iff_add_le.mpr bound)

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_3_R1.H2 := by
  intro mass error n hn
  classical
  by_contra! absent
  let S := (Ico 1 n).image (fun k => n^2 + Nat.primeCounting (k*n) - 1)
  have hi := composite_mass (l := n^2-1) (u := n^2 + Nat.primeCounting (n*(n-1)))
    (by omega) S (by
      intro m hm
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
      obtain ⟨hk₁,hk₂⟩ := mem_Ico.mp hk
      have hpi : 1 ≤ Nat.primeCounting (k*n) := by
        calc
          1 = Nat.primeCounting 2 := by decide
          _ ≤ _ := Nat.monotone_primeCounting (by nlinarith)
      have top := Nat.monotone_primeCounting
        (show k*n ≤ n*(n-1) by rw [Nat.mul_comm k n]; exact Nat.mul_le_mul_left _ (by omega))
      exact ⟨by have : 0 < n^2 := pow_pos (by omega) 2; omega, by omega, absent k hk₁ hk₂⟩)
  exact (not_lt_of_ge (hi.trans (error n hn))) (mass n hn)

end OMA.R_OeisA238568_conjecture_3_R1_H2_R2
