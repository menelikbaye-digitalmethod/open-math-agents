import FormalConjectures.ErdosProblems.«322»
import Mathlib

-- Count ordered arrays of positive representations sharing a sum in (N, 2N].
-- H1 is a lower bound for the number of integral points on the equal-sums
-- system. H2 groups these points by their common sum. The proof extracts
-- a large fiber in each of arbitrarily distant dyadic intervals.
namespace OMA.R_Erdos322_erdos_322_R3

open Erdos322

def H1 : Prop := ∀ k : ℕ, 3 ≤ k → ∃ m : ℕ, ∀ B : ℕ, ∃ N ≥ B,
    (2*N)^2 < ((Finset.univ : Finset (Fin (m+1) → Fin k → Fin (2*N+1))).filter
      (fun a ↦ (∀ j i, 0 < (a j i : ℕ)) ∧
        (∑ i, (a 0 i : ℕ)^k) ∈ Finset.Ioc N (2*N) ∧
        ∀ j, (∑ i, (a j i : ℕ)^k) = ∑ i, (a 0 i : ℕ)^k)).card

def H2 : Prop := ∀ k m N : ℕ, 3 ≤ k →
    ((Finset.univ : Finset (Fin (m+1) → Fin k → Fin (2*N+1))).filter
      (fun a ↦ (∀ j i, 0 < (a j i : ℕ)) ∧
        (∑ i, (a 0 i : ℕ)^k) ∈ Finset.Ioc N (2*N) ∧
        ∀ j, (∑ i, (a j i : ℕ)^k) = ∑ i, (a 0 i : ℕ)^k)).card ≤
      ∑ n ∈ Finset.Ioc N (2*N), representationCount k n ^ (m+1)




theorem peaks_of_dyadic_moments (r : ℕ → ℕ) (m : ℕ)
    (h : ∀ B : ℕ, ∃ N ≥ B, (2*N)^2 < ∑ n ∈ Finset.Ioc N (2*N), r n ^ m) :
    {n : ℕ | n < r n ^ m}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨N, hB, hN⟩ := h B
  by_contra! hn
  have bound : ∑ n ∈ Finset.Ioc N (2*N), r n ^ m ≤
      ∑ _n ∈ Finset.Ioc N (2*N), 2*N := by
    apply Finset.sum_le_sum
    intro n hnI
    obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp hnI
    by_contra! bad
    have mem : n ∈ {n : ℕ | n < r n ^ m} := lt_of_le_of_lt hi bad
    exact (not_lt_of_ge (hn n mem)) (lt_of_le_of_lt hB lo)
  simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at bound
  nlinarith [Nat.sub_le (2*N) N, Nat.mul_le_mul_right (2*N) (Nat.sub_le (2*N) N)]

theorem main : H1 → H2 → type_of% @Erdos322.erdos_322 := by
  intro points fibers k hk
  obtain ⟨m, hm⟩ := points k hk
  have h := peaks_of_dyadic_moments (representationCount k) (m+1) (by
    intro B
    obtain ⟨N, hB, hN⟩ := hm B
    exact ⟨N, hB, lt_of_lt_of_le hN (fibers k m N hk)⟩)
  refine ⟨((m+1 : ℕ) : ℝ)⁻¹, by positivity, h.mono ?_⟩
  intro n hn
  change n < representationCount k n ^ (m+1) at hn
  change (n : ℝ) ^ ((m+1 : ℕ) : ℝ)⁻¹ < _
  have casted : (n : ℝ) < (representationCount k n : ℝ) ^ (m+1) := by exact_mod_cast hn
  have lifted := Real.rpow_lt_rpow (Nat.cast_nonneg n) casted
    (by positivity : 0 < ((m+1 : ℕ) : ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega : m+1 ≠ 0)] at lifted

end OMA.R_Erdos322_erdos_322_R3
