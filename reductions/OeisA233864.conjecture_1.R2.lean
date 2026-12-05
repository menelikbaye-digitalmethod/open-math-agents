import FormalConjectures.OEIS.«233864»

/-!
Zhi-Wei Sun's first conjecture. Use symmetric Goldbach pairs about 2n-1
and test whether their distance minus one is prime. Such a distance is
the divisor sum of that prime. The two obligations are a restricted
Goldbach existence statement and a relative count with logarithmic slack.
-/

namespace OMA.R_OeisA233864_conjecture_1_R2

open OeisA233864 ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- A noncentral Goldbach representation with distance at least two. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n →
    ((Finset.Ico 2 (2*n-1)).filter fun m =>
      (2*n-1-m).Prime ∧ (2*n-1+m).Prime).Nonempty

/-- Compare all eligible distances with the subfamily having a prime predecessor.
This inequality can hold at an empty Goldbach fibre. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 3 < n →
    let distances := (Finset.Ico 2 (2*n-1)).filter fun m =>
      (2*n-1-m).Prime ∧ (2*n-1+m).Prime
    distances.card ≤ C * (n.log2 + 1)^2 * (distances.filter fun m => (m-1).Prime).card

theorem main : H1 → H2 → type_of% @OeisA233864.conjecture_1 := by
  intro pairs comparison n hn
  obtain ⟨C, hC⟩ := comparison
  let distances := (Finset.Ico 2 (2*n-1)).filter fun m =>
      (2*n-1-m).Prime ∧ (2*n-1+m).Prime
  have positive : 0 < distances.card := Finset.card_pos.mpr (pairs n hn)
  have bound : distances.card ≤ C * (n.log2 + 1)^2 *
      (distances.filter fun m => (m-1).Prime).card := hC n hn
  have kept : 0 < (distances.filter fun m => (m-1).Prime).card := by
    by_cases zero : (distances.filter fun m => (m-1).Prime).card = 0
    · rw [zero, Nat.mul_zero] at bound
      omega
    · omega
  obtain ⟨m, hm⟩ := Finset.card_pos.mp kept
  obtain ⟨hd, hp⟩ := Finset.mem_filter.mp hm
  obtain ⟨hr, hleft, hright⟩ := Finset.mem_filter.mp (show m ∈ ((Finset.Ico 2 (2*n-1)).filter fun m =>
      (2*n-1-m).Prime ∧ (2*n-1+m).Prime) from hd)
  obtain ⟨hm2, hmN⟩ := Finset.mem_Ico.mp hr
  have sig : σ 1 (m-1) = m := by
    have h := sigma_one_apply_prime_pow (i := 1) hp
    simp [Finset.sum_range_succ] at h
    omega
  unfold a
  rw [if_neg (by omega : n ≠ 0)]
  apply Finset.card_pos.mpr
  refine ⟨m, Finset.mem_filter.mpr ⟨?_, hmN, hleft, hright⟩⟩
  exact Finset.mem_image.mpr ⟨m-1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, sig⟩

end OMA.R_OeisA233864_conjecture_1_R2
