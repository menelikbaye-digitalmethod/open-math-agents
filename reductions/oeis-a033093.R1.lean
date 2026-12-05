import OMAStatements.S_oeis_a033093
import Mathlib

-- Reduction oeis-a033093.R1 of A033093: the number of zero digits of n in bases 2 to n + 1 tends
-- to infinity, and it equals 1 only for n = 2, 3, 7.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A033093 to the prime case
Credit: @loopstudioapp

Proved here: a(2) = a(3) = a(7) = 1 and a(1) = 0 (computation), and a(n) >= 2 for composite n:
n is 10 in base n, and for its least prime factor d < n the last digit in base d is 0.
Left: a(n) tends to infinity (H1) and a(p) is not 1 for primes p other than 2, 3, 7 (H2).
-/

namespace OMA.R_oeis_a033093_R1

open OMA.S_oeis_a033093 Filter

def H1 : Prop := Tendsto a atTop atTop

def H2 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 7 → a p ≠ 1

lemma zero_digit {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) (hd : b ∣ n) :
    1 ≤ ((Nat.digits b n).filter (· = 0)).length := by
  rw [Nat.digits_def' (by omega) hn, Nat.mod_eq_zero_of_dvd hd]
  simp

lemma composite_ge {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime) : 2 ≤ a n := by
  have hlt : n.minFac < n := (Nat.not_prime_iff_minFac_lt hn).mp hnp
  have hd2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hsub : ({n.minFac, n} : Finset ℕ) ⊆ Finset.Icc 2 (n + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_Icc]
    omega
  have hle := Finset.sum_le_sum_of_subset (f := fun b => ((Nat.digits b n).filter (· = 0)).length)
    hsub
  rw [Finset.sum_pair (by omega)] at hle
  have h1 := zero_digit hd2 (by omega) (Nat.minFac_dvd n)
  have h2 := zero_digit hn (by omega) (dvd_refl n)
  unfold a
  omega

lemma a_one : a 1 = 0 := by decide

lemma a_two : a 2 = 1 := by decide

lemma a_three : a 3 = 1 := by decide

lemma a_seven : a 7 = 1 := by decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a033093.main := by
  intro h1 h2
  refine ⟨h1, fun n hn => ⟨fun ha => ?_, fun h => ?_⟩⟩
  · by_cases h1n : n = 1
    · subst h1n
      rw [a_one] at ha
      omega
    by_cases hp : n.Prime
    · by_contra hc
      push_neg at hc
      exact h2 n hp hc.1 hc.2.1 hc.2.2 ha
    · have := composite_ge (by omega) hp
      omega
  · rcases h with rfl | rfl | rfl
    · exact a_two
    · exact a_three
    · exact a_seven

end OMA.R_oeis_a033093_R1
