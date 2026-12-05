import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Norton prime-factor lower bound (`ω(n) ≥ 15`) for odd perfect numbers with `minFac n ≥ 7`

Reduces `OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1.H2` by applying
Norton's (1960) abundancy-index bound to perfect numbers whose least prime factor is at least `7`.

* `H1` (Norton 1960): every perfect number `n` with `7 ≤ Nat.minFac n` has at least `15` distinct
  prime factors, because the product `∏ p / (p - 1)` over the first `14` primes `≥ 7`
  (`7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59`) is strictly less than `2`.
* `H2`: splits the remaining open case into ruling out `Nat.minFac n = 5` (for `ω(n) ≥ 7`) and
  ruling out `Nat.minFac n ∈ {7, 11, 13, 17}` under the stronger lower bound `15 ≤ ω(n)`.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → 7 ≤ Nat.minFac n → 15 ≤ n.primeFactors.card

def H2 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n → 7 ≤ n.primeFactors.card →
    Nat.minFac n ≠ 5 ∧
      (15 ≤ n.primeFactors.card → Nat.minFac n ∉ ({7, 11, 13, 17} : Set ℕ))

theorem main : H1 → H2 →
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hperf hodd hcard hmem
  obtain ⟨hne5, hge15⟩ := h2 n hperf hodd hcard
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h5 | hrest
  · exact hne5 h5
  · have hge7 : 7 ≤ Nat.minFac n := by
      rcases hrest with h | h | h | h <;> omega
    have hmem' : Nat.minFac n ∈ ({7, 11, 13, 17} : Set ℕ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact hrest
    exact hge15 (h1 n hperf hge7) hmem'

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1
