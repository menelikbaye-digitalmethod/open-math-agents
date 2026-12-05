import OMAStatements.S_oeis_a056927
import Mathlib

/-!
# A056927 reduced to Legendre's conjecture in each parity class

`a(n) = n² - (largest prime below n²)`, and `a(n) < 2n - 1` says that the largest prime below `n²`
exceeds `(n-1)²`, i.e. that there is a prime in `((n-1)², n²)`. That is Legendre's conjecture for
`m = n - 1`.

The reduction proves the base case `2 ≤ n ≤ 64` outright from explicit prime witnesses (the kernel
checks each witness is prime and lies in `((n-1)², n²)`). What remains is Legendre's conjecture for
`m ≥ 64`, split into the two parity classes of `m`: `H1` for even `m` and `H2` for odd `m`. The two
classes are the two halves of the prime-gap statement along the parity of the square's index, and
each is a genuine open restriction of Legendre's conjecture.

Credit: @hafidh561
-/

namespace OMA.R_oeis_a056927_R1

open OMA.S_oeis_a056927

/-- Legendre's conjecture at even indices `m ≥ 64`: a prime lies strictly between `m²` and `(m+1)²`. -/
def H1 : Prop :=
  ∀ m : ℕ, 64 ≤ m → Even m → ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p

/-- Legendre's conjecture at odd indices `m ≥ 64`: a prime lies strictly between `m²` and `(m+1)²`. -/
def H2 : Prop :=
  ∀ m : ℕ, 64 ≤ m → Odd m → ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p

/-- The base case `2 ≤ n ≤ 64`, by explicit prime witnesses. -/
lemma witness (n : ℕ) (h2 : 2 ≤ n) (h64 : n ≤ 64) :
    ∃ p : ℕ, Nat.Prime p ∧ (n - 1) ^ 2 < p ∧ p < n ^ 2 := by
  interval_cases n
  · -- n = 2
    exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · -- n = 3
    exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · -- n = 4
    exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · -- n = 5
    exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · -- n = 6
    exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · -- n = 7
    exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · -- n = 8
    exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · -- n = 9
    exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · -- n = 10
    exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · -- n = 11
    exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · -- n = 12
    exact ⟨139, by norm_num, by norm_num, by norm_num⟩
  · -- n = 13
    exact ⟨167, by norm_num, by norm_num, by norm_num⟩
  · -- n = 14
    exact ⟨193, by norm_num, by norm_num, by norm_num⟩
  · -- n = 15
    exact ⟨223, by norm_num, by norm_num, by norm_num⟩
  · -- n = 16
    exact ⟨251, by norm_num, by norm_num, by norm_num⟩
  · -- n = 17
    exact ⟨283, by norm_num, by norm_num, by norm_num⟩
  · -- n = 18
    exact ⟨317, by norm_num, by norm_num, by norm_num⟩
  · -- n = 19
    exact ⟨359, by norm_num, by norm_num, by norm_num⟩
  · -- n = 20
    exact ⟨397, by norm_num, by norm_num, by norm_num⟩
  · -- n = 21
    exact ⟨439, by norm_num, by norm_num, by norm_num⟩
  · -- n = 22
    exact ⟨479, by norm_num, by norm_num, by norm_num⟩
  · -- n = 23
    exact ⟨523, by norm_num, by norm_num, by norm_num⟩
  · -- n = 24
    exact ⟨571, by norm_num, by norm_num, by norm_num⟩
  · -- n = 25
    exact ⟨619, by norm_num, by norm_num, by norm_num⟩
  · -- n = 26
    exact ⟨673, by norm_num, by norm_num, by norm_num⟩
  · -- n = 27
    exact ⟨727, by norm_num, by norm_num, by norm_num⟩
  · -- n = 28
    exact ⟨773, by norm_num, by norm_num, by norm_num⟩
  · -- n = 29
    exact ⟨839, by norm_num, by norm_num, by norm_num⟩
  · -- n = 30
    exact ⟨887, by norm_num, by norm_num, by norm_num⟩
  · -- n = 31
    exact ⟨953, by norm_num, by norm_num, by norm_num⟩
  · -- n = 32
    exact ⟨1021, by norm_num, by norm_num, by norm_num⟩
  · -- n = 33
    exact ⟨1087, by norm_num, by norm_num, by norm_num⟩
  · -- n = 34
    exact ⟨1153, by norm_num, by norm_num, by norm_num⟩
  · -- n = 35
    exact ⟨1223, by norm_num, by norm_num, by norm_num⟩
  · -- n = 36
    exact ⟨1291, by norm_num, by norm_num, by norm_num⟩
  · -- n = 37
    exact ⟨1367, by norm_num, by norm_num, by norm_num⟩
  · -- n = 38
    exact ⟨1439, by norm_num, by norm_num, by norm_num⟩
  · -- n = 39
    exact ⟨1511, by norm_num, by norm_num, by norm_num⟩
  · -- n = 40
    exact ⟨1597, by norm_num, by norm_num, by norm_num⟩
  · -- n = 41
    exact ⟨1669, by norm_num, by norm_num, by norm_num⟩
  · -- n = 42
    exact ⟨1759, by norm_num, by norm_num, by norm_num⟩
  · -- n = 43
    exact ⟨1847, by norm_num, by norm_num, by norm_num⟩
  · -- n = 44
    exact ⟨1933, by norm_num, by norm_num, by norm_num⟩
  · -- n = 45
    exact ⟨2017, by norm_num, by norm_num, by norm_num⟩
  · -- n = 46
    exact ⟨2113, by norm_num, by norm_num, by norm_num⟩
  · -- n = 47
    exact ⟨2207, by norm_num, by norm_num, by norm_num⟩
  · -- n = 48
    exact ⟨2297, by norm_num, by norm_num, by norm_num⟩
  · -- n = 49
    exact ⟨2399, by norm_num, by norm_num, by norm_num⟩
  · -- n = 50
    exact ⟨2477, by norm_num, by norm_num, by norm_num⟩
  · -- n = 51
    exact ⟨2593, by norm_num, by norm_num, by norm_num⟩
  · -- n = 52
    exact ⟨2699, by norm_num, by norm_num, by norm_num⟩
  · -- n = 53
    exact ⟨2803, by norm_num, by norm_num, by norm_num⟩
  · -- n = 54
    exact ⟨2909, by norm_num, by norm_num, by norm_num⟩
  · -- n = 55
    exact ⟨3023, by norm_num, by norm_num, by norm_num⟩
  · -- n = 56
    exact ⟨3121, by norm_num, by norm_num, by norm_num⟩
  · -- n = 57
    exact ⟨3229, by norm_num, by norm_num, by norm_num⟩
  · -- n = 58
    exact ⟨3361, by norm_num, by norm_num, by norm_num⟩
  · -- n = 59
    exact ⟨3469, by norm_num, by norm_num, by norm_num⟩
  · -- n = 60
    exact ⟨3593, by norm_num, by norm_num, by norm_num⟩
  · -- n = 61
    exact ⟨3719, by norm_num, by norm_num, by norm_num⟩
  · -- n = 62
    exact ⟨3833, by norm_num, by norm_num, by norm_num⟩
  · -- n = 63
    exact ⟨3967, by norm_num, by norm_num, by norm_num⟩
  · -- n = 64
    exact ⟨4093, by norm_num, by norm_num, by norm_num⟩

/-- A prime below `n²` and above `(n-1)²` gives `a n < 2n - 1`. -/
lemma key {n p : ℕ} (hn : 2 ≤ n) (hp1 : (n - 1) ^ 2 < p) (hp2 : p < n ^ 2)
    (hpp : Nat.Prime p) : a n < 2 * n - 1 := by
  have hp_le : p ≤ n ^ 2 - 1 := by omega
  have hL : p ≤ largestPrimeBelow (n ^ 2) := Nat.le_findGreatest hp_le hpp
  have ha : a n ≤ n ^ 2 - p := by
    unfold a
    exact Nat.sub_le_sub_left hL _
  have hp_le_n2 : p ≤ n ^ 2 := by omega
  have hkey : n ^ 2 - p < 2 * n - 1 := by
    have hpz : ((n : ℤ) - 1) ^ 2 < (p : ℤ) := by
      have hc : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        norm_num
      have h1z : ((n - 1 : ℕ) : ℤ) ^ 2 < (p : ℤ) := by exact_mod_cast hp1
      simpa [hc] using h1z
    have hcast : ((n ^ 2 - p : ℕ) : ℤ) = (n : ℤ) ^ 2 - (p : ℤ) := by
      rw [Nat.cast_sub hp_le_n2]
      push_cast
      ring
    have hgoalz : (n : ℤ) ^ 2 - (p : ℤ) < 2 * (n : ℤ) - 1 := by
      nlinarith [sq_nonneg ((n : ℤ) - 1)]
    have hcast2 : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
      push_cast
      ring
    have : ((n ^ 2 - p : ℕ) : ℤ) < ((2 * n - 1 : ℕ) : ℤ) := by
      rw [hcast, hcast2]
      exact hgoalz
    exact_mod_cast this
  exact lt_of_le_of_lt ha hkey

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a056927.main := by
  intro h1 h2 n hn
  by_cases h64 : n ≤ 64
  · obtain ⟨p, hpp, hp1, hp2⟩ := witness n hn h64
    exact key hn hp1 hp2 hpp
  · have hm64 : 64 ≤ n - 1 := by omega
    have hnm : (n - 1) + 1 = n := by omega
    have hleg : ∃ p : ℕ, (n - 1) ^ 2 < p ∧ p < ((n - 1) + 1) ^ 2 ∧ Nat.Prime p := by
      rcases Nat.even_or_odd (n - 1) with he | ho
      · exact h1 (n - 1) hm64 he
      · exact h2 (n - 1) hm64 ho
    obtain ⟨p, hp1, hp2, hpp⟩ := hleg
    rw [hnm] at hp2
    exact key hn hp1 hp2 hpp

end OMA.R_oeis_a056927_R1
