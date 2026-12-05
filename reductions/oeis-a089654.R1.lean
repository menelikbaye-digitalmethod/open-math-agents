import OMAStatements.S_oeis_a089654
import Mathlib

-- Reduction oeis-a089654.R1 of A089654: the n >= 1 with 2n + 1 - 2^k prime for every k >= 1 with
-- 2^k < 2n + 1 are exactly 3, 7, 10, 22, 37 and 52.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A089654 to rows with 2n + 1 divisible by 15
Credit: @loopstudioapp

Proved here: the six listed rows are all prime, and no other n <= 18 has this property (a finite
check). For n >= 19 write N = 2n + 1 >= 39. The rows N - 4 and N - 8 cover both nonzero classes
mod 3, the rows N - 4, N - 8, N - 16 and N - 32 cover all nonzero classes mod 5, and N - 2, N - 4,
N - 8 cover the classes 2, 4, 1 mod 7; each of these rows exceeds 7. So 15 divides N and
N = 0, 3, 5 or 6 mod 7.
Left: such an n is 52 when 7 divides N (H1) and is 22 or 37 otherwise (H2).
-/

namespace OMA.R_oeis_a089654_R1

open OMA.S_oeis_a089654

def H1 : Prop := ∀ n : ℕ, 19 ≤ n → RowAllPrime n → (2 * n + 1) % 15 = 0 →
    (2 * n + 1) % 7 = 0 → n = 52

def H2 : Prop := ∀ n : ℕ, 19 ≤ n → RowAllPrime n → (2 * n + 1) % 15 = 0 →
    ((2 * n + 1) % 7 = 3 ∨ (2 * n + 1) % 7 = 5 ∨ (2 * n + 1) % 7 = 6) → n = 22 ∨ n = 37

lemma row_iff (n K : ℕ) (hK : 2 * n + 1 ≤ 2 ^ K) :
    RowAllPrime n ↔ ∀ k < K, 1 ≤ k → 2 ^ k < 2 * n + 1 → (2 * n + 1 - 2 ^ k).Prime := by
  constructor
  · intro h k _ hk1 hlt
    exact h k hk1 hlt
  · intro h k hk1 hlt
    have hkK : k < K := by
      have : 2 ^ k < 2 ^ K := lt_of_lt_of_le hlt hK
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
    exact h k hkK hk1 hlt

lemma small_table : ∀ n < 19, (1 ≤ n ∧ n ≠ 3 ∧ n ≠ 7 ∧ n ≠ 10) →
    ∃ k < 6, 1 ≤ k ∧ 2 ^ k < 2 * n + 1 ∧ ¬ (2 * n + 1 - 2 ^ k).Prime := by
  decide

lemma small_check (n : ℕ) (hn : n < 19) (hn1 : 1 ≤ n)
    (h : ∀ k < 6, 1 ≤ k → 2 ^ k < 2 * n + 1 → (2 * n + 1 - 2 ^ k).Prime) :
    n = 3 ∨ n = 7 ∨ n = 10 := by
  by_contra hc
  push_neg at hc
  obtain ⟨k, hk, hk1, hlt, hnp⟩ := small_table n hn ⟨hn1, hc.1, hc.2.1, hc.2.2⟩
  exact hnp (h k hk hk1 hlt)

lemma list_check : ∀ n ∈ ({3, 7, 10, 22, 37, 52} : Finset ℕ),
    ∀ k < 7, 1 ≤ k → 2 ^ k < 2 * n + 1 → (2 * n + 1 - 2 ^ k).Prime := by
  decide

lemma np {m d : ℕ} (hd : m % d = 0) (h1 : 1 < d) (hlt : d < m) : ¬ m.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega

lemma large {n : ℕ} (hn : 19 ≤ n) (h : RowAllPrime n) :
    (2 * n + 1) % 15 = 0 ∧ (2 * n + 1) % 7 ≠ 1 ∧ (2 * n + 1) % 7 ≠ 2 ∧
      (2 * n + 1) % 7 ≠ 4 := by
  have r1 := h 1 (by norm_num) (by norm_num; omega)
  have r2 := h 2 (by norm_num) (by norm_num; omega)
  have r3 := h 3 (by norm_num) (by norm_num; omega)
  have r4 := h 4 (by norm_num) (by norm_num; omega)
  have r5 := h 5 (by norm_num) (by norm_num; omega)
  norm_num at r1 r2 r3 r4 r5
  have m3 : (2 * n + 1) % 3 = 0 := by
    by_contra hc
    have : (2 * n + 1) % 3 = 1 ∨ (2 * n + 1) % 3 = 2 := by omega
    rcases this with h' | h'
    · exact np (d := 3) (by omega) (by norm_num) (by omega) r2
    · exact np (d := 3) (by omega) (by norm_num) (by omega) r3
  have m5 : (2 * n + 1) % 5 = 0 := by
    by_contra hc
    have : (2 * n + 1) % 5 = 1 ∨ (2 * n + 1) % 5 = 2 ∨ (2 * n + 1) % 5 = 3 ∨
        (2 * n + 1) % 5 = 4 := by omega
    rcases this with h' | h' | h' | h'
    · exact np (d := 5) (by omega) (by norm_num) (by omega) r4
    · exact np (d := 5) (by omega) (by norm_num) (by omega) r5
    · exact np (d := 5) (by omega) (by norm_num) (by omega) r3
    · exact np (d := 5) (by omega) (by norm_num) (by omega) r2
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro h'
    exact np (d := 7) (by omega) (by norm_num) (by omega) r3
  · intro h'
    exact np (d := 7) (by omega) (by norm_num) (by omega) r1
  · intro h'
    exact np (d := 7) (by omega) (by norm_num) (by omega) r2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a089654.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn1, hrow⟩
    by_cases hn : n < 19
    · have := small_check n hn hn1 ((row_iff n 6 (by norm_num; omega)).mp hrow)
      omega
    · push_neg at hn
      obtain ⟨m15, m1, m2, m4⟩ := large hn hrow
      have : (2 * n + 1) % 7 = 0 ∨ (2 * n + 1) % 7 = 3 ∨ (2 * n + 1) % 7 = 5 ∨
          (2 * n + 1) % 7 = 6 := by omega
      rcases this with h | h | h | h
      · have := h1 n hn hrow m15 h
        omega
      · have := h2 n hn hrow m15 (Or.inl h)
        omega
      · have := h2 n hn hrow m15 (Or.inr (Or.inl h))
        omega
      · have := h2 n hn hrow m15 (Or.inr (Or.inr h))
        omega
  · intro hmem
    have hmem' : n ∈ ({3, 7, 10, 22, 37, 52} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hmem
    have hle : n ≤ 52 := by omega
    refine ⟨by omega, (row_iff n 7 (by norm_num; omega)).mpr (list_check n hmem')⟩

end OMA.R_oeis_a089654_R1
