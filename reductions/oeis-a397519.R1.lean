import OMAStatements.S_oeis_a397519
import Mathlib

-- Reduction oeis-a397519.R1 of A397519: Lexicographically earliest sequence of distinct nonnegative integers whose binary plot has no two 0 bits a knight's move apart.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here: the greedy sequence exists (2^K - 1 has no zero bits and is always
-- eligible once unused), satisfying the `IsLeast` condition.
-- H1 (core, open): for every k, 2^k (zeros in columns 0..k-1) is compatible (no zero bit
--   a knight's move away) with the rows n-1, n-2 for infinitely many n. Since the zeros of
--   any m are among the zeros of 2^(log2 m + 1) (proved: zeroBit_mono), this gives the same
--   for every m.
-- H2 (pigeonhole): if `m` is compatible with infinitely many row pairs then `m` occurs
--   (otherwise a n <= m infinitely often, contradicting injectivity of a greedy sequence).

open OMA.S_oeis_a397519

namespace OMA.R_oeis_a397519_R1

theorem noZeroBit_ones (K j : ℕ) (hK : 1 ≤ K) : ¬ ZeroBit (2 ^ K - 1) j := by
  rintro ⟨hj, hb⟩
  have hpos : 2 ^ K - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ K := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
    omega
  have hlt : (2 ^ K - 1).log2 < K := (Nat.log2_lt hpos).2 (by omega)
  have : (2 ^ K - 1).testBit j = true := by
    rw [Nat.testBit_two_pow_sub_one]
    simp
    omega
  rw [hb] at this
  exact absurd this (by simp)

theorem exists_eligible (f : ℕ → ℕ) (n : ℕ) : ∃ v, Eligible f n v := by
  refine ⟨2 ^ (∑ r ∈ Finset.range n, f r + 1) - 1, ?_, ?_⟩
  · intro r hr
    have h1 : f r ≤ ∑ r ∈ Finset.range n, f r :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hr)
    have h2 := Nat.lt_two_pow_self (n := ∑ r ∈ Finset.range n, f r + 1)
    omega
  · intro r _ i j _ hz
    exact absurd hz (noZeroBit_ones _ _ (by omega))

/-- Every zero bit of `m` is a zero bit of `2 ^ (log2 m + 1)`. -/
theorem zeroBit_mono {m j : ℕ} (h : ZeroBit m j) : ZeroBit (2 ^ (m.log2 + 1)) j := by
  obtain ⟨hj, hb⟩ := h
  refine ⟨?_, ?_⟩
  · rw [Nat.log2_two_pow]; omega
  · rw [Nat.testBit_two_pow]; simp; omega

theorem elig_congr {a b : ℕ → ℕ} {n v : ℕ} (h : ∀ r < n, a r = b r) :
    Eligible a n v ↔ Eligible b n v := by
  unfold Eligible
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun r hr => by rw [← h r hr]; exact h1 r hr,
      fun r hr => by rw [← h r hr]; exact h2 r hr⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun r hr => by rw [h r hr]; exact h1 r hr,
      fun r hr => by rw [h r hr]; exact h2 r hr⟩

theorem exists_greedy :
    ∃ a : ℕ → ℕ, ∀ n : ℕ, IsLeast {v : ℕ | Eligible a n v} (a n) := by
  let F : (n : ℕ) → ((m : ℕ) → m < n → ℕ) → ℕ := fun n ih =>
    @Nat.find _ (Classical.decPred _)
      (exists_eligible (fun r => if h : r < n then ih r h else 0) n)
  let a : ℕ → ℕ := fun n => Nat.strongRec F n
  have ha : ∀ n, a n = F n (fun m _ => a m) := fun n => Nat.strongRec_eq F n
  refine ⟨a, fun n => ?_⟩
  have hf : ∀ r < n, (fun r => if h : r < n then (fun m (_ : m < n) => a m) r h else 0) r
      = a r := by
    intro r hr; simp [hr]
  constructor
  · show Eligible a n (a n)
    rw [← elig_congr hf, ha n]
    exact @Nat.find_spec _ (Classical.decPred _) _
  · intro v hv
    rw [ha n]
    exact @Nat.find_min' _ (Classical.decPred _) _ _ ((elig_congr hf).2 hv)

/-- Core: for the greedy sequence and every `k`, infinitely often two consecutive rows have
no zero bit a knight's move away from a zero bit of `2 ^ k` (i.e. of the columns `0 .. k-1`),
so that `2 ^ k` would be compatible with the next row. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, (∀ n : ℕ, IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ k N : ℕ, ∃ n, N ≤ n ∧
      ∀ r < n, ∀ i j : ℕ, ZeroBit (a r) i → ZeroBit (2 ^ k) j →
        ¬ ((n = r + 1 ∧ Nat.dist i j = 2) ∨ (n = r + 2 ∧ Nat.dist i j = 1))

/-- Pigeonhole: for the greedy sequence, a number compatible with infinitely many row
pairs occurs in the sequence. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, (∀ n : ℕ, IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ m : ℕ, (∀ N : ℕ, ∃ n, N ≤ n ∧
      ∀ r < n, ∀ i j : ℕ, ZeroBit (a r) i → ZeroBit m j →
        ¬ ((n = r + 1 ∧ Nat.dist i j = 2) ∨ (n = r + 2 ∧ Nat.dist i j = 1))) →
      ∃ n, a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397519.main := by
  intro h1 h2
  obtain ⟨a, ha⟩ := exists_greedy
  refine ⟨a, ha, fun m => h2 a ha m (fun N => ?_)⟩
  obtain ⟨n, hn, hc⟩ := h1 a ha (m.log2 + 1) N
  exact ⟨n, hn, fun r hr i j hi hj => hc r hr i j hi (zeroBit_mono hj)⟩

end OMA.R_oeis_a397519_R1
