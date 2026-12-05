import OMAStatements.S_oeis_a243610
import Mathlib

/-!
Cox and McLellan found the first counterexample to Kimberling's conjecture in row 43
(Fibonacci Quarterly 55 (2017), 105–113). Their generations agree with the OEIS rows
from row 3 onward. Building on ishaanko's disproof in #62231, we certify minimality.

Beyond the four initial rows, parity determines the unique candidate parent of each integer.
Since every entry of row n has magnitude at most 2^n and F(64) > 2^43, testing the two signs
of F(0) through F(63) decides whether each of the first 43 rows has a witness.
-/

namespace OMA.A243610Proof

open OMA.S_oeis_a243610

/-- Boolean membership test for `row n`, by descent. -/
def memB : ℕ → ℤ → Bool
  | 0, _ => false
  | 1, z => z = 1
  | 2, z => z = 0 || z = 2
  | 3, z => z = -1 || z = 4
  | 4, z => z = -3 || z = -2 || z = 8
  | n + 5, z => if z % 2 = 0 then memB (n + 4) (z / 2) else memB (n + 3) ((1 - z) / 2)

theorem mem_iff : ∀ n (z : ℤ), z ∈ row n ↔ memB n z = true
  | 0, z | 1, z | 2, z | 3, z | 4, z => by simp [row, memB] <;> tauto
  | n + 5, z => by
    simp only [row, Finset.mem_union, Finset.mem_image, memB]
    split_ifs with hz
    · rw [← mem_iff (n + 4)]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · simpa using hx
        · omega
      · exact fun hx => Or.inl ⟨_, hx, by omega⟩
    · rw [← mem_iff (n + 3)]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · omega
        · simpa using hx
      · exact fun hx => Or.inr ⟨_, hx, by omega⟩

theorem bound (n : ℕ) : ∀ z ∈ row n, -(2 : ℤ) ^ n ≤ z ∧ z ≤ 2 ^ n := by
  induction n using row.induct <;> intro z hz
  case case6 n ih₁ ih₂ =>
    simp only [row, Finset.mem_union, Finset.mem_image] at hz
    rcases hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · have := ih₁ x hx
      rw [pow_succ]
      omega
    · have := ih₂ x hx
      have := (show (0 : ℤ) < 2 ^ (n + 3) by positivity)
      rw [pow_succ (2 : ℤ) (n + 4), pow_succ (2 : ℤ) (n + 3)]
      omega
  all_goals simp [row] at hz <;> norm_num <;> omega

/-- The finite test scans both signs of the first 64 Fibonacci numbers. -/
def scan (n : ℕ) : Bool :=
  (List.range 64).any fun k => memB n (Nat.fib k) || memB n (-(Nat.fib k : ℤ))

def Hit (n : ℕ) : Prop :=
  ∃ k, (Nat.fib k : ℤ) ∈ row n ∨ -(Nat.fib k : ℤ) ∈ row n

theorem scan_correct {n : ℕ} (hn : n ≤ 43) : Hit n ↔ scan n := by
  simp only [Hit, scan, List.any_eq_true, List.mem_range, Bool.or_eq_true, ← mem_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, hk⟩
    by_contra! h
    have cutoff := lt_of_lt_of_le (by decide +kernel : 2 ^ 43 < Nat.fib 64) (Nat.fib_mono h)
    have large : (2 : ℤ) ^ n < Nat.fib k :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hn).trans_lt (by exact_mod_cast cutoff)
    rcases hk with h | h <;> have := bound n _ h <;> omega
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩

theorem first_failure : IsLeast {n : ℕ | 0 < n ∧ ¬ Hit n} 43 := by
  have earlier : ∀ n < 43, 0 < n → scan n = true := by decide +kernel
  refine ⟨⟨by decide, fun h => ?_⟩, ?_⟩
  · have hz : scan 43 = false := by decide +kernel
    simpa [hz] using (scan_correct le_rfl).mp h
  · rintro n ⟨hn, miss⟩
    by_contra! lt
    exact miss ((scan_correct lt.le).mpr (earlier n lt hn))

end OMA.A243610Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a243610.main) := by
  intro h
  exact OMA.A243610Proof.first_failure.1.2 (h 43 (by decide))
