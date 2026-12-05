import Mathlib

/-!
# OEIS A186188: iterations of A156077 needed to reach 1

Source: https://oeis.org/A186188
Credit: @max-otc

Claim: with a(n) the least k ≥ 1 such that the k-th iterate of A156077 at n equals 1,
a(n) = floor(log_2 n) + 0 or +1, i.e. a(n) is Nat.log 2 n or Nat.log 2 n + 1.
Conventions: offset 1, the claim is for all n ≥ 1. k ≥ 1 is required (so a(1) = 1, as in the data).
A000002 (Kolakoski) is built by run-length generation; A156077(n) counts the k in 1..n with A000002(k) = 1.
-/

namespace OMA.S_oeis_a186188

/-- One generation step: append the next run (its length is read from the list at index i,
its symbol alternates, starting with 1 at even i). -/
def kolStep (s : List ℕ × ℕ) : List ℕ × ℕ :=
  (s.1 ++ List.replicate (s.1.getD s.2 1) (if s.2 % 2 = 0 then 1 else 2), s.2 + 1)

/-- The Kolakoski list after n generation steps, started from 1,2,2 with next run index 2. -/
def kolList (n : ℕ) : List ℕ := (kolStep^[n] ([1, 2, 2], 2)).1

/-- A000002(k), 1-indexed: 1,2,2,1,1,2,1,2,2,1,... -/
def kol (k : ℕ) : ℕ := (kolList k).getD (k - 1) 0

/-- A156077(n) = #{1 ≤ k ≤ n : A000002(k) = 1}. -/
def A156077 (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun k => kol k = 1)).card

/-- A186188(n) = least k ≥ 1 with A156077^(k)(n) = 1. -/
noncomputable def A186188 (n : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ A156077^[k] n = 1}

theorem main : ∀ n : ℕ, 1 ≤ n →
    A186188 n = Nat.log 2 n ∨ A186188 n = Nat.log 2 n + 1 := by
  sorry

end OMA.S_oeis_a186188
