import OMAStatements.S_oeis_a007356

-- Reduction oeis-a007356.R1 of A007356 (apocalyptic powers 2^k containing 666).
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Search (kit/search/pow2digits.py, gmpy2): exactly 26069 k < 29785 have 666 in 2^k, and every 29785 ≤ k ≤ 60000 does (largest miss k = 29784).
-- H1 count and H2 range 29784 < k ≤ 40000 are finite; H3 (k > 40000) is the open tail. The formula follows via Nat.count / Nat.nth_count.

namespace OMA.R_oeis_a007356_R1

open OMA.S_oeis_a007356

open Classical in
/-- Finite count: exactly `26069` indices below `29785` have the property. -/
def H1 : Prop := Nat.count P 29785 = 26069

/-- Finite range: every `k` with `29784 < k ≤ 40000` has the property. -/
def H2 : Prop := ∀ k : ℕ, 29784 < k → k ≤ 40000 → P k

/-- Open tail: every `k > 40000` has the property. -/
def H3 : Prop := ∀ k : ℕ, 40000 < k → P k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a007356.main := by
  classical
  intro h1 h2 h3
  have hall : ∀ k : ℕ, 29784 < k → P k := by
    intro k hk
    by_cases h : k ≤ 40000
    · exact h2 k hk h
    · exact h3 k (by omega)
  have hc : ∀ j : ℕ, Nat.count P (29785 + j) = 26069 + j := by
    intro j
    induction j with
    | zero => simpa [H1] using h1
    | succ j ih =>
      have ht : P (29785 + j) := hall (29785 + j) (by omega)
      rw [← Nat.add_assoc, Nat.count_succ, ih]
      simp [ht]
      omega
  intro n hn
  have key := Nat.nth_count (p := P) (hall (29785 + (n - 26070)) (by omega))
  rw [hc] at key
  unfold a
  have e : n - 1 = 26069 + (n - 26070) := by omega
  rw [e, key]
  omega

end OMA.R_oeis_a007356_R1
