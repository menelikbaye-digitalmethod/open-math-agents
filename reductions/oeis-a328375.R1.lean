import OMAStatements.S_oeis_a328375

-- Reduction oeis-a328375.R1 of A328375 (exponents k with 777 in 2^k).
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Search (kit/search/a328375.py, gmpy2): exactly 30536 k < 34160 have 777 in the digits of 2^k, and every 34160 ≤ k ≤ 70000 does (largest miss k = 34159).
-- H1 count and H2 range 34159 < k ≤ 45000 are finite; H3 (k > 45000) is the open tail. The formula follows via Nat.count / Nat.nth_count.

namespace OMA.R_oeis_a328375_R1

open OMA.S_oeis_a328375

open Classical in
/-- Finite count: exactly `30536` indices below `34160` have the property. -/
def H1 : Prop := Nat.count Has777 34160 = 30536

/-- Finite range: every `k` with `34159 < k ≤ 45000` has the property. -/
def H2 : Prop := ∀ k : ℕ, 34159 < k → k ≤ 45000 → Has777 k

/-- Open tail: every `k > 45000` has the property. -/
def H3 : Prop := ∀ k : ℕ, 45000 < k → Has777 k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a328375.main := by
  classical
  intro h1 h2 h3
  have hall : ∀ k : ℕ, 34159 < k → Has777 k := by
    intro k hk
    by_cases h : k ≤ 45000
    · exact h2 k hk h
    · exact h3 k (by omega)
  have hc : ∀ j : ℕ, Nat.count Has777 (34160 + j) = 30536 + j := by
    intro j
    induction j with
    | zero => simpa [H1] using h1
    | succ j ih =>
      have ht : Has777 (34160 + j) := hall (34160 + j) (by omega)
      rw [← Nat.add_assoc, Nat.count_succ, ih]
      simp [ht]
      omega
  intro n hn
  have key := Nat.nth_count (p := Has777) (hall (34160 + (n - 30537)) (by omega))
  rw [hc] at key
  have e : n - 1 = 30536 + (n - 30537) := by omega
  rw [e, key]
  omega

end OMA.R_oeis_a328375_R1
