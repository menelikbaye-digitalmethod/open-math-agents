import Mathlib

/-!
# A354159: indices of terms 2*p in the Two-Up sequence A090252 lie in A083329

Source: https://oeis.org/A354159

Credit: @max-otc

Claim: whenever A090252(n) = 2*p with p prime, the index n is a term of A083329
(a(0)=1, a(k)=3*2^(k-1)-1 for k>0).
Conventions: A090252 has offset 1 (n ≥ 1). The sequence is built as a list: the n-th term is the
least positive integer not yet used and coprime to the previous floor(n/2) terms.
Not stated here: nothing; the conjecture is stated as written.
-/

namespace OMA.S_oeis_a354159

/-- The list of the first k terms of A090252. -/
noncomputable def build : ℕ → List ℕ
  | 0 => []
  | k + 1 => build k ++ [sInf {m : ℕ | 0 < m ∧ m ∉ build k ∧
      ∀ x ∈ (build k).drop (k - (k + 1) / 2), Nat.Coprime m x}]

/-- A090252(n) for n ≥ 1 (offset 1). -/
noncomputable def A090252 (n : ℕ) : ℕ := (build n).getD (n - 1) 0

/-- A083329(k): a(0)=1, a(k)=3*2^(k-1)-1 for k>0. -/
def A083329 (k : ℕ) : ℕ := if k = 0 then 1 else 3 * 2 ^ (k - 1) - 1

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → A090252 n = 2 * p →
    ∃ k : ℕ, n = A083329 k := by
  sorry

end OMA.S_oeis_a354159
