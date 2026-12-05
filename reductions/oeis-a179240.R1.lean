import OMAStatements.S_oeis_a179240
import Mathlib

namespace OMA.R_oeis_a179240_R1

open OMA.S_oeis_a179240

/-- Every positive denominator occurs for arbitrarily large primes q ≥ 3 (gap-ratio conjecture). -/
def H1 : Prop := ∀ d N : ℕ, 1 ≤ d → ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ N < q ∧
  (((q : ℚ) - (Nat.findGreatest Nat.Prime (q - 1) : ℕ)) /
    ((sInf {r : ℕ | r.Prime ∧ q < r} : ℕ) - (q : ℚ))).den = d

/-- Every term A006843(n+1) is positive. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ A006843 (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179240.main := by
  intro h1 h2 n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, hq⟩ := h1 (A006843 (k + 1)) (a k) (h2 k)
  have mem := Nat.sInf_mem (s := {q : ℕ | q.Prime ∧ 3 ≤ q ∧ a k < q ∧
      (((q : ℚ) - (Nat.findGreatest Nat.Prime (q - 1) : ℕ)) /
        ((sInf {r : ℕ | r.Prime ∧ q < r} : ℕ) - (q : ℚ))).den = A006843 (k + 1)}) ⟨q, hq⟩
  show 0 < sInf _
  have := mem.2.1
  omega

end OMA.R_oeis_a179240_R1
