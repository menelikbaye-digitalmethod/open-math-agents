import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1
import Mathlib

/-!
# Prime-power divisors through the factorization (`R1.H2.R2.H2.R3.H2.R3.H3.R3.H4.R1.H3.R1`)

The step asks for `n` with `(2 (k + 1))! ^ 2 ∣ n + 1` such that, for every prime `p > 2 (k + 1)`
and every `a > 0` with `p ^ a ∣ n - i` (`i ≤ k`), the endpoint `n` has an upper-half base-`p`
digit followed by `a - 1` digits at least `(p - 1) / 2`.

`H1` turns a prime-power divisor into an exponent bound: if `p ^ a ∣ m` with `m > 0`, then
`a ≤ m.factorization p`.

`H2` is the step with the premise `p ^ a ∣ n - i` replaced by `a ≤ (n - i).factorization p`.
Since `n - i > 0`, `H1` shows every case covered by the step is covered by `H2`, so `H2` gives the
step. (For `n - i > 0` the two premises are in fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1_H3_R1

open Finset
open scoped BigOperators

/-- If `p ^ a` divides a positive `m` then `a` is at most the exponent of `p` in `m`. -/
def H1 : Prop :=
  ∀ p m a : ℕ, p.Prime → 0 < m → p ^ a ∣ m → a ≤ m.factorization p

/-- The step with the condition rewritten as described above. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧ (2 * (k + 1)).factorial ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → 2 * (k + 1) < p → ∀ i ≤ k, ∀ a : ℕ,
      0 < a → a ≤ (n - i).factorization p → ∃ r : ℕ,
        p ≤ 2 * ((n / p ^ r) % p) ∧
        ∀ j, r < j → j < r + a → p ≤ 2 * ((n / p ^ j) % p) + 1

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1.H3 := by
  intro h1 h2 k hk
  obtain ⟨n, hn, hf, h⟩ := h2 k hk
  exact ⟨n, hn, hf, fun p hp hpk i hi a ha hd => h p hp hpk i hi a ha (h1 p (n - i) a hp (by omega) hd)⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R1_H3_R1
