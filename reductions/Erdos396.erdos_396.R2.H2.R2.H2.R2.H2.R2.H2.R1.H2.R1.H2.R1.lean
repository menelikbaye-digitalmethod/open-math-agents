import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Upper-half cofactor digits as the good event (`R2.H2.R2.H2.R2.H2.R2.H2.R1.H2.R1.H2.R1`)

The step bounds, inside the set `S` of `t` whose endpoint `n = M (t + 1) - 1` passes the square
test, the number of `t` that fail the carry test: some prime `p > B` with `n % p = i ≤ k` for
which the cofactor `n / p` has no carry `p ^ j ≤ 2 (n / p % p ^ j)`, `j ≥ 1`.

`H1` produces a carry from a digit: if the base-`p` digit of `m` in position `r`,
`m / p ^ r % p`, is in the upper half, then `p ^ (r + 1) ≤ 2 (m % p ^ (r + 1))`.

`H2` is the step with the carry test replaced by the test that `n / p` has an upper-half digit.
By `H1` a `t` passing the digit test passes the carry test, so every `t` failing the carry test
fails the digit test and `H2` gives the step. (A carry always comes from some upper-half digit,
so the two tests are in fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- An upper-half base-`p` digit in position `r` gives a carry at place `r + 1`. -/
def H1 : Prop :=
  ∀ p m r : ℕ, p ≤ 2 * (m / p ^ r % p) → p ^ (r + 1) ≤ 2 * (m % p ^ (r + 1))

/-- The step with the good event written as an upper-half digit of the cofactor. -/
def H2 : Prop :=
  ∀ k B : ℕ, 2 ≤ B → 2 * k ≤ B → ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ T : ℕ,
      let S := (Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
          (M * (t + 1) - 1) % p = i → p ^ 2 ≤ 2 * (M * (t + 1) - 1))
      2 * (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < S.card →
      (S.filter (fun t => ¬ ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
        (M * (t + 1) - 1) % p = i →
          ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p) / p ^ r % p))).card ≤ S.card / 2

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k B hB hkB M hM hs T S hlt
  refine le_trans (card_le_card ?_) (h2 k B hB hkB M hM hs T hlt)
  intro t ht
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨ht1, fun hall => ht2 (fun p hp hBp i hi hres => ?_)⟩
  obtain ⟨r, hr⟩ := hall p hp hBp i hi hres
  exact ⟨r + 1, by omega, h1 p _ r hr⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1
