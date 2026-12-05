import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3
import Mathlib

/-!
# Large-prime cofactor carries from digits (`R2.H2.R2.H2.R2.H2.R2.H2.R3.H2.R1`)

The step asks, with `n = M (t + 1) - 1`, for a large set of `t` such that medium primes give a carry of `n + n` and every prime `p > 2 k` with `n % p = i ≤ k` gives a carry of the cofactor `(n - i) / p`.

`H1` produces a carry from a digit: if the base-`p` digit of `m` in position `r`,
`m / p ^ r % p`, is in the upper half, then `p ^ (r + 1) ≤ 2 (m % p ^ (r + 1))`.

`H2` is the step with the large-prime clause asking for an upper-half digit of the cofactor instead of a carry (the medium-prime clause is unchanged). By `H1` (with `j = r + 1`) `H2` gives the step. (A carry always comes from some upper-half digit, so the two conditions are in fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R1



/-- An upper-half base-`p` digit in position `r` gives a carry at place `r + 1`. -/
def H1 : Prop :=
  ∀ p m r : ℕ, p ≤ 2 * (m / p ^ r % p) → p ^ (r + 1) ≤ 2 * (m % p ^ (r + 1))

/-- The step with the condition rewritten as described above. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
        (p ≤ 2 * k → (M * (t + 1) - 1) % p ≤ k →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)) ∧
        (2 * k < p → ∀ i : ℕ, i ≤ k → (M * (t + 1) - 1) % p = i →
          ∃ r : ℕ, p ≤ 2 * ((M * (t + 1) - 1 - i) / p / p ^ r % p))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hs => ?_⟩
  obtain ⟨T, E, hE, hc, hg⟩ := h M hM hs
  refine ⟨T, E, hE, hc, fun t ht htE p hp hBp => ?_⟩
  obtain ⟨hmed, hlarge⟩ := hg t ht htE p hp hBp
  refine ⟨hmed, fun hkp i hi hres => ?_⟩
  obtain ⟨r, hr⟩ := hlarge hkp i hi hres
  exact ⟨r + 1, by omega, h1 p _ r hr⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3_H2_R1
