import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2
import Mathlib

-- Reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R3 of step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2
-- Credit: @umarsxlim

/-!
# Cofactor base-p digit carry characterization and small-prime cutoff elimination

Reduces `OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2.H2` in two steps:

* `H1` (Kummer base-`p` digit characterization): for every integer `p > 1` and `q : ℕ`,
  there exists a carry position `j ≥ 1` with `p ^ j ≤ 2 * (q % p ^ j)` if and only if
  some base-`p` digit of `q` is at least `p / 2`, i.e., `∃ r : ℕ, p ≤ 2 * ((q / p ^ r) % p)`.
* `H2` (sharpened digit-form core): raising the smooth-modulus cutoff to satisfy `2 * k ≤ B`
  eliminates the intermediate prime band `B < p ≤ 2 * k` altogether and states the remaining
  large-prime condition purely via a single base-`p` digit of the cofactor `(M * (t + 1) - 1 - i) / p`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3

/-- Cumulative carry in doubling `q` in base `p` holds iff some base-`p` digit of `q` is at least `p / 2`. -/
def H1 : Prop :=
  ∀ p q : ℕ, 1 < p →
    ((∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j)) ↔
      ∃ r : ℕ, p ≤ 2 * ((q / p ^ r) % p))

/-- Core with cutoff `2 * k ≤ B` (removing the `B < p ≤ 2 * k` band) and cofactor carry in base-`p` digit form. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ 2 * k ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
        ∀ i : ℕ, i ≤ k → p ∣ M * (t + 1) - 1 - i →
          ∃ r : ℕ, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ r) % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2.H2 := by
  intro hdig hcore k
  obtain ⟨B, hB2, h2kB, hkB, hall⟩ := hcore k
  refine ⟨B, hB2, hkB, fun M hkM hsm => ?_⟩
  obtain ⟨T, E, hET, hEc, hgood⟩ := hall M hkM hsm
  refine ⟨T, E, hET, hEc, fun t htT htE p hp hBp => ?_⟩
  refine ⟨fun hle _ => by omega, fun _ i hi hpi => ?_⟩
  exact (hdig p ((M * (t + 1) - 1 - i) / p) hp.one_lt).mpr (hgood t htT htE p hp hBp i hi hpi)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3
