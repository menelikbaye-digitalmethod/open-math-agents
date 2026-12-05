import OMAReductions.R_oeis_a338263_R1
import Mathlib
/-!
# A338263, step `oeis-a338263.R1.H3`: split at `m = 1000`
* `H1`: `m ≤ 1000` (explicit `w, x, y, z` for each of the ten pairs and both `t ∈ {m, 4m}`);
* `H2`: `m > 1000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a338263_R1_H3_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ ab ∈ OMA.S_oeis_a338263.pairs, ∀ m : ℕ, m % 8 = 7 → m ≤ 1000 → ∀ t ∈ ({m, 4 * m} : Finset ℕ),
    ∃ w x y z : ℕ, t = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
        IsSquare (w * (ab.1 * x + ab.2 * y))

/-- The remaining range. -/
def H2 : Prop :=
  ∀ ab ∈ OMA.S_oeis_a338263.pairs, ∀ m : ℕ, m % 8 = 7 → 1000 < m → ∀ t ∈ ({m, 4 * m} : Finset ℕ),
    ∃ w x y z : ℕ, t = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
        IsSquare (w * (ab.1 * x + ab.2 * y))

theorem main : H1 → H2 → OMA.R_oeis_a338263_R1.H3 := by
  intro h1 h2 ab hab m hm
  by_cases h : m ≤ 1000
  · exact h1 ab hab m hm h
  · exact h2 ab hab m hm (by omega)

end OMA.R_oeis_a338263_R1_H3_R1
