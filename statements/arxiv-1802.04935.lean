import Mathlib

/-!
# Closed characteristics on compact convex hypersurfaces (arXiv:1802.04935)

Source: https://arxiv.org/abs/1802.04935
Credit: Sudharsan Rajendiran

The abstract recalls the long standing conjecture (Ekeland and Hofer) that every compact convex
hypersurface `Σ` in `ℝ^(2n)` carries at least `n` geometrically distinct closed characteristics.
The paper itself only proves the lower bound `⌊3n/4⌋` in a `P`-symmetric case; we state the
open conjecture, not the paper's theorem.

Conventions (following the setting of Long and Zhu): `Σ` is the boundary of a compact, strictly
convex set `K ⊆ ℝ^(2n) = ℝ^n × ℝ^n` with the origin in its interior, and `Σ` is a `C^2`
hypersurface, expressed by asking that the squared gauge `H = j_K^2` is `C^2` away from the
origin (`Σ = H⁻¹(1)` is then a regular level set, since `∇H(x) · x = 2`). A closed characteristic
is the image of a periodic solution `x` on `Σ` of Hamilton's equations `q' = ∂H/∂p`,
`p' = -∂H/∂q`; its image does not depend on the choice of defining Hamiltonian, and two
closed characteristics are geometrically distinct iff their images differ.
-/

namespace OMA.S_arxiv_1802_04935

/-- Phase space `ℝ^n × ℝ^n` with coordinates `(q, p)`. -/
abbrev V (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- The Hamiltonian vector field `(∂H/∂p, -∂H/∂q)` of `H` at `x`. -/
noncomputable def hamVF {n : ℕ} (H : V n → ℝ) (x : V n) : V n :=
  (fun i => fderiv ℝ H x (0, Pi.single i 1), fun i => -fderiv ℝ H x (Pi.single i 1, 0))

/-- `C` is a closed characteristic of `Σ = frontier K`: the image of a nonconstant periodic
solution, lying on `Σ`, of Hamilton's equations for the squared gauge of `K`. -/
def IsClosedChar {n : ℕ} (K : Set (V n)) (C : Set (V n)) : Prop :=
  ∃ (x : ℝ → V n) (T : ℝ), 0 < T ∧ Function.Periodic x T ∧
    (∀ t, x t ∈ frontier K) ∧
    (∀ t, HasDerivAt x (hamVF (fun y => gauge K y ^ 2) (x t)) t) ∧
    Set.range x = C

theorem main :
    ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (V n)), IsCompact K → StrictConvex ℝ K →
      (0 : V n) ∈ interior K →
      ContDiffOn ℝ 2 (fun y => gauge K y ^ 2) {0}ᶜ →
      ∃ C : Fin n → Set (V n), Function.Injective C ∧ ∀ i, IsClosedChar K (C i) := by
  sorry

end OMA.S_arxiv_1802_04935
