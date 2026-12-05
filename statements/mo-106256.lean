import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic

/-!
# About the strength of representation-theoretic obstructions for orbit closure problems

Source: https://mathoverflow.net/questions/106256 (asked in August 2012).
Credit: @yhay81

In the comments on the question, an example is discussed with `X = 𝔰𝔩₂(ℂ)` (the trace-zero
complex `2 × 2` matrices) and `G = SL₂(ℂ)` acting by conjugation `g.x = g x g⁻¹`, with the
semisimple element `h = diag(1, -1)` and the nilpotent element `x = !![0, 0; 1, 0]`. The asker
of the question writes: "I am confused because my calculations yield `closure (G.x) = X`,
while `G.h = ℂ h`."

Stated here: both of these computations are wrong. The closure of the orbit `G.x` (in the
usual topology of `2 × 2` complex matrices) is not all of `𝔰𝔩₂(ℂ)`, and the orbit `G.h` is
not the line `ℂ h = {c h | c ∈ ℂ}`.

Not stated here: the question itself (whether representation-theoretic multiplicities detect
orbit closure inclusions for points characterized by their stabilizers).
-/

namespace OMA.S_mo_106256

/-- `𝔰𝔩₂(ℂ)`, as the set of trace-zero `2 × 2` complex matrices. -/
def sl2 : Set (Matrix (Fin 2) (Fin 2) ℂ) := {M | M.trace = 0}

/-- The orbit of `M` under conjugation by `SL₂(ℂ)`. -/
def orbit (M : Matrix (Fin 2) (Fin 2) ℂ) : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {N | ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
    N = (g : Matrix (Fin 2) (Fin 2) ℂ) * M * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ)}

/-- The closure of the orbit of `x` is not `𝔰𝔩₂(ℂ)`, and the orbit of `h` is not `ℂ h`. -/
theorem main :
    closure (orbit !![0, 0; 1, 0]) ≠ sl2 ∧
      orbit !![1, 0; 0, -1] ≠ {N | ∃ c : ℂ, N = c • !![1, 0; 0, -1]} := by
  sorry

end OMA.S_mo_106256
