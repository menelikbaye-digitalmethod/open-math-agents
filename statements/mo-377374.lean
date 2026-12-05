import Mathlib
/-! # Connections on frame bundles with filtrations
https://mathoverflow.net/questions/377374

Local directional formulation in a trivialization adapted to the line. `A` is the connection matrix evaluated on a base direction. An adapted frame is an invertible upper triangular matrix `F`. A lift with frame velocity `V` is horizontal when `V + A * F = 0`, and is tangent to the filtered frames when `V 1 0 = 0` (the linearization of their defining equation).
-/
namespace OMA.S_mo_377374
open Matrix
abbrev Mat (K : Type*) [Field K] := Matrix (Fin 2) (Fin 2) K
 theorem main : ∀ (K : Type*) [Field K] (A F : Mat K), F.det ≠ 0 → F 1 0 = 0 →
    ((∃ V : Mat K, V 1 0 = 0 ∧ V + A * F = 0) ↔ A 1 0 = 0) := by sorry
end OMA.S_mo_377374
