import Mathlib

/-!
# Rolling a unit sphere along the standard Koch arc

Source: https://mathoverflow.net/questions/449900 (Daniel Asimov, CC BY-SA).
Formalization credit: @brownjasonlee.

We follow the source's proposed definition by the standard polygonal stages,
starting with a unit horizontal segment. Active rotations act on column vectors.
The four physical segments occur at headings a, a−π/3, a+π/3, a.
Their matrices therefore multiply in reverse chronological order. This choice
of side for the triangular bump gives the orientation of the matrix printed
in the original discussion. Reflection gives the other drawing convention.

The quantitative estimate specifies the limiting rotation to arbitrary
accuracy. The quaternion representing it has its axis in the yz-plane.
The posted numerical answer gives an efficient recurrence and the discussion
points out the qualitative Young-equation interpretation.
-/

namespace OMA.S_mo_449900
noncomputable section
section
open scoped Quaternion Topology
open Matrix Real Filter

def rotation (q : ℍ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let w := q.re
  let x := q.imI
  let y := q.imJ
  let z := q.imK
  fun i j => match i.val,j.val with
    | 0, 0 => w^2+x^2-y^2-z^2
    | 0, 1 => 2*(x*y-w*z)
    | 0, _ => 2*(x*z+w*y)
    | 1, 0 => 2*(x*y+w*z)
    | 1, 1 => w^2-x^2+y^2-z^2
    | 1, _ => 2*(y*z-w*x)
    | _, 0 => 2*(x*z-w*y)
    | _, 1 => 2*(y*z+w*x)
    | _, _ => w^2-x^2-y^2+z^2
end

section
open scoped Quaternion Topology
open Matrix Real Filter

def turn (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![cos a, -sin a, 0; sin a, cos a, 0; 0, 0, 1]

def forward (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![cos s, 0, sin s; 0, 1, 0; -sin s, 0, cos s]

def rolling : ℕ → ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ
  | 0, a, s => turn a * forward s * turn (-a)
  | n+1, a, s => rolling n a (s/3) * rolling n (a+π/3) (s/3) *
      rolling n (a-π/3) (s/3) * rolling n a (s/3)
end

open Matrix Filter
open scoped Quaternion Topology
theorem main : ∃ q : ℍ, ‖q‖=1 ∧ q.imI=0 ∧
    rotation q ∈ specialOrthogonalGroup (Fin 3) ℝ ∧
    Tendsto (fun n => rolling n 0 1) atTop (𝓝 (rotation q)) ∧
    ∀ (n : ℕ) (i j : Fin 3), |rolling n 0 1 i j - rotation q i j| ≤ 18/5*(4/9:ℝ)^n := by
  sorry

end
end OMA.S_mo_449900
