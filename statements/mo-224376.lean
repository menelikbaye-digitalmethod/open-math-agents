import Mathlib

namespace OMA.S_mo_224376

/-! The two update signs in the post give six exact ellipses in the plot of
consecutive real parts. The worked iterates use the positive correction
`(floor x - x) / 2`; the printed pseudocode subtracts it. -/

abbrev State := ℝ × ℝ × ℝ × ℝ

/-- Left multiplication by the quaternion `(1 + i + j + k) / 2`. -/
noncomputable def multiply (v : State) : State :=
  let (w, x, y, z) := v
  ((w - x - y - z) / 2, (w + x - y + z) / 2,
    (w + x + y - z) / 2, (w - x + y + z) / 2)

noncomputable def correction (printed : Bool) (x : ℝ) : ℝ :=
  if printed then (x - ⌊x⌋) / 2 else (⌊x⌋ - x) / 2

/-- Here `n` is the number of completed updates, so the pseudocode's counter is `n + 1`. -/
noncomputable def update (printed : Bool) (n : ℕ) (v : State) : State :=
  let (w, x, y, z) := multiply v
  match n % 3 with
  | 0 => (w, x, y, z + correction printed y)
  | 1 => (w, x + correction printed z, y, z)
  | _ => (w, x, y + correction printed x, z)

noncomputable def orbit (printed : Bool) : ℕ → State
  | 0 => (1, 0, 0, 0)
  | n + 1 => update printed n (orbit printed n)

noncomputable def plot (printed : Bool) (n : ℕ) : ℝ × ℝ :=
  ((orbit printed n).1, (orbit printed (n + 1)).1)

def phase (n : ℕ) : Fin 6 := Fin.ofNat 6 n

noncomputable def center (printed : Bool) : Fin 6 → ℝ :=
  if printed then ![23 / 27, 11 / 27, -16 / 27, -31 / 27, -16 / 27, 11 / 27]
  else ![43 / 55, 23 / 55, -12 / 55, -32 / 55, -12 / 55, 23 / 55]

noncomputable def radius (printed : Bool) : ℝ :=
  if printed then 4 / 27 else 12 / 55

noncomputable def angle (printed : Bool) : ℝ :=
  Real.arccos (if printed then 5 / 8 else 3 / 8)

/-- Each phase translates the same ellipse, with coordinates proportional
to cosines separated by the angle of the rotation. -/
noncomputable def ellipsePoint (printed : Bool) (i : Fin 6) (a : Real.Angle) : ℝ × ℝ :=
  (center printed i + radius printed * a.cos,
    center printed (i + 1) + radius printed * (a + (angle printed : Real.Angle)).cos)

theorem main :
    ∀ printed : Bool,
      0 < radius printed ∧ Real.sin (angle printed) ≠ 0 ∧
      (∀ n : ℕ, plot printed n =
        ellipsePoint printed (phase n) ((↑n * angle printed : ℝ) : Real.Angle)) ∧
      (∀ i : Fin 6, closure (Set.range fun n : ℕ => plot printed (6 * (n + 1) + i.val)) =
        Set.range (ellipsePoint printed i)) ∧
      Function.Injective (fun i : Fin 6 => Set.range (ellipsePoint printed i)) := by sorry

end OMA.S_mo_224376
