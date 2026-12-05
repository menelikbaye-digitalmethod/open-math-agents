import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Pi

/-!
# The proposed nearest-neighbor form of the infrared bound

The question writes both quadratic sums over ordered nearest-neighbor pairs.
The Fourier frequencies are indexed by the dual finite torus. The quadratic
forms are real since the nearest-neighbor kernels are Hermitian. Their real
parts are used in the inequalities. The spin interaction counts each
undirected edge once and has no external field.

Question: Kernel.
Source: https://mathoverflow.net/questions/267818
Formalization: Maurizio Parton with Codex.
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace OMA.S_mo_267818

abbrev Torus (d L : ℕ) := Fin d → ZMod L

abbrev Spins (d L : ℕ) := Torus d L → Bool

def sign (b : Bool) : ℤ := if b then 1 else -1

def axis {d L : ℕ} (i : Fin d) : Torus d L := fun j => if j = i then 1 else 0

def adjacent {d L : ℕ} (x y : Torus d L) : Prop :=
  x ≠ y ∧ ∃ i : Fin d, y = x + axis i ∨ x = y + axis i

noncomputable def character {d L : ℕ} [NeZero L] (p x : Torus d L) : ℂ :=
  ∏ i : Fin d, ZMod.stdAddChar (p i * x i)

noncomputable def totalInteraction {d L : ℕ} [NeZero L] (s : Spins d L) : ℝ := by
  classical
  exact (∑ x : Torus d L, ∑ y : Torus d L,
    if adjacent x y then ((sign (s x) * sign (s y) : ℤ) : ℝ) else 0) / 2

noncomputable def weight {d L : ℕ} [NeZero L] (J β : ℝ) (s : Spins d L) : ℝ :=
  Real.exp (β * J * totalInteraction s)

noncomputable def correlation {d L : ℕ} [NeZero L] (J β : ℝ) (x y : Torus d L) : ℝ :=
  (∑ s : Spins d L, ((sign (s x) * sign (s y) : ℤ) : ℝ) * weight J β s) /
    (∑ s : Spins d L, weight J β s)

noncomputable def energy {d L : ℕ} [NeZero L] (J : ℝ) (p : Torus d L) : ℝ := by
  classical
  exact J * ∑ z : Torus d L, if adjacent 0 z then 1 - (character p z).re else 0

noncomputable def green {d L : ℕ} [NeZero L] (J : ℝ) (x y : Torus d L) : ℂ :=
  (∑ p : Torus d L, character p (x - y) / (energy J p : ℂ)) / (L : ℂ) ^ d

def fourierBound {d L : ℕ} [NeZero L] (J β : ℝ) : Prop :=
  ∀ p : Torus d L, p ≠ 0 →
    (∑ x : Torus d L, character p x * (correlation J β 0 x : ℂ)).re ≤
      1 / (2 * β * energy J p)

noncomputable def edgeForm {d L : ℕ} [NeZero L] (F : Torus d L → Torus d L → ℂ)
    (v : Torus d L → ℂ) : ℝ := by
  classical
  exact (∑ x : Torus d L, ∑ y : Torus d L,
    if adjacent x y then v x * conj (v y) * F x y else 0).re

def neighborBound {d L : ℕ} [NeZero L] (J β : ℝ) : Prop :=
  ∀ v : Torus d L → ℂ,
    edgeForm (fun x y => (correlation J β x y : ℂ)) v ≤
      1 / (2 * β) * edgeForm (green J) v +
      ‖∑ x : Torus d L, v x‖ ^ 2 / (L : ℝ) ^ d *
        (∑ x : Torus d L, correlation J β 0 x)

theorem main : ∀ (d L : ℕ) [NeZero L], 0 < d → ∀ (J β : ℝ), 0 < J → 0 < β →
    (fourierBound (d := d) (L := L) J β ↔ neighborBound (d := d) (L := L) J β) := by
  sorry

end OMA.S_mo_267818
