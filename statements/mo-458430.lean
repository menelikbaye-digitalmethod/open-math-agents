import Mathlib
/-! # Is there any work on the intersection loci of the universal theta divisor with torsion sections?
https://mathoverflow.net/questions/458430

In period coordinates the inverse image of the intersection locus is a rational theta-null locus, with characteristic shifted by the torsion coordinates.
-/
namespace OMA.S_mo_458430
abbrev V (g : ℕ) := Fin g → ℂ
def period {g : ℕ} (T : Matrix (Fin g) (Fin g) ℂ) : Prop := T.IsSymm ∧ (T.map Complex.im).PosDef
def dot {g : ℕ} (v w : V g) : ℂ := ∑ i, v i * w i
noncomputable def theta {g : ℕ} (T : Matrix (Fin g) (Fin g) ℂ) (a b z : V g) : ℂ := ∑' n : Fin g → ℤ, let x : V g := fun i => n i + a i; Complex.exp (Real.pi * Complex.I * (dot x (T.mulVec x) + 2 * dot x (z+b)))
theorem main : ∀ (g N : ℕ) (_ : 0 < N) (p q e d : Fin g → ℤ), let u : V g := fun i => (p i : ℂ) / N; let v : V g := fun i => (q i : ℂ) / N; let a : V g := fun i => (e i : ℂ) / 2; let b : V g := fun i => (d i : ℂ) / 2; {T | period T ∧ theta T a b (T.mulVec u + v) = 0} = {T | period T ∧ theta T (a+u) (b+v) 0 = 0} := by sorry
end OMA.S_mo_458430
