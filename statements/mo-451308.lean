import Mathlib

/-! # Zariski Cancellation and Toric Varieties, why isn't this affine variety toric?
https://mathoverflow.net/questions/451308

Take Y to be the affine line. The polynomial shear and its polynomial inverse
identify the plane with the cylinder; the transported diagonal torus action
need not even descend along the first projection on rational points.
-/
namespace OMA.S_mo_451308

def shear {k : Type*} [Field k] : (k × k) ≃ (k × k) where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

def transported {k : Type*} [Field k] (t : kˣ × kˣ) (p : k × k) : k × k :=
  let q := shear.symm p
  shear ((t.1 : k) * q.1, (t.2 : k) * q.2)

theorem main : ∀ (k : Type*) [Field k] [Infinite k],
    ¬ ∃ f : (kˣ × kˣ) → k → k, ∀ t p, (transported t p).1 = f t p.1 := by sorry

end OMA.S_mo_451308
