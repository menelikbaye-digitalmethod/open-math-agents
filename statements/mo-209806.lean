import Mathlib

/-! # A discrete presentation for a free pro-p-group
Source: https://mathoverflow.net/questions/209806

We use the standard inverse-limit model of the free pro-p group: the
pro-p completion of the discrete free group on `Fin n`. The presentation
is of its underlying abstract group; no recursive enumerability is asserted.
-/

namespace OMA.S_mo_209806

/-- The finite p-group quotients of the discrete free group of rank n. -/
structure Index (n p : ℕ) where
  N : Subgroup (FreeGroup (Fin n))
  [normal : N.Normal]
  finite : Finite (FreeGroup (Fin n) ⧸ N)
  pgroup : IsPGroup p (FreeGroup (Fin n) ⧸ N)

instance {n p : ℕ} (i : Index n p) : i.N.Normal := i.normal

abbrev Q {n p : ℕ} (i : Index n p) := FreeGroup (Fin n) ⧸ i.N

def transition {n p : ℕ} (i j : Index n p) (h : i.N ≤ j.N) : Q i →* Q j :=
  QuotientGroup.map i.N j.N (MonoidHom.id _) h

/-- The compatible tuples in the finite p-group quotients. -/
def tuples (n p : ℕ) : Subgroup (∀ i : Index n p, Q i) where
  carrier := {x | ∀ (i j : Index n p) (h : i.N ≤ j.N), transition i j h (x i) = x j}
  one_mem' := by intro i j h; exact map_one _
  mul_mem' := by
    intro x y hx hy i j h
    change transition i j h (x i * y i) = x j * y j
    rw [map_mul, hx i j h, hy i j h]
  inv_mem' := by
    intro x hx i j h
    change transition i j h (x i)⁻¹ = (x j)⁻¹
    rw [map_inv, hx i j h]

/-- The relators are length-three words determined by finite quotient
multiplication, not chosen from the kernel of a map onto the target. -/
def relators (n p : ℕ) : Set (FreeGroup (tuples n p)) :=
  {w | ∃ x y z : tuples n p,
    (∀ i : Index n p, x.val i * y.val i = z.val i) ∧
    w = FreeGroup.of x * FreeGroup.of y * (FreeGroup.of z)⁻¹}

theorem main : ∀ n p : ℕ, 1 ≤ n → Nat.Prime p →
    Nonempty (PresentedGroup (relators n p) ≃* tuples n p) := by sorry

end OMA.S_mo_209806
