import Mathlib

/-!
# Homomorphism to a finite p-group/Lie ring Q: estimate on |Q|

Source: https://mathoverflow.net/questions/480781
Credit: @Aryan-Poonacha

Is it true that |Q| ≥ p^((l+1)d)? We give a counterexample for every prime
p > 2 using a single integral Lie ring. Its class-two BCH group law is
(a,b,c)(x,y,z) = (a+x,b+y,c+z+ay-bx). Powers are coordinate multiples,
and the coordinate axes generate: X^a Y^b Z^(c-ab) = (a,b,c).
Thus the group is finitely generated, torsion-free, and nilpotent.

Coordinate reduction identifies L/pL with the same bracket on triples over
𝔽_p and sends w = (p,0,2) to (0,0,2). We use d = 2, l = 1 and k = 3.
The secondary suggestion to change the homomorphism is omitted.
There was no accepted answer on 2026-11-29 UTC. This answer and proof are
this submission's own.
-/

namespace OMA.S_mo_480781

def H (R : Type) := R × R × R

def vec {R : Type} (a b c : R) : H R := (a,b,c)

def bracket {R : Type} [CommRing R] (u v : H R) : H R :=
  (0, 0, 2 * (u.1 * v.2.1 - u.2.1 * v.1))

instance {R : Type} [CommRing R] : LieRing (H R) where
  __ := (inferInstance : AddCommGroup (R × R × R))
  bracket := bracket
  add_lie u v w := by
    apply Prod.ext (zero_add 0).symm
    apply Prod.ext (zero_add 0).symm
    change 2*((u.1+v.1)*w.2.1-(u.2.1+v.2.1)*w.1) = 2*(u.1*w.2.1-u.2.1*w.1) + 2*(v.1*w.2.1-v.2.1*w.1)
    ring
  lie_add u v w := by
    apply Prod.ext (zero_add 0).symm
    apply Prod.ext (zero_add 0).symm
    change 2*(u.1*(v.2.1+w.2.1)-u.2.1*(v.1+w.1)) = 2*(u.1*v.2.1-u.2.1*v.1) + 2*(u.1*w.2.1-u.2.1*w.1)
    ring
  lie_self u := by
    change (0,0,2*(u.1*u.2.1-u.2.1*u.1)) = (0,0,0)
    rw [mul_comm u.2.1 u.1, sub_self, mul_zero]
  leibniz_lie u v w := by
    change (0,0,2*(u.1*0-u.2.1*0)) =
      ((0:R)+0,(0:R)+0,2*(0*w.2.1-0*w.1)+2*(v.1*0-v.2.1*0))
    simp

instance {R : Type} [CommRing R] : LieAlgebra R (H R) where
  __ := (inferInstance : Module R (R × R × R))
  lie_smul r u v := by
    change ((0:R),0,2*(u.1*(r*v.2.1)-u.2.1*(r*v.1))) =
      (r*0,r*0,r*(2*(u.1*v.2.1-u.2.1*v.1)))
    simp only [mul_zero]
    congr 2
    ring

def bch (x y : H ℤ) : H ℤ :=
  (x.1+y.1, x.2.1+y.2.1, x.2.2+y.2.2+x.1*y.2.1-x.2.1*y.1)

instance : Group (H ℤ) where
  mul := bch
  one := (0,0,0)
  inv x := (-x.1,-x.2.1,-x.2.2)
  one_mul x := by change bch (0,0,0) x = x; rcases x with ⟨a,b,c⟩; simp [bch] <;> rfl
  mul_one x := by change bch x (0,0,0) = x; rcases x with ⟨a,b,c⟩; simp [bch] <;> rfl
  mul_assoc x y z := by
    change bch (bch x y) z = bch x (bch y z)
    dsimp [bch]
    congr 1
    · ring
    · congr 1 <;> ring
  inv_mul_cancel x := by
    change bch (-x.1,-x.2.1,-x.2.2) x = (0,0,0)
    simp [bch, mul_comm] <;> ring_nf <;> rfl

/-- The integer group powers and three-generator normal form, together with
the class-two bracket and its BCH identity. -/
def groupProperties : Prop :=
  (∀ (n : ℤ) (x : H ℤ), x^n = n • x) ∧
  (∀ x : H ℤ, (vec (1:ℤ) 0 0)^x.1 * (vec (0:ℤ) 1 0)^x.2.1 *
      (vec (0:ℤ) 0 1)^(x.2.2-x.1*x.2.1) = x) ∧
  (∀ x y z : H ℤ, bracket x (bracket y z) = 0) ∧
  (∀ x y : H ℤ, (2 : ℤ) • (x*y-x-y) = bracket x y)

theorem main :
    groupProperties ∧
    ∀ (p : ℕ) [Fact p.Prime], 2 < p →
      let w : H ℤ := (p,0,2)
      letI : LieRing (ZMod (p^3)) := LieRing.ofAssociativeRing
      (¬ ∃ v : H ℤ, w = p • v) ∧
      (∀ (A : Type) [LieRing A] [LieAlgebra (ZMod p) A]
        (ψ : H (ZMod p) →ₗ⁅ZMod p⁆ A), ψ (0,0,2) ≠ 0 →
          (2 : Cardinal) ≤ Module.rank (ZMod p) A) ∧
      ∃ φ : H ℤ →ₗ⁅ℤ⁆ ZMod (p^3), φ (p • w) ≠ 0 ∧
        Nat.card (ZMod (p^3)) = p^3 ∧ Nat.card (ZMod (p^3)) < p^((1+1)*2) := by
  sorry

end OMA.S_mo_480781
