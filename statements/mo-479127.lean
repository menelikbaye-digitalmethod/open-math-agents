import Mathlib

/-!
# Combinatorial problem in G(54, 5)

Source: https://mathoverflow.net/questions/479127/combinatorial-problem-in-g54-5
Credit: @Air-crypto

Use the affine model of the specified semidirect product. A pair (s, k) acts on (a, b)
by (s*a, s*(b+k*a)). The complement is the product of the two units of ZMod 3
and its additive group, so it is cyclic of order six. The element (-1, 1) generates it
and acts on the two standard translations as in the given presentation.
The commutator convention is g*h*g⁻¹*h⁻¹, as confirmed by the author.
The stronger proposition omits the monolith hypothesis and implies the first one.
-/
namespace OMA.S_mo_479127

abbrev K := ZMod 3
abbrev V := Multiplicative (K × K)
abbrev C := Kˣ × Multiplicative K

/-- The two-dimensional action by a sign and a shear. -/
def affineAction (u : C) : MulAut V where
  toFun v := Multiplicative.ofAdd
    ((u.1 : K) * v.toAdd.1, (u.1 : K) * (v.toAdd.2 + u.2.toAdd * v.toAdd.1))
  invFun v := Multiplicative.ofAdd
    (((u.1⁻¹ : Kˣ) : K) * v.toAdd.1,
      ((u.1⁻¹ : Kˣ) : K) * (v.toAdd.2 - u.2.toAdd * v.toAdd.1))
  left_inv v := by
    change Multiplicative.ofAdd ((
      ((u.1⁻¹ : Kˣ) : K) * ((u.1 : K) * v.toAdd.1),
      ((u.1⁻¹ : Kˣ) : K) *
        ((u.1 : K) * (v.toAdd.2 + u.2.toAdd * v.toAdd.1) -
          u.2.toAdd * ((u.1 : K) * v.toAdd.1)))) = v
    have hu : ((u.1⁻¹ : Kˣ) : K) * (u.1 : K) = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
    rw [← mul_assoc, hu, one_mul]
    change ((v.toAdd.1, _) : K × K) = v.toAdd
    refine Prod.ext (by rfl) ?_
    rw [show (u.1 : K) * (v.toAdd.2 + u.2.toAdd * v.toAdd.1) -
      u.2.toAdd * ((u.1 : K) * v.toAdd.1) = (u.1 : K) * v.toAdd.2 by ring]
    rw [← mul_assoc, hu, one_mul]
  right_inv v := by
    change Multiplicative.ofAdd ((
      (u.1 : K) * (((u.1⁻¹ : Kˣ) : K) * v.toAdd.1),
      (u.1 : K) *
        (((u.1⁻¹ : Kˣ) : K) * (v.toAdd.2 - u.2.toAdd * v.toAdd.1) +
          u.2.toAdd * (((u.1⁻¹ : Kˣ) : K) * v.toAdd.1)))) = v
    have hu : (u.1 : K) * ((u.1⁻¹ : Kˣ) : K) = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
    rw [← mul_assoc, hu, one_mul]
    change ((v.toAdd.1, _) : K × K) = v.toAdd
    refine Prod.ext (by rfl) ?_
    rw [show ((u.1⁻¹ : Kˣ) : K) * (v.toAdd.2 - u.2.toAdd * v.toAdd.1) +
      u.2.toAdd * (((u.1⁻¹ : Kˣ) : K) * v.toAdd.1) =
        ((u.1⁻¹ : Kˣ) : K) * v.toAdd.2 by ring]
    rw [← mul_assoc, hu, one_mul]
  map_mul' v w := by
    change Multiplicative.ofAdd
      ((u.1 : K) * (v.toAdd.1 + w.toAdd.1),
       (u.1 : K) * (v.toAdd.2 + w.toAdd.2 + u.2.toAdd * (v.toAdd.1 + w.toAdd.1))) =
      Multiplicative.ofAdd
        ((u.1 : K) * v.toAdd.1 + (u.1 : K) * w.toAdd.1,
         (u.1 : K) * (v.toAdd.2 + u.2.toAdd * v.toAdd.1) +
           (u.1 : K) * (w.toAdd.2 + u.2.toAdd * w.toAdd.1))
    congr 1
    exact Prod.ext (by ring) (by ring)

/-- The action as a homomorphism into the translation group's automorphisms. -/
def action : C →* MulAut V where
  toFun := affineAction
  map_one' := by
    ext v : 1
    change Multiplicative.ofAdd ((1 : K) * v.toAdd.1, 1 * (v.toAdd.2 + 0 * v.toAdd.1)) = v
    simp
  map_mul' u w := by
    ext v : 1
    change Multiplicative.ofAdd
      (((u.1 * w.1 : Kˣ) : K) * v.toAdd.1,
       ((u.1 * w.1 : Kˣ) : K) * (v.toAdd.2 + (u.2.toAdd + w.2.toAdd) * v.toAdd.1)) =
      Multiplicative.ofAdd
        ((u.1 : K) * ((w.1 : K) * v.toAdd.1),
         (u.1 : K) * ((w.1 : K) * (v.toAdd.2 + w.2.toAdd * v.toAdd.1) +
           u.2.toAdd * ((w.1 : K) * v.toAdd.1)))
    congr 1
    simp only [Units.val_mul]
    exact Prod.ext (by ring) (by ring)

abbrev G := V ⋊[action] C

def comm (g h : G) : G := g * h * g⁻¹ * h⁻¹

/-- The twenty relations from the source. -/
def Relations (r11 t11 r12 t12 r21 t21 r22 t22 z : G) : Prop :=
  comm r11 r22 = 1 ∧ comm r11 r21 = 1 ∧ comm r11 t22 = 1 ∧ comm r11 t21 = z⁻¹ ∧
  comm r11 z = comm r21⁻¹ z ∧
  comm r12 r22 = 1 ∧ comm r12 r21 = z⁻¹ * r21 * r22⁻¹ * z * r22 * r21⁻¹ ∧
  comm r12 t22 = z⁻¹ ∧ comm r12 t21 = comm z⁻¹ t21 ∧ comm r12 z = comm r22⁻¹ z ∧
  comm t11 r22 = 1 ∧ comm t11 r21 = t21⁻¹ * z * t21 ∧ comm t11 t22 = 1 ∧
  comm t11 t21 = comm t21⁻¹ z ∧ comm t11 z = comm t21⁻¹ z ∧
  comm t12 r22 = t22⁻¹ * z * t22 ∧ comm t12 r21 = comm t22⁻¹ z ∧
  comm t12 t22 = comm t22⁻¹ z ∧
  comm t12 t21 = comm t22⁻¹ z * t21 * comm z t22⁻¹ * t21⁻¹ ∧
  comm t12 z = comm t22⁻¹ z

theorem main : ∀ (r11 t11 r12 t12 r21 t21 r22 t22 z : G),
    r11 ≠ 1 → t11 ≠ 1 → r12 ≠ 1 → t12 ≠ 1 → r21 ≠ 1 → t21 ≠ 1 →
    r22 ≠ 1 → t22 ≠ 1 → z ≠ 1 → ¬ Relations r11 t11 r12 t12 r21 t21 r22 t22 z := by
  sorry

end OMA.S_mo_479127
