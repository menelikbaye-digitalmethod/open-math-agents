import Mathlib

namespace OMA.S_mo_453901

/-- The three-dimensional vector space over the binary field. -/
abbrev V := ZMod 2 × ZMod 2 × ZMod 2

def dot (a b : V) : ZMod 2 :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- The binary Heisenberg model of the central product of three dihedral groups of
order eight. Each coordinate gives one dihedral factor, with common central bit
`z`. The square has central bit `dot y x`, the split quadratic form. -/
structure Extra where
  x : V
  y : V
  z : ZMod 2
  deriving DecidableEq, Fintype

def Extra.comp (g h : Extra) : Extra :=
  ⟨g.x + h.x, g.y + h.y, g.z + h.z + dot g.y h.x⟩

instance : Group Extra where
  one := ⟨0, 0, 0⟩
  mul := Extra.comp
  inv g := ⟨-g.x, -g.y, -g.z - dot (-g.y) g.x⟩
  one_mul g := by
    change Extra.comp ⟨0, 0, 0⟩ g = g
    simp [Extra.comp, dot]
  mul_one g := by
    change Extra.comp g ⟨0, 0, 0⟩ = g
    simp [Extra.comp, dot]
  mul_assoc g h k := by
    change (g.comp h).comp k = g.comp (h.comp k)
    simp [Extra.comp, dot, add_mul, mul_add, add_assoc, add_comm, add_left_comm]
  inv_mul_cancel g := by
    change Extra.comp ⟨-g.x, -g.y, -g.z - dot (-g.y) g.x⟩ g = ⟨0, 0, 0⟩
    simp only [Extra.comp, Extra.mk.injEq, neg_add_cancel, true_and]
    abel

def signBit (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

def walsh (a b : V) : ℝ := signBit (dot a b)

abbrev Blocks := ((V × V) → ℝ) × Matrix V V ℝ

/-- The 64 linear characters and the degree-eight signed translation representation,
evaluated on a group element. The matrix acts on columns indexed by `j`. -/
def blocks (g : Extra) : Blocks :=
  (fun k => walsh g.x k.1 * walsh g.y k.2,
   fun i j => if i = g.x + j then signBit g.z * walsh g.y j else 0)

/-- The real group algebra splits into 64 real factors and one full 8 by 8 matrix
algebra. The displayed block transform identifies the units coefficientwise. -/
theorem main :
    ∃ e : MonoidAlgebra ℝ Extra ≃ₐ[ℝ] Blocks,
      (∀ g : Extra, e (MonoidAlgebra.single g (1 : ℝ)) = blocks g) ∧
      ∀ f : MonoidAlgebra ℝ Extra, IsUnit f ↔
        (∀ k : V × V, (e f).1 k ≠ 0) ∧ (e f).2.det ≠ 0 := by sorry

end OMA.S_mo_453901
