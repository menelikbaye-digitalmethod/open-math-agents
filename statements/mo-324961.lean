import Mathlib

/-!
# Natural transformation of A∞-functors lifted from homology
https://mathoverflow.net/questions/324961

We test universal liftability on the one-object dg category of dual numbers
with zero differential. The pair of coordinates denotes the degree 0 and
 degree -1 parts, respectively. A strict functor scaling ε by a scalar is a
unital graded algebra endomorphism. H⁰ consists of the scalars.

For strict functors on a d=0 dg category, the existence of a closed degree
zero A∞ transformation with a specified object component is equivalent to
that component intertwining every homogeneous morphism: this is necessary
by the one-input equation (both differential terms vanish), and sufficient
by setting all positive-arity components to zero. By linearity one can test
all inhomogeneous elements at once. Thus the conclusion below is the exact
liftability condition in this family, not a demand that an arbitrary lift
be strict.
-/
namespace OMA.S_mo_324961
abbrev D := ℚ × ℚ

def comp (x y : D) : D := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)
def scalar (q : ℚ) : D := (q, 0)
def scale (c : ℚ) (x : D) : D := (x.1, c * x.2)

def NaturalOnH0 (c k t : ℚ) : Prop := ∀ a : ℚ,
  comp (scale k (scalar a)) (scalar t) = comp (scalar t) (scale c (scalar a))

def Liftable (c k t : ℚ) : Prop := ∃ s : ℚ, s = t ∧ ∀ x : D,
  comp (scale k x) (scalar s) = comp (scalar s) (scale c x)

/-- Universal lifting, specialized to strict scaling functors of the graded
 dual numbers. A counterexample here disproves the general assertion. -/
theorem main : ∀ c k t : ℚ, NaturalOnH0 c k t → Liftable c k t := by sorry
end OMA.S_mo_324961
