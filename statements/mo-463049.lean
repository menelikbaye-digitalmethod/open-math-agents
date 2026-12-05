import Mathlib

/-!
# Combining generalized Pólya enumeration with invariant properties

Source: https://mathoverflow.net/questions/463049

Max Alekseyev asks how to count maps from a finite set to a finite set up to independent
actions on the domain and codomain, when the maps must satisfy an invariant property.

`main` gives an orbit-counting formula for every such property. For each pair of induced
permutations `(g, h)`, count the maps satisfying the property and `f (g x) = h (f x)` for
all `x`. Add these counts and divide by the number of pairs. A disproof would give actions
and an invariant property for which this finite calculation differs from the orbit count.

Formalization notes:
* The two groups can be arbitrary, since the sum uses their finite images in the permutation
  groups of the two finite sets. The orbit quotient uses the original groups.
* The domain group acts by precomposition with an inverse and the codomain group by
  postcomposition. The property is required to be preserved by every pair of actions.
* The formula uses the cardinalities of subtypes of functions. Its natural-number division
  is exact, as the fixed-map sum is the orbit count times the order of the image product.
-/

namespace OMA.S_mo_463049

variable {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]

def relabel (g : G) (h : H) (f : X → Y) : X → Y :=
  fun x => h • f (g⁻¹ • x)

abbrev admissibleAction (P : (X → Y) → Prop)
    (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f)) :
    MulAction (G × H) {f : X → Y // P f} where
  smul p f := ⟨relabel p.1 p.2 f.val, hP p.1 p.2 f.val f.property⟩
  one_smul f := by
    apply Subtype.ext
    funext x
    change relabel (1 : G) (1 : H) f.val x = f.val x
    simp [relabel]
  mul_smul p q f := by
    apply Subtype.ext
    funext x
    change relabel (p.1 * q.1) (p.2 * q.2) f.val x =
      relabel p.1 p.2 (relabel q.1 q.2 f.val) x
    simp [relabel, mul_inv_rev, mul_smul]

abbrev admissibleOrbits (P : (X → Y) → Prop)
    (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f)) :=
  letI := admissibleAction P hP
  MulAction.orbitRel.Quotient (G × H) {f : X → Y // P f}

abbrev PermImage (G X : Type*) [Group G] [MulAction G X] :=
  ↥(MulAction.toPermHom G X).range

noncomputable def orbitCountFormula (G H : Type*) [Group G] [Group H]
    {X Y : Type*} [Fintype X] [Fintype Y] [MulAction G X] [MulAction H Y]
    (P : (X → Y) → Prop) : ℕ := by
  classical
  letI := Fintype.ofFinite (PermImage G X × PermImage H Y)
  exact (∑ p : PermImage G X × PermImage H Y,
    Nat.card {f : X → Y // P f ∧ ∀ x, f (p.1.val x) = p.2.val (f x)}) /
    Nat.card (PermImage G X × PermImage H Y)

theorem main : ∀ (G H X Y : Type*) [Group G] [Group H]
    [Fintype X] [Fintype Y] [MulAction G X] [MulAction H Y]
    (P : (X → Y) → Prop)
    (hP : ∀ (g : G) (h : H) (f : X → Y), P f → P (relabel g h f)),
    Nat.card (admissibleOrbits P hP) = orbitCountFormula G H P := by
  sorry

end OMA.S_mo_463049
