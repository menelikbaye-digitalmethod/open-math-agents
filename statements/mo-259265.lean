import Mathlib

/-! # Sheaf Cohomology as Glueing of Local Data
https://mathoverflow.net/questions/259265 -/

namespace OMA.S_mo_259265

open TopologicalSpace

universe u v

/-- Sections of an abelian sheaf with restriction maps and its gluing axiom. -/
structure Sections (X : Type u) [TopologicalSpace X] where
  A : Opens X → Type v
  group : ∀ U, AddCommGroup (A U)
  res : ∀ {U V : Opens X}, V ≤ U → letI := group U; letI := group V; A U →+ A V
  id_res : ∀ U (x : A U), res (le_refl U) x = x
  comp_res : ∀ {U V W : Opens X} (h : V ≤ U) (k : W ≤ V) (x : A U),
    res k (res h x) = res (k.trans h) x
  glue : ∀ (V : Opens X) {ι : Type u} (U : ι → Opens X) (h : ∀ i, U i ≤ V),
    (⨆ i, U i) = V → ∀ s : ∀ i, A (U i),
    (∀ i j, res (inf_le_left : U i ⊓ U j ≤ U i) (s i) =
      res (inf_le_right : U i ⊓ U j ≤ U j) (s j)) →
    ∃! t : A V, ∀ i, res (h i) t = s i

instance Sections.addCommGroup {X : Type u} [TopologicalSpace X]
    (S : Sections X) (U : Opens X) : AddCommGroup (S.A U) := S.group U

/-- The differences of lifts form a kernel-valued Čech cocycle. Its class
modulo kernel coboundaries vanishes exactly when a global lift exists. -/
theorem main : ∀ {X : Type u} [TopologicalSpace X] (F Q : Sections.{u,v} X)
    (p : ∀ U, F.A U →+ Q.A U)
    (_hp : ∀ {U V : Opens X} (h : V ≤ U) (s : F.A U),
      Q.res h (p U s) = p V (F.res h s))
    {ι : Type u} (U : ι → Opens X) (_cover : (⨆ i, U i) = ⊤)
    (q : Q.A ⊤) (s : ∀ i, F.A (U i))
    (_lift : ∀ i, p (U i) (s i) = Q.res le_top q),
    let K := fun V => (p V).ker
    let B : (∀ i, K (U i)) →+ (∀ i j, F.A (U i ⊓ U j)) :=
      { toFun := fun a i j => F.res inf_le_right (a j).val - F.res inf_le_left (a i).val
        map_zero' := by ext i j; simp
        map_add' := by intro a b; ext i j; simp; abel }
    let d : ∀ i j, F.A (U i ⊓ U j) := fun i j =>
      F.res inf_le_right (s j) - F.res inf_le_left (s i)
    (∀ i j, d i j ∈ K (U i ⊓ U j)) ∧
    (∀ i j k,
      F.res (inf_le_left.trans inf_le_right : U i ⊓ U j ⊓ U k ≤ U j) (s j) -
      F.res (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i) (s i) +
      F.res (inf_le_right : U i ⊓ U j ⊓ U k ≤ U k) (s k) -
      F.res (inf_le_left.trans inf_le_right : U i ⊓ U j ⊓ U k ≤ U j) (s j) =
      F.res (inf_le_right : U i ⊓ U j ⊓ U k ≤ U k) (s k) -
      F.res (inf_le_left.trans inf_le_left : U i ⊓ U j ⊓ U k ≤ U i) (s i)) ∧
    ((QuotientAddGroup.mk' B.range) d = 0 ↔ ∃ t : F.A ⊤, p ⊤ t = q) := by sorry

end OMA.S_mo_259265
