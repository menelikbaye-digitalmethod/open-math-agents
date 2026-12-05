import Mathlib

namespace OMA.S_mo_390737

/-- The set of elements of `G` that map the subspace `S` of `T` into itself. -/
def mapsInto {G T : Type} [Group G] [MulAction G T] (S : Set T) : Set G :=
  {g | ∀ x ∈ S, g • x ∈ S}

/-- `G` acts on the topological space `T` by homeomorphisms (each `g` acts continuously, hence
homeomorphically since `g⁻¹` acts as its inverse), and `T` has an open set whose closure is
not open. -/
def Admissible (G T : Type) [Group G] [TopologicalSpace T] [MulAction G T] : Prop :=
  (∀ g : G, Continuous (fun x : T => g • x)) ∧ ∃ U : Set T, IsOpen U ∧ ¬ IsOpen (closure U)

/-- MathOverflow 390737: when is the monoid `{g ∈ G | g S ⊆ S}` finitely generated?

Answer: no condition on the space, the action or `S` can be extracted, because these monoids are
exactly all submonoids of `G`. For every finitely generated group `G`, a subset `M ⊆ G` equals
`{g | g S ⊆ S}` for some admissible space `T`, action and subspace `S` if and only if `M` is a
submonoid of `G`. So the monoid is finitely generated precisely when the corresponding
submonoid is, and it need not be: for the finitely generated group `G = ℤ²` there is an
admissible action and a subspace `S` whose monoid is not finitely generated. -/
theorem main :
    (∀ (G : Type) [Group G] [Group.FG G] (M : Set G),
      (∃ (T : Type) (_ : TopologicalSpace T) (_ : MulAction G T),
        Admissible G T ∧ ∃ S : Set T, mapsInto (G := G) S = M) ↔
      ((1 : G) ∈ M ∧ ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M)) ∧
    Group.FG (Multiplicative (ℤ × ℤ)) ∧
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : MulAction (Multiplicative (ℤ × ℤ)) T),
      Admissible (Multiplicative (ℤ × ℤ)) T ∧
      ∃ S : Set T, ¬ ∃ F : Finset (Multiplicative (ℤ × ℤ)),
        (Submonoid.closure (F : Set (Multiplicative (ℤ × ℤ))) :
          Set (Multiplicative (ℤ × ℤ))) = mapsInto (G := Multiplicative (ℤ × ℤ)) S := by
  sorry

end OMA.S_mo_390737
