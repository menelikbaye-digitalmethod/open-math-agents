import Mathlib

/-!
# Multiplicity of an irreducible representation `V` in `Λ² V`

Source: https://mathoverflow.net/questions/501318

The question: let `V` be a real Hilbert space and `𝔤 ⊆ 𝔰𝔬(V)` a Lie algebra such that the
action of `𝔤` on `V` is irreducible and of real type (the commutant of `𝔤` in `Lin(V)` is
`ℝ · 1`).  *Can the multiplicity of `V` in the induced representation of `𝔤` on `Λ² V` be
larger than `1`?*

We formalize the main (first) question as the affirmative claim: there exist such `V` and `𝔤`
for which the multiplicity is larger than `1`.  (The secondary question, a classification, is
not a single precise claim and is not formalized.)

Conventions and reading choices.
* `V` is a finite-dimensional real inner product space (a real Hilbert space; the question
  is about Lie algebras `𝔤 ⊆ 𝔰𝔬(V)` and compares with adjoint representations of simple Lie
  algebras, and in finite dimension the multiplicity below is the usual one, with no
  topological choice to make).  `Lin(V)` is `Module.End ℝ V`.
* A Lie algebra `𝔤 ⊆ Lin(V)` is a real linear subspace `g` of `Module.End ℝ V` closed under the
  commutator `X * Y - Y * X` (`IsLieSubalgebra`).
* `𝔤 ⊆ 𝔰𝔬(V)` (`IsSkew`): every `X ∈ 𝔤` is skew-adjoint, `⟪X u, v⟫ = -⟪u, X v⟫`.
* irreducible (`IsIrreducible`): `V ≠ 0` and the only `𝔤`-invariant subspaces are `0` and `V`.
* real type (`IsRealType`): every linear map `T : V → V` commuting with all of `𝔤` is a real
  multiple of the identity.
* The induced action on `Λ² V` is `X (u ∧ v) = X u ∧ v + u ∧ X v`.  The multiplicity of `V` in
  `Λ² V` is `dim Hom_𝔤(Λ² V, V)`: `Λ² V` is completely reducible (`𝔤` acts by skew-adjoint maps)
  and `End_𝔤(V) = ℝ`, so this dimension is the number of copies of `V` in `Λ² V`.  By the
  universal property of `Λ² V`, a linear map `Λ² V → V` is the same as an alternating bilinear
  map `B : V × V → V` (`B u u = 0`), and it is `𝔤`-equivariant iff
  `B (X u) v + B u (X v) = X (B u v)` for all `X ∈ 𝔤`.  `equivariantAlt` is the real vector space
  of these maps and `multiplicity` is its dimension (`Module.finrank`).
-/

namespace OMA.S_mo_501318

variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `g` is a Lie algebra of linear maps of `V`: it is closed under the commutator. -/
def IsLieSubalgebra (g : Submodule ℝ (Module.End ℝ V)) : Prop :=
  ∀ X ∈ g, ∀ Y ∈ g, X * Y - Y * X ∈ g

/-- `𝔤 ⊆ 𝔰𝔬(V)`: every element of `𝔤` is skew-adjoint for the inner product of `V`. -/
def IsSkew (g : Submodule ℝ (Module.End ℝ V)) : Prop :=
  ∀ X ∈ g, ∀ u v : V, inner ℝ (X u) v = -inner ℝ u (X v)

/-- The action of `𝔤` on `V` is irreducible: `V` is nonzero and has no `𝔤`-invariant subspace
other than `0` and `V`. -/
def IsIrreducible (g : Submodule ℝ (Module.End ℝ V)) : Prop :=
  Nontrivial V ∧
    ∀ U : Submodule ℝ V, (∀ X ∈ g, ∀ u ∈ U, X u ∈ U) → U = ⊥ ∨ U = ⊤

/-- Real type: the commutant of `𝔤` in `Lin(V)` is `ℝ · 1`. -/
def IsRealType (g : Submodule ℝ (Module.End ℝ V)) : Prop :=
  ∀ T : Module.End ℝ V, (∀ X ∈ g, X * T = T * X) → ∃ c : ℝ, T = c • 1

/-- `Hom_𝔤(Λ² V, V)`: the space of alternating bilinear maps `B : V × V → V` that are
equivariant for the action of `𝔤`, i.e. `B (X u) v + B u (X v) = X (B u v)` for `X ∈ 𝔤`. -/
def equivariantAlt (g : Submodule ℝ (Module.End ℝ V)) :
    Submodule ℝ (V →ₗ[ℝ] V →ₗ[ℝ] V) where
  carrier := {B | (∀ u, B u u = 0) ∧
    ∀ X ∈ g, ∀ u v, B (X u) v + B u (X v) = X (B u v)}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun u => by simp [ha u, hb u], fun X hX u v => ?_⟩
    simp only [LinearMap.add_apply, map_add]
    rw [← ha' X hX u v, ← hb' X hX u v]
    abel
  zero_mem' := ⟨fun u => by simp, fun X _ u v => by simp⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    refine ⟨fun u => by simp [ha u], fun X hX u v => ?_⟩
    simp only [LinearMap.smul_apply, map_smul]
    rw [← ha' X hX u v, smul_add]

/-- The multiplicity of `V` in the representation of `𝔤` on `Λ² V`, as `dim Hom_𝔤(Λ² V, V)`. -/
noncomputable def multiplicity (g : Submodule ℝ (Module.End ℝ V)) : ℕ :=
  Module.finrank ℝ (equivariantAlt V g)

theorem main :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (g : Submodule ℝ (Module.End ℝ V)),
      IsLieSubalgebra V g ∧ IsSkew V g ∧ IsIrreducible V g ∧ IsRealType V g ∧
        1 < multiplicity V g := by
  sorry

end OMA.S_mo_501318
