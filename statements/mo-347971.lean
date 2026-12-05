import Mathlib

/-!
# Cycles in Tits building

Source: https://mathoverflow.net/questions/347971 (user127776, 9 December 2019)
Credit: @sobrien032

> Is every red cycle a linear combination of red spheres?

The question gives the equivalent formulation:

> Is there a representation for every $n-2$ homology class of $T(V)$ in terms of
> $[v_1,\ldots , v_n]$, such that none of the vertices of the symbols involved in this
> representation get cancelled and have an image in the final homology class.

`main` states the affirmative answer for every field, positive-dimensional finite-dimensional
vector space, choice of red vertices, and red top cycle, with integral coefficients.

Conventions:
* The vertices are the nonzero proper Mathlib submodules, ordered by inclusion. A simplex
  is written as its unique strictly increasing flag, oriented in that order.
* We use the usual reduced integral homology convention for the Steinberg module, including
  the augmentation in dimension zero and the empty simplex in degree minus one. A chain
  indexed by flags of length `d` is in degree `d - 1` in integer grading. The ambient dimension
  is `d + 1`, so those chains have the requested top degree. In dimension one the single
  apartment consists of the empty simplex. Dimension zero lies below the augmented complex.
* A strict inclusion of subspaces strictly increases dimension, so every vertex has dimension
  between 1 and `d`, and no flag has length `d + 1`. Consequently top cycles canonically
  represent their homology classes, and equality in top homology is equality of these cycles.
* An ordered basis gives the modular symbol by summing its maximal apartment flags with
  permutation signs. A red apartment requires the span of each nonempty proper subset of
  basis vectors to be red. These are exactly the apartment vertices. A red cycle requires
  every vertex of every flag with nonzero coefficient to be red.
* Submodule span over the integers is finite integral linear combination. Applying the claim
  with the red set equal to the vertex support of the cycle gives the second formulation.
  Conversely, a representation with all vertices in the cycle's support uses only red
  apartments for any red set containing that support. The two formulations are expressed
  once. The introductory background facts are context for the question.
-/

namespace OMA.S_mo_347971

variable (K : Type*) (V : Type*) [Field K] [AddCommGroup V] [Module K V]

/-- Vertices of the order complex of nonzero proper subspaces. -/
abbrev Vertex := {W : Submodule K V // ⊥ < W ∧ W < ⊤}

/-- Oriented simplices of the order complex, indexed by their number of vertices. -/
abbrev Flag (d : ℕ) := Fin d ↪o Vertex K V

/-- Integral simplicial chains in degree `d - 1`. -/
abbrev Chain (d : ℕ) := Flag K V d →₀ ℤ

variable {K V}

/-- Alternating deletion, including the augmentation from one vertex to the empty simplex. -/
noncomputable def boundary (d : ℕ) : Chain K V (d + 1) →ₗ[ℤ] Chain K V d :=
  Finsupp.lift (Chain K V d) ℤ (Flag K V (d + 1)) fun f =>
    ∑ i : Fin (d + 1), Finsupp.single ((Fin.succAboveOrderEmb i).trans f) ((-1 : ℤ) ^ i.val)

/-- The reduced cycle condition, with zero outgoing boundary for the empty simplex. -/
def IsCycle : {d : ℕ} → Chain K V d → Prop
  | 0, _ => True
  | d + 1, z => boundary d z = 0

/-- All vertices in the support of a chain belong to the chosen red set. -/
def IsRed {d : ℕ} (S : Set (Vertex K V)) (z : Chain K V d) : Prop :=
  ∀ f ∈ z.support, ∀ i, f i ∈ S

/-- The proper initial spans of the ordered basis form a maximal simplex. -/
noncomputable def basisFlag {d : ℕ} (b : Module.Basis (Fin (d + 1)) K V) : Flag K V d := by
  let step (i : Fin d) : Fin (d + 2) := ⟨i.val + 1, by omega⟩
  have hstep : StrictMono step := by
    intro i j hij
    exact Nat.add_lt_add_right hij 1
  let vertex (i : Fin d) : Vertex K V := ⟨b.flag (step i), by
    constructor
    · rw [← b.flag_zero]
      exact b.flag_strictMono (show (0 : Fin (d + 2)) < step i from Nat.zero_lt_succ _)
    · rw [← b.flag_last]
      exact b.flag_strictMono (show step i < Fin.last (d + 1) by
        change i.val + 1 < d + 1
        omega)⟩
  exact OrderEmbedding.ofStrictMono vertex fun _ _ hij =>
    b.flag_strictMono (hstep hij)

open Classical in
/-- The signed fundamental chain of the apartment of an ordered basis. -/
noncomputable def apartment {d : ℕ} (b : Module.Basis (Fin (d + 1)) K V) : Chain K V d :=
  ∑ σ : Equiv.Perm (Fin (d + 1)),
    Finsupp.single (basisFlag (b.reindex σ.symm)) (Equiv.Perm.sign σ : ℤ)

/-- Every nonempty proper coordinate span of the basis is a red vertex. -/
def RedBasis {d : ℕ} (S : Set (Vertex K V)) (b : Module.Basis (Fin (d + 1)) K V) : Prop :=
  ∀ s : Set (Fin (d + 1)), s.Nonempty → s ≠ Set.univ →
    Submodule.span K (b '' s) ∈ Subtype.val '' S

/-- Every red top cycle is a linear combination of red apartments. -/
theorem main : ∀ (K : Type*) (V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (d : ℕ), Module.finrank K V = d + 1 →
    ∀ (S : Set (Vertex K V)) (z : Chain K V d), IsCycle z → IsRed S z →
      z ∈ Submodule.span ℤ {a | ∃ b : Module.Basis (Fin (d + 1)) K V,
        RedBasis S b ∧ apartment b = a} := by
  sorry

end OMA.S_mo_347971
