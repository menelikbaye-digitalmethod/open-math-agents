import Mathlib

/-!
# Group actions with finite stabilizers and compact quotients

Source: https://mathoverflow.net/questions/132037
-- Credit: @max-otc

Let `K_0 F` be the class of finite groups, and let `K_{i+1} F` be the class of groups `G` that
admit a finite dimensional contractible `G`-complex `X` such that `X/G` is compact and all
stabilizers lie in `K_i F`. The question asks whether `K_1 F ⊊ K_2 F`, that is, whether the
inclusion is strict. The claim formalized here is that strict inclusion.

Conventions (a modelling choice, since Mathlib has no `G`-CW complexes):
* A `G`-complex is a simplicial complex with `G` acting simplicially on its vertex set `V`.
  `S : Set (Set V)` is the set of simplices: finite, nonempty, closed under nonempty subsets,
  containing every singleton, and `G`-invariant.
* Finite dimensional means that simplex sizes are bounded.
* Cocompact means that there are finitely many `G`-orbits of simplices.
* The space is the geometric realization, the probability vectors in `ℓ¹(V)` whose support is a
  simplex. By Dowker's theorem its homotopy type agrees with that of the weak topology.
* The stabilizer of a point in the open simplex `σ` is the pointwise stabilizer of `σ`. So the
  stabilizer condition says that the pointwise stabilizer of every simplex is in `K_i`.
* Groups live in `Type`.
-/

namespace OMA.S_mo_132037

/-- Pointwise stabilizer of a set of vertices. -/
def pstab (G V : Type) [Group G] [MulAction G V] (σ : Set V) : Subgroup G where
  carrier := {g | ∀ v ∈ σ, g • v = v}
  mul_mem' := by
    intro a b ha hb v hv
    rw [mul_smul, hb v hv, ha v hv]
  one_mem' := by
    intro v _
    exact one_smul G v
  inv_mem' := by
    intro g hg v hv
    calc g⁻¹ • v = g⁻¹ • (g • v) := by rw [hg v hv]
      _ = v := inv_smul_smul g v

/-- Simplicial `G`-complex data: finite dimensional, cocompact, `G`-invariant. -/
def IsGComplex (G V : Type) [Group G] [MulAction G V] (S : Set (Set V)) : Prop :=
  (∀ σ ∈ S, σ.Finite ∧ σ.Nonempty) ∧
  (∀ σ ∈ S, ∀ τ : Set V, τ ⊆ σ → τ.Nonempty → τ ∈ S) ∧
  (∀ v : V, ({v} : Set V) ∈ S) ∧
  (∀ (g : G) (σ : Set V), σ ∈ S → (fun v => g • v) '' σ ∈ S) ∧
  (∃ n : ℕ, ∀ σ ∈ S, σ.ncard ≤ n) ∧
  (∃ T : Finset (Set V), ∀ σ ∈ S, ∃ τ ∈ T, ∃ g : G, (fun v => g • v) '' τ = σ)

/-- Geometric realization of the simplicial complex `S` on `V`. -/
abbrev Realization (V : Type) (S : Set (Set V)) : Type :=
  {f : lp (fun _ : V => ℝ) 1 // (∀ v, 0 ≤ f.1 v) ∧ ∑' v, f.1 v = 1 ∧ {v | f.1 v ≠ 0} ∈ S}

/-- The class `K_i F`. -/
def IsK : ℕ → (G : Type) → [Group G] → Prop
  | 0, G, _ => Finite G
  | i + 1, G, _ =>
      ∃ (V : Type) (_ : MulAction G V) (S : Set (Set V)),
        IsGComplex G V S ∧ ContractibleSpace (Realization V S) ∧
          ∀ σ ∈ S, IsK i (pstab G V σ)

theorem main :
    (∀ (G : Type) [Group G], IsK 1 G → IsK 2 G) ∧
      ∃ (G : Type) (_ : Group G), IsK 2 G ∧ ¬ IsK 1 G := by
  sorry

end OMA.S_mo_132037
