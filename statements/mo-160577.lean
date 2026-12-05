import Mathlib

/-!
# Homogeneous single chain group inclusions are Dedekind

Source: https://mathoverflow.net/questions/160577

Credit: Sudharsan Rajendiran

Group-subgroup case of the question. An inclusion of groups `H ⊆ G` is homogeneous single
chain (HSC) if its lattice of intermediate subgroups is a single chain
`H = K₀ ⊂ K₁ ⊂ ⋯ ⊂ K_r = G` with `(Kᵢ ⊂ Kᵢ₊₁) ∼ (K₀ ⊂ K₁)` for all `i`, where
`(A ⊂ B) ∼ (C ⊂ D)` means `(A/A_B ⊂ B/A_B) ≅ (C/C_D ⊂ D/C_D)` with `A_B` the normal core of `A`
in `B`. An intermediate subgroup `K` is normal for `(H ⊆ G)` if `H g K = K g H` for all `g ∈ G`.
The asker asks whether, for a (finite) HSC inclusion `H ⊆ G`, every `K` with `H < K < G` is
normal in this sense, reporting computer checks for `r = 2` and `|G| ≤ 2000` (with a few
exceptions) and calling this very hopeful for a positive answer. We state the positive answer.

Formalization conventions.
* `G` is a finite group. The chain condition says that the subgroups containing `H` are totally
  ordered. Consecutive members of the chain are exactly the covering pairs `A ⋖ B` of
  subgroups with `H ≤ A`, and since `∼` is an equivalence relation, the homogeneity condition is
  stated as: any two such covering pairs are `∼`-related.
* For `A ≤ B`, the core `A_B` is the normal core of `A` viewed as a subgroup of `B`, and the
  inclusion `A/A_B ⊂ B/A_B` is the image of `A` in the quotient group `B ⧸ A_B`. Two inclusions
  are isomorphic if some group isomorphism of the ambient quotients maps one image onto the other.
-/

namespace OMA.S_mo_160577

open Pointwise

variable {G : Type} [Group G]

/-- The normal core of `A` inside `B` (as a normal subgroup of `B`). -/
def core (A B : Subgroup G) : Subgroup B := (A.subgroupOf B).normalCore

/-- The core is normal in `B`. -/
instance core_normal (A B : Subgroup G) : (core A B).Normal :=
  Subgroup.normalCore_normal _

/-- The image of `A` in `B ⧸ A_B`. -/
def img (A B : Subgroup G) : Subgroup (B ⧸ core A B) :=
  (A.subgroupOf B).map (QuotientGroup.mk' (core A B))

/-- `(A ⊂ B) ∼ (C ⊂ D)`: the reduced inclusions `A/A_B ⊂ B/A_B` and `C/C_D ⊂ D/C_D` are isomorphic. -/
def IncEquiv (A B C D : Subgroup G) : Prop :=
  ∃ e : (B ⧸ core A B) ≃* (D ⧸ core C D), (img A B).map e.toMonoidHom = img C D

/-- `H ⊆ G` is homogeneous single chain. -/
def HSC (H : Subgroup G) : Prop :=
  IsChain (· ≤ ·) {K : Subgroup G | H ≤ K} ∧
  ∀ A B C D : Subgroup G, H ≤ A → A ⋖ B → H ≤ C → C ⋖ D → IncEquiv A B C D

theorem main : ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), HSC H →
    ∀ K : Subgroup G, H < K → K < ⊤ →
      ∀ g : G, (H : Set G) * {g} * (K : Set G) = (K : Set G) * {g} * (H : Set G) := by
  sorry

end OMA.S_mo_160577
