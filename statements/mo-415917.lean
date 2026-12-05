import Mathlib

/-!
# Normal subgroups of non-co-hopfian groups (example)

Source: https://mathoverflow.net/questions/415917 (SDUer, 11 February 2022)
Credit: @sobrien032

Question (MathOverflow 415917, SDUer, 11 February 2022).
"We call a group $G$ a non-co-hopfian group, if $G$ admits a non-isomorphic injective group
homomorphism from $G$ to itself $i\colon G\hookrightarrow G$.
Consider a finitely presented non-co-hopfian group $G$ with a self-embedding $i$ whose image has
finite index $>1$. Define $G_1=i(G), G_2=i(i(G)),\ldots$.
Let $H_1\colon=\text{Core}_G(G_1)$ and $H_2\colon=\text{Core}_{G_1}(G_2)$, where
$\text{Core}_G(H)=\cap_{g\in G}g^{-1}Hg$. Note that $H_i$ are normal subgroups of finite index in
$G_i$ respectively for $i=1,2$.
My question is: Is there such a finitely presented non-co-hopfian group $G$ and self-embedding $i$,
such that $H_2$ is not a subgroup of $H_1$ (or $H_2$ is not contained in $H_1$) ?"

`main` states the affirmative answer.

Conventions and definitions:
* `G` ranges over `Type` (universe `0`), which is without loss of generality because every finitely
  presented group is isomorphic to a quotient of `FreeGroup (Fin n)`, which lives in `Type`.
* Finite presentation is Mathlib's `Group.IsFinitelyPresented G`.
* A self-embedding whose image has finite index strictly greater than `1` is a homomorphism
  `i : G →* G` with `Function.Injective i`, `i.range.FiniteIndex`, and `1 < i.range.index`.
  Explicitly including `i.range.FiniteIndex` rules out Mathlib's convention `index = 0` for
  infinite index (also excluded by `1 < i.range.index`). Since `1 < i.range.index` implies
  `i.range ≠ ⊤`, `i` is not surjective and hence not an isomorphism, witnessing that `G` is
  non-co-hopfian.
* `G₁ := i.range` is `i(G)` and `G₂ := (i.comp i).range` is `i(i(G))`.
* `H₁ := G₁.normalCore` is Mathlib's normal core of `G₁` in `G`, defined as
  `{a : G | ∀ g : G, g * a * g⁻¹ ∈ G₁}`, which equals `⋂ g : G, g⁻¹ G₁ g`.
* `H₂ := (G₂.subgroupOf G₁).normalCore.map G₁.subtype` is the normal core of `G₂` taken inside the
  subgroup `G₁`, embedded back into `G` as a `Subgroup G` via `G₁.subtype`.
* `¬ (H₂ ≤ H₁)` expresses that `H₂` is not contained in (equivalently, not a subgroup of) `H₁`.
* What was not stated: the question's remark "Note that $H_i$ are normal subgroups of finite index
  in $G_i$ respectively for $i=1,2$" is an automatic consequence of the hypotheses rather than an
  additional assumption, and the further terms of the chain `G₁, G₂, ...` are not used in the claim.
-/

namespace OMA.S_mo_415917

/-- There exists a finitely presented non-co-hopfian group `G` and an injective endomorphism
`i : G →* G` whose image `G₁ = i(G)` has finite index strictly greater than `1` in `G`, such that
`H₂ = Core_{G₁}(G₂)` is not contained in `H₁ = Core_G(G₁)`, where `G₂ = i(i(G))`. -/
theorem main :
    ∃ (G : Type) (_ : Group G),
      Group.IsFinitelyPresented G ∧
      ∃ (i : G →* G),
        Function.Injective i ∧
        i.range.FiniteIndex ∧
        1 < i.range.index ∧
        let G₁ : Subgroup G := i.range
        let G₂ : Subgroup G := (i.comp i).range
        let H₁ : Subgroup G := G₁.normalCore
        let H₂ : Subgroup G := (G₂.subgroupOf G₁).normalCore.map G₁.subtype
        ¬ (H₂ ≤ H₁) := by
  sorry

end OMA.S_mo_415917
