import Mathlib

/-!
# Split extension of finite group and Sylow subgroup by abelian `p`-group

Source: https://mathoverflow.net/questions/363322
Credit: @Andyi955

Let `p` be a prime and let `A` be an abelian normal `p`-subgroup of a finite group `G`.
Since `A` is a normal `p`-subgroup of `G`, `A` is contained in (and normal in) every
Sylow `p`-subgroup `P` of `G`. MathOverflow #363322 asks to prove that for a fixed
Sylow `p`-subgroup `P` of `G`, the following two conditions are equivalent:

1. The short exact sequence `1 → A → G → G / A → 1` splits.
2. The short exact sequence `1 → A → P → P / A → 1` splits.

## Encoding

* `p : ℕ` satisfies `p.Prime`.
* `G : Type` is a finite group (`[Group G] [Finite G]`).
* `A : Subgroup G` is a normal (`[A.Normal]`) abelian (`∀ a ∈ A, ∀ b ∈ A, a * b = b * a`)
  `p`-subgroup (`IsPGroup p A`) of `G`.
* `P : Sylow p G` is a Sylow `p`-subgroup of `G`. Because `A` is a normal `p`-subgroup,
  `A ≤ P` automatically, and `A.subgroupOf P.toSubgroup` is `A` regarded as a normal
  subgroup of `P`.
* Splitting of the canonical short exact sequence `1 → A → G → G / A → 1` is expressed as
  the existence of a section homomorphism `s : G ⧸ A →* G` satisfying
  `(QuotientGroup.mk' A).comp s = MonoidHom.id (G ⧸ A)`, and similarly for
  `1 → A → P → P / A → 1` via `A.subgroupOf P.toSubgroup`.
-/

namespace OMA.S_mo_363322

/-- **MathOverflow #363322 (Gaschütz's splitting theorem)**: Let `p` be a prime, `G` a finite
group, `A` an abelian normal `p`-subgroup of `G`, and `P` a Sylow `p`-subgroup of `G`.
Then the short exact sequence `1 → A → G → G / A → 1` splits if and only if
`1 → A → P → P / A → 1` splits. -/
theorem main :
    ∀ (p : ℕ) (G : Type) [Group G] [Finite G] (A : Subgroup G) [A.Normal] (P : Sylow p G),
      p.Prime →
      IsPGroup p A →
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
      ((∃ s : G ⧸ A →* G, (QuotientGroup.mk' A).comp s = MonoidHom.id (G ⧸ A)) ↔
       (∃ s : P ⧸ A.subgroupOf P.toSubgroup →* P,
          (QuotientGroup.mk' (A.subgroupOf P.toSubgroup)).comp s =
            MonoidHom.id (P ⧸ A.subgroupOf P.toSubgroup))) := by
  sorry

end OMA.S_mo_363322
