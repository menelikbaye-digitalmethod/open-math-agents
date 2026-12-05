import Mathlib

/-!
# representable functions on FinGrp

Source: https://mathoverflow.net/questions/176179
Credit: @yhay81

The question looks at functions `f` from finite groups to `ℕ`. Such an `f` is representable if
there is a (possibly infinite) group `K` with `f(G) = |Hom(K, G)|` for every finite group `G`,
and semirepresentable if it is the pointwise quotient of two representable functions. It asks
when a given `f` is representable or semirepresentable, and lists three clearly necessary
conditions:

* if `f` is semirepresentable, then `f(C_{p^k})` is a power of `p` for every prime `p` and
  every `k ≥ 1`;
* if `f` is representable, then `G ⊆ H` implies `f(G) ≤ f(H)`;
* if `f` is semirepresentable, then `f(G × H) = f(G) f(H)`.

Stated here are these three conditions. Since `f` takes values in `ℕ`, a representing group `K`
has finitely many homomorphisms to each finite group; this is part of the definition below. A
function on finite groups is modelled as a function of a finite group `G` in `Type`; `C_{p^k}` is
`Multiplicative (ZMod (p ^ k))`, and `G ⊆ H` is an injective homomorphism `G →* H`. The question
of when `f` is (semi)representable is not stated.
-/

namespace OMA.S_mo_176179

/-- A function from finite groups to `ℕ`. -/
abbrev FinGrpFun : Type 1 := ∀ (G : Type) [Group G] [Finite G], ℕ

/-- `f` is representable: some group `K` has `f(G) = |Hom(K, G)|` for every finite group `G`. -/
def IsRepresentable (f : FinGrpFun) : Prop :=
  ∃ (K : Type) (_ : Group K), ∀ (G : Type) [Group G] [Finite G],
    Finite (K →* G) ∧ f G = Nat.card (K →* G)

/-- `f` is semirepresentable: `f = f₁ / f₂` pointwise with `f₁`, `f₂` representable. -/
def IsSemirepresentable (f : FinGrpFun) : Prop :=
  ∃ f₁ f₂ : FinGrpFun, IsRepresentable f₁ ∧ IsRepresentable f₂ ∧
    ∀ (G : Type) [Group G] [Finite G], f G * f₂ G = f₁ G

theorem main :
    (∀ f : FinGrpFun, IsSemirepresentable f → ∀ (p k : ℕ) [Fact p.Prime], 1 ≤ k →
      ∃ l : ℕ, f (Multiplicative (ZMod (p ^ k))) = p ^ l) ∧
    (∀ f : FinGrpFun, IsRepresentable f → ∀ (G H : Type) [Group G] [Finite G] [Group H] [Finite H]
      (i : G →* H), Function.Injective i → f G ≤ f H) ∧
    (∀ f : FinGrpFun, IsSemirepresentable f → ∀ (G H : Type) [Group G] [Finite G] [Group H]
      [Finite H], f (G × H) = f G * f H) := by
  sorry

end OMA.S_mo_176179
