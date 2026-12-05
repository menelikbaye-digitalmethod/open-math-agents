import Mathlib

/-!
# Finite-dimensional irreducible representations of the two-loop quiver

Source: https://mathoverflow.net/questions/396219
-- Credit: @max-otc

What are the finite-dimensional irreducible representations of the quiver with
one vertex and two loops?

Over any field `K`, take ordered pairs of endomorphisms of `Kⁿ`. Keep a pair
when `n > 0` and, for every nonzero `v`, the words of length at most `n` applied
to `v` span `Kⁿ`. These pairs give all irreducible representations. Two retained
pairs `(A,B)` and `(C,D)` are isomorphic exactly when `XA = CX` and `XB = DX`
have a common nonzero solution `X`.
-/

namespace OMA.S_mo_396219

abbrev LoopPair (K : Type*) (V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  (V →ₗ[K] V) × (V →ₗ[K] V)

def PairSimple {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (p : LoopPair K V) : Prop :=
  Nontrivial V ∧ ∀ S : Submodule K V, S.map p.1 ≤ S → S.map p.2 ≤ S →
    S = ⊥ ∨ S = ⊤

/-- Span of the images of `v` under words of length at most `k`, including the empty word. -/
noncomputable def orbitSpan {K : Type*} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (p : LoopPair K V) (v : V) : ℕ → Submodule K V
  | 0 => Submodule.span K ({v} : Set V)
  | k + 1 =>
    let S := orbitSpan p v k
    S ⊔ (S.map p.1 ⊔ S.map p.2)

def Passes {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (p : LoopPair K V) : Prop :=
  Nontrivial V ∧ ∀ v : V, v ≠ 0 → orbitSpan p v (Module.finrank K V) = ⊤

def Intertwines {K : Type*} {V : Type*} {W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (p : LoopPair K V) (q : LoopPair K W) (f : V →ₗ[K] W) : Prop :=
  (∀ x, f (p.1 x) = q.1 (f x)) ∧ (∀ x, f (p.2 x) = q.2 (f x))

def PairIso {K : Type*} {V : Type*} {W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (p : LoopPair K V) (q : LoopPair K W) : Prop :=
  ∃ e : V ≃ₗ[K] W, Intertwines p q e.toLinearMap

theorem main :
    ∀ (K : Type*) (V : Type*) (W : Type*) [Field K]
      [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
      [FiniteDimensional K V] [FiniteDimensional K W]
      (p : LoopPair K V) (q : LoopPair K W),
      (PairSimple p ↔ Passes p) ∧
      (PairSimple p → ∃ c : LoopPair K (Fin (Module.finrank K V) → K),
        Passes c ∧ PairIso p c) ∧
      (Passes p → Passes q →
        (PairIso p q ↔ ∃ f : V →ₗ[K] W, f ≠ 0 ∧ Intertwines p q f)) := by
  sorry

end OMA.S_mo_396219
