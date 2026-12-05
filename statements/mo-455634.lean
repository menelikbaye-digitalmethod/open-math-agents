import Mathlib

/-!
# Does symmetric product functor preserve fibrations?

Source: https://mathoverflow.net/questions/455634
Credit: @xor2k

The question (MathOverflow 455634, 1 October 2023) reads:
  My question is, does it preserve fibrations in the category of topological spaces? More
  specifically, if p: E -> B is a Hurewicz fibration and E and B are nice enough topological
  spaces, then is SP^n(p) : SP^n(E) -> SP^n(B) a Serre fibration, where SP^n(X) = X^n / Sigma_n
  and SP^n(p) is the induced mapping, as in the notations of Wikipedia?

What is stated: the claim of the second sentence, for all n and all Hurewicz fibrations
p : E -> B between compact Hausdorff second countable (that is, compact metrizable) spaces:
SP^n(p) is a Serre fibration. The claim is FALSE, so the proof file is a disproof.

Reading choices.
* SP^n(X) is the quotient of the n-fold product (functions Fin n -> X with the product topology)
  by the action of the symmetric group permuting the coordinates, with the quotient topology, as
  on the Wikipedia page the question cites. SP^n(p) is the map induced by composing with p.
* Hurewicz fibration: a continuous map with the homotopy lifting property for every topological
  space Y (here every Y in the lowest universe; the counterexample is a product projection, which
  has the property in every universe). Surjectivity is not required, as usual.
* Serre fibration: a continuous map with the homotopy lifting property for all cubes
  (Fin k -> [0,1]), k = 0, 1, 2, ...
* nice enough: the question does not say which spaces. The statement takes compact Hausdorff
  second countable spaces, the strongest standard point-set hypothesis available in Mathlib
  (the more hypotheses, the weaker the claim, so its failure refutes the readings with fewer
  hypotheses). The spaces of the counterexample are moreover finite CW complexes: the base is
  the interval [0,1] and the total space is two disjoint copies of it. Connectedness of E or of
  the fibre is NOT required by the statement, and the counterexample has a two-point fibre.
* for all n: the question asks about a general n; the statement quantifies over all n, and the
  disproof uses n = 2 (for n = 0 and n = 1 the claim holds trivially).
The first sentence of the question (does the functor preserve fibrations) is the same claim in
looser words and is not stated separately.
-/

namespace OMA.S_mo_455634

/-- Hurewicz fibration: a continuous map with the homotopy lifting property for every space. -/
def IsHurewiczFibration {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (p : E → B) : Prop :=
  Continuous p ∧ ∀ (Y : Type) [TopologicalSpace Y] (H : Y × unitInterval → B) (h : Y → E),
    Continuous H → Continuous h → (∀ y, p (h y) = H (y, 0)) →
    ∃ L : Y × unitInterval → E, Continuous L ∧ (∀ y, L (y, 0) = h y) ∧ ∀ z, p (L z) = H z

/-- Serre fibration: a continuous map with the homotopy lifting property for all cubes. -/
def IsSerreFibration {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (p : E → B) : Prop :=
  Continuous p ∧ ∀ (k : ℕ) (H : (Fin k → unitInterval) × unitInterval → B)
    (h : (Fin k → unitInterval) → E),
    Continuous H → Continuous h → (∀ y, p (h y) = H (y, 0)) →
    ∃ L : (Fin k → unitInterval) × unitInterval → E,
      Continuous L ∧ (∀ y, L (y, 0) = h y) ∧ ∀ z, p (L z) = H z

/-- Two `n`-tuples are equivalent when one is the other with its entries permuted. -/
def spSetoid (n : ℕ) (X : Type) : Setoid (Fin n → X) where
  r f g := ∃ σ : Equiv.Perm (Fin n), f ∘ σ = g
  iseqv :=
    ⟨fun f => ⟨1, rfl⟩,
     fun {f g} ⟨σ, h⟩ => ⟨σ⁻¹, by subst h; funext i; simp⟩,
     fun {f g k} ⟨σ, h⟩ ⟨τ, h'⟩ => ⟨σ * τ, by subst h; subst h'; rfl⟩⟩

/-- The symmetric product `SP^n(X) = X^n / Sigma_n`, with the quotient topology of the product
topology (the topology comes from the Mathlib instance for quotients). -/
abbrev SP (n : ℕ) (X : Type) : Type := Quotient (spSetoid n X)

/-- The induced map `SP^n(p)`. -/
def spMap (n : ℕ) {E B : Type} (p : E → B) : SP n E → SP n B :=
  Quotient.map (fun f => p ∘ f) (fun _ _ ⟨σ, h⟩ => ⟨σ, by subst h; rfl⟩)

theorem main : ∀ (E B : Type) [TopologicalSpace E] [TopologicalSpace B]
    [CompactSpace E] [T2Space E] [SecondCountableTopology E]
    [CompactSpace B] [T2Space B] [SecondCountableTopology B] (p : E → B),
    IsHurewiczFibration p → ∀ n : ℕ, IsSerreFibration (spMap n p) := by
  sorry

end OMA.S_mo_455634
