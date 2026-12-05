import Mathlib

/-!
# A power of every substitution is ambi-idempotent

Source: https://arxiv.org/abs/2412.01974 (Elżbieta Krawczyk, Quasi-fixed points of substitutive
systems, Lemma 1.2 (label lem:idempotent), with Definition 1.1)

> Definition 1.1. We say that a substitution φ : 𝒜 → 𝒜* is ambi-idempotent if for all a ∈ 𝒜,
> the first letter of φ(a) is right-prolongable and the last letter of φ(a) is left-prolongable,
> i.e. the maps F_φ : 𝒜 → 𝒜, a ↦ φ(a)_0 and G_φ : 𝒜 → 𝒜, a ↦ φ(a)_{|φ(a)|−1} are idempotent.
>
> Lemma 1.2. Let φ : 𝒜 → 𝒜* be a substitution. Let r = |𝒜|!. The substitution φ^r is
> ambi-idempotent.

What is stated: Lemma 1.2 exactly, under the paper's standing assumption (Section 1.1) that
substitutions are growing, i.e. |φⁿ(a)| → ∞ as n → ∞ for every letter a. A letter b is
right-prolongable w.r.t. a substitution ψ if b is the initial letter of ψ(b), and
left-prolongable if b is the final letter of ψ(b) (Section 1.1).

Conventions: the alphabet 𝒜 is a finite type `α` (`Fintype α`), words in 𝒜* are `List α`;
a substitution is `φ : α → List α`, extended to words by concatenation
(`substWord φ w = w.flatMap φ`); φⁿ is the substitution a ↦ (substWord φ)^[n] [a]
(`substPow φ n`); the first and last letters of a word are `List.head?` and `List.getLast?`;
|𝒜| is `Fintype.card α`.
-/

open Filter

namespace OMA.S_arxiv_2412_01974

/-- The extension of a substitution φ to words: φ(w₁ ⋯ wₙ) = φ(w₁) ⋯ φ(wₙ). -/
def substWord {α : Type*} (φ : α → List α) (w : List α) : List α := w.flatMap φ

/-- The power φⁿ of the substitution φ, as a substitution a ↦ φⁿ(a). -/
def substPow {α : Type*} (φ : α → List α) (n : ℕ) (a : α) : List α := (substWord φ)^[n] [a]

/-- φ is growing: |φⁿ(a)| → ∞ as n → ∞ for every letter a. -/
def IsGrowing {α : Type*} (φ : α → List α) : Prop :=
  ∀ a, Tendsto (fun n => (substPow φ n a).length) atTop atTop

/-- ψ is ambi-idempotent: for every letter a, the first letter b of ψ(a) is right-prolongable
(b is the first letter of ψ(b)) and the last letter c of ψ(a) is left-prolongable
(c is the last letter of ψ(c)). -/
def IsAmbiIdempotent {α : Type*} (ψ : α → List α) : Prop :=
  ∀ a, (∀ b, (ψ a).head? = some b → (ψ b).head? = some b) ∧
    (∀ c, (ψ a).getLast? = some c → (ψ c).getLast? = some c)

theorem main :
    ∀ (α : Type) [Fintype α] (φ : α → List α), IsGrowing φ →
      IsAmbiIdempotent (substPow φ (Fintype.card α).factorial) := by
  sorry

end OMA.S_arxiv_2412_01974
