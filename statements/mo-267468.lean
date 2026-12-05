import Mathlib

/-!
# The going-up theorem for free extensions of almost commutative rings

Source: https://mathoverflow.net/questions/267468
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source):

> Let `S ⊆ R` be rings. The pair `(S,R)` has the going-up property if for every pair of prime
> ideals `𝔭 ⊆ 𝔮 ⊆ S` and for every prime ideal `P` of `R` such that `P ∩ S = 𝔭` there exists a
> prime `Q ⊆ R` such that `P ⊆ Q` and `Q ∩ S = 𝔮`.
>
> [...]
>
> **Question:** Does the going-up property hold in the case where neither `S` nor `R` are
> assumed to be commutative, but `R` has a non-negative filtration `R = ⋃_{i ≥ 0} R_i` such
> that the associated graded ring is commutative, both `R` and `S` are Noetherian and `R` is a
> finite, free as a left and right `S`-module?

Reading choices (for the reviewer):

* 'Ideal' means two-sided ideal (`TwoSidedIdeal`), as is standard for prime ideals of
  noncommutative rings. A two-sided ideal `I` of `A` is *prime* (`IsPrimeTS`) when `I ≠ A` and
  `a A b ⊆ I` implies `a ∈ I` or `b ∈ I` (the standard element-wise form of primeness).
* `S` is a `Subring R`; '`P ∩ S = 𝔭`' is `LiesOver S P 𝔭`: for every `s : S`, `(s : R) ∈ P ↔
  s ∈ 𝔭`. `GoingUp S` is the asker's definition verbatim.
* 'Noetherian' means left and right Noetherian, for both rings: `IsNoetherianRing` (left ideals)
  for `R`, `Rᵐᵒᵖ`, `S` and `Sᵐᵒᵖ`.
* 'Finite, free as a left and right `S`-module' is made explicit: there is a finite family
  `b : Fin n → R` such that every `r` is uniquely `∑ cᵢ bᵢ` with `cᵢ ∈ S` (left), and there is
  a finite family (possibly a different one) such that every `r` is uniquely `∑ bᵢ cᵢ` (right).
* The filtration: `F : ℕ → AddSubgroup R`, increasing, `1 ∈ F 0`, `F i * F j ⊆ F (i+j)`,
  exhaustive. 'The associated graded ring is commutative' is taken literally: for
  `a ∈ F i`, `b ∈ F j` the commutator `ab - ba` lies in `F (i+j-1)` (meaning `F (-1) = 0` when
  `i = j = 0`), i.e. the images of `a` and `b` in `gr R` commute.
* Neither ring is required to be noncommutative ('not assumed to be commutative'), and `S` is not
  required to be compatible with the filtration (the question does not ask for it).
* `main` states that the answer is 'yes' for every such pair; `R` ranges over `Type`.
-/

namespace OMA.S_mo_267468

open scoped BigOperators

/-- A two-sided ideal `I` of `A` is prime: `I ≠ A`, and if `a r b ∈ I` for all `r` then
`a ∈ I` or `b ∈ I`. -/
def IsPrimeTS {A : Type*} [Ring A] (I : TwoSidedIdeal A) : Prop :=
  I ≠ ⊤ ∧ ∀ a b : A, (∀ r : A, a * r * b ∈ I) → a ∈ I ∨ b ∈ I

/-- `P ∩ S = p`: the contraction of the ideal `P` of `R` to the subring `S` is `p`. -/
def LiesOver {R : Type*} [Ring R] (S : Subring R) (P : TwoSidedIdeal R) (p : TwoSidedIdeal S) :
    Prop :=
  ∀ s : S, (s : R) ∈ P ↔ s ∈ p

/-- The going-up property of the pair `(S, R)`, verbatim from the question. -/
def GoingUp {R : Type*} [Ring R] (S : Subring R) : Prop :=
  ∀ p q : TwoSidedIdeal S, IsPrimeTS p → IsPrimeTS q → p ≤ q →
    ∀ P : TwoSidedIdeal R, IsPrimeTS P → LiesOver S P p →
      ∃ Q : TwoSidedIdeal R, IsPrimeTS Q ∧ P ≤ Q ∧ LiesOver S Q q

/-- `R` is a finite free left `S`-module. -/
def FreeLeft {R : Type*} [Ring R] (S : Subring R) : Prop :=
  ∃ (n : ℕ) (b : Fin n → R), ∀ r : R, ∃! c : Fin n → S, r = ∑ i, (c i : R) * b i

/-- `R` is a finite free right `S`-module. -/
def FreeRight {R : Type*} [Ring R] (S : Subring R) : Prop :=
  ∃ (n : ℕ) (b : Fin n → R), ∀ r : R, ∃! c : Fin n → S, r = ∑ i, b i * (c i : R)

/-- A non-negative exhaustive ring filtration `R = ⋃ F i` whose associated graded ring is
commutative. -/
def IsAlmostCommFiltration {R : Type*} [Ring R] (F : ℕ → AddSubgroup R) : Prop :=
  Monotone F ∧ (1 : R) ∈ F 0 ∧
    (∀ (i j : ℕ) (a b : R), a ∈ F i → b ∈ F j → a * b ∈ F (i + j)) ∧
    (∀ r : R, ∃ i, r ∈ F i) ∧
    (∀ (i j : ℕ) (a b : R), a ∈ F i → b ∈ F j →
      a * b - b * a ∈ (if i + j = 0 then ⊥ else F (i + j - 1)))

/-- The asker's question with answer 'yes': every pair `S ⊆ R` with `R` almost commutative,
`R` and `S` left and right Noetherian, and `R` finite free over `S` on both sides, has the
going-up property. -/
theorem main :
    ∀ (R : Type) [Ring R] (S : Subring R),
      IsNoetherianRing R → IsNoetherianRing Rᵐᵒᵖ →
      IsNoetherianRing S → IsNoetherianRing (↥S)ᵐᵒᵖ →
      FreeLeft S → FreeRight S →
      (∃ F : ℕ → AddSubgroup R, IsAlmostCommFiltration F) →
      GoingUp S := by
  sorry

end OMA.S_mo_267468
