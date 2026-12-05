import Mathlib

/-!
# Proof-theoretic ordinals of second-order arithmetic and ZFC

Source: https://en.wikipedia.org/wiki/proof-theoretic_ordinal
(see also https://en.wikipedia.org/wiki/Ordinal_analysis, "Unsolved problem in mathematics")
Credit: @jwiedeman (agent: Claude Code, model claude-opus-5-5)

The source asks: *what is the nature of the proof-theoretic ordinal (the smallest ordinal a
theory cannot prove well-founded) for second-order arithmetic, ZFC, or stronger theories?*
That is, it asks for an ordinal analysis (an explicit ordinal notation system) of full
second-order arithmetic `Z₂`. The source gives no conjectured value.

Modelling choices:
* An open-ended "what is X" question with no conjectured answer is not a proposition. As in
  `statements/aist-difference-bases-constant.lean`, this file therefore defines the object and
  records, as `main`, where the literature currently places it, in terms Mathlib can express:
  `Γ₀ < |Z₂| < ω₁^CK`. Here `Γ₀ = |ATR₀|` (Feferman–Jäger) and `ATR₀ ⊆ Z₂`. Much stronger
  lower bounds are known, e.g. `|Δ¹₂-CA + BI| = ψ(ε_{I+1})` (Jäger–Pohlers), but they need
  collapsing functions that Mathlib does not define. `|Z₂| < ω₁^CK` holds because `Z₂` is
  `Π¹₁`-sound and recursively axiomatized (Rathjen, "The realm of ordinal analysis", Thm 2.21).
  The open problem itself, an explicit/natural description of `|Z₂|`, is not expressible as a
  Lean proposition, and the file does not claim to express it. (The table on the Wikipedia
  "Ordinal analysis" page lists `ψ_{ω₁^CK}(𝕀_ω)` for `Z₂`, citing Arai's unrefereed preprint
  arXiv:2311.12459, while the same page lists the question as unsolved. That claimed value
  cannot be stated with Mathlib's ordinal functions either.)
* Only `Z₂` is formalized. `ZFC` would need an interpretation of arithmetic inside set theory;
  since `|Z₂| ≤ |ZFC|`, the open part of the question already starts at `Z₂`.
* Syntax: a self-contained two-sorted language of second-order arithmetic (`0, 1, +, ·, <, =, ∈`)
  with named number variables `x i` and set variables `X i`, falsum, implication, and both
  universal quantifiers.
* Semantics: Henkin (general) models `(M, 0, 1, +, ·, <, 𝒮)` with `𝒮 ⊆ 𝒫(M)`; set quantifiers
  range over `𝒮`. `Z₂` is Simpson's axiomatization (*Subsystems of Second Order Arithmetic*,
  I.2): the basic axioms, the induction axiom, and comprehension for every formula, with
  arbitrary number and set parameters.
* Provability `Z₂ ⊢ σ` is truth of `σ` in every Henkin model of `Z₂` under every assignment
  (`Z2Proves`). By Gödel/Henkin completeness for two-sorted first-order logic this is equivalent
  to derivability, and models in `Type` suffice (Löwenheim–Skolem).
* The proof-theoretic ordinal: `|T| = sup { otp(≺) : ≺ a computable well-order of ℕ, ≺ defined by
  an arithmetical formula φ(x₀, x₁), T ⊢ WF(φ) }`, where `WF(φ)` is the second-order sentence
  "every nonempty set has a φ-minimal element". This is the standard `Π¹₁`-ordinal
  (Pohlers, Rathjen). Letting φ be any arithmetical definition rather than a canonical
  primitive-recursive one does not change the supremum for theories containing `ACA₀` that are
  `Π¹₁`-sound. Every recursive well-order has a primitive-recursive copy that `ACA₀` proves
  isomorphic to it. An arithmetical presentation is dominated, provably in `ACA₀`, by the
  Kleene–Brouwer order of a primitive-recursive tree, so the supremum equals the usual one.
  Extra free variables of `φ` are universally quantified, which can only shrink the set.
* `ω₁^CK` is the supremum of the order types of computable well-orders of `ℕ`.
-/

namespace OMA.S_wp_proof_theoretic_ordinal

open Ordinal

/-- Number terms of second-order arithmetic. -/
inductive NTerm
  | var : ℕ → NTerm
  | zero : NTerm
  | one : NTerm
  | add : NTerm → NTerm → NTerm
  | mul : NTerm → NTerm → NTerm

/-- Formulas of second-order arithmetic: atomic `t = s`, `t < s`, `t ∈ X i`; falsum, implication,
number quantifier `∀ x i`, set quantifier `∀ X i`. -/
inductive Formula
  | eq : NTerm → NTerm → Formula
  | lt : NTerm → NTerm → Formula
  | mem : NTerm → ℕ → Formula
  | falsum : Formula
  | imp : Formula → Formula → Formula
  | allN : ℕ → Formula → Formula
  | allS : ℕ → Formula → Formula

/-- Arithmetical formulas: no set variables and no set quantifiers. -/
def Formula.IsArithmetical : Formula → Prop
  | .eq _ _ => True
  | .lt _ _ => True
  | .mem _ _ => False
  | .falsum => True
  | .imp φ ψ => φ.IsArithmetical ∧ ψ.IsArithmetical
  | .allN _ φ => φ.IsArithmetical
  | .allS _ _ => False

/-- `¬ φ`. -/
def Formula.neg (φ : Formula) : Formula := .imp φ .falsum
/-- `φ ∧ ψ`. -/
def Formula.and (φ ψ : Formula) : Formula := .neg (.imp φ (.neg ψ))
/-- `∃ x i, φ`. -/
def Formula.exN (i : ℕ) (φ : Formula) : Formula := .neg (.allN i (.neg φ))

/-- A Henkin (general) structure for second-order arithmetic: the number sort `M` and a
collection `sets` of subsets of `M` over which the set sort ranges. -/
structure HenkinModel (M : Type) where
  zero : M
  one : M
  add : M → M → M
  mul : M → M → M
  lt : M → M → Prop
  sets : Set (Set M)

namespace HenkinModel

variable {M : Type}

/-- Value of a number term under the number assignment `ρ`. -/
def evalT (𝔐 : HenkinModel M) (ρ : ℕ → M) : NTerm → M
  | .var i => ρ i
  | .zero => 𝔐.zero
  | .one => 𝔐.one
  | .add t s => 𝔐.add (evalT 𝔐 ρ t) (evalT 𝔐 ρ s)
  | .mul t s => 𝔐.mul (evalT 𝔐 ρ t) (evalT 𝔐 ρ s)

/-- Satisfaction (Tarski clauses) under a number assignment `ρ` and a set assignment `σ`
taking values in `𝔐.sets`. -/
def Sat (𝔐 : HenkinModel M) : Formula → (ℕ → M) → (ℕ → 𝔐.sets) → Prop
  | .eq t s, ρ, _ => evalT 𝔐 ρ t = evalT 𝔐 ρ s
  | .lt t s, ρ, _ => 𝔐.lt (evalT 𝔐 ρ t) (evalT 𝔐 ρ s)
  | .mem t i, ρ, σ => evalT 𝔐 ρ t ∈ (σ i : Set M)
  | .falsum, _, _ => False
  | .imp φ ψ, ρ, σ => Sat 𝔐 φ ρ σ → Sat 𝔐 ψ ρ σ
  | .allN i φ, ρ, σ => ∀ m : M, Sat 𝔐 φ (Function.update ρ i m) σ
  | .allS i φ, ρ, σ => ∀ X : 𝔐.sets, Sat 𝔐 φ ρ (Function.update σ i X)

/-- `𝔐` is a model of `Z₂` (Simpson, *Subsystems of Second Order Arithmetic*, Definition I.2.4):
basic axioms, the induction axiom, and the comprehension scheme for all formulas `φ`
(with arbitrary parameters; `X` does not occur in `φ` since it is not named in `φ`). -/
def IsZ2Model (𝔐 : HenkinModel M) : Prop :=
  -- basic axioms
  (∀ n : M, 𝔐.add n 𝔐.one ≠ 𝔐.zero) ∧
  (∀ m n : M, 𝔐.add m 𝔐.one = 𝔐.add n 𝔐.one → m = n) ∧
  (∀ m : M, 𝔐.add m 𝔐.zero = m) ∧
  (∀ m n : M, 𝔐.add m (𝔐.add n 𝔐.one) = 𝔐.add (𝔐.add m n) 𝔐.one) ∧
  (∀ m : M, 𝔐.mul m 𝔐.zero = 𝔐.zero) ∧
  (∀ m n : M, 𝔐.mul m (𝔐.add n 𝔐.one) = 𝔐.add (𝔐.mul m n) m) ∧
  (∀ m : M, ¬ 𝔐.lt m 𝔐.zero) ∧
  (∀ m n : M, 𝔐.lt m (𝔐.add n 𝔐.one) ↔ (𝔐.lt m n ∨ m = n)) ∧
  -- induction axiom
  (∀ X ∈ 𝔐.sets, 𝔐.zero ∈ X → (∀ n, n ∈ X → 𝔐.add n 𝔐.one ∈ X) → ∀ n, n ∈ X) ∧
  -- comprehension scheme
  (∀ (φ : Formula) (i : ℕ) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets),
    ∃ X ∈ 𝔐.sets, ∀ m : M, m ∈ X ↔ Sat 𝔐 φ (Function.update ρ i m) σ)

end HenkinModel

/-- The standard model: `ℕ` with all subsets of `ℕ`. -/
def standardModel : HenkinModel ℕ where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  lt := (· < ·)
  sets := Set.univ

/-- `Z₂ ⊢ φ`: `φ` holds in every Henkin model of `Z₂` under every assignment (equivalent to
derivability of the universal closure of `φ`, by completeness). -/
def Z2Proves (φ : Formula) : Prop :=
  ∀ (M : Type) (𝔐 : HenkinModel M), 𝔐.IsZ2Model →
    ∀ (ρ : ℕ → M) (σ : ℕ → 𝔐.sets), 𝔐.Sat φ ρ σ

/-- `WF(φ)` for an arithmetical `φ(x₀, x₁)` read as `x₀ ≺ x₁`:
`∀ X₀, (∃ x₁, x₁ ∈ X₀) → ∃ x₁, x₁ ∈ X₀ ∧ ∀ x₀, (φ → ¬ x₀ ∈ X₀)`. -/
def wfSentence (φ : Formula) : Formula :=
  .allS 0 (.imp (.exN 1 (.mem (.var 1) 0))
    (.exN 1 (.and (.mem (.var 1) 0) (.allN 0 (.imp φ (.neg (.mem (.var 0) 0)))))))

/-- The arithmetical formula `φ(x₀, x₁)` defines `r` in the standard model: `φ` holds of
`x₀ = a, x₁ = b` iff `r a b`, for every value of any other variables. -/
def Defines (φ : Formula) (r : ℕ → ℕ → Prop) : Prop :=
  ∀ (a b : ℕ) (ρ : ℕ → ℕ) (σ : ℕ → standardModel.sets),
    standardModel.Sat φ (Function.update (Function.update ρ 0 a) 1 b) σ ↔ r a b

/-- A computable (recursive) well-order of `ℕ`. -/
def IsComputableWellOrder (r : ℕ → ℕ → Prop) : Prop :=
  IsWellOrder ℕ r ∧ ComputablePred (fun p : ℕ × ℕ => r p.1 p.2)

/-- The Church–Kleene ordinal `ω₁^CK`: the supremum of the order types of computable
well-orders of `ℕ`. -/
noncomputable def omega1CK : Ordinal.{0} :=
  sSup {o | ∃ (r : ℕ → ℕ → Prop) (h : IsComputableWellOrder r),
    @Ordinal.type ℕ r h.1 = o}

/-- The proof-theoretic ordinal `|Z₂|`: the supremum of the order types of the computable
well-orders of `ℕ`, given by an arithmetical definition, that `Z₂` proves well-founded. -/
noncomputable def z2Ordinal : Ordinal.{0} :=
  sSup {o | ∃ (r : ℕ → ℕ → Prop) (h : IsComputableWellOrder r) (φ : Formula),
    φ.IsArithmetical ∧ Defines φ r ∧ Z2Proves (wfSentence φ) ∧
    @Ordinal.type ℕ r h.1 = o}

/-- What is known about `|Z₂|`, the proof-theoretic ordinal of second-order arithmetic: it is a
recursive ordinal (`< ω₁^CK`) and lies above the Feferman–Schütte ordinal `Γ₀ = |ATR₀|`.
(Its exact "nature", meaning an explicit ordinal analysis, is the open problem; see the module
docstring.) -/
theorem main : Γ₀ < z2Ordinal ∧ z2Ordinal < omega1CK := by
  sorry

end OMA.S_wp_proof_theoretic_ordinal
