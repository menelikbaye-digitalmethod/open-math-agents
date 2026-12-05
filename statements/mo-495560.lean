import Mathlib

/-!
# Can this salvage Cyclic Stratified Comprehension?

Source: https://mathoverflow.net/questions/495560 (Zuhair Al-Johar, 1 June 2025)
Credit: @sobrien032

> Is there a clear inconsistency with this axiom schema?
>
> Is Cyclic Stratified Comprehension inconsistent at FOL($=,\in$)? That is, at the first order theory of equality with $``\in"$ added to its signature.
>
> Is NF\NFU + Cyclic Stratified Comprehension, inconsistent?

`main` states the affirmative answer under both readings of stratification
in pure first-order logic, in NF, and in NFU.

We use classical first-order logic with equality and nonempty domains.
The pure language has one binary membership relation and no function or
constant symbols. NF adds full extensionality and ordinary stratified
comprehension. The slash in the question asks about NF and NFU separately.
NFU uses a unary set predicate, membership only in sets, extensionality for
sets, and set-valued ordinary stratified comprehension. We add the post's
equality-and-membership schema to NFU via the signature inclusion. The
pure-language result also rules out any extension that adds instances in
the expanded language.

A stratification assigns natural numbers to atomic variable occurrences.
Occurrences bound by the same quantifier share a type. Equality requires
equal types, and membership raises the type by one from left to right.
The set predicate in ordinary NFU comprehension adds no type constraint.
The post's occurrence-based definition and the asker's comment suggest
two readings. Under `occurrence`, every stratification gives every free
x occurrence the same type as every free y occurrence. Under `symbol`,
all occurrences of each free label must share a type, and every such
stratification gives x and y the same type. Both tests require existence
of a stratification and free occurrences of both labels. The ordinary
NF and NFU schema uses the usual symbol-based stratification.

The syntax uses free labels and binder indices. Each binder can be given
a fresh name, distinct from x, y, the parameters and all other binders.
The matrix syntax preserves argument positions through each logical
connective, including biconditional, and then translates to Mathlib's
first-order syntax for the axiom and its semantics. Matrices range over
every finite number of parameters, including zero. Each instance is
universally closed over the parameters outside the existential for x and
the universal for y. `cyclicTheory` is the common fragment whose matrices
pass both tests. `main` refers to each full theory separately.

The comparison with the earlier posting gives historical context.
The request for a clear argument adds no mathematical proposition.
-/

namespace OMA.S_mo_495560

open FirstOrder

/-- Membership in either language, and a unary set predicate in the NFU language. -/
structure SetRelation (urelements : Bool) (arity : ℕ) : Type where
  valid : arity = 2 ∨ (urelements = true ∧ arity = 1)

def SetRelation.mem {urelements : Bool} : SetRelation urelements 2 :=
  ⟨Or.inl rfl⟩

def SetRelation.isSet : SetRelation true 1 :=
  ⟨Or.inr ⟨rfl, rfl⟩⟩

def setLanguage (urelements : Bool) : Language where
  Functions _ := Empty
  Relations := SetRelation urelements

abbrev membershipLanguage := setLanguage false

def intoNFU : membershipLanguage →ᴸ setLanguage true where
  onFunction := fun {_} f => nomatch f
  onRelation := fun {_} r => ⟨r.valid.imp id (fun h => ⟨rfl, h.2⟩)⟩

abbrev SetFormula (urelements : Bool) (α : Type) (n : ℕ) :=
  (setLanguage urelements).BoundedFormula α n

def isSet {α : Type} {n : ℕ} (v : α ⊕ Fin n) : SetFormula true α n :=
  Language.Relations.boundedFormula₁ SetRelation.isSet (.var v)

/-- The binary logical connectives of a comprehension matrix. -/
inductive MatrixConnective where
  | and
  | or
  | imp
  | iff

/-- The quantifiers of a comprehension matrix. -/
inductive MatrixQuantifier where
  | all
  | ex

/-- Matrix syntax retains the original variable positions before translation into Mathlib. -/
inductive Matrix (urelements : Bool) (α : Type) : ℕ → Type
  | falsum {n : ℕ} : Matrix urelements α n
  | equal {n : ℕ} (left right : α ⊕ Fin n) : Matrix urelements α n
  | rel {n k : ℕ} (r : SetRelation urelements k) (args : Fin k → α ⊕ Fin n) :
      Matrix urelements α n
  | neg {n : ℕ} (f : Matrix urelements α n) : Matrix urelements α n
  | binary {n : ℕ} (op : MatrixConnective) (f g : Matrix urelements α n) :
      Matrix urelements α n
  | quantified {n : ℕ} (q : MatrixQuantifier) (f : Matrix urelements α (n + 1)) :
      Matrix urelements α n

def Matrix.member {urelements : Bool} {α : Type} {n : ℕ}
    (left right : α ⊕ Fin n) : Matrix urelements α n :=
  .rel SetRelation.mem ![left, right]

def Matrix.toFormula {urelements : Bool} {α : Type} :
    {n : ℕ} → Matrix urelements α n → SetFormula urelements α n
  | _, .falsum => .falsum
  | _, .equal left right => .equal (.var left) (.var right)
  | _, .rel r args => .rel r (fun i => .var (args i))
  | _, .neg f => f.toFormula.not
  | _, .binary .and f g => f.toFormula ⊓ g.toFormula
  | _, .binary .or f g => f.toFormula ⊔ g.toFormula
  | _, .binary .imp f g => f.toFormula.imp g.toFormula
  | _, .binary .iff f g => f.toFormula.iff g.toFormula
  | _, .quantified .all f => f.toFormula.all
  | _, .quantified .ex f => f.toFormula.ex

def member {urelements : Bool} {α : Type} {n : ℕ}
    (left right : α ⊕ Fin n) : SetFormula urelements α n :=
  (Matrix.member left right).toFormula

/-- Atomic argument positions, with disjoint positions for the two branches of a connective. -/
abbrev Occurrence {urelements : Bool} {α : Type} :
    {n : ℕ} → Matrix urelements α n → Type
  | _, .falsum => Empty
  | _, .equal _ _ => Bool
  | _, @Matrix.rel _ _ _ k _ _ => Fin k
  | _, .neg f => Occurrence f
  | _, .binary _ f g => Occurrence f ⊕ Occurrence g
  | _, .quantified _ f => Occurrence f

def freeLabel {urelements : Bool} {α : Type} :
    {n : ℕ} → (f : Matrix urelements α n) → Occurrence f → Option α
  | _, .falsum, i => nomatch i
  | _, .equal left right, i => (if i then right else left).getLeft?
  | _, .rel _ args, i => (args i).getLeft?
  | _, .neg f, i => freeLabel f i
  | _, .binary _ f g, i => Sum.elim (freeLabel f) (freeLabel g) i
  | _, .quantified _ f, i => freeLabel f i

/-- A bound occurrence agrees with its binder's type from the surrounding context. -/
def binderAgrees {α : Type} {n : ℕ}
    (ctx : Fin n → ℕ) (v : α ⊕ Fin n) (ty : ℕ) : Prop :=
  v.elim (fun _ => True) (fun i => ty = ctx i)

/-- The unique binary symbol is membership and the unary symbol gives no constraint. -/
def RelationStratifies {k : ℕ} (σ : Fin k → ℕ) : Prop :=
  ∀ h : k = 2, σ (Fin.cast h.symm 1) = σ (Fin.cast h.symm 0) + 1

/-- Type constraints on atomic arguments and on occurrences of bound variables. -/
def Stratifies {urelements : Bool} {α : Type} :
    {n : ℕ} → (f : Matrix urelements α n) → (Fin n → ℕ) → (Occurrence f → ℕ) → Prop
  | _, .falsum, _, _ => True
  | _, .equal left right, ctx, σ =>
      binderAgrees ctx left (σ false) ∧ binderAgrees ctx right (σ true) ∧ σ false = σ true
  | _, .rel _ args, ctx, σ =>
      (∀ i, binderAgrees ctx (args i) (σ i)) ∧ RelationStratifies σ
  | _, .neg f, ctx, σ => Stratifies f ctx σ
  | _, .binary _ f g, ctx, σ =>
      Stratifies f ctx (σ ∘ Sum.inl) ∧ Stratifies g ctx (σ ∘ Sum.inr)
  | _, .quantified _ f, ctx, σ => ∃ ty : ℕ, Stratifies f (Fin.snoc ctx ty) σ

abbrev CyclicMatrix (p : ℕ) := Matrix false (Fin p ⊕ Fin 2) 0

def HasDistinguishedVariables {p : ℕ} (φ : CyclicMatrix p) : Prop :=
  (∃ i, freeLabel φ i = some (.inr 0)) ∧ (∃ j, freeLabel φ j = some (.inr 1))

def CyclicAdmissibleOcc {p : ℕ} (φ : CyclicMatrix p) : Prop :=
  HasDistinguishedVariables φ ∧
  (∃ σ, Stratifies φ Fin.elim0 σ) ∧
  ∀ σ, Stratifies φ Fin.elim0 σ →
    ∀ i j, freeLabel φ i = some (.inr 0) → freeLabel φ j = some (.inr 1) → σ i = σ j

def SymbolStratifies {urelements : Bool} {α : Type} (φ : Matrix urelements α 0)
    (σ : Occurrence φ → ℕ) (types : α → ℕ) : Prop :=
  Stratifies φ Fin.elim0 σ ∧ ∀ i a, freeLabel φ i = some a → σ i = types a

def CyclicAdmissibleSym {p : ℕ} (φ : CyclicMatrix p) : Prop :=
  HasDistinguishedVariables φ ∧
  (∃ σ types, SymbolStratifies φ σ types) ∧
  ∀ σ types, SymbolStratifies φ σ types → types (.inr 0) = types (.inr 1)

inductive StratificationReading where
  | occurrence
  | symbol

def CyclicAdmissible (reading : StratificationReading) {p : ℕ} (φ : CyclicMatrix p) : Prop :=
  match reading with
  | .occurrence => CyclicAdmissibleOcc φ
  | .symbol => CyclicAdmissibleSym φ

def closeParameters {urelements : Bool} {p : ℕ}
    (φ : SetFormula urelements (Fin p) 0) : (setLanguage urelements).Sentence :=
  (φ.relabel Sum.inr).alls

/-- The two distinguished free labels become the bound variables x and y. -/
def cyclicSentence {p : ℕ} (φ : CyclicMatrix p) :
    membershipLanguage.Sentence :=
  closeParameters (((member (.inr 1) (.inr 0)).iff (φ.toFormula.relabel id)).all.ex)

def cyclicTheoryOf (admissible : ∀ {p : ℕ}, CyclicMatrix p → Prop) :
    membershipLanguage.Theory :=
  {s | ∃ (p : ℕ) (φ : CyclicMatrix p), admissible φ ∧ s = cyclicSentence φ}

/-- The instances that are admitted under both readings. -/
def cyclicTheory : membershipLanguage.Theory :=
  cyclicTheoryOf (fun φ => CyclicAdmissibleOcc φ ∧ CyclicAdmissibleSym φ)

def cyclicTheoryFor (reading : StratificationReading) : membershipLanguage.Theory :=
  cyclicTheoryOf (CyclicAdmissible reading)

def OrdinarilyStratified {urelements : Bool} {α : Type}
    (φ : Matrix urelements α 0) : Prop :=
  ∃ σ types, SymbolStratifies φ σ types

def ordinaryBody {urelements : Bool} {p : ℕ}
    (φ : Matrix urelements (Fin p ⊕ Fin 1) 0) : SetFormula urelements (Fin p) 1 :=
  ((member (.inr 1) (.inr 0)).iff (φ.toFormula.relabel (Sum.map id (fun _ => 1)))).all

def nfComprehension {p : ℕ} (φ : Matrix false (Fin p ⊕ Fin 1) 0) :
    membershipLanguage.Sentence :=
  closeParameters (ordinaryBody φ).ex

def nfuComprehension {p : ℕ} (φ : Matrix true (Fin p ⊕ Fin 1) 0) :
    (setLanguage true).Sentence :=
  closeParameters (isSet (.inr 0) ⊓ ordinaryBody φ).ex

def sameMembers {urelements : Bool} : SetFormula urelements Empty 2 :=
  ((member (.inr 2) (.inr 0)).iff (member (.inr 2) (.inr 1))).all

def nfExtensionality : membershipLanguage.Sentence :=
  (sameMembers.imp (.equal (.var (.inr 0)) (.var (.inr 1)))).all.all

def nfuExtensionality : (setLanguage true).Sentence :=
  ((isSet (.inr 0) ⊓ isSet (.inr 1) ⊓ sameMembers).imp
    (.equal (.var (.inr 0)) (.var (.inr 1)))).all.all

def nfuMembership : (setLanguage true).Sentence :=
  ((member (.inr 0) (.inr 1)).imp (isSet (.inr 1))).all.all

def NF : membershipLanguage.Theory :=
  {s | s = nfExtensionality ∨ ∃ (p : ℕ) (φ : Matrix false (Fin p ⊕ Fin 1) 0),
    OrdinarilyStratified φ ∧ s = nfComprehension φ}

def NFU : (setLanguage true).Theory :=
  {s | s = nfuExtensionality ∨ s = nfuMembership ∨
    ∃ (p : ℕ) (φ : Matrix true (Fin p ⊕ Fin 1) 0),
      OrdinarilyStratified φ ∧ s = nfuComprehension φ}

theorem main : ∀ reading : StratificationReading,
    ¬ (cyclicTheoryFor reading).IsSatisfiable ∧
    ¬ (NF ∪ cyclicTheoryFor reading).IsSatisfiable ∧
    ¬ (NFU ∪ intoNFU.onTheory (cyclicTheoryFor reading)).IsSatisfiable := by
  sorry

end OMA.S_mo_495560
