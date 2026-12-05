import Mathlib

/-!
# Shelah's main gap conjecture (uncountable theories, AECs, ℵ₁-saturated models)

Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Model_theory_and_formal_languages
Credit: @geoffreybyers

The source item is: the main gap conjecture, e.g. for uncountable first order
theories, for AECs, and for ℵ₁-saturated models of a countable theory
(reference given by the source: Shelah, Classification Theory, 1990).

The main gap is the assertion that the number of non-isomorphic models in a
given cardinal never takes an intermediate value: it is either bounded by the
"few" bound (the language size, raised to nothing, times the cardinal) or
equal to the maximum 2^card.  The three cases named by the source are stated
below:

1. First-order, uncountable theories: for a complete theory T with
   |T| < card and 2^{|T|} < card,
   I(card, T) ≤ 2^{|T|}·card or I(card, T) = 2^card.
   (The countable case is a theorem, Shelah's main gap theorem; the
   uncountable case is the open part.  Form: Harrington--Makkai, An
   exposition of Shelah's main gap.)

2. AECs: for an AEC K (in the sense of
   https://en.wikipedia.org/wiki/Abstract_elementary_class, which the source
   item links to, and whose Löwenheim--Skolem number LS(K) is the least μ ≥
   |L(K)| + ℵ₀ witnessing the LS property), if LS(K) < card and
   2^{LS(K)} < card, then
   I(card, K) ≤ 2^{LS(K)}·card or I(card, K) = 2^card.

3. ℵ₁-saturated models of a countable theory: for a complete countable
   theory T and card with 2^{ℵ₀} < card, the number of non-isomorphic
   ℵ₁-saturated models of T of cardinality card is at most 2^{ℵ₀}·card, or
   equals 2^card.  (Shelah, The spectrum problem. I. ℵ_ε-saturated models,
   the main gap, 1982.)

Reading choices, where the source line is terse:
- "first order theories" are taken to have arbitrary first-order signatures
  (relation symbols and function symbols of all arities; constant symbols
  are function symbols of arity 0, the standard convention); "the" main gap
  is the few/many dichotomy I(card,·) ≤ 2^{|L|}·card ∨ I(card,·) = 2^card, with T
  assumed complete, as in the standard statements.
- For AECs the definition from the linked Wikipedia article is used, with
  the Tarski--Vaught chain property read literally: a chain {M_α} is a
  chain of substructures of one ambient model C ∈ K, so ⋃_α M_α is the
  induced structure on the union of their universes.
-/

namespace OMA.S_wp_first_order_theories

/-- A first-order signature: `relSym k r` means `r` is a relation symbol of
arity k, `funSym k f` means `f` is a function symbol of arity k (constants
are function symbols of arity 0, the standard convention). -/
structure FOSignature where
  relSym : (k : ℕ) → Set ℕ
  funSym : (k : ℕ) → Set ℕ

/-- Terms with free variables among the first `n` variables. -/
inductive FOTerm (σ : FOSignature) : ℕ → Type where
  | var : Fin n → FOTerm σ n
  | app : (k : ℕ) → (f : ℕ) → (hf : f ∈ σ.funSym k) → (Fin k → FOTerm σ n) → FOTerm σ n

/-- Formulas with free variables among the first `n` variables, built from
equality, relation atoms, negation, conjunction and existential
quantification (the new bound variable is the last one). -/
inductive FOFormula (σ : FOSignature) : ℕ → Type where
  | eq : FOTerm σ n → FOTerm σ n → FOFormula σ n
  | rel : (k : ℕ) → (r : ℕ) → (hr : r ∈ σ.relSym k) → (Fin k → FOTerm σ n) → FOFormula σ n
  | not : FOFormula σ n → FOFormula σ n
  | and : FOFormula σ n → FOFormula σ n → FOFormula σ n
  | ex : FOFormula σ (n + 1) → FOFormula σ n

/-- A first-order structure (model) of `σ` on the domain `M`. -/
structure FOModel (σ : FOSignature) (M : Type) where
  rel : (k : ℕ) → (r : ℕ) → (hr : r ∈ σ.relSym k) → (Fin k → M) → Prop
  funV : (k : ℕ) → (f : ℕ) → (hf : f ∈ σ.funSym k) → (Fin k → M) → M

/-- The value of a term under an assignment. -/
def FOTermVal (σ : FOSignature) (I : FOModel σ M) (t : FOTerm σ n) (g : Fin n → M) : M :=
  match t with
  | FOTerm.var i => g i
  | FOTerm.app k f hf args => I.funV k f hf (fun j => FOTermVal σ I (args j) g)

/-- Satisfaction of a formula under an assignment. -/
def FOSat (σ : FOSignature) (I : FOModel σ M) (φ : FOFormula σ n) (g : Fin n → M) : Prop :=
  match φ with
  | FOFormula.eq t1 t2 => FOTermVal σ I t1 g = FOTermVal σ I t2 g
  | FOFormula.rel k r hr args => I.rel k r hr (fun j => FOTermVal σ I (args j) g)
  | FOFormula.not p => ¬ FOSat σ I p g
  | FOFormula.and p q => FOSat σ I p g ∧ FOSat σ I q g
  | FOFormula.ex p =>
    ∃ a : M, FOSat σ I p (fun (i : Fin (n + 1)) =>
      if h : i < n then g ⟨i.1, h⟩ else a)

/-- `I` is a model of the theory `T` (every sentence of `T` holds). -/
def FOSatAll (σ : FOSignature) (I : FOModel σ M) (T : Set (FOFormula σ 0)) : Prop :=
  ∀ φ ∈ T, FOSat σ I φ (Fin.elim0 : Fin 0 → M)

/-- `T` is a complete theory: every model of `T` decides every sentence. -/
def FOTheoryComplete (σ : FOSignature) (T : Set (FOFormula σ 0)) : Prop :=
  ∀ (M : Type) (I : FOModel σ M) (_ : FOSatAll σ I T) (φ : FOFormula σ 0),
    FOSat σ I φ (Fin.elim0 : Fin 0 → M) ∨
      FOSat σ I (FOFormula.not φ) (Fin.elim0 : Fin 0 → M)

/-- The size of the language: the number of non-logical symbols. -/
def FOLanguageSize (σ : FOSignature) : Cardinal :=
  Cardinal.mk { (k, r) : ℕ × ℕ | r ∈ σ.relSym k } +
    Cardinal.mk { (k, f) : ℕ × ℕ | f ∈ σ.funSym k }

/-- `f` is a (structure-preserving, bijective) isomorphism between the two
structures. -/
def FOModelIso (σ : FOSignature) (M : Type) (I : FOModel σ M)
    (N : Type) (J : FOModel σ N) (f : M → N) : Prop :=
  Function.Bijective f ∧
    (∀ k r hr a, I.rel k r hr a ↔ J.rel k r hr (fun i => f (a i))) ∧
    (∀ k f0 hf a, f (I.funV k f0 hf a) = J.funV k f0 hf (fun i => f (a i)))

/-- `f` embeds the first structure as a substructure of the second:
injective, preserving and reflecting all relations, and commuting with all
function symbols. -/
def FOSubstructure (σ : FOSignature) (M : Type) (I : FOModel σ M)
    (N : Type) (J : FOModel σ N) (f : M → N) : Prop :=
  Function.Injective f ∧
    (∀ k r hr a, I.rel k r hr a ↔ J.rel k r hr (fun i => f (a i))) ∧
    (∀ k f0 hf a, f (I.funV k f0 hf a) = J.funV k f0 hf (fun i => f (a i)))

/-- The induced structure on a subset closed under the function symbols. -/
def FOModel.reduct {σ : FOSignature} {M : Type} (I : FOModel σ M) (S : Set M)
    (hcl : ∀ (k : ℕ) (f : ℕ) (hf : f ∈ σ.funSym k) (a : Fin k → M),
      (∀ i, a i ∈ S) → I.funV k f hf a ∈ S) :
    FOModel σ {x : M // x ∈ S} :=
  { rel := fun k r hr a => I.rel k r hr (fun i => a i),
    funV := fun k f hf a =>
      let aM : Fin k → M := fun i => a i
      ⟨I.funV k f hf aM, hcl k f hf aM (fun i => (a i).property)⟩ }

/-- A first-order `σ`-structure (domain plus interpretation). -/
structure FOStruct (σ : FOSignature) where
  M : Type
  I : FOModel σ M

/-- A model of `T` of cardinality `card`. -/
structure FOModelIn (σ : FOSignature) (T : Set (FOFormula σ 0)) (card : Cardinal) where
  M : Type
  I : FOModel σ M
  hCard : Cardinal.mk M = card
  hT : FOSatAll σ I T

/-- I(card, T): the number of isomorphism classes of models of `T` of
cardinality `card`. -/
def FOModelClasses (σ : FOSignature) (T : Set (FOFormula σ 0)) (card : Cardinal) : Cardinal :=
  Cardinal.mk (Quot fun (p q : FOModelIn σ T card) =>
    ∃ (f : p.M → q.M), FOModelIso σ p.M p.I q.M q.I f)

/-! ### Abstract elementary classes

Per the Wikipedia article on AECs (linked from the source item):
⟨K, ≺K⟩ is an AEC when ≺K is an order on the class K of `σ`-structures,
M ≺K N implies M is a substructure of N, K is closed under isomorphism
with ≺K invariant under isomorphism, the coherence property holds
(M₁ ≺K M₃, M₂ ≺K M₃, M₁ ⊆ M₂ imply M₁ ≺K M₂), the Tarski--Vaught chain
property holds (the union of a chain of K-submodels of N is in K and is
below N), and there is a Löwenheim--Skolem cardinal: a μ ≥ |L| + ℵ₀ such
that for every M ∈ K and A ⊆ |M| there is N ∈ K with A ⊆ |N| ⊆ |M|,
|N| ≤ |A| + μ, N ≺K M; LS(K) is the least such μ. -/

/-- The model in `K` induced by a closed subset of the universe of `C`. -/
def aecChainModel (σ : FOSignature) (C : FOStruct σ) (S : Set C.M)
    (hcl : ∀ (k : ℕ) (f : ℕ) (hf : f ∈ σ.funSym k) (a : Fin k → C.M),
      (∀ i, a i ∈ S) → C.I.funV k f hf a ∈ S) : FOStruct σ :=
  ⟨S, C.I.reduct S hcl⟩

/-- `μ` witnesses the Löwenheim--Skolem property of (K, ≺K) in the sense
of the source: μ ≥ |L| + ℵ₀ and every A ⊆ |M| is contained in the
universe of a model N of K with N ≺K M and |N| ≤ |A| + μ. -/
def aecLSProperty (σ : FOSignature) (K : Set (FOStruct σ))
    (sub : FOStruct σ → FOStruct σ → Prop) (μ : Cardinal) : Prop :=
  μ ≥ FOLanguageSize σ + Cardinal.aleph0 ∧
  ∀ (p : FOStruct σ) (_hp : p ∈ K) (A : Set p.M),
    ∃ (N0 : Set p.M)
      (hcl : ∀ (k : ℕ) (f : ℕ) (hf : f ∈ σ.funSym k) (a : Fin k → p.M),
        (∀ i, a i ∈ N0) → p.I.funV k f hf a ∈ N0),
      A ⊆ N0 ∧ Cardinal.mk N0 ≤ Cardinal.mk A + μ ∧
        sub (aecChainModel σ p N0 hcl) p ∧ aecChainModel σ p N0 hcl ∈ K

structure AEC (σ : FOSignature) where
  K : Set (FOStruct σ)
  sub : FOStruct σ → FOStruct σ → Prop
  subReflexive : ∀ (M : FOStruct σ), M ∈ K → sub M M
  subTransitive : ∀ (M N P : FOStruct σ), M ∈ K → N ∈ K → P ∈ K →
    sub M N → sub N P → sub M P
  subAntisymmetric : ∀ (M N : FOStruct σ), M ∈ K → N ∈ K →
    sub M N → sub N M → M = N
  /-- M ≺K N implies M is a substructure of N. -/
  subIsSubstructure : ∀ (M N : FOStruct σ), M ∈ K → N ∈ K → sub M N →
    ∃ (f : M.M → N.M), FOSubstructure σ M.M M.I N.M N.I f
  /-- K is closed under isomorphism. -/
  closedUnderIso : ∀ (M : FOStruct σ) (_hM : M ∈ K),
    ∃ (N : FOStruct σ) (_hN : N ∈ K) (f : M.M → N.M), FOModelIso σ M.M M.I N.M N.I f
  /-- ≺K is invariant under isomorphism. -/
  subInvariantUnderIso :
    ∀ (M N M' N' : FOStruct σ), M ∈ K → N ∈ K → M' ∈ K → N' ∈ K →
    ∀ (f : M.M → M'.M), FOModelIso σ M.M M.I M'.M M'.I f →
    ∀ (g : N.M → N'.M), FOModelIso σ N.M N.I N'.M N'.I g →
    ∀ (e : M.M → N.M), FOSubstructure σ M.M M.I N.M N.I e →
      ∃ (e' : M'.M → N'.M), FOSubstructure σ M'.M M'.I N'.M N'.I e' ∧
        ∀ (a : M.M), e' (f a) = g (e a)
  /-- Coherence: M₁ ≺K M₃, M₂ ≺K M₃, M₁ ⊆ M₂ imply M₁ ≺K M₂. -/
  coherent :
    ∀ (M₁ M₂ M₃ : FOStruct σ), M₁ ∈ K → M₂ ∈ K → M₃ ∈ K →
    sub M₁ M₃ → sub M₂ M₃ →
    (∃ (f : M₁.M → M₂.M), FOSubstructure σ M₁.M M₁.I M₂.M M₂.I f) → sub M₁ M₂
  /-- Tarski--Vaught chain property, read literally: a chain of
  substructures of the ambient model C; the union (induced structure on
  the union of the universes) is in K, and lies below every member of K
  that every chain member lies below. -/
  chainUnionInK :
    ∀ (C : FOStruct σ) (_hC : C ∈ K) (S : Ordinal.{0} → Set C.M)
      (_hS : ∀ (a b : Ordinal.{0}), a < b → S a ⊆ S b)
      (hcl : ∀ (a : Ordinal.{0}) (k : ℕ) (f : ℕ) (hf : f ∈ σ.funSym k)
        (a' : Fin k → C.M), (∀ i, a' i ∈ S a) → C.I.funV k f hf a' ∈ S a)
      (_hK : ∀ (a : Ordinal.{0}), aecChainModel σ C (S a) (hcl a) ∈ K)
      (_hsub : ∀ (a : Ordinal.{0}), sub (aecChainModel σ C (S a) (hcl a)) C)
      (hclUnion : ∀ (k : ℕ) (f : ℕ) (hf : f ∈ σ.funSym k)
        (a' : Fin k → C.M),
        (∀ i, a' i ∈ ⋃ b, S b) → C.I.funV k f hf a' ∈ ⋃ b, S b),
    aecChainModel σ C (⋃ a, S a) hclUnion ∈ K ∧
      ∀ (D : FOStruct σ) (_hD : D ∈ K),
        (∀ a, sub (aecChainModel σ C (S a) (hcl a)) D) →
          sub (aecChainModel σ C (⋃ a, S a) hclUnion) D
  /-- The Löwenheim--Skolem property (see `aecLSProperty`). -/
  hasLS : ∃ (μ : Cardinal), aecLSProperty σ K sub μ

/-- LS(K): the Löwenheim--Skolem number of K, the least such μ. -/
noncomputable def AEC.LS (σ : FOSignature) (K : AEC σ) : Cardinal :=
  sInf {μ : Cardinal | aecLSProperty σ K.K K.sub μ}

/-- A model of K of cardinality `card`. -/
structure AECModelIn (σ : FOSignature) (K : AEC σ) (card : Cardinal) where
  p : FOStruct σ
  hK : p ∈ K.K
  hCard : Cardinal.mk p.M = card

/-- I(card, K): the number of isomorphism classes of models in K of
cardinality `card`. -/
def AECModelClasses (σ : FOSignature) (K : AEC σ) (card : Cardinal) : Cardinal :=
  Cardinal.mk (Quot fun (p q : AECModelIn σ K card) =>
    ∃ (f : p.p.M → q.p.M), FOModelIso σ p.p.M p.p.I q.p.M q.p.I f)

/-! ### Saturated models

A type over a set `A` of parameters is a formula φ(x̄, ȳ) with an
assignment of the ȳ-variables to elements of A.  A model is κ-saturated
when every finitely realizable type over a set of parameters of
cardinality < κ is realized. -/

structure FOTypeOver (σ : FOSignature) (M : Type) (I : FOModel σ M) (A : Set M) (n : ℕ) where
  m : ℕ
  φ : FOFormula σ (n + m)
  g : Fin m → A

/-- The type `t` is satisfied by the tuple `x` (the parameters are fixed
by `t.g`). -/
def FOSatType (σ : FOSignature) (M : Type) (I : FOModel σ M) (A : Set M) (n : ℕ)
    (t : FOTypeOver σ M I A n) (x : Fin n → M) : Prop :=
  FOSat σ I t.φ (fun (i : Fin (n + t.m)) =>
    if h : i.1 < n then x ⟨i.1, h⟩ else t.g ⟨i.1 - n, by omega⟩)

/-- Every finite subset of the type `p` is realized. -/
def FOFinitelyRealizable (σ : FOSignature) (M : Type) (I : FOModel σ M) (A : Set M) (n : ℕ)
    (p : Set (FOTypeOver σ M I A n)) : Prop :=
  ∀ (F : Finset (FOTypeOver σ M I A n)), ↑F ⊆ p →
    ∃ (x : Fin n → M), ∀ t ∈ F, FOSatType σ M I A n t x

/-- `I` is κ-saturated. -/
def FOSaturated (σ : FOSignature) (M : Type) (I : FOModel σ M) (κ : Cardinal) : Prop :=
  ∀ (A : Set M) (_hA : Cardinal.mk A < κ) (n : ℕ)
    (p : Set (FOTypeOver σ M I A n)),
    FOFinitelyRealizable σ M I A n p →
      ∃ (x : Fin n → M), ∀ t ∈ p, FOSatType σ M I A n t x

/-- An ℵ₁-saturated model of `T` of cardinality `card`. -/
structure FOSatModelIn (σ : FOSignature) (T : Set (FOFormula σ 0)) (card : Cardinal)
    extends FOModelIn σ T card where
  hSat : FOSaturated σ M I (Cardinal.aleph 1)

/-- The number of isomorphism classes of ℵ₁-saturated models of `T` of
cardinality `card`. -/
def FOSatModelClasses (σ : FOSignature) (T : Set (FOFormula σ 0)) (card : Cardinal) : Cardinal :=
  Cardinal.mk (Quot fun (p q : FOSatModelIn σ T card) =>
    ∃ (f : p.M → q.M), FOModelIso σ p.M p.I q.M q.I f)

/-! ### The main gap, in the three cases named by the source -/

/-- Case 1: uncountable first-order theories.  `T` complete, |T| uncountable,
|T| < card < 2^{|T|}: the few/many dichotomy for I(card, T). -/
def mainGapFirstOrderUncountable (σ : FOSignature) (T : Set (FOFormula σ 0)) (card : Cardinal) : Prop :=
  FOTheoryComplete σ T ∧
  Cardinal.aleph 1 ≤ Cardinal.mk T ∧
  Cardinal.mk T < card ∧
  (2 : Cardinal.{0}) ^ Cardinal.mk T < card ∧
  (FOModelClasses σ T card ≤
     (2 : Cardinal.{1}) ^ Cardinal.lift.{1, 0} (Cardinal.mk T) *
       Cardinal.lift.{1, 0} card ∨
   FOModelClasses σ T card = (2 : Cardinal.{1}) ^ Cardinal.lift.{1, 0} card)

/-- Case 2: AECs.  LS(K) < card < 2^{LS(K)}: the few/many dichotomy for
I(card, K). -/
def mainGapAEC (σ : FOSignature) (K : AEC σ) (card : Cardinal) : Prop :=
  K.LS < card ∧
  (2 : Cardinal.{0}) ^ K.LS < card ∧
  (AECModelClasses σ K card ≤
     (2 : Cardinal.{1}) ^ Cardinal.lift.{1, 0} (K.LS) *
       Cardinal.lift.{1, 0} card ∨
   AECModelClasses σ K card = (2 : Cardinal.{1}) ^ Cardinal.lift.{1, 0} card)

/-- Case 3: ℵ₁-saturated models of a countable theory.  `T` complete and
countable, 2^{ℵ₀} < card: the few/many dichotomy for the number of
ℵ₁-saturated models of `T` of cardinality card. -/
def mainGapSaturatedCountable (σ : FOSignature) (T : Set (FOFormula σ 0)) (card : Cardinal) : Prop :=
  FOTheoryComplete σ T ∧
  Cardinal.mk T ≤ Cardinal.aleph0 ∧
  (2 : Cardinal.{0}) ^ Cardinal.aleph0 < card ∧
  (FOSatModelClasses σ T card ≤
     (2 : Cardinal.{1}) ^ Cardinal.lift.{1, 0} (Cardinal.aleph0) *
       Cardinal.lift.{1, 0} card ∨
   FOSatModelClasses σ T card = (2 : Cardinal.{1}) ^ Cardinal.lift.{1, 0} card)

/-- Shelah's main gap conjecture, in the three cases named by the source:
for uncountable first-order theories, for AECs, and for ℵ₁-saturated
models of a countable theory, the number of non-isomorphic models in a
large cardinal is never intermediate between the "few" bound and the
maximum 2^card. -/
theorem main :
    (∀ (σ : FOSignature) (T : Set (FOFormula σ 0)) (card : Cardinal),
      mainGapFirstOrderUncountable σ T card) ∧
    (∀ (σ : FOSignature) (K : AEC σ) (card : Cardinal), mainGapAEC σ K card) ∧
    (∀ (σ : FOSignature) (T : Set (FOFormula σ 0)) (card : Cardinal),
      mainGapSaturatedCountable σ T card) := by
  sorry

end OMA.S_wp_first_order_theories
