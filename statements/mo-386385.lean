import Mathlib

/-!
# Ignoring partial elements of a Heyting-valued structure
Source: https://mathoverflow.net/q/386385 (Zhen Lin, March 13, 2021), Questions 1 and 3.

Fix a complete Heyting algebra `A` (a frame). An `A`-valued structure for a relational
signature carries an `A`-valued partial equivalence relation `=` and strict, extensional
`A`-valued relations; first-order formulas in context are interpreted in `A` with the
quantifier clauses of the question. Question 1 asks whether partial elements can always be
added harmlessly: is every structure isomorphic to an elementary substructure of one with
restriction and amalgamation that it generates? Question 3 asks: if the carrier is flabby
with respect to `=`, is the substructure of global elements (those `x` with `(x = x) = ⊤`)
an elementary substructure? Both answers are yes, for every relational signature, not only
for models of set theory.
-/

namespace OMA.S_mo_386385

universe u v w

/-- An `A`-valued structure on the set `X` for the relational signature `R`
(`R n` is the set of `n`-ary relation symbols). -/
structure HStr (A : Type u) [Order.Frame A] (R : ℕ → Type v) (X : Type w) where
  /-- the `A`-valued equality, a partial equivalence relation -/
  eq : X → X → A
  eq_symm : ∀ x y, eq x y = eq y x
  eq_trans : ∀ x y z, eq x y ⊓ eq y z ≤ eq x z
  /-- the interpretation of the relation symbols -/
  rel : ∀ {n : ℕ}, R n → (Fin n → X) → A
  rel_strict : ∀ {n : ℕ} (r : R n) (xs : Fin n → X) (i : Fin n), rel r xs ≤ eq (xs i) (xs i)
  rel_ext : ∀ {n : ℕ} (r : R n) (xs ys : Fin n → X),
    (⨅ i, eq (xs i) (ys i)) ⊓ rel r xs ≤ rel r ys

/-- First-order formulas in a context of `n` free variables. -/
inductive Fml (R : ℕ → Type v) : ℕ → Type v
  | eq {n : ℕ} : Fin n → Fin n → Fml R n
  | rel {n m : ℕ} : R m → (Fin m → Fin n) → Fml R n
  | top {n : ℕ} : Fml R n
  | bot {n : ℕ} : Fml R n
  | and {n : ℕ} : Fml R n → Fml R n → Fml R n
  | or {n : ℕ} : Fml R n → Fml R n → Fml R n
  | imp {n : ℕ} : Fml R n → Fml R n → Fml R n
  | ex {n : ℕ} : Fml R (n + 1) → Fml R n
  | all {n : ℕ} : Fml R (n + 1) → Fml R n

variable {A : Type u} [Order.Frame A] {R : ℕ → Type v} {X : Type w}

/-- The extent `(x₀ = x₀) ∧ ⋯ ∧ (xₙ₋₁ = xₙ₋₁)` of a tuple. -/
def HStr.ext (M : HStr A R X) {n : ℕ} (xs : Fin n → X) : A :=
  ⨅ i, M.eq (xs i) (xs i)

/-- The interpretation of a formula in context, a map `Xⁿ → A`; the new variable of a
quantifier is the first one, and the quantifier clauses are those of the question. -/
def HStr.interp (M : HStr A R X) : {n : ℕ} → Fml R n → (Fin n → X) → A
  | _, .eq i j, xs => M.ext xs ⊓ M.eq (xs i) (xs j)
  | _, .rel r f, xs => M.ext xs ⊓ M.rel r (xs ∘ f)
  | _, .top, xs => M.ext xs
  | _, .bot, _ => ⊥
  | _, .and φ ψ, xs => M.interp φ xs ⊓ M.interp ψ xs
  | _, .or φ ψ, xs => M.interp φ xs ⊔ M.interp ψ xs
  | _, .imp φ ψ, xs => M.ext xs ⊓ (M.interp φ xs ⇨ M.interp ψ xs)
  | _, .ex φ, xs => ⨆ y, M.interp φ (Fin.cons y xs)
  | _, .all φ, xs => M.ext xs ⊓ ⨅ y, (M.eq y y ⇨ M.interp φ (Fin.cons y xs))

/-- The substructure of `M` on a subset `S` of the carrier. -/
def HStr.sub (M : HStr A R X) (S : Set X) : HStr A R S where
  eq x y := M.eq x y
  eq_symm x y := M.eq_symm x y
  eq_trans x y z := M.eq_trans x y z
  rel r xs := M.rel r (fun i => (xs i : X))
  rel_strict r xs i := M.rel_strict r (fun i => (xs i : X)) i
  rel_ext r xs ys := M.rel_ext r (fun i => (xs i : X)) (fun i => (ys i : X))

/-- The substructure on `S` is an elementary substructure of `M`. -/
def HStr.IsElementary (M : HStr A R X) (S : Set X) : Prop :=
  ∀ (n : ℕ) (φ : Fml R n) (xs : Fin n → S),
    (M.sub S).interp φ xs = M.interp φ (fun i => (xs i : X))

/-- The carrier is flabby with respect to `=`. -/
def HStr.Flabby (M : HStr A R X) : Prop :=
  ∀ (x : X) (a : A), M.eq x x ≤ a → ∃ x' : X, a = M.eq x' x' ∧ M.eq x x ≤ M.eq x x'

/-- The global elements, those `x` with `(x = x) = ⊤`. -/
def HStr.globals (M : HStr A R X) : Set X :=
  {x | M.eq x x = ⊤}

/-- The carrier has restriction with respect to `=`. -/
def HStr.HasRestriction (M : HStr A R X) : Prop :=
  ∀ (x : X) (a : A), a ≤ M.eq x x → ∃ x' : X, a = M.eq x' x' ∧ M.eq x' x' ≤ M.eq x' x

/-- The carrier has amalgamation with respect to `=`. -/
def HStr.HasAmalgamation (M : HStr A R X) : Prop :=
  ∀ S : Set X, (∀ x₀ ∈ S, ∀ x₁ ∈ S, M.eq x₀ x₀ ⊓ M.eq x₁ x₁ ≤ M.eq x₀ x₁) →
    ∃ x : X, (⨆ x' ∈ S, M.eq x' x') ≤ M.eq x x ∧ ∀ x' ∈ S, M.eq x' x' ≤ M.eq x' x

/-- The elements obtained from elements of `S` by iterated restriction (an `x` agreeing with
some obtained `y` on all of its extent) and amalgamation (an `x` whose extent is the join of
the extents of a compatible family of obtained elements and which agrees with each of them). -/
inductive HStr.Generated (M : HStr A R X) (S : Set X) : X → Prop
  | base {x : X} : x ∈ S → M.Generated S x
  | restrict {x y : X} : M.Generated S y → M.eq x x ≤ M.eq x y → M.Generated S x
  | amalgamate {x : X} (T : Set X) : (∀ t ∈ T, M.Generated S t) →
      (∀ t₀ ∈ T, ∀ t₁ ∈ T, M.eq t₀ t₀ ⊓ M.eq t₁ t₁ ≤ M.eq t₀ t₁) →
      M.eq x x = (⨆ t ∈ T, M.eq t t) → (∀ t ∈ T, M.eq t t ≤ M.eq t x) → M.Generated S x

/-- `f` is an isomorphism of `M₀` onto the substructure of `M` on its image (injective,
preserving `=` and the relations exactly), and that substructure is elementary: every formula
has the same value at a tuple of `M₀` and at its image in `M`. -/
def IsElemEmb {Y : Type*} (M₀ : HStr A R X) (M : HStr A R Y) (f : X → Y) : Prop :=
  Function.Injective f ∧ (∀ x y, M.eq (f x) (f y) = M₀.eq x y) ∧
    (∀ (n : ℕ) (r : R n) (xs : Fin n → X), M.rel r (f ∘ xs) = M₀.rel r xs) ∧
    ∀ (n : ℕ) (φ : Fml R n) (xs : Fin n → X), M.interp φ (f ∘ xs) = M₀.interp φ xs

/-- Question 1 (yes): every `A`-valued structure is isomorphic to an elementary substructure
of a structure with restriction and amalgamation all of whose elements are obtained from the
substructure by iterated restriction and amalgamation.
Question 3 (yes, for every relational signature): if the carrier of `M` is flabby, then the
substructure of global elements is an elementary substructure of `M`. -/
theorem main :
    (∀ (A : Type u) [Order.Frame A] (R : ℕ → Type v) (X : Type w) (M₀ : HStr A R X),
      ∃ (Y : Type (max u w)) (M : HStr A R Y) (f : X → Y),
        IsElemEmb M₀ M f ∧ M.HasRestriction ∧ M.HasAmalgamation ∧
          ∀ y : Y, M.Generated (Set.range f) y) ∧
    (∀ (A : Type u) [Order.Frame A] (R : ℕ → Type v) (X : Type w) (M : HStr A R X),
      M.Flabby → M.IsElementary M.globals) := by
  sorry

end OMA.S_mo_386385
