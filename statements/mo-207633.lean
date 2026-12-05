import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Finite.Defs

/-!
# finite approximation equation on free group

Source: https://mathoverflow.net/questions/207633
Credit: @Remilaget

An equation in a free group `F` on `m` generators with `k` variables is given by a word
`W ∈ FreeGroup (Fin k ⊕ Fin m)`. A solution in a group `G` along a homomorphism
`φ : FreeGroup (Fin m) →* G` is an assignment `v : Fin k → G` making `W` evaluate to `1`.

G. Sabbagh asked whether an equation in `F` has a solution in `F` if and only if it has a
solution in every finite quotient of `F`. The source notes that the answer is no, with the
family `[x^p a, y⁻¹ z^p b y] = t^q` (for distinct primes `p, q`) as counterexamples, and asks
whether there are more counterexamples.

Note on conventions: although the source writes `x_1, ..., x_n` and `a_1, ..., a_n`, its own
counterexample uses 4 variables (`x, y, z, t`) and 2 generators (`a, b`), so we quantify over
arbitrary `k m : ℕ` with `W : FreeGroup (Fin k ⊕ Fin m)`.
-/

namespace OMA.S_mo_207633

/-- Evaluate a word `W` in `k` variables and `m` constants along `φ : FreeGroup (Fin m) →* G`
at the variable assignment `v : Fin k → G`. -/
def eval {k m : ℕ} {G : Type*} [Group G] (W : FreeGroup (Fin k ⊕ Fin m))
    (φ : FreeGroup (Fin m) →* G) (v : Fin k → G) : G :=
  FreeGroup.lift (Sum.elim v (fun i => φ (FreeGroup.of i))) W

/-- `W = 1` has a solution in `G` along `φ : FreeGroup (Fin m) →* G`. -/
def HasSolutionIn {k m : ℕ} {G : Type*} [Group G] (W : FreeGroup (Fin k ⊕ Fin m))
    (φ : FreeGroup (Fin m) →* G) : Prop :=
  ∃ v : Fin k → G, eval W φ v = 1

/-- `W = 1` has a solution in the free group `FreeGroup (Fin m)` itself. -/
def HasSolution {k m : ℕ} (W : FreeGroup (Fin k ⊕ Fin m)) : Prop :=
  HasSolutionIn W (MonoidHom.id (FreeGroup (Fin m)))

/-- `W = 1` has a solution in every finite quotient of `FreeGroup (Fin m)`. -/
def HasSolutionInAllFiniteQuotients {k m : ℕ} (W : FreeGroup (Fin k ⊕ Fin m)) : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q] (φ : FreeGroup (Fin m) →* Q),
    Function.Surjective φ → HasSolutionIn W φ

/-- A counterexample to Sabbagh's question: solvable in every finite quotient of `F`,
but not solvable in `F`. -/
def IsCounterexample {k m : ℕ} (W : FreeGroup (Fin k ⊕ Fin m)) : Prop :=
  HasSolutionInAllFiniteQuotients W ∧ ¬ HasSolution W

/-- The word `[x^p a, y⁻¹ z^p b y] * (t^q)⁻¹` in `FreeGroup (Fin 4 ⊕ Fin 2)`, corresponding to
the equation `[x^p a, y⁻¹ z^p b y] = t^q` where `x, y, z, t` are variables and `a, b` are
free generators. -/
def sabbaghWord (p q : ℕ) : FreeGroup (Fin 4 ⊕ Fin 2) :=
  let x : FreeGroup (Fin 4 ⊕ Fin 2) := FreeGroup.of (Sum.inl 0)
  let y : FreeGroup (Fin 4 ⊕ Fin 2) := FreeGroup.of (Sum.inl 1)
  let z : FreeGroup (Fin 4 ⊕ Fin 2) := FreeGroup.of (Sum.inl 2)
  let t : FreeGroup (Fin 4 ⊕ Fin 2) := FreeGroup.of (Sum.inl 3)
  let a : FreeGroup (Fin 4 ⊕ Fin 2) := FreeGroup.of (Sum.inr 0)
  let b : FreeGroup (Fin 4 ⊕ Fin 2) := FreeGroup.of (Sum.inr 1)
  let u := x ^ p * a
  let v := y⁻¹ * z ^ p * b * y
  u * v * u⁻¹ * v⁻¹ * (t ^ q)⁻¹

/-- `W` belongs to the family `[x^p a, y⁻¹ z^p b y] = t^q` (with `p, q` distinct primes)
listed in the source. -/
def IsSabbaghExample : ∀ {k m : ℕ}, FreeGroup (Fin k ⊕ Fin m) → Prop
  | 4, 2, W => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ W = sabbaghWord p q
  | _, _, _ => False

/-- Are there counterexamples to Sabbagh's question beyond the family
`[x^p a, y⁻¹ z^p b y] = t^q` (for distinct primes `p, q`)? -/
theorem main :
    ∃ (k m : ℕ) (W : FreeGroup (Fin k ⊕ Fin m)),
      IsCounterexample W ∧ ¬ IsSabbaghExample W := by
  sorry

end OMA.S_mo_207633
