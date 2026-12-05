import Mathlib

/-!
# On Galois' criterion for resolvents

Source: https://mathoverflow.net/questions/368264 (MathCrawler, 4 August 2020).
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source, lightly abridged):

> Let `K` be an algebraic number field, `f(x) = 0` an algebraic equation over `K` of degree
> `n ≥ 2` with only simple roots `x_1, …, x_n`, and `L := K[x_1, …, x_n]` the splitting field
> of this equation over `K`. Any `y ∈ L` then has a representation `y = P(x_1, …, x_n)` (1)
> with `P ∈ K[X_1, …, X_n]` […]. A resolvent for the equation `f(x) = 0` is then an expression
> `t = P(x_1, …, x_n)` having, in classical parlance, the property that any rational function
> of the roots can be expressed as a rational function of `t`, or being, in modern terminology,
> a primitive element of the field extension `L : K`. […]
> Any permutation `σ ∈ 𝔖_n` operates on the polynomials `P ∈ K[X_1, …, X_n]` via `P ↦ P^σ`
> with `P^σ(X_1, …, X_n) := P(X_{σ(1)}, …, X_{σ(n)})`. Thus to any `y ∈ L` with a given
> representation (1) there is attached a bunch of at most `n!` different values
> `y^σ := P^σ(x_1, …, x_n)`. There are two basic claims:
> (C1) If the values `t^σ` are pairwise different, so that there are exactly `n!` different
> ones, then `t` is a resolvent;
> (C2) for every degree `d ≥ 1` […] the generic polynomial `P` gives `t = P(x_1, …, x_n)`
> satisfying (C1), thus yielding a resolvent. […]
> Now the condition (C1) is initially only sufficient, and the property of being a resolvent
> does not make use of the special representation (1), so it is a priori possible that there
> is a representation `t = Q(x_1, …, x_n)` not satisfying (C2) with `t` still being a
> resolvent.
> Question: Can this happen?

Reading choices (for the reviewer):

* The asker writes `not satisfying (C2)`, but (C2) is a statement about generic polynomials,
  not a property of one representation; the property meant is the distinct-values condition
  (C1): the `n!` values `t^σ` are pairwise different. So the question is: is there a
  resolvent `t = Q(x_1, …, x_n)` whose values `t^σ` are not pairwise different?
* The question is existential (`Can this happen?`), so it suffices to exhibit one instance;
  we take the number field `K = ℚ` and the roots in `ℂ` (an algebraically closed field
  containing the splitting field). `f` has simple roots `x_1, …, x_n` means: the family
  `x : Fin n → ℂ` is injective and `f` factors over `ℂ` as `∏ i, (X - x i)` (so `f` is monic
  of degree `n` and its roots are exactly the `x i`).
* `L = K[x_1, …, x_n]` is `IntermediateField.adjoin ℚ (Set.range x)` inside `ℂ`; a resolvent
  (primitive element) is a `t` with `ℚ(t) = L`.
* `P^σ(x_1, …, x_n) = P(x_{σ(1)}, …, x_{σ(n)})` is `MvPolynomial.aeval (x ∘ σ) P`.
* Strengthening: we also require `L ≠ K`, so that the instance is not the degenerate case
  `L = K` (where every element is trivially a resolvent).
-/

namespace OMA.S_mo_368264

open Polynomial

/-- The value `t^σ = P^σ(x_1, …, x_n) = P(x_{σ(1)}, …, x_{σ(n)})`. -/
noncomputable def conjValue {n : ℕ} (x : Fin n → ℂ) (P : MvPolynomial (Fin n) ℚ)
    (σ : Equiv.Perm (Fin n)) : ℂ :=
  MvPolynomial.aeval (x ∘ σ) P

/-- `t` is a resolvent (primitive element) of `L = ℚ(x_1, …, x_n)` over `ℚ`. -/
def IsResolvent {n : ℕ} (x : Fin n → ℂ) (t : ℂ) : Prop :=
  IntermediateField.adjoin ℚ {t} = IntermediateField.adjoin ℚ (Set.range x)

/-- There is an equation `f = 0` over `ℚ` of degree `n ≥ 2` with simple roots `x_1, …, x_n`,
splitting field `L ≠ ℚ`, and a representation `t = P(x_1, …, x_n)` that is a resolvent although
its values `t^σ` (`σ ∈ 𝔖_n`) are not pairwise different. -/
theorem main :
    ∃ (n : ℕ) (f : ℚ[X]) (x : Fin n → ℂ),
      2 ≤ n ∧ Function.Injective x ∧
      f.map (algebraMap ℚ ℂ) = ∏ i, (X - C (x i)) ∧
      IntermediateField.adjoin ℚ (Set.range x) ≠ ⊥ ∧
      ∃ P : MvPolynomial (Fin n) ℚ,
        IsResolvent x (MvPolynomial.aeval x P) ∧ ¬ Function.Injective (conjValue x P) := by
  sorry

end OMA.S_mo_368264
