import Mathlib

/-!
# $\sigma$-fields as closure systems

Source: https://mathoverflow.net/questions/338785 (asked by passerby51, 2019-08-20)
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

## The question, as the source states it

> Let $(\Omega,\mathcal A, P)$ be a probability space and let $\Sigma(\mathcal A)$ be the
> collection of all sub-$\sigma$-fields of $\mathcal A$. [...] $\Sigma(\mathcal A)$ is a so-called
> closure system, hence a complete lattice when ordered by inclusion, with
> $\bigwedge_t \mathcal F_t = \bigcap_t \mathcal F_t$ and
> $\bigvee_t \mathcal F_t = \sigma(\bigcup_t \mathcal F_t)$.
>
> Now, consider a collection of random variables, $X_t, t \in T$, on the above probability space
> and for any $S \subset T$ define
> $\mathcal F_S := \sigma(X_t, t \in S) := \sigma(\bigcup_{t \in S} X_t^{-1}(\mathcal B))$
> where $\mathcal B$ is the Borel $\sigma$-field of the real line. [...] We now consider the
> collection $\mathfrak F = \{\mathcal F_S : S \subset T\}$. It is not hard to see that
> $\mathfrak F$ is a join semi-lattice. In fact,
> $\mathcal F_S \vee \mathcal F_{S'} = \mathcal F_{S \cup S'}$. The dual relation, however, does
> not seem to hold in general:
> $\mathcal F_S \wedge \mathcal F_{S'} \stackrel{?}{=} \mathcal F_{S \cap S'}$.
>
> Questions:
> 1. Are there (simpler) conditions on the collection of random variables that make the above
>    meet identity hold? [...]
> 2. More generally, are there (simpler) conditions on the collection of random variables under
>    consideration that make $\mathfrak F$ a closure system? [...]

The question is open-ended ("are there conditions ...") and has no answer on MathOverflow, so it
is formalized as the following precise answer, consisting of four conjuncts.

* **(A) A simple sufficient condition for the meet identity (answer to Question 1).**
  If the joint map `ω ↦ (X t ω)_{t ∈ T}`, `Ω → (T → ℝ)`, is surjective (the family is "free":
  every assignment of real values to the `X t` is realized by some `ω`; e.g. the coordinate
  process on `ℝ^T`), then `𝓕_S ∧ 𝓕_{S'} = 𝓕_{S ∩ S'}` for all `S S' ⊆ T`.
* **(B) Some condition is needed.** Without surjectivity the meet identity fails: for `T = Bool`,
  `Ω = ℝ`, `X true = X false = id`, one has `𝓕_{{true}} ∧ 𝓕_{{false}} = 𝓑 ≠ 𝓕_∅`.
* **(C) Surjectivity does not preserve arbitrary meets (negative answer to Question 2 for this
  condition).** For the coordinate process `X n x = x n` on `Ω = ℕ → ℝ` (whose joint map is the
  identity, hence surjective) and `S_n = [n, ∞)`:
  `⋀_n 𝓕_{S_n} ≠ 𝓕_{⋂_n S_n}` (the left side is the tail σ-field).
* **(D) ... and `𝔉` is then not a closure system.** For the same process, the tail σ-field
  `⋀_n 𝓕_{[n, ∞)}` is not of the form `𝓕_S` for *any* `S ⊆ ℕ`; i.e. `𝔉 = {𝓕_S : S ⊆ T}` is not
  closed under (countable, nonempty) intersections. (D) implies (C); (C) is kept because it is
  the literal failure of the infinitary meet identity.

## How every notion is read

* `X : T → Ω → ℝ` is the family of random variables `X_t`. `T` and `Ω` are arbitrary types.
* `F X S` is `𝓕_S = σ(X_t, t ∈ S)`: the supremum, in Mathlib's complete lattice
  `MeasurableSpace Ω` (ordered by inclusion of the families of measurable sets), of the pulled
  back Borel σ-fields `MeasurableSpace.comap (X t) (borel ℝ) = X_t⁻¹(𝓑)`. In that lattice
  `m₁ ⊔ m₂ = σ(m₁ ∪ m₂)`, `m₁ ⊓ m₂` is the intersection and `⨅` is the arbitrary intersection,
  exactly the join/meet of the source. In particular `F X ∅ = ⊥ = {∅, Ω}`.
* The ambient σ-field `𝓐` and the probability measure `P` of the source play no role in the
  statements: `𝓕_S` only depends on the maps `X_t`, the `X_t` are random variables with respect
  to `𝓐` iff `𝓕_T ⊆ 𝓐`, and meets/joins of sub-σ-fields of `𝓐` are computed as in the lattice
  of all σ-fields on `Ω`. So (A) is stated (and holds) for arbitrary functions `X t`, which is
  stronger than the statement for random variables on a probability space; and in (B), (C), (D)
  the maps are Borel measurable (identity, resp. coordinate projections for the product
  σ-field), and any probability measure (e.g. a Dirac mass) turns them into random variables on
  a probability space.
* "Surjective" is `Function.Surjective (fun ω t => X t ω)`.
* `Set.Ici n = {k | n ≤ k} = [n, ∞)`.
-/

namespace OMA.S_mo_338785

/-- `F X S = 𝓕_S = σ(X_t, t ∈ S)`: the smallest σ-field on `Ω` making every `X t`, `t ∈ S`,
Borel measurable, i.e. `σ(⋃_{t ∈ S} X_t⁻¹(𝓑))`. -/
abbrev F {T Ω : Type} (X : T → Ω → ℝ) (S : Set T) : MeasurableSpace Ω :=
  ⨆ t ∈ S, MeasurableSpace.comap (X t) (borel ℝ)

theorem main :
    (∀ (T Ω : Type) (X : T → Ω → ℝ),
        Function.Surjective (fun (ω : Ω) (t : T) => X t ω) →
        ∀ S S' : Set T, F X S ⊓ F X S' = F X (S ∩ S')) ∧
    (F (fun (_ : Bool) (x : ℝ) => x) {true} ⊓ F (fun (_ : Bool) (x : ℝ) => x) {false} ≠
        F (fun (_ : Bool) (x : ℝ) => x) ({true} ∩ {false})) ∧
    ((⨅ n : ℕ, F (fun (k : ℕ) (x : ℕ → ℝ) => x k) (Set.Ici n)) ≠
        F (fun (k : ℕ) (x : ℕ → ℝ) => x k) (⋂ n : ℕ, Set.Ici n)) ∧
    (∀ S : Set ℕ, (⨅ n : ℕ, F (fun (k : ℕ) (x : ℕ → ℝ) => x k) (Set.Ici n)) ≠
        F (fun (k : ℕ) (x : ℕ → ℝ) => x k) S) := by
  sorry

end OMA.S_mo_338785
