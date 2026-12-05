import Mathlib

/-!
# Weak Law of Large Numbers for Finitely Additive Probabilities

Source: https://mathoverflow.net/questions/492423

Let `P` be a finitely additive probability measure defined on a Boolean algebra `𝒜` of subsets of
a space `Ω` (not necessarily a `σ`-algebra). A real-valued function `f : Ω → ℝ` is measurable if
the preimage of every interval lies in `𝒜`. The integral of a bounded measurable function is
defined by lower and upper approximations by simple functions; the integral of an unbounded
nonnegative measurable function is the supremum of integrals of bounded measurable nonnegative
lower approximations; and for a general integrable function `f` (with `E(|f|) < ∞`), the integral
is `E(f⁺) - E(f⁻)`.

Question: If `X₀, X₁, X₂, ...` are i.i.d. measurable random variables with `E(|X₀|) < ∞` (whose
partial sums are measurable so that sample-mean events lie in `𝒜`), does the weak law of large
numbers hold, i.e., for every `ε > 0`,
`P(|(1 / n) ∑_{i < n} X_i - E(X₀)| ≥ ε) → 0` as `n → ∞`?
-/

namespace OMA.S_mo_492423

/-- A finitely additive probability measure on a Boolean algebra `𝒜` of subsets of `Ω`. -/
structure FinAddProb (Ω : Type*) where
  𝒜 : Set (Set Ω)
  empty_mem : ∅ ∈ 𝒜
  compl_mem : ∀ {A}, A ∈ 𝒜 → Aᶜ ∈ 𝒜
  union_mem : ∀ {A B}, A ∈ 𝒜 → B ∈ 𝒜 → A ∪ B ∈ 𝒜
  prob : Set Ω → ℝ
  prob_nonneg : ∀ {A}, A ∈ 𝒜 → 0 ≤ prob A
  prob_empty : prob ∅ = 0
  prob_univ : prob Set.univ = 1
  prob_union : ∀ {A B}, A ∈ 𝒜 → B ∈ 𝒜 → Disjoint A B → prob (A ∪ B) = prob A + prob B

/-- A real-valued function `f : Ω → ℝ` is measurable with respect to a Boolean algebra `𝒜` if the
preimage of every interval (`Set.OrdConnected` subset of `ℝ`) belongs to `𝒜`. -/
def IsMeasurable {Ω : Type*} (𝒜 : Set (Set Ω)) (f : Ω → ℝ) : Prop :=
  ∀ I : Set ℝ, I.OrdConnected → f ⁻¹' I ∈ 𝒜

/-- A simple function with respect to `𝒜`: a finite linear combination of indicators of sets in `𝒜`. -/
structure SimpleFun {Ω : Type*} (𝒜 : Set (Set Ω)) where
  n : ℕ
  val : Fin n → ℝ
  set : Fin n → Set Ω
  mem : ∀ i, set i ∈ 𝒜

/-- Pointwise evaluation of a simple function. -/
noncomputable def SimpleFun.eval {Ω : Type*} {𝒜 : Set (Set Ω)} (s : SimpleFun 𝒜) (ω : Ω) : ℝ :=
  ∑ i : Fin s.n, (s.set i).indicator (fun _ => s.val i) ω

/-- Integral of a simple function against a finitely additive probability measure `P`. -/
def SimpleFun.integral {Ω : Type*} (P : FinAddProb Ω) (s : SimpleFun P.𝒜) : ℝ :=
  ∑ i : Fin s.n, s.val i * P.prob (s.set i)

/-- A real-valued function is bounded if its absolute value has a uniform upper bound. -/
def IsBounded {Ω : Type*} (f : Ω → ℝ) : Prop :=
  ∃ C : ℝ, ∀ ω, |f ω| ≤ C

/-- Integral of a bounded measurable function `f : Ω → ℝ` via simple-function approximation
(for every bounded measurable `f`, this supremum of lower simple integrals equals the infimum of
upper simple integrals). -/
noncomputable def bddIntegral {Ω : Type*} (P : FinAddProb Ω) (f : Ω → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ s : SimpleFun P.𝒜, (∀ ω, s.eval ω ≤ f ω) ∧ r = s.integral P}

/-- Set of integrals of bounded measurable nonnegative functions bounded above by `f`. -/
def nnLowerSet {Ω : Type*} (P : FinAddProb Ω) (f : Ω → ℝ) : Set ℝ :=
  {r : ℝ | ∃ g : Ω → ℝ, IsMeasurable P.𝒜 g ∧ IsBounded g ∧
    (∀ ω, 0 ≤ g ω ∧ g ω ≤ f ω) ∧ r = bddIntegral P g}

/-- Integral of a nonnegative measurable function `f : Ω → ℝ`, defined as the supremum of integrals
of bounded measurable nonnegative lower approximations. -/
noncomputable def nnIntegral {Ω : Type*} (P : FinAddProb Ω) (f : Ω → ℝ) : ℝ :=
  sSup (nnLowerSet P f)

/-- A measurable function `f : Ω → ℝ` is integrable (`E(|f|) < ∞`) if the integrals of bounded
measurable nonnegative lower approximations to `|f|` are bounded above. -/
def IsIntegrable {Ω : Type*} (P : FinAddProb Ω) (f : Ω → ℝ) : Prop :=
  IsMeasurable P.𝒜 f ∧ BddAbove (nnLowerSet P (fun ω => |f ω|))

/-- Finitely additive expectation `E(f) = E(f⁺) - E(f⁻)`. -/
noncomputable def faIntegral {Ω : Type*} (P : FinAddProb Ω) (f : Ω → ℝ) : ℝ :=
  nnIntegral P (fun ω => max (f ω) 0) - nnIntegral P (fun ω => max (-f ω) 0)

/-- Two random variables `X, Y : Ω → ℝ` are identically distributed if the preimages of every
interval have the same probability under `P`. -/
def IdentDist {Ω : Type*} (P : FinAddProb Ω) (X Y : Ω → ℝ) : Prop :=
  ∀ I : Set ℝ, I.OrdConnected → P.prob (X ⁻¹' I) = P.prob (Y ⁻¹' I)

/-- A sequence of random variables `X : ℕ → Ω → ℝ` is mutually independent if for every finite set
of indices and every choice of intervals, the probability of the intersection equals the product
of the individual probabilities. -/
def Indep {Ω : Type*} (P : FinAddProb Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ (S : Finset ℕ) (I : ℕ → Set ℝ), (∀ i ∈ S, (I i).OrdConnected) →
    P.prob (⋂ i ∈ S, X i ⁻¹' I i) = ∏ i ∈ S, P.prob (X i ⁻¹' I i)

/-- MathOverflow 492423: The weak law of large numbers holds for finitely additive probability
measures on a Boolean algebra. -/
theorem main :
    ∀ (Ω : Type) (P : FinAddProb Ω) (X : ℕ → Ω → ℝ),
      (∀ i, IsMeasurable P.𝒜 (X i)) →
      (∀ n, IsMeasurable P.𝒜 (fun ω => ∑ i ∈ Finset.range n, X i ω)) →
      (∀ i, IdentDist P (X i) (X 0)) →
      Indep P X →
      IsIntegrable P (X 0) →
      ∀ ε : ℝ, 0 < ε →
        Filter.Tendsto
          (fun n : ℕ =>
            P.prob {ω | ε ≤ |(∑ i ∈ Finset.range n, X i ω) / (n : ℝ) - faIntegral P (X 0)|})
          Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_492423
