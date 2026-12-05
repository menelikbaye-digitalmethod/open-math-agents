import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.Card

/-!
# Poisson integral representations for finite mean-field jump systems

MathOverflow question https://mathoverflow.net/questions/365853/representing-a-continuous-time-inhomogeneous-markov-chain-by-a-stochastic-integr

Let a configuration `x` assign a site to every labeled particle and let `empirical x`
count the particles at each site. Normalizing these counts by the fixed population
size gives the equivalent convention used by Borkar and Sundaresan
(https://arxiv.org/abs/1107.4142, section 2). Write `q(t,a,b,c)` for the rate of a jump
from site a to site b given the empirical counts c. The autonomous case has no
explicit t dependence. For measurable calendar-time dependence and nonnegative
rates bounded by M, give each particle i and target b an independent unit-intensity
Poisson random measure N_{i,b}(ds,du) on time and height. On bounded time intervals
only its finite list of atoms in the strip 0 ≤ u < M matters. Process all lists in
chronological order, using the configuration immediately before each mark. At
(s,i,b,u), update coordinate i to b when b differs from its current site and
0 ≤ u < q(s,x_i,b,empirical x). The Poisson measures have no simultaneous marks
almost surely, and independence of future atoms gives the Markov property of
the full configuration.

Writing the update as a sum against the driving counting measures gives each
coordinate's coupled stochastic integral. The first two claims prove the
pathwise identity and its uniqueness for every finite list and hence every
prefix. The next claims integrate the increment of any test function over
the height coordinate. Summing these identities gives the generator of the
configuration. Poisson local finiteness, independent increments, and the usual
interpretation of a Poisson integral as its atom sum enter this application.
The underlying stochastic-equation construction is classical
(https://doi.org/10.1007/978-3-642-15358-7_6).

A labeled coordinate can fail the Markov property, even in the autonomous case
and with independent identically distributed starting sites. Use two particles.
Sites 0 and 1 communicate, and sites 2 and 3 are absorbing. The rate in either
direction between 0 and 1 is log(3)/2 when the number at site 3 is one, and
log(2)/2 otherwise. Take initial states independently, with respective masses
1/4, 0, 1/4, 1/2 at those four sites, and condition on the first coordinate
starting at site 0. The other coordinate is at site 3 with probability 1/2, and
the count of site 3 stays fixed. Given this count, the first coordinate
alternates at Poisson times of its fixed rate. Conditional on that rate, the
unit-time holding probability at a sampled site is the probability of an even
Poisson count, which the code evaluates by the exponential power series.
Both observed histories X(0)=0, X(1)=b, X(2)=0, b=0,1, have positive probability.
The conditional probabilities of X(3)=1 are respectively 499/1740 and 91/300,
which rule out even a calendar-time-dependent transition probability for the
labeled coordinate.

This example can also have strictly positive rates for all distinct sites.
Add a small positive epsilon to every off-diagonal site rate. For the resulting
finite chain, each one-unit configuration transition probability depends
continuously on epsilon by the matrix exponential. Each history probability is
a finite sum of products of such entries. The code verifies strict positivity
of all perturbed rates and that the two positive histories continue to rule out a
common conditional transition under any continuous perturbation of their
probabilities. The matrix-exponential representation supplies that continuity
for the perturbed finite chain.
-/

namespace OMA.S_mo_365853

noncomputable section

open Set MeasureTheory
open scoped BigOperators

def empirical {ι Z : Type*} [Fintype ι] [DecidableEq Z] (x : ι → Z) (z : Z) : ℕ :=
  (Finset.univ.filter fun i => x i = z).card

abbrev Rates (Z : Type*) := ℝ → Z → Z → (Z → ℕ) → ℝ

structure Mark (ι Z : Type*) where
  time : ℝ
  index : ι
  target : Z
  height : ℝ

def accepts {ι Z : Type*} [Fintype ι] [DecidableEq Z]
    (rates : Rates Z) (x : ι → Z) (m : Mark ι Z) : Prop :=
  x m.index ≠ m.target ∧ m.height ∈ Ico 0 (rates m.time (x m.index) m.target (empirical x))

def step {ι Z : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Z]
    (rates : Rates Z) (x : ι → Z) (m : Mark ι Z) : ι → Z := by
  classical
  exact if accepts rates x m then Function.update x m.index m.target else x

def increment {ι Z : Type*} [Fintype ι] [DecidableEq Z]
    (rates : Rates Z) (encode : Z → ℝ) (x : ι → Z) (m : Mark ι Z) (i : ι) : ℝ := by
  classical
  exact if accepts rates x m ∧ i = m.index then encode m.target - encode (x i) else 0

def jumpSum {ι Z : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Z]
    (rates : Rates Z) (encode : Z → ℝ) (i : ι) : (ι → Z) → List (Mark ι Z) → ℝ
  | _, [] => 0
  | x, m :: ms => increment rates encode x m i + jumpSum rates encode i (step rates x m) ms

def follows {ι Z : Type*} [Fintype ι] [DecidableEq Z]
    (rates : Rates Z) (encode : Z → ℝ) : List (Mark ι Z) → (ι → Z) → (ι → Z) → Prop
  | [], x, y => x = y
  | m :: ms, x, y => ∃ next : ι → Z,
      (∀ i, encode (next i) = encode (x i) + increment rates encode x m i) ∧
      follows rates encode ms next y

def poissonWeight (r : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-r) * (r ^ k / (k.factorial : ℝ))

def evenPoissonMass (r : ℝ) : ℝ :=
  ∑' k : ℕ, if Even k then poissonWeight r k else 0

def latentRate (fast : Bool) : ℝ :=
  Real.log (if fast then 3 else 2) / 2

def exampleRates : Rates (Fin 4) := fun _ origin target count =>
  if (origin = 0 ∧ target = 1) ∨ (origin = 1 ∧ target = 0) then latentRate (count 3 = 1) else 0

def exampleConfiguration (state fast : Bool) : Bool → Fin 4
  | false => if state then 1 else 0
  | true => if fast then 3 else 2

def transition (fast state target : Bool) : ℝ :=
  if state = target then evenPoissonMass (latentRate fast) else 1 - evenPoissonMass (latentRate fast)

def twoStepMass (middle : Bool) : ℝ :=
  ∑ fast : Bool, (1 / 2 : ℝ) * transition fast false middle * transition fast middle false

def threeStepMass (middle : Bool) : ℝ :=
  ∑ fast : Bool, (1 / 2 : ℝ) * transition fast false middle * transition fast middle false *
    transition fast false true

def conditionalExit (middle : Bool) : ℝ :=
  threeStepMass middle / twoStepMass middle

def perturbedRates (δ : ℝ) : Rates (Fin 4) := fun t i j h =>
  if i = j then 0 else exampleRates t i j h + δ

theorem main :
    (∀ (ι Z : Type*) [Fintype ι] [DecidableEq ι] [DecidableEq Z]
      (rates : Rates Z) (encode : Z → ℝ) (x : ι → Z) (ms : List (Mark ι Z)) (i : ι),
      encode (ms.foldl (step rates) x i) = encode (x i) + jumpSum rates encode i x ms) ∧
    (∀ (ι Z : Type*) [Fintype ι] [DecidableEq ι] [DecidableEq Z]
      (rates : Rates Z) (encode : Z → ℝ), Function.Injective encode →
      ∀ (x y : ι → Z) (ms : List (Mark ι Z)),
        follows rates encode ms x y ↔ ms.foldl (step rates) x = y) ∧
    (∀ (ι Z : Type*) [Fintype ι] [DecidableEq ι] [DecidableEq Z]
      (rates : Rates Z) (x : ι → Z) (f : (ι → Z) → ℝ) (t M : ℝ) (i : ι) (j : Z),
      0 ≤ rates t (x i) j (empirical x) → rates t (x i) j (empirical x) ≤ M →
      (∫ u in Ico 0 M, (f (step rates x ⟨t, i, j, u⟩) - f x)) =
        rates t (x i) j (empirical x) * (f (Function.update x i j) - f x)) ∧
    (∀ (ι Z : Type*) [Fintype ι] [Fintype Z] [DecidableEq ι] [DecidableEq Z]
      (rates : Rates Z) (x : ι → Z) (f : (ι → Z) → ℝ) (t M : ℝ),
      (∀ i j, 0 ≤ rates t (x i) j (empirical x)) →
      (∀ i j, rates t (x i) j (empirical x) ≤ M) →
      (∑ i, ∑ j, ∫ u in Ico 0 M, (f (step rates x ⟨t, i, j, u⟩) - f x)) =
        ∑ i, ∑ j, rates t (x i) j (empirical x) * (f (Function.update x i j) - f x)) ∧
    (∀ r : ℝ, evenPoissonMass r = (1 + Real.exp (-2 * r)) / 2) ∧
    (∀ (x : Bool → Fin 4) (ms : List (Mark Bool (Fin 4))),
      empirical (ms.foldl (step exampleRates) x) 3 = empirical x 3) ∧
    (∀ (t : ℝ) (state fast : Bool),
      exampleRates t (exampleConfiguration state fast false) (exampleConfiguration (!state) fast false)
        (empirical (exampleConfiguration state fast)) = latentRate fast ∧
      (∀ j, exampleRates t (exampleConfiguration state fast true) j
        (empirical (exampleConfiguration state fast)) = 0)) ∧
    (∀ b : Bool, 0 < twoStepMass b) ∧
    (conditionalExit false = 499 / 1740 ∧ conditionalExit true = 91 / 300 ∧
      conditionalExit false ≠ conditionalExit true) ∧
    (¬ ∃ p : ℝ, ∀ b : Bool, threeStepMass b = twoStepMass b * p) ∧
    (∀ δ : ℝ, 0 < δ → ∀ (t : ℝ) (i j : Fin 4), i ≠ j →
      ∀ h : Fin 4 → ℕ, 0 < perturbedRates δ t i j h) ∧
    (∀ (two three : ℝ → Bool → ℝ),
      (∀ b, ContinuousAt (fun ε => two ε b) 0) →
      (∀ b, ContinuousAt (fun ε => three ε b) 0) →
      two 0 = twoStepMass → three 0 = threeStepMass →
      ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
        (∀ b, 0 < two ε b) ∧ (¬ ∃ p : ℝ, ∀ b, three ε b = two ε b * p)) := by
  sorry

end

end OMA.S_mo_365853
