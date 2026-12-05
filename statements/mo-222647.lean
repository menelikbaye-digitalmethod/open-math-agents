import Mathlib

/-!
# Extension of continuous and smooth functions

Source: https://mathoverflow.net/questions/222647
Credit: @joaonevess

The question. For `U ⊆ ℝⁿ`, a function `f : U → ℝᵐ` is called smooth if every `x ∈ U` has an
open neighbourhood `Ω_x` in `ℝⁿ` and a smooth `F_x : Ω_x → ℝᵐ` with `F_x = f` on `Ω_x ∩ U`.
The asker notes that for locally closed or `F_σ` sets `U` an extension to a whole neighbourhood
of `U` exists, and asks:

> 1) If `U` is not locally closed and not an `F_σ` set, is it possible to find a continuous
>    function with a local extension in each point, but without any extension to a neighbourhood
>    of the whole `U`?
> 2) Is it possible to find a smooth function (that, by definition, has a local smooth extension
>    in each point) in such a way that there is no smooth extension to a neighbourhood of the
>    whole `U`?
> 3) If the reply to question 2 is positive, is it possible to find an example of a smooth
>    function having a continuous but not smooth extension to a neighbourhood of the whole `U`?

The top answer (the asker's own solution, quoted from the comments) says no to 1) and 2): the
union `W` of the sets `Ω_x` is open, hence paracompact, and gluing the local extensions `F_x` with
a (smooth) partition of unity on `W` subordinate to the cover `{Ω_x}` gives a (smooth) extension
of `f` to `W`. Question 3) is then void.

How it is read.
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`; the dimensions `n, m` are arbitrary (the phrase is it possible to
  find ranges over them too).
* A local continuous extension at `x ∈ U`: an open `Ω ∋ x` and `F : ℝⁿ → ℝᵐ` continuous on `Ω`
  with `F y = f y` for every `y ∈ U ∩ Ω` (values of `F` off `Ω` play no role). The smooth version
  (`IsSmooth`, the asker's definition) asks `F` to be `C^∞` on `Ω` (`ContDiffOn ℝ ∞`, i.e.
  infinitely differentiable, not analytic).
* An extension to a neighbourhood of `U`: an open `W ⊇ U` and `G` continuous (resp. `C^∞`) on
  `W` with `G = f` on `U`. Any neighbourhood of `U` contains an open one, so this loses nothing.
* Locally closed is Mathlib's `IsLocallyClosed` (intersection of an open and a closed set);
  `F_σ` is a countable union of closed sets.
* Question 1 is stated with its hypotheses on `U`. Questions 2 and 3 do not repeat them, so they
  are stated for an arbitrary `U ⊆ ℝⁿ` (this also covers the reading that keeps the hypotheses of
  question 1). Question 3 is read in the situation of a positive answer to question 2: a smooth `f`
  with no smooth extension to a neighbourhood of `U` but with a continuous one.
* `main` is the disjunction of the three existence claims (1, 2, 3 are possible), so its
  disproof answers all three questions in the negative.
-/

namespace OMA.S_mo_222647

open scoped ContDiff

/-- Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `U` is an `F_σ` set: a countable union of closed sets. -/
def IsFSigma {n : ℕ} (U : Set (E n)) : Prop :=
  ∃ C : ℕ → Set (E n), (∀ i, IsClosed (C i)) ∧ U = ⋃ i, C i

/-- Every point of `U` has a local continuous extension of `f`. -/
def HasLocalContExt {n m : ℕ} (U : Set (E n)) (f : U → E m) : Prop :=
  ∀ x ∈ U, ∃ Ω : Set (E n), IsOpen Ω ∧ x ∈ Ω ∧
    ∃ F : E n → E m, ContinuousOn F Ω ∧ ∀ y : U, (y : E n) ∈ Ω → F y = f y

/-- `f` extends to a continuous function on an open neighbourhood of `U`. -/
def HasNbhdContExt {n m : ℕ} (U : Set (E n)) (f : U → E m) : Prop :=
  ∃ W : Set (E n), IsOpen W ∧ U ⊆ W ∧
    ∃ G : E n → E m, ContinuousOn G W ∧ ∀ y : U, G y = f y

/-- The asker's definition of a smooth function on an arbitrary subset `U`: every point of `U`
has a local `C^∞` extension of `f`. -/
def IsSmooth {n m : ℕ} (U : Set (E n)) (f : U → E m) : Prop :=
  ∀ x ∈ U, ∃ Ω : Set (E n), IsOpen Ω ∧ x ∈ Ω ∧
    ∃ F : E n → E m, ContDiffOn ℝ ∞ F Ω ∧ ∀ y : U, (y : E n) ∈ Ω → F y = f y

/-- `f` extends to a `C^∞` function on an open neighbourhood of `U`. -/
def HasNbhdSmoothExt {n m : ℕ} (U : Set (E n)) (f : U → E m) : Prop :=
  ∃ W : Set (E n), IsOpen W ∧ U ⊆ W ∧
    ∃ G : E n → E m, ContDiffOn ℝ ∞ G W ∧ ∀ y : U, G y = f y

theorem main :
    (∃ (n m : ℕ) (U : Set (E n)) (f : U → E m), ¬ IsLocallyClosed U ∧ ¬ IsFSigma U ∧
      Continuous f ∧ HasLocalContExt U f ∧ ¬ HasNbhdContExt U f) ∨
    (∃ (n m : ℕ) (U : Set (E n)) (f : U → E m), IsSmooth U f ∧ ¬ HasNbhdSmoothExt U f) ∨
    (∃ (n m : ℕ) (U : Set (E n)) (f : U → E m),
      IsSmooth U f ∧ ¬ HasNbhdSmoothExt U f ∧ HasNbhdContExt U f) := by
  sorry

end OMA.S_mo_222647
