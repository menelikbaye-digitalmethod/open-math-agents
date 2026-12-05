import FormalConjectures.ErdosProblems.«501»

namespace OMA.R_Erdos501_erdos_501_R1

/--
Reduces Erdős Problem 501 (infinite independent sets for arbitrary bounded sets `A x ⊆ ℝ` of
Lebesgue outer measure `< 1`) via outer regularity of Lebesgue measure to bounded OPEN sets
`U x ⊆ Set.Ioo (-R x) (R x)` of Lebesgue measure `< 1` with injective sequence witness `f : ℕ → ℝ`.
-/
def H1 : Prop :=
  (∀ (U : ℝ → Set ℝ) (R : ℝ → ℝ),
    (∀ x, IsOpen (U x)) →
    (∀ x, U x ⊆ Set.Ioo (-R x) (R x)) →
    (∀ x, MeasureTheory.volume (U x) < 1) →
    ∃ f : ℕ → ℝ, Function.Injective f ∧ ∀ i j : ℕ, i ≠ j → f i ∉ U (f j)) →
  ∀ (A : ℝ → Set ℝ),
    (∀ x, Bornology.IsBounded (A x)) →
    (∀ x, MeasureTheory.volume.toOuterMeasure (A x) < 1) →
    ∃ X : Set ℝ, X.Infinite ∧ X.Pairwise (fun x y => x ∉ A y)

def H2 : Prop :=
  ∀ (U : ℝ → Set ℝ) (R : ℝ → ℝ),
    (∀ x, IsOpen (U x)) →
    (∀ x, U x ⊆ Set.Ioo (-R x) (R x)) →
    (∀ x, MeasureTheory.volume (U x) < 1) →
    ∃ f : ℕ → ℝ, Function.Injective f ∧ ∀ i j : ℕ, i ≠ j → f i ∉ U (f j)

theorem main : H1 → H2 → type_of% @Erdos501.erdos_501 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos501_erdos_501_R1
