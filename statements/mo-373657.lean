import Mathlib

/-!
# Binary law on pairs of finite unions of segments

Source: https://mathoverflow.net/questions/373657
Credit: @chalu72

The question (posed by pi66): let `U` be the set of all nonempty subsets of `[0, 1]` that are a
union of finitely many closed intervals (where an interval that is a single point does not count
as an interval). Does there exist a function `f : U × U → U` such that for any `A, B ∈ U`:

* (a) `f(A, B) = f(B, A)`;
* (b) `f(A, B)` has length (i.e. Lebesgue measure) less than `0.0001`;
* (c) `f(A, B) ∩ A` has positive length;
* (d) the length of `f(X, B) ∩ A` is maximized at `X = A`?

`main` is the affirmative answer.

Reading of the source:
* `f` is given as a function on all pairs of sets of reals; only its values on `U × U` matter, and
  they are required to lie in `U`;
* (d) says that `|f(X, B) ∩ A| ≤ |f(A, B) ∩ A|` for every `X ∈ U`.

The page has no answer and no comment. The asker guesses that the answer is no.
-/

namespace OMA.S_mo_373657

open MeasureTheory

/-- `S` is a nonempty union of finitely many closed intervals of positive length contained in
`[0, 1]`. -/
def InU (S : Set ℝ) : Prop :=
  ∃ (n : ℕ) (a b : Fin n → ℝ), 0 < n ∧ (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ 1) ∧
    S = ⋃ i, Set.Icc (a i) (b i)

theorem main :
    ∃ f : Set ℝ → Set ℝ → Set ℝ,
      (∀ A B, InU A → InU B → InU (f A B)) ∧
      ∀ A B, InU A → InU B →
        f A B = f B A ∧
        volume (f A B) < ENNReal.ofReal 0.0001 ∧
        0 < volume (f A B ∩ A) ∧
        ∀ X, InU X → volume (f X B ∩ A) ≤ volume (f A B ∩ A) := by
  sorry

end OMA.S_mo_373657
