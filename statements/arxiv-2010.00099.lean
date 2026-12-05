import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
Vial, On the birational motive of hyper-Kähler varieties, Proposition 1.2.
Use split homogeneous coordinates after applying the additive functor.
The target coordinates of the k-th reduced diagonal in total degree i
are indexed by positive compositions of i into k + 1 degrees.
The next reduced diagonal is obtained by splitting a tensor factor.
Strictness is expressed by the equivalent co-generation condition of
Proposition 1.1, tested in each positive degree on the tensor of ones.
-/

namespace OMA.S_arxiv_2010_00099

open scoped BigOperators

abbrev Weights (k i : ℕ) :=
  {a : Fin (k + 1) → ℕ // (∀ j, 0 < a j) ∧ ∑ j, a j = i}

theorem main : ∀ {n : ℕ} (V : Fin (n + 1) → Type*)
    (D : (k : ℕ) → (i : Fin (n + 1)) → Weights k i.val → Type*)
    [∀ i, AddCommGroup (V i)] [∀ k i w, AddCommGroup (D k i w)]
    (δ : ∀ k i, V i →+ (∀ w, D k i w))
    (split : ∀ k i, (∀ w, D k i w) →+ (∀ w, D (k + 1) i w))
    (iterate : ∀ k i, δ (k + 1) i = (split k i).comp (δ k i)),
    let graded : ℕ → Set (∀ i, V i) :=
      fun k => {a | ∀ i, k < i.val → a i = 0}
    let coradical : ℕ → Set (∀ i, V i) :=
      fun k => {a | ∀ i, δ k i (a i) = 0}
    (∀ k, graded k ⊆ coradical k) ∧
      ((∀ i, 0 < i.val → Function.Injective (δ (i.val - 1) i)) →
        ∀ k, graded k = coradical k) := by
  sorry

end OMA.S_arxiv_2010_00099
