import Mathlib

/-!
# Order problem in nilpotent groups

Source: https://mathoverflow.net/questions/250435 (thibo, 21 September 2016)
Credit: @sobrien032

Question: “Let $G$ be a f.g. nilpotent group. I wanted to know if the order problem
(given $g \in G$, deciding if there exists $n$ s.t. $g^n=e$) is decidable in $G$?”

`main` states that the order problem is decidable in every finitely generated nilpotent group.

* An input element is given as a finite word in any fixed finite generating family and its
  inverses. A letter `(i, true)` denotes the generator `a i` and `(i, false)` denotes its
  inverse. Words are evaluated in list order, and the empty word represents the identity.
* The test is a total `Computable` Boolean function on the words of that family. Its existence
  is asserted for each fixed group and generating family, as in the decision problem in `G`.
* The exponent is a positive natural number. Equivalently, one may allow any nonzero integer
  exponent, since an inverse equals the identity exactly when the element does. This is the
  usual finite-order reading of the order problem.
* The remarks about the word and conjugacy problems give background to the question.
-/

namespace OMA.S_mo_250435

/-- Evaluate a word in the given generators and their inverses. -/
def evalWord {G : Type*} [Group G] {k : ℕ}
    (a : Fin k → G) (w : List (Fin k × Bool)) : G :=
  (w.map fun ib => if ib.2 then a ib.1 else (a ib.1)⁻¹).prod

/-- Finite order is algorithmically decidable on words in a fixed finitely generated nilpotent group. -/
theorem main :
    ∀ (G : Type*) [Group G] [Group.FG G] [Group.IsNilpotent G]
      (k : ℕ) (a : Fin k → G), Subgroup.closure (Set.range a) = ⊤ →
      ∃ test : List (Fin k × Bool) → Bool, Computable test ∧
        ∀ w, test w = true ↔ ∃ n : ℕ, 0 < n ∧ (evalWord a w) ^ n = 1 := by
  sorry

end OMA.S_mo_250435
