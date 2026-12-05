import Mathlib

/-!
# Forbidden quartets determine the maximal k-hulls

Source: https://mathoverflow.net/questions/231685

Tours of a symmetric weighted graph are read up to cyclic rotation and
reversal. The subsets on which all k-optimal tours agree are precisely the
independent sets of a hypergraph with four-element edges. To test a quartet,
ask whether the same chosen vertex can and cannot occur between the other
 two after starting the tour at the fourth vertex. Maximal compatible sets
are the maximal independent sets. Equal weights on four vertices give four
distinct maximal compatible triples.
-/

open scoped BigOperators

namespace OMA.S_mo_231685

abbrev Tour (n : ℕ) := Equiv.Perm (Fin (n + 1))

def tourEdges {n : ℕ} (T : Tour n) : Finset (Finset (Fin (n + 1))) :=
  Finset.univ.image fun i => { T.symm i, T.symm (i + 1) }

def tourWeight {n : ℕ} (w : Fin (n + 1) → Fin (n + 1) → ℝ) (T : Tour n) : ℝ :=
  ∑ i, w (T.symm i) (T.symm (i + 1))

def kOptimal {n : ℕ} (w : Fin (n + 1) → Fin (n + 1) → ℝ) (k : ℕ) (T : Tour n) : Prop :=
  ∀ U : Tour n, (tourEdges T \ tourEdges U).card ≤ k → tourWeight w T ≤ tourWeight w U

def rankAfter {n : ℕ} (T : Tour n) (anchor v : Fin (n + 1)) : Fin (n + 1) :=
  T v - T anchor

def between {α β : Type*} [LT β] (r : α → β) (u v w : α) : Prop :=
  (r u < r v ∧ r v < r w) ∨ (r w < r v ∧ r v < r u)

def sameOrder {α β γ : Type*} [LT β] [LT γ] (s : Finset α) (r : α → β) (q : α → γ) : Prop :=
  (∀ u ∈ s, ∀ v ∈ s, r u < r v ↔ q u < q v) ∨
    ∀ u ∈ s, ∀ v ∈ s, r u < r v ↔ q v < q u

def compatible {n : ℕ} (ok : Tour n → Prop) (s : Finset (Fin (n + 1))) : Prop :=
  ∀ T, ok T → ∀ U, ok U → ∀ a ∈ s,
    sameOrder (s.erase a) (rankAfter T a) (rankAfter U a)

def maximalCompatible {n : ℕ} (ok : Tour n → Prop) (s : Finset (Fin (n + 1))) : Prop :=
  compatible ok s ∧ ∀ t, s ⊆ t → compatible ok t → t = s

def oppositeAnswers {n : ℕ} (ok : Tour n → Prop) (a u v w : Fin (n + 1)) : Prop :=
  (∃ T, ok T ∧ between (rankAfter T a) u v w) ∧
  (∃ U, ok U ∧ ¬ between (rankAfter U a) u v w)

abbrev Query (n : ℕ) := Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)

def quartet {n : ℕ} (Q : Query n) : Finset (Fin (n + 1)) :=
  {Q.1, Q.2.1, Q.2.2.1, Q.2.2.2}

noncomputable def forbiddenQuartets {n : ℕ} (ok : Tour n → Prop) : Finset (Finset (Fin (n + 1))) := by
  classical
  exact ((Finset.univ : Finset (Query n)).filter fun Q =>
    (quartet Q).card = 4 ∧ oppositeAnswers ok Q.1 Q.2.1 Q.2.2.1 Q.2.2.2).image quartet

def independent {n : ℕ} (bad : Finset (Finset (Fin (n + 1)))) (s : Finset (Fin (n + 1))) : Prop :=
  ∀ Q ∈ bad, ¬ Q ⊆ s

theorem main :
    (∀ (n : ℕ) (ok : Tour n → Prop),
      (∀ s, compatible ok s ↔ independent (forbiddenQuartets ok) s) ∧
      (∀ s, maximalCompatible ok s ↔ independent (forbiddenQuartets ok) s ∧
        ∀ t, s ⊆ t → independent (forbiddenQuartets ok) t → t = s)) ∧
    (∀ (k : ℕ) (s : Finset (Fin 4)),
      maximalCompatible (kOptimal (fun _ _ => (0 : ℝ)) k) s ↔ s.card = 3) := by
  sorry

end OMA.S_mo_231685
