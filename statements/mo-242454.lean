import Mathlib

open scoped BigOperators

namespace OMA.S_mo_242454

abbrev Bins (m g : ℕ) := Fin m → Option (Fin g)

def occupied {m g : ℕ} (b : Bins m g) : Finset (Fin m) :=
  Finset.univ.filter fun i => b i ≠ none

def sameColor {m g : ℕ} (b : Bins m g) (c : Fin g) : Finset (Fin m) :=
  Finset.univ.filter fun i => b i = some c

def newBins {m g : ℕ} (b : Bins m g) (d : Finset (Fin m)) : Finset (Fin m) :=
  d.filter fun i => b i = none

/-- An independent draw is a uniformly chosen k-element subset of bins. -/
def draws (m k : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.powersetCard k

def advance {m g : ℕ} (b : Bins m g) (c : Fin g)
    (d : Finset (Fin m)) : Option (Bins m g) :=
  if d ⊆ Finset.univ \ sameColor b c then
    if h : (newBins b d).Nonempty then
      some (Function.update b ((newBins b d).min' h) (some c))
    else none
  else some b

/-- Count all histories with an insertion failure, allowing arbitrary draws after the first failure. -/
def badHistories {m g : ℕ} (k : ℕ) : Bins m g → List (Fin g) → ℕ
  | _, [] => 0
  | b, c :: cs =>
    ∑ d ∈ draws m k, match advance b c d with
      | none => (m.choose k) ^ cs.length
      | some b' => badHistories k b' cs

/-- The same count computed using only the number of occupied bins and their color counts. -/
def recurrence (m k : ℕ) {g : ℕ} : ℕ → (Fin g → ℕ) → List (Fin g) → ℕ
  | _, _, [] => 0
  | used, count, c :: cs =>
    let total := m.choose k
    let misses := (m - count c).choose k
    let fails := (used - count c).choose k
    fails * total ^ cs.length +
      (total - misses) * recurrence m k used count cs +
      (misses - fails) * recurrence m k (used + 1) (Function.update count c (count c + 1)) cs

noncomputable def failureProbability {m g : ℕ} (k : ℕ) (b : Bins m g)
    (cs : List (Fin g)) : ℝ :=
  (badHistories k b cs : ℝ) / ((m.choose k : ℕ) : ℝ) ^ cs.length

/-- The recurrence computes the exact probability for each color sequence. The displayed binomial
ratio is a sufficient failure bound independent of the order or the color frequencies. -/
theorem main :
    (∀ m k g (b : Bins m g) (cs : List (Fin g)),
      badHistories k b cs =
        recurrence m k (occupied b).card (fun c => (sameColor b c).card) cs) ∧
    (∀ m k g (cs : List (Fin g)), k ≤ m →
      failureProbability (m := m) k (fun _ => none) cs ≤
        (cs.length.choose (k + 1) : ℝ) / (m.choose k : ℝ)) := by
  sorry

end OMA.S_mo_242454
