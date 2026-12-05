import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Group
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factors
import Mathlib.Data.List.OfFn

/-!
# Partial uniformity by shuffling small subdecks

Source: https://mathoverflow.net/questions/36071 (Benoît Kloeckner, CC BY-SA).
Credit: @davidNbreslauer.

A card and its position carry labels in `Fin M`. Distinct ordered input cards must go to
each ordered tuple of distinct output positions with equal probability. Random subdeck
shuffles are independent. Free deterministic cuts and reassemblies include every fixed
position permutation, by cutting to singletons. Schedules are written in reverse time.

The integer histogram records equally likely complete outcomes with their multiplicities.
The finite recurrence enumerates distinct histograms reachable at a prescribed cost.
Its maximal rank eventually equals the requested unrestricted maximum. For every
attainable rank its first success gives the minimum number of charged shuffles.
No effective stabilization budget is asserted for general deck sizes.
-/


namespace OMA.S_mo_36071

abbrev Deck (M : ℕ) := Equiv.Perm (Fin M)
abbrev Histogram (M : ℕ) := Deck M → ℕ

def start (M : ℕ) : Histogram M := fun σ => if σ = 1 then 1 else 0

/-- Count one equally likely outcome for each allowed permutation on the chosen slots. -/
def advance {M : ℕ} (s : Finset (Fin M)) (q : Histogram M) : Histogram M :=
  fun g => ∑ h ∈ permsOfFinset s, q (h⁻¹ * g)

def law {M : ℕ} : List (Finset (Fin M)) → Histogram M
  | [] => start M
  | s :: ss => advance s (law ss)

def legal {M : ℕ} (n : ℕ) (ss : List (Finset (Fin M))) : Prop :=
  ∀ s ∈ ss, s.card ≤ n

def mass {M : ℕ} (q : Histogram M) : ℕ := ∑ g, q g

def fiber {M r : ℕ} (q : Histogram M) (a b : Fin r → Fin M) : ℕ :=
  ∑ g, if ∀ i, g (a i) = b i then q g else 0

def balanced {M : ℕ} (r : ℕ) (q : Histogram M) : Prop :=
  ∀ a b : Fin r → Fin M, (∀ i j, a i = a j → i = j) →
    (∀ i j, b i = b j → i = j) → M.descFactorial r * fiber q a b = mass q

instance {M r : ℕ} (q : Histogram M) : Decidable (balanced r q) := by
  unfold balanced
  infer_instance

def reachable (M n : ℕ) : ℕ → Finset (Histogram M)
  | 0 => {start M}
  | k+1 => (reachable M n k).biUnion fun q =>
      ((Finset.univ : Finset (Fin M)).powerset.filter fun s => s.card ≤ n).image
        (fun s => advance s q)

def test (M n r k : ℕ) : Bool :=
  decide (∃ q ∈ reachable M n k, balanced r q)

def bestRank (M n k : ℕ) : ℕ :=
  ((Finset.range (M+1)).filter fun r => test M n r k).sup id

def costAtMost (M n r k : ℕ) : Option ℕ :=
  let ts := (Finset.range (k+1)).filter fun t => test M n r t
  if h : ts.Nonempty then some (ts.min' h) else none

/-- A fixed move includes every deterministic cut and reassembly: one may cut into singletons. -/
inductive Move (M : ℕ) where
  | fixed (u : Deck M)
  | shuffle (slots : Finset (Fin M))

def translate {M : ℕ} (u : Deck M) (q : Histogram M) : Histogram M :=
  fun g => q (u⁻¹ * g)

def run {M : ℕ} : List (Move M) → Histogram M
  | [] => start M
  | .fixed u :: xs => translate u (run xs)
  | .shuffle s :: xs => advance s (run xs)

def charges {M : ℕ} : List (Move M) → List (Finset (Fin M))
  | [] => []
  | .fixed _ :: xs => charges xs
  | .shuffle s :: xs => s :: charges xs

def attainable (M n r : ℕ) : Prop :=
  ∃ ss : List (Finset (Fin M)), legal n ss ∧ balanced r (law ss)

end OMA.S_mo_36071

namespace OMA.S_mo_36071

theorem main :
    (∀ M n r k, test M n r k = true ↔
      ∃ ops : List (Move M), (charges ops).length ≤ k ∧ legal n (charges ops) ∧
        balanced r (run ops)) ∧
    (∀ M n, ∃ K, ∀ k ≥ K,
      IsGreatest {r | r ≤ M ∧ attainable M n r} (bestRank M n k)) ∧
    (∀ M n r, attainable M n r → ∃ t,
      (∀ k, t ≤ k → costAtMost M n r k = some t) ∧
      IsLeast {l | ∃ ss : List (Finset (Fin M)),
        ss.length = l ∧ legal n ss ∧ balanced r (law ss)} t) ∧
    (∀ M n r p, r ≤ M → attainable M n r → p.Prime → p ∣ M.descFactorial r → p ≤ n) ∧
    (∀ M n p, p.Prime → n < p → p ∣ M →
      IsGreatest {r | r ≤ M ∧ attainable M n r} 0) ∧
    (∀ M (a : Fin M) (q : Histogram M) (v : ℕ),
      (∀ x : Fin M, (∑ f : Deck M, if f x = a then q f else 0) = v) →
        balanced M (advance (Finset.univ.erase a) q)) ∧
    (∀ M n, 0 < M → (attainable M n 1 ↔ ∀ p, p.Prime → p ∣ M → p ≤ n)) ∧
    (∀ a b n, 0 < a → 0 < b → a ≤ n → b ≤ n → test (a*b) n 1 (a+b) = true) ∧
    costAtMost 4 3 4 4 = some 4 := by
  sorry

end OMA.S_mo_36071
