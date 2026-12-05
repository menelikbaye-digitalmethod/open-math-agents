import Mathlib

/-!
# Exact attainment of the price of stability in multicast games

Source: https://mathoverflow.net/questions/209709 (kakia, CC BY-SA)
Credit: @pq321

We address the strong conjecture's word "achieved" in the literal sense of
attainment by a finite instance. Strategies enumerate the simple source-to-sink
paths of each player by their edge sets. The reweighting theorem works for
arbitrary finite route families and preserves those families. The two-player
example is the undirected triangle with a common sink.
-/

namespace OMA.S_mo_209709

variable {n m : ℕ} {k : Fin n → ℕ}
abbrev Profile (k : Fin n → ℕ) := (i : Fin n) → Fin (k i)
abbrev Routes (k : Fin n → ℕ) (m : ℕ) := (i : Fin n) → Fin (k i) → Finset (Fin m)

def users (a : Routes k m) (p : Profile k) (e : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ e ∈ a i (p i))

def used (a : Routes k m) (p : Profile k) := Finset.univ.biUnion (fun i ↦ a i (p i))

noncomputable def bill (a : Routes k m) (w : Fin m → ℝ) (p : Profile k) (i : Fin n) :=
  ∑ e ∈ a i (p i), w e / (users a p e).card

noncomputable def social (a : Routes k m) (w : Fin m → ℝ) (p : Profile k) :=
  ∑ e ∈ used a p, w e

def Nash (a : Routes k m) (w : Fin m → ℝ) (p : Profile k) : Prop :=
  ∀ i b, bill a w p i ≤ bill a w (Function.update p i b) i

def BestRatio (a : Routes k m) (w : Fin m → ℝ) (r : ℝ) : Prop :=
  ∃ o p : Profile k, 0 < social a w o ∧
    (∀ q, social a w o ≤ social a w q) ∧ Nash a w p ∧
    (∀ q, Nash a w q → social a w p ≤ social a w q) ∧
    r = social a w p / social a w o

/-- Edge 0 and edge 1 lead directly to the sink. Edge 2 joins the sources. -/
def triangle : Routes (fun _ : Fin 2 ↦ 2) 3 := fun i b ↦
  if i = 0 then (if b = 0 then {0} else {2,1})
  else (if b = 0 then {1} else {2,0})

noncomputable def triangleCost (e : Fin 3) : ℝ := if e = 2 then 3/4 else 1

theorem main :
    BestRatio triangle triangleCost (8/7) ∧
    ∀ (n m : ℕ) (k : Fin n → ℕ) (a : Routes k m) (w : Fin m → ℝ) (r : ℝ),
      (∀ e, 0 ≤ w e) → BestRatio a w r → 1 < r →
      ∃ (v : Fin m → ℝ) (s : ℝ), (∀ e, w e ≤ v e) ∧ BestRatio a v s ∧ r < s ∧
        (∀ q, Nash a v q → Nash a w q) := by
  sorry

end OMA.S_mo_209709