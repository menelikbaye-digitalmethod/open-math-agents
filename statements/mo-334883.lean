import Mathlib

/-!
# Weighted unrestricted Golomb rulers

Source: https://mathoverflow.net/questions/334883
Credit: @romechenko

The weights are −1, 1^ℓ, …, t^ℓ. Consecutive positions in a placement must
use different mark indices. The span is the length of the smallest integer
interval containing the marks. The optimization asks for at least d distinct
sums and requires every admissible placement to give a different sum.
-/

namespace OMA.S_mo_334883

abbrev Placement (t m : ℕ) :=
  {f : Fin (t + 1) → Fin m //
    ∀ i j : Fin (t + 1), j.val = i.val + 1 → f i ≠ f j}

def weight (t ℓ : ℕ) (i : Fin (t + 1)) : ℤ :=
  if i.val = 0 then -1 else (i.val : ℤ) ^ ℓ

/-- The total weight assigned to each mark by a placement. -/
def profile {t m : ℕ} (ℓ : ℕ) (f : Placement t m) (j : Fin m) : ℤ :=
  ∑ i : Fin (t + 1), if f.val i = j then weight t ℓ i else 0

def weightedSum {t m : ℕ} (ℓ : ℕ) (a : Fin m → ℤ) (f : Placement t m) : ℤ :=
  ∑ i : Fin (t + 1), weight t ℓ i * a (f.val i)

def IsRuler {t m : ℕ} (ℓ : ℕ) (a : Fin m → ℤ) : Prop :=
  Monotone a ∧ Function.Injective (weightedSum (t := t) ℓ a)

def placementCount (t m : ℕ) : ℕ :=
  m * (m - 1) ^ t

def LeastMarkCount (t d m : ℕ) : Prop :=
  0 < m ∧ d ≤ placementCount t m ∧
    ∀ q : ℕ, 0 < q → d ≤ placementCount t q → m ≤ q

/-- By translating the marks, a ruler of span at most s can be put in [0,s]. -/
def HasRulerInSpan (t ℓ m s : ℕ) : Prop :=
  ∃ a : Fin m → Fin (s + 1),
    IsRuler (t := t) ℓ (fun i => (a i).val)

def separatingBase (t ℓ : ℕ) : ℕ :=
  2 * (∑ i : Fin (t + 1), (weight t ℓ i).natAbs) + 2

/-- Profile collisions give an exact feasibility test. In the feasible case
the least number of marks also attains the minimum possible span, which can
be found by finite search up to the positional-base bound. -/
theorem main :
    ∀ t ℓ d : ℕ, 0 < ℓ →
      (∀ m : ℕ, Nat.card (Placement t m) = placementCount t m) ∧
      ∃ m : ℕ, LeastMarkCount t d m ∧
        ((∃ (q : ℕ) (a : Fin q → ℤ),
            0 < q ∧ d ≤ placementCount t q ∧ IsRuler (t := t) ℓ a) ↔
          Function.Injective (profile (t := t) (m := m) ℓ)) ∧
        (Function.Injective (profile (t := t) (m := m) ℓ) →
          ∃ s : ℕ, s ≤ separatingBase t ℓ ^ (m - 1) - 1 ∧ HasRulerInSpan t ℓ m s ∧
            ∀ q s' : ℕ, 0 < q → d ≤ placementCount t q →
              HasRulerInSpan t ℓ q s' → s ≤ s') := by
  sorry

end OMA.S_mo_334883
