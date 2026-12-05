import FormalConjectures.Millennium.PvsNP

-- Credit: @NotoriousPyro

/-!
A streaming approach to the separation of P from NP via succinct truth tables.

A code of at most (n + 1)^4 bits describes a function of n Boolean inputs
through a fixed, polynomial-time evaluator. Recognition takes one pass over
the truth table in increasing binary address order, with polynomial-time
per-bit updates and polynomial-length state. The initializer receives n in unary.

The collapse-to-streaming implication follows the method of McKay, Murray and
Williams, Weak Lower Bounds on Resource-Bounded Compression Imply Strong
Separations of Complexity Classes, STOC 2019, Sections 4 and 5.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2

open ComplexityTheory

/-- Under polynomial-time decision for NP, uniform bounded witness search has
polynomial running time. The second input supplies the witness budget in unary.
An empty output signals failure and a leading true tags an actual witness. -/
def H1 : Prop :=
  (∀ L : DecisionProblem, L ∈ NP → IsPolyTime L) →
  ∀ R : (List Bool × List Bool) → Bool, IsPolyTime R →
      ∃ find : (List Bool × List Bool) → List Bool, IsPolyTime find ∧
        ∀ x budget : List Bool,
          (find (x, budget) = [] ↔ ¬ ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true) ∧
          (find (x, budget) ≠ [] → ∃ w : List Bool,
            w.length ≤ budget.length ∧ R (x, w) = true ∧ find (x, budget) = true :: w)

/-- A uniform bounded witness search routine gives one-pass recognition of
truth tables described by short codes. -/
def H2 : Prop :=
  (∀ R : (List Bool × List Bool) → Bool, IsPolyTime R →
      ∃ find : (List Bool × List Bool) → List Bool, IsPolyTime find ∧
        ∀ x budget : List Bool,
          (find (x, budget) = [] ↔ ¬ ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true) ∧
          (find (x, budget) ≠ [] → ∃ w : List Bool,
            w.length ≤ budget.length ∧ R (x, w) = true ∧ find (x, budget) = true :: w)) →
  ∀ eval : (List Bool × List Bool) → Bool, IsPolyTime eval →
  ∃ (init : List Bool → List Bool)
      (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool) (k : ℕ),
      IsPolyTime init ∧ IsPolyTime step ∧ IsPolyTime out ∧
    (∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
      (initialBits.foldl (fun s b => step (s, b)) (init (List.replicate n false))).length ≤
          (n + 1) ^ k + k) ∧
      ∀ (n : ℕ) (table : List Bool), table.length = 2 ^ n →
        (out (table.foldl (fun s b => step (s, b)) (init (List.replicate n false))) = true ↔
          ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
            ∀ addr : List Bool, addr.length = n →
              eval (code, addr) =
                (table[addr.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false)

/-- For some polynomial-time evaluator, recognizing the short-code truth tables
requires more than polynomial-size state or polynomial-time updates. -/
def H3 : Prop :=
  ∃ eval : (List Bool × List Bool) → Bool, IsPolyTime eval ∧ ¬ (
  ∃ (init : List Bool → List Bool)
      (step : (List Bool × Bool) → List Bool) (out : List Bool → Bool) (k : ℕ),
      IsPolyTime init ∧ IsPolyTime step ∧ IsPolyTime out ∧
    (∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
      (initialBits.foldl (fun s b => step (s, b)) (init (List.replicate n false))).length ≤
          (n + 1) ^ k + k) ∧
      ∀ (n : ℕ) (table : List Bool), table.length = 2 ^ n →
        (out (table.foldl (fun s b => step (s, b)) (init (List.replicate n false))) = true ↔
          ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
            ∀ addr : List Bool, addr.length = n →
              eval (code, addr) =
                (table[addr.foldl (fun j b => 2 * j + cond b 1 0) 0]?).getD false))

theorem main : H1 → H2 → H3 → type_of% @ComplexityTheory.P_ne_NP := by
  rintro search streaming ⟨eval, evalTime, impossible⟩ same
  have hp (L : DecisionProblem) (inNP : L ∈ NP) : IsPolyTime L := by
    change L ∈ P
    rw [same]
    exact inNP
  exact impossible (streaming (search hp) eval evalTime)

end OMA.R_ComplexityTheory_P_ne_NP_R2
