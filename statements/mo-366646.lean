import Mathlib

/-!
# Can an inspector always use the larger current defect probability?

Source: https://mathoverflow.net/questions/366646/optimal-rule-for-multiple-stopping-times-for-defect-finding
Credit: @GlobalARB

The initial numbers of gadgets and defects of both colors are known. Their arrival order
is uniform without replacement. At each arrival the inspector knows the color, and learns
the defect status only by spending one of the available inspections. The payoff counts
only defects actually detected by the device, as clarified in the edit to the question.

The conjectured policy inspects if the current defect probability is at least the other
color's defect probability, or if there are no more gadgets of the other color. A policy
may use the entire observation history. The evaluator enforces the inspection budget.
-/
namespace OMA.S_mo_366646

inductive Color where
  | black
  | white
  deriving DecidableEq

def Color.other : Color → Color
  | .black => .white
  | .white => .black

/-- Hidden counts of the four sorts of remaining gadgets. -/
structure Stock where
  blackDef : ℕ
  blackGood : ℕ
  whiteDef : ℕ
  whiteGood : ℕ

def Stock.defects (s : Stock) : Color → ℕ
  | .black => s.blackDef
  | .white => s.whiteDef

def Stock.goods (s : Stock) : Color → ℕ
  | .black => s.blackGood
  | .white => s.whiteGood

def Stock.count (s : Stock) (c : Color) : ℕ := s.defects c + s.goods c

def Stock.total (s : Stock) : ℕ := s.count .black + s.count .white

def Stock.remove (s : Stock) : Color → Bool → Stock
  | .black, true => {s with blackDef := s.blackDef - 1}
  | .black, false => {s with blackGood := s.blackGood - 1}
  | .white, true => {s with whiteDef := s.whiteDef - 1}
  | .white, false => {s with whiteGood := s.whiteGood - 1}

/-- A passed gadget reports its color and no test result. A used test reports a Bool
with true meaning that the device detected a defect. Histories are most recent first. -/
structure Observation where
  color : Color
  result : Option Bool

abbrev Policy := List Observation → Color → Bool

/-- One conditional-expectation step for a possible next gadget, before division
by the number still on the line. The coefficient is its multiplicity in that line. -/
def branch (π : Policy) (rest : Stock → ℕ → List Observation → ℚ)
    (s : Stock) (budget : ℕ) (h : List Observation) (c : Color) (bad : Bool) : ℚ :=
  let m := if bad then s.defects c else s.goods c
  if m = 0 then 0 else
    let next := s.remove c bad
    if π h c then
      (m : ℚ) * ((if bad then 1 else 0) + rest next (budget - 1) (⟨c, some bad⟩ :: h))
    else
      (m : ℚ) * rest next budget (⟨c, none⟩ :: h)

/-- Repeated uniform draws of one of the remaining gadgets. The extra natural
argument is initialized to the population size and decreases at every draw. -/
def run (π : Policy) : ℕ → Stock → ℕ → List Observation → ℚ
  | 0, _, _, _ => 0
  | _+1, _, 0, _ => 0
  | k+1, s, b+1, h =>
      (branch π (run π k) s (b+1) h .black true +
       branch π (run π k) s (b+1) h .black false +
       branch π (run π k) s (b+1) h .white true +
       branch π (run π k) s (b+1) h .white false) / (s.total : ℚ)

def expected (π : Policy) (initial : Stock) (budget : ℕ) : ℚ :=
  run π initial.total initial budget []

/-- Exchangeability gives the posterior from all gadgets of that color whose
status has never been observed, including those that passed without inspection. -/
def defectChance (initial : Stock) (h : List Observation) (c : Color) : ℚ :=
  let tested := h.countP (fun o => o.color == c && o.result.isSome)
  let found := h.countP (fun o => o.color == c && o.result == some true)
  ((initial.defects c - found : ℕ) : ℚ) / (initial.count c - tested : ℕ)

def remaining (initial : Stock) (h : List Observation) (c : Color) : ℕ :=
  initial.count c - h.countP (fun o => o.color == c)

def greedy (initial : Stock) : Policy := fun h c =>
  decide (remaining initial h c.other = 0 ∨ defectChance initial h c.other ≤ defectChance initial h c)

theorem main :
    ∀ (initial : Stock) (budget : ℕ) (π : Policy),
      expected π initial budget ≤ expected (greedy initial) initial budget := by
  sorry

end OMA.S_mo_366646
