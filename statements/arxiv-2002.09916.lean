import Mathlib

namespace OMA.S_arxiv_2002_09916

/-- Numerator and denominator minus one of a nonnegative rational input. -/
abbrev Amount := ℕ × ℕ

noncomputable def val (a : Amount) : NNReal := (a.1 : NNReal) / (a.2 + 1 : NNReal)

structure Costs where
  items : ℕ
  suppliers : ℕ
  setup : Fin (suppliers + 1) → Amount
  price : Fin (items + 1) → Fin (suppliers + 1) → Amount
  budget : Amount

abbrev Item (c : Costs) := Fin (c.items + 1)
abbrev Supplier (c : Costs) := Fin (c.suppliers + 1)

def facilityYes (c : Costs) : Prop :=
  ∃ (s : Finset (Supplier c)) (a : Item c → Supplier c), (∀ i, a i ∈ s) ∧
    (∑ j ∈ s, val (c.setup j)) + (∑ i, val (c.price i (a i))) ≤ val c.budget

/-- A numeric table can be given explicitly or by a constant entry. -/
inductive Table (α : Type) where
  | uniform (entry : Amount)
  | dense (entries : α → Amount)

def Table.get {α} : Table α → α → Amount
  | .uniform v, _ => v
  | .dense f, i => f i

structure Lot where
  costs : Costs
  extraPeriods : ℕ
  holding : Table (Item costs)
  demand : Table (Fin (extraPeriods + 1) × Item costs)

abbrev Period (l : Lot) := Fin (l.extraPeriods + 1)

def lotYes (l : Lot) : Prop :=
  ∃ (s : Period l → Finset (Supplier l.costs))
    (x : Period l → Item l.costs → Supplier l.costs → NNReal)
    (stock : Period l → Item l.costs → NNReal),
    (∀ t i j, j ∉ s t → x t i j = 0) ∧
    (∀ t i, (∑ u ∈ Finset.Iic t, ∑ j, x u i j) =
      (∑ u ∈ Finset.Iic t, val (l.demand.get (u,i))) + stock t i) ∧
    (∀ i, stock (Fin.last l.extraPeriods) i = 0) ∧
    (∑ t, ((∑ j ∈ s t, val (l.costs.setup j)) +
      ∑ i, ((∑ j, val (l.costs.price i j) * x t i j) +
        val (l.holding.get i) * stock t i))) ≤ val l.costs.budget

def frame (w : List Bool) := List.replicate w.length true ++ false :: w
def encAmount (a : Amount) := frame a.1.bits ++ frame a.2.bits

def encCosts (c : Costs) : List Bool :=
  frame c.items.bits ++ frame c.suppliers.bits ++ encAmount c.budget ++
  (List.ofFn fun j => encAmount (c.setup j)).flatten ++
  (List.ofFn fun i => (List.ofFn fun j => encAmount (c.price i j)).flatten).flatten

def encTable {α} (indices : List α) : Table α → List Bool
  | .uniform a => false :: encAmount a
  | .dense f => true :: frame (indices.flatMap fun i => encAmount (f i))

def encLot (l : Lot) : List Bool :=
  List.replicate l.extraPeriods true ++ [false] ++
  encTable (List.finRange (l.costs.items+1)) l.holding ++
  encTable ((List.finRange (l.extraPeriods+1)).flatMap fun t =>
    (List.finRange (l.costs.items+1)).map (fun i => (t,i))) l.demand ++ encCosts l.costs

/-- Polynomial-time many-one hardness with the NP-complete facility-location decision problem
as the complete source language. -/
theorem main : ∃ f : Costs → Lot, Nonempty (Turing.TM2ComputableInPolyTime encCosts encLot f) ∧
    ∀ c, facilityYes c ↔ lotYes (f c) := by sorry

end OMA.S_arxiv_2002_09916
