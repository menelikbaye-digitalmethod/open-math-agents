import Mathlib

/-! # A bi-modal logic related to determinacy
https://mathoverflow.net/questions/296195 -/
namespace OMA.S_mo_296195

abbrev Play := ℕ → ℕ
abbrev Rule := List ℕ → Set ℕ

def turn (n : ℕ) : Bool := decide (n % 2 = 1)
def hist (x : Play) (n : ℕ) : List ℕ := List.ofFn fun k : Fin n => x k

def Allowed (i : Bool) (r : Rule) : Set Play :=
  {x | ∀ n, turn n = i → x n ∈ r (hist x n)}

/-- A pruned quasistrategy, presented by its set of branches. At the other
player's turns all moves are allowed, and at one's own turns at least one is. -/
def Quasi (i : Bool) := {s : Set Play //
  ∃ r : Rule, (∀ h, (r h).Nonempty) ∧ s = Allowed i r}

abbrev World := Quasi false × Quasi true

def Refines (i : Bool) (q r : World) : Prop :=
  if i then r.1 = q.1 ∧ r.2.val ⊆ q.2.val
  else r.1.val ⊆ q.1.val ∧ r.2 = q.2

inductive Formula where
  | win | lose | bot
  | imp (a b : Formula)
  | box (i : Bool) (a : Formula)

def Holds (W L : World → Prop) : Formula → World → Prop
  | .win, q => W q
  | .lose, q => L q
  | .bot, _ => False
  | .imp a b, q => Holds W L a q → Holds W L b q
  | .box i a, q => ∀ r, Refines i q r → Holds W L a r

def Outcomes (q : World) : Set Play := q.1.val ∩ q.2.val

def Wins (G : Set Play) (q : World) : Prop := Outcomes q ⊆ G

def Loses (G : Set Play) (q : World) : Prop := Outcomes q ⊆ Gᶜ

def GameValuation (W L : World → Prop) : Prop :=
  ∃ G : Set Play, ∀ q, (W q ↔ Wins G q) ∧ (L q ↔ Loses G q)

/-- Even a possibly infinite bimodal theory cannot characterize exactly the
payoff-induced valuations on the quasistrategy frame. More strongly, a
non-payoff valuation and a payoff valuation have the same valid formulas. -/
theorem main : ∃ (G : Set Play) (W L : World → Prop),
    ¬ GameValuation W L ∧
      ∀ a : Formula, (∀ q, Holds W L a q) ↔ (∀ q, Holds (Wins G) (Loses G) a q) := by sorry
end OMA.S_mo_296195
