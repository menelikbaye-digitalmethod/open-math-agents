import Mathlib

/-! Source: https://mathoverflow.net/questions/350082 -/

namespace OMA.S_mo_350082

/-- A closed tour with the initial vertex omitted from the interior list. -/
def IsTour {V W : Type*} [AddMonoid W] (G : SimpleGraph V) (w : V → V → W)
    (s : V) (target : W) (l : List V) : Prop :=
  2 ≤ l.length ∧ (s :: l).Nodup ∧
    (∀ p ∈ (s :: l).zip (l ++ [s]), G.Adj p.1 p.2) ∧
    (((s :: l).zip (l ++ [s])).map (fun p => w p.1 p.2)).sum = target

instance {V W : Type*} [DecidableEq V] [AddMonoid W] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → W) (s : V) (target : W) (l : List V) :
    Decidable (IsTour G w s target l) := by
  unfold IsTour
  infer_instance

/-- Enumerate all vertex lists of the given length. -/
def candidates (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => (candidates n k).flatMap fun l => (List.finRange n).map (· :: l)

/-- Enumerating ordered subsets finds exactly the simple tours of prescribed weight through a fixed vertex. -/
theorem main : ∀ {W : Type*} [AddMonoid W] [DecidableEq W] (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → Fin n → W) (s : Fin n) (target : W),
    let tours := ((List.range n).flatMap (candidates n)).filter
      (fun l => decide (IsTour G w s target l))
    ∀ l, l ∈ tours ↔ IsTour G w s target l := by sorry

end OMA.S_mo_350082
