import Mathlib

/-! # Sequential generation of any random graph
https://mathoverflow.net/questions/255860

We distinguish the simple-graph readout (discard the diagonal) from literal matrix equality. The driving noise can have a finite alphabet with an arbitrary law. The path law below uses fresh independent noise of the same law at each transition.
-/
namespace OMA.S_mo_255860

abbrev V (n : ℕ) := Fin (n+2)
abbrev Row (n : ℕ) := V n → ℝ

def initial (n : ℕ) : Row n := fun j => if j = 0 then 1 else 0

noncomputable def path {n : ℕ} {E : Type} (q : PMF E)
    (f : ℕ → Row n → E → Row n) : ℕ → PMF (List (Row n))
  | 0 => PMF.pure [initial n]
  | t+1 => (path q f t).bind fun l => q.map fun e => f t (l.headD (initial n)) e :: l

/-- Restore chronological row order from the reverse-chronological path. -/
def mat {n : ℕ} (l : List (Row n)) (i j : V n) : ℝ := (l.reverse[i.val]?.getD (initial n)) j

noncomputable def readGraph {n : ℕ} (l : List (Row n)) : SimpleGraph (V n) where
  Adj i j := i ≠ j ∧ (mat l i j + mat l j i)/2 = 1
  symm := ⟨by intro i j h; exact ⟨h.1.symm, by simpa [add_comm] using h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

theorem main : ∀ n : ℕ, ∀ p : PMF (SimpleGraph (V n)),
    (∃ (E : Type) (_ : Finite E) (q : PMF E) (f : ℕ → Row n → E → Row n),
      (path q f (n+1)).map readGraph = p) ∧
    (∀ (Z : V n → Row n), Z 0 = initial n → ∀ G : SimpleGraph (V n),
      ¬ ∀ i j, (Z i j + Z j i)/2 = @ite ℝ (G.Adj i j) (Classical.propDecidable _) 1 0) := by
  sorry

end OMA.S_mo_255860
