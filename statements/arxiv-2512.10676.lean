import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.SetTheory.Cardinal.NatCard

namespace OMA.S_arxiv_2512_10676

abbrev ForestVertex (k t : ℕ) := (Fin k × Fin 4) ⊕ (Fin t × Fin 2)
abbrev ForestEdge (k t : ℕ) := (Fin k × Fin 3) ⊕ Fin t
abbrev Coloring (n : ℕ) := Sym2 (Fin n) → Fin (n.choose 2 + 1)

def endpoints {k t : ℕ} : ForestEdge k t → ForestVertex k t × ForestVertex k t
  | .inl (i, j) => (.inl (i, j.castSucc), .inl (i, j.succ))
  | .inr i => (.inr (i, 0), .inr (i, 1))

def Retained {k t : ℕ} (S : Finset (Fin k)) : ForestEdge k t → Prop
  | .inl (i, j) => j ≠ 1 ∨ i ∉ S
  | .inr _ => True

def HasRainbow {n k t : ℕ} (c : Coloring n) (S : Finset (Fin k)) : Prop :=
  ∃ f : ForestVertex k t ↪ Fin n,
    let color : ForestEdge k t → Fin (n.choose 2 + 1) :=
      fun e => c s(f (endpoints e).1, f (endpoints e).2)
    ∀ e e' : ForestEdge k t, Retained S e → Retained S e' → e ≠ e' → color e ≠ color e'

noncomputable def usedColors {n : ℕ} (c : Coloring n) : ℕ :=
  Nat.card {a : Fin (n.choose 2 + 1) // ∃ u v : Fin n, u ≠ v ∧ c s(u, v) = a}

noncomputable def antiRamsey (n k t : ℕ) (S : Finset (Fin k)) : ℕ :=
  sSup {m | ∃ c : Coloring n, usedColors c = m ∧ ¬ HasRainbow (t := t) c S}

/-- The positive-t neutrality conjecture in the conclusion of
On Neutral Edge Sets in Anti-Ramsey Numbers. -/
theorem main :
    ∀ n k t : ℕ, 1 ≤ k → 1 ≤ t → 4 * k + 2 * t ≤ n →
      ∀ S : Finset (Fin k), antiRamsey n k t S = antiRamsey n k t ∅ := by
  sorry

end OMA.S_arxiv_2512_10676
