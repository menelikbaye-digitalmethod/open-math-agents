import Mathlib
/-! # Gurevich's entropy and topological entropy in a countable Markov shift
https://mathoverflow.net/questions/355996

Use Bowen-Dinaburg entropy on compact subsets for the usual prefix metric.
The prefix count at length n computes separated growth (changing a fixed
cylinder scale only adds a fixed offset to n). For a reducible graph take
the supremum of the rooted periodic growth rates. Entropies are represented
by their upper bounds on exponential growth bases, before taking logarithms.
-/
namespace OMA.S_mo_355996
abbrev V := ℕ × Bool
abbrev Graph := V → V → Prop
def Paths (G : Graph) : Set (ℕ → V) := {x | ∀ i, G (x i) (x (i+1))}
def Period (G : Graph) (v : V) (n : ℕ) := {x : ℕ → V // x ∈ Paths G ∧ x 0 = v ∧ ∀ i, x (i+n) = x i}
def Words (K : Set (ℕ → V)) (n : ℕ) := {w : Fin n → V // ∃ x ∈ K, ∀ i : Fin n, x i.val = w i}
def Bound (C : ℕ → ℕ∞) (r : ENNReal) := ∀ s : ENNReal, r < s → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (C n).toENNReal ≤ s ^ n
def GBound (G : Graph) (r : ENNReal) := ∀ v, Bound (fun n => ENat.card (Period G v n)) r
def TBound (G : Graph) (r : ENNReal) := ∀ K ⊆ Paths G, IsCompact K → Bound (fun n => ENat.card (Words K n)) r
theorem main : ∃ G : Graph, (∀ v, G v v) ∧ GBound G 1 ∧ ¬ TBound G 1 := by sorry
end OMA.S_mo_355996
