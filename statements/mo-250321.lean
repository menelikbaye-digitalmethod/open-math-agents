import Mathlib

/-! # Distribution of the k-core of a random graph
https://mathoverflow.net/questions/250321

ER closure question: conditional on its surviving labelled vertex set, does the
2-core of an ER graph itself have an ER law (possibly with a new parameter)?
Edges are unordered pairs encoded in increasing order.
-/
namespace OMA.S_mo_250321
abbrev V (n : ℕ) := Fin n
abbrev E (n : ℕ) := Finset (V n × V n)
def edges {n : ℕ} (S : Finset (V n)) : E n := (S ×ˢ S).filter fun e => e.1 < e.2
def induced {n : ℕ} (G : E n) (S : Finset (V n)) := G ∩ edges S
def viable {n : ℕ} (G : E n) (S : Finset (V n)) : Prop :=
  ∀ v ∈ S, 2 ≤ ((induced G S).filter fun e => e.1 = v ∨ e.2 = v).card
instance {n : ℕ} (G : E n) (S : Finset (V n)) : Decidable (viable G S) := by unfold viable; infer_instance
/-- Union of all induced vertex sets of minimum degree at least two. -/
def core {n : ℕ} (G : E n) : Finset (V n) := (Finset.univ.filter (viable G)).biUnion id
/-- ER atom on a fixed vertex set, for a legal edge set H. -/
def mass {n : ℕ} (p : ℝ) (S : Finset (V n)) (H : E n) := p ^ H.card * (1-p) ^ ((edges S).card - H.card)
def graphs (n : ℕ) := (edges (Finset.univ : Finset (V n))).powerset
def event {n : ℕ} (p : ℝ) (A : E n → Prop) [DecidablePred A] := ∑ G ∈ (graphs n).filter A, mass p Finset.univ G

theorem main : ∀ (n : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ S : Finset (V n),
  0 < event p (fun G => core G = S) → ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧
  ∀ H ∈ (edges S).powerset, event p (fun G => core G = S ∧ induced G S = H) =
    event p (fun G => core G = S) * mass q S H := by sorry
end OMA.S_mo_250321
