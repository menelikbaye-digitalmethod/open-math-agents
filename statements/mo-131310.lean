import Mathlib

/-!
# Local edge connectivity of two fixed vertices in a random graph

Source: https://mathoverflow.net/questions/131310
Credit: @strickvl

There are m+2 vertices; the two fixed terminals are 0 and 1. Each unordered
pair is independently present with probability p. Diagonal pairs have no
effect because fromEdgeSet constructs a loopless simple graph. The event
requires an actual cut of the smaller terminal degree, optimality against all
deletions, and relative error less than epsilon around the mean parameter np.
-/

namespace OMA.S_mo_131310

namespace BondTransfer
noncomputable section
variable {E : Type*} [Fintype E]

def weight (p : ℝ) (D : Finset E) : ℝ := by
  classical exact ∏ e, if e ∈ D then p else 1-p

def prob (p : ℝ) (G : Finset E → Prop) : ℝ := by
  classical exact ∑ D, if G D then weight p D else 0
end
end BondTransfer

namespace TerminalCut


abbrev V (n : ℕ) := Fin n

abbrev E (n : ℕ) := Sym2 (V n)
end TerminalCut

namespace TerminalModel
open Finset SimpleGraph TerminalCut
open scoped Classical

noncomputable def graph {n : ℕ} (P : Finset (E n)) : SimpleGraph (V n) := fromEdgeSet (↑P)

def «exact» {n : ℕ} (G : SimpleGraph (V n)) (s t : V n) : Prop :=
  ∀ D : Finset (E n), ¬ (G.deleteEdges (↑D)).Reachable s t → min (G.degree s) (G.degree t) ≤ D.card
end TerminalModel

namespace CutFinite
open TerminalModel TerminalCut
open scoped Classical

def success {n : ℕ} (s t : V n) (ε l : ℝ) (D : Finset (E n)) : Prop :=
  TerminalModel.exact (graph D) s t ∧
  (∃ F : Finset (E n), F ⊆ (graph D).edgeFinset ∧ F.card = min ((graph D).degree s) ((graph D).degree t) ∧
    ¬((graph D).deleteEdges (↑F)).Reachable s t) ∧
  |((min ((graph D).degree s) ((graph D).degree t) : ℕ) : ℝ)-l| < ε*l
end CutFinite

namespace CutLimit
noncomputable section
open Real

def log_prob (r n : ℕ) : ℝ := (log (n:ℝ))^r/n
end
end CutLimit

open MeasureTheory Set Real Filter
open scoped Topology Classical

noncomputable def cutProbability (p : ℕ → ℝ) (ε : ℝ) (m : ℕ) : ℝ :=
  BondTransfer.prob (p (m+2)) (CutFinite.success (0 : Fin (m+2)) 1 ε (((m+2:ℕ):ℝ)*p (m+2)))

theorem main :
  (∀ (p : ℕ → ℝ), (∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1) →
    Tendsto (fun n : ℕ => (n:ℝ)*p n) atTop atTop →
    ∀ ε : ℝ, 0 < ε → Tendsto (cutProbability p ε) atTop (𝓝 1)) ∧
  (∀ (r : ℕ), 0 < r → ∀ ε : ℝ, 0 < ε →
    Tendsto (cutProbability (CutLimit.log_prob r) ε) atTop (𝓝 1)) := by
  sorry

end OMA.S_mo_131310
