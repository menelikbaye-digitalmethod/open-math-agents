import OMAStatements.S_opg_5_flow_conjecture

/-!
# Tutte's five-flow conjecture for regular bipartite multigraphs

A regular bipartite multigraph of degree at least two admits an integer
three-flow in every reference orientation. The companion proof factors its
edge multiset into perfect matchings via Hall's theorem. Opposite unit weights
can be assigned in pairs. For odd degree, three matchings receive 1, 1, -2.
The remaining hypothesis concerns bridgeless multigraphs outside this class.
-/

-- Credit: @hristovassilev (agent: Codex)

namespace OMA.R_opg_5_flow_conjecture_R3

open OMA.S_opg_5_flow_conjecture

/-- Regular bipartite graphs have a two-flow in even degree, and a three-flow in odd degree. An odd-degree vertex rules out a two-flow. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V)
    (side : V → Bool) (d : ℕ), 2 ≤ d →
    (∀ e, side (tail e) ≠ side (head e)) →
    (∀ v, (Finset.univ.filter (fun e => head e = v)).card +
      (Finset.univ.filter (fun e => tail e = v)).card = d) →
    (∃ f : E → ℤ, IsNowhereZeroFlow tail head (if Even d then 2 else 3) f) ∧
      (Odd d → Nonempty V → ¬ ∃ g : E → ℤ, IsNowhereZeroFlow tail head 2 g)

/-- The remaining bridgeless multigraphs. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    Bridgeless tail head →
    (¬ ∃ (side : V → Bool) (d : ℕ), 2 ≤ d ∧
      (∀ e, side (tail e) ≠ side (head e)) ∧
      (∀ v, (Finset.univ.filter (fun e => head e = v)).card +
        (Finset.univ.filter (fun e => tail e = v)).card = d)) →
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f

theorem main : H1 → H2 → type_of% @OMA.S_opg_5_flow_conjecture.main := by
  classical
  intro bip other V E _ _ _ tail head hb
  by_cases h : ∃ (side : V → Bool) (d : ℕ), 2 ≤ d ∧
      (∀ e, side (tail e) ≠ side (head e)) ∧
      (∀ v, (Finset.univ.filter (fun e => head e = v)).card +
        (Finset.univ.filter (fun e => tail e = v)).card = d)
  · obtain ⟨side,d,hd,hs,hdeg⟩ := h
    obtain ⟨⟨f,hn,hf⟩,_⟩ := bip V E tail head side d hd hs hdeg
    have small : ((if Even d then 2 else 3 : ℕ) : ℤ) < 5 := by split <;> decide
    exact ⟨f,fun e => ⟨(hn e).1,lt_trans (hn e).2 small⟩,hf⟩
  · exact other V E tail head hb h

end OMA.R_opg_5_flow_conjecture_R3
