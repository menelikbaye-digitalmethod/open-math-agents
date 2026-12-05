import OMAStatements.S_opg_unions_of_triangle_free_graphs
import Mathlib

namespace OMA.R_opg_unions_of_triangle_free_graphs_R1

open OMA.S_opg_unions_of_triangle_free_graphs SimpleGraph

/-- Every graph on a countable vertex type is a countable union of triangle-free single-edge graphs. -/
lemma countable_union_triangle_free {V : Type} [Countable V] (G : SimpleGraph V) :
    ∃ H : ℕ → SimpleGraph V, (∀ n, (H n).CliqueFree 3) ∧ G = ⨆ n, H n := by
  classical
  let : Encodable (Sym2 V) := Encodable.ofCountable (Sym2 V)
  let H : ℕ → SimpleGraph V := fun n =>
    { Adj := fun u v => G.Adj u v ∧ Encodable.decode (α := Sym2 V) n = some s(u, v)
      symm := ⟨fun _ _ ⟨hadj, hdec⟩ => ⟨hadj.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun u ⟨hadj, _⟩ => G.loopless.irrefl u hadj⟩ }
  refine ⟨H, fun n s hs => ?_, ?_⟩
  · obtain ⟨h_clq, h_card⟩ := hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h_card
    have hab_adj : (H n).Adj a b := h_clq (by simp) (by simp) hab
    have hac_adj : (H n).Adj a c := h_clq (by simp) (by simp) hac
    have h_eq : some s(a, b) = some s(a, c) := hab_adj.2.symm.trans hac_adj.2
    have h_sym := Option.some.inj h_eq
    rw [Sym2.eq_iff] at h_sym
    rcases h_sym with ⟨_, rfl⟩ | ⟨hba, rfl⟩
    · exact hbc rfl
    · exact hbc hba
  · ext u v
    rw [SimpleGraph.iSup_adj]
    constructor
    · intro huv
      refine ⟨Encodable.encode s(u, v), huv, Encodable.encodek s(u, v)⟩
    · rintro ⟨n, huv, _⟩
      exact huv

def H1 : Prop :=
  Cardinal.continuum.{0} = Cardinal.aleph.{0} 1 →
  ∃ (V : Type) (G : SimpleGraph V),
    Uncountable V ∧ G.CliqueFree 4 ∧
      ¬ ∃ H : ℕ → SimpleGraph V, (∀ n, (H n).CliqueFree 3) ∧ G = ⨆ n, H n

def H2 : Prop :=
  Cardinal.continuum.{0} ≠ Cardinal.aleph.{0} 1 →
  ∃ (V : Type) (G : SimpleGraph V),
    Uncountable V ∧ G.CliqueFree 4 ∧
      ¬ ∃ H : ℕ → SimpleGraph V, (∀ n, (H n).CliqueFree 3) ∧ G = ⨆ n, H n

theorem main : H1 → H2 → type_of% @OMA.S_opg_unions_of_triangle_free_graphs.main := by
  intro h1 h2
  by_cases hch : Cardinal.continuum.{0} = Cardinal.aleph.{0} 1
  · obtain ⟨V, G, _, hcf, hnot⟩ := h1 hch
    exact ⟨V, G, hcf, hnot⟩
  · obtain ⟨V, G, _, hcf, hnot⟩ := h2 hch
    exact ⟨V, G, hcf, hnot⟩

end OMA.R_opg_unions_of_triangle_free_graphs_R1
