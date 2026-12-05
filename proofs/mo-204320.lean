import OMAStatements.S_mo_204320
import Mathlib

open OMA.S_mo_204320

/-! Proof: `δ(S ∆ T) = δ(S) ∆ δ(T)` (an edge is cut iff its endpoints are separated, and
separation is additive mod 2), and `|A ∆ B| + 2|A ∩ B| = |A| + |B|`. Taking `S ∆ T` as competitor
gives `⇒`; taking `T = S ∆ S'` gives `⇐`. -/

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem memcut (S : Finset V) {a b : V} (h : G.Adj a b) :
    s(a, b) ∈ cut G S ↔ (a ∈ S ↔ b ∉ S) := by
  unfold cut
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, h, true_and]
  constructor
  · rintro ⟨x, hx, y, hy, he⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ => hy, fun _ => hx⟩
    · exact ⟨fun h' => absurd h' hy, fun h' => absurd hx h'⟩
  · intro hab
    by_cases ha : a ∈ S
    · exact ⟨a, ha, b, hab.1 ha, rfl⟩
    · have hb : b ∈ S := by by_contra hb; exact ha (hab.2 hb)
      exact ⟨b, hb, a, ha, Sym2.eq_swap⟩

private theorem cut_sub (S : Finset V) : cut G S ⊆ G.edgeFinset := Finset.filter_subset _ _

private theorem cut_symmDiff (S T : Finset V) : cut G (symmDiff S T) = symmDiff (cut G S) (cut G T) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    by_cases hadj : G.Adj a b
    · rw [Finset.mem_symmDiff, memcut G _ hadj, memcut G _ hadj, memcut G _ hadj,
        Finset.mem_symmDiff, Finset.mem_symmDiff]
      tauto
    · have hn : ∀ S : Finset V, s(a, b) ∉ cut G S := fun S hm => by
        have := cut_sub G S hm
        simp [SimpleGraph.mem_edgeFinset, hadj] at this
      rw [Finset.mem_symmDiff]
      simp [hn]

private theorem cardid (A B : Finset (Sym2 V)) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2
  omega

theorem OMA.solution : type_of% @OMA.S_mo_204320.main := by
  intro V _ _ G _ S
  constructor
  · intro hmax T
    have h := hmax (symmDiff S T)
    rw [cut_symmDiff] at h
    have hc := cardid (cut G S) (cut G T)
    omega
  · intro h S'
    have h1 := h (symmDiff S S')
    rw [cut_symmDiff] at h1
    have e : cut G S ∩ symmDiff (cut G S) (cut G S') = cut G S \ cut G S' := by
      ext x; simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_sdiff]; tauto
    rw [e] at h1
    have hc := cardid (cut G S) (cut G S')
    have hs := Finset.card_sdiff_add_card_inter (cut G S) (cut G S')
    omega
