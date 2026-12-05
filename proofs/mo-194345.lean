import OMAStatements.S_mo_194345
import Mathlib

theorem OMA.mo194345_pair {n : ℕ} (G : SimpleGraph (Fin n)) (e : Finset (Fin n)) (he : e.card = 2) :
    (∀ a ∈ e, ∀ b ∈ e, a ≠ b → Gᶜ.Adj a b) ↔ ¬ (∀ a ∈ e, ∀ b ∈ e, a ≠ b → G.Adj a b) := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he
  simp only [Finset.mem_insert, Finset.mem_singleton, SimpleGraph.compl_adj]
  constructor
  · intro h h'
    exact (h x (Or.inl rfl) y (Or.inr rfl) hxy).2 (h' x (Or.inl rfl) y (Or.inr rfl) hxy)
  · intro h a ha b hb hab
    refine ⟨hab, fun hG => h ?_⟩
    intro c hc d hd hcd
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      rcases hd with rfl | rfl <;>
      first | exact absurd rfl hab | exact absurd rfl hcd | exact hG | exact hG.symm

open Classical in
theorem OMA.mo194345_inner_compl {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    OMA.S_mo_194345.inner Gᶜ s = s.card.choose 2 - OMA.S_mo_194345.inner G s := by
  unfold OMA.S_mo_194345.inner
  have hsum := Finset.card_filter_add_card_filter_not (s := s.powersetCard 2)
    (fun e => ∀ a ∈ e, ∀ b ∈ e, a ≠ b → G.Adj a b)
  rw [Finset.card_powersetCard] at hsum
  have h : (s.powersetCard 2).filter (fun e => ∀ a ∈ e, ∀ b ∈ e, a ≠ b → Gᶜ.Adj a b) =
      (s.powersetCard 2).filter (fun e => ¬ ∀ a ∈ e, ∀ b ∈ e, a ≠ b → G.Adj a b) := by
    apply Finset.filter_congr
    intro e he
    exact OMA.mo194345_pair G e (Finset.mem_powersetCard.mp he).2
  have key : ((s.powersetCard 2).filter (fun e => ∀ a ∈ e, ∀ b ∈ e, a ≠ b → Gᶜ.Adj a b)).card =
      s.card.choose 2 - ((s.powersetCard 2).filter (fun e => ∀ a ∈ e, ∀ b ∈ e, a ≠ b → G.Adj a b)).card := by
    rw [h]
    omega
  convert key

open Classical in
theorem OMA.mo194345_inner_le {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    OMA.S_mo_194345.inner G s ≤ s.card.choose 2 := by
  unfold OMA.S_mo_194345.inner
  rw [← Finset.card_powersetCard 2 s]
  exact Finset.card_filter_le _ _

theorem OMA.mo194345_edges {n : ℕ} (G : SimpleGraph (Fin n)) :
    OMA.S_mo_194345.numEdges Gᶜ = n.choose 2 - OMA.S_mo_194345.numEdges G := by
  unfold OMA.S_mo_194345.numEdges
  rw [OMA.mo194345_inner_compl, Finset.card_univ, Fintype.card_fin]

open Classical in
theorem OMA.mo194345_odd {n : ℕ} (G : SimpleGraph (Fin n)) :
    OMA.S_mo_194345.oddTriples Gᶜ = n.choose 3 - OMA.S_mo_194345.oddTriples G := by
  unfold OMA.S_mo_194345.oddTriples
  have hc : ((Finset.univ : Finset (Fin n)).powersetCard 3).card = n.choose 3 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)).powersetCard 3)
    (fun s => Odd (OMA.S_mo_194345.inner G s))
  rw [hc] at hsum
  have h : ((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun s => Odd (OMA.S_mo_194345.inner Gᶜ s)) =
      ((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun s => ¬ Odd (OMA.S_mo_194345.inner G s)) := by
    apply Finset.filter_congr
    intro s hs
    have h3 : s.card = 3 := (Finset.mem_powersetCard.mp hs).2
    have hle := OMA.mo194345_inner_le G s
    rw [OMA.mo194345_inner_compl, h3]
    rw [h3] at hle
    have h32 : (3 : ℕ).choose 2 = 3 := by decide
    rw [h32] at hle ⊢
    generalize OMA.S_mo_194345.inner G s = k at hle ⊢
    interval_cases k <;> decide
  have key : (((Finset.univ : Finset (Fin n)).powersetCard 3).filter
      (fun s => Odd (OMA.S_mo_194345.inner Gᶜ s))).card =
      n.choose 3 - (((Finset.univ : Finset (Fin n)).powersetCard 3).filter
        (fun s => Odd (OMA.S_mo_194345.inner G s))).card := by
    rw [h]
    omega
  convert key

theorem OMA.solution : type_of% @OMA.S_mo_194345.main := by
  intro n e t he ht
  unfold OMA.S_mo_194345.count
  apply Finset.card_nbij' (fun G => Gᶜ) (fun G => Gᶜ)
  · intro G hG
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hG ⊢
    rw [OMA.mo194345_edges, OMA.mo194345_odd, hG.1, hG.2]
    exact ⟨rfl, rfl⟩
  · intro G hG
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hG ⊢
    rw [OMA.mo194345_edges, OMA.mo194345_odd, hG.1, hG.2]
    constructor <;> omega
  · intro G _
    exact compl_compl G
  · intro G _
    exact compl_compl G
