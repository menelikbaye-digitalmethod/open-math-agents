import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2

/-!
Project each rainbow line to its ordered pair of points of the first two colors.
Two distinct first-color centers may then see the same second-color tip. The
corresponding secants are distinct, and each carries both remaining colors.
The geometric question below only concerns pairs with linearly many common tips.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2_H3_R2

open EuclideanGeometry Finset
open scoped Classical

/-- Dense bipartite graphs have quadratically many ordered pairs of distinct
left vertices with linearly many common neighbors, measured in an ambient size n. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ,
  ∀ (n : ℕ) (X Y : Finset ℝ²) (E : Finset (ℝ² × ℝ²)),
    N ≤ n → X.card ≤ n → Y.card ≤ n → E ⊆ X ×ˢ Y →
    η * (n : ℝ)^2 ≤ E.card →
    κ * (n : ℝ)^2 ≤ (((X ×ˢ X).filter (fun c => c.1 ≠ c.2 ∧
      κ * (n : ℝ) ≤ ((Y.filter (fun t => (c.1,t) ∈ E ∧ (c.2,t) ∈ E)).card : ℝ))).card : ℝ)

/-- In an anchor-generated set, pairs of first-color centers sharing linearly
many second-color tips on rainbow secants have subquadratic multiplicity. -/
def H2 : Prop :=
  ∀ K : ℕ, ∀ κ : ℝ, 0 < κ → ∃ N : ℕ, ∀ V B : Finset ℝ²,
    N ≤ V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card^2 ≤ K * V.card →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 2) →
    (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    ∀ X Y U W : Finset ℝ²,
    X ⊆ V ∧ Y ⊆ V ∧ U ⊆ V ∧ W ⊆ V →
    Disjoint X Y ∧ Disjoint X U ∧ Disjoint X W ∧ Disjoint Y U ∧ Disjoint Y W ∧ Disjoint U W →
    let E := (X ×ˢ Y).filter (fun z =>
      let L := line[ℝ,z.1,z.2]
      L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (X.filter (fun p => p ∈ L)).card = 1 ∧ (Y.filter (fun p => p ∈ L)).card = 1 ∧
      (U.filter (fun p => p ∈ L)).card = 1 ∧ (W.filter (fun p => p ∈ L)).card = 1)
    (((X ×ˢ X).filter (fun c => c.1 ≠ c.2 ∧
      κ * (V.card : ℝ) ≤ ((Y.filter (fun t => (c.1,t) ∈ E ∧ (c.2,t) ∈ E)).card : ℝ))).card : ℝ)
      < κ * (V.card : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2.H3 := by
  classical
  intro dense sparse _ _ K η hη
  obtain ⟨κ,hκ,M,combine⟩ := dense η hη
  obtain ⟨N,obstruct⟩ := sparse K κ hκ
  refine ⟨max M N, ?_⟩
  intro V B hn disj nc budget cap gen X Y U W subs sep _ _ _ _ A hA lines _ _ _ _
  let E := (X ×ˢ Y).filter (fun z =>
    let L := line[ℝ,z.1,z.2]
    L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
    (X.filter (fun p => p ∈ L)).card = 1 ∧ (Y.filter (fun p => p ∈ L)).card = 1 ∧
    (U.filter (fun p => p ∈ L)).card = 1 ∧ (W.filter (fun p => p ∈ L)).card = 1)
  have pick (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
      (h : (T.filter (fun p => p ∈ L)).card = 1) : ∃ p ∈ T, p ∈ L := by
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < (T.filter (fun p => p ∈ L)).card)
    exact ⟨p, Finset.mem_filter.mp hp⟩
  let pt (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :=
    if h : ∃ p ∈ T, p ∈ L then h.choose else 0
  have spec {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} (h : (T.filter (fun p : ℝ² => p ∈ L)).card = 1) :
      pt T L ∈ T ∧ pt T L ∈ L := by
    have hex := pick T L h
    simpa [pt,hex] using hex.choose_spec
  let edge (L : AffineSubspace ℝ ℝ²) := (pt X L, pt Y L)
  have recover {L} (hL : L ∈ A) : line[ℝ,(edge L).1,(edge L).2] = L := by
    obtain ⟨hRich,hX,hY,-,-⟩ := lines L hL
    have hx := spec hX
    have hy := spec hY
    apply OMA.R_Erdos101_erdos_101_R3_H2_R1.line_through hRich hx.2 hy.2
    intro eq
    exact Finset.disjoint_left.mp sep.1 hx.1 (by simpa only [eq] using hy.1)
  have inject : A.card ≤ E.card := by
    apply Finset.card_le_card_of_injOn edge
    · intro L hL
      obtain ⟨_,hX,hY,-,-⟩ := lines L hL
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨(spec hX).1,(spec hY).1⟩, ?_⟩
      dsimp only
      rw [recover hL]
      exact lines L hL
    · intro L hL L' hL' he
      calc
        L = line[ℝ,(edge L).1,(edge L).2] := (recover hL).symm
        _ = line[ℝ,(edge L').1,(edge L').2] := by rw [he]
        _ = L' := recover hL'
  have lower := combine V.card X Y E (le_trans (le_max_left _ _) hn)
    (Finset.card_le_card subs.1) (Finset.card_le_card subs.2.1) (Finset.filter_subset ..)
    (hA.trans (by exact_mod_cast inject))
  exact (not_lt_of_ge lower) (obstruct V B (le_trans (le_max_right _ _) hn)
    disj nc budget cap gen X Y U W subs sep)

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2_H3_R2
