import OMAReductions.R_Erdos128_erdos_128_R2_H3_R1

namespace OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R1
open SimpleGraph

private def middle (V : Type) [Fintype V] (G : SimpleGraph V) : Prop :=
    12 ≤ Fintype.card V ∧
    58 * Fintype.card V ^ 2 < 625 * G.edgeSet.ncard ∧
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 ∧
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) ∧
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) ∧
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) ∧
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) ∧
    ¬ G.Colorable 3 ∧
    (∀ A : Set V, 37 * Fintype.card V ^ 2 <
      1250 * ((G.induce A).edgeSet.ncard + (G.induce Aᶜ).edgeSet.ncard)) ∧
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)


private def saturated {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ x y : V, x ≠ y → ¬G.Adj x y → ∃ z : V, G.Adj x z ∧ G.Adj y z

/-- A saturated graph whose minimum degree exceeds one third of its order. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  middle V G → saturated G →
  (∀ v : V, Fintype.card V < 3*(G.neighborSet v).ncard) → ¬G.CliqueFree 3

/-- The remaining low-minimum-degree case, restricted to saturated graphs. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  middle V G → saturated G →
  (∃ v : V, 3*(G.neighborSet v).ncard ≤ Fintype.card V) → ¬G.CliqueFree 3

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H3_R1.H2 := by
  intro hh hl V _ G hn hE _ hind hC4 hC5 _ hcol _ hcut hdense htf
  classical
  obtain ⟨M, hGM, hM, hSat⟩ :=
    OMA.R_Erdos128_erdos_128_R2.exists_maximal_triangleFree G htf
  have hedges : G.edgeSet.ncard ≤ M.edgeSet.ncard :=
    Set.ncard_le_ncard (edgeSet_mono hGM) (Set.toFinite _)
  have hIe (A : Set V) : (G.induce A).edgeSet.ncard ≤ (M.induce A).edgeSet.ncard := by
    have hsub : (G.induce A).edgeSet ⊆ (M.induce A).edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ x y => exact hGM he
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hD (A : Set V) (hA : 2*A.ncard+1 ≥ Fintype.card V) :
      50*(M.induce A).edgeSet.ncard > Fintype.card V^2 := by
    have := hdense A hA
    have := hIe A
    omega
  have hCM : ¬M.Colorable 3 :=
    fun ⟨c⟩ => hcol ⟨SimpleGraph.Coloring.mk c fun h => c.valid (hGM h)⟩
  have h4 : ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ M.Adj a b ∧ M.Adj b c ∧ M.Adj c d ∧ M.Adj d a := by
    obtain ⟨a,b,c,d,hac,hbd,hab,hbc,hcd,hda⟩ := hC4
    exact ⟨a,b,c,d,hac,hbd,hGM hab,hGM hbc,hGM hcd,hGM hda⟩
  have h5 : ∃ a b c d e : V,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ M.Adj a b ∧ M.Adj b c ∧ M.Adj c d ∧ M.Adj d e ∧ M.Adj e a := by
    obtain ⟨a,b,c,d,e,hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde,eab,ebc,ecd,ede,eea⟩ := hC5
    exact ⟨a,b,c,d,e,hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde,
      hGM eab,hGM ebc,hGM ecd,hGM ede,hGM eea⟩
  have hm : middle V M := ⟨hn, by omega,
    OMA.R_Erdos128_erdos_128_R2.five_hundred_thousand_mul_edges_lt M hM hD,
    fun I hI => hind I (by intro x hx y hy hxy h; exact hI hx hy hxy (hGM h)),
    h4,h5,OMA.R_Erdos128_erdos_128_R2.exists_induced_twoK2 M hM hD,hCM,
    fun A => by have := hcut A; have := hIe A; have := hIe Aᶜ; omega,hD⟩
  by_cases hlow : ∃ v : V, 3*(M.neighborSet v).ncard ≤ Fintype.card V
  · exact hl V M hm hSat hlow hM
  · exact hh V M hm hSat (by simpa only [not_exists, not_le] using hlow) hM

end OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R1
