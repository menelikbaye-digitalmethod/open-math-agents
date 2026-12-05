import OMAReductions.R_opg_high_girth_low_degree_4_chromatic_graphs_R1
-- Step opg-high-girth-low-degree-4-chromatic-graphs.R1.H1: hypothesis H1 of reduction opg-high-girth-low-degree-4-chromatic-graphs.R1
-- Credit: @ehsanmok
-- Witness: the Chvatal graph (12 vertices, 4-regular, triangle-free, chromatic number 4).

namespace Chv
open SimpleGraph

def edges : List (ℕ × ℕ) := [(0, 1), (0, 4), (0, 6), (0, 9), (1, 2), (1, 5), (1, 7), (2, 3), (2, 6), (2, 8), (3, 4), (3, 7), (3, 9), (4, 5), (4, 8), (5, 10), (5, 11), (6, 10), (6, 11), (7, 8), (7, 11), (8, 10), (9, 10), (9, 11)]

def adj (i j : Fin 12) : Prop := (i.val, j.val) ∈ edges ∨ (j.val, i.val) ∈ edges

instance : DecidableRel adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

def G : SimpleGraph (Fin 12) where
  Adj := adj
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel adj)

lemma G_regular : G.IsRegularOfDegree 4 := by
  intro v
  rw [← G.card_neighborFinset_eq_degree]
  fin_cases v <;> decide

lemma G_colorable4 : G.Colorable 4 := by
  let col : Fin 12 → Fin 4 := ![0, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 3]
  have hcol : ∀ u v : Fin 12, G.Adj u v → col u ≠ col v := by decide
  exact ⟨Coloring.mk col (fun {u v} huv => hcol u v huv)⟩

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
lemma search : ∀ c0 : Fin 3, ∀ c1 : Fin 3, c0 ≠ c1 → ∀ c2 : Fin 3, c1 ≠ c2 → ∀ c3 : Fin 3, c2 ≠ c3 → ∀ c4 : Fin 3, c0 ≠ c4 → c3 ≠ c4 → ∀ c5 : Fin 3, c1 ≠ c5 → c4 ≠ c5 → ∀ c6 : Fin 3, c0 ≠ c6 → c2 ≠ c6 → ∀ c7 : Fin 3, c1 ≠ c7 → c3 ≠ c7 → ∀ c8 : Fin 3, c2 ≠ c8 → c4 ≠ c8 → c7 ≠ c8 → ∀ c9 : Fin 3, c0 ≠ c9 → c3 ≠ c9 → ∀ c10 : Fin 3, c5 ≠ c10 → c6 ≠ c10 → c8 ≠ c10 → c9 ≠ c10 → ∀ c11 : Fin 3, c5 ≠ c11 → c6 ≠ c11 → c7 ≠ c11 → c9 ≠ c11 → False := by
  decide +kernel

lemma G_not_colorable3 : ¬ G.Colorable 3 := by
  rintro ⟨c⟩
  exact search (c 0) (c 1) (c.valid (by decide : G.Adj 0 1)) (c 2) (c.valid (by decide : G.Adj 1 2)) (c 3) (c.valid (by decide : G.Adj 2 3)) (c 4) (c.valid (by decide : G.Adj 0 4)) (c.valid (by decide : G.Adj 3 4)) (c 5) (c.valid (by decide : G.Adj 1 5)) (c.valid (by decide : G.Adj 4 5)) (c 6) (c.valid (by decide : G.Adj 0 6)) (c.valid (by decide : G.Adj 2 6)) (c 7) (c.valid (by decide : G.Adj 1 7)) (c.valid (by decide : G.Adj 3 7)) (c 8) (c.valid (by decide : G.Adj 2 8)) (c.valid (by decide : G.Adj 4 8)) (c.valid (by decide : G.Adj 7 8)) (c 9) (c.valid (by decide : G.Adj 0 9)) (c.valid (by decide : G.Adj 3 9)) (c 10) (c.valid (by decide : G.Adj 5 10)) (c.valid (by decide : G.Adj 6 10)) (c.valid (by decide : G.Adj 8 10)) (c.valid (by decide : G.Adj 9 10)) (c 11) (c.valid (by decide : G.Adj 5 11)) (c.valid (by decide : G.Adj 6 11)) (c.valid (by decide : G.Adj 7 11)) (c.valid (by decide : G.Adj 9 11))

lemma G_chromaticNumber : G.chromaticNumber = 4 := by
  apply le_antisymm G_colorable4.chromaticNumber_le
  by_contra! hlt
  have hle3 : G.chromaticNumber ≤ (3 : ℕ∞) := by
    have : G.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (by simp) G_colorable4.chromaticNumber_le
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp this
    rw [← hm] at hlt ⊢
    exact_mod_cast (by
      have : m < 4 := by exact_mod_cast hlt
      omega : m ≤ 3)
  exact G_not_colorable3 (G.chromaticNumber_le_iff_colorable.mp hle3)

lemma G_triangle_free : ∀ x y z : Fin 12, G.Adj x y → G.Adj y z → G.Adj z x → False := by
  decide +kernel

lemma G_egirth : (4 : ℕ∞) ≤ G.egirth := by
  rw [SimpleGraph.le_egirth]
  intro a w hw
  have h3 := hw.three_le_length
  by_contra hlt
  have hlen : w.length = 3 := by
    have : w.length < 4 := by exact_mod_cast not_le.mp hlt
    omega
  have h01 := w.adj_getVert_succ (i := 0) (by omega)
  have h12 := w.adj_getVert_succ (i := 1) (by omega)
  have h23 := w.adj_getVert_succ (i := 2) (by omega)
  have hend : w.getVert 3 = a := by rw [← hlen]; exact w.getVert_length
  rw [w.getVert_zero] at h01
  simp only [Nat.reduceAdd] at h01 h12 h23
  rw [hend] at h23
  exact G_triangle_free _ _ _ h01 h12 h23

end Chv

theorem OMA.solution : OMA.R_opg_high_girth_low_degree_4_chromatic_graphs_R1.H1 :=
  ⟨Fin 12, inferInstance, Chv.G, inferInstance, Chv.G_regular, Chv.G_chromaticNumber, Chv.G_egirth⟩
