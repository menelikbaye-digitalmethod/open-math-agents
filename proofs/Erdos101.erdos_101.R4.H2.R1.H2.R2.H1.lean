import OMAReductions.R_Erdos101_erdos_101_R4_H2_R1_H2_R2
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-! A dense family of disjoint matchings gives edge-disjoint triangles in a
tripartite graph. Triangle removal supplies cubically many triangles. Each
triangle outside the original matchings is one of the required marker flags. -/

open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R2.H1 := by
  intro c hc
  let ε := c ^ 2 / 9
  let θ := triangleRemovalBound ε
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hθ : 0 < θ := triangleRemovalBound_pos hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / θ)
  refine ⟨θ / 2, by positivity, N, ?_⟩
  intro α V W M hn hWV hdW hM hmatch hdis
  let T : Finset (V × V × V) := Finset.univ.filter fun p =>
    (p.1 : α) ∈ W ∧ ((p.2.1 : α), (p.2.2 : α)) ∈ M p.1
  have memT (w x y : V) : (w,x,y) ∈ T ↔
      (w : α) ∈ W ∧ ((x : α),(y : α)) ∈ M w := by simp [T]
  let labels : (V × V × V) ↪ (α × α × α) := {
    toFun := fun p => (p.1, (p.2.1 : α), (p.2.2 : α))
    inj' := by
      rintro ⟨a,b,c⟩ ⟨x,y,z⟩ hh
      change ((a:α),(b:α),(c:α)) = ((x:α),(y:α),(z:α)) at hh
      obtain ⟨ha,hb,hc'⟩ := Prod.mk.inj hh |>.imp_right Prod.mk.inj
      exact Prod.ext (Subtype.ext ha) (Prod.ext (Subtype.ext hb) (Subtype.ext hc'))
  }
  let A := W.sigma M
  have hA : A.card ≤ T.card := by
    let f : A → T := fun p => by
      have hp := Finset.mem_sigma.mp p.property
      have he := Finset.mem_product.mp ((hM _ hp.1).1 hp.2)
      exact ⟨(⟨p.val.1,hWV hp.1⟩,⟨p.val.2.1,he.1⟩,⟨p.val.2.2,he.2⟩),
        (memT ..).2 ⟨hp.1,hp.2⟩⟩
    apply Finset.card_le_card_of_injective (f := f)
    rintro ⟨⟨w,x,y⟩,hw⟩ ⟨⟨v,z,t⟩,hv⟩ hh
    have hh' := congrArg (fun k : T => labels k.val) hh
    change (w,x,y) = (v,z,t) at hh'
    cases hh'
    rfl
  have hT : c ^ 2 * (V.card : ℝ) ^ 2 ≤ T.card := by
    have ha : (W.card : ℝ) * (c * V.card) ≤ A.card := by
      calc
        _ = ∑ w ∈ W, c * (V.card : ℝ) := by simp
        _ ≤ ∑ w ∈ W, ((M w).card : ℝ) := Finset.sum_le_sum fun w hw => (hM w hw).2
        _ = _ := by simp [A, Finset.card_sigma]
    have hi := mul_le_mul_of_nonneg_right hdW (mul_nonneg hc.le (Nat.cast_nonneg V.card))
    have ha' : (A.card : ℝ) ≤ T.card := by exact_mod_cast hA
    nlinarith only [hi,ha,ha']
  let : ExplicitDisjoint T := {
    inj₀ := by
      intro w x y v he hf
      obtain ⟨hw,he'⟩ := (memT ..).1 he
      obtain ⟨hv,hf'⟩ := (memT ..).1 hf
      apply Subtype.ext
      by_contra h
      exact (Finset.disjoint_left.mp (hdis _ hw _ hv h)) he' hf'
    inj₁ := by
      intro w x y z he hf
      obtain ⟨hw,he'⟩ := (memT ..).1 he
      have hij := hmatch _ hw _ he' _ ((memT ..).1 hf).2 (Or.inr rfl)
      exact Subtype.ext (congrArg Prod.fst hij)
    inj₂ := by
      intro w x y z he hf
      obtain ⟨hw,he'⟩ := (memT ..).1 he
      have hij := hmatch _ hw _ he' _ ((memT ..).1 hf).2 (Or.inl rfl)
      exact Subtype.ext (congrArg Prod.snd hij)
  }
  have far : (graph T).FarFromTriangleFree ε := by
    apply farFromTriangleFree T
    simpa only [ε, Fintype.card_coe, Nat.cast_pow, Nat.cast_add] using
      (show c ^ 2 / 9 * ((V.card : ℝ) + V.card + V.card)^2 ≤ T.card from by
        convert hT using 1
        ring)
  let C := (univ : Finset (V × V × V)).filter fun p => (graph T).IsNClique 3 (toTriangle p)
  have hC : ((graph T).cliqueFinset 3).card ≤ C.card := by
    rw [← Finset.card_map (f := toTriangle) (s := C)]
    apply Finset.card_le_card
    intro s hs
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := SimpleGraph.is3Clique_iff.mp
      (SimpleGraph.mem_cliqueFinset_iff.mp hs)
    obtain ⟨a,b,c,he,hab,hac,hbc⟩ := graph_triple hxy hxz hyz
    apply Finset.mem_map.mpr
    refine ⟨(a,b,c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩
    exact SimpleGraph.is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩
  have hTc : T.card ≤ V.card ^ 2 := by
    calc
      T.card ≤ (Finset.univ : Finset (V × V)).card := by
        apply Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _)
        rintro ⟨w,x,y⟩ he ⟨v,x',y'⟩ hf hh
        change (x,y) = (x',y') at hh
        cases hh
        exact Prod.ext (ExplicitDisjoint.inj₀ he hf) rfl
      _ = _ := by simp [sq]
  refine ⟨(C \ T).map labels, ?_, ?_⟩
  · rw [Finset.card_map]
    have htri := far.le_card_cliqueFinset
    simp only [Fintype.card_sum, Fintype.card_coe, Nat.cast_add] at htri
    have hnorm : θ * (V.card : ℝ) ^ 3 ≤ ((graph T).cliqueFinset 3).card := by
      refine le_trans ?_ htri
      change θ * (V.card : ℝ) ^ 3 ≤ θ * ((V.card : ℝ) + (V.card + V.card)) ^ 3
      apply mul_le_mul_of_nonneg_left _ hθ.le
      apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 3
      exact le_add_of_nonneg_right (by positivity)
    have hNV : (N : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    have hcut := (div_lt_iff₀ hθ).mp (hN.trans_le hNV)
    have hs : (V.card : ℝ) ^ 2 ≤ θ / 2 * (V.card : ℝ) ^ 3 := by
      have h := mul_le_mul_of_nonneg_right hcut.le (sq_nonneg (V.card : ℝ))
      nlinarith only [h]
    have htotal : ((graph T).cliqueFinset 3).card ≤ (C \ T).card + V.card ^ 2 :=
      hC.trans <| Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hTc _)
    have hcast : (((graph T).cliqueFinset 3).card : ℝ) ≤
        ((C \ T).card : ℝ) + (V.card : ℝ)^2 := by exact_mod_cast htotal
    linarith
  · intro p hp
    obtain ⟨⟨w,x,y⟩,hh,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨hC',hnot⟩ := Finset.mem_sdiff.mp hh
    have hcl := (Finset.mem_filter.mp hC').2
    obtain ⟨h1,h2,h3⟩ := SimpleGraph.is3Clique_triple_iff.mp hcl
    obtain ⟨y',h1'⟩ := Graph.in₀₁_iff.mp h1
    obtain ⟨x',h2'⟩ := Graph.in₀₂_iff.mp h2
    obtain ⟨z,h3'⟩ := Graph.in₁₂_iff.mp h3
    obtain ⟨hw,hwy⟩ := (memT ..).1 h1'
    obtain ⟨_,hwx⟩ := (memT ..).1 h2'
    obtain ⟨hz,hzxy⟩ := (memT ..).1 h3'
    change (w : α) ∈ W ∧ _
    refine ⟨hw, ⟨z,hz,?_,hzxy⟩, ⟨_,hwy,rfl⟩, ⟨_,hwx,rfl⟩⟩
    intro he
    exact hnot (by simpa [Subtype.ext he] using h3')
