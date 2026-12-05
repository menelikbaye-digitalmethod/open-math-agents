import OMAStatements.S_mo_145776
import Mathlib
open OMA.S_mo_145776 MeasureTheory Set Filter
private theorem canon {n k} {A : H n → H n} {B : H n →ₗ[ℝ] (Fin k → H n)} {u : Fin k → H n} {y : H n} (hy : Fits A B u y) : ∃ w, Fits A B u w ∧ ∀ (v : Fin k → H n) (z : H n), Fits A B v z → ∀ s, MeasurableSet s → (∀ i, agree s (u i) (v i)) → ∀ᵐ x ∂volume, x ∈ s → w x ≠ 0 → w x = z x := by
 classical
 let S : Set (Set (EuclideanSpace ℝ (Fin n))) := {t | MeasurableSet t ∧ ∃ f, ∀ i, agree t (u i) (B f i)}
 obtain ⟨D,hD,hc,hd⟩ := (volume : Measure (EuclideanSpace ℝ (Fin n))).exists_ae_subset_biUnion_countable (C := S) (fun t ht => ht.1)
 have hm : MeasurableSet (⋃₀ D) := MeasurableSet.sUnion hc fun t ht => (hD ht).1
 let w := (MemLp.indicator hm (Lp.memLp y)).toLp _
 have hw : ⇑w =ᵐ[volume] (⋃₀ D).indicator (⇑y) := MemLp.coeFn_toLp _
 refine ⟨w, ?_, ?_⟩
 · intro f t ht he
   filter_upwards [hw, hd t ⟨ht,f,he⟩, hy f t ht he] with x hx h1 h2
   intro hx'
   have hmem : x ∈ ⋃₀ D := h1 hx'
   rw [hx, indicator_of_mem hmem]
   exact h2 hx'
 · intro v z hz s hs huv
   have hh : ∀ t ∈ D, ∀ᵐ x ∂volume, x ∈ t → x ∈ s → y x = z x := by
     intro t ht
     obtain ⟨htm,f,hf⟩ := hD ht
     have he : ∀ i, agree (s ∩ t) (v i) (B f i) := by
       intro i
       filter_upwards [huv i,hf i] with x h1 h2 hx
       exact (h1 hx.1).symm.trans (h2 hx.2)
     filter_upwards [hy f t htm hf,hz f (s ∩ t) (hs.inter htm) he] with x h1 h2 hxt hxs
     exact (h1 hxt).trans (h2 ⟨hxs,hxt⟩).symm
   filter_upwards [hw,(ae_ball_iff hc).mpr hh] with x hx hall hxs hn
   by_cases hmem : x ∈ ⋃₀ D
   · obtain ⟨t,ht,hxt⟩ := mem_sUnion.mp hmem
     rw [hx,indicator_of_mem hmem]
     exact hall t ht hxt hxs
   · exact (hn (by simp [hx,indicator_of_notMem hmem])).elim

theorem OMA.solution : type_of% @OMA.S_mo_145776.main := by
 classical
 intro n k hn hk A B
 constructor
 · rintro ⟨C,h,e⟩ u
   refine ⟨C u, fun f s hs ha => ?_⟩
   rw [← e]
   exact h u (B f) s hs ha
 · intro h
   choose y hy using h
   choose C hc hmin using fun u => canon (hy u)
   refine ⟨C, ?_, ?_⟩
   · intro u v s hs he
     have he' : ∀ i, agree s (v i) (u i) := by
       intro i
       filter_upwards [he i] with x hx hm
       exact (hx hm).symm
     filter_upwards [hmin u v (C v) (hc v) s hs he,hmin v u (C u) (hc u) s hs he'] with x h1 h2 hx
     by_cases hu : C u x = 0
     · by_cases hv : C v x = 0
       · exact hu.trans hv.symm
       · exact (h2 hx hv).symm
     · exact h1 hx hu
   · intro f
     apply Lp.ext
     filter_upwards [hc (B f) f univ MeasurableSet.univ (fun i => Eventually.of_forall fun x hx => rfl)] with x hx
     exact hx (mem_univ x)
