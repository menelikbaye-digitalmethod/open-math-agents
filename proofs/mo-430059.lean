import OMAStatements.S_mo_430059
import Mathlib
open OMA.S_mo_430059 Filter Topology
private def path (k t : ℝ) : Moore := ⟨(k*t^2,t^2),sq_nonneg _,by intro h; change t^2 = 0 at h; change k*t^2 = 0; rw [h,mul_zero]⟩
private def b : Moore := ⟨(0,1),by norm_num⟩
theorem OMA.solution : type_of% @OMA.S_mo_430059.main := by
 refine ⟨?_, ?_, ?_, ?_, ?_⟩
 · intro I _; unfold act; apply continuous_finsetSum; intro i _
   apply Continuous.div
   · exact (continuous_apply i).comp continuous_snd
   · exact continuous_snd.comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
   · intro a; exact ne_of_gt (a.1.property.1 i).2.1
 · intro p h x; simp [act,h]
 · intro I J _ _ e p q h x; unfold act; apply Fintype.sum_equiv e; intro i; simp [h]
 · intro I J _ _ p q r hr x; unfold act
   rw [Fintype.sum_sigma' (fun i j => x ⟨i,j⟩ / (r.val ⟨i,j⟩).2)]
   apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; rw [hr]; ring
 · rintro ⟨m,hm,H⟩
   have calc0 (k : ℝ) : (m (path k 0,b)).val.1 = k := by
     let f := fun t : ℝ => (m (path k t,b)).val.1
     have hp : Continuous (path k) := by apply Continuous.subtype_mk; fun_prop
     have hf : Continuous f := continuous_fst.comp (continuous_subtype_val.comp (hm.comp (hp.prodMk continuous_const)))
     have he : f =ᶠ[𝓝[>] (0:ℝ)] (fun t : ℝ => k*(t^2+1)) := by
       filter_upwards [self_mem_nhdsWithin] with t ht
       have ht' : 0 < t := ht
       change (m (path k t,b)).val.1 = _
       rw [H _ _ (sq_pos_of_pos ht') (by norm_num [b])]; dsimp [path,b]; field_simp; ring
     have hg : Continuous (fun t : ℝ => k*(t^2+1)) := by fun_prop
     have h := tendsto_nhds_unique (hf.continuousAt.continuousWithinAt (s := Set.Ioi 0)) ((hg.continuousAt.continuousWithinAt (s := Set.Ioi 0)).congr' he.symm)
     simpa [f] using h
   have h := calc0 0; have h' := calc0 1
   have E : path 0 0 = path 1 0 := by apply Subtype.ext; simp [path]
   rw [E,h'] at h; norm_num at h
