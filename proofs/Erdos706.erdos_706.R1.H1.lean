import OMAReductions.R_Erdos706_erdos_706_R1

open Filter
open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos706_erdos_706_R1.H1 := by
  classical
  rintro ⟨C,R,h⟩
  refine ⟨C,eventually_atTop.mpr ⟨R,?_⟩⟩
  intro r hr P A hA pos
  let e := Fintype.equivFin (↥P)
  let S := A.image (fun a => a^2)
  have hs : S.card = r := by
    rw [←hA]
    apply Finset.card_image_iff.mpr
    intro a ha b hb eq
    exact (sq_eq_sq₀ (pos _ ha).le (pos _ hb).le).mp eq
  have ps (s : ℝ) (hs : s∈S) : 0<s := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
    exact sq_pos_of_pos (pos _ ha)
  let X := fun i => (e.symm i).val 0
  let Y := fun i => (e.symm i).val 1
  obtain ⟨col,hcol⟩ := h r hr _ X Y S hs ps
  apply SimpleGraph.chromaticNumber_le_iff_colorable.mpr
  refine ⟨SimpleGraph.Coloring.mk (fun p => col (e p)) ?_⟩
  intro p q adj
  apply hcol
  have hd := adj.2
  have distSq : dist (p:ℝ²) (q:ℝ²)^2 = ((p:ℝ²) 0-(q:ℝ²) 0)^2+((p:ℝ²) 1-(q:ℝ²) 1)^2 := by
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
    simp [Real.dist_eq,sq_abs]
  have mem := Finset.mem_image_of_mem (fun a : ℝ => a^2) (show dist (p:ℝ²) (q:ℝ²) ∈ A from hd)
  simpa only [X,Y,Equiv.symm_apply_apply,distSq] using mem
