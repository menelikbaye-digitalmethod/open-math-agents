import OMAStatements.S_mo_137608
import Mathlib
open OMA.S_mo_137608

theorem OMA.solution : type_of% @OMA.S_mo_137608.main := by
  rintro ⟨ι,W,a,u,v,ho,hcover,_,_,hu,hv,_,_,hgl⟩
  obtain ⟨i,hi⟩ := hcover (0,0)
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (ho i) _ hi
  let d := r/2
  have hd : 0 < d := by dsimp [d]; linarith
  have box (x y : ℝ) (hx : |x| ≤ d) (hy : |y| ≤ d) : (x,y) ∈ W i := by
    apply hs
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    dsimp [d] at *
    constructor <;> linarith
  let L : ℝ → P := fun t => (- (d - |t|),t)
  let R : ℝ → P := fun t => (d - |t|,t)
  let I := Set.Icc (-d) d
  have bounds {t : ℝ} (ht : t ∈ I) : |t| ≤ d := abs_le.mpr ht
  have hl : Set.MapsTo L I (W i ∩ U) := by
    intro t ht
    have h := bounds ht
    refine ⟨box _ _ ?_ h, ?_⟩
    · rw [abs_neg, abs_of_nonneg (sub_nonneg.mpr h)]; linarith [abs_nonneg t]
    · by_cases hz : t = 0
      · subst t; left; simpa [L] using hd
      · exact Or.inr hz
  have hh : Set.MapsTo R I (W i ∩ V) := by
    intro t ht
    have h := bounds ht
    refine ⟨box _ _ ?_ h, ?_⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith [abs_nonneg t]
    · by_cases hz : t = 0
      · subst t; left; simpa [R] using hd
      · exact Or.inr hz
  have hc : ContinuousOn (fun t => u i (L t) * v i (R t)) I :=
    ((hu i).1.comp (by dsimp [L]; fun_prop) hl).mul ((hv i).1.comp (by dsimp [R]; fun_prop) hh)
  have hn (t) (ht : t ∈ I) : u i (L t) * v i (R t) ≠ 0 := mul_ne_zero ((hu i).2 _ (hl ht)) ((hv i).2 _ (hh ht))
  have le' : -d ≤ d := by linarith
  have h1 : -d ∈ I := ⟨le_rfl,le'⟩
  have h2 : d ∈ I := ⟨le',le_rfl⟩
  have eq1 : L (-d) = R (-d) := by simp [L,R,abs_of_pos hd]
  have eq2 : L d = R d := by simp [L,R,abs_of_pos hd]
  have A := hgl i _ (hl h1).1 (hl h1).2 (eq1 ▸ (hh h1).2)
  have B := hgl i _ (hl h2).1 (hl h2).2 (eq2 ▸ (hh h2).2)
  rw [eq1] at A
  rw [eq2] at B
  have A' : u i (R (-d)) = -v i (R (-d)) := by
    simpa [g, R, hd, show ¬0 < -d by linarith] using A
  have B' : u i (R d) = v i (R d) := by
    simpa [g, R, hd] using B
  have neg : u i (L (-d)) * v i (R (-d)) < 0 := by
    rw [eq1, A']; nlinarith [sq_pos_of_ne_zero ((hv i).2 _ (hh h1))]
  have pos : 0 < u i (L d) * v i (R d) := by
    rw [eq2, B']; nlinarith [sq_pos_of_ne_zero ((hv i).2 _ (hh h2))]
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc le' hc ⟨neg.le, pos.le⟩
  exact hn t ht hz
