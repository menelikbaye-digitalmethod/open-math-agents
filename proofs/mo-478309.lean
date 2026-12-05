import OMAStatements.S_mo_478309
import Mathlib
open Set Filter Topology
private theorem tube {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (K : Set X) (hK : IsCompact K) (y : Y) (U : Set (X × Y)) (hu : IsOpen U)
    (h : K ×ˢ {y} ⊆ U) : ∀ᶠ z in 𝓝 y, ∀ x ∈ K, (x,z) ∈ U := by
  obtain ⟨u,v,hu',hv,hku,hyv,huv⟩ := generalized_tube_lemma hK isCompact_singleton hu h
  filter_upwards [hv.mem_nhds (hyv (by simp))] with z hz x hx
  exact huv ⟨hku hx,hz⟩
theorem OMA.solution : type_of% @OMA.S_mo_478309.main := by
  intro A B P _ _ _ _ _ F g hF hg h0 η hη
  constructor
  · let U : Set ((A × B) × ℝ) := {q | dist (F (q.1.1,q.1.2,q.2)) (g q.1.1) < η}
    have hu : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have he := tube (univ : Set (A × B)) isCompact_univ (0 : ℝ) U hu (by
      rintro ⟨⟨a,b⟩,s⟩ ⟨_,hs⟩; obtain rfl : s = 0 := hs; simpa [U,h0] using hη)
    obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp he
    refine ⟨d/2,by positivity,?_⟩
    intro a b s hs
    apply hd' _ (a,b) trivial
    simpa [Metric.mem_ball,Real.dist_eq] using (show |s| < d by linarith)
  · intro a r hr ha
    let K : Set (B × ℝ) := univ ×ˢ Icc (-r) r
    let U : Set ((B × ℝ) × A) := {q | dist (F (q.2,q.1.1,q.1.2)) (g q.2) < η}
    have hu : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have he := tube K (isCompact_univ.prod isCompact_Icc) a U hu (by
      rintro ⟨⟨b,s⟩,a'⟩ ⟨hk,hs⟩; obtain rfl : a' = a := hs
      exact ha b s (abs_le.mpr hk.2))
    filter_upwards [he] with a' hh b s hs
    exact hh (b,s) ⟨trivial,abs_le.mp (show |s| ≤ r by linarith)⟩
