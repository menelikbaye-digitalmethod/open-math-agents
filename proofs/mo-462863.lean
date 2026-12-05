import OMAStatements.S_mo_462863
import Mathlib

open Set OMA.S_mo_462863

private theorem cut_iso {M : Type*} [MetricSpace M] (e : M ≃ᵢ M) {p q : M}
    (h : metricCut p q) : metricCut (e p) (e q) := by
  obtain ⟨r,c,hr,hp,hq,hd,he⟩ := h
  refine ⟨r,e ∘ c,hr,congrArg e hp,congrArg e hq,?_,?_⟩
  · intro u hu v hv
    exact (e.dist_eq _ _).trans (hd u hu v hv)
  · rintro ⟨R,d,hR,ha,hb⟩
    apply he
    refine ⟨R,e.symm ∘ d,hR,?_,?_⟩
    · intro u hu
      change e.symm (d u) = c u
      rw [ha u hu]
      exact e.symm_apply_apply _
    · intro u hu v hv
      exact (e.symm.dist_eq _ _).trans (hb u hu v hv)

theorem OMA.solution : type_of% @OMA.S_mo_462863.main := by
  intro M _ _ _ α t T hT hα hc
  let A : Set ((Icc (0:ℝ) t) × M) := {z | (T z.1.val).symm z.2 ∈ {q | metricCut (α 0) q}}
  have hA : IsClosed A := hc.preimage (hT.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hImage : IsClosed (Prod.snd '' A) := isClosedMap_snd_of_compactSpace A hA
  convert hImage.measurableSet using 1
  ext q
  constructor
  · rintro ⟨s,hs,hq⟩
    refine ⟨(⟨s,hs⟩,q),?_,rfl⟩
    change metricCut (α 0) ((T s).symm q)
    rw [← hα s] at hq
    simpa using cut_iso (T s).symm hq
  · rintro ⟨⟨⟨s,hs⟩,y⟩,hy,rfl⟩
    refine ⟨s,hs,?_⟩
    change metricCut (α 0) ((T s).symm y) at hy
    simpa [hα] using cut_iso (T s) hy
