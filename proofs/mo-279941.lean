import OMAStatements.S_mo_279941
import Mathlib
open Module OMA.S_mo_279941

theorem OMA.solution : type_of% @OMA.S_mo_279941.main := by
  classical
  intro K _ k n hk hn U hU b h
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨c,hc,t,ht⟩ := h
  let s := Finset.univ.filter (fun i => c i ≠ 0)
  have hs (j) : j ∈ s ↔ c j ≠ 0 := by simp [s]
  refine ⟨s, ⟨t,(hs t).2 ht⟩, ?_⟩
  intro i hi W hmeet hd
  obtain ⟨Q,hW,hQ⟩ := hd.exists_isCompl
  let p := (U i).projectionOnto Q hQ.symm
  let f := (b i).det.compLinearMap p
  have fi : pl K (b i) f = 1 := by simpa [pl,f,p] using (b i).det_self
  have fj (j) (hj : j ∈ s) (hne : j ≠ i) : pl K (b j) f = 0 := by
    by_contra h0
    have lind' : LinearIndependent K (fun a => p ((b j a : U j) : V K n)) := by
      by_contra hn'
      exact h0 ((b i).det.map_linearDependent _ hn')
    apply hmeet j hj hne
    rw [Submodule.disjoint_def]
    intro x hx hxj
    have hz : p x = 0 := Submodule.projectionOnto_apply_right hQ.symm ⟨x,hW hx⟩
    let y : U j := ⟨x,hxj⟩
    have he := (b j).sum_repr y
    have he' := congrArg (p.comp (U j).subtype) he
    simp only [map_sum,map_smul,LinearMap.comp_apply,Submodule.subtype_apply] at he'
    have hc' := (Fintype.linearIndependent_iff.mp lind') ((b j).repr y) (he'.trans hz)
    have hy : y = 0 := by apply (b j).repr.injective; ext a; simpa using hc' a
    exact congrArg Subtype.val hy
  have e := congrFun hc f
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at e
  rw [Finset.sum_eq_single i] at e
  · rw [fi,mul_one] at e
    exact (hs i).1 hi e
  · intro j _ hji
    by_cases hj : j ∈ s
    · simp [fj j hj hji]
    · simp [not_ne_iff.mp (hj ∘ (hs j).2)]
  · simp
