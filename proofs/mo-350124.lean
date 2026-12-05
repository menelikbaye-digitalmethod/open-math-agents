import OMAStatements.S_mo_350124
import Mathlib

open Set Filter
open scoped Topology ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_350124.main := by
  classical
  intro B ι E V _ _ _ _ _ F _ _ U b c e flow pull s D hcover hzero hopen hz htarget hflow hLift hs
  let C := fun i (x : B) (t : ℝ) => e i x (pull t x (s (flow t x)))
  let A := fun i (q : E × ℝ) => C i (b i q.1) q.2
  have hA : ∀ i, ContDiffOn ℝ ∞ (A i) (D i) := by
    intro i
    have hcoord := (hs i).comp (hflow i) (fun q hq => (htarget i q hq).1)
    have hmap : MapsTo (fun q : E × ℝ => (q, e i (b i (c i (flow q.2 (b i q.1)))) (s (b i (c i (flow q.2 (b i q.1))))))) (D i) (D i ×ˢ univ) := fun q hq => ⟨hq, mem_univ _⟩
    refine ((hLift i).comp (contDiffOn_id.prodMk hcoord) hmap).congr ?_
    intro q hq
    have he : b i (c i (flow q.2 (b i q.1))) = flow q.2 (b i q.1) := (htarget i q hq).2
    change (e i (b i q.1)) (pull q.2 (b i q.1) (s (flow q.2 (b i q.1)))) =
      (e i (b i q.1)) (pull q.2 (b i q.1)
        ((e i (flow q.2 (b i q.1))).symm
          ((e i (b i (c i (flow q.2 (b i q.1)))) )
            (s (b i (c i (flow q.2 (b i q.1))))))))
    rw [he]
    simp
  have hd : ∀ i p, p ∈ U i → HasDerivAt (C i (b i p)) (deriv (C i (b i p)) 0) 0 := by
    intro i p hp
    have hh := (hA i).contDiffAt ((hopen i).mem_nhds (hz i p hp))
    have hh' := hh.comp (x := (0 : ℝ)) (contDiffAt_const.prodMk contDiffAt_id)
    exact (hh'.differentiableAt (by simp)).hasDerivAt
  let idx : B → ι := fun x => Classical.choose (hcover x)
  let pt : B → E := fun x => Classical.choose (Classical.choose_spec (hcover x))
  have hpt : ∀ x, pt x ∈ U (idx x) ∧ b (idx x) (pt x) = x := fun x => Classical.choose_spec (Classical.choose_spec (hcover x))
  let L : ∀ x, F x := fun x => (e (idx x) x).symm (deriv (C (idx x) x) 0)
  have hL : ∀ x, HasDerivAt (C (idx x) x) (e (idx x) x (L x)) 0 := by
    intro x
    have hh := hd (idx x) (pt x) (hpt x).1
    rw [(hpt x).2] at hh
    simpa only [L, LinearEquiv.apply_symm_apply] using hh
  have hres : ∀ i p, p ∈ U i → HasDerivAt (C i (b i p)) (e i (b i p) (L (b i p))) 0 := by
    intro i p hp
    let x := b i p
    let T : V →ₗ[ℝ] V := (e i x).toLinearMap.comp (e (idx x) x).symm.toLinearMap
    have hT := T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hL x)
    simpa [T, x, C, Function.comp_def] using hT
  refine ⟨L, hres, ?_⟩
  intro i
  have hder : ContDiffOn ℝ ∞ (fun p => deriv (fun t => A i (p,t)) 0) (U i) := by
    intro p hp
    have hh := (hA i).contDiffAt ((hopen i).mem_nhds (hz i p hp))
    have hf : ContDiffAt ℝ ∞ (fun p => fderiv ℝ (fun t => A i (p,t)) 0) p :=
      hh.fderiv contDiffAt_const (by simp)
    have hh' := hf.clm_apply (contDiffAt_const (c := (1 : ℝ)))
    simpa only [deriv] using hh'.contDiffWithinAt (s := U i)
  apply hder.congr
  intro p hp
  exact (hres i p hp).deriv.symm
