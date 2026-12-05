import OMAStatements.S_mo_476454
import Mathlib
open Set Complex OMA.S_mo_476454
open scoped Topology Real

theorem OMA.solution : type_of% @OMA.S_mo_476454.main := by
  rintro K c r hclosed hc hr hr' hK ⟨f,g,hf,hg,hm,hn,hi⟩
  have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hd := ho.sdiff hclosed
  have hne : ∀ z ∈ H, f z - c ≠ 0 := by
    intro z hz h
    exact (hm hz).2 ((sub_eq_zero.mp h).symm ▸ hc)
  have hf' := hf.deriv ho
  obtain ⟨P,hP⟩ := (convex_halfSpace_im_gt 0).exists_forall_hasDerivWithinAt (hf'.div (hf.sub_const c) hne)
  have hp : ∀ z ∈ H \ K, HasDerivAt (P ∘ g) (1 / (z-c)) z := by
    intro z hz
    have hg' := ((hg z hz).differentiableAt (hd.mem_nhds hz)).hasDerivAt
    have hfz := ((hf _ (hn hz)).differentiableAt (ho.mem_nhds (hn hz))).hasDerivAt
    have he : deriv f (g z) * deriv g z = 1 := by
      apply (hfz.comp z hg').unique
      exact (hasDerivAt_id z).congr_of_eventuallyEq ((hd.eventually_mem hz).mono fun x hx => hi hx)
    have h := ((hP _ (hn hz)).hasDerivAt (ho.mem_nhds (hn hz))).comp z hg'
    change HasDerivAt _ (deriv f (g z) / (f (g z) - c) * deriv g z) _ at h
    rwa [hi hz, div_mul_eq_mul_div, he] at h
  have hs : ∀ z ∈ Metric.sphere c r, z ∈ H \ K := by
    intro z hz
    have hz' := Metric.mem_sphere.mp hz
    constructor
    · change 0 < z.im
      have h := Complex.abs_im_le_norm (z-c)
      rw [Complex.sub_im, ← dist_eq_norm, hz'] at h
      linarith [(abs_le.mp h).1]
    · intro hzK
      have := Metric.mem_ball.mp (hK hzK)
      linarith
  let F := (P ∘ g) ∘ circleMap c r
  have hF (t : ℝ) : HasDerivAt F I t := by
    have h := (hp _ (hs _ (circleMap_mem_sphere c hr.le t))).comp t (hasDerivAt_circleMap c r t)
    convert h using 1 <;> try rfl
    simp [circleMap, mul_comm, mul_assoc]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2*Real.pi) (fun t _ => hF t) intervalIntegrable_const
  simp [F, circleMap] at hh
