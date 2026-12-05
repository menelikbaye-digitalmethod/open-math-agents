import OMAStatements.S_mo_438941
import Mathlib

open Metric Set Module
open scoped Manifold ContDiff RealInnerProductSpace EuclideanSpace

namespace D8Sphere
noncomputable section
abbrev E := EuclideanSpace ℝ (Fin 3)
lemma sphere_indep (x y z : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    LinearIndependent ℝ ![y-x,z-x] := by
  rw [LinearIndependent.pair_iff' (sub_ne_zero.mpr hxy.symm)]
  intro a ha
  have hline : z ∈ line[ℝ,x,y] := by
    have hh : (z-x)+ᵥx ∈ line[ℝ,x,y] :=
      vadd_left_mem_affineSpan_pair.mpr ⟨a,ha⟩
    simpa using hh
  let s : EuclideanGeometry.Sphere E := ⟨0,1⟩
  have hxs : x ∈ s := by simpa [s,EuclideanGeometry.mem_sphere,dist_zero_right] using hx
  have hys : y ∈ s := by simpa [s,EuclideanGeometry.mem_sphere,dist_zero_right] using hy
  have hzs : z ∈ s := by simpa [s,EuclideanGeometry.mem_sphere,dist_zero_right] using hz
  have hy' := (s.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair hxs
    (right_mem_affineSpan_pair ℝ x y)).mpr hys
  have hz' := (s.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair hxs hline).mpr hzs
  rcases hy' with h|h
  · exact hxy h.symm
  rcases hz' with hz'|hz'
  · exact hxz hz'.symm
  exact hyz (h.trans hz'.symm)

lemma parallel (x y z n d : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hn : n ≠ 0)
    (hny : ⟪n,y-x⟫=0) (hnz : ⟪n,z-x⟫=0)
    (hdy : ⟪d,y-x⟫=0) (hdz : ⟪d,z-x⟫=0) :
    ∃ a : ℝ, a • n = d := by
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range ![y-x,z-x])
  have hdim : finrank ℝ W=2 := by
    simpa [W] using finrank_span_eq_card (sphere_indep x y z hx hy hz hxy hxz hyz)
  have hm (v : E) (hvy : ⟪v,y-x⟫=0) (hvz : ⟪v,z-x⟫=0) : v ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    change u ∈ Submodule.span ℝ (Set.range ![y-x,z-x]) at hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i,rfl⟩ := hu
      fin_cases i <;> simp [hvy,hvz]
    | zero => simp
    | add u v hu hv ihu ihv => simp [inner_add_right,ihu,ihv]
    | smul a u hu ihu => simp [inner_smul_right,ihu]
  have hdim' : finrank ℝ Wᗮ=1 := by
    have hh := W.finrank_add_finrank_orthogonal
    rw [hdim,finrank_euclideanSpace_fin] at hh
    omega
  have he := eq_span_singleton_of_mem_of_finrank_eq_one hdim' (hm n hny hnz) hn
  exact Submodule.mem_span_singleton.mp (he ▸ hm d hdy hdz)
open OMA.S_mo_438941
noncomputable def u (x : S2) : ℝ :=
  (x : E) 0+(x : E) 1+(x : E) 2+((x : E) 1)^2+2*((x : E) 2)^2
lemma u_smooth : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ u := by
  have hc (i : Fin 3) : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun x : S2 => (x : E) i) :=
    ((EuclideanSpace.proj i).contDiff.contMDiff).comp contMDiff_coe_sphere
  exact (((hc 0).add (hc 1)).add (hc 2)).add ((hc 1).pow 2) |>.add
    ((contMDiff_const (c:=(2:ℝ))).mul ((hc 2).pow 2))
lemma deriv_value (x n : S2) (h : ⟪(n:E),(x:E)⟫=0) :
    normalDerivative u x n h=(n:E) 0+(n:E) 1+(n:E) 2+
      2*(n:E) 1*(x:E) 1+4*(n:E) 2*(x:E) 2 := by
  have hc (i : Fin 3) : HasDerivAt (fun t : ℝ => (normalCurve x n h t : E) i) ((n:E) i) 0 := by
    change HasDerivAt (fun t : ℝ => Real.cos t*(x:E) i+Real.sin t*(n:E) i) _ 0
    convert! ((Real.hasDerivAt_cos 0).mul_const ((x:E) i)).add
      ((Real.hasDerivAt_sin 0).mul_const ((n:E) i)) using 1 <;> simp
  have hh := ((((hc 0).add (hc 1)).add (hc 2)).add ((hc 1).pow 2)).add
    (((hc 2).pow 2).const_mul 2)
  unfold normalDerivative
  convert! hh.deriv using 1 <;> simp [u,normalCurve] <;> ring

noncomputable def dvec (n : E) : E := !₂[0,n 1,2*n 2]
lemma zero_imp (x n : S2) (h : ⟪(n:E),(x:E)⟫=0)
    (hz : normalDerivative u x n h=0) :
    (n:E) 0+(n:E) 1+(n:E) 2+2*⟪dvec n,(x:E)⟫=0 := by
  rw [deriv_value] at hz
  simp [dvec,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
  nlinarith [hz]

lemma no_three (n x y z : S2) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : ⟪(n:E),(x:E)⟫=0) (hy : ⟪(n:E),(y:E)⟫=0) (hz : ⟪(n:E),(z:E)⟫=0)
    (hxd : normalDerivative u x n hx=0) (hyd : normalDerivative u y n hy=0)
    (hzd : normalDerivative u z n hz=0) : False := by
  have hun (v : S2) : ‖(v:E)‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using v.property
  have hn : (n:E) ≠ 0 := by intro hn; have := hun n; simp [hn] at this
  have hdy := zero_imp y n hy hyd
  have hdx := zero_imp x n hx hxd
  have hdz := zero_imp z n hz hzd
  obtain ⟨a,ha⟩ := parallel x y z n (dvec n) (hun x) (hun y) (hun z)
    (fun h => hxy (Subtype.ext h)) (fun h => hxz (Subtype.ext h)) (fun h => hyz (Subtype.ext h)) hn
    (by simp [inner_sub_right,hx,hy]) (by simp [inner_sub_right,hx,hz])
    (by rw [inner_sub_right]; linarith) (by rw [inner_sub_right]; linarith)
  have hsum : (n:E) 0+(n:E) 1+(n:E) 2=0 := by
    have hh : ⟪dvec n,(x:E)⟫=0 := by rw [← ha,real_inner_smul_left,hx,mul_zero]
    linarith
  have h0 := congrArg (fun v : E => v 0) ha
  have h1 := congrArg (fun v : E => v 1) ha
  have h2 := congrArg (fun v : E => v 2) ha
  change a*(n:E) 0=0 at h0
  change a*(n:E) 1=(n:E) 1 at h1
  change a*(n:E) 2=2*(n:E) 2 at h2
  have hall : (n:E) 0=0 ∧ (n:E) 1=0 ∧ (n:E) 2=0 := by
    by_cases hn0 : (n:E) 0=0
    · by_cases hn1 : (n:E) 1=0
      · exact ⟨hn0,hn1,by linarith⟩
      · have ha1 : a=1 := by
          have hh : (a-1)*(n:E) 1=0 := by nlinarith
          have := (mul_eq_zero.mp hh).resolve_right hn1
          linarith
        rw [ha1] at h2
        have hn2 : (n:E) 2=0 := by linarith
        exact ⟨hn0,by linarith,hn2⟩
    · have ha0 : a=0 := (mul_eq_zero.mp h0).resolve_right hn0
      rw [ha0] at h1 h2
      exact ⟨by linarith,by linarith,by linarith⟩
  apply hn
  ext i
  fin_cases i <;> simp [hall.1,hall.2.1,hall.2.2]
lemma full : ¬ (type_of% @OMA.S_mo_438941.main) := by
  intro h
  obtain ⟨n,x,y,z,hxy,hxz,hyz,hx,hy,hz,hxd,hyd,hzd⟩ := h u u_smooth
  exact no_three n x y z hxy hxz hyz hx hy hz hxd hyd hzd
end
end D8Sphere


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438941.main) := D8Sphere.full
