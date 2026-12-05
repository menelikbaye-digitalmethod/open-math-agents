import OMAStatements.S_mo_301866
import Mathlib
open OMA.S_mo_301866 MvPolynomial Filter Topology
private lemma tangent (p : E) (hp : cone p) :
    C (p 1) * X 0 + C (p 0) * X 1 - C (2*p 2) * X 2 ∈ fat p := by
  let m := RingHom.ker (aeval p : R →ₐ[ℂ] ℂ).toRingHom
  have hm (i : Fin 3) : X i - C (p i) ∈ m := by simp [m, RingHom.mem_ker]
  have hq : q ∈ fat p := Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
  have prod (i j : Fin 3) : (X i-C (p i))*(X j-C (p j)) ∈ fat p := by
    apply Ideal.mem_sup_right
    rw [pow_two]
    exact Ideal.mul_mem_mul (hm i) (hm j)
  convert (fat p).add_mem ((fat p).sub_mem hq (prod 0 1)) (prod 2 2) using 1
  unfold q
  have he : C (p 0) * C (p 1) = (C (p 2) : R)^2 := by rw [← map_mul, ← map_pow, hp]
  rw [map_mul, map_ofNat]
  linear_combination he

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301866.main) := by
  rintro ⟨U,hU,h0,F,hc,hs,hi,hF⟩
  have key (a : E) (ha : cone a) (hna : a ≠ 0) :
      F 0 (C (a 1)*X 0 + C (a 0)*X 1 - C (2*a 2)*X 2) = 0 := by
    let L : R := C (a 1)*X 0 + C (a 0)*X 1 - C (2*a 2)*X 2
    have ct : Continuous (fun t : ℂ => t • a) := continuous_id.smul continuous_const
    have ht : Tendsto (fun t : ℂ => t • a) (𝓝[≠] 0) (𝓝 (0:E)) := by
      simpa using (ct.continuousAt (x := (0:ℂ))).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    have hu := ht.eventually (hU.mem_nhds h0)
    have hcone (t : ℂ) : cone (t • a) := by
      change (t*a 0)*(t*a 1) = (t*a 2)^2
      unfold cone at ha
      linear_combination t^2 * ha
    have hw := (hc L).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,hu.mono fun t h => ⟨h,hcone t⟩⟩)
    apply tendsto_nhds_unique hw
    apply tendsto_const_nhds.congr'
    filter_upwards [hu,self_mem_nhdsWithin] with t h hn
    have hn' : t ≠ 0 := hn
    have hh := (hF _ h (hcone t) (smul_ne_zero hn' hna) _).2 (tangent _ (hcone t))
    have eqn : C ((t • a) 1)*X 0 + C ((t • a) 0)*X 1 - C (2*(t • a) 2)*X 2 = t • L := by
      simp only [L, Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, map_mul]; ring
    rw [eqn,map_smul] at hh
    exact ((smul_eq_zero.mp hh).resolve_left hn').symm
  have h1 := key ![1,0,0] (by change 1*0 = (0:ℂ)^2; norm_num) (by intro h; simpa using congrFun h 0)
  have h2 := key ![0,1,0] (by change 0*1 = (0:ℂ)^2; norm_num) (by intro h; simpa using congrFun h 1)
  have h3 := key ![1,1,1] (by change 1*1 = (1:ℂ)^2; norm_num) (by intro h; simpa using congrFun h 0)
  simp at h1 h2
  simp [← smul_eq_C_mul,h1,h2] at h3
  have hx (i : Fin 3) : F 0 (X i) = 0 := by fin_cases i <;> assumption
  have hall (f : R) : ∃ c : ℂ, F 0 f = c • F 0 1 := by
    induction f using MvPolynomial.induction_on with
    | C c => exact ⟨c, by rw [← map_smul]; congr 1; simp [smul_eq_C_mul]⟩
    | add f g hf hg => obtain ⟨c,hc'⟩ := hf; obtain ⟨d,hd⟩ := hg; exact ⟨c+d,by rw [map_add,hc',hd,add_smul]⟩
    | mul_X f i _ => exact ⟨0,by rw [mul_comm,hi _ _ (hx i),zero_smul]⟩
  obtain ⟨f,hf⟩ := hs ![1,0,0]
  obtain ⟨g,hg⟩ := hs ![0,1,0]
  obtain ⟨c,h⟩ := hall f
  obtain ⟨d,j⟩ := hall g
  rw [hf] at h
  rw [hg] at j
  have h0' : 1 = c * F 0 1 0 := congrFun h 0
  have h1' : 0 = c * F 0 1 1 := congrFun h 1
  have j1 : 1 = d * F 0 1 1 := congrFun j 1
  rcases mul_eq_zero.mp h1'.symm with z|z
  · simp [z] at h0'
  · simp [z] at j1
