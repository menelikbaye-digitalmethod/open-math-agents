import OMAStatements.S_mo_347708
import Mathlib
open OMA.S_mo_347708 Filter Topology Polynomial
private theorem curveMem (V : Set Pt) (f : ℂ → Pt) (hf : Continuous f)
    (h : ∀ t ≠ 0, (f t).1 ≠ 0 ∧ chart (f t) ∈ V) : f 0 ∈ strictChart V := by
  apply mem_closure_of_tendsto (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)))
  filter_upwards [self_mem_nhdsWithin] with t ht using h t ht

theorem OMA.solution : type_of% @OMA.S_mo_347708.main := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro f h
    simpa [x] using h
  · intro f ⟨q,h⟩
    have hq : (X : A)^2 ∣ q := by
      apply X_pow_dvd_iff.mpr
      intro d hd
      have hh := congrArg (fun p : A => p.coeff d) h
      simp only [y,x,← C_pow,coeff_C_mul] at hh
      have hz := X_pow_dvd_iff.mp (dvd_mul_right ((X : A)^2) f) d hd
      rw [hz] at hh
      simpa using hh.symm
    obtain ⟨s,hs⟩ := hq
    use s
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero : (X:A) ≠ 0))
    rw [hs] at h
    change X^2 * f = _ at h
    rw [h]; ring
  · intro f g h
    have hh := congrArg (fun p : A => (p.eval 0).eval 0) h
    simpa [x,y] using hh
  · ext ⟨u,v,z,w⟩
    simp only [Set.mem_inter_iff, graph, Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rz,rw⟩,hx,hy⟩
      have h₁ : u^2 = 0 := hx.symm.trans rz
      have h₂ : v^2 = 0 := hy.symm.trans rw
      simp [sq] at h₁ h₂
      exact ⟨h₁,h₂,rz,rw⟩
    · rintro ⟨rfl,rfl,rfl,rfl⟩
      simp
  · intro b
    constructor
    · apply curveMem _ (fun t => (t,b,0,0)) (by fun_prop)
      intro t ht
      simp [ht,chart,graph]
    · have h := curveMem (graph (fun u _ => u^2) (fun _ v => v^2)) (fun t => (t,b,t,t*b^2)) (by fun_prop) (by intro t ht; simp [ht,chart,graph]; constructor <;> ring)
      change ((0:ℂ),b,0,(0:ℂ)*b^2) ∈ _ at h
      rwa [zero_mul] at h
