import OMAStatements.S_mo_300692
import Mathlib
open OMA.S_mo_300692
private theorem linear_zero (z : ℂ) (hz : 0 < z.im) (p q : ℤ)
    (h : (p : ℂ) * z + (q : ℂ) = 0) : p = 0 ∧ q = 0 := by
  have hi := congrArg Complex.im h
  simp [Complex.add_im, Complex.mul_im] at hi
  have hp : p = 0 := hi.resolve_right (ne_of_gt hz)
  subst p
  simp at h
  exact ⟨rfl, h⟩
private theorem norm_formula (A B C : ℤ) (z : ℂ) (hz : 0 < z.im) (hA : A ≠ 0)
    (h : (A : ℂ) * z^2 + (B : ℂ) * z + (C : ℂ) = 0) (u v : ℤ) :
    let x := (u : ℂ) + (v : ℂ) * ((A : ℂ) * z)
    x * (starRingEnd ℂ) x = ((u*u - B*u*v + A*C*v*v : ℤ) : ℂ) := by
  let w : ℂ := (A : ℂ) * z
  have hw : w^2 + (B : ℂ)*w + (A : ℂ)*(C : ℂ) = 0 := by
    dsimp [w]
    linear_combination (A : ℂ) * h
  have hwi : w.im ≠ 0 := by
    simp [w, Complex.mul_im, show (A : ℝ) ≠ 0 by exact_mod_cast hA, ne_of_gt hz]
  have hc : w ≠ (starRingEnd ℂ) w := by
    intro e
    have hi := congrArg Complex.im e
    simp at hi
    apply hwi
    linarith
  have hw' : ((starRingEnd ℂ) w)^2 + (B : ℂ)*(starRingEnd ℂ) w + (A : ℂ)*(C : ℂ) = 0 := by
    simpa only [map_add, map_mul, map_pow, map_intCast, map_zero] using congrArg (starRingEnd ℂ) hw
  have hs : w + (starRingEnd ℂ) w + (B : ℂ) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hc)
    linear_combination hw - hw'
  have hp : w * (starRingEnd ℂ) w - (A : ℂ)*(C : ℂ) = 0 := by
    linear_combination w * hs - hw
  change ((u : ℂ) + (v : ℂ) * w) * (starRingEnd ℂ) ((u : ℂ) + (v : ℂ) * w) = _
  simp only [map_add, map_mul, map_intCast]
  push_cast
  linear_combination (u : ℂ) * (v : ℂ) * hs + (v : ℂ)^2 * hp
 theorem OMA.solution : type_of% @OMA.S_mo_300692.main := by
  intro A B C m z hz hA hg h hm
  have bez : ∃ x y t : ℤ, A*x + B*y + C*t = 1 := by
    let g : ℤ := A.gcd B
    have h₁ := Int.gcd_eq_gcd_ab A B
    have h₂ := Int.gcd_eq_gcd_ab g C
    change g.gcd C = 1 at hg
    rw [hg] at h₂
    exact ⟨A.gcdA B * g.gcdA C, A.gcdB B * g.gcdA C, g.gcdB C, by
      change g = _ at h₁
      push_cast at h₂
      linear_combination -g.gcdA C * h₁ - h₂⟩
  constructor
  · rintro ⟨M, hdet, hn, hf⟩
    let a := M 0 0
    let b := M 0 1
    let c := M 1 0
    let d := M 1 1
    have det : a*d - b*c = m := by simpa [Matrix.det_fin_two, a, b, c, d] using hdet
    have eq : (c : ℂ)*z^2 + ((d-a : ℤ) : ℂ)*z + ((-b : ℤ) : ℂ) = 0 := by
      have e := (div_eq_iff hn).mp hf
      change (a : ℂ)*z + (b : ℂ) = z*((c : ℂ)*z + (d : ℂ)) at e
      push_cast
      linear_combination -e
    have el : ((A*(d-a)-c*B : ℤ) : ℂ)*z + ((A*(-b)-c*C : ℤ) : ℂ) = 0 := by
      push_cast at eq ⊢
      linear_combination (A : ℂ)*eq - (c : ℂ)*h
    obtain ⟨eB, eC⟩ := linear_zero z hz _ _ el
    obtain ⟨x,y,t,ht⟩ := bez
    let v := c*x + (d-a)*y + (-b)*t
    have ec : A*v = c := by
      dsimp [v]
      linear_combination c*ht + y*eB + t*eC
    have ed : d-a = B*v := by
      apply (mul_left_cancel₀ hA : A * (d-a) = A * (B*v) → _)
      linear_combination eB - B*ec
    have eb : -b = C*v := by
      apply (mul_left_cancel₀ hA : A * (-b) = A * (C*v) → _)
      linear_combination eC - C*ec
    refine ⟨(d : ℂ) + (v : ℂ)*((A : ℂ)*z), ⟨d,v,rfl⟩, ?_⟩
    rw [norm_formula A B C z hz hA h d v]
    exact_mod_cast (show d*d-B*d*v+A*C*v*v = m by
      linear_combination det + d*ed - c*eb + C*v*ec)
  · rintro ⟨x, ⟨u,v,rfl⟩, hnorm⟩
    rw [norm_formula A B C z hz hA h u v] at hnorm
    have hn : (u : ℂ) + (v : ℂ)*((A : ℂ)*z) ≠ 0 := by
      intro e
      have en := norm_formula A B C z hz hA h u v
      dsimp at en
      rw [e, zero_mul, hnorm] at en
      exact (ne_of_gt hm) (by exact_mod_cast en.symm)
    refine ⟨!![u-B*v, -C*v; A*v, u], ?_, ?_⟩
    · rw [Matrix.det_fin_two]
      change (u-B*v)*u - (-C*v)*(A*v) = m
      have he : u*u-B*u*v+A*C*v*v = m := by exact_mod_cast hnorm
      linear_combination he
    · have hden : ((↑(A*v) : ℂ)*z + (u : ℂ)) ≠ 0 := by
        convert hn using 1 <;> push_cast <;> ring
      refine ⟨hden, ?_⟩
      change (((u-B*v : ℤ) : ℂ)*z + ((-C*v : ℤ) : ℂ)) / (((A*v : ℤ) : ℂ)*z + (u : ℂ)) = z
      apply (div_eq_iff hden).2
      push_cast
      linear_combination -(v : ℂ)*h
