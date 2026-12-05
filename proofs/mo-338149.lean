import OMAStatements.S_mo_338149
import Mathlib
open OMA.S_mo_338149
theorem OMA.solution : type_of% @OMA.S_mo_338149.main := by
  rintro ⟨C,hC,H⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*C) (by norm_num : (1:ℝ)<2)
  let p : ℕ × ℕ := (n,n)
  let a : Series := fun q => if q=p then 1 else 0
  have ha : Analytic 1 (1/2) a := by
    intro e he
    apply (Set.finite_singleton p).subset
    intro q hq
    by_contra h
    have hne : q ≠ p := h
    change e ≤ weight 1 (1/2) a q at hq
    simp [weight,a,hne] at hq
    linarith
  have hz : Analytic (1/2) 1 0 := by
    intro e he
    simpa [weight,not_le.mpr he] using (Set.finite_empty : (∅ : Set (ℕ × ℕ)).Finite)
  let t := (1/2:ℝ)^n
  have ht : 0 < t := by dsimp [t]; positivity
  have hb : Bound (1/2) (1/2) (a-0) (t*t) := by
    intro q
    by_cases h : q=p
    · subst q; simp [weight,a,p,t]
    · simp [weight,a,h]; positivity
  obtain ⟨u,v,_,_,hu,h1,h2⟩ := H a 0 ha hz _ hb
  have h3 := congrFun hu p
  change u p - v p = a p - 0 at h3
  simp [a] at h3
  have h4 := norm_sub_le (u p) (v p)
  rw [h3,norm_one] at h4
  specialize h1 p
  specialize h2 p
  change ‖u p‖ * 1^n * t ≤ C*(t*t) at h1
  change ‖v p‖ * t * 1^n ≤ C*(t*t) at h2
  simp only [one_pow,mul_one] at h1 h2
  have h5 : 1 ≤ 2*C*t := by nlinarith [mul_le_mul_of_nonneg_right h4 ht.le, mul_self_pos.mpr ht.ne']
  have hinv : t * 2^n = 1 := by dsimp [t]; rw [← mul_pow]; norm_num
  nlinarith [mul_le_mul_of_nonneg_right h5 (show (0:ℝ) ≤ 2^n by positivity), congrArg (fun z : ℝ => 2*C*z) hinv]
