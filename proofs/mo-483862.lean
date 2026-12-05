import OMAStatements.S_mo_483862
import Mathlib
open OMA.S_mo_483862
private lemma cmul (L : ℝ →ₗ[ℚ] ℝ) (x y : ℝ) : candidate L (x*y) = candidate L x * candidate L y := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [candidate,hx,hy,Real.log_mul,Real.exp_add]
 theorem OMA.solution : type_of% @OMA.S_mo_483862.main := by
  intro N
  constructor
  · rintro ⟨hz,hp,hm,hu,hq⟩
    have ho : N 1 = 1 := by simpa using hq 1 (by decide)
    have hn : N (-1) = 1 := by simpa using hq (-1) (by decide)
    have hab (x : ℝ) : N |x| = N x := by
      rcases le_total 0 x with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,← neg_one_mul,hm,hn,one_mul]
    let A : ℝ →+ ℝ := { toFun := fun x => Real.log (N (Real.exp x)), map_zero' := by simp [ho], map_add' := by intro x y; rw [Real.exp_add,hm,Real.log_mul (hp _ (Real.exp_pos x).ne').ne' (hp _ (Real.exp_pos y).ne').ne'] }
    let L := A.toRatLinearMap
    have he (x : ℝ) (hx : x ≠ 0) : L (Real.log x) = Real.log (N x) := by
      change Real.log (N (Real.exp (Real.log x))) = _
      rw [Real.exp_log_eq_abs hx,hab]
    have eqn : N = candidate L := by
      funext x; by_cases hx : x = 0
      · simp [candidate,hx,hz]
      · simp [candidate,hx,he x hx,Real.exp_log (hp x hx)]
    refine ⟨L,⟨?_,?_,eqn⟩,?_⟩
    · intro q h; rw [he _ (by exact_mod_cast h),hq q h,Real.log_one]
    · intro t ht hs H
      rw [he _ ht] at H; rw [he _ hs]; apply Real.log_nonpos (hp _ hs).le
      have h := hu 1 t
      rw [ho,max_eq_left ((Real.log_nonpos_iff (hp t ht).le).mp H)] at h
      exact h
    · rintro M ⟨_,_,h⟩; ext x
      have e := congrFun (h.symm.trans eqn) (Real.exp x)
      simpa [candidate,Real.exp_ne_zero] using e
  · rintro ⟨L,⟨hq,ht,rfl⟩,_⟩
    let n := candidate L
    have pos (x : ℝ) (hx : x ≠ 0) : 0 < n x := by simpa [n,candidate,hx] using Real.exp_pos (L (Real.log x))
    have zero : n 0 = 0 := by simp [n,candidate]
    have bound (x y : ℝ) (h : n y ≤ n x) : n (x+y) ≤ n x := by
      by_cases hx : x = 0
      · simpa [hx,zero] using h
      by_cases hy : y = 0
      · simp [hy]
      let t := y/x
      have ht0 : t ≠ 0 := div_ne_zero hy hx
      have e : x*t = y := by dsimp [t]; field_simp
      have f : x*(1+t) = x+y := by rw [mul_add,mul_one,e]
      have a : n x * n t ≤ n x * 1 := by rw [mul_one,←cmul,e]; exact h
      have k := (le_of_mul_le_mul_left a (pos x hx))
      have m : n (1+t) ≤ 1 := by
        by_cases hs : 1+t = 0
        · simp [hs,zero]
        · simp only [n,candidate,if_neg ht0,Real.exp_le_one_iff] at k
          simpa [n,candidate,hs] using ht t ht0 hs k
      rw [←f,show n (x*(1+t)) = n x * n (1+t) from cmul _ _ _]; simpa using mul_le_mul_of_nonneg_left m (pos x hx).le
    refine ⟨zero,pos,cmul L,?_,?_⟩
    · change ∀ x y, n (x+y) ≤ max (n x) (n y); intro x y
      rcases le_total (n x) (n y) with h|h
      · rw [max_eq_right h,add_comm]; exact bound _ _ h
      · rw [max_eq_left h]; exact bound _ _ h
    · intro q h; simp [candidate,show (q:ℝ) ≠ 0 by exact_mod_cast h,hq q h]
