import OMAStatements.S_mo_500727
import Mathlib

open OMA.S_mo_500727

private lemma wt_add {n : ℕ} (w : Fin n → ℕ) (a b : Fin n → ℤ) : wt w (a+b) = wt w a + wt w b := by
  simp [wt, mul_add, Finset.sum_add_distrib]

private lemma wt_scale {n : ℕ} (w : Fin n → ℕ) (k : ℕ) (m : Fin n → ℤ) : wt w (k • m) = k * wt w m := by
  simp only [wt, Pi.smul_apply, nsmul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem OMA.solution : type_of% @OMA.S_mo_500727.main := by
  constructor
  · intro n _ w hw i m
    have hi : (0 : ℤ) < w i := by exact_mod_cast hw i
    constructor
    · rintro ⟨hm, hd⟩
      let a : Fin n → ℤ := fun j => if i = j then wt w m else 0
      refine ⟨w i, hw i, a, w i • m - a, by abel, ?_, ?_, ?_⟩
      · intro j
        dsimp [a]
        split <;> omega
      · intro j hj
        simp [a, Ne.symm hj, nsmul_eq_mul]
        exact mul_nonneg hi.le (hm j hj)
      · have ha : wt w a = w i * wt w m := by classical simp [wt, a, mul_ite]
        have h := wt_add w a (w i • m - a)
        rw [show a + (w i • m - a) = w i • m by abel, wt_scale, ha] at h
        omega
    · rintro ⟨k, hk, a, b, he, ha, hb, hz⟩
      have hk' : (0 : ℤ) < k := by exact_mod_cast hk
      constructor
      · intro j hj
        have h := congrFun he j
        simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply] at h
        exact nonneg_of_mul_nonneg_right (h ▸ add_nonneg (ha j) (hb j hj)) hk'
      · have h := congrArg (wt w) he
        rw [wt_scale, wt_add, hz, add_zero] at h
        have hpos : 0 ≤ wt w a := Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (ha j)
        exact nonneg_of_mul_nonneg_right (h ▸ hpos) hk'
  · dsimp only
    intro he
    have ht : ![-1,1] ∈ toricChart (![2,3] : Fin 2 → ℕ) 0 := by
      constructor
      · intro j hj
        fin_cases j <;> simp_all
      · norm_num [wt, Fin.sum_univ_two]
    rw [← he] at ht
    obtain ⟨a,b,hab,ha,hb,hz⟩ := ht
    have h0 := congrFun hab 0
    have h1 := congrFun hab 1
    norm_num [wt, Fin.sum_univ_two] at hz h0 h1
    have := ha 0
    have := ha 1
    have := hb 1 (by decide)
    omega
