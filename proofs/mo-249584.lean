import OMAStatements.S_mo_249584
import Mathlib
open OMA.S_mo_249584
private lemma bound (j : ℤ) : (1/2:ℝ)^2 ≤ (1/2+(j:ℝ))^2 := by
  by_cases H : 0 ≤ j
  · have H' : (0:ℝ) ≤ j := by exact_mod_cast H
    nlinarith [sq_nonneg (j:ℝ)]
  · have H' : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    nlinarith [mul_nonneg (show 0 ≤ -(j:ℝ) by linarith) (show 0 ≤ -(j:ℝ)-1 by linarith)]
private lemma off (y : ℝ) (hy : y ≠ 0) (k : ℤ) : clear (1/4) 0 (1/2) y k := by
  intro t ht n eq
  have h := congrArg Prod.snd eq
  change t*y = 0 at h
  have T := (mul_eq_zero.mp h).resolve_right hy
  have f := congrArg Prod.fst eq
  change t* _ = 1/4+(n:ℝ) at f
  rw [T,zero_mul] at f
  have : (4:ℝ)*n = -1 := by linarith
  have : 4*n = -1 := by exact_mod_cast this
  omega
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249584.main) := by
  intro all
  have good : clear (1/4) 0 (1/2) 0 (-1) := by
    intro t ht n eq
    have f := congrArg Prod.fst eq
    change t*(1/2+((-1:ℤ):ℝ)) = 1/4+(n:ℝ) at f
    norm_num at f
    rcases ht with ⟨hl,hu⟩
    by_cases hn : n ≥ 0
    · have : (n:ℝ) ≥ 0 := by exact_mod_cast hn
      linarith
    · have : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      linarith
  have best : shortest (1/4) 0 (1/2) 0 (-1) := ⟨good, fun j => by push_cast; nlinarith [bound j]⟩
  have unique : ∃! k, shortest (1/4) 0 (1/2) 0 k := by
    refine ⟨-1,best,?_⟩
    intro j hj
    have h := hj.2 (-1)
    norm_num at h
    have lo : (-1:ℝ) ≤ j := by nlinarith [sq_nonneg ((j:ℝ)+1)]
    have hi : (j:ℝ) ≤ 0 := by nlinarith [sq_nonneg (j:ℝ)]
    have L : -1 ≤ j := by exact_mod_cast lo
    have U : j ≤ 0 := by exact_mod_cast hi
    by_contra hn
    have J : j = 0 := by omega
    subst j
    apply hj.1 (1/2) (by constructor <;> norm_num) 0
    norm_num
  obtain ⟨h,hn,_,⟨k,hk,uk⟩,_⟩ := all (1/4) 0 (1/2) 0 0 1 (by norm_num) unique
  simp only [mul_zero,add_zero,mul_one,zero_add] at uk
  have A := uk 0 ⟨off h hn 0, fun j => by push_cast; nlinarith [bound j]⟩
  have B := uk (-1) ⟨off h hn (-1), fun j => by push_cast; nlinarith [bound j]⟩
  omega
