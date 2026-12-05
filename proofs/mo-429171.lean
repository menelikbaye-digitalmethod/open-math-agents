import OMAStatements.S_mo_429171
import Mathlib
open OMA.S_mo_429171

theorem OMA.solution : type_of% @OMA.S_mo_429171.main := by
 classical
 intro a b c d ha ha' hb hb' hc hc' hd hd' h
 dsimp only
 have hs : angle (a+b) (c+d) + angle (a+c) (b+d) + angle (a+d) (b+c) < 1 := by
  unfold angle
  simp only [min_def]
  split <;> split <;> split <;> linarith
 refine ⟨hs, ?_⟩
 intro n X Y _ _ _ f e u hn hf hr ht
 have key : (∑ x : X, (e x : ℝ)*(1-u (f x))) = (n:ℝ)*∑ y : Y, (1-u y) := by
  calc
   _ = ∑ x : X, ∑ y : Y, (if f x = y then (e x : ℝ) else 0)*(1-u y) := by simp [ite_mul]
   _ = ∑ y : Y, (∑ x : X, (if f x = y then (e x : ℝ) else 0))*(1-u y) := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
   _ = _ := by simp only [hf, Finset.mul_sum]
 have eq : (∑ x : X, (e x : ℝ)*(1-u (f x))) = (∑ x : X, ((e x : ℝ)-1)) + ∑ x : X, (1-(e x : ℝ)*u (f x)) := by
  rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
 rw [hr, ht, key] at eq
 have hp : (0:ℝ) < n := by exact_mod_cast hn
 by_contra! hh
 nlinarith [mul_nonneg hp.le hh]
