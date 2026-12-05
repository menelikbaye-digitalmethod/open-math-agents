import OMAStatements.S_mo_318808
import Mathlib
open OMA.S_mo_318808

theorem OMA.solution : type_of% @OMA.S_mo_318808.main := by
  intro W V _ _ _ _ A hA d μ I hI g f hf hg S B stable t ht
  haveI : Finite A.range := hA.to_subtype
  obtain ⟨m, hm, he₀⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (A.rangeRestrict g⁻¹))
  have he : A g⁻¹ ^ m = 1 := congrArg Subtype.val he₀
  refine ⟨m, hm, ?_⟩
  unfold localValue at ht
  obtain ⟨x, hx0, hx⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.det_eq_zero_iff_ker_ne_bot.mp ht)
  have heq : (t / (μ : ℂ)^f) • A g⁻¹ (x : V) = x := by
    have hh := congrArg Subtype.val (LinearMap.mem_ker.mp hx0)
    change (x : V) - t • (((μ : ℂ) ^ (d g⁻¹).toAdd) • A g⁻¹ (x : V)) = 0 at hh
    rw [sub_eq_zero, smul_smul] at hh
    rw [map_inv] at hh
    change (x : V) = (t * (μ : ℂ) ^ (-(d g).toAdd)) • A g⁻¹ (x : V) at hh
    simpa [hg, zpow_neg, div_eq_mul_inv] using hh.symm
  have iter (n : ℕ) : (t / (μ : ℂ)^f)^n • (A g⁻¹ ^ n) (x : V) = x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ (A g⁻¹), LinearEquiv.mul_apply, mul_smul, ← map_smul, heq, ih]
  have hh := iter m
  rw [he] at hh
  have hxn : (x : V) ≠ 0 := fun e => hx (Subtype.ext e)
  apply smul_left_injective ℂ hxn
  simpa using hh
