import OMAStatements.S_mo_414397
import Mathlib

open OMA.S_mo_414397

private lemma hypLip (u v s : ℝ) (hs : 0 ≤ s) :
    |Real.sqrt (u^2+s) - Real.sqrt (v^2+s)| ≤ |u-v| := by
  let U := Real.sqrt (u^2+s)
  let V := Real.sqrt (v^2+s)
  have hU : U^2 = u^2+s := Real.sq_sqrt (by positivity)
  have hV : V^2 = v^2+s := Real.sq_sqrt (by positivity)
  have hh : (u*v+s)^2 ≤ (U*V)^2 := by
    rw [mul_pow,hU,hV]
    nlinarith [mul_nonneg hs (sq_nonneg (u-v))]
  have hp := le_of_sq_le_sq hh (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  change |U-V| ≤ |u-v|
  apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs,sq_abs]
  nlinarith

private lemma roundSq (x : ℝ) : (x - (round x : ℝ))^2 ≤ 1/4 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (abs_sub_round x)
  nlinarith [mul_nonneg (by linarith : 0 ≤ (1/2:ℝ)+(x-round x))
    (by linarith : 0 ≤ (1/2:ℝ)-(x-round x))]

theorem OMA.solution : type_of% @OMA.S_mo_414397.main := by
  intro d R hR
  have hdroot := Real.sq_sqrt (show 0 ≤ (d:ℝ)+1 by positivity)
  constructor
  · intro c
    let s := ∑ j : Fin d, (c j.succ - (round (c j.succ):ℝ))^2
    have hs : 0 ≤ s := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hsmax : s ≤ (d:ℝ)/4 := by
      calc
        s ≤ ∑ _j : Fin d, (1/4:ℝ) := Finset.sum_le_sum (fun j _ => roundSq _)
        _ = _ := by simp; ring
    by_cases cross : s ≤ R^2
    · let t := Real.sqrt (R^2-s)
      have ht : t^2 = R^2-s := Real.sq_sqrt (sub_nonneg.mpr cross)
      let k := round (c 0+t)
      let z : Fin (d+1) → ℤ := Fin.cons (α := fun _ => ℤ) k (fun j : Fin d => round (c j.succ))
      refine ⟨z, le_trans ?_ (le_max_left _ _)⟩
      have hr : radial c z = Real.sqrt (((k:ℝ)-c 0)^2+s) := by
        unfold radial; rw [Fin.sum_univ_succ]
        congr 1
        change (c 0-(k:ℝ))^2+s = _
        ring
      have hr' : Real.sqrt (t^2+s) = R := by rw [ht, sub_add_cancel, Real.sqrt_sq hR]
      rw [hr, ← hr']
      apply le_trans (hypLip _ _ _ hs)
      have hh := abs_sub_round (c 0+t)
      dsimp [k]
      convert hh using 1
      rw [← abs_neg ((c 0+t)-(round (c 0+t):ℝ))]; congr 1; ring
    · let z := fun i => round (c i)
      refine ⟨z, le_trans ?_ (le_max_right _ _)⟩
      have hr : radial c z = Real.sqrt ((c 0-(z 0:ℝ))^2+s) := by
        unfold radial; rw [Fin.sum_univ_succ]
      have hl : R ≤ radial c z := by
        rw [hr]; apply Real.le_sqrt_of_sq_le; linarith [sq_nonneg (c 0-(z 0:ℝ))]
      rw [abs_of_nonneg (sub_nonneg.mpr hl)]
      apply sub_le_sub_right
      rw [hr, Real.sqrt_le_iff]
      exact ⟨by positivity, by dsimp [z]; nlinarith [roundSq (c 0)]⟩
  · intro z
    apply le_trans _ (le_abs_self _)
    apply sub_le_sub_right
    apply Real.le_sqrt_of_sq_le
    have hh (i : Fin (d+1)) : (1/4:ℝ) ≤ (1/2-(z i:ℝ))^2 := by
      by_cases h : z i ≤ 0
      · have h' : (z i:ℝ) ≤ 0 := by exact_mod_cast h
        nlinarith [sq_nonneg (z i:ℝ)]
      · have h' : (1:ℝ) ≤ (z i:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ z i by omega)
        nlinarith [mul_nonneg (by linarith : 0 ≤ (z i:ℝ)) (sub_nonneg.mpr h')]
    calc
      (Real.sqrt ((d:ℝ)+1)/2)^2 = ∑ _i : Fin (d+1), (1/4:ℝ) := by simp; nlinarith
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hh i)
