import OMAStatements.S_mo_230438
import Mathlib

open Set Filter
open OMA.S_mo_230438

private noncomputable def G (x : ℝ) : ℝ := (99*x+x^3)/100

private theorem G_strict : StrictMonoOn G (Icc 0 1) := by
  intro a ha b hb hab
  have hp : a^3 ≤ b^3 := pow_le_pow_left₀ ha.1 hab.le 3
  dsimp [G]
  linarith

private theorem roots (x : ℝ) (hx : x ∈ Icc 0 1) :
    ∃ y ∈ Icc (0:ℝ) 1, G y = 1-x := by
  apply intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) (show ContinuousOn G (Icc 0 1) by unfold G; fun_prop)
  simp [G]
  constructor <;> linarith [hx.1,hx.2]

private noncomputable def H (x : ℝ) : ℝ :=
  if hx : x ∈ Icc (0:ℝ) 1 then 1 - Classical.choose (roots x hx) else 0

private theorem H_property (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    H x ∈ Icc (0:ℝ) 1 ∧ G (1-H x) = 1-x := by
  have h := Classical.choose_spec (roots x hx)
  simp only [H, dif_pos hx]
  constructor
  · constructor <;> linarith [h.1.1,h.1.2]
  · convert h.2 using 1 <;> ring

private theorem H_value (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hG : G y = 1-x) : H x = 1-y := by
  have hh := H_property x hx
  have hmem : 1-H x ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [hh.1.1,hh.1.2]
  have heq : 1-H x = y := G_strict.injOn hmem hy (hh.2.trans hG.symm)
  linarith

private theorem G_pgf : IsPGF G := by
  let q : ℕ → ℝ := fun k => (if k = 1 then 99/100 else 0) + (if k = 3 then 1/100 else 0)
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp [q]
    split_ifs <;> norm_num
  · norm_num [q]
  · have h1 := hasSum_ite_eq (1 : ℕ) (99/100 : ℝ)
    have h3 := hasSum_ite_eq (3 : ℕ) (1/100 : ℝ)
    convert h1.add h3 using 1 <;> norm_num [q]
  · intro x hx
    have h1 := hasSum_ite_eq (1 : ℕ) ((99/100 : ℝ)*x)
    have h3 := hasSum_ite_eq (3 : ℕ) ((1/100 : ℝ)*x^3)
    convert h1.add h3 using 1
    · ext k
      dsimp [q]
      split_ifs <;> simp_all
    · dsimp [G]
      ring

private theorem pgf_inequality (F : ℝ → ℝ) (hF : IsPGF F) :
    F (20288/100000) / (20288/100000) ≤
      (10069/20186) * (F (10171/100000) / (10171/100000)) +
      (10117/20186) * (F (30357/100000) / (30357/100000)) := by
  obtain ⟨q,hq,hq0,hsum,hval⟩ := hF
  have h1 := (hval (10171/100000) (by norm_num)).div_const (10171/100000)
  have h2 := (hval (20288/100000) (by norm_num)).div_const (20288/100000)
  have h3 := (hval (30357/100000) (by norm_num)).div_const (30357/100000)
  apply hasSum_le ?_ h2 ((h1.mul_left (10069/20186)).add (h3.mul_left (10117/20186)))
  intro k
  cases k with
  | zero => simp [hq0]
  | succ k =>
    have hp := (convexOn_pow k (𝕜 := ℝ)).2
      (show (10171/100000 : ℝ) ∈ Ici 0 by norm_num)
      (show (30357/100000 : ℝ) ∈ Ici 0 by norm_num)
      (show (0:ℝ) ≤ 10069/20186 by norm_num)
      (show (0:ℝ) ≤ 10117/20186 by norm_num)
      (show (10069/20186 : ℝ) + 10117/20186 = 1 by norm_num)
    have hx : (10069/20186 : ℝ) * (10171/100000) +
        (10117/20186) * (30357/100000) = 20288/100000 := by norm_num
    simp only [smul_eq_mul, hx] at hp
    have hmul := mul_le_mul_of_nonneg_left hp (hq (k+1))
    simp only [pow_succ] at ⊢
    field_simp
    nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230438.main) := by
  intro h
  have hp : IsPGF H := h G H G_pgf H_property
  have h1 : H (10171/100000) = 1/10 := by
    have hh := H_value (10171/100000) (9/10) (by norm_num) (by norm_num) (by norm_num [G])
    linarith
  have h2 : H (20288/100000) = 2/10 := by
    have hh := H_value (20288/100000) (8/10) (by norm_num) (by norm_num) (by norm_num [G])
    linarith
  have h3 : H (30357/100000) = 3/10 := by
    have hh := H_value (30357/100000) (7/10) (by norm_num) (by norm_num) (by norm_num [G])
    linarith
  have hi := pgf_inequality H hp
  rw [h1,h2,h3] at hi
  norm_num at hi