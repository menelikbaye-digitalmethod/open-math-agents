import OMAStatements.S_arxiv_1811_06382

/-!
Counterexample 3.10 of Leake and Ryder, arXiv:1811.06382. With the convolution
coefficients recomputed from Definition 3.3, the violating direction is the
second coordinate.
-/

namespace OMA.P_arxiv_1811_06382

open OMA.S_arxiv_1811_06382
open scoped BigOperators

noncomputable def p : MultiAffine 3 := fun s =>
  if 0 ∈ s then
    if 1 ∈ s then if 2 ∈ s then 8 / 21 else 80 / 21
    else if 2 ∈ s then 1 else 4
  else if 1 ∈ s then if 2 ∈ s then 27 / 7 else 4
  else 4

lemma sets3 : (Finset.univ : Finset (Fin 3)).powerset =
    {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide

lemma eval_p {R : Type*} [Field R] [Algebra ℝ R] (x : Fin 3 → R) :
    evaluate p x = 8 / 21 * x 0 * x 1 * x 2 + 80 / 21 * x 0 * x 1 +
      x 0 * x 2 + 27 / 7 * x 1 * x 2 + 4 * x 0 + 4 * x 1 + 4 * x 2 + 4 := by
  classical
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap ℝ R).injective
  simp (disch := decide) only [evaluate, sets3, Finset.sum_insert, Finset.prod_insert,
    Finset.sum_singleton, Finset.prod_singleton, Finset.prod_empty, p, if_pos, if_neg,
    map_div₀, map_ofNat, map_one]
  ring

lemma stable_p : RealStable p := by
  intro z hz hp
  let x := z 0
  let y := z 1
  let A : ℂ := (80 / 21) * x * y + 4 * x + 4 * y + 4
  let B : ℂ := (8 / 21) * x * y + x + (27 / 7) * y + 4
  have heq : A + z 2 * B = 0 := by
    rw [eval_p] at hp
    convert hp using 1 <;> dsimp [A, B, x, y] <;> ring
  have hIm : (A * star B).im =
      16 / 7 * x.im ^ 2 * y.im + 1936 / 147 * x.im * y.im ^ 2 +
      4 / 147 * x.im * (22 * y.re + 21) ^ 2 +
      4 / 7 * y.im * (2 * x.re + 1) ^ 2 := by
    simp [A, B, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]
    ring
  have hx : 0 < x.im := hz 0
  have hy : 0 < y.im := hz 1
  have hpos : 0 < (A * star B).im := by rw [hIm]; positivity
  have hneg : (A * star B).im = -(z 2).im * Complex.normSq B := by
    have hA : A = -(z 2 * B) := eq_neg_of_add_eq_zero_left heq
    rw [hA]
    simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  have hz2 := hz 2
  have hsq := Complex.normSq_nonneg B
  rw [hneg] at hpos
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz2.le) hsq)) hpos

lemma above_p (i : Fin 3) : Above p (negUnit i) := by
  right
  intro u hu
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  rw [eval_p]
  apply ne_of_gt
  fin_cases i
  · simp [negUnit, Pi.add_apply]
    calc
      0 < 8 / 21 * u 0 * u 1 * u 2 + 80 / 21 * u 0 * u 1 +
          u 0 * u 2 + 4 * u 0 + 73 / 21 * u 1 * u 2 +
          4 / 21 * u 1 + 3 * u 2 := by positivity
      _ = _ := by ring
  · simp [negUnit, Pi.add_apply]
    calc
      0 < 8 / 21 * u 0 * u 1 * u 2 + 80 / 21 * u 0 * u 1 +
          13 / 21 * u 0 * u 2 + 4 / 21 * u 0 + 27 / 7 * u 1 * u 2 +
          4 * u 1 + u 2 / 7 := by positivity
      _ = _ := by ring
  · simp [negUnit, Pi.add_apply]
    calc
      0 < 8 / 21 * u 0 * u 1 * u 2 + 24 / 7 * u 0 * u 1 +
          u 0 * u 2 + 3 * u 0 + 27 / 7 * u 1 * u 2 +
          u 1 / 7 + 4 * u 2 := by positivity
      _ = _ := by ring

lemma univ3 : (Finset.univ : Finset (Finset (Fin 3))) =
    {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide

lemma conv_eq (s : Finset (Fin 3)) : convolution p p s =
    ∑ t ∈ (Finset.univ : Finset (Finset (Fin 3))),
      if t ⊆ Finset.univ \ s then p (s ∪ t) * p (Finset.univ \ t) else 0 := by
  classical
  unfold convolution
  rw [← Finset.sum_filter]
  congr 1
  ext t
  simp [Finset.mem_powerset]

lemma eval_conv (x : Fin 3 → ℝ) :
    evaluate (convolution p p) x =
      64 / 441 * x 0 * x 1 * x 2 + 1280 / 441 * x 0 * x 1 +
      16 / 21 * x 0 * x 2 + 144 / 49 * x 1 * x 2 + 32 / 3 * x 0 +
      4768 / 147 * x 1 + 226 / 21 * x 2 + 1520 / 21 := by
  classical
  simp only [evaluate, conv_eq]
  simp (disch := decide) only [sets3, univ3, Finset.sum_insert, Finset.prod_insert,
    Finset.sum_singleton, Finset.prod_singleton, Finset.prod_empty, Algebra.algebraMap_self,
    RingHom.id_apply, if_pos, if_neg, p]
  ring

lemma not_above_conv : ¬ Above (convolution p p) (fun j => -1 + negUnit 1 j) := by
  rintro (hzero | h)
  · have hval := eval_conv (0 : Fin 3 → ℝ)
    simp [hzero, evaluate] at hval
    norm_num at hval
  · let u : Fin 3 → ℝ := ![1 / 100, 2 - 9539089 / 4923536, 1 / 100]
    apply h u (by intro i; fin_cases i <;> norm_num [u])
    rw [eval_conv]
    simp only [u, negUnit, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [if_neg (show ¬ ((2 : Fin 3) = 1) by decide)]
    norm_num

end OMA.P_arxiv_1811_06382

open OMA.P_arxiv_1811_06382 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1811_06382.main) := by
  intro h
  exact not_above_conv (h 3 p p stable_p stable_p (fun i => ⟨above_p i, above_p i⟩) 1)
