import OMAStatements.S_mo_440864

namespace MaxPrincipleExample

noncomputable def u (x : Fin 16 → ℝ) := Real.exp ((∑ i, x i) / 4)

lemma laplacian_u (x : Fin 16 → ℝ) : OMA.S_mo_440864.laplacian u x = u x := by
  let a := ∑ i, x i
  have line (i : Fin 16) : (fun t : ℝ => u (x + Pi.single i t)) =
      fun t : ℝ => Real.exp ((a + t) / 4) := by
    funext t
    simp [u, a, Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply]
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => Real.exp ((a+t)/4))
      (Real.exp ((a+t)/4) / 4) t := by
    convert (((hasDerivAt_id t).const_add a).div_const 4).exp using 1 <;> simp <;> ring
  have hfun : deriv (fun t : ℝ => Real.exp ((a+t)/4)) =
      fun t => Real.exp ((a+t)/4) / 4 := funext fun t => (hd t).deriv
  have term (i : Fin 16) : deriv (deriv (fun t : ℝ => u (x + Pi.single i t))) 0 = u x / 16 := by
    rw [line, hfun, ((hd 0).div_const 4).deriv]
    simp [u, a]
    ring
  simp [OMA.S_mo_440864.laplacian, term]
  ring

end MaxPrincipleExample

open MaxPrincipleExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_440864.main) := by
  intro h
  have hs : (1 / 4 : ℝ) ≤ Real.sqrt (1 - 3/4) / 2 := by
    have hsq := Real.sq_sqrt (show 0 ≤ (1-3/4:ℝ) by norm_num)
    nlinarith [Real.sqrt_nonneg (1-3/4)]
  have smooth : ContDiff ℝ 2 u := by unfold u; fun_prop
  have grow (x : Fin 16 → ℝ) : u x ≤ 1 * Real.exp (1/4 * ∑ i, |x i|) := by
    simp only [u, one_mul, one_div, Real.exp_le_exp]
    have H : (∑ i, x i) ≤ ∑ i, |x i| := Finset.sum_le_sum fun i _ => le_abs_self (x i)
    linarith
  have bad := h 16 (by decide) (3/4) (1/4) 1 (by norm_num) (by norm_num) hs
    (by norm_num) u smooth grow (fun x => by rw [laplacian_u]; linarith) 0
  norm_num [u] at bad
