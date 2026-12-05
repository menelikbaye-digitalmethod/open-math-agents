import FormalConjectures.Wikipedia.MeanValueProblem

/-!
Smale's inequality for real root data, proved by a partial fraction identity (no integral, no AM-GM).
Write p = p(z) + l (x - z) B(x - z) with B monic with real roots, n = deg B, G = (x B)'. By Rolle, G splits over the reals.
If the claim fails, every critical point c has B(c) not 0. The Laguerre inequality B B'' <= B' ^ 2 then gives
c B(c) G'(c) < 0, so G has simple roots, and all terms in the second barycentric Lagrange formula at 0 for
B - G / (n + 1), interpolated at the roots of G, have one sign. The value at 0 is n / (n + 1) * B(0), so some critical
point has |B(c)| <= n / (n + 1) * |B(0)|.
Reused from the incumbent proof (no author named there): shifting so that z is the origin and reducing to real
critical data by taking real parts of root displacements, with the factorisation of a split complex polynomial over its roots
(the incumbent factors p' and uses Gauss-Lucas, here p - p(z) is factored), and the degree
bookkeeping p.natDegree = n + 1. The choice of direction, AM-GM, binomial and integral steps are not used.
-/
open Polynomial Multiset Lagrange

theorem OMA.solution : type_of% @MeanValueProblem.mean_value_problem_of_real_roots := by
  intro p u z h _
  obtain ⟨Q, q⟩ := X_sub_C_dvd_sub_C_eval (a := z) (p := p)
  have k := congrArg natDegree q
  rw [natDegree_sub_C, natDegree_mul (X_sub_C_ne_zero z) (by rintro rfl; simp at k; omega), natDegree_X_sub_C, ← IsAlgClosed.card_roots_eq_natDegree (p := Q), ← card_map fun r => (r - z).re] at k
  have E : (Q.roots.map (X - C ·)).prod = (((Q.roots.map fun r => (r - z).re).map (X - C ·)).prod.map Complex.ofRealHom).comp (X - C z) := by
    simp only [Polynomial.map_multiset_prod, multiset_prod_comp, Multiset.map_map]
    congr 1
    refine map_congr rfl fun r a => ?_
    have := h r (by simpa [(isRoot_of_mem_roots a).eq_zero, sub_eq_zero] using congrArg (eval r) q)
    have := congrArg C (show (r.re - z.re : ℂ) = r - z by apply Complex.ext <;> simp [this])
    simp_all
  rw [sub_eq_iff_eq_add, (IsAlgClosed.splits Q).eq_prod_roots, E] at q
  generalize (Q.roots.map fun r => (r - z).re) = t, Q.leadingCoeff = l at *
  have m := monic_multisetProd_X_sub_C t
  have d := natDegree_multiset_prod_X_sub_C_eq_card t
  have R := roots_multiset_prod_X_sub_C t
  generalize b : (t.map (X - C ·)).prod = B at *
  have L x : B.eval x * B.derivative.derivative.eval x ≤ B.derivative.eval x ^ 2 := by
    subst b
    refine t.induction_on (by simp) fun a s h => ?_
    simp [derivative_mul] at h ⊢
    nlinarith [mul_nonneg (sq_nonneg (x - a)) (sub_nonneg.2 h), sq_nonneg (eval x (s.map (X - C ·)).prod)]
  have e (x : ℝ) (P : ℝ[X]) : eval (x : ℂ) (P.map Complex.ofRealHom) = P.eval x := eval_map_apply Complex.ofRealHom x
  have A (x : ℝ) := congrArg (eval (z + x)) q
  have F (x : ℝ) := congrArg (fun p => eval (z + x) p.derivative) q
  simp [derivative_comp, derivative_map, e] at A F
  have o := monic_X.mul m
  have S := natDegree_derivative (X * B)
  have f := leadingCoeff_derivative (X * B)
  have r := card_roots_le_derivative (X * B)
  rw [natDegree_X_mul m.ne_zero, d] at f S
  rw [roots_mul o.ne_zero, roots_X, R, card_add, add_comm] at r
  generalize g : (X * B).derivative = G at *
  by_contra! H
  replace H (c : ℝ) (a : eval c G = 0) : t.card / (t.card + 1) * |B.eval 0| < |B.eval c| := by
    have b := F 0
    simp [← g] at a b
    have := (H (z + c) (by rw [F, ← mul_left_comm, ← mul_add]; norm_cast; simp [a])).trans_le (div_le_of_le_mul₀ (c := ‖l‖ * |B.eval c|) (by positivity) (by positivity) (by simp [A, mul_comm, mul_left_comm]))
    simp [k, b, add_comm, mul_left_comm] at this
    exact lt_of_mul_lt_mul_left this (norm_nonneg _)
  have P c (a : eval c G = 0) :
      c * eval c B * eval c G.derivative < 0 := by
    have y := (H c a).trans_le' (by positivity)
    simp [← g] at a ⊢
    nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.2 (L c)), eq_neg_of_add_eq_zero_right a, pow_pos y 2, sq_abs (eval c B)]
  have D : eval 0 G = eval 0 B := by simp [← g]
  simp [m.leadingCoeff] at f S
  let s : Finset ℝ := ⟨G.roots, nodup_iff_count_le_one.2 fun c => by
    by_contra! h
    have e := (one_lt_rootMultiplicity_iff_isRoot (by rintro rfl; simp at S; omega)).1 (count_roots G ▸ h)
    exact (P c e.1).ne (by rw [e.2.eq_zero, mul_zero])⟩
  have k : s.card = t.card := le_antisymm (S ▸ card_roots' _) (by simpa [s] using r)
  have N : G = C (t.card + 1 : ℝ) * nodal s id := f ▸ (C_leadingCoeff_mul_prod_multiset_X_sub_C (k.trans S.symm)).symm
  have n : s.Nonempty := Finset.card_pos.1 (by omega)
  have T c (a : c ∈ s) := isRoot_of_mem_roots a
  have x c (a : c ∈ s) : 0 ≠ id c := by
    rintro rfl
    simpa using P _ (T _ a)
  have j := Set.injOn_id (s : Set ℝ)
  have I := eval_interpolate_not_at_node' (fun i => eval (id i) (B - nodal s id)) j n x
  rw [← eq_interpolate j ((degree_sub_lt_right (by rw [degree_nodal, k, degree_eq_natDegree m.ne_zero, d]) nodal_monic.ne_zero (m.trans nodal_monic.symm)).trans_eq degree_nodal), eq_div_iff (sum_nodalWeight_mul_inv_sub_ne_zero j x n), Finset.mul_sum] at I
  obtain ⟨i, a, h⟩ := Finset.exists_le_of_sum_le n I.ge
  have J := P i (T i a)
  rw [nodalWeight_eq_eval_derivative_nodal a, eval_sub, eval_sub, eval_nodal_at_node a] at h
  simp only [N, derivative_C_mul, eval_C_mul, id, sub_zero, zero_sub] at h J D
  generalize eval i (nodal s id).derivative = M at *
  have : 0 < (t.card + 1 : ℝ) := by positivity
  have o : i * M ≠ 0 := fun o => by obtain o | o := mul_eq_zero.1 o <;> simp [o] at J
  have v : 0 < M⁻¹ * (-i)⁻¹ * eval i B := by
    rw [show M⁻¹ * (-i)⁻¹ * eval i B = -(i * eval i B * M) / (i * M) ^ 2 by grind]
    exact div_pos (by nlinarith) (by positivity)
  have w := abs_le_abs_of_nonneg v.le (h.trans_eq (mul_comm _ _))
  rw [show eval 0 B - eval 0 (nodal s id) = t.card / (t.card + 1) * eval 0 B by grind, abs_mul (_ * _), abs_mul (_ * _), abs_mul (_ / _), abs_of_nonneg (a := _ / _) (by positivity)] at w
  exact (H i (T i a)).not_ge (le_of_mul_le_mul_left w (abs_pos.2 (left_ne_zero_of_mul v.ne')))
