import OMAStatements.S_mo_257506
import Mathlib
open MeasureTheory Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_257506.main := by
  classical
  intro Ω μ inst hΩ hm N hN g hg hd orth x hx hxΩ roots f _ q hq E hE approx
  let s : Finset (Fin N) := Finset.univ
  have hc : s.card = N := by simp [s]
  have hi : Set.InjOn x (s : Set (Fin N)) := hx.injOn
  let b := Lagrange.basis s x
  let w := fun i => ∫ t, (b i).eval t ∂μ
  have quad (a : ℝ[X]) (ha : a.natDegree < 2*N) : (∫ t, a.eval t ∂μ) = ∑ i, a.eval (x i) * w i := by
    let r := a %ₘ g
    let d := a /ₘ g
    have hdiv : r + g*d = a := modByMonic_add_div a g
    have hrd : r.degree < ↑s.card := by
      rw [hc, ← hd, ← degree_eq_natDegree hg.ne_zero]
      exact degree_modByMonic_lt a hg
    have hdd : d.natDegree < N := by
      dsimp [d]; rw [natDegree_divByMonic a hg, hd]; omega
    have hrnode (i : Fin N) : r.eval (x i) = a.eval (x i) := by
      conv_rhs => rw [← hdiv, eval_add, eval_mul, roots, zero_mul, add_zero]
    have hr := Lagrange.eq_interpolate_of_eval_eq (fun i => a.eval (x i)) hi hrd (fun i _ => hrnode i)
    have hzero : (∫ t, (g*d).eval t ∂μ) = 0 := by simpa using orth d hdd
    calc
      _ = (∫ t, r.eval t ∂μ) + ∫ t, (g*d).eval t ∂μ := by
        rw [← integral_add (hm r) (hm (g*d))]; simp only [← eval_add, hdiv]
      _ = ∫ t, r.eval t ∂μ := by rw [hzero, add_zero]
      _ = ∫ t, ∑ i ∈ s, a.eval (x i) * (b i).eval t ∂μ := by
        conv_lhs => rw [hr, Lagrange.interpolate_apply]; simp only [eval_finsetSum, eval_mul, eval_C]
      _ = _ := by
        rw [integral_finsetSum s (fun i _ => (hm (b i)).const_mul _)]
        simp only [integral_const_mul, w, s]
  have small (p : ℝ[X]) (hp : p.degree < ↑s.card) : p.natDegree < N := by
    by_cases h : p = 0
    · simpa [h] using hN
    · apply (natDegree_lt_iff_degree_lt h).2; simpa [hc] using hp
  have hw (i : Fin N) : 0 ≤ w i := by
    have hb : (b i).degree < ↑s.card := by
      rw [Lagrange.degree_basis hi (Finset.mem_univ i), hc]; exact_mod_cast (by omega : N-1 < N)
    have h := small _ hb
    have k := quad ((b i)^2) (by rw [natDegree_pow]; omega)
    have eqw : (∑ j, (((b i)^2).eval (x j)) * w j) = w i := by
      rw [Finset.sum_eq_single i]
      · simp [b, Lagrange.eval_basis_self hi (Finset.mem_univ i)]
      · intro j _ hji; simp [b, Lagrange.eval_basis_of_ne (v := x) (s := s) (Ne.symm hji) (Finset.mem_univ j)]
      · simp
    rw [eqw] at k
    rw [← k]; apply integral_nonneg; intro t; simp only [eval_pow]; positivity
  have mass := quad 1 (by simp; omega)
  simp only [eval_one, integral_const, smul_eq_mul, mul_one, one_mul] at mass
  let p := Lagrange.interpolate s x (fun i => f (x i))
  have hp := small p (Lagrange.degree_interpolate_lt _ hi)
  have hnode (i : Fin N) : p.eval (x i) = f (x i) := Lagrange.eval_interpolate_at_node _ hi (Finset.mem_univ i)
  let u := p-q
  have hu : u.natDegree < N := (natDegree_sub_le p q).trans_lt (max_lt hp hq)
  have sqerr (t) (ht : t ∈ Ω) : (f t - q.eval t)^2 ≤ E^2 := by
    have h := abs_le.mp (approx t ht); exact sq_le_sq' h.1 h.2
  have bound : (∫ t, (u^2).eval t ∂μ) ≤ E^2 * μ.real Set.univ := by
    rw [quad _ (by rw [natDegree_pow]; omega), mass, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    simp only [eval_pow, u, eval_sub, hnode]
    exact mul_le_mul_of_nonneg_right (sqerr _ (hxΩ i)) (hw i)
  change Real.sqrt (∫ t, (f t - p.eval t)^2 ∂μ) ≤ _
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  calc
    _ ≤ ∫ t, 2*E^2 + 2*(u^2).eval t ∂μ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => sq_nonneg _)) ((integrable_const _).add ((hm (u^2)).const_mul 2))
      filter_upwards [hΩ] with t ht
      change (f t - p.eval t)^2 ≤ 2*E^2 + 2*(u^2).eval t
      simp only [eval_pow, u, eval_sub]
      nlinarith [sqerr t ht, sq_nonneg ((f t - q.eval t) + (p.eval t - q.eval t))]
    _ = μ.real Set.univ * (2*E^2) + 2*(∫ t, (u^2).eval t ∂μ) := by
      rw [integral_add (integrable_const _) ((hm (u^2)).const_mul 2), integral_const, integral_const_mul, smul_eq_mul]
    _ ≤ _ := by
      have hM : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
      calc
        _ ≤ μ.real Set.univ * (2*E^2) + 2*(E^2 * μ.real Set.univ) := by linarith
        _ = _ := by ring_nf; rw [Real.sq_sqrt hM]; ring
