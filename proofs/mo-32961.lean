import OMAStatements.S_mo_32961

open Polynomial Set Metric Filter OMA.S_mo_32961
open scoped Topology

namespace Equimodular

private theorem exterior : IsPreconnected {z : ℂ | 1 < ‖z‖} := by
  let φ (v : ℝ × ℝ) : ℂ := v.1 * Complex.exp (v.2 * Complex.I)
  have h : Continuous φ := by dsimp [φ]; fun_prop
  have him : φ '' (Ioi 1 ×ˢ (univ : Set ℝ)) = {z : ℂ | 1 < ‖z‖} := by
    ext z
    constructor
    · rintro ⟨⟨r,t⟩, ⟨hr,_⟩, rfl⟩
      change 1 < r at hr
      simpa [φ, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (lt_trans zero_lt_one hr)] using hr
    · intro hz
      exact ⟨(‖z‖,z.arg), ⟨hz, trivial⟩, Complex.norm_mul_exp_arg_mul_I z⟩
  rw [← him]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image φ h.continuousOn

private theorem dominance (p q : ℂ[X]) (h : ∀ z : ℂ, ‖p.eval z‖ = ‖q.eval z‖ → ‖z‖ ≤ 1) :
    (∀ z : ℂ, 1 < ‖z‖ → ‖q.eval z‖ < ‖p.eval z‖) ∨
    (∀ z : ℂ, 1 < ‖z‖ → ‖p.eval z‖ < ‖q.eval z‖) := by
  by_contra! hn
  obtain ⟨⟨a, ha, h₁⟩, b, hb, h₂⟩ := hn
  obtain ⟨c, hc, eq⟩ := exterior.intermediate_value₂ ha hb
    p.continuous.norm.continuousOn q.continuous.norm.continuousOn h₁ h₂
  exact (not_le_of_gt hc) (h c eq)

private theorem extend_dom (p q : ℂ[X])
    (h : ∀ z : ℂ, 1 < ‖z‖ → ‖q.eval z‖ < ‖p.eval z‖) :
    ∀ z : ℂ, 1 ≤ ‖z‖ → ‖q.eval z‖ ≤ ‖p.eval z‖ := by
  have hsub : (closedBall (0:ℂ) 1)ᶜ ⊆ {z | ‖q.eval z‖ ≤ ‖p.eval z‖} := by
    intro z hz
    exact (h z (by simpa [mem_closedBall, dist_zero_right] using hz)).le
  have cl := closure_minimal hsub (isClosed_le q.continuous.norm p.continuous.norm)
  rw [closure_compl, interior_closedBall _ (by norm_num : (1:ℝ) ≠ 0)] at cl
  intro z hz
  apply cl
  simpa [mem_ball, dist_zero_right] using hz

private theorem int_bound {a : ℤ} (h : a ≠ 0) : (1:ℝ) ≤ ‖(a:ℂ)‖ := by
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast (show (1:ℤ) ≤ |a| by have := abs_pos.mpr h; omega)

private theorem small_prod (s : Multiset ℂ) (hs : s ≠ 0) (h : ∀ z ∈ s, ‖z‖ < 1) :
    ‖s.prod‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have ha := h a (by simp)
    have ht : ‖s.prod‖ ≤ 1 := by
      by_cases he : s = 0
      · simp [he]
      · exact (ih he (fun z hz => h z (Multiset.mem_cons_of_mem hz))).le
    exact (mul_le_mul_of_nonneg_left ht (norm_nonneg a)).trans_lt (by simpa using ha)

private theorem pure_power (p : ℤ[X]) (hp : p.Monic)
    (h : ∀ z : ℂ, (overComplex p).eval z = 0 → ‖z‖ < 1) :
    ∃ n : ℕ, p = X^n := by
  obtain ⟨r, he, hn⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp.ne_zero 0
  simp only [map_zero, sub_zero] at he hn
  have hr : r.Monic := (monic_X.pow _).of_mul_monic_left (he ▸ hp)
  have h0 : r.coeff 0 ≠ 0 := fun hh => hn (X_dvd_iff.mpr hh)
  suffices r = 1 by exact ⟨_, by simpa [this] using he⟩
  by_contra hne
  let R := overComplex r
  have hR : R.Monic := hr.map _
  have spl : R.Splits := IsAlgClosed.splits _
  have hnz : R.roots ≠ 0 := by
    intro H
    have hd := spl.natDegree_eq_card_roots
    rw [H] at hd
    exact hne (hr.natDegree_eq_zero.mp (by simpa [R,overComplex, hr.natDegree_map] using hd))
  have hlt := small_prod R.roots hnz (by
    intro z hz
    apply h z
    have hh : R.eval z = 0 := (mem_roots hR.ne_zero).mp hz
    rw [he]
    change ((X^_ * r).map (Int.castRingHom ℂ)).eval z = 0
    rw [Polynomial.map_mul, Polynomial.eval_mul, show (r.map (Int.castRingHom ℂ)).eval z = 0 from hh, mul_zero])
  have hconst := congrArg norm (spl.coeff_zero_eq_prod_roots_of_monic hR)
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hconst
  have H : (R.coeff 0) = (r.coeff 0 : ℂ) := by simp [R,overComplex]
  rw [H] at hconst
  linarith [int_bound h0]

private theorem bounded_constant (p : ℂ[X]) (h0 : 1 ≤ ‖p.eval 0‖)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ 1) : p = C (p.eval 0) := by
  have hd : DiffContOnCl ℂ (fun z => p.eval z) (ball 0 1) := p.differentiable.diffContOnCl
  have hb : ∀ z ∈ ball (0:ℂ) 1, ‖p.eval z‖ ≤ 1 := by
    intro z hz
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball) hd _ (subset_closure hz)
    intro w hw
    apply h
    simpa [frontier_ball _ (by norm_num : (1:ℝ) ≠ 0), mem_sphere, dist_zero_right] using hw
  have hm : IsMaxOn (norm ∘ (fun z => p.eval z)) (ball 0 1) 0 := fun z hz => (hb z hz).trans h0
  have he := Complex.eqOn_closedBall_of_isMaxOn_norm hd hm
  apply p.eq_of_infinite_eval_eq
  have hi : (ball (0:ℂ) 1).Infinite := infinite_of_mem_nhds 0 (ball_mem_nhds _ (by norm_num))
  exact hi.mono (by intro z hz; simpa using he (ball_subset_closedBall hz))

private theorem classify (p q : ℤ[X]) (hp : p.Monic) (hq : q.Monic)
    (cop : ∀ z : ℂ, (overComplex p).eval z = 0 → (overComplex q).eval z ≠ 0)
    (h : ∀ z : ℂ, 1 < ‖z‖ → ‖(overComplex q).eval z‖ < ‖(overComplex p).eval z‖) :
    ∃ n : ℕ, 0 < n ∧ p = X^n ∧ q = 1 := by
  have he := extend_dom _ _ h
  obtain ⟨n, hn⟩ := pure_power p hp (by
    intro z hz
    by_contra! hz'
    have hh := he z hz'
    rw [hz, norm_zero, norm_le_zero_iff] at hh
    exact cop z hz hh)
  have hn' : n ≠ 0 := by
    intro hz
    have p1 : p = 1 := by simpa [hz] using hn
    have H (j : ℤ) (hj : 2 ≤ j) : q.eval j = 0 := by
      by_contra! H
      have hnorm : 1 < ‖(j:ℂ)‖ := by
        rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast (show 0 ≤ j by omega))]
        exact_mod_cast (show (1:ℤ) < j by omega)
      have hh := h (j:ℂ) hnorm
      have e : (overComplex q).eval (j:ℂ) = ((q.eval j : ℤ):ℂ) := by
        simpa [overComplex] using (hom_eval₂ q (Int.castRingHom ℂ) j).symm
      rw [e,p1] at hh
      exact (not_lt_of_ge (int_bound H)) (by simpa [overComplex] using hh)
    apply hq.ne_zero
    apply q.eq_of_infinite_eval_eq
    exact (Set.Ici_infinite (2:ℤ)).mono (by intro z hz; simpa using H z hz)
  have qnz := cop 0 (by simp [hn,overComplex,zero_pow hn'])
  have hq0 : q.coeff 0 ≠ 0 := by simpa [overComplex, coeff_zero_eq_eval_zero] using qnz
  have hb := bounded_constant (overComplex q) (by simpa [overComplex, coeff_zero_eq_eval_zero] using int_bound hq0)
    (by intro z hz; simpa [hn, overComplex, norm_pow, hz] using he z hz.ge)
  have hqdeg := congrArg Polynomial.natDegree hb
  exact ⟨n,Nat.pos_of_ne_zero hn',hn,hq.natDegree_eq_zero.mp
    (by simpa [overComplex, hq.natDegree_map] using hqdeg)⟩

end Equimodular

open Equimodular

theorem OMA.solution : type_of% @OMA.S_mo_32961.main := by
  intro p q hp hq cop
  constructor
  · intro hall
    rcases dominance _ _ hall with h | h
    · obtain ⟨n,hn,hp',hq'⟩ := classify p q hp hq cop h
      exact ⟨n,hn,Or.inl ⟨hp',hq'⟩⟩
    · obtain ⟨n,hn,hq',hp'⟩ := classify q p hq hp (fun z hz h' => cop z h' hz) h
      exact ⟨n,hn,Or.inr ⟨hq',hp'⟩⟩
  · rintro ⟨n, hn, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ z hz <;>
      simp [overComplex,norm_pow] at hz <;> by_contra! H <;>
      have := one_lt_pow₀ H hn.ne' <;> linarith
