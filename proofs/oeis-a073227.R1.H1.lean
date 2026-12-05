import OMAReductions.R_oeis_a073227_R1
import Mathlib

/-! # Proof of `oeis-a073227.R1.H1`: Hermite's theorem, `e` is transcendental.

Suppose `∑ aₖ eᵏ = 0` with integer `aₖ` and `a₀ ≠ 0`. Mathlib's analytic part of Lindemann–Weierstrass,
applied to `f = ∏_{k=1}^m (X - k)`, gives for each large prime `p` an integer `n` with `p ∤ n` and
`g ∈ ℤ[X]` with `|n eᵏ - p g(k)| ≤ cᵖ/(p-1)!`. Then `n a₀ + p ∑ aₖ g(k)` is an integer not divisible
by `p`, hence nonzero, yet of absolute value below 1 for large `p`. -/

open Polynomial Finset

namespace OMAHermiteE

/-- An integer polynomial with a nonzero root has a factor with nonzero constant term that
still vanishes at that root. -/
private lemma exists_coeff_zero_ne {x : ℂ} (hx : x ≠ 0) {q : ℤ[X]} (hq : q ≠ 0)
    (hroot : aeval x q = 0) : ∃ r : ℤ[X], r ≠ 0 ∧ r.coeff 0 ≠ 0 ∧ aeval x r = 0 := by
  induction hd : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ d ih =>
  by_cases h0 : q.coeff 0 = 0
  · have hX : X ∣ q := X_dvd_iff.mpr h0
    obtain ⟨r, rfl⟩ := hX
    have hr : r ≠ 0 := by rintro rfl; simp at hq
    have hroot' : aeval x r = 0 := by
      simp only [map_mul, aeval_X] at hroot
      exact (mul_eq_zero.mp hroot).resolve_left hx
    have hdeg : r.natDegree < d := by
      rw [← hd, natDegree_mul X_ne_zero hr, natDegree_X]; omega
    exact ih _ hdeg hr hroot' rfl
  · exact ⟨q, hq, h0, hroot⟩

private lemma rat_poly_to_int_poly {x : ℂ} (h : IsAlgebraic ℚ x) :
    ∃ q : ℤ[X], q ≠ 0 ∧ Polynomial.aeval x q = 0 := by
  obtain ⟨p, hp_ne, hp_root⟩ := h
  let d : ℕ := ∏ i ∈ p.support, (p.coeff i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => (p.coeff i).pos
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  let q : ℤ[X] := ∑ i ∈ p.support, C ((p.coeff i).num * ((d / (p.coeff i).den : ℕ) : ℤ)) * X ^ i
  have hq_map : q.map (algebraMap ℤ ℚ) = C (d : ℚ) * p := by
    ext i
    simp only [q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hi : i ∈ p.support
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, mul_one, eq_intCast, Int.cast_mul, Int.cast_natCast]
        have hdvd : (p.coeff i).den ∣ d := Finset.dvd_prod_of_mem _ hi
        have hden_ne : ((p.coeff i).den : ℚ) ≠ 0 := by exact_mod_cast (p.coeff i).pos.ne'
        have hmul : ((d / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).den : ℚ) = (d : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hrat := Rat.num_div_den (p.coeff i)
        calc ((p.coeff i).num : ℚ) * ((d / (p.coeff i).den : ℕ) : ℚ)
            = (((p.coeff i).num : ℚ) / ((p.coeff i).den : ℚ)) *
                (((d / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).den : ℚ)) := by
                field_simp [hden_ne]
          _ = p.coeff i * (d : ℚ) := by rw [hrat, hmul]
          _ = (d : ℚ) * p.coeff i := mul_comm _ _
      · intro b _ hbi; simp [hbi.symm]
      · intro h; exact absurd hi h
    · rw [Finset.sum_eq_zero]
      · have h0 : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
        simp [h0]
      · intro b hb; simp [show i ≠ b by intro h; subst h; exact hi hb]
  refine ⟨q, ?_, ?_⟩
  · intro hq0
    rw [hq0, Polynomial.map_zero] at hq_map
    have hmul0 : C (d : ℚ) * p = 0 := hq_map.symm
    rcases mul_eq_zero.mp hmul0 with hC0 | hp0
    · exact hd_ne (Polynomial.C_eq_zero.mp hC0)
    · exact hp_ne hp0
  · have h1 : Polynomial.aeval x q = Polynomial.aeval x (q.map (algebraMap ℤ ℚ)) := by
      rw [Polynomial.aeval_map_algebraMap]
    rw [h1, hq_map, map_mul, hp_root, mul_zero]

/-- The polynomial `∏_{k=1}^m (X - k)`. -/
private noncomputable def F (m : ℕ) : ℤ[X] := ∏ k ∈ Finset.Icc 1 m, (X - C (k : ℤ))

private lemma F_eval_zero_ne (m : ℕ) : (F m).eval 0 ≠ 0 := by
  rw [F, eval_prod, Finset.prod_ne_zero_iff]
  intro k hk
  simp only [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
  have := (Finset.mem_Icc.mp hk).1
  exact_mod_cast (show k ≠ 0 by omega)

private lemma mem_aroots_F {m k : ℕ} (hk : k ∈ Finset.Icc 1 m) :
    ((k : ℂ)) ∈ (F m).aroots ℂ := by
  have hne : F m ≠ 0 := by
    intro h; have := F_eval_zero_ne m; rw [h, eval_zero] at this; exact this rfl
  rw [mem_aroots]
  refine ⟨hne, ?_⟩
  rw [F, map_prod, Finset.prod_eq_zero hk]
  simp

/-- Hermite: `e` is transcendental. -/
theorem transcendental_exp_one : Transcendental ℚ (Real.exp 1) := by
  intro halg
  -- move to `ℂ`
  have halgC : IsAlgebraic ℚ (Complex.exp 1) := by
    obtain ⟨p, hp_ne, hp_root⟩ := halg
    refine ⟨p, hp_ne, ?_⟩
    have h := Polynomial.aeval_algebraMap_apply ℂ (Real.exp 1) p
    rw [hp_root, map_zero] at h
    simpa [Complex.ofReal_exp] using h
  obtain ⟨q0, hq0, hroot0⟩ := rat_poly_to_int_poly halgC
  obtain ⟨q, hq, hq0c, hroot⟩ :=
    exists_coeff_zero_ne (Complex.exp_ne_zero 1) hq0 hroot0
  set m : ℕ := q.natDegree
  set a : ℕ → ℤ := fun k => q.coeff k
  have hsum : ∑ k ∈ Finset.range (m + 1), (a k : ℂ) * Complex.exp k = 0 := by
    rw [aeval_eq_sum_range] at hroot
    rw [← hroot]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zsmul_eq_mul, ← Complex.exp_nat_mul, mul_one]
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx (F m) (F_eval_zero_ne m)
  set B : ℝ := max |c| 1
  have hB1 : 1 ≤ B := le_max_right _ _
  set S : ℝ := ∑ k ∈ Finset.Icc 1 m, |(a k : ℝ)|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have htend : Filter.Tendsto (fun k : ℕ => (S * B) * (B ^ k / (k.factorial : ℝ)))
      Filter.atTop (nhds ((S * B) * 0)) :=
    (Real.summable_pow_div_factorial B).tendsto_atTop_zero.const_mul _
  rw [mul_zero] at htend
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨p, hp_ge, hp⟩ :=
    Nat.exists_infinite_primes (max (K0 + 1) (max ((F m).eval 0).natAbs (a 0).natAbs) + 1)
  have hp_f0 : p > ((F m).eval 0).natAbs := by omega
  have hp_a0 : p > (a 0).natAbs := by omega
  have hsmall : S * B ^ p / ((p - 1).factorial : ℝ) < 1 := by
    have h := hK0 (p - 1) (by omega)
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    calc S * B ^ p / ((p - 1).factorial : ℝ)
        = S * B ^ (p - 1 + 1) / ((p - 1).factorial : ℝ) := by rw [hp1]
      _ = (S * B) * (B ^ (p - 1) / ((p - 1).factorial : ℝ)) := by rw [pow_succ]; ring
      _ < 1 := h
  obtain ⟨n, hn, g, -, happrox⟩ := hc p hp_f0 hp
  -- the integer
  set N : ℤ := n * a 0 + (p : ℤ) * ∑ k ∈ Finset.Icc 1 m, a k * g.eval (k : ℤ)
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdvd : (p : ℤ) ∣ n * a 0 :=
      ⟨-∑ k ∈ Finset.Icc 1 m, a k * g.eval (k : ℤ), by linear_combination hN0⟩
    rcases hpint.dvd_or_dvd hdvd with h | h
    · exact hn h
    · have hpos : 0 < (a 0).natAbs := Int.natAbs_pos.mpr hq0c
      have := Nat.le_of_dvd hpos (Int.natCast_dvd.mp h)
      omega
  -- `N` as a sum of small errors
  have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext k; simp [Finset.mem_Icc]; omega
  have hsum' : (a 0 : ℂ) = -∑ k ∈ Finset.Icc 1 m, (a k : ℂ) * Complex.exp k := by
    rw [hrange, Finset.sum_insert (by simp)] at hsum
    simp only [Nat.cast_zero, Complex.exp_zero, mul_one] at hsum
    linear_combination hsum
  have hN_eq : (N : ℂ) = ∑ k ∈ Finset.Icc 1 m,
      (a k : ℂ) * ((p : ℂ) * aeval (k : ℂ) g - (n : ℂ) * Complex.exp k) := by
    have hg : ∀ k : ℕ, ((g.eval (k : ℤ) : ℤ) : ℂ) = aeval (k : ℂ) g := by
      intro k
      rw [aeval_def, Polynomial.eval₂_at_natCast]; simp
    simp only [N, Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast, hg, hsum']
    rw [mul_neg, Finset.mul_sum, Finset.mul_sum, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hbound : ‖(N : ℂ)‖ ≤ S * B ^ p / ((p - 1).factorial : ℝ) := by
    rw [hN_eq]
    calc ‖∑ k ∈ Finset.Icc 1 m, (a k : ℂ) * ((p : ℂ) * aeval (k : ℂ) g - (n : ℂ) * Complex.exp k)‖
        ≤ ∑ k ∈ Finset.Icc 1 m,
            ‖(a k : ℂ) * ((p : ℂ) * aeval (k : ℂ) g - (n : ℂ) * Complex.exp k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 m, |(a k : ℝ)| * (B ^ p / ((p - 1).factorial : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, Complex.norm_intCast]
          gcongr
          have h1 := happrox (mem_aroots_F hk)
          rw [norm_sub_rev, zsmul_eq_mul, nsmul_eq_mul] at h1
          refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
          exact (le_abs_self _).trans ((abs_pow c p).le.trans
            (pow_le_pow_left₀ (abs_nonneg c) (le_max_left _ _) p))
      _ = S * B ^ p / ((p - 1).factorial : ℝ) := by
          rw [← Finset.sum_mul]; ring
  have h1 : (1 : ℝ) ≤ ‖(N : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hN_ne
  linarith

end OMAHermiteE

theorem OMA.solution : OMA.R_oeis_a073227_R1.H1 := OMAHermiteE.transcendental_exp_one
