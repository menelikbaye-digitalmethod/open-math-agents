import OMAStatements.S_oeis_a288209
import Mathlib

open Filter

private lemma key_not_odd (a b p : ℕ) (C : ℝ) (hC : 0 < C) (ha : a.Prime) (hp : p.Prime)
    (ha2 : 2 < a) (hab : a < b) (hbp : b < p)
    (h1 : (b:ℝ) - a ≤ C * Real.log a ^ 2) (h2 : (p:ℝ) - b ≤ C * Real.log b ^ 2)
    (h3 : Real.log p ^ 4 ≤ 1/(2*C^2+1) * p) : ¬ Odd (a * b % p) := by
  obtain ⟨x, hx⟩ : ∃ x, p = a + x := Nat.exists_eq_add_of_le (by omega)
  obtain ⟨y, hy⟩ : ∃ y, p = b + y := Nat.exists_eq_add_of_le (by omega)
  have hxe : Even x := by
    obtain ⟨i, hi⟩ := ha.odd_of_ne_two (by omega)
    obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨j - i, by omega⟩
  have hlt : x * y < p := by
    have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have hap : (a:ℝ) ≤ p := by exact_mod_cast (show a ≤ p by omega)
    have hbp' : (b:ℝ) ≤ p := by exact_mod_cast hbp.le
    have hla : Real.log a ^ 2 ≤ Real.log p ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg ha1) (Real.log_le_log (by linarith) hap) 2
    have hlb : Real.log b ^ 2 ≤ Real.log p ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg hb1) (Real.log_le_log (by linarith) hbp') 2
    have hxr : (p:ℝ) = a + x := by exact_mod_cast hx
    have hyr : (p:ℝ) = b + y := by exact_mod_cast hy
    have m1 := mul_le_mul_of_nonneg_left hla hC.le
    have m2 := mul_le_mul_of_nonneg_left hlb hC.le
    have hY : (y:ℝ) ≤ C * Real.log p ^ 2 := by linarith
    have hX : (x:ℝ) ≤ 2 * (C * Real.log p ^ 2) := by linarith
    have hXY := mul_le_mul hX hY (Nat.cast_nonneg y) (by positivity)
    have hp0 : (0:ℝ) < p := by linarith
    have hc : 2 * C^2 * (1/(2*C^2+1) * (p:ℝ)) < p := by
      rw [show 2 * C^2 * (1/(2*C^2+1) * (p:ℝ)) = (2*C^2*p)/(2*C^2+1) by ring,
        div_lt_iff₀ (by positivity)]
      nlinarith
    have m3 := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 2*C^2 by positivity)
    have : (x:ℝ) * y < p := calc
      (x:ℝ) * y ≤ 2 * (C * Real.log p ^ 2) * (C * Real.log p ^ 2) := hXY
      _ = 2 * C^2 * Real.log p ^ 4 := by ring
      _ ≤ 2 * C^2 * (1/(2*C^2+1) * (p:ℝ)) := m3
      _ < p := hc
    exact_mod_cast this
  have e : a * b + p * (x + y) = x * y + p * p := by
    have e1 : (a:ℤ) = p - x := by omega
    have e2 : (b:ℤ) = p - y := by omega
    have : (a:ℤ) * b + p * (x + y) = x * y + p * p := by
      rw [e1, e2]
      ring
    exact_mod_cast this
  have hmod : a * b % p = x * y := by
    have h := congrArg (· % p) e
    simp only [Nat.add_mul_mod_self_left] at h
    rw [h, Nat.mod_eq_of_lt hlt]
  rw [hmod]
  exact Nat.not_odd_iff_even.mpr (hxe.mul_right y)

theorem OMA.solution : type_of% @OMA.S_oeis_a288209.main := by
  intro h
  have hm : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOf_prime
  obtain ⟨C, hC, hO⟩ := Asymptotics.IsBigO.exists_pos h
  have hT : Tendsto (fun k => (OMA.S_oeis_a288209.prime (k+2) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hm.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
  have ho : (fun x : ℝ => Real.log x ^ 4) =o[atTop] id := Real.isLittleO_pow_log_id_atTop
  have h3 := hT.eventually (ho.def (show (0:ℝ) < 1/(2*C^2+1) by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hO.bound.and ((tendsto_add_atTop_nat 1).eventually hO.bound)).and
      (h3.and (eventually_ge_atTop 3)))
  refine (Set.finite_Iio N).subset fun k hk => ?_
  by_contra hkN
  obtain ⟨⟨h1, h2⟩, h4, h5⟩ := hN k (not_lt.mp (show ¬ k < N from hkN))
  have h1' := (Real.le_norm_self _).trans h1
  have h2' := (Real.le_norm_self _).trans h2
  have h4' := (Real.le_norm_self _).trans h4
  rw [Real.norm_of_nonneg (sq_nonneg _)] at h1'
  rw [Real.norm_of_nonneg (sq_nonneg _)] at h2'
  simp only [id_eq, Real.norm_natCast] at h4'
  have ha2 : 2 < OMA.S_oeis_a288209.prime k := by
    have := hm (show 0 < k-1 by omega)
    rwa [Nat.nth_prime_zero_eq_two] at this
  exact key_not_odd (OMA.S_oeis_a288209.prime k) (OMA.S_oeis_a288209.prime (k+1))
    (OMA.S_oeis_a288209.prime (k+2)) C hC (Nat.prime_nth_prime _) (Nat.prime_nth_prime _) ha2
    (hm (show k-1 < k+1-1 by omega)) (hm (show k+1-1 < k+2-1 by omega)) h1' h2' h4' hk.2
