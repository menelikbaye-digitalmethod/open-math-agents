import FormalConjectures.ErdosProblems.«1050»

/-! Positive and negative odd shifts provide representatives for all nonzero integer
shifts under doubling. Each doubling changes the sum by a rational affine map. -/
namespace OMA.R_Erdos1050_erdos_1050_variants_transcendental_R2

def H1 : Prop := ∀ t : ℤ, 0 < t → Odd t →
    Transcendental ℚ (∑' n : ℕ, 1 / ((2 : ℝ)^(n+1) + t))

def H2 : Prop := ∀ t : ℤ, t < 0 → Odd t →
    Transcendental ℚ (∑' n : ℕ, 1 / ((2 : ℝ)^(n+1) + t))

theorem double_shift {t : ℤ}
    (h : Transcendental ℚ (∑' n : ℕ, 1 / ((2 : ℝ)^(n+1) + t))) :
    Transcendental ℚ (∑' n : ℕ, 1 / ((2 : ℝ)^(n+1) + ((2*t : ℤ) : ℝ))) := by
  let f : ℤ → ℕ → ℝ := fun u n => 1 / ((2 : ℝ)^(n+1) + u)
  change Transcendental ℚ (∑' n, f t n) at h
  change Transcendental ℚ (∑' n, f (2*t) n)
  have hs : Summable (f t) := by
    by_contra hn
    exact h (tsum_eq_zero_of_not_summable hn ▸ isAlgebraic_zero)
  have shifted (n : ℕ) : f (2*t) (n+1) = (1/2:ℝ) * f t n := by
    simp only [f, Int.cast_mul, Int.cast_ofNat, pow_succ (2:ℝ) (n+1)]
    rw [show 2^(n+1)*2+2*(t:ℝ) = 2*(2^(n+1)+t) by ring]
    simp [div_eq_mul_inv, mul_comm]
  have tail : HasSum (fun n => f (2*t) (n+1)) ((1/2:ℝ) * ∑' n, f t n) := by
    simpa only [shifted] using hs.hasSum.mul_left (1/2 : ℝ)
  have all := (summable_nat_add_iff 1).mp tail.summable
  have eqn : f (2*t) 0 + (1/2:ℝ) * (∑' n, f t n) = ∑' n, f (2*t) n := by
    simpa [tail.tsum_eq] using all.sum_add_tsum_nat_add 1
  let c : ℚ := 1 / (2 + 2*t)
  have ccast : (c : ℝ) = f (2*t) 0 := by simp [c,f]
  have hc : IsAlgebraic ℚ (f (2*t) 0) := by
    rw [← ccast]
    exact isAlgebraic_algebraMap c
  intro halg
  have alg2 : IsAlgebraic ℚ (2:ℝ) := by
    simpa using (isAlgebraic_algebraMap (A := ℝ) (2:ℚ))
  apply h
  rw [show (∑' n, f t n) = 2 * ((∑' n, f (2*t) n) - f (2*t) 0) by linarith]
  exact alg2.mul (halg.sub hc)

theorem all_shifts (pos : H1) (neg : H2) (t : ℤ) (ht : t ≠ 0) :
    Transcendental ℚ (∑' n : ℕ, 1 / ((2 : ℝ)^(n+1) + t)) := by
  induction t using (measure (fun u : ℤ => u.natAbs)).wf.induction with
  | h t ih =>
    by_cases ho : Odd t
    · rcases lt_or_gt_of_ne ht with hn | hp
      · exact neg t hn ho
      · exact pos t hp ho
    · obtain ⟨u, hu⟩ : Even t := Int.not_odd_iff_even.mp ho
      have he : t = 2*u := by omega
      have un : u ≠ 0 := by omega
      have ha : u.natAbs < t.natAbs := by
        rw [he, Int.natAbs_mul]
        have : 0 < u.natAbs := Int.natAbs_pos.mpr un
        change u.natAbs < 2 * u.natAbs
        omega
      rw [he]
      exact double_shift (ih u ha un)

theorem main : H1 → H2 → type_of% @Erdos1050.erdos_1050.variants.transcendental := by
  intro pos neg t ht _
  exact all_shifts pos neg t ht

end OMA.R_Erdos1050_erdos_1050_variants_transcendental_R2
