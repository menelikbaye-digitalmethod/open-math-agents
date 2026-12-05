import OMAStatements.S_oeis_a128059

namespace Proof_oeis_a128059

open Finset

-- The two proper factors fit in factorials whose indices sum to at most 2 * m.
private lemma composite_dvd_factorial (m : ℕ) (hm : 0 < m)
    (hp : ¬ (2 * m + 1).Prime) : 2 * m + 1 ∣ (2 * m).factorial := by
  obtain ⟨d, hd, hd2, hdlt⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega)).mp hp
  obtain ⟨e, he⟩ := hd
  have he2 : 2 ≤ e := by
    by_contra! h
    interval_cases e <;> simp_all
  have hsum : 5 ≤ d + e := by
    by_contra! h
    have hd' : d = 2 := by omega
    have he' : e = 2 := by omega
    rw [hd', he'] at he
    omega
  have hle : d + e ≤ 2 * m := by
    have hd' : 0 ≤ (d : ℤ) - 2 := sub_nonneg.mpr (by exact_mod_cast hd2)
    have he' : 0 ≤ (e : ℤ) - 2 := sub_nonneg.mpr (by exact_mod_cast he2)
    have hsum' : (5 : ℤ) ≤ (d : ℤ) + e := by exact_mod_cast hsum
    have heq' : (2 : ℤ) * m + 1 = (d : ℤ) * e := by exact_mod_cast he
    have hle' : (d : ℤ) + e ≤ 2 * m := by nlinarith [mul_nonneg hd' he']
    exact_mod_cast hle'
  rw [he]
  exact (Nat.mul_dvd_mul (Nat.dvd_factorial (by omega) le_rfl)
    (Nat.dvd_factorial (by omega) le_rfl)).trans
    ((Nat.factorial_mul_factorial_dvd_factorial_add d e).trans (Nat.factorial_dvd_factorial hle))

private lemma numerator (m : ℕ) :
    OMA.S_oeis_a128059.a (m + 1) = if (2 * m + 1).Prime then (2 * m + 1 : ℕ) else 1 := by
  let p := 2 * m + 1
  let b := 2 * (p + 1) * (2 * m).factorial
  have hpos : 0 < b := by dsimp [b]; positivity
  have hp0 : (p : ℚ) ≠ 0 := by dsimp [p]; positivity
  have hfac : (2 * (m + 1)).factorial = (p + 1) * p * (2 * m).factorial := by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    simp only [p, mul_assoc]
  have hq : ((2 * ((m + 1 : ℕ) : ℚ) - 1) ^ 2) /
      (2 * ((2 * (m + 1)).factorial : ℚ)) = (p : ℚ) / b := by
    have hcast : 2 * ((m + 1 : ℕ) : ℚ) - 1 = (p : ℚ) := by
      push_cast [p]
      ring
    rw [hcast, hfac]
    push_cast [b]
    field_simp [hp0]
  unfold OMA.S_oeis_a128059.a
  rw [hq]
  change ((p : ℚ) / b).num = ((if p.Prime then p else 1 : ℕ) : ℤ)
  by_cases hp : p.Prime
  · rw [if_pos hp]
    have hb : p.Coprime b := hp.coprime_iff_not_dvd.mpr (by
      intro h
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        dsimp [p] at *
        omega
      rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) h
        · exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr h)
      · exact (not_le_of_gt (by dsimp [p]; omega)) (hp.dvd_factorial.mp h))
    simpa only [Int.cast_natCast, Int.natAbs_natCast] using
      (Rat.num_div_eq_of_coprime (a := (p : ℤ)) (b := (b : ℤ))
        (by exact_mod_cast hpos) (by simpa using hb))
  · rw [if_neg hp]
    by_cases hm : m = 0
    · subst m
      norm_num [p, b, Nat.factorial]
    · obtain ⟨c, hc⟩ : p ∣ b :=
        dvd_mul_of_dvd_right (composite_dvd_factorial m (by omega) hp) _
      have hcpos : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp [hc] at hpos)
      have hc0 : (c : ℚ) ≠ 0 := by positivity
      rw [hc, Nat.cast_mul]
      rw [show (p : ℚ) / ((p : ℚ) * c) = 1 / (c : ℚ) by field_simp [hp0, hc0]]
      simp [hcpos]

private def scale (m : ℕ) : ℕ := (Icc 2 m).lcm id

private def weight (m k : ℕ) : ℕ := scale m * (m + k).choose k

private lemma dvd_weight {m k p : ℕ} (hk : k ≤ m) (hp : p.Prime)
    (hbound : p < 2 * k + 2) (hne : p ≠ 2 * m + 1) : p ∣ weight m k := by
  by_cases hpm : p ≤ m
  · have hd : p ∣ scale m :=
      Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hp.two_le, hpm⟩)
    exact dvd_mul_of_dvd_left hd _
  -- A prime in this range divides the top factorial of the binomial coefficient.
  · have hle : p ≤ m + k := by omega
    have hprod := hp.dvd_factorial.mpr hle
    rw [← Nat.add_choose_mul_factorial_mul_factorial m k] at hprod
    have hm' : ¬ p ∣ m.factorial := fun h => hpm (hp.dvd_factorial.mp h)
    have hk' : ¬ p ∣ k.factorial := fun h => hpm ((hp.dvd_factorial.mp h).trans hk)
    have hchoose := (hp.dvd_mul.mp ((hp.dvd_mul.mp hprod).resolve_right hk')).resolve_right hm'
    exact dvd_mul_of_dvd_right hchoose _

private def integerRationals : Subring ℚ := (Int.castRingHom ℚ).range

private lemma int_mem (z : ℤ) : (z : ℚ) ∈ integerRationals := ⟨z, rfl⟩

private lemma nat_mem (n : ℕ) : (n : ℚ) ∈ integerRationals := by
  refine ⟨(n : ℤ), ?_⟩
  change ((n : ℤ) : ℚ) = (n : ℚ)
  simp

-- This is the von Staudt–Clausen term that may survive in the denominator.
private noncomputable def correction (m k : ℕ) : ℚ :=
  if k = m ∧ (2 * m + 1).Prime then (weight m k : ℚ) / (2 * m + 1 : ℕ) else 0

private lemma corrected_term {m k : ℕ} (hk : k ≤ m) :
    (weight m k : ℚ) * Int.fract (bernoulli (2 * k)) + correction m k ∈ integerRationals := by
  let p := 2 * m + 1
  let s := (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k)
  have hp : p ∈ s ↔ k = m ∧ p.Prime := by
    simp only [s, mem_filter, mem_range]
    constructor
    · rintro ⟨hlt, hprime, _⟩
      exact ⟨by dsimp [p] at hlt; omega, hprime⟩
    · rintro ⟨rfl, hprime⟩
      exact ⟨by dsimp [p]; omega, hprime, by simp [p]⟩
  have hsplit : (∑ q ∈ s, (weight m k : ℚ) * (1 / q)) =
      (∑ q ∈ s.erase p, (weight m k : ℚ) * (1 / q)) + correction m k := by
    by_cases h : p ∈ s
    · rw [correction, if_pos (hp.mp h)]
      simpa only [mul_one_div] using (Finset.sum_erase_add s
        (fun q => (weight m k : ℚ) * (1 / q)) h).symm
    · rw [erase_eq_of_notMem h, correction, if_neg (mt hp.mpr h), add_zero]
  have hrest : (∑ q ∈ s.erase p, (weight m k : ℚ) * (1 / q)) ∈ integerRationals := by
    apply integerRationals.sum_mem
    intro q hq
    obtain ⟨hne, hq⟩ := mem_erase.mp hq
    obtain ⟨hlt, hprime, _⟩ := mem_filter.mp hq
    have hd := dvd_weight hk hprime (mem_range.mp hlt) hne
    rw [mul_one_div, ← Rat.natCast_div _ _ hd]
    exact nat_mem _
  have hV : bernoulli (2 * k) + (∑ q ∈ s, (1 : ℚ) / q) ∈ integerRationals :=
    Bernoulli.vonStaudt_clausen k
  have hw := integerRationals.mul_mem (nat_mem (weight m k)) hV
  rw [mul_add, mul_sum, hsplit] at hw
  have hf := integerRationals.mul_mem (nat_mem (weight m k)) (int_mem ⌊bernoulli (2 * k)⌋)
  have h := integerRationals.sub_mem (integerRationals.sub_mem hw hrest) hf
  convert h using 1
  unfold Int.fract
  ring

private lemma denominator (m : ℕ) :
    ((OMA.S_oeis_a128059.f m).den : ℤ) =
      if (2 * m + 1).Prime then (2 * m + 1 : ℕ) else 1 := by
  have h := integerRationals.sum_mem (t := range (m + 1))
    (fun k hk => corrected_term (m := m) (k := k) (by simpa using mem_range.mp hk))
  have hcorr : (∑ k ∈ range (m + 1), correction m k) = correction m m := by
    apply Finset.sum_eq_single m
    · intro k _ hk
      simp [correction, hk]
    · simp
  rw [sum_add_distrib, hcorr] at h
  have hsum : (∑ k ∈ range (m + 1), (weight m k : ℚ) * Int.fract (bernoulli (2 * k))) =
        OMA.S_oeis_a128059.f m := by
    unfold OMA.S_oeis_a128059.f
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [weight, scale, Nat.cast_mul]
    ring
  rw [hsum] at h
  obtain ⟨z, hz⟩ := h
  change (z : ℚ) = OMA.S_oeis_a128059.f m + correction m m at hz
  have hf : OMA.S_oeis_a128059.f m = (z : ℚ) - correction m m := by linarith
  rw [hf, Rat.intCast_sub_den]
  by_cases hp : (2 * m + 1).Prime
  · rw [if_pos hp, correction, if_pos ⟨rfl, hp⟩]
    have hscale : scale m ∣ m.factorial := by
      apply Finset.lcm_dvd
      intro q hq
      have hq' := mem_Icc.mp hq
      change q ∣ m.factorial
      exact Nat.dvd_factorial (by omega) hq'.2
    have hchoose : (m + m).choose m ∣ (m + m).factorial := by
      rw [← Nat.add_choose_mul_factorial_mul_factorial]
      exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
    have hcop : (2 * m + 1).Coprime (weight m m) := hp.coprime_iff_not_dvd.mpr (by
      intro h
      rcases hp.dvd_mul.mp h with h | h
      · have := hp.dvd_factorial.mp (h.trans hscale)
        omega
      · have := hp.dvd_factorial.mp (h.trans hchoose)
        omega)
    simpa only [Int.cast_natCast, Int.natAbs_natCast] using
      (Rat.den_div_eq_of_coprime (a := (weight m m : ℤ)) (b := ((2 * m + 1 : ℕ) : ℤ))
        (by positivity) (by simpa only [Int.natAbs_natCast] using hcop.symm))
  · simp [correction, hp]

end Proof_oeis_a128059

theorem OMA.solution : type_of% @OMA.S_oeis_a128059.main := by
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
    simpa using (Proof_oeis_a128059.denominator m).trans
      (Proof_oeis_a128059.numerator m).symm
