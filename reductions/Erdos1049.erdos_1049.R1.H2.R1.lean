import OMAReductions.R_Erdos1049_erdos_1049_R1

-- Reduction Erdos1049.erdos_1049.R1.H2.R1 of step Erdos1049.erdos_1049.R1.H2
-- Credit: @Alewawa

/-! A tail estimate and a finite congruence criterion for the Lambert series. -/

namespace OMA.R_Erdos1049_erdos_1049_R1_H2_R1

open scoped BigOperators

/-- A uniform one-sided tail estimate for the divisor generating series. -/
def H1 : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∀ N : ℕ,
    let f : ℕ → ℝ := fun n => ((n + 1).divisors.card : ℝ) * r ^ (n + 1)
    let R := (∑' n, f n) - ∑ n ∈ Finset.range N, f n
    0 ≤ R ∧ R ≤ (N + 1 : ℝ) * r ^ (N + 1) / (1 - r) ^ 2

/-- The first `N` terms of the divisor series at `b/a`, scaled by `a ^ N`. -/
private def scaledPartial (a b : ℤ) (N : ℕ) : ℤ :=
  ∑ n ∈ Finset.range N, ((n + 1).divisors.card : ℤ) * b ^ (n + 1) * a ^ (N - (n + 1))

/-- A finite residue certificate for each candidate denominator `d`. -/
def H2 : Prop :=
  ∀ a b : ℤ, 1 < b → b < a → a.natAbs.Coprime b.natAbs →
    ∀ d : ℤ, 0 < d → ∃ N : ℕ,
      d * (N + 1 : ℤ) * b ^ (N + 1) * a <
        (a - b) ^ 2 * ((-(d * scaledPartial a b N)) % a ^ N)

private theorem cast_scaledPartial (a b : ℤ) (N : ℕ) (ha : (a : ℝ) ≠ 0) :
    (scaledPartial a b N : ℝ) =
      (a : ℝ) ^ N * ∑ n ∈ Finset.range N,
        ((n + 1).divisors.card : ℝ) * ((b : ℝ) / a) ^ (n + 1) := by
  rw [scaledPartial, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hpow : (a : ℝ) ^ N = (a : ℝ) ^ (N - (n + 1)) * (a : ℝ) ^ (n + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by simpa using Finset.mem_range.mp hn)]
  push_cast
  rw [hpow, div_pow]
  field_simp

theorem main : H1 → H2 → OMA.R_Erdos1049_erdos_1049_R1.H2 := by
  intro htail hres t ht hnonint
  let a : ℤ := t.num
  let b : ℤ := t.den
  have hb : 1 < b := by
    have hd := t.den_pos
    have hne : t.den ≠ 1 := fun h => hnonint t.num ((t.den_eq_one_iff.mp h).symm)
    dsimp [b]
    omega
  have hbR : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have htR : 1 < (t : ℝ) := by exact_mod_cast ht
  have htfrac : (t : ℝ) = (a : ℝ) / b := by simpa [a, b] using (Rat.cast_def t (K := ℝ))
  have hbaR : (b : ℝ) < a := by
    rw [htfrac, lt_div_iff₀ hbR, one_mul] at htR
    exact htR
  have hba : b < a := by exact_mod_cast hbaR
  have haR : 0 < (a : ℝ) := hbR.trans hbaR
  have ha : 0 < a := by exact_mod_cast haR
  have hcop : a.natAbs.Coprime b.natAbs := by simpa [a, b] using t.reduced
  let r : ℝ := (b : ℝ) / a
  have hr0 : 0 < r := div_pos hbR haR
  have hr1 : r < 1 := (div_lt_one haR).mpr hbaR
  let f : ℕ → ℝ := fun n => ((n + 1).divisors.card : ℝ) * r ^ (n + 1)
  have hinv : (t : ℝ)⁻¹ = r := by rw [htfrac, inv_div]
  rw [Erdos1049.lambert_series_eq_num_divisor_sum t]
  simp_rw [div_eq_mul_inv, ← inv_pow, hinv]
  change Irrational (∑' n : ℕ+, (fun k : ℕ => (k.divisors.card : ℝ) * r ^ k) (n : ℕ))
  rw [tsum_pnat_eq_tsum_succ (f := fun k : ℕ => (k.divisors.card : ℝ) * r ^ k)]
  change Irrational (∑' n, f n)
  rintro ⟨q, hq⟩
  let d : ℤ := q.den
  have hd : 0 < d := by
    change 0 < (q.den : ℤ)
    exact_mod_cast q.den_pos
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hqfrac : (q : ℝ) = (q.num : ℝ) / d := by simpa [d] using (Rat.cast_def q (K := ℝ))
  obtain ⟨N, hN⟩ := hres a b hb hba hcop d hd
  let A : ℤ := scaledPartial a b N
  let M : ℤ := a ^ N
  let E : ℤ := M * q.num - d * A
  let R : ℝ := (∑' n, f n) - ∑ n ∈ Finset.range N, f n
  have hR : 0 ≤ R ∧ R ≤ (N + 1 : ℝ) * r ^ (N + 1) / (1 - r) ^ 2 :=
    htail r hr0 hr1 N
  have hA : (A : ℝ) = (a : ℝ) ^ N * ∑ n ∈ Finset.range N, f n :=
    cast_scaledPartial a b N haR.ne'
  have hDR : (E : ℝ) = (d : ℝ) * (a : ℝ) ^ N * R := by
    dsimp [E, M, R]
    push_cast
    rw [hA, ← hq, hqfrac]
    field_simp
  have hE : 0 ≤ E := by
    have hEreal : 0 ≤ (E : ℝ) := by
      rw [hDR]
      exact mul_nonneg (mul_nonneg hdR.le (pow_nonneg haR.le _)) hR.1
    exact_mod_cast hEreal
  have hmod : (-(d * A)) % M ≤ E := by
    have h := Int.emod_add_mul_ediv E M
    have hquot : 0 ≤ M * (E / M) :=
      mul_nonneg (pow_nonneg ha.le _) (Int.ediv_nonneg hE (pow_nonneg ha.le _))
    have hrem : E % M ≤ E := by omega
    simpa [E] using hrem
  have hdiff : 0 < (a : ℝ) - b := sub_pos.mpr hbaR
  have hbound :
      ((a : ℝ) - b) ^ 2 * (E : ℝ) ≤ (d : ℝ) * (N + 1 : ℝ) * (b : ℝ) ^ (N + 1) * a := by
    rw [hDR]
    calc
      _ ≤ ((a : ℝ) - b) ^ 2 * ((d : ℝ) * (a : ℝ) ^ N *
          ((N + 1 : ℝ) * r ^ (N + 1) / (1 - r) ^ 2)) := by gcongr; exact hR.2
      _ = _ := by
        dsimp [r]
        have hone : 1 - (b : ℝ) / a = ((a : ℝ) - b) / a := by
          field_simp
        rw [hone, div_pow, div_pow, pow_succ (a : ℝ) N]
        field_simp
  have hboundZ : (a - b) ^ 2 * E ≤ d * (N + 1 : ℤ) * b ^ (N + 1) * a := by
    exact_mod_cast hbound
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hmod (sq_nonneg (a - b))).trans hboundZ)) hN

end OMA.R_Erdos1049_erdos_1049_R1_H2_R1
