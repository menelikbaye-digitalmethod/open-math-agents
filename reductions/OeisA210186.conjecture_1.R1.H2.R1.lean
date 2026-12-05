import OMAReductions.R_OeisA210186_conjecture_1_R1

-- Reduction OeisA210186.conjecture_1.R1.H2.R1 of step OeisA210186.conjecture_1.R1.H2
-- Credit: @Alewawa

/-! The least avoiding modulus below the square of the nth prime. -/

namespace OMA.R_OeisA210186_conjecture_1_R1_H2_R1

open scoped BigOperators

private def DividesPrimorialSum (n m : ℕ) : Prop :=
  ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ m ∣ i.kthPrimorial + j.kthPrimorial

private def SmallerPrimesDivide (n m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p < m → DividesPrimorialSum n p

private noncomputable def cutoff (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

private noncomputable def primeInterval (i j : ℕ) : ℕ :=
  ∏ k ∈ Finset.Ico i j, Nat.nth Nat.Prime k

/-- An avoiding modulus exists below the square of the nth prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 3000 < n →
    ∃ m : ℕ, 1 < m ∧ m < cutoff n ^ 2 ∧ ¬ DividesPrimorialSum n m

/-- Cover moduli with a repeated prime factor by cancelling the common factor
with the earlier primorial. -/
def H2 : Prop :=
  ∀ n m : ℕ, 3000 < n → 1 < m → m < cutoff n ^ 2 → ¬ Squarefree m →
    SmallerPrimesDivide n m →
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧
      m / m.gcd i.kthPrimorial ∣ 1 + primeInterval i j

/-- For a squarefree modulus with one large prime factor, find a pair that
simultaneously covers the small cofactor and the large prime. -/
def H3 : Prop :=
  ∀ n p d : ℕ, 3000 < n → p.Prime → cutoff n ≤ p →
    1 < d → d < cutoff n → Squarefree d → p * d < cutoff n ^ 2 →
    SmallerPrimesDivide n (p * d) →
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧
      p ∣ 1 + primeInterval i j ∧ d ∣ i.kthPrimorial + j.kthPrimorial

private theorem primorial_mul_interval {i j : ℕ} (hij : i ≤ j) :
    i.kthPrimorial * primeInterval i j = j.kthPrimorial :=
  Finset.prod_range_mul_prod_Ico _ hij

private theorem primorial_sum {i j : ℕ} (hij : i ≤ j) :
    i.kthPrimorial + j.kthPrimorial = i.kthPrimorial * (1 + primeInterval i j) := by
  rw [Nat.mul_add, Nat.mul_one, primorial_mul_interval hij]

private theorem squarefree_dvd_primorial {m k : ℕ} (hm : Squarefree m)
    (hsmall : ∀ p ∈ m.primeFactors, p < Nat.nth Nat.Prime k) :
    m ∣ k.kthPrimorial := by
  have hnonzero : k.kthPrimorial ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ =>
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r).ne_zero
  rw [← Nat.prod_primeFactors_of_squarefree hm]
  apply (Nat.prod_primeFactors_dvd_iff hnonzero).2
  intro p hp
  have hpPrime := (Nat.mem_primeFactors.mp hp).1
  refine Nat.mem_primeFactors.mpr ⟨hpPrime, ?_, hnonzero⟩
  have hr : Nat.count Nat.Prime p < k :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp
      (by simpa only [Nat.nth_count hpPrime] using hsmall p hp)
  unfold Nat.kthPrimorial
  simpa only [Nat.nth_count hpPrime] using
    (Finset.dvd_prod_of_mem (Nat.nth Nat.Prime) (Finset.mem_range.mpr hr))

private theorem sequence_eq_sInf (n : ℕ) :
    OeisA210186.a n = sInf {m : ℕ | 1 < m ∧ ¬ DividesPrimorialSum n m} := by
  unfold OeisA210186.a
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hm, h⟩
    exact ⟨hm, fun ⟨i, j, hi, hij, hj, hdiv⟩ => h i j hi hij hj hdiv⟩
  · rintro ⟨hm, h⟩
    exact ⟨hm, fun i j hi hij hj hdiv => h ⟨i, j, hi, hij, hj, hdiv⟩⟩

theorem main : H1 → H2 → H3 → OMA.R_OeisA210186_conjecture_1_R1.H2 := by
  intro h1 h2 h3 n hn
  rw [sequence_eq_sInf]
  let S : Set ℕ := {m | 1 < m ∧ ¬ DividesPrimorialSum n m}
  let m := sInf S
  change m.Prime
  obtain ⟨b, hb, hbBound, hbAvoid⟩ := h1 n hn
  have hbS : b ∈ S := ⟨hb, hbAvoid⟩
  have hleast : IsLeast S m := isLeast_csInf ⟨b, hbS⟩
  obtain ⟨hm, hmAvoid⟩ : 1 < m ∧ ¬ DividesPrimorialSum n m := hleast.1
  have hmBound : m < cutoff n ^ 2 := (hleast.2 hbS).trans_lt hbBound
  have hsmaller : SmallerPrimesDivide n m := by
    intro p hp hpm
    by_contra hpAvoid
    exact (not_le_of_gt hpm) (hleast.2 (show p ∈ S from ⟨hp.one_lt, hpAvoid⟩))
  by_contra hmPrime
  apply hmAvoid
  by_cases hmSquarefree : Squarefree m
  · by_cases hsmall : ∀ p ∈ m.primeFactors, p < cutoff n
    · have hdiv : m ∣ (n - 1).kthPrimorial :=
        squarefree_dvd_primorial hmSquarefree hsmall
      have hstep : (n - 1).kthPrimorial ∣ n.kthPrimorial :=
        ⟨primeInterval (n - 1) n, (primorial_mul_interval (Nat.sub_le n 1)).symm⟩
      exact ⟨n - 1, n, by omega, by omega, le_rfl, dvd_add hdiv (hdiv.trans hstep)⟩
    · push Not at hsmall
      obtain ⟨p, hp, hpLarge⟩ := hsmall
      obtain ⟨hpPrime, hpDvd, _⟩ := Nat.mem_primeFactors.mp hp
      obtain ⟨d, heq⟩ := hpDvd
      have hd : 1 < d := by
        by_contra! hd
        interval_cases d
        · simp [heq] at hm
        · exact hmPrime (by simpa [heq] using hpPrime)
      have hdSmall : d < cutoff n := by
        by_contra! hdLarge
        apply (not_le_of_gt hmBound)
        rw [heq, pow_two]
        exact Nat.mul_le_mul hpLarge hdLarge
      have hdSquarefree : Squarefree d :=
        hmSquarefree.squarefree_of_dvd (by rw [heq]; exact dvd_mul_left d p)
      have hcoprime : p.Coprime d :=
        hpPrime.coprime_iff_not_dvd.mpr fun h =>
          (not_le_of_gt (hdSmall.trans_le hpLarge)) (Nat.le_of_dvd (by omega) h)
      obtain ⟨i, j, hi, hij, hj, hpRatio, hdSum⟩ :=
        h3 n p d hn hpPrime hpLarge hd hdSmall hdSquarefree (heq ▸ hmBound) (heq ▸ hsmaller)
      have hpSum : p ∣ i.kthPrimorial + j.kthPrimorial := by
        rw [primorial_sum hij.le]
        exact dvd_mul_of_dvd_right hpRatio _
      exact ⟨i, j, hi, hij, hj, heq.symm ▸ hcoprime.mul_dvd_of_dvd_of_dvd hpSum hdSum⟩
  · obtain ⟨i, j, hi, hij, hj, hratio⟩ := h2 n m hn hm hmBound hmSquarefree hsmaller
    refine ⟨i, j, hi, hij, hj, ?_⟩
    have hmul := Nat.mul_dvd_mul (Nat.gcd_dvd_right m i.kthPrimorial) hratio
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left m i.kthPrimorial), ← primorial_sum hij.le] at hmul

end OMA.R_OeisA210186_conjecture_1_R1_H2_R1
