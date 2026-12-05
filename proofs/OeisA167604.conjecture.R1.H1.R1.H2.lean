import OMAReductions.R_OeisA167604_conjecture_R1_H1_R1
-- Step OeisA167604.conjecture.R1.H1.R1.H2: hypothesis H2 of reduction OeisA167604.conjecture.R1.H1.R1
-- Credit: @muhuuh

/-!
Each `product m` is squarefree and its prime divisors are exactly `a 1, …, a m`, by induction on `m`.
For `N = product m` squarefree, the product `P` of the `e + N / e` over the divisors `e` of `N` is a
multiple of `1 + N ≥ 2`, so `a (m + 1) = minFac P` is a prime dividing some `e + N / e`. A prime
dividing `N` divides exactly one of `e` and `N / e`, hence not their sum; so `a (m + 1) ∤ N`, and
`product (m + 1) = N * a (m + 1)` is squarefree with prime divisors those of `N` and `a (m + 1)`.
-/

namespace OMA.R_OeisA167604_conjecture_R1_H1_R1_H2_proof

open OeisA167604

/-- A prime dividing a squarefree `N` divides no `e + N / e` with `e ∣ N`. -/
theorem not_dvd_shift' {N r e : ℕ} (hN : Squarefree N) (hr : r.Prime) (hrN : r ∣ N) (he : e ∣ N) :
    ¬ r ∣ e + N / e := by
  intro hre
  have hmul : e * (N / e) = N := Nat.mul_div_cancel' he
  have hboth : r ∣ e ∧ r ∣ N / e := by
    rcases (Nat.Prime.dvd_mul hr).1 (hmul ▸ hrN) with h | h
    · exact ⟨h, (Nat.dvd_add_right h).1 hre⟩
    · exact ⟨(Nat.dvd_add_left h).1 hre, h⟩
  have hrr : r * r ∣ N := hmul ▸ Nat.mul_dvd_mul hboth.1 hboth.2
  exact hr.one_lt.ne' (Nat.isUnit_iff.mp (hN r hrr))

end OMA.R_OeisA167604_conjecture_R1_H1_R1_H2_proof

open OeisA167604

theorem OMA.solution : OMA.R_OeisA167604_conjecture_R1_H1_R1.H2 := by
  intro m
  induction m with
  | zero =>
    refine ⟨by simp [product], fun q hq => ?_⟩
    simp only [product, Nat.dvd_one]
    constructor
    · intro h
      exact absurd h hq.one_lt.ne'
    · rintro ⟨i, hi1, hi0, -⟩
      omega
  | succ m ih =>
    obtain ⟨hsqf, hdiv⟩ := ih
    have hN0 : product m ≠ 0 := hsqf.ne_zero
    have hprod : product (m + 1) =
        product m * Nat.minFac (∏ e ∈ (product m).divisors, (e + product m / e)) := rfl
    have ha : a (m + 1) = Nat.minFac (∏ e ∈ (product m).divisors, (e + product m / e)) := rfl
    have h1P : 1 + product m ∣ ∏ e ∈ (product m).divisors, (e + product m / e) := by
      have := Finset.dvd_prod_of_mem (fun e => e + product m / e)
        (Nat.mem_divisors.2 ⟨one_dvd (product m), hN0⟩)
      simpa using this
    have hP1 : (∏ e ∈ (product m).divisors, (e + product m / e)) ≠ 1 := by
      intro h
      rw [h] at h1P
      have := Nat.le_of_dvd one_pos h1P
      have : 1 ≤ product m := Nat.one_le_iff_ne_zero.mpr hN0
      omega
    have hr := Nat.minFac_prime hP1
    have hrN : ¬ Nat.minFac (∏ e ∈ (product m).divisors, (e + product m / e)) ∣ product m := by
      intro hrN
      obtain ⟨e, he, hre⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 (Nat.minFac_dvd _)
      exact OMA.R_OeisA167604_conjecture_R1_H1_R1_H2_proof.not_dvd_shift' hsqf hr hrN
        (Nat.mem_divisors.1 he).1 hre
    rw [hprod]
    refine ⟨?_, fun q hq => ?_⟩
    · rw [Nat.squarefree_mul (((Nat.Prime.coprime_iff_not_dvd hr).2 hrN).symm)]
      exact ⟨hsqf, hr.prime.squarefree⟩
    · rw [Nat.Prime.dvd_mul hq, hdiv q hq, Nat.prime_dvd_prime_iff_eq hq hr]
      constructor
      · rintro (⟨i, hi1, him, hai⟩ | hqr)
        · exact ⟨i, hi1, by omega, hai⟩
        · exact ⟨m + 1, by omega, le_refl _, by rw [ha, hqr]⟩
      · rintro ⟨i, hi1, him, hai⟩
        rcases Nat.lt_or_ge i (m + 1) with h | h
        · exact Or.inl ⟨i, hi1, by omega, hai⟩
        · have hi : i = m + 1 := by omega
          subst hi
          exact Or.inr (by rw [← hai, ha])
