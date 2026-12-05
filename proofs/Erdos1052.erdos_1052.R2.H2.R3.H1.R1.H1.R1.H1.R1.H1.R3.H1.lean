import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R1.H1.R3.H1
-- Shorter proof of the identical statement: port of the merged proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R2.H2.R1.H2.R3.H1 on main.
-- Submitted by @McCune1 (LeanSolver). Original author credit stays with that proof.

/-! Every `p ∈ S` is an odd prime, so `2 ^ S.card ∣ ∏ p ∈ S, (1 + p)`, which divides the left side.
The right side is `2 ^ (a + 1)` times the odd number `c * ∏ p ∈ S, p`, hence `S.card ≤ a + 1`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H1_R3.H1 := by
  intro c a S hc ha hS h
  have h2 : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hp (p) (hp : p ∈ S) : p ≠ 2 := fun e => (hS p hp).2 (e ▸ h2)
  have hd := (Finset.prod_dvd_prod_of_dvd (fun _ => 2) (fun p => 1 + p) fun p hq => by
    have := ((hS p hq).1.eq_two_or_odd).resolve_left (hp p hq)
    omega).mul_left (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p))
  rw [h, Finset.prod_const,
    show 2 * (2 ^ a * c) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) by ring] at hd
  refine (Nat.pow_dvd_pow_iff_le_right one_lt_two).1 ((Nat.Coprime.pow_left _
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 ?_)).dvd_of_dvd_mul_right hd)
  rw [Nat.prime_two.dvd_mul, Prime.dvd_finsetProd_iff Nat.prime_two.prime]
  rintro (h | ⟨p, hq, h⟩)
  · exact Nat.not_even_iff_odd.2 hc (even_iff_two_dvd.2 h)
  · exact hp p hq ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hq).1).1 h).symm
