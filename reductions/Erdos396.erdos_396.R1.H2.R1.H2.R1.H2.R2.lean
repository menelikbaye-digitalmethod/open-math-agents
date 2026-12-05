import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1

/-! A balanced semiprime criterion for the eighteen residual linear forms.
For n = c*p*r+i the two second digits can be paid simultaneously by the
gap r-p. For c=i+1 the sector contains the open ratio interval from
1+1/(2c) to 1+1/(2c-1). The remaining simultaneous prime-factor problem
has no binomial coefficients, valuations or base expansions. -/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2

open Finset

/-- Two simultaneous carries at the square moduli from one factor gap. -/
def H1 : Prop := ∀ i c p r : ℕ, 0 < c → i < p →
  (p < r ∧ c*(r-p) < p ∧ p ≤ 2*(c*(r-p)) ∧ 2*(c*(r-p)) ≤ r) →
  let n := c*p*r+i
  p^2 ≤ 2*(n % p^2) ∧ r^2 ≤ 2*(n % r^2)

/-- Simultaneous balanced semiprime values of the eighteen linear forms. -/
def H2 : Prop := ∃ t : ℕ, ∀ i ∈ range 18, ∃ p r : ℕ,
  p.Prime ∧ r.Prime ∧ i < p ∧
  (p < r ∧ (i+1)*(r-p) < p ∧ p ≤ 2*((i+1)*(r-p)) ∧ 2*((i+1)*(r-p)) ≤ r) ∧
  (2431 * Nat.factorial 18)/(i+1)*(t+1)-1 = p*r

theorem count_square {n p : ℕ} (hp : p.Prime) (hit : p^2 ≤ 2*(n % p^2)) :
    1 ≤ ((Ico 1 (Nat.log p (n+n)+1)).filter
      (fun a => p^a ≤ n % p^a + n % p^a)).card := by
  have upper : p^2 ≤ n+n := by
    have := Nat.mod_le n (p^2)
    omega
  have exponent := Nat.le_log_of_pow_le hp.one_lt upper
  apply Finset.card_pos.mpr
  exact ⟨2,mem_filter.mpr ⟨mem_Ico.mpr ⟨by decide,by omega⟩,by simpa [two_mul] using hit⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.H2 := by
  rintro carry ⟨t, forms⟩
  refine ⟨t, ?_⟩
  dsimp only
  intro i hi
  obtain ⟨p,r,hp,hr,hip,sector,fac⟩ := forms i hi
  let M := 2431 * Nat.factorial 18
  let n := M*(t+1)-1
  have coeff := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.coefficients i hi
  have decomp := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.term_decomposition
    (M := M) (Nat.succ_pos t) coeff.1 coeff.2.1
  rw [fac] at decomp
  have hm : 19 ≤ M := by decide
  have big := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have hn : n = (i+1)*p*r+i := by
    change n-i = (i+1)*(p*r) at decomp
    rw [← Nat.mul_assoc] at decomp
    have il : i < 18 := mem_range.mp hi
    dsimp [n] at *
    omega
  have checks := carry i (i+1) p r (Nat.succ_pos _) hip sector
  change p^2 ≤ 2*(_ % p^2) ∧ r^2 ≤ 2*(_ % r^2) at checks
  rw [← hn] at checks
  intro l hl
  change l ∈ ((2431 * Nat.factorial 18)/(i+1)*(t+1)-1).primeFactors at hl
  change ((2431 * Nat.factorial 18)/(i+1)*(t+1)-1).factorization l ≤
    ((Ico 1 (Nat.log l (n+n)+1)).filter (fun a => l^a ≤ n % l^a + n % l^a)).card
  rw [fac] at hl ⊢
  obtain ⟨hlprime,hldvd,_⟩ := Nat.mem_primeFactors.mp hl
  have ne : p ≠ r := ne_of_lt sector.1
  rcases hlprime.dvd_mul.mp hldvd with a | a
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hlprime hp).mp a
    simpa [Nat.factorization_mul hlprime.ne_zero hr.ne_zero, hlprime.factorization,
      hr.factorization, ne, ne.symm] using count_square hlprime checks.1
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hlprime hr).mp a
    simpa [Nat.factorization_mul hp.ne_zero hlprime.ne_zero, hp.factorization,
      hlprime.factorization, ne, ne.symm] using count_square hlprime checks.2

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2
