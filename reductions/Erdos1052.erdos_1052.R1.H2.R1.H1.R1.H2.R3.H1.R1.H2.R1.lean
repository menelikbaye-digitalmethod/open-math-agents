import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H1.R1.H2
-- Credit: @neebs12

/-!
A simple Mersenne prime p has a simple supplier q with p dividing q+1.
The balance equation shows that q comes from the binary seed, the repeated
kernel, or another simple prime s. The last case gives s+1 ≥ 2q. In the seed
case the power of two dividing q-1 strengthens q+1 ≥ 2p, reaching
q+1 ≥ 2p^2 when the dyadic rank of q-1 exceeds that of p+1.
-/

open Finset

namespace Erdos1052MersenneSupplier

theorem even_quotient {p q : ℕ} (hp : Odd p) (hq : Odd q) (hdiv : p ∣ q + 1) :
    ∃ u : ℕ, q + 1 = 2 * p * u := by
  obtain ⟨v, hv⟩ := hdiv
  have hpodd := Nat.odd_iff.mp hp
  have hqodd := Nat.odd_iff.mp hq
  have hvEven : v % 2 = 0 := by
    have h := congrArg (fun m : ℕ => m % 2) hv
    rw [Nat.mul_mod, hpodd, one_mul, Nat.mod_mod] at h
    omega
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hvEven
  exact ⟨u, by rw [hv, hu]; ring⟩

theorem double_le {p q : ℕ} (hp : Odd p) (hq : Odd q) (hdiv : p ∣ q + 1) :
    2 * p ≤ q + 1 := by
  obtain ⟨u, hsum⟩ := even_quotient hp hq hdiv
  have hu : 1 ≤ u := by
    by_contra! hz
    have : u = 0 := by omega
    simp [this] at hsum
  rw [hsum]
  simpa using Nat.mul_le_mul_left (2 * p) hu

/-- A Mersenne prime's odd supplier must be large if its shift has
a large power of two on the opposite side. -/
theorem lower_bound {p q k r : ℕ} (hk : 1 ≤ k)
    (hp : p + 1 = 2 ^ k) (hq : Odd q) (hdiv : p ∣ q + 1)
    (hcongr : 2 ^ (r + 1) ∣ q - 1) :
    2 * p * (2 ^ min k r - 1) ≤ q + 1 := by
  have hpodd : p % 2 = 1 := by
    have htwo : 2 ∣ p + 1 := by
      rw [hp]
      exact dvd_pow_self 2 (by omega)
    have h := Nat.mod_eq_zero_of_dvd htwo
    omega
  obtain ⟨u, hsum⟩ := even_quotient (Nat.odd_iff.mpr hpodd) hq hdiv
  have hpu : 0 < p * u := by
    rw [mul_assoc] at hsum
    omega
  have hdiff : q - 1 = (p * u - 1) * 2 := by
    rw [mul_assoc] at hsum
    omega
  have hsub : 2 ^ r ∣ p * u - 1 := by
    obtain ⟨c, hc⟩ := hcongr
    refine ⟨c, ?_⟩
    rw [hdiff, pow_succ, Nat.mul_right_comm] at hc
    omega
  have hsubMin : 2 ^ min k r ∣ p * u - 1 :=
    (pow_dvd_pow 2 (min_le_right _ _)).trans hsub
  have hnextMin : 2 ^ min k r ∣ (p + 1) * u := by
    rw [hp]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (min_le_left _ _)) u
  have extract : (p + 1) * u - (p * u - 1) = u + 1 := by rw [add_mul, one_mul]; omega
  have hu1 : 2 ^ min k r ∣ u + 1 := extract ▸ Nat.dvd_sub hnextMin hsubMin
  have hlo : 2 ^ min k r ≤ u + 1 := Nat.le_of_dvd (by omega) hu1
  rw [hsum]
  apply Nat.mul_le_mul_left
  omega

/-- In the full-rank case the supplier is at least quadratic in the Mersenne prime. -/
theorem quadratic {p q k : ℕ} (hk : 1 ≤ k) (hp : p + 1 = 2 ^ k)
    (hq : Odd q) (hdiv : p ∣ q + 1) (hcongr : 2 ^ (k + 1) ∣ q - 1) :
    2 * p ^ 2 ≤ q + 1 := by
  have h := lower_bound hk hp hq hdiv hcongr
  rw [min_self, ← hp, Nat.add_sub_cancel] at h
  simpa [pow_two, mul_assoc] using h

end Erdos1052MersenneSupplier

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

/-- The supplier q divides the binary seed and satisfies the dyadic lower bound. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)),
      p + 1 = 2 ^ (p + 1).factorization 2 →
      ∀ q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)),
        p ∣ q + 1 → 2 * p ≤ q + 1 →
        q ∣ 2 ^ n.factorization 2 + 1 →
        2 * p * (2 ^ min ((p + 1).factorization 2) ((q - 1).factorization 2 - 1) - 1) ≤ q + 1 →
        p ≤ B

/-- The supplier q misses the binary seed and divides the repeated kernel successor. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)),
      p + 1 = 2 ^ (p + 1).factorization 2 →
      ∀ q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)),
        p ∣ q + 1 → 2 * p ≤ q + 1 →
        ¬ q ∣ 2 ^ n.factorization 2 + 1 → q ∣ 1 + z ^ n.factorization z →
        p ≤ B

/-- The supplier q is itself supplied by a larger simple prime. -/
def H3 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)),
      p + 1 = 2 ^ (p + 1).factorization 2 →
      ∀ q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)),
        p ∣ q + 1 → 2 * p ≤ q + 1 →
        ¬ q ∣ 2 ^ n.factorization 2 + 1 → ¬ q ∣ 1 + z ^ n.factorization z →
        ∀ s ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)),
          q ∣ s + 1 → 2 * q ≤ s + 1 → p ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H1_R1.H2 := by
  rintro ⟨B₁, h₁⟩ ⟨B₂, h₂⟩ ⟨B₃, h₃⟩
  refine ⟨max B₁ (max B₂ B₃), ?_⟩
  intro n hn z hz hlo hhi hrep hmod h5 h7 p hp hmers ⟨q, hq, hpq⟩
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  have hzs := ((hrep z).mpr rfl).2.2
  have hzmem := Nat.mem_primeFactors.mpr
    ⟨hz, (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzs, hn.2.ne'⟩
  have simple : ∀ t ∈ n.primeFactors, t ≠ 2 → t ≠ z → n.factorization t = 1 := by
    intro t ht ht2 htz
    have hprime := Nat.prime_of_mem_primeFactors ht
    have hpos := hprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors ht)
    by_contra hnot
    exact htz ((hrep t).mp
      ⟨hprime, ht2, (hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzmem (by omega) simple
  change ∀ t ∈ P, t.Prime ∧ t ≠ 2 at hP
  change (2 ^ n.factorization 2 + 1) * (1 + z ^ n.factorization z) *
      ∏ t ∈ P, (t + 1) = 2 ^ (n.factorization 2 + 1) * z ^ n.factorization z *
      ∏ t ∈ P, t at E
  have odd_mem (t : ℕ) (ht : t ∈ P) : Odd t :=
    (hP t ht).1.odd_of_ne_two (hP t ht).2
  have hpq₂ := Erdos1052MersenneSupplier.double_le (odd_mem p hp) (odd_mem q hq) hpq
  by_cases hseed : q ∣ 2 ^ n.factorization 2 + 1
  · have hk : 1 ≤ (p + 1).factorization 2 := by
      by_contra! h
      have hzero : (p + 1).factorization 2 = 0 := by omega
      rw [hzero, pow_zero] at hmers
      have htwo := (hP p hp).1.two_le
      omega
    have hq₂ : 2 ∣ q - 1 := by
      obtain ⟨w, hw⟩ := odd_mem q hq
      exact ⟨w, by omega⟩
    have hx : 1 ≤ (q - 1).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd (by have := (hP q hq).1.two_le; omega) hq₂
    have hcongr : 2 ^ ((q - 1).factorization 2 - 1 + 1) ∣ q - 1 := by
      rw [Nat.sub_add_cancel hx]
      exact Nat.ordProj_dvd _ _
    have sharpened := Erdos1052MersenneSupplier.lower_bound hk hmers (odd_mem q hq) hpq hcongr
    exact (h₁ n hn z hz hlo hhi hrep hmod h5 h7 p hp hmers q hq hpq hpq₂ hseed sharpened).trans
      (le_max_left _ _)
  by_cases hkernel : q ∣ 1 + z ^ n.factorization z
  · exact (h₂ n hn z hz hlo hhi hrep hmod h5 h7 p hp hmers q hq hpq hpq₂ hseed hkernel).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hdvd_lhs : q ∣ (2 ^ n.factorization 2 + 1) * (1 + z ^ n.factorization z) *
      ∏ t ∈ P, (t + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun t => t) hq).mul_left _
  have hqPrime := (hP q hq).1
  have hprod := (hqPrime.dvd_mul.mp hdvd_lhs).resolve_left
    (fun h => (hqPrime.dvd_mul.mp h).elim hseed hkernel)
  obtain ⟨s, hs, hqs⟩ := (Prime.dvd_finsetProd_iff hqPrime.prime _).mp hprod
  have hqs₂ := Erdos1052MersenneSupplier.double_le (odd_mem q hq) (odd_mem s hs) hqs
  exact (h₃ n hn z hz hlo hhi hrep hmod h5 h7 p hp hmers q hq hpq hpq₂ hseed hkernel
    s hs hqs hqs₂).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H1_R1_H2_R1
