import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1

-- Reduction Erdos382.erdos_382.parts.ii.R1.H2.R2 of step Erdos382.erdos_382.parts.ii.R1.H2
-- Credit: @Alewawa

/-!
A finite prime-factor certificate handles widths up to 17. For larger widths, a
binomial coefficient bounds the prime factors of an interval containing a prime square.
-/

namespace OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R2

open scoped BigOperators

def H1 : Prop :=
  Nat.Prime 111084983 ∧
    ∀ m ∈ Finset.Icc (12339873448110272 : ℕ) 12339873448110289,
      ∀ q : ℕ, q.Prime → q ∣ m → q ≤ 111084983

def H2 : Prop :=
  ∀ k : ℕ, 18 ≤ k → ∃ p n : ℕ,
    p.Prime ∧ k < p ∧ p ^ 2 ≤ n ∧ n ≤ p ^ 2 + k ∧
      ∀ q : ℕ, q.Prime → q ∣ n.choose (k + 1) → q ≤ p

private theorem repeated_of_square {u v p : ℕ} (hu : 1 ≤ u) (hp : p.Prime)
    (hsq : p ^ 2 ∈ Finset.Icc u v)
    (hsmooth : ∀ m ∈ Finset.Icc u v, ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p) :
    Erdos382.LargestPrimeRepeated u v := by
  let P := ∏ m ∈ Finset.Icc u v, m
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun m hm => by
    have hmu := (Finset.mem_Icc.mp hm).1
    omega
  have hsqP : p ^ 2 ∣ P := Finset.dvd_prod_of_mem (fun m : ℕ => m) hsq
  have hpP : p ∣ P := (dvd_pow_self p two_ne_zero).trans hsqP
  have hPgt : 1 < P := hp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hpP)
  have hmax : P.maxPrimeFac = p := by
    apply Nat.maxPrimeFac_eq_of_dvd_of_le _ _ (Nat.pos_of_ne_zero hP) hp hpP
    have hq := Nat.prime_maxPrimeFac_of_one_lt _ hPgt
    obtain ⟨m, hm, hd⟩ := (hq.prime.dvd_finsetProd_iff (fun m : ℕ => m)).1
      (Nat.maxPrimeFac_dvd (n := P))
    exact hsmooth m hm _ hq hd
  have ⟨husq, hsqv⟩ := Finset.mem_Icc.mp hsq
  have hpp : p ≤ p ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left p (show 1 ≤ p from hp.pos)
  refine ⟨hu, husq.trans hsqv, hp.two_le.trans (hpp.trans hsqv), ?_⟩
  change P.maxPrimeFac ^ 2 ∣ P
  rwa [hmax]

theorem main : H1 → H2 → OMA.R_Erdos382_erdos_382_parts_ii_R1.H2 := by
  intro h1 h2 k hk
  by_cases hsmall : k ≤ 17
  · have hs : (111084983 : ℕ) ^ 2 ∈
        Finset.Icc 12339873448110272 12339873448110289 := by
      norm_num [Finset.mem_Icc]
    exact ⟨12339873448110272, 12339873448110289,
      repeated_of_square (by norm_num) h1.1 hs h1.2, by omega⟩
  · obtain ⟨p, n, hp, hkp, hpn, hnp, hchoose⟩ := h2 k (by omega)
    have hpp : p ≤ p ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul_left p (show 1 ≤ p from hp.pos)
    have hkn : k < n := hkp.trans_le (hpp.trans hpn)
    have hs : p ^ 2 ∈ Finset.Icc (n - k) n := Finset.mem_Icc.mpr ⟨by omega, hpn⟩
    refine ⟨n - k, n, repeated_of_square (by omega) hp hs ?_, by omega⟩
    intro m hm q hq hqm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    have hqd : q ∣ n.descFactorial (k + 1) := by
      rw [Nat.descFactorial_eq_prod_range]
      have hi : n - m ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have hf : q ∣ n - (n - m) := by
        rwa [show n - (n - m) = m by omega]
      exact hf.trans (Finset.dvd_prod_of_mem _ hi)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hqd
    rcases hq.dvd_mul.mp hqd with hf | hc
    · exact (hq.dvd_factorial.mp hf).trans (by omega)
    · exact hchoose q hq hc

end OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R2
