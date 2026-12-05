import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2

/-!
For an odd prime p, unitary perfection identifies v_p(n) with the sum of
v_p(1 + q^e) over the prime powers exactly dividing n. This gives two
local congruence tests. Modulo p, count the distinct sources of a factor p.
Modulo a fixed power p^(D+1), exclude a single source of that depth.
The source q = p is impossible. At every other source Euler's theorem
allows the tests to use only the exponent residue modulo the totient.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1

private theorem reduce_exponent {q m : ℕ} (h : q.Coprime m) (e : ℕ)
    (hd : m ∣ 1 + q ^ e) : m ∣ 1 + q ^ (e % m.totient) := by
  have hpow : q ^ e ≡ q ^ (e % m.totient) [MOD m] := calc
    q ^ e = q ^ (e % m.totient) * (q ^ m.totient) ^ (e / m.totient) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ q ^ (e % m.totient) * 1 ^ (e / m.totient) [MOD m] :=
      ((Nat.ModEq.pow_totient h).pow _).mul_left _
    _ = q ^ (e % m.totient) := by simp
  exact Nat.modEq_zero_iff_dvd.mp ((hpow.add_left 1).symm.trans
    (Nat.modEq_zero_iff_dvd.mpr hd))

/-- Uniform bound on the number of distinct sources passing the mod-p test. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      (n.primeFactors.filter (fun q => q ≠ p ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤ K

/-- A uniform depth at which every individual prime-power congruence fails. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, q ≠ p →
      ¬ p ^ (D + 1) ∣ 1 + q ^ (n.factorization q % Nat.totient (p ^ (D + 1)))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2.H2 := by
  rintro ⟨K, hK⟩ ⟨D, hD⟩
  refine ⟨K * D, ?_⟩
  intro n hn hc p hmem
  obtain ⟨hpn, hodd, _⟩ := Finset.mem_filter.mp hmem
  have hp := Nat.prime_of_mem_primeFactors hpn
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  let S := n.primeFactors.filter (fun q => p ∣ f q)
  have hf (q : ℕ) : f q ≠ 0 := by dsimp [f]; omega
  have hother (q : ℕ) (hq : q ∈ S) : q ≠ p := by
    intro heq
    have he := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpn)
    have hd : p ∣ 1 + p ^ n.factorization p := by
      simpa only [f, heq] using (show p ∣ f q from (Finset.mem_filter.mp hq).2)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self p he.ne')).mpr hd)
  have hcop (q : ℕ) (hq : q ∈ S) : q.Coprime p := by
    have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    exact (Nat.coprime_primes hprime hp).mpr (hother q hq)
  have hsize : S.card ≤ K := by
    apply le_trans (Finset.card_le_card ?_) (hK n hn hc p hp hodd)
    intro q hq
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨hm, hother q hq, ?_⟩
    simpa only [Nat.totient_prime hp] using reduce_exponent (hcop q hq) _ hd
  have hlocal (q : ℕ) (hq : q ∈ S) : (f q).factorization p ≤ D := by
    by_contra! hlt
    have hd := (hp.pow_dvd_iff_le_factorization (hf q)).mpr (Nat.succ_le_of_lt hlt)
    exact hD n hn hc p hp hodd q (Finset.mem_filter.mp hq).1 (hother q hq)
      (reduce_exponent ((hcop q hq).pow_right _) _ hd)
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  have hprod : ∏ q ∈ n.primeFactors, f q = 2 * n := hsum
  have htwo : ¬ p ∣ 2 := fun h => hodd ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
  calc
    n.factorization p = (2 * n).factorization p := by
      rw [Nat.factorization_mul (by decide) hnpos.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd htwo, zero_add]
    _ = ∑ q ∈ n.primeFactors, (f q).factorization p := by
      rw [← hprod, Nat.factorization_prod_apply (fun q _ => hf q)]
    _ = ∑ q ∈ S, (f q).factorization p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hq hout
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hout (Finset.mem_filter.mpr ⟨hq, hd⟩))
    _ ≤ ∑ _q ∈ S, D := Finset.sum_le_sum hlocal
    _ = S.card * D := by simp
    _ ≤ K * D := Nat.mul_le_mul_right _ hsize

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1
