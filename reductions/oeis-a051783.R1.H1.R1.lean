import OMAReductions.R_oeis_a051783_R1

-- Reduction oeis-a051783.R1.H1.R1 of step oeis-a051783.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a051783_R1_H1_R1

open OMA.S_oeis_a051783

/-- Proper prime powers in the sequence fail the lifted Fermat congruence. -/
def H1 : Prop :=
  ∀ j p a : ℕ, p.Prime → 2 ≤ a → p ^ a = 9 ^ j + 2 →
    ¬ (2 ^ (p - 1) ≡ 1 [MOD p ^ a])

/-- With distinct prime divisors, some prime-power component obstructs the order conditions. -/
def H2 : Prop :=
  ∀ j : ℕ, let N := 9 ^ j + 2
    1 < N.primeFactors.card →
    ∃ p ∈ N.primeFactors,
      let d := orderOf (2 : ZMod (p ^ N.factorization p))
      ¬ (d ∣ 9 ^ j + 1) ∨ d ∣ (9 ^ j + 1) / 2

private theorem localOrder {N d m : ℕ} (hN : 0 < N) (hd : d ∣ N) (hd₂ : 2 < d)
    (hm : N - 1 = 2 * m) (hc : 2 ^ m ≡ N - 1 [MOD N]) :
    (orderOf (2 : ZMod d) ∣ N - 1) ∧ ¬ (orderOf (2 : ZMod d) ∣ m) := by
  have hzero : (N : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff N d).2 hd
  have hneg : (2 : ZMod d) ^ m = -1 := by
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ d).2 (hc.of_dvd hd)
    simpa [Nat.cast_sub (Nat.succ_le_of_lt hN), hzero] using hcast
  refine ⟨orderOf_dvd_of_pow_eq_one ?_, ?_⟩
  · rw [hm, mul_comm, pow_mul, hneg, neg_one_sq]
  · let : Fact (2 < d) := ⟨hd₂⟩
    intro h
    exact ZMod.neg_one_ne_one (hneg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))

private theorem primePowerFermat {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hcop : Nat.Coprime 2 (p ^ a))
    (hord : orderOf (2 : ZMod (p ^ a)) ∣ p ^ a - 1) :
    2 ^ (p - 1) ≡ 1 [MOD p ^ a] := by
  have hEuler : (2 : ZMod (p ^ a)) ^ (p ^ a).totient = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.pow_totient hcop)
  have ht := orderOf_dvd_of_pow_eq_one hEuler
  rw [Nat.totient_prime_pow hp ha] at ht
  have hcop' : (p ^ a).Coprime (p ^ a - 1) :=
    (Nat.coprime_self_sub_right (Nat.pow_pos hp.pos)).2 (Nat.coprime_one_right _)
  have hcopFactor := hcop'.coprime_dvd_left (pow_dvd_pow p (Nat.sub_le a 1))
  have hcopOrder := (hcopFactor.coprime_dvd_right hord).symm
  have hfinal := orderOf_dvd_iff_pow_eq_one.mp (hcopOrder.dvd_of_dvd_mul_left ht)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  simpa using hfinal

theorem main : H1 → H2 → OMA.R_oeis_a051783_R1.H1 := by
  intro h1 h2
  unfold OMA.R_oeis_a051783_R1.H1
  rintro k ⟨j, rfl⟩ hc
  have hn : n (j + j) = 9 ^ j + 2 := by
    rw [n, ← two_mul, pow_mul]
    norm_num
  rw [hn] at hc ⊢
  let N : ℕ := 9 ^ j + 2
  change 2 ^ ((N - 1) / 2) ≡ N - 1 [MOD N] at hc
  change N.Prime
  have h9 : 9 ^ j % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have hN : 2 < N := by
    have hpos : 0 < 9 ^ j := by positivity
    dsimp [N]
    omega
  have hodd : N % 2 = 1 := by dsimp [N]; omega
  have htwo : ¬ 2 ∣ N := Nat.two_dvd_ne_zero.mpr hodd
  have hm : N - 1 = 9 ^ j + 1 := rfl
  have he : N - 1 = 2 * ((N - 1) / 2) := by omega
  by_cases hpp : IsPrimePow N
  · obtain ⟨p, a, hp, ha, hpa⟩ := (isPrimePow_nat_iff N).mp hpp
    by_cases ha₁ : a = 1
    · simpa [← hpa, ha₁] using hp
    · have hord := (localOrder (by omega) (dvd_refl N) hN he hc).1
      have hcop := Nat.prime_two.coprime_iff_not_dvd.mpr htwo
      rw [← hpa] at hord hcop
      exact False.elim (h1 j p a hp (by omega) hpa (primePowerFermat hp ha hcop hord))
  · have hcard : 1 < N.primeFactors.card := by
      exact Finset.one_lt_card_iff_nontrivial.mpr
        ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2 ≤ N)).mp hpp)
    obtain ⟨p, hp, hbad⟩ := h2 j hcard
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hp
    have hp₂ : 2 < p := lt_of_le_of_ne hpprime.two_le (fun h => htwo (h ▸ hpdvd))
    have hfac : 0 < N.factorization p :=
      hpprime.factorization_pos_of_dvd (by omega) hpdvd
    have hd₂ : 2 < p ^ N.factorization p := by
      refine lt_of_lt_of_le hp₂ ?_
      simpa only [pow_one] using Nat.pow_le_pow_right hpprime.pos hfac
    have hlocal := localOrder (by omega) (Nat.ordProj_dvd N p) hd₂ he hc
    rw [hm] at hlocal
    exact False.elim (hbad.elim (fun h => h hlocal.1) hlocal.2)

end OMA.R_oeis_a051783_R1_H1_R1
