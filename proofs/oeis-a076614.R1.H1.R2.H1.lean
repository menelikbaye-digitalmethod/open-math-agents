import OMAReductions.R_oeis_a076614_R1_H1_R2

/-!
# Prime-power obstructions to a collision

Euler's theorem handles each prime different from q. The term for q itself
vanishes modulo qᵃ once a ≤ k. Among the distinct tail primes at most one can
be q, so the count of units is either the full tail length or one less.
-/

open OMA.S_oeis_a076614

private theorem unit_power {p q a e : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (he : (q ^ a).totient ∣ e) : p ^ e ≡ 1 [MOD q ^ a] := by
  obtain ⟨t, rfl⟩ := he
  have hc : p.Coprime (q ^ a) := ((Nat.coprime_primes hp hq).2 hne).pow_right a
  rw [pow_mul]
  simpa only [one_pow] using (Nat.ModEq.pow_totient hc).pow t

private theorem prime_power_shift {p q a k e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hak : a ≤ k) (he : (q ^ a).totient ∣ e) : p ^ k ≡ p ^ (k + e) [MOD q ^ a] := by
  by_cases hpq : p = q
  · subst p
    exact (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow q hak)).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow q (by omega : a ≤ k + e))).symm
  · rw [pow_add]
    simpa using (unit_power hp hq hpq he).symm.mul_left (p ^ k)

theorem OMA.solution : OMA.R_oeis_a076614_R1_H1_R2.H1 := by
  classical
  intro k e m d q a hd hq _ha hak he hEq
  let s := Finset.Ico m (m + d)
  let p := Nat.nth Nat.Prime
  have hprefix : S k m ≡ S (k + e) m [MOD q ^ a] :=
    Nat.ModEq.sum (fun i _ => prime_power_shift (Nat.prime_nth_prime i) hq hak he)
  have split : S k m + (∑ i ∈ s, p i ^ k) = S k (m + d) :=
    Finset.sum_range_add_sum_Ico _ (by omega)
  have htail : (∑ i ∈ s, p i ^ k) ≡ 0 [MOD q ^ a] := by
    apply hprefix.add_left_cancel
    rw [split, hEq, Nat.add_zero]
  refine ⟨Nat.modEq_zero_iff_dvd.mp htail, ?_⟩
  intro hk
  let units := s.filter fun i => p i ≠ q
  let exception := s.filter fun i => p i = q
  have hcount : (∑ i ∈ s, p i ^ k) ≡ units.card [MOD q ^ a] := by
    have hterms (i : ℕ) : p i ^ k ≡ (if p i ≠ q then 1 else 0) [MOD q ^ a] := by
      split_ifs with h
      · exact unit_power (Nat.prime_nth_prime i) hq h hk
      · rw [not_ne_iff.mp h]
        exact Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow q hak)
    simpa only [units, Finset.sum_boole, Nat.cast_id] using
      (Nat.ModEq.sum (s := s) fun i _ => hterms i)
  have hdiv := Nat.modEq_zero_iff_dvd.mp (hcount.symm.trans htail)
  have hcard : exception.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact Nat.nth_injective Nat.infinite_setOfPred_prime
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  have hsum : exception.card + units.card = d := by
    simpa [exception, units, s] using s.card_filter_add_card_filter_not (fun i => p i = q)
  have hu : units.card = d ∨ units.card = d - 1 := by omega
  exact ⟨hu.elim (fun h => Or.inl (h ▸ hdiv)) (fun h => Or.inr (h ▸ hdiv)),
    (Nat.le_of_dvd (by omega : 0 < units.card) hdiv).trans (by omega)⟩
