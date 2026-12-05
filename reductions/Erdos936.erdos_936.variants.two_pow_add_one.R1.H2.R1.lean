import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R1

/-!
# Removing repeated odd prime factors from the exponent

A witness at b survives multiplication of b by an odd number whose prime
factors already divide b. Write n=b*t where b retains the full power of 2
and one copy of every odd prime in n. Large b are handled by H1. For each
of the finitely many smaller b, H2 tests a single point on each of its
odd prime-power rays. Beyond a finite box at least one of those points
divides n with the same prime support and odd quotient.
-/

-- Credit: @Katsurado

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R1_H2_R1

open Filter

/-- Only exponents with squarefree odd part. -/
def H1 : Prop := ∃ B : ℕ, ∀ b : ℕ, B ≤ b → 0 < b →
    (∀ q : ℕ, q.Prime → Odd q → ¬ q^2 ∣ b) →
    ∃ p : ℕ, p.Prime ∧ p ∣ 2^b+1 ∧ ¬ p ∣ b ∧ ¬ p^2 ∣ 2^(p-1)-1

/-- At each fixed base, test only one height on each ray indexed by
an odd prime already dividing the base. -/
def H2 : Prop := ∀ b : ℕ, 0 < b →
    (∀ q : ℕ, q.Prime → Odd q → ¬ q^2 ∣ b) →
    ∃ J : ℕ, ∀ q : ℕ, q.Prime → Odd q → q ∣ b →
      ∃ p : ℕ, p.Prime ∧ p ∣ 2^(b*q^J)+1 ∧ ¬ p ∣ b*q^J ∧ ¬ p^2 ∣ 2^(p-1)-1

theorem remove_squares (n : ℕ) (hn : 0 < n) :
    ∃ b t : ℕ, 0 < b ∧ n = b*t ∧ Odd t ∧
      (∀ q : ℕ, q.Prime → Odd q → ¬ q^2 ∣ b) ∧
      (∀ p : ℕ, p.Prime → p ∣ n → p ∣ b) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases clean : ∀ q : ℕ, q.Prime → Odd q → ¬ q^2 ∣ n
    · exact ⟨n, 1, hn, by simp, by decide, clean, fun _ _ hp => hp⟩
    push Not at clean
    obtain ⟨q, hq, oddq, u, hu⟩ := clean
    have hu0 : 0 < u := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at hu
      omega
    have hm : 0 < q*u := Nat.mul_pos hq.pos hu0
    have hn' : n = q*(q*u) := by rw [hu]; ring
    have hlt : q*u < n := by
      rw [hn']
      simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hm
    obtain ⟨b,t,hb,hm',ht,cleanb,hs⟩ := ih (q*u) hlt hm
    refine ⟨b,t*q,hb,?_,ht.mul oddq,cleanb,?_⟩
    · rw [hn',hm']; ring
    · intro p pp hpn
      rw [hn'] at hpn
      rcases pp.dvd_mul.mp hpn with hd | hd
      · exact hs p pp (dvd_mul_of_dvd_left hd u)
      · exact hs p pp hd

theorem lift_witness {b n t : ℕ} (hn : n = b*t) (ht : Odd t)
    (support : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ b)
    (w : ∃ p : ℕ, p.Prime ∧ p ∣ 2^b+1 ∧ ¬ p ∣ b ∧ ¬ p^2 ∣ 2^(p-1)-1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2^n+1 ∧ ¬ p ∣ n ∧ ¬ p^2 ∣ 2^(p-1)-1 := by
  obtain ⟨p, pp, hp, hpb, hreg⟩ := w
  refine ⟨p,pp,hp.trans ?_,fun h => hpb (support p pp h),hreg⟩
  rw [hn,pow_mul]
  simpa only [one_pow] using ht.nat_add_dvd_pow_add_pow (2^b) 1

theorem large_prime_power {b t J : ℕ} (hb : 0 < b) (ht : 0 < t)
    (support : ∀ p : ℕ, p.Prime → p ∣ t → p ∣ b) (large : b^J < t) :
    ∃ q : ℕ, q.Prime ∧ q ∣ t ∧ q^J ∣ t := by
  have hn : ¬ t ∣ b^J := fun hd => (not_le_of_gt large) (Nat.le_of_dvd (pow_pos hb _) hd)
  rw [← Nat.factorization_prime_le_iff_dvd ht.ne' (pow_pos hb J).ne'] at hn
  push Not at hn
  obtain ⟨q, hq, hbig⟩ := hn
  have hd : q ∣ t := Nat.dvd_of_factorization_pos (by omega)
  have hpos := hq.factorization_pos_of_dvd hb.ne' (support q hq hd)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hbig
  refine ⟨q,hq,hd,(hq.pow_dvd_iff_le_factorization ht.ne').mpr ?_⟩
  exact (Nat.le_mul_of_pos_right J hpos).trans hbig.le

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R1.H2 := by
  classical
  rintro ⟨B, clean_large⟩ rays
  let clean := fun b : ℕ => ∀ q : ℕ, q.Prime → Odd q → ¬ q^2 ∣ b
  have heights (b : ℕ) : ∃ J : ℕ, ∀ q : ℕ,
      0 < b → clean b → q.Prime → Odd q → q ∣ b →
        ∃ p : ℕ, p.Prime ∧ p ∣ 2^(b*q^J)+1 ∧ ¬ p ∣ b*q^J ∧ ¬ p^2 ∣ 2^(p-1)-1 := by
    by_cases h : 0 < b ∧ clean b
    · obtain ⟨J,hJ⟩ := rays b h.1 h.2
      exact ⟨J,fun q _ _ => hJ q⟩
    · exact ⟨0,fun _ hb hc => (h ⟨hb,hc⟩).elim⟩
  choose J ray using heights
  let M := (Finset.range B).sup (fun b => b*b^(J b))
  filter_upwards [eventually_gt_atTop M] with n hn
  obtain ⟨b,t,hb,hn',ht,cleanb,hs⟩ := remove_squares n (by omega)
  by_cases hB : B ≤ b
  · exact lift_witness hn' ht hs (clean_large b hB hb cleanb)
  have hcap : b*b^(J b) ≤ M :=
    Finset.le_sup (f := fun z => z*z^(J z)) (Finset.mem_range.mpr (by omega))
  have hlarge : b^(J b) < t := by
    by_contra! h
    have := Nat.mul_le_mul_left b h
    omega
  have hs' (p : ℕ) (pp : p.Prime) (hpt : p ∣ t) : p ∣ b := by
    apply hs p pp
    rw [hn']
    exact dvd_mul_of_dvd_right hpt b
  have ht0 : 0 < t := by omega
  obtain ⟨q,hq,hqt,s,hsplit⟩ := large_prime_power hb ht0 hs' hlarge
  have hoddq : Odd q := by
    obtain ⟨v,hv⟩ := hqt
    rw [hv] at ht
    exact (Nat.odd_mul.mp ht).1
  have hodds : Odd s := (Nat.odd_mul.mp (hsplit ▸ ht)).2
  have hns : n = (b*q^(J b))*s := by rw [hn',hsplit]; ring
  exact lift_witness hns hodds
    (fun p pp hpn => dvd_mul_of_dvd_left (hs p pp hpn) _)
    (ray b q hb cleanb hq hoddq (hs' q hq hqt))

/-- Both restrictions are necessary, so the two tests together are equivalent
to the eventual witness statement. -/
theorem necessary (h : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R1.H2) : H1 ∧ H2 := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 h
  refine ⟨⟨B,fun b hb _ _ => hB b hb⟩,?_⟩
  intro b hb _
  refine ⟨B,fun q hq _ _ => hB _ ?_⟩
  calc B ≤ 2^B := B.lt_two_pow_self.le
       _ ≤ q^B := Nat.pow_le_pow_left hq.two_le _
       _ ≤ b*q^B := by simpa using Nat.mul_le_mul_right (q^B) hb

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R1_H2_R1
