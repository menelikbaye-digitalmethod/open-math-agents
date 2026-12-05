import OMAReductions.R_oeis_a051250_R1
import Mathlib.NumberTheory.Bertrand

open OMA.S_oeis_a051250

private lemma primorial_gt_cube :
    ∀ q : ℕ, q.Prime → 13 ≤ q →
      q ^ 3 < ∏ p ∈ (Finset.range q).filter Nat.Prime, p := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq hq13
    by_cases hsmall : q < 23
    · have hqcases : q = 13 ∨ q = 17 ∨ q = 19 := by
        interval_cases q <;> first
          | exact Or.inl rfl
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr rfl)
          | (exfalso; revert hq; decide)
      rcases hqcases with rfl | rfl | rfl <;> decide
    · push Not at hsmall
      have hm_ne : (q - 1) / 2 ≠ 0 := by omega
      obtain ⟨r, hr_prime, hr_gt, hr_le⟩ := Nat.exists_prime_lt_and_le_two_mul ((q - 1) / 2) hm_ne
      have hq_odd : q % 2 = 1 := by
        rcases hq.eq_two_or_odd with rfl | hodd
        · omega
        · exact hodd
      have hr_lt_q : r < q := by omega
      have hq_lt_2r : q < 2 * r := by omega
      have hr13 : 13 ≤ r := by
        have hr12 : 12 ≤ r := by omega
        by_contra hlt
        have hr12eq : r = 12 := by omega
        subst hr12eq
        exact (by decide : ¬ Nat.Prime 12) hr_prime
      have ihr := ih r hr_lt_q hr_prime hr13
      have hr_mem : r ∈ (Finset.range q).filter Nat.Prime := by
        simp [hr_lt_q, hr_prime]
      have hsub : (Finset.range r).filter Nat.Prime ⊆ ((Finset.range q).filter Nat.Prime).erase r := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hp ⊢
        exact ⟨by omega, by omega, hp.2⟩
      have hprod_ge : r * ∏ p ∈ (Finset.range r).filter Nat.Prime, p ≤
          ∏ p ∈ (Finset.range q).filter Nat.Prime, p := by
        rw [← Finset.mul_prod_erase ((Finset.range q).filter Nat.Prime) (fun p => p) hr_mem]
        exact Nat.mul_le_mul_left r (Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ => by
          simp only [Finset.mem_erase, Finset.mem_filter] at hp
          exact hp.2.2.one_le))
      have h1 : q ^ 3 < (2 * r) ^ 3 := Nat.pow_lt_pow_left hq_lt_2r (by omega)
      have h2 : (2 * r) ^ 3 = 8 * r ^ 3 := by ring
      have h3 : 8 * r ^ 3 < r * r ^ 3 :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hr_prime.pos)
      have h4 : r * r ^ 3 < r * ∏ p ∈ (Finset.range r).filter Nat.Prime, p :=
        Nat.mul_lt_mul_of_pos_left ihr hr_prime.pos
      omega

private lemma not_isPrimePow_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ IsPrimePow (p * q) := by
  intro h
  rw [isPrimePow_nat_iff] at h
  obtain ⟨r, k, hr, hk, heq⟩ := h
  have hp_dvd : p ∣ r ^ k := heq ▸ dvd_mul_right p q
  have hq_dvd : q ∣ r ^ k := heq ▸ dvd_mul_left q p
  have hp_eq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hp_dvd)
  have hq_eq : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hq_dvd)
  exact hne (hp_eq.trans hq_eq.symm)

theorem OMA.solution : OMA.R_oeis_a051250_R1.H2 := by
  intro n hn
  rcases hn with ⟨hn_pos, hterm⟩
  by_contra hgt
  push Not at hgt
  have hex1 : ∃ p, p.Prime ∧ ¬ p ∣ n := by
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨p, hp_prime, fun hd => absurd (Nat.le_of_dvd hn_pos hd) (by omega)⟩
  classical
  have hp1_spec : (Nat.find hex1).Prime ∧ ¬ (Nat.find hex1) ∣ n := Nat.find_spec hex1
  have hp1_min : ∀ p < Nat.find hex1, p.Prime → p ∣ n := by
    intro p hlt hp
    by_contra hnd
    exact Nat.find_min hex1 hlt ⟨hp, hnd⟩
  have hex2 : ∃ p, p.Prime ∧ ¬ p ∣ n ∧ Nat.find hex1 < p := by
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max n (Nat.find hex1) + 1)
    refine ⟨p, hp_prime, ?_, by omega⟩
    exact fun hd => absurd (Nat.le_of_dvd hn_pos hd) (by omega)
  have hp2_spec : (Nat.find hex2).Prime ∧ ¬ (Nat.find hex2) ∣ n ∧ Nat.find hex1 < Nat.find hex2 :=
    Nat.find_spec hex2
  have hp2_min : ∀ p < Nat.find hex2, p.Prime → p ≠ Nat.find hex1 → p ∣ n := by
    intro p hlt hp hne
    by_cases hlt1 : p < Nat.find hex1
    · exact hp1_min p hlt1 hp
    · have hgt1 : Nat.find hex1 < p := by omega
      by_contra hnd
      exact Nat.find_min hex2 hlt ⟨hp, hnd, hgt1⟩
  obtain ⟨p1, p2, hp1_spec, hp2_spec, hp2_min⟩ :
      ∃ p1 p2 : ℕ, (p1.Prime ∧ ¬ p1 ∣ n) ∧ (p2.Prime ∧ ¬ p2 ∣ n ∧ p1 < p2) ∧
        (∀ p < p2, p.Prime → p ≠ p1 → p ∣ n) :=
    ⟨Nat.find hex1, Nat.find hex2, hp1_spec, hp2_spec, hp2_min⟩
  have hcop : Nat.Coprime (p1 * p2) n :=
    (hp1_spec.1.coprime_iff_not_dvd.mpr hp1_spec.2).mul_left
      (hp2_spec.1.coprime_iff_not_dvd.mpr hp2_spec.2.1)
  have h1lt : 1 < p1 * p2 := by
    have := hp1_spec.1.two_le
    have := hp2_spec.1.two_le
    nlinarith
  have hn_le : n ≤ p1 * p2 := by
    by_contra hlt
    push Not at hlt
    exact not_isPrimePow_mul_primes hp1_spec.1 hp2_spec.1 (by omega) (hterm (p1 * p2) h1lt hlt hcop)
  have hdvd_prod : (∏ p ∈ ((Finset.range p2).filter Nat.Prime).erase p1, p) ∣ n := by
    apply Finset.prod_primes_dvd
    · intro p hp
      simp only [Finset.mem_erase, Finset.mem_filter] at hp
      exact hp.2.2.prime
    · intro p hp
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hp
      exact hp2_min p hp.2.1 hp.2.2 hp.1
  by_cases hp2_13 : 13 ≤ p2
  · have hprim := primorial_gt_cube p2 hp2_spec.1 hp2_13
    have hp1_mem : p1 ∈ (Finset.range p2).filter Nat.Prime := by
      simp [hp2_spec.2.2, hp1_spec.1]
    have hP_le : ∏ p ∈ ((Finset.range p2).filter Nat.Prime).erase p1, p ≤ n :=
      Nat.le_of_dvd hn_pos hdvd_prod
    have hmul : p1 * ∏ p ∈ ((Finset.range p2).filter Nat.Prime).erase p1, p =
        ∏ p ∈ (Finset.range p2).filter Nat.Prime, p :=
      Finset.mul_prod_erase ((Finset.range p2).filter Nat.Prime) (fun p => p) hp1_mem
    have hbound : ∏ p ∈ (Finset.range p2).filter Nat.Prime, p ≤ p1 * (p1 * p2) := by
      rw [← hmul]
      exact Nat.mul_le_mul_left p1 (le_trans hP_le hn_le)
    have hlt_cube : p1 * (p1 * p2) < p2 ^ 3 := by
      have hp1_lt : p1 < p2 := hp2_spec.2.2
      have hsq : p1 * p1 < p2 * p2 := Nat.mul_lt_mul_of_lt_of_le' hp1_lt (le_of_lt hp1_lt) hp1_spec.1.pos
      calc p1 * (p1 * p2) = (p1 * p1) * p2 := by ring
        _ < (p2 * p2) * p2 := Nat.mul_lt_mul_of_pos_right hsq hp2_spec.1.pos
        _ = p2 ^ 3 := by ring
    omega
  · push Not at hp2_13
    have hp2_cases : p2 = 2 ∨ p2 = 3 ∨ p2 = 5 ∨ p2 = 7 ∨ p2 = 11 := by
      have hp2_p := hp2_spec.1
      interval_cases p2 <;> first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        | (exfalso; revert hp2_p; decide)
    rcases hp2_cases with rfl | rfl | rfl | rfl | rfl
    · have := hp1_spec.1.two_le; omega
    · have := hp1_spec.1.two_le; nlinarith
    · have := hp1_spec.1.two_le; nlinarith
    · have := hp1_spec.1.two_le; nlinarith
    · have hp1_lt11 : p1 < 11 := hp2_spec.2.2
      have hp1_cases : p1 = 2 ∨ p1 = 3 ∨ p1 = 5 ∨ p1 = 7 := by
        have hp1_p := hp1_spec.1
        interval_cases p1 <;> first
          | exact Or.inl rfl
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr (Or.inl rfl))
          | exact Or.inr (Or.inr (Or.inr rfl))
          | (exfalso; revert hp1_p; decide)
      rcases hp1_cases with rfl | rfl | rfl | rfl
      · have hprod : ∏ p ∈ ((Finset.range 11).filter Nat.Prime).erase 2, p = 105 := by decide
        rw [hprod] at hdvd_prod
        have := Nat.le_of_dvd hn_pos hdvd_prod
        omega
      · have hprod : ∏ p ∈ ((Finset.range 11).filter Nat.Prime).erase 3, p = 70 := by decide
        rw [hprod] at hdvd_prod
        have := Nat.le_of_dvd hn_pos hdvd_prod
        omega
      · have hprod : ∏ p ∈ ((Finset.range 11).filter Nat.Prime).erase 5, p = 42 := by decide
        rw [hprod] at hdvd_prod
        have := Nat.le_of_dvd hn_pos hdvd_prod
        omega
      · have hprod : ∏ p ∈ ((Finset.range 11).filter Nat.Prime).erase 7, p = 30 := by decide
        rw [hprod] at hdvd_prod
        obtain ⟨k, hk⟩ := hdvd_prod
        omega
