import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)

private theorem prime_in_certificate {q : ℕ} (hq : q.Prime)
    (factors : List (ℕ × ℕ)) (hprime : ∀ r ∈ factors, r.1.Prime)
    (hd : q ∣ (factors.map fun r => r.1 ^ r.2).prod) :
    ∃ r ∈ factors, q = r.1 := by
  induction factors with
  | nil =>
      exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons r rs ih =>
      rw [List.map_cons, List.prod_cons] at hd
      rcases hq.dvd_mul.mp hd with h | h
      · exact ⟨r, by simp, (Nat.prime_dvd_prime_iff_eq hq (hprime r (by simp))).mp
          (hq.dvd_of_dvd_pow h)⟩
      · obtain ⟨s, hs, he⟩ := ih (fun t ht => hprime t (List.mem_cons_of_mem _ ht)) h
        exact ⟨s, List.mem_cons_of_mem _ hs, he⟩

private theorem certified_prime (p a : ℕ) (factors : List (ℕ × ℕ))
    (hfac : p - 1 = (factors.map fun r => r.1 ^ r.2).prod)
    (hprime : ∀ r ∈ factors, r.1.Prime)
    (hfull : (a : ZMod p) ^ (p - 1) = 1)
    (hproper : ∀ r ∈ factors, (a : ZMod p) ^ ((p - 1) / r.1) ≠ 1) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p) hfull
  intro q hq hd
  rw [hfac] at hd
  obtain ⟨r, hr, rfl⟩ := prime_in_certificate hq factors hprime hd
  exact hproper r hr

private theorem prime_595613411201 : Nat.Prime 595613411201 := by
  refine certified_prime 595613411201 11 [(2, 7), (5, 2), (383, 1), (485977, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem seed_dvd {p d : ℕ} (h : (2 : ZMod p) ^ d = -1) : p ∣ 2 ^ d + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp [Nat.cast_add, Nat.cast_pow, h]

private theorem incompatible_classes {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hbalance : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hclass : ∃ k ∈ ({383, 397, 409, 419} : Finset ℕ), m % (16 * k) = 8 * k) :
    False := by
  have supported : ∀ q : ℕ, q.Prime → q ∣ 3 ^ e → q ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨fromParent, fromSeed, uniqueParent, _, _, noSquare, _⟩ := facts hP supported hbalance
  have outsideThree : ∀ {q : ℕ}, q ≠ 3 → q ∉ ({3} : Finset ℕ) := by simp
  obtain ⟨k, hk, hresidue⟩ := hclass
  have seedDivisor : 2 ^ (8 * k) + 1 ∣ 2 ^ m + 1 := by
    have h : m % (2 * (8 * k)) = 8 * k := by simpa [← Nat.mul_assoc] using hresidue
    simpa only [add_comm 1] using one_add_pow_dvd_of_odd_mul (z := 2) h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · -- The residue class k = 383.
    have h122561 : 122561 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 122561) ^ (8 * 383) = -1) |>.trans seedDivisor)
    have h595613411201 : 595613411201 ∈ P := fromSeed _ prime_595613411201 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 595613411201) ^ (8 * 383) = -1) |>.trans seedDivisor)
    exact (by norm_num : 122561 ≠ 595613411201) (uniqueParent 619 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h122561 _ h595613411201 (by norm_num) (by norm_num))
  · -- The residue class k = 397.
    have h38113 : 38113 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 38113) ^ (8 * 397) = -1) |>.trans seedDivisor)
    have h19 : 19 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h38113 (by norm_num)
    have h59 : 59 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h38113 (by norm_num)
    exact (by norm_num : 19 ≠ 59) (uniqueParent 5 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h19 _ h59 (by norm_num) (by norm_num))
  · -- The residue class k = 409.
    have h261761 : 261761 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 261761) ^ (8 * 409) = -1) |>.trans seedDivisor)
    have h43627 : 43627 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h261761 (by norm_num)
    have h13 : 13 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h43627 (by norm_num)
    have h839 : 839 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h43627 (by norm_num)
    exact (by norm_num : 13 ≠ 839) (uniqueParent 7 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h13 _ h839 (by norm_num) (by norm_num))
  · -- The residue class k = 419.
    have h80449 : 80449 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 80449) ^ (8 * 419) = -1) |>.trans seedDivisor)
    exact noSquare 5 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h80449 (by norm_num)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R2.H2 := by
  refine ⟨0, fun n h hiff hclass => ?_⟩
  have hn : n ≠ 0 := h.2.ne'
  have simple : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → n.factorization q = 1 := by
    intro q hq hq2 hq3
    have hp := Nat.prime_of_mem_primeFactors hq
    have hpos := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)
    have hle : ¬ 2 ≤ n.factorization q := fun he =>
      hq3 ((hiff q).mp ⟨hp, hq2, (hp.pow_dvd_iff_le_factorization hn).mpr he⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2, hn⟩
  obtain ⟨hP, hbalance⟩ := kernel_balance_one h h3 (by decide) simple
  rw [← Nat.factorization_def n Nat.prime_two] at hclass
  exact (incompatible_classes hP hbalance hclass).elim
