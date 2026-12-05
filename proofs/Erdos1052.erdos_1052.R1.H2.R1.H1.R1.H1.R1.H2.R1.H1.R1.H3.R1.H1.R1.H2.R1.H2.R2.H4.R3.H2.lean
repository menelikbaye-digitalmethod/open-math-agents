import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R3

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

private theorem prime_54447460513 : Nat.Prime 54447460513 := by
  refine certified_prime 54447460513 11 [(2, 5), (3, 1), (373, 1), (1520539, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_878184847 : Nat.Prime 878184847 := by
  refine certified_prime 878184847 3 [(2, 1), (3, 2), (7, 1), (11, 2), (57601, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_827931782758233697 : Nat.Prime 827931782758233697 := by
  refine certified_prime 827931782758233697 5 [(2, 5), (3, 1), (271, 1), (433, 1), (344683, 1), (213229, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_413965891379116849 : Nat.Prime 413965891379116849 := by
  refine certified_prime 413965891379116849 7 [(2, 4), (3, 1), (271, 1), (433, 1), (344683, 1), (213229, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_2289009015169 : Nat.Prime 2289009015169 := by
  refine certified_prime 2289009015169 13 [(2, 7), (3, 1), (307, 1), (1117, 1), (17383, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_95096321 : Nat.Prime 95096321 := by
  refine certified_prime 95096321 3 [(2, 9), (5, 1), (11, 2), (307, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_91121281 : Nat.Prime 91121281 := by
  refine certified_prime 91121281 23 [(2, 7), (3, 1), (5, 1), (47459, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_59741803560483780592286849 : Nat.Prime 59741803560483780592286849 := by
  refine certified_prime 59741803560483780592286849 3 [(2, 7), (11, 1), (67, 1), (337, 1), (17989, 1), (1146421, 1), (91121281, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_91121281
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem seed_dvd {p d : ℕ} (h : (2 : ZMod p) ^ d = -1) : p ∣ 2 ^ d + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp [Nat.cast_add, Nat.cast_pow, h]

private theorem incompatible_classes {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hbalance : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hclass : ∃ k ∈ ({373, 271, 307, 337} : Finset ℕ), m % (16 * k) = 8 * k) :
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
  · -- The residue class k = 373.
    have h54447460513 : 54447460513 ∈ P := fromSeed _ prime_54447460513 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 54447460513) ^ (8 * 373) = -1) |>.trans seedDivisor)
    have h878184847 : 878184847 ∈ P := fromParent _ prime_878184847 (by norm_num)
      (outsideThree (by norm_num)) _ h54447460513 (by norm_num)
    have h1167799 : 1167799 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h878184847 (by norm_num)
    exact noSquare 5 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h1167799 (by norm_num)
  · -- The residue class k = 271.
    have h827931782758233697 : 827931782758233697 ∈ P := fromSeed _ prime_827931782758233697 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 827931782758233697) ^ (8 * 271) = -1) |>.trans seedDivisor)
    have h413965891379116849 : 413965891379116849 ∈ P := fromParent _ prime_413965891379116849 (by norm_num)
      (outsideThree (by norm_num)) _ h827931782758233697 (by norm_num)
    exact noSquare 5 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h413965891379116849 (by norm_num)
  · -- The residue class k = 307.
    have h2289009015169 : 2289009015169 ∈ P := fromSeed _ prime_2289009015169 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 2289009015169) ^ (8 * 307) = -1) |>.trans seedDivisor)
    have h95096321 : 95096321 ∈ P := fromSeed _ prime_95096321 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 95096321) ^ (8 * 307) = -1) |>.trans seedDivisor)
    have h89 : 89 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h95096321 (by norm_num)
    exact (by norm_num : 2289009015169 ≠ 89) (uniqueParent 5 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h2289009015169 _ h89 (by norm_num) (by norm_num))
  · -- The residue class k = 337.
    have h59741803560483780592286849 : 59741803560483780592286849 ∈ P := fromSeed _ prime_59741803560483780592286849 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 59741803560483780592286849) ^ (8 * 337) = -1) |>.trans seedDivisor)
    exact noSquare 5 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h59741803560483780592286849 (by norm_num)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R3.H2 := by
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
