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

private theorem prime_1831882271 : Nat.Prime 1831882271 := by
  refine certified_prime 1831882271 7 [(2, 1), (5, 1), (3119, 1), (58733, 1)]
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

private theorem prime_86574721 : Nat.Prime 86574721 := by
  refine certified_prime 86574721 11 [(2, 7), (3, 1), (5, 1), (67, 1), (673, 1)]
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

private theorem prime_47616096551 : Nat.Prime 47616096551 := by
  refine certified_prime 47616096551 7 [(2, 1), (5, 2), (11, 1), (86574721, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_86574721
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_1245514201104379165363 : Nat.Prime 1245514201104379165363 := by
  refine certified_prime 1245514201104379165363 3 [(2, 1), (3, 4), (13, 1), (157, 1), (79111, 1), (47616096551, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_47616096551
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_31942895365945771388863597711223 : Nat.Prime 31942895365945771388863597711223 := by
  refine certified_prime 31942895365945771388863597711223 7 [(2, 1), (7, 1), (1831882271, 1), (1245514201104379165363, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_1831882271
    · exact prime_1245514201104379165363
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_31564691484812973455619452714322119681 : Nat.Prime 31564691484812973455619452714322119681 := by
  refine certified_prime 31564691484812973455619452714322119681 31 [(2, 10), (5, 1), (193, 1), (31942895365945771388863597711223, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_31942895365945771388863597711223
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_54660981897803 : Nat.Prime 54660981897803 := by
  refine certified_prime 54660981897803 2 [(2, 1), (7, 1), (140167, 1), (27855029, 1)]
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

private theorem prime_589793557 : Nat.Prime 589793557 := by
  refine certified_prime 589793557 5 [(2, 2), (3, 1), (11, 1), (113, 1), (39541, 1)]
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

private theorem prime_1958346987901459 : Nat.Prime 1958346987901459 := by
  refine certified_prime 1958346987901459 3 [(2, 1), (3, 1), (7, 1), (11, 1), (7187, 1), (589793557, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_589793557
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_3649242312614474433351969822813739057633 : Nat.Prime 3649242312614474433351969822813739057633 := by
  refine certified_prime 3649242312614474433351969822813739057633 5 [(2, 5), (3, 2), (223, 1), (281, 1), (1889, 1), (54660981897803, 1), (1958346987901459, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_54660981897803
    · exact prime_1958346987901459
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_371316733 : Nat.Prime 371316733 := by
  refine certified_prime 371316733 2 [(2, 2), (3, 1), (47, 1), (571, 1), (1153, 1)]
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

private theorem prime_16655723119873239323195041 : Nat.Prime 16655723119873239323195041 := by
  refine certified_prime 16655723119873239323195041 21 [(2, 5), (3, 1), (5, 1), (13, 1), (197, 1), (1879, 1), (19419649, 1), (371316733, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_371316733
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_281508753527 : Nat.Prime 281508753527 := by
  refine certified_prime 281508753527 7 [(2, 1), (7, 1), (11, 1), (13, 1), (36781, 1), (3823, 1)]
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

private theorem prime_3909843799 : Nat.Prime 3909843799 := by
  refine certified_prime 3909843799 3 [(2, 1), (3, 1), (7, 1), (37, 1), (509, 1), (4943, 1)]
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

private theorem prime_2024020769633129857 : Nat.Prime 2024020769633129857 := by
  refine certified_prime 2024020769633129857 5 [(2, 7), (3, 1), (83, 1), (157, 1), (907, 1), (20897, 1), (21341, 1)]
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
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_59005559 : Nat.Prime 59005559 := by
  refine certified_prime 59005559 7 [(2, 1), (983, 1), (30013, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact (by norm_num)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_439827436787 : Nat.Prime 439827436787 := by
  refine certified_prime 439827436787 2 [(2, 1), (3727, 1), (59005559, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_59005559
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_6059942424051287 : Nat.Prime 6059942424051287 := by
  refine certified_prime 6059942424051287 5 [(2, 1), (83, 2), (439827436787, 1)]
    (by norm_num) ?_ (by reduce_mod_char) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (by norm_num)
    · exact (by norm_num)
    · exact prime_439827436787
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem prime_1988170086631 : Nat.Prime 1988170086631 := by
  refine certified_prime 1988170086631 6 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (457, 1), (1593583, 1)]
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
    · exact (by norm_num)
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
    (hclass : ∃ k ∈ ({193, 281, 197, 157} : Finset ℕ), m % (16 * k) = 8 * k) :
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
  · -- The residue class k = 193.
    have h37057 : 37057 ∈ P := fromSeed _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 37057) ^ (8 * 193) = -1) |>.trans seedDivisor)
    have h31564691484812973455619452714322119681 : 31564691484812973455619452714322119681 ∈ P := fromSeed _ prime_31564691484812973455619452714322119681 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 31564691484812973455619452714322119681) ^ (8 * 193) = -1) |>.trans seedDivisor)
    exact (by norm_num : 37057 ≠ 31564691484812973455619452714322119681) (uniqueParent 7 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h37057 _ h31564691484812973455619452714322119681 (by norm_num) (by norm_num))
  · -- The residue class k = 281.
    have h3649242312614474433351969822813739057633 : 3649242312614474433351969822813739057633 ∈ P := fromSeed _ prime_3649242312614474433351969822813739057633 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 3649242312614474433351969822813739057633) ^ (8 * 281) = -1) |>.trans seedDivisor)
    have h46643 : 46643 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h3649242312614474433351969822813739057633 (by norm_num)
    exact noSquare 13 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h46643 (by norm_num)
  · -- The residue class k = 197.
    have h16655723119873239323195041 : 16655723119873239323195041 ∈ P := fromSeed _ prime_16655723119873239323195041 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 16655723119873239323195041) ^ (8 * 197) = -1) |>.trans seedDivisor)
    have h281508753527 : 281508753527 ∈ P := fromParent _ prime_281508753527 (by norm_num)
      (outsideThree (by norm_num)) _ h16655723119873239323195041 (by norm_num)
    have h3909843799 : 3909843799 ∈ P := fromParent _ prime_3909843799 (by norm_num)
      (outsideThree (by norm_num)) _ h281508753527 (by norm_num)
    exact noSquare 5 (by norm_num) (by norm_num) (outsideThree (by norm_num)) _ h3909843799 (by norm_num)
  · -- The residue class k = 157.
    have h2024020769633129857 : 2024020769633129857 ∈ P := fromSeed _ prime_2024020769633129857 (by norm_num)
      (outsideThree (by norm_num))
      (seed_dvd (by reduce_mod_char : (2 : ZMod 2024020769633129857) ^ (8 * 157) = -1) |>.trans seedDivisor)
    have h167 : 167 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h2024020769633129857 (by norm_num)
    have h6059942424051287 : 6059942424051287 ∈ P := fromParent _ prime_6059942424051287 (by norm_num)
      (outsideThree (by norm_num)) _ h2024020769633129857 (by norm_num)
    have h1988170086631 : 1988170086631 ∈ P := fromParent _ prime_1988170086631 (by norm_num)
      (outsideThree (by norm_num)) _ h6059942424051287 (by norm_num)
    have h16693 : 16693 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h1988170086631 (by norm_num)
    have h491 : 491 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h16693 (by norm_num)
    have h41 : 41 ∈ P := fromParent _ (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h491 (by norm_num)
    exact (by norm_num : 167 ≠ 41) (uniqueParent 7 (by norm_num) (by norm_num)
      (outsideThree (by norm_num)) _ h167 _ h41 (by norm_num) (by norm_num))

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R3.H3 := by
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
