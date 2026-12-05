import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R1
-- Credit: @sarrazola
--
-- The hypotheses are contradictory: five_dvd shows that every unitary perfect number whose only
-- repeated odd prime is 3 is divisible by 5, so the hypothesis that 5 does not divide n never holds.
--
-- Proof of five_dvd. Suppose 5 does not divide n and let e be the exponent of 3 (e at most 4 forces
-- n = 90). Write a for the exponent of 2 and P for the simple odd primes. The balance equation gives
-- (1 + 1/2^a)(1 + 1/3^e) times the product of (1 + 1/p) over P equal to 2, and card P is at most a.
-- If a is at most 7, the product is at most (8/7)(12/11)^(a-1), which is too small.
-- If a is at least 8, the path bound master_gen of the parent file, with the weight bw below,
-- bounds the product by the weights of the leaves q in P with q + 1 = 2^k 3^j. The weight of a
-- leaf is refined through its possible parents (primes p with q dividing p + 1) and their parents;
-- this is bw_step. Without 5 the leaf weights multiply to less than 1.962, and
-- (257/256)(244/243)(981/500) is less than 2.

namespace OMA.Erdos1052FiveDvd

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem zleaf_bound_three (i : ℕ) (hi : 2 ≤ i) (L : Finset ℕ)
    (hL : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ i ≤ j ∧ q + 1 = 2 ^ k * 3 ^ j) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((3 : ℚ) ^ i) / ((3 : ℚ) ^ i - 3) := by
  choose! K J hKJ using hL
  have hzi : ∀ j, i ≤ j → 4 ≤ 3 ^ j := fun j hj => by
    calc 4 ≤ 3 ^ 2 := by norm_num
      _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [← Finset.prod_fiberwise_of_maps_to (g := J) (t := L.image J)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have hfib : ∀ j ∈ L.image J, ∏ q ∈ L.filter (fun q => J q = j),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((3 : ℚ) ^ j) / ((3 : ℚ) ^ j - 2) := by
    intro j hj
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hj
    have h3 : 3 ≤ 3 ^ (J q0) := by have := hzi _ (hKJ q0 hq0).2.1; omega
    have h := fiber_bound h3 (L.filter (fun q => J q = J q0)) (fun q hq => by
      obtain ⟨hqL, hJ⟩ := Finset.mem_filter.mp hq
      exact ⟨K q, (hKJ q hqL).1, by rw [← hJ]; exact (hKJ q hqL).2.2⟩)
    push_cast at h
    exact h
  refine (Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun q hq => ?_) hfib).trans ?_
  · obtain ⟨hk, hj, he⟩ := hKJ q (Finset.mem_filter.mp hq).1
    have h1 : 2 ^ 1 ≤ 2 ^ K q := Nat.pow_le_pow_right (by norm_num) hk
    have h2 : 1 ≤ 3 ^ J q := Nat.one_le_pow _ _ (by omega)
    have h3 := Nat.mul_le_mul h1 h2
    exact B_nonneg (by omega)
  · have hg := geom_bound (z := 3) (c := 2) (v := 1) (by omega) (L.image J).card (L.image J) i rfl
      (by have := hzi i le_rfl; omega)
      (fun j hj => by
        obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hj
        exact (hKJ q0 hq0).2.1)
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hg
    norm_num at hg ⊢
    exact hg

theorem one_le_B {q : ℕ} (hq : 2 ≤ q) : (1 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  have h : (2 : ℚ) ≤ q := by exact_mod_cast hq
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem size_eq {m K K' : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem card_le {m K K' : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK2 : ¬ 2 ∣ K) (hK' : 2 ∣ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    P.card ≤ m := by
  by_contra hlt
  have hlt' : m < P.card := not_le.mp hlt
  apply not_two_pow_dvd hP hK2 E
  have h1 : 2 ^ P.card ∣ ∏ p ∈ P, (p + 1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hodd := (hP p hp).1.odd_of_ne_two (hP p hp).2
    exact even_iff_two_dvd.mp hodd.add_one
  have h2 : 2 ^ (m + 2) ∣ 2 ^ (P.card + 1) := Nat.pow_dvd_pow 2 (by omega)
  have h3 : 2 ^ (P.card + 1) ∣ K' * ∏ p ∈ P, (p + 1) := by
    rw [pow_succ, mul_comm]
    exact mul_dvd_mul hK' h1
  rw [mul_assoc]
  exact (h2.trans h3).mul_left _

def bw (x : ℕ) : ℚ :=
  if x = 7 then 8 / 7 * (14 / 13 * (104 / 102)) else
  if x = 13 then 14 / 13 * (104 / 102) else
  if x = 41 then 42 / 41 * (164 / 162) else
  if x = 11 then 12 / 11 * (44 / 43 * (258 / 256)) else
  if x = 43 then 44 / 43 * (258 / 256) else
  if x = 17 then 18 / 17 * (68 / 67 * (402 / 400)) else
  if x = 67 then 68 / 67 * (402 / 400) else
  if x = 101 then 102 / 101 * (808 / 806) else
  if x = 23 then 24 / 23 * (138 / 137 * (548 / 546)) else
  if x = 137 then 138 / 137 * (548 / 546) else
  if x = 31 then 32 / 31 * (62 / 61 * (488 / 486)) else
  if x = 61 then 62 / 61 * (488 / 486) else
  if x = 47 then 48 / 47 * (282 / 281 * (1124 / 1122)) else
  if x = 281 then 282 / 281 * (1124 / 1122) else
  if x = 53 then 54 / 53 * (212 / 211 * (422 / 420)) else
  if x = 211 then 212 / 211 * (422 / 420) else
  if x = 317 then 318 / 317 * (1902 / 1900) else
  if x = 71 then 72 / 71 * (284 / 283 * (1698 / 1696)) else
  if x = 283 then 284 / 283 * (1698 / 1696) else
  ((x : ℚ) + 1) / ((x : ℚ) - 1)

theorem bw_of_not_mem {x : ℕ} (h1 : x ≠ 7) (h2 : x ≠ 13) (h3 : x ≠ 41) (h4 : x ≠ 11)
    (h5 : x ≠ 43) (h6 : x ≠ 17) (h7 : x ≠ 67) (h8 : x ≠ 101) (h9 : x ≠ 23) (h10 : x ≠ 137)
    (h11 : x ≠ 31) (h12 : x ≠ 61) (h13 : x ≠ 47) (h14 : x ≠ 281) (h15 : x ≠ 53) (h16 : x ≠ 211)
    (h17 : x ≠ 317) (h18 : x ≠ 71) (h19 : x ≠ 283) : bw x = ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  unfold bw
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8,
    if_neg h9, if_neg h10, if_neg h11, if_neg h12, if_neg h13, if_neg h14, if_neg h15,
    if_neg h16, if_neg h17, if_neg h18, if_neg h19]

theorem bw_le_B {x : ℕ} (hx : 2 ≤ x) : bw x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  by_cases hX : x = 7 ∨ x = 13 ∨ x = 41 ∨ x = 11 ∨ x = 43 ∨ x = 17 ∨ x = 67 ∨ x = 101 ∨
      x = 23 ∨ x = 137 ∨ x = 31 ∨ x = 61 ∨ x = 47 ∨ x = 281 ∨ x = 53 ∨ x = 211 ∨ x = 317 ∨
      x = 71 ∨ x = 283
  · rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [bw]
  · simp only [not_or] at hX
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19⟩ := hX
    rw [bw_of_not_mem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19]

theorem one_add_le_bw {x : ℕ} (hx : 2 ≤ x) : 1 + 1 / (x : ℚ) ≤ bw x := by
  by_cases hX : x = 7 ∨ x = 13 ∨ x = 41 ∨ x = 11 ∨ x = 43 ∨ x = 17 ∨ x = 67 ∨ x = 101 ∨
      x = 23 ∨ x = 137 ∨ x = 31 ∨ x = 61 ∨ x = 47 ∨ x = 281 ∨ x = 53 ∨ x = 211 ∨ x = 317 ∨
      x = 71 ∨ x = 283
  · rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [bw]
  · simp only [not_or] at hX
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19⟩ := hX
    rw [bw_of_not_mem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19]
    exact one_add_le_B hx

theorem bw_big {p c m : ℕ} (hm : 2 ≤ m) (hpm : m ≤ p)
    (h : (1 + 1 / (c : ℚ)) * (((m : ℚ) + 1) / ((m : ℚ) - 1)) ≤ bw c) :
    (1 + 1 / (c : ℚ)) * bw p ≤ bw c := by
  have h1 : bw p ≤ ((m : ℚ) + 1) / ((m : ℚ) - 1) :=
    (bw_le_B (hm.trans hpm)).trans (B_anti hm hpm)
  have h0 : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
  exact (mul_le_mul_of_nonneg_left h1 h0).trans h

theorem mem_of_bw_ne {c : ℕ} (hne : bw c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1)) :
    c = 7 ∨ c = 13 ∨ c = 41 ∨ c = 11 ∨ c = 43 ∨ c = 17 ∨ c = 67 ∨ c = 101 ∨ c = 23 ∨
      c = 137 ∨ c = 31 ∨ c = 61 ∨ c = 47 ∨ c = 281 ∨ c = 53 ∨ c = 211 ∨ c = 317 ∨
      c = 71 ∨ c = 283 := by
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19⟩ := hc
  exact hne (bw_of_not_mem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19)

theorem bw_step {p c : ℕ} (hp : p.Prime) (hcd : c ∣ p + 1)
    (hne : bw c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1)) : (1 + 1 / (c : ℚ)) * bw p ≤ bw c := by
  obtain ⟨k, hk⟩ := hcd
  rcases mem_of_bw_ne hne with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 7 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 55) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 13 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 103) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 4 with hlt | hge
    · obtain rfl : p = 41 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 163) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 11 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 87) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 6 with hlt | hge
    · obtain rfl : p = 43 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 257) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 17 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 135) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 6 with hlt | hge
    · obtain rfl : p = 67 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 401) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 101 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 807) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 23 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 183) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 4 with hlt | hge
    · obtain rfl : p = 137 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 547) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 31 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 247) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 61 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 487) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 47 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 375) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 4 with hlt | hge
    · obtain rfl : p = 281 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 1123) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 53 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 423) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 2 with hlt | hge
    · obtain rfl : p = 211 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 421) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 6 with hlt | hge
    · obtain rfl : p = 317 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 1901) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 8 with hlt | hge
    · obtain rfl : p = 71 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 567) (by norm_num) (by omega) (by norm_num [bw])
  · rcases Nat.lt_or_ge k 6 with hlt | hge
    · obtain rfl : p = 283 * k - 1 := by omega
      interval_cases k <;> first | (norm_num at hp; done) | norm_num [bw]
    · exact bw_big (m := 1697) (by norm_num) (by omega) (by norm_num [bw])

theorem small_leaves7 {q k j : ℕ} (hpr : q.Prime) (h3 : q ≠ 3) (h5 : q ≠ 5)
    (hk1 : 1 ≤ k) (hj7 : j < 7) (hlt : q < 4096) (he : q + 1 = 2 ^ k * 3 ^ j) :
    q ∈ ({7, 11, 17, 23, 31, 47, 53, 71, 107, 127, 191, 383, 431, 647, 863, 971, 1151, 2591} :
      Finset ℕ) := by
  have hk12 : k ≤ 12 := by
    by_contra hk13
    have t1 : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have t2 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have t3 : 2 ^ 13 * 1 ≤ 2 ^ k * 3 ^ j := Nat.mul_le_mul t1 t2
    omega
  obtain rfl : q = 2 ^ k * 3 ^ j - 1 := by omega
  interval_cases k <;> interval_cases j <;>
    first
    | (norm_num at hlt; done)
    | (norm_num at hpr; done)
    | (norm_num at h3; done)
    | (norm_num at h5; done)
    | (simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)

theorem leaf_bound7 (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ ∃ k j, q + 1 = 2 ^ k * 3 ^ j) :
    ∏ q ∈ L, bw q ≤ 981 / 500 := by
  choose! K J hKJ using (fun q hq => (hL q hq).2.2.2.2)
  have hK1 : ∀ q ∈ L, 1 ≤ K q := by
    intro q hq
    by_contra h0
    have hK0 : K q = 0 := by omega
    have he := hKJ q hq
    rw [hK0, pow_zero, one_mul] at he
    have hodd : q % 2 = 1 := Nat.odd_iff.mp ((hL q hq).1.odd_of_ne_two (hL q hq).2.1)
    have h3odd : (3 ^ J q) % 2 = 1 := by simp [Nat.pow_mod]
    omega
  have hq2 : ∀ q ∈ L, 2 ≤ q := fun q hq => (hL q hq).1.two_le
  have hB0 : ∀ q ∈ L, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
    fun q hq => B_nonneg (by have := hq2 q hq; omega)
  have hw0 : ∀ q ∈ L, (0 : ℚ) ≤ bw q := fun q hq =>
    le_trans (by positivity) (one_add_le_bw (hq2 q hq))
  have hwB : ∀ q ∈ L, bw q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq => bw_le_B (hq2 q hq)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => 7 ≤ J q)]
  have hA : ∏ q ∈ L.filter (fun q => 7 ≤ J q), bw q ≤ 2187 / 2184 := by
    refine (Finset.prod_le_prod (fun q hq => hw0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hwB q (Finset.mem_filter.mp hq).1)).trans ?_
    have := zleaf_bound_three 7 (by norm_num) (L.filter (fun q => 7 ≤ J q)) (fun q hq => by
      obtain ⟨hqL, h7⟩ := Finset.mem_filter.mp hq
      exact ⟨K q, J q, hK1 q hqL, h7, hKJ q hqL⟩)
    norm_num at this ⊢
    exact this
  have hL'L : ∀ q ∈ L.filter (fun q => ¬ 7 ≤ J q), q ∈ L ∧ J q < 7 := fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    exact ⟨h1, by omega⟩
  rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => ¬ 7 ≤ J q)) (fun q => q < 4096)]
  have hS : ∏ q ∈ (L.filter (fun q => ¬ 7 ≤ J q)).filter (fun q => q < 4096), bw q ≤
      ∏ q ∈ ({7, 11, 17, 23, 31, 47, 53, 71, 107, 127, 191, 383, 431, 647, 863, 971, 1151,
        2591} : Finset ℕ), bw q := by
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro q hq
      obtain ⟨hq1, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, hj7⟩ := hL'L q hq1
      obtain ⟨hpr, -, h3, h5, -⟩ := hL q hqL
      exact small_leaves7 hpr h3 h5 (hK1 q hqL) hj7 hlt (hKJ q hqL)
    · intro q hq
      exact hw0 q (hL'L q (Finset.mem_filter.mp hq).1).1
    · intro q hq _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      exact le_trans (by have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
                         linarith) (one_add_le_bw (by omega))
  have hSv : ∏ q ∈ ({7, 11, 17, 23, 31, 47, 53, 71, 107, 127, 191, 383, 431, 647, 863, 971, 1151,
        2591} : Finset ℕ), bw q ≤ 19453 / 10000 := by
    norm_num [Finset.prod_insert, Finset.prod_singleton, bw]
  have hT : ∏ q ∈ (L.filter (fun q => ¬ 7 ≤ J q)).filter (fun q => ¬ q < 4096), bw q ≤
      (4097 / 4093) ^ 7 := by
    refine (Finset.prod_le_prod
      (fun q hq => hw0 q (hL'L q (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hwB q (hL'L q (Finset.mem_filter.mp hq).1).1)).trans ?_
    rw [← Finset.prod_fiberwise_of_maps_to (g := J) (t := Finset.range 7)
      (fun x hx => Finset.mem_range.mpr (hL'L x (Finset.mem_filter.mp hx).1).2)]
    calc ∏ j ∈ Finset.range 7, ∏ q ∈ (L.filter (fun q => ¬ 7 ≤ J q)).filter (fun q => ¬ q < 4096)
          with J q = j, (((q : ℚ) + 1) / ((q : ℚ) - 1))
        ≤ ∏ j ∈ Finset.range 7, ((4097 : ℚ) / 4093) := by
          apply Finset.prod_le_prod
          · intro j _
            exact Finset.prod_nonneg (fun q hq => hB0 q
              (hL'L q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1)
          · intro j _
            have h := tail_bound _ (((L.filter (fun q => ¬ 7 ≤ J q)).filter
              (fun q => ¬ q < 4096)).filter (fun q => J q = j)) 4096 rfl (by norm_num)
              (fun q hq => by
                have := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
                omega)
              (fun q hq q' hq' hlt => by
                obtain ⟨hq1, hJq⟩ := Finset.mem_filter.mp hq
                obtain ⟨hq1', hJq'⟩ := Finset.mem_filter.mp hq'
                have hqL := (hL'L q (Finset.mem_filter.mp hq1).1).1
                have hqL' := (hL'L q' (Finset.mem_filter.mp hq1').1).1
                have e1 := hKJ q hqL
                have e2 := hKJ q' hqL'
                rw [hJq] at e1
                rw [hJq'] at e2
                have hkk : K q < K q' := by
                  by_contra hcon
                  have h1 : 2 ^ K q' ≤ 2 ^ K q := Nat.pow_le_pow_right (by norm_num) (by omega)
                  have h2 : 2 ^ K q' * 3 ^ j ≤ 2 ^ K q * 3 ^ j := Nat.mul_le_mul_right _ h1
                  omega
                have h1 : 2 ^ (K q + 1) ≤ 2 ^ K q' := Nat.pow_le_pow_right (by norm_num) hkk
                have h2 : 2 ^ (K q + 1) * 3 ^ j ≤ 2 ^ K q' * 3 ^ j := Nat.mul_le_mul_right _ h1
                have h3 : 2 ^ (K q + 1) * 3 ^ j = 2 * (2 ^ K q * 3 ^ j) := by ring
                omega)
            norm_num at h ⊢
            exact h
      _ = (4097 / 4093) ^ 7 := by rw [Finset.prod_const, Finset.card_range]
  have hn1 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => 7 ≤ J q), bw q :=
    Finset.prod_nonneg (fun q hq => hw0 q (Finset.mem_filter.mp hq).1)
  have hn2 : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ 7 ≤ J q)).filter (fun q => q < 4096), bw q :=
    Finset.prod_nonneg (fun q hq => hw0 q (hL'L q (Finset.mem_filter.mp hq).1).1)
  have hn3 : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ 7 ≤ J q)).filter (fun q => ¬ q < 4096), bw q :=
    Finset.prod_nonneg (fun q hq => hw0 q (hL'L q (Finset.mem_filter.mp hq).1).1)
  calc _ ≤ (2187 / 2184 : ℚ) * ((19453 / 10000) * (4097 / 4093) ^ 7) :=
        mul_le_mul hA (mul_le_mul (hS.trans hSv) hT hn3 (by norm_num)) (mul_nonneg hn2 hn3)
          (by norm_num)
    _ ≤ 981 / 500 := by norm_num

theorem crude_bound {P : Finset ℕ} {b : ℕ} (hcard : P.card ≤ b + 1)
    (h7 : ∀ p ∈ P, 7 ≤ p) (h11 : ∀ p ∈ P, p ≠ 7 → 11 ≤ p) :
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ 8 / 7 * (12 / 11) ^ b := by
  have hle11 : ∀ S : Finset ℕ, (∀ p ∈ S, 11 ≤ p) → ∀ k, S.card ≤ k →
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ (12 / 11) ^ k := by
    intro S hS k hk
    refine prod_le_pow_of_card (β := fun p => 1 + 1 / (p : ℚ)) (by norm_num) (fun p hp => ?_) hk
    have h1 : (11 : ℚ) ≤ p := by exact_mod_cast hS p hp
    have h2 : 1 / (p : ℚ) ≤ 1 / 11 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
    refine ⟨by positivity, ?_⟩
    show 1 + 1 / (p : ℚ) ≤ 12 / 11
    linarith
  by_cases h7P : 7 ∈ P
  · rw [← Finset.mul_prod_erase P _ h7P]
    have hc : (P.erase 7).card ≤ b := by rw [Finset.card_erase_of_mem h7P]; omega
    have h := hle11 (P.erase 7)
      (fun p hp => h11 p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)) b hc
    have e : (1 + 1 / ((7 : ℕ) : ℚ)) = 8 / 7 := by norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  · have h := hle11 P (fun p hp => h11 p hp (fun e => h7P (e ▸ hp))) (b + 1) hcard
    have h0 : (0 : ℚ) ≤ (12 / 11) ^ b := by positivity
    calc _ ≤ (12 / 11 : ℚ) ^ (b + 1) := h
      _ = 12 / 11 * (12 / 11) ^ b := pow_succ' _ _
      _ ≤ 8 / 7 * (12 / 11) ^ b := mul_le_mul_of_nonneg_right (by norm_num) h0

theorem final_small7 (b : ℕ) (hb : b ≤ 6) (x y : ℚ) (hx0 : 0 ≤ x)
    (hx : x ≤ 244 / 243) (hy0 : 0 ≤ y) (hy : y ≤ 8 / 7 * (12 / 11) ^ b)
    (h : (1 + 1 / (2 : ℚ) ^ (b + 1)) * x * y = 2) : False := by
  have hc : (0 : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ (b + 1) := by positivity
  have h1 : (1 + 1 / (2 : ℚ) ^ (b + 1)) * x * y ≤
      (1 + 1 / (2 : ℚ) ^ (b + 1)) * (244 / 243) * (8 / 7 * (12 / 11) ^ b) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hx hc) hy hy0 (by positivity)
  have h2 : (1 + 1 / (2 : ℚ) ^ (b + 1)) * (244 / 243) * (8 / 7 * (12 / 11) ^ b) < 2 := by
    interval_cases b <;> norm_num
  linarith

theorem final_big7 (a : ℕ) (ha : 8 ≤ a) (x y : ℚ) (hx0 : 0 ≤ x) (hx : x ≤ 244 / 243)
    (hy0 : 0 ≤ y) (hy : y ≤ 981 / 500) (h : 2 ≤ (1 + 1 / (2 : ℚ) ^ a) * x * y) : False := by
  have h256 : (256 : ℚ) ≤ 2 ^ a := by
    have : (2 : ℚ) ^ 8 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
    norm_num at this
    linarith
  have hc : 1 + 1 / (2 : ℚ) ^ a ≤ 257 / 256 := by
    have : 1 / (2 : ℚ) ^ a ≤ 1 / 256 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h256
    linarith
  have h1 : (1 + 1 / (2 : ℚ) ^ a) * x * y ≤ (257 / 256) * (244 / 243) * (981 / 500) :=
    mul_le_mul (mul_le_mul hc hx hx0 (by norm_num)) hy hy0 (by norm_num)
  have h2 : (257 / 256 : ℚ) * (244 / 243) * (981 / 500) < 2 := by norm_num
  linarith

theorem five_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (u : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) : 5 ∣ n := by
  by_contra h5
  have hn0 : n ≠ 0 := h.2.ne'
  have h3sq : 3 ^ 2 ∣ n := ((u 3).mpr rfl).2.2
  have he2 : 2 ≤ n.factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h3sq
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hr3 ((u r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have he5 : 5 ≤ n.factorization 3 := by
    by_contra hlt
    have h90 := eq_ninety_of_three_pow_le_four h he2 (by omega) hs
    rw [h90] at h5
    exact h5 (by norm_num)
  have h3pf : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (dvd_pow_self 3 two_ne_zero).trans h3sq, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  have hmemP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)),
      p ∣ n ∧ p ≠ 3 := fun p hp => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase h1),
      fun e => h2 (Finset.mem_singleton.mpr e)⟩
  have hP7 : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)),
      7 ≤ p := by
    intro p hp
    obtain ⟨hpn, hp3⟩ := hmemP p hp
    obtain ⟨hpr, hp2⟩ := hP p hp
    have hp5 : p ≠ 5 := fun e => h5 (e ▸ hpn)
    by_contra hlt
    interval_cases p <;> first | omega | (norm_num at hpr; done)
  have hP11 : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)),
      p ≠ 7 → 11 ≤ p := by
    intro p hp hp7
    have h7 := hP7 p hp
    obtain ⟨hpr, -⟩ := hP p hp
    by_contra hlt
    interval_cases p <;> first | omega | (norm_num at hpr; done)
  have ha1 : 1 ≤ n.factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd hn0 (two_dvd_of_isUnitaryPerfect h)
  have hK2 : ¬ 2 ∣ 3 ^ n.factorization 3 := by
    intro h2
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_three).mp
      (Nat.prime_two.dvd_of_dvd_pow h2)
    omega
  have hK' : 2 ∣ 1 + 3 ^ n.factorization 3 := by
    have : Odd (3 ^ n.factorization 3) := Odd.pow (by decide)
    rw [add_comm]
    exact even_iff_two_dvd.mp this.add_one
  have hcard := card_le hP hK2 hK' E
  have hEq := size_eq hP (by positivity) E
  have hx0 : (0 : ℚ) ≤ ((1 + 3 ^ n.factorization 3 : ℕ) : ℚ) / ((3 ^ n.factorization 3 : ℕ) : ℚ) := by
    positivity
  have hx : ((1 + 3 ^ n.factorization 3 : ℕ) : ℚ) / ((3 ^ n.factorization 3 : ℕ) : ℚ) ≤
      244 / 243 := by
    have h243 : (243 : ℚ) ≤ (3 : ℚ) ^ n.factorization 3 := by
      have : (3 : ℚ) ^ 5 ≤ 3 ^ n.factorization 3 := pow_le_pow_right₀ (by norm_num) he5
      norm_num at this
      linarith
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  by_cases ha : n.factorization 2 ≤ 7
  · obtain ⟨b, hb⟩ : ∃ b, n.factorization 2 = b + 1 := ⟨n.factorization 2 - 1, by omega⟩
    rw [hb] at hEq hcard
    exact final_small7 b (by omega) _ _ hx0 hx (Finset.prod_nonneg fun p hp => by positivity)
      (crude_bound hcard hP7 hP11) hEq
  · obtain ⟨L, hLP, hLleaf, hineq⟩ := master_gen hP prime_dvd_three_pow (by positivity) E bw
      (fun p hp => ⟨one_add_le_bw (hP p hp).1.two_le, bw_le_B (hP p hp).1.two_le⟩)
      (fun p hp c _ hcd _ hne => bw_step (hP p hp).1 hcd hne)
    have hLb := leaf_bound7 L (fun q hq => by
      have hqP := hLP hq
      obtain ⟨hpr, hq2⟩ := hP q hqP
      obtain ⟨hqn, hq3⟩ := hmemP q hqP
      refine ⟨hpr, hq2, hq3, fun e => h5 (e ▸ hqn), ?_⟩
      exact two_pow_mul_pow_of_odd_primes_eq (by omega)
        (fun c hc hc2 hcd => Finset.mem_singleton.mp (hLleaf q hq c hc hc2 hcd)))
    exact final_big7 (n.factorization 2) (by omega) _ _ hx0 hx
      (Finset.prod_nonneg fun q hq => le_trans (by positivity)
        (one_add_le_bw (hP q (hLP hq)).1.two_le)) hLb hineq

end OMA.Erdos1052FiveDvd

open OMA.Erdos1052FiveDvd in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R1.H3 :=
  ⟨0, fun _ h u _ _ h5 _ => absurd (five_dvd h u) h5⟩
