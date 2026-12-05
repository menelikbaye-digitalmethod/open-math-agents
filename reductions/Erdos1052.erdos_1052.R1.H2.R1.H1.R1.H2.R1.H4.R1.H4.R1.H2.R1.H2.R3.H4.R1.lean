import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3

/-!
# Forced small primes and an odd-divisor sieve for the `53`-kernel branch with `a = 2 mod 4`

Write `n = 2 ^ a * 53 ^ e * (simple odd primes)` with `a = padicValNat 2 n = 2 mod 4`.
Proved below from the balance equation `∏ (1 + q ^ v_q(n)) = 2 n` alone:
* `5 ∣ 2 ^ a + 1`, so `5 ∣ n`, and `1 + 5 = 6` gives `3 ∣ n`;
* `3` and `5` are simple and their single copies are used by `6` and `2 ^ a + 1`, so every other odd prime
  `p ≠ 53` of `n` has `p % 3 = 1` and `p % 5 ≠ 4`;
* sieve: for each odd `d` in the list below, `d ∣ a` would give `2 ^ (2 d) + 1 ∣ 2 ^ a + 1` (as `a / (2 d)` is odd),
  and the listed prime `q ∣ 2 ^ (2 d) + 1` with `q % 3 = 2` or `q % 5 = 4` would be a prime of `n` violating the
  residue restriction; so no such `d` divides `a` (60 values of `d`, every odd prime below 400 that has such a
  witness, and `9`);
* if `3 ∣ a` then `a = 6 mod 12`, so `13 ∣ 2 ^ a + 1`, `13 ∣ n`, and `1 + 13 = 14` gives `7 ∣ n`.
The step is split by `3 ∣ a`; both halves keep every hypothesis of the step and add these facts.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1

-- H1: 3 divides a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    4096 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ d ∈ ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199, 223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    3 ∣ padicValNat 2 n → 7 ∣ n → 13 ∣ n →
    padicValNat 2 n ≤ A

-- H2: 3 does not divide a.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    4096 ∣ n.factorization 53 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ d ∈ ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199, 223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397] : List ℕ), ¬ d ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

/-- Pairs `(d, q)`: `q` is a prime factor of `2 ^ (2 d) + 1` with `q % 3 = 2` or `q % 5 = 4`. -/
theorem W_ok : ∀ e ∈ ([(5, 41), (7, 29), (9, 109), (13, 1613), (17, 137), (19, 229),
  (23, 1013), (31, 8681), (37, 149), (41, 10169), (43, 173), (47, 3761),
  (53, 15358129), (59, 1181), (61, 1709), (67, 269), (71, 569), (73, 293),
  (79, 317), (89, 1069), (97, 389), (101, 809), (103, 41201), (107, 857),
  (109, 5669), (113, 58309), (127, 509), (139, 557), (149, 1789), (163, 653),
  (179, 31815461), (181, 9413), (191, 3821), (193, 773), (197, 4729), (199, 797),
  (223, 11597), (227, 5449), (229, 2749), (233, 3108221), (241, 15594629), (251, 5021),
  (257, 28564009), (263, 119929), (269, 2153), (277, 1109), (293, 5861), (307, 1229),
  (311, 6221), (313, 42569), (331, 589181), (337, 5393), (347, 2777), (349, 763613),
  (359, 585889), (373, 1493), (379, 4549), (383, 13789), (389, 17117), (397, 11117)] : List (ℕ × ℕ)), e.1 % 2 = 1 ∧ (2 ^ (2 * e.1) + 1) % e.2 = 0 ∧ (e.2 % 3 = 2 ∨ e.2 % 5 = 4) ∧
    e.2 ≠ 2 ∧ e.2 ≠ 3 ∧ e.2 ≠ 5 ∧ e.2 ≠ 53 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem W_prime : ∀ e ∈ ([(5, 41), (7, 29), (9, 109), (13, 1613), (17, 137), (19, 229),
  (23, 1013), (31, 8681), (37, 149), (41, 10169), (43, 173), (47, 3761),
  (53, 15358129), (59, 1181), (61, 1709), (67, 269), (71, 569), (73, 293),
  (79, 317), (89, 1069), (97, 389), (101, 809), (103, 41201), (107, 857),
  (109, 5669), (113, 58309), (127, 509), (139, 557), (149, 1789), (163, 653),
  (179, 31815461), (181, 9413), (191, 3821), (193, 773), (197, 4729), (199, 797),
  (223, 11597), (227, 5449), (229, 2749), (233, 3108221), (241, 15594629), (251, 5021),
  (257, 28564009), (263, 119929), (269, 2153), (277, 1109), (293, 5861), (307, 1229),
  (311, 6221), (313, 42569), (331, 589181), (337, 5393), (347, 2777), (349, 763613),
  (359, 585889), (373, 1493), (379, 4549), (383, 13789), (389, 17117), (397, 11117)] : List (ℕ × ℕ)), e.2.Prime := by
  simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem W_fst : ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199, 223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397] : List ℕ) = ([(5, 41), (7, 29), (9, 109), (13, 1613), (17, 137), (19, 229),
  (23, 1013), (31, 8681), (37, 149), (41, 10169), (43, 173), (47, 3761),
  (53, 15358129), (59, 1181), (61, 1709), (67, 269), (71, 569), (73, 293),
  (79, 317), (89, 1069), (97, 389), (101, 809), (103, 41201), (107, 857),
  (109, 5669), (113, 58309), (127, 509), (139, 557), (149, 1789), (163, 653),
  (179, 31815461), (181, 9413), (191, 3821), (193, 773), (197, 4729), (199, 797),
  (223, 11597), (227, 5449), (229, 2749), (233, 3108221), (241, 15594629), (251, 5021),
  (257, 28564009), (263, 119929), (269, 2153), (277, 1109), (293, 5861), (307, 1229),
  (311, 6221), (313, 42569), (331, 589181), (337, 5393), (347, 2777), (349, 763613),
  (359, 585889), (373, 1493), (379, 4549), (383, 13789), (389, 17117), (397, 11117)] : List (ℕ × ℕ)).map Prod.fst := by decide +kernel

theorem single_dvd {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors) :
    1 + q ^ n.factorization q ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq

theorem pair_dvd {n q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors)
    (hr : r ∈ n.primeFactors) (hqr : q ≠ r) :
    (1 + q ^ n.factorization q) * (1 + r ^ n.factorization r) ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
  have hsub : ({q, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
  rwa [Finset.prod_pair hqr] at this

theorem fac_one {n p : ℕ} (hn : n ≠ 0) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (hz : p ≠ 53) : n.factorization p = 1 := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have h1 : 1 ≤ n.factorization p :=
    (hpr.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mem_primeFactors hp)
  by_contra hne
  have h2le : 2 ≤ n.factorization p := by omega
  have hsq : p ^ 2 ∣ n := (hpr.pow_dvd_iff_le_factorization hn).mpr h2le
  exact hz ((hS p).mp ⟨hpr, h2, hsq⟩)

theorem odd_dvd {n x : ℕ} (hx : Nat.Coprime x 2) (h : x ∣ 2 * n) : x ∣ n :=
  hx.dvd_of_dvd_mul_left h

theorem five_dvd {a : ℕ} (h : a % 4 = 2) : 5 ∣ 1 + 2 ^ a := by
  have hk : a = 4 * (a / 4) + 2 := by omega
  rw [Nat.dvd_iff_mod_eq_zero, hk, pow_add, pow_mul]
  simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]

theorem thirteen_dvd {a : ℕ} (h : a % 12 = 6) : 13 ∣ 1 + 2 ^ a := by
  have hk : a = 12 * (a / 12) + 6 := by omega
  rw [Nat.dvd_iff_mod_eq_zero, hk, pow_add, pow_mul]
  simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]

/-- If `a = 2 mod 4` and an odd `d` divides `a`, then `2 ^ (2 d) + 1` divides `2 ^ a + 1`. -/
theorem seed_dvd {a d : ℕ} (h : a % 4 = 2) (hd : d % 2 = 1) (hda : d ∣ a) :
    2 ^ (2 * d) + 1 ∣ 1 + 2 ^ a := by
  have hc : Nat.Coprime d 2 := by
    exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hd)
  have ha2 : a = 2 * (a / 2) := by omega
  have hdh : d ∣ a / 2 := hc.dvd_of_dvd_mul_left (ha2 ▸ hda)
  obtain ⟨m, hm⟩ := hdh
  have hmodd : Odd m := by
    have hodd : Odd (a / 2) := Nat.odd_iff.mpr (by omega)
    rw [hm] at hodd
    exact (Nat.odd_mul.mp hodd).2
  have key := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 * d)) 1 hmodd
  rw [one_pow, ← pow_mul, show 2 * d * m = a by rw [mul_assoc, ← hm, ← ha2]] at key
  rwa [add_comm 1]

theorem mem_pf {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h : p ∣ n) : p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3.H4 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hS he h20 h28 h4 => ?_⟩
  have hn : n ≠ 0 := h.2.ne'
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2pf : 2 ∈ n.primeFactors :=
    mem_pf hn Nat.prime_two ((Nat.prime_two.dvd_iff_one_le_factorization hn).mpr (by omega))
  have hb := single_dvd h h2pf
  rw [ha] at hb
  have f5 : 5 ∣ n := odd_dvd (by norm_num) ((five_dvd h4).trans hb)
  have h5pf := mem_pf hn (by norm_num) f5
  have v5 : n.factorization 5 = 1 := fac_one hn hS h5pf (by norm_num) (by norm_num)
  have h6 : 6 ∣ 2 * n := by
    have := single_dvd h h5pf
    rwa [v5] at this
  have f3 : 3 ∣ n := odd_dvd (by norm_num) ((by norm_num : 3 ∣ 6).trans h6)
  have no9 : ¬ 9 ∣ n := by
    intro h9
    exact absurd ((hS 3).mp ⟨by norm_num, by norm_num, by simpa using h9⟩) (by norm_num)
  have no25 : ¬ 25 ∣ n := by
    intro h25
    exact absurd ((hS 5).mp ⟨by norm_num, by norm_num, by simpa using h25⟩) (by norm_num)
  have hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 →
      p % 3 = 1 ∧ p % 5 ≠ 4 := by
    intro p hp p2 p3 p5 pz
    have hpr := Nat.prime_of_mem_primeFactors hp
    have vp : n.factorization p = 1 := fac_one hn hS hp p2 pz
    constructor
    · have hp3 : p % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        exact p3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hpr).mp this).symm
      by_contra hne
      have hp2 : 3 ∣ p + 1 := by omega
      have hpair := pair_dvd h h5pf hp (Ne.symm p5)
      rw [v5, vp] at hpair
      have h18 : 9 ∣ (1 + 5 ^ 1) * (1 + p ^ 1) := by
        rw [pow_one, pow_one, show 1 + p = p + 1 by ring]
        exact mul_dvd_mul (by norm_num : 3 ∣ 1 + 5) hp2 |>.trans (by norm_num [mul_comm])
      exact no9 (odd_dvd (by norm_num) (h18.trans hpair))
    · intro h54
      have hp5 : 5 ∣ p + 1 := by omega
      have hpair := pair_dvd h h2pf hp (Ne.symm p2)
      rw [ha, vp] at hpair
      have h25 : 25 ∣ (1 + 2 ^ padicValNat 2 n) * (1 + p ^ 1) := by
        rw [pow_one, show 1 + p = p + 1 by ring]
        exact (mul_dvd_mul (five_dvd h4) hp5 : 5 * 5 ∣ _)
      exact no25 (odd_dvd (by norm_num) (h25.trans hpair))
  have hsieve : ∀ d ∈ ([5, 7, 9, 13, 17, 19, 23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 163, 179, 181, 191, 193, 197, 199, 223, 227, 229, 233, 241, 251, 257, 263, 269, 277, 293, 307, 311, 313, 331, 337, 347, 349, 359, 373, 379, 383, 389, 397] : List ℕ), ¬ d ∣ padicValNat 2 n := by
    intro d hd hda
    rw [W_fst] at hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    obtain ⟨hodd, hmod, hbad, hq2, hq3, hq5, hqz⟩ := W_ok e he
    have hq := W_prime e he
    have hqd : e.2 ∣ 1 + 2 ^ padicValNat 2 n :=
      (Nat.dvd_of_mod_eq_zero hmod).trans (seed_dvd h4 hodd hda)
    have hcop : Nat.Coprime e.2 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
    have hqn : e.2 ∣ n := odd_dvd hcop (hqd.trans hb)
    have := hres e.2 (mem_pf hn hq hqn) hq2 hq3 hq5 hqz
    omega
  by_cases h3a : 3 ∣ padicValNat 2 n
  · have h12 : padicValNat 2 n % 12 = 6 := by omega
    have f13 : 13 ∣ n := odd_dvd (by norm_num) ((thirteen_dvd h12).trans hb)
    have h13pf := mem_pf hn (by norm_num) f13
    have v13 : n.factorization 13 = 1 := fac_one hn hS h13pf (by norm_num) (by norm_num)
    have h14 : 14 ∣ 2 * n := by
      have := single_dvd h h13pf
      rwa [v13] at this
    have f7 : 7 ∣ n := odd_dvd (by norm_num) ((by norm_num : 7 ∣ 14).trans h14)
    exact (h1 n h hS he h20 h28 h4 f3 f5 hres hsieve h3a f7 f13).trans (le_max_left _ _)
  · exact (h2 n h hS he h20 h28 h4 f3 f5 hres hsieve h3a).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
