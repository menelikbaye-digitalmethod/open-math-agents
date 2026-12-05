import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1

/-!
# The second factor of z in a unitary perfect number

The simple prime q contributes q+1 = 2z to the unitary divisor product.
Cancelling this factor leaves another occurrence of z. A finite order
calculation rules out the component at two. The remaining occurrence comes
from a different repeated odd prime or a simple prime of the form (6k+8)z-1.
The two hypotheses ask for exponent bounds in these cases.
-/

-- Credit: @proxical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1

theorem exponent_one {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n)
    (hs : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn hd
  have hlt := mt (hp.pow_dvd_iff_le_factorization hn).mpr hs
  omega

theorem remaining_component {n z q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hsq : z ^ 2 ∣ n) (hq : q.Prime) (hqn : q ∣ n)
    (hq1 : ¬ q ^ 2 ∣ n) (hlink : q + 1 = 2 * z) :
    ∃ p ∈ n.primeFactors, p ≠ q ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p := by
  classical
  let f (p : ℕ) := 1 + p ^ n.factorization p
  have hmem := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hterm : f q = 2 * z := by
    simpa [f, exponent_one hn.2.ne' hq hqn hq1, Nat.add_comm] using hlink
  have he := Finset.prod_erase_mul n.primeFactors f hmem
  have htotal : n.primeFactors.prod f = 2 * n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  rw [hterm, htotal] at he
  have hcancel : z * (n.primeFactors.erase q).prod f = n := by nlinarith only [he]
  have hd : z ∣ (n.primeFactors.erase q).prod f := by
    apply (Nat.mul_dvd_mul_iff_left hz.pos).mp
    rwa [hcancel, ← pow_two]
  obtain ⟨p, hp, hdiv⟩ := (Prime.dvd_finsetProd_iff hz.prime _).mp hd
  obtain ⟨hpq, hpm⟩ := Finset.mem_erase.mp hp
  refine ⟨p, hpm, hpq, ?_, hdiv⟩
  rintro rfl
  have hpos := hz.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpm)
  exact hz.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self p hpos.ne')).mpr hdiv)

-- A simple prime distinct from 5 cannot supply another factor of 3.
theorem simple_not_two_mod_three {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3 ^ 2 ∣ n) (h5 : 5 ∣ n) (hs5 : ¬ 5 ^ 2 ∣ n)
    (hp : p.Prime) (hdp : p ∣ n) (hs : ¬ p ^ 2 ∣ n) (hp5 : p ≠ 5) :
    ¬ 3 ∣ p + 1 := by
  intro hthree
  let f (r : ℕ) := 1 + r ^ n.factorization r
  have hmem5 := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5, hn.2.ne'⟩
  have hmemp := Nat.mem_primeFactors.mpr ⟨hp, hdp, hn.2.ne'⟩
  have h5val : f 5 = 6 := by simp [f, exponent_one hn.2.ne' Nat.prime_five h5 hs5]
  have hver := Finset.prod_erase_mul n.primeFactors f hmem5
  have htotal : n.primeFactors.prod f = 2 * n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  rw [htotal, h5val] at hver
  have hrest : 3 ∣ (n.primeFactors.erase 5).prod f := by
    have hpf : 3 ∣ f p := by simpa [f, exponent_one hn.2.ne' hp hdp hs, Nat.add_comm] using hthree
    exact hpf.trans (Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨hp5, hmemp⟩))
  obtain ⟨k, hk⟩ := hrest
  rw [hk] at hver
  exact h3 ⟨k, by nlinarith only [hver]⟩

theorem binary_divisor {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ 2 ^ padicValNat 2 n + 1) : r ∣ n := by
  let f (p : ℕ) := 1 + p ^ n.factorization p
  have hm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn.2.ne'⟩
  have hrf : r ∣ f 2 := by simpa [f, Nat.factorization_def n Nat.prime_two, Nat.add_comm] using hd
  have hprod := hrf.trans (Finset.dvd_prod_of_mem f hm)
  have ht : n.primeFactors.prod f = 2 * n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  rw [ht] at hprod
  exact (hr.dvd_mul.mp hprod).resolve_left
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))

theorem large_simple_shape {p z q : ℕ} (hp : p.Prime) (hz : z.Prime) (hl : 25000 ≤ z)
    (hz3 : z % 3 = 1) (hlink : q + 1 = 2 * z) (hpq : p ≠ q)
    (hdiv : z ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) : ∃ k : ℕ, p + 1 = (6*k+8)*z := by
  have hle := Nat.le_of_dvd (Nat.succ_pos p) hdiv
  have hpmod := (hp.eq_two_or_odd.resolve_left (by omega))
  have hzmod := (hz.eq_two_or_odd.resolve_left (by omega))
  have hp3 : ¬ 3 ∣ p := fun h => (by omega : 3 ≠ p)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h)
  obtain ⟨j, hj⟩ := hdiv
  have hj2 := congrArg (fun v : ℕ => v % 2) hj
  have hj3 := congrArg (fun v : ℕ => v % 3) hj
  change (p + 1) % 2 = (z * j) % 2 at hj2
  change (p + 1) % 3 = (z * j) % 3 at hj3
  rw [Nat.mul_mod, hzmod, one_mul, Nat.mod_mod] at hj2
  rw [Nat.mul_mod, hz3, one_mul, Nat.mod_mod] at hj3
  have hjne : j ≠ 2 := by
    rintro rfl
    rw [Nat.mul_comm] at hj
    omega
  have heven : j % 2 = 0 := by clear * - hj2 hpmod; omega
  have hpmod3 : p % 3 = 1 := by clear * - hp3 h3; omega
  have hmod : j % 3 = 2 := by rw [← hj3, Nat.add_mod, hpmod3]
  have h6 : j ≡ 2 [MOD 6] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 3)).mp ⟨heven, hmod⟩
  have hrepr : j = 6 * ((j - 8)/6) + 8 := by
    change j % 6 = 2 at h6
    clear * - h6 hjne
    omega
  exact ⟨(j-8)/6, by rw [← hrepr, mul_comm, hj]⟩

theorem pair_budget {S : Finset ℕ} {z p : ℕ} (hz : z ∈ S) (hp : p ∈ S)
    (hne : p ≠ z) (hzpos : 0 < z) (hppos : 0 < p)
    (hthin : ∏ t ∈ S, (1 + 5 / (t : ℚ)) ≤ 5001 / 5000) :
    25000 * (p + z + 5) ≤ p * z := by
  have hsub : ({p,z} : Finset ℕ) ⊆ S :=
    Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hz)
  have hpair := (Finset.prod_le_prod_of_subset_of_one_le (f := fun t : ℕ => 1 + 5/(t:ℚ))
    hsub (fun t _ => by positivity) (fun t _ _ => le_add_of_nonneg_right (by positivity))).trans hthin
  rw [Finset.prod_pair hne] at hpair
  have pp : (0 : ℚ) < p := by exact_mod_cast hppos
  have zp : (0 : ℚ) < z := by exact_mod_cast hzpos
  have hbound : (25000 : ℚ) * (p + z + 5) ≤ p * z := by
    field_simp at hpair
    nlinarith only [hpair]
  exact_mod_cast hbound

theorem residue_of_even_exponent {p z e : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (he : Even e) (hd : z ∣ 1 + p ^ e) : z % 4 = 1 := by
  obtain ⟨k, hk⟩ := he
  have heq : e = k * 2 := by omega
  have hp : z ∣ (p ^ k) ^ (2 ^ 1) + 1 := by
    rw [show 2 ^ 1 = 2 by decide, ← pow_mul, ← heq, Nat.add_comm]
    exact hd
  obtain ⟨j, hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hz hz2 hp
  change z = j * 4 + 1 at hj
  omega

-- A prime divisor of a sixteenth power plus one is one modulo 32.
theorem congruence {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h16 : 16 ∣ a)
    (hd : p ∣ 2 ^ a + 1) : p % 32 = 1 := by
  obtain ⟨k, hk⟩ := h16
  have hpow : p ∣ (2 ^ k) ^ (2 ^ 4) + 1 := by
    rw [← pow_mul, show 2 ^ 4 = 16 by decide, Nat.mul_comm k 16, ← hk]
    exact hd
  obtain ⟨j, hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 hpow
  change p = j * 32 + 1 at hj
  omega

set_option maxRecDepth 6000 in
theorem prime_pairs {p : ℕ} (hp : p.Prime) (hq : (2*p-1).Prime)
    (hlo : 25000 ≤ p) (hhi : p < 63473) (hr : p % 32 = 1) (h3 : p % 3 = 1) :
    p ∈ ([27361,30529,32257,33889,34369,34849,35617,39937,41281,42337,
      43777,44257,44449,45697,47137,47809,51169,53377,53569,53857,54721,
      55009,57601,59617,59809,60289,60961,61729] : List ℕ) := by
  let candidates := (List.range 662).map (fun k => 96*k + 1)
  let passes := fun p : ℕ => decide (25000 ≤ p ∧ p.Coprime (Nat.factorial 360) ∧
    (2*p-1).Coprime (Nat.factorial 360))
  have cert : candidates.filter passes = [27361,30529,32257,33889,34369,34849,35617,39937,41281,42337,
      43777,44257,44449,45697,47137,47809,51169,53377,53569,53857,54721,
      55009,57601,59617,59809,60289,60961,61729] := by decide +kernel
  rw [← cert]
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨p/96, List.mem_range.mpr (by omega), ?_⟩, ?_⟩
  · omega
  · exact decide_eq_true ⟨hlo, hp.coprime_factorial_of_lt (by omega),
      hq.coprime_factorial_of_lt (by omega)⟩

/-- The order of 2 divides twice the exponent, and does not divide the exponent itself. -/
theorem order_constraints {p a m : ℕ} (hp : 2 < p) (hd : p ∣ 2 ^ a + 1)
    (cert : 0 < m ∧ (2 : ZMod p) ^ m = 1 ∧
      ∀ r ∈ m.primeFactors, (2 : ZMod p) ^ (m / r) ≠ 1) :
    m ∣ 2 * a ∧ ¬ m ∣ a := by
  have hm : orderOf (2 : ZMod p) = m := orderOf_eq_of_pow_and_pow_div_prime cert.1 cert.2.1
    (fun r hr hdiv => cert.2.2 r (Nat.mem_primeFactors.mpr ⟨hr, hdiv, cert.1.ne'⟩))
  have hneg : (2 : ZMod p) ^ a = -1 := by
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hneq : (1 : ZMod p) ≠ -1 := by
    intro he
    have hzero : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination he
    exact (not_le.mpr hp) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp hzero))
  rw [← hm]
  constructor
  · apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, hneg]
    norm_num
  · intro h
    exact hneq ((orderOf_dvd_iff_pow_eq_one.mp h).symm.trans hneg)

theorem forced_factor {r a m d : ℕ}
    (hc : (2 : ZMod r) ^ m = 1 ∧ (2 : ZMod r) ^ d = -1)
    (ha : a % m = d) : r ∣ 2 ^ a + 1 := by
  have h : (2 : ZMod r) ^ a = -1 := calc
    _ = (2 : ZMod r) ^ (a % m + m * (a / m)) := by rw [Nat.mod_add_div]
    _ = -1 := by rw [pow_add, pow_mul, hc.1, ha, hc.2, one_pow, mul_one]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [h, neg_add_cancel]

/-- If the order of 2 is 2d and its a-th power is minus one, a is an odd multiple of d. -/
theorem locked_residue {z a : ℕ} (hz : 2 < z) (hd : z ∣ 2 ^ a + 1) (d u v : ℕ)
    (cert : 0 < d ∧ 2 ^ (2*d) % z = 1 ∧
      (∀ r ∈ (2*d).primeFactors, 2 ^ (2*d / r) % z ≠ 1) ∧ u ∣ 2*d ∧ d % u = v) :
    a % u = v := by
  have cast (k : ℕ) : (2 : ZMod z)^k = 1 ↔ 2^k % z = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      Nat.mod_eq_of_lt (by omega : 1 < z)] using ZMod.natCast_eq_natCast_iff' (2^k) 1 z
  obtain ⟨dp, per, test, hu, hv⟩ := cert
  obtain ⟨hda, hnot⟩ := order_constraints (m := 2*d) hz hd
    ⟨by positivity, (cast _).mpr per, fun r hr he => test r hr ((cast _).mp he)⟩
  obtain ⟨k,hk⟩ := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hda
  have hko : ¬ 2 ∣ k := by
    rintro ⟨j,hj⟩
    exact hnot ⟨j, by rw [hk,hj]; ring⟩
  have he : k = 1 + 2*(k/2) := by omega
  have ha : a = d + 2*d*(k/2) := calc
    a = d*k := hk
    _ = d*(1+2*(k/2)) := congrArg (d * ·) he
    _ = _ := by ring
  have hm : u ∣ 2*d*(k/2) := hu.trans (dvd_mul_right _ _)
  rw [ha, Nat.add_mod, Nat.mod_eq_zero_of_dvd hm, add_zero, Nat.mod_mod]
  exact hv

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
/-- A dyadic contribution to z would force a forbidden prime divisor of n. -/
theorem forbidden_factor {z a : ℕ} (hz : z.Prime) (hq : (2*z-1).Prime)
    (hl : 25000 ≤ z) (hu : z < 63473) (hz3 : z % 3 = 1) (h16 : 16 ∣ a)
    (h64 : a % 64 ≠ 32) (hd : z ∣ 2 ^ a + 1) :
    193 ∣ 2 ^ a + 1 ∨ 10753 ∣ 2 ^ a + 1 ∨ 13313 ∣ 2 ^ a + 1 := by
  have candidates := prime_pairs hz hq hl hu (congruence hz (by omega) h16 hd) hz3
  have lock := locked_residue (z := z) (a := a) (by omega) hd
  have zero (u : ℕ) (h : u ∣ 16) : a % u = 0 := Nat.mod_eq_zero_of_dvd (h.trans h16)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at candidates
  rcases candidates with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ((by decide : 8 ≠ 0) ((lock 152 16 8 (by decide +kernel)).symm.trans (zero 16 (by decide)))).elim
  · exact ((by decide : 8 ≠ 0) ((lock 3816 16 8 (by decide +kernel)).symm.trans (zero 16 (by decide)))).elim
  · exact Or.inr (Or.inl (forced_factor (m := 1792) (d := 896) (by decide +kernel)
      (lock 8064 1792 896 (by decide +kernel))))
  · exact ((by decide : 8 ≠ 0) ((lock 2824 16 8 (by decide +kernel)).symm.trans (zero 16 (by decide)))).elim
  · exact Or.inl (forced_factor (m := 96) (d := 48) (by decide +kernel)
      (lock 8592 96 48 (by decide +kernel)))
  · exact ((by decide : 4 ≠ 0) ((lock 4356 8 4 (by decide +kernel)).symm.trans (zero 8 (by decide)))).elim
  · exact ((by decide : 8 ≠ 0) ((lock 2968 16 8 (by decide +kernel)).symm.trans (zero 16 (by decide)))).elim
  · exact Or.inr (Or.inr (forced_factor (m := 6656) (d := 3328) (by decide +kernel)
      (lock 3328 6656 3328 (by decide +kernel))))
  · exact Or.inl (forced_factor (m := 96) (d := 48) (by decide +kernel)
      (lock 10320 96 48 (by decide +kernel)))
  · exact ((by decide : 8 ≠ 0) ((lock 10584 16 8 (by decide +kernel)).symm.trans (zero 16 (by decide)))).elim
  · exact (h64 (lock 1824 64 32 (by decide +kernel))).elim
  · exact ((by decide : 4 ≠ 0) ((lock 5532 8 4 (by decide +kernel)).symm.trans (zero 8 (by decide)))).elim
  · exact ((by decide : 4 ≠ 0) ((lock 5556 8 4 (by decide +kernel)).symm.trans (zero 8 (by decide)))).elim
  · exact ((by decide : 2 ≠ 0) ((lock 714 4 2 (by decide +kernel)).symm.trans (zero 4 (by decide)))).elim
  · exact ((by decide : 8 ≠ 0) ((lock 11784 16 8 (by decide +kernel)).symm.trans (zero 16 (by decide)))).elim
  · exact Or.inl (forced_factor (m := 96) (d := 48) (by decide +kernel)
      (lock 11952 96 48 (by decide +kernel)))
  · exact ((by decide : 8 ≠ 0) ((lock 12792 16 8 (by decide +kernel)).symm.trans (zero 16 (by decide)))).elim
  · exact (h64 (lock 13344 64 32 (by decide +kernel))).elim
  · exact Or.inl (forced_factor (m := 96) (d := 48) (by decide +kernel)
      (lock 4464 96 48 (by decide +kernel)))
  · exact ((by decide : 8 ≠ 0) ((lock 13464 16 8 (by decide +kernel)).symm.trans (zero 16 (by decide)))).elim
  · exact ((by decide : 2 ≠ 0) ((lock 190 4 2 (by decide +kernel)).symm.trans (zero 4 (by decide)))).elim
  · exact ((by decide : 8 ≠ 0) ((lock 13752 16 8 (by decide +kernel)).symm.trans (zero 16 (by decide)))).elim
  · exact Or.inl (forced_factor (m := 96) (d := 48) (by decide +kernel)
      (lock 1200 96 48 (by decide +kernel)))
  · exact ((by decide : 8 ≠ 0) ((lock 14904 16 8 (by decide +kernel)).symm.trans (zero 16 (by decide)))).elim
  · exact ((by decide : 1 ≠ 0) ((lock 623 2 1 (by decide +kernel)).symm.trans (zero 2 (by decide)))).elim
  · exact (h64 (lock 15072 64 32 (by decide +kernel))).elim
  · exact ((by decide : 8 ≠ 0) ((lock 15240 16 8 (by decide +kernel)).symm.trans (zero 16 (by decide)))).elim
  · exact ((by decide : 4 ≠ 0) ((lock 7716 8 4 (by decide +kernel)).symm.trans (zero 8 (by decide)))).elim

/-- A distinct repeated prime contributes another factor of z. -/
def H1 : Prop :=
  ∀ z : Fin 63473, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    ∀ q, window q → 50000 < q → (∀ r, window r → r = q) →
      (z : ℕ) ∈ S → q+1 = 2*(z : ℕ) → (z : ℕ)%3 = 1 →
      (∃ p ∈ S, p ≠ (z : ℕ) ∧ (z : ℕ) ∣ 1 + p ^ n.factorization p ∧
        25000 * (p + (z : ℕ) + 5) ≤ p * (z : ℕ) ∧
        (p % 3 = 2 → (z : ℕ) % 4 = 1)) → padicValNat 2 n ≤ A

/-- A larger simple prime contributes another factor of z. -/
def H2 : Prop :=
  ∀ z : Fin 63473, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    ∀ q, window q → 50000 < q → (∀ r, window r → r = q) →
      (z : ℕ) ∈ S → q+1 = 2*(z : ℕ) → (z : ℕ)%3 = 1 →
      (∃ k p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ p + 1 = (6*k+8)*(z : ℕ)) → padicValNat 2 n ≤ A

set_option maxHeartbeats 650000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1.H1 := by
  intro repeated simple z
  obtain ⟨A, hA⟩ := repeated z
  obtain ⟨B, hB⟩ := simple z
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 h223 h607 h3967 h48
    hthin hge h8191 h7933 h16381 h19423 hsmall extra window q hq hlarge huniq hz hlink hz3
  have hqdata : 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n := hq.1
  obtain ⟨_, hqprime, hqn, hq1⟩ := hqdata
  obtain ⟨hzprime, hz2, hzsq⟩ := (hS z).mp hz
  have hzlo := hge z hz
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1 ≤ 48) h48)
  have excluded {r : ℕ} (hr : r ∈ ({193, 10753, 13313} : Finset ℕ)) :
      ¬ r ∣ 2 ^ padicValNat 2 n + 1 := by
    have data : r.Prime ∧ 2 < r ∧ r < 25000 ∧
        r ∉ ({2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> norm_num [Finset.mem_insert, Finset.mem_singleton]
    obtain ⟨hrp, hr2, hlt, hnot⟩ := data
    intro hd
    have hrn := binary_divisor hn h2 hrp (ne_of_gt hr2) hd
    have hrsq : ¬ r ^ 2 ∣ n :=
      fun h => (not_le.mpr hlt) (hge r ((hS r).mpr ⟨hrp, ne_of_gt hr2, h⟩))
    apply hnot
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hsmall r hrp hrn hrsq (lt_trans hlt (by decide : 25000 < 41348))
  have hno : ¬ (z : ℕ) ∣ 2 ^ padicValNat 2 n + 1 := by
    intro hd
    have hq' : (2 * (z : ℕ) - 1).Prime := (Nat.eq_sub_of_add_eq hlink) ▸ hqprime
    rcases forbidden_factor hzprime hq' hzlo z.isLt hz3 h16 h64 hd with hh | hh | hh
    · exact excluded (r := 193) (by decide) hh
    · exact excluded (r := 10753) (by decide) hh
    · exact excluded (r := 13313) (by decide) hh
  obtain ⟨p, hpm, hpq, hpz, hd⟩ := remaining_component hn hzprime hzsq hqprime hqn hq1 hlink
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hpn := Nat.dvd_of_mem_primeFactors hpm
  have hp2 : p ≠ 2 := by
    rintro rfl
    apply hno
    simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm] using hd
  by_cases hps : p ∈ S
  · have hpair := pair_budget hz hps hpz hzprime.pos hp.pos hthin
    have hres : p % 3 = 2 → (z : ℕ) % 4 = 1 := by
      intro hmod
      have hEven := (hN S (fun _ h => h)
        (fun r hr => ⟨((hS r).mp hr).1, hadm r hr⟩) hprod).2 p hps hmod
      exact residue_of_even_exponent hzprime hz2 hEven hd
    have hb := hA n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 h223 h607 h3967 h48
      hthin hge h8191 h7933 h16381 h19423 hsmall q hq
      hlarge huniq hz hlink hz3 ⟨p, hps, hpz, hd, hpair, hres⟩
    exact hb.trans (Nat.le_max_left A B)
  · have hsq : ¬ p ^ 2 ∣ n := fun h => hps ((hS p).mpr ⟨hp, hp2, h⟩)
    have hdiv : (z : ℕ) ∣ p + 1 := by
      simpa only [exponent_one hn.2.ne' hp hpn hsq, pow_one, Nat.add_comm] using hd
    have hle := Nat.le_of_dvd (Nat.succ_pos p) hdiv
    have small_square {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hlt : r < 25000) : ¬ r^2 ∣ n :=
      fun h => (not_le.mpr hlt) (hge r ((hS r).mpr ⟨hr, hr2, h⟩))
    have h3p := simple_not_two_mod_three hn (small_square Nat.prime_three (by decide) (by decide))
      h5 (small_square Nat.prime_five (by decide) (by decide)) hp hpn hsq (by clear * - hzlo hle; omega)
    obtain ⟨k, hk⟩ := large_simple_shape hp hzprime hzlo hz3 hlink hpq hdiv h3p
    have hb := hB n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 h223 h607 h3967 h48
      hthin hge h8191 h7933 h16381 h19423 hsmall q hq
      hlarge huniq hz hlink hz3 ⟨k, p, hp, hpn, hsq, hk⟩
    exact hb.trans (Nat.le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1
