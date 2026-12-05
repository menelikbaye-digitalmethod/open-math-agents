import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-!
# Divisors of the exponent of 2

Write m for the exponent of 2 and z for the unique repeated odd prime.
For odd m, a prime divisor of m congruent to 5 modulo 6 must equal 5,
must occur just once, and forces z = 11. The weight bound restricts the
base for m ≥ 10. Two explicit successor chains finish the order sieve.

For m congruent to 2 modulo 4, every odd divisor d of m is 1 or 3 modulo 8.
The factors 2^d + 1 ± 2^((d+1)/2) of 2^(2d)+1 differ by a power of 2.
In the two excluded classes the factor divisible by 5 is 1 modulo 3.
After removing that simple 5, both sides need the same exceptional prime z.
-/

-- Credit: @Pixelstorm44
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R4

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- The three-source weight estimate and its unitary-perfect specialization
-- are from the merged H4.R2 reduction by @adammcarter.
private theorem three_top_core {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 10 ≤ m)
    (h3 : ∀ p ∈ P, ¬ 3 ∣ p + 1)
    (hΛ : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 311 / 300) : False := by
  classical
  let β : ℕ → ℚ := fun q => if q = 3 then 4 / 3 else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hβ3 : β 3 = 4 / 3 := by simp [β]
  have hβB : ∀ q : ℕ, q ≠ 3 → β q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq => by simp [β, hq]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hp3 : p = 3
    · subst hp3
      rw [hβ3]
      norm_num
    · rw [hβB p hp3]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK hK0 E β hB
    (fun p hp c _ hcd _ hne => by
      by_cases hc3 : c = 3
      · subst hc3
        exact absurd hcd (h3 p hp)
      · exact absurd (hβB c hc3) hne)
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith [(hB q (hLP hq)).1]
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k, q + 1 = 2 ^ k) β
  have hrest := hΛ (L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k))
    ((Finset.filter_subset _ _).trans hLP)
    (fun q hq => ⟨hLleaf q (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩)
  have hrest' : (K' : ℚ) / K * ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q ≤ 311 / 300 := by
    refine le_of_eq_of_le ?_ hrest
    congr 1
    refine Finset.prod_congr rfl fun q hq => hβB q ?_
    rintro rfl
    exact (Finset.mem_filter.mp hq).2 ⟨2, by norm_num⟩
  have hmers : ∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => ⟨hβpos q (Finset.mem_filter.mp hq).1,
        (hB q (hLP (Finset.mem_filter.mp hq).1)).2⟩) ?_
    rw [hβ3, hβB 7 (by norm_num), hβB 31 (by norm_num), hβB 127 (by norm_num)]
    norm_num
  have hvals : (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) =
      (4 / 3) * (8 / 6) * (32 / 30) * (128 / 126) * (2048 / 2047) := by
    rw [hβ3, hβB 7 (by norm_num), hβB 31 (by norm_num), hβB 127 (by norm_num)]
    norm_num
  rw [hvals] at hmers
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hrest0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q :=
    Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1025 / 1024 := by
    have h2 : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 10 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hL1 : (K' : ℚ) / K * ∏ q ∈ L, β q ≤
      (4 / 3) * (8 / 6) * (32 / 30) * (128 / 126) * (2048 / 2047) * (311 / 300) := by
    rw [← hsplit]
    calc (K' : ℚ) / K * ((∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k), β q) *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q)
        ≤ (K' : ℚ) / K * (((4 / 3) * (8 / 6) * (32 / 30) * (128 / 126) * (2048 / 2047)) *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmers hrest0) hKr0
      _ = (4 / 3) * (8 / 6) * (32 / 30) * (128 / 126) * (2048 / 2047) * ((K' : ℚ) / K *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q) := by ring
      _ ≤ (4 / 3) * (8 / 6) * (32 / 30) * (128 / 126) * (2048 / 2047) * (311 / 300) :=
          mul_le_mul_of_nonneg_left hrest' (by norm_num)
  have hfin : (2 : ℚ) ≤ 1025 / 1024 *
      ((4 / 3) * (8 / 6) * (32 / 30) * (128 / 126) * (2048 / 2047) * (311 / 300)) := by
    refine hmain.trans ?_
    rw [mul_assoc]
    exact mul_le_mul hT hL1 (mul_nonneg hKr0
      (Finset.prod_nonneg fun q hq => (hβpos q hq).le)) (by norm_num)
  norm_num at hfin

private theorem le_nine_three_top {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzlo : 13 ≤ z)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hmass : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) →
      (1 + 1 / ((z : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 311 / 300)
    (hres : 3 ∣ 2 ^ padicValNat 2 n + 1 ∨ 3 ∣ 1 + z ^ n.factorization z) :
    padicValNat 2 n ≤ 9 := by
  by_contra hcon
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [← hfac] at hcon hres
  have hm : 10 ≤ n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hz2 : z ≠ 2 := by omega
  obtain ⟨hzn, hsim⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩
  have hze : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization hn0).mp ((hS z).mpr rfl).2.2
  have hs' : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ ({z} : Finset ℕ) → n.factorization r = 1 :=
    fun r hr hr2 hrN => hsim r hr hr2 (fun e => hrN (Finset.mem_singleton.mpr e))
  have E := kernel_balance (N := {z}) h h2 hs'
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)),
      p.Prime ∧ p ≠ 2 := fun p hp => by
    have h1 := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  rw [filter_mem_singleton hzpf hz2, Finset.prod_singleton, Finset.prod_singleton] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  have hzq : (13 : ℚ) ≤ z := by exact_mod_cast hzlo
  have hpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ (by linarith) hze
  have hpow0 : (0 : ℚ) < (z : ℚ) ^ 2 := by positivity
  have hratio : ((1 + z ^ n.factorization z : ℕ) : ℚ) / ((z ^ n.factorization z : ℕ) : ℚ) ≤
      1 + 1 / (z : ℚ) ^ 2 := by
    push_cast
    rw [div_le_iff₀ (by linarith)]
    have h1 : 1 / (z : ℚ) ^ 2 * (z : ℚ) ^ n.factorization z ≥ 1 := by
      rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hpow0]
      linarith
    nlinarith
  have h3N : 3 ∉ ({z} : Finset ℕ) := fun h' => by
    have := Finset.mem_singleton.mp h'
    omega
  obtain ⟨-, -, -, S4, -, -, -, S8⟩ := facts hP hK E
  refine three_top_core (N := {z}) hP hK (pow_pos hz.pos _) E hm (fun p hp => ?_)
    (fun L hLP hL => ?_)
  · rcases hres with h3 | h3
    · exact S4 3 Nat.prime_three (by norm_num) h3N h3 p hp
    · exact S8 3 Nat.prime_three (by norm_num) h3N h3 p hp
  · have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hP q (hLP hq)).1
    have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := fun q hq =>
      zleaf_form hz hz2 (hLp q hq) (hP q (hLP hq)).2 (hL q hq).1 (hL q hq).2
    have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => B_nonneg (hLp q hq).one_lt.le
    exact (mul_le_mul_of_nonneg_right hratio hprod0).trans
      (hmass L (fun q hq => ⟨hLp q hq, hform q hq⟩))

private theorem succ_dvd_of_odd {a m : ℕ} (hm : Odd m) (ha : a ∣ m) :
    2 ^ a + 1 ∣ 2 ^ m + 1 := by
  obtain ⟨v, rfl⟩ := ha
  have hv := hm.of_dvd_nat (dvd_mul_left v a)
  simpa [pow_mul] using hv.nat_add_dvd_pow_add_pow (2 ^ a) 1

-- For an odd exponent a and q = 5 mod 6, the quotient
-- (2^(a*q)+1)/(2^a+1) is 2 mod 3 and is q modulo 2^a+1.
private theorem quotient_source {m z a q : ℕ} (hm : Odd m) (hq : q % 6 = 5)
    (hd : a * q ∣ m)
    (force : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ 2 ^ m + 1 → c % 3 = 2 → c = z) :
    ∃ Q : ℕ, z % 3 = 2 ∧ z ∣ Q ∧ Q ≡ q [MOD 2 ^ a + 1] ∧ Q ∣ 2 ^ (a * q) + 1 := by
  have ha : Odd a := hm.of_dvd_nat ((dvd_mul_right a q).trans hd)
  have hthree : 3 ∣ 2 ^ a + 1 := by simpa using ha.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨Q, hQ, hQmod⟩ := exists_quot_mod (z := 2 ^ a) (Nat.odd_iff.mpr (by omega : q % 2 = 1))
  have hQ3 : Q ≡ q [MOD 3] := Nat.ModEq.of_dvd hthree hQmod
  obtain ⟨c, hc, hcQ, hc3⟩ := exists_prime_mod3 Q (by change Q % 3 = q % 3 at hQ3; omega)
  have hdQ : Q ∣ 2 ^ (a * q) + 1 := by
    rw [pow_mul, add_comm, hQ]
    exact dvd_mul_left _ _
  have hcm := hcQ.trans (hdQ.trans (succ_dvd_of_odd hm hd))
  have hc2 : c ≠ 2 := by
    rintro rfl
    have h2 := dvd_pow_self 2 (show m ≠ 0 by have := Nat.odd_iff.mp hm; omega)
    have := (Nat.dvd_add_right h2).mp hcm
    omega
  obtain rfl := force c hc hc2 hcm hc3
  exact ⟨Q, hc3, hcQ, hQmod, hdQ⟩

private theorem odd_prime_restriction {m z : ℕ} (hm : Odd m) (hz : z.Prime) (hz7 : 7 ≤ z)
    (force : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ 2 ^ m + 1 → c % 3 = 2 → c = z)
    {q : ℕ} (hp : q.Prime) (hr : q % 6 = 5) (hd : q ∣ m) :
    z % 3 = 2 ∧ z ∣ 2 ^ q + 1 ∧ 2 * q < z ∧ q = orderOf (4 : ZMod z) ∧ ¬ q ^ 2 ∣ m := by
  obtain ⟨Q, hz3, hzQ, _, hQ⟩ := quotient_source (a := 1) hm hr (by simpa using hd) force
  have hzd : z ∣ 2 ^ q + 1 := by simpa using hzQ.trans hQ
  have : Fact q.Prime := ⟨hp⟩
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hzd
  push_cast at hzero
  have hneg : (2 : ZMod z) ^ q = -1 := eq_neg_of_add_eq_zero_left hzero
  have hfour : (4 : ZMod z) ^ q = 1 := by
    rw [show (4 : ZMod z) = 2 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul, hneg]
    norm_num
  have hne : (4 : ZMod z) ≠ 1 := by
    intro he
    have hzero : ((3 : ℕ) : ZMod z) = 0 := by push_cast; linear_combination he
    exact (by omega : ¬ z ≤ 3) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp hzero))
  have hord := orderOf_eq_prime hfour hne
  have hzfact : Fact z.Prime := ⟨hz⟩
  have hfour0 : (4 : ZMod z) ≠ 0 := by
    intro he
    have : z ∣ 4 := (ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast he)
    have := Nat.le_of_dvd (by decide) this
    omega
  have hdiv := ZMod.orderOf_dvd_card_sub_one hfour0
  rw [hord] at hdiv
  obtain ⟨k, hk⟩ := hdiv
  have hzo := hz.eq_two_or_odd
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all <;> omega
  have hbound := Nat.mul_le_mul_left q hk2
  refine ⟨hz3, hzd, by rw [Nat.mul_comm] ; omega, hord.symm, ?_⟩
  intro hsq
  obtain ⟨R, _, hzR, hmod, _⟩ := quotient_source (a := q) hm hr (by simpa [pow_two] using hsq) force
  have hqr : z ∣ q := ((Nat.ModEq.of_dvd hzd hmod).dvd_iff (dvd_refl z)).mp hzR
  have he := (Nat.prime_dvd_prime_iff_eq hz hp).mp hqr
  omega


private theorem small_base {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hres : 3 ∣ 2^padicValNat 2 n+1 ∨ 3 ∣ 1+z^n.factorization z)
    (hm : 10 ≤ padicValNat 2 n) : z < 89 := by
  by_contra! h
  apply (by omega : ¬ padicValNat 2 n ≤ 9)
  apply le_nine_three_top hn hz (by omega) hs
  · intro L hL
    have hd := zleaf_bound (z := z) (by omega) 1 (by decide) L
      (fun q hq => (hL q hq).2)
    rw [pow_one] at hd
    have zq : (89 : ℚ) ≤ z := by exact_mod_cast h
    have zz : (0 : ℚ) < (z:ℚ)^2 := by positivity
    apply (mul_le_mul_of_nonneg_left hd (by positivity)).trans
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : (0 : ℚ) < z-3)]
    field_simp
    nlinarith [mul_nonneg (show (0:ℚ) ≤ (z:ℚ)-89 by linarith) (show (0:ℚ) ≤ (z:ℚ)^2 by positivity),
      mul_nonneg (show (0:ℚ) ≤ (z:ℚ)-89 by linarith) (show (0:ℚ) ≤ (z:ℚ)+89 by linarith)]
  · exact hres

private theorem candidate_table :
    ∀ z : Fin 89, ∀ q : Fin 45, z.val.Prime → 7 ≤ z.val → z.val % 3 = 2 →
      q.val.Prime → q.val % 6 = 5 → z.val ∣ 2^q.val+1 →
      (q.val = 5 ∧ z.val = 11) ∨ (q.val = 29 ∧ z.val = 59) ∨ (q.val = 41 ∧ z.val = 83) := by
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 1500000 in
  decide +kernel

-- Lucas certificate from the merged H1.R1.H1.R1 branch.
private theorem prime_8831418697 : Nat.Prime 8831418697 := by
  refine lucas_primality 8831418697 (15 : ZMod 8831418697) ?_ (fun q hq hd => ?_)
  · rw [show 8831418697 - 1 = 8831418696 from by norm_num]
    reduce_mod_char
  · have e : 8831418697 - 1 = [2 ^ 3, 3 ^ 2, 41 ^ 1, 2991673 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8831418697 - 1) / 2 = 4415709348 from by norm_num]
      have h2 : (15 : ZMod 8831418697) ^ 4415709348 = ((8831418696 : ℕ) : ZMod 8831418697) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8831418697 - 1) / 3 = 2943806232 from by norm_num]
      have h2 : (15 : ZMod 8831418697) ^ 2943806232 = ((5431831338 : ℕ) : ZMod 8831418697) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8831418697 - 1) / 41 = 215400456 from by norm_num]
      have h2 : (15 : ZMod 8831418697) ^ 215400456 = ((8831287625 : ℕ) : ZMod 8831418697) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8831418697 - 1) / 2991673 = 2952 from by norm_num]
      have h2 : (15 : ZMod 8831418697) ^ 2952 = ((2310795530 : ℕ) : ZMod 8831418697) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)


set_option maxRecDepth 12000 in
private theorem prime_3033169 : Nat.Prime 3033169 := by norm_num

private theorem odd_support {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (h7 : 7 ≤ z)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (ho : Odd (padicValNat 2 n)) {q : ℕ} (hp : q.Prime) (hr : q % 6 = 5)
    (hd : q ∣ padicValNat 2 n) :
    q = 5 ∧ z = 11 ∧ ¬ 25 ∣ padicValNat 2 n := by
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩)
    (by omega) hsimple
  obtain ⟨next, mem, _, clash, _⟩ := facts hP (prime_dvd_prime_pow hz) E
  rw [← Nat.factorization_def n Nat.prime_two] at ho hd ⊢
  have h3 : 3 ∣ 2 ^ n.factorization 2 + 1 := by simpa using ho.nat_add_dvd_pow_add_pow 2 1
  have h3z : 3 ∉ ({z} : Finset ℕ) := by simp; omega
  have force (c : ℕ) (hc : c.Prime) (h2 : c ≠ 2) (hcm : c ∣ 2 ^ n.factorization 2 + 1)
      (hc3 : c % 3 = 2) : c = z := by
    by_contra ne
    exact clash 3 (by norm_num) (by decide) h3z h3 c (mem c hc h2 (by simpa using ne) hcm) (by omega)
  obtain ⟨hz3, hzdiv, hbound, _, hnonsquare⟩ := odd_prime_restriction ho hz h7 force hp hr hd
  have hmpos : 0 < n.factorization 2 := by have := Nat.odd_iff.mp ho; omega
  have hqm := Nat.le_of_dvd hmpos hd
  have hzt : z < 89 := by
    by_cases hlarge : 10 ≤ n.factorization 2
    · rw [Nat.factorization_def n Nat.prime_two] at ho hlarge
      exact small_base hn hz hs (Or.inl (by simpa using ho.nat_add_dvd_pow_add_pow 2 1)) hlarge
    · have hq : q = 5 := by omega
      rw [hq] at hzdiv
      exact lt_of_le_of_lt (Nat.le_of_dvd (by decide) hzdiv) (by decide)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :=
    candidate_table ⟨z,hzt⟩ ⟨q,by omega⟩ hz h7 hz3 hp hr hzdiv
  · exact ⟨rfl,rfl,hnonsquare⟩
  · have hdiv := succ_dvd_of_odd ho hd
    have hbig := mem 3033169 prime_3033169 (by decide) (by decide)
      ((by decide : 3033169 ∣ 2^29+1).trans hdiv)
    have hchild := next 5 (by norm_num) (by decide) (by decide) 3033169 hbig (by decide)
    exact False.elim (clash 3 (by norm_num) (by decide) h3z h3 5 hchild (by decide))
  · have hdiv := succ_dvd_of_odd ho hd
    have hbig := mem 8831418697 prime_8831418697 (by decide) (by decide)
      ((by decide : 8831418697 ∣ 2^41+1).trans hdiv)
    have hchild := next 23 (by norm_num) (by decide) (by decide) 8831418697 hbig (by decide)
    exact False.elim (clash 3 (by norm_num) (by decide) h3z h3 23 hchild (by decide))


/-- When 5 divides the even successor, it is simple and consumes the only
factor of 3 available to a simple prime successor. -/
private theorem constraints {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz7 : 7 ≤ z)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h5 : 5 ∣ 2 ^ padicValNat 2 n + 1) :
    ¬ 25 ∣ 2 ^ padicValNat 2 n + 1 ∧
    ∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → p % 3 = 2 → p = 5 ∨ p = z := by
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩)
    (by omega) hsimple
  obtain ⟨_, mem, unique, _, sq, _⟩ := facts hP (prime_dvd_prime_pow hz) E
  rw [← Nat.factorization_def n Nat.prime_two] at h5 ⊢
  have h5z : 5 ∉ ({z} : Finset ℕ) := by simp; omega
  have h3z : 3 ∉ ({z} : Finset ℕ) := by simp; omega
  have hf := mem 5 (by norm_num) (by decide) h5z h5
  refine ⟨sq 5 (by norm_num) (by decide) h5z, ?_⟩
  intro p hp hd h3
  by_cases hpz : p = z
  · exact Or.inr hpz
  have h2 : p ≠ 2 := by
    rintro rfl
    have hm : n.factorization 2 ≠ 0 := by
      intro h
      simp [h] at h5
    have := (Nat.dvd_add_right (dvd_pow_self 2 hm)).mp hd
    omega
  exact Or.inl (unique 3 (by norm_num) (by decide) h3z p (mem p hp h2 (by simpa using hpz) hd)
    5 hf (by omega) (by decide))

private theorem collision {N z A B : ℕ} (hab : A * B ∣ N) (hA : A % 15 = 10)
    (hB : B % 3 = 2) (h25 : ¬ 25 ∣ N)
    (force : ∀ p : ℕ, p.Prime → p ∣ N → p % 3 = 2 → p = 5 ∨ p = z) :
    z ∣ A ∧ z ∣ B := by
  have h5 : 5 ∣ A := by omega
  obtain ⟨w, hw⟩ := (show 5 ∣ A from h5)
  have hAB : A ∣ N := (dvd_mul_right A B).trans hab
  have hBN : B ∣ N := (dvd_mul_left B A).trans hab
  have hwA : w ∣ A := hw ▸ dvd_mul_left _ _
  obtain ⟨p, hp, hpd, hp3⟩ := exists_prime_mod3 w (by omega)
  obtain ⟨r, hr, hrd, hr3⟩ := exists_prime_mod3 B hB
  refine ⟨?_, ?_⟩
  · rcases force p hp (hpd.trans (hwA.trans hAB)) hp3 with rfl | rfl
    · exact False.elim (h25 ((show 25 ∣ A by omega).trans hAB))
    · exact hpd.trans hwA
  · rcases force r hr (hrd.trans hBN) hr3 with rfl | rfl
    · exact False.elim (h25 ((mul_dvd_mul h5 hrd).trans hab))
    · exact hrd

private theorem odd_divisors {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz7 : 7 ≤ z)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hm : padicValNat 2 n % 4 = 2) {d : ℕ} (hd : d ∣ padicValNat 2 n) (ho : Odd d) :
    d % 8 = 1 ∨ d % 8 = 3 := by
  let m := padicValNat 2 n
  have lift : 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 := by
    have h := one_add_pow_dvd_of_odd_mul (z := 2)
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.mod_of_dvd_two_mod_four hd (Nat.odd_iff.mp ho) hm)
    simpa [Nat.add_comm] using h
  have h5 : 5 ∣ 2 ^ m + 1 := by
    have h := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 2) hm
    simpa [Nat.add_comm] using h
  obtain ⟨no25, force⟩ := constraints hn hz hz7 hs h5
  by_contra! bad
  let k := d / 8
  let x : ℕ := 16 ^ k
  have hx : x ≡ 1 [MOD 15] := by
    simpa [x] using (show 16 ≡ 1 [MOD 15] by decide).pow k
  have hx2 : x ^ 2 ≡ 1 [MOD 15] := by simpa using hx.pow 2
  have xpos : 0 < x := pow_pos (by decide) _
  have hgap (c : ℕ) (hc : c = 16 ∨ c = 32) : ¬ z ∣ c * x := by
    intro h
    rcases hz.dvd_mul.mp h with h | h
    · rcases hc with rfl | rfl
      · have : z ∣ 2 := hz.dvd_of_dvd_pow (show z ∣ 2^4 from h)
        exact (by omega : ¬ z ≤ 2) (Nat.le_of_dvd (by decide) this)
      · have : z ∣ 2 := hz.dvd_of_dvd_pow (show z ∣ 2^5 from h)
        exact (by omega : ¬ z ≤ 2) (Nat.le_of_dvd (by decide) this)
    · have h16 := hz.dvd_of_dvd_pow h
      have : z ∣ 2 := hz.dvd_of_dvd_pow (show z ∣ 2^4 from h16)
      exact (by omega : ¬ z ≤ 2) (Nat.le_of_dvd (by decide) this)
  have x4 : 2 ^ (8*k) = x^2 := by
    change 2 ^ (8*k) = ((2^4)^k)^2
    rw [← pow_mul, ← pow_mul]; congr 1; omega
  have parity := Nat.odd_iff.mp ho
  have cases : d = 8*k+5 ∨ d = 8*k+7 := by dsimp [k]; omega
  rcases cases with r | r
  · let L := 32*x^2+1-8*x
    let U := 32*x^2+1+8*x
    have hle : 8*x ≤ 32*x^2+1 := by nlinarith [Nat.zero_le (x*(x-1)), Nat.le_mul_self x]
    have leftEq : L+8*x = 32*x^2+1 := Nat.sub_add_cancel hle
    have rightEq : U = 32*x^2+1+8*x := rfl
    have prodEq : L*U = 2^(2*d)+1 := by
      rw [show 2*d = d*2 by omega, pow_mul, r, pow_add, x4]
      norm_num
      zify at leftEq rightEq ⊢
      rw [show (L : ℤ) = 32*(x:ℤ)^2+1-8*x by linarith only [leftEq], rightEq]
      ring
    have xl := (show L+8*x ≡ 32*x^2+1 [MOD 15] from leftEq ▸ Nat.ModEq.refl _)
    have xu := (show U ≡ 32*x^2+1+8*x [MOD 15] from Nat.ModEq.refl _)
    have red := (hx2.mul_left 32).add_right 1
    have lmod := xl.trans red
    have umod := xu.trans (red.add (hx.mul_left 8))
    change (L+8*x) % 15 = _ at lmod
    change U % 15 = _ at umod
    change x % 15 = 1 at hx
    rw [Nat.add_mod, Nat.mul_mod, hx] at lmod
    norm_num at lmod umod
    obtain ⟨hl, hu⟩ := collision (show L*U ∣ 2^m+1 by rw [prodEq]; exact lift) (by omega : L%15=10)
      (by omega : U%3=2) no25 force
    have sum : U = L+16*x := by omega
    rw [sum] at hu
    exact hgap 16 (by decide) ((Nat.dvd_add_right hl).mp hu)
  · let L := 128*x^2+1-16*x
    let U := 128*x^2+1+16*x
    have hle : 16*x ≤ 128*x^2+1 := by nlinarith [Nat.zero_le (x*(x-1)), Nat.le_mul_self x]
    have leftEq : L+16*x = 128*x^2+1 := Nat.sub_add_cancel hle
    have rightEq : U = 128*x^2+1+16*x := rfl
    have prodEq : L*U = 2^(2*d)+1 := by
      rw [show 2*d = d*2 by omega, pow_mul, r, pow_add, x4]
      norm_num
      zify at leftEq rightEq ⊢
      rw [show (L : ℤ) = 128*(x:ℤ)^2+1-16*x by linarith only [leftEq], rightEq]
      ring
    have xl := (show L+16*x ≡ 128*x^2+1 [MOD 15] from leftEq ▸ Nat.ModEq.refl _)
    have xu := (show U ≡ 128*x^2+1+16*x [MOD 15] from Nat.ModEq.refl _)
    have red := (hx2.mul_left 128).add_right 1
    have lmod := xl.trans red
    have umod := xu.trans (red.add (hx.mul_left 16))
    change (L+16*x) % 15 = _ at lmod
    change U % 15 = _ at umod
    change x % 15 = 1 at hx
    rw [Nat.add_mod, Nat.mul_mod, hx] at lmod
    norm_num at lmod umod
    obtain ⟨hu, hl⟩ := collision (show U*L ∣ 2^m+1 by rw [Nat.mul_comm, prodEq]; exact lift)
      (by omega : U%15=10) (by omega : L%3=2) no25 force
    have sum : U = L+32*x := by omega
    rw [sum] at hu
    exact hgap 32 (by decide) ((Nat.dvd_add_right hl).mp hu)

private theorem other_prime_residue {m q : ℕ} (hm : Odd m) (h6 : m % 6 ≠ 3)
    (hd : q ∣ m) (h1 : q % 6 ≠ 1) : q % 6 = 5 := by
  have ho := Nat.odd_iff.mp (hm.of_dvd_nat hd)
  have hm2 := Nat.odd_iff.mp hm
  have h3 : ¬ 3 ∣ m := by omega
  have hq3 : ¬ 3 ∣ q := fun h => h3 (h.trans hd)
  omega


def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    10 ≤ padicValNat 2 n → Odd (padicValNat 2 n) → z < 89 →
    (∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n →
      q % 6 = 1 ∨ (q = 5 ∧ z = 11 ∧ ¬ 25 ∣ padicValNat 2 n)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    padicValNat 2 n % 4 = 2 →
    (∀ d : ℕ, d ∣ padicValNat 2 n → Odd d → d % 8 = 1 ∨ d % 8 = 3) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    10 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    (3 ∣ 1 + z ^ n.factorization z → z < 89) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.H4 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max 9 (max A (max B C)), ?_⟩
  intro n hn z hz h7 hlt hs he hseven h6 h10 h14 h65 h20 h28 h8 h16 h4096 hex
  by_cases hsmall : padicValNat 2 n ≤ 9
  · exact hsmall.trans (le_max_left _ _)
  have hm : 10 ≤ padicValNat 2 n := by omega
  by_cases ho : Odd (padicValNat 2 n)
  · apply le_trans _ ((le_max_left A (max B C)).trans (le_max_right 9 _))
    apply hA n hn z hz h7 hlt hs he hseven h6 h10 h14 h65 h20 h28 h8 h16 h4096 hex hm ho
      (small_base hn hz hs (Or.inl (by simpa using ho.nat_add_dvd_pow_add_pow 2 1)) hm)
    intro q hp hd
    by_cases hq : q % 6 = 1
    · exact Or.inl hq
    exact Or.inr (odd_support hn hz h7 hs ho hp (other_prime_residue ho h6 hd hq) hd)
  by_cases ht : padicValNat 2 n % 4 = 2
  · apply le_trans _ (((le_max_left B C).trans (le_max_right A _)).trans (le_max_right 9 _))
    exact hB n hn z hz h7 hlt hs he hseven h6 h10 h14 h65 h20 h28 h8 h16 h4096 hex ht
      (fun _ hd hod => odd_divisors hn hz h7 hs ht hd hod)
  · apply le_trans _ (((le_max_right B C).trans (le_max_right A _)).trans (le_max_right 9 _))
    rw [Nat.odd_iff] at ho
    exact hC n hn z hz h7 hlt hs he hseven h6 h10 h14 h65 h20 h28 h8 h16 h4096 hex hm
      (by omega) (fun hd => small_base hn hz hs (Or.inr hd) hm)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R4
