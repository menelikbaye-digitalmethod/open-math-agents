import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! The exponent of the repeated Fermat prime 65537 in this unitary-perfect family
has just two surviving types. In the first, all five odd prime factors of
65537^16+1 are repeated and the thickness bound forces a seventh kernel prime
below 217120. In the second, the successor has an odd prime factor with a
prescribed residue modulo 256 and a nontrivial sixteenth power modulo 65537.
Each residual hypothesis asks for a uniform bound on the binary exponent.
In this second case q is at least 15361 or its square divides n.
The exponent exclusions were also observed by VanyaGlazunov (note 195670).
The cardinality estimate uses MattGaiser's scaled-product proof (note 187948).
-/
-- uses note #195670
-- uses note #187948

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

namespace FermatSuccessors

-- Binary modular exponentiation and the Lucas test, following the verifier
-- in Menelik Baye’s MSE 4756846 reduction (c14d2155d) and futurum-dev’s Erdős 1052 proof (ccd28151f892).
set_option maxRecDepth 12000 in
theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

set_option maxRecDepth 12000 in
theorem prime4365089 : Nat.Prime 4365089 := by
  apply prime_of_cert 4365089 12 [2, 2, 2, 2, 2, 7, 13, 1499] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 12000 in
theorem prime58689313 : Nat.Prime 58689313 := by
  apply prime_of_cert 58689313 5 [2, 2, 2, 2, 2, 3, 11, 149, 373] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 12000 in
theorem prime332873 : Nat.Prime 332873 := by
  apply prime_of_cert 332873 3 [2, 2, 2, 41609] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 12000 in
theorem prime6657461 : Nat.Prime 6657461 := by
  apply prime_of_cert 6657461 2 [2, 2, 5, 332873] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime332873
set_option maxRecDepth 12000 in
theorem prime33766642193 : Nat.Prime 33766642193 := by
  apply prime_of_cert 33766642193 3 [2, 2, 2, 2, 317, 6657461] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime6657461
set_option maxRecDepth 12000 in
theorem prime38899171806337 : Nat.Prime 38899171806337 := by
  apply prime_of_cert 38899171806337 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 33766642193] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime33766642193
set_option maxRecDepth 12000 in
theorem prime29416339 : Nat.Prime 29416339 := by
  apply prime_of_cert 29416339 3 [2, 3, 3, 3, 7, 59, 1319] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 12000 in
theorem prime731762088686190817 : Nat.Prime 731762088686190817 := by
  apply prime_of_cert 731762088686190817 5 [2, 2, 2, 2, 2, 3, 19, 19, 43, 16693, 29416339] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime29416339
set_option maxRecDepth 12000 in
theorem prime54667 : Nat.Prime 54667 := by
  apply prime_of_cert 54667 2 [2, 3, 3, 3037] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 12000 in
theorem prime24307900219 : Nat.Prime 24307900219 := by
  apply prime_of_cert 24307900219 2 [2, 3, 3, 7, 3529, 54667] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime54667
set_option maxRecDepth 12000 in
theorem prime7350952105227791 : Nat.Prime 7350952105227791 := by
  apply prime_of_cert 7350952105227791 11 [2, 5, 30241, 24307900219] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime24307900219
set_option maxRecDepth 12000 in
theorem prime9787278161463437771131 : Nat.Prime 9787278161463437771131 := by
  apply prime_of_cert 9787278161463437771131 2 [2, 3, 5, 44381, 7350952105227791] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime7350952105227791
set_option maxRecDepth 12000 in
theorem prime7941317009635833532183463618657 : Nat.Prime 7941317009635833532183463618657 := by
  apply prime_of_cert 7941317009635833532183463618657 3 [2, 2, 2, 2, 2, 13, 17, 17, 17, 397, 9787278161463437771131] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime9787278161463437771131
end FermatSuccessors

namespace FermatKernelExponent

open OMA.R_Erdos1052_erdos_1052_R1

theorem successor_factor {e k q : ℕ} (hc : e % (2*k) = k) (hd : q ∣ 65537^k+1) :
    q ∣ 1 + 65537^e := by
  have he : e = k * (2*(e / (2*k))+1) := by
    calc
      e = (e % (2*k)) + (2*k)*(e/(2*k)) := (Nat.mod_add_div ..).symm
      _ = _ := by rw [hc]; ring
  rw [he, pow_mul, Nat.add_comm]
  have ho : Odd (2*(e / (2*k))+1) := ⟨e/(2*k), by ring⟩
  simpa only [one_pow] using hd.trans (ho.nat_add_dvd_pow_add_pow (65537^k) 1)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem sieve {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hbig : ∀ p ∈ S, 128 ≤ p)
    (h19 : 19 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hF : 65537 ^ 2 ∣ n) :
    n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537 := by
  let e := n.factorization 65537
  have hn : n ≠ 0 := h.2.ne'
  have hFmem : 65537 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num, dvd_trans (by norm_num : 65537 ∣ 65537^2) hF, hn⟩
  have noSq (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hlt : q < 128) : ¬ q ^ 2 ∣ n := by
    intro hd
    exact (Nat.not_le_of_lt hlt) (hbig q ((hS q).mpr ⟨hq,hq2,hd⟩))
  have nosrc (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hnq : ¬q ∣ n) :
      ¬ q ∣ 1 + 65537^e := by
    intro hd
    have h2n : q ∣ 2*n := by
      rw [← prod_eq_two_mul h]
      exact hd.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hFmem)
    exact hnq (((Nat.coprime_primes hq Nat.prime_two).mpr hq2).dvd_of_dvd_mul_left h2n)
  have h19mem := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 19),h19,hn⟩
  have e19 : n.factorization 19 = 1 := by
    have h1 := (Nat.Prime.pow_dvd_iff_le_factorization (p := 19) (by norm_num) hn).mp
      (show 19^1 ∣ n by simpa using h19)
    have h2 := mt ((Nat.Prime.pow_dvd_iff_le_factorization (p := 19) (by norm_num) hn).mpr)
      (noSq 19 (by norm_num) (by norm_num) (by norm_num))
    omega
  have n5 : ¬ 5 ∣ 1 + 65537^e := by
    intro hd
    have h2n : 5*5 ∣ 2*n := by
      rw [← prod_eq_two_mul h, ← Finset.mul_prod_erase _ _ hFmem,
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨(by decide : (19 : ℕ) ≠ 65537), h19mem⟩), ← mul_assoc]
      exact Dvd.dvd.mul_right (mul_dvd_mul hd (show 5 ∣ 1+19^n.factorization 19 by rw [e19]; decide)) _
    exact noSq 5 (by norm_num) (by norm_num) (by norm_num)
      ((by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left h2n)
  have omitClass (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 1899)
      (hb : p ∉ ([2,3,5,7,19,31,223,991,1783] : List ℕ))
      (hd : p ∣ 65537^k+1) : e % (2*k) ≠ k := by
    intro hc
    refine nosrc p hp hp2 ?_ (successor_factor hc hd)
    intro hpn
    have hlo := hsmall p hp hpn hlt
    exact hb (by simpa using hlo)
  have h1 := omitClass 11 1 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h2 : e % 4 ≠ 2 := fun hc => n5 (successor_factor (k:=2) hc (by decide))
  have h4 := omitClass 17 4 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h8 := omitClass 257 8 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h32 := omitClass 1409 32 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h64 := omitClass 641 64 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  change e % 32 = 16 ∨ 128 ∣ e
  have t2 : 2 ∣ e := by omega
  have t4 : 4 ∣ e := by omega
  have t8 : 8 ∣ e := by omega
  have t16 : 16 ∣ e := by omega
  by_cases hm : e % 32 = 16
  · exact Or.inl hm
  · have t32 : 32 ∣ e := by omega
    have t64 : 64 ∣ e := by omega
    exact Or.inr (by omega)

end FermatKernelExponent

namespace Successor65537

-- Each odd prime of the successor has order divisible by 256 in the high branch.
theorem residue {e q : ℕ} (he : 128 ∣ e) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 65537 ^ e + 1) : 256 ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨t, rfl⟩ := he
  have hneg : ((65537 : ZMod q) ^ t) ^ 128 = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (65537 ^ (128 * t) + 1) q).mpr hd
    push_cast at hz
    rw [← pow_mul, mul_comm t 128]
    exact eq_neg_of_add_eq_zero_left hz
  have htwo : (2 : ZMod q) ≠ 0 := by
    change ((2 : ℕ) : ZMod q) ≠ 0
    intro h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp h))
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro h
    exact htwo (by linear_combination -h)
  have horder : orderOf ((65537 : ZMod q) ^ t) = 2 ^ (7 + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := 7)
      (by change ¬ ((65537 : ZMod q) ^ t) ^ 128 = 1; rw [hneg]; exact hne)
      (by rw [show (2 : ℕ) ^ (7 + 1) = 128 * 2 by decide, pow_mul, hneg]; norm_num)
  have hx : (65537 : ZMod q) ^ t ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 128 ≠ 0)] at hneg
    exact one_ne_zero (neg_eq_zero.mp hneg.symm)
  have hdvd := ZMod.orderOf_dvd_card_sub_one hx
  rw [horder] at hdvd
  exact hdvd

theorem product_residue (m : ℕ) (hm : m ≠ 0)
    (hf : ∀ q : ℕ, q.Prime → q ∣ m → (q : ZMod 65537) ^ 16 = 1) :
    (m : ZMod 65537) ^ 16 = 1 := by
  induction m using induction_on_primes with
  | zero => exact (hm rfl).elim
  | one => simp
  | prime_mul p a hp ih =>
    rw [Nat.cast_mul, mul_pow, hf p hp (dvd_mul_right p a),
      ih (by rintro rfl; simp at hm) (fun q hq hd => hf q hq (dvd_mul_of_dvd_right hd p)), one_mul]

theorem odd_factor {e : ℕ} (he : 0 < e) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 65537 ∧ q ∣ 65537 ^ e + 1 ∧
      (q : ZMod 65537) ^ 16 ≠ 1 := by
  have hm : 65537 ^ e % 4 = 1 := by
    simpa [Nat.ModEq] using (Nat.ModEq.pow e (by decide : 65537 ≡ 1 [MOD 4]))
  have hlarge : 65537 ≤ 65537 ^ e := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 65537) he : 65537 ^ 1 ≤ 65537 ^ e)
  let m := (65537 ^ e + 1) / 2
  have hval : 65537 ^ e + 1 = 2 * m := by dsimp [m]; omega
  have hbad : ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ (q : ZMod 65537) ^ 16 ≠ 1 := by
    by_contra! hall
    have hone := product_residue m (by dsimp [m]; omega) hall
    have hcast := congrArg (fun x : ℕ => (x : ZMod 65537)) hval
    push_cast at hcast
    rw [show (65537 : ZMod 65537) = 0 by decide, zero_pow he.ne', zero_add] at hcast
    have hp := congrArg (fun x : ZMod 65537 => x ^ 16) hcast
    simp only [one_pow, mul_pow, hone, mul_one] at hp
    exact (by decide : (1 : ZMod 65537) ≠ 2 ^ 16) hp
  obtain ⟨q, hq, hqm, hbadq⟩ := hbad
  have hq2 : q ≠ 2 := by rintro rfl; dsimp [m] at hqm; omega
  have hd : q ∣ 65537 ^ e + 1 := hval ▸ dvd_mul_of_dvd_right hqm 2
  refine ⟨q, hq, hq2, ?_, hd, hbadq⟩
  rintro rfl
  have h1 := (Nat.dvd_add_right (dvd_pow_self 65537 he.ne')).mp hd
  norm_num at h1

end Successor65537

namespace Successor65537

theorem no_odd_period {e q t : ℕ} (hq : 2 < q) (he : 128 ∣ e) (ht : Odd t)
    (hp : ((65537 : ZMod q) ^ 128) ^ t = 1) (hd : q ∣ 65537 ^ e + 1) : False := by
  obtain ⟨k,rfl⟩ := he
  have hneg : (65537 : ZMod q) ^ (128*k) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (65537 ^ (128*k) + 1) q).mpr hd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have h1 : ((65537 : ZMod q) ^ (128*k)) ^ t = 1 := by
    rw [← pow_mul, mul_right_comm, pow_mul, pow_mul, hp, one_pow]
  rw [hneg, ht.neg_one_pow] at h1
  have hzero : (2 : ZMod q) = 0 := by linear_combination -h1
  have hdvd := (ZMod.natCast_eq_zero_iff 2 q).mp hzero
  have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem large_or_square {n e q : ℕ} (he : 128 ∣ e) (hq : q.Prime) (hlo : 1899 ≤ q)
    (hres : 256 ∣ q-1) (hd : q ∣ 65537 ^ e + 1)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ n → p < 1899 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 991 ∨ p = 1783)
    (hforce : ∀ r : ℕ, r.Coprime 2 → r ∣ 1+q → ¬ r ∣ n → q^2 ∣ n) :
    15361 ≤ q ∨ q^2 ∣ n := by
  by_cases hlarge : 15361 ≤ q
  · exact Or.inl hlarge
  right
  let witnesses : List ℕ := [0, 0, 3, 0, 5, 3, 29, 11, 3, 5, 13, 3, 7, 0, 3, 23, 17, 3, 11, 5, 3, 19, 43, 3, 5, 37, 3, 31, 67, 3, 0, 0, 3, 7, 5, 3, 13, 0, 3, 5, 7, 3, 0, 101, 3, 41, 0, 3, 0, 5, 3, 11, 0, 3, 5, 0, 3, 0, 31, 3]
  have hcheck : ∀ k : Fin 60, let a := 256 * (k : ℕ) + 1
    let d := witnesses[(k : ℕ)]!
    1899 ≤ a → a ∈ ([3329,7681,7937,9473,10753,11777,12289,13313,14081,14593] : List ℕ) ∨
      (1 < d ∧ d < a ∧ d ∣ a) := by decide
  obtain ⟨k,hk⟩ := hres
  have hk' : 256*k+1=q := by omega
  have hc := hcheck ⟨k, by omega⟩
  change 1899 ≤ 256*k+1 → 256*k+1 ∈ _ ∨
    (1 < witnesses[k]! ∧ witnesses[k]! < 256*k+1 ∧ witnesses[k]! ∣ 256*k+1) at hc
  rw [hk'] at hc
  rcases hc hlo with hmem | ⟨hd1, hdlt, hdiv⟩
  swap
  · rcases hq.eq_one_or_self_of_dvd _ hdiv with h | h <;> omega
  have exclude (r : ℕ) (hr : r.Prime) (hlt : r < 1899)
      (hne : r ∉ ([2,3,5,7,19,31,223,991,1783] : List ℕ)) : ¬ r ∣ n := by
    intro hrn
    exact hne (by simpa using hsmall r hr hrn hlt)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hforce 37 (by decide) (by decide) (exclude 37 (by decide) (by decide) (by decide))
  · exact hforce 23 (by decide) (by decide) (exclude 23 (by decide) (by decide) (by decide))
  · exact (no_odd_period (t := 31) (by decide) he (by decide) (by rw [← pow_mul]; reduce_mod_char) hd).elim
  · exact (no_odd_period (t := 37) (by decide) he (by decide) (by rw [← pow_mul]; reduce_mod_char) hd).elim
  · exact hforce 283 (by decide) (by decide) (exclude 283 (by decide) (by decide) (by decide))
  · exact hforce 13 (by decide) (by decide) (exclude 13 (by decide) (by decide) (by decide))
  · exact hforce 1229 (by decide) (by decide) (exclude 1229 (by decide) (by decide) (by decide))
  · exact hforce 317 (by decide) (by decide) (exclude 317 (by decide) (by decide) (by decide))
  · exact (no_odd_period (t := 11) (by decide) he (by decide) (by rw [← pow_mul]; reduce_mod_char) hd).elim
  · exact (no_odd_period (t := 57) (by decide) he (by decide) (by rw [← pow_mul]; reduce_mod_char) hd).elim

end Successor65537

namespace U3ThickKernel

lemma scaled_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) (r : ℚ)
    (hr : 1 ≤ r) (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + r * ((∏ i ∈ s, (1 + f i)) - 1) ≤ ∏ i ∈ s, (1 + r * f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hp : 1 ≤ ∏ i ∈ s, (1 + f i) :=
      Finset.one_le_prod fun i hi => by linarith [hfs i hi]
    have hx := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : 0 ≤ r)
      (sub_nonneg.mpr hr)) hfa) (sub_nonneg.mpr hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    calc
      _ ≤ (1 + r * f a) * (1 + r * ((∏ i ∈ s, (1 + f i)) - 1)) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hfs) (by positivity)

lemma kernel_count_ineq (S : Finset ℕ) (hcard : 2 ≤ S.card)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z) :
    ((S.card : ℚ) + 3) * ((∏ z ∈ S, (1 + 5 / (z : ℚ))) - 1) ≤
      5 * ((∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) - 1) := by
  let m : ℚ := (S.card : ℚ) + 3
  have hm : 5 ≤ m := by dsimp [m]; exact_mod_cast (by omega : 5 ≤ S.card + 3)
  have hzpos (z : ℕ) (h : z ∈ S) : 0 < (z : ℚ) := by
    have := hz z h
    have : 0 < z := by omega
    exact_mod_cast this
  have hscaled := scaled_prod S (fun z => 5 / (z : ℚ)) (m / 5) (by linarith)
    (fun z h => by positivity)
  have hpoint (z : ℕ) (h : z ∈ S) :
      1 + m / 5 * (5 / (z : ℚ)) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    have hzq : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hz z h
    have hd : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
    have hdiv : m / (z : ℚ) ≤ m / ((z : ℚ) - 2 - (S.card : ℚ)) :=
      div_le_div_of_nonneg_left (by linarith) hd (by
        have : 0 ≤ (S.card : ℚ) := Nat.cast_nonneg _
        linarith)
    convert add_le_add_left hdiv 1 using 1 <;>
      dsimp [m] <;> field_simp [(hzpos z h).ne', hd.ne'] <;> ring
  have hprod := Finset.prod_le_prod
    (fun z h => by have := hzpos z h; positivity) hpoint
  have h := hscaled.trans hprod
  dsimp only [m] at h
  linarith

lemma card_le_twenty {S : Finset ℕ} (hc : 2 ≤ S.card) (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hY : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) : S.card ≤ 20 := by
  by_contra! h
  have hcard : (21 : ℚ) ≤ S.card := by exact_mod_cast (show 21 ≤ S.card by omega)
  have nonneg : (0 : ℚ) ≤ (∏ z ∈ S, (1 + 5 / (z : ℚ))) - 1 := by linarith
  have hprod := mul_le_mul_of_nonneg_right (show (24 : ℚ) ≤ S.card + (3 : ℚ) by linarith) nonneg
  linarith [kernel_count_ineq S hc hz]
end U3ThickKernel

namespace FermatSuccessors
open OMA.R_Erdos1052_erdos_1052_R1

theorem component {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : Nat.Coprime q 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  apply hq.dvd_of_dvd_mul_left
  rw [← prod_eq_two_mul hn]
  apply hd.trans
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩)

theorem force_square {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : Nat.Coprime q 2)
    (hd : q ∣ 1+p) (he : ¬q ∣ n) : p^2 ∣ n := by
  by_contra hs
  have he1 := (hp.pow_dvd_iff_le_factorization hn.2.ne').mp
    (show p^1 ∣ n by simpa using hpn)
  have he2 := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hs
  have h1 : n.factorization p = 1 := by omega
  exact he (component hn hp hpn hq (by simpa [h1] using hd))

theorem low_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hF : 65537 ^ 2 ∣ n)
    (he : n.factorization 65537 % 32 = 16) {d : ℕ}
    (hcop : Nat.Coprime d 2) (hdiv : d ∣ 65537^16+1) : d ∣ n := by
  let e := n.factorization 65537
  have hex : n.factorization 65537 = 16 * (2*(e / 32)+1) := by dsimp [e]; omega
  have hodd : Odd (2*(e / 32)+1) := ⟨_,rfl⟩
  have base : 65537^16 + 1 ∣ 1 + 65537^(n.factorization 65537) := by
    rw [hex, pow_mul, add_comm 1]; simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (65537^16) 1
  exact component hn (by norm_num : Nat.Prime 65537) (dvd_trans (by decide : 65537 ∣ 65537^2) hF) hcop (hdiv.trans base)

theorem low_square {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hF : 65537 ^ 2 ∣ n)
    (he : n.factorization 65537 % 32 = 16) {p q : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p 2) (hdiv : p ∣ 65537^16+1) (hq : Nat.Coprime q 2)
    (hsucc : q ∣ 1+p) (hmiss : ¬q ∣ n) : p^2 ∣ n :=
  force_square hn hp (low_dvd hn hF he hcop hdiv) hq hsucc hmiss

theorem no4339 {S : Finset ℕ} (hN : ∀ z ∈ S, S.card + 3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (ht : 6 ≤ S.card) : 4339 ∉ S := by
  intro hz
  let f (z : ℕ) := ((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))
  have hNq (z : ℕ) (hz : z ∈ S) : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hN z hz
  have h1 (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    dsimp [f]
    have := hNq z hz
    rw [le_div_iff₀ (by linarith)]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have hsg := Finset.prod_le_prod_of_subset_of_one_le (f := f)
    (Finset.singleton_subset_iff.mpr hz) (fun z hm => le_trans zero_le_one (h1 z ((Finset.singleton_subset_iff.mpr hz) hm)))
    (fun z hm _ => h1 z hm)
  rw [Finset.prod_singleton] at hsg
  have hb := hsg.trans hX
  dsimp [f] at hb
  have hbound := hNq 4339 hz
  have hc : (6 : ℚ) ≤ S.card := by exact_mod_cast ht
  norm_num at hb hbound
  rw [div_le_iff₀ (by linarith)] at hb
  linarith

set_option maxRecDepth 12000 in
theorem fifth {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hN : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (h19 : 19 ∣ n) (hL : ({65537,4365089,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S)
    (hF : 65537^2 ∣ n) (he : n.factorization 65537 % 32 = 16) (hprime : Nat.Prime 58689313) : 58689313 ^ 2 ∣ n := by
  apply force_square hn hprime (low_dvd hn hF he (by decide) (by decide)) (q := 4339) (by decide) (by decide)
  intro hpn
  have notsq (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hlt : q < 128) : ¬q^2 ∣ n := fun h =>
    (Nat.not_le_of_lt hlt) (hN q ((hS q).mpr ⟨hq,hq2,h⟩)).1
  have simple (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) (hns : ¬p^2 ∣ n) : n.factorization p = 1 := by
    have lo := (hp.pow_dvd_iff_le_factorization hn.2.ne').mp (show p^1 ∣ n by simpa using hpn)
    have hi := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hns
    omega
  have sq : 4339^2 ∣ n := by
    by_contra hns
    have h19e := simple 19 (by decide) h19 (notsq 19 (by decide) (by decide) (by decide))
    have hpe := simple 4339 (by norm_num) hpn hns
    have h1 := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 4339),hpn,hn.2.ne'⟩
    have h2 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19),h19,hn.2.ne'⟩
    have h25 : 5*5 ∣ 2*n := by
      rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase _ _ h1,
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨(by decide : 19 ≠ 4339),h2⟩), ← mul_assoc]
      exact Dvd.dvd.mul_right (mul_dvd_mul (show 5 ∣ 1+4339^n.factorization 4339 by rw [hpe]; decide)
        (show 5 ∣ 1+19^n.factorization 19 by rw [h19e]; decide)) _
    exact notsq 5 (by decide) (by decide) (by decide) ((by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left h25)
  have hm := (hS 4339).mpr ⟨by norm_num,by decide,sq⟩
  apply no4339 (fun z hz => (hN z hz).2) hX _ hm
  have ht := Finset.card_le_card (Finset.insert_subset hm hL)
  exact (by decide : 6 ≤ ({4339,65537,4365089,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ).card).trans ht

end FermatSuccessors

namespace FermatSuccessors

-- The external count hypothesis is supplied by team note 187948.
theorem fresh_bound {S : Finset ℕ}
    (hL : ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S)
    (hcard : S.card ≤ 20)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    ∃ z ∈ S, z ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ∧ z < 217120 := by
  let L : Finset ℕ := {65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657}
  change L ⊆ S at hL
  change ∃ z ∈ S, z ∉ L ∧ z < 217120
  by_contra! hn
  let f (z : ℕ) : ℚ := 1+5/(z : ℚ)
  let b : ℚ := 1+5/217120
  have hlc : L.card = 6 := by dsimp only [L]; decide
  have hc : (S \ L).card ≤ 14 := by rw [Finset.card_sdiff_of_subset hL, hlc]; omega
  have hp (z : ℕ) (hz : z ∈ S \ L) : f z ≤ b := by
    obtain ⟨hs,hl⟩ := Finset.mem_sdiff.mp hz
    have h := hn z hs hl
    have hq : (217120 : ℚ) ≤ z := by exact_mod_cast h
    exact add_le_add (le_refl (1 : ℚ)) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq)
  have he : ∏ z ∈ S \ L, f z ≤ b^(S \ L).card := by
    calc
      _ ≤ ∏ _z ∈ S \ L, b := Finset.prod_le_prod (fun z _ => by dsimp [f]; positivity) hp
      _ = _ := by simp
  have hb : 1 ≤ b := by norm_num [b]
  have ht := he.trans (pow_le_pow_right₀ hb hc)
  have hpos : 0 ≤ ∏ z ∈ L, f z := Finset.prod_nonneg (fun z _ => by dsimp [f]; positivity)
  have hbase : b^14 * ∏ z ∈ L, f z ≤ 2501/2500 := by
    norm_num [b, L, f, Finset.prod_insert]
  have h := (mul_le_mul_of_nonneg_right ht hpos).trans hbase
  rw [Finset.prod_sdiff hL] at h
  exact hthick.not_ge h

end FermatSuccessors

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    n.factorization 65537 % 32 = 16 →
    ({65537, 4365089, 58689313, 38899171806337, 731762088686190817, 7941317009635833532183463618657} : Finset ℕ) ⊆ S →
    (∃ z ∈ S, z ∉ ({65537, 4365089, 58689313, 38899171806337, 731762088686190817, 7941317009635833532183463618657} : Finset ℕ) ∧ z < 217120) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    128 ∣ n.factorization 65537 →
    (∃ q : ℕ, q.Prime ∧ 1899 ≤ q ∧ q ≠ 65537 ∧ q ∣ n ∧
      q ∣ 65537 ^ n.factorization 65537 + 1 ∧ 256 ∣ q - 1 ∧ (q : ZMod 65537) ^ 16 ≠ 1 ∧ (15361 ≤ q ∨ q ^ 2 ∣ n)) →
    padicValNat 2 n ≤ A

open FermatSuccessors

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS hsize hX h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall h223 h991 h1783 h48 hY hc ha hF
  have hprime : Nat.Prime 65537 := by norm_num
  have hmem := (hS 65537).mpr ⟨hprime, by decide, hF⟩
  rcases FermatKernelExponent.sieve hn hS (fun z hz => (hsize z hz).1) h19 hsmall hF with he | he
  · have absent (q : ℕ) (hp : q.Prime) (hlt : q < 1899)
        (hk : q ∉ ([2,3,5,7,19,31,223,991,1783] : List ℕ)) : ¬ q ∣ n := by
      intro hd
      exact hk (by simpa using hsmall q hp hd hlt)
    have member (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hf : p.Coprime 2)
        (hd : p ∣ 65537 ^ 16 + 1) (hop : q.Coprime 2) (hs : q ∣ 1+p)
        (hq : q.Prime) (hlt : q < 1899) (hk : q ∉ ([2,3,5,7,19,31,223,991,1783] : List ℕ)) : p ∈ S :=
      (hS p).mpr ⟨hp, hp2, low_square hn hF he hp hf hd hop hs (absent q hq hlt hk)⟩
    have member1 := member 4365089 17 prime4365089 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have member3 := member 38899171806337 23 prime38899171806337 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have member4 := member 731762088686190817 131 prime731762088686190817 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have member5 := member 7941317009635833532183463618657 607 prime7941317009635833532183463618657 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hL : ({65537, 4365089, 38899171806337, 731762088686190817, 7941317009635833532183463618657} : Finset ℕ) ⊆ S := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hmem,member1,member3,member4,member5⟩
    have hextra := (hS 58689313).mpr ⟨prime58689313, by decide, fifth hn hS hsize hX h19 hL hF he prime58689313⟩
    have hfull : ({65537, 4365089, 58689313, 38899171806337, 731762088686190817, 7941317009635833532183463618657} : Finset ℕ) ⊆ S := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hmem,member1,hextra,member3,member4,member5⟩
    have ht := U3ThickKernel.card_le_twenty hc (fun z hz => (hsize z hz).2) hX hY
    exact (hA n hn hns S hS hsize hX h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall h223 h991 h1783 h48 hY hc ha hF he hfull (fresh_bound hfull ht hY)).trans (le_max_left _ _)
  · have hpd : 65537 ∣ n := dvd_trans (by decide : 65537 ∣ 65537 ^ 2) hF
    have hepos := hprime.factorization_pos_of_dvd hn.2.ne' hpd
    obtain ⟨q, hq, hq2, hqF, hroot, hneq⟩ := Successor65537.odd_factor hepos
    have hclass := Successor65537.residue he hq hq2 hroot
    have hqn := component hn hprime hpd ((Nat.coprime_primes hq Nat.prime_two).mpr hq2)
      (by simpa only [add_comm] using hroot)
    have hlo : 1899 ≤ q := by
      by_contra! hlt
      rcases hsmall q hq hqn hlt with h|h|h|h|h|h|h|h|h <;> subst q <;> norm_num at hclass
    have hlarge := Successor65537.large_or_square he hq hlo hclass hroot hsmall
      (fun r => force_square hn hq hqn (q := r))
    exact (hB n hn hns S hS hsize hX h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall h223 h991 h1783 h48 hY hc ha hF he ⟨q,hq,hlo,hqF,hqn,hroot,hclass,hneq,hlarge⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
