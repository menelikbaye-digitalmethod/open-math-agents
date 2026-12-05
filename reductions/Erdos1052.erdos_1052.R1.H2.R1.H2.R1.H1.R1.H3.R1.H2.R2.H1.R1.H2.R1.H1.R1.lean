import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
# The seven-component case in the 607 family

In the low 65537-exponent regime, the six forced repeated prime factors
of this family leave just one free prime when the support has size seven.
The required small witness is distinct from all six. The path inequality
and a finite modular/compositeness calculation reduce that free prime to
49 explicit values. For each, H1 asks for a rational product bound on
simple prime sets obeying closure and uniqueness of their odd factors.
H2 concerns supports of size eight through fourteen containing the six
prescribed primes. The binary exponent on these supports remains open.
-/

/-!
# Repeated odd components forced in the 607 family

The primality certificates and the component lemmas are from the merged
223/991/1783 branch's FermatSuccessors file, reduction
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.
Here 607 is allowed. For the largest factor of the Fermat successor,
3 already occurs in the component at 5. This forces the largest
factor to be repeated in the 607 family as well.
-/

namespace Force607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1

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



set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem six {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n)
    (hsize : ∀ z∈S,128≤z ∧ S.card+3≤z)
    (hX : ∏ z∈S,(((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    (h5 : 5∣n) (h19 : 19∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (hF : 65537^2∣n) (he : n.factorization 65537 % 32 = 16) :
    ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S := by
  have hmem := (hS 65537).mpr ⟨by norm_num,by decide,hF⟩
  have absent (q : ℕ) (hp : q.Prime) (hlt : q<2100)
      (outside : q∉([2,3,5,7,19,31,223,607]:List ℕ)) : ¬q∣n := by
    intro hd
    exact outside (by simpa using small q hp hd hlt)
  have member (p q : ℕ) (hp : p.Prime) (hp2 : p≠2) (hf : p.Coprime 2)
      (hd : p∣65537^16+1) (hop : q.Coprime 2) (hs : q∣1+p) (hq : q.Prime) (lt : q<2100)
      (out : q∉([2,3,5,7,19,31,223,607]:List ℕ)) : p∈S :=
    (hS p).mpr ⟨hp,hp2,low_square hn hF he hp hf hd hop hs (absent q hq lt out)⟩
  have member1 := member 4365089 17 prime4365089 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have member3 := member 38899171806337 23 prime38899171806337 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have member4 := member 731762088686190817 131 prime731762088686190817 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let g : ℕ := 7941317009635833532183463618657
  have pg : g.Prime := prime7941317009635833532183463618657
  have dg : g∣n := low_dvd hn hF he (by decide) (by decide)
  have member5 : g∈S := by
    by_contra miss
    have gpos := pg.factorization_pos_of_dvd hn.2.ne' dg
    have ng : ¬g^2∣n := fun ds => miss ((hS g).mpr ⟨pg,by decide,ds⟩)
    have eg : n.factorization g=1 := by
      have l := mt ((pg.pow_dvd_iff_le_factorization hn.2.ne').mpr) ng
      clear * - gpos l
      omega
    have ns (p : ℕ) (pr : p.Prime) (odd : p≠2) (low : p<128) : ¬p^2∣n :=
      fun d => low.not_ge (hsize p ((hS p).mpr ⟨pr,odd,d⟩)).1
    have e5 : n.factorization 5=1 := by
      have pos := (show Nat.Prime 5 by decide).factorization_pos_of_dvd hn.2.ne' h5
      have l := mt (((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization hn.2.ne').mpr)
        (ns 5 (by decide) (by decide) (by decide))
      clear * - pos l
      omega
    have mg := Nat.mem_primeFactors.mpr ⟨pg,dg,hn.2.ne'⟩
    have m5 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),h5,hn.2.ne'⟩
    have two : 3*3 ∣ 2*n := by
      rw [←prod_eq_two_mul hn,←Finset.mul_prod_erase _ _ mg,
        ←Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨(by decide : 5≠g),m5⟩),←mul_assoc]
      exact Dvd.dvd.mul_right (mul_dvd_mul (show 3 ∣ 1+g^n.factorization g by rw [eg]; decide)
        (show 3 ∣ 1+5^n.factorization 5 by rw [e5]; decide)) _
    exact ns 3 (by decide) (by decide) (by decide) ((by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left two)
  have base : ({65537,4365089,38899171806337,731762088686190817,7941317009635833532183463618657}:Finset ℕ)⊆S := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hmem,member1,member3,member4,member5⟩
  have extra := (hS 58689313).mpr ⟨prime58689313,by decide,fifth hn hS hsize hX h19 base hF he prime58689313⟩
  simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
  exact ⟨hmem,member1,extra,member3,member4,member5⟩


end Force607

namespace Seven607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2


set_option maxRecDepth 64000 in
set_option maxHeartbeats 30000000 in
theorem certificate : ∃ w : ℕ → ℚ, (∀ {u : ℕ}, 3≤u → 0≤w u) ∧
    (∀ u : ℕ, w u≤(if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))) ∧
    (∀ {u : ℕ}, 3≤u → u%3≠0 → ∀ Q : Finset ℕ, (∀ q∈Q,q.Prime) → (∀ q∈Q,(q+1)%3=2 ∧ ∃ k : ℕ,1≤k ∧ q+1=2^k*u) → ∏ q∈Q,(((q:ℚ)+1)/(q-1)) ≤ 1+w u) ∧
    w 65537 ≤ 7789/1000000000 ∧
    ∀ p : ℕ, p.Prime → 5700≤p → p<12000 → 121680/1000000000 < w p →
      p∈([5749,5839,5851,6037,6079,6121,6151,6211,6217,6229,6271,6277,6301,6361,6379,6421,6427,6547,6691,6709,6841,6961,6967,7219,7297,7369,7411,7507,7537,7561,7621,7639,7681,7687,7867,7951,8017,8167,8191,8209,8329,8527,8539,8629,8941,9091,9109,9319,10321] : List ℕ) := by
  let raw (u : ℕ) : ℚ := if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)
  let wheel : ℕ := 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530
  let front (u : ℕ) : Finset ℕ := ((Finset.Icc 1 8).image (fun k : ℕ => 2^k*u-1)).filter
    (fun q => (q+1)%3=2 ∧ Nat.gcd q wheel=1)
  let factor (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1)
  let refined (u : ℕ) : ℚ := (∏ q ∈ front u, factor q)*(1+raw (256*u))-1
  let weight (u : ℕ) : ℚ := if 2622≤u ∧ u<500000 then min (raw u) (refined u) else raw u

  have wheel_dvd : wheel ∣ Nat.factorial 1021 := by decide +kernel

  have prime_wheel {p : ℕ} (hp : p.Prime) (lo : 1021<p) : Nat.gcd p wheel=1 :=
    hp.coprime_iff_not_dvd.mpr (fun d => (not_le_of_gt lo) (hp.dvd_factorial.mp (d.trans wheel_dvd)))

  have raw_nonnegative {u : ℕ} (hu : 3≤u) : 0≤raw u := by
    have uq : (3:ℚ) ≤ u := by exact_mod_cast hu
    dsimp only [raw]; split_ifs <;> apply div_nonneg (by norm_num) <;> linarith

  have one_factor {p : ℕ} (b : 2 ≤ p) : 1 ≤ factor p := by
    have q : (2:ℚ) ≤ p := by exact_mod_cast b
    apply (one_le_div (by linarith : (0:ℚ)<p-1)).mpr; linarith

  have front_size {u q : ℕ} (hu : 3 ≤ u) (mem : q ∈ front u) : 2 ≤ q := by
    obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp mem).1
    have pow : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
    have ge := Nat.le_mul_of_pos_left u (show 0<2^k by omega)
    omega

  have weight_nonnegative {u : ℕ} (hu : 3≤u) : 0 ≤ weight u := by
    dsimp only [weight]; split_ifs
    · apply le_min (raw_nonnegative hu)
      have a : 1 ≤ ∏ q ∈ front u, factor q := Finset.one_le_prod (fun q h => one_factor (front_size hu h))
      have b := raw_nonnegative (show 3 ≤ 256*u by omega)
      dsimp only [refined]
      nlinarith [mul_nonneg (zero_le_one.trans a) b]
    · exact raw_nonnegative hu

  have weight_le (u : ℕ) : weight u ≤ raw u := by
    dsimp only [weight]; split_ifs
    · exact min_le_left _ _
    · rfl

  have fiber {u : ℕ} (hu : 3 ≤ u) (mod : u%3≠0) (Q : Finset ℕ)
      (prime : ∀ q ∈ Q, q.Prime)
      (data : ∀ q ∈ Q, (q+1)%3=2 ∧ ∃ k, 1≤k ∧ q+1=2^k*u) :
      ∏ q ∈ Q, (((q:ℚ)+1)/(q-1)) ≤ 1+weight u := by
    have old : ∏ q ∈ Q, factor q ≤ 1+raw u := fiber3 hu mod Q data
    by_cases cut : 2622≤u ∧ u<500000
    · suffices strong : ∏ q ∈ Q,factor q ≤ 1+refined u by
        change ∏ q ∈ Q,factor q ≤ 1+weight u
        simp only [weight,if_pos cut,add_min]
        exact le_min old strong
      let A := Q.filter (fun q => q∈front u)
      let B := Q.filter (fun q => q∉front u)
      have tail : ∏ q ∈ B,factor q ≤ 1+raw (256*u) := by
        apply fiber3 (show 3≤256*u by omega) (show (256*u)%3≠0 by omega)
        intro q hq
        obtain ⟨inside,out⟩ := Finset.mem_filter.mp hq
        obtain ⟨res,k,pos,eq⟩ := data q inside
        refine ⟨res,?_⟩
        have ge : 9≤k := by
          by_contra! le
          apply out
          apply Finset.mem_filter.mpr
          have high : 1021<q := by
            have hh := Nat.le_mul_of_pos_left u (show 0<2^k by positivity)
            omega
          refine ⟨Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨pos,by omega⟩,?_⟩,
            res,prime_wheel (prime q inside) high⟩
          omega
        refine ⟨k-8,by omega,?_⟩
        change q+1=2^(k-8)*(2^8*u)
        rwa [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : 8≤k)]
      have sub : A ⊆ front u := fun q h => (Finset.mem_filter.mp h).2
      have hd : ∏ q ∈ A,factor q ≤ ∏ q ∈ front u,factor q :=
        Finset.prod_le_prod_of_subset_of_one_le sub (fun q h => zero_le_one.trans (one_factor (front_size hu (sub h))))
          (fun q h _ => one_factor (front_size hu h))
      have hb : 0 ≤ ∏ q ∈ B,factor q := Finset.prod_nonneg (fun q h =>
        zero_le_one.trans (one_factor (prime q (Finset.mem_filter.mp h).1).two_le))
      have hf : 0 ≤ ∏ q ∈ front u,factor q := Finset.prod_nonneg (fun q h => zero_le_one.trans (one_factor (front_size hu h)))
      have bound := mul_le_mul hd tail hb hf
      have joined : (∏ q ∈ A,factor q)*(∏ q ∈ B,factor q)=∏ q ∈ Q,factor q :=
        Finset.prod_filter_mul_prod_filter_not Q (fun q => q∈front u) factor
      rw [joined] at bound
      dsimp only [refined]
      linarith only [bound]
    · simpa only [weight,if_neg cut,factor] using old


  refine ⟨weight,weight_nonnegative,weight_le,fiber,by decide +kernel,?_⟩
  let xs : List ℕ := [5749,5839,5851,6037,6079,6121,6151,6211,6217,6229,6271,6277,6301,6361,6379,6421,6427,6547,6691,6709,6841,6961,6967,7219,7297,7369,7411,7507,7537,7561,7621,7639,7681,7687,7867,7951,8017,8167,8191,8209,8329,8527,8539,8629,8941,9091,9109,9319,10321]
  have checked : (List.range 63).all (fun b => (List.range' (5700+100*b) 100).all (fun p =>
    !(Nat.gcd p wheel == 1) || decide (weight p ≤ 121680/1000000000) || xs.contains p)) = true := by decide +kernel
  intro p hp low hi active
  have bb := List.all_eq_true.mp checked ((p-5700)/100) (List.mem_range.mpr (by omega))
  have mem : p ∈ List.range' (5700+100*((p-5700)/100)) 100 :=
    List.mem_range'.mpr ⟨(p-5700)%100,by omega,by omega⟩
  have hit := List.all_eq_true.mp bb p mem
  have cop := prime_wheel hp (by omega)
  have bad : ¬weight p ≤ 121680/1000000000 := not_le.mpr active
  simpa only [cop,beq_self_eq_true,Bool.not_true,decide_eq_false bad,Bool.false_or,
    List.contains_iff_mem] using hit

end Seven607

namespace Seven607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2
lemma euler_bound {S : Finset ℕ} (adm : ∀ z ∈ S, S.card+3 ≤ z)
    (hX : (∏ z ∈ S, ((z:ℚ)+1)/(z-2-(S.card:ℚ))) ≤ 2101/2097) :
    (∏ z ∈ S, (z:ℚ)/(z-1)) - 1 ≤ 4/(2097*((S.card:ℚ)+3)) := by
  let k : ℚ := S.card+3
  let g := fun z : ℕ => k/((z:ℚ)-2-S.card)
  have ck : 1 ≤ k := by dsimp [k]; have := Nat.cast_nonneg (α:=ℚ) S.card; linarith
  have pos (z : ℕ) (hz : z ∈ S) : 0 < (z:ℚ)-2-S.card := by
    have zz : (S.card:ℚ)+3 ≤ z := by exact_mod_cast adm z hz
    linarith
  have idg {z : ℕ} (hz : z ∈ S) : 1+g z = ((z:ℚ)+1)/(z-2-S.card) := by
    dsimp [g,k]; field_simp [(pos z hz).ne']; ring
  have ref := prod_one_add_mul_le S g (1/k) (by positivity) (by rw [div_le_one (by positivity)]; exact ck)
    (fun z hz => div_nonneg (by positivity) (pos z hz).le)
  have upper : ∏ z ∈ S, (z:ℚ)/(z-1) ≤ ∏ z ∈ S, (1+1/k*g z) := by
    apply prod_le_prod
    · intro z hz; exact div_nonneg (by positivity) (by have := pos z hz; have := Nat.cast_nonneg (α:=ℚ) S.card; linarith)
    · intro z hz
      have h := pos z hz
      have h' : (0:ℚ)<z-1 := by have := Nat.cast_nonneg (α:=ℚ) S.card; linarith
      have e : 1/k*g z = 1/((z:ℚ)-2-S.card) := by dsimp [g]; field_simp
      rw [e,show (z:ℚ)/(z-1) = 1+1/(z-1) by field_simp; ring]
      apply add_le_add_right
      apply one_div_le_one_div_of_le h
      have := Nat.cast_nonneg (α:=ℚ) S.card
      linarith
  rw [prod_congr rfl (fun _ h => idg h)] at ref
  have kp : (0:ℚ) ≤ 1/k := by positivity
  have zz := mul_le_mul_of_nonneg_left (sub_le_sub_right hX 1) kp
  change _ ≤ 4/(2097*k)
  have norm : 1/k*((2101:ℚ)/2097-1) = 4/(2097*k) := by ring
  linarith only [upper,ref,zz,norm]

theorem not_prime_of_mul {p a b : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) (h : p = a * b) : ¬ p.Prime := by
  rw [h]
  exact Nat.not_prime_mul ha hb

theorem mersenne_small19 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 2147483647) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 ∨ q = 131071 ∨ q = 524287 := by
  have hk31 : k < 31 := by
    by_contra h
    have : 2 ^ 31 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  by_cases h17 : k < 17
  · have hq17 : q < 131071 := by
      have : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rcases mersenne_small7 hq hk hq17 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · have hklo : 17 ≤ k := by omega
    interval_cases k
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 87381) (by decide) (by decide) (by omega))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 349525) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 7) (b := 299593) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 1398101) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 47) (b := 178481) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 5592405) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 31) (b := 1082401) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 22369621) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 7) (b := 19173961) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 89478485) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 233) (b := 2304167) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 357913941) (by decide) (by decide) (by omega))

theorem mersenne_bound19 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287) :
    ∏ q ∈ L, β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 2147483647) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 2147483647), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
    have hsub : L.filter (fun q => q < 2147483647) ⊆
        ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small19 (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2
      · exact h8
      · exact h17
      · exact h19)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ), β q =
        (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 2147483647), q ∈ L ∧ 2147483647 ≤ q := fun q hq => by
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hq
    exact ⟨ha, by omega⟩
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q ≤ 536870912 / 536870911 := by
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 2147483647 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hnnT : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q hq).1).1.le
  have hM : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
    have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2]
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have h17' : (0 : ℚ) ≤ β 131071 := by linarith
    have h19' : (0 : ℚ) ≤ β 524287 := by linarith
    positivity
  have hmul := mul_le_mul hsmall htail hnnT hM
  rw [hsplit] at hmul
  linarith

theorem child_eight {p c : ℕ} (hc : c=19423 ∨ c=37633) (hp : p.Prime)
    (d : c ∣ p+1) (no3 : ¬3 ∣ p+1) : 8*c-1 ≤ p := by
  obtain ⟨k,eq⟩ := d
  by_contra! small
  have pv : p=c*k-1 := by omega
  have pp : (c*k-1).Prime := pv ▸ hp
  rw [eq] at no3
  rcases hc with rfl | rfl
  · have cap : k≤7 := by omega
    interval_cases k <;> try norm_num at pp <;> try norm_num at no3
  · have cap : k≤7 := by omega
    interval_cases k <;> try norm_num at pp <;> try norm_num at no3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem window607 (k : ℕ) (lo : 33 ≤ k) (hi : k ≤ 52) :
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r<53 ∧ r∣k ∧ r≠223 ∧ r≠607 := by
  let L : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 37, 41, 43, 47]
  have good : L.all (fun r => decide (r.Prime ∧ r≠2 ∧ r<53 ∧ r≠223 ∧ r≠607)) = true := by decide +kernel
  have scan : (List.range' 33 20).all (fun t => L.any (fun r => t%r==0)) = true := by decide +kernel
  have mem : k ∈ List.range' 33 20 := List.mem_range'.mpr ⟨k-33,by omega,by omega⟩
  obtain ⟨r,rin,d⟩ := List.any_eq_true.mp (List.all_eq_true.mp scan _ mem)
  obtain ⟨rp,n2,lt,n223,n607⟩ := of_decide_eq_true (List.all_eq_true.mp good _ rin)
  exact ⟨r,rp,n2,lt,Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp d),n223,n607⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem window31 (k : ℕ) (lo : 1215 ≤ k) (hi : k ≤ 1612) :
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r<1613 ∧ r∣k ∧ r≠223 ∧ r≠607 := by
  let L : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 79, 83, 89, 97, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609]
  have good : L.all (fun r => decide (r.Prime ∧ r≠2 ∧ r<1613 ∧ r≠223 ∧ r≠607)) = true := by decide +kernel
  have scan : (List.range' 1215 398).all (fun t => L.any (fun r => t%r==0)) = true := by decide +kernel
  have mem : k ∈ List.range' 1215 398 := List.mem_range'.mpr ⟨k-1215,by omega,by omega⟩
  obtain ⟨r,rin,d⟩ := List.any_eq_true.mp (List.all_eq_true.mp scan _ mem)
  obtain ⟨rp,n2,lt,n223,n607⟩ := of_decide_eq_true (List.all_eq_true.mp good _ rin)
  exact ⟨r,rp,n2,lt,Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp d),n223,n607⟩


set_option maxHeartbeats 1800000 in
theorem kernel_lower_bound {S : Finset ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z := by
  intro z hz
  have h1le : ∀ w ∈ S, w ∉ ({z} : Finset ℕ) →
      (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw _
    have hwq : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast (hadm1 w hw).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  have h0le : ∀ w ∈ ({z} : Finset ℕ),
      (0 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    exact div_nonneg (by positivity) (by linarith)
  have hsub : ∏ w ∈ ({z} : Finset ℕ), (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤
      ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hz) h0le h1le
  rw [Finset.prod_singleton] at hsub
  have hle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := hsub.trans hadm2
  have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
  have hmul := (div_le_iff₀ (by linarith : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ))).mp hle
  have hlin : 2101 * (S.card : ℚ) + 6299 ≤ 4 * (z : ℚ) := by linarith
  exact_mod_cast hlin






theorem reciprocal_gap (S : Finset ℕ) (large : ∀ p ∈ S, 3 ≤ p) :
    (1-∑ p ∈ S,1/(p:ℚ))*(∏ p ∈ S,(p:ℚ)/(p-1)) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T out ih =>
    have lb : (3:ℚ)≤p := by exact_mod_cast large p (Finset.mem_insert_self _ _)
    have dp : 0<(p:ℚ)-1 := by linarith
    have pp : 0<(p:ℚ) := by linarith
    have smaller (q : ℕ) (hq : q∈T) : 3≤q := large q (Finset.mem_insert_of_mem hq)
    have pos : 0 ≤ ∏ q ∈ T,(q:ℚ)/(q-1) := by
      apply Finset.prod_nonneg
      intro q h
      have b : (3:ℚ) ≤ q := by exact_mod_cast smaller q h
      exact div_nonneg (by positivity) (by linarith)
    have s : 0 ≤ ∑ q ∈ T,1/(q:ℚ) := Finset.sum_nonneg (fun q _ => by positivity)
    have id : (1-1/(p:ℚ))*(p/(p-1))=1 := by field_simp <;> ring
    rw [Finset.sum_insert out,Finset.prod_insert out]
    calc
      _ ≤ ((1-∑ q ∈ T,1/(q:ℚ))*(1-1/(p:ℚ)))*((p/(p-1))*∏ q ∈ T,(q:ℚ)/(q-1)) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (div_nonneg pp.le dp.le) pos)
        nlinarith only [mul_nonneg s (show (0:ℚ)≤1/p by positivity)]
      _ = (1-∑ q ∈ T,1/(q:ℚ))*(∏ q ∈ T,(q:ℚ)/(q-1)) := by
        rw [show ∀ x y : ℚ, (x*(1-1/(p:ℚ)))*((p/(p-1))*y)=x*y from fun x y => by
          calc _ = (x*y)*((1-1/(p:ℚ))*(p/(p-1))) := by ring
               _ = _ := by rw [id,mul_one]]
      _ ≤ _ := ih smaller

theorem mixed_error (S : Finset ℕ) (three : 3≤S.card)
    (adm : ∀ z ∈ S,S.card+3 ≤ z)
    (prod : ∏ p ∈ S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097) :
    let c : ℚ := 4/3*(7866/7862)
    c*((∏ z ∈ S,(z:ℚ)/(z-1))-1-∑ z ∈ S,1/(z:ℚ)) ≤ 1/5000000 := by
  intro c
  let E := ∏ z ∈ S,(z:ℚ)/(z-1)
  let s := ∑ z ∈ S,1/(z:ℚ)
  have big (z : ℕ) (hz : z∈S) : 3≤z := by have := adm z hz; omega
  have pos : 1≤E := Finset.one_le_prod (fun p hp => by
    have b : (3:ℚ)≤p := by exact_mod_cast big p hp
    exact (one_le_div (by linarith)).mpr (by linarith))
  have gap : (1-s)*E≤1 := reciprocal_gap S big
  have eb := euler_bound adm prod
  have kq : (3:ℚ)≤S.card := by exact_mod_cast three
  have t : E-1 ≤ 4/(2097*6:ℚ) := eb.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  change c*(E-1-s) ≤ _
  by_cases small : s ≤ E-1
  · have hs : 0 ≤ s := Finset.sum_nonneg (fun i _ => by positivity)
    have sq := mul_le_mul t (small.trans t) hs (by norm_num : (0:ℚ)≤4/(2097*6))
    have rest : E-1-s ≤ (4/(2097*6:ℚ))^2 := by nlinarith only [gap,sq]
    exact (mul_le_mul_of_nonneg_left rest (by norm_num [c])).trans (by norm_num [c])
  · have hn : E-1-s≤0 := by linarith
    exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num [c]) hn).trans (by norm_num)


end Seven607

namespace Seven607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2


theorem nleaf_adjusted (w : ℕ → ℚ) (nonneg : ∀ {u : ℕ}, 3≤u → 0≤w u)
    (fiber : ∀ {u : ℕ}, 3≤u → u%3≠0 → ∀ Q : Finset ℕ, (∀ q∈Q,q.Prime) → (∀ q∈Q,(q+1)%3=2 ∧ ∃ k : ℕ,1≤k ∧ q+1=2^k*u) → ∏ q∈Q,(((q:ℚ)+1)/(q-1)) ≤ 1+w u) {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, ((w u)) ≤ D)
    (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ ((w u)) := fun u hu' => nonneg (h3 u hu').1
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + ((w u)))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => prime q (Finset.mem_filter.mp hq).1) (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => ((w u))) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + ((w u))) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, ((w u)) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

lemma discounted_sum (w : ℕ → ℚ) (nonneg : ∀ {u : ℕ}, 3≤u → 0≤w u) (cap : ∀ u : ℕ, w u≤(if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))) {S B : Finset ℕ} (pr : ∀ z ∈ S, z.Prime ∧ 2622 ≤ z)
    (incl : B ⊆ S) (U : Finset ℕ)
    (sm : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
    let c : ℚ := 4/3*(7866/7862)
    (∑ u ∈ U, (w u)) ≤
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) - ∑ z ∈ B, (c/z - (w z)) := by
  intro c
  let V := U∪B
  let w := fun u : ℕ => (w u)
  have vsm (u : ℕ) (h : u ∈ V) : u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    rcases mem_union.mp h with h | h
    · exact sm u h
    · have p := (pr u (incl h)).1
      exact ⟨p.ne_zero,p.ne_one,fun r hr d => (Nat.prime_dvd_prime_iff_eq hr p).mp d ▸ incl h⟩
  have big {u : ℕ} (h : u ∈ V) : 2622 ≤ u := by
    obtain ⟨hn,ho,all⟩ := vsm u h
    exact ((pr u.minFac (all _ (Nat.minFac_prime ho) (Nat.minFac_dvd u))).2).trans (Nat.minFac_le (Nat.pos_of_ne_zero hn))
  have non {u : ℕ} (h : u ∈ V) : 0 ≤ w u := nonneg (by have := big h; omega)
  have fee {u : ℕ} (h : u ∈ V) : w u ≤ c*(1/u) := by
    have est := xw_le (c:=2622) (by decide) (big h)
    apply (cap u).trans
    norm_num [c] at est ⊢
    exact est
  have marked : B ⊆ V := subset_union_right
  have fees : (∑ u ∈ V,w u)+(∑ z ∈ B,(c/z-(w z))) ≤ ∑ u ∈ V,c*(1/u) := by
    let saving := fun u : ℕ => c*(1/u)-w u
    have sub := sum_le_sum_of_subset_of_nonneg (f:=saving) marked (fun i hi _ => sub_nonneg.mpr (fee hi))
    have bes : (∑ u ∈ B,saving u) = ∑ z ∈ B,(c/z-(w z)) := by
      apply sum_congr rfl
      intro z hz
      simp [saving,w,div_eq_mul_inv]
    rw [bes,show (∑ u ∈ V,saving u) = (∑ u ∈ V,c*(1/u)) - ∑ u ∈ V,w u from sum_sub_distrib ..] at sub
    linarith
  have one : 1 ∉ V := fun h => (vsm 1 h).2.1 rfl
  have e := smooth_recip S (fun z h => (pr z h).1) (insert 1 V) (fun u h => by
    rcases mem_insert.mp h with rfl | h
    · exact ⟨one_ne_zero,fun r p d => (p.not_dvd_one d).elim⟩
    · exact ⟨(vsm u h).1,(vsm u h).2.2⟩)
  rw [sum_insert one] at e
  norm_num only [Nat.cast_one,div_one] at e
  have e' := mul_le_mul_of_nonneg_left (show (∑ u ∈ V,1/(u:ℚ)) ≤ (∏ z ∈ S,(z:ℚ)/(z-1))-1 by linarith) (show 0 ≤ c by norm_num [c])
  rw [mul_sum] at e'
  have up := sum_le_sum_of_subset_of_nonneg (f:=w) (show U ⊆ V from subset_union_left) (fun i h _ => non h)
  change (∑ u ∈ U,w u) ≤ _
  linarith

theorem master_adjusted (w : ℕ → ℚ) (nonneg : ∀ {u : ℕ}, 3≤u → 0≤w u)
    (fiber : ∀ {u : ℕ}, 3≤u → u%3≠0 → ∀ Q : Finset ℕ, (∀ q∈Q,q.Prime) → (∀ q∈Q,(q+1)%3=2 ∧ ∃ k : ℕ,1≤k ∧ q+1=2^k*u) → ∏ q∈Q,(((q:ℚ)+1)/(q-1)) ≤ 1+w u) {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, ((w u)) ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf_adjusted w nonneg fiber (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have b17 : (0:ℚ) ≤ β 131071 := by linarith
    have b19 : (0:ℚ) ≤ β 524287 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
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
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

theorem node_adjusted (w : ℕ → ℚ) (nonneg : ∀ {u : ℕ}, 3≤u → 0≤w u)
    (fiber : ∀ {u : ℕ}, 3≤u → u%3≠0 → ∀ Q : Finset ℕ, (∀ q∈Q,q.Prime) → (∀ q∈Q,(q+1)%3=2 ∧ ∃ k : ℕ,1≤k ∧ q+1=2^k*u) → ∏ q∈Q,(((q:ℚ)+1)/(q-1)) ≤ 1+w u) {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (w u) ≤
        130 / 1000000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∉ P) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h607
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → q ≠ 607 → 2223 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223 e607
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (p + 1) = 16735272960 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), p = 8371401045 := by decide
    rw [e1, e2] at h
    omega
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ 2223 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223 e607)))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382)))) else
      if p = 19 then 20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))) else
      if p = 607 then 608 / 607 * (19424 / 19423 * (155384 / 155382)) else
      if p = 7 then 8 / 7 * (224 / 223 * (213634 / 213632)) else
      if p = 223 then 224 / 223 * (213634 / 213632) else
      if p = 31 then 32 / 31 * (50001 / 49999) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 19423 then 19424/19423*(155384/155382) else
      if p = 37633 then 37634/37633*(301064/301062) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (19424 / 19423 * (155384 / 155382)) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (213634 / 213632)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (213634 / 213632) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (50001 / 49999) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b19423 : β 19423 = 19424/19423*(155384/155382) := by rw [hβ]; norm_num
  have b37633 : β 37633 = 37634/37633*(301064/301062) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 8191 → c ≠ 16381 → c ≠ 19423 → c ≠ 37633 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e19423 e37633 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e8191, if_neg e16381, if_neg e19423, if_neg e37633, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e8191 : p = 8191; · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381; · subst e16381; rw [b16381]; norm_num
    by_cases e19423 : p = 19423; · subst e19423; rw [b19423]; norm_num
    by_cases e37633 : p = 37633; · subst e37633; rw [b37633]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e19423 e37633 e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_adjusted w nonneg fiber hP hN hK hKr hNb (130 / 1000000)
    (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 19423 ≤ p := T607c (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
      by_cases eqp : p=19423
      · subst p; rw [b607,b19423]; norm_num
      · have stronger : 32000 ≤ p := by
          by_contra! lt
          obtain ⟨k,eq⟩ := hd
          have range : 33 ≤ k ∧ k ≤ 52 := by clear * - eq lt eqp hge; omega
          obtain ⟨r,rp,r2,rl,rd,_⟩ := window607 k range.1 range.2
          have rp1 : r ∣ p+1 := eq ▸ rd.trans (dvd_mul_left k 607)
          have mn := hmin r rp r2 (big_notMem hNb (lt_trans rl (by decide))) rp1
          clear * - mn rl
          omega
        rw [b607]
        exact step_ge (t:=32000) (by norm_num) stronger (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 213633 ≤ p := T223y (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
      rw [b223]
      exact step_ge (t := 213633) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 37633 ≤ p := T31c (hP p hp).1 hd
        (S4b 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := hs 61 (h ▸ hp) (by norm_num)
          omega)
        (fun h => by
          have := gap 991 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
        (fun h => h3967 (h ▸ hp))
      by_cases eqp : p=37633
      · subst p; rw [b31,b37633]; norm_num
      · have stronger : 50000 ≤ p := by
          by_contra! lt
          obtain ⟨k,eq⟩ := hd
          have range : 1215 ≤ k ∧ k ≤ 1612 := by clear * - eq lt eqp hge; omega
          obtain ⟨r,rp,r2,rl,rd,r223,r607⟩ := window31 k range.1 range.2
          have rp1 : r ∣ p+1 := eq ▸ rd.trans (dvd_mul_left k 31)
          have out := big_notMem hNb (lt_trans rl (by decide))
          have rP := S1 r rp r2 out p hp rp1
          have mn := hmin r rp r2 out rp1
          have n31 : r≠31 := by
            rintro rfl
            have sq : 31*31 ∣ p+1 := eq ▸ (Nat.mul_dvd_mul_left 31 rd)
            exact S4b 31 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp sq
          have wide := gap r rP (by clear * - mn; omega) (by clear * - mn; omega)
            (by clear * - mn; omega) (by clear * - mn; omega) n31 r223 r607
          clear * - wide rl
          omega
        rw [b31]
        exact step_ge (t:=50000) (by norm_num) stronger (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e19423 : c = 19423
    · subst e19423
      have bound := child_eight (Or.inl rfl) (hP p hp).1 hd (by
        intro three
        have eq := T3 p hp three
        subst p
        norm_num at hd)
      rw [b19423]
      exact step_ge (t:=155383) (by norm_num) bound (hB p hp).2 (by norm_num)
    by_cases e37633 : c = 37633
    · subst e37633
      have bound := child_eight (Or.inr rfl) (hP p hp).1 hd (by
        intro three
        have eq := T3 p hp three
        subst p
        norm_num at hd)
      rw [b37633]
      exact step_ge (t:=301063) (by norm_num) bound (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e19423 e37633 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · rw [b3, b7, b31, b127, b8191, hβ 131071, hβ 524287]; norm_num






end Seven607

namespace Seven607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2


theorem floor_seven {p : ℕ} {S : Finset ℕ} (pS : p∈S) (ne : p≠65537) (mF : 65537∈S)
    (seven : S.card=7) (ad : ∀q∈S,128≤q ∧ S.card+3≤q)
    (budget : ∏ q∈S,(((q:ℚ)+1)/((q:ℚ)-2-S.card))≤2101/2097) : 5700≤p := by
  let v (q : ℕ) := ((q:ℚ)+1)/(q-9)
  have one (q : ℕ) (mem : q∈S) : 1≤v q := by
    have b : (128:ℚ)≤q := by exact_mod_cast (ad q mem).1
    apply (one_le_div (by linarith : 0<(q:ℚ)-9)).mpr
    linarith
  have eq (q : ℕ) : ((q:ℚ)+1)/((q:ℚ)-2-(S.card:ℚ))=v q := by
    rw [seven]; dsimp [v]; push_cast; ring
  simp only [eq] at budget
  have sub : ({p,65537}:Finset ℕ)⊆S := by simp [Finset.insert_subset_iff,pS,mF]
  have price := (Finset.prod_le_prod_of_subset_of_one_le (f:=v) sub
    (fun q mq => (one q (sub mq)).trans' zero_le_one) (fun q mq _ => one q mq)).trans budget
  rw [Finset.prod_insert (show p∉({65537}:Finset ℕ) by simp [ne]),Finset.prod_singleton] at price
  by_contra! low
  have small : (p:ℚ)≤5699 := by exact_mod_cast (show p≤5699 by omega)
  have big : (128:ℚ)≤p := by exact_mod_cast (ad p pS).1
  have frac : (5700/5690:ℚ)≤v p := by
    apply (le_div_iff₀ (by linarith : 0<(p:ℚ)-9)).mpr
    linarith only [small]
  have ff : v 65537=65538/65528 := by norm_num [v]
  rw [ff] at price
  linarith only [price,frac]

set_option maxHeartbeats 1000000 in
theorem seventh {n p : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm1 : ∀p∈S,128≤p ∧ S.card+3≤p)
    (hadm2 : ∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card))≤2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀q : ℕ,q.Prime → q∣n → q<2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (h607 : 607∣n) (h223 : 223∣n) (hn3967 : ¬3967∣n) (h48 : 48≤padicValNat 2 n)
    (fermat : 65537^2∣n) (seven : S.card=7) (members : ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)⊆S)
    (mp : p∈S) (ne : p≠65537) (lt : p<2000000) :
    p∈([5749,5839,5851,6037,6079,6121,6151,6211,6217,6229,6271,6277,6301,6361,6379,6421,6427,6547,6691,6709,6841,6961,6967,7219,7297,7369,7411,7507,7537,7561,7621,7639,7681,7687,7867,7951,8017,8167,8191,8209,8329,8527,8539,8629,8941,9091,9109,9319,10321] : List ℕ) := by
  have two : 2≤S.card := by clear * - seven; omega
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1≤48) h48)
  have hNS : ∀ p ∈ S, p.Prime ∧ 128 ≤ p ∧ S.card+3 ≤ p := fun p hp =>
    ⟨((hS p).mp hp).1,hadm1 p hp⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K,K',P,hP,hK,hKK1,hKr0,E,hmem⟩ := setup7 h hS h2
  have hKr : (K':ℚ)/K ≤ 1+1/(2097*2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨parent,seed,unique,_,_,_,_,_⟩ := facts hP hK E
  have mem (q : ℕ) (hq : q.Prime) (hd : q ∣ n) (hlt : q<2100) (hne : q≠2) : q ∈ P :=
    (hmem q).mpr ⟨hq,hne,hd,big_notMem hNb hlt⟩
  have m5 := mem 5 (by norm_num) h5 (by decide) (by decide)
  have m19 := mem 19 (by norm_num) h19 (by decide) (by decide)
  have T3 (p : ℕ) (hp : p ∈ P) (hd : 3 ∣ p+1) : p=5 :=
    unique 3 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 5 m5 hd (by decide)
  have T5 (p : ℕ) (hp : p ∈ P) (hd : 5 ∣ p+1) : p=19 :=
    unique 5 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 19 m19 hd (by decide)
  have hs (p : ℕ) (hp : p ∈ P) (lt : p<152) : p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 := by
    obtain ⟨prime,ne,d,_⟩ := (hmem p).mp hp
    have listed := small p prime d (lt_trans lt (by decide))
    clear * - listed ne lt
    omega
  have mF : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num,by decide,fermat⟩
  have lower (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 2622 ≤ p := by
    have floor := kernel_lower_bound hadm1 hadm2 p hp
    refine ⟨(hNS p hp).1,?_⟩
    clear * - two floor
    omega
  obtain ⟨w,nn,cap,fiber,wF,screen⟩ := certificate
  let c : ℚ := 4/3*(7866/7862)
  have need (B : Finset ℕ) (inc : B ⊆ S) :
      130/1000000 < c*((∏ z ∈ S,(z:ℚ)/(z-1))-1)-(∑ z ∈ B,(c/z-w z)) := by
    by_contra! bound
    have sb (U : Finset ℕ) (sm : ∀ u ∈ U, u≠0 ∧ u≠1 ∧ ∀ d : ℕ, d.Prime → d ∣ u → d ∈ S) :
        ∑ u ∈ U, w u ≤ 130/1000000 := (discounted_sum w nn cap lower inc U sm).trans bound
    exact node_adjusted w nn fiber hP hNS hK hKr hKK1 hNb sb E (le_trans (by decide : 20≤48) h48) T3 T5 hs
      (mem 3 (by norm_num) h3 (by decide) (by decide)) m5 (mem 7 (by norm_num) h7 (by decide) (by decide))
      m19 (mem 31 (by norm_num) h31 (by decide) (by decide)) (mem 223 (by norm_num) h223 (by decide) (by decide))
      (mem 607 (by norm_num) h607 (by decide) (by decide)) (fun hp => hn3967 ((hmem 3967).mp hp).2.2.1)
  have cheap : ∑ z∈({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ),w z + 1/5000000 ≤ 8320/1000000000 := by
    have b0 := cap 4365089
    have b1 := cap 58689313
    have b2 := cap 38899171806337
    have b3 := cap 731762088686190817
    have b4 := cap 7941317009635833532183463618657
    norm_num at b0 b1 b2 b3 b4
    norm_num [Finset.sum_insert]
    linarith only [wF,b0,b1,b2,b3,b4]
  have outside : p∉({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    clear * - ne lt
    omega
  have captured := Finset.insert_subset mp members
  have shape : insert p ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)=S :=
    Finset.eq_of_subset_of_card_le captured (by rw [Finset.card_insert_of_notMem outside,seven]; decide)
  have demand := need S (Finset.Subset.refl S)
  have err := mixed_error S (by clear * - seven; omega) (fun z hz => (hadm1 z hz).2) hadm2
  change c*((∏ z∈S,(z:ℚ)/(z-1))-1-∑ z∈S,1/(z:ℚ)) ≤ 1/5000000 at err
  have id : ∑z∈S,c/z = c*(∑z∈S,1/(z:ℚ)) := by simp [Finset.mul_sum,div_eq_mul_inv]
  rw [Finset.sum_sub_distrib,id] at demand
  have all : 130/1000000 < ∑z∈S,w z+1/5000000 := by
    dsimp only [c] at demand err
    linarith only [demand,err]
  rw [←shape,Finset.sum_insert outside] at all
  have active : 121680/1000000000 < w p := by linarith only [all,cheap]
  have upper : p<12000 := by
    by_contra! ge
    have b : (12000:ℚ)≤p := by exact_mod_cast ge
    have rawBound : (if p%3=1 then 4/(3*(p:ℚ)-4) else 2/(3*(p:ℚ)-2)) ≤ 121680/1000000000 := by
      split_ifs <;> apply (div_le_iff₀ (by linarith)).mpr <;> linarith only [b]
    exact (not_lt_of_ge ((cap p).trans rawBound)) active
  exact screen p (hNS p mp).1 (floor_seven mp ne mF seven hadm1 hadm2) upper active

set_option maxHeartbeats 1000000 in
theorem support_cap {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm1 : ∀p∈S,128≤p ∧ S.card+3≤p)
    (hadm2 : ∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card))≤2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀q : ℕ,q.Prime → q∣n → q<2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (h607 : 607∣n) (h223 : 223∣n) (hn3967 : ¬3967∣n) (h48 : 48≤padicValNat 2 n)
    (fermat : 65537^2∣n) (two : 2≤S.card) : S.card≤14 := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1≤48) h48)
  have hNS : ∀ p ∈ S, p.Prime ∧ 128 ≤ p ∧ S.card+3 ≤ p := fun p hp =>
    ⟨((hS p).mp hp).1,hadm1 p hp⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K,K',P,hP,hK,hKK1,hKr0,E,hmem⟩ := setup7 h hS h2
  have hKr : (K':ℚ)/K ≤ 1+1/(2097*2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨parent,seed,unique,_,_,_,_,_⟩ := facts hP hK E
  have mem (q : ℕ) (hq : q.Prime) (hd : q ∣ n) (hlt : q<2100) (hne : q≠2) : q ∈ P :=
    (hmem q).mpr ⟨hq,hne,hd,big_notMem hNb hlt⟩
  have m5 := mem 5 (by norm_num) h5 (by decide) (by decide)
  have m19 := mem 19 (by norm_num) h19 (by decide) (by decide)
  have T3 (p : ℕ) (hp : p ∈ P) (hd : 3 ∣ p+1) : p=5 :=
    unique 3 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 5 m5 hd (by decide)
  have T5 (p : ℕ) (hp : p ∈ P) (hd : 5 ∣ p+1) : p=19 :=
    unique 5 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 19 m19 hd (by decide)
  have hs (p : ℕ) (hp : p ∈ P) (lt : p<152) : p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 := by
    obtain ⟨prime,ne,d,_⟩ := (hmem p).mp hp
    have listed := small p prime d (lt_trans lt (by decide))
    clear * - listed ne lt
    omega
  have mF : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num,by decide,fermat⟩
  have lower (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 2622 ≤ p := by
    have floor := kernel_lower_bound hadm1 hadm2 p hp
    refine ⟨(hNS p hp).1,?_⟩
    clear * - two floor
    omega
  obtain ⟨w,nn,cap,fiber,wF,screen⟩ := certificate
  let c : ℚ := 4/3*(7866/7862)
  have need (B : Finset ℕ) (inc : B ⊆ S) :
      130/1000000 < c*((∏ z ∈ S,(z:ℚ)/(z-1))-1)-(∑ z ∈ B,(c/z-w z)) := by
    by_contra! bound
    have sb (U : Finset ℕ) (sm : ∀ u ∈ U, u≠0 ∧ u≠1 ∧ ∀ d : ℕ, d.Prime → d ∣ u → d ∈ S) :
        ∑ u ∈ U, w u ≤ 130/1000000 := (discounted_sum w nn cap lower inc U sm).trans bound
    exact node_adjusted w nn fiber hP hNS hK hKr hKK1 hNb sb E (le_trans (by decide : 20≤48) h48) T3 T5 hs
      (mem 3 (by norm_num) h3 (by decide) (by decide)) m5 (mem 7 (by norm_num) h7 (by decide) (by decide))
      m19 (mem 31 (by norm_num) h31 (by decide) (by decide)) (mem 223 (by norm_num) h223 (by decide) (by decide))
      (mem 607 (by norm_num) h607 (by decide) (by decide)) (fun hp => hn3967 ((hmem 3967).mp hp).2.2.1)
  by_contra! ge
  have hlow := need {65537} (Finset.singleton_subset_iff.mpr mF)
  rw [Finset.sum_singleton] at hlow
  have estimate := euler_bound (fun z hz => (hadm1 z hz).2) hadm2
  have gq : (15:ℚ) ≤ S.card := by exact_mod_cast ge
  have bd : 4/(2097*((S.card:ℚ)+3)) ≤ (4/(2097*18):ℚ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have up := mul_le_mul_of_nonneg_left (estimate.trans bd) (show 0≤c by norm_num [c])
  norm_num [c] at hlow up
  linarith only [hlow,up,wF]

end Seven607

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2


def H1 : Prop :=
  ∀ p ∈ ([5749,5839,5851,6037,6079,6121,6151,6211,6217,6229,6271,6277,6301,6361,6379,6421,6427,6547,6691,6709,6841,6961,6967,7219,7297,7369,7411,7507,7537,7561,7621,7639,7681,7687,7867,7951,8017,8167,8191,8209,8329,8527,8539,8629,8941,9091,9109,9319,10321] : List ℕ), let S := insert p ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)
    ∀ P : Finset ℕ, ({3,5,7,19,31,223,607} : Finset ℕ) ⊆ P → 3967 ∉ P →
    (∀ q∈P, q.Prime ∧ q≠2 ∧ q∉S ∧ (q<2100 → q∈({3,5,7,19,31,223,607} : Finset ℕ))) →
    (∀ c : ℕ, c.Prime → c≠2 → c∉S → ∀ q∈P, c∣q+1 → c∈P) →
    (∀ c : ℕ, c.Prime → c≠2 → c∉S → ∀ q∈P, ∀ r∈P, c∣q+1 → c∣r+1 → q=r) →
    (∀ c : ℕ, c.Prime → c≠2 → c∉S → ∀ q∈P, ¬c*c∣q+1) →
    (1+1/(2:ℚ)^80)*(∏ z∈S,(1+1/(z:ℚ)^2))*(∏ q∈P,(1+1/(q:ℚ))) < 2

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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    8 ≤ S.card → S.card ≤ 14 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    (∃ r ∈ S, r ≠ 65537 ∧ r < 2000000) →
    (∀ r ∈ S, r ≠ 65537 → r < 2000000 → ¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    (∀ d ∈ ({1, 2, 4, 8, 10, 14, 22, 32, 46, 48, 58, 64, 74, 86, 146, 186, 194, 202, 208, 234, 254, 262, 274, 278, 298, 306, 326, 386, 398, 402, 464, 498, 554, 618, 746, 848, 998, 1014, 1026} : Finset ℕ), n.factorization 65537 % (2*d) ≠ d) →
    n.factorization 65537 % 32 = 16 →
    ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S → padicValNat 2 n ≤ A

set_option maxRecDepth 10000 in
set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R1.H1 := by
  classical
  rintro finite ⟨A,bound⟩
  refine ⟨A,?_⟩
  intro n h hsq S hs adm prod h4 h3 h5 h7 h19 univ h16 h64 h31 small h607 h223 h3967
    h48 thick two limit phase fermat no3 no7 h80 other absent filters fe
  have known := Force607.six h hs adm prod h5 h19 small fermat fe
  have cap := Seven607.support_cap h hs adm prod h3 h5 h7 h19 h31 small h607 h223 h3967 h48 fermat two
  by_cases eight : 8≤S.card
  · exact bound n h hsq S hs adm prod h4 h3 h5 h7 h19 univ h16 h64 h31 small h607 h223 h3967
      h48 thick eight cap phase fermat no3 no7 h80 other absent filters fe known
  exfalso
  obtain ⟨p,mp,ne,lt⟩ := other
  have out : p∉({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    clear * - ne lt
    omega
  have sub := Finset.insert_subset mp known
  have count := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem out,show ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ).card=6 by decide] at count
  have seven : S.card=7 := by clear * - count eight; omega
  have shape : insert p ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)=S := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_insert_of_notMem out,seven]; decide)
  have listed := Seven607.seventh h hs adm prod h3 h5 h7 h19 h31 small h607 h223 h3967 h48
    fermat seven known mp ne lt
  have h2 : 2∣n := dvd_of_one_le_padicValNat (le_trans (by decide : 1≤48) h48)
  have hN : ∀ z∈S,z.Prime ∧ 128≤z ∧ S.card+3≤z := fun z mz => ⟨((hs z).mp mz).1,adm z mz⟩
  have hNb := adm_ge_2100 hN prod
  obtain ⟨K,K',P,hP,hK,hKK,hKr,E,hmem⟩ := setup7 h hs h2
  obtain ⟨parent,_,unique,_,_,square,_,_⟩ := facts hP hK E
  have member (q : ℕ) (hq : q.Prime) (d : q∣n) (low : q<2100) (odd : q≠2) : q∈P :=
    (hmem q).mpr ⟨hq,odd,d,big_notMem hNb low⟩
  have core : ({3,5,7,19,31,223,607} : Finset ℕ)⊆P := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨member 3 (by decide) h3 (by decide) (by decide),
      member 5 (by decide) h5 (by decide) (by decide), member 7 (by decide) h7 (by decide) (by decide),
      member 19 (by decide) h19 (by decide) (by decide),member 31 (by decide) h31 (by decide) (by decide),
      member 223 (by norm_num) h223 (by decide) (by decide),member 607 (by norm_num) h607 (by decide) (by decide)⟩
  have cheap := finite p listed P core (fun mq => h3967 ((hmem 3967).mp mq).2.2.1)
  rw [shape] at cheap
  have inputs (q : ℕ) (mq : q∈P) : q.Prime ∧ q≠2 ∧ q∉S ∧ (q<2100 → q∈({3,5,7,19,31,223,607}:Finset ℕ)) := by
    obtain ⟨pr,odd,d,missing⟩ := (hmem q).mp mq
    refine ⟨pr,odd,missing,fun low => ?_⟩
    have inCore := small q pr d low
    simp only [Finset.mem_insert,Finset.mem_singleton]
    clear * - odd inCore
    tauto
  have strict := cheap inputs parent unique square
  have Kpos := K_pos hN hK
  have hpos (q : ℕ) (mq : q∈P) := (hP q mq).1.pos
  let m := padicValNat 2 n
  have hKq : (0 : ℚ) < K := by exact_mod_cast Kpos
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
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
  have seed : 1+1/(2:ℚ)^m ≤ 1+1/(2:ℚ)^80 := by
    have low : (2:ℚ)^80 ≤ (2:ℚ)^m := pow_le_pow_right₀ (by norm_num) h80
    have inv := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^80) low
    linarith only [inv]
  have ratio : (0:ℚ)≤(K':ℚ)/K := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have comparison := mul_le_mul_of_nonneg_right
    (mul_le_mul seed hKr ratio (by norm_num : (0:ℚ)≤1+1/(2:ℚ)^80)) (Finset.prod_nonneg (s:=P)
      (fun q _ => (add_nonneg zero_le_one (div_nonneg zero_le_one (Nat.cast_nonneg q)) : (0:ℚ)≤1+1/(q:ℚ))))
  rw [hEq] at comparison
  exact (not_lt_of_ge comparison) strict


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1
