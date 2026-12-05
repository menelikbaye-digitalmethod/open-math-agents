import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! Forcing repeated primes in the 65537 branch. The general source-collision
and Lucas certificate lemmas adapt the merged reductions
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1
and Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.
The new branch-specific parity forcing applies also to composite forbidden
divisors and does not require a bound on the number of repeated primes. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1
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

set_option maxRecDepth 12000 in
theorem prime14379237889 : Nat.Prime 14379237889 := by
  apply prime_of_cert 14379237889 29 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 23, 191, 2131] (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime333894713 | exact prime170376455202511 | exact prime15333880968225991 | norm_num

set_option maxRecDepth 12000 in
theorem prime2478250459649 : Nat.Prime 2478250459649 := by
  apply prime_of_cert 2478250459649 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 47, 241, 427327] (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime333894713 | exact prime170376455202511 | exact prime15333880968225991 | norm_num

set_option maxRecDepth 12000 in
theorem prime333894713 : Nat.Prime 333894713 := by
  apply prime_of_cert 333894713 3 [2, 2, 2, 701, 59539] (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime333894713 | exact prime170376455202511 | exact prime15333880968225991 | norm_num

set_option maxRecDepth 12000 in
theorem prime170376455202511 : Nat.Prime 170376455202511 := by
  apply prime_of_cert 170376455202511 12 [2, 3, 5, 73, 233, 333894713] (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime333894713 | exact prime170376455202511 | exact prime15333880968225991 | norm_num

set_option maxRecDepth 12000 in
theorem prime15333880968225991 : Nat.Prime 15333880968225991 := by
  apply prime_of_cert 15333880968225991 12 [2, 3, 3, 5, 170376455202511] (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime333894713 | exact prime170376455202511 | exact prime15333880968225991 | norm_num

set_option maxRecDepth 12000 in
theorem prime9113387193240421672340993 : Nat.Prime 9113387193240421672340993 := by
  apply prime_of_cert 9113387193240421672340993 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 37, 137, 229, 15333880968225991] (by decide)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime333894713 | exact prime170376455202511 | exact prime15333880968225991 | norm_num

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


theorem unique_source {n l x y : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (odd : Odd l)
    (cap : ¬ l^2 ∣ n) (xm : x ∈ n.primeFactors) (ym : y ∈ n.primeFactors)
    (fromX : l ∣ x^n.factorization x+1) (fromY : l ∣ y^n.factorization y+1) : x = y := by
  by_contra diff
  let f := fun p : ℕ => 1+p^n.factorization p
  have sub : ({x,y} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset xm (Finset.singleton_subset_iff.mpr ym)
  have pair := Finset.prod_dvd_prod_of_subset _ _ f sub
  rw [Finset.prod_insert (by simpa using diff), Finset.prod_singleton] at pair
  have two : l^2 ∣ 2*n := by
    rw [← prod_eq_two_mul h]
    apply dvd_trans _ pair
    simpa only [f,pow_two,Nat.add_comm 1] using Nat.mul_dvd_mul fromX fromY
  exact cap ((Nat.coprime_two_right.mpr (odd.pow)).dvd_of_dvd_mul_left two)

theorem repeats {n p l b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (odd : Odd l)
    (cap : ¬ l^2 ∣ n) (bm : b ∈ n.primeFactors) (fromB : l ∣ b^n.factorization b+1)
    (hp : p.Prime) (pn : p ∣ n) (diff : p ≠ b) (forbidden : l ∣ p+1) : p^2 ∣ n := by
  by_contra none
  have pos := hp.factorization_pos_of_dvd h.2.ne' pn
  have hi : ¬ 2 ≤ n.factorization p := fun e => none ((hp.pow_dvd_iff_le_factorization h.2.ne').mpr e)
  have one : n.factorization p = 1 := by omega
  exact diff (unique_source h odd cap (Nat.mem_primeFactors.mpr ⟨hp,pn,h.2.ne'⟩) bm
    (by simpa only [one,pow_one] using forbidden) fromB)

theorem lift_residue {p b d e : ℕ} (seed : p ∣ b^d+1) (res : e % (2*d) = d) :
    p ∣ b^e+1 := by
  let t := e / (2*d)
  have decomp := Nat.mod_add_div e (2*d)
  rw [res] at decomp
  have det : e = d*(2*t+1) := by
    dsimp [t]
    nlinarith only [decomp]
  rw [det, pow_mul]
  have odd : Odd (2*t+1) := ⟨t, by ring⟩
  exact seed.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (b^d) 1)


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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    n.factorization 65537 % 32 = 16 →
    ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S →
    Even (n.factorization 4365089) → Even (n.factorization 38899171806337) →
    Even (n.factorization 731762088686190817) → Even (n.factorization 7941317009635833532183463618657) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    n.factorization 65537 % 256 = 128 →
    14379237889 ∈ S → Even (n.factorization 14379237889) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    n.factorization 65537 % 512 = 256 →
    2478250459649 ∈ S → 9113387193240421672340993 ∈ S →
    Even (n.factorization 2478250459649) → Even (n.factorization 9113387193240421672340993) →
    padicValNat 2 n ≤ A

def H4 : Prop :=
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    512 ∣ n.factorization 65537 →
    (∀ p d : ℕ, p.Prime → p ≠ 2 → p ∣ 65537 ^ n.factorization 65537 + 1 →
      Nat.Coprime d 2 → d ∣ p+1 → ¬ d ∣ n → p ∈ S ∧ Even (n.factorization p)) →
    padicValNat 2 n ≤ A
theorem even_of_missing {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (hpd : d ∣ p+1) (hmiss : ¬ d ∣ n) :
    Even (n.factorization p) := by
  by_contra he
  have ho := Nat.not_even_iff_odd.mp he
  exact hmiss (component hn hp hpn hd
    (by simpa only [one_pow, Nat.add_comm] using hpd.trans (ho.nat_add_dvd_pow_add_pow p 1)))

theorem even_of_collision {n p d b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hodd : Odd d) (hcap : ¬ d^2 ∣ n)
    (hbm : b ∈ n.primeFactors) (hfrom : d ∣ b^n.factorization b+1)
    (hdiff : p ≠ b) (hd : d ∣ p+1) : Even (n.factorization p) := by
  by_contra he
  have ho := Nat.not_even_iff_odd.mp he
  have hpd : d ∣ p^n.factorization p+1 := by
    simpa only [one_pow] using hd.trans (ho.nat_add_dvd_pow_add_pow p 1)
  exact hdiff (unique_source hn hodd hcap
    (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩) hbm hpd hfrom)

theorem square_of_positive_even {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (he : Even (n.factorization p)) : p^2 ∣ n := by
  have hpos := hp.factorization_pos_of_dvd hn.2.ne' hpn
  rw [Nat.even_iff] at he
  exact (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)

theorem lower_kernel {S : Finset ℕ}
    (hN : ∀ z ∈ S, S.card + 3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    {z : ℕ} (hz : z ∈ S) : 2100 ≤ z := by
  let f (q : ℕ) := ((q : ℚ)+1)/((q : ℚ)-2-(S.card : ℚ))
  have hNq (q : ℕ) (hq : q ∈ S) : (S.card : ℚ) + 3 ≤ q := by exact_mod_cast hN q hq
  have h1 (q : ℕ) (hq : q ∈ S) : 1 ≤ f q := by
    dsimp [f]
    have hh := hNq q hq
    rw [le_div_iff₀ (by linarith)]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have hsg := Finset.prod_le_prod_of_subset_of_one_le (f := f)
    (Finset.singleton_subset_iff.mpr hz)
    (fun q hm => le_trans zero_le_one (h1 q ((Finset.singleton_subset_iff.mpr hz) hm)))
    (fun q hm _ => h1 q hm)
  rw [Finset.prod_singleton] at hsg
  have hb := hsg.trans hX
  dsimp [f] at hb
  have hbz := hNq z hz
  have hc : (1 : ℚ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr ⟨z,hz⟩
  rw [div_le_iff₀ (by linarith)] at hb
  have hrat : (2100 : ℚ) ≤ z := by
    by_contra! h
    -- z is integral; the rational lower bound is 2100 exactly.
    linarith
  exact_mod_cast hrat

theorem modfactor {p b d : ℕ} (h : (b : ZMod p)^d+1 = 0) : p ∣ b^d+1 :=
  (ZMod.natCast_eq_zero_iff _ _).mp (by simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] using h)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n hn hns S hS hsize hX h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall h223 ha hF
  have hFprime := ((hS _).mp hF).1
  have hFsq := ((hS _).mp hF).2.2
  have hFdiv : 65537 ∣ n := dvd_trans (by decide : 65537 ∣ 65537^2) hFsq
  let e := n.factorization 65537
  have noSq (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 2100) : ¬ p^2 ∣ n :=
    fun hs => (Nat.not_le_of_lt hlt) (lower_kernel (fun z hz => (hsize z hz).2) hX ((hS p).mpr ⟨hp,hp2,hs⟩))
  have absent (p : ℕ) (hp : p.Prime) (hlt : p < 152)
      (hnot : p ∉ ([2,3,5,7,19,31] : List ℕ)) : ¬ p ∣ n := by
    intro hd
    exact hnot (by simpa using hsmall p hp hd hlt)
  have n25 : ¬ 5^2 ∣ n := noSq 5 (by decide) (by decide) (by decide)
  have n9 : ¬ 3^2 ∣ n := noSq 3 (by decide) (by decide) (by decide)
  have simple (p : ℕ) (hp : p.Prime) (hd : p ∣ n) (hs : ¬ p^2 ∣ n) :
      n.factorization p = 1 := by
    have hlo := hp.factorization_pos_of_dvd hn.2.ne' hd
    have hhi := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hs
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hhi)) hlo
  have h19e := simple 19 (by decide) h19 (noSq 19 (by decide) (by decide) (by decide))
  have h5e := simple 5 (by decide) h5 n25
  have hm19 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19),h19,hn.2.ne'⟩
  have hm5 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),h5,hn.2.ne'⟩
  have from19 : 5 ∣ 19^n.factorization 19+1 := by rw [h19e]; decide
  have from5 : 3 ∣ 5^n.factorization 5+1 := by rw [h5e]; decide
  have donor {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
      (hd : p ∣ 65537^k+1) (he : e % (2*k) = k) : p ∣ n :=
    component hn hFprime hFdiv ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
      (by simpa only [Nat.add_comm] using lift_residue hd he)
  have miss1 : e % 2 ≠ 1 := fun he => absent 11 (by decide) (by decide) (by decide)
    (donor (k:=1) (by decide) (by decide) (by decide) (by simpa using he))
  have miss2 : e % 4 ≠ 2 := by
    intro he
    have hd : 5 ∣ 65537^n.factorization 65537+1 :=
      lift_residue (by decide : 5 ∣ 65537^2+1) (by simpa using he)
    have eq := unique_source hn (by decide : Odd 5) n25
      (Nat.mem_primeFactors.mpr ⟨hFprime,hFdiv,hn.2.ne'⟩) hm19 hd from19
    norm_num at eq
  have miss4 : e % 8 ≠ 4 := fun he => absent 17 (by decide) (by decide) (by decide)
    (donor (k:=4) (by decide) (by decide) (modfactor (by reduce_mod_char)) he)
  have drop (p d k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpl : p < 2100)
      (hd : p ∣ 65537^k+1) (hd2 : d.Coprime 2) (hdp : d ∣ p+1)
      (hmiss : ¬ d ∣ n) : e%(2*k) ≠ k := by
    intro he
    exact noSq p hp hp2 hpl (force_square hn hp (donor hp hp2 hd he) hd2
      (by simpa only [Nat.add_comm] using hdp) hmiss)
  have miss8 : e % 16 ≠ 8 := drop 257 43 8 (by norm_num) (by decide) (by decide)
    (modfactor (by reduce_mod_char)) (by decide) (by decide) (absent 43 (by decide) (by decide) (by decide))
  have miss32 : e % 64 ≠ 32 := drop 1409 47 32 (by norm_num) (by decide) (by decide)
    (modfactor (by reduce_mod_char)) (by decide) (by decide) (absent 47 (by decide) (by decide) (by decide))
  have miss64 : e % 128 ≠ 64 := drop 641 107 64 (by norm_num) (by decide) (by decide)
    (modfactor (by reduce_mod_char)) (by decide) (by decide) (absent 107 (by decide) (by decide) (by decide))
  have d16 : 16 ∣ e := by
    clear * - miss1 miss2 miss4 miss8
    omega
  have force {p k d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hdiv : p ∣ 65537^k+1)
      (he : e%(2*k)=k) (hd2 : d.Coprime 2) (hd : d ∣ p+1) (hno : ¬d∣n) :
      p∈S ∧ Even (n.factorization p) := by
    have hpn := donor hp hp2 hdiv he
    have hev := even_of_missing hn hp hpn hd2 hd hno
    exact ⟨(hS p).mpr ⟨hp,hp2,square_of_positive_even hn hp hpn hev⟩,hev⟩
  have force3 {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
      (hdiv : p ∣ 65537^k+1) (he : e%(2*k)=k) (h3p : 3 ∣ p+1) :
      p∈S ∧ Even (n.factorization p) := by
    have hpn := donor hp hp2 hdiv he
    have hev := even_of_collision hn hp hpn (by decide : Odd 3) n9 hm5 from5 hp5 h3p
    exact ⟨(hS p).mpr ⟨hp,hp2,square_of_positive_even hn hp hpn hev⟩,hev⟩
  by_cases he16 : e % 32 = 16
  · have h1 := force (k:=16) prime4365089 (by decide) (modfactor (by reduce_mod_char)) he16
      (d:=17) (by decide) (by decide) (absent 17 (by decide) (by decide) (by decide))
    have h3' := force (k:=16) prime38899171806337 (by decide) (modfactor (by reduce_mod_char)) he16
      (d:=23) (by decide) (by decide) (absent 23 (by decide) (by decide) (by decide))
    have h4' := force (k:=16) prime731762088686190817 (by decide) (modfactor (by reduce_mod_char)) he16
      (d:=131) (by decide) (by decide) (absent 131 (by decide) (by decide) (by decide))
    have h5' := force3 (k:=16) prime7941317009635833532183463618657 (by decide) (by decide)
      (modfactor (by reduce_mod_char)) he16 (by decide)
    have hL : ({65537,4365089,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨hF,h1.1,h3'.1,h4'.1,h5'.1⟩
    have h2 := (hS 58689313).mpr ⟨prime58689313,by decide,
      fifth hn hS hsize hX h19 hL hFsq he16 prime58689313⟩
    have hfull : ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨hF,h1.1,h2,h3'.1,h4'.1,h5'.1⟩
    exact (hA n hn hns S hS hsize hX h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall h223 ha hF he16 hfull
      h1.2 h3'.2 h4'.2 h5'.2).trans ((le_max_left _ _).trans (le_max_left _ _))
  have d128 : 128 ∣ e := by
    clear * - d16 he16 miss32 miss64
    omega
  by_cases he128 : e % 256 = 128
  · have hp := force (k:=128) prime14379237889 (by decide) (modfactor (by reduce_mod_char)) he128
      (d:=83) (by decide) (by decide) (absent 83 (by decide) (by decide) (by decide))
    exact (hB n hn hns S hS hsize hX h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall h223 ha hF he128 hp.1 hp.2).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have d256 : 256 ∣ e := by
    clear * - d128 he128
    omega
  by_cases he256 : e % 512 = 256
  · have hp := force (k:=256) prime2478250459649 (by decide) (modfactor (by reduce_mod_char)) he256
      (d:=25) (by decide) (by decide) (by simpa using n25)
    have hq := force (k:=256) prime9113387193240421672340993 (by decide) (modfactor (by reduce_mod_char)) he256
      (d:=13) (by decide) (by decide) (absent 13 (by decide) (by decide) (by decide))
    exact (hC n hn hns S hS hsize hX h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall h223 ha hF he256 hp.1 hq.1 hp.2 hq.2).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have d512 : 512 ∣ e := by
    clear * - d256 he256
    omega
  have gen (p d : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpd : p ∣ 65537^n.factorization 65537+1)
      (hd2 : d.Coprime 2) (hd : d ∣ p+1) (hmiss : ¬d∣n) : p∈S ∧ Even (n.factorization p) := by
    have hpn := component hn hFprime hFdiv ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
      (by simpa only [Nat.add_comm] using hpd)
    have hev := even_of_missing hn hp hpn hd2 hd hmiss
    exact ⟨(hS p).mpr ⟨hp,hp2,square_of_positive_even hn hp hpn hev⟩,hev⟩
  exact (hD n hn hns S hS hsize hX h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall h223 ha hF d512 gen).trans
    ((le_max_right _ _).trans (le_max_right _ _))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1
