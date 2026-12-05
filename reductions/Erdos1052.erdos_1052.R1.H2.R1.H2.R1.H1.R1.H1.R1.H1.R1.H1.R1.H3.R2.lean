import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Six forced repeated primes; rank seven has a single bounded extra base.

namespace Unitary607Modular

theorem power_correct (m a k e : ℕ) (he : e < 2^k) :
    ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m) (fun _ prev j => let u := prev (j/2); (u*u*(if j%2=0 then 1 else a)) % m) k e) : ZMod m) = (a : ZMod m)^e := by
  induction k generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [h]
  | succ k ih =>
    have half : e/2 < 2^k := by rw [pow_succ] at he; omega
    have tail := ih (e/2) half
    by_cases parity : e%2 = 0
    · have de : e/2*2=e := by omega
      simp only [parity, if_true, mul_one, ZMod.natCast_mod, Nat.cast_mul, tail]
      rw [← pow_two, ← pow_mul, de]
    · have de : e/2*2+1=e := by omega
      simp only [parity, if_false, ZMod.natCast_mod, Nat.cast_mul, tail]
      rw [← pow_two, ← pow_mul, ← pow_succ, de]

theorem power_cert {m a k e v : ℕ} (hk : e < 2^k) (hv : (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m) (fun _ prev j => let u := prev (j/2); (u*u*(if j%2=0 then 1 else a)) % m) k e) = v) :
    (a : ZMod m)^e = (v : ZMod m) := by
  rw [← power_correct m a k e hk, hv]

end Unitary607Modular

namespace Unitary607Primes
open Unitary607Modular

private lemma powerNe {m a k e v : ℕ} (hk : e < 2^k) (hv : (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m) (fun _ prev j => let u := prev (j/2); (u*u*(if j%2=0 then 1 else a)) % m) k e) = v)
    (hn : (v : ZMod m) ≠ 1) : (a : ZMod m)^e ≠ 1 := by
  rwa [power_cert hk hv]

private lemma lucasList {p a : ℕ} (fs : List (ℕ × ℕ))
    (hprod : (fs.map (fun f => f.1 ^ f.2)).prod = p - 1)
    (hp : ∀ f ∈ fs, Nat.Prime f.1) (ha : (a : ZMod p) ^ (p - 1) = 1)
    (hb : ∀ f ∈ fs, (a : ZMod p) ^ ((p - 1) / f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) ha
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨v, hv, hd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hv
  have eq := (Nat.prime_dvd_prime_iff_eq hq (hp f hf)).mp (hq.dvd_of_dvd_pow hd)
  simpa only [eq] using hb f hf

set_option maxRecDepth 2048 in
theorem prime_4365089 : Nat.Prime 4365089 := by
  apply lucasList (a := 12) [(2, 5), (7, 1), (13, 1), (1499, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 23) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact powerNe (k := 22) (v := 4365088) (by decide) (by decide) (by decide)
    · exact powerNe (k := 20) (v := 3245190) (by decide) (by decide) (by decide)
    · exact powerNe (k := 19) (v := 3424054) (by decide) (by decide) (by decide)
    · exact powerNe (k := 12) (v := 1846338) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_58689313 : Nat.Prime 58689313 := by
  apply lucasList (a := 5) [(2, 5), (3, 1), (11, 1), (149, 1), (373, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 26) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 25) (v := 58689312) (by decide) (by decide) (by decide)
    · exact powerNe (k := 25) (v := 23337514) (by decide) (by decide) (by decide)
    · exact powerNe (k := 23) (v := 39767792) (by decide) (by decide) (by decide)
    · exact powerNe (k := 19) (v := 31803265) (by decide) (by decide) (by decide)
    · exact powerNe (k := 18) (v := 29040885) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_41609 : Nat.Prime 41609 := by
  apply lucasList (a := 3) [(2, 3), (7, 1), (743, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 16) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact powerNe (k := 15) (v := 41608) (by decide) (by decide) (by decide)
    · exact powerNe (k := 13) (v := 29716) (by decide) (by decide) (by decide)
    · exact powerNe (k := 6) (v := 3173) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_332873 : Nat.Prime 332873 := by
  apply lucasList (a := 3) [(2, 3), (41609, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact by norm_num1
    · exact prime_41609
  · exact power_cert (k := 19) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact powerNe (k := 18) (v := 332872) (by decide) (by decide) (by decide)
    · exact powerNe (k := 4) (v := 6561) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_6657461 : Nat.Prime 6657461 := by
  apply lucasList (a := 2) [(2, 2), (5, 1), (332873, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_332873
  · exact power_cert (k := 23) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact powerNe (k := 22) (v := 6657460) (by decide) (by decide) (by decide)
    · exact powerNe (k := 21) (v := 5465752) (by decide) (by decide) (by decide)
    · exact powerNe (k := 5) (v := 1048576) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_33766642193 : Nat.Prime 33766642193 := by
  apply lucasList (a := 3) [(2, 4), (317, 1), (6657461, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_6657461
  · exact power_cert (k := 35) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact powerNe (k := 34) (v := 33766642192) (by decide) (by decide) (by decide)
    · exact powerNe (k := 27) (v := 11945255704) (by decide) (by decide) (by decide)
    · exact powerNe (k := 13) (v := 2318798926) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_38899171806337 : Nat.Prime 38899171806337 := by
  apply lucasList (a := 5) [(2, 7), (3, 2), (33766642193, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_33766642193
  · exact power_cert (k := 46) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact powerNe (k := 45) (v := 38899171806336) (by decide) (by decide) (by decide)
    · exact powerNe (k := 44) (v := 38299027378165) (by decide) (by decide) (by decide)
    · exact powerNe (k := 11) (v := 2226109530862) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_16693 : Nat.Prime 16693 := by
  apply lucasList (a := 2) [(2, 2), (3, 1), (13, 1), (107, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 15) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact powerNe (k := 14) (v := 16692) (by decide) (by decide) (by decide)
    · exact powerNe (k := 13) (v := 5153) (by decide) (by decide) (by decide)
    · exact powerNe (k := 11) (v := 4956) (by decide) (by decide) (by decide)
    · exact powerNe (k := 8) (v := 3504) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_29416339 : Nat.Prime 29416339 := by
  apply lucasList (a := 3) [(2, 1), (3, 3), (7, 1), (59, 1), (1319, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 25) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 24) (v := 29416338) (by decide) (by decide) (by decide)
    · exact powerNe (k := 24) (v := 5047549) (by decide) (by decide) (by decide)
    · exact powerNe (k := 23) (v := 25346929) (by decide) (by decide) (by decide)
    · exact powerNe (k := 19) (v := 20660007) (by decide) (by decide) (by decide)
    · exact powerNe (k := 15) (v := 6582334) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_731762088686190817 : Nat.Prime 731762088686190817 := by
  apply lucasList (a := 5) [(2, 5), (3, 1), (19, 2), (43, 1), (16693, 1), (29416339, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_16693
    · exact prime_29416339
  · exact power_cert (k := 60) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 59) (v := 731762088686190816) (by decide) (by decide) (by decide)
    · exact powerNe (k := 58) (v := 394381745381099409) (by decide) (by decide) (by decide)
    · exact powerNe (k := 56) (v := 447748476139752048) (by decide) (by decide) (by decide)
    · exact powerNe (k := 54) (v := 241165761140313619) (by decide) (by decide) (by decide)
    · exact powerNe (k := 46) (v := 266737596360658362) (by decide) (by decide) (by decide)
    · exact powerNe (k := 35) (v := 687603439277763110) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_44381 : Nat.Prime 44381 := by
  apply lucasList (a := 2) [(2, 2), (5, 1), (7, 1), (317, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 16) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact powerNe (k := 15) (v := 44380) (by decide) (by decide) (by decide)
    · exact powerNe (k := 14) (v := 32719) (by decide) (by decide) (by decide)
    · exact powerNe (k := 13) (v := 18875) (by decide) (by decide) (by decide)
    · exact powerNe (k := 8) (v := 23094) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_30241 : Nat.Prime 30241 := by
  apply lucasList (a := 11) [(2, 5), (3, 3), (5, 1), (7, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 15) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact powerNe (k := 14) (v := 30240) (by decide) (by decide) (by decide)
    · exact powerNe (k := 14) (v := 14577) (by decide) (by decide) (by decide)
    · exact powerNe (k := 13) (v := 23228) (by decide) (by decide) (by decide)
    · exact powerNe (k := 13) (v := 7180) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_54667 : Nat.Prime 54667 := by
  apply lucasList (a := 2) [(2, 1), (3, 2), (3037, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 16) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact powerNe (k := 15) (v := 54666) (by decide) (by decide) (by decide)
    · exact powerNe (k := 15) (v := 29388) (by decide) (by decide) (by decide)
    · exact powerNe (k := 5) (v := 43476) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_24307900219 : Nat.Prime 24307900219 := by
  apply lucasList (a := 2) [(2, 1), (3, 2), (7, 1), (3529, 1), (54667, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_54667
  · exact power_cert (k := 35) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 34) (v := 24307900218) (by decide) (by decide) (by decide)
    · exact powerNe (k := 33) (v := 21638608365) (by decide) (by decide) (by decide)
    · exact powerNe (k := 32) (v := 5842687025) (by decide) (by decide) (by decide)
    · exact powerNe (k := 23) (v := 21300649624) (by decide) (by decide) (by decide)
    · exact powerNe (k := 19) (v := 7911318506) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_7350952105227791 : Nat.Prime 7350952105227791 := by
  apply lucasList (a := 11) [(2, 1), (5, 1), (30241, 1), (24307900219, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_30241
    · exact prime_24307900219
  · exact power_cert (k := 53) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact powerNe (k := 52) (v := 7350952105227790) (by decide) (by decide) (by decide)
    · exact powerNe (k := 51) (v := 4631632131998807) (by decide) (by decide) (by decide)
    · exact powerNe (k := 38) (v := 3621573997494858) (by decide) (by decide) (by decide)
    · exact powerNe (k := 19) (v := 1887271986809100) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_9787278161463437771131 : Nat.Prime 9787278161463437771131 := by
  apply lucasList (a := 2) [(2, 1), (3, 1), (5, 1), (44381, 1), (7350952105227791, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_44381
    · exact prime_7350952105227791
  · exact power_cert (k := 74) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 73) (v := 9787278161463437771130) (by decide) (by decide) (by decide)
    · exact powerNe (k := 72) (v := 9725262316357771899382) (by decide) (by decide) (by decide)
    · exact powerNe (k := 71) (v := 3317387640750424759661) (by decide) (by decide) (by decide)
    · exact powerNe (k := 58) (v := 4163735448835930941922) (by decide) (by decide) (by decide)
    · exact powerNe (k := 21) (v := 5742457580922582525062) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_7941317009635833532183463618657 : Nat.Prime 7941317009635833532183463618657 := by
  apply lucasList (a := 3) [(2, 5), (13, 1), (17, 3), (397, 1), (9787278161463437771131, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_9787278161463437771131
  · exact power_cert (k := 103) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 102) (v := 7941317009635833532183463618656) (by decide) (by decide) (by decide)
    · exact powerNe (k := 99) (v := 2554167162942393254008701975445) (by decide) (by decide) (by decide)
    · exact powerNe (k := 99) (v := 6508361334388030586763525982619) (by decide) (by decide) (by decide)
    · exact powerNe (k := 95) (v := 7777093174265078693054091297358) (by decide) (by decide) (by decide)
    · exact powerNe (k := 30) (v := 7326334177483092772197037723302) (by decide) (by decide) (by decide)

end Unitary607Primes

/-! Repeated prime divisors forced by the 607 branch of Erdős 1052. -/
namespace Unitary607Support

open Unitary607Primes

private lemma component {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (h : d ∣ p ^ n.factorization p + 1) : d ∣ n := by
  apply hd.dvd_of_dvd_mul_left
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩))
  simpa only [Nat.add_comm 1] using h

private lemma collide {n p q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hpq : p ≠ q)
    (hd : d.Coprime 2) (h1 : d ∣ 1+p^n.factorization p)
    (h2 : d ∣ 1+q^n.factorization q) : d^2 ∣ n := by
  apply (hd.pow_left 2).dvd_of_dvd_mul_left
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, ← Finset.mul_prod_erase _ _ hp,
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hpq,hq⟩), ← mul_assoc, pow_two]
  exact (mul_dvd_mul h1 h2).mul_right _

private lemma seed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hF : 65537^2 ∣ n)
    (he : n.factorization 65537 % 32 = 16) {d : ℕ} (hd : d.Coprime 2)
    (hf : d ∣ 65537^16+1) : d ∣ n := by
  have hpn := (dvd_pow_self 65537 (by decide : 2 ≠ 0)).trans hF
  apply component hn (by norm_num : Nat.Prime 65537) hpn hd
  let k := n.factorization 65537 / 32
  have e : n.factorization 65537 = 16*(2*k+1) := by dsimp [k]; omega
  have hodd : Odd (2*k+1) := ⟨k,rfl⟩
  apply hf.trans
  rw [e, pow_mul]
  simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (65537^16) 1

theorem forced_core {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hpoint : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hW : ∏ z ∈ S, (fun (k z : ℕ) => ((z : ℚ)+1)/((z : ℚ)-2-k)) S.card z ≤ 2101/2097)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h23 : ¬ 23 ∣ n) (h131 : ¬ 131 ∣ n)
    (hF : 65537^2 ∣ n) (he : n.factorization 65537 % 32 = 16) (h4365 : 4365089 ∈ S) :
    ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S := by
  have not_sq (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hlt : q < 128) : ¬ q^2 ∣ n := by
    intro sq
    exact (Nat.not_le_of_gt hlt) (hpoint q ((hs q).mpr ⟨hq,h2,sq⟩)).1
  have simple {p : ℕ} (hp : p.Prime) (hd : p ∣ n) (h2 : p ≠ 2)
      (hx : p ∉ S) : n.factorization p = 1 := by
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' hd
    have hn2 : ¬ 2 ≤ n.factorization p := fun h =>
      hx ((hs p).mpr ⟨hp,h2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have e5 := simple Nat.prime_five h5 (by decide) (fun h => by have := (hpoint 5 h).1; omega)
  have e19 := simple (by decide : Nat.Prime 19) h19 (by decide)
    (fun h => by have := (hpoint 19 h).1; omega)
  have f0 : 65537 ∈ S := (hs _).mpr ⟨by norm_num,by decide,hF⟩
  have n1 : 58689313 ∣ n := seed hn hF he (by decide) (by decide)
  have n2 : 38899171806337 ∣ n := seed hn hF he (by decide) (by decide)
  have n3 : 731762088686190817 ∣ n := seed hn hF he (by decide) (by decide)
  have n4 : 7941317009635833532183463618657 ∣ n := seed hn hF he (by decide) (by decide)
  have f2 : 38899171806337 ∈ S := by
    by_contra h
    have e := simple prime_38899171806337 n2 (by decide) h
    exact h23 (component hn prime_38899171806337 n2 (by decide) (by rw [e]; decide))
  have f3 : 731762088686190817 ∈ S := by
    by_contra h
    have e := simple prime_731762088686190817 n3 (by decide) h
    exact h131 (component hn prime_731762088686190817 n3 (by decide) (by rw [e]; decide))
  have f4 : 7941317009635833532183463618657 ∈ S := by
    by_contra h
    have e := simple prime_7941317009635833532183463618657 n4 (by decide) h
    apply not_sq 3 Nat.prime_three (by decide) (by decide)
    exact collide hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_five,h5,hn.2.ne'⟩)
      (Nat.mem_primeFactors.mpr ⟨prime_7941317009635833532183463618657,n4,hn.2.ne'⟩)
      (by decide) (by decide) (by rw [e5]; decide) (by rw [e]; decide)
  have f1 : 58689313 ∈ S := by
    by_contra h
    have e := simple prime_58689313 n1 (by decide) h
    have d : 4339 ∣ n := component hn prime_58689313 n1 (by decide) (by rw [e]; decide)
    have f : 4339 ∈ S := by
      by_contra h4339
      have e4339 := simple (by norm_num : Nat.Prime 4339) d (by decide) h4339
      apply not_sq 5 Nat.prime_five (by decide) (by decide)
      exact collide hn (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19),h19,hn.2.ne'⟩)
        (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 4339),d,hn.2.ne'⟩)
        (by decide) (by decide) (by rw [e19]; decide) (by rw [e4339]; decide)
    let T : Finset ℕ := {4339,65537,4365089,38899171806337,731762088686190817,
      7941317009635833532183463618657}
    have sub : T ⊆ S := by
      simp only [T, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨f,f0,h4365,f2,f3,f4⟩
    have count := Finset.card_le_card sub
    have six : 6 ≤ S.card := by simpa only [show T.card = 6 by decide] using count
    have pos (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ)-2-S.card := by
      have hz' : (S.card : ℚ)+3 ≤ z := by exact_mod_cast (hpoint z hz).2
      linarith
    have low (z : ℕ) (hz : z ∈ S) : 1 ≤ (fun (k z : ℕ) => ((z : ℚ)+1)/((z : ℚ)-2-k)) S.card z := by
      change 1 ≤ ((z : ℚ)+1)/((z : ℚ)-2-S.card)
      rw [le_div_iff₀ (pos z hz)]
      have : 0 ≤ (S.card : ℚ) := Nat.cast_nonneg _
      linarith
    have ss : ({4339} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr f
    have mono := Finset.prod_le_prod_of_subset_of_one_le (f := (fun (k z : ℕ) => ((z : ℚ)+1)/((z : ℚ)-2-k)) S.card) ss
      (fun z hz => zero_le_one.trans (low z (ss hz)))
      (fun z hz _ => low z hz)
    have bound : (fun (k z : ℕ) => ((z : ℚ)+1)/((z : ℚ)-2-k)) S.card 4339 ≤ 2101/2097 := by simpa using mono.trans hW
    have bound := (div_le_iff₀ (pos 4339 f)).mp bound
    have six' : (6 : ℚ) ≤ S.card := by exact_mod_cast six
    norm_num at bound
    linarith
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨f0,h4365,f1,f2,f3,f4⟩

theorem another {S : Finset ℕ} (hc : ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S)
    (hY : (5001/5000 : ℚ) < ∏ z ∈ S, (1+5/(z : ℚ))) :
    (∃ z ∈ S, z ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)) ∧ 7 ≤ S.card := by
  classical
  have hi : ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ≠ S := by
    rintro rfl
    have h : (∏ z ∈ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ), (1+5/(z : ℚ))) ≤ (5001/5000 : ℚ) := by
      norm_num [Finset.prod_insert]
    exact (not_lt_of_ge h) hY
  have inc : ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hc,hi⟩
  obtain ⟨z,hz,hout⟩ := Finset.exists_of_ssubset inc
  refine ⟨⟨z,hz,hout⟩,?_⟩
  have cnt := Finset.card_lt_card inc
  have six : ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ).card = 6 := by decide
  omega

end Unitary607Support

namespace Unitary607Support

theorem seven_set {S : Finset ℕ} {q : ℕ} (hc : ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S) (hk : S.card = 7)
    (hq : q ∈ S) (hn : q ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)) : S = insert q ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) := by
  have hsub : insert q ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S := Finset.insert_subset hq hc
  have c : ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ).card = 6 := by decide
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_insert_of_notMem hn,c,hk])).symm

theorem seven_interval {q : ℕ} (hn : q ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)) (hpos : 128 ≤ q)
    (hW : ∏ z ∈ insert q ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ), (fun (k z : ℕ) => ((z : ℚ)+1)/((z : ℚ)-2-k)) 7 z ≤ 2101/2097)
    (hY : (5001/5000 : ℚ) < ∏ z ∈ insert q ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ), (1+5/(z : ℚ))) :
    5717 ≤ q ∧ q < 40828 := by
  rw [Finset.prod_insert hn] at hW hY
  have hd : 0 < (q : ℚ)-2-7 := by
    have : (128 : ℚ) ≤ q := by exact_mod_cast hpos
    linarith
  have hq : 0 < (q : ℚ) := by linarith
  change ((q : ℚ)+1)/((q : ℚ)-2-7) * _ ≤ _ at hW
  rw [div_mul_eq_mul_div, div_le_iff₀ hd] at hW
  rw [show 1+5/(q : ℚ) = ((q : ℚ)+5)/(q : ℚ) by field_simp,
    div_mul_eq_mul_div, lt_div_iff₀ hq] at hY
  norm_num [Finset.prod_insert] at hW hY
  constructor
  · by_contra! h
    have hq' : (q : ℚ) ≤ 5716 := by exact_mod_cast (show q ≤ 5716 by omega)
    linarith
  · by_contra! h
    have hq' : (40828 : ℚ) ≤ q := by exact_mod_cast h
    linarith

end Unitary607Support

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2
open Unitary607Support

def H1 : Prop :=
  ∀ q : ℕ, ∃ A : ℕ, 5717 ≤ q → q < 40828 →
    let S := insert q ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (fun (k z : ℕ) => ((z : ℚ)+1)/((z : ℚ)-2-k)) S.card p) ≤ 2101/2097 →
    (5001/5000 : ℚ) < ∏ p ∈ S, (1+5/(p : ℚ)) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 32 = 16 →
    n.factorization 65537 % 32 = 16 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S → 8 ≤ S.card → S.card = j.1.val → j.2.val ∈ S → j.2.val ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (fun (k z : ℕ) => ((z : ℚ)+1)/((z : ℚ)-2-k)) S.card p) ≤ 2101/2097 →
    (5001/5000 : ℚ) < ∏ p ∈ S, (1+5/(p : ℚ)) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 32 = 16 →
    n.factorization 65537 % 32 = 16 → padicValNat 2 n ≤ A


private lemma outside {q : ℕ} (h : q < 1738537) (hne : q ≠ 65537) : q ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro ha hb j
  obtain ⟨A, hA⟩ := ha j.2.val
  obtain ⟨B, hB⟩ := hb j
  refine ⟨max A B, ?_⟩
  intro n hn _ S hs hp hw _ h3 h5 h7 h19 _ _ _ h31 hlist h223 h607 hm hy _ h32 hF _ hk hq hne he h43
  have h23 : ¬ 23 ∣ n := fun h => (by decide : ¬ (23=2 ∨ 23=3 ∨ 23=5 ∨ 23=7 ∨ 23=19 ∨ 23=31 ∨ 23=223 ∨ 23=607))
    (hlist 23 (by decide) h (by decide))
  have h131 : ¬ 131 ∣ n := fun h => (by decide : ¬ (131=2 ∨ 131=3 ∨ 131=5 ∨ 131=7 ∨ 131=19 ∨ 131=31 ∨ 131=223 ∨ 131=607))
    (hlist 131 (by decide) h (by decide))
  have hc := forced_core hn hs hp hw h5 h19 h23 h131 hF he h43
  have hk7 := (another hc hy).2
  have hqc := outside j.2.isLt hne
  by_cases h : S.card = 7
  · have hS := seven_set hc h hq hqc
    have bounds := seven_interval hqc (hp _ hq).1 (by simpa only [← hS,h] using hw)
      (by simpa only [← hS] using hy)
    rw [hS] at hs hp hw hy
    exact (hA bounds.1 bounds.2 n hn hs hp hw hy h3 h5 h7 h19 h31 h223 h607 hlist hm h32 he).trans
      (le_max_left _ _)
  · exact (hB n hn S hs hc (lt_of_le_of_ne hk7 (Ne.symm h)) hk hq hqc hp hw hy h3 h5 h7 h19 h31 h223 h607
      hlist hm h32 he).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2
