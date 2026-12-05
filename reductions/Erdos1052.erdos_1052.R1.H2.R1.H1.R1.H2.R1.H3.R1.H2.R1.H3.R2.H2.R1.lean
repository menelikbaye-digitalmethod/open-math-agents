import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R2
import Mathlib

/-!
Let e and a be the exponents of five and two in n. Thirty values of t = v₂(e)
are impossible. At each surviving t, a prime dividing the primitive factor
5^(2^t)+1 has exact order 2^(t+1) for the base five. The same power of two
divides p−1 exactly, and every odd prime dividing p+1 is one modulo three.

Let P consist of the odd prime divisors of n other than five. For each
p in P congruent to one modulo three, v₂(p+1)+v₅(p+1) is even exactly when
p+1 has a prime factor in P congruent to two modulo three. H1 asks for the
bound when every such sum is odd. In H2 there is a unique exceptional p,
with a unique such factor. This forces a = 2 modulo 4 and v₅(2^a+1) odd.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R2.H2
-- Credit: @keithtyser

namespace FiveExponentCertificates

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem good_children {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1) * (1+5^e) * ∏ p ∈ P, (p+1) = 2^(a+1) * 5^e * ∏ p ∈ P, p)
    {p : ℕ} (hpm : p ∈ P) (hp12 : p % 12 = 1) (h5 : ¬5 ∣ p+1)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqd : q ∣ p+1) : q % 3 = 1 := by
  obtain ⟨nextP, _, unique, _, _, square, _, _⟩ := facts hP (hK5 e) E
  have hq5 : q ∉ ({5} : Finset ℕ) := by
    simpa only [Finset.mem_singleton] using (fun h : q = 5 => h5 (h ▸ hqd))
  let u := (p+1)/2
  have hu : p+1 = 2*u := by dsimp [u]; omega
  have hu2 : u % 2 = 1 := by dsimp [u]; omega
  have hu3 : u % 3 = 1 := by dsimp [u]; omega
  have huD : u ∣ p+1 := ⟨2, by omega⟩
  have hqu : q ∣ u := (hq.dvd_mul.mp (hu ▸ hqd)).resolve_left
    (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  have hq3 : q % 3 ≠ 0 := by
    intro hz
    have := (Nat.dvd_of_mod_eq_zero hz).trans hqu
    omega
  by_contra bad
  have badq : q % 3 = 2 := by omega
  obtain ⟨v, huv⟩ := hqu
  have hv3 : v % 3 = 2 := by
    rw [huv, Nat.mul_mod, badq] at hu3
    omega
  obtain ⟨r, hr, hrv, badr⟩ := exists_prime_mod3 v hv3
  have hru : r ∣ u := huv ▸ hrv.mul_left q
  have hrD := hru.trans huD
  have hr2 : r ≠ 2 := by rintro rfl; omega
  have hr5 : r ∉ ({5} : Finset ℕ) := by
    simpa only [Finset.mem_singleton] using (fun h : r = 5 => h5 (h ▸ hrD))
  have qP := nextP q hq hq2 hq5 p hpm hqd
  have rP := nextP r hr hr2 hr5 p hpm hrD
  have qr := unique 3 Nat.prime_three (by decide) (by decide)
    q qP r rP (by omega) (by omega)
  subst r
  have qq : q*q ∣ u := by rw [huv]; exact Nat.mul_dvd_mul_left q hrv
  exact square q hq hq2 hq5 p hpm (qq.trans huD)

theorem seed_mod_four {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : Even e) (hd : p ∣ 1+5^e) : p % 4 = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨i, rfl⟩ := he
  have h := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at h
  rw [pow_add] at h
  have hs : IsSquare (-1 : ZMod p) := by
    refine ⟨(5 : ZMod p)^i, ?_⟩
    linear_combination -h
  have h4 := ZMod.exists_sq_eq_neg_one_iff.mp hs
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  omega

-- Every odd prime child of a seed whose successor is coprime to five is one modulo three.
theorem seed_children {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (he : Even (n.factorization 5))
    (res : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+5^(n.factorization 5) → q%3=1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 1+5^(n.factorization 5))
    (h5 : ¬5 ∣ p+1) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqd : q ∣ p+1) : q % 3 = 1 := by
  have hp3 := res p hp hp2 hd
  have hp4 := seed_mod_four hp hp2 he hd
  have hp12 : p % 12 = 1 := by omega
  have hp5 : p ∉ ({5} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  obtain ⟨hP, _, E⟩ := setup hn hs
  obtain ⟨_, _, _, _, _, _, seed, _⟩ := facts hP (hK5 _) E
  exact good_children hP E (seed p hp hp2 hp5 hd) hp12 h5 hq hq2 hqd

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R2

-- The remainder at each step is less than m, even when the exponent is large.
theorem square_test (m k : ℕ)
    (h : ((Nat.rec (5 % m) (fun _ r => (r * r) % m) k) + 1) % m = 0) :
    m ∣ 1 + 5 ^ (2 ^ k) := by
  have eval (i : ℕ) : Nat.rec (5 % m) (fun _ r => (r * r) % m) i = 5 ^ (2 ^ i) % m := by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [ih, pow_succ 2 i, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
  rw [Nat.add_comm]
  apply Nat.dvd_of_mod_eq_zero
  simpa only [eval, Nat.mod_add_mod] using h

theorem exclude_layer {e : ℕ}
    (hr : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ e → p % 3 = 1)
    (m k : ℕ) (hodd : m % 2 = 1) (hthree : m % 3 = 2)
    (hc : ((Nat.rec (5 % m) (fun _ r => (r * r) % m) k) + 1) % m = 0) :
    e % (2 * 2 ^ k) ≠ 2 ^ k := by
  exact bad_factor hr (by omega) hthree (square_test m k hc)

-- Odd divisors tabulated by Wilfrid Keller in the base-five generalized Fermat table.
-- Each case checks its own divisor and remainder in the Lean kernel.
set_option maxHeartbeats 2000000 in
theorem high_layers {e k : ℕ}
    (hr : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ e → p % 3 = 1)
    (hk : k ∈ ({32, 33, 36, 40, 41, 45, 47, 50, 53, 54, 58, 59, 60, 63, 72, 73, 77, 81, 82, 89, 99, 101, 111, 112, 120} : Finset ℕ)) :
    e % (2 * 2 ^ k) ≠ 2 ^ k := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_layer hr 6098853560321 32 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 1060810742623633409 33 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 2748779069441 36 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 4186940278571009 40 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 96757023244289 41 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 9147936743096321 45 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 1031077109269547450368001 47 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 2263502417316970233857 50 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 180143985094819841 53 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 943450078738590466049 54 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 719347565350342765620232193 58 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 68022014191948151252819378177 59 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 2749279678315579435909121 60 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 1370119519862759413459714049 63 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 145125991240931518593933411082043393 72 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 188894659314785808547841 73 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 4528333888821497231155658753 77 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 24602281904874067867558485144503320577 81 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 193428131138340667952988161 82 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 2400856257535518792109527899318517761 89 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 457621866682390813940309857140737 99 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 247695096994287553674192139310533867963678721 101 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 3003587963756641738276036211563948933121 111 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 90680293198185686087465687977951485717139947521 112 (by decide) (by decide) (by decide +kernel)
  · exact exclude_layer hr 43663604174447192140447545801546923291729100537857 120 (by decide) (by decide) (by decide +kernel)

theorem prime_31233002176513 : Nat.Prime 31233002176513 := by
  refine lucas_primality 31233002176513 (13 : ZMod 31233002176513) (by reduce_mod_char) (fun q hq hd => ?_)
  have eqn : 31233002176513 - 1 = [2 ^ 35, 3 ^ 2, 101 ^ 1].prod := by norm_num
  rw [eqn] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl <;>
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_4320133940751070396417 : Nat.Prime 4320133940751070396417 := by
  refine lucas_primality 4320133940751070396417 (13 : ZMod 4320133940751070396417) (by reduce_mod_char) (fun q hq hd => ?_)
  have eqn : 4320133940751070396417 - 1 = [2 ^ 36, 3 ^ 1, 7 ^ 1, 11 ^ 2, 29 ^ 1, 379 ^ 1, 2251 ^ 1].prod := by norm_num
  rw [eqn] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_293569604616193 : Nat.Prime 293569604616193 := by
  refine lucas_primality 293569604616193 (10 : ZMod 293569604616193) (by reduce_mod_char) (fun q hq hd => ?_)
  have eqn : 293569604616193 - 1 = [2 ^ 40, 3 ^ 1, 89 ^ 1].prod := by norm_num
  rw [eqn] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl <;>
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_218600503787913217 : Nat.Prime 218600503787913217 := by
  refine lucas_primality 218600503787913217 (7 : ZMod 218600503787913217) (by reduce_mod_char) (fun q hq hd => ?_)
  have eqn : 218600503787913217 - 1 = [2 ^ 45, 3 ^ 1, 19 ^ 1, 109 ^ 1].prod := by norm_num
  rw [eqn] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_221360928884514619393 : Nat.Prime 221360928884514619393 := by
  refine lucas_primality 221360928884514619393 (10 : ZMod 221360928884514619393) (by reduce_mod_char) (fun q hq hd => ?_)
  have eqn : 221360928884514619393 - 1 = [2 ^ 66, 3 ^ 1].prod := by norm_num
  rw [eqn] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl <;>
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem indirect_layers {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : Even (n.factorization 5))
    (res : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+5^(n.factorization 5) → q%3=1)
    (hk : k ∈ ([34,35,39,44,65] : List ℕ)) : n.factorization 5 % (2*2^k) ≠ 2^k := by
  intro cls
  have block (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (h5 : ¬5∣p+1)
      (hq : q.Prime) (hq2 : q ≠ 2) (hqd : q∣p+1) (bad : q%3=2)
      (cert : (Nat.rec (5%p) (fun _ x => (x*x)%p) k + 1)%p=0) : False := by
    have hd := (square_test p k cert).trans (one_add_pow_dvd_of_odd_mul cls)
    have := seed_children hn hs he res hp hp2 hd h5 hq hq2 hqd
    omega
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact block 31233002176513 59 prime_31233002176513 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact block 4320133940751070396417 11177 prime_4320133940751070396417 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact block 293569604616193 23 prime_293569604616193 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact block 218600503787913217 59 prime_218600503787913217 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact block 221360928884514619393 29 prime_221360928884514619393 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)


theorem sieve {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : Even (n.factorization 5))
    (res : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+5^(n.factorization 5) → q%3=1)
    (hk : k ∈ ({32,33,34,35,36,39,40,41,44,45,47,50,53,54,58,59,60,63,65,72,73,77,81,82,89,99,101,111,112,120} : Finset ℕ)) :
    n.factorization 5 % (2*2^k) ≠ 2^k := by
  by_cases hd : k ∈ ({32,33,36,40,41,45,47,50,53,54,58,59,60,63,72,73,77,81,82,89,99,101,111,112,120} : Finset ℕ)
  · exact high_layers res hd
  · apply indirect_layers hn hs he res
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    tauto

end FiveExponentCertificates


namespace FiveParityBudget

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem strip_two_five {m : ℕ} (hm : m ≠ 0) :
    ∃ w, 2 ^ padicValNat 2 m * 5 ^ padicValNat 5 m * w = m ∧ ¬2∣w ∧ ¬5∣w := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let u := m.divMaxPow 2
  let w := u.divMaxPow 5
  have f : 2 ^ padicValNat 2 m * u = m := Nat.pow_padicValNat_mul_divMaxPow 2 m
  have hu : u ≠ 0 := fun h => hm (by simpa [h] using f.symm)
  have h2 : ¬2∣u := Nat.not_dvd_divMaxPow (by decide) hm
  have g : 5 ^ padicValNat 5 u * w = u := Nat.pow_padicValNat_mul_divMaxPow 5 u
  have same : padicValNat 5 u = padicValNat 5 m := by
    conv_rhs => rw [← f, padicValNat.mul (by positivity) hu]
    rw [padicValNat.eq_zero_of_not_dvd (show ¬5 ∣ 2 ^ padicValNat 2 m from
      fun h => (by decide : ¬5∣2) (Nat.prime_five.dvd_of_dvd_pow h)), zero_add]
  refine ⟨w, ?_, ?_, Nat.not_dvd_divMaxPow (by decide) hu⟩
  · rw [← same, Nat.mul_assoc, g, f]
  · exact fun hw => h2 (hw.trans (g ▸ dvd_mul_left _ _))

theorem even_balance_iff_bad_child {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1) * (1+5^e) * ∏ p ∈ P, (p+1) = 2^(a+1) * 5^e * ∏ p ∈ P, p)
    {p : ℕ} (hpm : p ∈ P) (hp3 : p%3=1) :
    Even (padicValNat 2 (p+1) + padicValNat 5 (p+1)) ↔
      ∃ q ∈ P, q%3=2 ∧ q≠5 ∧ q∣p+1 := by
  obtain ⟨parent, _, unique, _, _, square, _, _⟩ := facts hP (hK5 e) E
  let b := padicValNat 2 (p+1)
  let c := padicValNat 5 (p+1)
  change Even (b+c) ↔ _
  obtain ⟨w, hw, h2, h5⟩ := strip_two_five (m := p+1) (by omega)
  change 2^b * 5^c * w = p+1 at hw
  have wd : w ∣ p+1 := hw ▸ dvd_mul_left _ _
  have coeff : 2^b * 5^c ≡ 2^(b+c) [MOD 3] := by
    rw [pow_add]
    exact ((show 5 ≡ 2 [MOD 3] by decide).pow c).mul_left _
  have bad_of (v : ℕ) (hv : v ∣ w) (hv3 : v%3=2) : ∃ q ∈ P, q%3=2 ∧ q≠5 ∧ q∣v := by
    obtain ⟨q, hq, hd, hm⟩ := exists_prime_mod3 v hv3
    have qw := hd.trans hv
    have q2 : q≠2 := by rintro rfl; exact h2 qw
    have q5 : q≠5 := by rintro rfl; exact h5 qw
    exact ⟨q, parent q hq q2 (by simpa using q5) p hpm (qw.trans wd), hm, q5, hd⟩
  constructor
  · rintro ⟨j,hj⟩
    have pw : 2^(b+c) ≡ 1 [MOD 3] := by
      rw [hj, ← two_mul, pow_mul]
      simpa only [one_pow] using (show 2^2 ≡ 1 [MOD 3] by decide).pow j
    have wm : w%3=2 := by
      have mm := congrArg (·%3) hw
      rw [Nat.mul_mod, show (2^b*5^c)%3=1 from coeff.trans pw] at mm
      omega
    obtain ⟨q,hq,hq3,hq5,qd⟩ := bad_of w (dvd_refl _) wm
    exact ⟨q,hq,hq3,hq5,qd.trans wd⟩
  · rintro ⟨q,hq,hq3,hq5,qd⟩
    by_contra no
    have odd_sum : Odd (b+c) := Nat.odd_iff.mpr (by rw [Nat.even_iff] at no; omega)
    obtain ⟨j,hj⟩ := odd_sum
    have pw : 2^(b+c) ≡ 2 [MOD 3] := by
      rw [hj, pow_succ, pow_mul]
      simpa only [one_pow,one_mul] using ((show 2^2 ≡ 1 [MOD 3] by decide).pow j).mul_right 2
    have wm : w%3=1 := by
      have mm := congrArg (·%3) hw
      rw [Nat.mul_mod, show (2^b*5^c)%3=2 from coeff.trans pw] at mm
      omega
    have prime := (hP q hq).1
    have not_power (x j : ℕ) (h : x.Prime) (hne : q≠x) : ¬q∣x^j :=
      fun hh => hne ((Nat.prime_dvd_prime_iff_eq prime h).mp (prime.dvd_of_dvd_pow hh))
    have qw : q∣w := by
      rw [←hw] at qd
      exact (prime.dvd_mul.mp qd).resolve_left (fun h =>
        (prime.dvd_mul.mp h).elim (not_power 2 b Nat.prime_two (hP q hq).2)
          (not_power 5 c Nat.prime_five hq5))
    obtain ⟨v,hv⟩ := qw
    have vd : v∣w := hv ▸ dvd_mul_left _ _
    have v3 : v%3=2 := by rw [hv,Nat.mul_mod,hq3] at wm; omega
    obtain ⟨r,hr,hr3,_,rd⟩ := bad_of v vd v3
    have eq := unique 3 Nat.prime_three (by decide) (by decide) r hr q hq (by omega) (by omega)
    subst r
    have qq : q*q ∣ w := by rw [hv]; exact Nat.mul_dvd_mul_left q rd
    exact square q prime (hP q hq).2 (by simpa using hq5) p hpm (qq.trans wd)

theorem even_balance_unique {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1) * (1+5^e) * ∏ p ∈ P, (p+1) = 2^(a+1) * 5^e * ∏ p ∈ P, p)
    {p r : ℕ} (hp : p ∈ P) (hr : r ∈ P) (hp3 : p%3=1) (hr3 : r%3=1)
    (hv : Even (padicValNat 2 (p+1) + padicValNat 5 (p+1)))
    (hw : Even (padicValNat 2 (r+1) + padicValNat 5 (r+1))) : p=r := by
  obtain ⟨q,hq,q3,q5,qd⟩ := (even_balance_iff_bad_child hP E hp hp3).mp hv
  obtain ⟨s,hs,s3,_,sd⟩ := (even_balance_iff_bad_child hP E hr hr3).mp hw
  obtain ⟨_,_,unique,_⟩ := facts hP (hK5 e) E
  have eq := unique 3 Nat.prime_three (by decide) (by decide) s hs q hq (by omega) (by omega)
  subst s
  exact unique q (hP _ hq).1 (hP _ hq).2 (by simpa using q5) p hp r hr qd sd

theorem even_balance_binary_source {a e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1) * (1+5^e) * ∏ p ∈ P, (p+1) = 2^(a+1) * 5^e * ∏ p ∈ P, p)
    (hpP : p ∈ P) (hp3 : p%3=1) (ha : 0<a)
    (hv : Even (padicValNat 2 (p+1) + padicValNat 5 (p+1))) :
    a%4=2 ∧ Odd (padicValNat 5 (2^a+1)) := by
  let X := 2^a+1
  change a%4=2 ∧ Odd (padicValNat 5 X)
  obtain ⟨q,hq,hq3,hq5,hqd⟩ := (even_balance_iff_bad_child hP E hpP hp3).mp hv
  obtain ⟨_,binary,unique,separate,_⟩ := facts hP (hK5 e) E
  have ea : Even a := by
    apply Nat.even_iff.mpr
    by_contra bad
    have hthree := three_dvd_two_pow_add_one (m:=a) (by omega)
    exact separate 3 Nat.prime_three (by decide) (by decide) hthree q hq (by omega)
  have X3 : X % 3 = 2 := by
    obtain ⟨j, hj⟩ := ea
    have mm : 2^a ≡ 1 [MOD 3] := by
      rw [hj, ← two_mul, pow_mul]
      simpa only [one_pow] using (show 2^2 ≡ 1 [MOD 3] by decide).pow j
    change 2^a % 3 = 1 at mm
    dsimp [X]; omega
  have Xodd : X % 2 = 1 := by
    have h := dvd_pow_self 2 (by omega : a ≠ 0)
    dsimp [X]; omega
  have no_bad (r : ℕ) (hr : r.Prime) (hrd : r ∣ X) (hr5 : r ≠ 5) (hr3 : r%3 = 2) : False := by
    have hr2 : r ≠ 2 := by rintro rfl; omega
    have rP := binary r hr hr2 (by simpa using hr5) hrd
    have eq := unique 3 Nat.prime_three (by decide) (by decide) r rP q hq (by omega) (by omega)
    subst r
    exact separate q hr hr2 (by simpa using hq5) hrd p hpP hqd
  have vOdd : Odd (padicValNat 5 X) := by
    rw [Nat.odd_iff]
    by_contra h
    have vv : Even (padicValNat 5 X) := Nat.even_iff.mpr (by omega)
    let z := X.divMaxPow 5
    have eq : 5 ^ padicValNat 5 X * z = X := Nat.pow_padicValNat_mul_divMaxPow 5 X
    have zX : z ∣ X := eq ▸ dvd_mul_left _ _
    have z5 : ¬5 ∣ z := Nat.not_dvd_divMaxPow (by decide) (by omega)
    obtain ⟨i, hi⟩ := vv
    have pow3 : 5 ^ padicValNat 5 X ≡ 1 [MOD 3] := by
      rw [hi, ← two_mul, pow_mul]
      simpa only [one_pow] using (show 5^2 ≡ 1 [MOD 3] by decide).pow i
    have z3 : z % 3 = 2 := by
      rw [← eq, Nat.mul_mod, show 5 ^ padicValNat 5 X % 3 = 1 from pow3] at X3
      omega
    obtain ⟨r, hr, hrd, hr3⟩ := exists_prime_mod3 z z3
    exact no_bad r hr (hrd.trans zX) (by rintro rfl; exact z5 hrd) hr3
  refine ⟨?_, vOdd⟩
  have h5 : 5 ∣ X := by
    by_contra h
    rw [padicValNat.eq_zero_of_not_dvd h] at vOdd
    exact (by decide : ¬ Odd 0) vOdd
  by_contra h
  have em := Nat.even_iff.mp ea
  obtain ⟨j,hj⟩ : 4 ∣ a := by omega
  have mod5 : 2^a ≡ 1 [MOD 5] := by
    rw [hj, pow_mul]
    simpa only [one_pow] using (show 2^4 ≡ 1 [MOD 5] by decide).pow j
  change 2^a % 5 = 1 at mod5
  change 5 ∣ 2^a+1 at h5
  omega

end FiveParityBudget

namespace FiveHeight

lemma nonsquare_five {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : p % 5 = 2 ∨ p % 5 = 3) : ¬ IsSquare (5 : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hres : (p : ZMod 5) = 2 ∨ (p : ZMod 5) = 3 := by
    rcases h with h | h
    · left
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      exact h
    · right
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      exact h
  intro hsq
  have hh := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p)
    (by decide) hp2).mpr hsq
  rcases hres with h | h <;> rw [h] at hh
  · exact (by decide : ¬ IsSquare (2 : ZMod 5)) hh
  · exact (by decide : ¬ IsSquare (3 : ZMod 5)) hh

theorem primitive_height {p t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdiv : p ∣ 5 ^ (2 ^ t) + 1) (h5 : p % 5 = 2 ∨ p % 5 = 3) :
    orderOf (5 : ZMod p) = 2 ^ (t+1) ∧
    2 ^ (t+1) ∣ p-1 ∧ ¬ 2 ^ (t+2) ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hsum : (5 : ZMod p) ^ (2 ^ t) + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  have hneg : (5 : ZMod p) ^ (2 ^ t) = -1 := by linear_combination hsum
  have hne : (5 : ZMod p) ^ (2 ^ t) ≠ 1 := by
    intro he
    have hz : (2 : ZMod p) = 0 := by linear_combination hsum - he
    have hpdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpdiv)
  have hord : orderOf (5 : ZMod p) = 2 ^ (t+1) := by
    apply orderOf_eq_prime_pow hne
    rw [pow_succ 2 t, pow_mul, hneg]
    norm_num
  have hunit : (5 : ZMod p) ≠ 0 := by
    intro hz
    have h := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using hz)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h
    omega
  refine ⟨hord, hord ▸ ZMod.orderOf_dvd_card_sub_one hunit, ?_⟩
  rintro ⟨k, hk⟩
  have heq : p / 2 = 2 ^ (t+1) * k := by
    rw [show 2 ^ (t+2) * k = 2 * (2 ^ (t+1) * k) by ring] at hk
    have := hp.pos
    omega
  apply nonsquare_five hp hp2 h5
  apply (ZMod.euler_criterion p hunit).mpr
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [hord, heq]
  exact dvd_mul_right _ _

-- If an odd product is a nonsquare unit modulo 5, at least one prime factor is too.
lemma nonsquare_product (l : List ℕ)
    (hs : ∀ x ∈ l, x % 5 ≠ 2 ∧ x % 5 ≠ 3) :
    l.prod % 5 = 0 ∨ l.prod % 5 = 1 ∨ l.prod % 5 = 4 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := hs x (by simp)
    have hx' : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 4 := by omega
    have hl := ih (fun y hy => hs y (by simp [hy]))
    rw [List.prod_cons, Nat.mul_mod]
    rcases hx' with h | h | h <;> rcases hl with h' | h' | h' <;> rw [h,h'] <;> decide

theorem exists_primitive_height (t : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ 5 ^ (2^t) + 1 ∧
      (p % 5 = 2 ∨ p % 5 = 3) ∧ orderOf (5 : ZMod p) = 2 ^ (t+1) ∧
      2 ^ (t+1) ∣ p-1 ∧ ¬ 2 ^ (t+2) ∣ p-1 := by
  have hn4 : 5 ^ (2^t) % 4 = 1 := by
    simpa [Nat.ModEq] using (show Nat.ModEq 4 5 1 by decide).pow (2^t)
  have hd : 2 ∣ 5 ^ (2^t) + 1 := by omega
  obtain ⟨m, hm⟩ := hd
  have hn5 : 5 ^ (2^t) % 5 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_pow_self 5 (pow_ne_zero t (by decide : (2:ℕ) ≠ 0)))
  have hodd : ¬ 2 ∣ m := by omega
  have hm5 : m % 5 = 3 := by omega
  have hm0 : m ≠ 0 := by omega
  have exists_prime : ∃ p ∈ m.primeFactorsList, p % 5 = 2 ∨ p % 5 = 3 := by
    by_contra! h
    have hh := nonsquare_product m.primeFactorsList h
    rw [Nat.prod_primeFactorsList hm0] at hh
    omega
  obtain ⟨p, hp, h5⟩ := exists_prime
  have hpr := Nat.prime_of_mem_primeFactorsList hp
  have hpm := Nat.dvd_of_mem_primeFactorsList hp
  have hp2 : p ≠ 2 := fun eq => hodd (eq ▸ hpm)
  have hseed : p ∣ 5 ^ (2^t) + 1 := hm ▸ hpm.mul_left 2
  exact ⟨p, hpr, hp2, hseed, h5, primitive_height hpr hp2 hseed h5⟩

end FiveHeight


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R2_H2_R1

lemma exact_layer (e : ℕ) (he : e ≠ 0) :
    e % (2 * 2 ^ (e.factorization 2)) = 2 ^ (e.factorization 2) := by
  let t := e.factorization 2
  change e % (2 * 2 ^ t) = 2 ^ t
  obtain ⟨k, hk⟩ := Nat.ordProj_dvd e 2
  change e = 2 ^ t * k at hk
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ho
  · have hd : 2 ^ (t+1) ∣ e := ⟨j, by rw [hk, hj, pow_succ]; ring⟩
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization he).mp hd
    change t + 1 ≤ t at hle
    omega
  · rw [hk, Nat.mul_comm 2 (2^t), Nat.mul_mod_mul_left, Nat.odd_iff.mp ho, Nat.mul_one]

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let t := e.factorization 2
    let seed := fun p : ℕ => p.Prime ∧ p ≠ 2 ∧ p ∣ 1 + 5 ^ e
    let P := (n.primeFactors.erase 2).erase 5
    let ordinary := fun p : ℕ => p ∈ P ∧ p % 3 = 1
    let weight := fun p : ℕ => padicValNat 2 (p+1) + padicValNat 5 (p+1)
    let child := fun p : ℕ => ∃ q ∈ P, q % 3 = 2 ∧ q ∣ p+1
    Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    29 ≤ t → t ∉ ({32,33,34,35,36,39,40,41,44,45,47,50,53,54,58,59,60,63,65,72,73,77,81,82,89,99,101,111,112,120} : Finset ℕ) →
    (∀ p, seed p → p % 3 = 1) →
    (∃ p : ℕ, seed p ∧ p ∣ 5 ^ (2 ^ t) + 1 ∧ (p % 5 = 2 ∨ p % 5 = 3) ∧
      ¬ IsSquare (5 : ZMod p) ∧ orderOf (5 : ZMod p) = 2 ^ (t+1) ∧
      2 ^ (t+1) ∣ p-1 ∧ ¬ 2 ^ (t+2) ∣ p-1 ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q % 3 = 1)) →
    (Odd a → ∀ d, d ∣ a → d % 6 = 1) → a % 14 ≠ 7 →
    (∀ r ∈ ({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ), a % 2 ^ (r+1) ≠ 2 ^ r) →
    (∀ p, ordinary p → Odd (weight p) ∧ ¬ child p) → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let t := e.factorization 2
    let seed := fun p : ℕ => p.Prime ∧ p ≠ 2 ∧ p ∣ 1 + 5 ^ e
    let P := (n.primeFactors.erase 2).erase 5
    let ordinary := fun p : ℕ => p ∈ P ∧ p % 3 = 1
    let weight := fun p : ℕ => padicValNat 2 (p+1) + padicValNat 5 (p+1)
    let child := fun p : ℕ => ∃ q ∈ P, q % 3 = 2 ∧ q ∣ p+1
    Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    29 ≤ t → t ∉ ({32,33,34,35,36,39,40,41,44,45,47,50,53,54,58,59,60,63,65,72,73,77,81,82,89,99,101,111,112,120} : Finset ℕ) →
    (∀ p, seed p → p % 3 = 1) →
    (∃ p : ℕ, seed p ∧ p ∣ 5 ^ (2 ^ t) + 1 ∧ (p % 5 = 2 ∨ p % 5 = 3) ∧
      ¬ IsSquare (5 : ZMod p) ∧ orderOf (5 : ZMod p) = 2 ^ (t+1) ∧
      2 ^ (t+1) ∣ p-1 ∧ ¬ 2 ^ (t+2) ∣ p-1 ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q % 3 = 1)) →
    (∃ s q, ordinary s ∧ Even (weight s) ∧ q ∈ P ∧ q % 3 = 2 ∧ q ∣ s+1 ∧
      (∀ r ∈ P, r % 3 = 2 → r = q) ∧
      (∀ p, ordinary p → p ≠ s → Odd (weight p) ∧ ¬ child p)) →
    a % 4 = 2 → Odd (padicValNat 5 (2 ^ a + 1)) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hs hepos he _ hodd h14 har res high
  let a := padicValNat 2 n
  let e := n.factorization 5
  let t := e.factorization 2
  let seed := fun p : ℕ => p.Prime ∧ p ≠ 2 ∧ p ∣ 1 + 5 ^ e
  have en : e ≠ 0 := by dsimp [e]; omega
  have t29 : 29 ≤ t :=
    (Nat.prime_two.pow_dvd_iff_le_factorization en).mp (show 2 ^ 29 ∣ e from high)
  have cls : e % (2 * 2 ^ t) = 2 ^ t := exact_layer e en
  have survives : t ∉ ({32,33,34,35,36,39,40,41,44,45,47,50,53,54,58,59,60,63,65,72,73,77,81,82,89,99,101,111,112,120} : Finset ℕ) := fun ht =>
    FiveExponentCertificates.sieve hn hs he res ht cls
  have good (p : ℕ) (hp : seed p) : p % 3 = 1 := res p hp.1 hp.2.1 hp.2.2
  obtain ⟨p, hp, hp2, hpd, h5, order, dv, ndv⟩ := FiveHeight.exists_primitive_height t
  have hseed : seed p := by
    refine ⟨hp, hp2, ?_⟩
    exact (show p ∣ 1 + 5 ^ (2 ^ t) by simpa only [add_comm 1] using hpd).trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul cls)
  have h5n : ¬ 5 ∣ p+1 := by rcases h5 with h | h <;> omega
  have witness : ∃ p : ℕ, seed p ∧ p ∣ 5 ^ (2 ^ t) + 1 ∧ (p % 5 = 2 ∨ p % 5 = 3) ∧
      ¬ IsSquare (5 : ZMod p) ∧ orderOf (5 : ZMod p) = 2 ^ (t+1) ∧
      2 ^ (t+1) ∣ p-1 ∧ ¬ 2 ^ (t+2) ∣ p-1 ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q % 3 = 1) := by
    refine ⟨p, hseed, hpd, h5, FiveHeight.nonsquare_five hp hp2 h5, order, dv, ndv, ?_⟩
    intro q hq hq2 hqd
    exact FiveExponentCertificates.seed_children hn hs he res hp hp2 hseed.2.2 h5n hq hq2 hqd
  change a ≤ max A B
  by_cases hz : a = 0
  · exact hz ▸ Nat.zero_le _
  let P := (n.primeFactors.erase 2).erase 5
  let ordinary := fun p : ℕ => p ∈ P ∧ p % 3 = 1
  let weight := fun p : ℕ => padicValNat 2 (p+1) + padicValNat 5 (p+1)
  let child := fun p : ℕ => ∃ q ∈ P, q % 3 = 2 ∧ q ∣ p+1
  have P_eq : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) = P := by
    ext r
    simp [P, and_comm]
  obtain ⟨hP, h5P, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn hs
  rw [P_eq] at hP h5P E
  have iff_child (r : ℕ) (hr : ordinary r) : Even (weight r) ↔ child r := by
    have iff0 := FiveParityBudget.even_balance_iff_bad_child hP E hr.1 hr.2
    constructor
    · intro h
      obtain ⟨q, hq, qt, _, hd⟩ := iff0.mp h
      exact ⟨q, hq, qt, hd⟩
    · rintro ⟨q, hq, qt, hd⟩
      exact iff0.mpr ⟨q, hq, qt, (fun eq => h5P (eq ▸ hq)), hd⟩
  have regular (r : ℕ) (hr : ordinary r) (h : ¬ Even (weight r)) :
      Odd (weight r) ∧ ¬ child r :=
    ⟨Nat.not_even_iff_odd.mp h, fun hc => h ((iff_child r hr).mpr hc)⟩
  by_cases ex : ∃ s, ordinary s ∧ Even (weight s)
  · obtain ⟨s, hs1, hev⟩ := ex
    obtain ⟨q, hq, q3, qd⟩ := (iff_child s hs1).mp hev
    obtain ⟨_, _, unique, _⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 _) E
    have only_child (r : ℕ) (hr : r ∈ P) (r3 : r % 3 = 2) : r = q :=
      unique 3 Nat.prime_three (by decide) (by decide) r hr q hq (by omega) (by omega)
    have others (r : ℕ) (hr : ordinary r) (hne : r ≠ s) : Odd (weight r) ∧ ¬ child r := by
      apply regular r hr
      intro hev'
      exact hne (FiveParityBudget.even_balance_unique hP E hr.1 hs1.1 hr.2 hs1.2 hev' hev)
    obtain ⟨amod, a5⟩ := FiveParityBudget.even_balance_binary_source hP E hs1.1 hs1.2
      (Nat.pos_of_ne_zero hz) hev
    exact (hB n hn hs t29 survives good witness ⟨s, q, hs1, hev, hq, q3, qd, only_child, others⟩
      amod a5).trans (le_max_right _ _)
  · have allreg (r : ℕ) (hr : ordinary r) : Odd (weight r) ∧ ¬ child r :=
      regular r hr (fun hev => ex ⟨r, hr, hev⟩)
    exact (hA n hn hs t29 survives good witness hodd h14 har allreg).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R2_H2_R1
