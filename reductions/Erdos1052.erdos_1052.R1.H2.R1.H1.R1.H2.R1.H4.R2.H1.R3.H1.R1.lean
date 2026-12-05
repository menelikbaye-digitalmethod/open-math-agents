import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3
import Mathlib.Tactic
import Mathlib.NumberTheory.LucasPrimality

/-! The binary valuation eight is impossible and five additional dyadic classes of the 257 exponent are excluded. The remaining supplier sum is split into the number of suppliers and their individual multiplicities. Modular recurrence adapted from desk note #221937 (dalenz50010); the order-based primality certificate and new obstructions are proved below. -/


namespace R257Next
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

-- Modular repeated squaring certificate: no large power needs evaluation.
theorem mod_power (p t : ℕ) : 257^(2^t)%p = (Nat.rec (motive := fun _ => ℕ) (257 % p) (fun _ r => r^2 % p) t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ (2:ℕ) t,pow_mul,Nat.pow_mod,ih]

theorem certificate {p t : ℕ} (h : (1+(Nat.rec (motive := fun _ => ℕ) (257 % p) (fun _ r => r^2 % p) t))%p=0) :
    p ∣ 1+257^(2^t) := by
  apply Nat.dvd_of_mod_eq_zero
  rw [←mod_power, Nat.add_mod_mod] at h
  exact h

theorem divides {p t e : ℕ} (h : e%(2*2^t)=2^t)
    (cert : (1+(Nat.rec (motive := fun _ => ℕ) (257 % p) (fun _ r => r^2 % p) t))%p=0) : p ∣ 1+257^e :=
  (certificate cert).trans (one_add_pow_dvd_of_odd_mul h)

-- Any odd divisor of this Fermat-type number is 1 modulo the corresponding power of 2.
theorem root_mod {q t : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1+257^(2^t)) : 2^(t+1) ∣ q-1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have hlt : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm hq2)
  have hz : ((1+257^(2^t) : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hx : (257 : ZMod q)^(2^t) = -1 := by
    linear_combination hz
  have hn : (-1 : ZMod q) ≠ 1 := by
    intro he
    have hzero : (2 : ZMod q) = 0 := by linear_combination -he
    have hc : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast hzero
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 q).mp hc)
    omega
  have horder : orderOf (257 : ZMod q) = 2^(t+1) :=
    orderOf_eq_prime_pow (p := 2) (n := t)
      (by rw [hx]; exact hn)
      (by rw [pow_succ (2:ℕ) t,pow_mul,hx]; norm_num)
  have hnonzero : (257 : ZMod q) ≠ 0 := by
    intro he
    rw [he,zero_pow (by positivity : 2^t ≠ 0)] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  rw [← horder]
  exact ZMod.orderOf_dvd_card_sub_one hnonzero

-- A Proth-style primality certificate, derived from the order condition.
theorem root_prime {p t : ℕ} (hp : 2 < p) (hodd : p%2=1)
    (hs : p < (2^(t+1)+1)^2) (hd : p ∣ 1+257^(2^t)) : p.Prime := by
  by_contra hn
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ p := Nat.minFac_dvd p
  have hq2 : q ≠ 2 := by
    intro he
    rw [he] at hqd
    omega
  have hsq : q^2 ≤ p := Nat.minFac_sq_le_self (by omega) hn
  have hm := root_mod (t := t) hq hq2 (hqd.trans hd)
  have hpos : 0 < q-1 := by have := hq.two_le; omega
  have hle := Nat.le_of_dvd hpos hm
  have hlarge : 2^(t+1)+1 ≤ q := by omega
  have hs2 : (2^(t+1)+1)^2 ≤ q^2 := Nat.pow_le_pow_left hlarge 2
  exact (not_lt_of_ge (hs2.trans hsq)) hs

theorem primes :
    Nat.Prime 409993217 ∧ Nat.Prime 26214401 ∧ Nat.Prime 163577857 ∧
    Nat.Prime 10410262529 ∧ Nat.Prime 2717908993 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact root_prime (t:=17) (by decide) (by decide) (by decide) (certificate (t:=17) (by decide +kernel))
  · exact root_prime (t:=18) (by decide) (by decide) (by decide) (certificate (t:=18) (by decide +kernel))
  · exact root_prime (t:=20) (by decide) (by decide) (by decide) (certificate (t:=20) (by decide +kernel))
  · exact root_prime (t:=21) (by decide) (by decide) (by decide) (certificate (t:=21) (by decide +kernel))
  · exact root_prime (t:=24) (by decide) (by decide) (by decide) (certificate (t:=24) (by decide +kernel))
end R257Next
namespace R257Next
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem five_exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257) :
    let e := n.factorization 257
    e % 262144 ≠ 131072 ∧
    e % 524288 ≠ 262144 ∧
    e % 2097152 ≠ 1048576 ∧
    e % 4194304 ≠ 2097152 ∧
    e % 33554432 ≠ 16777216 := by
  let e := n.factorization 257
  have ps : Nat.Prime 257 := by norm_num
  have sq := ((only 257).mpr rfl).2.2
  have in257 := Nat.mem_primeFactors.mpr ⟨ps,(dvd_pow_self 257 (by decide : (2:ℕ)≠0)).trans sq,hn.2.ne'⟩
  have hs : ∀ r ∈ n.primeFactors, r≠2 → r≠257 → n.factorization r=1 := by
    intro r hr h2 h257
    have p := Nat.prime_of_mem_primeFactors hr
    have pos := p.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬2 ≤ n.factorization r := fun l =>
      h257 ((only r).mp ⟨p,h2,(p.pow_dvd_iff_le_factorization hn.2.ne').mpr l⟩)
    omega
  obtain ⟨hp,E⟩ := kernel_balance_one hn in257 (by decide) hs
  have hK : ∀ q : ℕ, q.Prime → q ∣ 257^e → q ∈ ({257}:Finset ℕ) := prime_dvd_prime_pow ps
  obtain ⟨child,_,unique,_,_,square,root,_⟩ := facts hp hK E
  obtain ⟨p17,p18,p20,p21,p24⟩ := primes
  dsimp
  change e % 262144 ≠ 131072 ∧ e % 524288 ≠ 262144 ∧
    e % 2097152 ≠ 1048576 ∧ e % 4194304 ≠ 2097152 ∧ e % 33554432 ≠ 16777216
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro he
    have r := root 409993217 p17 (by decide) (by decide)
      (divides (t:=17) he (by decide +kernel))
    exact square 3 (by decide) (by decide) (by decide) _ r (by decide)
  · intro he
    have r := root 26214401 p18 (by decide) (by decide)
      (divides (t:=18) he (by decide +kernel))
    have v := child 137 (by norm_num) (by decide) (by decide) _ r (by decide)
    exact (by decide : ¬ (26214401:ℕ)=137)
      (unique 3 (by decide) (by decide) (by decide) _ r _ v (by decide) (by decide))
  · intro he
    have r := root 163577857 p20 (by decide) (by decide)
      (divides (t:=20) he (by decide +kernel))
    have v := child 81788929 (by norm_num) (by decide) (by decide) _ r (by decide)
    have u := child 47 (by norm_num) (by decide) (by decide) _ v (by decide)
    have w := child 5 (by norm_num) (by decide) (by decide) _ v (by decide)
    exact (by decide : ¬ (47:ℕ)=5)
      (unique 3 (by decide) (by decide) (by decide) _ u _ w (by decide) (by decide))
  · intro he
    have r := root 10410262529 p21 (by decide) (by decide)
      (divides (t:=21) he (by decide +kernel))
    have v := child 5 (by norm_num) (by decide) (by decide) _ r (by decide)
    exact (by decide : ¬ (10410262529:ℕ)=5)
      (unique 3 (by decide) (by decide) (by decide) _ r _ v (by decide) (by decide))
  · intro he
    have r := root 2717908993 p24 (by decide) (by decide)
      (divides (t:=24) he (by decide +kernel))
    have v := child 281 (by norm_num) (by decide) (by decide) _ r (by decide)
    have w := child 4793 (by norm_num) (by decide) (by decide) _ r (by decide)
    exact (by decide : ¬ (281:ℕ)=4793)
      (unique 3 (by decide) (by decide) (by decide) _ v _ w (by decide) (by decide))
end R257Next

namespace Low257
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem finite_budget :
    ∀ T ∈ ({3,5,7,11,13,19,23}:Finset ℕ).powerset,
      (∑ p ∈ T, (p+1).factorization 2) ≤ 8 →
      (∀ p ∈ T, ∀ q ∈ ({3,5,7,11,13,19,23}:Finset ℕ), q ∣ p+1 → q ∈ T) →
      (∀ p ∈ T, ∀ q ∈ T, 3 ∣ p+1 → 3 ∣ q+1 → p=q) →
      T = ({3,5,7,13}:Finset ℕ) ∨
        (∏ p ∈ T, (1+1/(p:ℚ))) * (32/31:ℚ)^(8-∑ p ∈ T, (p+1).factorization 2) <
          (2:ℚ)*(256/257)*(66049/66050) := by
  decide +kernel

theorem exception_budget :
    (∏ p ∈ ({3,5,7,13}:Finset ℕ), (1+1/(p:ℚ))) *
      (90/89:ℚ)^(8-∑ p ∈ ({3,5,7,13}:Finset ℕ), (p+1).factorization 2) <
        (2:ℚ)*(256/257)*(66049/66050) := by decide +kernel

theorem low_candidates :
    ∀ p : Fin 31, p.val.Prime → p.val ≠ 2 → p.val ≠ 17 → p.val ≠ 29 →
      p.val ∈ ({3,5,7,11,13,19,23}:Finset ℕ) := by decide +kernel

theorem remaining_candidates :
    ∀ p : Fin 89, 31 ≤ p.val → p.val.Prime → (p.val+1).factorization 2 ≤ 1 →
      p.val = 37 ∨ p.val = 41 ∨ p.val = 53 ∨ p.val = 61 ∨ p.val = 73 := by decide +kernel

theorem even_successor_weight {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    1 ≤ (p+1).factorization 2 := by
  have hmod : p%2=1 := by
    rcases hp.eq_two_or_odd with he | he
    · exact (h2 he).elim
    · omega
  have hd : 2 ∣ p+1 := by omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
    (by simpa using hd)

theorem product_budget {T U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime ∧ p ≠ 2)
    (hbudget : (∑ p ∈ T, (p+1).factorization 2) +
      (∑ p ∈ U, (p+1).factorization 2) ≤ 8)
    (m : ℕ) (hm : 0 < m) (hlo : ∀ p ∈ U, m ≤ p) :
    (∏ p ∈ U, (1+1/(p:ℚ))) ≤
      (1+1/(m:ℚ))^(8-∑ p ∈ T, (p+1).factorization 2) := by
  have hc : U.card ≤ ∑ p ∈ U, (p+1).factorization 2 := by
    calc
      _ = ∑ _p ∈ U, (1:ℕ) := by simp
      _ ≤ _ := sum_le_sum fun p hp => even_successor_weight (hU p hp).1 (hU p hp).2
  have hc' : U.card ≤ 8-∑ p ∈ T, (p+1).factorization 2 := by omega
  have hm' : (0:ℚ) < m := by exact_mod_cast hm
  calc
    _ ≤ ∏ _p ∈ U, (1+1/(m:ℚ)) := by
      apply prod_le_prod
      · intro p hp
        positivity
      · intro p hp
        have hp' : (m:ℚ) ≤ p := by exact_mod_cast hlo p hp
        linarith [one_div_le_one_div_of_le hm' hp']
    _ = (1+1/(m:ℚ))^U.card := by rw [prod_const]
    _ ≤ _ := pow_le_pow_right₀ (by have := div_nonneg (by norm_num : (0:ℚ)≤1) hm'.le; linarith) hc'

end Low257
namespace Low257
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem seed_weight (e : ℕ) : (1+257^e).factorization 2 = 1 := by
  have hmod : (1+257^e)%4=2 := by
    rw [Nat.add_mod,Nat.pow_mod]
    norm_num
  have hd2 : 2 ∣ 1+257^e := by omega
  have hnd4 : ¬ 2^2 ∣ 1+257^e := by
    intro h
    have hm := Nat.mod_eq_zero_of_dvd h
    norm_num at hm
    omega
  have h1 := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1+257^e≠0)).mp
    (show 2^1 ∣ 1+257^e by simpa using hd2)
  have h2 := mt (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1+257^e≠0)).mpr hnd4
  omega

theorem budget_eight {e : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^8+1)*(1+257^e)*(∏ p ∈ P, (p+1)) =
      2^(8+1)*257^e*(∏ p ∈ P, p)) :
    (∑ p ∈ P, (p+1).factorization 2) = 8 := by
  have hp0 : ∀ p ∈ P, p ≠ 0 := fun p h => (hp p h).1.ne_zero
  have hsucc : ∀ p ∈ P, p+1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
  have hprod0 := Finset.prod_ne_zero_iff.mpr hp0
  have hsucc0 := Finset.prod_ne_zero_iff.mpr hsucc
  have hpval : ∀ p ∈ P, p.factorization 2 = 0 := by
    intro p h
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact (hp p h).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p h).1).mp hd).symm
  have hpowval : (257^e).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact (by decide : ¬ 2 ∣ 257) (Nat.prime_two.dvd_of_dvd_pow hd)
  have hseed : (2^8+1:ℕ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  have htwo : (2^(8+1):ℕ).factorization 2 = 9 := by
    rw [Nat.factorization_pow_self Nat.prime_two]
  have eq := congrArg (fun x : ℕ => x.factorization 2) E
  simp only [Nat.factorization_mul (by positivity : (2^8+1)*(1+257^e)≠0) hsucc0,
    Nat.factorization_mul (by positivity : 2^(8+1)*257^e≠0) hprod0,
    Nat.factorization_mul (by positivity : 2^8+1≠0) (by positivity : 1+257^e≠0),
    Nat.factorization_mul (by positivity : 2^(8+1)≠0) (by positivity : 257^e≠0),
    Finsupp.add_apply, hseed, seed_weight, htwo, hpowval,
    Nat.factorization_prod_apply hsucc, Nat.factorization_prod_apply hp0,
    Finset.sum_eq_zero hpval, add_zero, zero_add] at eq
  omega

theorem abundance_lower {e : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (he : 2 ≤ e)
    (E : (2^8+1)*(1+257^e)*(∏ p ∈ P, (p+1)) =
      2^(8+1)*257^e*(∏ p ∈ P, p)) :
    (2:ℚ)*(256/257)*(66049/66050) ≤ ∏ p ∈ P, (1+1/(p:ℚ)) := by
  have hPpos : 0 < ∏ p ∈ P, (p:ℚ) := by
    apply prod_pos
    intro p h
    exact_mod_cast (hp p h).1.pos
  have hprod : (∏ p ∈ P, (1+1/(p:ℚ))) =
      (∏ p ∈ P, ((p:ℚ)+1))/(∏ p ∈ P, (p:ℚ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p h
    have hpos : (0:ℚ) < p := by exact_mod_cast (hp p h).1.pos
    field_simp
  have eq := congrArg (fun x : ℕ => (x:ℚ)) E
  push_cast at eq
  norm_num at eq
  have hpowe : (0:ℚ) < (257:ℚ)^e := by positivity
  have hrat : (1+1/(257:ℚ)^e)*(∏ p ∈ P, (1+1/(p:ℚ))) = (512:ℚ)/257 := by
    rw [hprod]
    field_simp
    nlinarith [eq]
  have hpow : (66049:ℚ) ≤ (257:ℚ)^e := by
    calc
      _ = (257:ℚ)^2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) he
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<66049) hpow
  have hPnon : 0 ≤ ∏ p ∈ P, (1+1/(p:ℚ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_right (show 1+1/(257:ℚ)^e ≤ 1+1/66049 by linarith) hPnon
  rw [hrat] at hmul
  norm_num at hmul ⊢
  linarith

end Low257
namespace Low257
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxHeartbeats 2000000 in
theorem no_binary_eight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257)
    (ha : padicValNat 2 n = 8) : False := by
  let e := n.factorization 257
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257}:Finset ℕ))
  have ps : Nat.Prime 257 := by norm_num
  have sq := ((only 257).mpr rfl).2.2
  have he : 2 ≤ e := (ps.pow_dvd_iff_le_factorization hn.2.ne').mp sq
  have in257 := Nat.mem_primeFactors.mpr ⟨ps,(dvd_pow_self 257 (by decide : (2:ℕ)≠0)).trans sq,hn.2.ne'⟩
  have hs : ∀ r ∈ n.primeFactors, r≠2 → r≠257 → n.factorization r=1 := by
    intro r hr h2 h257
    have p := Nat.prime_of_mem_primeFactors hr
    have pos := p.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬2 ≤ n.factorization r := fun l =>
      h257 ((only r).mp ⟨p,h2,(p.pow_dvd_iff_le_factorization hn.2.ne').mpr l⟩)
    omega
  obtain ⟨hp,E⟩ := kernel_balance_one hn in257 (by decide) hs
  have h8 : n.factorization 2 = 8 := (Nat.factorization_def n Nat.prime_two).trans ha
  rw [h8] at E
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hp
  change (2^8+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(8+1)*257^e*(∏ p ∈ P, p) at E
  have hK : ∀ q : ℕ, q.Prime → q ∣ 257^e → q ∈ ({257}:Finset ℕ) := prime_dvd_prime_pow ps
  obtain ⟨child,_,unique,_,_,square,_,_⟩ := facts hp hK E
  have budget := budget_eight hp E
  have lower := abundance_lower hp he E
  have not17 : 17 ∉ P := fun h => square 3 (by decide) (by decide) (by decide) 17 h (by decide)
  have not29 : 29 ∉ P := by
    intro h
    have h5 := child 5 (by decide) (by decide) (by decide) 29 h (by decide)
    exact (by decide : (29:ℕ) ≠ 5)
      (unique 3 (by decide) (by decide) (by decide) 29 h 5 h5 (by decide) (by decide))
  let T := P.filter (fun p => p < 31)
  let U := P.filter (fun p => ¬ p < 31)
  have hTsub : T ⊆ P := filter_subset _ _
  have hUsub : U ⊆ P := filter_subset _ _
  have hTsmall : T ⊆ ({3,5,7,11,13,19,23}:Finset ℕ) := by
    intro p h
    have hh := mem_filter.mp h
    exact low_candidates ⟨p,hh.2⟩ (hp p hh.1).1 (hp p hh.1).2
      (fun heq => not17 (heq ▸ hh.1)) (fun heq => not29 (heq ▸ hh.1))
  have hsplit : (∑ p ∈ T, (p+1).factorization 2) +
      (∑ p ∈ U, (p+1).factorization 2) = 8 := by
    rw [show (∑ p ∈ T, (p+1).factorization 2) + (∑ p ∈ U, (p+1).factorization 2) =
      ∑ p ∈ P, (p+1).factorization 2 from sum_filter_add_sum_filter_not P (fun p => p < 31) _]
    exact budget
  have hprod_split : (∏ p ∈ T, (1+1/(p:ℚ))) * (∏ p ∈ U, (1+1/(p:ℚ))) =
      ∏ p ∈ P, (1+1/(p:ℚ)) := prod_filter_mul_prod_filter_not P (fun p => p < 31) _
  have hTbudget : (∑ p ∈ T, (p+1).factorization 2) ≤ 8 := by omega
  have hclosed : ∀ p ∈ T, ∀ q ∈ ({3,5,7,11,13,19,23}:Finset ℕ), q ∣ p+1 → q ∈ T := by
    intro p hpT q hq hd
    have hqall : q.Prime ∧ q≠2 ∧ q∉({257}:Finset ℕ) ∧ q<31 := by
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact mem_filter.mpr ⟨child q hqall.1 hqall.2.1 hqall.2.2.1 p (hTsub hpT) hd,hqall.2.2.2⟩
  have huniq : ∀ p ∈ T, ∀ q ∈ T, 3 ∣ p+1 → 3 ∣ q+1 → p=q :=
    fun p hpT q hqT hpd hqd =>
      unique 3 (by decide) (by decide) (by decide) p (hTsub hpT) q (hTsub hqT) hpd hqd
  have hTnonneg : 0 ≤ ∏ p ∈ T, (1+1/(p:ℚ)) := by positivity
  have hUprime : ∀ p ∈ U, p.Prime ∧ p≠2 := fun p h => hp p (hUsub h)
  rcases finite_budget T (mem_powerset.mpr hTsmall) hTbudget hclosed huniq with hTex | hbound
  · have hTsum : (∑ p ∈ T, (p+1).factorization 2) = 7 := by
      rw [hTex]
      decide +kernel
    have hUsum : (∑ p ∈ U, (p+1).factorization 2) = 1 := by omega
    have hUcard : U.card ≤ 1 := by
      calc
        _ = ∑ _p ∈ U, (1:ℕ) := by simp
        _ ≤ ∑ p ∈ U, (p+1).factorization 2 := sum_le_sum fun p h =>
          even_successor_weight (hUprime p h).1 (hUprime p h).2
        _ = 1 := hUsum
    have hfar : ∀ p ∈ U, 89 ≤ p := by
      intro p hpu
      by_contra! hsmall
      have h31 : 31 ≤ p := by
        have h := (mem_filter.mp hpu).2
        omega
      have hw : (p+1).factorization 2 ≤ 1 := by
        have h := single_le_sum (f := fun q : ℕ => (q+1).factorization 2)
          (fun q _ => Nat.zero_le _) hpu
        omega
      have badChild {q : ℕ} (hq : q.Prime) (hq2 : q≠2) (hqz : q∉({257}:Finset ℕ))
          (hqt : q∉T) (hqp : q≠p) (hd : q∣p+1) : False := by
        have hqP := child q hq hq2 hqz p (hUsub hpu) hd
        have hqU : q∈U := mem_filter.mpr ⟨hqP,fun h => hqt (mem_filter.mpr ⟨hqP,h⟩)⟩
        have hsub : ({q,p}:Finset ℕ) ⊆ U := by
          intro x hx
          simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl|rfl
          · exact hqU
          · exact hpu
        have hcc := card_le_card hsub
        rw [card_insert_of_notMem (by simpa using hqp),card_singleton] at hcc
        omega
      have hcases := remaining_candidates ⟨p,hsmall⟩ h31 (hUprime p hpu).1 hw
      dsimp at hcases
      rcases hcases with h37 | h41 | h53 | h61 | h73
      · subst p
        exact badChild (q:=19) (by decide) (by decide) (by decide) (by rw [hTex]; decide) (by decide) (by decide)
      · subst p
        have h5 : 5∈P := hTsub (by rw [hTex]; decide)
        exact (by decide : (41:ℕ)≠5)
          (unique 3 (by decide) (by decide) (by decide) 41 (hUsub hpu) 5 h5 (by decide) (by decide))
      · subst p
        exact square 3 (by decide) (by decide) (by decide) 53 (hUsub hpu) (by decide)
      · subst p
        exact badChild (q:=31) (by decide) (by decide) (by decide) (by rw [hTex]; decide) (by decide) (by decide)
      · subst p
        exact badChild (q:=37) (by decide) (by decide) (by decide) (by rw [hTex]; decide) (by decide) (by decide)
    have htail := product_budget (T:=T) hUprime hsplit.le 89 (by decide) hfar
    have hu := mul_le_mul_of_nonneg_left htail hTnonneg
    rw [hprod_split] at hu
    have heq : (1+1/((89:ℕ):ℚ)) = 90/89 := by norm_num
    rw [heq,hTex] at hu
    exact (not_lt_of_ge (lower.trans hu)) exception_budget
  · have hfar : ∀ p ∈ U, 31 ≤ p := fun p h => by
      have h' := (mem_filter.mp h).2
      omega
    have htail := product_budget (T:=T) hUprime hsplit.le 31 (by decide) hfar
    have hu := mul_le_mul_of_nonneg_left htail hTnonneg
    rw [hprod_split] at hu
    have heq : (1+1/((31:ℕ):ℚ)) = 32/31 := by norm_num
    rw [heq] at hu
    exact (not_lt_of_ge (lower.trans hu)) hbound

end Low257

namespace R257Binary
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem seed_of_multiple {a r : ℕ} (hc : r.Coprime 16) (hr : r%2=1)
    (ha : a%16=8) (hd : r∣a) :
    1+2^(8*r) ∣ 2^a+1 := by
  obtain ⟨k,rfl⟩ := hd
  obtain ⟨j,hj⟩ : ∃ j, r=2*j+1 := ⟨r/2,by omega⟩
  have h8 : (r*8)%16=8 := by
    rw [hj,show (2*j+1)*8=16*j+8 by ring]
    omega
  have hmod : r*k ≡ r*8 [MOD 16] := ha.trans h8.symm
  have hk : k ≡ 8 [MOD 16] := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hc) hmod
  have hkmod : k % 16 = 8 := hk
  let t := k/16
  have hkform : k=8*(2*t+1) := by dsimp [t]; omega
  have hform : r*k=(8*r)*(2*t+1) := by rw [hkform]; ring
  rw [hform,pow_mul 2 (8*r) (2*t+1)]
  have hh := Odd.nat_add_dvd_pow_add_pow (2^(8*r)) 1 (n:=2*t+1) ⟨t,rfl⟩
  simpa only [one_pow, add_comm] using hh

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
theorem binary_exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257)
    (ha : padicValNat 2 n % 16 = 8) :
    ∀ r ∈ ({3,7,11,17,19,29,31,37,43,47,53,67,89,97}:Finset ℕ), ¬ r ∣ padicValNat 2 n := by
  let e := n.factorization 257
  have ps : Nat.Prime 257 := by norm_num
  have sq := ((only 257).mpr rfl).2.2
  have in257 := Nat.mem_primeFactors.mpr ⟨ps,(dvd_pow_self 257 (by decide : (2:ℕ)≠0)).trans sq,hn.2.ne'⟩
  have hs : ∀ r ∈ n.primeFactors, r≠2 → r≠257 → n.factorization r=1 := by
    intro r hr h2 h257
    have p := Nat.prime_of_mem_primeFactors hr
    have pos := p.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬2 ≤ n.factorization r := fun l =>
      h257 ((only r).mp ⟨p,h2,(p.pow_dvd_iff_le_factorization hn.2.ne').mpr l⟩)
    omega
  obtain ⟨hp,E⟩ := kernel_balance_one hn in257 (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK : ∀ q : ℕ, q.Prime → q ∣ 257^e → q ∈ ({257}:Finset ℕ) := prime_dvd_prime_pow ps
  obtain ⟨child,root,unique,_,_,square,_,_⟩ := facts hp hK E
  intro r hr hd
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hs := seed_of_multiple (r:=3) (by decide) (by decide) ha hd
    have p97 := root 97 (by norm_num) (by decide) (by decide) ((by decide +kernel : 97 ∣ 1+2^(8*3)).trans hs)
    exact square 7 (by norm_num) (by decide) (by decide) 97 p97 (by decide)
  · have hs := seed_of_multiple (r:=7) (by decide) (by decide) ha hd
    have p5153 := root 5153 (by norm_num) (by decide) (by decide) ((by decide +kernel : 5153 ∣ 1+2^(8*7)).trans hs)
    have p859 := child 859 (by norm_num) (by decide) (by decide) 5153 p5153 (by decide)
    have p5 := child 5 (by norm_num) (by decide) (by decide) 859 p859 (by decide)
    exact (by decide : (5153:ℕ)≠5) (unique 3 (by norm_num) (by decide) (by decide) 5153 p5153 5 p5 (by decide) (by decide))
  · have hs := seed_of_multiple (r:=11) (by decide) (by decide) ha hd
    have p229153 := root 229153 (by norm_num) (by decide) (by decide) ((by decide +kernel : 229153 ∣ 1+2^(8*11)).trans hs)
    have p114577 := child 114577 (by norm_num) (by decide) (by decide) 229153 p229153 (by decide)
    have p971 := child 971 (by norm_num) (by decide) (by decide) 114577 p114577 (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) 971 p971 (by decide)
  · have hs := seed_of_multiple (r:=17) (by decide) (by decide) ha hd
    have p383521 := root 383521 (by norm_num) (by decide) (by decide) ((by decide +kernel : 383521 ∣ 1+2^(8*17)).trans hs)
    have p113 := child 113 (by norm_num) (by decide) (by decide) 383521 p383521 (by decide)
    have p1697 := child 1697 (by norm_num) (by decide) (by decide) 383521 p383521 (by decide)
    exact (by decide : (1697:ℕ)≠113) (unique 3 (by norm_num) (by decide) (by decide) 1697 p1697 113 p113 (by decide) (by decide))
  · have hs := seed_of_multiple (r:=19) (by decide) (by decide) ha hd
    have p27361 := root 27361 (by norm_num) (by decide) (by decide) ((by decide +kernel : 27361 ∣ 1+2^(8*19)).trans hs)
    have p13681 := child 13681 (by norm_num) (by decide) (by decide) 27361 p27361 (by decide)
    have p6841 := child 6841 (by norm_num) (by decide) (by decide) 13681 p13681 (by decide)
    have p11 := child 11 (by norm_num) (by decide) (by decide) 6841 p6841 (by decide)
    have p311 := child 311 (by norm_num) (by decide) (by decide) 6841 p6841 (by decide)
    exact (by decide : (311:ℕ)≠11) (unique 3 (by norm_num) (by decide) (by decide) 311 p311 11 p11 (by decide) (by decide))
  · have hs := seed_of_multiple (r:=29) (by decide) (by decide) ha hd
    have p929 := root 929 (by norm_num) (by decide) (by decide) ((by decide +kernel : 929 ∣ 1+2^(8*29)).trans hs)
    have p5 := child 5 (by norm_num) (by decide) (by decide) 929 p929 (by decide)
    exact (by decide : (929:ℕ)≠5) (unique 3 (by norm_num) (by decide) (by decide) 929 p929 5 p5 (by decide) (by decide))
  · have hs := seed_of_multiple (r:=31) (by decide) (by decide) ha hd
    have p8929 := root 8929 (by norm_num) (by decide) (by decide) ((by decide +kernel : 8929 ∣ 1+2^(8*31)).trans hs)
    have p19 := child 19 (by norm_num) (by decide) (by decide) 8929 p8929 (by decide)
    exact (by decide : (8929:ℕ)≠19) (unique 5 (by norm_num) (by decide) (by decide) 8929 p8929 19 p19 (by decide) (by decide))
  · have hs := seed_of_multiple (r:=37) (by decide) (by decide) ha hd
    have p80513 := root 80513 (by norm_num) (by decide) (by decide) ((by decide +kernel : 80513 ∣ 1+2^(8*37)).trans hs)
    exact square 3 (by norm_num) (by decide) (by decide) 80513 p80513 (by decide)
  · have hs := seed_of_multiple (r:=43) (by decide) (by decide) ha hd
    have p4129 := root 4129 (by norm_num) (by decide) (by decide) ((by decide +kernel : 4129 ∣ 1+2^(8*43)).trans hs)
    have p5 := child 5 (by norm_num) (by decide) (by decide) 4129 p4129 (by decide)
    have p59 := child 59 (by norm_num) (by decide) (by decide) 4129 p4129 (by decide)
    exact (by decide : (59:ℕ)≠5) (unique 3 (by norm_num) (by decide) (by decide) 59 p59 5 p5 (by decide) (by decide))
  · have hs := seed_of_multiple (r:=47) (by decide) (by decide) ha hd
    have p3308801 := root 3308801 (by norm_num) (by decide) (by decide) ((by decide +kernel : 3308801 ∣ 1+2^(8*47)).trans hs)
    have p78781 := child 78781 (by norm_num) (by decide) (by decide) 3308801 p3308801 (by decide)
    have p11 := child 11 (by norm_num) (by decide) (by decide) 78781 p78781 (by decide)
    exact (by decide : (3308801:ℕ)≠11) (unique 3 (by norm_num) (by decide) (by decide) 3308801 p3308801 11 p11 (by decide) (by decide))
  · have hs := seed_of_multiple (r:=53) (by decide) (by decide) ha hd
    have p1697 := root 1697 (by norm_num) (by decide) (by decide) ((by decide +kernel : 1697 ∣ 1+2^(8*53)).trans hs)
    have p283 := child 283 (by norm_num) (by decide) (by decide) 1697 p1697 (by decide)
    have p71 := child 71 (by norm_num) (by decide) (by decide) 283 p283 (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) 71 p71 (by decide)
  · have hs := seed_of_multiple (r:=67) (by decide) (by decide) ha hd
    have p4289 := root 4289 (by norm_num) (by decide) (by decide) ((by decide +kernel : 4289 ∣ 1+2^(8*67)).trans hs)
    have p5 := child 5 (by norm_num) (by decide) (by decide) 4289 p4289 (by decide)
    exact (by decide : (4289:ℕ)≠5) (unique 3 (by norm_num) (by decide) (by decide) 4289 p4289 5 p5 (by decide) (by decide))
  · have hs := seed_of_multiple (r:=89) (by decide) (by decide) ha hd
    have p290497 := root 290497 (by norm_num) (by decide) (by decide) ((by decide +kernel : 290497 ∣ 1+2^(8*89)).trans hs)
    have p11173 := child 11173 (by norm_num) (by decide) (by decide) 290497 p290497 (by decide)
    have p37 := child 37 (by norm_num) (by decide) (by decide) 11173 p11173 (by decide)
    have p151 := child 151 (by norm_num) (by decide) (by decide) 11173 p11173 (by decide)
    exact (by decide : (151:ℕ)≠37) (unique 19 (by norm_num) (by decide) (by decide) 151 p151 37 p37 (by decide) (by decide))
  · have hs := seed_of_multiple (r:=97) (by decide) (by decide) ha hd
    have p782209 := root 782209 (by norm_num) (by decide) (by decide) ((by decide +kernel : 782209 ∣ 1+2^(8*97)).trans hs)
    have p5 := child 5 (by norm_num) (by decide) (by decide) 782209 p782209 (by decide)
    have p11 := child 11 (by norm_num) (by decide) (by decide) 782209 p782209 (by decide)
    exact (by decide : (11:ℕ)≠5) (unique 3 (by norm_num) (by decide) (by decide) 11 p11 5 p5 (by decide) (by decide))

end R257Binary

namespace BinaryPrimeCert
theorem certified {p : ℕ} (g : ZMod p) (L : List (ℕ × ℕ))
    (hf : p-1 = (L.map fun x => x.1^x.2).prod)
    (hp : ∀ x ∈ L, x.1.Prime)
    (hpow : g^(p-1)=1)
    (hord : ∀ x ∈ L, g^((p-1)/x.1) ≠ 1) : p.Prime := by
  apply lucas_primality p g hpow
  intro q hq hd
  rw [hf] at hd
  obtain ⟨x,hx,hdiv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have hqeq := (Nat.prime_dvd_prime_iff_eq hq (hp y hy)).mp (hq.dvd_of_dvd_pow hdiv)
  rw [hqeq]
  exact hord y hy

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem p4278255361 : Nat.Prime 4278255361 := by
  apply certified (23 : ZMod 4278255361) [(2,8),(3,1),(5,1),(17,1),(65537,1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · rw [show 4278255361-1=4278255360 by decide]
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> norm_num only [Prod.fst] <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem p2139127681 : Nat.Prime 2139127681 := by
  apply certified (14 : ZMod 2139127681) [(2,7),(3,1),(5,1),(17,1),(65537,1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · rw [show 2139127681-1=2139127680 by decide]
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> norm_num only [Prod.fst] <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem p78919881726271091143763623681 : Nat.Prime 78919881726271091143763623681 := by
  apply certified (47 : ZMod 78919881726271091143763623681) [(2,8),(3,2),(5,1),(7,1),(13,1),(17,1),(97,1),(193,1),(241,1),(673,1),(65537,1),(22253377,1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · rw [show 78919881726271091143763623681-1=78919881726271091143763623680 by decide]
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num only [Prod.fst] <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem p39459940863135545571881811841 : Nat.Prime 39459940863135545571881811841 := by
  apply certified (23 : ZMod 39459940863135545571881811841) [(2,7),(3,2),(5,1),(7,1),(13,1),(17,1),(97,1),(193,1),(241,1),(673,1),(65537,1),(22253377,1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · rw [show 39459940863135545571881811841-1=39459940863135545571881811840 by decide]
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num only [Prod.fst] <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem p19729970431567772785940905921 : Nat.Prime 19729970431567772785940905921 := by
  apply certified (22 : ZMod 19729970431567772785940905921) [(2,6),(3,2),(5,1),(7,1),(13,1),(17,1),(97,1),(193,1),(241,1),(673,1),(65537,1),(22253377,1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · rw [show 19729970431567772785940905921-1=19729970431567772785940905920 by decide]
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num only [Prod.fst] <;> reduce_mod_char <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem p9864985215783886392970452961 : Nat.Prime 9864985215783886392970452961 := by
  apply certified (22 : ZMod 9864985215783886392970452961) [(2,5),(3,2),(5,1),(7,1),(13,1),(17,1),(97,1),(193,1),(241,1),(673,1),(65537,1),(22253377,1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · rw [show 9864985215783886392970452961-1=9864985215783886392970452960 by decide]
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num only [Prod.fst] <;> reduce_mod_char <;> decide
end BinaryPrimeCert
namespace R257Binary
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
theorem two_more_binary_exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257)
    (ha : padicValNat 2 n % 16 = 8) :
    ¬ 5 ∣ padicValNat 2 n ∧ ¬ 13 ∣ padicValNat 2 n := by
  let e := n.factorization 257
  have ps : Nat.Prime 257 := by norm_num
  have sq := ((only 257).mpr rfl).2.2
  have in257 := Nat.mem_primeFactors.mpr ⟨ps,(dvd_pow_self 257 (by decide : (2:ℕ)≠0)).trans sq,hn.2.ne'⟩
  have hs : ∀ r ∈ n.primeFactors, r≠2 → r≠257 → n.factorization r=1 := by
    intro r hr h2 h257
    have p := Nat.prime_of_mem_primeFactors hr
    have pos := p.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬2 ≤ n.factorization r := fun l =>
      h257 ((only r).mp ⟨p,h2,(p.pow_dvd_iff_le_factorization hn.2.ne').mpr l⟩)
    omega
  obtain ⟨hp,E⟩ := kernel_balance_one hn in257 (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK : ∀ q : ℕ, q.Prime → q ∣ 257^e → q ∈ ({257}:Finset ℕ) := prime_dvd_prime_pow ps
  obtain ⟨child,root,unique,_,_,square,_,_⟩ := facts hp hK E
  constructor
  · intro hd
    have hs := seed_of_multiple (r:=5) (by decide) (by decide) ha hd
    have p4278255361 := root 4278255361 BinaryPrimeCert.p4278255361 (by decide) (by decide) ((by decide +kernel : 4278255361 ∣ 1+2^(8*5)).trans hs)
    have p2139127681 := child 2139127681 BinaryPrimeCert.p2139127681 (by decide) (by decide) 4278255361 p4278255361 (by decide)
    have p10589741 := child 10589741 (by norm_num) (by decide) (by decide) 2139127681 p2139127681 (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) 10589741 p10589741 (by decide)
  · intro hd
    have hs := seed_of_multiple (r:=13) (by decide) (by decide) ha hd
    have p78919881726271091143763623681 := root 78919881726271091143763623681 BinaryPrimeCert.p78919881726271091143763623681 (by decide) (by decide) ((by decide +kernel : 78919881726271091143763623681 ∣ 1+2^(8*13)).trans hs)
    have p39459940863135545571881811841 := child 39459940863135545571881811841 BinaryPrimeCert.p39459940863135545571881811841 (by decide) (by decide) 78919881726271091143763623681 p78919881726271091143763623681 (by decide)
    have p19729970431567772785940905921 := child 19729970431567772785940905921 BinaryPrimeCert.p19729970431567772785940905921 (by decide) (by decide) 39459940863135545571881811841 p39459940863135545571881811841 (by decide)
    have p9864985215783886392970452961 := child 9864985215783886392970452961 BinaryPrimeCert.p9864985215783886392970452961 (by decide) (by decide) 19729970431567772785940905921 p19729970431567772785940905921 (by decide)
    have p18457 := child 18457 (by norm_num) (by decide) (by decide) 9864985215783886392970452961 p9864985215783886392970452961 (by decide)
    exact (by decide : (9864985215783886392970452961:ℕ)≠18457) (unique 11 (by norm_num) (by decide) (by decide) 9864985215783886392970452961 p9864985215783886392970452961 18457 p18457 (by decide) (by decide))

end R257Binary
namespace R257Binary
open Finset
theorem all_binary_exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257)
    (ha : padicValNat 2 n % 16 = 8) :
    ∀ r ∈ ({5,13,3,7,11,17,19,29,31,37,43,47,53,67,89,97}:Finset ℕ), ¬ r ∣ padicValNat 2 n := by
  intro r hr
  rcases mem_insert.mp hr with rfl|hr
  · exact (two_more_binary_exclusions hn only ha).1
  rcases mem_insert.mp hr with rfl|hr
  · exact (two_more_binary_exclusions hn only ha).2
  exact binary_exclusions hn only ha r hr

theorem binary_lower_184 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257)
    (ha : padicValNat 2 n % 16 = 8) : 184 ≤ padicValNat 2 n := by
  have h8 : padicValNat 2 n ≠ 8 := fun h => Low257.no_binary_eight hn only h
  have h := all_binary_exclusions hn only ha
  by_contra! hlt
  have hc : padicValNat 2 n = 8 ∨ padicValNat 2 n = 24 ∨ padicValNat 2 n = 40 ∨ padicValNat 2 n = 56 ∨ padicValNat 2 n = 72 ∨ padicValNat 2 n = 88 ∨ padicValNat 2 n = 104 ∨ padicValNat 2 n = 120 ∨ padicValNat 2 n = 136 ∨ padicValNat 2 n = 152 ∨ padicValNat 2 n = 168 := by omega
  rcases hc with hv8 | hv24 | hv40 | hv56 | hv72 | hv88 | hv104 | hv120 | hv136 | hv152 | hv168
  · exact h8 hv8
  · exact (h 3 (by decide)) (by rw [hv24]; decide)
  · exact (h 5 (by decide)) (by rw [hv40]; decide)
  · exact (h 7 (by decide)) (by rw [hv56]; decide)
  · exact (h 3 (by decide)) (by rw [hv72]; decide)
  · exact (h 11 (by decide)) (by rw [hv88]; decide)
  · exact (h 13 (by decide)) (by rw [hv104]; decide)
  · exact (h 3 (by decide)) (by rw [hv120]; decide)
  · exact (h 17 (by decide)) (by rw [hv136]; decide)
  · exact (h 19 (by decide)) (by rw [hv152]; decide)
  · exact (h 3 (by decide)) (by rw [hv168]; decide)

end R257Binary

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H1_R1
open Finset

/-- Bound the number of distinct simple-prime suppliers of 257. -/
def H1 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → 184 ≤ padicValNat 2 n → Even (n.factorization 257) →
    n.factorization 257 % 262144 ≠ 131072 →
    n.factorization 257 % 524288 ≠ 262144 →
    n.factorization 257 % 2097152 ≠ 1048576 →
    n.factorization 257 % 4194304 ≠ 2097152 →
    n.factorization 257 % 33554432 ≠ 16777216 →
    (∀ r ∈ ({5,13,3,7,11,17,19,29,31,37,43,47,53,67,89,97}:Finset ℕ), ¬ r ∣ padicValNat 2 n) →
    (((n.primeFactors.erase 2).filter (fun r => r ∉ ({257}:Finset ℕ))).filter (fun p => 257 ∣ p+1)).card ≤ C

/-- Bound each supplier multiplicity, independently of their number. -/
def H2 : Prop := ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → 184 ≤ padicValNat 2 n → Even (n.factorization 257) →
    n.factorization 257 % 262144 ≠ 131072 →
    n.factorization 257 % 524288 ≠ 262144 →
    n.factorization 257 % 2097152 ≠ 1048576 →
    n.factorization 257 % 4194304 ≠ 2097152 →
    n.factorization 257 % 33554432 ≠ 16777216 →
    (∀ r ∈ ({5,13,3,7,11,17,19,29,31,37,43,47,53,67,89,97}:Finset ℕ), ¬ r ∣ padicValNat 2 n) →
    ∀ p ∈ ((n.primeFactors.erase 2).filter (fun r => r ∉ ({257}:Finset ℕ))), (p+1).factorization 257 ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3.H1 := by
  rintro ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨C*D,?_⟩
  intro n hn huniq ha heven
  have h184 := R257Binary.binary_lower_184 hn huniq ha
  have hbinary := R257Binary.all_binary_exclusions hn huniq ha
  obtain ⟨h17,h18,h20,h21,h24e⟩ := R257Next.five_exclusions hn huniq
  let P := ((n.primeFactors.erase 2).filter (fun r => r ∉ ({257}:Finset ℕ)))
  let Q := P.filter (fun p => 257 ∣ p+1)
  have hcard : Q.card ≤ C := hC n hn huniq ha h184 heven h17 h18 h20 h21 h24e hbinary
  have hmax (p : ℕ) (hp : p ∈ P) : (p+1).factorization 257 ≤ D :=
    hD n hn huniq ha h184 heven h17 h18 h20 h21 h24e hbinary p hp
  change (∑ p ∈ P, (p+1).factorization 257) ≤ C*D
  have hsum : (∑ p ∈ Q, (p+1).factorization 257) = ∑ p ∈ P, (p+1).factorization 257 := by
    apply sum_subset (filter_subset _ _)
    intro p hp hq
    exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hq (mem_filter.mpr ⟨hp,hd⟩))
  calc
    (∑ p ∈ P, (p+1).factorization 257) = ∑ p ∈ Q, (p+1).factorization 257 := hsum.symm
    _ ≤ ∑ _p ∈ Q, D := sum_le_sum fun p hp => hmax p (mem_filter.mp hp).1
    _ = Q.card*D := by simp
    _ ≤ C*D := Nat.mul_le_mul_right D hcard
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H1_R1
