import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.Multiplicity

/-!
The two Fermat factors are primitive roots modulo each other. The cross-supply
from the smaller factor to the larger is impossible: fourteen or fewer
repeaters are compatible with the admissibility bound on two forced small
repeaters, while the outgoing prime-divisor certificates force fifteen.

The two residual cases retain the precise seed, cross and other odd-component
valuation balances. The reverse cross-supply forces 59932673 to repeat.

Uses the Fermat primality certificates and component forcing lemmas of the
parent reduction by @tinhnhatpham (PR #42429).
-/

namespace OMA.F7Coupling

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private theorem order_certificate {p b d : ℕ} {primePowers : List (ℕ × ℕ)}
    (hpos : 0 < d) (hfac : d = (primePowers.map (fun x => x.1 ^ x.2)).prod)
    (hpow : (b : ZMod p) ^ d = 1)
    (hproper : ∀ q ∈ primePowers, q.1.Prime ∧ (b : ZMod p) ^ (d / q.1) ≠ 1) :
    orderOf (b : ZMod p) = d := by
  refine orderOf_eq_of_pow_and_pow_div_prime hpos hpow (fun q hq hqd => ?_)
  rw [hfac] at hqd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hyPrime, hyPow⟩ := hproper y hy
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hyPrime).mp (hq.dvd_of_dvd_pow hqx)
  exact hyPow

private theorem dvd_component_iff_half_order {p b d e : ℕ} (hp : p.Prime)
    (hd : 0 < d) (ho : orderOf (b : ZMod p) = 2 * d)
    (hhalf : (b : ZMod p) ^ d = -1) :
    p ∣ b ^ e + 1 ↔ e % (2 * d) = d := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hfin : IsOfFinOrder (b : ZMod p) := orderOf_pos_iff.mp (by omega)
  rw [add_eq_zero_iff_eq_neg, ← hhalf, hfin.pow_inj_mod, ho, Nat.mod_eq_of_lt (show d < 2 * d by omega)]

theorem order_Q_mod_P : orderOf (5704689200685129054721 : ZMod 59649589127497217) = 59649589127497216 := by
  change orderOf ((5704689200685129054721 : ℕ) : ZMod 59649589127497217) = 59649589127497216
  refine order_certificate (primePowers := [(2, 9), (116503103764643, 1)])
    (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) ?_
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · refine ⟨by norm_num, ?_⟩
    have h : ((5704689200685129054721 : ℕ) : ZMod 59649589127497217) ^ (59649589127497216 / 2) =
        ((59649589127497216 : ℕ) : ZMod 59649589127497217) := by
      rw [show (59649589127497216 : ℕ) / 2 = 29824794563748608 by norm_num]
      push_cast
      reduce_mod_char
    rw [h]
    exact natCast_ne_one_zmod (by norm_num) (by norm_num)
  · refine ⟨prime_116503103764643, ?_⟩
    have h : ((5704689200685129054721 : ℕ) : ZMod 59649589127497217) ^ (59649589127497216 / 116503103764643) =
        ((45672487111682963 : ℕ) : ZMod 59649589127497217) := by
      rw [show (59649589127497216 : ℕ) / 116503103764643 = 512 by norm_num]
      push_cast
      reduce_mod_char
    rw [h]
    exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem cross_Q_mod_P {e : ℕ} :
    59649589127497217 ∣ 5704689200685129054721 ^ e + 1 ↔ e % 59649589127497216 = 29824794563748608 := by
  apply dvd_component_iff_half_order (d := 29824794563748608)
    prime_F7_1 (by norm_num) order_Q_mod_P
  push_cast
  reduce_mod_char

theorem order_P_mod_Q : orderOf (59649589127497217 : ZMod 5704689200685129054721) = 5704689200685129054720 := by
  change orderOf ((59649589127497217 : ℕ) : ZMod 5704689200685129054721) = 5704689200685129054720
  refine order_certificate (primePowers := [(2, 9), (3, 5), (5, 1), (12497, 1), (733803839347, 1)])
    (by norm_num) (by norm_num) (by push_cast; reduce_mod_char) ?_
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, ?_⟩
    have h : ((59649589127497217 : ℕ) : ZMod 5704689200685129054721) ^ (5704689200685129054720 / 2) =
        ((5704689200685129054720 : ℕ) : ZMod 5704689200685129054721) := by
      rw [show (5704689200685129054720 : ℕ) / 2 = 2852344600342564527360 by norm_num]
      push_cast
      reduce_mod_char
    rw [h]
    exact natCast_ne_one_zmod (by norm_num) (by norm_num)
  · refine ⟨by norm_num, ?_⟩
    have h : ((59649589127497217 : ℕ) : ZMod 5704689200685129054721) ^ (5704689200685129054720 / 3) =
        ((2079877874432748107725 : ℕ) : ZMod 5704689200685129054721) := by
      rw [show (5704689200685129054720 : ℕ) / 3 = 1901563066895043018240 by norm_num]
      push_cast
      reduce_mod_char
    rw [h]
    exact natCast_ne_one_zmod (by norm_num) (by norm_num)
  · refine ⟨by norm_num, ?_⟩
    have h : ((59649589127497217 : ℕ) : ZMod 5704689200685129054721) ^ (5704689200685129054720 / 5) =
        ((5565453435745339352613 : ℕ) : ZMod 5704689200685129054721) := by
      rw [show (5704689200685129054720 : ℕ) / 5 = 1140937840137025810944 by norm_num]
      push_cast
      reduce_mod_char
    rw [h]
    exact natCast_ne_one_zmod (by norm_num) (by norm_num)
  · refine ⟨by norm_num, ?_⟩
    have h : ((59649589127497217 : ℕ) : ZMod 5704689200685129054721) ^ (5704689200685129054720 / 12497) =
        ((1428589292460974342364 : ℕ) : ZMod 5704689200685129054721) := by
      rw [show (5704689200685129054720 : ℕ) / 12497 = 456484692380981760 by norm_num]
      push_cast
      reduce_mod_char
    rw [h]
    exact natCast_ne_one_zmod (by norm_num) (by norm_num)
  · refine ⟨prime_733803839347, ?_⟩
    have h : ((59649589127497217 : ℕ) : ZMod 5704689200685129054721) ^ (5704689200685129054720 / 733803839347) =
        ((107437875639986498886 : ℕ) : ZMod 5704689200685129054721) := by
      rw [show (5704689200685129054720 : ℕ) / 733803839347 = 7774133760 by norm_num]
      push_cast
      reduce_mod_char
    rw [h]
    exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem cross_P_mod_Q {e : ℕ} :
    5704689200685129054721 ∣ 59649589127497217 ^ e + 1 ↔ e % 5704689200685129054720 = 2852344600342564527360 := by
  apply dvd_component_iff_half_order (d := 2852344600342564527360)
    prime_F7_2 (by norm_num) order_P_mod_Q
  push_cast
  reduce_mod_char


private theorem component_valuation {p b d e : ℕ} (hp : p.Prime) (hpOdd : Odd p)
    (hd : 0 < d) (he : e % (2 * d) = d) (hdn : ¬ p ∣ d)
    (hfirst : p ∣ b ^ d + 1) (hsecond : ¬ p ^ 2 ∣ b ^ d + 1) :
    (b ^ e + 1).factorization p = 1 + e.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  have hbase : (b ^ d + 1).factorization p = 1 := by
    have hl := (hp.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp hfirst
    have hu : ¬ 2 ≤ (b ^ d + 1).factorization p := fun h =>
      hsecond ((hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr h)
    exact le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge hu)) hl
  have hx : ¬ p ∣ b ^ d := fun h =>
    hp.not_dvd_one ((Nat.dvd_add_right h).mp hfirst)
  let k := e / (2 * d)
  have hprod : e = d * (2 * k + 1) := by
    have hr := Nat.div_add_mod e (2 * d)
    rw [he] at hr
    dsimp [k]
    linarith
  have hOdd : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hLTE := padicValNat.pow_add_pow hpOdd (y := 1) (by simpa using hfirst) hx hOdd
  rw [one_pow, ← pow_mul] at hLTE
  have hval : padicValNat p e = padicValNat p (2 * k + 1) := by
    rw [hprod, padicValNat.mul hd.ne' (by positivity), padicValNat.eq_zero_of_not_dvd hdn,
      zero_add]
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, hval, hprod, hLTE,
    ← Nat.factorization_def _ hp, hbase]

private theorem balance {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) :
    n.factorization p = ∑ r ∈ n.primeFactors, (r ^ n.factorization r + 1).factorization p := by
  have eq : (∏ r ∈ n.primeFactors, (r ^ n.factorization r + 1)) = 2 * n := by
    simpa only [add_comm] using prod_eq_two_mul hn
  have h := congrArg (fun k : ℕ => k.factorization p) eq
  change (∏ r ∈ n.primeFactors, (r ^ n.factorization r + 1)).factorization p =
    (2 * n).factorization p at h
  rw [Nat.factorization_prod_apply (fun r _ => Nat.succ_ne_zero _),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun hdiv => hp2
      ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdiv)), zero_add] at h
  exact h.symm

private theorem no_self_supply {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hn0 : n ≠ 0) :
    (p ^ n.factorization p + 1).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  have hpPow : p ∣ p ^ n.factorization p :=
    dvd_pow_self p (hp.factorization_pos_of_dvd hn0 hpn).ne'
  exact hp.not_dvd_one ((Nat.dvd_add_right hpPow).mp h)

theorem seed_P {e : ℕ} (he : e % 256 = 128) :
    (2 ^ e + 1).factorization 59649589127497217 = 1 + e.factorization 59649589127497217 := by
  apply component_valuation prime_F7_1 (by decide) (d := 128)
    (by norm_num) he (by norm_num) (by norm_num)
  norm_num

theorem seed_Q {e : ℕ} (he : e % 256 = 128) :
    (2 ^ e + 1).factorization 5704689200685129054721 = 1 + e.factorization 5704689200685129054721 := by
  apply component_valuation prime_F7_2 (by decide) (d := 128)
    (by norm_num) he (by norm_num) (by norm_num)
  norm_num

theorem cross_valuation_Q_mod_P {e : ℕ} :
    (5704689200685129054721 ^ e + 1).factorization 59649589127497217 = if e % 59649589127497216 = 29824794563748608 then 1 + e.factorization 59649589127497217 else 0 := by
  split_ifs with he
  · apply component_valuation prime_F7_1 (by decide) (d := 29824794563748608)
      (by norm_num) he (by norm_num) (cross_Q_mod_P.mpr (by norm_num))
    rw [← ZMod.natCast_eq_zero_iff]
    change ¬ ((5704689200685129054721 ^ 29824794563748608 + 1 : ℕ) : ZMod 3558073483079234201643166342745089) = 0
    push_cast
    have h : (5704689200685129054721 : ZMod 3558073483079234201643166342745089) ^ 29824794563748608 + 1 = (2397820639685083016399785074915778 : ZMod 3558073483079234201643166342745089) := by
      reduce_mod_char
    rw [h]
    decide
  · exact Nat.factorization_eq_zero_of_not_dvd (fun h => he (cross_Q_mod_P.mp h))

theorem cross_valuation_P_mod_Q {e : ℕ} :
    (59649589127497217 ^ e + 1).factorization 5704689200685129054721 = if e % 5704689200685129054720 = 2852344600342564527360 then 1 + e.factorization 5704689200685129054721 else 0 := by
  split_ifs with he
  · apply component_valuation prime_F7_2 (by decide) (d := 2852344600342564527360)
      (by norm_num) he (by norm_num) (cross_P_mod_Q.mpr (by norm_num))
    rw [← ZMod.natCast_eq_zero_iff]
    change ¬ ((59649589127497217 ^ 2852344600342564527360 + 1 : ℕ) : ZMod 32543478876413536638615597248022891012387841) = 0
    push_cast
    have h : (59649589127497217 : ZMod 32543478876413536638615597248022891012387841) ^ 2852344600342564527360 + 1 = (8759937864181419222377296304777872053840382 : ZMod 32543478876413536638615597248022891012387841) := by
      reduce_mod_char
    rw [h]
    decide
  · exact Nat.factorization_eq_zero_of_not_dvd (fun h => he (cross_P_mod_Q.mp h))


private theorem balance_three {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hneq : p ≠ q)
    (h2n : 2 ∣ n) (hpn : p ∣ n) (hqn : q ∣ n) :
    n.factorization p =
      (2 ^ padicValNat 2 n + 1).factorization p +
      (q ^ n.factorization q + 1).factorization p +
      ∑ r ∈ ((n.primeFactors.erase 2).erase p).erase q,
        (r ^ n.factorization r + 1).factorization p := by
  have mem₂ := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn.2.ne'⟩
  have memP := Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩⟩
  have memQ := Finset.mem_erase.mpr ⟨hneq.symm, Finset.mem_erase.mpr
    ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩⟩⟩
  rw [balance hn hp hp2, ← Finset.sum_erase_add _ _ mem₂,
    ← Finset.sum_erase_add _ _ memP, ← Finset.sum_erase_add _ _ memQ,
    no_self_supply hp hpn hn.2.ne', add_zero, Nat.factorization_def n Nat.prime_two]
  ac_rfl

theorem simultaneous_incoming {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 256 = 128)
    (hP : 59649589127497217 ∣ n) (hQ : 5704689200685129054721 ∣ n) :
    n.factorization 59649589127497217 =
      (1 + (padicValNat 2 n).factorization 59649589127497217) +
      (if n.factorization 5704689200685129054721 % 59649589127497216 = 29824794563748608
        then 1 + (n.factorization 5704689200685129054721).factorization 59649589127497217 else 0) +
      (∑ r ∈ ((n.primeFactors.erase 2).erase 59649589127497217).erase 5704689200685129054721,
        (r ^ n.factorization r + 1).factorization 59649589127497217) ∧
    n.factorization 5704689200685129054721 =
      (1 + (padicValNat 2 n).factorization 5704689200685129054721) +
      (if n.factorization 59649589127497217 % 5704689200685129054720 = 2852344600342564527360
        then 1 + (n.factorization 59649589127497217).factorization 5704689200685129054721 else 0) +
      ∑ r ∈ ((n.primeFactors.erase 2).erase 59649589127497217).erase 5704689200685129054721,
        (r ^ n.factorization r + 1).factorization 5704689200685129054721 := by
  have hm := Nat.mod_le (padicValNat 2 n) 256
  rw [ha] at hm
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 128).trans hm)
  constructor
  · rw [balance_three hn prime_F7_1 prime_F7_2 (by decide) (by decide) (by decide) h2n hP hQ,
      seed_P ha, cross_valuation_Q_mod_P]
  · have herase : ((n.primeFactors.erase 2).erase 5704689200685129054721).erase 59649589127497217 =
        ((n.primeFactors.erase 2).erase 59649589127497217).erase 5704689200685129054721 := by
      ext r
      simp only [Finset.mem_erase]
      tauto
    rw [balance_three hn prime_F7_2 prime_F7_1 (by decide) (by decide) (by decide) h2n hQ hP,
      seed_Q ha, cross_valuation_P_mod_Q, herase]


theorem excluded_257_pair {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hP : 59649589127497217 ∣ n) (hQ : 5704689200685129054721 ∣ n)
    (h257 : ¬ 257 ∣ n) :
    n.factorization 59649589127497217 % 256 ≠ 128 ∧
    n.factorization 5704689200685129054721 % 256 ≠ 128 := by
  constructor
  · exact excluded_residue hn prime_F7_1 hP (d := 128) (by decide)
      (dvd_pow_add_one_mod (r := 86) (by decide) (by decide) (by reduce_mod_char)) h257
  · exact excluded_residue hn prime_F7_2 hQ (d := 128) (by decide)
      (dvd_pow_add_one_mod (r := 6) (by decide) (by decide) (by reduce_mod_char)) h257

end OMA.F7Coupling

namespace OMA.F7Forward

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22

private theorem prime_of_lucas {p b : ℕ} {factors : List (ℕ × ℕ)}
    (hfac : p - 1 = (factors.map (fun x => x.1 ^ x.2)).prod)
    (hpow : (b : ZMod p) ^ (p - 1) = 1)
    (hproper : ∀ q ∈ factors, q.1.Prime ∧ (b : ZMod p) ^ ((p - 1) / q.1) ≠ 1) :
    p.Prime := by
  refine lucas_primality p (b : ZMod p) hpow (fun q hq hqd => ?_)
  rw [hfac] at hqd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hyPrime, hyPow⟩ := hproper y hy
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hyPrime).mp (hq.dvd_of_dvd_pow hqx)
  exact hyPow

private theorem force_prime_mem {n r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n)
    (hbad : n.factorization r ≠ 1) : r ∈ S := by
  have hpos := hr.factorization_pos_of_dvd hn.2.ne' hrn
  exact (hS r).mpr ⟨hr, hr2, (hr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩

private theorem repel_forbidden_divisor {n r d : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n)
    (hd2 : d.Coprime 2) (hdr : d ∣ r + 1) (hdn : ¬d ∣ n) : r ∈ S := by
  apply force_prime_mem hn hS hr hr2 hrn
  intro he
  exact hdn (component_divisor hn hr hrn hd2 (by simpa [he] using hdr))

private theorem force_collision_with_223 {n r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ p ∈ S, 2626 ≤ p)
    (h223 : 223 ∣ n) (hr : r.Prime) (hr2 : r ≠ 2) (hr223 : r ≠ 223) (hrn : r ∣ n)
    (h7 : 7 ∣ r + 1) : r ∈ S := by
  apply force_prime_mem hn hS hr hr2 hrn
  intro he
  have hex : n.factorization r % (2 * 1) ≠ 1 :=
    excluded_residue_pair hn hS hge hr hrn (r := 223) (q := 7) (by norm_num)
      (by decide) h223 (by decide) hr223 (by norm_num) (by decide) (by decide)
      (by decide) (by simpa using h7)
  exact hex (by rw [he])

private theorem prime_972933121 : Nat.Prime 972933121 := by
  refine prime_of_lucas (b := 7) (factors := [(2, 11), (3, 5), (5, 1), (17, 1), (23, 1)])
    (by norm_num) ?_ ?_
  · rw [show (972933121 : ℕ) - 1 = 972933120 by norm_num]
    push_cast
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 972933121) ^ ((972933121 - 1) / 2 : ℕ) =
          ((972933120 : ℕ) : ZMod 972933121) := by
        rw [show ((972933121 : ℕ) - 1) / 2 = 486466560 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 972933121) ^ ((972933121 - 1) / 3 : ℕ) =
          ((230737602 : ℕ) : ZMod 972933121) := by
        rw [show ((972933121 : ℕ) - 1) / 3 = 324311040 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 972933121) ^ ((972933121 - 1) / 5 : ℕ) =
          ((455313620 : ℕ) : ZMod 972933121) := by
        rw [show ((972933121 : ℕ) - 1) / 5 = 194586624 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 972933121) ^ ((972933121 - 1) / 17 : ℕ) =
          ((368853655 : ℕ) : ZMod 972933121) := by
        rw [show ((972933121 : ℕ) - 1) / 17 = 57231360 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((7 : ℕ) : ZMod 972933121) ^ ((972933121 - 1) / 23 : ℕ) =
          ((670032572 : ℕ) : ZMod 972933121) := by
        rw [show ((972933121 : ℕ) - 1) / 23 = 42301440 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_1842757633 : Nat.Prime 1842757633 := by
  refine prime_of_lucas (b := 5) (factors := [(2, 14), (3, 2), (12497, 1)])
    (by norm_num) ?_ ?_
  · rw [show (1842757633 : ℕ) - 1 = 1842757632 by norm_num]
    push_cast
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      have h : ((5 : ℕ) : ZMod 1842757633) ^ ((1842757633 - 1) / 2 : ℕ) =
          ((1842757632 : ℕ) : ZMod 1842757633) := by
        rw [show ((1842757633 : ℕ) - 1) / 2 = 921378816 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((5 : ℕ) : ZMod 1842757633) ^ ((1842757633 - 1) / 3 : ℕ) =
          ((1619833979 : ℕ) : ZMod 1842757633) := by
        rw [show ((1842757633 : ℕ) - 1) / 3 = 614252544 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((5 : ℕ) : ZMod 1842757633) ^ ((1842757633 - 1) / 12497 : ℕ) =
          ((674806888 : ℕ) : ZMod 1842757633) := by
        rw [show ((1842757633 : ℕ) - 1) / 12497 = 147456 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_3627929089 : Nat.Prime 3627929089 := by
  refine prime_of_lucas (b := 13) (factors := [(2, 9), (3, 4), (7, 1), (12497, 1)])
    (by norm_num) ?_ ?_
  · rw [show (3627929089 : ℕ) - 1 = 3627929088 by norm_num]
    push_cast
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      have h : ((13 : ℕ) : ZMod 3627929089) ^ ((3627929089 - 1) / 2 : ℕ) =
          ((3627929088 : ℕ) : ZMod 3627929089) := by
        rw [show ((3627929089 : ℕ) - 1) / 2 = 1813964544 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((13 : ℕ) : ZMod 3627929089) ^ ((3627929089 - 1) / 3 : ℕ) =
          ((3420751723 : ℕ) : ZMod 3627929089) := by
        rw [show ((3627929089 : ℕ) - 1) / 3 = 1209309696 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((13 : ℕ) : ZMod 3627929089) ^ ((3627929089 - 1) / 7 : ℕ) =
          ((3500781587 : ℕ) : ZMod 3627929089) := by
        rw [show ((3627929089 : ℕ) - 1) / 7 = 518275584 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((13 : ℕ) : ZMod 3627929089) ^ ((3627929089 - 1) / 12497 : ℕ) =
          ((1650279263 : ℕ) : ZMod 3627929089) := by
        rw [show ((3627929089 : ℕ) - 1) / 12497 = 290304 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_398035648513 : Nat.Prime 398035648513 := by
  refine prime_of_lucas (b := 5) (factors := [(2, 17), (3, 5), (12497, 1)])
    (by norm_num) ?_ ?_
  · rw [show (398035648513 : ℕ) - 1 = 398035648512 by norm_num]
    push_cast
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      have h : ((5 : ℕ) : ZMod 398035648513) ^ ((398035648513 - 1) / 2 : ℕ) =
          ((398035648512 : ℕ) : ZMod 398035648513) := by
        rw [show ((398035648513 : ℕ) - 1) / 2 = 199017824256 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((5 : ℕ) : ZMod 398035648513) ^ ((398035648513 - 1) / 3 : ℕ) =
          ((8242766823 : ℕ) : ZMod 398035648513) := by
        rw [show ((398035648513 : ℕ) - 1) / 3 = 132678549504 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((5 : ℕ) : ZMod 398035648513) ^ ((398035648513 - 1) / 12497 : ℕ) =
          ((55111805571 : ℕ) : ZMod 398035648513) := by
        rw [show ((398035648513 : ℕ) - 1) / 12497 = 31850496 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_16906840458554881 : Nat.Prime 16906840458554881 := by
  refine prime_of_lucas (b := 11) (factors := [(2, 9), (3, 2), (5, 1), (733803839347, 1)])
    (by norm_num) ?_ ?_
  · rw [show (16906840458554881 : ℕ) - 1 = 16906840458554880 by norm_num]
    push_cast
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      have h : ((11 : ℕ) : ZMod 16906840458554881) ^ ((16906840458554881 - 1) / 2 : ℕ) =
          ((16906840458554880 : ℕ) : ZMod 16906840458554881) := by
        rw [show ((16906840458554881 : ℕ) - 1) / 2 = 8453420229277440 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((11 : ℕ) : ZMod 16906840458554881) ^ ((16906840458554881 - 1) / 3 : ℕ) =
          ((10125470443844836 : ℕ) : ZMod 16906840458554881) := by
        rw [show ((16906840458554881 : ℕ) - 1) / 3 = 5635613486184960 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((11 : ℕ) : ZMod 16906840458554881) ^ ((16906840458554881 - 1) / 5 : ℕ) =
          ((14158962225143015 : ℕ) : ZMod 16906840458554881) := by
        rw [show ((16906840458554881 : ℕ) - 1) / 5 = 3381368091710976 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨prime_733803839347, ?_⟩
      have h : ((11 : ℕ) : ZMod 16906840458554881) ^ ((16906840458554881 - 1) / 733803839347 : ℕ) =
          ((1885458071652426 : ℕ) : ZMod 16906840458554881) := by
        rw [show ((16906840458554881 : ℕ) - 1) / 733803839347 = 23040 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_730375507809570817 : Nat.Prime 730375507809570817 := by
  refine prime_of_lucas (b := 5) (factors := [(2, 12), (3, 5), (733803839347, 1)])
    (by norm_num) ?_ ?_
  · rw [show (730375507809570817 : ℕ) - 1 = 730375507809570816 by norm_num]
    push_cast
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      have h : ((5 : ℕ) : ZMod 730375507809570817) ^ ((730375507809570817 - 1) / 2 : ℕ) =
          ((730375507809570816 : ℕ) : ZMod 730375507809570817) := by
        rw [show ((730375507809570817 : ℕ) - 1) / 2 = 365187753904785408 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((5 : ℕ) : ZMod 730375507809570817) ^ ((730375507809570817 - 1) / 3 : ℕ) =
          ((708499005790897797 : ℕ) : ZMod 730375507809570817) := by
        rw [show ((730375507809570817 : ℕ) - 1) / 3 = 243458502603190272 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨prime_733803839347, ?_⟩
      have h : ((5 : ℕ) : ZMod 730375507809570817) ^ ((730375507809570817 - 1) / 733803839347 : ℕ) =
          ((446026061564905252 : ℕ) : ZMod 730375507809570817) := by
        rw [show ((730375507809570817 : ℕ) - 1) / 733803839347 = 995328 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_5911758547008023041 : Nat.Prime 5911758547008023041 := by
  refine prime_of_lucas (b := 14) (factors := [(2, 9), (3, 1), (5, 1), (1049, 1), (733803839347, 1)])
    (by norm_num) ?_ ?_
  · rw [show (5911758547008023041 : ℕ) - 1 = 5911758547008023040 by norm_num]
    push_cast
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      have h : ((14 : ℕ) : ZMod 5911758547008023041) ^ ((5911758547008023041 - 1) / 2 : ℕ) =
          ((5911758547008023040 : ℕ) : ZMod 5911758547008023041) := by
        rw [show ((5911758547008023041 : ℕ) - 1) / 2 = 2955879273504011520 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((14 : ℕ) : ZMod 5911758547008023041) ^ ((5911758547008023041 - 1) / 3 : ℕ) =
          ((3731059826238154344 : ℕ) : ZMod 5911758547008023041) := by
        rw [show ((5911758547008023041 : ℕ) - 1) / 3 = 1970586182336007680 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((14 : ℕ) : ZMod 5911758547008023041) ^ ((5911758547008023041 - 1) / 5 : ℕ) =
          ((3255670626849827282 : ℕ) : ZMod 5911758547008023041) := by
        rw [show ((5911758547008023041 : ℕ) - 1) / 5 = 1182351709401604608 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((14 : ℕ) : ZMod 5911758547008023041) ^ ((5911758547008023041 - 1) / 1049 : ℕ) =
          ((456697443359998156 : ℕ) : ZMod 5911758547008023041) := by
        rw [show ((5911758547008023041 : ℕ) - 1) / 1049 = 5635613486184960 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨prime_733803839347, ?_⟩
      have h : ((14 : ℕ) : ZMod 5911758547008023041) ^ ((5911758547008023041 - 1) / 733803839347 : ℕ) =
          ((2443857896570732889 : ℕ) : ZMod 5911758547008023041) := by
        rw [show ((5911758547008023041 : ℕ) - 1) / 733803839347 = 8056320 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem seven_additional {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ p ∈ S, 2626 ≤ p)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ n → p < 2100 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607)
    (h223 : 223 ∣ n) (hP : 59649589127497217 ∣ n)
    (he : n.factorization 59649589127497217 % 5704689200685129054720 =
      2852344600342564527360) :
    972933121 ∈ S ∧
    1842757633 ∈ S ∧
    3627929089 ∈ S ∧
    398035648513 ∈ S ∧
    16906840458554881 ∈ S ∧
    730375507809570817 ∈ S ∧
    5911758547008023041 ∈ S := by
  have force {r : ℕ} (hr2 : r.Coprime 2)
      (hr : r ∣ 59649589127497217 ^ 2852344600342564527360 + 1) : r ∣ n :=
    required_divisor hn prime_F7_1 hP hr2 hr he
  have d972933121 : 972933121 ∣ n := force (by decide)
    (dvd_pow_add_one_mod (r := 305315224) (by decide) (by decide) (by reduce_mod_char))
  have d1842757633 : 1842757633 ∣ n := force (by decide)
    (dvd_pow_add_one_mod (r := 1821514164) (by decide) (by decide) (by reduce_mod_char))
  have d3627929089 : 3627929089 ∣ n := force (by decide)
    (dvd_pow_add_one_mod (r := 2586062420) (by decide) (by decide) (by reduce_mod_char))
  have d398035648513 : 398035648513 ∣ n := force (by decide)
    (dvd_pow_add_one_mod (r := 364876987550) (by decide) (by decide) (by reduce_mod_char))
  have d16906840458554881 : 16906840458554881 ∣ n := force (by decide)
    (dvd_pow_add_one_mod (r := 8929067751832574) (by decide) (by decide) (by reduce_mod_char))
  have d730375507809570817 : 730375507809570817 ∣ n := force (by decide)
    (dvd_pow_add_one_mod (r := 59649589127497217) (by decide) (by decide) (by reduce_mod_char))
  have d5911758547008023041 : 5911758547008023041 ∣ n := force (by decide)
    (dvd_pow_add_one_mod (r := 59649589127497217) (by decide) (by decide) (by reduce_mod_char))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact repel_forbidden_divisor hn hS prime_972933121 (by decide) d972933121
      (d := 29) (by decide) (by decide) (fun h => by
        have hbad := hsmall 29 (by norm_num) h (by decide)
        norm_num at hbad)
  · exact repel_forbidden_divisor hn hS prime_1842757633 (by decide) d1842757633
      (d := 79) (by decide) (by decide) (fun h => by
        have hbad := hsmall 79 (by norm_num) h (by decide)
        norm_num at hbad)
  · exact repel_forbidden_divisor hn hS prime_3627929089 (by decide) d3627929089
      (d := 101) (by decide) (by decide) (fun h => by
        have hbad := hsmall 101 (by norm_num) h (by decide)
        norm_num at hbad)
  · exact force_collision_with_223 hn hS hge h223 prime_398035648513
      (by decide) (by decide) d398035648513 (by decide)
  · exact repel_forbidden_divisor hn hS prime_16906840458554881 (by decide) d16906840458554881
      (d := 11) (by decide) (by decide) (fun h => by
        have hbad := hsmall 11 (by norm_num) h (by decide)
        norm_num at hbad)
  · exact repel_forbidden_divisor hn hS prime_730375507809570817 (by decide) d730375507809570817
      (d := 13) (by decide) (by decide) (fun h => by
        have hbad := hsmall 13 (by norm_num) h (by decide)
        norm_num at hbad)
  · exact repel_forbidden_divisor hn hS prime_5911758547008023041 (by decide) d5911758547008023041
      (d := 17) (by decide) (by decide) (fun h => by
        have hbad := hsmall 17 (by norm_num) h (by decide)
        norm_num at hbad)

theorem card_lt_fifteen {S : Finset ℕ} {r : ℕ}
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hbound : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h23041 : 23041 ∈ S) (hr : r ∈ S) (hrCases : r = 15361 ∨ r = 7681) :
    S.card < 15 := by
  by_contra! hcard
  have hsum := sum_inv_le_of_adm hadm hbound
  have hsub : ({r, 23041} : Finset ℕ) ⊆ S := by
    intro t ht
    rcases Finset.mem_insert.mp ht with h | h
    · exact h ▸ hr
    · exact (Finset.mem_singleton.mp h) ▸ h23041
  have hle : ∑ z ∈ ({r, 23041} : Finset ℕ), (1 / (z : ℚ)) ≤
      ∑ z ∈ S, (1 / (z : ℚ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hcast : (15 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard
  have hnonneg : 0 ≤ ∑ z ∈ S, (1 / (z : ℚ)) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hmul := mul_le_mul_of_nonneg_right (show (18 : ℚ) ≤ (S.card : ℚ) + 3 by linarith) hnonneg
  rcases hrCases with rfl | rfl <;>
    rw [Finset.sum_pair (by decide)] at hle <;>
    norm_num [one_div] at hle hsum hmul <;> linarith


private theorem prime_59932673 : Nat.Prime 59932673 := by
  refine prime_of_lucas (b := 3) (factors := [(2, 15), (31, 1), (59, 1)])
    (by norm_num) ?_ ?_
  · rw [show (59932673 : ℕ) - 1 = 59932672 by norm_num]
    push_cast
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      have h : ((3 : ℕ) : ZMod 59932673) ^ ((59932673 - 1) / 2 : ℕ) =
          ((59932672 : ℕ) : ZMod 59932673) := by
        rw [show ((59932673 : ℕ) - 1) / 2 = 29966336 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((3 : ℕ) : ZMod 59932673) ^ ((59932673 - 1) / 31 : ℕ) =
          ((34297169 : ℕ) : ZMod 59932673) := by
        rw [show ((59932673 : ℕ) - 1) / 31 = 1933312 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      have h : ((3 : ℕ) : ZMod 59932673) ^ ((59932673 - 1) / 59 : ℕ) =
          ((14293952 : ℕ) : ZMod 59932673) := by
        rw [show ((59932673 : ℕ) - 1) / 59 = 1015808 by norm_num]
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem reverse_forced {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 2626 ≤ z)
    (h5 : 5 ∣ n) (hQ : 5704689200685129054721 ∣ n)
    (he : n.factorization 5704689200685129054721 % 59649589127497216 =
      29824794563748608) :
    59932673 ∈ S := by
  have hr := prime_59932673
  have hd : 59932673 ∣ 5704689200685129054721 ^ 29824794563748608 + 1 :=
    dvd_pow_add_one_of_eq (by decide) (by push_cast; reduce_mod_char)
  have hrn := required_divisor hn prime_F7_2 hQ (by decide) hd he
  apply force_prime_mem hn hS hr (by decide) hrn
  intro he1
  have hex : n.factorization 59932673 % (2 * 1) ≠ 1 :=
    excluded_residue_pair hn hS hge hr hrn (r := 5) (q := 3)
      (by norm_num) (by decide) h5 (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  exact hex (by rw [he1])

end OMA.F7Forward
namespace Erdos1052F7CrossKernel

open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22

private lemma factorization_eq_one_of_not_mem {n r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n) (hrS : r ∉ S) :
    n.factorization r = 1 := by
  have hpos := hr.factorization_pos_of_dvd (sum_udiv_of_isUnitaryPerfect hn).1.ne' hrn
  have hlt : n.factorization r < 2 := by
    by_contra! hge
    exact hrS ((hS r).mpr ⟨hr, hr2, (Nat.pow_dvd_pow r hge).trans (Nat.ordProj_dvd n r)⟩)
  omega

private lemma mem_of_forbidden_successor {n r d : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n)
    (hd2 : d.Coprime 2) (hdr : d ∣ r + 1) (hdn : ¬ d ∣ n) : r ∈ S := by
  by_contra hrS
  have he := factorization_eq_one_of_not_mem hn hS hr hr2 hrn hrS
  apply hdn (component_divisor hn hr hrn hd2 ?_)
  simpa [he] using hdr

private lemma div_15361 : 15361 ∣ 59649589127497217 ^ (2852344600342564527360 : ℕ) + 1 :=
  dvd_pow_add_one_mod (r := 10600) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char)

private lemma div_23041 : 23041 ∣ 59649589127497217 ^ (2852344600342564527360 : ℕ) + 1 :=
  dvd_pow_add_one_mod (r := 14867) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char)

private lemma div_1199617 : 1199617 ∣ 59649589127497217 ^ (2852344600342564527360 : ℕ) + 1 :=
  dvd_pow_add_one_mod (r := 713071) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char)

/-- A half-period residue at the first Fermat factor forces three further odd repeaters. -/
theorem forced_repeaters {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 2626 ≤ z)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hP : 59649589127497217 ∣ n)
    (he : n.factorization (59649589127497217 : ℕ) % ((5704689200685129054721 : ℕ) - 1) = ((5704689200685129054721 : ℕ) - 1) / 2) :
    23041 ∈ S ∧ 1199617 ∈ S ∧ (15361 ∈ S ∨ 7681 ∈ S) := by
  change n.factorization (59649589127497217 : ℕ) % (2 * 2852344600342564527360) = (2852344600342564527360 : ℕ) at he
  have h15361 := required_divisor hn prime_F7_1 hP (by decide) div_15361 he
  have h23041 := required_divisor hn prime_F7_1 hP (by decide) div_23041 he
  have h1199617 := required_divisor hn prime_F7_1 hP (by decide) div_1199617 he
  have h41 : ¬ 41 ∣ n := by
    intro h
    have hh := hsmall 41 (by norm_num) h (by norm_num)
    norm_num at hh
  have h23 : ¬ 23 ∣ n := by
    intro h
    have hh := hsmall 23 (by norm_num) h (by norm_num)
    norm_num at hh
  have h49 : ¬ 7 ^ 2 ∣ n := by
    intro h
    have hh := hge 7 ((hS 7).mpr ⟨by norm_num, by decide, h⟩)
    exact absurd hh (by decide)
  refine ⟨mem_of_forbidden_successor hn hS (by norm_num) (by decide) h23041
    (by decide) (by decide) h41,
    mem_of_forbidden_successor hn hS (by norm_num) (by decide) h1199617
      (by decide) (by decide) h49, ?_⟩
  by_cases hr : 15361 ∈ S
  · exact Or.inl hr
  · have har := factorization_eq_one_of_not_mem hn hS (by norm_num) (by decide) h15361 hr
    have h7681 : 7681 ∣ n :=
      component_divisor hn (by norm_num) h15361 (by decide) (by rw [har]; decide)
    exact Or.inr (mem_of_forbidden_successor hn hS (by norm_num) (by decide) h7681
      (by decide) (by decide) h23)

private lemma divisor_of_simple_successor {n r d : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n) (hrS : r ∉ S)
    (hd : d.Coprime 2) (hdr : d ∣ r + 1) : d ∣ n := by
  apply component_divisor hn hr hrn hd
  simpa [factorization_eq_one_of_not_mem hn hS hr hr2 hrn hrS] using hdr

private lemma prime_of_lucas_factors {p : ℕ} (a : ZMod p) (factors : List (ℕ × ℕ))
    (hf : p - 1 = (factors.map fun x => x.1 ^ x.2).prod)
    (hpow : a ^ (p - 1) = 1)
    (hcheck : ∀ x ∈ factors, x.1.Prime ∧ a ^ ((p - 1) / x.1) ≠ 1) : p.Prime := by
  refine lucas_primality p a hpow (fun q hq hd => ?_)
  rw [hf] at hd
  obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  obtain ⟨hprime, hneq⟩ := hcheck x hx
  have heq := (Nat.prime_dvd_prime_iff_eq hq hprime).mp (hq.dvd_of_dvd_pow hqy)
  rwa [heq]

private lemma prime_11560961 : Nat.Prime 11560961 := by
  refine prime_of_lucas_factors (6 : ZMod 11560961) [(2, 11), (5, 1), (1129, 1)] (by norm_num) ?_ ?_
  · change (6 : ZMod 11560961) ^ 11560960 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      change (6 : ZMod 11560961) ^ 5780480 ≠ 1
      have h : (6 : ZMod 11560961) ^ 5780480 = ((11560960 : ℕ) : ZMod 11560961) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      change (6 : ZMod 11560961) ^ 2312192 ≠ 1
      have h : (6 : ZMod 11560961) ^ 2312192 = ((3261212 : ℕ) : ZMod 11560961) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      change (6 : ZMod 11560961) ^ 10240 ≠ 1
      have h : (6 : ZMod 11560961) ^ 10240 = ((9111615 : ℕ) : ZMod 11560961) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private lemma prime_89372161 : Nat.Prime 89372161 := by
  refine prime_of_lucas_factors (11 : ZMod 89372161) [(2, 9), (3, 4), (5, 1), (431, 1)] (by norm_num) ?_ ?_
  · change (11 : ZMod 89372161) ^ 89372160 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      change (11 : ZMod 89372161) ^ 44686080 ≠ 1
      have h : (11 : ZMod 89372161) ^ 44686080 = ((89372160 : ℕ) : ZMod 89372161) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      change (11 : ZMod 89372161) ^ 29790720 ≠ 1
      have h : (11 : ZMod 89372161) ^ 29790720 = ((1568941 : ℕ) : ZMod 89372161) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      change (11 : ZMod 89372161) ^ 17874432 ≠ 1
      have h : (11 : ZMod 89372161) ^ 17874432 = ((9388311 : ℕ) : ZMod 89372161) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      change (11 : ZMod 89372161) ^ 207360 ≠ 1
      have h : (11 : ZMod 89372161) ^ 207360 = ((88059489 : ℕ) : ZMod 89372161) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private lemma prime_12441601 : Nat.Prime 12441601 := by
  refine prime_of_lucas_factors (11 : ZMod 12441601) [(2, 11), (3, 5), (5, 2)] (by norm_num) ?_ ?_
  · change (11 : ZMod 12441601) ^ 12441600 = 1
    reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      change (11 : ZMod 12441601) ^ 6220800 ≠ 1
      have h : (11 : ZMod 12441601) ^ 6220800 = ((12441600 : ℕ) : ZMod 12441601) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      change (11 : ZMod 12441601) ^ 4147200 ≠ 1
      have h : (11 : ZMod 12441601) ^ 4147200 = ((4366083 : ℕ) : ZMod 12441601) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      change (11 : ZMod 12441601) ^ 2488320 ≠ 1
      have h : (11 : ZMod 12441601) ^ 2488320 = ((6702137 : ℕ) : ZMod 12441601) := by
        push_cast
        reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private lemma div_11560961 : 11560961 ∣ 59649589127497217 ^ (2852344600342564527360 : ℕ) + 1 :=
  dvd_pow_add_one_mod (r := 8436521) (by norm_num) (by norm_num)
    (by push_cast; reduce_mod_char)

private lemma div_89372161 : 89372161 ∣ 59649589127497217 ^ (2852344600342564527360 : ℕ) + 1 :=
  dvd_pow_add_one_mod (r := 13345466) (by norm_num) (by norm_num)
    (by push_cast; reduce_mod_char)

private lemma div_12441601 : 12441601 ∣ 59649589127497217 ^ (2852344600342564527360 : ℕ) + 1 :=
  dvd_pow_add_one_mod (r := 8932793) (by norm_num) (by norm_num)
    (by push_cast; reduce_mod_char)

/-- Three more disjoint groups also supply a repeated prime under the half-period residue. -/
theorem more_forced_repeaters {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 2626 ≤ z)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hP : 59649589127497217 ∣ n)
    (he : n.factorization (59649589127497217 : ℕ) % ((5704689200685129054721 : ℕ) - 1) = ((5704689200685129054721 : ℕ) - 1) / 2) :
    11560961 ∈ S ∧ 89372161 ∈ S ∧ (12441601 ∈ S ∨ 200671 ∈ S ∨ 6271 ∈ S) := by
  change n.factorization (59649589127497217 : ℕ) % (2 * 2852344600342564527360) = (2852344600342564527360 : ℕ) at he
  have h11560961 := required_divisor hn prime_F7_1 hP (by decide) div_11560961 he
  have h89372161 := required_divisor hn prime_F7_1 hP (by decide) div_89372161 he
  have h12441601 := required_divisor hn prime_F7_1 hP (by decide) div_12441601 he
  have h11 : ¬ 11 ∣ n := by
    intro h
    have hh := hsmall 11 (by norm_num) h (by norm_num)
    norm_num at hh
  have h49 : ¬ 7 ^ 2 ∣ n := by
    intro h
    have hh := hge 7 ((hS 7).mpr ⟨by norm_num, by decide, h⟩)
    exact absurd hh (by decide)
  refine ⟨mem_of_forbidden_successor hn hS prime_11560961 (by decide) h11560961
    (by decide) (by decide) h49,
    mem_of_forbidden_successor hn hS prime_89372161 (by decide) h89372161
      (by decide) (by decide) h11, ?_⟩
  by_cases h1 : 12441601 ∈ S
  · exact Or.inl h1
  · have h200671 := divisor_of_simple_successor (d := 200671) hn hS prime_12441601
      (by decide) h12441601 h1 (by decide) (by decide)
    by_cases h2 : 200671 ∈ S
    · exact Or.inr (Or.inl h2)
    · have h6271 := divisor_of_simple_successor (d := 6271) hn hS (by norm_num)
        (by decide) h200671 h2 (by decide) (by decide)
      exact Or.inr (Or.inr (mem_of_forbidden_successor hn hS (by norm_num) (by decide)
        h6271 (by decide) (by decide) h49))

/-- The explicit repeater groups forced by the cross residue. -/
theorem forced_repeaters_extended {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 2626 ≤ z)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hP : 59649589127497217 ∣ n)
    (he : n.factorization 59649589127497217 % (5704689200685129054721 - 1) =
      (5704689200685129054721 - 1) / 2) :
    23041 ∈ S ∧ 1199617 ∈ S ∧ 11560961 ∈ S ∧ 89372161 ∈ S ∧
      (15361 ∈ S ∨ 7681 ∈ S) ∧ (12441601 ∈ S ∨ 200671 ∈ S ∨ 6271 ∈ S) := by
  obtain ⟨h1, h2, h3⟩ := forced_repeaters hn hS hge hsmall hP he
  obtain ⟨h4, h5, h6⟩ := more_forced_repeaters hn hS hge hsmall hP he
  exact ⟨h1, h2, h4, h5, h3, h6⟩

end Erdos1052F7CrossKernel

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22
open OMA.F7Coupling OMA.F7Forward

theorem no_forward_residue {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hge : ∀ z ∈ S, 2626 ≤ z)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h223 : 223 ∣ n) (hP : 59649589127497217 ^ 16 ∣ n) (hQ : 5704689200685129054721 ^ 8 ∣ n) :
    n.factorization 59649589127497217 % 5704689200685129054720 ≠
      2852344600342564527360 := by
  intro hex
  have hmemP := (hS 59649589127497217).mpr
    ⟨prime_F7_1, by decide, (Nat.pow_dvd_pow _ (by decide : 2 ≤ 16)).trans hP⟩
  have hmemQ := (hS 5704689200685129054721).mpr
    ⟨prime_F7_2, by decide, (Nat.pow_dvd_pow _ (by decide : 2 ≤ 8)).trans hQ⟩
  have hp : 59649589127497217 ∣ n := (dvd_pow_self _ (by decide : 16 ≠ 0)).trans hP
  obtain ⟨h23041, h1199617, h11560961, h89372161, hu, hv⟩ :=
    Erdos1052F7CrossKernel.forced_repeaters_extended hn hS hge hsmall hp hex
  obtain ⟨h972933121, h1842757633, h3627929089, h398035648513, h16906840458554881,
    h730375507809570817, h5911758547008023041⟩ :=
    seven_additional hn hS hge hsmall h223 hp hex
  obtain ⟨u, hu, huCases⟩ : ∃ u ∈ S, u = 15361 ∨ u = 7681 :=
    hu.elim (fun h => ⟨15361, h, Or.inl rfl⟩) (fun h => ⟨7681, h, Or.inr rfl⟩)
  obtain ⟨v, hv, hvCases⟩ : ∃ v ∈ S, v = 12441601 ∨ v = 200671 ∨ v = 6271 :=
    hv.elim (fun h => ⟨12441601, h, Or.inl rfl⟩) (fun h =>
      h.elim (fun h => ⟨200671, h, Or.inr (Or.inl rfl)⟩)
        (fun h => ⟨6271, h, Or.inr (Or.inr rfl)⟩))
  let T : Finset ℕ := {59649589127497217, 5704689200685129054721, 23041, 1199617, 11560961,
    89372161, 972933121, 1842757633, 3627929089, 398035648513, 16906840458554881,
    730375507809570817, 5911758547008023041, u, v}
  have hsub : T ⊆ S := by
    dsimp [T]
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      (show _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ from
        ⟨hmemP, hmemQ, h23041, h1199617, h11560961, h89372161, h972933121, h1842757633,
          h3627929089, h398035648513, h16906840458554881, h730375507809570817,
          h5911758547008023041, hu, hv⟩)
  have hT : T.card = 15 := by
    rcases huCases with rfl | rfl <;> rcases hvCases with rfl | rfl | rfl <;> decide
  have hcard := Finset.card_le_card hsub
  rw [hT] at hcard
  exact (not_lt_of_ge hcard) (card_lt_fifteen hadm hprod h23041 hu huCases)

def H1 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let P : ℕ := 59649589127497217
    let Q : ℕ := 5704689200685129054721
    let e := n.factorization P
    let f := n.factorization Q
    let T := ((n.primeFactors.erase 2).erase P).erase Q
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    a % 256 = 128 →
    P ^ 16 ∣ n → e % 128 ≠ 64 → Q ^ 8 ∣ n → f % 128 ≠ 64 →
    e % (Q - 1) ≠ (Q - 1) / 2 →
    f % (P - 1) = (P - 1) / 2 →
    e % 256 ≠ 128 → f % 256 ≠ 128 →
    59932673 ∈ S →
    e = (1 + a.factorization P) + (1 + f.factorization P) + (∑ z ∈ T, (z ^ n.factorization z + 1).factorization P) →
    f = (1 + a.factorization Q) + (∑ z ∈ T, (z ^ n.factorization z + 1).factorization Q) →
    a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let P : ℕ := 59649589127497217
    let Q : ℕ := 5704689200685129054721
    let e := n.factorization P
    let f := n.factorization Q
    let T := ((n.primeFactors.erase 2).erase P).erase Q
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    a % 256 = 128 →
    P ^ 16 ∣ n → e % 128 ≠ 64 → Q ^ 8 ∣ n → f % 128 ≠ 64 →
    e % (Q - 1) ≠ (Q - 1) / 2 →
    f % (P - 1) ≠ (P - 1) / 2 →
    e % 256 ≠ 128 → f % 256 ≠ 128 →
    e = (1 + a.factorization P) + (∑ z ∈ T, (z ^ n.factorization z + 1).factorization P) →
    f = (1 + a.factorization Q) + (∑ z ∈ T, (z ^ n.factorization z + 1).factorization Q) →
    a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hsq S hS hadm hprod h4 h3 h5 h7 h19 hN h16 ha64 h31 hsmall h223 h607
    ha48 hthick hcardlo hcardhi hge hsmallRep ha hP heP128 hQ heQ128
  have hf := no_forward_residue hn hS hadm hprod hge hsmall h223 hP hQ
  have hp : 59649589127497217 ∣ n := (dvd_pow_self _ (by decide : 16 ≠ 0)).trans hP
  have hq : 5704689200685129054721 ∣ n := (dvd_pow_self _ (by decide : 8 ≠ 0)).trans hQ
  have h257 : ¬ 257 ∣ n := by
    intro h
    have hbad := hsmall 257 (by norm_num) h (by decide)
    norm_num at hbad
  obtain ⟨heP256, heQ256⟩ := excluded_257_pair hn hp hq h257
  obtain ⟨hbP, hbQ⟩ := simultaneous_incoming hn ha hp hq
  simp only [if_neg hf, add_zero] at hbQ
  by_cases hr : n.factorization 5704689200685129054721 % 59649589127497216 =
      29824794563748608
  · simp only [if_pos hr] at hbP
    have hnew := reverse_forced hn hS hge h5 hq hr
    exact (hA n S hn hS hadm hprod h3 h5 h7 h19 hN h31 hsmall h223 h607
      hthick hcardhi hge hsmallRep ha hP heP128 hQ heQ128
      hf hr heP256 heQ256 hnew hbP hbQ).trans (le_max_left _ _)
  · simp only [if_neg hr, add_zero] at hbP
    exact (hB n S hn hS hadm hprod h3 h5 h7 h19 hN h31 hsmall h223 h607
      hthick hcardhi hge hsmallRep ha hP heP128 hQ heQ128
      hf hr heP256 heQ256 hbP hbQ).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
