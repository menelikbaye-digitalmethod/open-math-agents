import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
For each possible least repeated odd prime z, bound the exponent r of two in
a = v₂(n). Then bound the odd part of a for each fixed z and r. Finite maxima
recover a uniform bound. The product estimate and an order argument remove
all small r from the first task. For the second task, all prime divisors of
the Fermat number of index r that are 2 modulo 3 repeat in n. At r=12 there
are at least eight repeated odd primes. At r=6 there are at least three.
At r=4, with only two repeated odd primes, the exponent of 65537 is divisible
by 8192 and its power and the odd part of its unitary divisor sum give a
78914-digit lower bound. The associated prime range improves when 3967 does
not divide n. For r at least 15, with at most two repeated odd primes, a is
coprime to 2^a+1.

The parent reduction #6451 supplies the unitary balance and analytic estimates.
Reduction #8836 gives the order method and an alternative split by residue.
The bounded product and Fermat arguments build on desk notes #191829,
#191849, #195354 through #195356, and #196116 through #196117 for the
companion 223 and 607 family.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11 OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

namespace TwoRepeated

theorem order_bound {q k a : ℕ} (hp : q.Prime) (hq : 2 < q) (power : 2^k ∣ a)
    (root : q ∣ 2^a+1) : 2^(k+1) ≤ q-1 := by
  have hf : Fact q.Prime := ⟨hp⟩
  obtain ⟨t, rfl⟩ := power
  have neg : (-1 : ZMod q) ≠ 1 := by
    intro e
    have two : (2 : ZMod q) = 0 := by linear_combination -e
    have h2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast two)
    exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) h2)
  have negative : ((2 : ZMod q)^t)^(2^k) = -1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ q).mpr root
    push_cast at zero
    rw [← pow_mul, mul_comm]
    exact eq_neg_of_add_eq_zero_left zero
  have ord : orderOf ((2 : ZMod q)^t) = 2^(k+1) :=
    orderOf_eq_prime_pow (p := 2) (n := k) (by rw [negative]; exact neg)
      (by rw [pow_succ (2 : ℕ), pow_mul, negative]; norm_num)
  have ne : (2 : ZMod q)^t ≠ 0 := by
    intro zero
    rw [zero, zero_pow (by positivity)] at negative
    exact one_ne_zero (neg_eq_zero.mp negative.symm)
  exact Nat.le_of_dvd (by omega) (ord ▸ ZMod.orderOf_dvd_card_sub_one ne)

end TwoRepeated

namespace BoundedWitness

theorem small_factor {u v : ℕ} (hv : 0 < v) (hu : v < u) (S : Finset ℕ)
    (cross : (u : ℚ) / v < (∏ z ∈ S, (1 + 5 / (z : ℚ)))) : ∃ q ∈ S, q ≤ v * 6 ^ S.card := by
  let L := v * 6 ^ S.card
  have hL : 0 < L := Nat.mul_pos hv (by positivity)
  have lq : (0 : ℚ) < L := by exact_mod_cast hL
  have vq : (0 : ℚ) < v := by exact_mod_cast hv
  have l1 : (1 : ℚ) ≤ L := by exact_mod_cast hL
  by_contra! large
  have compare : (∏ z ∈ S, (1 + 5 / (z : ℚ))) ≤ ∏ _z ∈ S, (1 + (1 / (L : ℚ)) * 5) := by
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro z hz
    have zlo : (L : ℚ) ≤ z := by exact_mod_cast (large z hz).le
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 5) lq zlo
    linarith only [hdiv, show 1 / (L : ℚ) * 5 = 5 / L by ring]
  have interp := prod_one_add_mul_le S (fun _ => (5 : ℚ)) (1 / (L : ℚ)) (by positivity)
    ((div_le_one lq).mpr l1) (fun _ _ => by norm_num)
  have upper : (∏ z ∈ S, (1 + 5 / (z : ℚ))) ≤ 1 + 1 / (L : ℚ) * (6 ^ S.card - 1) := by
    refine compare.trans ?_
    norm_num only [show (1 : ℚ) + 5 = 6 by norm_num, Finset.prod_const] at interp ⊢
    exact interp
  have cancel : 1 / (L : ℚ) * 6 ^ S.card = 1 / (v : ℚ) := by
    dsimp [L]
    push_cast
    field_simp
  have below : (∏ z ∈ S, (1 + 5 / (z : ℚ))) ≤ 1 + 1 / (v : ℚ) := by
    rw [← cancel]
    nlinarith [show (0 : ℚ) ≤ 1 / L by positivity]
  have gap : (v : ℚ) + 1 ≤ u := by exact_mod_cast (show v + 1 ≤ u from hu)
  have stop : 1 + 1 / (v : ℚ) ≤ (u : ℚ) / v := by
    apply (le_div_iff₀ vq).mpr
    calc (1 + 1 / (v : ℚ)) * v = v + 1 := by field_simp
         _ ≤ _ := gap
  exact (not_lt_of_ge (below.trans stop)) cross

theorem stage_bounds {k t v q : ℕ} (hk : k ≤ 44) (dv : v ≤ 2^t) (qc : q ≤ v*6^k) :
    q ≤ 2^(t+132) ∧ v*(q+5) ≤ 2^(t+(t+135)) := by
  have six : 6^k ≤ (2 : ℕ)^132 := calc
    _ ≤ (2^3)^k := Nat.pow_le_pow_left (by decide : 6 ≤ 2^3) _
    _ = 2^(3*k) := (pow_mul ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by decide) (by omega)
  have ell : q ≤ 2^(t+132) := qc.trans ((Nat.mul_le_mul dv six).trans_eq (pow_add 2 t 132).symm)
  have pos : 0 < (2 : ℕ)^(t+132) := by positivity
  have add : q+5 ≤ 2^(t+135) := calc
    _ ≤ 2^(t+132)*8 := by omega
    _ = _ := (pow_add 2 (t+132) 3).symm
  exact ⟨ell,(Nat.mul_le_mul dv add).trans_eq (pow_add 2 t (t+135)).symm⟩

theorem subwitness (k : ℕ) (hk : k ≤ 44) : ∀ t u v : ℕ, Odd u → Even v → 0 < v → v ≤ 2^t →
    ∀ S : Finset ℕ, S.card ≤ k → (∀ q ∈ S, Odd q) → (u : ℚ) / v < (∏ z ∈ S, (1 + 5 / (z : ℚ))) →
    ∃ T ⊆ S, (∀ q ∈ T, q ≤ 2^((t+135)*2^k)) ∧ (u : ℚ) / v < (∏ z ∈ T, (1 + 5 / (z : ℚ))) := by
  induction k with
  | zero =>
    intro t u v hu hv v0 dv S card odd cross
    have se : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    exact ⟨∅, subset_rfl, fun _ h => by simp at h, cross⟩
  | succ k ih =>
    intro t u v hu hv v0 dv S card odd cross
    have vq : (0 : ℚ) < v := by exact_mod_cast v0
    by_cases uv : u < v
    · refine ⟨∅, Finset.empty_subset _, fun _ h => by simp at h, ?_⟩
      simpa using (div_lt_one vq).mpr (show (u : ℚ) < v by exact_mod_cast uv)
    have une : u ≠ v := fun e => (Nat.not_even_iff_odd.mpr hu) (e.symm ▸ hv)
    obtain ⟨q, hq, qsmall⟩ := small_factor v0 (by omega : v < u) S cross
    have qc : q ≤ v*6^(k+1) := qsmall.trans
      (Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 6) card))
    obtain ⟨cap, nextCap⟩ := stage_bounds hk dv qc
    have qo := odd q hq
    have qp : (0 : ℚ) < q := by exact_mod_cast qo.pos
    have fq : (0 : ℚ) < 1+5/(q : ℚ) :=
      add_pos_of_pos_of_nonneg (by decide) (div_nonneg (by decide) qp.le)
    have rs : ((u*q : ℕ) : ℚ) / ((v*(q+5) : ℕ) : ℚ) =
        ((u : ℚ)/v) / (1+5/(q : ℚ)) := by
      push_cast
      field_simp
    rw [← Finset.mul_prod_erase S (fun z => 1+5/(z : ℚ)) hq] at cross
    have next : ((u*q : ℕ) : ℚ) / ((v*(q+5) : ℕ) : ℚ) < (∏ z ∈ (S.erase q), (1 + 5 / (z : ℚ))) := by
      rw [rs, div_lt_iff₀ fq, mul_comm]
      exact cross
    have size : (S.erase q).card ≤ k := by rw [Finset.card_erase_of_mem hq]; omega
    obtain ⟨T, sub, bound, wt⟩ := ih (by omega) (t+(t+135)) (u*q) (v*(q+5)) (hu.mul qo)
      (hv.mul_right _) (Nat.mul_pos v0 (by omega)) nextCap (S.erase q) size
      (fun z h => odd z (Finset.mem_of_mem_erase h)) next
    have fresh : q ∉ T := fun h => (Finset.mem_erase.mp (sub h)).1 rfl
    refine ⟨insert q T, Finset.insert_subset hq (sub.trans (Finset.erase_subset _ _)), ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h
      · apply cap.trans (pow_le_pow_right₀ (by decide) ?_)
        calc t+132 ≤ t+135 := by omega
             _ ≤ (t+135)*2^(k+1) := Nat.le_mul_of_pos_right _ (by positivity)
      · refine (bound z h).trans_eq (congrArg (fun i : ℕ => 2^i) ?_)
        rw [pow_succ]
        ring
    · rw [rs] at wt
      calc (u : ℚ)/v < (∏ z ∈ T, (1 + 5 / (z : ℚ))) * (1+5/(q : ℚ)) := (div_lt_iff₀ fq).mp wt
           _ = _ := by rw [Finset.prod_insert fresh, mul_comm]

theorem cap_of_cover {B a : ℕ} {T S : Finset ℕ} (sub : T ⊆ S)
    (cap : ∀ q ∈ T, q ≤ 2^B) (wt : 5001/5000 < (∏ z ∈ T, (1 + 5 / (z : ℚ))))
    (primes : ∀ q ∈ S, q.Prime ∧ 2 < q) (thin : (∏ z ∈ (S.filter fun q => ¬ q ∣ 2^a+1), (1 + 5 / (z : ℚ))) ≤ 5001/5000) :
    padicValNat 2 a ≤ B := by
  by_contra! large
  have power : 2^B ∣ a := (pow_dvd_pow 2 large.le).trans pow_padicValNat_dvd
  have incl : T ⊆ S.filter (fun q => ¬ q ∣ 2^a+1) := by
    intro q hq
    refine Finset.mem_filter.mpr ⟨sub hq,fun root => ?_⟩
    obtain ⟨hp,h2⟩ := primes q (sub hq)
    have lo := TwoRepeated.order_bound hp h2 power root
    have up := cap q hq
    have inc : (2 : ℕ)^B < 2^(B+1) := pow_lt_pow_right₀ (by decide) (by omega)
    omega
  have cmp : (∏ z ∈ T, (1 + 5 / (z : ℚ))) ≤ (∏ z ∈ (S.filter fun q => ¬ q ∣ 2^a+1), (1 + 5 / (z : ℚ))) :=
    Finset.prod_le_prod_of_subset_of_one_le incl (fun _ _ => by positivity)
      (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  exact (not_lt_of_ge (cmp.trans thin)) wt

theorem cap_of_nonseed_product {S : Finset ℕ} {a : ℕ} (hc : S.card ≤ 44)
    (primes : ∀ q ∈ S, q.Prime ∧ 2 < q) (thick : 5001/5000 < (∏ z ∈ S, (1 + 5 / (z : ℚ))))
    (thin : (∏ z ∈ (S.filter fun q => ¬ q ∣ 2^a+1), (1 + 5 / (z : ℚ))) ≤ 5001/5000) : padicValNat 2 a ≤ 2603643534573568 := by
  obtain ⟨T,sub,cap,wt⟩ := subwitness 44 (by decide) 13 5001 5000
    (by decide) (by decide) (by decide) (by decide) S hc
    (fun q hq => (primes q hq).1.odd_of_ne_two (ne_of_gt (primes q hq).2)) thick
  exact (cap_of_cover sub cap wt primes thin).trans_eq (by decide)

end BoundedWitness

namespace FermatCore

theorem core_nonempty {r : ℕ} (pos : 0 < r) : (((Nat.fermatNumber r).primeFactors.filter (fun q => q % 3 = 2))).Nonempty := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have key : 2^(2^(j+1)) = 4^(2^j) := by
    rw [pow_succ 2 j, Nat.mul_comm (2^j) 2, pow_mul]
    rfl
  have mod1 : 4^(2^j) % 3 = 1 := by
    simpa only [Nat.ModEq, one_pow, Nat.one_mod] using (show 4 ≡ 1 [MOD 3] by decide).pow (2^j)
  have f2 : Nat.fermatNumber (j+1) % 3 = 2 := by
    rw [Nat.fermatNumber, key, Nat.add_mod, mod1]
  obtain ⟨q,hq,hd,hm⟩ := exists_prime_mod3 _ f2
  have nz : Nat.fermatNumber (j+1) ≠ 0 := (Nat.zero_lt_two.trans (Nat.two_lt_fermatNumber _)).ne'
  exact ⟨q,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hd,nz⟩,hm⟩⟩

theorem core_dvd_seed {a : ℕ} (hn : a ≠ 0) :
    Nat.fermatNumber (padicValNat 2 a) ∣ 2^a+1 := by
  let r := padicValNat 2 a
  have odd : Odd (a / 2^r) := Nat.not_even_iff_odd.mp (fun e => by
    have notdvd := Nat.not_dvd_ordCompl Nat.prime_two hn
    rw [Nat.factorization_def a Nat.prime_two] at notdvd
    exact notdvd (even_iff_two_dvd.mp e))
  have mult : 2^r * (a / 2^r) = a := Nat.mul_div_cancel' pow_padicValNat_dvd
  have div := odd.nat_add_dvd_pow_add_pow (2^(2^r)) 1
  rw [one_pow, ← pow_mul (2 : ℕ) (2^r) (a / 2^r), mult] at div
  exact div

theorem repeated_of_seed {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (e5 : n.factorization 5 = 1) (h9 : ¬ 9 ∣ n)
    (hq : q.Prime) (q2 : q ≠ 2) (q5 : q ≠ 5) (cm : q % 3 = 2)
    (seed : q ∣ 2 ^ padicValNat 2 n + 1) : q^2 ∣ n := by
  let f := fun p : ℕ => 1+p^n.factorization p
  have prod : (∏ p ∈ n.primeFactors, f p) = 2*n := prod_eq_two_mul h
  have two_mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,h.2.ne'⟩
  have qprod : q ∣ 2*n := by
    rw [← prod]
    apply dvd_trans _ (Finset.dvd_prod_of_mem f two_mem)
    simpa only [f, Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] using seed
  have qn : q ∣ n := (hq.dvd_mul.mp qprod).resolve_left
    (fun d => q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d))
  by_contra no
  have hpos := hq.factorization_pos_of_dvd h.2.ne' qn
  have n2 : ¬ 2 ≤ n.factorization q := fun e => no ((hq.pow_dvd_iff_le_factorization h.2.ne').mpr e)
  have eq : n.factorization q = 1 := by omega
  have two : ({q,5} : Finset ℕ) ⊆ n.primeFactors := Finset.insert_subset
    (Nat.mem_primeFactors.mpr ⟨hq,qn,h.2.ne'⟩)
    (Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨by decide,h5,h.2.ne'⟩))
  have pair := Finset.prod_dvd_prod_of_subset _ _ f two
  rw [prod, Finset.prod_insert (by simpa using q5), Finset.prod_singleton] at pair
  have three : 3 ∣ 1+q := by omega
  have nine : 9 ∣ 2*n := by
    apply dvd_trans _ pair
    simpa only [f,eq,e5,pow_one] using Nat.mul_dvd_mul three (by decide : 3 ∣ 1+5)
  exact h9 ((by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left nine)

theorem mandatory {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (low : ∀ p ∈ S, 128 ≤ p)
    (h5 : 5 ∣ n) (h16 : 16 ∣ padicValNat 2 n) (ha : 0 < padicValNat 2 n) :
    let r := padicValNat 2 (padicValNat 2 n)
    (((Nat.fermatNumber r).primeFactors.filter (fun q => q % 3 = 2))).Nonempty ∧ ((Nat.fermatNumber r).primeFactors.filter (fun q => q % 3 = 2)) ⊆ S := by
  let a := padicValNat 2 n
  let r := padicValNat 2 a
  have rlo : 4 ≤ r := (padicValNat_dvd_iff_le ha.ne').mp (show 2^4 ∣ a from h16)
  have small {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (limit : p < 128) : ¬ p^2 ∣ n :=
    fun dvd => (not_le_of_gt limit) (low p ((hS p).mpr ⟨hp,hne,dvd⟩))
  have e5lo := (by decide : Nat.Prime 5).factorization_pos_of_dvd h.2.ne' h5
  have e5hi : ¬ 2 ≤ n.factorization 5 := fun e =>
    small (by decide : Nat.Prime 5) (by decide) (by decide)
      (((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization h.2.ne').mpr e)
  have e5 : n.factorization 5 = 1 := by omega
  have no9 : ¬ 9 ∣ n := small (by decide : Nat.Prime 3) (by decide) (by decide)
  have cop : Nat.Coprime (Nat.fermatNumber r) (Nat.fermatNumber 1) :=
    Nat.coprime_fermatNumber_fermatNumber (by omega)
  refine ⟨core_nonempty (by change 0 < r; omega), ?_⟩
  intro q mem
  obtain ⟨inF, cm⟩ := Finset.mem_filter.mp mem
  have hp := Nat.prime_of_mem_primeFactors inF
  have dvd := Nat.dvd_of_mem_primeFactors inF
  have ne2 : q ≠ 2 := fun eq => (Nat.odd_fermatNumber r).not_two_dvd_nat (eq ▸ dvd)
  have ne5 : q ≠ 5 := fun eq => by
    have one := Nat.eq_one_of_dvd_coprimes cop dvd (show q ∣ Nat.fermatNumber 1 from eq ▸ dvd_rfl)
    omega
  exact (hS q).mpr ⟨hp,ne2,repeated_of_seed h (dvd_of_one_le_padicValNat ha) h5 e5 no9 hp ne2 ne5 cm
    (dvd.trans (core_dvd_seed ha.ne'))⟩

theorem core_four : ((Nat.fermatNumber 4).primeFactors.filter (fun q => q % 3 = 2)) = {65537} := by
  have f : Nat.fermatNumber 4 = 65537 := by decide
  have p : Nat.Prime 65537 := by norm_num
  rw [f, Nat.Prime.primeFactors p]
  decide

end FermatCore

/- For r=4, the second repeated prime is at most 40421 when there are at most
two. The possible exponents of 65537 then exclude every residue with
2-adic valuation less than 13. Candidate factors for powers 128, 256, 1024
and 2048 are listed in FactorDB, https://factordb.com/index.php?query=65537%5E128%2B1 .
The modular calculations and primality certificates below verify each factor. -/

namespace FermatFour

theorem factor_hits {n b p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (bm : b ∈ n.primeFactors)
    (hp : p.Prime) (ne : p ≠ 2) (hd : p ∣ b^n.factorization b+1) : p ∣ n := by
  have hit : p ∣ 2*n := by
    rw [← prod_eq_two_mul h]
    apply dvd_trans _ (Finset.dvd_prod_of_mem _ bm)
    simpa only [Nat.add_comm 1] using hd
  exact (hp.dvd_mul.mp hit).resolve_left (fun d => ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d))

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

theorem partner {S : Finset ℕ} {p : ℕ} (card : S.card ≤ 2) (base : 65537 ∈ S) (mem : p ∈ S)
    (diff : p ≠ 65537) (thick : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ))) : p ≤ 40421 := by
  have sub : ({p,65537} : Finset ℕ) ⊆ S := Finset.insert_subset mem (Finset.singleton_subset_iff.mpr base)
  have eq : ({p,65537} : Finset ℕ) = S := Finset.eq_of_subset_of_card_le sub (by simpa [diff] using card)
  rw [← eq, Finset.prod_insert (by simpa using diff), Finset.prod_singleton] at thick
  by_contra! large
  have lo : (40422 : ℚ) ≤ p := by exact_mod_cast large
  have lm := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 5) (by norm_num) lo
  have im := mul_le_mul_of_nonneg_right (add_le_add_right lm 1) (by norm_num : (0 : ℚ) ≤ 1+5/65537)
  exact (not_lt_of_ge (im.trans (by norm_num : (1+5/40422 : ℚ)*(1+5/65537) ≤ 5001/5000))) thick


-- Lucas certificates for the large prime divisors used below.
theorem lucas_list (n g : ℕ) (L : List (ℕ × ℕ))
    (fac : (L.map (fun t => t.1^t.2)).prod = n-1) (full : (g : ZMod n)^(n-1) = 1)
    (parts : ∀ t ∈ L, t.1.Prime ∧ (g : ZMod n)^((n-1)/t.1) ≠ 1) : n.Prime := by
  apply lucas_primality n (g : ZMod n) full
  intro q hq hit
  rw [← fac] at hit
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hit
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hp,neq⟩ := parts t ht
  exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqx)) ▸ neq

theorem prime_14379237889 : Nat.Prime 14379237889 := by
  refine lucas_list 14379237889 29 [(2,9), (3,1), (23,1), (191,1), (2131,1)] (by decide) ?_ ?_
  · change (29 : ZMod 14379237889)^14379237888 = 1
    reduce_mod_char
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      change (29 : ZMod 14379237889)^7189618944 ≠ 1
      have value : (29 : ZMod 14379237889)^7189618944 = 14379237888 := by reduce_mod_char
      rw [value]
      decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      change (29 : ZMod 14379237889)^4793079296 ≠ 1
      have value : (29 : ZMod 14379237889)^4793079296 = 8305030208 := by reduce_mod_char
      rw [value]
      decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 23), ?_⟩
      change (29 : ZMod 14379237889)^625184256 ≠ 1
      have value : (29 : ZMod 14379237889)^625184256 = 10851933986 := by reduce_mod_char
      rw [value]
      decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 191), ?_⟩
      change (29 : ZMod 14379237889)^75283968 ≠ 1
      have value : (29 : ZMod 14379237889)^75283968 = 12456385874 := by reduce_mod_char
      rw [value]
      decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 2131), ?_⟩
      change (29 : ZMod 14379237889)^6747648 ≠ 1
      have value : (29 : ZMod 14379237889)^6747648 = 12178289710 := by reduce_mod_char
      rw [value]
      decide +kernel

theorem prime_2478250459649 : Nat.Prime 2478250459649 := by
  refine lucas_list 2478250459649 3 [(2,9), (47,1), (241,1), (427327,1)] (by decide) ?_ ?_
  · change (3 : ZMod 2478250459649)^2478250459648 = 1
    reduce_mod_char
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      change (3 : ZMod 2478250459649)^1239125229824 ≠ 1
      have value : (3 : ZMod 2478250459649)^1239125229824 = 2478250459648 := by reduce_mod_char
      rw [value]
      decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 47), ?_⟩
      change (3 : ZMod 2478250459649)^52728733184 ≠ 1
      have value : (3 : ZMod 2478250459649)^52728733184 = 517349971078 := by reduce_mod_char
      rw [value]
      decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 241), ?_⟩
      change (3 : ZMod 2478250459649)^10283196928 ≠ 1
      have value : (3 : ZMod 2478250459649)^10283196928 = 1797692423423 := by reduce_mod_char
      rw [value]
      decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 427327), ?_⟩
      change (3 : ZMod 2478250459649)^5799424 ≠ 1
      have value : (3 : ZMod 2478250459649)^5799424 = 1679756323355 := by reduce_mod_char
      rw [value]
      decide +kernel

theorem prime_341114881 : Nat.Prime 341114881 := by
  refine lucas_list 341114881 11 [(2,16), (3,1), (5,1), (347,1)] (by decide) ?_ ?_
  · change (11 : ZMod 341114881)^341114880 = 1
    reduce_mod_char
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      change (11 : ZMod 341114881)^170557440 ≠ 1
      have value : (11 : ZMod 341114881)^170557440 = 341114880 := by reduce_mod_char
      rw [value]
      decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      change (11 : ZMod 341114881)^113704960 ≠ 1
      have value : (11 : ZMod 341114881)^113704960 = 153554753 := by reduce_mod_char
      rw [value]
      decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      change (11 : ZMod 341114881)^68222976 ≠ 1
      have value : (11 : ZMod 341114881)^68222976 = 216818865 := by reduce_mod_char
      rw [value]
      decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 347), ?_⟩
      change (11 : ZMod 341114881)^983040 ≠ 1
      have value : (11 : ZMod 341114881)^983040 = 238323555 := by reduce_mod_char
      rw [value]
      decide +kernel

theorem prime_170557441 : Nat.Prime 170557441 := by
  refine lucas_list 170557441 11 [(2,15), (3,1), (5,1), (347,1)] (by decide) ?_ ?_
  · change (11 : ZMod 170557441)^170557440 = 1
    reduce_mod_char
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      change (11 : ZMod 170557441)^85278720 ≠ 1
      have value : (11 : ZMod 170557441)^85278720 = 170557440 := by reduce_mod_char
      rw [value]
      decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 3), ?_⟩
      change (11 : ZMod 170557441)^56852480 ≠ 1
      have value : (11 : ZMod 170557441)^56852480 = 140678421 := by reduce_mod_char
      rw [value]
      decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      change (11 : ZMod 170557441)^34111488 ≠ 1
      have value : (11 : ZMod 170557441)^34111488 = 130401152 := by reduce_mod_char
      rw [value]
      decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 347), ?_⟩
      change (11 : ZMod 170557441)^491520 ≠ 1
      have value : (11 : ZMod 170557441)^491520 = 80652543 := by reduce_mod_char
      rw [value]
      decide +kernel

theorem prime_730882049 : Nat.Prime 730882049 := by
  refine lucas_list 730882049 3 [(2,13), (13,1), (6863,1)] (by decide) ?_ ?_
  · change (3 : ZMod 730882049)^730882048 = 1
    reduce_mod_char
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      change (3 : ZMod 730882049)^365441024 ≠ 1
      have value : (3 : ZMod 730882049)^365441024 = 730882048 := by reduce_mod_char
      rw [value]
      decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 13), ?_⟩
      change (3 : ZMod 730882049)^56221696 ≠ 1
      have value : (3 : ZMod 730882049)^56221696 = 537853010 := by reduce_mod_char
      rw [value]
      decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 6863), ?_⟩
      change (3 : ZMod 730882049)^106496 ≠ 1
      have value : (3 : ZMod 730882049)^106496 = 32390311 := by reduce_mod_char
      rw [value]
      decide +kernel

theorem modular_factor {p b d : ℕ} (h : (b : ZMod p)^d+1 = 0) : p ∣ b^d+1 :=
  (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact h)

theorem double_dvd {e d : ℕ} (d1 : d ∣ e) (miss : e % (2*d) ≠ d) : (2*d) ∣ e := by
  obtain ⟨t,rfl⟩ := d1
  have tm : t%2 = 0 := by
    by_contra off
    have one : t%2=1 := by omega
    apply miss
    rw [Nat.mul_comm 2 d, Nat.mul_mod_mul_left, one, Nat.mul_one]
  have two : 2 ∣ t := Nat.dvd_of_mod_eq_zero tm
  simpa only [Nat.mul_comm 2 d] using Nat.mul_dvd_mul_left d two

theorem power_bounds {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (low : ∀ p ∈ S, 2100 ≤ p)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (no103 : ¬ 103 ∣ n) (base : 65537 ∈ S)
    (eve : Even (n.factorization 65537)) (thick : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ))) :
    let e := n.factorization 65537
    16 ∣ e ∧ e%64 ≠ 32 ∧ e%128 ≠ 64 ∧ (S.card ≤ 2 → 8192 ∣ e) := by
  let e := n.factorization 65537
  have bm : 65537 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨((hS _).mp base).1, (dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((hS _).mp base).2.2,h.2.ne'⟩
  have small {p : ℕ} (hp : p.Prime) (ne : p ≠ 2) (sm : p < 2100) : ¬ p^2 ∣ n :=
    fun t => (not_le_of_gt sm) (low p ((hS _).mpr ⟨hp,ne,t⟩))
  have simple {p : ℕ} (hp : p.Prime) (pn : p ∣ n) (ns : ¬ p^2 ∣ n) : n.factorization p = 1 := by
    have pos := hp.factorization_pos_of_dvd h.2.ne' pn
    have hi : ¬ 2 ≤ n.factorization p := fun t => ns ((hp.pow_dvd_iff_le_factorization h.2.ne').mpr t)
    omega
  have s5 : n.factorization 5 = 1 := simple (by decide) h5 (small (by decide) (by decide) (by decide))
  have s19 : n.factorization 19 = 1 := simple (by decide) h19 (small (by decide) (by decide) (by decide))
  have nine : ¬ 3^2 ∣ n := small (by decide) (by decide) (by decide)
  have twentyfive : ¬ 5^2 ∣ n := small (by decide) (by decide) (by decide)
  have from5 : 3 ∣ 5^n.factorization 5+1 := by rw [s5]; decide
  have m5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h5,h.2.ne'⟩
  have repeat3 {p : ℕ} (hp : p.Prime) (pn : p ∣ n) (big : 5 < p) (res : p%3=2) : p ∈ S :=
    (hS p).mpr ⟨hp,by omega,repeats h (by decide) nine m5 from5 hp pn (by omega) (by omega)⟩
  have forbidden {p : ℕ} (hp : p.Prime) (big : 5 < p) (sm : p < 2100) (res : p%3=2) : ¬ p ∣ n :=
    fun pn => (not_le_of_gt sm) (low p (repeat3 hp pn big res))
  have component {p d : ℕ} (hp : p.Prime) (ne : p ≠ 2) (hit : p ∣ 65537^d+1)
      (res : e % (2*d) = d) : p ∣ n := factor_hits h bm hp ne (lift_residue hit res)
  have drop {p d : ℕ} (hp : p.Prime) (ne : p ≠ 2) (hit : p ∣ 65537^d+1)
      (absent : ¬ p ∣ n) : e % (2*d) ≠ d := fun k => absent (component hp ne hit k)
  have miss2 : e%4 ≠ 2 := by
    intro r
    have from19 : 5 ∣ 19^n.factorization 19+1 := by rw [s19]; decide
    have eq := unique_source h (by decide) twentyfive bm
      (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19),h19,h.2.ne'⟩)
      (lift_residue (by decide : 5 ∣ 65537^2+1) r) from19
    omega
  have miss4 : e%8 ≠ 4 := drop (d:=4) (p:=17) (by norm_num) (by decide) (modular_factor (by reduce_mod_char)) (forbidden (by norm_num) (by decide) (by decide) (by decide))
  have miss8 : e%16 ≠ 8 := drop (d:=8) (p:=257) (by norm_num) (by decide) (modular_factor (by reduce_mod_char)) (forbidden (by norm_num) (by decide) (by decide) (by decide))
  have miss32 : e%64 ≠ 32 := drop (d:=32) (p:=1409) (by norm_num) (by decide) (modular_factor (by reduce_mod_char)) (forbidden (by norm_num) (by decide) (by decide) (by decide))
  have miss64 : e%128 ≠ 64 := drop (d:=64) (p:=641) (by norm_num) (by decide) (modular_factor (by reduce_mod_char)) (forbidden (by norm_num) (by decide) (by decide) (by decide))
  have d16 : 16 ∣ e := double_dvd (double_dvd (double_dvd (even_iff_two_dvd.mp eve) miss2) miss4) miss8
  refine ⟨d16,miss32,miss64,?_⟩
  intro card
  have largeSimple {p : ℕ} (hp : p.Prime) (pn : p ∣ n) (big : 40421 < p) (diff : p ≠ 65537) :
      n.factorization p = 1 := simple hp pn (fun sq =>
    (not_le_of_gt big) (partner card base ((hS p).mpr ⟨hp,by omega,sq⟩) diff thick))
  have step {p l : ℕ} (hp : p.Prime) (big : 40421 < p) (diff : p ≠ 65537)
      (hl : l.Prime) (ne : l ≠ 2) (hit : l ∣ p+1) (pn : p ∣ n) : l ∣ n :=
    factor_hits h (Nat.mem_primeFactors.mpr ⟨hp,pn,h.2.ne'⟩) hl ne
      (by simpa only [largeSimple hp pn big diff,pow_one] using hit)
  have noBig3 {p : ℕ} (hp : p.Prime) (big : 40421 < p) (diff : p ≠ 65537) (cm : p%3=2) : ¬ p ∣ n :=
    fun pn => (not_le_of_gt big) (partner card base (repeat3 hp pn (by omega) cm) diff thick)
  have miss16 : e%32 ≠ 16 := drop (d:=16) (p:=4365089) (by norm_num) (by decide) (modular_factor (by reduce_mod_char))
    (noBig3 (by norm_num) (by decide) (by decide) (by decide))
  have miss128 : e%256 ≠ 128 := drop (d:=128) prime_14379237889 (by decide) (modular_factor (by reduce_mod_char)) (fun pn =>
    forbidden (p:=83) (by decide) (by decide) (by decide) (by decide)
      (step prime_14379237889 (by decide) (by decide) (by decide) (by decide) (by decide) pn))
  have miss256 : e%512 ≠ 256 := drop (d:=256) prime_2478250459649 (by decide) (modular_factor (by reduce_mod_char))
    (noBig3 prime_2478250459649 (by decide) (by decide) (by decide))
  have miss512 : e%1024 ≠ 512 := drop (d:=512) (p:=70657) (by norm_num) (by decide) (modular_factor (by reduce_mod_char)) (fun pn =>
    no103 (step (by norm_num : Nat.Prime 70657) (by decide) (by decide) (by decide) (by decide) (by decide) pn))
  have miss1024 : e%2048 ≠ 1024 := drop (d:=1024) prime_341114881 (by decide) (modular_factor (by reduce_mod_char)) (fun pn =>
    forbidden (p:=11) (by decide) (by decide) (by decide) (by decide)
      (step prime_170557441 (by decide) (by decide) (by decide) (by decide) (by decide)
        (step prime_341114881 (by decide) (by decide) prime_170557441 (by decide) (by decide) pn)))
  have miss2048 : e%4096 ≠ 2048 := drop (d:=2048) prime_730882049 (by decide) (modular_factor (by reduce_mod_char))
    (noBig3 prime_730882049 (by decide) (by decide) (by decide))
  have miss4096 : e%8192 ≠ 4096 := drop (d:=4096) (p:=4513793) (by norm_num) (by decide) (modular_factor (by reduce_mod_char))
    (noBig3 (by norm_num) (by decide) (by decide) (by decide))
  have d128 := double_dvd (double_dvd (double_dvd d16 miss16) miss32) miss64
  have d1024 := double_dvd (double_dvd (double_dvd d128 miss128) miss256) miss512
  exact double_dvd (double_dvd (double_dvd d1024 miss1024) miss2048) miss4096

theorem size_floor {n : ℕ} (pos : 0 < n) (base : 65537 ∣ n)
    (divides : 8192 ∣ n.factorization 65537) : 65537^8192 ≤ n := by
  have hp : Nat.Prime 65537 := by norm_num
  have lower := Nat.le_of_dvd (hp.factorization_pos_of_dvd pos.ne' base) divides
  exact Nat.le_of_dvd pos ((hp.pow_dvd_iff_le_factorization pos.ne').mpr lower)
theorem case_four {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (low : ∀ p ∈ S, 2100 ≤ p)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (no103 : ¬ 103 ∣ n) (h16 : 16 ∣ padicValNat 2 n)
    (aPos : 0 < padicValNat 2 n) (r4 : padicValNat 2 (padicValNat 2 n) = 4)
    (even : ∀ p ∈ S, p%3=2 → Even (n.factorization p))
    (thick : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ))) :
    let e := n.factorization 65537
    16 ∣ e ∧ e%64 ≠ 32 ∧ e%128 ≠ 64 ∧
      (S.card ≤ 2 → 8192 ∣ e ∧ 65537^8192 ≤ n) := by
  have sub := (FermatCore.mandatory h hS (fun p hp => (by decide : 128 ≤ 2100).trans (low p hp)) h5 h16 aPos).2
  rw [r4,FermatCore.core_four] at sub
  have base : 65537 ∈ S := sub (Finset.mem_singleton_self _)
  obtain ⟨a,b,c,d⟩ := power_bounds h hS low h5 h19 no103 base (even _ base (by decide)) thick
  refine ⟨a,b,c,fun card => ⟨d card,?_⟩⟩
  have divisor : 65537 ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((hS _).mp base).2.2
  exact size_floor h.2 divisor (d card)

end FermatFour

namespace DonorBalance

theorem order_dvd {b q k a : ℕ} (hp : q.Prime) (hq : 2 < q) (power : 2^k ∣ a)
    (root : q ∣ b^a+1) : 2^(k+1) ∣ q-1 := by
  have hf : Fact q.Prime := ⟨hp⟩
  obtain ⟨t, rfl⟩ := power
  have neg : (-1 : ZMod q) ≠ 1 := by
    intro e
    have two : (2 : ZMod q) = 0 := by linear_combination -e
    have h2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast two)
    exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) h2)
  have negative : ((b : ZMod q)^t)^(2^k) = -1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ q).mpr root
    push_cast at zero
    rw [← pow_mul, mul_comm]
    exact eq_neg_of_add_eq_zero_left zero
  have ord : orderOf ((b : ZMod q)^t) = 2^(k+1) :=
    orderOf_eq_prime_pow (p := 2) (n := k) (by rw [negative]; exact neg)
      (by rw [pow_succ (2 : ℕ), pow_mul, negative]; norm_num)
  have ne : (b : ZMod q)^t ≠ 0 := by
    intro zero
    rw [zero, zero_pow (by positivity)] at negative
    exact one_ne_zero (neg_eq_zero.mp negative.symm)
  exact ord ▸ ZMod.orderOf_dvd_card_sub_one ne

end DonorBalance

namespace FermatOddPart

open FermatFour

theorem odd_component (e : ℕ) :
    Odd ((65537^e+1)/2) ∧ 2*((65537^e+1)/2) = 65537^e+1 := by
  have pow1 : 65537^e % 4 = 1 := by
    simpa only [Nat.ModEq,one_pow, show 1%4 = 1 by decide] using (show 65537 ≡ 1 [MOD 4] by decide).pow e
  exact ⟨Nat.odd_iff.mpr (by omega),by omega⟩

theorem square_divides_of_exponent {p b e : ℕ} (hp : p.Prime) (odd : Odd p)
    (exp : p ∣ e) (hit : p ∣ b^e+1) : p^2 ∣ b^e+1 := by
  let fact : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,rfl⟩ := exp
  let y := b^k
  have eq : b^(p*k) = y^p := by rw [Nat.mul_comm p k,pow_mul]
  rw [eq] at hit ⊢
  have divides : p ∣ y+1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ p).mpr hit
    push_cast at zero
    rw [ZMod.pow_card] at zero
    exact (ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; exact zero)
  have avoids : ¬ p ∣ y := fun py => hp.not_dvd_one ((Nat.dvd_add_right py).mp divides)
  have lte := padicValNat.pow_add_pow (x:=y) (y:=1) odd divides avoids odd
  rw [one_pow, padicValNat_self] at lte
  apply (padicValNat_dvd_iff_le (by positivity : y^p+1 ≠ 0)).mpr
  rw [lte]
  exact Nat.add_le_add_right (one_le_padicValNat_of_dvd (by positivity) divides) 1

theorem support {n p : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n) (card : S.card ≤ 2)
    (base : 65537 ∈ S) (thick : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ)))
    (h5 : 5 ∣ n) (e5 : n.factorization 5 = 1) (no9 : ¬ 3^2 ∣ n)
    (power : 8192 ∣ n.factorization 65537) (hp : p.Prime)
    (pd : p ∣ (65537^n.factorization 65537+1)/2) :
    n.factorization p = 1 ∧ 49152 ∣ p-1 := by
  let e := n.factorization 65537
  let A := (65537^e+1)/2
  obtain ⟨ao,twice⟩ := odd_component e
  have p2 : p ≠ 2 := fun eq => ao.not_two_dvd_nat (eq ▸ pd)
  have big : 2 < p := lt_of_le_of_ne hp.two_le p2.symm
  have root : p ∣ 65537^e+1 := twice ▸ pd.trans (dvd_mul_left A 2)
  have ord : 16384 ∣ p-1 := DonorBalance.order_dvd (k:=13) hp big power root
  have pbig : 16384 ≤ p-1 := Nat.le_of_dvd (by omega) ord
  have primeBase : Nat.Prime 65537 := ((hS _).mp base).1
  have bn : 65537 ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((hS _).mp base).2.2
  have bm := Nat.mem_primeFactors.mpr ⟨primeBase,bn,h.2.ne'⟩
  have pn := factor_hits h bm hp p2 root
  have notBase : p ≠ 65537 := by
    rintro rfl
    have epos : 0 < e := primeBase.factorization_pos_of_dvd h.2.ne' bn
    exact primeBase.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self _ epos.ne')).mp root)
  have noSq : ¬ p^2 ∣ n := by
    intro sq
    have hi := partner card base ((hS p).mpr ⟨hp,p2,sq⟩) notBase thick
    have eq : p=16385 ∨ p=32769 := by omega
    rcases eq with rfl | rfl <;> norm_num at hp
  have hi : ¬ 2 ≤ n.factorization p := fun k => noSq ((hp.pow_dvd_iff_le_factorization h.2.ne').mpr k)
  have lo := hp.factorization_pos_of_dvd h.2.ne' pn
  have one : n.factorization p = 1 := by omega
  refine ⟨one,?_⟩
  have m0 : p%3 ≠ 0 := fun m => by
    have ep := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero m)
    omega
  have m2 : p%3 ≠ 2 := fun m => by
    have hit5 : 3 ∣ 5^n.factorization 5+1 := by rw [e5]; decide
    have hitP : 3 ∣ p^n.factorization p+1 := by rw [one,pow_one]; omega
    have same := unique_source h (by decide) no9 (Nat.mem_primeFactors.mpr ⟨hp,pn,h.2.ne'⟩)
      (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),h5,h.2.ne'⟩) hitP hit5
    omega
  exact (by decide : Nat.Coprime 3 16384).mul_dvd_of_dvd_of_dvd (by omega) ord

theorem divisor_structure {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (bm : 65537 ∈ n.primeFactors)
    (one : ∀ p : ℕ, p.Prime → p ∣ (65537^n.factorization 65537+1)/2 → n.factorization p = 1) :
    let e := n.factorization 65537
    let A := (65537^e+1)/2
    Squarefree A ∧ A ∣ n ∧ Nat.Coprime A (n/A) ∧ Nat.Coprime A e ∧
      (∀ b ∈ n.primeFactors, b ≠ 65537 → Nat.Coprime A (b^n.factorization b+1)) ∧
      65537^e*A ∣ n := by
  let e := n.factorization 65537
  let A := (65537^e+1)/2
  let f := fun b : ℕ => 1+b^n.factorization b
  let R := ∏ b ∈ n.primeFactors.erase 65537, f b
  have ⟨ao,twice⟩ := odd_component e
  have az : 0 < A := ao.pos
  have full := prod_eq_two_mul h
  rw [← Finset.mul_prod_erase n.primeFactors f bm] at full
  change (1+65537^e)*R=2*n at full
  rw [Nat.add_comm 1,← twice,Nat.mul_assoc] at full
  have recombine : A*R=n := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) full
  have ad : A ∣ n := ⟨R,recombine.symm⟩
  have aq : A ∣ 65537^e+1 := twice ▸ dvd_mul_left A 2
  have qtotal : 65537^e+1 ∣ 2*n := by
    rw [← twice]
    exact Nat.mul_dvd_mul_left 2 ad
  have noSq {p : ℕ} (hp : p.Prime) (pa : p ∣ A) : ¬ p^2 ∣ n := fun f => by
    have high := (hp.pow_dvd_iff_le_factorization h.2.ne').mp f
    rw [one p hp pa] at high
    omega
  have cop : Nat.Coprime A R := Nat.coprime_of_dvd (fun p hp pa pr => noSq hp pa (by
    rw [← recombine,pow_two]
    exact Nat.mul_dvd_mul pa pr))
  have quo : n/A=R := by rw [← recombine, Nat.mul_div_cancel_left R az]
  refine ⟨Nat.squarefree_iff_prime_squarefree.mpr (fun p hp s => noSq hp
    ((dvd_mul_right p p).trans s) (by simpa only [pow_two] using s.trans ad)),
    ad,quo.symm ▸ cop,?_,?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp pa pe
    have odd := hp.odd_of_ne_two (fun eq => ao.not_two_dvd_nat (eq ▸ pa))
    have square := square_divides_of_exponent hp odd pe (pa.trans aq)
    exact noSq hp pa ((Nat.coprime_two_right.mpr (odd.pow)).dvd_of_dvd_mul_left (square.trans qtotal))
  · intro b hb diff
    have div : f b ∣ R := Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨diff,hb⟩)
    simpa only [f,Nat.add_comm 1] using cop.coprime_dvd_right div
  · have cp : Nat.Coprime (65537^e) (65537^e+1) := by simp
    have pw : 65537^e ∣ n :=
      ((Nat.prime_of_mem_primeFactors bm).pow_dvd_iff_le_factorization h.2.ne').mpr le_rfl
    exact (cp.coprime_dvd_right aq).mul_dvd_of_dvd_of_dvd pw ad

theorem floor_from_divides {x y n : ℕ} (xy : x ≤ y) (pos : 0 < n) (v : y*((y+1)/2) ∣ n) :
    x*((x+1)/2) ≤ n :=
  (Nat.mul_le_mul xy (Nat.div_le_div_right (Nat.add_le_add_right xy 1))).trans (Nat.le_of_dvd pos v)

theorem two_repeated_case {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (low : ∀ p ∈ S, 2100 ≤ p)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (no103 : ¬ 103 ∣ n) (h16 : 16 ∣ padicValNat 2 n)
    (aPos : 0 < padicValNat 2 n) (r4 : padicValNat 2 (padicValNat 2 n) = 4)
    (even : ∀ p ∈ S, p%3=2 → Even (n.factorization p))
    (thick : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ))) (card : S.card ≤ 2) :
    let e := n.factorization 65537
    let A := (65537^e+1)/2
    (∀ p : ℕ, p.Prime → p ∣ A → n.factorization p = 1 ∧ 49152 ∣ p-1) ∧
      Squarefree A ∧ A ∣ n ∧ Nat.Coprime A (n/A) ∧ Nat.Coprime A e ∧
      Nat.Coprime A (2^padicValNat 2 n+1) ∧ 65537^e*A ∣ n ∧
      65537^8192*((65537^8192+1)/2) ≤ n := by
  let e := n.factorization 65537
  let A := (65537^e+1)/2
  have sub := (FermatCore.mandatory h hS (fun p hp => (by decide : 128 ≤ 2100).trans (low p hp)) h5 h16 aPos).2
  rw [r4,FermatCore.core_four] at sub
  have base : 65537 ∈ S := sub (Finset.mem_singleton_self _)
  have primeBase := ((hS _).mp base).1
  have bn : 65537 ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((hS _).mp base).2.2
  have bm := Nat.mem_primeFactors.mpr ⟨primeBase,bn,h.2.ne'⟩
  have powe := ((case_four h hS low h5 h19 no103 h16 aPos r4 even thick).2.2.2 card).1
  have noSmall {p : ℕ} (hp : p.Prime) (ne : p ≠ 2) (sm : p < 2100) : ¬ p^2 ∣ n :=
    fun f => (not_le_of_gt sm) (low p ((hS _).mpr ⟨hp,ne,f⟩))
  have f5p : Nat.Prime 5 := by decide
  have lo := f5p.factorization_pos_of_dvd h.2.ne' h5
  have hi : ¬ 2 ≤ n.factorization 5 := fun t => noSmall f5p (by decide) (by decide)
    ((f5p.pow_dvd_iff_le_factorization h.2.ne').mpr t)
  have e5 : n.factorization 5 = 1 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hi)) lo
  have sp := fun p (hp : p.Prime) (pa : p ∣ A) => support h hS card base thick h5 e5
    (noSmall (by decide : Nat.Prime 3) (by decide) (by decide)) powe hp pa
  obtain ⟨sq,divisor,complement,exp,others,prod⟩ := divisor_structure h bm (fun p hp pa => (sp p hp pa).1)
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_of_one_le_padicValNat aPos,h.2.ne'⟩
  have seed := others 2 two (by decide)
  rw [Nat.factorization_def n Nat.prime_two] at seed
  refine ⟨sp,sq,divisor,complement,exp,seed,prod,?_⟩
  have le := Nat.le_of_dvd (primeBase.factorization_pos_of_dvd h.2.ne' bn) powe
  have size : (65537 : ℕ)^8192 ≤ 65537^e := pow_le_pow_right₀ (by decide) le
  exact floor_from_divides (x:=(65537 : ℕ)^8192) (y:=65537^e) size h.2 prod



end FermatOddPart

namespace FermatSix

open FermatFour

theorem prime_large : Nat.Prime 67280421310721 := by
  refine lucas_list 67280421310721 3 [(2,8), (5,1), (47,1), (373,1), (2998279,1)] (by decide) ?_ ?_
  · change (3 : ZMod 67280421310721)^67280421310720 = 1
    reduce_mod_char
  · intro t ht
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num : Nat.Prime 2), ?_⟩
      change (3 : ZMod 67280421310721)^33640210655360 ≠ 1
      have value : (3 : ZMod 67280421310721)^33640210655360 = 67280421310720 := by reduce_mod_char
      rw [value]
      decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 5), ?_⟩
      change (3 : ZMod 67280421310721)^13456084262144 ≠ 1
      have value : (3 : ZMod 67280421310721)^13456084262144 = 8348471219631 := by reduce_mod_char
      rw [value]
      decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 47), ?_⟩
      change (3 : ZMod 67280421310721)^1431498325760 ≠ 1
      have value : (3 : ZMod 67280421310721)^1431498325760 = 29801263682154 := by reduce_mod_char
      rw [value]
      decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 373), ?_⟩
      change (3 : ZMod 67280421310721)^180376464640 ≠ 1
      have value : (3 : ZMod 67280421310721)^180376464640 = 65541179653181 := by reduce_mod_char
      rw [value]
      decide +kernel
    · refine ⟨(by norm_num : Nat.Prime 2998279), ?_⟩
      change (3 : ZMod 67280421310721)^22439680 ≠ 1
      have value : (3 : ZMod 67280421310721)^22439680 = 61150258807256 := by reduce_mod_char
      rw [value]
      decide +kernel

theorem forced_pair {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (low : ∀ p ∈ S, 128 ≤ p)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h16 : 16 ∣ padicValNat 2 n) (aPos : 0 < padicValNat 2 n)
    (six : padicValNat 2 (padicValNat 2 n) = 6) :
    67280421310721 ∈ S ∧ (274177 ∈ S ∨ 137089 ∈ S) := by
  have fact : Nat.fermatNumber 6 = 274177*67280421310721 := by decide +kernel
  have mandatory := (FermatCore.mandatory h hS low h5 h16 aPos).2
  rw [six] at mandatory
  have big : 67280421310721 ∈ ((Nat.fermatNumber 6).primeFactors.filter (fun q => q%3=2)) := by
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_primeFactors.mpr ⟨prime_large,?_,?_⟩,by decide⟩
    · rw [fact]; exact dvd_mul_left _ _
    · rw [fact]; decide
  refine ⟨mandatory big,?_⟩
  by_cases m : 274177 ∈ S
  · exact Or.inl m
  right
  have d := FermatCore.core_dvd_seed aPos.ne'
  rw [six,fact] at d
  have seed : 274177 ∣ 2^padicValNat 2 n+1 := (dvd_mul_right _ _).trans d
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_of_one_le_padicValNat aPos,h.2.ne'⟩
  have hp : Nat.Prime 274177 := by norm_num
  have ht : Nat.Prime 137089 := by norm_num
  have pn := factor_hits h two hp (by decide)
    (by simpa only [Nat.factorization_def n Nat.prime_two] using seed)
  have simple {p : ℕ} (pp : p.Prime) (pd : p ∣ n) (ne : p ≠ 2) (ns : p ∉ S) : n.factorization p = 1 := by
    have lo := pp.factorization_pos_of_dvd h.2.ne' pd
    have hi : ¬ 2 ≤ n.factorization p := fun e =>
      ns ((hS p).mpr ⟨pp,ne,(pp.pow_dvd_iff_le_factorization h.2.ne').mpr e⟩)
    omega
  have eP := simple hp pn (by decide) m
  have tn := factor_hits h (Nat.mem_primeFactors.mpr ⟨hp,pn,h.2.ne'⟩) ht (by decide)
    (by rw [eP]; decide)
  have outside {p : ℕ} (lt : p < 128) : p ∉ S := fun mem => (not_le_of_gt lt) (low p mem)
  have s19 := simple (by decide : Nat.Prime 19) h19 (by decide) (outside (by decide))
  have no25 : ¬ 5^2 ∣ n := fun f => outside (by decide : 5 < 128) ((hS 5).mpr ⟨by decide,by decide,f⟩)
  have from19 : 5 ∣ 19^n.factorization 19+1 := by rw [s19]; decide
  exact (hS _).mpr ⟨ht,by decide,repeats h (by decide) no25
    (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19),h19,h.2.ne'⟩) from19 ht tn (by decide) (by decide)⟩

theorem at_least_three {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (low : ∀ p ∈ S, 128 ≤ p)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h16 : 16 ∣ padicValNat 2 n) (aPos : 0 < padicValNat 2 n)
    (six : padicValNat 2 (padicValNat 2 n) = 6)
    (thick : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ))) : 3 ≤ S.card := by
  obtain ⟨big,either⟩ := forced_pair h hS low h5 h19 h16 aPos six
  by_contra! card
  have impossible {p : ℕ} (pm : p ∈ S) (diff : p ≠ 67280421310721)
      (weight : (1+5/(p : ℚ))*(1+5/67280421310721) ≤ 5001/5000) : False := by
    have contains : ({p,67280421310721} : Finset ℕ) ⊆ S :=
      Finset.insert_subset pm (Finset.singleton_subset_iff.mpr big)
    have size : ({p,67280421310721} : Finset ℕ).card = 2 := by simp [diff]
    have eq := Finset.eq_of_subset_of_card_le contains (size.symm ▸ (show S.card ≤ 2 by omega))
    rw [← eq, Finset.prod_insert (by simpa using diff), Finset.prod_singleton] at thick
    exact (not_lt_of_ge weight) thick
  rcases either with pn|tn
  · exact impossible pn (by decide) (by norm_num)
  · exact impossible tn (by decide) (by norm_num)

end FermatSix

namespace ExponentDescent

theorem quotient_val {p x q c : ℕ} (hp : p.Prime) (odd : Odd p) (oq : Odd q)
    (hit : p ∣ x+1) (part : x^q+1 = (x+1)*c) : padicValNat p c = padicValNat p q := by
  let inst : Fact p.Prime := ⟨hp⟩
  have cp : c ≠ 0 := fun z => by rw [z,mul_zero] at part; omega
  have avoids : ¬ p ∣ x := fun d => hp.not_dvd_one ((Nat.dvd_add_right d).mp hit)
  have lte := padicValNat.pow_add_pow (x:=x) (y:=1) odd hit avoids oq
  rw [one_pow,part,padicValNat.mul (by omega) cp] at lte
  omega

theorem successor {x q : ℕ} (even : Even x) (xm : x%3=1) (hq : q.Prime)
    (oq : Odd q) (qm : q%3=2) (hit : q ∣ x+1) :
    ∃ p : ℕ, p.Prime ∧ p%3=2 ∧ p ∣ x^q+1 ∧ ¬ p ∣ x+1 ∧ q ∣ p-1 ∧ q < p := by
  let inst : Fact q.Prime := ⟨hq⟩
  obtain ⟨c,prod⟩ := (show x+1 ∣ x^q+1 by simpa only [one_pow] using oq.nat_add_dvd_pow_add_pow x 1)
  have cp : c ≠ 0 := fun z => by rw [z,mul_zero] at prod; omega
  have one : padicValNat q c = 1 := (quotient_val hq oq oq hit prod).trans (padicValNat_self ..)
  have qd : q ∣ c := dvd_of_one_le_padicValNat one.ge
  obtain ⟨k,ck⟩ := qd
  have xp : x^q % 3 = 1 := by simpa only [Nat.ModEq,one_pow,Nat.one_mod] using (show x ≡ 1 [MOD 3] from xm).pow q
  have cc : c%3=1 := by
    have eq := congrArg (fun t : ℕ => t%3) prod
    change (x^q+1)%3=((x+1)*c)%3 at eq
    rw [Nat.add_mod (x^q) 1 3,xp,Nat.mul_mod (x+1) c 3,Nat.add_mod x 1 3,xm] at eq
    change 2 = (2*(c%3))%3 at eq
    omega
  have km : k%3=2 := by
    rw [ck,Nat.mul_mod,qm] at cc
    omega
  obtain ⟨p,hp,pk,pm⟩ := exists_prime_mod3 _ km
  have pc : p ∣ c := ck ▸ pk.trans (dvd_mul_left k q)
  have seed : p ∣ x^q+1 := prod ▸ pc.trans (dvd_mul_left c (x+1))
  have two : p ≠ 2 := fun z => ((even.pow_of_ne_zero oq.pos.ne').add_one).not_two_dvd_nat (z ▸ seed)
  have other : p ≠ q := by
    rintro rfl
    have squared : p^2 ∣ c := by rw [ck,pow_two]; exact Nat.mul_dvd_mul_left p pk
    have val := (padicValNat_dvd_iff_le cp).mp squared
    omega
  have exclude : ¬ p ∣ x+1 := by
    intro both
    let inst : Fact p.Prime := ⟨hp⟩
    have val := quotient_val hp (hp.odd_of_ne_two two) oq both prod
    have zero : padicValNat p q = 0 := padicValNat.eq_zero_of_not_dvd (fun d => other ((Nat.prime_dvd_prime_iff_eq hp hq).mp d))
    have lo : 1 ≤ padicValNat p c := (padicValNat_dvd_iff_le cp).mp (show p^1 ∣ c by simpa using pc)
    omega
  let inst : Fact p.Prime := ⟨hp⟩
  have negpow : (-(x : ZMod p))^q = 1 := by
    have z := (ZMod.natCast_eq_zero_iff _ p).mpr seed
    push_cast at z
    rw [oq.neg_pow]
    linear_combination -z
  have nontriv : -(x : ZMod p) ≠ 1 := by
    intro eq
    apply exclude
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    linear_combination -eq
  have order : orderOf (-(x : ZMod p)) = q := ((Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one negpow)).resolve_left
    (fun e => nontriv (orderOf_eq_one_iff.mp e))
  have nz : -(x : ZMod p) ≠ 0 := fun eq => by rw [eq,zero_pow oq.pos.ne'] at negpow; exact zero_ne_one negpow
  have divides : q ∣ p-1 := order ▸ ZMod.orderOf_dvd_card_sub_one nz
  exact ⟨p,hp,pm,seed,exclude,divides,by have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) divides; omega⟩

theorem seed_successor {a q : ℕ} (positive : 0 < a) (even : Even a)
    (hq : q.Prime) (oq : Odd q) (qm : q%3=2) (qa : q ∣ a) (hit : q ∣ 2^a+1) :
    ∃ p : ℕ, p.Prime ∧ p%3=2 ∧ p ∣ 2^a+1 ∧ q ∣ p-1 ∧ q < p := by
  let fact : Fact q.Prime := ⟨hq⟩
  obtain ⟨k,rfl⟩ := qa
  have kp : k ≠ 0 := by rintro rfl; simp at positive
  have ke : Even k := (Nat.even_mul.mp even).resolve_left (Nat.not_even_iff_odd.mpr oq)
  let x := 2^k
  have eq : 2^(q*k) = x^q := by rw [mul_comm q k,pow_mul]
  rw [eq] at hit ⊢
  have xm : x%3=1 := by
    obtain ⟨j,hj⟩ := ke
    have k2 : k=2*j := by omega
    change 2^k%3=1
    rw [k2,pow_mul]
    simpa only [Nat.ModEq,one_pow,Nat.one_mod] using (show 2^2 ≡ 1 [MOD 3] by decide).pow j
  have base : q ∣ x+1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ q).mpr hit
    push_cast at zero
    rw [ZMod.pow_card] at zero
    exact (ZMod.natCast_eq_zero_iff _ q).mp (by push_cast; exact zero)
  have xe : Even x := Nat.even_pow.mpr ⟨by decide,kp⟩
  obtain ⟨p,hp,pm,div,_,order,gt⟩ := successor xe xm hq oq qm base
  exact ⟨p,hp,pm,div,order,gt⟩

theorem unique_large {S : Finset ℕ} (card : S.card ≤ 2)
    (thick : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ))) {p q : ℕ}
    (pm : p ∈ S) (qm : q ∈ S) (lp : 50003 ≤ p) (lq : 50003 ≤ q) : p=q := by
  by_contra ne
  have sub : ({p,q} : Finset ℕ) ⊆ S := Finset.insert_subset pm (Finset.singleton_subset_iff.mpr qm)
  have eq := Finset.eq_of_subset_of_card_le sub (by simpa [ne] using card)
  rw [← eq, Finset.prod_insert (by simpa using ne), Finset.prod_singleton] at thick
  have bound {z : ℕ} (lo : 50003 ≤ z) : 1+5/(z : ℚ) ≤ 1+5/50003 :=
    add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0 : ℚ)<50003) (by exact_mod_cast lo)) 1
  have bound2 := mul_le_mul (bound lp) (bound lq) (by positivity : 0 ≤ 1+5/(q:ℚ)) (by norm_num)
  exact (not_lt_of_ge (bound2.trans (by norm_num : (1+5/50003 : ℚ)*(1+5/50003) ≤ 5001/5000))) thick

theorem seed_coprime {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (low : ∀ p ∈ S, 128 ≤ p)
    (h5 : 5 ∣ n) (h16 : 16 ∣ padicValNat 2 n) (pos : 0 < padicValNat 2 n)
    (high : 15 ≤ padicValNat 2 (padicValNat 2 n)) (card : S.card ≤ 2)
    (thick : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ))) :
    Nat.Coprime (padicValNat 2 n) (2^padicValNat 2 n+1) := by
  let a := padicValNat 2 n
  let r := padicValNat 2 a
  have evena : Even a := even_iff_two_dvd.mpr ((by decide : 2 ∣ 16).trans h16)
  have evenpow : Even (2^a) := Nat.even_pow.mpr ⟨by decide,pos.ne'⟩
  have oddseed := evenpow.add_one
  have two_mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_of_one_le_padicValNat pos,h.2.ne'⟩
  have total : 2^a+1 ∣ 2*n := by
    rw [← prod_eq_two_mul h]
    simpa only [a,Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using
      (Finset.dvd_prod_of_mem (fun z : ℕ => 1+z^n.factorization z) two_mem)
  have seedN : 2^a+1 ∣ n := (Nat.coprime_two_right.mpr oddseed).dvd_of_dvd_mul_left total
  have large {p : ℕ} (hp : p.Prime) (hit : p ∣ 2^a+1) : 50003 ≤ p := by
    have p2 : p ≠ 2 := fun eq => oddseed.not_two_dvd_nat (eq ▸ hit)
    have ord := DonorBalance.order_dvd hp (lt_of_le_of_ne hp.two_le (Ne.symm p2)) (k:=r) pow_padicValNat_dvd hit
    have val : 2^(15+1) ≤ 2^(r+1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ high)
    exact (by decide : 50003 ≤ 2^(15+1)).trans (val.trans ((Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) ord).trans (Nat.sub_le ..)))
  have small {p : ℕ} (hp : p.Prime) (pn : p ≠ 2) (sm : p < 128) : ¬ p^2 ∣ n :=
    fun sq => (not_le_of_gt sm) (low p ((hS p).mpr ⟨hp,pn,sq⟩))
  have f5 : n.factorization 5 = 1 := by
    have lo := (by decide : Nat.Prime 5).factorization_pos_of_dvd h.2.ne' h5
    have hi : ¬ 2 ≤ n.factorization 5 := fun he => small (by decide : Nat.Prime 5) (by decide) (by decide)
      (((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization h.2.ne').mpr he)
    omega
  have forced {p : ℕ} (hp : p.Prime) (pm : p%3=2) (hit : p ∣ 2^a+1) : p ∈ S := by
    have hi := large hp hit
    exact (hS p).mpr ⟨hp,by omega,FermatCore.repeated_of_seed h (dvd_of_one_le_padicValNat pos)
      h5 f5 (small (by decide : Nat.Prime 3) (by decide) (by decide)) hp (by omega) (by omega) pm hit⟩
  obtain ⟨⟨b,bmem⟩,_⟩ := FermatCore.mandatory h hS low h5 h16 pos
  obtain ⟨fac,bmod⟩ := Finset.mem_filter.mp bmem
  obtain ⟨bp,bd,_⟩ := Nat.mem_primeFactors.mp fac
  have bhit := bd.trans (FermatCore.core_dvd_seed pos.ne')
  apply Nat.coprime_of_dvd
  intro q hq qa qseed
  have big := large hq qseed
  have qo := hq.odd_of_ne_two (by omega)
  have square := FermatOddPart.square_divides_of_exponent hq qo qa qseed
  have qm : q ∈ S := (hS q).mpr ⟨hq,by omega,square.trans seedN⟩
  have same := unique_large card thick qm (forced bp bmod bhit) big (large bp bhit)
  have qmod : q%3=2 := same ▸ bmod
  obtain ⟨p,hp,pm,hit,_,more⟩ := seed_successor pos evena hq qo qmod qa qseed
  exact more.ne (unique_large card thick qm (forced hp pm hit) big (large hp hit))

theorem large_common_forces_three {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (low : ∀ p ∈ S, 128 ≤ p)
    (h5 : 5 ∣ n) (positive : 0 < padicValNat 2 n) (even : Even (padicValNat 2 n))
    (thick : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ))) (hq : q.Prime) (qm : q%3=2)
    (lower : 50003 ≤ q) (qa : q ∣ padicValNat 2 n) (hit : q ∣ 2^padicValNat 2 n+1) :
    3 ≤ S.card := by
  have small {p : ℕ} (hp : p.Prime) (pn : p ≠ 2) (sm : p < 128) : ¬ p^2 ∣ n :=
    fun sq => (not_le_of_gt sm) (low p ((hS p).mpr ⟨hp,pn,sq⟩))
  have f5 : n.factorization 5 = 1 := by
    have lo := (by decide : Nat.Prime 5).factorization_pos_of_dvd h.2.ne' h5
    have hi : ¬ 2 ≤ n.factorization 5 := fun he => small (by decide : Nat.Prime 5) (by decide) (by decide)
      (((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization h.2.ne').mpr he)
    omega
  have forced {p : ℕ} (hp : p.Prime) (pm : p%3=2) (big : 50003 ≤ p)
      (divide : p ∣ 2^padicValNat 2 n+1) : p ∈ S := by
    exact (hS p).mpr ⟨hp,by omega,FermatCore.repeated_of_seed h (dvd_of_one_le_padicValNat positive)
      h5 f5 (small (by decide : Nat.Prime 3) (by decide) (by decide)) hp (by omega) (by omega) pm divide⟩
  obtain ⟨p,hp,pm,ps,_,bigger⟩ := seed_successor positive even hq (hq.odd_of_ne_two (by omega)) qm qa hit
  by_contra! tiny
  exact bigger.ne (unique_large (by omega : S.card ≤ 2) thick (forced hq qm lower hit)
    (forced hp pm (lower.trans bigger.le) ps) lower (lower.trans bigger.le))

theorem four_avoids_65537 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (low : ∀ p ∈ S, 128 ≤ p)
    (h5 : 5 ∣ n) (h16 : 16 ∣ padicValNat 2 n) (positive : 0 < padicValNat 2 n)
    (four : padicValNat 2 (padicValNat 2 n) = 4) (card : S.card ≤ 2)
    (thick : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ))) : ¬ 65537 ∣ padicValNat 2 n := by
  have hit := FermatCore.core_dvd_seed positive.ne'
  rw [four,show Nat.fermatNumber 4=65537 by decide] at hit
  intro qa
  have big := large_common_forces_three h hS low h5 positive
    (even_iff_two_dvd.mpr ((by decide : 2 ∣ 16).trans h16)) thick
    (by norm_num : Nat.Prime 65537) (by decide) (by decide) qa hit
  exact (by decide : ¬ (3 : ℕ) ≤ 2) (big.trans card)

end ExponentDescent

namespace TwoKernelWeight

theorem bounds_weight {u : ℕ} (lo : 4 ≤ u) : 0 ≤ (if u%3=1 then 4/(3*(u : ℚ)-4) else 2/(3*(u : ℚ)-2)) ∧ (if u%3=1 then 4/(3*(u : ℚ)-4) else 2/(3*(u : ℚ)-2)) ≤ 2/(u : ℚ) := by
  have q : (4 : ℚ) ≤ u := by exact_mod_cast lo
  have pos : 0 < (u : ℚ) := by linarith
  split_ifs
  · have den : 0 < 3*(u : ℚ)-4 := by linarith
    exact ⟨by positivity, (div_le_div_iff₀ den pos).mpr (by linarith)⟩
  · have den : 0 < 3*(u : ℚ)-2 := by linarith
    exact ⟨by positivity, (div_le_div_iff₀ den pos).mpr (by linarith)⟩

theorem pair_sum (p b : ℕ) (hp : p.Prime) (hb : b.Prime) (pl : 4 ≤ p) (bl : 4 ≤ b)
    (diff : p ≠ b) (U : Finset ℕ) (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧
      ∀ z : ℕ, z.Prime → z ∣ u → z ∈ ({p,b} : Finset ℕ)) :
    ∑ u ∈ U, (if u%3=1 then 4/(3*(u : ℚ)-4) else 2/(3*(u : ℚ)-2)) ≤ (if p%3=1 then 4/(3*(p : ℚ)-4) else 2/(3*(p : ℚ)-2))+(if b%3=1 then 4/(3*(b : ℚ)-4) else 2/(3*(b : ℚ)-2))+
      2*(1/((p : ℚ)*(p-1)) + 1/((b : ℚ)*(b-1)) + 1/(((p : ℚ)-1)*(b-1))) := by
  let V := (U.erase p).erase b
  let T := insert p (insert b V)
  have vu : V ⊆ U := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have bv : b ∉ V := Finset.notMem_erase _ _
  have pv : p ∉ V := fun h => Finset.notMem_erase p U (Finset.mem_of_mem_erase h)
  have pt : p ∉ insert b V := by simp [diff,pv]
  have none : 1 ∉ insert p (insert b V) := by
    intro h
    rcases Finset.mem_insert.mp h with ep|h
    · omega
    rcases Finset.mem_insert.mp h with eb|h
    · omega
    exact (hU 1 (vu h)).2.1 rfl
  have uts : U ⊆ insert p (insert b V) := by
    intro u h
    by_cases e : u=p
    · exact Finset.mem_insert.mpr (Or.inl e)
    by_cases f : u=b
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl f)))
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
      (Or.inr (Finset.mem_erase.mpr ⟨f,Finset.mem_erase.mpr ⟨e,h⟩⟩))))
  have props : ∀ u ∈ T, u ≠ 0 ∧ u ≠ 1 ∧ ∀ z : ℕ, z.Prime → z ∣ u → z ∈ ({p,b} : Finset ℕ) := by
    intro u h
    rcases Finset.mem_insert.mp h with rfl|h
    · refine ⟨hp.ne_zero,hp.ne_one,fun z hz zd => ?_⟩
      exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hz hp).mp zd))
    rcases Finset.mem_insert.mp h with rfl|h
    · refine ⟨hb.ne_zero,hb.ne_one,fun z hz zd => ?_⟩
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hz hb).mp zd)))
    exact hU u (vu h)
  have ns : ∀ z ∈ ({p,b} : Finset ℕ), z.Prime ∧ 4 ≤ z := by
    intro z h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact ⟨hp,pl⟩
    · exact ⟨hb,bl⟩
  have large : ∀ u ∈ T, 4 ≤ u := by
    intro u h
    obtain ⟨un,une,div⟩ := props u h
    have m := ns u.minFac (div _ (Nat.minFac_prime une) (Nat.minFac_dvd u))
    exact m.2.trans (Nat.minFac_le (Nat.pos_of_ne_zero un))
  have cmp := Finset.sum_le_sum_of_subset_of_nonneg uts (fun u hu _ => (bounds_weight (large u hu)).1)
  have small : ∑ u ∈ V, (if u%3=1 then 4/(3*(u : ℚ)-4) else 2/(3*(u : ℚ)-2)) ≤ 2*∑ u ∈ V, 1/(u : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u hu
    have m := (bounds_weight (large u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)))).2
    simpa only [mul_one_div] using m
  have reci := smooth_recip ({p,b} : Finset ℕ) (fun z hz => (ns z hz).1) (insert 1 T) (by
    intro u h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact ⟨one_ne_zero,fun z hz d => (hz.not_dvd_one d).elim⟩
    · exact ⟨(props u h).1,(props u h).2.2⟩)
  change ∑ u ∈ insert 1 (insert p (insert b V)), 1/(u : ℚ) ≤ _ at reci
  rw [Finset.sum_insert none,Finset.sum_insert pt,Finset.sum_insert bv,
    Finset.prod_insert (by simpa using diff),Finset.prod_singleton] at reci
  norm_num only [Nat.cast_one,div_one] at reci
  rw [Finset.sum_insert pt,Finset.sum_insert bv] at cmp
  have pq : (4 : ℚ) ≤ p := by exact_mod_cast pl
  have bq : (4 : ℚ) ≤ b := by exact_mod_cast bl
  have id : (p : ℚ)/(p-1)*(b/(b-1)) - 1 - 1/p - 1/b =
      1/((p : ℚ)*(p-1))+1/((b : ℚ)*(b-1))+1/(((p : ℚ)-1)*(b-1)) := by
    field_simp [show (p : ℚ) ≠ 0 by linarith, show (b : ℚ) ≠ 0 by linarith,
      show (p : ℚ)-1 ≠ 0 by linarith, show (b : ℚ)-1 ≠ 0 by linarith]
    ring
  linarith only [cmp,small,reci,id]

theorem upper_at {p c : ℕ} (c0 : 4 ≤ c) (h : c ≤ p) :
    (if p%3=1 then 4/(3*(p : ℚ)-4) else 2/(3*(p : ℚ)-2))+(if 65537%3=1 then 4/(3*(65537 : ℚ)-4) else 2/(3*(65537 : ℚ)-2))+2*(1/((p : ℚ)*(p-1)) + 1/(65537*(65537-1)) + 1/(((p : ℚ)-1)*(65537-1))) ≤
    (if p%3=1 then 4/(3*(c : ℚ)-4) else 2/(3*(c : ℚ)-2)) + 2/(3*65537-2) +
      2*(1/((c : ℚ)*(c-1)) + 1/(65537*(65537-1)) + 1/(((c : ℚ)-1)*(65537-1))) := by
  have cq : (4 : ℚ) ≤ c := by exact_mod_cast c0
  have cp : (c : ℚ) ≤ p := by exact_mod_cast h
  have pos : 0 < (c : ℚ)-1 := by linarith
  have cmp : (c : ℚ)*(c-1) ≤ p*(p-1) := mul_le_mul cp (sub_le_sub_right cp 1) pos.le (by linarith)
  have d1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 1) (mul_pos (by linarith : (0 : ℚ) < c) pos) cmp
  have cmp2 := mul_le_mul_of_nonneg_right (sub_le_sub_right cp 1) (by norm_num : (0 : ℚ) ≤ 65537-1)
  have d2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 1) (mul_pos pos (by norm_num)) cmp2
  have w : (if p%3=1 then 4/(3*(p : ℚ)-4) else 2/(3*(p : ℚ)-2)) ≤ (if p%3=1 then 4/(3*(c : ℚ)-4) else 2/(3*(c : ℚ)-2)) := by
    split_ifs <;> apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have wb : (if 65537%3=1 then 4/(3*(65537 : ℚ)-4) else 2/(3*(65537 : ℚ)-2)) = 2/(3*65537-2) := by norm_num
  rw [wb]
  linarith only [d1,d2,w]

theorem cutoff {p : ℕ} (hp : p.Prime) (diff : p ≠ 65537)
    (threshold : (p%3=1 ∧ 30863 ≤ p) ∨ (p%3≠1 ∧ 15434 ≤ p))
    (U : Finset ℕ) (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧
      ∀ z : ℕ, z.Prime → z ∣ u → z ∈ ({p,65537} : Finset ℕ)) :
    ∑ u ∈ U, (if u%3=1 then 4/(3*(u : ℚ)-4) else 2/(3*(u : ℚ)-2)) ≤ 4/3*(7866/7862)*(1/5*(2622/2621)*(1/5000)) := by
  have bl : (4 : ℕ) ≤ 65537 := by decide
  have prime : Nat.Prime 65537 := by norm_num
  rcases threshold with ⟨m,hi⟩|⟨m,hi⟩
  · have main := (pair_sum p 65537 hp prime ((by decide : 4 ≤ 30863).trans hi) bl diff U hU).trans
      (upper_at (by decide : 4 ≤ 30863) hi)
    rw [if_pos m] at main
    exact main.trans (by norm_num)
  · have main := (pair_sum p 65537 hp prime ((by decide : 4 ≤ 15434).trans hi) bl diff U hU).trans
      (upper_at (by decide : 4 ≤ 15434) hi)
    rw [if_neg m] at main
    exact main.trans (by norm_num)


theorem partner_bound {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hs : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (ha : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h607 : 607 ∣ n) (h223 : 223 ∣ n) (no3967 : ¬ 3967 ∣ n)
    (hm : 20 ≤ padicValNat 2 n)
    (p : ℕ) (hp : p.Prime) (diff : p ≠ 65537) (shape : S = {p,65537}) :
    (p%3=1 → p ≤ 30862) ∧ (p%3≠1 → p ≤ 15433) := by
  suffices deny : ¬ ((p%3=1 ∧ 30863 ≤ p) ∨ (p%3≠1 ∧ 15434 ≤ p)) by
    exact ⟨fun m => Nat.le_of_lt_succ (lt_of_not_ge (fun g => deny (Or.inl ⟨m,g⟩))),
      fun m => Nat.le_of_lt_succ (lt_of_not_ge (fun g => deny (Or.inr ⟨m,g⟩)))⟩
  intro floor
  subst S
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 20).trans hm)
  have hNS : ∀ z ∈ ({p, 65537} : Finset ℕ), z.Prime ∧ 128 ≤ z ∧ ({p, 65537} : Finset ℕ).card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hs z hz⟩
  have hNb := adm_ge_2100 hNS ha
  have hY := adm_hY hNS ha
  obtain ⟨K, K', P, hP, hK, hKK, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨_, _, S2, _, _, _, _, _⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have small : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    intro q hq lt
    have factsP := (hmem q).mp hq
    exact (hsmall q factsP.1 factsP.2.2.1 lt).resolve_left factsP.2.1
  have hdvd (q : ℕ) (memP : q ∈ P) := ((hmem q).mp memP).2.2.1
  exact node607_thin hP hNS hK hKr hKK hNb
    (fun U hU => cutoff hp diff floor U hU) E hm T3 T5 small
    (mem 3 (by norm_num) h3 (by norm_num) (by norm_num))
    (mem 5 (by norm_num) h5 (by norm_num) (by norm_num))
    (mem 7 (by norm_num) h7 (by norm_num) (by norm_num))
    (mem 19 (by norm_num) h19 (by norm_num) (by norm_num))
    (mem 31 (by norm_num) h31 (by norm_num) (by norm_num))
    (mem 223 (by norm_num) h223 (by norm_num) (by norm_num))
    (mem 607 (by norm_num) h607 (by norm_num) (by norm_num))
    (fun hz => no3967 (hdvd 3967 hz))

theorem lower_admissible {p : ℕ} (pl : 2100 ≤ p) (diff : p ≠ 65537)
    (bound : ∏ z ∈ ({p,65537} : Finset ℕ),
      (((z : ℚ)+1)/((z : ℚ)-2-({p,65537} : Finset ℕ).card)) ≤ 2101/2097) : 2735 ≤ p := by
  have card : ({p,65537} : Finset ℕ).card=2 := by simp [diff]
  rw [card, Finset.prod_insert (by simpa using diff),Finset.prod_singleton] at bound
  have pq : (2100 : ℚ) ≤ p := by exact_mod_cast pl
  by_contra! lt
  have hi : (p : ℚ) ≤ 2734 := by exact_mod_cast (show p ≤ 2734 by omega)
  norm_num at bound
  field_simp [show (0 : ℚ) < p-2-2 by linarith] at bound
  linarith

theorem second_prime {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hs : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (ha : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h16 : 16 ∣ padicValNat 2 n) (h31 : 31 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h607 : 607 ∣ n) (h223 : 223 ∣ n) (no3967 : ¬ 3967 ∣ n)
    (hm : 20 ≤ padicValNat 2 n)
    (thick : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ)))
    (r4 : padicValNat 2 (padicValNat 2 n) = 4) (card : S.card ≤ 2) :
    ∃ p : ℕ, p.Prime ∧ 2735 ≤ p ∧ p ≠ 65537 ∧ S = {p,65537} ∧
      (p%3=1 → p ≤ 30862) ∧ (p%3≠1 → p ≤ 15433) := by
  have sub := (FermatCore.mandatory h hS (fun z hz => (hs z hz).1) h5 h16
    ((by decide : 0 < 20).trans_le hm)).2
  rw [r4,FermatCore.core_four] at sub
  have bm : 65537 ∈ S := sub (Finset.mem_singleton_self _)
  have somep : ∃ p ∈ S, p ≠ 65537 := by
    by_contra! all
    have ss : S ⊆ {65537} := fun p hp => Finset.mem_singleton.mpr (all p hp)
    have seteq := Finset.Subset.antisymm ss (Finset.singleton_subset_iff.mpr bm)
    rw [seteq, Finset.prod_singleton] at thick
    norm_num at thick
  obtain ⟨p,pm,diff⟩ := somep
  have both : ({p,65537} : Finset ℕ) ⊆ S := Finset.insert_subset pm (Finset.singleton_subset_iff.mpr bm)
  have shape : S={p,65537} := (Finset.eq_of_subset_of_card_le both (by simpa [diff] using card)).symm
  have hp := ((hS p).mp pm).1
  have low := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,hs z hz⟩) ha p pm
  exact ⟨p,hp,lower_admissible low diff (shape ▸ ha),diff,shape,partner_bound h hS hs ha h3 h5 h7 h19 h31 hsmall h607 h223 no3967 hm p hp diff shape⟩



end TwoKernelWeight

/-- A bounded odd seed prime controls the exponent of two in a. The order argument
specializes the order-of-two lemma in the merged reduction #8836. -/
theorem seed_order_bound {a z : ℕ} (hp : z.Prime) (hz : 2 < z) (cap : z < 1100108)
    (hd : z ∣ 2 ^ a + 1) : padicValNat 2 a ≤ 19 := by
  by_contra! large
  have divides : 2 ^ 20 ∣ a := (pow_dvd_pow (2 : ℕ) large).trans pow_padicValNat_dvd
  have hi := TwoRepeated.order_bound hp hz divides hd
  norm_num at hi
  omega


theorem bounds (S : Finset ℕ) (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (hadm : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (hY : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    S.card ≤ 44 ∧ ∃ z ∈ S, z < 1100108 := by
  have h44 : S.card ≤ 44 := by
    by_contra! hlarge
    have hs : (45 : ℚ) ≤ S.card := by exact_mod_cast hlarge
    have h48 : ∏ z ∈ S, (1 + 48 / (z : ℚ)) ≤ 2101 / 2097 := by
      refine (Finset.prod_le_prod (fun z _ => by positivity) (fun z h => ?_)).trans hadm
      have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hz z h
      have zpos : (0 : ℚ) < z := by linarith
      have den : 0 < (z : ℚ) - 2 - S.card := by linarith
      calc 1 + 48 / (z : ℚ) = (z + 48) / (z : ℚ) := by field_simp
           _ ≤ _ := (div_le_div_iff₀ zpos den).mpr (by
                      nlinarith [mul_nonneg (sub_nonneg.mpr hs) zpos.le])
    have step := prod_one_add_mul_le S (fun z => 48 / (z : ℚ)) (5/48)
      (by norm_num) (by norm_num) (fun _ _ => by positivity)
    have eqn (z : ℕ) : (5 / 48 : ℚ) * (48 / z) = 5 / z := by ring
    simp only [eqn] at step
    linarith
  refine ⟨h44, ?_⟩
  by_contra! hb
  have near : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ (1 + 5 / 1100108 : ℚ) ^ S.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun z _ => by positivity)
    intro z h
    have zlo : (1100108 : ℚ) ≤ z := by exact_mod_cast hb z h
    exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by norm_num) zlo) 1
  have powBound := pow_le_pow_right₀ (a := (1 + 5 / 1100108 : ℚ)) (by norm_num) h44
  have calcBound : (1 + 5 / 1100108 : ℚ) ^ 44 ≤ 5001 / 5000 := by decide +kernel
  exact (not_lt_of_ge (near.trans (powBound.trans calcBound))) hY


/-
Pairwise coprime divisors of a Fermat number force distinct repeated odd primes.
The six input divisors of the twelfth Fermat number are from the Fermat Search
factor table, https://www.fermatsearch.org/factors/faclist.php . The kernel
verifies division, residues and coprimality, including the remaining cofactor.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
namespace FermatPacking

theorem pack {r m : ℕ} (d : Fin m → ℕ) (res : ∀ i, d i % 3 = 2)
    (div : ∀ i, d i ∣ Nat.fermatNumber r)
    (cop : ∀ i j, i ≠ j → Nat.Coprime (d i) (d j)) : m ≤ (((Nat.fermatNumber r).primeFactors.filter (fun q => q%3=2))).card := by
  classical
  choose p hp hit pm using (fun i => exists_prime_mod3 (d i) (res i))
  have inject : Function.Injective p := by
    intro i j eq
    by_contra ne
    exact (hp i).ne_one (Nat.eq_one_of_dvd_coprimes (cop i j ne) (hit i) (eq ▸ hit j))
  have inc : Finset.univ.image p ⊆ ((Nat.fermatNumber r).primeFactors.filter (fun q => q%3=2)) := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    apply Finset.mem_filter.mpr
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp i,(hit i).trans (div i),
      (Nat.zero_lt_two.trans (Nat.two_lt_fermatNumber r)).ne'⟩,pm i⟩
  have size := Finset.card_le_card inc
  simpa only [Finset.card_image_of_injective _ inject,Finset.card_univ,Fintype.card_fin] using size

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem twelve_core : 7 ≤ (((Nat.fermatNumber 12).primeFactors.filter (fun q => q%3=2))).card := by
  let c := Nat.fermatNumber 12 /
    (114689*26017793*63766529*190274191361*1256132134125569*568630647535356955169033410940867804839360742060818433)
  let d : Fin 7 → ℕ := ![114689,26017793,63766529,190274191361,1256132134125569,
    568630647535356955169033410940867804839360742060818433,c]
  exact pack d (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem twelve_small {p : ℕ} (mem : p ∈ ((Nat.fermatNumber 12).primeFactors.filter (fun q => q%3=2))) (small : p < 200000) : p = 114689 := by
  obtain ⟨factor,_⟩ := Finset.mem_filter.mp mem
  obtain ⟨hp,hit,_⟩ := Nat.mem_primeFactors.mp factor
  have odd : Odd (Nat.fermatNumber 12) := by decide +kernel
  have ne : p ≠ 2 := fun eq => odd.not_two_dvd_nat (eq ▸ hit)
  have ord := DonorBalance.order_dvd hp (lt_of_le_of_ne hp.two_le ne.symm) (dvd_refl (2^12)) hit
  change 8192 ∣ p-1 at ord
  obtain ⟨k,hk⟩ := ord
  have kp : k < 25 := by omega
  have eq : p=8192*k+1 := by have := hp.two_le; omega
  have limits : ∀ i : Fin 25, (8192*i.val+1) ∣ Nat.fermatNumber 12 → i.val=0 ∨ i.val=14 := by decide +kernel
  have opts := limits ⟨k,kp⟩ (eq ▸ hit)
  change k=0 ∨ k=14 at opts
  have := hp.two_le
  omega

theorem twelve_count {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (low : ∀ p ∈ S, 128 ≤ p)
    (h5 : 5 ∣ n) (h16 : 16 ∣ padicValNat 2 n) (positive : 0 < padicValNat 2 n)
    (twelve : padicValNat 2 (padicValNat 2 n)=12)
    (thick : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ))) : 8 ≤ S.card := by
  have sub := (FermatCore.mandatory h hS low h5 h16 positive).2
  rw [twelve] at sub
  by_contra! lt
  have eq := Finset.eq_of_subset_of_card_le sub
    (show S.card ≤ (((Nat.fermatNumber 12).primeFactors.filter (fun q => q%3=2))).card from (by omega : S.card ≤ 7).trans twelve_core)
  have size : S.card = 7 := le_antisymm (by omega) (twelve_core.trans (Finset.card_le_card sub))
  have bound : 114689 ∈ ((Nat.fermatNumber 12).primeFactors.filter (fun q => q%3=2)) := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨by norm_num,by decide +kernel,by decide +kernel⟩,by decide⟩
  have member := sub bound
  have er : (S.erase 114689).card = 6 := by rw [Finset.card_erase_of_mem member,size]
  have prod : (∏ p ∈ S.erase 114689, (1+5/(p : ℚ))) ≤ (1+5/200000)^6 := by
    calc
      _ ≤ ∏ _p ∈ S.erase 114689, (1+5/200000 : ℚ) := by
        apply Finset.prod_le_prod (fun _ _ => by positivity)
        intro p pm
        obtain ⟨diff,ps⟩ := Finset.mem_erase.mp pm
        have ge : 200000 ≤ p := le_of_not_gt (fun sm => diff (twelve_small (eq ▸ ps) sm))
        exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num)
          (by norm_num : (0 : ℚ)<200000) (by exact_mod_cast ge)) 1
      _ = _ := by rw [Finset.prod_const,er]
  rw [← Finset.mul_prod_erase S (fun z : ℕ => 1+5/(z : ℚ)) member] at thick
  have bound2 := mul_le_mul_of_nonneg_left prod (by norm_num : 0 ≤ 1+5/(114689 : ℚ))
  exact (not_lt_of_ge (bound2.trans
    (by norm_num : (1+5/114689 : ℚ)*(1+5/200000)^6 ≤ 5001/5000))) thick

end FermatPacking

/-- For a fixed least repeated odd prime, bound the exponent of two in a. Only
the range above the certified bound needs attention. The repeated primes left after
removing all divisors of the seed must still exceed the product threshold. -/
def H1 : Prop :=
  ∀ z : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 44 → z ∈ S → (∀ w ∈ S, z ≤ w) →
    2100 ≤ z → z < 1100108 →
    2603643534573568 < padicValNat 2 (padicValNat 2 n) →
    (∀ q ∈ S, q < 1100108 → ¬ q ∣ 2 ^ padicValNat 2 n + 1) →
    5001 / 5000 < (∏ z ∈ (S.filter fun q => ¬ q ∣ 2 ^ padicValNat 2 n + 1), (1 + 5 / (z : ℚ))) →
    padicValNat 2 (padicValNat 2 n) ≤ B

/-- For a fixed least repeated odd prime and a fixed exponent r of two in a,
bound the odd part of a. All fixed Fermat factors congruent to 2 modulo 3
are repeated. At most 43 repeated primes remain outside this nonempty set. -/
def H2 : Prop :=
  ∀ z r : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 44 → z ∈ S → (∀ w ∈ S, z ≤ w) →
    2100 ≤ z → z < 1100108 →
    padicValNat 2 (padicValNat 2 n) = r →
    let D := ((Nat.fermatNumber r).primeFactors.filter (fun q => q % 3 = 2))
    D.Nonempty → D ⊆ S →
    (∀ q ∈ D, Even (n.factorization q)) →
    (S \ D).card ≤ 43 → (r = 12 → 8 ≤ S.card) →
    let e := n.factorization 65537
    (r = 4 → 16 ∣ e ∧ e % 64 ≠ 32 ∧
      e % 128 ≠ 64 ∧ (S.card ≤ 2 →
        8192 ∣ e ∧ 65537^8192 ≤ n)) →
    (S.card ≤ 2 →
      (r = 4 → ¬ 65537 ∣ padicValNat 2 n) ∧ r ≠ 6 ∧
      (15 ≤ r → Nat.Coprime (padicValNat 2 n) (2^padicValNat 2 n+1)) ∧
      (r = 4 →
        (¬ 3967 ∣ n → ∃ p : ℕ, p.Prime ∧ 2735 ≤ p ∧ p ≠ 65537 ∧ S = {p,65537} ∧
          (p%3=1 → p ≤ 30862) ∧ (p%3≠1 → p ≤ 15433)) ∧
        (let A := (65537^e+1)/2
         (∀ p : ℕ, p.Prime → p ∣ A → n.factorization p = 1 ∧ 49152 ∣ p-1) ∧
           Squarefree A ∧ A ∣ n ∧ Nat.Coprime A (n/A) ∧ Nat.Coprime A e ∧
           Nat.Coprime A (2^padicValNat 2 n+1) ∧ 65537^e*A ∣ n ∧
           65537^8192*((65537^8192+1)/2) ≤ n))) →
    padicValNat 2 n / 2 ^ r ≤ C

theorem small_below_152 {q : ℕ} (lt : q < 152)
    (opt : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by omega

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  choose F hF using h1
  choose G hG using h2
  let R := max 2603643534573568 ((Finset.range 1100108).sup F)
  let C := (Finset.range 1100108).sup (fun z => (Finset.range (R+1)).sup (G z))
  refine ⟨max 19 (2^R * C), ?_⟩
  intro n h hsq S hS hs ha h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hY
  let a := padicValNat 2 n
  let r := padicValNat 2 a
  have hm : 20 ≤ a := (by decide : 20 ≤ 48).trans h48
  have hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    intro q hp hit lt
    exact small_below_152 lt (hgap q hp hit (lt.trans (by decide : 152 < 2100)))
  obtain ⟨hcard, w, hw, hwcap⟩ := bounds S (fun q t => (hs q t).2) ha hY
  let z := S.min' ⟨w, hw⟩
  have hzm : z ∈ S := S.min'_mem _
  have least : ∀ q ∈ S, z ≤ q := fun q hq => S.min'_le q hq
  have cap : z < 1100108 := (least w hw).trans_lt hwcap
  have hNS : ∀ q ∈ S, q.Prime ∧ 128 ≤ q ∧ S.card + 3 ≤ q := fun q t => ⟨((hS q).mp t).1, hs q t⟩
  have hlow := adm_ge_2100 hNS ha z hzm
  have idx := Finset.mem_range.mpr cap
  have hr : r ≤ R := by
    by_cases small : r ≤ 2603643534573568
    · exact small.trans (le_max_left ..)
    have no_seed : ∀ q ∈ S, q < 1100108 → ¬ q ∣ 2^a+1 := by
      intro q hq qcap qdiv
      have qlo : 2 < q := (by decide : 2 < 128).trans_le (hs q hq).1
      have hr19 : r ≤ 19 := seed_order_bound ((hS q).mp hq).1 qlo qcap qdiv
      exact small (hr19.trans (by decide : 19 ≤ 2603643534573568))
    have nonseed : 5001 / 5000 < (∏ z ∈ (S.filter fun q => ¬ q ∣ 2^a+1), (1 + 5 / (z : ℚ))) := by
      by_contra! thin
      exact small (BoundedWitness.cap_of_nonseed_product hcard
        (fun p hp => ⟨(hNS p hp).1,(by decide : 2 < 128).trans_le (hs p hp).1⟩)
        hY thin)
    have hb := hF z n h hsq S hS hs ha h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hY hcard hzm least hlow cap (lt_of_not_ge small) no_seed nonseed
    exact (hb.trans (Finset.le_sup (f := F) idx)).trans (le_max_right ..)
  have hc : a / 2^r ≤ C := by
    let D := ((Nat.fermatNumber r).primeFactors.filter (fun q => q % 3 = 2))
    obtain ⟨fermat_ne, fermat_sub⟩ := FermatCore.mandatory h hS (fun p hp => (hs p hp).1) h5 h16
      (show 0 < padicValNat 2 n from (by decide : 0 < 20).trans_le hm)
    have feven : ∀ q ∈ D, Even (n.factorization q) :=
      fun q hq => (hAll S subset_rfl hNS ha).2 q (fermat_sub hq) (Finset.mem_filter.mp hq).2
    have rem : (S \ D).card ≤ 43 := by
      have pos : 0 < (D).card := Finset.card_pos.mpr fermat_ne
      rw [Finset.card_sdiff_of_subset fermat_sub]
      exact (Nat.sub_le_sub_right hcard _).trans (Nat.sub_le_sub_left pos 44)
    have four : r = 4 → 16 ∣ n.factorization 65537 ∧ n.factorization 65537 % 64 ≠ 32 ∧
      n.factorization 65537 % 128 ≠ 64 ∧ (S.card ≤ 2 →
        8192 ∣ n.factorization 65537 ∧ 65537^8192 ≤ n) := by
      intro r4
      have no103 : ¬ 103 ∣ n := fun hit =>
        (by decide : ¬ (103 = 2 ∨ 103 = 3 ∨ 103 = 5 ∨ 103 = 7 ∨ 103 = 19 ∨ 103 = 31))
          (hsmall 103 (by norm_num) hit (by decide))
      exact FermatFour.case_four h hS (adm_ge_2100 hNS ha) h5 h19 no103 h16
        ((by decide : 0 < 20).trans_le hm) r4 (hAll S subset_rfl hNS ha).2 hY
    have sparse : (S.card ≤ 2 →
      (r = 4 → ¬ 65537 ∣ padicValNat 2 n) ∧ r ≠ 6 ∧
      (15 ≤ r → Nat.Coprime (padicValNat 2 n) (2^padicValNat 2 n+1)) ∧
      (r = 4 →
        (¬ 3967 ∣ n → ∃ p : ℕ, p.Prime ∧ 2735 ≤ p ∧ p ≠ 65537 ∧ S = {p,65537} ∧
          (p%3=1 → p ≤ 30862) ∧ (p%3≠1 → p ≤ 15433)) ∧
        (let e := n.factorization 65537
         let A := (65537^e+1)/2
         (∀ p : ℕ, p.Prime → p ∣ A → n.factorization p = 1 ∧ 49152 ∣ p-1) ∧
           Squarefree A ∧ A ∣ n ∧ Nat.Coprime A (n/A) ∧ Nat.Coprime A e ∧
           Nat.Coprime A (2^padicValNat 2 n+1) ∧ 65537^e*A ∣ n ∧
           65537^8192*((65537^8192+1)/2) ≤ n))) := by
      intro card
      have low := fun (p : ℕ) (hp : p ∈ S) => (hs p hp).1
      have positive := (by decide : 0 < 20).trans_le hm
      refine ⟨fun r4 => ExponentDescent.four_avoids_65537 h hS low h5 h16 positive r4 card hY, ?_,
        fun hi => ExponentDescent.seed_coprime h hS low h5 h16 positive hi card hY, ?_⟩
      · intro six
        have three := FermatSix.at_least_three h hS low h5 h19 h16 positive six hY
        exact (by decide : ¬ (3 : ℕ) ≤ 2) (three.trans card)
      · intro r4
        have no103 : ¬ 103 ∣ n := fun hit =>
          (by decide : ¬ (103 = 2 ∨ 103 = 3 ∨ 103 = 5 ∨ 103 = 7 ∨ 103 = 19 ∨ 103 = 31))
            (hsmall 103 (by norm_num) hit (by decide))
        exact ⟨fun h3967 => TwoKernelWeight.second_prime h hS hs ha h3 h5 h7 h19 h16 h31 hsmall h607 h223 h3967 hm hY r4 card,
          FermatOddPart.two_repeated_case h hS (adm_ge_2100 hNS ha) h5 h19 no103 h16 positive r4
            (hAll S subset_rfl hNS ha).2 hY card⟩
    have oddpart := hG z r n h hsq S hS hs ha h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hY hcard hzm least hlow cap rfl fermat_ne fermat_sub feven rem
      (fun r12 => FermatPacking.twelve_count h hS (fun p hp => (hs p hp).1) h5 h16
        ((by decide : 0 < 20).trans_le hm) r12 hY) four sparse
    have ri : r ∈ Finset.range (R+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
    exact (oddpart.trans (Finset.le_sup (f := G z) ri)).trans
      (Finset.le_sup (f := fun j => (Finset.range (R+1)).sup (G j)) idx)
  apply le_trans _ (le_max_right ..)
  calc a = (a / 2^r) * 2^r := (Nat.div_mul_cancel pow_padicValNat_dvd).symm
       _ ≤ C * 2^R := Nat.mul_le_mul hc (pow_le_pow_right₀ (by norm_num) hr)
       _ = 2^R * C := Nat.mul_comm ..

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2
