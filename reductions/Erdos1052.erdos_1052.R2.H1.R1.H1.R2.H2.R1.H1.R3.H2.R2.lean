import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R3
import Mathlib

/-!
# Exact p-adic heights above the Fermat divisor

Write a for the exponent of 2 in n, s for the exponent of 2 in a, b = 2^(2^s) and F = b+1.
Suppose p divides F and the odd part of a contains p^j > 3. For x = b^(p^(j-1)), the
normalized quotient U = (x^p+1)/(p(x+1)) has the form 1+(x+1)t with p not dividing t.
Consequently the layer contains a prime r dividing n whose multiplicative order for −b
is exactly p^j and whose multiplicity satisfies

    j ≤ v_p(r−1),     v_p(r−1) + v_p(v_r(U)) ≤ v_p(F) + j−1.

When p occurs once in F, the height v_p(r−1) equals j. Distinct levels give distinct
primes of n, and none of their powers can return p through r^h+1. The theorem
`height_count` bounds the number of required levels by the number of available primes.
The exceptional first level for p = 3 has normalized quotient 1 when b = 2.

When p² divides F, p is a base-two Wieferich prime larger than 1,048,576. The latter
bound is a finite modular calculation valid for all Fermat indices. H1 asks for a bound
on the exact p-parts of r−1 in the first case. H2 asks for a bound on the primitive
orders in the square-divisor case. Both are necessary for the parent bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R3_H2_R2

open Finset

private theorem taylor (z : ℤ) (k : ℕ) : ∃ b : ℤ,
    (1+z)^k = 1+k*z+(k.choose 2 : ℤ)*z^2+(k.choose 3 : ℤ)*z^3+z^4*b := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨b, eq⟩ := ih
    refine ⟨b*(1+z)+k.choose 3,?_⟩
    rw [pow_succ, eq, Nat.choose_succ_succ k 1, Nat.choose_succ_succ k 2, Nat.choose_one_right]
    push_cast
    ring

/-- The normalized layer is 1+(x+1)t with t prime to p. -/
theorem normalized {p x : ℕ} (prime : p.Prime) (odd : Odd p) (dv : p ∣ x+1)
    (good : 5 ≤ p ∨ p = 3 ∧ 9 ∣ x+1) :
    ∃ t : ℕ, ¬p ∣ t ∧ x^p+1 = p*(x+1)*(1+(x+1)*t) := by
  let Y : ℤ := (x : ℤ)+1
  obtain ⟨w, hw⟩ := dv
  have yw : Y = (p : ℤ)*w := by dsimp [Y]; exact_mod_cast hw
  have py : (p : ℤ) ∣ Y := ⟨_, yw⟩
  have aux : ∃ z : ℤ, ¬(p : ℤ) ∣ z ∧ (x : ℤ)^p+1 = p*Y*(1+Y*z) := by
    rcases good with big|⟨rfl, nine⟩
    · obtain ⟨h, hh⟩ := odd
      have ch2 : p.choose 2 = p*h := by
        rw [Nat.choose_two_right, show p-1 = h*2 by omega,←mul_assoc, Nat.mul_div_cancel _ (by decide)]
      obtain ⟨g, cg⟩ := prime.dvd_choose_self (k:=3) (by decide) (by omega)
      obtain ⟨b, exp⟩ := taylor (-Y) p
      rw [show (1 : ℤ)+ -Y = -(x : ℤ) by dsimp [Y]; ring,
        (show Odd p from ⟨h, hh⟩).neg_pow, ch2, cg] at exp
      push_cast at exp
      refine ⟨-(h : ℤ)+Y*((g : ℤ)-w*b),?_,?_⟩
      · intro hz
        have dy := dvd_mul_of_dvd_left py ((g : ℤ)-w*b)
        have diff : Y*((g : ℤ)-w*b) - (-(h : ℤ)+Y*((g : ℤ)-w*b)) = h := by ring
        have d : (p : ℤ) ∣ (h : ℤ) := diff ▸ dvd_sub dy hz
        have d' : p ∣ h := by exact_mod_cast d
        have le := Nat.le_of_dvd (by omega : 0<h) d'
        omega
      · linear_combination -exp + Y^3*b*(yw.symm)
    · obtain ⟨u, hu⟩ := nine
      have uy : Y = 9*(u : ℤ) := by dsimp [Y]; exact_mod_cast hu
      refine ⟨3*(u : ℤ)-1, by omega,?_⟩
      have xx : (x : ℤ) = Y-1 := by dsimp [Y]; ring
      rw [xx, uy]
      ring
  obtain ⟨z, no, eq⟩ := aux
  have yp : 1 ≤ Y := by dsimp [Y]; omega
  have pp : 0<(p : ℤ) := by exact_mod_cast prime.pos
  have zp : 0 ≤ z := by
    by_contra! neg
    have prod := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (show 0 ≤ Y by omega)
    have term := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (p : ℤ)*Y by positivity)
      (show 1+Y*z ≤ 0 by linarith)
    have powNonneg : 0 ≤ (x : ℤ)^p := by positivity
    linarith
  refine ⟨z.toNat,?_,?_⟩
  · intro divides
    apply no
    have d : (p : ℤ) ∣ (z.toNat : ℤ) := by exact_mod_cast divides
    simpa [Int.toNat_of_nonneg zp] using d
  · have cast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg zp
    exact_mod_cast (show (x : ℤ)^p+1 = p*((x:ℤ)+1)*(1+((x:ℤ)+1)*(z.toNat:ℤ)) by rw [cast]; exact eq)

private theorem nontrivial_component {p U v : ℕ} (prime : p.Prime) (pos : 1 < U)
    (val : (U-1).factorization p = v) :
    ∃ r ∈ U.primeFactors, ¬ (1 ≡ r^(U.factorization r) [MOD p^(v+1)]) := by
  by_contra! h
  have prod := Nat.ModEq.prod_one (fun r (hr : r ∈ U.primeFactors) => (h r hr).symm)
  rw [←Nat.prod_primeFactors_pow_factorization (by omega : U ≠ 0)] at prod
  have high := (prime.pow_dvd_iff_le_factorization (by omega : U-1 ≠ 0)).mp prod.symm.dvd'
  omega

/-- A primitive prime in the new layer has a bounded valuation of r-1, including the
contribution of its multiplicity in the layer. -/
theorem witness {b p k : ℕ} (base : 2 ≤ b) (prime : p.Prime) (odd : Odd p)
    (root : p ∣ b+1) (regular : 5 ≤ p ∨ 0 < k) :
    ∃ U r : ℕ, b^(p^(k+1))+1 = p*(b^(p^k)+1)*U ∧ r ∈ U.primeFactors ∧
      orderOf (-(b : ZMod r)) = p^(k+1) ∧
      k+1 ≤ (r-1).factorization p ∧
      (r-1).factorization p + (U.factorization r).factorization p ≤ (b+1).factorization p + k := by
  let : Fact p.Prime := ⟨prime⟩
  let x := b^(p^k)
  have nd : ¬p ∣ b := fun h => prime.not_dvd_one ((Nat.dvd_add_right h).mp root)
  have oddPower : Odd (p^k) := odd.pow
  have rootX : p ∣ x+1 := root.trans (by simpa [x] using oddPower.nat_add_dvd_pow_add_pow b 1)
  have level : (x+1).factorization p = (b+1).factorization p + k := by
    have eq := padicValNat.pow_add_pow (p:=p) (x:=b) (y:=1) odd root nd oddPower
    rw [one_pow,←Nat.factorization_def _ prime,←Nat.factorization_def _ prime,
      ←Nat.factorization_def _ prime, Nat.factorization_pow_self prime] at eq
    exact eq
  have good : 5 ≤ p ∨ p = 3 ∧ 9 ∣ x+1 := by
    rcases regular with h|h
    · exact Or.inl h
    by_cases large : 5 ≤ p
    · exact Or.inl large
    have eq : p = 3 := by have l := prime.two_le; obtain ⟨m, hm⟩ := odd; omega
    have positive := prime.factorization_pos_of_dvd (by positivity : b+1 ≠ 0) root
    have high : p^2 ∣ x+1 := (prime.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
    rw [eq, show (3 : ℕ)^2 = 9 by decide] at high
    exact Or.inr ⟨eq, high⟩
  obtain ⟨t, unit, layer⟩ := normalized prime odd rootX good
  let U := 1+(x+1)*t
  have tp : 0<t := Nat.pos_of_ne_zero (fun h => unit (h ▸ dvd_zero p))
  have bigU : 1<U := by
    change 1 < 1+(x+1)*t
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos x) tp)
  have value : (U-1).factorization p = (b+1).factorization p+k := by
    rw [show U-1 = (x+1)*t by dsimp [U]; omega, Nat.factorization_mul (by positivity) tp.ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd unit, add_zero, level]
  obtain ⟨r, mem, notOne⟩ := nontrivial_component prime bigU value
  have rp := Nat.prime_of_mem_primeFactors mem
  let : Fact r.Prime := ⟨rp⟩
  have rd := Nat.dvd_of_mem_primeFactors mem
  have old : ¬r ∣ x+1 := by
    intro h
    exact rp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_left h t)).mp rd)
  have changed : r ∣ x^p+1 := rd.trans (by rw [layer]; exact dvd_mul_left _ _)
  have orderCriterion (m : ℕ) (om : Odd m) : r ∣ b^m+1 ↔ (-(b : ZMod r))^m = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, om.neg_pow]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  have highPow : b^(p^(k+1)) = x^p := by rw [pow_succ, pow_mul]
  have full := (orderCriterion (p^(k+1)) odd.pow).mp (highPow.symm ▸ changed)
  have earlier := (orderCriterion (p^k) oddPower).not.mp old
  have ord := orderOf_eq_prime_pow earlier full
  have nz : -(b : ZMod r) ≠ 0 := by
    intro eq
    rw [eq, zero_pow (pow_ne_zero _ prime.ne_zero)] at full
    exact zero_ne_one full
  have stride : p^(k+1) ∣ r-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one nz
  have r1 : 0<r-1 := by have h := rp.one_lt; omega
  have lower := (prime.pow_dvd_iff_le_factorization r1.ne').mp stride
  have pd := (dvd_pow_self p (Nat.succ_ne_zero k)).trans stride
  have notR : ¬p ∣ r := by
    intro h
    have h1 := Nat.dvd_sub h pd
    rw [show r-(r-1) = 1 by omega] at h1
    exact prime.not_dvd_one h1
  have multiplicity := rp.factorization_pos_of_dvd (by omega : U ≠ 0) rd
  have lte := padicValNat.pow_sub_pow (p:=p) (x:=r) (y:=1) odd rp.one_lt pd notR multiplicity.ne'
  rw [one_pow,←Nat.factorization_def _ prime,←Nat.factorization_def _ prime,←Nat.factorization_def _ prime] at lte
  refine ⟨U, r, by rw [highPow]; exact layer, mem, ord, lower,?_⟩
  by_contra! excess
  apply notOne
  have high := Nat.one_lt_pow (n:=U.factorization r) multiplicity.ne' rp.one_lt
  apply (Nat.modEq_iff_dvd' high.le).mpr
  exact (prime.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)

open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)

private theorem seed_dvd {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (ha : 0 < n.factorization 2) :
    2^(n.factorization 2)+1 ∣ n := by
  have two : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have balance := (sum_udiv_eq_prod perfect.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect perfect).2
  have divides := Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) two
  rw [balance, Nat.add_comm 1] at divides
  exact (Nat.coprime_two_right.mpr ((even_two.pow_of_ne_zero ha.ne').add_odd odd_one)).dvd_of_dvd_mul_left divides

/-- At every nonexceptional prime-power level dividing the odd part of the binary exponent, the
valuation witness is a prime of n. It cannot return p through any of its own successor powers. -/
theorem narrow_witness {n p k : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (ha : 0 < n.factorization 2)
    (prime : p.Prime) (root : p ∣ 2^(2^(n.factorization 2).factorization 2)+1)
    (index : p^(k+1) ∣ ordCompl[2] (n.factorization 2)) (large : 3 < p^(k+1)) :
    let b := 2^(2^(n.factorization 2).factorization 2)
    ∃ U r : ℕ, b^(p^(k+1))+1 = p*(b^(p^k)+1)*U ∧ r ∈ U.primeFactors ∧ r ∈ n.primeFactors ∧
      orderOf (-(b : ZMod r)) = p^(k+1) ∧ k+1 ≤ (r-1).factorization p ∧
      (r-1).factorization p + (U.factorization r).factorization p ≤ (b+1).factorization p + k ∧
      (∀ h : ℕ, ¬p ∣ r^h+1) := by
  let a := n.factorization 2
  let u := ordCompl[2] a
  let b := 2^(2^a.factorization 2)
  have base : 2 ≤ b := Nat.le_self_pow (by positivity) 2
  have oddF : Odd (b+1) := (even_two.pow_of_ne_zero (by positivity)).add_odd odd_one
  have odd := oddF.of_dvd_nat root
  have good : 5 ≤ p ∨ 0<k := by
    by_cases h : k = 0
    · subst k; rw [zero_add, pow_one] at large
      obtain ⟨l, hl⟩ := odd
      exact Or.inl (by omega)
    · exact Or.inr (Nat.pos_of_ne_zero h)
  obtain ⟨U, r, layer, mem, ord, lower, upper⟩ := witness base prime odd root good
  have ru := Nat.dvd_of_mem_primeFactors mem
  have rp := Nat.prime_of_mem_primeFactors mem
  have seedPart := ru.trans (show U ∣ b^(p^(k+1))+1 by rw [layer]; exact dvd_mul_left _ _)
  have oddU : Odd u := Nat.not_even_iff_odd.mp fun e => Nat.not_dvd_ordCompl Nat.prime_two ha.ne' e.two_dvd
  obtain ⟨v, hv⟩ := index
  change u = p^(k+1)*v at hv
  have ov : Odd v := (Nat.odd_mul.mp (hv ▸ oddU)).2
  have all : (b^(p^(k+1)))^v = 2^a := by
    dsimp [b]
    rw [←pow_mul,←pow_mul,←hv]
    exact congrArg (fun d : ℕ => 2^d) (Nat.ordProj_mul_ordCompl_eq_self a 2)
  have step : b^(p^(k+1))+1 ∣ 2^a+1 := by
    have e := ov.nat_add_dvd_pow_add_pow (b^(p^(k+1))) 1
    simpa only [all, one_pow] using e
  have rn := Nat.mem_primeFactors.mpr ⟨rp, seedPart.trans (step.trans (seed_dvd perfect ha)),perfect.2.ne'⟩
  have r1 : 0<r-1 := by have := rp.one_lt; omega
  have rd := (dvd_pow_self p (Nat.succ_ne_zero k)).trans ((prime.pow_dvd_iff_le_factorization r1.ne').mpr lower)
  have one := (Nat.modEq_iff_dvd' (show 1 ≤ r by have := rp.two_le; omega)).mpr rd
  refine ⟨U, r, layer, mem, rn, ord, lower, upper,?_⟩
  intro h div
  have mod := (one.pow h).add_right 1
  have bad := (mod.dvd_iff (dvd_refl p)).mpr div
  have impossible : p ∣ 2 := by simpa using bad
  have eq := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp impossible
  exact odd.not_two_dvd_nat (eq ▸ dvd_rfl)

/-- For a simple Fermat divisor, all eligible p-adic heights occur among prime divisors of n.
Only p = 3 can lose its first level. -/
theorem height_count {n p : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (ha : 0 < n.factorization 2)
    (prime : p.Prime) (once : (2^(2^(n.factorization 2).factorization 2)+1).factorization p = 1) :
    (ordCompl[2] (n.factorization 2)).factorization p ≤
      (n.primeFactors.filter (fun r => p ∣ r-1)).card + (if p = 3 then 1 else 0) := by
  let a := n.factorization 2
  let F := 2^(2^a.factorization 2)+1
  let u := ordCompl[2] a
  let K := u.factorization p
  let L := if p = 3 then 2 else 1
  let S := n.primeFactors.filter (fun r => p ∣ r-1)
  have root : p ∣ F := Nat.dvd_of_factorization_pos (p:=p) (n:=F) (by change F.factorization p = 1 at once; omega)
  have oddF : Odd F := (even_two.pow_of_ne_zero (by positivity)).add_odd odd_one
  have odd := oddF.of_dvd_nat root
  have unz : u ≠ 0 := (Nat.ordCompl_pos 2 ha.ne').ne'
  have sub : Icc L K ⊆ S.image (fun r => (r-1).factorization p) := by
    intro j hj
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hj
    have pos : 0<j := by dsimp [L] at lo; split at lo <;> omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have big : 3<p^(k+1) := by
      by_cases three : p = 3
      · have bound : 2 ≤ k+1 := by simpa [L, three] using lo
        have pw := Nat.pow_le_pow_right prime.pos bound
        rw [three] at pw ⊢
        omega
      · have p3 : 3<p := by have := prime.two_le; obtain ⟨x, hx⟩ := odd; omega
        exact p3.trans_le (Nat.le_self_pow (Nat.succ_ne_zero k) p)
    have idx := (prime.pow_dvd_iff_le_factorization unz).mpr hi
    obtain ⟨U, r, _, _, nr, _, lower, total, _⟩ := narrow_witness perfect ha prime root idx big
    rw [once] at total
    have eq : (r-1).factorization p = k+1 := by omega
    exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨nr, Nat.dvd_of_factorization_pos (by omega)⟩,eq⟩
  have le := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Nat.card_Icc] at le
  change K ≤ S.card + (if p = 3 then 1 else 0)
  by_cases three : p = 3 <;> simp [L, three] at le ⊢ <;> omega

theorem fermat_stride {p s : ℕ} (prime : p.Prime) (dv : p ∣ 2^(2^s)+1) : 2^(s+1) ∣ p-1 := by
  have no2 : p ≠ 2 := by
    rintro rfl
    have even := dvd_pow_self 2 (pow_ne_zero s (by decide : (2 : ℕ) ≠ 0))
    exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right even).mp dv)
  let : Fact p.Prime := ⟨prime⟩
  let : Fact (2 < p) := ⟨by have := prime.two_le; omega⟩
  have neg : (2 : ZMod p)^(2^s) = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    push_cast at z
    linear_combination z
  have full : (2 : ZMod p)^(2^(s+1)) = 1 := by rw [pow_succ, pow_mul, neg, neg_one_sq]
  have ord := orderOf_eq_prime_pow (p:=2) (by rw [neg]; exact ZMod.neg_one_ne_one) full
  have nz : (2 : ZMod p) ≠ 0 := by
    intro eq
    exact no2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast eq)))
  exact ord ▸ ZMod.orderOf_dvd_card_sub_one nz

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3500000 in
/-- A square divisor from a prime at most 2^20 is impossible in every Fermat number. -/
theorem small_square {p s : ℕ} (prime : p.Prime) (sq : p^2 ∣ 2^(2^s)+1) : 1048576 < p := by
  have dv := (dvd_pow_self p (by decide : 2 ≠ 0)).trans sq
  by_contra! small
  by_cases low : s < 5
  · have basic : ∀ t : Fin 5, Nat.Prime (2^(2^t.val)+1) := by
      intro t; fin_cases t <;> norm_num
    have fp := basic ⟨s, low⟩
    have eq := (Nat.prime_dvd_prime_iff_eq prime fp).mp dv
    have le := Nat.le_of_dvd fp.pos sq
    change p = 2^(2^s)+1 at eq
    rw [←eq] at le
    nlinarith [prime.two_le]
  have stride := fermat_stride prime dv
  have upper := Nat.le_of_dvd (show 0<p-1 by have := prime.two_le; omega) stride
  have limit : s+1 ≤ 20 := by
    by_contra! bad
    have large := Nat.pow_le_pow_right (by decide : 0<2) (show 20 ≤ s+1 by omega)
    omega
  have step : 64 ∣ p-1 := (pow_dvd_pow 2 (show 6 ≤ s+1 by omega)).trans stride
  obtain ⟨h, eh⟩ := step
  have pp := prime.two_le
  have repr : p = 64*h+1 := by omega
  have start : (2 : ZMod (p^2))^(2^s) = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr sq
    push_cast at z
    linear_combination z
  have mid : (2 : ZMod (p^2))^(2^(s+1)) = 1 := by rw [pow_succ (2 : ℕ) s, pow_mul, start, neg_one_sq]
  obtain ⟨u, hu⟩ := pow_dvd_pow 2 limit
  have full : (2 : ZMod (p^2))^(2^20) = 1 := by rw [hu, pow_mul, mid, one_pow]
  have fromCast (v : ℕ) (hv : (2 : ZMod (p^2))^v = 1) : 2^v%(p^2) = 1%(p^2) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by push_cast; exact hv)
  have equal := fromCast _ full
  have squareLarge : 1 < p^2 := by nlinarith
  rw [Nat.mod_eq_of_lt (a:=1) squareLarge] at equal
  let squaring (m s : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) (2%m) (fun _ v => v^2%m) s
  have correct (m s : ℕ) : squaring m s = 2^(2^s)%m := by
    induction s with
    | zero => simp [squaring]
    | succ s ih =>
      change (squaring m s)^2%m = 2^(2^(s+1))%m
      rw [ih, pow_succ (2 : ℕ) s, pow_mul]
      exact (Nat.pow_mod _ _ _).symm
  have scan : ∀ i j : Fin 128,
      let candidate := 64*(128*i.val+j.val+1)+1
      squaring (candidate^2) 20 ≠ 1 := by decide
  have top : (h-1)/128 < 128 := by omega
  let i : Fin 128 := ⟨(h-1)/128, top⟩
  let j : Fin 128 := ⟨(h-1)%128, Nat.mod_lt _ (by decide)⟩
  have key : 64*(128*i.val+j.val+1)+1 = p := by dsimp [i, j]; omega
  have no := scan i j
  change squaring ((64*(128*i.val+j.val+1)+1)^2) 20 ≠ 1 at no
  rw [key, correct] at no
  exact no equal

theorem wieferich {p s : ℕ} (prime : p.Prime) (sq : p^2 ∣ 2^(2^s)+1) :
    2^(p-1) ≡ 1 [MOD p^2] := by
  obtain ⟨v, hv⟩ := fermat_stride prime ((dvd_pow_self p (by decide : 2 ≠ 0)).trans sq)
  have neg : (2 : ZMod (p^2))^(2^s) = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr sq
    push_cast at z
    linear_combination z
  have mid : (2 : ZMod (p^2))^(2^(s+1)) = 1 := by
    rw [pow_succ (2 : ℕ) s, pow_mul, neg, neg_one_sq]
  apply (ZMod.natCast_eq_natCast_iff _ 1 _).mp
  push_cast
  rw [hv, pow_mul, mid, one_pow]

/-- For p occurring once in the Fermat number, a primitive prime of exact height k+1
and with multiplicity prime to p must occur in the layer. Bound the p-part of r-1. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let a := n.factorization 2
    let u := ordCompl[2] a
    let b := 2^(2^a.factorization 2)
    4 ≤ S.card → R.Nonempty → 12 ≤ a → 1 < u →
    ∀ p ∈ c.primeFactors, p ∣ b+1 → ∀ k U r : ℕ,
    k+1 ≤ c.factorization p → k+1 ≤ u.factorization p → 3 < p^(k+1) →
    b^(p^(k+1))+1 = p*(b^(p^k)+1)*U →
    r ∈ U.primeFactors → r ∈ n.primeFactors → orderOf (-(b : ZMod r)) = p^(k+1) →
    (∀ h : ℕ, ¬p ∣ r^h+1) →
    (b+1).factorization p = 1 → (r-1).factorization p = k+1 →
    ¬p ∣ U.factorization r → p^((r-1).factorization p) ≤ B

/-- For a repeated Fermat divisor p, only large base-two Wieferich primes with a
bounded excess in the height of r-1 need be considered. Bound the indicated order. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let a := n.factorization 2
    let u := ordCompl[2] a
    let b := 2^(2^a.factorization 2)
    4 ≤ S.card → R.Nonempty → 12 ≤ a → 1 < u →
    ∀ p ∈ c.primeFactors, p ∣ b+1 → ∀ k U r : ℕ,
    k+1 ≤ c.factorization p → k+1 ≤ u.factorization p → 3 < p^(k+1) →
    b^(p^(k+1))+1 = p*(b^(p^k)+1)*U →
    r ∈ U.primeFactors → r ∈ n.primeFactors → orderOf (-(b : ZMod r)) = p^(k+1) →
    (∀ h : ℕ, ¬p ∣ r^h+1) →
    p^2 ∣ b+1 → 1048576 < p → 2^(p-1) ≡ 1 [MOD p^2] →
    k+1 ≤ (r-1).factorization p →
    (r-1).factorization p + (U.factorization r).factorization p ≤ (b+1).factorization p + k →
    orderOf (-(b : ZMod r)) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R3.H2 := by
  rintro ⟨A, ordinary⟩ ⟨B, repeated⟩
  let M := max 3 (max A B)
  refine ⟨M.factorial,?_⟩
  intro n perfect S R c a F hs hr ha hu
  let u := ordCompl[2] a
  let b := 2^(2^a.factorization 2)
  have cap (p : ℕ) (pm : p ∈ c.primeFactors) (pf : p ∣ F) (k : ℕ)
      (jc : k+1 ≤ c.factorization p) (ju : k+1 ≤ u.factorization p) (big : 3 < p^(k+1)) :
      p^(k+1) ≤ M := by
    have pr := Nat.prime_of_mem_primeFactors pm
    have idx := (pr.pow_dvd_iff_le_factorization (by omega : u ≠ 0)).mpr ju
    obtain ⟨U, r, layer, ur, nr, ord, lower, total, noReturn⟩ := narrow_witness perfect (by omega) pr pf idx big
    have positive := pr.factorization_pos_of_dvd (show F ≠ 0 by dsimp [F]; positivity) pf
    change (r-1).factorization p + (U.factorization r).factorization p ≤ F.factorization p+k at total
    by_cases once : F.factorization p = 1
    · have exactHeight : (r-1).factorization p = k+1 := by omega
      have no : ¬p ∣ U.factorization r := by
        intro d
        have pos := (Nat.mem_primeFactors.mp ur).1.factorization_pos_of_dvd
          (Nat.mem_primeFactors.mp ur).2.2 (Nat.dvd_of_mem_primeFactors ur)
        have bad := pr.factorization_pos_of_dvd pos.ne' d
        omega
      have result := ordinary n perfect hs hr ha hu p pm pf k U r jc ju big layer ur nr ord noReturn once exactHeight no
      rw [exactHeight] at result
      exact result.trans ((le_max_left A B).trans (le_max_right ..))
    · have sq := (pr.pow_dvd_iff_le_factorization (show F ≠ 0 by dsimp [F]; positivity)).mpr (show 2 ≤ F.factorization p by omega)
      have result := repeated n perfect hs hr ha hu p pm pf k U r jc ju big layer ur nr ord noReturn sq
        (small_square pr sq) (wieferich pr sq) lower total
      rw [ord] at result
      exact result.trans ((le_max_right A B).trans (le_max_right ..))
  apply Nat.le_of_dvd (Nat.factorial_pos M)
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq ne
    have pp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have qp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    exact Nat.coprime_iff_isRelPrime.mp ((((Nat.coprime_primes pp qp).mpr ne).pow_left _).pow_right _)
  · intro p hp
    obtain ⟨pm, pf⟩ := Finset.mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors pm
    apply Nat.dvd_factorial (pow_pos pr.pos _)
    change p ^ min (c.factorization p) (u.factorization p) ≤ M
    cases eq : min (c.factorization p) (u.factorization p) with
    | zero => simp [M]
    | succ k =>
      by_cases small : p^(k+1) ≤ 3
      · exact small.trans (le_max_left ..)
      · exact cap p pm pf k (eq ▸ min_le_left ..) (eq ▸ min_le_right ..) (by omega)

/-- The corresponding prime-power component is bounded by the product in the parent step. -/
theorem part_le {c u F p k : ℕ} (pm : p ∈ c.primeFactors) (pf : p ∣ F)
    (jc : k+1 ≤ c.factorization p) (ju : k+1 ≤ u.factorization p) :
    p^(k+1) ≤ ∏ r ∈ c.primeFactors.filter (fun r => r ∣ F), r ^ min (c.factorization r) (u.factorization r) := by
  have pr := Nat.prime_of_mem_primeFactors pm
  have m : p ∈ c.primeFactors.filter (fun r => r ∣ F) := Finset.mem_filter.mpr ⟨pm, pf⟩
  have d := Finset.dvd_prod_of_mem (fun r => r^min (c.factorization r) (u.factorization r)) m
  have pos := Finset.prod_pos (s := c.primeFactors.filter (fun r => r ∣ F))
    (f := fun r => r ^ min (c.factorization r) (u.factorization r))
    (fun r hr => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos _)
  exact (Nat.pow_le_pow_right pr.pos (le_min jc ju)).trans (Nat.le_of_dvd pos d)

theorem converse (h : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R3.H2) : H1 ∧ H2 := by
  obtain ⟨A, bound⟩ := h
  constructor <;> refine ⟨A,?_⟩ <;>
    intro n perfect S R c a u b hs hr ha hu p pm pf k U r jc ju big layer ur nr ord noReturn
  · intro once exactHeight no
    rw [exactHeight]
    exact (part_le pm pf jc ju).trans (bound n perfect hs hr ha hu)
  · intro sq high congr lower total
    rw [ord]
    exact (part_le pm pf jc ju).trans (bound n perfect hs hr ha hu)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R3_H2_R2
