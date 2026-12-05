import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar

/-!
The source of a marked even multiplicity is constrained by the unitary product.
The binary component supplies none of the four primes. If 65537 alone supplies
one, its signed period and the lifting-the-exponent identity give the exact
valuation. At either receiving prime that is two modulo three, each lifting
layer uses another repeated prime. This bounds the marked exponent by 42
and leaves eight and nine possibilities after the small-prime exclusions.
In these finite cases the marked component and its simple-prime descendants,
at all depths together, account for at most 1001 large simple primes.

The saturation at three, the layer-counting lemma, and the 44-prime estimate
are from the merged sibling reduction on the high-exponent 65537 branch
(PR 54926, @yuka30240). The three Lucas certificates are from the common ancestor
in PR 44141 by @Pixelstorm44. The finiteness input for fixed support size is Subbarao--Warren,
as formalized in the first reduction of Erdős 1052.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R1_H2_R1

lemma not_binary_of_residue {p a d : ℕ} (p2 : 2<p) (ha : a%32=16)
    (w : (2:ZMod p)^(32*d) = -1) : ¬p ∣ 2^a+1 := by
  intro dvd
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  push_cast at zero
  have neg : (2:ZMod p)^a = -1 := by linear_combination zero
  obtain ⟨b, eq⟩ : ∃ b : ℕ, a=32*b+16 := ⟨a/32,by omega⟩
  have odd : Odd (2*b+1) := ⟨b,by omega⟩
  have two : ((2:ZMod p)^a)^2=1 := by rw [neg]; norm_num
  have bad : (-1:ZMod p)=1 := calc
    -1 = ((2:ZMod p)^(32*d))^(2*b+1) := by rw [w,odd.neg_one_pow]
    _ = (((2:ZMod p)^a)^2)^d := by
      rw [←pow_mul,←pow_mul,←pow_mul,eq]
      congr 1
      ring
    _ = 1 := by rw [two,one_pow]
  have impossible : (2:ZMod p)=0 := by linear_combination -bad
  have := (ZMod.natCast_eq_zero_iff 2 p).mp impossible
  exact (by omega : ¬p≤2) (Nat.le_of_dvd (by decide) this)

theorem listed_not_binary {p a : ℕ} (hP : p ∈ ({341114881,170557441,730882049,4513793}:Finset ℕ))
    (ha : a%32=16) : ¬p ∣ 2^a+1 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact not_binary_of_residue (d:=532992) (by decide) ha (by reduce_mod_char)
  · exact not_binary_of_residue (d:=1332480) (by decide) ha (by reduce_mod_char)
  · exact not_binary_of_residue (d:=356876) (by decide) ha (by reduce_mod_char)
  · exact not_binary_of_residue (d:=35264) (by decide) ha (by reduce_mod_char)

/-- Valuations of all odd and binary components add to the multiplicity of
an odd prime in a unitary perfect number. -/
lemma balance {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (p2 : p≠2) :
    (∑ q∈n.primeFactors, (1+q^n.factorization q).factorization p)=n.factorization p := by
  have eq := congrArg (fun x : ℕ => x.factorization p)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  have nd : ¬p∣2 := fun d => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)
  simpa only [Nat.factorization_prod_apply (show ∀ q∈n.primeFactors, 1+q^n.factorization q ≠ 0 by
      intro q h; positivity),Nat.factorization_mul (by decide : 2≠0) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nd,zero_add] using eq

/-- Of the four specified primes, 170557441 cannot occur even once in the
65537-component at the allowed exponents. -/
lemma other_fermat_exclusion {e : ℕ} (low : ¬8192∣e) : ¬170557441∣65537^e+1 := by
  intro hd
  let x := (65537:ZMod 170557441)^5205
  have xord : orderOf x=2^(14+1) := by
    apply orderOf_eq_prime_pow (p:=2) (n:=14)
    · change ((65537:ZMod 170557441)^5205)^(2^14)≠1
      reduce_mod_char
      decide
    · change ((65537:ZMod 170557441)^5205)^(2^(14+1))=1
      reduce_mod_char
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at zero
  have neg : (65537:ZMod 170557441)^e = -1 := by linear_combination zero
  have works : x^(2*e)=1 := calc
    x^(2*e) = (((65537:ZMod 170557441)^e)^2)^5205 := by
      dsimp only [x]
      rw [←pow_mul,←pow_mul,←pow_mul]
      congr 1
      ring
    _ = 1 := by rw [neg]; norm_num
  have div := orderOf_dvd_of_pow_eq_one works
  rw [xord,show (2:ℕ)^(14+1)=32768 by decide] at div
  omega

/-- At a simple root of `F^k+1` with `k` a power of two, the excess
valuation comes from the odd multiplier of the exponent. -/
lemma signed_lift {F p e j : ℕ} (hp : p.Prime) (p2 : 2 < p)
    (base : (F : ZMod p) ^ (2^j) = -1) (simple : ¬ p^2 ∣ F^(2^j)+1)
    (hd : p ∣ F^e+1) :
    ∃ u : ℕ, Odd u ∧ e = 2^j*u ∧
      (F^e+1).factorization p = 1 + u.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  have negne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : (2:ZMod p)=0 := by linear_combination -h
    exact (not_le_of_gt p2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
  have period : orderOf (F:ZMod p)=2^(j+1) := by
    apply orderOf_eq_prime_pow (p:=2) (n:=j)
    · rwa [base]
    · rw [pow_succ 2 j, pow_mul, base]
      norm_num
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have minus : (F:ZMod p)^e = -1 := by linear_combination hz
  have per := orderOf_dvd_of_pow_eq_one (x := (F:ZMod p)) (n := e * 2)
    (by rw [pow_mul, minus]; norm_num)
  rw [period,pow_succ] at per
  obtain ⟨u, eu⟩ := Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 2) per
  have ou : Odd u := by
    rcases Nat.even_or_odd u with ⟨t,ht⟩ | ou
    · rw [eu,pow_mul,base,ht,pow_add] at minus
      have sq : ((-1:ZMod p)^t)*((-1:ZMod p)^t)=1 := by
        rw [← mul_pow]
        norm_num
      exact False.elim (negne (minus.symm.trans sq))
    · exact ou
  have db : p ∣ F^(2^j)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [base,neg_add_cancel]
  have not_base : ¬ p ∣ F^(2^j) :=
    fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp db)
  have plus_ne : F^(2^j)+1 ≠ 0 := Nat.succ_ne_zero _
  have one : (F^(2^j)+1).factorization p=1 := by
    have pos := hp.factorization_pos_of_dvd plus_ne db
    have lt := mt (hp.pow_dvd_iff_le_factorization plus_ne).mpr simple
    omega
  have val := padicValNat.pow_add_pow (hp.odd_of_ne_two (by omega)) db not_base ou
  simp only [one_pow, ←pow_mul, ←eu, ←Nat.factorization_def _ hp, one] at val
  exact ⟨u,ou,eu,val⟩

lemma simple_power {p F k : ℕ} (w : (F:ZMod (p^2))^k+1≠0) :
    ¬p^2 ∣ F^k+1 := by
  intro h
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at z
  exact w z

theorem three_lifts {p e : ℕ} (hp : p.Prime)
    (which : p=341114881 ∨ p=730882049 ∨ p=4513793)
    (hd : p ∣ 65537^e+1) :
    ∃ j u : ℕ, ((p=341114881 ∧ j=10) ∨ (p=730882049 ∧ j=11) ∨ (p=4513793 ∧ j=12)) ∧
      Odd u ∧ e=2^j*u ∧ (65537^e+1).factorization p = 1+u.factorization p := by
  rcases which with rfl | rfl | rfl
  · obtain ⟨u,h⟩ := signed_lift (F:=65537) (j:=10) hp (by decide) (by reduce_mod_char)
      (simple_power (by reduce_mod_char; decide)) hd
    exact ⟨10,u,Or.inl ⟨rfl,rfl⟩,h⟩
  · obtain ⟨u,h⟩ := signed_lift (F:=65537) (j:=11) hp (by decide) (by reduce_mod_char)
      (simple_power (by reduce_mod_char; decide)) hd
    exact ⟨11,u,Or.inr (Or.inl ⟨rfl,rfl⟩),h⟩
  · obtain ⟨u,h⟩ := signed_lift (F:=65537) (j:=12) hp (by decide) (by reduce_mod_char)
      (simple_power (by reduce_mod_char; decide)) hd
    exact ⟨12,u,Or.inr (Or.inr ⟨rfl,rfl⟩),h⟩

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (prod_one_add_mul_le)

/-- A lifting layer at a prime congruent to two modulo three contains a new
prime of the same residue class. The order computation also excludes 2 and 5. -/
theorem layer_prime {r x : ℕ} (hr : r.Prime) (hr3 : r % 3 = 2) (hrbig : 5 < r)
    (hx : x % 3 = 1) (hd : r ∣ x + 1) :
    ∃ q : ℕ, q.Prime ∧ r < q ∧ q % 3 = 2 ∧ q ∣ x ^ r + 1 ∧ ¬ q ∣ x + 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have oddr := hr.odd_of_ne_two (by omega)
  obtain ⟨t, ht⟩ := (show x + 1 ∣ x ^ r + 1 by
    simpa using oddr.nat_add_dvd_pow_add_pow x 1)
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hxr : ¬ r ∣ x := fun h => hr.not_dvd_one ((Nat.dvd_add_right h).mp hd)
  have hv := padicValNat.pow_add_pow oddr hd hxr oddr
  simp only [one_pow, ht, padicValNat.mul (Nat.succ_ne_zero x) ht0,
    padicValNat.self hr.one_lt, Nat.add_left_cancel_iff] at hv
  obtain ⟨s, hs⟩ := (dvd_iff_padicValNat_ne_zero (p := r) ht0).mpr (by omega)
  have hxpow : x ^ r % 3 = 1 := by
    simpa only [Nat.ModEq, one_pow, show 1 % 3 = 1 by decide] using (show x ≡ 1 [MOD 3] from hx).pow r
  have hs3 : s % 3 = 2 := by
    have eqn := congrArg (· % 3) ht
    change (x ^ r + 1) % 3 = ((x + 1) * t) % 3 at eqn
    rw [Nat.add_mod (x ^ r), hxpow, Nat.mul_mod (x + 1), Nat.add_mod x, hx, hs,
      Nat.mul_mod r, hr3] at eqn
    norm_num at eqn
    omega
  obtain ⟨q, hq, hqs, hq3⟩ := exists_prime_mod3 s hs3
  let : Fact q.Prime := ⟨hq⟩
  have hqr : q ≠ r := by
    rintro rfl
    have hh : q ^ 2 ∣ t := by rw [hs, pow_two]; exact Nat.mul_dvd_mul_left q hqs
    have := (padicValNat_dvd_iff_le ht0).mp hh
    omega
  have hqt : q ∣ t := hqs.trans (hs ▸ dvd_mul_left s r)
  have hqbig : q ∣ x ^ r + 1 := hqt.trans (ht ▸ dvd_mul_left t (x + 1))
  have geom : (t : ℤ) = ∑ i ∈ Finset.range r, (-(x : ℤ)) ^ i := by
    have g := geom_sum_mul (-(x : ℤ)) r
    rw [oddr.neg_pow] at g
    have eqn : (x : ℤ) ^ r + 1 = (x + 1) * t := by exact_mod_cast ht
    apply mul_right_cancel₀ (show (x : ℤ) + 1 ≠ 0 by positivity)
    linear_combination g - eqn
  have hne : -(x : ZMod q) ≠ 1 := by
    intro he
    have g := congrArg (Int.castRingHom (ZMod q)) geom
    simp [he] at g
    exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp
      ((ZMod.natCast_eq_zero_iff r q).mp (g.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hqt))))
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hqbig
  push_cast at hz
  have hpow : (-(x : ZMod q)) ^ r = 1 := by rw [oddr.neg_pow]; linear_combination -hz
  have horder : orderOf (-(x : ZMod q)) = r :=
    ((Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
      (fun h => hne (orderOf_eq_one_iff.mp h))
  have hz0 : -(x : ZMod q) ≠ 0 := by
    intro h
    simp [h, zero_pow hr.ne_zero] at hpow
  have hdiv : r ∣ q - 1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hz0
  have := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q - 1) hdiv
  refine ⟨q, hq, by omega, hq3, hqbig, ?_⟩
  intro h
  have hzero := (ZMod.natCast_eq_zero_iff _ q).mpr h
  push_cast at hzero
  exact hne (by linear_combination -hzero)

/-- The prime found at stage j+1 did not divide any previous stage. -/
theorem count_layers {b r k : ℕ} {T : Finset ℕ} (hr : r.Prime) (hr3 : r % 3 = 2)
    (hrbig : 5 < r) (hb : b % 3 = 1) (hd : r ∣ b + 1)
    (capture : ∀ q : ℕ, q.Prime → r < q → q % 3 = 2 → q ∣ b ^ (r ^ k) + 1 → q ∈ T) :
    k ≤ T.card := by
  classical
  have oddr := hr.odd_of_ne_two (by omega)
  let X (j : ℕ) := b ^ (r ^ j)
  have chain {i j : ℕ} (h : i ≤ j) : X i + 1 ∣ X j + 1 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simpa only [X, pow_add r, pow_mul, one_pow] using
      (oddr.pow (n := d)).nat_add_dvd_pow_add_pow (X i) 1
  have growing (j : ℕ) (hj : j < k) :
      (T.filter fun q => q ∣ X j + 1) ⊂ (T.filter fun q => q ∣ X (j+1) + 1) := by
    have dx : r ∣ X j + 1 := hd.trans (by simpa [X] using chain (i := 0) (Nat.zero_le j))
    have cx : X j % 3 = 1 := by
      simpa only [X, Nat.ModEq, one_pow, show 1 % 3 = 1 by decide] using (show b ≡ 1 [MOD 3] from hb).pow (r ^ j)
    obtain ⟨q, qp, qr, q3, qbig, qsmall⟩ := layer_prime hr hr3 hrbig cx dx
    have qnext : q ∣ X (j+1) + 1 := by simpa only [X, pow_succ r j, pow_mul] using qbig
    have qt := capture q qp qr q3 (qnext.trans (chain hj))
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨zt, zd⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨zt, zd.trans (chain (Nat.le_succ j))⟩
    · intro h
      have qj : q ∈ T.filter (fun z => z ∣ X j + 1) := h ▸ Finset.mem_filter.mpr ⟨qt, qnext⟩
      exact qsmall (Finset.mem_filter.mp qj).2
  have bound (j : ℕ) (hj : j ≤ k) : j ≤ (T.filter fun q => q ∣ X j + 1).card := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      exact (ih (by omega)).trans_lt (Finset.card_lt_card (growing j hj))
  exact (bound k le_rfl).trans (Finset.card_filter_le _ _)

/-- Compare the two product bounds at forty-five repeated primes. -/
theorem card_bound {S : Finset ℕ} (hl : ∀ z ∈ S, S.card + 3 ≤ z)
    (hw : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hy : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) : S.card ≤ 44 := by
  by_contra! hc
  have hc' : (45 : ℚ) ≤ S.card := by exact_mod_cast (show 45 ≤ S.card by omega)
  have hp : ∏ z ∈ S, (1 + 48 / (z : ℚ)) ≤ 2101 / 2097 := by
    refine (Finset.prod_le_prod (fun _ _ => by positivity) (fun z hz => ?_)).trans hw
    have hz' : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hl z hz
    have hpos : (0 : ℚ) < z := by linarith
    have hd : 0 < (z : ℚ) - 2 - S.card := by linarith
    rw [le_div_iff₀ hd]
    have he := div_mul_cancel₀ (48 : ℚ) (ne_of_gt hpos)
    have hnn : 0 ≤ (48 / (z : ℚ)) * (2 + S.card) := by positivity
    nlinarith only [he, hnn, hc']
  have h := prod_one_add_mul_le S (fun z => 48 / (z : ℚ)) (5 / 48)
    (by norm_num) (by norm_num) (fun _ _ => by positivity)
  have eqn (z : ℕ) : (5 / 48 : ℚ) * (48 / (z : ℚ)) = 5 / z := by ring
  simp only [eqn] at h
  linarith

private theorem component_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) : p ^ n.factorization p + 1 ∣ 2 * n := by
  rw [← prod_eq_two_mul hn, add_comm]
  exact Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hp

private theorem exponent_one {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors)
    (hsq : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have := pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have := mt (pp.pow_dvd_iff_le_factorization hn).mpr hsq
  omega

/-- The component of 5 already supplies the sole factor 3 on the right. -/
private theorem three_saturated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3 ^ 2 ∣ n) (h5 : 5 ∣ n) (hs5 : ¬ 5 ^ 2 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) (hne : p ≠ 5) :
    ¬ 3 ∣ p ^ n.factorization p + 1 := by
  intro hd
  have hm : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hn.2.ne'⟩
  have hsub : ({p, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hp
    · simpa only [Finset.mem_singleton.mp ht] using hm
  have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1 + t ^ n.factorization t) hsub
  rw [Finset.prod_pair hne, exponent_one hn.2.ne' hm hs5, pow_one, prod_eq_two_mul hn] at hprod
  have both : 3 * 3 ∣ 2 * n :=
    (Nat.mul_dvd_mul (by simpa only [Nat.add_comm] using hd : 3 ∣ 1 + p ^ n.factorization p)
      (by decide : 3 ∣ 1 + 5)).trans hprod
  exact h3 ((by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left both)

/-- In the 65537 component, each power of a supported `p=2 mod 3` in the
exponent forces a distinct repeated prime strictly larger than `p`. -/
lemma fermat_lift_count {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (sat : ∀ q ∈ n.primeFactors, q ≠ 5 → ¬3 ∣ q^n.factorization q+1)
    (fm : 65537 ∈ n.primeFactors) (hp : p.Prime) (large : 65537 < p)
    (mod3 : p%3=2) (hd : p ∣ 65537^n.factorization 65537+1) :
    (n.factorization 65537).factorization p ≤
      (S.filter fun q => p<q ∧ q%3=2 ∧ q∣65537^n.factorization 65537+1).card := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let e := n.factorization 65537
  let k := padicValNat p e
  obtain ⟨m,hm⟩ : p^k ∣ e := pow_padicValNat_dvd
  let b := 65537^m
  have eqn : b^(p^k)=65537^n.factorization 65537 := by
    rw [←pow_mul, Nat.mul_comm m, ←hm]
  have db : p ∣ b+1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [←eqn] at z
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at z ⊢
    simpa only [ZMod.pow_card_pow] using z
  have dbig : b+1 ∣ 65537^n.factorization 65537+1 := by
    rw [←eqn]
    simpa using ((hp.odd_of_ne_two (by omega)).pow (n:=k)).nat_add_dvd_pow_add_pow b 1
  have b3 : b%3=1 := by
    have nb : ¬3∣b := fun h => (by decide : ¬3∣65537) ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)
    have ns : ¬3∣b+1 := fun h => sat _ fm (by decide) (h.trans dbig)
    omega
  rw [Nat.factorization_def _ hp]
  apply count_layers (b:=b) hp mod3 (by omega) b3 db
  intro q qp pq q3 dq
  rw [eqn] at dq
  have qn := ((Nat.coprime_primes qp Nat.prime_two).mpr (by omega)).dvd_of_dvd_mul_left
    (dq.trans (component_dvd hn fm))
  have qm := Nat.mem_primeFactors.mpr ⟨qp,qn,hn.2.ne'⟩
  have sq : q^2 ∣ n := by
    by_contra ns
    have z := sat q qm (by omega)
    rw [exponent_one hn.2.ne' qm ns,pow_one] at z
    omega
  exact Finset.mem_filter.mpr ⟨(hS _).mpr ⟨qp,by omega,sq⟩,pq,q3,dq⟩

lemma budget_42 {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (sat : ∀ q ∈ n.primeFactors, q ≠ 5 → ¬3 ∣ q^n.factorization q+1)
    (fm : 65537 ∈ S) (pm : p ∈ S) (cap : S.card ≤ 44) (large : 65537<p)
    (mod3 : p%3=2) (hd : p ∣ 65537^n.factorization 65537+1) :
    (n.factorization 65537).factorization p ≤ 42 := by
  classical
  obtain ⟨hp,_,_⟩ := (hS p).mp pm
  obtain ⟨hF,_,fs⟩ := (hS 65537).mp fm
  have fn := Nat.mem_primeFactors.mpr ⟨hF,(dvd_pow_self _ (by decide : 2 ≠ 0)).trans fs,hn.2.ne'⟩
  have lifted := fermat_lift_count hn hS sat fn hp large mod3 hd
  have inside : (S.filter fun q => p<q ∧ q%3=2 ∧ q∣65537^n.factorization 65537+1)
      ⊆ (S.erase 65537).erase p := by
    intro q hq
    obtain ⟨qs,ql,_,_⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_erase.mpr ⟨by omega,qs⟩⟩
  have smaller := lifted.trans (Finset.card_le_card inside)
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by omega,pm⟩),Finset.card_erase_of_mem fm] at smaller
  omega

/-- Exclude an entire odd-multiple class when its base component has a
prime divisor forbidden by the small-prime hypothesis. -/
lemma avoid_class {n p q k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pm : p ∈ n.primeFactors)
    (small : ∀ t : ℕ, t.Prime → t ∣ n → t<2100 →
      t=2 ∨ t=3 ∨ t=5 ∨ t=7 ∨ t=19 ∨ t=31 ∨ t=223 ∨ t=607)
    (qp : q.Prime) (ql : q<2100) (off : q∉({2,3,5,7,19,31,223,607}:Finset ℕ))
    (trace : (p:ZMod q)^k = -1) : n.factorization p % (2*k) ≠ k := by
  intro rem
  let e := n.factorization p
  have eqn : e=k*(2*(e/(2*k))+1) := calc
    e = e%(2*k)+(2*k)*(e/(2*k)) := (Nat.mod_add_div _ _).symm
    _ = k*(2*(e/(2*k))+1) := by rw [show e%(2*k)=k from rem]; ring
  have odd : Odd (2*(e/(2*k))+1) := ⟨_,rfl⟩
  have dq : q ∣ p^e+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    conv_lhs => lhs; rw [eqn,pow_mul,trace,odd.neg_one_pow]
    exact neg_add_cancel 1
  have q2 : q≠2 := by rintro rfl; exact off (by decide)
  have qn := ((Nat.coprime_primes qp Nat.prime_two).mpr q2).dvd_of_dvd_mul_left
    (dq.trans (component_dvd hn pm))
  exact off (by simpa only [Finset.mem_insert,Finset.mem_singleton] using small _ qp qn ql)

set_option maxHeartbeats 1400000 in
lemma sieve_341 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pm : 341114881 ∈ n.primeFactors)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (even : Even (n.factorization 341114881)) :
    n.factorization 341114881 % 32=16 ∨ 256∣n.factorization 341114881 := by
  have h2 := avoid_class (q:=17) (k:=2) hn pm small (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  have h4 := avoid_class (q:=337) (k:=4) hn pm small (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  have h8 := avoid_class (q:=1889) (k:=8) hn pm small (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  have h32 := avoid_class (q:=193) (k:=32) hn pm small (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  have h64 := avoid_class (q:=1409) (k:=64) hn pm small (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  have h128 := avoid_class (q:=257) (k:=128) hn pm small (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  obtain ⟨v,hv⟩ := even
  have up {e k : ℕ} (dv : k∣e) (miss : e%(2*k)≠k) (pos : 0<k) : 2*k∣e := by
    obtain ⟨t,rfl⟩ := dv
    rcases Nat.even_or_odd t with ⟨a,ha⟩ | ⟨a,ha⟩
    · exact ⟨a,by rw [ha]; ring⟩
    · exfalso
      apply miss
      rw [ha,show k*(2*a+1)=k+2*k*a by ring,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have two : 2∣n.factorization 341114881 := ⟨v,by omega⟩
  have sixteen := up (up (up two h2 (by decide)) h4 (by decide)) h8 (by decide)
  by_cases rem : n.factorization 341114881 % 32=16
  · exact Or.inl rem
  · exact Or.inr (up (up (up (up sixteen rem (by decide)) h32 (by decide)) h64 (by decide)) h128 (by decide))

lemma sieve_730 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pm : 730882049 ∈ n.primeFactors)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (even : Even (n.factorization 730882049))
    (rep : 2 ≤ n.factorization 730882049) (cap : n.factorization 730882049 ≤ 42) :
    n.factorization 730882049 ∈ ({2,6,10,16,18,22,32,34}:Finset ℕ) := by
  have h4 := avoid_class (q:=73) (k:=4) hn pm small (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  have h8 := avoid_class (q:=17) (k:=8) hn pm small (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  have h14 := avoid_class (q:=29) (k:=14) hn pm small (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  have h26 := avoid_class (q:=53) (k:=26) hn pm small (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  have h30 := avoid_class (q:=241) (k:=30) hn pm small (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  have h38 := avoid_class (q:=457) (k:=38) hn pm small (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  obtain ⟨v,hv⟩ := even
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

lemma sieve_451 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pm : 4513793 ∈ n.primeFactors)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (even : Even (n.factorization 4513793))
    (rep : 2 ≤ n.factorization 4513793) (cap : n.factorization 4513793 ≤ 42) :
    n.factorization 4513793 ∈ ({4,8,12,16,20,24,28,36,40}:Finset ℕ) := by
  have h2 := avoid_class (q:=17) (k:=2) hn pm small (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  have h32 := avoid_class (q:=577) (k:=32) hn pm small (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  obtain ⟨v,hv⟩ := even
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

lemma finite_component_size {p e : ℕ}
    (cases : (p=730882049 ∧ e∈({2,6,10,16,18,22,32,34}:Finset ℕ)) ∨
      (p=4513793 ∧ e∈({4,8,12,16,20,24,28,36,40}:Finset ℕ))) :
    p^e+1<2^1002 := by
  rcases cases with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · simp only [Finset.mem_insert,Finset.mem_singleton] at h
    have bound := Nat.pow_le_pow_right (by decide : 0<730882049) (by omega : e≤34)
    exact lt_of_le_of_lt (Nat.succ_le_succ bound) (by decide +kernel)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at h
    have bound := Nat.pow_le_pow_right (by decide : 0<4513793) (by omega : e≤40)
    exact lt_of_le_of_lt (Nat.succ_le_succ bound) (by decide +kernel)

/-- The product of `q+1` over any set of simple components is at most
twice their product. Cancel the complementary prime powers from the
unitary balance. -/
lemma simple_subproduct {n : ℕ} {T : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sub : T⊆n.primeFactors) (one : ∀ q∈T, n.factorization q=1) :
    (∏ q∈T,(q+1)) ≤ 2*∏ q∈T,q := by
  classical
  let R := n.primeFactors \ T
  let d := ∏ r∈R,r^n.factorization r
  let f := ∏ r∈R,(1+r^n.factorization r)
  have dp : 0<d := Finset.prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors
    (Finset.mem_sdiff.mp hq).1).pos _
  have df : d≤f := Finset.prod_le_prod' (fun _ _ => by omega)
  have c : (∏ q∈T, q^n.factorization q) = ∏ q∈T,q :=
    Finset.prod_congr rfl (fun q hq => by rw [one q hq,pow_one])
  have s : (∏ q∈T,(1+q^n.factorization q)) = ∏ q∈T,(q+1) :=
    Finset.prod_congr rfl (fun q hq => by rw [one q hq,pow_one,add_comm])
  have nd := (Finset.prod_sdiff (f:=fun q => q^n.factorization q) sub).trans
    (OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne')
  have nf := (Finset.prod_sdiff (f:=fun q => 1+q^n.factorization q) sub).trans
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  rw [c] at nd
  rw [s] at nf
  change d*(∏ q∈T,q)=n at nd
  change f*(∏ q∈T,(q+1))=2*n at nf
  apply Nat.le_of_mul_le_mul_left _ dp
  calc
    d*(∏ q∈T,(q+1)) ≤ f*(∏ q∈T,(q+1)) := Nat.mul_le_mul_right _ df
    _ = 2*n := nf
    _ = 2*(d*∏ q∈T,q) := congrArg (2*·) nd.symm
    _ = d*(2*∏ q∈T,q) := by ac_rfl

/-- If every simple odd prime in `T` is supplied by `M` or another
member of `T`, the entire power of two spent by `T` is at most `2*M`.
This applies to all descendants together without a depth factor. -/
lemma covered_dyadic_bound {n M k : ℕ} {T : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (positive : 0<M) (sub : T⊆n.primeFactors.filter (fun q => 2100≤q ∧ n.factorization q=1))
    (covered : ∀ q∈T, q∣M ∨ ∃ r∈T, q∣r+1)
    (power : 2^k ∣ M*∏ r∈T,(r+1)) : 2^k ≤ 2*M := by
  classical
  let P := ∏ q∈T,q
  let D := ∏ r∈T,(r+1)
  have info (q : ℕ) (hq : q∈T) := Finset.mem_filter.mp (sub hq)
  have pp (q : ℕ) (hq : q∈T) := Nat.prime_of_mem_primeFactors (info q hq).1
  have posP : 0<P := Finset.prod_pos fun q hq => (pp q hq).pos
  have posD : 0<D := Finset.prod_pos (fun _ _ => Nat.succ_pos _)
  have allDiv : T ⊆ (M*D).primeFactors := by
    intro q hq
    refine Nat.mem_primeFactors.mpr ⟨pp q hq,?_,(Nat.mul_pos positive posD).ne'⟩
    rcases covered q hq with first | ⟨r,hr,dr⟩
    · exact dvd_mul_of_dvd_left first _
    · exact dvd_mul_of_dvd_right (dr.trans (Finset.dvd_prod_of_mem (fun t => t+1) hr)) _
  have dp : P∣M*D := (Finset.prod_dvd_prod_of_subset T _ id allDiv).trans (Nat.prod_primeFactors_dvd _)
  have cp : Nat.Coprime 2 P := Nat.coprime_prod_right_iff.mpr fun q hq =>
    (Nat.coprime_primes Nat.prime_two (pp q hq)).mpr (by have := (info q hq).2.1; omega)
  have both := (cp.pow_left k).mul_dvd_of_dvd_of_dvd power dp
  have up := simple_subproduct hn (fun _ h => (Finset.mem_filter.mp (sub h)).1) (fun q h => (info q h).2.2)
  change D ≤ 2*P at up
  apply Nat.le_of_mul_le_mul_right _ posP
  calc
    2^k*P ≤ M*D := Nat.le_of_dvd (Nat.mul_pos positive posD) both
    _ ≤ M*(2*P) := Nat.mul_le_mul_left _ up
    _ = 2*M*P := by ac_rfl

lemma restore_descendants {n p B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd p) (small : p^n.factorization p+1<2^1002)
    (outside : ∃ T ⊆ n.primeFactors.filter (fun q => 2100≤q ∧ n.factorization q=1),
      ((n.primeFactors.filter fun q => 2100≤q ∧ n.factorization q=1) \ T).card≤B ∧
      ∀ q∈T, q∣p^n.factorization p+1 ∨ ∃ r∈T, q∣r+1) :
    (n.primeFactors.filter fun q => 2100≤q ∧ n.factorization q=1).card ≤ B+1001 := by
  classical
  obtain ⟨T,sub,outside,covered⟩ := outside
  have even (q : ℕ) (hq : q∈T) : 2∣q+1 := by
    obtain ⟨qn,large,_⟩ := Finset.mem_filter.mp (sub hq)
    obtain ⟨t,ht⟩ := (Nat.prime_of_mem_primeFactors qn).odd_of_ne_two (by omega)
    exact ⟨t+1,by omega⟩
  have powd : 2^T.card ∣ ∏ r∈T,(r+1) := by
    rw [←Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ even
  have evenM : 2∣p^n.factorization p+1 := by
    obtain ⟨u,hu⟩ := odd.pow (n:=n.factorization p)
    exact ⟨u+1,by omega⟩
  have both := Nat.mul_dvd_mul evenM powd
  rw [←pow_succ'] at both
  have powb := covered_dyadic_bound hn (Nat.succ_pos _) sub covered both
  rw [pow_succ'] at powb
  have low : T.card≤1001 := by
    by_contra! large
    have hh := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1002≤T.card)
    omega
  have eqn := Finset.card_sdiff_add_card_eq_card sub
  omega

lemma total_from_simple {n B : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (cap : S.card≤44)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (hc : (n.primeFactors.filter fun q => 2100≤q ∧ n.factorization q=1).card≤B) :
    n.primeFactors.card≤B+52 := by
  classical
  let C : Finset ℕ := {2,3,5,7,19,31,223,607}
  let T := n.primeFactors.filter fun q => 2100≤q ∧ n.factorization q=1
  have cover : n.primeFactors⊆T∪S∪C := by
    intro q hq
    have qp := Nat.prime_of_mem_primeFactors hq
    have qn := Nat.dvd_of_mem_primeFactors hq
    by_cases low : q<2100
    · apply Finset.mem_union_right
      simpa only [C,Finset.mem_insert,Finset.mem_singleton] using small _ qp qn low
    apply Finset.mem_union_left
    by_cases once : n.factorization q=1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq,by omega,once⟩)
    · have pos := qp.factorization_pos_of_dvd hn.2.ne' qn
      exact Finset.mem_union_right _ ((hS _).mpr ⟨qp,by omega,
        (qp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have sz : C.card=8 := by decide
  have count := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have first := Finset.card_union_le T S
  change T.card ≤ B at hc
  omega

lemma uniform_from_card (K : ℕ) : ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card≤K → padicValNat 2 n ≤ A := by
  have fin := (Set.finite_Iic K).biUnion fun k _ => OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A,hA⟩ := (fin.image (padicValNat 2)).bddAbove
  refine ⟨A,fun n hn hc => hA ?_⟩
  exact ⟨n,Set.mem_iUnion₂.mpr ⟨_,hc,hn,rfl⟩,rfl⟩

private theorem prime_341114881 : Nat.Prime 341114881 := by
  refine lucas_primality 341114881 (11 : ZMod 341114881) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 341114881-1 = [2^16, 3^1, 5^1, 347^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881)^170557440 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881)^113704960 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881)^68222976 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 347)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 341114881)^983040 ≠ 1
    reduce_mod_char
    decide

private theorem prime_170557441 : Nat.Prime 170557441 := by
  refine lucas_primality 170557441 (11 : ZMod 170557441) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 170557441-1 = [2^15, 3^1, 5^1, 347^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^85278720 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^56852480 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^34111488 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 347)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441)^491520 ≠ 1
    reduce_mod_char
    decide

private theorem prime_730882049 : Nat.Prime 730882049 := by
  refine lucas_primality 730882049 (3 : ZMod 730882049) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 730882049-1 = [2^13, 13^1, 6863^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 730882049)^365441024 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 730882049)^56221696 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 6863)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 730882049)^106496 ≠ 1
    reduce_mod_char
    decide

lemma listed_prime {p : ℕ} (h : p∈({341114881,170557441,730882049,4513793}:Finset ℕ)) :
    p.Prime := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact prime_341114881
  · exact prime_170557441
  · exact prime_730882049
  · norm_num

lemma simple_supplier {n p q : ℕ} (hp : p.Prime)
    (large : 65537<p) (qn : q∈n.primeFactors) (one : n.factorization q=1)
    (sat : ∀ u∈n.primeFactors, u≠5 → ¬3∣u^n.factorization u+1) (hd : p∣q+1) :
    q%3=1 ∧ 2*p∣q+1 ∧ p<q := by
  have le := Nat.le_of_dvd (Nat.succ_pos _) hd
  have qp := Nat.prime_of_mem_primeFactors qn
  have odd := qp.odd_of_ne_two (by omega)
  have div2 : 2∣q+1 := by obtain ⟨k,hk⟩ := odd; exact ⟨k+1,by omega⟩
  have both := ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_dvd_of_dvd_of_dvd div2 hd
  have twice := Nat.le_of_dvd (Nat.succ_pos _) both
  have n3 : ¬3∣q := fun d => (by omega : 3≠q) ((Nat.prime_dvd_prime_iff_eq (by decide) qp).mp d)
  have ns := sat _ qn (by omega)
  rw [one,pow_one] at ns
  exact ⟨by omega,both,by omega⟩

/-- The full power of two in a supplier exponent is detected by an order
in the residue field of the receiving prime. -/
lemma sender_period {p q e : ℕ} (hp : p.Prime) (large : 2<p) (nz : e≠0)
    (hd : p∣q^e+1) : ∃ t u : ℕ, Odd u ∧ e=2^t*u ∧ 2^(t+1)∣p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,u,odd,shape⟩ := Nat.exists_eq_two_pow_mul_odd nz
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at z
  let v := (q:ZMod p)^u
  have neg : v^(2^t) = -1 := by
    dsimp only [v]
    rw [←pow_mul,Nat.mul_comm u,←shape]
    linear_combination z
  have ord : orderOf v=2^(t+1) := by
    apply orderOf_eq_prime_pow (p:=2) (n:=t)
    · rw [neg]
      intro eq
      have zz : (2:ZMod p)=0 := by linear_combination -eq
      exact (not_le_of_gt large) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp zz))
    · rw [pow_succ 2 t,pow_mul,neg]
      norm_num
  have nv : v≠0 := by
    rintro eq
    rw [eq,zero_pow (by positivity)] at neg
    exact one_ne_zero (neg_eq_zero.mp neg.symm)
  exact ⟨t,u,odd,shape,ord ▸ ZMod.orderOf_dvd_card_sub_one nv⟩

lemma repeated_balance {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (hp : p.Prime) (p2 : p≠2)
    (seed : ¬p∣2^(padicValNat 2 n)+1)
    (noSimple : ¬∃ q∈n.primeFactors, n.factorization q=1 ∧ p∣q+1) :
    (∑ q∈S,(1+q^n.factorization q).factorization p)=n.factorization p := by
  have sub : S⊆n.primeFactors := by
    intro q hq
    obtain ⟨qp,_,sq⟩ := (hS q).mp hq
    exact Nat.mem_primeFactors.mpr ⟨qp,(dvd_pow_self _ (by decide : 2≠0)).trans sq,hn.2.ne'⟩
  refine (Finset.sum_subset sub ?_).trans (balance hn hp p2)
  intro q qn outside
  apply Nat.factorization_eq_zero_of_not_dvd
  by_cases two : q=2
  · simpa only [two,Nat.factorization_def n Nat.prime_two,add_comm 1] using seed
  have once := exponent_one hn.2.ne' qn (fun sq => outside ((hS q).mpr ⟨Nat.prime_of_mem_primeFactors qn,two,sq⟩))
  rw [once,pow_one,add_comm]
  exact fun d => noSimple ⟨q,qn,once,d⟩

lemma one_supplier {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (fm : 65537∈S) (pm : p∈n.primeFactors)
    (total : (∑ q∈S,(1+q^n.factorization q).factorization p)=n.factorization p)
    (alone : ¬∃ q∈S, q≠65537 ∧ q≠p ∧ p∣q^n.factorization q+1) :
    (65537^n.factorization 65537+1).factorization p=n.factorization p := by
  have others (q : ℕ) (hq : q∈S.erase 65537) : (1+q^n.factorization q).factorization p=0 := by
    obtain ⟨different,qs⟩ := Finset.mem_erase.mp hq
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [add_comm]
    by_cases self : q=p
    · subst q
      have pos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pm)
      exact fun d => hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p pos.ne')).mp d)
    exact fun d => alone ⟨q,qs,different,self,d⟩
  rw [←Finset.add_sum_erase _ _ fm,Finset.sum_eq_zero others,add_zero,add_comm 1] at total
  exact total

lemma bounded_exponent {n p j u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n)
    (sat : ∀ q∈n.primeFactors, q≠5 → ¬3∣q^n.factorization q+1)
    (fm : 65537∈S) (pm : p∈S) (cap : S.card≤44) (big : 65537<p) (h3 : p%3=2)
    (hd : p∣65537^n.factorization 65537+1) (odd : Odd u)
    (eu : n.factorization 65537=2^j*u)
    (exactVal : n.factorization p=1+u.factorization p) (even : Even (n.factorization p)) :
    n.factorization p≤42 := by
  have hp := ((hS p).mp pm).1
  have bound := budget_42 hn hS sat fm pm cap big h3 hd
  have np : ¬p∣2^j := fun d => (not_le_of_gt (by omega : 2<p))
    (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow d))
  rw [eu,Nat.factorization_mul (pow_ne_zero _ (by decide)) odd.pos.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd np,zero_add] at bound
  obtain ⟨t,ht⟩ := even
  omega

/-- In either finite list the marked component supplies no factor back to
65537. All computations here are modulo 65537. -/
lemma finite_no_return {p e : ℕ}
    (cases : (p=730882049 ∧ e∈({2,6,10,16,18,22,32,34}:Finset ℕ)) ∨
      (p=4513793 ∧ e∈({4,8,12,16,20,24,28,36,40}:Finset ℕ))) :
    ¬65537∣p^e+1 := by
  intro d
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
  push_cast at z
  rcases cases with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char at z <;> contradiction
  · simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char at z <;> contradiction

/-- A simple odd supplier has `2*p ∣ q+1` and is one modulo three. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    223 ∣ n → 607 ∣ n → 176 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    S.card ≤ 44 →
    ∀ p ∈ ({341114881,170557441,730882049,4513793} : Finset ℕ),
      p^2 ∣ n → Even (n.factorization p) → ¬p ∣ 2^(padicValNat 2 n)+1 →
      (∃ q ∈ n.primeFactors, n.factorization q=1 ∧ q%3=1 ∧ 2*p∣q+1 ∧ p<q) →
      (n.primeFactors.filter fun q => 2100 ≤ q ∧ n.factorization q = 1).card ≤ B

/-- The whole multiplicity is supplied inside the repeated support, with a supplier different from 65537. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    223 ∣ n → 607 ∣ n → 176 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    S.card ≤ 44 →
    ∀ p ∈ ({341114881,170557441,730882049,4513793} : Finset ℕ),
      p^2 ∣ n → Even (n.factorization p) → ¬p ∣ 2^(padicValNat 2 n)+1 →
      (¬∃ q ∈ n.primeFactors, n.factorization q=1 ∧ p∣q+1) →
      (∑ q∈S, (1+q^n.factorization q).factorization p) = n.factorization p →
      (∃ q ∈ S, q≠65537 ∧ q≠p ∧ p∣q^n.factorization q+1 ∧
        ∃ t u : ℕ, Odd u ∧ n.factorization q=2^t*u ∧ 2^(t+1)∣p-1) →
      (n.primeFactors.filter fun q => 2100 ≤ q ∧ n.factorization q = 1).card ≤ B

/-- The 65537 component alone supplies 341114881, imposing at least its fifteenth power on the odd index. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    223 ∣ n → 607 ∣ n → 176 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    S.card ≤ 44 →
    341114881^2∣n → Even (n.factorization 341114881) →
    ¬341114881∣2^(padicValNat 2 n)+1 →
    (65537^n.factorization 65537+1).factorization 341114881 = n.factorization 341114881 →
    (n.factorization 341114881%32=16 ∨ 256∣n.factorization 341114881) →
    (∃ u : ℕ, Odd u ∧ n.factorization 65537=1024*u ∧
      n.factorization 341114881=1+u.factorization 341114881 ∧ 341114881^15∣u) →
    (n.primeFactors.filter fun q => 2100 ≤ q ∧ n.factorization q = 1).card ≤ B

/-- For the seventeen finite possibilities, bound only the large simple primes outside the marked component and its descendants. -/
def H4 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    223 ∣ n → 607 ∣ n → 176 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    S.card ≤ 44 →
    ∀ p : ℕ, p^2∣n → Even (n.factorization p) → ¬p∣2^(padicValNat 2 n)+1 →
      (65537^n.factorization 65537+1).factorization p = n.factorization p →
      (∃ j u : ℕ, ((p=730882049 ∧ j=11 ∧ n.factorization p∈({2,6,10,16,18,22,32,34}:Finset ℕ)) ∨
        (p=4513793 ∧ j=12 ∧ n.factorization p∈({4,8,12,16,20,24,28,36,40}:Finset ℕ))) ∧
        Odd u ∧ n.factorization 65537=2^j*u ∧ n.factorization p=1+u.factorization p) →
      ¬65537∣p^n.factorization p+1 →
      ∃ T ⊆ n.primeFactors.filter (fun q => 2100≤q ∧ n.factorization q=1),
        ((n.primeFactors.filter fun q => 2100≤q ∧ n.factorization q=1) \ T).card≤B ∧
        ∀ q∈T, q∣p^n.factorization p+1 ∨ ∃ r∈T, q∣r+1

set_option maxHeartbeats 3600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R1.H2 := by
  rintro ⟨B₁,h₁⟩ ⟨B₂,h₂⟩ ⟨B₃,h₃⟩ ⟨B₄,h₄⟩
  let K := B₁+B₂+B₃+B₄+1001
  obtain ⟨A,bound⟩ := uniform_from_card (K+52)
  refine ⟨A,?_⟩
  intro n hn nonsq S hS size W a4 n3 n5 n7 n19 supersets a16 a64 n31 small n223 n607 low Y two a32 Fsq Flo three a3 a7 H
  obtain ⟨p,listed,psq,even⟩ := H
  have hp := listed_prime listed
  have big : 65537<p := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at listed
    rcases listed with rfl | rfl | rfl | rfl <;> decide
  have fm : 65537∈S := (hS 65537).mpr ⟨by norm_num,by decide,Fsq⟩
  have p2 : p≠2 := by clear * - big; omega
  have pm : p∈S := (hS p).mpr ⟨hp,p2,psq⟩
  have pn : p∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp,(dvd_pow_self _ (by decide : 2≠0)).trans psq,hn.2.ne'⟩
  have cap := card_bound (fun z hz => (size z hz).2) W Y
  have seed := listed_not_binary listed a32
  have noSq {t : ℕ} (tp : t.Prime) (t2 : t≠2) (lt : t<128) : ¬t^2∣n :=
    fun sq => (not_le_of_gt lt) (size t ((hS t).mpr ⟨tp,t2,sq⟩)).1
  have sat (t : ℕ) (ht : t∈n.primeFactors) (h5 : t≠5) : ¬3∣t^n.factorization t+1 :=
    three_saturated hn (noSq (by decide) (by decide) (by decide)) n5
      (noSq (by decide) (by decide) (by decide)) ht h5
  apply bound n hn
  apply total_from_simple (B:=K) hn hS cap small
  specialize h₁ n hn nonsq S hS size W a4 n3 n5 n7 n19 supersets a16 a64 n31 small n223 n607 low Y two a32 Fsq Flo three a3 a7 cap
  specialize h₂ n hn nonsq S hS size W a4 n3 n5 n7 n19 supersets a16 a64 n31 small n223 n607 low Y two a32 Fsq Flo three a3 a7 cap
  specialize h₃ n hn nonsq S hS size W a4 n3 n5 n7 n19 supersets a16 a64 n31 small n223 n607 low Y two a32 Fsq Flo three a3 a7 cap
  specialize h₄ n hn nonsq S hS size W a4 n3 n5 n7 n19 supersets a16 a64 n31 small n223 n607 low Y two a32 Fsq Flo three a3 a7 cap
  by_cases simple : ∃ q∈n.primeFactors, n.factorization q=1 ∧ p∣q+1
  · obtain ⟨q,qn,one,hd⟩ := simple
    have src := simple_supplier hp big qn one sat hd
    exact (h₁ p listed psq even seed ⟨q,qn,one,src⟩).trans (by dsimp [K]; clear * - B₁ B₂ B₃ B₄; omega)
  have total := repeated_balance hn hS hp p2 seed simple
  by_cases other : ∃ q∈S, q≠65537 ∧ q≠p ∧ p∣q^n.factorization q+1
  · obtain ⟨q,qs,qF,qp,hd⟩ := other
    obtain ⟨prime,_,qsq⟩ := (hS q).mp qs
    have pos := (prime.pow_dvd_iff_le_factorization hn.2.ne').mp qsq
    have ord := sender_period hp (by clear * - big; omega) (by clear * - pos; omega) hd
    exact (h₂ p listed psq even seed simple total ⟨q,qs,qF,qp,hd,ord⟩).trans (by dsimp [K]; clear * - B₁ B₂ B₃ B₄; omega)
  have onlyF := one_supplier hn hp fm pn total other
  have rep := (hp.pow_dvd_iff_le_factorization hn.2.ne').mp psq
  have supplied : p∣65537^n.factorization 65537+1 := by
    apply Nat.dvd_of_factorization_pos
    clear * - onlyF rep
    omega
  have not170 : p≠170557441 := by rintro rfl; exact other_fermat_exclusion Flo supplied
  have choices : p=341114881 ∨ p=730882049 ∨ p=4513793 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at listed
    exact listed.imp_right (fun h => h.resolve_left not170)
  obtain ⟨j,u,which,odd,eu,valuation⟩ := three_lifts hp choices supplied
  have val : n.factorization p=1+u.factorization p := onlyF.symm.trans valuation
  rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have sieve := sieve_341 hn pn small even
    have atLeast : 16≤n.factorization 341114881 := by clear * - sieve rep; omega
    have mul : 341114881^15∣u := (hp.pow_dvd_iff_le_factorization odd.pos.ne').mpr (by clear * - val atLeast; omega)
    exact (h₃ psq even seed onlyF sieve ⟨u,odd,eu,val,mul⟩).trans (by dsimp [K]; clear * - B₁ B₂ B₃ B₄; omega)
  · have lim := bounded_exponent hn hS sat fm pm cap big (by decide) supplied odd eu val even
    have sieve := sieve_730 hn pn small even rep lim
    have packet : (730882049=730882049 ∧ n.factorization 730882049∈({2,6,10,16,18,22,32,34}:Finset ℕ)) ∨
        (730882049=4513793 ∧ n.factorization 730882049∈({4,8,12,16,20,24,28,36,40}:Finset ℕ)) := Or.inl ⟨rfl,sieve⟩
    have outside := h₄ 730882049 psq even seed onlyF ⟨11,u,Or.inl ⟨rfl,rfl,sieve⟩,odd,eu,val⟩
      (finite_no_return packet)
    exact (restore_descendants (p:=730882049) hn (by decide) (finite_component_size packet) outside).trans
      (by dsimp [K]; clear * - B₁ B₂ B₃ B₄; omega)
  · have lim := bounded_exponent hn hS sat fm pm cap big (by decide) supplied odd eu val even
    have sieve := sieve_451 hn pn small even rep lim
    have packet : (4513793=730882049 ∧ n.factorization 4513793∈({2,6,10,16,18,22,32,34}:Finset ℕ)) ∨
        (4513793=4513793 ∧ n.factorization 4513793∈({4,8,12,16,20,24,28,36,40}:Finset ℕ)) := Or.inr ⟨rfl,sieve⟩
    have outside := h₄ 4513793 psq even seed onlyF ⟨12,u,Or.inr ⟨rfl,rfl,sieve⟩,odd,eu,val⟩
      (finite_no_return packet)
    exact (restore_descendants (p:=4513793) hn (by decide) (finite_component_size packet) outside).trans
      (by dsimp [K]; clear * - B₁ B₂ B₃ B₄; omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R1_H2_R1
