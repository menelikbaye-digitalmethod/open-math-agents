import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @cfopuser
-- Uses: #317206, #317232

open scoped BigOperators

namespace OMA.P1783

theorem weighted_prime_floor {S : Finset ℕ}
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hweight : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097)
    {z : ℕ} (hz : z ∈ S) :
    2101 * S.card + 6299 ≤ 4 * z := by
  let w (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))
  have hden (p : ℕ) (hp : p ∈ S) : (0 : ℚ) < (p : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ (p : ℚ) := by exact_mod_cast hsize p hp
    linarith
  have hOne (p : ℕ) (hp : p ∈ S) : 1 ≤ w p := by
    apply (le_div_iff₀ (hden p hp)).mpr
    have hc : (0 : ℚ) ≤ (S.card : ℚ) := by positivity
    linarith
  have prod_ge_one (T : Finset ℕ) (hT : T ⊆ S) : 1 ≤ ∏ q ∈ T, w q := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (hOne a (hT (Finset.mem_insert_self a T)))
        (ih fun q hq => hT (Finset.mem_insert_of_mem hq))
  have hErase := prod_ge_one (S.erase z) (Finset.erase_subset _ _)
  have hw : w z ≤ (2101 / 2097 : ℚ) := calc
    w z = 1 * w z := (one_mul _).symm
    _ ≤ (∏ q ∈ S.erase z, w q) * w z :=
      mul_le_mul_of_nonneg_right hErase (zero_le_one.trans (hOne z hz))
    _ = ∏ q ∈ S, w q := Finset.prod_erase_mul S w hz
    _ ≤ _ := hweight
  have hlin := (div_le_iff₀ (hden z hz)).mp hw
  have hq : (2101 : ℚ) * S.card + 6299 ≤ 4 * (z : ℚ) := by linarith only [hlin]
  exact_mod_cast hq

theorem repeated_ge_2100 {S : Finset ℕ}
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hweight : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097)
    {z : ℕ} (hz : z ∈ S) :
    2100 ≤ z := by
  have hc : 0 < S.card := Finset.card_pos.mpr ⟨z, hz⟩
  have hfloor := weighted_prime_floor hsize hweight hz
  omega

theorem support_card_ge_two_of_residue_witnesses {S : Finset ℕ} {p z : ℕ}
    (hp : p ∈ S) (hz : z ∈ S) (hpmod : p % 3 = 1) (hzmod : z % 3 = 2) : 2 ≤ S.card := by
  have hne : p ≠ z := by omega
  have hsub : ({p, z} : Finset ℕ) ⊆ S := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hp
    · exact hz
  simpa [hne] using Finset.card_le_card hsub

theorem not_square_1783_of_weight {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hweight : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097) :
    ¬ 1783 ^ 2 ∣ n := by
  intro hd
  have hmem : 1783 ∈ S := (hS 1783).mpr ⟨by norm_num, by decide, hd⟩
  have h := repeated_ge_2100 hsize hweight hmem
  omega

theorem simple_1783_of_weight {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hweight : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097)
    (hmem : 1783 ∈ n.primeFactors) :
    n.factorization 1783 = 1 := by
  obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp hmem
  have hpos := hp.factorization_pos_of_dvd hn hd
  have hns := not_square_1783_of_weight hS hsize hweight
  have hval : ¬ 2 ≤ n.factorization 1783 := fun h => hns ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

end OMA.P1783

open scoped BigOperators

namespace OMA.P1783

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

private theorem core_prime_data {r : ℕ} (hr : r ∈ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ)) :
    r.Prime ∧ r ≠ 2 ∧ r < 2100 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem core_abundance :
    (∏ r ∈ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ), ((1 : ℚ) + (r : ℚ)⁻¹)) =
      2097152 / 1050187 := by
  norm_num [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton]

theorem normalized_abundance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ r ∈ n.primeFactors, (1 + ((r : ℚ) ^ n.factorization r)⁻¹) = 2 := by
  have hpos (r : ℕ) (hr : r ∈ n.primeFactors) : 0 < (r : ℚ) ^ n.factorization r := by
    have hrq : 0 < (r : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).pos
    positivity
  have he : (∏ r ∈ n.primeFactors, (1 + ((r : ℚ) ^ n.factorization r)⁻¹)) =
      (∏ r ∈ n.primeFactors, (1 + (r : ℚ) ^ n.factorization r)) /
      ∏ r ∈ n.primeFactors, (r : ℚ) ^ n.factorization r := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun r hr => ?_
    field_simp [(hpos r hr).ne']
    ring
  have lhs := congrArg (Nat.cast : ℕ → ℚ) (prod_eq_two_mul hn)
  have rhs := congrArg (Nat.cast : ℕ → ℚ) (prod_primeFactors_pow_self hn.2.ne')
  push_cast at lhs rhs
  rw [he, lhs, rhs]
  field_simp [show (n : ℚ) ≠ 0 by exact_mod_cast hn.2.ne']

theorem simple_prime_ge_651 {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hcore : ∀ r ∈ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ),
      r ∈ n.primeFactors ∧ n.factorization r = 1)
    (hq : q ∈ n.primeFactors) (hqCore : q ∉ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ))
    (hqone : n.factorization q = 1) :
    651 ≤ q := by
  by_contra! hsmall
  let w (r : ℕ) : ℚ := 1 + ((r : ℚ) ^ n.factorization r)⁻¹
  let F : Finset ℕ := {3, 5, 7, 19, 31, 223, 1783}
  let T := insert q F
  have hcoreSub : F ⊆ n.primeFactors := fun r hr => (hcore r hr).1
  have hsub : T ⊆ n.primeFactors := Finset.insert_subset_iff.mpr ⟨hq, hcoreSub⟩
  have hw (r : ℕ) : 1 ≤ w r :=
    le_add_of_nonneg_right (show 0 ≤ ((r : ℚ) ^ n.factorization r)⁻¹ by positivity)
  have hdiff : 1 ≤ ∏ r ∈ n.primeFactors \ T, w r := by
    have h := Finset.prod_le_prod (s := n.primeFactors \ T)
      (f := fun _ => (1 : ℚ)) (g := w) (fun _ _ => zero_le_one) (fun r _ => hw r)
    simpa using h
  have hT : (∏ r ∈ T, w r) ≤ 2 := calc
    _ = 1 * ∏ r ∈ T, w r := (one_mul _).symm
    _ ≤ (∏ r ∈ n.primeFactors \ T, w r) * (∏ r ∈ T, w r) :=
      mul_le_mul_of_nonneg_right hdiff (Finset.prod_nonneg fun r _ => zero_le_one.trans (hw r))
    _ = ∏ r ∈ n.primeFactors, w r := Finset.prod_sdiff hsub
    _ = 2 := normalized_abundance hn
  change (∏ r ∈ insert q F, w r) ≤ 2 at hT
  change q ∉ F at hqCore
  have hprod : (∏ r ∈ F, w r) = 2097152 / 1050187 := by
    rw [← core_abundance]
    exact Finset.prod_congr rfl fun r hr => by simp only [w, (hcore r hr).2, pow_one]
  have hqW : w q = 1 + (q : ℚ)⁻¹ := by simp only [w, hqone, pow_one]
  rw [Finset.prod_insert hqCore, hprod, hqW] at hT
  have hqpos : (0 : ℚ) < q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
  have hqle : (q : ℚ) ≤ 650 := by exact_mod_cast (show q ≤ 650 by omega)
  have hqi : (650 : ℚ)⁻¹ ≤ (q : ℚ)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hqpos hqle
  have hqi' : (1 : ℚ) + (650 : ℚ)⁻¹ ≤ 1 + (q : ℚ)⁻¹ := by linarith only [hqi]
  have hbad := (mul_le_mul_of_nonneg_right hqi'
    (by norm_num : (0 : ℚ) ≤ 2097152 / 1050187)).trans hT
  norm_num at hbad

theorem abundance_core_simple_of_weight {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hweight : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097)
    (hcore : ∀ r ∈ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ), r ∣ n) :
    ∀ r ∈ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ),
      r ∈ n.primeFactors ∧ n.factorization r = 1 := by
  intro r hr
  obtain ⟨hrp, hr₂, hrsmall⟩ := core_prime_data hr
  have hrd := hcore r hr
  have hpos := hrp.factorization_pos_of_dvd hn.2.ne' hrd
  have hno : ¬ 2 ≤ n.factorization r := by
    intro hval
    have hmem := (hS r).mpr ⟨hrp, hr₂, (hrp.pow_dvd_iff_le_factorization hn.2.ne').mpr hval⟩
    have hlarge := repeated_ge_2100 hsize hweight hmem
    omega
  exact ⟨Nat.mem_primeFactors.mpr ⟨hrp, hrd, hn.2.ne'⟩, by omega⟩

end OMA.P1783

/-!
Primitive prime divisors for the nonlinear supplier of 1783.
The cyclotomic and order arguments follow @perturbedmuffin's desk notes
#317206 and #317232. The extra argument excludes 1783 in each layer.
-/
namespace Donor1783
open Polynomial

private theorem plus {p d : ℕ} (hp : 2 ≤ p) (hd : 0 < d) :
    ((cyclotomic (2*d) ℤ).eval (p:ℤ)).natAbs ∣ p^d+1 := by
  have sub : d ∈ (2*d).properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,by omega⟩
  have E := Polynomial.eval_dvd (x:=(p:ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ sub)
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one] at E
  have nz : (p:ℤ)^d-1≠0 := by
    have h := one_lt_pow₀ (by exact_mod_cast (show 1<p by omega) : 1<(p:ℤ)) hd.ne'
    omega
  rw [show (p:ℤ)^(2*d)-1 = ((p:ℤ)^d-1)*((p:ℤ)^d+1) by rw [mul_comm 2 d,pow_mul];ring] at E
  have h := Int.natAbs_dvd_natAbs.mpr ((mul_dvd_mul_iff_left nz).mp E)
  rw [show (p:ℤ)^d+1 = ((p^d+1:ℕ):ℤ) by push_cast; rfl] at h
  exact h

private theorem unramified_two {p d q : ℕ} (hp : Odd p) (hd : Odd d) (h1 : 1<d)
    (hq : Fact q.Prime) (hr : IsRoot (cyclotomic (2*d) (ZMod q)) (p : ZMod q)) : q≠2 := by
  rintro rfl
  have np : ∀ {s : ℕ}, s.Prime → ∀ j : ℕ, s^j ≠ 2*d := by
    intro s hs j eq
    have two : 2 ∣ s := Nat.prime_two.dvd_of_dvd_pow (eq ▸ dvd_mul_right ..)
    have se := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs).mp two
    obtain ⟨r,hpr,hrd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    have rd : r ∣ 2 := by
      subst s
      exact hpr.dvd_of_dvd_pow (eq ▸ hrd.trans (dvd_mul_left ..))
    have re := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp rd
    have even : Even d := even_iff_two_dvd.mpr (re ▸ hrd)
    exact (Nat.not_even_iff_odd.mpr hd) even
  have po : (p : ZMod 2) = 1 := by
    obtain ⟨z,hz⟩ := hp
    rw [hz]; push_cast; rw [show (2:ZMod 2)=0 from ZMod.natCast_self 2]; simp
  rw [IsRoot.def,po,eval_one_cyclotomic_not_prime_pow np] at hr
  exact one_ne_zero hr

theorem layers_away_1783 {n p e d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (pe : n.factorization p=e) (hodd : Odd e) (podd : Odd p) (p3 : p%3=1)
    (no11 : ¬11∣n) (hbig : 1784 < p) (hsimple : ¬1783^2 ∣ p^e+1)
    (h1 : 1<d) (he : d∣e) (h891 : d∣891) :
    ∃ q, q.Prime ∧ q ≠ 1783 ∧ q∣n ∧ q∣p^e+1 ∧ orderOf (p : ZMod q)=2*d ∧ 2*d∣q-1 := by
  let v := ((cyclotomic (2*d) ℤ).eval (p:ℤ)).natAbs
  have pp := Nat.prime_of_mem_primeFactors hp
  have vgt : 1783 < v := (show 1783 ≤ p-1 by omega).trans_lt
    (sub_one_lt_natAbs_cyclotomic_eval (by omega : 1<2*d) pp.ne_one)
  have vd : v ∣ p^d+1 := plus pp.two_le (by omega)
  have ve : v ∣ p^e+1 := by
    apply vd.trans
    obtain ⟨u, hu⟩ := he
    have ou : Odd u := by
      rw [hu] at hodd
      exact (Nat.odd_mul.mp hodd).2
    rw [hu, pow_mul]
    simpa using ou.nat_add_dvd_pow_add_pow (p^d) 1
  have extra : ∃ q, q.Prime ∧ q ∣ v ∧ q ≠ 1783 := by
    by_cases hdiv : 1783 ∣ v
    · obtain ⟨u, hu⟩ := hdiv
      have hu1 : u ≠ 1 := by
        intro h
        rw [hu, h, mul_one] at vgt
        omega
      obtain ⟨q, hq, hqu⟩ := Nat.exists_prime_and_dvd hu1
      refine ⟨q, hq, hqu.trans ⟨1783, hu.trans (mul_comm _ _)⟩, ?_⟩
      intro heq
      subst q
      apply hsimple
      apply Dvd.dvd.trans _ ve
      rw [hu, pow_two]
      exact Nat.mul_dvd_mul_left 1783 hqu
    · obtain ⟨q, hq, hqv⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
      exact ⟨q, hq, hqv, fun h => hdiv (h ▸ hqv)⟩
  obtain ⟨q, qprime, vq, q1783⟩ := extra
  have qp : Fact q.Prime := ⟨qprime⟩
  have rq : IsRoot (cyclotomic (2*d) (ZMod q)) (p : ZMod q) := by
    have cast : ((p : ℤ) : ZMod q) = ↑(Int.castRingHom (ZMod q) p) := by simp
    rw [IsRoot.def, ← map_cyclotomic_int (2*d) (ZMod q), eval_map, ← Int.cast_natCast,
      cast,eval₂_hom,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply Int.dvd_natAbs.mp
    exact_mod_cast vq

  have od : Odd d := by
    by_contra ne
    have ev := Nat.not_odd_iff_even.mp ne
    have := (even_iff_two_dvd.mp ev).trans h891
    omega
  have q2 := unramified_two podd od h1 qp rq
  have qe : q∣p^e+1 := vq.trans ve
  have qn : q∣n := by
    have component := Finset.dvd_prod_of_mem (fun z => 1+z^n.factorization z) hp
    have root : q ∣ 1+p^n.factorization p := by simpa [pe, Nat.add_comm] using qe
    replace component := root.trans component
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at component
    exact (qp.out.dvd_mul.mp component).resolve_left
      (fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp.out Nat.prime_two).mp h))
  have q3 : q≠3 := by
    intro eq3
    have h : 3 ∣ p^e +1 := eq3 ▸ qe
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod,p3] at h
    simp at h
  have notd : ¬ q∣2*d := by
    intro imp
    have div : q ∣ 2*3^4*11 := imp.trans (Nat.mul_dvd_mul_left 2 h891)
    rcases qp.out.dvd_mul.mp div with div|div
    · rcases qp.out.dvd_mul.mp div with dv|dv
      · exact q2 ((Nat.prime_dvd_prime_iff_eq qp.out Nat.prime_two).mp dv)
      · exact q3 ((Nat.prime_dvd_prime_iff_eq qp.out (by decide)).mp (qp.out.dvd_of_dvd_pow dv))
    · have eq := (Nat.prime_dvd_prime_iff_eq qp.out (by decide : Nat.Prime 11)).mp div
      exact no11 (eq ▸ qn)
  have : NeZero ((2*d : ℕ) : ZMod q) := NeZero.of_not_dvd (ZMod q) notd
  have eq := (isRoot_cyclotomic_iff.mp rq).eq_orderOf
  have cop := (coprime_of_root_cyclotomic (by omega : 0<2*d) rq).symm
  have nonzero : (p : ZMod q)≠0 := mt (CharP.cast_eq_zero_iff _ _ _).mp (qp.out.coprime_iff_not_dvd.mp cop)
  exact ⟨q,qp.out,q1783,qn,qe,eq.symm,eq ▸ ZMod.orderOf_dvd_card_sub_one nonzero⟩

theorem count_away_1783 {n p e k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (pe : n.factorization p=e) (hodd : Odd e) (podd : Odd p) (p3 : p%3=1)
    (no11 : ¬11∣n) (hbig : 1784 < p) (hsimple : ¬1783^2 ∣ p^e+1) (he : k∣e) (h891 : k∣891) :
    (k.divisors.erase 1).card ≤ (n.primeFactors.filter (fun q => q ≠ 1783 ∧ q∣p^e+1)).card := by
  classical
  have one : ∀ d ∈ k.divisors.erase 1, ∃ q ∈ n.primeFactors.filter (fun q => q ≠ 1783 ∧ q∣p^e+1),
      orderOf (p : ZMod q)=2*d := by
    intro d hd
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hd
    have dvd := Nat.dvd_of_mem_divisors mem
    have pos := Nat.pos_of_mem_divisors mem
    obtain ⟨q,qp,q1783,qn,qe,ord,-⟩ := layers_away_1783 hn hp pe hodd podd p3 no11 hbig hsimple
      (by omega) (dvd.trans he) (dvd.trans h891)
    exact ⟨q,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,qn,hn.2.ne'⟩,q1783,qe⟩,ord⟩
  choose! Q Qmem Qord using one
  refine Finset.card_le_card_of_injOn Q (fun d hd => Qmem d hd) ?_
  intro x hx y hy same
  have ex := Qord x hx
  rw [same,Qord y hy] at ex
  omega
end Donor1783

open scoped BigOperators

namespace Donor1783

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem small_shape_eq_991 {r : ℕ} (hlo : 651 ≤ r) (hhi : r < 2626) (hr : r.Prime)
    (hallowed : ∀ q ∈ (r + 1).primeFactors, q ≠ 2 → q ∈ ({19, 31, 991} : Finset ℕ))
    (hsimple : ∀ q ∈ (r + 1).primeFactors, q ≠ 2 → (r + 1).factorization q = 1) : r = 991 := by
  classical
  let D := (r + 1).primeFactors.erase 2
  let i := (r + 1).factorization 2
  have hrOdd := hr.eq_two_or_odd.resolve_left (by omega : r ≠ 2)
  have hEven : 2 ∣ r + 1 := by omega
  have hpos : r + 1 ≠ 0 := by omega
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hEven, hpos⟩
  have hdecomp : insert 2 D = (r + 1).primeFactors := Finset.insert_erase h2mem
  have hnot : 2 ∉ D := fun h => (Finset.mem_erase.mp h).1 rfl
  have hsub : D ⊆ ({19, 31, 991} : Finset ℕ) := fun q hq =>
    hallowed q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1
  have hFactProd : ∏ q ∈ (r + 1).primeFactors, q ^ (r + 1).factorization q = r + 1 := by
    rw [← Nat.support_factorization]
    exact Nat.factorization_prod_pow_eq_self hpos
  have hshape : r + 1 = 2 ^ i * ∏ q ∈ D, q := by
    conv_lhs => rw [← hFactProd]
    rw [← hdecomp, Finset.prod_insert hnot]
    congr 1
    apply Finset.prod_congr rfl
    intro q hq
    rw [hsimple q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1, pow_one]
  have hi : 1 ≤ i := (Nat.prime_two.dvd_iff_one_le_factorization hpos).mp hEven
  have h2 : (2 : ℕ) ^ i ≤ r + 1 := by
    rw [hshape]
    exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun q hq =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2).pos)
  have hi12 : i < 12 := by
    by_contra! h
    have hm := Nat.pow_le_pow_right (by decide : 0 < 2) h
    norm_num at hm
    omega
  have cert : ∀ A ∈ ({19, 31, 991} : Finset ℕ).powerset, ∀ e ∈ Finset.range 12,
      let p := 2 ^ e * (∏ q ∈ A, q) - 1
      651 ≤ p → p < 2626 → p.Prime → p = 991 := by decide +kernel
  have hc := cert D (Finset.mem_powerset.mpr hsub) i (Finset.mem_range.mpr hi12)
  dsimp only at hc
  rw [← hshape, Nat.add_sub_cancel] at hc
  exact hc hlo hhi hr

/-- The only nonfixed prime below 2626 allowed by the successor restrictions is 991. -/
theorem small_nonfixed_eq_991 {N : Finset ℕ}
    (hmin : ∀ r ∈ N, r.Prime → r ≠ 2 → r < 651 →
      r ∈ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ))
    (hstep : ∀ r ∈ N, r.Prime → r ≠ 2 → r < 2626 →
      r ∉ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ r + 1 →
        q ∈ N ∧ q ∉ ({3, 5, 7, 223, 1783} : Finset ℕ) ∧ (q < 2626 → ¬ q ^ 2 ∣ r + 1)) :
    ∀ r ∈ N, r.Prime → r ≠ 2 → r < 2626 →
      r ∉ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ) → r = 991 := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr hprime h2 hlarge hnonfixed
    have hlow : 651 ≤ r := by
      by_contra! h
      exact hnonfixed (hmin r hr hprime h2 h)
    have child (q : ℕ) (hq : q ∈ (r + 1).primeFactors) (hq2 : q ≠ 2) :
        q ∈ N ∧ q ∉ ({3, 5, 7, 223, 1783} : Finset ℕ) ∧ q < r ∧ ¬ q ^ 2 ∣ r + 1 := by
      obtain ⟨qp, hd, _⟩ := Nat.mem_primeFactors.mp hq
      obtain ⟨hqN, hqSat, hqSq⟩ := hstep r hr hprime h2 hlarge hnonfixed q qp hq2 hd
      have hqOdd := qp.eq_two_or_odd.resolve_left hq2
      have hrOdd := hprime.eq_two_or_odd.resolve_left h2
      have hlt : q < r := by
        obtain ⟨u, hu⟩ := hd
        by_cases hu0 : u = 0
        · simp [hu0] at hu
        by_cases hu1 : u = 1
        · simp only [hu1, mul_one] at hu
          omega
        have h2u : 2 ≤ u := by omega
        have hle := Nat.mul_le_mul_left q h2u
        rw [← hu] at hle
        have := qp.two_le
        omega
      exact ⟨hqN, hqSat, hlt, hqSq (hlt.trans hlarge)⟩
    apply small_shape_eq_991 hlow hlarge hprime
    · intro q hq hq2
      obtain ⟨hqN, hnotsat, hlt, _⟩ := child q hq hq2
      by_cases hfixed : q ∈ ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hfixed hnotsat ⊢
        tauto
      · have heq := ih q hlt hqN (Nat.prime_of_mem_primeFactors hq) hq2 (hlt.trans hlarge) hfixed
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr heq))))
    · intro q hq hq2
      obtain ⟨qp, hqd, hnz⟩ := Nat.mem_primeFactors.mp hq
      have hfac := (qp.dvd_iff_one_le_factorization hnz).mp hqd
      have hlt := mt (qp.pow_dvd_iff_le_factorization hnz).mpr (child q hq hq2).2.2.2
      omega

end Donor1783

open scoped BigOperators

namespace OMA.P1783ExtraLayers

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem simple_of_small {n q B : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hfloor : ∀ z ∈ S, B ≤ z) (hq : q.Prime) (h2 : q ≠ 2)
    (hqN : q ∣ n) (hsmall : q < B) :
    n.factorization q = 1 ∧ ¬q^2 ∣ n := by
  have nosq : ¬q^2 ∣ n := by
    intro hs
    have hlt := hfloor q ((hS q).mpr ⟨hq,h2,hs⟩)
    omega
  have hpos := hq.factorization_pos_of_dvd hn.2.ne' hqN
  have hlow : ¬2 ≤ n.factorization q := fun h =>
    nosq ((hq.pow_dvd_iff_le_factorization hn.2.ne').mpr h)
  exact ⟨by omega, nosq⟩

private theorem square_transfer {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (h2 : q ≠ 2)
    (h : q^2 ∣ p^n.factorization p+1) : q^2 ∣ n := by
  have component := Finset.dvd_prod_of_mem (fun z => 1+z^n.factorization z) hp
  have hd := (show q^2 ∣ 1+p^n.factorization p by simpa only [Nat.add_comm] using h).trans component
  rw [prod_eq_two_mul hn] at hd
  have cop := (Nat.coprime_primes hq Nat.prime_two).mpr h2
  exact (cop.pow_left 2).dvd_of_dvd_mul_left hd

-- This is the collision argument from the parent, whose declaration is private.
private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa only [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa only [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)


private theorem shifted_prime_transfer {n r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (h : q ∣ r^n.factorization r+1) : q ∣ n := by
  have prodDvd := Finset.dvd_prod_of_mem (fun z => 1+z^n.factorization z) hr
  have hd := (show q ∣ 1+r^n.factorization r by simpa only [Nat.add_comm] using h).trans prodDvd
  rw [prod_eq_two_mul hn] at hd
  exact (hq.dvd_mul.mp hd).resolve_left (fun d =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d))

private theorem low_support {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (hfloor : ∀ z ∈ S, 2626 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h1783 : 1783 ∈ n.primeFactors)
    (hp : p ∈ S) (hsource : 1783 ∣ p^n.factorization p+1) :
    ∀ r ∈ n.primeFactors, r.Prime → r ≠ 2 → r < 2626 →
      r ∈ ({3,5,7,19,31,223,1783,991} : Finset ℕ) := by
  have h1783N := Nat.dvd_of_mem_primeFactors h1783
  have ground (r : ℕ) (hr : r ∈ ({3,5,7,19,31,223,1783} : Finset ℕ)) :
      r.Prime ∧ r ≠ 2 ∧ r < 2626 ∧ r ∣ n := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      refine ⟨by norm_num,by decide,by decide,by assumption⟩
  have fixed (r : ℕ) (hr : r ∈ ({3,5,7,19,31,223,1783} : Finset ℕ)) :
      r ∈ n.primeFactors ∧ n.factorization r = 1 := by
    obtain ⟨pr,h2,hrL,hrN⟩ := ground r hr
    exact ⟨Nat.mem_primeFactors.mpr ⟨pr,hrN,hn.2.ne'⟩,
      (simple_of_small hn hS hfloor pr h2 hrN hrL).1⟩
  have hpMem : p ∈ n.primeFactors := by
    obtain ⟨pr,_,d⟩ := (hS p).mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p two_ne_zero).trans d,hn.2.ne'⟩
  have pBig := hfloor p hp
  have hmin (r : ℕ) (hr : r ∈ n.primeFactors) (pr : r.Prime)
      (r2 : r ≠ 2) (rl : r < 651) : r ∈ ({3,5,7,19,31,223,1783} : Finset ℕ) := by
    by_contra hnf
    have hsimple := simple_of_small hn hS hfloor pr r2
      (Nat.dvd_of_mem_primeFactors hr) (rl.trans (by decide : 651 < 2626))
    have ge := OMA.P1783.simple_prime_ge_651 hn fixed hr hnf hsimple.1
    exact (not_le_of_gt rl) ge
  have hstep (r : ℕ) (hr : r ∈ n.primeFactors) (pr : r.Prime)
      (r2 : r ≠ 2) (rl : r < 2626) (hnf : r ∉ ({3,5,7,19,31,223,1783} : Finset ℕ))
      (q : ℕ) (qp : q.Prime) (q2 : q ≠ 2) (hd : q ∣ r+1) :
      q ∈ n.primeFactors ∧ q ∉ ({3,5,7,223,1783} : Finset ℕ) ∧
        (q < 2626 → ¬q^2 ∣ r+1) := by
    have rSimple := (simple_of_small hn hS hfloor pr r2 (Nat.dvd_of_mem_primeFactors hr) rl).1
    have src : q ∣ r^n.factorization r+1 := by rwa [rSimple,pow_one]
    have qN := shifted_prime_transfer hn hr qp q2 src
    have qSmall (hq : q < 2626) : ¬q^2 ∣ n := (simple_of_small hn hS hfloor qp q2 qN hq).2
    have noFixed (s : ℕ) (hs : s ∈ ({3,5,7,19,31,223,1783} : Finset ℕ))
        (hq : q < 2626) (hqs : q ∣ s+1) : False := by
      have hne : r ≠ s := fun e => hnf (e.symm ▸ hs)
      exact (collision hn hr (fixed s hs).1 hne (fixed s hs).2 qp q2 (qSmall hq) hqs) src
    refine ⟨Nat.mem_primeFactors.mpr ⟨qp,qN,hn.2.ne'⟩, ?_, ?_⟩
    · intro hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl
      · exact noFixed 5 (by decide) (by decide) (by decide)
      · exact noFixed 19 (by decide) (by decide) (by decide)
      · exact noFixed 223 (by decide) (by decide) (by decide)
      · exact noFixed 1783 (by decide) (by decide) (by decide)
      · have ne : p ≠ r := (ne_of_lt (lt_of_lt_of_le rl pBig)).symm
        exact (collision hn hpMem hr ne rSimple qp q2 (qSmall (by decide)) hd) hsource
    · intro hq hd2
      apply qSmall hq
      exact square_transfer hn hr qp q2 (by simpa only [rSimple,pow_one] using hd2)
  intro r hr pr r2 rl
  by_cases hh : r ∈ ({3,5,7,19,31,223,1783} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hh ⊢
    tauto
  · have heq := Donor1783.small_nonfixed_eq_991 hmin hstep r hr pr r2 rl hh
    rw [heq]
    decide

set_option maxHeartbeats 1200000 in
theorem extra_layer_data {n p k : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (hfloor : ∀ z ∈ S, 2626 ≤ z)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h1783 : 1783 ∈ n.primeFactors)
    (hp : p ∈ S) (hp3 : p % 3 = 1) (hodd : Odd (n.factorization p))
    (hsource : 1783 ∣ p^n.factorization p+1)
    (hkD : k ∣ 891) (hkE : k ∣ n.factorization p) :
    n.factorization 1783 = 1 ∧
      (991 ∈ n.primeFactors → ¬31 ∣ p^n.factorization p+1) ∧
      ∀ d ∈ k.divisors.erase 1, ∃ q ∈ n.primeFactors,
        q ≠ 1783 ∧ q ≠ 223 ∧ (q = 19 ∨ q = 31 ∨ q = 991 ∨ 2626 ≤ q) ∧
        q ∣ p^n.factorization p+1 ∧ orderOf (p : ZMod q) = 2*d ∧ 2*d ∣ q-1 := by
  obtain ⟨hpPrime, hp2, hpSquare⟩ := (hS p).mp hp
  have pBig : 1784 < p := lt_of_lt_of_le (by decide) (hfloor p hp)
  have hpMem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hpPrime,(dvd_pow_self p two_ne_zero).trans hpSquare,hn.2.ne'⟩
  have pOdd := hpPrime.odd_of_ne_two hp2
  have no11 : ¬11 ∣ n := by
    intro h
    have cases := hsmall 11 (by decide) h (by decide)
    clear * - cases
    omega
  have pr1783 : Nat.Prime 1783 := by norm_num
  have pr223 : Nat.Prime 223 := by norm_num
  have hs1783 := simple_of_small hn hS hfloor pr1783 (by decide)
    (Nat.dvd_of_mem_primeFactors h1783) (by decide)
  have hs223 := simple_of_small hn hS hfloor pr223 (by decide) h223 (by decide)
  have hs7 := simple_of_small hn hS hfloor Nat.prime_seven (by decide) h7 (by decide)
  have h223Mem : 223 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨pr223,h223,hn.2.ne'⟩
  have hsimple : ¬1783^2 ∣ p^n.factorization p+1 :=
    fun h => hs1783.2 (square_transfer hn hpMem pr1783 (by decide) h)
  have hsmallSupport := low_support hn hS hfloor h3 h5 h7 h19 h31 h223 h1783 hp hsource
  have h991 (hr : 991 ∈ n.primeFactors) : ¬31 ∣ p^n.factorization p+1 := by
    have hrSimple := (simple_of_small hn hS hfloor (by norm_num : Nat.Prime 991) (by decide)
      (Nat.dvd_of_mem_primeFactors hr) (by decide)).1
    have pr31 : Nat.Prime 31 := by norm_num
    have no31Sq := (simple_of_small hn hS hfloor pr31 (by decide) h31 (by decide)).2
    have ne : p ≠ 991 := (ne_of_lt (lt_of_lt_of_le (by decide : 991 < 2626) (hfloor p hp))).symm
    exact collision hn hpMem hr ne hrSimple pr31 (by decide) no31Sq (by decide)
  refine ⟨hs1783.1, h991, ?_⟩
  intro d hd
  obtain ⟨hdNe, hdMem⟩ := Finset.mem_erase.mp hd
  have hdK := Nat.dvd_of_mem_divisors hdMem
  have hdPos := Nat.pos_of_mem_divisors hdMem
  have hd1 : 1 < d := by omega
  have hdOdd : ¬2 ∣ d := fun h => (by decide : ¬2 ∣ 891) (h.trans (hdK.trans hkD))
  have hd3 : 3 ≤ d := by clear * - hd1 hdOdd; omega
  obtain ⟨q,hq,hq1783,hqN,hqSource,hOrder,hOrdDiv⟩ :=
    Donor1783.layers_away_1783 hn hpMem rfl hodd pOdd hp3 no11 pBig hsimple hd1
      (hdK.trans hkE) (hdK.trans hkD)
  have hqSafe : q ≠ 223 := by
    intro eq
    subst q
    have ne : p ≠ 1783 := (ne_of_lt (lt_trans (by decide : 1783 < 1784) pBig)).symm
    exact (collision hn hpMem h1783 ne hs1783.1 pr223 (by decide)
      hs223.2 (by decide)) hqSource
  have hqNot7 : q ≠ 7 := by
    intro eq
    subst q
    have ne : p ≠ 223 := (ne_of_lt (lt_trans (by decide : 223 < 1784) pBig)).symm
    exact (collision hn hpMem h223Mem ne hs223.1 Nat.prime_seven (by decide)
      hs7.2 (by decide)) hqSource
  have pos : 0 < q-1 := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) hq.two_le)
  have orderLe := Nat.le_of_dvd pos hOrdDiv
  have qMem := Nat.mem_primeFactors.mpr ⟨hq,hqN,hn.2.ne'⟩
  have hqClass : q = 19 ∨ q = 31 ∨ q = 991 ∨ 2626 ≤ q := by
    by_cases hqSmall : q < 2626
    · have q2 : q ≠ 2 := by clear * - orderLe hd3; omega
      have choices := hsmallSupport q qMem hq q2 hqSmall
      simp only [Finset.mem_insert, Finset.mem_singleton] at choices
      clear * - choices hd3 orderLe hqNot7 hqSafe hq1783
      omega
    · exact Or.inr (Or.inr (Or.inr (Nat.le_of_not_gt hqSmall)))
  exact ⟨q, qMem,
    hq1783, hqSafe, hqClass, hqSource, hOrder, hOrdDiv⟩

end OMA.P1783ExtraLayers

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H2_R1

private theorem div_891_of_mem {k : ℕ}
    (h : k ∈ ({3,9,11,27,33,81,99,297,891} : Finset ℕ)) : k ∣ 891 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem order_partition {k : ℕ}
    (h : k ∈ ({3,9,11,27,33,81,99,297,891} : Finset ℕ)) :
    k ∈ ({3,9,27,81} : Finset ℕ) ∨ k ∈ ({11,33,99,297,891} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at *
  tauto


def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    223 ∣ n →
    2 ≤ S.card → 1783 ∈ n.primeFactors → n.factorization 1783 = 1 →
    (∃ p ∈ S,
      let k := orderOf ((p : ZMod 1783)^2)
      2626 ≤ p ∧ 1783 ∣ p^n.factorization p+1 ∧ Odd (n.factorization p) ∧
      ¬1783 ∣ n.factorization p ∧ p % 3 = 1 ∧ ¬1783 ∣ p+1 ∧
      k ∈ ({3,9,27,81} : Finset ℕ) ∧ k ∣ n.factorization p ∧
      (991 ∈ n.primeFactors → ¬31 ∣ p^n.factorization p+1) ∧
      ∀ d ∈ k.divisors.erase 1, ∃ q ∈ n.primeFactors,
        q ≠ 1783 ∧ q ≠ 223 ∧ (q = 19 ∨ q = 31 ∨ q = 991 ∨ 2626 ≤ q) ∧
        q ∣ p^n.factorization p+1 ∧ orderOf (p : ZMod q) = 2*d ∧ 2*d ∣ q-1) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    223 ∣ n →
    2 ≤ S.card → 1783 ∈ n.primeFactors → n.factorization 1783 = 1 →
    (∃ p ∈ S,
      let k := orderOf ((p : ZMod 1783)^2)
      2626 ≤ p ∧ 1783 ∣ p^n.factorization p+1 ∧ Odd (n.factorization p) ∧
      ¬1783 ∣ n.factorization p ∧ p % 3 = 1 ∧ ¬1783 ∣ p+1 ∧
      k ∈ ({11,33,99,297,891} : Finset ℕ) ∧ k ∣ n.factorization p ∧
      (991 ∈ n.primeFactors → ¬31 ∣ p^n.factorization p+1) ∧
      ∀ d ∈ k.divisors.erase 1, ∃ q ∈ n.primeFactors,
        q ≠ 1783 ∧ q ≠ 223 ∧ (q = 19 ∨ q = 31 ∨ q = 991 ∨ 2626 ≤ q) ∧
        q ∣ p^n.factorization p+1 ∧ orderOf (p : ZMod q) = 2*d ∧ 2*d ∣ q-1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.H2 := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS hsizes hw h4 h3 h5 h7 h19 hu h16 h64 h31 hsmall h223 hcase hdon
  obtain ⟨p,hp,hsrc,hodd,he1783,hp3,hnotLin,hOrd,hOrdExp⟩ := hdon
  let k := orderOf ((p : ZMod 1783)^2)
  change k ∣ n.factorization p at hOrdExp
  obtain ⟨z,hz,_,hzmod⟩ := (hu S (Finset.Subset.rfl)
    (fun z hz => ⟨((hS z).mp hz).1, (hsizes z hz).1, (hsizes z hz).2⟩) hw).1
  have hcard := OMA.P1783.support_card_ge_two_of_residue_witnesses hp hz hp3 hzmod
  have lower (q : ℕ) (hq : q ∈ S) : 2626 ≤ q := by
    have bound := OMA.P1783.weighted_prime_floor (fun z hz => (hsizes z hz).2) hw hq
    clear * - bound hcard
    omega
  have hpLarge := lower p hp
  have hkD : k ∣ 891 := div_891_of_mem hOrd
  obtain ⟨hOne,h991,extra⟩ := OMA.P1783ExtraLayers.extra_layer_data hn hS lower hsmall
    h3 h5 h7 h19 h31 h223 hcase.1 hp hp3 hodd hsrc hkD hOrdExp
  rcases order_partition hOrd with ph | ph
  · exact (ha n hn hns S hS hsizes hw h4 h3 h5 h7 h19 hu h16 h64 h31 hsmall h223
      hcard hcase.1 hOne ⟨p,hp,hpLarge,hsrc,hodd,he1783,hp3,hnotLin,ph,hOrdExp,h991,extra⟩).trans
      (le_max_left _ _)
  · exact (hb n hn hns S hS hsizes hw h4 h3 h5 h7 h19 hu h16 h64 h31 hsmall h223
      hcard hcase.1 hOne ⟨p,hp,hpLarge,hsrc,hodd,he1783,hp3,hnotLin,ph,hOrdExp,h991,extra⟩).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H2_R1
