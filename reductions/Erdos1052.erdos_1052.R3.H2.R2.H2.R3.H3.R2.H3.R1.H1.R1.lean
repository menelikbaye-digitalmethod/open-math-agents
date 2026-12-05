import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1
import Mathlib

/-!
The binary exponent splits into its residue classes 0 and 2 modulo 4.
One new step classifies all solutions in the latter class with four simple
odd primes. For the former class, the proof forces the exact square 11².
Since 11²+1=2·61 and 61 is repeated, a further repeated prime distinct
from 11 and 61 must supply 61. The remaining bound counts primes outside
the seven known prime factors.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R1
open Finset Real
open OMA.R_Erdos1052_erdos_1052_R3_H2_R2 (ucnt1052_formula)

theorem euler : HasProd (fun p : Nat.Primes => (1:ℝ) + 1/(p:ℝ)^2) (15 / Real.pi^2) := by
  have h2 := riemannZeta_eulerProduct_hasProd (s := 2) (by norm_num)
  have h4 := riemannZeta_eulerProduct_hasProd (s := 4) (by norm_num)
  rw [riemannZeta_two] at h2
  rw [riemannZeta_four] at h4
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have C := h2.div₀ h4 (div_ne_zero (pow_ne_zero _ hpi) (by norm_num))
  have localEq (p : Nat.Primes) :
      (1-(p:ℂ)^(-(2:ℂ)))⁻¹ / (1-(p:ℂ)^(-(4:ℂ)))⁻¹ =
      (((1:ℝ)+1/(p:ℝ)^2 : ℝ):ℂ) := by
    have hp : (p:ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
    have hp' : (1:ℝ) < (p:ℝ)^2 := by
      have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast p.2.two_le
      nlinarith
    have hn : ((p:ℂ)^2-1) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hp'.ne')
    rw [Complex.cpow_neg, Complex.cpow_neg]
    push_cast
    norm_num [Complex.cpow_ofNat]
    field_simp [hn, hp]
    ring
  have valEq : (Real.pi:ℂ)^2/6 / ((Real.pi:ℂ)^4/90) = ((15 / Real.pi^2 : ℝ):ℂ) := by
    push_cast
    field_simp
    ring
  simp_rw [localEq] at C
  rw [valEq] at C
  have C' := C
  change Filter.Tendsto _ _ _ at C' ⊢
  have H := (Complex.continuous_re.tendsto _).comp C'
  simpa only [Function.comp_def, ← Complex.ofReal_prod, Complex.ofReal_re] using H

theorem oddBound (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    ∏ p ∈ S, (1+1/(p:ℚ)^2) < (12159:ℚ)/10000 := by
  let P := (insert 2 S).subtype Nat.Prime
  have ha : (∏ p ∈ P, ((1:ℝ)+1/(p:ℝ)^2)) ≤ 15/Real.pi^2 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds euler
    filter_upwards [Filter.eventually_ge_atTop P] with T hT
    exact Finset.prod_le_prod_of_subset_of_one_le hT (fun p _ => by positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))
  have eq : (∏ p ∈ P, (1+1/(p:ℝ)^2)) =
      ∏ p ∈ insert 2 S, (1+1/(p:ℝ)^2) := by
    apply Finset.prod_subtype_of_mem (fun p : ℕ => (1:ℝ)+1/(p:ℝ)^2)
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact Nat.prime_two
    · exact (hS p h).1
  rw [eq, Finset.prod_insert (by intro h; exact (hS 2 h).2 rfl)] at ha
  have hp := Real.pi_gt_d6
  have hp2 : (3.141592 : ℝ)^2 < Real.pi^2 := by nlinarith [sq_nonneg (Real.pi-3.141592)]
  have hb : 15 / Real.pi^2 < (5/4:ℝ)*(12159/10000) := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hz := ha.trans_lt hb
  norm_num at hz
  apply Rat.cast_lt (K := ℝ) |>.mp
  push_cast
  linarith

theorem simple_collision {n r p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hs : n.factorization r = 1)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hd : p ≠ q)
    (d1 : r ∣ 1+p^n.factorization p) (d2 : r ∣ 1+q^n.factorization q) : False := by
  let f := fun v => 1+v^n.factorization v
  have div : r^2 ∣ ∏ v ∈ n.primeFactors, f v := by
    rw [← mul_prod_erase _ f hp, ← mul_prod_erase _ f (mem_erase.mpr ⟨Ne.symm hd,hq⟩)]
    obtain ⟨a,ha⟩ : r ∣ f p := d1
    obtain ⟨b,hb⟩ : r ∣ f q := d2
    refine ⟨a*b*(((n.primeFactors.erase p).erase q).prod f),?_⟩
    rw [ha,hb]
    ring
  rw [show (∏ v ∈ n.primeFactors, f v) = 2*n from ucnt1052_formula n hn] at div
  have exp := (hr.pow_dvd_iff_le_factorization (by have := hn.2; positivity : 2*n≠0)).mp div
  have nd : ¬r ∣ 2 := fun d => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d)
  rw [Nat.factorization_mul (by decide : 2≠0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nd, hs] at exp
  omega

set_option maxHeartbeats 3000000 in
private theorem exactEleven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 12≤n.factorization 2)
    (support : ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))=({3,5,7,13}:Finset ℕ)) :
    n.factorization 11=2 := by
  let mass (p e : ℕ) : ℚ := 1 + 1/(p:ℚ)^e
  let loss (p : ℕ) : ℚ := mass p 3 / mass p 2
  let gain (p : ℕ) : ℚ := (p:ℚ)*((p:ℚ)+1)/((p:ℚ)^2+1)
  let odds (n : ℕ) := n.primeFactors.erase 2
  let simple (n : ℕ) := (odds n).filter (fun p => n.factorization p = 1)
  let set13 : Finset ℕ := {3,5,7,13}
  have gain_nonneg (p : ℕ) : 0 ≤ gain p := by unfold gain; positivity
  have positive_mass (p e : ℕ) : 0 < mass p e := by unfold mass; positivity

  have one_le_mass (p e : ℕ) : 1 ≤ mass p e := by
    unfold mass
    exact le_add_of_nonneg_right (by positivity)

  have mass_le {p e b : ℕ} (hp : p.Prime) (hb : b ≤ e) : mass p e ≤ mass p b := by
    unfold mass
    have h : (1:ℚ) ≤ p := by exact_mod_cast hp.one_le
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity : (0:ℚ)<(p:ℚ)^b)
      (pow_le_pow_right₀ h hb)) 1

  have cancel_gain {p : ℕ} (hp : p.Prime) : mass p 2 * gain p = mass p 1 := by
    have h : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    unfold mass gain
    field_simp

  have cancel_loss (p : ℕ) : mass p 2 * loss p = mass p 3 := by
    unfold loss
    field_simp [(positive_mass p 2).ne']

  have prod_indicator {S U : Finset ℕ} (h : S ⊆ U) (f : ℕ → ℚ) :
      (∏ p ∈ U, if p ∈ S then f p else 1) = ∏ p ∈ S, f p := by
    rw [← prod_filter]
    congr 1
    ext p
    exact ⟨fun x => (mem_filter.mp x).2, fun x => mem_filter.mpr ⟨h x,x⟩⟩

  have envelope (S D : Finset ℕ) (e : ℕ → ℕ)
      (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ 0 < e p)
      (hD : ∀ p ∈ D, p.Prime ∧ p ≠ 2 ∧ (p ∈ S → 3 ≤ e p)) :
      (∏ p ∈ S, mass p (e p)) ≤ (12159/10000 : ℚ) *
        (∏ p ∈ S.filter (fun p => e p = 1), gain p) * ∏ p ∈ D, loss p := by
    let T := S.filter (fun p => e p = 1)
    let U := S ∪ D
    have sU : S ⊆ U := subset_union_left
    have dU : D ⊆ U := subset_union_right
    have tU : T ⊆ U := (filter_subset _ _).trans sU
    have hU : ∀ p ∈ U, p.Prime ∧ p ≠ 2 := by
      intro p hp
      rcases mem_union.mp hp with h | h
      · exact ⟨(hS p h).1, (hS p h).2.1⟩
      · exact ⟨(hD p h).1, (hD p h).2.1⟩
    have point (p : ℕ) (hp : p ∈ U) :
        (if p ∈ S then mass p (e p) else 1) ≤
          mass p 2 * (if p ∈ T then gain p else 1) * (if p ∈ D then loss p else 1) := by
      by_cases h : p ∈ S
      · rw [if_pos h]
        by_cases t : p ∈ T
        · have he := (mem_filter.mp t).2
          have nd : p ∉ D := fun hd => by have := (hD p hd).2.2 h; omega
          simp [t, nd, cancel_gain (hU p hp).1, he]
        · have he : e p ≠ 1 := fun h1 => t (mem_filter.mpr ⟨h,h1⟩)
          have ep := (hS p h).2.2
          rw [if_neg t, mul_one]
          by_cases d : p ∈ D
          · rw [if_pos d, cancel_loss]
            exact mass_le (hU p hp).1 ((hD p d).2.2 h)
          · rw [if_neg d, mul_one]
            exact mass_le (hU p hp).1 (by omega)
      · have t : p ∉ T := fun ht => h (mem_filter.mp ht).1
        rw [if_neg h, if_neg t, mul_one]
        by_cases d : p ∈ D
        · rw [if_pos d, cancel_loss]
          exact one_le_mass p 3
        · rw [if_neg d, mul_one]
          exact one_le_mass p 2
    have all := prod_le_prod (fun p (_ : p ∈ U) => show 0 ≤ (if p ∈ S then mass p (e p) else 1) by split_ifs <;> first | positivity | exact (positive_mass _ _).le) point
    simp only [prod_mul_distrib, prod_indicator sU, prod_indicator tU, prod_indicator dU] at all
    exact all.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (oddBound U hU).le
      (prod_nonneg fun p _ => gain_nonneg p)) (prod_nonneg fun p _ => div_nonneg (positive_mass p 3).le (positive_mass p 2).le))
  have odd_data {n p : ℕ} (h : p ∈ odds n) : p.Prime ∧ p ≠ 2 ∧ 0 < n.factorization p := by
    obtain ⟨h2,hmem⟩ := mem_erase.mp h
    refine ⟨Nat.prime_of_mem_primeFactors hmem,h2,?_⟩
    rwa [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]

  have mem_pf_of_pos {n p : ℕ} (h : 0 < n.factorization p) : p ∈ n.primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff, ← Nat.pos_iff_ne_zero]
  have full {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
      (∏ p ∈ n.primeFactors, mass p (n.factorization p)) = 2 := by
    have num : (∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p)) = 2*(n:ℚ) := by
      exact_mod_cast ucnt1052_formula n hn
    have den : (∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p) = (n:ℚ) := by
      exact_mod_cast (show ∏ p ∈ n.primeFactors, p^n.factorization p=n from Nat.prod_factorization_pow_eq_self hn.2.ne')
    have hq : (n:ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
    calc
      _ = ∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p := by
        refine prod_congr rfl fun p hp => ?_
        have h : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
        unfold mass
        field_simp
        ring
      _ = _ := by rw [prod_div_distrib, num, den]; field_simp

  have lower {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hb : 0 < b) (h : b ≤ padicValNat 2 n) :
      2/(mass 2 b) ≤ ∏ p ∈ odds n, mass p (n.factorization p) := by
    rw [← Nat.factorization_def n Nat.prime_two] at h
    have h2 : 2 ∈ n.primeFactors := mem_pf_of_pos (lt_of_lt_of_le hb h)
    have eq := (mul_prod_erase n.primeFactors (fun p => mass p (n.factorization p)) h2).trans (full hn)
    rw [div_le_iff₀ (positive_mass _ _), mul_comm, ←eq]
    exact mul_le_mul_of_nonneg_right (mass_le Nat.prime_two h) (prod_nonneg fun p _ => (positive_mass _ _).le)
  have H : simple n = set13 := support
  have sm5 : n.factorization 5 = 1 := (mem_filter.mp (show 5 ∈ simple n from H ▸ (show 5∈set13 from (by decide : 5∈({3,5,7,13}:Finset ℕ))))).2
  have lo := lower hn (by decide : 0<12) ((Nat.factorization_def n Nat.prime_two) ▸ ha)
  have v : 2 / mass 2 12 = (8192:ℚ)/4097 := by norm_num [mass]
  rw [v] at lo
  let C : Finset ℕ := {17,23,37}
  have block (p q : ℕ) (hp : p ∈ C) (hq : q ∈ C) (hnq : p ≠ q)
      (ep : n.factorization p = 2) (eq : n.factorization q = 2) : False := by
    have div (x : ℕ) (hx : x ∈ C) (ex : n.factorization x = 2) : 5 ∣ 1+x^n.factorization x := by
      rw [ex]
      simp only [C,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> decide
    exact simple_collision hn (by decide : Nat.Prime 5) (by decide) sm5
      (mem_pf_of_pos (by omega)) (mem_pf_of_pos (by omega)) hnq (div p hp ep) (div q hq eq)
  by_contra e11
  have rule (D : Finset ℕ) (hd : ∀ p ∈ D, p.Prime ∧ p≠2 ∧ p∉set13 ∧ n.factorization p≠2)
      (bad : (12159/10000 : ℚ)*(∏ p ∈ set13, gain p)*(∏ p ∈ D, loss p) < 8192/4097) : False := by
    have upper := envelope (odds n) D n.factorization (fun _ h => odd_data h) (by
      intro p hp
      obtain ⟨prime,not2,notS,notSq⟩ := hd p hp
      refine ⟨prime,not2,fun h => ?_⟩
      have he := (odd_data h).2.2
      have e1 : n.factorization p ≠ 1 := fun h1 => notS (H ▸ (mem_filter.mpr ⟨h,h1⟩ : p∈simple n))
      omega)
    change _ ≤ _ * (∏ p ∈ simple n, gain p) * _ at upper
    rw [H] at upper
    exact (not_lt_of_ge (lo.trans upper)) bad
  by_cases e17 : n.factorization 17 = 2
  · apply rule {11,23,37}
    · intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨by decide,by decide,by decide,e11⟩
      · exact ⟨by decide,by decide,by decide,block 17 23 (by decide) (by decide) (by decide) e17⟩
      · exact ⟨by decide,by decide,by decide,block 17 37 (by decide) (by decide) (by decide) e17⟩
    · dsimp only [set13, gain, loss, mass]
      decide +kernel
  · by_cases e23 : n.factorization 23=2
    · apply rule {11,17,37}
      · intro p hp
        simp only [mem_insert,mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨by decide,by decide,by decide,e11⟩
        · exact ⟨by decide,by decide,by decide,e17⟩
        · exact ⟨by decide,by decide,by decide,block 23 37 (by decide) (by decide) (by decide) e23⟩
      · dsimp only [set13, gain, loss, mass]
        decide +kernel
    · apply rule {11,17,23}
      · intro p hp
        simp only [mem_insert,mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨by decide,by decide,by decide,e11⟩
        · exact ⟨by decide,by decide,by decide,e17⟩
        · exact ⟨by decide,by decide,by decide,e23⟩
      · dsimp only [set13, gain, loss, mass]
        decide +kernel


theorem mem_pf_of_pos {n p : ℕ} (h : 0 < n.factorization p) : p ∈ n.primeFactors := by
  rwa [← Nat.support_factorization, Finsupp.mem_support_iff, ← Nat.pos_iff_ne_zero]

theorem residue11 {p e : ℕ} (ep : 0 < e) (h : 11 ∣ 1+p^e) :
    Odd e ∧ (p%11 = 10 ∨ 5∣e) := by
  have np : ¬11 ∣ p := by
    intro hp
    have t : 11 ∣ p^e := hp.trans (dvd_pow_self p (Nat.ne_of_gt ep))
    have := Nat.dvd_sub h t
    simp at this
  have fermat : p^10 ≡ 1 [MOD 11] := Nat.ModEq.pow_card_sub_one_eq_one (by decide : Nat.Prime 11)
    (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr np))
  have red : p^e ≡ (p%11)^(e%10) [MOD 11] := calc
    p^e = p^(e%10) * (p^10)^(e/10) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ (p%11)^(e%10) * 1^(e/10) [MOD 11] :=
      ((Nat.mod_modEq p 11).symm.pow _).mul (fermat.pow _)
    _ = _ := by simp
  have small := Nat.modEq_zero_iff_dvd.mp ((red.add_left 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
  have table : ∀ i : Fin 11, ∀ j : Fin 10, 11∣1+i.val^j.val →
      j.val%2=1 ∧ (i.val=10 ∨ j.val=5) := by decide +kernel
  obtain ⟨odd,hj⟩ := table ⟨_,Nat.mod_lt p (by decide)⟩ ⟨_,Nat.mod_lt e (by decide)⟩ small
  change e%10%2=1 at odd
  change p%11=10 ∨ e%10=5 at hj
  exact ⟨Nat.odd_iff.mpr (by omega), hj.imp_right (fun hh => by omega)⟩

theorem noFourth {p e : ℕ} (h : 61∣1+p^e) : ¬4∣e := by
  rintro ⟨k,rfl⟩
  rw [mul_comm 4 k,pow_mul] at h
  have table : ∀ i : Fin 61, ¬61∣1+i.val^4 := by decide +kernel
  exact table ⟨_,Nat.mod_lt (p^k) (by decide)⟩ (Nat.modEq_zero_iff_dvd.mp
    ((((Nat.mod_modEq (p^k) 61).pow 4).add_left 1).trans (Nat.modEq_zero_iff_dvd.mpr h)))

private theorem squaredSixtyOne {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))=({3,5,7,13}:Finset ℕ))
    (e11 : n.factorization 11=2) : 61^2∣n := by
  have d1 : 61 ∣ (1+11^n.factorization 11) := by rw [e11]; decide
  have d := d1.trans (dvd_prod_of_mem (fun p => 1+p^n.factorization p) (mem_pf_of_pos (by omega : 0 < n.factorization 11)))
  rw [ucnt1052_formula n hn] at d
  have pr : Nat.Prime 61 := by decide
  have dn := (pr.dvd_mul.mp d).resolve_left (by decide)
  have h := (pr.dvd_iff_one_le_factorization hn.2.ne').mp dn
  apply (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr
  have eq := support
  by_contra! small
  have hh : 61 ∈ ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1)) := mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,mem_pf_of_pos h⟩,by omega⟩
  rw [eq] at hh
  exact (by decide : 61 ∉ ({3,5,7,13}:Finset ℕ)) hh

private theorem givesEleven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))=({3,5,7,13}:Finset ℕ))
    (e11 : n.factorization 11=2) (hq : 4∣n.factorization 2) :
    ∃ p ∈ n.primeFactors.erase 2, 19≤p ∧ 3≤n.factorization p ∧ Odd (n.factorization p) ∧
      p%3=1 ∧ (p%11=10 ∨ 5∣n.factorization p) ∧ 11∣1+p^n.factorization p := by
  have dn : 11 ∣ n := ((by decide : Nat.Prime 11).dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)
  have dp : 11 ∣ ∏ p ∈ n.primeFactors, (1+p^n.factorization p) := by
    rw [ucnt1052_formula n hn]
    exact dvd_mul_of_dvd_right dn 2
  obtain ⟨p,hm,h⟩ := (Nat.prime_iff.mp (by decide : Nat.Prime 11)).exists_mem_finset_dvd dp
  have ep : 0 < n.factorization p := by
    rwa [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
  have ⟨odd,alt⟩ := residue11 ep h
  have p2 : p≠2 := by
    rintro rfl
    have := Nat.odd_iff.mp odd
    omega
  have po : p∈(n.primeFactors.erase 2) := mem_erase.mpr ⟨p2,hm⟩
  have hs := support
  have e1 : n.factorization p ≠ 1 := by
    intro he
    have ht : p∈((n.primeFactors.erase 2).filter (fun p => n.factorization p=1)) := mem_filter.mpr ⟨po,he⟩
    rw [hs] at ht
    simp only [mem_insert,mem_singleton] at ht
    rw [he,pow_one] at h
    rcases ht with rfl | rfl | rfl | rfl <;> norm_num at h
  have oddmod := Nat.odd_iff.mp odd
  have he3 : 3 ≤ n.factorization p := by omega
  have simp_mem (r : ℕ) (hr : r∈({3,5,7,13}:Finset ℕ)) : r∈((n.primeFactors.erase 2).filter (fun p => n.factorization p=1)) := hs ▸ hr
  have m3 := (mem_filter.mp (simp_mem 3 (by decide))).2
  have m5 := mem_filter.mp (simp_mem 5 (by decide))
  have p5 : p≠5 := fun hh => e1 (hh ▸ m5.2)
  have p3 : p≠3 := fun hh => e1 (hh ▸ m3)
  have hp := Nat.prime_of_mem_primeFactors hm
  have mod3 : p%3=1 := by
    have nd : ¬3∣p := fun h3 => p3 (((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h3).symm)
    have no : ¬3∣1+p := by
      intro h3
      have ds : 3∣1+p^n.factorization p := h3.trans (by simpa using odd.nat_add_dvd_pow_add_pow 1 p)
      exact simple_collision hn (by decide : Nat.Prime 3) (by decide) m3 hm (mem_erase.mp m5.1).2
        p5 ds (by rw [m5.2]; decide)
    omega
  have bound : 19 ≤ p := by
    by_contra! small
    have tab : ∀ i : Fin 19, i.val.Prime → i.val%3=1 → i.val∈({3,5,7,13}:Finset ℕ) := by decide
    have hp' := mem_filter.mp (simp_mem p (tab ⟨p,small⟩ hp mod3))
    exact e1 hp'.2
  exact ⟨p,po,bound,he3,odd,mod3,alt,h⟩

private theorem furtherSixtyOne {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))=({3,5,7,13}:Finset ℕ))
    (e11 : n.factorization 11=2) (hq : 4∣n.factorization 2) :
    ∃ p ∈ n.primeFactors.erase 2, p≠11 ∧ p≠61 ∧ 2≤n.factorization p ∧
      ¬4∣n.factorization p ∧ 61∣1+p^n.factorization p := by
  have dn := squaredSixtyOne hn support e11
  have hs := support
  let f := fun p => 1+p^n.factorization p
  let R := n.primeFactors.erase 11
  have mem11 : 11 ∈ n.primeFactors := mem_pf_of_pos (by omega)
  have bal : f 11 * R.prod f = 2*n := (mul_prod_erase _ f mem11).trans (ucnt1052_formula n hn)
  have eq11 : f 11 = 122 := by simp [f,e11]
  rw [eq11] at bal
  obtain ⟨m,hm⟩ := dn
  have div : 61∣R.prod f := ⟨m, by omega⟩
  obtain ⟨p,hp,hd⟩ := (Nat.prime_iff.mp (by decide : Nat.Prime 61)).exists_mem_finset_dvd div
  obtain ⟨p11,pm⟩ := mem_erase.mp hp
  have e : 0 < n.factorization p := by
    rwa [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
  have no4 := noFourth hd
  have p2 : p≠2 := by
    rintro rfl
    exact no4 hq
  have po : p∈(n.primeFactors.erase 2) := mem_erase.mpr ⟨p2,pm⟩
  have p61 : p≠61 := by
    rintro rfl
    change 61∣1+61^n.factorization 61 at hd
    have hdiv : 61∣61^n.factorization 61 := dvd_pow_self _ e.ne'
    have := Nat.dvd_sub hd hdiv
    simp at this
  have large : 2 ≤ n.factorization p := by
    by_contra! small
    have one : n.factorization p=1 := by omega
    have mem : p ∈ ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1)) := mem_filter.mpr ⟨po,one⟩
    rw [hs] at mem
    simp only [mem_insert,mem_singleton] at mem
    change 61∣1+p^n.factorization p at hd
    rw [one,pow_one] at hd
    rcases mem with rfl | rfl | rfl | rfl <;> norm_num at hd
  exact ⟨p,po,p11,p61,large,no4,hd⟩

/-- Classification at binary exponents congruent to two modulo four.
The odd part may have repeated prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1)).card=4 →
    n.factorization 2 % 4=2 → n=87360

/-- Bound the support outside the seven fixed primes in the remaining case.
The two arithmetic conditions specify further sources of 11 and 61. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 12≤n.factorization 2 →
    4∣n.factorization 2 →
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))=({3,5,7,13}:Finset ℕ) →
    n.factorization 11=2 → 61^2∣n →
    (∃ p ∈ n.primeFactors.erase 2, 19≤p ∧ 3≤n.factorization p ∧ Odd (n.factorization p) ∧
      p%3=1 ∧ (p%11=10 ∨ 5∣n.factorization p) ∧ 11∣1+p^n.factorization p) →
    (∃ p ∈ n.primeFactors.erase 2, p≠11 ∧ p≠61 ∧ 2≤n.factorization p ∧
      ¬4∣n.factorization p ∧ 61∣1+p^n.factorization p) →
    (∀ q ∈ n.primeFactors, q∉({3,5,7,13}:Finset ℕ) →
      ¬3∣1+q^n.factorization q ∧ ¬7∣1+q^n.factorization q) →
    (64*((2:ℚ)^n.factorization 2+1)*
      (∏ p ∈ (n.primeFactors.erase 2) \ ({3,5,7,13}:Finset ℕ),(1+1/(p:ℚ)^n.factorization p)) =
        65*(2:ℚ)^n.factorization 2) →
    (n.primeFactors \ ({2,3,5,7,11,13,61}:Finset ℕ)).card≤K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1.H1 := by
  intro small remaining
  obtain ⟨K, bound⟩ := remaining
  refine ⟨K+7,?_⟩
  intro n hn ha even support _ _ sieve balance
  have four : 4∣n.factorization 2 := by
    by_contra no
    have residue : n.factorization 2%4 = 2 := by obtain ⟨k,hk⟩ := even; omega
    have card : ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1)).card=4 := by rw [support]; decide
    have eq := small n hn card residue
    rw [eq] at ha
    have six : (87360:ℕ).factorization 2 = 6 := by rw [Nat.factorization_def _ Nat.prime_two]; decide +kernel
    omega
  have e := exactEleven hn ha support
  have tail := bound n hn ha four support e (squaredSixtyOne hn support e)
    (givesEleven hn support e four) (furtherSixtyOne hn support e four) sieve balance
  let T : Finset ℕ := {2,3,5,7,11,13,61}
  have part := Finset.card_sdiff_add_card_inter n.primeFactors T
  have head : (n.primeFactors ∩ T).card ≤ 7 := (Finset.card_le_card Finset.inter_subset_right).trans_eq (by decide : T.card=7)
  change (n.primeFactors \ T).card≤K at tail
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R1
