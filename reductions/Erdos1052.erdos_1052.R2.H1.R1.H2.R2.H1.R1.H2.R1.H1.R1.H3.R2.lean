import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Odd exits from repeated-prime subsets

Two simple suppliers commit at least two copies of each repeated prime in
the counted set to suppliers outside that set. The remaining internal
valuation capacity is too small to contain all the odd parts of the shifts.
Every counted prime thus reaches a simple prime or a repeated prime outside
the counted set.
-/

-- Credit: @cfopuser
-- Uses: #92431

open scoped BigOperators

open scoped BigOperators

namespace OMA.DualSimpleExports

theorem odd_valuation_balance {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2)
    (hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n) :
    (∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization p) = n.factorization p := by
  have hnone : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hsum (s : Finset ℕ) :
      (∏ q ∈ s, (1 + q ^ n.factorization q)).factorization p =
        ∑ q ∈ s, (1 + q ^ n.factorization q).factorization p := by
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro q s hq ih
      have hq0 : 1 + q ^ n.factorization q ≠ 0 := by positivity
      have hs0 : ∏ r ∈ s, (1 + r ^ n.factorization r) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ => by positivity
      rw [Finset.prod_insert hq, Finset.sum_insert hq, Nat.factorization_mul hq0 hs0,
        Finsupp.add_apply, ih]
  rw [← hsum, hprod, Nat.factorization_mul (by decide : 2 ≠ 0) hn, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnone, zero_add]

theorem repeated_internal_capacity {n p : ℕ} {U : Finset ℕ} (hn : n ≠ 0)
    (hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hU : ∀ q ∈ U, q ∈ n.primeFactors ∧ n.factorization q ≠ 1)
    {p₁ p₂ : ℕ} (hp₁ : p₁ ∈ n.primeFactors) (hp₂ : p₂ ∈ n.primeFactors)
    (hne : p₁ ≠ p₂) (he₁ : n.factorization p₁ = 1) (he₂ : n.factorization p₂ = 1)
    (hd₁ : p ∣ p₁ + 1) (hd₂ : p ∣ p₂ + 1) :
    (∑ q ∈ U, (1 + q ^ n.factorization q).factorization p) ≤ n.factorization p - 2 := by
  let v (q : ℕ) := (1 + q ^ n.factorization q).factorization p
  have hn₁ : p₁ ∉ U := fun h => (hU p₁ h).2 he₁
  have hn₂ : p₂ ∉ U := fun h => (hU p₂ h).2 he₂
  have hsub : insert p₁ (insert p₂ U) ⊆ n.primeFactors :=
    Finset.insert_subset_iff.mpr ⟨hp₁, Finset.insert_subset_iff.mpr ⟨hp₂, fun q hq => (hU q hq).1⟩⟩
  have hcap : (∑ q ∈ insert p₁ (insert p₂ U), v q) ≤ ∑ q ∈ n.primeFactors, v q :=
    Finset.sum_le_sum_of_subset hsub
  have hiv₁ : 0 < v p₁ := hp.factorization_pos_of_dvd (by positivity) (by
    rw [he₁, pow_one, add_comm]
    exact hd₁)
  have hiv₂ : 0 < v p₂ := hp.factorization_pos_of_dvd (by positivity) (by
    rw [he₂, pow_one, add_comm]
    exact hd₂)
  have hn₁' : p₁ ∉ insert p₂ U := by simp [hne, hn₁]
  have hbudget : (∑ q ∈ n.primeFactors, v q) = n.factorization p :=
    odd_valuation_balance hn hp hp2 hprod
  rw [Finset.sum_insert hn₁', Finset.sum_insert hn₂, hbudget] at hcap
  change (∑ q ∈ U, v q) ≤ _
  omega

theorem odd_shift_factor_support {n q p : ℕ}
    (hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hn : n ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q ∈ n.primeFactors) (hd : p ∣ 1 + q ^ n.factorization q) :
    p ∈ n.primeFactors := by
  have hfac : p ∣ (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)) :=
    hd.trans (Finset.dvd_prod_of_mem (fun s : ℕ => 1 + s ^ n.factorization s) hq)
  rw [hprod] at hfac
  have hnot : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  exact Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_mul.mp hfac).resolve_left hnot, hn⟩

end OMA.DualSimpleExports

namespace OMA.DualSimpleRepeated

private theorem odd_shift_quotient {q : ℕ} (hq : q % 2 = 1) (k : ℕ) :
    ∃ z : ℕ, z % 2 = 1 ∧ 1 + q ^ (2 * k + 1) = (1 + q) * z := by
  have hpred : (q - 1) % 2 = 0 := by omega
  have hsquare : 1 + (1 + q) * (q - 1) = q ^ 2 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    rw [hd, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  induction k with
  | zero => exact ⟨1, by decide, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz, h⟩ := ih
    refine ⟨z + q ^ (2 * k + 1) * (q - 1), ?_, ?_⟩
    · rw [Nat.add_mod, Nat.mul_mod, hz, hpred, mul_zero, Nat.zero_mod, add_zero]
    · calc
        1 + q ^ (2 * (k + 1) + 1) = 1 + q ^ (2 * k + 1) * q ^ 2 := by
          rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, pow_add]
        _ = (1 + q ^ (2 * k + 1)) + (1 + q) * (q ^ (2 * k + 1) * (q - 1)) := by
          conv_lhs => rw [← hsquare]
          ring
        _ = (1 + q) * (z + q ^ (2 * k + 1) * (q - 1)) := by rw [h, mul_add]

theorem two_factorization_odd_shift_odd_exponent {q e : ℕ} (hq : q % 2 = 1)
    (he : e % 2 = 1) : (1 + q ^ e).factorization 2 = (1 + q).factorization 2 := by
  obtain ⟨k, hk⟩ := Nat.odd_iff.mpr he
  obtain ⟨z, hz, hprod⟩ := odd_shift_quotient hq k
  have hEq : e = 2 * k + 1 := by omega
  rw [hEq, hprod, Nat.factorization_mul (by omega) (by omega : z ≠ 0), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ z by omega), add_zero]

theorem two_factorization_odd_shift_even_exponent {q e : ℕ} (hq : q % 2 = 1)
    (he : e % 2 = 0) : (1 + q ^ e).factorization 2 = 1 := by
  obtain ⟨k, hk⟩ := Nat.even_iff.mpr he
  have hEq : e = 2 * k := by omega
  have hsq : q ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have hc : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hc with h | h <;> rw [h]
  have hp : q ^ e % 4 = 1 := by
    rw [hEq, pow_mul, Nat.pow_mod (q ^ 2) k 4, hsq, one_pow] <;> decide
  have hf : (1 + q ^ e) % 4 = 2 := by rw [Nat.add_mod, hp]
  have hNZ : 1 + q ^ e ≠ 0 := by positivity
  have hOne := (Nat.prime_two.pow_dvd_iff_le_factorization hNZ).mp
    (show 2 ^ 1 ∣ 1 + q ^ e by change 2 ∣ 1 + q ^ e; omega)
  have hTwo := mt (Nat.prime_two.pow_dvd_iff_le_factorization hNZ).mpr
    (show ¬ 2 ^ 2 ∣ 1 + q ^ e by change ¬ 4 ∣ 1 + q ^ e; omega)
  omega

theorem two_part_odd_shift_dvd {q e : ℕ} (hq : q % 2 = 1) :
    2 ^ ((1 + q ^ e).factorization 2) ∣ q + 1 := by
  by_cases he : e % 2 = 1
  · rw [two_factorization_odd_shift_odd_exponent hq he]
    simpa only [Nat.add_comm] using (Nat.ordProj_dvd (1 + q) 2)
  · rw [two_factorization_odd_shift_even_exponent hq (by omega)]
    change 2 ∣ q + 1
    omega

theorem two_part_odd_shift_le {q e : ℕ} (hq : q % 2 = 1) :
    2 ^ ((1 + q ^ e).factorization 2) ≤ q + 1 :=
  Nat.le_of_dvd (by omega) (two_part_odd_shift_dvd hq)

end OMA.DualSimpleRepeated

open scoped BigOperators

namespace OMA.DoubleDonorExport

private theorem factorization_prod_apply_local {U : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ p ∈ U, f p ≠ 0) (q : ℕ) :
    (∏ p ∈ U, f p).factorization q = ∑ p ∈ U, (f p).factorization q := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert p U hp ih =>
    have hU : ∀ r ∈ U, f r ≠ 0 := fun r hr => h r (Finset.mem_insert_of_mem hr)
    have hU0 := Finset.prod_ne_zero_iff.mpr hU
    rw [Finset.prod_insert hp, Finset.sum_insert hp,
      Nat.factorization_mul (h p (Finset.mem_insert_self p U)) hU0, Finsupp.add_apply, ih hU]

private theorem two_pow_sum {U : Finset ℕ} (d : ℕ → ℕ) :
    (2 : ℕ) ^ (∑ q ∈ U, d q) = ∏ q ∈ U, (2 : ℕ)^d q := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert q U hq ih => rw [Finset.sum_insert hq, Finset.prod_insert hq, pow_add, ih]

/-- With two units of incoming multiplicity already assigned externally at each vertex,
the odd shifts of a nonempty block must have a prime factor outside the block. -/
theorem outside_prime_of_two_unit_defect {U : Finset ℕ} {e : ℕ → ℕ}
    (hU : U.Nonempty) (hPrime : ∀ q ∈ U, q.Prime ∧ 5 ≤ q)
    (hE : ∀ q ∈ U, 2 ≤ e q)
    (hB : ∀ p ∈ U, (∑ q ∈ U, (1 + q ^ e q).factorization p) ≤ e p - 2)
    (hTwo : ∀ q ∈ U, 2 ^ (1 + q ^ e q).factorization 2 ≤ q + 1) :
    ∃ q ∈ U, ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∉ U ∧ p ∣ 1 + q ^ e q := by
  classical
  by_contra hClosed
  let f (q : ℕ) := 1 + q ^ e q
  let g (q : ℕ) := q ^ (e q - 2)
  let d (q : ℕ) := (f q).factorization 2
  let P := ∏ q ∈ U, f q
  let C := ∏ q ∈ U, g q
  let D := (2 : ℕ) ^ (∑ q ∈ U, d q)
  have hf0 (q : ℕ) : f q ≠ 0 := by dsimp [f]; positivity
  have hg0 (q : ℕ) (hq : q ∈ U) : g q ≠ 0 := pow_ne_zero _ (hPrime q hq).1.ne_zero
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => hf0 q)
  have hC0 : C ≠ 0 := Finset.prod_ne_zero_iff.mpr hg0
  have hD0 : D ≠ 0 := by dsimp [D]; positivity
  have hPf (p : ℕ) : P.factorization p = ∑ q ∈ U, (f q).factorization p :=
    factorization_prod_apply_local (fun q _ => hf0 q) p
  have hCp {p : ℕ} (hp : p ∈ U) : C.factorization p = e p - 2 := by
    have hpP := (hPrime p hp).1
    change (∏ q ∈ U, g q).factorization p = e p - 2
    rw [factorization_prod_apply_local hg0, Finset.sum_eq_single p]
    · simp only [g, hpP.factorization_pow, Finsupp.single_apply, if_pos rfl, if_true]
    · intro b hb hbne
      have hbd : ¬ p ∣ b := fun hd => hbne ((Nat.prime_dvd_prime_iff_eq hpP (hPrime b hb).1).mp hd).symm
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hbd (hpP.dvd_of_dvd_pow hd))
    · exact fun hn => (hn hp).elim
  have hDiv : P ∣ D * C := by
    apply (Nat.factorization_le_iff_dvd hP0 (mul_ne_zero hD0 hC0)).mp
    intro p
    rw [Nat.factorization_mul hD0 hC0, Finsupp.add_apply]
    by_cases hp2 : p = 2
    · subst p
      have hDval : D.factorization 2 = ∑ q ∈ U, d q := by
        simp only [D, Nat.prime_two.factorization_pow, Finsupp.single_apply, if_pos rfl, if_true]
      rw [hPf, hDval]
      change (∑ q ∈ U, d q) ≤ (∑ q ∈ U, d q) + C.factorization 2
      omega
    · by_cases hpU : p ∈ U
      · rw [hPf, hCp hpU]
        have hpCap := hB p hpU
        change (∑ q ∈ U, (f q).factorization p) ≤ e p - 2 at hpCap
        omega
      · by_cases hpP : p.Prime
        · have hZero : ∑ q ∈ U, (f q).factorization p = 0 := by
            apply Finset.sum_eq_zero
            intro q hq
            apply Nat.factorization_eq_zero_of_not_dvd
            intro hd
            exact hClosed ⟨q, hq, p, hpP, hp2, hpU, hd⟩
          rw [hPf, hZero]
          exact Nat.zero_le _
        · have hZero : P.factorization p = 0 := by
            by_cases hzero : P.factorization p = 0
            · exact hzero
            · have hm : p ∈ P.factorization.support := Finsupp.mem_support_iff.mpr hzero
              rw [Nat.support_factorization] at hm
              exact (hpP (Nat.prime_of_mem_primeFactors hm)).elim
          rw [hZero]
          exact Nat.zero_le _
  have hProductLt : D * C < P := by
    change (2 : ℕ) ^ (∑ q ∈ U, d q) * (∏ q ∈ U, g q) < ∏ q ∈ U, f q
    rw [two_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_lt_prod_of_nonempty _ _ hU
    · intro q hq
      exact Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero (hg0 q hq))
    · intro q hq
      have hq5 := (hPrime q hq).2
      have hQ2 : q+1 < q^2 := by
        nlinarith only [Nat.mul_le_mul_right q (show 2 ≤ q by omega), hq5]
      have hBase : 2 ^ d q < q^2 := (hTwo q hq).trans_lt hQ2
      have hgPos : 0 < g q := Nat.pos_of_ne_zero (hg0 q hq)
      have hlt := Nat.mul_lt_mul_of_pos_right hBase hgPos
      have hpows : q^2 * g q = q ^ e q := by
        dsimp [g]
        rw [← pow_add, Nat.add_sub_of_le (hE q hq)]
      rw [hpows] at hlt
      exact hlt.trans (by dsimp [f]; omega)
  exact (not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero hD0 hC0)) hDiv)) hProductLt

end OMA.DoubleDonorExport

namespace OMA.CountedSuppliers

/-- If every nonempty subset has an outgoing edge, each vertex can reach outside the set. -/
theorem reaches_outside_of_cut {α : Type*} {T V : Finset α} {E : α → α → Prop}
    (hcut : ∀ U : Finset α, U ⊆ T → U.Nonempty →
      ∃ q ∈ U, ∃ s ∈ V, s ∉ U ∧ E q s)
    {q : α} (hq : q ∈ T) :
    ∃ s ∈ V, s ∉ T ∧ Relation.ReflTransGen (fun x y => x ∈ T ∧ E x y) q s := by
  classical
  let Reach := Relation.ReflTransGen (fun x y => x ∈ T ∧ E x y) q
  let U := T.filter Reach
  have hqU : q ∈ U := Finset.mem_filter.mpr ⟨hq, Relation.ReflTransGen.refl⟩
  obtain ⟨x, hx, s, hs, hsU, hes⟩ := hcut U (Finset.filter_subset _ _) ⟨q, hqU⟩
  obtain ⟨hxT, hxReach⟩ := Finset.mem_filter.mp hx
  have hsReach : Reach s := Relation.ReflTransGen.tail hxReach ⟨hxT, hes⟩
  exact ⟨s, hs, fun hsT => hsU (Finset.mem_filter.mpr ⟨hsT, hsReach⟩), hsReach⟩

/-- The exit of such a path is either simple or a repeated prime outside the counted set. -/
theorem reaches_simple_or_other_repeat {α : Type*} [DecidableEq α] {T S R : Finset α}
    {E : α → α → Prop}
    (hcut : ∀ U : Finset α, U ⊆ T → U.Nonempty →
      ∃ q ∈ U, ∃ s ∈ S ∪ R, s ∉ U ∧ E q s)
    {q : α} (hq : q ∈ T) :
    ∃ s, (s ∈ S ∨ s ∈ R ∧ s ∉ T) ∧
      Relation.ReflTransGen (fun x y => x ∈ T ∧ E x y) q s := by
  obtain ⟨s, hs, hsT, hpath⟩ := reaches_outside_of_cut hcut hq
  rcases Finset.mem_union.mp hs with hS | hR
  · exact ⟨s, Or.inl hS, hpath⟩
  · exact ⟨s, Or.inr ⟨hR, hsT⟩, hpath⟩

end OMA.CountedSuppliers

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H3_R2

open scoped Classical

def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
      (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1) ∧
      ∃ r ∈ R, r ≠ q ∧ q ∣ 1 + r ^ (n.factorization r) ∧
        2 ^ ((n.factorization r).factorization 2 + 1) ∣ q - 1)
    let E := fun q p : ℕ => q ∈ T ∧ p ∣ 1 + q ^ n.factorization q
    4 ≤ S.card →
    (T.filter (fun q => ∃ p ∈ S, Relation.ReflTransGen E q p)).card ≤ K

def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
      (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1) ∧
      ∃ r ∈ R, r ≠ q ∧ q ∣ 1 + r ^ (n.factorization r) ∧
        2 ^ ((n.factorization r).factorization 2 + 1) ∣ q - 1)
    let E := fun q p : ℕ => q ∈ T ∧ p ∣ 1 + q ^ n.factorization q
    4 ≤ S.card →
    (T.filter (fun q => ∃ p ∈ R \ T, Relation.ReflTransGen E q p)).card ≤ K

open OMA.DualSimpleExports
open OMA.DoubleDonorExport (outside_prime_of_two_unit_defect)
open OMA.DualSimpleRepeated (two_part_odd_shift_le)
open OMA.CountedSuppliers (reaches_simple_or_other_repeat)
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.H3 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, ?_⟩
  intro n hn
  dsimp only
  intro hS4
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
    (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1) ∧
    ∃ r ∈ R, r ≠ q ∧ q ∣ 1 + r ^ (n.factorization r) ∧
      2 ^ ((n.factorization r).factorization 2 + 1) ∣ q - 1)
  let E := fun q p : ℕ => q ∈ T ∧ p ∣ 1 + q ^ n.factorization q
  let Aset := T.filter (fun q => ∃ p ∈ S, Relation.ReflTransGen E q p)
  let Bset := T.filter (fun q => ∃ p ∈ R \ T, Relation.ReflTransGen E q p)
  change T.card ≤ A + B
  have hSA : 4 ≤ S.card := hS4
  have hAc : Aset.card ≤ A := hA n hn hSA
  have hBc : Bset.card ≤ B := hB n hn hSA
  have hbal := (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have hR (q : ℕ) (hq : q ∈ T) :
      q ∈ n.primeFactors ∧ q ≠ 2 ∧ n.factorization q ≠ 1 :=
    Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
  have hS (p : ℕ) (hp : p ∈ S) :
      p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 := Finset.mem_filter.mp hp
  have hcut (U : Finset ℕ) (hUT : U ⊆ T) (hUne : U.Nonempty) :
      ∃ q ∈ U, ∃ p ∈ S ∪ R, p ∉ U ∧ p ∣ 1 + q ^ n.factorization q := by
    have hval (p : ℕ) (hp : p ∈ U) :
        (∑ q ∈ U, (1 + q ^ n.factorization q).factorization p) ≤ n.factorization p - 2 := by
      have hpT := hUT hp
      have hpR := hR p hpT
      have hpair := (Finset.mem_filter.mp hpT).2.2.2.2.1
      obtain ⟨p₁, hp₁, p₂, hp₂, hlt, hd₁, hd₂, _⟩ := hpair
      exact repeated_internal_capacity hn.2.ne' hbal (Nat.prime_of_mem_primeFactors hpR.1)
        hpR.2.1 (fun q hq => ⟨(hR q (hUT hq)).1, (hR q (hUT hq)).2.2⟩)
        (hS p₁ hp₁).1 (hS p₂ hp₂).1 (ne_of_lt hlt) (hS p₁ hp₁).2.2 (hS p₂ hp₂).2.2
        ((dvd_mul_left p 2).trans hd₁) ((dvd_mul_left p 2).trans hd₂)
    have hU (q : ℕ) (hq : q ∈ U) : q.Prime ∧ 5 ≤ q ∧ 2 ≤ n.factorization q :=
      ⟨Nat.prime_of_mem_primeFactors (hR q (hUT hq)).1,
        (Finset.mem_filter.mp (hUT hq)).2.1, (Finset.mem_filter.mp (hUT hq)).2.2.1⟩
    have hdy (q : ℕ) (hq : q ∈ U) :
        2 ^ (1 + q ^ n.factorization q).factorization 2 ≤ q + 1 :=
      two_part_odd_shift_le (Nat.odd_iff.mp
        ((hU q hq).1.eq_two_or_odd'.resolve_left (hR q (hUT hq)).2.1))
    obtain ⟨q, hq, p, hp, hp2, hpU, hpd⟩ := outside_prime_of_two_unit_defect hUne
      (fun q hq => ⟨(hU q hq).1, (hU q hq).2.1⟩) (fun q hq => (hU q hq).2.2) hval hdy
    have hpPF := odd_shift_factor_support hbal hn.2.ne' hp hp2 (hR q (hUT hq)).1 hpd
    refine ⟨q, hq, p, ?_, hpU, hpd⟩
    by_cases he : n.factorization p = 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpPF, hp2, he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpPF, hp2, he⟩)
  have hCover : T ⊆ Aset ∪ Bset := by
    intro q hq
    obtain ⟨p, hpS | ⟨hpR, hpT⟩, hpath⟩ := reaches_simple_or_other_repeat hcut hq
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, p, hpS, hpath⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hq, p, Finset.mem_sdiff.mpr ⟨hpR, hpT⟩, hpath⟩)
  exact (Finset.card_le_card hCover).trans
    ((Finset.card_union_le Aset Bset).trans (Nat.add_le_add hAc hBc))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H3_R2
