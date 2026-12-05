import OMAStatements.S_mo_432708
import Mathlib

-- Disproof: X^13 - 3^5 is irreducible over ℚ_[3] (3^5 is not a 13th power, by valuations), so
-- [K : ℚ_[3]] = 13. A normal K would contain a second root, hence a 13th root of unity z /= 1.
-- Its degree divides 13: degree 1 fails since ℚ_[3] has no such root (reduce modulo 3), and
-- degree 13 would make X^13 - 1 its irreducible minimal polynomial, which has the root 1.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_432708
open OMA.S_mo_432708 Polynomial IntermediateField

/-- `3 ^ 5` is not a 13th power in `ℚ_[3]`: valuations. -/
lemma not_pow (b : ℚ_[3]) : b ^ 13 ≠ 243 := by
  intro h
  have h1 := congrArg Padic.valuation h
  rw [Padic.valuation_pow] at h1
  have h2 : (243 : ℚ_[3]).valuation = 5 := by
    have e : (243 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) ^ 5 := by norm_num
    rw [e, Padic.valuation_pow, Padic.valuation_p]
    norm_num
  rw [h2] at h1
  omega

lemma irr : Irreducible (X ^ 13 - C (243 : ℚ_[3])) :=
  X_pow_sub_C_irreducible_of_prime (by norm_num) not_pow

/-- `ℚ_[3]` has no 13th root of unity other than `1`: reduce modulo `3`. -/
lemma no_root (c : ℚ_[3]) (h : c ^ 13 = 1) : c = 1 := by
  have hle : ‖c‖ ≤ 1 := by
    by_contra hlt
    rw [not_le] at hlt
    have h13 := one_lt_pow₀ hlt (by norm_num : (13 : ℕ) ≠ 0)
    rw [← norm_pow, h, norm_one] at h13
    exact lt_irrefl _ h13
  set z : ℤ_[3] := ⟨c, hle⟩ with hzdef
  have hz : z ^ 13 = 1 := by
    apply Subtype.ext
    rw [PadicInt.coe_pow, PadicInt.coe_one]
    exact h
  have hr : (PadicInt.toZMod z) ^ 13 = 1 := by rw [← map_pow, hz, map_one]
  have h1 : PadicInt.toZMod z = 1 := by
    generalize PadicInt.toZMod z = w at hr
    revert w
    decide
  by_contra hne
  have hz1 : z ≠ 1 := by
    intro h'
    apply hne
    have := congrArg (fun t : ℤ_[3] => (t : ℚ_[3])) h'
    simpa [z] using this
  have hg : ∑ i ∈ Finset.range 13, z ^ i = 0 := by
    have := mul_geom_sum z 13
    rw [hz, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hz1)
  have := congrArg PadicInt.toZMod hg
  rw [map_sum, map_zero] at this
  simp only [map_pow, h1, one_pow, Finset.sum_const, Finset.card_range] at this
  revert this
  decide

lemma not_galois (a : AlgebraicClosure ℚ_[3]) (ha : a ^ 13 = 3 ^ 5) :
    ¬ IsGalois ℚ_[3] ℚ_[3]⟮a⟯ := by
  classical
  intro hG
  have hint : IsIntegral ℚ_[3] a := Algebra.IsIntegral.isIntegral a
  have h243 : (algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3])) 243 = 3 ^ 5 := by
    rw [show (243 : ℚ_[3]) = ((243 : ℕ) : ℚ_[3]) by norm_num, map_natCast]
    norm_num
  have hroot : aeval a (X ^ 13 - C (243 : ℚ_[3])) = 0 := by
    rw [aeval_sub, aeval_X_pow, aeval_C, ha, h243, sub_self]
  have hmin : minpoly ℚ_[3] a = X ^ 13 - C 243 :=
    (minpoly.eq_of_irreducible_of_monic irr hroot (monic_X_pow_sub_C _ (by norm_num))).symm
  have hfin : Module.finrank ℚ_[3] ℚ_[3]⟮a⟯ = 13 := by
    rw [adjoin.finrank hint, hmin, natDegree_X_pow_sub_C]
  set E := ℚ_[3]⟮a⟯ with hE
  let x : E := ⟨a, mem_adjoin_simple_self ℚ_[3] a⟩
  have hxmin : minpoly ℚ_[3] x = X ^ 13 - C 243 := by
    rw [IntermediateField.minpoly_eq x]
    exact hmin
  have hspl := Normal.splits hG.to_normal x
  rw [hxmin] at hspl
  set r : E := algebraMap ℚ_[3] E 243 with hrdef
  have hr0 : r ≠ 0 := (_root_.map_ne_zero _).mpr (by norm_num)
  set q : E[X] := (X ^ 13 - C (243 : ℚ_[3])).map (algebraMap ℚ_[3] E) with hq
  have hq' : q = X ^ 13 - C r := by
    rw [hq, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  have hsep : q.Separable := by
    rw [hq']
    exact separable_X_pow_sub_C _ (by norm_num) hr0
  have hcard : q.roots.card = 13 := by
    rw [← hspl.natDegree_eq_card_roots, hq', natDegree_X_pow_sub_C]
  have hnd : q.roots.Nodup := nodup_roots hsep
  have hxr : x ^ 13 = r := by
    have := minpoly.aeval ℚ_[3] x
    rw [hxmin, aeval_sub, aeval_X_pow, aeval_C, sub_eq_zero] at this
    exact this
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ q.roots, y ≠ x := by
    by_contra hcon
    have hall : ∀ y ∈ q.roots, y = x := fun y hy => by_contra fun hne => hcon ⟨y, hy, hne⟩
    have hrep := Multiset.eq_replicate_of_mem hall
    rw [Multiset.nodup_iff_count_le_one] at hnd
    have h1 := hnd x
    rw [hrep, Multiset.count_replicate_self, hcard] at h1
    omega
  have hyr : y ^ 13 = r := by
    have h0 : q ≠ 0 := hsep.ne_zero
    rw [mem_roots h0, hq', IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hy
    exact hy
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hxr
    exact hr0 hxr.symm
  set ζ : E := y / x with hζdef
  have hζ : ζ ^ 13 = 1 := by
    rw [hζdef, div_pow, hyr, hxr, div_self hr0]
  have hζ1 : ζ ≠ 1 := by
    intro h
    apply hyx
    rw [hζdef, div_eq_one_iff_eq hx0] at h
    exact h
  have hzint : IsIntegral ℚ_[3] ζ := Algebra.IsIntegral.isIntegral ζ
  have hdvd := minpoly.degree_dvd hzint
  rw [hfin] at hdvd
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp hdvd with h1 | h13
  · obtain ⟨c, hc⟩ := (minpoly.natDegree_eq_one_iff).mp h1
    have hc13 : c ^ 13 = 1 := by
      apply (algebraMap ℚ_[3] E).injective
      rw [map_pow, hc, hζ, map_one]
    exact hζ1 (by rw [← hc, no_root c hc13, map_one])
  · -- the minimal polynomial would be `X ^ 13 - 1`, which has the root `1`
    have hdv : minpoly ℚ_[3] ζ ∣ X ^ 13 - C 1 := by
      apply minpoly.dvd
      simp [hζ]
    have heq : X ^ 13 - C (1 : ℚ_[3]) = minpoly ℚ_[3] ζ :=
      eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hzint)
        (monic_X_pow_sub_C _ (by norm_num)) hdv (by rw [natDegree_X_pow_sub_C, h13])
    have hr1 : IsRoot (minpoly ℚ_[3] ζ) 1 := by
      rw [← heq]
      simp
    have hd1 := degree_eq_one_of_irreducible_of_root (minpoly.irreducible hzint) hr1
    rw [degree_eq_natDegree (minpoly.ne_zero hzint), h13] at hd1
    norm_num at hd1

theorem solution : ¬ (∀ a : AlgebraicClosure ℚ_[3], a ^ 13 = 3 ^ 5 →
    IsGalois ℚ_[3] ℚ_[3]⟮a⟯ ∧ IsCyclic (ℚ_[3]⟮a⟯ ≃ₐ[ℚ_[3]] ℚ_[3]⟮a⟯)) := by
  intro h
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (3 ^ 5 : AlgebraicClosure ℚ_[3])
    (by norm_num : 0 < 13)
  exact not_galois a ha (h a ha).1

end OMA.P_mo_432708

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432708.main) := OMA.P_mo_432708.solution
