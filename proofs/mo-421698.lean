import OMAStatements.S_mo_421698
import Mathlib
open Polynomial OMA.S_mo_421698

theorem OMA.solution : type_of% @OMA.S_mo_421698.main := by
  intro p hp K hK hF hD hA m n hm hn
  have hcard := Fintype.one_lt_card (α := K)
  have hne : (X ^ Fintype.card K - X : K[X]) ≠ 0 := by
    intro he
    have he' := congrArg natDegree (sub_eq_zero.mp he)
    simp at he'
    omega
  have hs : (X ^ Fintype.card K - X : K[X]).Splits := by
    simpa using (FiniteField.splits_X_pow_card_sub_X p (K := K))
  have hd : test K m n ∣ (X ^ Fintype.card K - X : K[X]) := EuclideanDomain.gcd_dvd_left _ _
  have ht : test K m n ≠ 0 := fun h => hne (by simpa [h] using hd)
  have hr (x : K) : (test K m n).IsRoot x ↔ IsPrimitiveRoot x m ∧ IsPrimitiveRoot (1-x) n := by
    rw [test, isRoot_gcd_iff_isRoot_left_right, isRoot_gcd_iff_isRoot_left_right,
      isRoot_comp, isRoot_cyclotomic_iff, isRoot_cyclotomic_iff]
    simp [Polynomial.IsRoot, FiniteField.pow_card]
  constructor
  · rintro ⟨x, hx, hy, rfl, rfl⟩
    have h := (hr x).2 ⟨IsPrimitiveRoot.orderOf _, IsPrimitiveRoot.orderOf _⟩
    exact Polynomial.natDegree_pos_of_aeval_root ht h (fun _ he => he)
  · intro h
    obtain ⟨x,hx⟩ := (hs.of_dvd hne hd).exists_eval_eq_zero (natDegree_pos_iff_degree_pos.mp h).ne'
    obtain ⟨ha,hb⟩ := (hr x).1 hx
    have hm0 : m ≠ 0 := fun e => (NeZero.ne (m : K)) (by simp [e])
    have hn0 : n ≠ 0 := fun e => (NeZero.ne (n : K)) (by simp [e])
    exact ⟨x, ha.ne_zero hm0, hb.ne_zero hn0, ha.eq_orderOf.symm, hb.eq_orderOf.symm⟩
