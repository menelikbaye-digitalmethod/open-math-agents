import OMAStatements.S_mo_273750

open OMA.S_mo_273750

open PowerSeries
open scoped PowerSeries.WithPiTopology

private lemma monoProd {R : Type*} [CommSemiring R] (s : Finset ℕ) (d : ℕ → ℕ)
    (a : ℕ → R) : (∏ i ∈ s, Polynomial.monomial (d i) (a i)) =
      Polynomial.monomial (∑ i ∈ s, d i) (∏ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, Polynomial.monomial_mul_monomial]

theorem OMA.solution : type_of% @OMA.S_mo_273750.main := by
  intro R inst f n k
  classical
  letI : TopologicalSpace (Polynomial R) := ⊥
  letI : DiscreteTopology (Polynomial R) := ⟨rfl⟩
  let h (i c : ℕ) := Polynomial.monomial c (f i ^ c)
  have eqSeries : productSeries f = Nat.Partition.genFun h := by
    unfold productSeries
    rw [Nat.Partition.genFun_eq_tprod h]
    simp only [PowerSeries.smul_eq_C_mul, h]
  rw [eqSeries, Nat.Partition.coeff_genFun, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply, h]
  rw [monoProd, Multiset.toFinset_sum_count_eq, ← Finset.prod_multiset_map_count]
  simp [Polynomial.coeff_monomial, eq_comm]
