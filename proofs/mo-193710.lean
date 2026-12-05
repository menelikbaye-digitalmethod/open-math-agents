import OMAStatements.S_mo_193710
import Mathlib

open Finset


theorem OMA.expand {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℤ) :
    ∏ i, (b i - a i) = ∑ t ∈ (univ : Finset ι).powerset,
      (-1 : ℤ) ^ t.card * ∏ i, (if i ∈ t then a i else b i) := by
  have : ∀ i, b i - a i = (-a i) + b i := fun i => by ring
  simp only [this]
  rw [prod_add]
  apply sum_congr rfl
  intro t _
  rw [prod_ite]
  have h1 : (univ : Finset ι).filter (fun i => i ∈ t) = t := by ext; simp
  have h2 : (univ : Finset ι).filter (fun i => ¬ i ∈ t) = univ \ t := by ext; simp
  rw [h1, h2]
  have h3 : ∏ i ∈ t, (-a i) = (-1) ^ t.card * ∏ i ∈ t, a i := by
    rw [← prod_const, ← prod_mul_distrib]; apply prod_congr rfl; intro i _; ring
  rw [h3]; ring

theorem OMA.boole {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] [Decidable (∀ i, P i)] :
    (if ∀ i, P i then (1:ℤ) else 0) = ∏ i, (if P i then (1:ℤ) else 0) := by
  rw [prod_boole]; simp

theorem OMA.solution : type_of% @OMA.S_mo_193710.main := by
  classical
  intro m n k lower upper hlu
  apply sum_congr rfl
  intro s _
  unfold OMA.S_mo_193710.fullRookCount
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [OMA.boole]
  have e : ∀ i : s, (if (lower i).val ≤ (r i).val ∧ (r i).val < (upper i).val then (1:ℤ) else 0)
      = (if (r i).val < (upper i).val then 1 else 0) - (if (r i).val < (lower i).val then 1 else 0) := by
    intro i
    have := hlu i
    have : (lower i).val ≤ (upper i).val := this
    split_ifs <;> omega
  simp only [e]
  rw [OMA.expand]
  apply sum_congr rfl
  intro t _
  congr 1
  rw [OMA.boole]
  apply prod_congr rfl
  intro i _
  split_ifs <;> simp_all
