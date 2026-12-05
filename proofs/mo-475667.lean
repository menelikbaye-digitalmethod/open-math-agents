import OMAStatements.S_mo_475667
import Mathlib

open OMA.S_mo_475667

namespace OMA.P_mo_475667

open Finset

theorem num (m k : ℕ) :
    (∑ j ∈ range (m + 1), ((m.choose j : ℕ) : ℤ) * ((-1 : ℤ) ^ (j - k) * ((j.choose k : ℕ) : ℤ))) =
      if m = k then 1 else 0 := by
  rcases lt_or_ge m k with hmk | hkm
  · rw [if_neg (by omega)]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega : j < k)]
    simp
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkm
    rw [show k + t + 1 = k + (t + 1) by ring, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (fun j hj => by
      rw [Finset.mem_range] at hj
      rw [Nat.choose_eq_zero_of_lt hj]; simp), zero_add]
    have : ∀ i ∈ range (t + 1),
        (((k + t).choose (k + i) : ℕ) : ℤ) * ((-1 : ℤ) ^ (k + i - k) * (((k + i).choose k : ℕ) : ℤ)) =
          (((k + t).choose k : ℕ) : ℤ) * ((-1 : ℤ) ^ i * ((t.choose i : ℕ) : ℤ)) := by
      intro i _
      have h := Nat.choose_mul (n := k + t) (k := k + i) (s := k) (by omega)
      rw [show k + t - k = t by omega, show k + i - k = i by omega] at h
      rw [show k + i - k = i by omega]
      have h' : (((k + t).choose (k + i) : ℕ) : ℤ) * (((k + i).choose k : ℕ) : ℤ) =
          (((k + t).choose k : ℕ) : ℤ) * ((t.choose i : ℕ) : ℤ) := by exact_mod_cast h
      linear_combination (-1 : ℤ) ^ i * h'
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Int.alternating_sum_range_choose]
    by_cases ht : t = 0
    · subst ht; simp
    · rw [if_neg ht, if_neg (by omega), mul_zero]

end OMA.P_mo_475667

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_475667.main := by
  intro n α _ A k hk
  set U := Finset.univ.biUnion A
  set S : α → Finset (Fin n) := fun x => Finset.univ.filter (fun i => x ∈ A i) with hS
  have key : ∀ x, (∑ J : Finset (Fin n), (-1 : ℤ) ^ (J.card - k) * ((J.card.choose k : ℕ) : ℤ) *
      (if ∀ j ∈ J, x ∈ A j then 1 else 0)) = if (S x).card = k then 1 else 0 := by
    intro x
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun J : Finset (Fin n) => ∀ j ∈ J, x ∈ A j) = (S x).powerset := by
      ext J; simp [hS, Finset.subset_iff]
    rw [hf, Finset.sum_powerset_apply_card (fun j => (-1 : ℤ) ^ (j - k) * ((j.choose k : ℕ) : ℤ))]
    simp only [nsmul_eq_mul]
    rw [← OMA.P_mo_475667.num (S x).card k]
  have lhs : (((U.filter (fun x => (Finset.univ.filter (fun i => x ∈ A i)).card = k)).card : ℕ) : ℤ)
      = ∑ x ∈ U, if (S x).card = k then 1 else 0 := by
    rw [Finset.card_filter]; push_cast; rfl
  have rhs : ∀ J : Finset (Fin n),
      (((U.filter (fun x => ∀ j ∈ J, x ∈ A j)).card : ℕ) : ℤ) =
        ∑ x ∈ U, if ∀ j ∈ J, x ∈ A j then 1 else 0 := by
    intro J; rw [Finset.card_filter]; push_cast; rfl
  rw [lhs]
  symm
  rw [Finset.sum_congr rfl (fun (J : Finset (Fin n)) _ => by
    rw [rhs J, Finset.mul_sum, Finset.sum_mul])]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← key x]
  apply Finset.sum_congr rfl
  intro J _
  ring
