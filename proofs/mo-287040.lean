import OMAStatements.S_mo_287040

open OMA.S_mo_287040 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287040.main) := by
  intro h
  let triples : Finset (ℤ × ℤ × ℤ) := {(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)}
  have hset : Representations 1 = (triples : Set (ℤ × ℤ × ℤ)) := by
    ext ⟨x, y, z⟩
    change (1 : ℤ) ^ 2 = x ^ 2 + y ^ 2 + 2 * z ^ 2 ↔ (x, y, z) ∈ triples
    constructor
    · intro hrep
      have hz : z = 0 := by
        by_contra hnz
        have hzpos : 0 < z ^ 2 := sq_pos_of_ne_zero hnz
        have hzge : 1 ≤ z ^ 2 := by omega
        nlinarith [sq_nonneg x, sq_nonneg y]
      have hx : |x| ≤ 1 := by
        rw [← abs_one, ← sq_le_sq]
        nlinarith [sq_nonneg y, sq_nonneg z]
      have hy : |y| ≤ 1 := by
        rw [← abs_one, ← sq_le_sq]
        nlinarith [sq_nonneg x, sq_nonneg z]
      obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
      obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
      subst z
      interval_cases x <;> interval_cases y <;> norm_num at hrep
      all_goals decide
    · simp only [triples, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
        decide
  have hcard : Nat.card (Representations 1) = 4 := by
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  have hclaim := h 1 (by decide)
  rw [hcard] at hclaim
  norm_num [claimedCount] at hclaim
