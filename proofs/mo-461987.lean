import OMAStatements.S_mo_461987
import Mathlib

-- Counterexample: the Heisenberg group of the form B a b = ∑ a_i b_i on (ℕ →₀ ZMod 3)^2,
-- that is, the central product of infinitely many Heisenberg groups of order 27.
-- Its derived subgroup lies in the center {(0, 0, c)}, which has 3 elements, so H = ⊥ has
-- finite index in G'. For a finite index K, two basis indices i ≠ j fall in the same cosets,
-- so u = x_i⁻¹ x_j and v = y_i⁻¹ y_j lie in K and ⁅u, v⁆ = (0, 0, 2) ≠ 1.

namespace OMA.P461987

abbrev V := ℕ →₀ ZMod 3

noncomputable def B : V →ₗ[ZMod 3] V →ₗ[ZMod 3] ZMod 3 :=
  Finsupp.linearCombination (ZMod 3) (fun i => Finsupp.lapply i)

theorem B_single (i : ℕ) (b : V) : B (Finsupp.single i 1) b = b i := by
  simp [B, Finsupp.linearCombination_single]

structure Heis where
  a : V
  b : V
  c : ZMod 3

theorem Heis.ext' {x y : Heis} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c) : x = y := by
  cases x
  cases y
  simp_all

noncomputable instance : Group Heis where
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + B x.a y.b⟩
  one := ⟨0, 0, 0⟩
  inv x := ⟨-x.a, -x.b, -x.c + B x.a x.b⟩
  mul_assoc x y z := by
    apply Heis.ext'
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · show x.c + y.c + B x.a y.b + z.c + B (x.a + y.a) z.b =
        x.c + (y.c + z.c + B y.a z.b) + B x.a (y.b + z.b)
      simp only [map_add, LinearMap.add_apply]
      ring
  one_mul x := by
    apply Heis.ext'
    · exact zero_add _
    · exact zero_add _
    · show 0 + x.c + B 0 x.b = x.c
      simp
  mul_one x := by
    apply Heis.ext'
    · exact add_zero _
    · exact add_zero _
    · show x.c + 0 + B x.a 0 = x.c
      simp
  inv_mul_cancel x := by
    apply Heis.ext'
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    · show -x.c + B x.a x.b + x.c + B (-x.a) x.b = 0
      simp only [map_neg, LinearMap.neg_apply]
      ring

theorem mul_a (x y : Heis) : (x * y).a = x.a + y.a := rfl
theorem mul_b (x y : Heis) : (x * y).b = x.b + y.b := rfl
theorem mul_c (x y : Heis) : (x * y).c = x.c + y.c + B x.a y.b := rfl
theorem inv_a (x : Heis) : x⁻¹.a = -x.a := rfl
theorem inv_b (x : Heis) : x⁻¹.b = -x.b := rfl
theorem inv_c (x : Heis) : x⁻¹.c = -x.c + B x.a x.b := rfl
theorem one_a : (1 : Heis).a = 0 := rfl
theorem one_b : (1 : Heis).b = 0 := rfl

/-- The center `{(0, 0, c)}`. -/
def Z : Subgroup Heis where
  carrier := {g | g.a = 0 ∧ g.b = 0}
  mul_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by rw [mul_a, h1, h3, add_zero], by rw [mul_b, h2, h4, add_zero]⟩
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' := by
    rintro x ⟨h1, h2⟩
    exact ⟨by rw [inv_a, h1, neg_zero], by rw [inv_b, h2, neg_zero]⟩

theorem comm_le : commutator Heis ≤ Z := by
  rw [commutator_def, Subgroup.commutator_le]
  intro g _ h _
  constructor
  · simp only [commutatorElement_def, mul_a, inv_a]
    abel
  · simp only [commutatorElement_def, mul_b, inv_b]
    abel

instance : Finite Z := by
  refine Finite.of_injective (fun g : Z => g.1.c) ?_
  intro x y hxy
  have hx := x.2
  have hy := y.2
  apply Subtype.ext
  apply Heis.ext'
  · rw [hx.1, hy.1]
  · rw [hx.2, hy.2]
  · exact hxy

theorem comm_finite : Finite (commutator Heis) :=
  Finite.of_injective (Subgroup.inclusion comm_le) (Subgroup.inclusion_injective comm_le)

noncomputable def X (i : ℕ) : Heis := ⟨Finsupp.single i 1, 0, 0⟩
noncomputable def Y (i : ℕ) : Heis := ⟨0, Finsupp.single i 1, 0⟩

theorem key (i j : ℕ) (hij : i ≠ j) :
    (X i)⁻¹ * X j * ((Y i)⁻¹ * Y j) * ((X i)⁻¹ * X j)⁻¹ * ((Y i)⁻¹ * Y j)⁻¹ ≠ 1 := by
  intro h
  have h3 := congrArg Heis.c h
  simp only [mul_c, inv_c, mul_a, inv_a, mul_b, inv_b, X, Y,
    map_add, map_neg, map_zero, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.zero_apply,
    B_single, Finsupp.single_apply, if_pos rfl, if_neg hij, if_neg (Ne.symm hij),
    Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply, Finsupp.coe_zero,
    Pi.zero_apply] at h3
  revert h3
  decide

end OMA.P461987

open OMA.P461987 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461987.main) := by
  intro h
  have hfin := comm_finite
  obtain ⟨K, hK, hle⟩ := h Heis ⊥ bot_le (by
      rw [Subgroup.bot_subgroupOf]
      infer_instance) (by
      rw [Subgroup.relIndex_bot_left]
      exact Nat.card_pos.ne')
  obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => ((QuotientGroup.mk (X n) : Heis ⧸ K), (QuotientGroup.mk (Y n) : Heis ⧸ K)))
  simp only [Prod.mk.injEq, QuotientGroup.eq] at hEq
  apply key i j hij
  have hm := Subgroup.commutator_mem_commutator hEq.1 hEq.2
  rw [commutatorElement_def] at hm
  exact (Subgroup.mem_bot).1 (hle hm)
