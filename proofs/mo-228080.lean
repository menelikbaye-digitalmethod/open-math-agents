import OMAStatements.S_mo_228080
import Mathlib

-- Problem: mo-228080, does the order of a finite nilpotent Lie ring divide its number of
-- commuting pairs
-- Upstream: formal-conjectures statements/mo-228080.lean:0 (declaration OMA.S_mo_228080.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- This file REFUTES the target (OMA.disproof). No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: a counterexample, found by a computer search. L is the Lie algebra
-- of dimension 7 over the field with two elements with basis e0, ..., e6 and
--   [e0, e1] = e3, [e0, e2] = e4, [e0, e4] = e6, [e0, e5] = e6,
--   [e1, e4] = e5, [e2, e3] = e5, [e3, e4] = e6
-- (all other brackets of basis vectors are zero). The Jacobi identity holds only because the
-- characteristic is 2. L is nilpotent of class 4 (ad x to the fourth power is zero for every
-- x, and Engel's theorem from Mathlib is used). L has 128 elements and 2368 = 18.5 * 128
-- commuting pairs, so the ratio is 37/2. That ad x to the fourth power is zero is an identity
-- between the coordinates (proved by simp). The number of commuting pairs is checked by kernel
-- evaluation, in four parts (theorems part00 to part11), so that the check needs about 2 GB of
-- memory at its peak; counting all pairs in one evaluation needed about 8 GB.
-- The comments under the MathOverflow question 228080 (read through the Stack Exchange API on
-- 2026-11-29; the question has no answer) show that a counterexample must have nilpotency
-- class at least 3 and small characteristic, and the asker expected examples to be elusive.
-- No search of the literature beyond that thread was made, so no claim of priority is made.

namespace OMA.Mo228080

/-- A vector space of dimension seven over the field with two elements, with coordinates
`a0, ..., a6` with respect to a basis `e0, ..., e6`. -/
structure L where
  a0 : ZMod 2
  a1 : ZMod 2
  a2 : ZMod 2
  a3 : ZMod 2
  a4 : ZMod 2
  a5 : ZMod 2
  a6 : ZMod 2
deriving DecidableEq

theorem eq_of {x y : L}(h0 : x.a0 = y.a0) (h1 : x.a1 = y.a1) (h2 : x.a2 = y.a2) (h3 : x.a3 = y.a3) (h4 : x.a4 = y.a4) (h5 : x.a5 = y.a5) (h6 : x.a6 = y.a6) : x = y := by
  cases x
  cases y
  simp only [L.mk.injEq]
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

instance : Zero L := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

instance : Add L := ⟨fun x y => ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3, x.a4 + y.a4, x.a5 + y.a5, x.a6 + y.a6⟩⟩

instance : Neg L := ⟨fun x => ⟨-x.a0, -x.a1, -x.a2, -x.a3, -x.a4, -x.a5, -x.a6⟩⟩

instance : Sub L := ⟨fun x y => ⟨x.a0 - y.a0, x.a1 - y.a1, x.a2 - y.a2, x.a3 - y.a3, x.a4 - y.a4, x.a5 - y.a5, x.a6 - y.a6⟩⟩

instance : SMul ℕ L := ⟨fun m x => ⟨m • x.a0, m • x.a1, m • x.a2, m • x.a3, m • x.a4, m • x.a5, m • x.a6⟩⟩

instance : SMul ℤ L := ⟨fun m x => ⟨m • x.a0, m • x.a1, m • x.a2, m • x.a3, m • x.a4, m • x.a5, m • x.a6⟩⟩

/-- The coordinates of an element. -/
def coords (x : L) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 :=
  (x.a0, x.a1, x.a2, x.a3, x.a4, x.a5, x.a6)

theorem coords_injective : Function.Injective coords := by
  intro x y h
  simp only [coords, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  exact eq_of h0 h1 h2 h3 h4 h5 h6

instance : Fintype L :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
      invFun := coords
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance : AddCommGroup L :=
  coords_injective.addCommGroup coords rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The bracket: `[e0, e1] = e3`, `[e0, e2] = e4`, `[e0, e4] = e6`, `[e0, e5] = e6`,
`[e1, e4] = e5`, `[e2, e3] = e5`, `[e3, e4] = e6`, extended bilinearly and alternating. -/
instance : Bracket L L := ⟨fun x y => ⟨0,
  0,
  0,
  (x.a0 * y.a1 - x.a1 * y.a0),
  (x.a0 * y.a2 - x.a2 * y.a0),
  (x.a1 * y.a4 - x.a4 * y.a1) + (x.a2 * y.a3 - x.a3 * y.a2),
  (x.a0 * y.a4 - x.a4 * y.a0) + (x.a0 * y.a5 - x.a5 * y.a0) + (x.a3 * y.a4 - x.a4 * y.a3)⟩⟩

@[simp] theorem add_a0 (x y : L) : (x + y).a0 = x.a0 + y.a0 := rfl
@[simp] theorem add_a1 (x y : L) : (x + y).a1 = x.a1 + y.a1 := rfl
@[simp] theorem add_a2 (x y : L) : (x + y).a2 = x.a2 + y.a2 := rfl
@[simp] theorem add_a3 (x y : L) : (x + y).a3 = x.a3 + y.a3 := rfl
@[simp] theorem add_a4 (x y : L) : (x + y).a4 = x.a4 + y.a4 := rfl
@[simp] theorem add_a5 (x y : L) : (x + y).a5 = x.a5 + y.a5 := rfl
@[simp] theorem add_a6 (x y : L) : (x + y).a6 = x.a6 + y.a6 := rfl
@[simp] theorem zero_a0 : (0 : L).a0 = 0 := rfl
@[simp] theorem zero_a1 : (0 : L).a1 = 0 := rfl
@[simp] theorem zero_a2 : (0 : L).a2 = 0 := rfl
@[simp] theorem zero_a3 : (0 : L).a3 = 0 := rfl
@[simp] theorem zero_a4 : (0 : L).a4 = 0 := rfl
@[simp] theorem zero_a5 : (0 : L).a5 = 0 := rfl
@[simp] theorem zero_a6 : (0 : L).a6 = 0 := rfl
@[simp] theorem lie_a0 (x y : L) : ⁅x, y⁆.a0 = 0 := rfl
@[simp] theorem lie_a1 (x y : L) : ⁅x, y⁆.a1 = 0 := rfl
@[simp] theorem lie_a2 (x y : L) : ⁅x, y⁆.a2 = 0 := rfl
@[simp] theorem lie_a3 (x y : L) : ⁅x, y⁆.a3 = (x.a0 * y.a1 - x.a1 * y.a0) := rfl
@[simp] theorem lie_a4 (x y : L) : ⁅x, y⁆.a4 = (x.a0 * y.a2 - x.a2 * y.a0) := rfl
@[simp] theorem lie_a5 (x y : L) : ⁅x, y⁆.a5 = (x.a1 * y.a4 - x.a4 * y.a1) + (x.a2 * y.a3 - x.a3 * y.a2) := rfl
@[simp] theorem lie_a6 (x y : L) : ⁅x, y⁆.a6 = (x.a0 * y.a4 - x.a4 * y.a0) + (x.a0 * y.a5 - x.a5 * y.a0) + (x.a3 * y.a4 - x.a4 * y.a3) := rfl

theorem two_eq_zero' : (2 : ZMod 2) = 0 := by decide

theorem add_lie' (x y z : L) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  refine eq_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring

theorem lie_add' (x y z : L) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  refine eq_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring

theorem lie_self' (x : L) : ⁅x, x⁆ = 0 := by
  refine eq_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring

theorem leibniz_lie' (x y z : L) : ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by
  refine eq_of ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp only [lie_a1, lie_a2, lie_a3, lie_a4, lie_a5, add_a5]
    ring
  · simp only [lie_a0, lie_a3, lie_a4, lie_a5, lie_a6, add_a6]
    linear_combination (x.a0 * y.a2 * z.a3 - x.a0 * y.a3 * z.a2 - x.a2 * y.a0 * z.a3
      + x.a2 * y.a3 * z.a0 + x.a3 * y.a0 * z.a2 - x.a3 * y.a2 * z.a0) * two_eq_zero'

instance : LieRing L where
  add_lie := add_lie'
  lie_add := lie_add'
  lie_self := lie_self'
  leibniz_lie := leibniz_lie'

theorem ad_four : ∀ x y : L, ⁅x, ⁅x, ⁅x, ⁅x, y⁆⁆⁆⁆ = 0 := by
  intro x y
  refine eq_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

theorem nilpotent : LieRing.IsNilpotent L := by
  rw [LieAlgebra.isNilpotent_iff_forall (R := ℤ)]
  intro x
  refine ⟨4, ?_⟩
  ext y
  simp only [Module.End.pow_apply, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply, id_eq, LieAlgebra.ad_apply, LinearMap.zero_apply]
  exact ad_four x y

/-- The number of elements commuting with `x`. -/
def cent (x : L) : ℕ := ∑ y : L, if ⁅x, y⁆ = 0 then 1 else 0

-- The sum of `cent x` over all `x` is the number of commuting pairs. It is evaluated by the
-- kernel in four parts (by the coordinates `a0` and `a1` of `x`), one declaration each, so
-- that no single kernel evaluation needs much memory.

set_option maxRecDepth 1000000 in
theorem part00 : ∑ x ∈ (Finset.univ.filter (fun x : L => x.a0 = 0)).filter
    (fun x : L => x.a1 = 0), cent x = 1088 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem part01 : ∑ x ∈ (Finset.univ.filter (fun x : L => x.a0 = 0)).filter
    (fun x : L => ¬ x.a1 = 0), cent x = 640 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem part10 : ∑ x ∈ (Finset.univ.filter (fun x : L => ¬ x.a0 = 0)).filter
    (fun x : L => x.a1 = 0), cent x = 384 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem part11 : ∑ x ∈ (Finset.univ.filter (fun x : L => ¬ x.a0 = 0)).filter
    (fun x : L => ¬ x.a1 = 0), cent x = 256 := by
  decide +kernel

/-- Bookkeeping for `total`: a sum over a finite set, split in four by two predicates. It is
stated for an arbitrary set, predicates and function, so that the kernel checks it without
evaluating anything. -/
theorem split4 (s : Finset L) (p q : L → Prop) [DecidablePred p] [DecidablePred q] (f : L → ℕ)
    (a b c d : ℕ)
    (h00 : ∑ x ∈ (s.filter p).filter q, f x = a)
    (h01 : ∑ x ∈ (s.filter p).filter (fun x => ¬ q x), f x = b)
    (h10 : ∑ x ∈ (s.filter (fun x => ¬ p x)).filter q, f x = c)
    (h11 : ∑ x ∈ (s.filter (fun x => ¬ p x)).filter (fun x => ¬ q x), f x = d) :
    ∑ x ∈ s, f x = a + b + (c + d) := by
  rw [← h00, ← h01, ← h10, ← h11, Finset.sum_filter_add_sum_filter_not,
    Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not]

theorem total : ∑ x : L, cent x = 2368 :=
  (split4 Finset.univ (fun x : L => x.a0 = 0) (fun x : L => x.a1 = 0) cent 1088 640 384 256
    part00 part01 part10 part11).trans (by norm_num)

theorem card_L : Fintype.card L = 128 := by
  decide +kernel

theorem count : ¬ (Fintype.card L ∣ Fintype.card {xy : L × L // ⁅xy.1, xy.2⁆ = 0}) := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have h : ∑ x : L, ∑ y : L, (if ⁅x, y⁆ = 0 then 1 else 0) = 2368 := total
  rw [h, card_L]
  decide

end OMA.Mo228080

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_228080.main) := by
  intro h
  have h1 := h OMA.Mo228080.L OMA.Mo228080.nilpotent
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
  exact OMA.Mo228080.count h1
