import OMAStatements.S_oeis_a243924
import Mathlib

-- Problem: A243924: Irregular triangular array of taxicab norms of Gaussian integers in array G generated as at Comments.
-- Upstream: formal-conjectures statements/oeis-a243924.lean:0 (declaration OMA.S_oeis_a243924.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The index of first appearance of b + c*i is the piecewise linear function D(b, c): b for c = 0,
b >= 0; 2 - b for c = 0, b < 0; b + c + 1 for c > 0, b >= 0; c + 2 - b for c > 0, b < 0; and
|b| + |c| + 3 for c < 0. Both maps raise D by at most 1, and every z with D(z) > 0 is the image of
some y with D(y) = D(z) - 1, so `seen k` is {D <= k} and `row k` is {D = k}. For k >= 4 the level
set {D = k} is the disjoint union of (k, 0), (2-k, 0), (k-1-c, c) for 1 <= c <= k-1,
(c+2-k, c) for 1 <= c <= k-3, (k-3-t, -t) for 1 <= t <= k-3 and (t+3-k, -t) for 1 <= t <= k-4,
which has 4k - 9 elements; with n = k + 1 this is 4n - 13. -/

namespace OMA.P_oeis_a243924

open OMA.S_oeis_a243924

/-- The index of first appearance. -/
def D (z : ℤ × ℤ) : ℤ :=
  if z.2 = 0 then (if 0 ≤ z.1 then z.1 else 2 - z.1)
  else if 0 < z.2 then (if 0 ≤ z.1 then z.1 + z.2 + 1 else z.2 + 2 - z.1)
  else (if 0 ≤ z.1 then z.1 - z.2 + 3 else 3 - z.1 - z.2)

lemma D_nonneg (z : ℤ × ℤ) : 0 ≤ D z := by
  obtain ⟨b, c⟩ := z
  simp only [D]
  split_ifs <;> omega

lemma D_le_zero (z : ℤ × ℤ) (h : D z ≤ 0) : z = (0, 0) := by
  obtain ⟨b, c⟩ := z
  simp only [D] at h
  split_ifs at h <;> (ext <;> simp <;> omega)

lemma D_f (z : ℤ × ℤ) : D (z.1 + 1, z.2) ≤ D z + 1 := by
  obtain ⟨b, c⟩ := z
  simp only [D]
  split_ifs <;> omega

lemma D_g (z : ℤ × ℤ) : D (-z.2, z.1) ≤ D z + 1 := by
  obtain ⟨b, c⟩ := z
  simp only [D]
  split_ifs <;> omega

lemma pred (z : ℤ × ℤ) (h : 0 < D z) :
    ∃ y : ℤ × ℤ, D y = D z - 1 ∧ ((y.1 + 1, y.2) = z ∨ (-y.2, y.1) = z) := by
  obtain ⟨b, c⟩ := z
  rcases lt_trichotomy c 0 with hc | hc | hc
  · -- c < 0
    rcases lt_trichotomy b 0 with hb | hb | hb
    · refine ⟨(c, -b), ?_, Or.inr (by simp)⟩
      simp only [D]
      split_ifs <;> omega
    · refine ⟨(c, -b), ?_, Or.inr (by simp)⟩
      simp only [D]
      split_ifs <;> omega
    · refine ⟨(b - 1, c), ?_, Or.inl (by simp)⟩
      simp only [D]
      split_ifs <;> omega
  · -- c = 0
    subst hc
    rcases lt_trichotomy b 0 with hb | hb | hb
    · refine ⟨(0, -b), ?_, Or.inr (by simp)⟩
      simp only [D]
      split_ifs <;> omega
    · subst hb
      simp [D] at h
    · refine ⟨(b - 1, 0), ?_, Or.inl (by simp)⟩
      simp only [D]
      split_ifs <;> omega
  · -- c > 0
    rcases lt_trichotomy b 0 with hb | hb | hb
    · refine ⟨(c, -b), ?_, Or.inr (by simp)⟩
      simp only [D]
      split_ifs <;> omega
    · subst hb
      refine ⟨(c, 0), ?_, Or.inr (by simp)⟩
      simp only [D]
      split_ifs <;> omega
    · refine ⟨(b - 1, c), ?_, Or.inl (by simp)⟩
      simp only [D]
      split_ifs <;> omega

lemma seen_eq (k : ℕ) : seen k = {z | D z ≤ k} := by
  induction k with
  | zero =>
    ext z
    simp only [seen, Set.mem_singleton_iff, Set.mem_setOf_eq, Nat.cast_zero]
    constructor
    · rintro rfl
      simp [D]
    · exact D_le_zero z
  | succ k ih =>
    ext z
    simp only [seen, ih, Set.mem_union, Set.mem_image, Set.mem_setOf_eq]
    push_cast
    constructor
    · rintro ((h | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
      · linarith
      · linarith [D_f y]
      · linarith [D_g y]
    · intro h
      by_cases h' : D z ≤ k
      · exact Or.inl (Or.inl h')
      · have hpos : 0 < D z := by linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
        obtain ⟨y, hy, hy'⟩ := pred z hpos
        have hyk : D y ≤ k := by linarith
        rcases hy' with e | e
        · exact Or.inl (Or.inr ⟨y, hyk, e⟩)
        · exact Or.inr ⟨y, hyk, e⟩

lemma row_eq (k : ℕ) : row k = {z | D z = k} := by
  ext z
  simp only [row, Set.mem_setOf_eq, seen_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := h2 (show (D z).toNat ∈ {j : ℕ | D z ≤ (j : ℤ)} by
      simp only [Set.mem_setOf_eq]
      rw [Int.toNat_of_nonneg (D_nonneg z)])
    simp only [Set.mem_setOf_eq] at h1
    have h4 : ((D z).toNat : ℤ) = D z := Int.toNat_of_nonneg (D_nonneg z)
    have h5 : (k : ℤ) ≤ ((D z).toNat : ℤ) := by exact_mod_cast h3
    omega
  · intro h
    refine ⟨by simp only [Set.mem_setOf_eq]; omega, fun j hj => ?_⟩
    simp only [Set.mem_setOf_eq] at hj
    have : (k : ℤ) ≤ j := by omega
    exact_mod_cast this

/-- The level set {D = d} as a union of six pieces. -/
noncomputable def F (d : ℤ) : Finset (ℤ × ℤ) :=
  {(d, 0)} ∪ {(2 - d, 0)} ∪ (Finset.Icc 1 (d - 1)).image (fun c => (d - 1 - c, c)) ∪
    (Finset.Icc 1 (d - 3)).image (fun c => (c + 2 - d, c)) ∪
    (Finset.Icc 1 (d - 3)).image (fun t => (d - 3 - t, -t)) ∪
    (Finset.Icc 1 (d - 4)).image (fun t => (t + 3 - d, -t))

lemma level_eq (d : ℤ) (hd : 4 ≤ d) : {z : ℤ × ℤ | D z = d} = ↑(F d) := by
  ext ⟨b, c⟩
  simp only [Set.mem_setOf_eq, F, Finset.coe_union, Finset.coe_singleton, Finset.coe_image,
    Finset.coe_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Set.mem_Icc,
    Prod.mk.injEq]
  constructor
  · intro h
    simp only [D] at h
    split_ifs at h with h1 h2 h3 h4 h5
    · left; left; left; left; left; exact ⟨by omega, h1⟩
    · left; left; left; left; right; exact ⟨by omega, h1⟩
    · left; left; left; right; exact ⟨c, ⟨by omega, by omega⟩, by omega, rfl⟩
    · left; left; right; exact ⟨c, ⟨by omega, by omega⟩, by omega, rfl⟩
    · left; right; exact ⟨-c, ⟨by omega, by omega⟩, by omega, by omega⟩
    · right; exact ⟨-c, ⟨by omega, by omega⟩, by omega, by omega⟩
  · rintro (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨x, ⟨hx1, hx2⟩, rfl, rfl⟩) | ⟨x, ⟨hx1, hx2⟩, rfl, rfl⟩) |
      ⟨x, ⟨hx1, hx2⟩, rfl, rfl⟩) | ⟨x, ⟨hx1, hx2⟩, rfl, rfl⟩) <;>
    · simp only [D]
      split_ifs <;> omega

lemma F_card (d : ℤ) (hd : 4 ≤ d) : (F d).card = (4 * d - 9).toNat := by
  have i3 : Function.Injective (fun c : ℤ => (d - 1 - c, c)) := by
    intro x y h; simp only [Prod.mk.injEq] at h; omega
  have i4 : Function.Injective (fun c : ℤ => (c + 2 - d, c)) := by
    intro x y h; simp only [Prod.mk.injEq] at h; omega
  have i5 : Function.Injective (fun t : ℤ => (d - 3 - t, -t)) := by
    intro x y h; simp only [Prod.mk.injEq] at h; omega
  have i6 : Function.Injective (fun t : ℤ => (t + 3 - d, -t)) := by
    intro x y h; simp only [Prod.mk.injEq] at h; omega
  unfold F
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_singleton,
    Finset.card_singleton, Finset.card_image_of_injective _ i3, Finset.card_image_of_injective _ i4,
    Finset.card_image_of_injective _ i5, Finset.card_image_of_injective _ i6]
  · simp only [Int.card_Icc]
    omega
  all_goals (try simp only [Finset.disjoint_union_left])
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals (try refine ⟨?_, ?_⟩)
  all_goals
    simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton,
      Prod.ext_iff, not_exists, not_and, forall_exists_index, and_imp]
  all_goals (intros; omega)

end OMA.P_oeis_a243924

open OMA.P_oeis_a243924 in
theorem OMA.solution : type_of% @OMA.S_oeis_a243924.main := by
  intro n hn
  rw [row_eq]
  have hd : (4 : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by omega
  rw [level_eq _ hd, Set.ncard_coe_finset, F_card _ hd]
  omega
