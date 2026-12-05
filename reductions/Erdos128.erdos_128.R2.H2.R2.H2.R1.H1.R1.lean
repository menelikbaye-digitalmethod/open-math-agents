import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1

/-!
# Reduction Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1 of Erdos128.erdos_128.R2.H2.R2.H2.R1.H1

Reduces the base 13-vertex Vega graph `Υ₂⁰⁰` fractional sparse-half problem by proving directly
inside `main` (zero `sorry`):
1. Random-half cutoff (`random_half_sparse`): if `25 * Q(w) ≤ 4`, then `s = (1/2) * w` succeeds.
2. Independent-set `≥ 2/5` cutoff (`continuous_razborov_two_fifths`): any independent set of
   weight `≥ 2/5` yields a fractional sparse half with `25 * Q(s) ≤ 1`.
3. Exact Wagner-graph `V₈` sparse-half theorem (`wagner8_sparse_half`): proved completely via
   16-fold dihedral symmetry (`Aut(V₈) ≅ D₈`) and an 8-leaf exact rational degree-2 Handelman
   certificate.
4. Exact zero-weight fold `w(p₄) = 0` (`vega13_zero_p4_sparse_half`): deleting `p₄` folds
   `Υ₂⁰⁰ \ {p₄}` homomorphically onto `V₈` (`p₁ ↦ p₀`, `p₂ ↦ p₃`, `t₂ ↦ t₇`, `t₅ ↦ t₆`),
   closing the `w(p₄) = 0` boundary completely.
5. Full 8-fold automorphism symmetry breaking on `Υ₂⁰⁰` (`vega13_aut_symmetry`): forces
   `w(t₀) ≥ w(t₁)`, `w(t₀) ≥ w(t₃)`, and `w(t₃) ≥ w(t₄)`.

Splits the remaining strictly-positive-`p₄` instances into two strictly reduced hypotheses:
- `H1`: Gadget-heavy regime `∑ p : Fin 5, w (Sum.inl p) ≤ 1 / 2` with `0 < w (Sum.inl 4)`,
  8-fold symmetry, `4 < 25 * Q(w)`, and `w(I) < 2/5` for every independent set `I`.
- `H2`: Pentagon-heavy regime `1 / 2 < ∑ p : Fin 5, w (Sum.inl p)` with the same invariants.
-/

namespace OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1

open scoped Classical

def H1 : Prop :=
  let adj : Fin 5 ⊕ Fin 8 → Fin 5 ⊕ Fin 8 → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
        2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
        ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
        ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
        ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
        (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
        (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
        (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
        (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
        (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  ∀ w : Fin 5 ⊕ Fin 8 → ℝ,
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inl 4) →
    w (Sum.inr 1) ≤ w (Sum.inr 0) →
    w (Sum.inr 3) ≤ w (Sum.inr 0) →
    w (Sum.inr 4) ≤ w (Sum.inr 3) →
    (∑ p : Fin 5, w (Sum.inl p)) ≤ 1 / 2 →
    4 < 25 * (∑ x, ∑ y, if adj x y then w x * w y else 0) →
    (∀ I : Finset (Fin 5 ⊕ Fin 8), (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    ∃ s : Fin 5 ⊕ Fin 8 → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if adj x y then s x * s y else 0) ≤ 1

def H2 : Prop :=
  let adj : Fin 5 ⊕ Fin 8 → Fin 5 ⊕ Fin 8 → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
        2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
        ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
        ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
        ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
        (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
        (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
        (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
        (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
        (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  ∀ w : Fin 5 ⊕ Fin 8 → ℝ,
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inl 4) →
    w (Sum.inr 1) ≤ w (Sum.inr 0) →
    w (Sum.inr 3) ≤ w (Sum.inr 0) →
    w (Sum.inr 4) ≤ w (Sum.inr 3) →
    1 / 2 < (∑ p : Fin 5, w (Sum.inl p)) →
    4 < 25 * (∑ x, ∑ y, if adj x y then w x * w y else 0) →
    (∀ I : Finset (Fin 5 ⊕ Fin 8), (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    ∃ s : Fin 5 ⊕ Fin 8 → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if adj x y then s x * s y else 0) ≤ 1

section Helpers

/- ### Part 1: Wagner Graph V8 Sparse-Half Theorem (8-Leaf Exact Certificate) -/

private abbrev v8Adj (x y : Fin 8) : Bool :=
  match x.val, y.val with
  | 0, 1 | 0, 2 | 0, 4 | 1, 0 | 1, 3 | 1, 5 | 2, 0 | 2, 3 | 2, 6
  | 3, 1 | 3, 2 | 3, 7 | 4, 0 | 4, 5 | 4, 7 | 5, 1 | 5, 4 | 5, 6
  | 6, 2 | 6, 5 | 6, 7 | 7, 3 | 7, 4 | 7, 6 => true
  | _, _ => false

private lemma v8Adj_symm (x y : Fin 8) : v8Adj x y = v8Adj y x := by
  revert x y; decide

private lemma v8Adj_irrefl (x : Fin 8) : v8Adj x x = false := by
  revert x; decide

private lemma v8Adj_tf (x y z : Fin 8) (hxy : v8Adj x y = true) (hyz : v8Adj y z = true) :
    v8Adj x z = false := by
  revert x y z hxy hyz; decide

private lemma fv_sparse_half (w : Fin 8 → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (F : Finset (Fin 8)) (v : Fin 8) (hvF : v ∉ F)
    (hF_le : (∑ x ∈ F, w x) ≤ 1 / 2)
    (hFv_ge : 1 / 2 ≤ (∑ x ∈ F, w x) + w v)
    (hcost : 25 * ((∑ x ∈ F, ∑ y ∈ F, if v8Adj x y then w x * w y else 0) +
      2 * (1 / 2 - ∑ x ∈ F, w x) * (∑ x ∈ F, if v8Adj x v then w x else 0)) ≤ 1) :
    ∃ s : Fin 8 → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x : Fin 8, ∑ y : Fin 8, if v8Adj x y then s x * s y else 0) ≤ 1 := by
  set r : ℝ := 1 / 2 - ∑ x ∈ F, w x
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith
  have hr_le : r ≤ w v := by dsimp only [r]; linarith
  let s : Fin 8 → ℝ := fun z => if z ∈ F then w z else if z = v then r else 0
  refine ⟨s, ?_, ?_, ?_⟩
  · intro z; dsimp only [s]; split_ifs
    · exact ⟨hw0 z, le_refl _⟩
    · subst z; exact ⟨hr0, hr_le⟩
    · exact ⟨le_refl 0, hw0 z⟩
  · have hsupp : ∑ z : Fin 8, s z = ∑ z ∈ insert v F, s z := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      simp only [Finset.mem_insert, not_or] at hz
      simp only [s, if_neg hz.2, if_neg hz.1]
    rw [hsupp, Finset.sum_insert hvF]
    have hsv : s v = r := by simp only [s, if_neg hvF, ite_true]
    have hsF : ∑ z ∈ F, s z = ∑ z ∈ F, w z := Finset.sum_congr rfl fun z hz => by simp only [s, if_pos hz]
    rw [hsv, hsF]; dsimp only [r]; ring
  · have hQ : (∑ x : Fin 8, ∑ y : Fin 8, if v8Adj x y then s x * s y else 0) =
        (∑ x ∈ F, ∑ y ∈ F, if v8Adj x y then w x * w y else 0) +
        2 * r * (∑ x ∈ F, if v8Adj x v then w x else 0) := by
      have hsupp_xy : (∑ x : Fin 8, ∑ y : Fin 8, if v8Adj x y then s x * s y else 0) =
          ∑ x ∈ insert v F, ∑ y ∈ insert v F, if v8Adj x y then s x * s y else 0 := by
        symm; refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
        · intro x hx
          have hx' : x ≠ v ∧ x ∉ F := by simpa [Finset.mem_sdiff, Finset.mem_insert, not_or] using hx
          refine Finset.sum_eq_zero fun y _ => by simp only [s, if_neg hx'.2, if_neg hx'.1, zero_mul, ite_self]
        · intro x _
          refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
          simp only [Finset.mem_insert, not_or] at hy
          simp only [s, if_neg hy.2, if_neg hy.1, mul_zero, ite_self]
      rw [hsupp_xy, Finset.sum_insert hvF]
      simp_rw [Finset.sum_insert hvF]
      rw [Finset.sum_add_distrib, v8Adj_irrefl v, if_neg (by decide), zero_add]
      have hFF : (∑ x ∈ F, ∑ y ∈ F, if v8Adj x y then s x * s y else 0) =
          ∑ x ∈ F, ∑ y ∈ F, if v8Adj x y then w x * w y else 0 :=
        Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by simp only [s, if_pos hx, if_pos hy]
      have hFv : (∑ x ∈ F, if v8Adj x v then s x * s v else 0) =
          r * (∑ x ∈ F, if v8Adj x v then w x else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => ?_
        simp only [s, if_pos hx, if_neg hvF, ite_true]; split_ifs <;> ring
      have hvF' : (∑ y ∈ F, if v8Adj v y then s v * s y else 0) =
          r * (∑ x ∈ F, if v8Adj x v then w x else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => ?_
        rw [v8Adj_symm v x]; simp only [s, if_pos hx, if_neg hvF, ite_true]; split_ifs <;> ring
      rw [hFF, hFv, hvF']; ring
    rw [hQ]; exact hcost

set_option maxHeartbeats 1600000 in
private theorem wagner8_sym_sparse_half (w : Fin 8 → ℝ)
    (hw0 : ∀ z, 0 ≤ w z) (hwsum : (∑ z, w z) = 1)
    (hmax : ∀ z : Fin 8, w z ≤ w 0) (h24 : w 4 ≤ w 2)
    (hI0 : w 0 + w 3 + w 5 ≤ 2 / 5)
    (hI1 : w 0 + w 3 + w 6 ≤ 2 / 5)
    (hI2 : w 0 + w 5 + w 7 ≤ 2 / 5)
    (hI3 : w 1 + w 2 + w 4 ≤ 2 / 5)
    (hI4 : w 1 + w 2 + w 7 ≤ 2 / 5)
    (hI5 : w 1 + w 4 + w 6 ≤ 2 / 5)
    (hI6 : w 2 + w 5 + w 7 ≤ 2 / 5)
    (hI7 : w 3 + w 4 + w 6 ≤ 2 / 5) :
    ∃ s : Fin 8 → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x : Fin 8, ∑ y : Fin 8, if v8Adj x y then s x * s y else 0) ≤ 1 := by
  let L0 : ℝ := w 0; let L1 : ℝ := w 1; let L2 : ℝ := w 2; let L3 : ℝ := w 3
  let L4 : ℝ := w 4; let L5 : ℝ := w 5; let L6 : ℝ := w 6; let L7 : ℝ := w 7
  have hL0 : 0 ≤ L0 := hw0 0; have hL1 : 0 ≤ L1 := hw0 1; have hL2 : 0 ≤ L2 := hw0 2; have hL3 : 0 ≤ L3 := hw0 3
  have hL4 : 0 ≤ L4 := hw0 4; have hL5 : 0 ≤ L5 := hw0 5; have hL6 : 0 ≤ L6 := hw0 6; have hL7 : 0 ≤ L7 := hw0 7
  let L8  : ℝ := 2 * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7) - 5 * (w 0 + w 3 + w 5)
  let L9  : ℝ := 2 * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7) - 5 * (w 0 + w 3 + w 6)
  let L10 : ℝ := 2 * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7) - 5 * (w 0 + w 5 + w 7)
  let L11 : ℝ := 2 * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7) - 5 * (w 1 + w 2 + w 4)
  let L12 : ℝ := 2 * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7) - 5 * (w 1 + w 2 + w 7)
  let L13 : ℝ := 2 * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7) - 5 * (w 1 + w 4 + w 6)
  let L14 : ℝ := 2 * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7) - 5 * (w 2 + w 5 + w 7)
  let L15 : ℝ := 2 * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7) - 5 * (w 3 + w 4 + w 6)
  have hS8 : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 = 1 := by simpa [Fin.sum_univ_eight] using hwsum
  have hL8  : 0 ≤ L8  := by dsimp only [L8]; linarith
  have hL9  : 0 ≤ L9  := by dsimp only [L9]; linarith
  have hL10 : 0 ≤ L10 := by dsimp only [L10]; linarith
  have hL11 : 0 ≤ L11 := by dsimp only [L11]; linarith
  have hL12 : 0 ≤ L12 := by dsimp only [L12]; linarith
  have hL13 : 0 ≤ L13 := by dsimp only [L13]; linarith
  have hL14 : 0 ≤ L14 := by dsimp only [L14]; linarith
  have hL15 : 0 ≤ L15 := by dsimp only [L15]; linarith
  let L16 : ℝ := w 0 - w 1; let L17 : ℝ := w 0 - w 2; let L18 : ℝ := w 0 - w 3; let L19 : ℝ := w 0 - w 4
  let L20 : ℝ := w 0 - w 5; let L21 : ℝ := w 0 - w 6; let L22 : ℝ := w 0 - w 7; let L23 : ℝ := w 2 - w 4
  have hL16 : 0 ≤ L16 := sub_nonneg.mpr (hmax 1); have hL17 : 0 ≤ L17 := sub_nonneg.mpr (hmax 2)
  have hL18 : 0 ≤ L18 := sub_nonneg.mpr (hmax 3); have hL19 : 0 ≤ L19 := sub_nonneg.mpr (hmax 4)
  have hL20 : 0 ≤ L20 := sub_nonneg.mpr (hmax 5); have hL21 : 0 ≤ L21 := sub_nonneg.mpr (hmax 6)
  have hL22 : 0 ≤ L22 := sub_nonneg.mpr (hmax 7); have hL23 : 0 ≤ L23 := sub_nonneg.mpr h24
  by_cases hb24 : (0 : ℝ) ≤ w 0 + (-w 1) + (-w 2) + w 3 + w 4 + (-w 5) + w 6 + (-w 7)
  · let L24 : ℝ := w 0 + (-w 1) + (-w 2) + w 3 + w 4 + (-w 5) + w 6 + (-w 7)
    have hL24 : 0 ≤ L24 := hb24
    by_cases hb25 : (0 : ℝ) ≤ (-w 0) + w 1 + w 2 + (-w 3) + w 4 + (-w 5) + (-w 6) + w 7
    · let L25 : ℝ := (-w 0) + w 1 + w 2 + (-w 3) + w 4 + (-w 5) + (-w 6) + w 7
      have hL25 : 0 ≤ L25 := hb25
      have hF_le : (∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) ≤ 1 / 2 := by
        have hcomb : (∑ z : Fin 8, w z) - 2 * (∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) = (1 : ℝ) * L24 := by
          simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, L24]; ring
        have hnn : (0 : ℝ) ≤ (1 : ℝ) * L24 := by positivity
        rw [hwsum] at hcomb; linarith
      have hFv_ge : 1 / 2 ≤ (∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) + w 4 := by
        have hcomb : 2 * ((∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) + w 4) - (∑ z : Fin 8, w z) = (1 : ℝ) * L5 + (1 / 5 : ℝ) * L8 + (2 / 5 : ℝ) * L9 + (1 / 5 : ℝ) * L13 + (1 / 5 : ℝ) * L14 := by
          simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, L13, L14, L5, L8, L9]; ring
        have hnn : (0 : ℝ) ≤ (1 : ℝ) * L5 + (1 / 5 : ℝ) * L8 + (2 / 5 : ℝ) * L9 + (1 / 5 : ℝ) * L13 + (1 / 5 : ℝ) * L14 := by positivity
        rw [hwsum] at hcomb; linarith
      refine fv_sparse_half w hw0 ({(1 : Fin 8), (2 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)) (4 : Fin 8) (by decide) hF_le hFv_ge ?_
      have hq_nn : (0 : ℝ) ≤ (20 : ℝ) * (L1 * L23) +
          (10 : ℝ) * (L1 * L25) +
          (20 : ℝ) * (L2 * L23) +
          (20 : ℝ) * (L4 * L23) +
          (20 : ℝ) * (L7 * L23) +
          (4 : ℝ) * (L8 * L9) +
          (4 : ℝ) * (L9 * L9) +
          (4 : ℝ) * (L9 * L11) +
          (4 : ℝ) * (L9 * L13) +
          (4 : ℝ) * (L10 * L11) +
          (6 : ℝ) * (L10 * L25) +
          (4 : ℝ) * (L11 * L11) +
          (4 : ℝ) * (L11 * L15) +
          (8 : ℝ) * (L11 * L25) +
          (10 : ℝ) * (L14 * L25) +
          (6 : ℝ) * (L15 * L25) := by positivity
      have hq_id : 2 * (∑ z : Fin 8, w z) ^ 2 - 2 * (25 * ((∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), ∑ y ∈ ({(1 : Fin 8), (2 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), if v8Adj x y then w x * w y else 0) + 2 * ((∑ z : Fin 8, w z) / 2 - ∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) * (∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), if v8Adj x (4 : Fin 8) then w x else 0))) = (20 : ℝ) * (L1 * L23) +
          (10 : ℝ) * (L1 * L25) +
          (20 : ℝ) * (L2 * L23) +
          (20 : ℝ) * (L4 * L23) +
          (20 : ℝ) * (L7 * L23) +
          (4 : ℝ) * (L8 * L9) +
          (4 : ℝ) * (L9 * L9) +
          (4 : ℝ) * (L9 * L11) +
          (4 : ℝ) * (L9 * L13) +
          (4 : ℝ) * (L10 * L11) +
          (6 : ℝ) * (L10 * L25) +
          (4 : ℝ) * (L11 * L11) +
          (4 : ℝ) * (L11 * L15) +
          (8 : ℝ) * (L11 * L25) +
          (10 : ℝ) * (L14 * L25) +
          (6 : ℝ) * (L15 * L25) := by
        simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, show v8Adj 1 1 = false from rfl, show v8Adj 1 2 = false from rfl, show v8Adj 1 5 = true from rfl, show v8Adj 1 7 = false from rfl, show v8Adj 1 4 = false from rfl, show v8Adj 2 1 = false from rfl, show v8Adj 2 2 = false from rfl, show v8Adj 2 5 = false from rfl, show v8Adj 2 7 = false from rfl, show v8Adj 2 4 = false from rfl, show v8Adj 5 1 = true from rfl, show v8Adj 5 2 = false from rfl, show v8Adj 5 5 = false from rfl, show v8Adj 5 7 = false from rfl, show v8Adj 5 4 = true from rfl, show v8Adj 7 1 = false from rfl, show v8Adj 7 2 = false from rfl, show v8Adj 7 5 = false from rfl, show v8Adj 7 7 = false from rfl, show v8Adj 7 4 = true from rfl, Bool.false_eq_true, ite_true, ite_false, L1, L10, L11, L13, L14, L15, L2, L23, L25, L4, L7, L8, L9]; ring
      rw [hwsum] at hq_id; linarith
    · let L25 : ℝ := w 0 + (-w 1) + (-w 2) + w 3 + (-w 4) + w 5 + w 6 + (-w 7)
      have hL25 : 0 ≤ L25 := by dsimp only [L25]; linarith
      by_cases hb26 : (0 : ℝ) ≤ (-w 0) + w 1 + w 2 + (-w 3) + w 4 + (-w 5) + w 6 + (-w 7)
      · let L26 : ℝ := (-w 0) + w 1 + w 2 + (-w 3) + w 4 + (-w 5) + w 6 + (-w 7)
        have hL26 : 0 ≤ L26 := hb26
        have hF_le : (∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) ≤ 1 / 2 := by
          have hcomb : (∑ z : Fin 8, w z) - 2 * (∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) = (1 : ℝ) * L26 := by
            simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, L26]; ring
          have hnn : (0 : ℝ) ≤ (1 : ℝ) * L26 := by positivity
          rw [hwsum] at hcomb; linarith
        have hFv_ge : 1 / 2 ≤ (∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) + w 6 := by
          have hcomb : 2 * ((∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) + w 6) - (∑ z : Fin 8, w z) = (1 : ℝ) * L7 + (1 / 5 : ℝ) * L10 + (2 / 5 : ℝ) * L11 + (1 / 5 : ℝ) * L12 + (1 / 5 : ℝ) * L15 := by
            simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, L10, L11, L12, L15, L7]; ring
          have hnn : (0 : ℝ) ≤ (1 : ℝ) * L7 + (1 / 5 : ℝ) * L10 + (2 / 5 : ℝ) * L11 + (1 / 5 : ℝ) * L12 + (1 / 5 : ℝ) * L15 := by positivity
          rw [hwsum] at hcomb; linarith
        refine fv_sparse_half w hw0 ({(0 : Fin 8), (3 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)) (6 : Fin 8) (by decide) hF_le hFv_ge ?_
        have hq_nn : (0 : ℝ) ≤ (100 / 3 : ℝ) * (L2 * L21) +
            (50 / 3 : ℝ) * (L3 * L25) +
            (100 / 3 : ℝ) * (L5 * L21) +
            (4 : ℝ) * (L9 * L9) +
            (4 : ℝ) * (L9 * L11) +
            (4 : ℝ) * (L9 * L13) +
            (4 : ℝ) * (L9 * L14) +
            (20 / 3 : ℝ) * (L9 * L25) +
            (10 : ℝ) * (L10 * L25) +
            (4 : ℝ) * (L11 * L11) +
            (4 : ℝ) * (L11 * L12) +
            (4 : ℝ) * (L11 * L15) +
            (20 / 3 : ℝ) * (L11 * L21) +
            (10 / 3 : ℝ) * (L13 * L25) +
            (20 / 3 : ℝ) * (L14 * L21) +
            (10 / 3 : ℝ) * (L14 * L25) := by positivity
        have hq_id : 2 * (∑ z : Fin 8, w z) ^ 2 - 2 * (25 * ((∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), ∑ y ∈ ({(0 : Fin 8), (3 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), if v8Adj x y then w x * w y else 0) + 2 * ((∑ z : Fin 8, w z) / 2 - ∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) * (∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), if v8Adj x (6 : Fin 8) then w x else 0))) = (100 / 3 : ℝ) * (L2 * L21) +
            (50 / 3 : ℝ) * (L3 * L25) +
            (100 / 3 : ℝ) * (L5 * L21) +
            (4 : ℝ) * (L9 * L9) +
            (4 : ℝ) * (L9 * L11) +
            (4 : ℝ) * (L9 * L13) +
            (4 : ℝ) * (L9 * L14) +
            (20 / 3 : ℝ) * (L9 * L25) +
            (10 : ℝ) * (L10 * L25) +
            (4 : ℝ) * (L11 * L11) +
            (4 : ℝ) * (L11 * L12) +
            (4 : ℝ) * (L11 * L15) +
            (20 / 3 : ℝ) * (L11 * L21) +
            (10 / 3 : ℝ) * (L13 * L25) +
            (20 / 3 : ℝ) * (L14 * L21) +
            (10 / 3 : ℝ) * (L14 * L25) := by
          simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, show v8Adj 0 0 = false from rfl, show v8Adj 0 3 = false from rfl, show v8Adj 0 5 = false from rfl, show v8Adj 0 7 = false from rfl, show v8Adj 0 6 = false from rfl, show v8Adj 3 0 = false from rfl, show v8Adj 3 3 = false from rfl, show v8Adj 3 5 = false from rfl, show v8Adj 3 7 = true from rfl, show v8Adj 3 6 = false from rfl, show v8Adj 5 0 = false from rfl, show v8Adj 5 3 = false from rfl, show v8Adj 5 5 = false from rfl, show v8Adj 5 7 = false from rfl, show v8Adj 5 6 = true from rfl, show v8Adj 7 0 = false from rfl, show v8Adj 7 3 = true from rfl, show v8Adj 7 5 = false from rfl, show v8Adj 7 7 = false from rfl, show v8Adj 7 6 = true from rfl, Bool.false_eq_true, ite_true, ite_false, L10, L11, L12, L13, L14, L15, L2, L21, L25, L3, L5, L9]; ring
        rw [hwsum] at hq_id; linarith
      · let L26 : ℝ := w 0 + (-w 1) + (-w 2) + w 3 + (-w 4) + w 5 + (-w 6) + w 7
        have hL26 : 0 ≤ L26 := by dsimp only [L26]; linarith
        have hF_le : (∑ x ∈ ({(0 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) ≤ 1 / 2 := by
          have hcomb : (∑ z : Fin 8, w z) - 2 * (∑ x ∈ ({(0 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) = (1 : ℝ) * L7 + (3 / 5 : ℝ) * L10 + (1 / 5 : ℝ) * L12 + (1 / 5 : ℝ) * L15 := by
            simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, L10, L12, L15, L7]; ring
          have hnn : (0 : ℝ) ≤ (1 : ℝ) * L7 + (3 / 5 : ℝ) * L10 + (1 / 5 : ℝ) * L12 + (1 / 5 : ℝ) * L15 := by positivity
          rw [hwsum] at hcomb; linarith
        have hFv_ge : 1 / 2 ≤ (∑ x ∈ ({(0 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) + w 3 := by
          have hcomb : 2 * ((∑ x ∈ ({(0 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) + w 3) - (∑ z : Fin 8, w z) = (1 : ℝ) * L26 := by
            simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, L26]; ring
          have hnn : (0 : ℝ) ≤ (1 : ℝ) * L26 := by positivity
          rw [hwsum] at hcomb; linarith
        refine fv_sparse_half w hw0 ({(0 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)) (3 : Fin 8) (by decide) hF_le hFv_ge ?_
        have hq_nn : (0 : ℝ) ≤ (10 : ℝ) * (L4 * L12) +
            (10 : ℝ) * (L4 * L15) +
            (2 : ℝ) * (L9 * L10) +
            (2 : ℝ) * (L9 * L11) +
            (10 : ℝ) * (L10 * L22) +
            (10 : ℝ) * (L10 * L25) +
            (10 : ℝ) * (L11 * L18) +
            (5 : ℝ) * (L11 * L25) +
            (5 : ℝ) * (L11 * L26) +
            (2 : ℝ) * (L12 * L15) +
            (2 : ℝ) * (L15 * L15) := by positivity
        have hq_id : 2 * (∑ z : Fin 8, w z) ^ 2 - 2 * (25 * ((∑ x ∈ ({(0 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), ∑ y ∈ ({(0 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), if v8Adj x y then w x * w y else 0) + 2 * ((∑ z : Fin 8, w z) / 2 - ∑ x ∈ ({(0 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) * (∑ x ∈ ({(0 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), if v8Adj x (3 : Fin 8) then w x else 0))) = (10 : ℝ) * (L4 * L12) +
            (10 : ℝ) * (L4 * L15) +
            (2 : ℝ) * (L9 * L10) +
            (2 : ℝ) * (L9 * L11) +
            (10 : ℝ) * (L10 * L22) +
            (10 : ℝ) * (L10 * L25) +
            (10 : ℝ) * (L11 * L18) +
            (5 : ℝ) * (L11 * L25) +
            (5 : ℝ) * (L11 * L26) +
            (2 : ℝ) * (L12 * L15) +
            (2 : ℝ) * (L15 * L15) := by
          simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, show v8Adj 0 0 = false from rfl, show v8Adj 0 5 = false from rfl, show v8Adj 0 7 = false from rfl, show v8Adj 0 3 = false from rfl, show v8Adj 5 0 = false from rfl, show v8Adj 5 5 = false from rfl, show v8Adj 5 7 = false from rfl, show v8Adj 5 3 = false from rfl, show v8Adj 7 0 = false from rfl, show v8Adj 7 5 = false from rfl, show v8Adj 7 7 = false from rfl, show v8Adj 7 3 = true from rfl, Bool.false_eq_true, ite_true, ite_false, L10, L11, L12, L15, L18, L22, L25, L26, L4, L9]; ring
        rw [hwsum] at hq_id; linarith
  · let L24 : ℝ := (-w 0) + w 1 + w 2 + (-w 3) + (-w 4) + w 5 + (-w 6) + w 7
    have hL24 : 0 ≤ L24 := by dsimp only [L24]; linarith
    by_cases hb25 : (0 : ℝ) ≤ (-w 0) + w 1 + w 2 + (-w 3) + w 4 + (-w 5) + w 6 + (-w 7)
    · let L25 : ℝ := (-w 0) + w 1 + w 2 + (-w 3) + w 4 + (-w 5) + w 6 + (-w 7)
      have hL25 : 0 ≤ L25 := hb25
      by_cases hb26 : (0 : ℝ) ≤ w 0 + (-w 1) + (-w 2) + w 3 + (-w 4) + w 5 + w 6 + (-w 7)
      · let L26 : ℝ := w 0 + (-w 1) + (-w 2) + w 3 + (-w 4) + w 5 + w 6 + (-w 7)
        have hL26 : 0 ≤ L26 := hb26
        have hF_le : (∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) ≤ 1 / 2 := by
          have hcomb : (∑ z : Fin 8, w z) - 2 * (∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) = (1 : ℝ) * L25 := by
            simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, L25]; ring
          have hnn : (0 : ℝ) ≤ (1 : ℝ) * L25 := by positivity
          rw [hwsum] at hcomb; linarith
        have hFv_ge : 1 / 2 ≤ (∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) + w 6 := by
          have hcomb : 2 * ((∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) + w 6) - (∑ z : Fin 8, w z) = (1 : ℝ) * L7 + (1 / 5 : ℝ) * L10 + (2 / 5 : ℝ) * L11 + (1 / 5 : ℝ) * L12 + (1 / 5 : ℝ) * L15 := by
            simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, L10, L11, L12, L15, L7]; ring
          have hnn : (0 : ℝ) ≤ (1 : ℝ) * L7 + (1 / 5 : ℝ) * L10 + (2 / 5 : ℝ) * L11 + (1 / 5 : ℝ) * L12 + (1 / 5 : ℝ) * L15 := by positivity
          rw [hwsum] at hcomb; linarith
        refine fv_sparse_half w hw0 ({(0 : Fin 8), (3 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)) (6 : Fin 8) (by decide) hF_le hFv_ge ?_
        have hq_nn : (0 : ℝ) ≤ (25 : ℝ) * (L1 * L21) +
            (25 : ℝ) * (L2 * L21) +
            (25 : ℝ) * (L3 * L26) +
            (25 : ℝ) * (L5 * L21) +
            (2 : ℝ) * (L9 * L9) +
            (5 : ℝ) * (L9 * L11) +
            (2 : ℝ) * (L9 * L12) +
            (3 : ℝ) * (L9 * L13) +
            (3 : ℝ) * (L9 * L14) +
            (5 : ℝ) * (L9 * L24) +
            (5 / 2 : ℝ) * (L10 * L24) +
            (15 / 2 : ℝ) * (L10 * L26) +
            (4 : ℝ) * (L11 * L11) +
            (3 : ℝ) * (L11 * L12) +
            (4 : ℝ) * (L11 * L15) +
            (5 : ℝ) * (L11 * L21) +
            (1 : ℝ) * (L12 * L13) +
            (1 : ℝ) * (L12 * L14) := by positivity
        have hq_id : 2 * (∑ z : Fin 8, w z) ^ 2 - 2 * (25 * ((∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), ∑ y ∈ ({(0 : Fin 8), (3 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), if v8Adj x y then w x * w y else 0) + 2 * ((∑ z : Fin 8, w z) / 2 - ∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) * (∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), if v8Adj x (6 : Fin 8) then w x else 0))) = (25 : ℝ) * (L1 * L21) +
            (25 : ℝ) * (L2 * L21) +
            (25 : ℝ) * (L3 * L26) +
            (25 : ℝ) * (L5 * L21) +
            (2 : ℝ) * (L9 * L9) +
            (5 : ℝ) * (L9 * L11) +
            (2 : ℝ) * (L9 * L12) +
            (3 : ℝ) * (L9 * L13) +
            (3 : ℝ) * (L9 * L14) +
            (5 : ℝ) * (L9 * L24) +
            (5 / 2 : ℝ) * (L10 * L24) +
            (15 / 2 : ℝ) * (L10 * L26) +
            (4 : ℝ) * (L11 * L11) +
            (3 : ℝ) * (L11 * L12) +
            (4 : ℝ) * (L11 * L15) +
            (5 : ℝ) * (L11 * L21) +
            (1 : ℝ) * (L12 * L13) +
            (1 : ℝ) * (L12 * L14) := by
          simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, show v8Adj 0 0 = false from rfl, show v8Adj 0 3 = false from rfl, show v8Adj 0 5 = false from rfl, show v8Adj 0 7 = false from rfl, show v8Adj 0 6 = false from rfl, show v8Adj 3 0 = false from rfl, show v8Adj 3 3 = false from rfl, show v8Adj 3 5 = false from rfl, show v8Adj 3 7 = true from rfl, show v8Adj 3 6 = false from rfl, show v8Adj 5 0 = false from rfl, show v8Adj 5 3 = false from rfl, show v8Adj 5 5 = false from rfl, show v8Adj 5 7 = false from rfl, show v8Adj 5 6 = true from rfl, show v8Adj 7 0 = false from rfl, show v8Adj 7 3 = true from rfl, show v8Adj 7 5 = false from rfl, show v8Adj 7 7 = false from rfl, show v8Adj 7 6 = true from rfl, Bool.false_eq_true, ite_true, ite_false, L1, L10, L11, L12, L13, L14, L15, L2, L21, L24, L26, L3, L5, L9]; ring
        rw [hwsum] at hq_id; linarith
      · let L26 : ℝ := (-w 0) + w 1 + w 2 + (-w 3) + w 4 + (-w 5) + (-w 6) + w 7
        have hL26 : 0 ≤ L26 := by dsimp only [L26]; linarith
        by_cases hb27 : (0 : ℝ) ≤ (-3 : ℝ) * w 0 + (-3 : ℝ) * w 1 + (-3 : ℝ) * w 2 + (37 : ℝ) * w 3 + (-3 : ℝ) * w 4 + (-3 : ℝ) * w 5 + (-3 : ℝ) * w 6 + (-3 : ℝ) * w 7
        · let L27 : ℝ := (-3 : ℝ) * w 0 + (-3 : ℝ) * w 1 + (-3 : ℝ) * w 2 + (37 : ℝ) * w 3 + (-3 : ℝ) * w 4 + (-3 : ℝ) * w 5 + (-3 : ℝ) * w 6 + (-3 : ℝ) * w 7
          have hL27 : 0 ≤ L27 := hb27
          have hF_le : (∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) ≤ 1 / 2 := by
            have hcomb : (∑ z : Fin 8, w z) - 2 * (∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) = (8 / 25 : ℝ) * L8 + (18 / 25 : ℝ) * L12 + (8 / 25 : ℝ) * L15 + (1 / 25 : ℝ) * L27 := by
              simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, L12, L15, L27, L8]; ring
            have hnn : (0 : ℝ) ≤ (8 / 25 : ℝ) * L8 + (18 / 25 : ℝ) * L12 + (8 / 25 : ℝ) * L15 + (1 / 25 : ℝ) * L27 := by positivity
            rw [hwsum] at hcomb; linarith
          have hFv_ge : 1 / 2 ≤ (∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) + w 4 := by
            have hcomb : 2 * ((∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) + w 4) - (∑ z : Fin 8, w z) = (1 : ℝ) * L26 := by
              simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, L26]; ring
            have hnn : (0 : ℝ) ≤ (1 : ℝ) * L26 := by positivity
            rw [hwsum] at hcomb; linarith
          refine fv_sparse_half w hw0 ({(1 : Fin 8), (2 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)) (4 : Fin 8) (by decide) hF_le hFv_ge ?_
          have hq_nn : (0 : ℝ) ≤ (8 / 3 : ℝ) * (L8 * L10) +
              (8 / 15 : ℝ) * (L8 * L14) +
              (8 / 3 : ℝ) * (L8 * L15) +
              (8 / 3 : ℝ) * (L8 * L23) +
              (4 / 3 : ℝ) * (L8 * L24) +
              (4 / 3 : ℝ) * (L8 * L26) +
              (58 / 15 : ℝ) * (L10 * L12) +
              (16 / 5 : ℝ) * (L10 * L15) +
              (2 / 5 : ℝ) * (L10 * L27) +
              (2 / 15 : ℝ) * (L12 * L12) +
              (50 / 3 : ℝ) * (L12 * L22) +
              (25 / 3 : ℝ) * (L12 * L24) +
              (16 / 5 : ℝ) * (L15 * L15) +
              (1 / 3 : ℝ) * (L15 * L27) +
              (1 / 3 : ℝ) * (L19 * L27) +
              (1 / 6 : ℝ) * (L24 * L27) +
              (1 / 6 : ℝ) * (L26 * L27) := by positivity
          have hq_id : 2 * (∑ z : Fin 8, w z) ^ 2 - 2 * (25 * ((∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), ∑ y ∈ ({(1 : Fin 8), (2 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), if v8Adj x y then w x * w y else 0) + 2 * ((∑ z : Fin 8, w z) / 2 - ∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) * (∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), if v8Adj x (4 : Fin 8) then w x else 0))) = (8 / 3 : ℝ) * (L8 * L10) +
              (8 / 15 : ℝ) * (L8 * L14) +
              (8 / 3 : ℝ) * (L8 * L15) +
              (8 / 3 : ℝ) * (L8 * L23) +
              (4 / 3 : ℝ) * (L8 * L24) +
              (4 / 3 : ℝ) * (L8 * L26) +
              (58 / 15 : ℝ) * (L10 * L12) +
              (16 / 5 : ℝ) * (L10 * L15) +
              (2 / 5 : ℝ) * (L10 * L27) +
              (2 / 15 : ℝ) * (L12 * L12) +
              (50 / 3 : ℝ) * (L12 * L22) +
              (25 / 3 : ℝ) * (L12 * L24) +
              (16 / 5 : ℝ) * (L15 * L15) +
              (1 / 3 : ℝ) * (L15 * L27) +
              (1 / 3 : ℝ) * (L19 * L27) +
              (1 / 6 : ℝ) * (L24 * L27) +
              (1 / 6 : ℝ) * (L26 * L27) := by
            simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, show v8Adj 1 1 = false from rfl, show v8Adj 1 2 = false from rfl, show v8Adj 1 7 = false from rfl, show v8Adj 1 4 = false from rfl, show v8Adj 2 1 = false from rfl, show v8Adj 2 2 = false from rfl, show v8Adj 2 7 = false from rfl, show v8Adj 2 4 = false from rfl, show v8Adj 7 1 = false from rfl, show v8Adj 7 2 = false from rfl, show v8Adj 7 7 = false from rfl, show v8Adj 7 4 = true from rfl, Bool.false_eq_true, ite_true, ite_false, L10, L12, L14, L15, L19, L22, L23, L24, L26, L27, L8]; ring
          rw [hwsum] at hq_id; linarith
        · let L27 : ℝ := (3 : ℝ) * w 0 + (3 : ℝ) * w 1 + (3 : ℝ) * w 2 + (-37 : ℝ) * w 3 + (3 : ℝ) * w 4 + (3 : ℝ) * w 5 + (3 : ℝ) * w 6 + (3 : ℝ) * w 7
          have hL27 : 0 ≤ L27 := by dsimp only [L27]; linarith
          have hF_le : (∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) ≤ 1 / 2 := by
            have hcomb : (∑ z : Fin 8, w z) - 2 * (∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) = (1 : ℝ) * L3 + (1 / 5 : ℝ) * L8 + (3 / 5 : ℝ) * L12 + (1 / 5 : ℝ) * L15 := by
              simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, L12, L15, L3, L8]; ring
            have hnn : (0 : ℝ) ≤ (1 : ℝ) * L3 + (1 / 5 : ℝ) * L8 + (3 / 5 : ℝ) * L12 + (1 / 5 : ℝ) * L15 := by positivity
            rw [hwsum] at hcomb; linarith
          have hFv_ge : 1 / 2 ≤ (∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) + w 5 := by
            have hcomb : 2 * ((∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) + w 5) - (∑ z : Fin 8, w z) = (1 : ℝ) * L24 := by
              simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, L24]; ring
            have hnn : (0 : ℝ) ≤ (1 : ℝ) * L24 := by positivity
            rw [hwsum] at hcomb; linarith
          refine fv_sparse_half w hw0 ({(1 : Fin 8), (2 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)) (5 : Fin 8) (by decide) hF_le hFv_ge ?_
          have hq_nn : (0 : ℝ) ≤ (16 / 31 : ℝ) * (L3 * L8) +
              (160 / 31 : ℝ) * (L3 * L13) +
              (64 / 155 : ℝ) * (L8 * L8) +
              (528 / 155 : ℝ) * (L8 * L10) +
              (528 / 155 : ℝ) * (L8 * L11) +
              (716 / 155 : ℝ) * (L8 * L12) +
              (80 / 31 : ℝ) * (L8 * L13) +
              (264 / 31 : ℝ) * (L8 * L26) +
              (48 / 31 : ℝ) * (L10 * L15) +
              (128 / 31 : ℝ) * (L11 * L15) +
              (4 / 5 : ℝ) * (L12 * L12) +
              (204 / 31 : ℝ) * (L12 * L13) +
              (68 / 155 : ℝ) * (L12 * L27) +
              (6 / 31 : ℝ) * (L14 * L27) +
              (48 / 31 : ℝ) * (L15 * L19) +
              (400 / 31 : ℝ) * (L15 * L23) +
              (24 / 31 : ℝ) * (L15 * L24) +
              (544 / 31 : ℝ) * (L15 * L26) +
              (15 / 31 : ℝ) * (L24 * L27) +
              (3 / 155 : ℝ) * (L27 * L27) := by positivity
          have hq_id : 2 * (∑ z : Fin 8, w z) ^ 2 - 2 * (25 * ((∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), ∑ y ∈ ({(1 : Fin 8), (2 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), if v8Adj x y then w x * w y else 0) + 2 * ((∑ z : Fin 8, w z) / 2 - ∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) * (∑ x ∈ ({(1 : Fin 8), (2 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), if v8Adj x (5 : Fin 8) then w x else 0))) = (16 / 31 : ℝ) * (L3 * L8) +
              (160 / 31 : ℝ) * (L3 * L13) +
              (64 / 155 : ℝ) * (L8 * L8) +
              (528 / 155 : ℝ) * (L8 * L10) +
              (528 / 155 : ℝ) * (L8 * L11) +
              (716 / 155 : ℝ) * (L8 * L12) +
              (80 / 31 : ℝ) * (L8 * L13) +
              (264 / 31 : ℝ) * (L8 * L26) +
              (48 / 31 : ℝ) * (L10 * L15) +
              (128 / 31 : ℝ) * (L11 * L15) +
              (4 / 5 : ℝ) * (L12 * L12) +
              (204 / 31 : ℝ) * (L12 * L13) +
              (68 / 155 : ℝ) * (L12 * L27) +
              (6 / 31 : ℝ) * (L14 * L27) +
              (48 / 31 : ℝ) * (L15 * L19) +
              (400 / 31 : ℝ) * (L15 * L23) +
              (24 / 31 : ℝ) * (L15 * L24) +
              (544 / 31 : ℝ) * (L15 * L26) +
              (15 / 31 : ℝ) * (L24 * L27) +
              (3 / 155 : ℝ) * (L27 * L27) := by
            simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, show v8Adj 1 1 = false from rfl, show v8Adj 1 2 = false from rfl, show v8Adj 1 7 = false from rfl, show v8Adj 1 5 = true from rfl, show v8Adj 2 1 = false from rfl, show v8Adj 2 2 = false from rfl, show v8Adj 2 7 = false from rfl, show v8Adj 2 5 = false from rfl, show v8Adj 7 1 = false from rfl, show v8Adj 7 2 = false from rfl, show v8Adj 7 7 = false from rfl, show v8Adj 7 5 = false from rfl, Bool.false_eq_true, ite_true, ite_false, L10, L11, L12, L13, L14, L15, L19, L23, L24, L26, L27, L3, L8]; ring
          rw [hwsum] at hq_id; linarith
    · let L25 : ℝ := w 0 + (-w 1) + (-w 2) + w 3 + (-w 4) + w 5 + (-w 6) + w 7
      have hL25 : 0 ≤ L25 := by dsimp only [L25]; linarith
      by_cases hb26 : (0 : ℝ) ≤ w 0 + (-w 1) + (-w 2) + w 3 + (-w 4) + w 5 + w 6 + (-w 7)
      · let L26 : ℝ := w 0 + (-w 1) + (-w 2) + w 3 + (-w 4) + w 5 + w 6 + (-w 7)
        have hL26 : 0 ≤ L26 := hb26
        have hF_le : (∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (6 : Fin 8)} : Finset (Fin 8)), w x) ≤ 1 / 2 := by
          have hcomb : (∑ z : Fin 8, w z) - 2 * (∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (6 : Fin 8)} : Finset (Fin 8)), w x) = (1 : ℝ) * L7 + (2 / 5 : ℝ) * L9 + (1 / 5 : ℝ) * L10 + (1 / 5 : ℝ) * L12 + (1 / 5 : ℝ) * L15 := by
            simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, L10, L12, L15, L7, L9]; ring
          have hnn : (0 : ℝ) ≤ (1 : ℝ) * L7 + (2 / 5 : ℝ) * L9 + (1 / 5 : ℝ) * L10 + (1 / 5 : ℝ) * L12 + (1 / 5 : ℝ) * L15 := by positivity
          rw [hwsum] at hcomb; linarith
        have hFv_ge : 1 / 2 ≤ (∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (6 : Fin 8)} : Finset (Fin 8)), w x) + w 5 := by
          have hcomb : 2 * ((∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (6 : Fin 8)} : Finset (Fin 8)), w x) + w 5) - (∑ z : Fin 8, w z) = (1 : ℝ) * L26 := by
            simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, L26]; ring
          have hnn : (0 : ℝ) ≤ (1 : ℝ) * L26 := by positivity
          rw [hwsum] at hcomb; linarith
        refine fv_sparse_half w hw0 ({(0 : Fin 8), (3 : Fin 8), (6 : Fin 8)} : Finset (Fin 8)) (5 : Fin 8) (by decide) hF_le hFv_ge ?_
        have hq_nn : (0 : ℝ) ≤ (10 : ℝ) * (L0 * L14) +
            (10 : ℝ) * (L2 * L13) +
            (2 : ℝ) * (L9 * L10) +
            (10 : ℝ) * (L9 * L21) +
            (10 : ℝ) * (L9 * L25) +
            (2 : ℝ) * (L10 * L11) +
            (2 : ℝ) * (L10 * L14) +
            (10 : ℝ) * (L11 * L20) +
            (5 : ℝ) * (L11 * L25) +
            (5 : ℝ) * (L11 * L26) +
            (2 : ℝ) * (L13 * L14) := by positivity
        have hq_id : 2 * (∑ z : Fin 8, w z) ^ 2 - 2 * (25 * ((∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (6 : Fin 8)} : Finset (Fin 8)), ∑ y ∈ ({(0 : Fin 8), (3 : Fin 8), (6 : Fin 8)} : Finset (Fin 8)), if v8Adj x y then w x * w y else 0) + 2 * ((∑ z : Fin 8, w z) / 2 - ∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (6 : Fin 8)} : Finset (Fin 8)), w x) * (∑ x ∈ ({(0 : Fin 8), (3 : Fin 8), (6 : Fin 8)} : Finset (Fin 8)), if v8Adj x (5 : Fin 8) then w x else 0))) = (10 : ℝ) * (L0 * L14) +
            (10 : ℝ) * (L2 * L13) +
            (2 : ℝ) * (L9 * L10) +
            (10 : ℝ) * (L9 * L21) +
            (10 : ℝ) * (L9 * L25) +
            (2 : ℝ) * (L10 * L11) +
            (2 : ℝ) * (L10 * L14) +
            (10 : ℝ) * (L11 * L20) +
            (5 : ℝ) * (L11 * L25) +
            (5 : ℝ) * (L11 * L26) +
            (2 : ℝ) * (L13 * L14) := by
          simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, show v8Adj 0 0 = false from rfl, show v8Adj 0 3 = false from rfl, show v8Adj 0 6 = false from rfl, show v8Adj 0 5 = false from rfl, show v8Adj 3 0 = false from rfl, show v8Adj 3 3 = false from rfl, show v8Adj 3 6 = false from rfl, show v8Adj 3 5 = false from rfl, show v8Adj 6 0 = false from rfl, show v8Adj 6 3 = false from rfl, show v8Adj 6 6 = false from rfl, show v8Adj 6 5 = true from rfl, Bool.false_eq_true, ite_true, ite_false, L0, L10, L11, L13, L14, L2, L20, L21, L25, L26, L9]; ring
        rw [hwsum] at hq_id; linarith
      · let L26 : ℝ := (-w 0) + w 1 + w 2 + (-w 3) + w 4 + (-w 5) + (-w 6) + w 7
        have hL26 : 0 ≤ L26 := by dsimp only [L26]; linarith
        have hF_le : (∑ x ∈ ({(0 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) ≤ 1 / 2 := by
          have hcomb : (∑ z : Fin 8, w z) - 2 * (∑ x ∈ ({(0 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) = (1 : ℝ) * L7 + (3 / 5 : ℝ) * L10 + (1 / 5 : ℝ) * L12 + (1 / 5 : ℝ) * L15 := by
            simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, L10, L12, L15, L7]; ring
          have hnn : (0 : ℝ) ≤ (1 : ℝ) * L7 + (3 / 5 : ℝ) * L10 + (1 / 5 : ℝ) * L12 + (1 / 5 : ℝ) * L15 := by positivity
          rw [hwsum] at hcomb; linarith
        have hFv_ge : 1 / 2 ≤ (∑ x ∈ ({(0 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) + w 3 := by
          have hcomb : 2 * ((∑ x ∈ ({(0 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) + w 3) - (∑ z : Fin 8, w z) = (1 : ℝ) * L25 := by
            simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, L25]; ring
          have hnn : (0 : ℝ) ≤ (1 : ℝ) * L25 := by positivity
          rw [hwsum] at hcomb; linarith
        refine fv_sparse_half w hw0 ({(0 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)) (3 : Fin 8) (by decide) hF_le hFv_ge ?_
        have hq_nn : (0 : ℝ) ≤ (5 : ℝ) * (L0 * L12) +
            (5 : ℝ) * (L4 * L15) +
            (5 : ℝ) * (L5 * L12) +
            (5 : ℝ) * (L7 * L12) +
            (2 : ℝ) * (L9 * L15) +
            (1 : ℝ) * (L10 * L12) +
            (20 : ℝ) * (L10 * L22) +
            (10 : ℝ) * (L10 * L24) +
            (3 : ℝ) * (L11 * L15) +
            (2 : ℝ) * (L15 * L15) +
            (5 : ℝ) * (L15 * L16) +
            (5 : ℝ) * (L15 * L17) := by positivity
        have hq_id : 2 * (∑ z : Fin 8, w z) ^ 2 - 2 * (25 * ((∑ x ∈ ({(0 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), ∑ y ∈ ({(0 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), if v8Adj x y then w x * w y else 0) + 2 * ((∑ z : Fin 8, w z) / 2 - ∑ x ∈ ({(0 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), w x) * (∑ x ∈ ({(0 : Fin 8), (5 : Fin 8), (7 : Fin 8)} : Finset (Fin 8)), if v8Adj x (3 : Fin 8) then w x else 0))) = (5 : ℝ) * (L0 * L12) +
            (5 : ℝ) * (L4 * L15) +
            (5 : ℝ) * (L5 * L12) +
            (5 : ℝ) * (L7 * L12) +
            (2 : ℝ) * (L9 * L15) +
            (1 : ℝ) * (L10 * L12) +
            (20 : ℝ) * (L10 * L22) +
            (10 : ℝ) * (L10 * L24) +
            (3 : ℝ) * (L11 * L15) +
            (2 : ℝ) * (L15 * L15) +
            (5 : ℝ) * (L15 * L16) +
            (5 : ℝ) * (L15 * L17) := by
          simp only [Fin.sum_univ_eight, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, show v8Adj 0 0 = false from rfl, show v8Adj 0 5 = false from rfl, show v8Adj 0 7 = false from rfl, show v8Adj 0 3 = false from rfl, show v8Adj 5 0 = false from rfl, show v8Adj 5 5 = false from rfl, show v8Adj 5 7 = false from rfl, show v8Adj 5 3 = false from rfl, show v8Adj 7 0 = false from rfl, show v8Adj 7 5 = false from rfl, show v8Adj 7 7 = false from rfl, show v8Adj 7 3 = true from rfl, Bool.false_eq_true, ite_true, ite_false, L0, L10, L11, L12, L15, L16, L17, L22, L24, L4, L5, L7, L9]; ring
        rw [hwsum] at hq_id; linarith

/- ### Part 2: General Weighted Sparse-Half Cutoffs & Homomorphism Pullback -/

private theorem random_half_sparse {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z) (hwsum : (∑ z, w z) = 1)
    (hQ : 25 * (∑ x : V, ∑ y : V, if R x y then w x * w y else 0) ≤ 4) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) ≤ 1 := by
  refine ⟨fun z => (1 / 2) * w z, fun z => ⟨by linarith [hw0 z], by linarith [hw0 z]⟩, ?_, ?_⟩
  · rw [← Finset.mul_sum, hwsum]; ring
  · have hscale : (∑ x : V, ∑ y : V, if R x y then ((1 / 2) * w x) * ((1 / 2) * w y) else 0) =
        (1 / 4) * (∑ x : V, ∑ y : V, if R x y then w x * w y else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [hscale]
    linarith

private theorem indep_ge_half_sparse {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (I : Finset V) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y) (hIw : 1 / 2 ≤ ∑ z ∈ I, w z) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) ≤ 1 := by
  set α := ∑ z ∈ I, w z
  have hα_pos : 0 < α := by linarith
  have hc0 : 0 ≤ 1 / (2 * α) := by positivity
  have hc1 : 1 / (2 * α) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  refine ⟨fun z => if z ∈ I then (1 / (2 * α)) * w z else 0, ?_, ?_, ?_⟩
  · intro z; dsimp only; split_ifs
    · exact ⟨mul_nonneg hc0 (hw0 z), by nlinarith [hw0 z]⟩
    · exact ⟨le_refl 0, hw0 z⟩
  · rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun z => z ∈ I) = I := by ext z; simp
    rw [hfilt, ← Finset.mul_sum]
    change (1 / (2 * α)) * α = 1 / 2
    have hα_ne : α ≠ 0 := ne_of_gt hα_pos
    field_simp
  · have hzero : (∑ x : V, ∑ y : V,
        if R x y then (if x ∈ I then (1 / (2 * α)) * w x else 0) *
          (if y ∈ I then (1 / (2 * α)) * w y else 0) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      split_ifs with hR hx hy
      · exact False.elim (hI x hx y hy hR)
      · ring
      · ring
      · ring
      · rfl
    rw [hzero]; norm_num

private theorem continuous_razborov_two_fifths {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z) (hwsum : (∑ z, w z) = 1)
    (I₀ : Finset V) (hI₀ : ∀ x ∈ I₀, ∀ y ∈ I₀, ¬ R x y) (hI₀w : 2 / 5 ≤ ∑ z ∈ I₀, w z) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) ≤ 1 := by
  let indepSet : Finset (Finset V) :=
    Finset.univ.filter (fun S : Finset V => ∀ x ∈ S, ∀ y ∈ S, ¬ R x y)
  have hI₀_mem : I₀ ∈ indepSet := by
    simp only [indepSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hI₀
  obtain ⟨I, hI_mem, hI_max⟩ :=
    Finset.exists_max_image indepSet (fun S => ∑ z ∈ S, w z) ⟨I₀, hI₀_mem⟩
  have hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y := (Finset.mem_filter.mp hI_mem).2
  have hα_max : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ R x y) → (∑ z ∈ S, w z) ≤ ∑ z ∈ I, w z := by
    intro S hS
    exact hI_max S (by simp only [indepSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hS)
  set α := ∑ z ∈ I, w z
  have hα_ge : 2 / 5 ≤ α := le_trans hI₀w (hα_max I₀ hI₀)
  by_cases hα_half : 1 / 2 ≤ α
  · exact indep_ge_half_sparse R w hw0 I hI hα_half
  push Not at hα_half
  set r := 1 / 2 - α with hr_def
  have hr_pos : 0 < r := by linarith
  have h25αr : 25 * (α * r) ≤ 1 := by
    have hsq : 0 ≤ (α - 2 / 5) * (α - 1 / 10) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  let degA : Finset V → V → ℝ := fun A v => ∑ x ∈ A, if R v x then w x else 0
  let R1 : Finset V := (Finset.univ \ I).filter (fun v => α < 2 * degA I v)
  let R0 : Finset V := (Finset.univ \ I).filter (fun v => ¬ (α < 2 * degA I v))
  have hR1_sub : R1 ⊆ Finset.univ \ I := Finset.filter_subset _ _
  have hR0_sub : R0 ⊆ Finset.univ \ I := Finset.filter_subset _ _
  have hdisj_IR1 : Disjoint I R1 :=
    Finset.disjoint_left.mpr fun x hxI hxR1 => (Finset.mem_sdiff.mp (hR1_sub hxR1)).2 hxI
  have hdisj_IR0 : Disjoint I R0 :=
    Finset.disjoint_left.mpr fun x hxI hxR0 => (Finset.mem_sdiff.mp (hR0_sub hxR0)).2 hxI
  have hdisj_R1R0 : Disjoint R1 R0 :=
    Finset.disjoint_left.mpr fun x hx1 hx0 => (Finset.mem_filter.mp hx0).2 (Finset.mem_filter.mp hx1).2
  have hunion_R : R1 ∪ R0 = Finset.univ \ I := by
    ext x; simp only [R1, R0, Finset.mem_union, Finset.mem_filter]; tauto
  have hR1_indep : ∀ u ∈ R1, ∀ v ∈ R1, ¬ R u v := by
    intro u hu v hv huv
    have hu' : α < 2 * degA I u := (Finset.mem_filter.mp hu).2
    have hv' : α < 2 * degA I v := (Finset.mem_filter.mp hv).2
    have hsum_le : degA I u + degA I v ≤ α := by
      dsimp only [degA, α]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with hux hvx
      · exact False.elim (hTF u x v hux (hSymm v x hvx) huv)
      · linarith [hw0 x]
      · linarith [hw0 x]
      · linarith [hw0 x]
    linarith
  set m1 := ∑ z ∈ R1, w z
  set m0 := ∑ z ∈ R0, w z
  have hm1_le : m1 ≤ α := hα_max R1 hR1_indep
  set r1 := 1 / 2 - m1 with hr1_def
  have hr1_ge : r ≤ r1 := by linarith
  have hr1_pos : 0 < r1 := by linarith
  have hpart : α + m1 + m0 = 1 := by
    have h1 : m1 + m0 = ∑ z ∈ Finset.univ \ I, w z := by
      rw [← Finset.sum_union hdisj_R1R0, hunion_R]
    have h2 : α + ∑ z ∈ Finset.univ \ I, w z = ∑ z : V, w z := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ I)]
    linarith
  have hm0_eq : m0 = r + r1 := by linarith
  have hm0_pos : 0 < m0 := by linarith
  have hr_le_m0 : r ≤ m0 := by linarith
  have hr1_le_m0 : r1 ≤ m0 := by linarith
  have hmix : ∀ (A B : Finset V), Disjoint A B → (∀ x ∈ A, ∀ y ∈ A, ¬ R x y) →
      ∀ (c : ℝ), 0 ≤ c → c ≤ 1 →
      (∑ z ∈ A, w z) + c * (∑ z ∈ B, w z) = 1 / 2 →
      2 * c * (∑ v ∈ B, w v * degA A v) +
        c ^ 2 * (∑ u ∈ B, ∑ v ∈ B, if R u v then w u * w v else 0) ≤ α * r →
      ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
        25 * (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) ≤ 1 := by
    intro A B hAB hA c hc0 hc1 hsum hcost
    let s : V → ℝ := fun z => if z ∈ A then w z else if z ∈ B then c * w z else 0
    refine ⟨s, ?_, ?_, ?_⟩
    · intro z; dsimp only [s]; split_ifs
      · exact ⟨hw0 z, le_refl _⟩
      · exact ⟨mul_nonneg hc0 (hw0 z), by nlinarith [hw0 z]⟩
      · exact ⟨le_refl 0, hw0 z⟩
    · have hs_supp : ∑ z : V, s z = ∑ z ∈ A ∪ B, s z := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        simp only [Finset.mem_union, not_or] at hz; simp only [s, if_neg hz.1, if_neg hz.2]
      rw [hs_supp, Finset.sum_union hAB]
      have hSA : ∑ z ∈ A, s z = ∑ z ∈ A, w z := Finset.sum_congr rfl fun z hz => by simp only [s, if_pos hz]
      have hSB : ∑ z ∈ B, s z = c * ∑ z ∈ B, w z := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z hz => ?_
        have hzA : z ∉ A := Finset.disjoint_right.mp hAB hz
        simp only [s, if_neg hzA, if_pos hz]
      rw [hSA, hSB, hsum]
    · have hQ_eq : (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) =
          2 * c * (∑ v ∈ B, w v * degA A v) +
            c ^ 2 * (∑ u ∈ B, ∑ v ∈ B, if R u v then w u * w v else 0) := by
        have hsupp_xy : (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) =
            ∑ x ∈ A ∪ B, ∑ y ∈ A ∪ B, if R x y then s x * s y else 0 := by
          symm; refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
          · intro x hx
            have hx' : x ∉ A ∧ x ∉ B := by simpa [Finset.mem_sdiff, Finset.mem_union, not_or] using hx
            refine Finset.sum_eq_zero fun y _ => by simp only [s, if_neg hx'.1, if_neg hx'.2, zero_mul, ite_self]
          · intro x _
            refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
            simp only [Finset.mem_union, not_or] at hy
            simp only [s, if_neg hy.1, if_neg hy.2, mul_zero, ite_self]
        rw [hsupp_xy, Finset.sum_union hAB]; simp_rw [Finset.sum_union hAB]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hAA : (∑ x ∈ A, ∑ y ∈ A, if R x y then s x * s y else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hA x hx y hy)
        have hBA : (∑ v ∈ B, ∑ x ∈ A, if R v x then s v * s x else 0) =
            c * (∑ v ∈ B, w v * degA A v) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv => ?_
          have hvA : v ∉ A := Finset.disjoint_right.mp hAB hv
          dsimp only [degA]; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          simp only [s, if_neg hvA, if_pos hv, if_pos hx]; split_ifs <;> ring
        have hAB_term : (∑ x ∈ A, ∑ v ∈ B, if R x v then s x * s v else 0) =
            c * (∑ v ∈ B, w v * degA A v) := by
          rw [Finset.sum_comm, ← hBA]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => ?_
          by_cases h : R x v
          · rw [if_pos h, if_pos (hSymm x v h), mul_comm]
          · rw [if_neg h, if_neg (fun h' => h (hSymm v x h'))]
        have hBB : (∑ u ∈ B, ∑ v ∈ B, if R u v then s u * s v else 0) =
            c ^ 2 * (∑ u ∈ B, ∑ v ∈ B, if R u v then w u * w v else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv => ?_
          have huA : u ∉ A := Finset.disjoint_right.mp hAB hu
          have hvA : v ∉ A := Finset.disjoint_right.mp hAB hv
          simp only [s, if_neg huA, if_pos hu, if_neg hvA, if_pos hv]; split_ifs <;> ring
        rw [hAA, hAB_term, hBA, hBB]; ring
      rw [hQ_eq]; linarith
  let indepR0 : Finset (Finset V) :=
    R0.powerset.filter (fun S : Finset V => ∀ x ∈ S, ∀ y ∈ S, ¬ R x y)
  have hempty_mem : (∅ : Finset V) ∈ indepR0 := by
    simp only [indepR0, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset _, by simp⟩
  obtain ⟨J, hJ_mem, hJ_max⟩ :=
    Finset.exists_max_image indepR0 (fun S => ∑ z ∈ S, w z) ⟨∅, hempty_mem⟩
  have hJ_sub : J ⊆ R0 := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
  have hJ_indep : ∀ x ∈ J, ∀ y ∈ J, ¬ R x y := (Finset.mem_filter.mp hJ_mem).2
  set β := ∑ z ∈ J, w z
  by_cases hrβ : r ≤ β
  · have hβ_pos : 0 < β := by linarith
    have hc0 : 0 ≤ r / β := div_nonneg (le_of_lt hr_pos) (le_of_lt hβ_pos)
    have hc1 : r / β ≤ 1 := (div_le_one hβ_pos).mpr hrβ
    have hdisj_IJ : Disjoint I J := Finset.disjoint_of_subset_right hJ_sub hdisj_IR0
    have hsum_IJ : α + (r / β) * β = 1 / 2 := by
      have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos; field_simp; linarith
    have hJJ_zero : (∑ u ∈ J, ∑ v ∈ J, if R u v then w u * w v else 0) = 0 :=
      Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => if_neg (hJ_indep u hu v hv)
    have hIJ_cost : 2 * (r / β) * (∑ v ∈ J, w v * degA I v) +
        (r / β) ^ 2 * (∑ u ∈ J, ∑ v ∈ J, if R u v then w u * w v else 0) ≤ α * r := by
      rw [hJJ_zero, mul_zero, add_zero]
      have hdeg_le : 2 * (∑ v ∈ J, w v * degA I v) ≤ β * α := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun v hv => ?_
        have h2d : 2 * degA I v ≤ α := by have := (Finset.mem_filter.mp (hJ_sub hv)).2; linarith
        nlinarith [hw0 v]
      have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
      have h1 : 2 * (r / β) * (∑ v ∈ J, w v * degA I v) = (r / β) * (2 * (∑ v ∈ J, w v * degA I v)) := by ring
      rw [h1]
      calc (r / β) * (2 * (∑ v ∈ J, w v * degA I v))
          ≤ (r / β) * (β * α) := mul_le_mul_of_nonneg_left hdeg_le hc0
        _ = α * r := by field_simp
    exact hmix I J hdisj_IJ hI (r / β) hc0 hc1 hsum_IJ hIJ_cost
  · push Not at hrβ
    set e1 := ∑ v ∈ R0, w v * degA I v
    set e2 := ∑ v ∈ R0, w v * degA R1 v
    set d0 := ∑ u ∈ R0, ∑ v ∈ R0, if R u v then w u * w v else 0
    have hF1 : e1 + e2 + d0 ≤ m0 * α := by
      have hd0_eq : d0 = ∑ v ∈ R0, w v * degA R0 v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [degA]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_; split_ifs <;> ring
      rw [hd0_eq]; dsimp only [e1, e2, m0]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun v _ => ?_
      have htot : degA I v + degA R1 v + degA R0 v ≤ α := by
        dsimp only [degA]
        rw [add_assoc, ← Finset.sum_union hdisj_R1R0, hunion_R,
            ← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.subset_univ I), ← Finset.sum_filter]
        refine hα_max (Finset.univ.filter (R v)) fun x hx y hy hxy => ?_
        exact hTF x v y (hSymm v x (Finset.mem_filter.mp hx).2) (Finset.mem_filter.mp hy).2 hxy
      nlinarith [hw0 v]
    have hF2 : e1 ≤ α * r := by
      have he1_swap : e1 = ∑ x ∈ I, w x * (∑ v ∈ R0.filter (R x), w v) := by
        dsimp only [e1, degA]
        have h1 : (∑ v ∈ R0, w v * ∑ x ∈ I, if R v x then w x else 0) =
            ∑ v ∈ R0, ∑ x ∈ I, if R v x then w v * w x else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring
        rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter (s := R0)]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : R v x
        · rw [if_pos h, if_pos (hSymm v x h), mul_comm]
        · rw [if_neg h, if_neg (fun h' => h (hSymm x v h'))]
      rw [he1_swap]; dsimp only [α]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      have hNx_mem : R0.filter (R x) ∈ indepR0 := by
        simp only [indepR0, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.filter_subset _ _, fun u hu v hv huv => ?_⟩
        exact hTF u x v (hSymm x u hu.2) hv.2 huv
      have hNx_le : (∑ v ∈ R0.filter (R x), w v) ≤ r := le_trans (hJ_max _ hNx_mem) (le_of_lt hrβ)
      exact mul_le_mul_of_nonneg_left hNx_le (hw0 x)
    by_cases hcost1 : 2 * (r / m0) * e1 + (r / m0) ^ 2 * d0 ≤ α * r
    · have hsum1 : α + (r / m0) * m0 = 1 / 2 := by have hm0_ne : m0 ≠ 0 := ne_of_gt hm0_pos; field_simp; linarith
      exact hmix I R0 hdisj_IR0 hI (r / m0) (div_nonneg (le_of_lt hr_pos) (le_of_lt hm0_pos))
        ((div_le_one hm0_pos).mpr hr_le_m0) hsum1 hcost1
    by_cases hcost2 : 2 * (r1 / m0) * e2 + (r1 / m0) ^ 2 * d0 ≤ α * r
    · have hsum2 : m1 + (r1 / m0) * m0 = 1 / 2 := by have hm0_ne : m0 ≠ 0 := ne_of_gt hm0_pos; field_simp; linarith
      exact hmix R1 R0 hdisj_R1R0 hR1_indep (r1 / m0) (div_nonneg (le_of_lt hr1_pos) (le_of_lt hm0_pos))
        ((div_le_one hm0_pos).mpr hr1_le_m0) hsum2 hcost2
    push Not at hcost1 hcost2
    have hm0_ne : m0 ≠ 0 := ne_of_gt hm0_pos
    have hF3 : α * m0 ^ 2 < 2 * m0 * e1 + r * d0 := by
      have hm : α * r * m0 ^ 2 < (2 * (r / m0) * e1 + (r / m0) ^ 2 * d0) * m0 ^ 2 :=
        mul_lt_mul_of_pos_right hcost1 (pow_pos hm0_pos 2)
      have hsimp : (2 * (r / m0) * e1 + (r / m0) ^ 2 * d0) * m0 ^ 2 = r * (2 * m0 * e1 + r * d0) := by field_simp
      rw [hsimp] at hm; nlinarith
    have hF4 : α * r * m0 ^ 2 < 2 * r1 * m0 * e2 + r1 ^ 2 * d0 := by
      have hm : α * r * m0 ^ 2 < (2 * (r1 / m0) * e2 + (r1 / m0) ^ 2 * d0) * m0 ^ 2 :=
        mul_lt_mul_of_pos_right hcost2 (pow_pos hm0_pos 2)
      have hsimp : (2 * (r1 / m0) * e2 + (r1 / m0) ^ 2 * d0) * m0 ^ 2 = 2 * r1 * m0 * e2 + r1 ^ 2 * d0 := by field_simp
      linarith
    have hcomb :
        (r1 * (2 * r + r1)) * (2 * m0 * e1 + r * d0 - α * m0 ^ 2) +
        r * (2 * r1 * m0 * e2 + r1 ^ 2 * d0 - α * r * m0 ^ 2) +
        (2 * r * r1 * m0) * (m0 * α - e1 - e2 - d0) +
        (2 * r1 * m0 ^ 2) * (α * r - e1) =
        -(α * m0 ^ 2 * (r1 - r) ^ 2) := by rw [hm0_eq]; ring
    have ht1 : 0 < (r1 * (2 * r + r1)) * (2 * m0 * e1 + r * d0 - α * m0 ^ 2) :=
      mul_pos (mul_pos hr1_pos (add_pos (mul_pos zero_lt_two hr_pos) hr1_pos)) (sub_pos.mpr hF3)
    have ht2 : 0 < r * (2 * r1 * m0 * e2 + r1 ^ 2 * d0 - α * r * m0 ^ 2) :=
      mul_pos hr_pos (sub_pos.mpr hF4)
    have ht3 : 0 ≤ (2 * r * r1 * m0) * (m0 * α - e1 - e2 - d0) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_of_lt hr_pos)) (le_of_lt hr1_pos)) (le_of_lt hm0_pos)) (by linarith [hF1])
    have ht4 : 0 ≤ (2 * r1 * m0 ^ 2) * (α * r - e1) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_of_lt hr1_pos)) (sq_nonneg m0)) (sub_nonneg.mpr hF2)
    have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) hα_ge
    have hrhs : -(α * m0 ^ 2 * (r1 - r) ^ 2) ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg (mul_nonneg (le_of_lt hα_pos) (sq_nonneg m0)) (sq_nonneg (r1 - r)))
    linarith [hcomb, ht1, ht2, ht3, ht4, hrhs]

private theorem hom_pullback_sparse_half {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (R₁ : V₁ → V₁ → Prop) [DecidableRel R₁]
    (R₂ : V₂ → V₂ → Prop) [DecidableRel R₂]
    (w : V₁ → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (z₀ : V₁)
    (φ : V₁ → V₂)
    (hφ : ∀ x y, x ≠ z₀ → y ≠ z₀ → R₁ x y → R₂ (φ x) (φ y))
    (hsol : ∃ s' : V₂ → ℝ,
      (∀ b, 0 ≤ s' b ∧ s' b ≤ ∑ x ∈ Finset.univ.filter (fun x => x ≠ z₀ ∧ φ x = b), w x) ∧
      (∑ b, s' b) = 1 / 2 ∧
      25 * (∑ a : V₂, ∑ b : V₂, if R₂ a b then s' a * s' b else 0) ≤ 1) :
    ∃ s : V₁ → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x : V₁, ∑ y : V₁, if R₁ x y then s x * s y else 0) ≤ 1 := by
  obtain ⟨s', hs'01, hs'sum, hs'quad⟩ := hsol
  let W : V₂ → ℝ := fun b => ∑ x ∈ Finset.univ.filter (fun x => x ≠ z₀ ∧ φ x = b), w x
  have hW0 : ∀ b, 0 ≤ W b := fun b => Finset.sum_nonneg fun x _ => hw0 x
  let s : V₁ → ℝ := fun x => if x = z₀ ∨ W (φ x) = 0 then 0 else (w x / W (φ x)) * s' (φ x)
  have hs0 : ∀ x, 0 ≤ s x := by
    intro x; dsimp only [s]; split_ifs with h
    · exact le_refl 0
    · push Not at h
      have hWpos : 0 < W (φ x) := lt_of_le_of_ne (hW0 (φ x)) (Ne.symm h.2)
      exact mul_nonneg (div_nonneg (hw0 x) (le_of_lt hWpos)) (hs'01 (φ x)).1
  have hs_le : ∀ x, s x ≤ w x := by
    intro x; dsimp only [s]; split_ifs with h
    · exact hw0 x
    · push Not at h
      have hWpos : 0 < W (φ x) := lt_of_le_of_ne (hW0 (φ x)) (Ne.symm h.2)
      have hratio : s' (φ x) / W (φ x) ≤ 1 := (div_le_one hWpos).mpr (hs'01 (φ x)).2
      calc (w x / W (φ x)) * s' (φ x) = w x * (s' (φ x) / W (φ x)) := by ring
        _ ≤ w x * 1 := mul_le_mul_of_nonneg_left hratio (hw0 x)
        _ = w x := mul_one _
  have hfiber_s : ∀ b : V₂, (∑ x ∈ Finset.univ.filter (fun x => x ≠ z₀ ∧ φ x = b), s x) = s' b := by
    intro b
    by_cases hWb : W b = 0
    · have hs'b0 : s' b = 0 := le_antisymm (hWb ▸ (hs'01 b).2) (hs'01 b).1
      rw [hs'b0]; refine Finset.sum_eq_zero fun x hx => ?_
      have hx' := (Finset.mem_filter.mp hx).2
      dsimp only [s]; rw [if_pos (Or.inr (hx'.2.symm ▸ hWb))]
    · have hsum_eq : (∑ x ∈ Finset.univ.filter (fun x => x ≠ z₀ ∧ φ x = b), s x) =
          (∑ x ∈ Finset.univ.filter (fun x => x ≠ z₀ ∧ φ x = b), w x) * (s' b / W b) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x hx => ?_
        have hx' := (Finset.mem_filter.mp hx).2
        dsimp only [s]; rw [hx'.2, if_neg (by push Not; exact ⟨hx'.1, hWb⟩)]; ring
      rw [hsum_eq]; change W b * (s' b / W b) = s' b; field_simp
  have hsum_s : ∑ x : V₁, s x = 1 / 2 := by
    have h1 : ∑ x : V₁, s x = ∑ x ∈ Finset.univ.erase z₀, s x := by
      symm; refine Finset.sum_subset (Finset.erase_subset _ _) fun x _ hx => ?_
      have hx0 : x = z₀ := by by_contra h; exact hx (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
      dsimp only [s]; rw [if_pos (Or.inl hx0)]
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := φ) (t := (Finset.univ : Finset V₂)) (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ b : V₂, (Finset.univ.erase z₀).filter (fun x => φ x = b) =
        Finset.univ.filter (fun x => x ≠ z₀ ∧ φ x = b) := by
      intro b; ext x; simp [Finset.mem_erase]
    simp_rw [hfib, hfiber_s]; exact hs'sum
  have hquad_s : (∑ x : V₁, ∑ y : V₁, if R₁ x y then s x * s y else 0) ≤
      ∑ a : V₂, ∑ b : V₂, if R₂ a b then s' a * s' b else 0 := by
    have hle1 : (∑ x : V₁, ∑ y : V₁, if R₁ x y then s x * s y else 0) ≤
        ∑ x : V₁, ∑ y : V₁, if R₂ (φ x) (φ y) then s x * s y else 0 := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      by_cases h1 : R₁ x y
      · by_cases hxz : x = z₀
        · subst hxz; simp only [s, if_pos (Or.inl rfl), zero_mul, ite_self, le_refl]
        · by_cases hyz : y = z₀
          · subst hyz; simp only [s, if_pos (Or.inl rfl), mul_zero, ite_self, le_refl]
          · rw [if_pos h1, if_pos (hφ x y hxz hyz h1)]
      · rw [if_neg h1]; split_ifs
        · exact mul_nonneg (hs0 x) (hs0 y)
        · exact le_refl 0
    have heq2 : (∑ x : V₁, ∑ y : V₁, if R₂ (φ x) (φ y) then s x * s y else 0) =
        ∑ a : V₂, ∑ b : V₂, if R₂ a b then s' a * s' b else 0 := by
      have hdrop : ∀ f : V₁ → ℝ, (∀ x, x = z₀ → f x = 0) →
          ∑ x : V₁, f x = ∑ a : V₂, ∑ x ∈ Finset.univ.filter (fun x => x ≠ z₀ ∧ φ x = a), f x := by
        intro f hf
        have h1 : ∑ x : V₁, f x = ∑ x ∈ Finset.univ.erase z₀, f x := by
          symm; refine Finset.sum_subset (Finset.erase_subset _ _) fun x _ hx => ?_
          exact hf x (by by_contra h; exact hx (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩))
        rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := φ) (t := (Finset.univ : Finset V₂)) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr (by ext x; simp [Finset.mem_erase]) fun _ _ => rfl
      rw [hdrop _ (fun x hx => by subst hx; exact Finset.sum_eq_zero fun y _ => by simp only [s, if_pos (Or.inl rfl), zero_mul, ite_self])]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hinner : ∀ x ∈ Finset.univ.filter (fun x => x ≠ z₀ ∧ φ x = a),
          (∑ y : V₁, if R₂ (φ x) (φ y) then s x * s y else 0) =
          s x * ∑ b : V₂, if R₂ a b then s' b else 0 := by
        intro x hx
        have hxa : φ x = a := (Finset.mem_filter.mp hx).2.2
        rw [hdrop _ (fun y hy => by subst hy; simp only [s, if_pos (Or.inl rfl), mul_zero, ite_self])]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        have hfb : (∑ y ∈ Finset.univ.filter (fun y => y ≠ z₀ ∧ φ y = b), if R₂ (φ x) (φ y) then s x * s y else 0) =
            if R₂ a b then s x * ∑ y ∈ Finset.univ.filter (fun y => y ≠ z₀ ∧ φ y = b), s y else 0 := by
          split_ifs with hab
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy => ?_
            rw [if_pos (by rw [hxa, (Finset.mem_filter.mp hy).2.2]; exact hab)]
          · refine Finset.sum_eq_zero fun y hy => ?_
            rw [if_neg (by rw [hxa, (Finset.mem_filter.mp hy).2.2]; exact hab)]
        rw [hfb, hfiber_s b]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, hfiber_s a, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    linarith [hle1, heq2]
  exact ⟨s, fun z => ⟨hs0 z, hs_le z⟩, hsum_s, by linarith⟩

/- ### Part 3: Full 16-Fold Dihedral Symmetry of Wagner Graph V8 -/

private def v8Auto (k : Fin 16) : Equiv.Perm (Fin 8) :=
  match k.val with
  | 0  => Equiv.refl _
  | 1  => ⟨![0,1,4,5,2,3,7,6], ![0,1,4,5,2,3,7,6], by decide, by decide⟩
  | 2  => ⟨![1,0,3,2,5,4,7,6], ![1,0,3,2,5,4,7,6], by decide, by decide⟩
  | 3  => ⟨![1,0,5,4,3,2,6,7], ![1,0,5,4,3,2,6,7], by decide, by decide⟩
  | 4  => ⟨![2,3,0,1,6,7,4,5], ![2,3,0,1,6,7,4,5], by decide, by decide⟩
  | 5  => ⟨![2,3,6,7,0,1,5,4], ![4,5,0,1,7,6,2,3], by decide, by decide⟩
  | 6  => ⟨![3,2,1,0,7,6,5,4], ![3,2,1,0,7,6,5,4], by decide, by decide⟩
  | 7  => ⟨![3,2,7,6,1,0,4,5], ![5,4,1,0,6,7,3,2], by decide, by decide⟩
  | 8  => ⟨![4,5,0,1,7,6,2,3], ![2,3,6,7,0,1,5,4], by decide, by decide⟩
  | 9  => ⟨![4,5,7,6,0,1,3,2], ![4,5,7,6,0,1,3,2], by decide, by decide⟩
  | 10 => ⟨![5,4,1,0,6,7,3,2], ![3,2,7,6,1,0,4,5], by decide, by decide⟩
  | 11 => ⟨![5,4,6,7,1,0,2,3], ![5,4,6,7,1,0,2,3], by decide, by decide⟩
  | 12 => ⟨![6,7,2,3,5,4,0,1], ![6,7,2,3,5,4,0,1], by decide, by decide⟩
  | 13 => ⟨![6,7,5,4,2,3,1,0], ![7,6,4,5,3,2,0,1], by decide, by decide⟩
  | 14 => ⟨![7,6,3,2,4,5,1,0], ![7,6,3,2,4,5,1,0], by decide, by decide⟩
  | _  => ⟨![7,6,4,5,3,2,0,1], ![6,7,5,4,2,3,1,0], by decide, by decide⟩

private lemma v8Auto_adj (k : Fin 16) (x y : Fin 8) :
    v8Adj (v8Auto k x) (v8Auto k y) = v8Adj x y := by
  revert k x y; decide

private theorem wagner8_sparse_half (w : Fin 8 → ℝ)
    (hw0 : ∀ z, 0 ≤ w z) (hwsum : (∑ z, w z) = 1) :
    ∃ s : Fin 8 → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x : Fin 8, ∑ y : Fin 8, if v8Adj x y then s x * s y else 0) ≤ 1 := by
  by_cases hI : ∃ I : Finset (Fin 8), (∀ x ∈ I, ∀ y ∈ I, v8Adj x y ≠ true) ∧ 2 / 5 ≤ ∑ z ∈ I, w z
  · obtain ⟨I, hI_indep, hI_ge⟩ := hI
    exact continuous_razborov_two_fifths (fun x y => v8Adj x y = true)
      (fun x y h => by rwa [v8Adj_symm])
      (fun x y z hxy hyz hxz => by have := v8Adj_tf x y z hxy hyz; simp_all)
      w hw0 hwsum I hI_indep hI_ge
  push Not at hI
  obtain ⟨v0, _, hv0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 8)) w Finset.univ_nonempty
  have hex_k : ∃ k : Fin 16, v8Auto k 0 = v0 ∧ w (v8Auto k 4) ≤ w (v8Auto k 2) := by
    have hpair : ∃ k₁ k₂ : Fin 16, v8Auto k₁ 0 = v0 ∧ v8Auto k₂ 0 = v0 ∧
        v8Auto k₁ 2 = v8Auto k₂ 4 ∧ v8Auto k₁ 4 = v8Auto k₂ 2 := by
      fin_cases v0
      · exact ⟨0, 1, by decide, by decide, by decide, by decide⟩
      · exact ⟨2, 3, by decide, by decide, by decide, by decide⟩
      · exact ⟨4, 5, by decide, by decide, by decide, by decide⟩
      · exact ⟨6, 7, by decide, by decide, by decide, by decide⟩
      · exact ⟨8, 9, by decide, by decide, by decide, by decide⟩
      · exact ⟨10, 11, by decide, by decide, by decide, by decide⟩
      · exact ⟨12, 13, by decide, by decide, by decide, by decide⟩
      · exact ⟨14, 15, by decide, by decide, by decide, by decide⟩
    obtain ⟨k₁, k₂, h10, h20, h12, h14⟩ := hpair
    by_cases hle : w (v8Auto k₁ 4) ≤ w (v8Auto k₁ 2)
    · exact ⟨k₁, h10, hle⟩
    · exact ⟨k₂, h20, by rw [← h12, ← h14]; linarith⟩
  obtain ⟨k, hk0, hk24⟩ := hex_k
  let w' : Fin 8 → ℝ := fun z => w (v8Auto k z)
  have hw'0 : ∀ z, 0 ≤ w' z := fun z => hw0 _
  have hw'sum : ∑ z : Fin 8, w' z = 1 := by
    simpa only [w'] using (Equiv.sum_comp (v8Auto k) w).trans hwsum
  have hw'max : ∀ z : Fin 8, w' z ≤ w' 0 := fun z => by
    dsimp only [w']; rw [hk0]; exact hv0_max _ (Finset.mem_univ _)
  have hindep_bound : ∀ S : Finset (Fin 8), (∀ x ∈ S, ∀ y ∈ S, v8Adj x y ≠ true) → ∑ z ∈ S, w' z ≤ 2 / 5 := by
    intro S hS
    have hImg : ∀ x ∈ S.map (v8Auto k).toEmbedding, ∀ y ∈ S.map (v8Auto k).toEmbedding, v8Adj x y ≠ true := by
      intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      simp only [Equiv.toEmbedding_apply, v8Auto_adj]; exact hS a ha b hb
    have hsum_eq : ∑ z ∈ S, w' z = ∑ z ∈ S.map (v8Auto k).toEmbedding, w z := by
      rw [Finset.sum_map]; rfl
    rw [hsum_eq]; exact le_of_lt (hI _ hImg)
  have hS3 : ∀ a b c : Fin 8, a ≠ b → a ≠ c → b ≠ c →
      v8Adj a b ≠ true → v8Adj a c ≠ true → v8Adj b c ≠ true → w' a + w' b + w' c ≤ 2 / 5 := by
    intro a b c hab hac hbc h1 h2 h3
    have hbd := hindep_bound ({a, b, c} : Finset (Fin 8)) (by
      intro x hx y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · simp [v8Adj_irrefl]
      · exact h1
      · exact h2
      · rw [v8Adj_symm]; exact h1
      · simp [v8Adj_irrefl]
      · exact h3
      · rw [v8Adj_symm]; exact h2
      · rw [v8Adj_symm]; exact h3
      · simp [v8Adj_irrefl])
    simpa [Finset.sum_insert, Finset.sum_singleton, hab, hac, hbc, add_assoc] using hbd
  obtain ⟨s', hs'01, hs'sum, hs'quad⟩ := wagner8_sym_sparse_half w' hw'0 hw'sum hw'max hk24
    (hS3 0 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hS3 0 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hS3 0 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hS3 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hS3 1 2 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hS3 1 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hS3 2 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hS3 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨fun z => s' ((v8Auto k).symm z), fun z => ?_, ?_, ?_⟩
  · simpa only [w', Equiv.apply_symm_apply] using hs'01 ((v8Auto k).symm z)
  · exact (Equiv.sum_comp (v8Auto k).symm s').trans hs'sum
  · have hQ_eq : (∑ x : Fin 8, ∑ y : Fin 8, if v8Adj x y then s' ((v8Auto k).symm x) * s' ((v8Auto k).symm y) else 0) =
        ∑ x : Fin 8, ∑ y : Fin 8, if v8Adj x y then s' x * s' y else 0 := by
      rw [← Equiv.sum_comp (v8Auto k)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp (v8Auto k)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [v8Auto_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [hQ_eq]; exact hs'quad

/- ### Part 4: Vega-13 Automorphisms, Zero-p4 Fold onto V8, and Main Reduction -/

private def vega13Adj (x y : Fin 5 ⊕ Fin 8) : Prop :=
  match x, y with
  | Sum.inl p, Sum.inl q =>
      2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))

private def vega13AdjB (x y : Fin 5 ⊕ Fin 8) : Bool :=
  match x, y with
  | Sum.inl p, Sum.inl q =>
      decide (2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3)
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      decide (((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
        ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
        ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val))
  | Sum.inr t₁, Sum.inr t₂ =>
      decide ((t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
        (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
        (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
        (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
        (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6)))

private lemma vega13Adj_iff_B (x y : Fin 5 ⊕ Fin 8) : vega13Adj x y ↔ vega13AdjB x y = true := by
  cases x <;> cases y <;> simp only [vega13Adj, vega13AdjB, decide_eq_true_eq]

private lemma vega13Adj_symm (x y : Fin 5 ⊕ Fin 8) : vega13Adj x y ↔ vega13Adj y x := by
  rw [vega13Adj_iff_B, vega13Adj_iff_B]; revert x y; decide

private lemma vega13Adj_tf (x y z : Fin 5 ⊕ Fin 8) : vega13Adj x y → vega13Adj y z → ¬ vega13Adj x z := by
  rw [vega13Adj_iff_B, vega13Adj_iff_B, vega13Adj_iff_B]; revert x y z; decide

private def foldP4 : Fin 5 ⊕ Fin 8 → Fin 8
  | Sum.inl ⟨0, _⟩ => 0
  | Sum.inl ⟨1, _⟩ => 0
  | Sum.inl ⟨2, _⟩ => 1
  | Sum.inl ⟨3, _⟩ => 1
  | Sum.inl ⟨4, _⟩ => 0
  | Sum.inr ⟨0, _⟩ => 2
  | Sum.inr ⟨1, _⟩ => 3
  | Sum.inr ⟨2, _⟩ => 7
  | Sum.inr ⟨3, _⟩ => 4
  | Sum.inr ⟨4, _⟩ => 5
  | Sum.inr ⟨5, _⟩ => 6
  | Sum.inr ⟨6, _⟩ => 6
  | Sum.inr ⟨7, _⟩ => 7

private lemma foldP4_hom (x y : Fin 5 ⊕ Fin 8) (hx : x ≠ Sum.inl 4) (hy : y ≠ Sum.inl 4)
    (h : vega13Adj x y) : v8Adj (foldP4 x) (foldP4 y) = true := by
  rw [vega13Adj_iff_B] at h; revert x y hx hy h; decide

private def vega13Auto (k : Fin 8) : Equiv.Perm (Fin 5 ⊕ Fin 8) :=
  let f : Fin 8 → (Fin 5 ⊕ Fin 8) → (Fin 5 ⊕ Fin 8) := fun k x =>
    match k.val, x with
    | 0, z => z
    | 1, Sum.inl ⟨0, _⟩ => Sum.inr 6  | 1, Sum.inl ⟨1, _⟩ => Sum.inr 5  | 1, Sum.inl ⟨2, _⟩ => Sum.inr 2
    | 1, Sum.inl ⟨3, _⟩ => Sum.inr 7  | 1, Sum.inl ⟨4, _⟩ => Sum.inl 4  | 1, Sum.inr ⟨0, _⟩ => Sum.inr 0
    | 1, Sum.inr ⟨1, _⟩ => Sum.inr 1  | 1, Sum.inr ⟨2, _⟩ => Sum.inl 2  | 1, Sum.inr ⟨3, _⟩ => Sum.inr 4
    | 1, Sum.inr ⟨4, _⟩ => Sum.inr 3  | 1, Sum.inr ⟨5, _⟩ => Sum.inl 1  | 1, Sum.inr ⟨6, _⟩ => Sum.inl 0
    | 1, Sum.inr ⟨7, _⟩ => Sum.inl 3
    | 2, Sum.inl ⟨0, _⟩ => Sum.inr 7  | 2, Sum.inl ⟨1, _⟩ => Sum.inr 2  | 2, Sum.inl ⟨2, _⟩ => Sum.inr 5
    | 2, Sum.inl ⟨3, _⟩ => Sum.inr 6  | 2, Sum.inl ⟨4, _⟩ => Sum.inl 4  | 2, Sum.inr ⟨0, _⟩ => Sum.inr 1
    | 2, Sum.inr ⟨1, _⟩ => Sum.inr 0  | 2, Sum.inr ⟨2, _⟩ => Sum.inl 1  | 2, Sum.inr ⟨3, _⟩ => Sum.inr 3
    | 2, Sum.inr ⟨4, _⟩ => Sum.inr 4  | 2, Sum.inr ⟨5, _⟩ => Sum.inl 2  | 2, Sum.inr ⟨6, _⟩ => Sum.inl 3
    | 2, Sum.inr ⟨7, _⟩ => Sum.inl 0
    | 3, Sum.inl ⟨0, _⟩ => Sum.inl 3  | 3, Sum.inl ⟨1, _⟩ => Sum.inl 2  | 3, Sum.inl ⟨2, _⟩ => Sum.inl 1
    | 3, Sum.inl ⟨3, _⟩ => Sum.inl 0  | 3, Sum.inl ⟨4, _⟩ => Sum.inl 4  | 3, Sum.inr ⟨0, _⟩ => Sum.inr 1
    | 3, Sum.inr ⟨1, _⟩ => Sum.inr 0  | 3, Sum.inr ⟨2, _⟩ => Sum.inr 5  | 3, Sum.inr ⟨3, _⟩ => Sum.inr 4
    | 3, Sum.inr ⟨4, _⟩ => Sum.inr 3  | 3, Sum.inr ⟨5, _⟩ => Sum.inr 2  | 3, Sum.inr ⟨6, _⟩ => Sum.inr 7
    | 3, Sum.inr ⟨7, _⟩ => Sum.inr 6
    | 4, Sum.inl ⟨0, _⟩ => Sum.inl 0  | 4, Sum.inl ⟨1, _⟩ => Sum.inl 1  | 4, Sum.inl ⟨2, _⟩ => Sum.inl 2
    | 4, Sum.inl ⟨3, _⟩ => Sum.inl 3  | 4, Sum.inl ⟨4, _⟩ => Sum.inl 4  | 4, Sum.inr ⟨0, _⟩ => Sum.inr 3
    | 4, Sum.inr ⟨1, _⟩ => Sum.inr 4  | 4, Sum.inr ⟨2, _⟩ => Sum.inr 5  | 4, Sum.inr ⟨3, _⟩ => Sum.inr 0
    | 4, Sum.inr ⟨4, _⟩ => Sum.inr 1  | 4, Sum.inr ⟨5, _⟩ => Sum.inr 2  | 4, Sum.inr ⟨6, _⟩ => Sum.inr 7
    | 4, Sum.inr ⟨7, _⟩ => Sum.inr 6
    | 5, Sum.inl ⟨0, _⟩ => Sum.inr 7  | 5, Sum.inl ⟨1, _⟩ => Sum.inr 2  | 5, Sum.inl ⟨2, _⟩ => Sum.inr 5
    | 5, Sum.inl ⟨3, _⟩ => Sum.inr 6  | 5, Sum.inl ⟨4, _⟩ => Sum.inl 4  | 5, Sum.inr ⟨0, _⟩ => Sum.inr 3
    | 5, Sum.inr ⟨1, _⟩ => Sum.inr 4  | 5, Sum.inr ⟨2, _⟩ => Sum.inl 2  | 5, Sum.inr ⟨3, _⟩ => Sum.inr 1
    | 5, Sum.inr ⟨4, _⟩ => Sum.inr 0  | 5, Sum.inr ⟨5, _⟩ => Sum.inl 1  | 5, Sum.inr ⟨6, _⟩ => Sum.inl 0
    | 5, Sum.inr ⟨7, _⟩ => Sum.inl 3
    | 6, Sum.inl ⟨0, _⟩ => Sum.inr 6  | 6, Sum.inl ⟨1, _⟩ => Sum.inr 5  | 6, Sum.inl ⟨2, _⟩ => Sum.inr 2
    | 6, Sum.inl ⟨3, _⟩ => Sum.inr 7  | 6, Sum.inl ⟨4, _⟩ => Sum.inl 4  | 6, Sum.inr ⟨0, _⟩ => Sum.inr 4
    | 6, Sum.inr ⟨1, _⟩ => Sum.inr 3  | 6, Sum.inr ⟨2, _⟩ => Sum.inl 1  | 6, Sum.inr ⟨3, _⟩ => Sum.inr 0
    | 6, Sum.inr ⟨4, _⟩ => Sum.inr 1  | 6, Sum.inr ⟨5, _⟩ => Sum.inl 2  | 6, Sum.inr ⟨6, _⟩ => Sum.inl 3
    | 6, Sum.inr ⟨7, _⟩ => Sum.inl 0
    | _, Sum.inl ⟨0, _⟩ => Sum.inl 3  | _, Sum.inl ⟨1, _⟩ => Sum.inl 2  | _, Sum.inl ⟨2, _⟩ => Sum.inl 1
    | _, Sum.inl ⟨3, _⟩ => Sum.inl 0  | _, Sum.inl ⟨4, _⟩ => Sum.inl 4  | _, Sum.inr ⟨0, _⟩ => Sum.inr 4
    | _, Sum.inr ⟨1, _⟩ => Sum.inr 3  | _, Sum.inr ⟨2, _⟩ => Sum.inr 2  | _, Sum.inr ⟨3, _⟩ => Sum.inr 1
    | _, Sum.inr ⟨4, _⟩ => Sum.inr 0  | _, Sum.inr ⟨5, _⟩ => Sum.inr 5  | _, Sum.inr ⟨6, _⟩ => Sum.inr 6
    | _, Sum.inr ⟨7, _⟩ => Sum.inr 7
  let invIdx : Fin 8 → Fin 8 := fun k =>
    match k.val with | 5 => 6 | 6 => 5 | _ => k
  ⟨f k, f (invIdx k),
    by intro x; revert k x; decide,
    by intro x; revert k x; decide⟩

private lemma vega13Auto_adj (k : Fin 8) (x y : Fin 5 ⊕ Fin 8) :
    vega13Adj (vega13Auto k x) (vega13Auto k y) ↔ vega13Adj x y := by
  rw [vega13Adj_iff_B, vega13Adj_iff_B]; revert k x y; decide

private lemma vega13Auto_fix_p4 (k : Fin 8) : vega13Auto k (Sum.inl 4) = Sum.inl 4 := by
  revert k; decide

private lemma vega13_match_eq_ite (s : Fin 5 ⊕ Fin 8 → ℝ) (x y : Fin 5 ⊕ Fin 8) :
    (match x, y with
      | Sum.inl p, Sum.inl q =>
          if 2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3 then s x * s y else 0
      | Sum.inl p, Sum.inr t =>
          if ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
             ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
             ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val) then s x * s y else 0
      | Sum.inr t, Sum.inl p =>
          if ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
             ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
             ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val) then s x * s y else 0
      | Sum.inr t₁, Sum.inr t₂ =>
          if (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
             (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
             (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
             (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
             (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6)) then s x * s y else 0) =
    (if vega13Adj x y then s x * s y else 0) := by
  cases x <;> cases y <;> (dsimp only [vega13Adj]; split_ifs with h; exact (if_pos h).symm; exact (if_neg h).symm)

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1.H1 := by
  intro h1 h2 w hw0 hwsum _ _ _ _ _ _
  suffices hgoal : ∃ s : Fin 5 ⊕ Fin 8 → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if vega13Adj x y then s x * s y else 0) ≤ 1 by
    obtain ⟨s, hs1, hs2, hs3⟩ := hgoal
    refine ⟨s, hs1, hs2, ?_⟩
    convert hs3 using 2
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => vega13_match_eq_ite s x y
  by_cases hp4 : w (Sum.inl 4) = 0
  · let W : Fin 8 → ℝ := fun b => ∑ x ∈ Finset.univ.filter (fun x => x ≠ Sum.inl 4 ∧ foldP4 x = b), w x
    have hW0 : ∀ b, 0 ≤ W b := fun b => Finset.sum_nonneg fun x _ => hw0 x
    have hWsum : ∑ b : Fin 8, W b = 1 := by
      have h1 : ∑ x : Fin 5 ⊕ Fin 8, w x = ∑ x ∈ Finset.univ.erase (Sum.inl 4), w x := by
        symm; refine Finset.sum_subset (Finset.erase_subset _ _) fun x _ hx => ?_
        have hx4 : x = Sum.inl 4 := by by_contra h; exact hx (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
        rw [hx4, hp4]
      rw [← hwsum, h1, ← Finset.sum_fiberwise_of_maps_to (g := foldP4) (t := (Finset.univ : Finset (Fin 8))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr (by ext x; simp [Finset.mem_erase]) fun _ _ => rfl
    have hsol := wagner8_sparse_half W hW0 hWsum
    exact hom_pullback_sparse_half vega13Adj (fun a b => v8Adj a b = true) w hw0 (Sum.inl 4) foldP4 foldP4_hom hsol
  have hp4_pos : 0 < w (Sum.inl 4) := lt_of_le_of_ne (hw0 (Sum.inl 4)) (Ne.symm hp4)
  have hex_k : ∃ k : Fin 8,
      w (vega13Auto k (Sum.inr 1)) ≤ w (vega13Auto k (Sum.inr 0)) ∧
      w (vega13Auto k (Sum.inr 3)) ≤ w (vega13Auto k (Sum.inr 0)) ∧
      w (vega13Auto k (Sum.inr 4)) ≤ w (vega13Auto k (Sum.inr 3)) := by
    let D : Finset (Fin 5 ⊕ Fin 8) := {Sum.inr 0, Sum.inr 1, Sum.inr 3, Sum.inr 4}
    obtain ⟨v0, hv0D, hv0max⟩ := Finset.exists_max_image D w (by simp [D])
    have hpair : ∃ k₁ k₂ : Fin 8, vega13Auto k₁ (Sum.inr 0) = v0 ∧ vega13Auto k₂ (Sum.inr 0) = v0 ∧
        vega13Auto k₁ (Sum.inr 3) = vega13Auto k₂ (Sum.inr 4) ∧ vega13Auto k₁ (Sum.inr 4) = vega13Auto k₂ (Sum.inr 3) := by
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hv0D
      rcases hv0D with rfl | rfl | rfl | rfl
      · exact ⟨0, 1, by decide, by decide, by decide, by decide⟩
      · exact ⟨2, 3, by decide, by decide, by decide, by decide⟩
      · exact ⟨4, 5, by decide, by decide, by decide, by decide⟩
      · exact ⟨6, 7, by decide, by decide, by decide, by decide⟩
    obtain ⟨k₁, k₂, h10, h20, h13, h14⟩ := hpair
    have hmem : ∀ k : Fin 8, ∀ t : Fin 8, t = 1 ∨ t = 3 → vega13Auto k (Sum.inr t) ∈ D := by
      intro k t ht; rcases ht with rfl | rfl <;> (revert k; decide)
    by_cases hle : w (vega13Auto k₁ (Sum.inr 4)) ≤ w (vega13Auto k₁ (Sum.inr 3))
    · exact ⟨k₁, by rw [h10]; exact hv0max _ (hmem k₁ 1 (Or.inl rfl)),
                  by rw [h10]; exact hv0max _ (hmem k₁ 3 (Or.inr rfl)), hle⟩
    · exact ⟨k₂, by rw [h20]; exact hv0max _ (hmem k₂ 1 (Or.inl rfl)),
                  by rw [h20]; exact hv0max _ (hmem k₂ 3 (Or.inr rfl)), by rw [← h13, ← h14]; linarith⟩
  obtain ⟨k, hk01, hk03, hk34⟩ := hex_k
  let w' : Fin 5 ⊕ Fin 8 → ℝ := fun z => w (vega13Auto k z)
  have hw'0 : ∀ z, 0 ≤ w' z := fun z => hw0 _
  have hw'sum : ∑ z, w' z = 1 := (Equiv.sum_comp (vega13Auto k) w).trans hwsum
  have hp4' : 0 < w' (Sum.inl 4) := by dsimp only [w']; rw [vega13Auto_fix_p4]; exact hp4_pos
  suffices hsol : ∃ s' : Fin 5 ⊕ Fin 8 → ℝ, (∀ z, 0 ≤ s' z ∧ s' z ≤ w' z) ∧ (∑ z, s' z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if vega13Adj x y then s' x * s' y else 0) ≤ 1 by
    obtain ⟨s', hs'01, hs'sum, hs'quad⟩ := hsol
    refine ⟨fun z => s' ((vega13Auto k).symm z), fun z => ?_, ?_, ?_⟩
    · simpa only [w', Equiv.apply_symm_apply] using hs'01 ((vega13Auto k).symm z)
    · exact (Equiv.sum_comp (vega13Auto k).symm s').trans hs'sum
    · have hQ_eq : (∑ x, ∑ y, if vega13Adj x y then s' ((vega13Auto k).symm x) * s' ((vega13Auto k).symm y) else 0) =
          ∑ x, ∑ y, if vega13Adj x y then s' x * s' y else 0 := by
        rw [← Equiv.sum_comp (vega13Auto k)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Equiv.sum_comp (vega13Auto k)]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [vega13Auto_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rw [hQ_eq]; exact hs'quad
  by_cases hQ : 25 * (∑ x, ∑ y, if vega13Adj x y then w' x * w' y else 0) ≤ 4
  · exact random_half_sparse vega13Adj w' hw'0 hw'sum hQ
  push Not at hQ
  by_cases hI : ∃ I : Finset (Fin 5 ⊕ Fin 8), (∀ x ∈ I, ∀ y ∈ I, ¬ vega13Adj x y) ∧ 2 / 5 ≤ ∑ z ∈ I, w' z
  · obtain ⟨I, hI_indep, hI_ge⟩ := hI
    exact continuous_razborov_two_fifths vega13Adj (fun x y h => (vega13Adj_symm x y).mp h)
      vega13Adj_tf w' hw'0 hw'sum I hI_indep hI_ge
  push Not at hI
  by_cases hP : (∑ p : Fin 5, w' (Sum.inl p)) ≤ 1 / 2
  · exact h1 w' hw'0 hw'sum hp4' hk01 hk03 hk34 hP hQ hI
  · push Not at hP
    exact h2 w' hw'0 hw'sum hp4' hk01 hk03 hk34 hP hQ hI

end Helpers

end OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1
