import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
Reduction `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H3.R2` of step `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H3`.
Reduces weight-19 layout 9 (`Excludes 9 10`) to Bright's weight-16 Case 5
(zero-6-secant support with exterior cubic graph `0x2e69807` and at most two
4-secants per exterior point), split by collinearity of the exterior crossing
`(0, 1)` with support crossings `(2, 3)` and `(4, 7)`.
-/
-- Credit: @denstu473 (with weight-16 profile lemmas adapted from @avivorly)

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R2

open Matrix Finset

namespace OrderSix

variable {n : ℕ}

private def incidenceMatrix (incidence : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if incidence i j = true then 1 else 0

lemma incidence_gram (incidence : Fin n → Fin n → Bool) (size : ℕ)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = size)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true) :
    incidenceMatrix incidence * (incidenceMatrix incidence)ᵀ =
      Matrix.of (fun i j => if i = j then (size : ℤ) else 1) := by
  ext i j
  rw [Matrix.mul_apply]
  change ∑ k, (if incidence i k = true then (1 : ℤ) else 0) *
    (if incidence j k = true then 1 else 0) = (if i = j then (size : ℤ) else 1)
  calc
    _ = ∑ k, if incidence i k = true ∧ incidence j k = true then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hi : incidence i k = true <;> by_cases hj : incidence j k = true <;> simp [hi, hj]
    _ = ((Finset.univ.filter fun k => incidence i k = true ∧ incidence j k = true).card : ℤ) := by
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      by_cases hij : i = j
      · subst j
        simp [rowSize]
      · obtain ⟨point, onBoth, unique⟩ := rowPairs i j hij
        have filter_eq : (Finset.univ.filter fun k => incidence i k = true ∧ incidence j k = true) =
            {point} := by
          ext candidate
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨unique candidate, fun equal => equal ▸ onBoth⟩
        simp [filter_eq, hij]

lemma incidence_row_sum (incidence : Fin n → Fin n → Bool) (size : ℕ)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = size) (i : Fin n) :
    ∑ j, incidenceMatrix incidence i j = (size : ℤ) := by
  change ∑ j, (if incidence i j = true then (1 : ℤ) else 0) = _
  rw [← Finset.sum_filter]
  simp [rowSize]

end OrderSix

open Matrix Finset

namespace OrderTen

private def integerExtendedIncidence (incidence : Fin 111 → Fin 111 → Bool) :
    Matrix (Fin 111) (Fin 112) ℤ :=
  Matrix.of fun i => Fin.cons 1 (fun j => OrderSix.incidenceMatrix incidence i j)

private def extendedIncidence (incidence : Fin 111 → Fin 111 → Bool) :
    Matrix (Fin 111) (Fin 112) (ZMod 2) :=
  (integerExtendedIncidence incidence).map (Int.castRingHom (ZMod 2))

lemma extendedIncidence_gram_zero (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true) :
    extendedIncidence incidence * (extendedIncidence incidence)ᵀ = 0 := by
  let A := OrderSix.incidenceMatrix incidence
  have gram : A * Aᵀ = Matrix.of (fun i j => if i = j then (11 : ℤ) else 1) :=
    OrderSix.incidence_gram incidence 11 rowSize rowPairs
  ext i j
  have entry : ∑ k, A i k * A j k = (if i = j then (11 : ℤ) else 1) := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply] using
      congrFun (congrFun gram i) j
  have reduced := congrArg (Int.castRingHom (ZMod 2)) entry
  rw [map_sum] at reduced
  simp only [map_mul] at reduced
  change (∑ k, (A i k : ZMod 2) * (A j k : ZMod 2)) =
    ((if i = j then (11 : ℤ) else 1 : ℤ) : ZMod 2) at reduced
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [Matrix.transpose_apply, extendedIncidence, Matrix.map_apply, integerExtendedIncidence,
    Matrix.of_apply, Fin.cons_zero,
    Fin.cons_succ, Matrix.zero_apply]
  change ((1 : ℤ) : ZMod 2) * ((1 : ℤ) : ZMod 2) +
    (∑ k, (A i k : ZMod 2) * (A j k : ZMod 2)) = 0
  rw [reduced]
  by_cases eq : i = j
  · simp only [eq, if_true]
    decide
  · simp only [if_neg eq]
    decide

-- The columns of the transpose generate the binary code of the extended incidence matrix.
lemma extended_row_code_isotropic (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (x y : Fin 111 → ZMod 2) :
    ((extendedIncidence incidence)ᵀ *ᵥ x) ⬝ᵥ ((extendedIncidence incidence)ᵀ *ᵥ y) = 0 := by
  let B := extendedIncidence incidence
  have gram : B * Bᵀ = 0 := extendedIncidence_gram_zero incidence rowSize rowPairs
  change (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ y) = 0
  have pairing : (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ y) = x ⬝ᵥ ((B * Bᵀ) *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec x, mulVec_transpose]
  rw [pairing, gram, Matrix.zero_mulVec, dotProduct_zero]

lemma binary_values : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

lemma hammingNorm_sum_indicator {I : Type} [Fintype I] (u : I → ZMod 2) :
    hammingNorm u = ∑ i, if u i ≠ 0 then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter]
  simp [hammingNorm]

lemma extended_row_weight (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11) (i : Fin 111) :
    hammingNorm (extendedIncidence incidence i) = 12 := by
  rw [hammingNorm_sum_indicator, Fin.sum_univ_succ]
  simp only [extendedIncidence, Matrix.map_apply, integerExtendedIncidence, Matrix.of_apply,
    Fin.cons_zero, Fin.cons_succ]
  change (if ((1 : ℤ) : ZMod 2) ≠ 0 then (1 : ℕ) else 0) +
    (∑ j, if (OrderSix.incidenceMatrix incidence i j : ZMod 2) ≠ 0 then (1 : ℕ) else 0) = 12
  have tail : (∑ j, if (OrderSix.incidenceMatrix incidence i j : ZMod 2) ≠ 0 then (1 : ℕ) else 0) =
      (Finset.univ.filter fun j => incidence i j = true).card := by
    have indicator (j : Fin 111) :
        (if (OrderSix.incidenceMatrix incidence i j : ZMod 2) ≠ 0 then (1 : ℕ) else 0) =
          (if incidence i j = true then 1 else 0) := by
      by_cases bit : incidence i j = true <;> simp [OrderSix.incidenceMatrix, bit]
    simp_rw [indicator]
    rw [← Finset.sum_filter]
    simp
  rw [tail, rowSize]
  decide

lemma overlap_even {I : Type} [Fintype I] (x y : I → ZMod 2) (orthogonal : x ⬝ᵥ y = 0) :
    2 ∣ (Finset.univ.filter fun j => x j ≠ 0 ∧ y j ≠ 0).card := by
  have dot_eq : x ⬝ᵥ y = ((Finset.univ.filter fun j => x j ≠ 0 ∧ y j ≠ 0).card : ZMod 2) := by
    calc
      _ = ∑ i, if x i ≠ 0 ∧ y i ≠ 0 then (1 : ZMod 2) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rcases binary_values (x i) with hx | hx <;> rcases binary_values (y i) with hy | hy <;>
          simp [hx, hy]
      _ = _ := by rw [← Finset.sum_filter]; simp
  rw [dot_eq] at orthogonal
  exact (ZMod.natCast_eq_zero_iff _ 2).mp orthogonal

lemma weight_add_of_orthogonal {I : Type} [Fintype I] (x y : I → ZMod 2)
    (orthogonal : x ⬝ᵥ y = 0) (hx : 4 ∣ hammingNorm x) (hy : 4 ∣ hammingNorm y) :
    4 ∣ hammingNorm (x + y) := by
  have indicator (i : I) :
      (if (x + y) i ≠ 0 then (1 : ℕ) else 0) + 2 * (if x i ≠ 0 ∧ y i ≠ 0 then 1 else 0) =
        (if x i ≠ 0 then 1 else 0) + (if y i ≠ 0 then 1 else 0) := by
    rcases binary_values (x i) with h | h <;> rcases binary_values (y i) with k | k <;>
      simp [Pi.add_apply, h, k, show (1 : ZMod 2) + 1 = 0 by decide]
  have count := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => indicator i)
  have overlapSum : (∑ j, if x j ≠ 0 ∧ y j ≠ 0 then (1 : ℕ) else 0) =
      (Finset.univ.filter fun j => x j ≠ 0 ∧ y j ≠ 0).card := by
    rw [← Finset.sum_filter]
    simp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at count
  rw [← hammingNorm_sum_indicator (x + y), ← hammingNorm_sum_indicator x,
    ← hammingNorm_sum_indicator y, overlapSum] at count
  have overlap := overlap_even x y orthogonal
  omega

-- Every word of the extended binary incidence code has weight divisible by four.
lemma extended_code_doubly_even (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (a : Fin 111 → ZMod 2) : 4 ∣ hammingNorm ((extendedIncidence incidence)ᵀ *ᵥ a) := by
  let B := extendedIncidence incidence
  have membership : Bᵀ *ᵥ a ∈ Submodule.span (ZMod 2) (Set.range Bᵀ.col) := by
    rw [← Matrix.range_mulVecLin]
    exact ⟨a, rfl⟩
  refine Submodule.span_induction (p := fun x _ => 4 ∣ hammingNorm x) ?_ ?_ ?_ ?_ membership
  · rintro _ ⟨i, rfl⟩
    change 4 ∣ hammingNorm (extendedIncidence incidence i)
    rw [extended_row_weight incidence rowSize]
    decide
  · simp
  · intro x y hx hy hweightX hweightY
    rw [← Matrix.range_mulVecLin] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact weight_add_of_orthogonal _ _
      (extended_row_code_isotropic incidence rowSize rowPairs a b) hweightX hweightY
  · intro c x _ h
    rcases binary_values c with rfl | rfl <;> simp [h]

private def pointSupport (w : Fin 112 → ZMod 2) : Finset (Fin 111) :=
  Finset.univ.filter fun p => w p.succ ≠ 0

private def pointsOnLine (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)) (l : Fin 111) :
    Finset (Fin 111) :=
  S.filter fun p => incidence l p = true

lemma extended_weight_eq (w : Fin 112 → ZMod 2) :
    hammingNorm w = (if w 0 ≠ 0 then 1 else 0) + (pointSupport w).card := by
  rw [hammingNorm_sum_indicator, Fin.sum_univ_succ]
  exact congrArg (fun n : ℕ => (if w 0 ≠ 0 then 1 else 0) + n)
    (hammingNorm_sum_indicator (fun p : Fin 111 => w p.succ)).symm

lemma row_dot_word (incidence : Fin 111 → Fin 111 → Bool) (l : Fin 111) (w : Fin 112 → ZMod 2) :
    extendedIncidence incidence l ⬝ᵥ w = w 0 + ((pointsOnLine incidence (pointSupport w) l).card : ZMod 2) := by
  rw [dotProduct, Fin.sum_univ_succ]
  have head : extendedIncidence incidence l 0 = 1 := by
    simp [extendedIncidence, integerExtendedIncidence]
  rw [head, one_mul]
  have sum_eq : (∑ j : Fin 111, extendedIncidence incidence l j.succ * w j.succ) =
      ((pointsOnLine incidence (pointSupport w) l).card : ZMod 2) := by
    calc
      _ = ∑ j : Fin 111, if w j.succ ≠ 0 ∧ incidence l j = true then (1 : ZMod 2) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        change (OrderSix.incidenceMatrix incidence l j : ZMod 2) * w j.succ = _
        by_cases bit : incidence l j = true <;>
          rcases binary_values (w j.succ) with hz | hz <;>
          simp [OrderSix.incidenceMatrix, bit, hz]
      _ = _ := by
        rw [← Finset.sum_filter]
        simp [pointsOnLine, pointSupport, Finset.filter_filter, and_comm]
  exact congrArg (w 0 + ·) sum_eq

lemma sum_pointsOnLine (incidence : Fin 111 → Fin 111 → Bool)
    (columnSize : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11)
    (S : Finset (Fin 111)) :
    (∑ l, (pointsOnLine incidence S l).card) = S.card * 11 := by
  calc
    _ = ∑ l : Fin 111, ∑ p ∈ S, if incidence l p = true then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.sum_filter]
      simp [pointsOnLine]
    _ = ∑ p ∈ S, (Finset.univ.filter fun l => incidence l p = true).card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      simp
    _ = _ := by simp [columnSize]

-- Distinct lines through a point must meet a set that avoids that point in distinct points.

end OrderTen

open Matrix Finset

namespace OrderTenWeights

private def tailWeight (w : Fin 112 → ZMod 2) : ℕ := (OrderTen.pointSupport w).card

lemma tail_parity_of_doublyEven (w : Fin 112 → ZMod 2) (even : 4 ∣ hammingNorm w) :
    (w 0 = 0 ↔ tailWeight w % 2 = 0) ∧ (tailWeight w % 4 = 0 ∨ tailWeight w % 4 = 3) := by
  have weight := OrderTen.extended_weight_eq w
  change _ = _ + tailWeight w at weight
  rcases OrderTen.binary_values (w 0) with h | h
  · simp only [h, ne_eq, not_true_eq_false, if_false, zero_add] at weight
    rw [weight] at even
    simp only [h, true_iff]
    omega
  · have oneNeZero : (1 : ZMod 2) ≠ 0 := by decide
    rw [h, if_pos oneNeZero] at weight
    rw [weight] at even
    simp only [h, oneNeZero, false_iff]
    omega

lemma extendedIncidence_entry (incidence : Fin 111 → Fin 111 → Bool) (l p : Fin 111) :
    OrderTen.extendedIncidence incidence l p.succ = if incidence l p = true then 1 else 0 := by
  change (OrderSix.incidenceMatrix incidence l p : ZMod 2) = _
  by_cases bit : incidence l p = true <;> simp [OrderSix.incidenceMatrix, bit]

lemma extendedIncidence_head (incidence : Fin 111 → Fin 111 → Bool) (l : Fin 111) :
    OrderTen.extendedIncidence incidence l 0 = 1 := by
  simp [OrderTen.extendedIncidence, OrderTen.integerExtendedIncidence]

lemma row_support (incidence : Fin 111 → Fin 111 → Bool) (l : Fin 111) :
    OrderTen.pointSupport (OrderTen.extendedIncidence incidence l) =
      Finset.univ.filter fun p => incidence l p = true := by
  ext p
  simp only [OrderTen.pointSupport, Finset.mem_filter, Finset.mem_univ, true_and, extendedIncidence_entry]
  split_ifs <;> simp_all

lemma extended_word_explicit (incidence : Fin 111 → Fin 111 → Bool) (a : Fin 111 → ZMod 2) :
    (OrderTen.extendedIncidence incidence)ᵀ *ᵥ a =
      Fin.cons (∑ l, a l) (fun p => ∑ l, a l * (if incidence l p = true then 1 else 0)) := by
  funext i
  refine Fin.cases ?_ (fun p => ?_) i
  · simp [Matrix.mulVec, dotProduct, extendedIncidence_head]
  · simp [Matrix.mulVec, dotProduct, extendedIncidence_entry, mul_comm]

end OrderTenWeights

open Matrix Finset

namespace OrderTenCaseShapes

-- Every ordered pair of distinct points is counted on its unique common line.
lemma sum_ordered_pairs (incidence : Fin 111 → Fin 111 → Bool)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111)) :
    (∑ l, (OrderTen.pointsOnLine incidence S l).offDiag.card) = S.offDiag.card := by
  classical
  have on_line (l : Fin 111) : (OrderTen.pointsOnLine incidence S l).offDiag =
      S.offDiag.filter (fun pq => incidence l pq.1 = true ∧ incidence l pq.2 = true) := by
    ext pq
    simp only [Finset.mem_offDiag, OrderTen.pointsOnLine, Finset.mem_filter]
    tauto
  calc
    _ = ∑ l : Fin 111, ∑ pq ∈ S.offDiag,
        if incidence l pq.1 = true ∧ incidence l pq.2 = true then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      rw [on_line, ← Finset.sum_filter]
      simp
    _ = ∑ pq ∈ S.offDiag, (1 : ℕ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro pq member
      obtain ⟨l, on_both, unique⟩ := columnPairs pq.1 pq.2 (Finset.mem_offDiag.mp member).2.2
      have lines : (Finset.univ.filter (fun k => incidence k pq.1 = true ∧ incidence k pq.2 = true)) =
          {l} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨unique k, fun eq => eq.symm ▸ on_both⟩
      rw [← Finset.sum_filter, lines]
      simp
    _ = _ := by simp

private def linesWithIntersection (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)) (k : ℕ) :
    Finset (Fin 111) := Finset.univ.filter fun l => (OrderTen.pointsOnLine incidence S l).card = k

private def atPoint (incidence : Fin 111 → Fin 111 → Bool) (p : Fin 111) : Finset (Fin 111) :=
  Finset.univ.filter fun l => incidence l p = true

lemma sum_pencil_avoiding_center (incidence : Fin 111 → Fin 111 → Bool)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111)) (p : Fin 111) (not_center : p ∉ S) :
    (∑ l ∈ atPoint incidence p, (OrderTen.pointsOnLine incidence S l).card) = S.card := by
  classical
  calc
    _ = ∑ l ∈ atPoint incidence p, ∑ q ∈ S, if incidence l q = true then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.sum_filter]
      simp [OrderTen.pointsOnLine]
    _ = ∑ q ∈ S, (1 : ℕ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q hq
      have distinct : p ≠ q := fun equal => not_center (equal.symm ▸ hq)
      obtain ⟨l, on_both, unique⟩ := columnPairs p q distinct
      have one_line : (atPoint incidence p).filter (fun k => incidence k q = true) = {l} := by
        ext k
        simp only [atPoint, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨unique k, fun eq => eq.symm ▸ on_both⟩
      rw [← Finset.sum_filter, one_line]
      simp
    _ = _ := by simp

end OrderTenCaseShapes

open Matrix Finset

namespace OrderTenCaseShapes

lemma even_set_line_bound (incidence : Fin 111 → Fin 111 → Bool)
    (columnSize : ∀ p, (atPoint incidence p).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111))
    (even_lines : ∀ l, 2 ∣ (OrderTen.pointsOnLine incidence S l).card) (l : Fin 111) :
    (OrderTen.pointsOnLine incidence S l).card ≤ S.card - 10 := by
  classical
  by_cases empty : (OrderTen.pointsOnLine incidence S l).card = 0
  · simp [empty]
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
  obtain ⟨in_S, on_l⟩ := Finset.mem_filter.mp hp
  let L := atPoint incidence p
  have l_mem : l ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, on_l⟩
  have L_size : L.card = 11 := columnSize p
  let k := fun m => (OrderTen.pointsOnLine incidence (S.erase p) m).card
  have total : (∑ m ∈ L, k m) = S.card - 1 := by
    dsimp only [L, k]
    rw [sum_pencil_avoiding_center incidence columnPairs _ p (by simp),
      Finset.card_erase_of_mem in_S]
  have on_pencil (m : Fin 111) (hm : m ∈ L) :
      (OrderTen.pointsOnLine incidence S m).card = k m + 1 := by
    have p_mem : p ∈ OrderTen.pointsOnLine incidence S m :=
      Finset.mem_filter.mpr ⟨in_S, (Finset.mem_filter.mp hm).2⟩
    have erase_commutes : OrderTen.pointsOnLine incidence (S.erase p) m =
        (OrderTen.pointsOnLine incidence S m).erase p := by
      ext q
      simp [OrderTen.pointsOnLine, and_assoc]
    dsimp only [k]
    rw [erase_commutes, Finset.card_erase_of_mem p_mem]
    have := Finset.card_pos.mpr ⟨p, p_mem⟩
    omega
  have one_le (m : Fin 111) (hm : m ∈ L) : 1 ≤ k m := by
    have even := even_lines m
    rw [on_pencil m hm] at even
    omega
  have other_lines := Finset.sum_le_sum (s := L.erase l)
    (f := fun _ => (1 : ℕ)) (g := k) (fun m hm => one_le m (Finset.mem_of_mem_erase hm))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem l_mem,
    L_size] at other_lines
  have separated := Finset.sum_erase_add L k l_mem
  rw [total] at separated
  have lower := one_le l l_mem
  rw [on_pencil l l_mem]
  omega

lemma row_word_line_parity (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (a : Fin 111 → ZMod 2) (l : Fin 111) :
    let w := (OrderTen.extendedIncidence incidence)ᵀ *ᵥ a
    (OrderTen.pointsOnLine incidence (OrderTen.pointSupport w) l).card % 2 = (w 0).val := by
  intro w
  have ortho := OrderTen.extended_row_code_isotropic incidence rowSize rowPairs (Pi.single l 1) a
  rw [Matrix.mulVec_single_one] at ortho
  change OrderTen.extendedIncidence incidence l ⬝ᵥ w = 0 at ortho
  rw [OrderTen.row_dot_word] at ortho
  have eq := eq_neg_of_add_eq_zero_left ortho
  have sign : ∀ b : ZMod 2, -b = b := by decide
  have val := congrArg ZMod.val eq.symm
  rw [sign ((OrderTen.pointsOnLine incidence (OrderTen.pointSupport w) l).card : ZMod 2)] at val
  simpa only [ZMod.val_natCast] using val

private def supportDegree (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (k : ℕ) (p : Fin 111) : Finset (Fin 111) :=
  OrderTen.pointsOnLine (Function.swap incidence) (linesWithIntersection incidence S k) p

lemma mem_supportDegree {incidence : Fin 111 → Fin 111 → Bool} {S : Finset (Fin 111)}
    {k : ℕ} {p l : Fin 111} :
    l ∈ supportDegree incidence S k p ↔
      (OrderTen.pointsOnLine incidence S l).card = k ∧ incidence l p = true := by
  unfold supportDegree
  rw [OrderTen.pointsOnLine, Finset.mem_filter]
  unfold linesWithIntersection
  rw [Finset.mem_filter]
  simp

lemma sum_pencil_containing_center (incidence : Fin 111 → Fin 111 → Bool)
    (columnSize : ∀ p, (atPoint incidence p).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111)) (p : Fin 111) (inside : p ∈ S) :
    (∑ l ∈ atPoint incidence p, (OrderTen.pointsOnLine incidence S l).card) = S.card + 10 := by
  have without := sum_pencil_avoiding_center incidence columnPairs (S.erase p) p (by simp)
  rw [Finset.card_erase_of_mem inside] at without
  have split (l : Fin 111) (hl : l ∈ atPoint incidence p) :
      (OrderTen.pointsOnLine incidence S l).card =
        (OrderTen.pointsOnLine incidence (S.erase p) l).card + 1 := by
    have member : p ∈ OrderTen.pointsOnLine incidence S l :=
      Finset.mem_filter.mpr ⟨inside, (Finset.mem_filter.mp hl).2⟩
    have same : OrderTen.pointsOnLine incidence (S.erase p) l =
        (OrderTen.pointsOnLine incidence S l).erase p := by
      ext q
      simp [OrderTen.pointsOnLine, and_assoc]
    rw [same, Finset.card_erase_of_mem member]
    have := Finset.card_pos.mpr ⟨p, member⟩
    omega
  calc
    _ = ∑ l ∈ atPoint incidence p, ((OrderTen.pointsOnLine incidence (S.erase p) l).card + 1) :=
      Finset.sum_congr rfl split
    _ = _ := by
      rw [Finset.sum_add_distrib, without]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, columnSize]
      have := Finset.card_pos.mpr ⟨p, inside⟩
      omega


lemma weight_sixteen_small_even (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (columnSize : ∀ p, (atPoint incidence p).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (a : Fin 111 → ZMod 2)
    (weight16 : OrderTenWeights.tailWeight ((OrderTen.extendedIncidence incidence)ᵀ *ᵥ a) = 16) :
    let S := OrderTen.pointSupport ((OrderTen.extendedIncidence incidence)ᵀ *ᵥ a)
    ∀ l, 2 ∣ (OrderTen.pointsOnLine incidence S l).card ∧
      (OrderTen.pointsOnLine incidence S l).card ≤ 6 := by
  intro S
  let w := (OrderTen.extendedIncidence incidence)ᵀ *ᵥ a
  have head : w 0 = 0 := by
    have even := (OrderTenWeights.tail_parity_of_doublyEven w
      (OrderTen.extended_code_doubly_even incidence rowSize rowPairs a)).1
    exact even.mpr (by change OrderTenWeights.tailWeight w = 16 at weight16; omega)
  have even (l : Fin 111) : 2 ∣ (OrderTen.pointsOnLine incidence S l).card := by
    have same := row_word_line_parity incidence rowSize rowPairs a l
    change (OrderTen.pointsOnLine incidence S l).card % 2 = (w 0).val at same
    rw [head, ZMod.val_zero] at same
    exact Nat.dvd_of_mod_eq_zero same
  intro l
  have bound := even_set_line_bound incidence columnSize columnPairs S even l
  rw [show S.card = 16 from weight16] at bound
  exact ⟨even l, bound⟩

lemma sixteen_even_line_counts (incidence : Fin 111 → Fin 111 → Bool)
    (columnSize : ∀ p, (atPoint incidence p).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111)) (size : S.card = 16)
    (shape : ∀ l, let k := (OrderTen.pointsOnLine incidence S l).card
      2 ∣ k ∧ k ≤ 6) :
    let n (j : Nat) := (linesWithIntersection incidence S j).card
    n 4 + 3*n 6 = 8 ∧ n 2 = 72 + 3*n 6 ∧ n 0 + n 6 = 31 := by
  intro n
  let k := fun l => (OrderTen.pointsOnLine incidence S l).card
  have lk (l : Fin 111) : k l = 0 ∨ k l = 2 ∨ k l = 4 ∨ k l = 6 := by
    have bounds : 2 ∣ k l ∧ k l ≤ 6 := shape l
    omega
  have points : (∑ l, k l) = 176 := by
    change (∑ l, (OrderTen.pointsOnLine incidence S l).card) = _
    rw [OrderTen.sum_pointsOnLine incidence columnSize, size]
  have pairs : (∑ l, (k l*k l - k l)) = 240 := by
    calc
      _ = ∑ l, (OrderTen.pointsOnLine incidence S l).offDiag.card := by simp only [k, Finset.offDiag_card]
      _ = S.offDiag.card := sum_ordered_pairs incidence columnPairs S
      _ = _ := by rw [Finset.offDiag_card, size]
  have count (j : ℕ) : (∑ l : Fin 111, if k l = j then (1 : ℕ) else 0) = n j := by
    rw [← Finset.sum_filter]
    simp [n, linesWithIntersection, k]
  have high (l : Fin 111) :
      (k l*k l - k l) = k l + 8*(if k l = 4 then 1 else 0) + 24*(if k l = 6 then 1 else 0) := by
    rcases lk l with h | h | h | h <;> simp [h]
  have n4 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => high l)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, count, points, pairs] at n4
  have all (l : Fin 111) :
      k l = 2*(if k l = 2 then 1 else 0) + 4*(if k l = 4 then 1 else 0) + 6*(if k l = 6 then 1 else 0) := by
    rcases lk l with h | h | h | h <;> simp [h]
  have n2 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => all l)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, count, points] at n2
  have total (l : Fin 111) : (1 : ℕ) =
      (if k l = 0 then 1 else 0) + (if k l = 2 then 1 else 0) +
        (if k l = 4 then 1 else 0) + (if k l = 6 then 1 else 0) := by
    rcases lk l with h | h | h | h <;> simp [h]
  have n0 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => total l)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Fintype.card_fin, Finset.card_univ,
    nsmul_eq_mul, mul_one, count] at n0
  omega

lemma sixteen_even_point_degrees (incidence : Fin 111 → Fin 111 → Bool)
    (columnSize : ∀ p, (atPoint incidence p).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111)) (size : S.card = 16)
    (shape : ∀ l, let k := (OrderTen.pointsOnLine incidence S l).card
      2 ∣ k ∧ k ≤ 6) (p : Fin 111) (hp : p ∈ S) :
    (supportDegree incidence S 4 p).card + 2 * (supportDegree incidence S 6 p).card = 2 := by
  let k := fun l => (OrderTen.pointsOnLine incidence S l).card
  let L := atPoint incidence p
  have total : (∑ l ∈ L, k l) = 26 := by
    change (∑ l ∈ atPoint incidence p, (OrderTen.pointsOnLine incidence S l).card) = _
    rw [sum_pencil_containing_center incidence columnSize columnPairs S p hp, size]
  have count (j : Nat) : (∑ l ∈ L, if k l = j then (1 : ℕ) else 0) = (supportDegree incidence S j p).card := by
    have split : (L.filter fun l => k l = j) = supportDegree incidence S j p := by
      ext l
      simp only [Finset.mem_filter, L, atPoint, Finset.mem_univ, true_and, mem_supportDegree, k, and_comm]
    rw [← Finset.sum_filter, split]
    simp
  have add (l : Fin 111) (hl : l ∈ L) :
      k l = 2 + 2 * (if k l = 4 then 1 else 0) + 4 * (if k l = 6 then 1 else 0) := by
    have hit : p ∈ OrderTen.pointsOnLine incidence S l :=
      Finset.mem_filter.mpr ⟨hp, (Finset.mem_filter.mp hl).2⟩
    have positive : 0 < k l := Finset.card_pos.mpr ⟨p, hit⟩
    have bounds : 2 ∣ k l ∧ k l ≤ 6 := shape l
    have cases : k l = 2 ∨ k l = 4 ∨ k l = 6 := by omega
    rcases cases with h | h | h <;> simp [h]
  have all := Finset.sum_congr (s₁ := L) rfl add
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, count, total] at all
  rw [show L.card = 11 from columnSize p] at all
  omega

end OrderTenCaseShapes

open Finset

namespace Weight16Case5Graph

private def neighbors (a : Fin 8) : Finset (Fin 8) :=
  (([[1,2,3], [0,2,4], [0,1,5], [0,6,7], [1,6,7], [2,6,7], [3,4,5], [3,4,5]] :
    List (List (Fin 8)))[a.val]!).toFinset

private def adjacent (a b : Fin 8) : Prop := b ∈ neighbors a

local instance (a b : Fin 8) : Decidable (adjacent a b) :=
  inferInstanceAs (Decidable (b ∈ neighbors a))

theorem recognize (G : Fin 8 → Fin 8 → Prop) [DecidableRel G]
    (symmetric : ∀ {a b}, G a b → G b a)
    (noLoops : ∀ a, ¬ G a a)
    (degree : ∀ a, (univ.filter (G a)).card = 3)
    (triangle : G 0 1 ∧ G 0 2 ∧ G 1 2)
    (matching : G 0 3 ∧ G 1 4 ∧ G 2 5)
    (independent : ¬ G 3 4 ∧ ¬ G 3 5 ∧ ¬ G 4 5) :
    ∀ a b, G a b ↔ adjacent a b := by
  let N (a : Fin 8) := univ.filter (G a)
  have memN (a b : Fin 8) : b ∈ N a ↔ G a b := by simp [N]
  have known (a : Fin 8) (s : Finset (Fin 8)) (hs : s.card = 3)
      (contains : ∀ b ∈ s, G a b) : N a = s := by
    symm
    apply eq_of_subset_of_card_le (fun b hb => (memN a b).mpr (contains b hb))
    exact (degree a).le.trans hs.ge
  have n0 : N 0 = {1,2,3} := by
    apply known 0 _ (by decide)
    intro b hb
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact triangle.1
    · exact triangle.2.1
    · exact matching.1
  have n1 : N 1 = {0,2,4} := by
    apply known 1 _ (by decide)
    intro b hb
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact symmetric triangle.1
    · exact triangle.2.2
    · exact matching.2.1
  have n2 : N 2 = {0,1,5} := by
    apply known 2 _ (by decide)
    intro b hb
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact symmetric triangle.2.1
    · exact symmetric triangle.2.2
    · exact matching.2.2
  have forbids (a b : Fin 8) (s : Finset (Fin 8)) (h : N a = s) (hb : b ∉ s) : ¬ G a b :=
    fun yes => hb (h ▸ (memN _ _).mpr yes)
  have middle (a b : Fin 8) (s : Finset (Fin 8)) (hs : s = {b,6,7}) (hcard : s.card = 3)
      (h : ∀ c, c ≠ b → c ≠ 6 → c ≠ 7 → ¬ G a c) : N a = s := by
    apply eq_of_subset_of_card_le ?_ (hcard.le.trans (degree a).ge)
    intro c hc
    by_contra excluded
    rw [hs] at excluded
    simp only [mem_insert, mem_singleton, not_or] at excluded
    exact h c excluded.1 excluded.2.1 excluded.2.2 ((memN _ _).mp hc)
  have n3 : N 3 = {0,6,7} := by
    apply middle 3 0 _ rfl (by decide)
    intro c h0 h6 h7 yes
    fin_cases c
    · exact h0 rfl
    · exact forbids 1 3 _ n1 (by decide) (symmetric yes)
    · exact forbids 2 3 _ n2 (by decide) (symmetric yes)
    · exact noLoops 3 yes
    · exact independent.1 yes
    · exact independent.2.1 yes
    · exact h6 rfl
    · exact h7 rfl
  have n4 : N 4 = {1,6,7} := by
    apply middle 4 1 _ rfl (by decide)
    intro c h1 h6 h7 yes
    fin_cases c
    · exact forbids 0 4 _ n0 (by decide) (symmetric yes)
    · exact h1 rfl
    · exact forbids 2 4 _ n2 (by decide) (symmetric yes)
    · exact independent.1 (symmetric yes)
    · exact noLoops 4 yes
    · exact independent.2.2 yes
    · exact h6 rfl
    · exact h7 rfl
  have n5 : N 5 = {2,6,7} := by
    apply middle 5 2 _ rfl (by decide)
    intro c h2 h6 h7 yes
    fin_cases c
    · exact forbids 0 5 _ n0 (by decide) (symmetric yes)
    · exact forbids 1 5 _ n1 (by decide) (symmetric yes)
    · exact h2 rfl
    · exact independent.2.1 (symmetric yes)
    · exact independent.2.2 (symmetric yes)
    · exact noLoops 5 yes
    · exact h6 rfl
    · exact h7 rfl
  have endNeighbors (a : Fin 8) (which : a = 6 ∨ a = 7) : N a = {3,4,5} := by
    apply known a _ (by decide)
    intro c hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · apply symmetric
      apply (memN 3 a).mp
      rw [n3]
      rcases which with rfl | rfl <;> decide
    · apply symmetric
      apply (memN 4 a).mp
      rw [n4]
      rcases which with rfl | rfl <;> decide
    · apply symmetric
      apply (memN 5 a).mp
      rw [n5]
      rcases which with rfl | rfl <;> decide
  have table (a : Fin 8) : N a = neighbors a := by
    fin_cases a
    · exact n0
    · exact n1
    · exact n2
    · exact n3
    · exact n4
    · exact n5
    · exact endNeighbors 6 (by decide)
    · exact endNeighbors 7 (by decide)
  intro a b
  rw [adjacent, ← table]
  exact (memN _ _).symm

private def arrange (a : Fin 8) : Fin 8 :=
  (([6,3,4,5,2,1,0,7] : List (Fin 8))[a.val]!)

private noncomputable def canonicalOrder : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective arrange ⟨by decide, by decide⟩

theorem canonical_mask : ∀ a b : Fin 8, a < b →
    (adjacent (canonicalOrder a) (canonicalOrder b) ↔
      (0x2e69807 : ℕ).testBit (a.val * (15-a.val) / 2 + b.val - a.val - 1) = true) := by
  change ∀ a b : Fin 8, a < b →
    (adjacent (arrange a) (arrange b) ↔
      (0x2e69807 : ℕ).testBit (a.val * (15-a.val) / 2 + b.val - a.val - 1) = true)
  decide

theorem triangle_in_marked : ∀ a b c : Fin 8,
    adjacent a b → adjacent a c → adjacent b c → a.val < 3 ∧ b.val < 3 ∧ c.val < 3 := by
  decide

end Weight16Case5Graph

open Finset
open scoped Matrix

namespace Weight19Layout9

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Matrix := Rows → Points → Bool

private def layout (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [0, 3], [1, 2, 3], [1, 4], [2, 4], [3, 4], [1, 5],
    [2, 5], [3, 5], [0], [0], [1], [2], [3], [4], [4], [5], [5]] :
    List (List (Fin 6)))[p.val]!).toFinset

private def bit (b : Bool) : ℕ := if b then 1 else 0

private def coeff : Rows → ZMod 2
  | .inl a => if a = 0 ∨ a = 4 ∨ a = 5 then 1 else 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

private def word (M : Matrix) (p : Points) : ZMod 2 :=
  ∑ l, coeff l * (bit (M l p) : ZMod 2)

private def heavy (M : Matrix) (a : Fin 6) (p : Points) : Bool := M (.inl a) p
private def middle (M : Matrix) (p : Points) : ℕ :=
  (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
private def support (M : Matrix) (p : Points) : Finset (Fin 6) :=
  univ.filter fun a => heavy M a p = true

private theorem word_eq (M : Matrix) (p : Points) :
    word M p = (middle M p : ZMod 2) +
      (bit (heavy M 0 p) : ZMod 2) + (bit (heavy M 4 p) : ZMod 2) +
      (bit (heavy M 5 p) : ZMod 2) := by
  unfold word
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hs : (∑ a : Fin 6, coeff (.inl a) * (bit (M (.inl a) p) : ZMod 2)) =
      (bit (M (.inl 0) p) : ZMod 2) + (bit (M (.inl 4) p) : ZMod 2) +
      (bit (M (.inl 5) p) : ZMod 2) := by
    simp [Fin.sum_univ_succ, coeff, add_assoc]
  have hm : (∑ b : Fin 37, (bit (M (.inr (.inl b)) p) : ZMod 2)) =
      (middle M p : ZMod 2) := by
    simp only [middle, card_filter, bit, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hs]
  simp only [coeff, one_mul, zero_mul, sum_const_zero, add_zero, hm, heavy]
  ac_rfl

private theorem cast_middle (M : Matrix) (p : Points) (n : ℕ)
    (h : middle M p + 2 * (support M p).card = n) :
    (middle M p : ZMod 2) = (n : ZMod 2) := by
  have hm := congrArg (fun m : ℕ => (m : ZMod 2)) h
  have h2 : (2 : ZMod 2) = 0 := by decide
  simpa [Nat.cast_add, Nat.cast_mul, h2] using hm

private theorem split_card (p : Points → Prop) [DecidablePred p] :
    (univ.filter p).card = (univ.filter fun x : Fin 19 => p (.inl x)).card +
      (univ.filter fun x : Fin 92 => p (.inr x)).card := by
  simp only [card_filter]
  exact Fintype.sum_sum_type _

private theorem meet_exterior (M : Matrix) (a b : Fin 6)
    (meet : ∃! p, heavy M a p = true ∧ heavy M b p = true)
    (inside : ∀ p : Fin 19, ¬ (heavy M a (.inl p) = true ∧ heavy M b (.inl p) = true)) :
    (univ.filter fun q : Fin 92 =>
      (heavy M a (.inr q) && heavy M b (.inr q)) = true).card = 1 := by
  obtain ⟨p, hp, unique⟩ := meet
  cases p with
  | inl p => exact False.elim (inside p hp)
  | inr p =>
    apply card_eq_one.mpr
    refine ⟨p, ?_⟩
    ext q
    simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, mem_singleton]
    exact ⟨fun h => Sum.inr.inj (unique _ h), fun h => h ▸ hp⟩

private theorem triple_free (M : Matrix) (q : Fin 92)
    (outside : middle M (.inr q) + 2 * (support M (.inr q)).card = 4) :
    ¬ (heavy M 0 (.inr q) = true ∧
      heavy M 4 (.inr q) = true ∧ heavy M 5 (.inr q) = true) := by
  rintro ⟨h0, h4, h5⟩
  have h : ({0, 4, 5} : Finset (Fin 6)) ⊆ support M (.inr q) := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [support, h0, h4, h5]
  have hc := card_le_card h
  have hs : ({0, 4, 5} : Finset (Fin 6)).card = 3 := by decide
  omega

private theorem parity_count (x y z : Bool)
    (h : ¬ (x = true ∧ y = true ∧ z = true)) :
    bit x + bit y + bit z =
      (if (bit x : ZMod 2) + (bit y : ZMod 2) + (bit z : ZMod 2) ≠ 0 then 1 else 0) +
        2 * (bit (x && y) + bit (x && z) + bit (y && z)) := by
  cases x <;> cases y <;> cases z <;> first | decide | exact (h (by decide)).elim

private theorem heavy_at_layout (M : Matrix)
    (table : ∀ p, support M (.inl p) = layout p) (a : Fin 6) (p : Fin 19) :
    heavy M a (.inl p) = decide (a ∈ layout p) := by
  apply Bool.eq_iff_iff.mpr
  simpa only [support, mem_filter, mem_univ, true_and, decide_eq_true_eq] using
    (Finset.ext_iff.mp (table p) a)

private theorem weight_word (M : Matrix)
    (rows : ∀ l, (univ.filter fun p => M l p = true).card = 11)
    (meet : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (five : ∀ a, (univ.filter fun p : Fin 19 => heavy M a (.inl p) = true).card = 5)
    (inside : ∀ p, middle M (.inl p) + 2 * (support M (.inl p)).card = 9)
    (outside : ∀ p, middle M (.inr p) + 2 * (support M (.inr p)).card = 4)
    (table : ∀ p, support M (.inl p) = layout p) :
    hammingNorm (word M) = 16 := by
  have hh := heavy_at_layout M table
  have six (a : Fin 6) : (univ.filter fun p : Fin 92 => heavy M a (.inr p) = true).card = 6 := by
    have h := rows (.inl a)
    change (univ.filter fun p => heavy M a p = true).card = 11 at h
    rw [split_card, five a] at h
    omega
  have pair (a b : Fin 6) (hab : a ≠ b)
      (hd : ∀ p : Fin 19, ¬ (a ∈ layout p ∧ b ∈ layout p)) :
      (univ.filter fun q : Fin 92 =>
        (heavy M a (.inr q) && heavy M b (.inr q)) = true).card = 1 := by
    apply meet_exterior M a b (meet _ _ (fun he => hab (Sum.inl.inj he)))
    intro p
    simpa [hh] using hd p
  have h04 := pair 0 4 (by decide) (by decide)
  have h05 := pair 0 5 (by decide) (by decide)
  have h45 := pair 4 5 (by decide) (by decide)
  have inWeight : (univ.filter fun p : Fin 19 => word M (.inl p) ≠ 0).card = 4 := by
    have hin (p : Fin 19) : (middle M (.inl p) : ZMod 2) = 1 := by
      exact (cast_middle M (.inl p) 9 (inside p)).trans (by decide)
    simp_rw [word_eq, hin, hh]
    decide
  have outWeight : (univ.filter fun p : Fin 92 => word M (.inr p) ≠ 0).card = 12 := by
    have hout (p : Fin 92) : (middle M (.inr p) : ZMod 2) = 0 := by
      exact (cast_middle M (.inr p) 4 (outside p)).trans (by decide)
    have hpoint (p : Fin 92) := parity_count
      (heavy M 0 (.inr p)) (heavy M 4 (.inr p)) (heavy M 5 (.inr p))
      (triple_free M p (outside p))
    have h := sum_congr (s₁ := (univ : Finset (Fin 92))) rfl (fun p _ => hpoint p)
    simp only [sum_add_distrib, ← Finset.mul_sum] at h
    simp only [bit, ← Finset.card_filter] at h
    simp only [six, h04, h05, h45] at h
    simp only [word_eq, hout, zero_add, card_filter, bit]
    exact Nat.add_right_cancel (m := 6) h.symm
  unfold hammingNorm
  rw [split_card, inWeight, outWeight]

private theorem card_transport {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : β → Prop) [DecidablePred p] :
    (univ.filter fun a => p (e a)).card = (univ.filter p).card := by
  simp only [card_filter]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)


private theorem marked_point (x y z : Bool) (hx : x = true)
    (h : ¬ (x = true ∧ y = true ∧ z = true)) :
    ((bit x : ZMod 2) + (bit y : ZMod 2) + (bit z : ZMod 2) ≠ 0) ↔
      y = false ∧ z = false := by
  subst x
  cases y <;> cases z <;> first | decide | exact (h (by decide)).elim

private def band (M : Matrix) (a : Fin 6) : Finset Points :=
  univ.filter fun p => word M p ≠ 0 ∧ heavy M a p = true

private theorem marked_bands (M : Matrix)
    (rows : ∀ l, (univ.filter fun p => M l p = true).card = 11)
    (meet : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (five : ∀ a, (univ.filter fun p : Fin 19 => heavy M a (.inl p) = true).card = 5)
    (inside : ∀ p, middle M (.inl p) + 2 * (support M (.inl p)).card = 9)
    (outside : ∀ p, middle M (.inr p) + 2 * (support M (.inr p)).card = 4)
    (table : ∀ p, support M (.inl p) = layout p) :
    (band M 0).card = 4 ∧ (band M 4).card = 4 ∧ (band M 5).card = 4 ∧
      Disjoint (band M 0) (band M 4) ∧ Disjoint (band M 0) (band M 5) ∧
      Disjoint (band M 4) (band M 5) := by
  let E (a : Fin 6) := univ.filter fun q : Fin 92 => heavy M a (.inr q) = true
  let Q (a b c : Fin 6) := E a \ (E b ∪ E c)
  have hin (p : Fin 19) : (middle M (.inl p) : ZMod 2) = 1 :=
    (cast_middle M (.inl p) 9 (inside p)).trans (by decide)
  have hout (q : Fin 92) : (middle M (.inr q) : ZMod 2) = 0 :=
    (cast_middle M (.inr q) 4 (outside q)).trans (by decide)
  have hh := heavy_at_layout M table
  have insideEmpty (a : Fin 6) (ha : a = 0 ∨ a = 4 ∨ a = 5) :
      ∀ p : Fin 19, ¬ (word M (.inl p) ≠ 0 ∧ heavy M a (.inl p) = true) := by
    simp_rw [word_eq, hin, hh]
    rcases ha with rfl | rfl | rfl <;> decide
  have six (a : Fin 6) : (E a).card = 6 := by
    have h := rows (.inl a)
    change (univ.filter fun p => heavy M a p = true).card = 11 at h
    rw [split_card, five a] at h
    change 5 + (E a).card = 11 at h
    omega
  have intersect (a b : Fin 6) (hab : a ≠ b)
      (hd : ∀ p : Fin 19, ¬ (a ∈ layout p ∧ b ∈ layout p)) :
      (E a ∩ E b).card = 1 := by
    have h := meet_exterior M a b (meet _ _ (fun he => hab (Sum.inl.inj he))) (by
      intro p
      simpa [hh] using hd p)
    simpa only [E, ← filter_and, Bool.and_eq_true] using h
  have h04 := intersect 0 4 (by decide) (by decide)
  have h05 := intersect 0 5 (by decide) (by decide)
  have h45 := intersect 4 5 (by decide) (by decide)
  have h40 : (E 4 ∩ E 0).card = 1 := by simpa only [inter_comm] using h04
  have h50 : (E 5 ∩ E 0).card = 1 := by simpa only [inter_comm] using h05
  have h54 : (E 5 ∩ E 4).card = 1 := by simpa only [inter_comm] using h45
  have free (q : Fin 92) : ¬ (q ∈ E 0 ∧ q ∈ E 4 ∧ q ∈ E 5) := by
    simpa [E, mem_filter] using triple_free M q (outside q)
  have four (a b c : Fin 6) (ab : (E a ∩ E b).card = 1) (ac : (E a ∩ E c).card = 1)
      (noTriple : ∀ q, ¬ (q ∈ E a ∧ q ∈ E b ∧ q ∈ E c)) :
      (Q a b c).card = 4 := by
    have disj : Disjoint (E a ∩ E b) (E a ∩ E c) := by
      rw [disjoint_left]
      intro q qb qc
      exact noTriple q ⟨(mem_inter.mp qb).1, (mem_inter.mp qb).2, (mem_inter.mp qc).2⟩
    simp only [Q, card_sdiff, inter_comm (E b ∪ E c) (E a), inter_union_distrib_left,
      card_union_of_disjoint disj, six, ab, ac, Nat.reduceAdd, Nat.reduceSub]
  let embed : Fin 92 ↪ Points := ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩
  have strip (a b c : Fin 6) (ha : a = 0 ∨ a = 4 ∨ a = 5)
      (form : ∀ q : Fin 92, word M (.inr q) =
        (bit (heavy M a (.inr q)) : ZMod 2) + (bit (heavy M b (.inr q)) : ZMod 2) +
        (bit (heavy M c (.inr q)) : ZMod 2))
      (noTriple : ∀ q, ¬ (q ∈ E a ∧ q ∈ E b ∧ q ∈ E c)) :
      band M a = (Q a b c).map embed := by
    ext p
    cases p with
    | inl p =>
      simp only [band, mem_filter, mem_univ, true_and, mem_map]
      exact iff_of_false (insideEmpty a ha p) (by rintro ⟨q, _, hq⟩; cases hq)
    | inr q =>
      have hmap : Sum.inr q ∈ (Q a b c).map embed ↔ q ∈ Q a b c := by
        exact mem_map' (f := embed)
      rw [hmap]
      simp only [band, mem_filter, mem_univ, true_and, Q, mem_sdiff, mem_union, E, form q]
      by_cases h : heavy M a (.inr q) = true
      · have no := noTriple q
        simp only [E, mem_filter, mem_univ, true_and] at no
        rw [marked_point _ _ _ h no]
        cases hb : heavy M b (.inr q) <;> cases hc : heavy M c (.inr q) <;> simp [h]
      · simp [h]
  have free4 (q : Fin 92) : ¬ (q ∈ E 4 ∧ q ∈ E 0 ∧ q ∈ E 5) := by
    have := free q
    tauto
  have free5 (q : Fin 92) : ¬ (q ∈ E 5 ∧ q ∈ E 0 ∧ q ∈ E 4) := by
    have := free q
    tauto
  have e0 := strip 0 4 5 (by decide) (by intro q; rw [word_eq, hout, zero_add]) free
  have e4 := strip 4 0 5 (by decide)
    (by intro q; rw [word_eq, hout, zero_add]; ac_rfl) free4
  have e5 := strip 5 0 4 (by decide)
    (by intro q; rw [word_eq, hout, zero_add]; ac_rfl) free5
  rw [e0, e4, e5]
  simp only [card_map, four 0 4 5 h04 h05 free, four 4 0 5 h40 h45 free4,
    four 5 0 4 h50 h54 free5, true_and]
  constructor
  · rw [Finset.disjoint_map]
    exact disjoint_left.mpr (by intro q h0 h4; simp only [Q, mem_sdiff, mem_union] at h0 h4; tauto)
  constructor
  · rw [Finset.disjoint_map]
    exact disjoint_left.mpr (by intro q h0 h5; simp only [Q, mem_sdiff, mem_union] at h0 h5; tauto)
  · rw [Finset.disjoint_map]
    exact disjoint_left.mpr (by intro q h4 h5; simp only [Q, mem_sdiff, mem_union] at h4 h5; tauto)

private theorem no_six_from_three_four {Point Line : Type} [DecidableEq Point] [DecidableEq Line]
    (M : Line → Point → Bool) (S : Finset Point) (size : S.card = 16)
    (u v w : Line)
    (sizes : (S.filter fun p => M u p = true).card = 4 ∧
      (S.filter fun p => M v p = true).card = 4 ∧ (S.filter fun p => M w p = true).card = 4)
    (disjoint : Disjoint (S.filter fun p => M u p = true) (S.filter fun p => M v p = true) ∧
      Disjoint (S.filter fun p => M u p = true) (S.filter fun p => M w p = true) ∧
      Disjoint (S.filter fun p => M v p = true) (S.filter fun p => M w p = true))
    (pointRule : ∀ p ∈ S, ∀ a b,
      (S.filter fun q => M a q = true).card = 4 → M a p = true →
      (S.filter fun q => M b q = true).card = 6 → M b p = true → False) :
    ∀ l, (S.filter fun p => M l p = true).card ≠ 6 := by
  let T (l : Line) := S.filter fun p => M l p = true
  let U := T u ∪ T v ∪ T w
  have countU : U.card = 12 := by
    unfold U
    rw [card_union_of_disjoint (disjoint_union_left.mpr disjoint.2),
      card_union_of_disjoint disjoint.1, sizes.1, sizes.2.1, sizes.2.2]
  have subU : U ⊆ S := union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    (filter_subset _ _)
  intro l hcount
  have hUL : Disjoint U (T l) := by
    rw [disjoint_left]
    intro p hp hl
    have hf := (mem_filter.mp hl).2
    simp only [U, mem_union, T, mem_filter] at hp
    rcases hp with (hu | hv) | hw
    · exact pointRule p hu.1 u l sizes.1 hu.2 hcount hf
    · exact pointRule p hv.1 v l sizes.2.1 hv.2 hcount hf
    · exact pointRule p hw.1 w l sizes.2.2 hw.2 hcount hf
  have hle := card_le_card (union_subset subU (filter_subset (fun p => M l p = true) S))
  rw [card_union_of_disjoint hUL, countU, hcount, size] at hle
  omega

private structure ZeroSixProfile (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)) where
  rowSizes : ∀ l, (univ.filter fun p => incidence l p = true).card = 11
  colSizes : ∀ p, (univ.filter fun l => incidence l p = true).card = 11
  rowPairs : ∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true
  colPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true
  size : S.card = 16
  shape : ∀ l, let k := (OrderTen.pointsOnLine incidence S l).card; 2 ∣ k ∧ k ≤ 6
  counts :
    let n (j : ℕ) := (OrderTenCaseShapes.linesWithIntersection incidence S j).card
    n 4 + 3 * n 6 = 8 ∧ n 2 = 72 + 3 * n 6 ∧ n 0 + n 6 = 31
  degree : ∀ p ∈ S, (OrderTenCaseShapes.supportDegree incidence S 4 p).card +
    2 * (OrderTenCaseShapes.supportDegree incidence S 6 p).card = 2
  noSix : ∀ l, (S.filter fun p => incidence l p = true).card ≠ 6

private theorem layout9_profile (M : Matrix)
    (rows : ∀ l, (univ.filter fun p => M l p = true).card = 11)
    (cols : ∀ p, (univ.filter fun l => M l p = true).card = 11)
    (meets : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (joins : ∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true)
    (five : ∀ a, (univ.filter fun p : Fin 19 => heavy M a (.inl p) = true).card = 5)
    (inside : ∀ p, middle M (.inl p) + 2 * (support M (.inl p)).card = 9)
    (outside : ∀ p, middle M (.inr p) + 2 * (support M (.inr p)).card = 4)
    (table : ∀ p, support M (.inl p) = layout p)
    (er : Fin 111 ≃ Rows) (ep : Fin 111 ≃ Points) :
    ∃ S : Finset (Fin 111), ZeroSixProfile (fun l p => M (er l) (ep p)) S ∧
      ∀ p, p ∈ S ↔ word M (ep p) ≠ 0 := by
  let incidence (l p : Fin 111) := M (er l) (ep p)
  have rowSizes (l : Fin 111) : (univ.filter fun p => incidence l p = true).card = 11 :=
    (card_transport ep _).trans (rows (er l))
  have colSizes (p : Fin 111) : (univ.filter fun l => incidence l p = true).card = 11 :=
    (card_transport er _).trans (cols (ep p))
  have rowPairs (l m : Fin 111) (h : l ≠ m) :
      ∃! p, incidence l p = true ∧ incidence m p = true := by
    obtain ⟨p, hp, hu⟩ := meets (er l) (er m) (fun e => h (er.injective e))
    refine ⟨ep.symm p, ?_, ?_⟩
    · simpa [incidence] using hp
    · intro q hq
      apply ep.injective
      simpa using (hu (ep q) hq)
  have colPairs (p q : Fin 111) (h : p ≠ q) :
      ∃! l, incidence l p = true ∧ incidence l q = true := by
    obtain ⟨l, hl, hu⟩ := joins (ep p) (ep q) (fun e => h (ep.injective e))
    refine ⟨er.symm l, ?_, ?_⟩
    · simpa [incidence] using hl
    · intro m hm
      apply er.injective
      simpa using (hu (er m) hm)
  let a (l : Fin 111) := coeff (er l)
  let w := (OrderTen.extendedIncidence incidence)ᵀ *ᵥ a
  let S := OrderTen.pointSupport w
  have hw (p : Fin 111) : w p.succ = word M (ep p) := by
    change ((OrderTen.extendedIncidence incidence)ᵀ *ᵥ a) p.succ = _
    rw [OrderTenWeights.extended_word_explicit, Fin.cons_succ]
    unfold word
    apply Fintype.sum_equiv er
    intro l
    simp [bit, incidence, a]
  have size : S.card = 16 := by
    simp only [S, OrderTen.pointSupport, hw]
    exact (card_transport ep (fun p => word M p ≠ 0)).trans
      (weight_word M rows meets five inside outside table)
  have shape := OrderTenCaseShapes.weight_sixteen_small_even incidence rowSizes rowPairs
    colSizes colPairs a size
  have counts := OrderTenCaseShapes.sixteen_even_line_counts incidence colSizes colPairs S size shape
  have degree := OrderTenCaseShapes.sixteen_even_point_degrees incidence colSizes colPairs S size shape
  let mark (b : Fin 6) := er.symm (.inl b)
  have bandAt (b : Fin 6) (p : Fin 111) :
      p ∈ S.filter (fun q => incidence (mark b) q = true) ↔ ep p ∈ band M b := by
    simp only [mem_filter, S, OrderTen.pointSupport, band, mem_univ, true_and, hw,
      incidence, mark, Equiv.apply_symm_apply, heavy]
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _, h⟩, fun h => (mem_filter.mp h).2⟩
  have countAt (b : Fin 6) :
      (S.filter fun p => incidence (mark b) p = true).card = (band M b).card := by
    have h : S.filter (fun p => incidence (mark b) p = true) =
        univ.filter (fun p => ep p ∈ band M b) := by
      ext p
      simpa using bandAt b p
    rw [h, card_transport ep (fun p => p ∈ band M b), filter_mem_eq_inter, univ_inter]
  have disjAt (b c : Fin 6) (hd : Disjoint (band M b) (band M c)) :
      Disjoint (S.filter fun p => incidence (mark b) p = true)
        (S.filter fun p => incidence (mark c) p = true) := by
    rw [disjoint_left] at hd ⊢
    intro p hp hq
    exact hd ((bandAt b p).mp hp) ((bandAt c p).mp hq)
  obtain ⟨h0, h4, h5, hd04, hd05, hd45⟩ := marked_bands M rows meets five inside outside table
  have rule (p : Fin 111) (hp : p ∈ S) (l m : Fin 111)
      (hl : (S.filter fun q => incidence l q = true).card = 4) (hpl : incidence l p = true)
      (hm : (S.filter fun q => incidence m q = true).card = 6) (hpm : incidence m p = true) :
      False := by
    have pos4 := card_pos.mpr ⟨l, (OrderTenCaseShapes.mem_supportDegree).mpr ⟨hl, hpl⟩⟩
    have pos6 := card_pos.mpr ⟨m, (OrderTenCaseShapes.mem_supportDegree).mpr ⟨hm, hpm⟩⟩
    have balance := degree p hp
    omega
  have noSix := no_six_from_three_four incidence S size (mark 0) (mark 4) (mark 5)
    ⟨(countAt 0).trans h0, (countAt 4).trans h4, (countAt 5).trans h5⟩
    ⟨disjAt 0 4 hd04, disjAt 0 5 hd05, disjAt 4 5 hd45⟩ rule
  refine ⟨S, ⟨rowSizes, colSizes, rowPairs, colPairs, size, shape, counts, degree, noSix⟩, ?_⟩
  intro p
  exact (mem_filter.trans (by simp only [mem_univ, true_and, hw]))


private def markedCount (M : Matrix) (p : Points) : ℕ :=
  bit (heavy M 0 p) + bit (heavy M 4 p) + bit (heavy M 5 p)

private theorem new_inside (M : Matrix)
    (inside : ∀ p, middle M (.inl p) + 2 * (support M (.inl p)).card = 9)
    (table : ∀ p, support M (.inl p) = layout p) :
    ∀ p : Fin 19, word M (.inl p) ≠ 0 ↔ p = 3 ∨ p = 12 ∨ p = 13 ∨ p = 14 := by
  have hm (p : Fin 19) : (middle M (.inl p) : ZMod 2) = 1 :=
    (cast_middle M (.inl p) 9 (inside p)).trans (by decide)
  simp_rw [word_eq, hm, heavy_at_layout M table]
  decide

private theorem marked_inside_count (M : Matrix)
    (inside : ∀ p, middle M (.inl p) + 2 * (support M (.inl p)).card = 9)
    (table : ∀ p, support M (.inl p) = layout p) :
    ∀ p : Fin 19, markedCount M (.inl p) = if word M (.inl p) ≠ 0 then 0 else 1 := by
  simp_rw [new_inside M inside table, markedCount, heavy_at_layout M table]
  decide

private theorem marked_count_on_outer_middle (M : Matrix) (b : Fin 37) (q : Fin 92)
    (outside : middle M (.inr q) + 2 * (support M (.inr q)).card = 4)
    (on : M (.inr (.inl b)) (.inr q) = true) :
    markedCount M (.inr q) = if word M (.inr q) ≠ 0 then 1 else 0 := by
  have med : 0 < middle M (.inr q) :=
    card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, on⟩⟩
  have pair (u v : Fin 6) (hne : u ≠ v)
      (hu : heavy M u (.inr q) = true) (hv : heavy M v (.inr q) = true) : False := by
    have sub : ({u, v} : Finset (Fin 6)) ⊆ support M (.inr q) := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp [support, hu, hv]
    have hcard := card_le_card sub
    rw [card_pair hne] at hcard
    omega
  have one : markedCount M (.inr q) = 0 ∨ markedCount M (.inr q) = 1 := by
    cases h0 : heavy M 0 (.inr q) <;> cases h4 : heavy M 4 (.inr q) <;>
      cases h5 : heavy M 5 (.inr q) <;> simp [markedCount, bit, h0, h4, h5] <;>
      first
      | exact (pair 0 4 (by decide) h0 h4).elim
      | exact (pair 0 5 (by decide) h0 h5).elim
      | exact (pair 4 5 (by decide) h4 h5).elim
  have hm : (middle M (.inr q) : ZMod 2) = 0 :=
    (cast_middle M (.inr q) 4 outside).trans (by decide)
  have hw : word M (.inr q) = (markedCount M (.inr q) : ZMod 2) := by
    simp only [word_eq, hm, zero_add, markedCount, Nat.cast_add]
  rcases one with h | h <;> rw [hw, h] <;> decide

private theorem sum_marked_meets (M : Matrix) (b : Fin 37)
    (meets : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) :
    (∑ p : Points, if M (.inr (.inl b)) p = true then markedCount M p else 0) = 3 := by
  have one (a : Fin 6) :
      (univ.filter fun p : Points => M (.inr (.inl b)) p = true ∧ heavy M a p = true).card = 1 := by
    rw [card_eq_one_iff_existsUnique]
    obtain ⟨p, hp, unique⟩ := meets (.inr (.inl b)) (.inl a) (by simp)
    exact ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩, fun q hq => unique q (mem_filter.mp hq).2⟩
  have indicator (p : Points) :
      (if M (.inr (.inl b)) p = true then markedCount M p else 0) =
      ((if M (.inr (.inl b)) p = true ∧ heavy M 0 p = true then 1 else 0) +
      (if M (.inr (.inl b)) p = true ∧ heavy M 4 p = true then 1 else 0) +
      (if M (.inr (.inl b)) p = true ∧ heavy M 5 p = true then 1 else 0)) := by
    by_cases hon : M (.inr (.inl b)) p = true <;> simp [hon, markedCount, bit]
  simp only [indicator, sum_add_distrib, ← card_filter, one, Nat.reduceAdd]

private def innerWeight (M : Matrix) (b : Fin 37) : ℕ :=
  (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true ∧ word M (.inl p) ≠ 0).card

private def newWeight (M : Matrix) (l : Rows) : ℕ :=
  (univ.filter fun p : Points => M l p = true ∧ word M p ≠ 0).card

private theorem line_card_from_profile (M : Matrix) (er : Fin 111 ≃ Rows) (ep : Fin 111 ≃ Points)
    (S : Finset (Fin 111)) (same : ∀ p, p ∈ S ↔ word M (ep p) ≠ 0) (l : Fin 111) :
    (S.filter fun p => M (er l) (ep p) = true).card = newWeight M (er l) := by
  have eq : S.filter (fun p => M (er l) (ep p) = true) =
      univ.filter (fun p => M (er l) (ep p) = true ∧ word M (ep p) ≠ 0) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, same, and_comm]
  rw [eq]
  exact card_transport ep (fun p => M (er l) p = true ∧ word M p ≠ 0)

private theorem middle_weight_count (M : Matrix) (b : Fin 37)
    (meets : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (three : (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3)
    (inside : ∀ p, middle M (.inl p) + 2 * (support M (.inl p)).card = 9)
    (outside : ∀ p, middle M (.inr p) + 2 * (support M (.inr p)).card = 4)
    (table : ∀ p, support M (.inl p) = layout p) :
    newWeight M (.inr (.inl b)) = 2 * innerWeight M b := by
  let l : Rows := .inr (.inl b)
  have inner (p : Fin 19) :
      (if M l (.inl p) = true then markedCount M (.inl p) else 0) =
        (if M l (.inl p) = true ∧ word M (.inl p) = 0 then 1 else 0) := by
    rw [marked_inside_count M inside table]
    by_cases hon : M l (.inl p) = true <;>
      by_cases nz : word M (.inl p) = 0 <;> simp [hon, nz]
  have outer (p : Fin 92) :
      (if M l (.inr p) = true then markedCount M (.inr p) else 0) =
        (if M l (.inr p) = true ∧ word M (.inr p) ≠ 0 then 1 else 0) := by
    by_cases hon : M l (.inr p) = true
    · simp [hon, marked_count_on_outer_middle M b p (outside p) hon]
    · simp [hon]
  have sum := sum_marked_meets M b meets
  change (∑ p : Points, if M l p = true then markedCount M p else 0) = 3 at sum
  rw [Fintype.sum_sum_type] at sum
  simp only [inner, outer, ← card_filter] at sum
  have part := card_filter_add_card_filter_not (s := univ.filter fun p : Fin 19 => M l (.inl p) = true)
    (fun p => word M (.inl p) ≠ 0)
  simp only [filter_filter, ne_eq, not_not] at part
  rw [show (univ.filter fun p : Fin 19 => M l (.inl p) = true).card = 3 from three] at part
  let x := innerWeight M b
  let y := (univ.filter fun p : Fin 92 => M l (.inr p) = true ∧ word M (.inr p) ≠ 0).card
  let z := (univ.filter fun p : Fin 19 => M l (.inl p) = true ∧ word M (.inl p) = 0).card
  change z + y = 3 at sum
  change x + z = 3 at part
  rw [newWeight, split_card]
  change x + y = 2 * x
  omega

private def survivals (M : Matrix) (b : Fin 37) : Finset (Fin 19) :=
  univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true ∧ word M (.inl p) ≠ 0

private def otherSurvivors : Finset (Fin 19) := {12, 13, 14}

private def joinProfile (M : Matrix) (b : Fin 37) (p q : Fin 19) : Prop :=
  newWeight M (.inr (.inl b)) = 4 ∧ survivals M b = {p,q} ∧
    ∃! r : Fin 19, M (.inr (.inl b)) (.inl r) = true ∧ word M (.inl r) = 0

private theorem pair_join_is_middle (M : Matrix) (p q : Fin 19)
    (hp : p ∈ otherSurvivors) (hq : q ∈ otherSurvivors) (hne : p ≠ q)
    (table : ∀ p, support M (.inl p) = layout p)
    (one : ∀ c : Fin 68,
      (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1)
    (joins : ∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) :
    ∃ b : Fin 37, M (.inr (.inl b)) (.inl p) = true ∧
      M (.inr (.inl b)) (.inl q) = true := by
  obtain ⟨r, ⟨hrp, hrq⟩, _⟩ := joins (.inl p) (.inl q) (fun equal => hne (Sum.inl.inj equal))
  rcases r with a | r
  · have finite : ∀ p q : Fin 19, p ∈ otherSurvivors → q ∈ otherSurvivors → p ≠ q →
        ∀ a : Fin 6, ¬ (a ∈ layout p ∧ a ∈ layout q) := by decide
    change heavy M a (.inl p) = true at hrp
    change heavy M a (.inl q) = true at hrq
    rw [heavy_at_layout M table] at hrp hrq
    exact (finite p q hp hq hne a ⟨of_decide_eq_true hrp, of_decide_eq_true hrq⟩).elim
  · rcases r with b | c
    · exact ⟨b, hrp, hrq⟩
    · have subset : ({p,q} : Finset (Fin 19)) ⊆
          univ.filter (fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true) := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp [hrp, hrq]
      have tooMany := card_le_card subset
      rw [card_pair hne, one c] at tooMany
      omega

private theorem pair_join_has_four_points (M : Matrix) (p q : Fin 19)
    (hp : p ∈ otherSurvivors) (hq : q ∈ otherSurvivors) (hne : p ≠ q)
    (table : ∀ p, support M (.inl p) = layout p)
    (three : ∀ b : Fin 37,
      (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3)
    (one : ∀ c : Fin 68,
      (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1)
    (meets : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (joins : ∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true)
    (inside : ∀ p, middle M (.inl p) + 2 * (support M (.inl p)).card = 9)
    (outside : ∀ p, middle M (.inr p) + 2 * (support M (.inr p)).card = 4)
    (bound : ∀ l, newWeight M l ≤ 4) :
    ∃ b : Fin 37, joinProfile M b p q := by
  obtain ⟨b, hbp, hbq⟩ := pair_join_is_middle M p q hp hq hne table one joins
  have survive (t : Fin 19) (ht : t ∈ otherSurvivors) : word M (.inl t) ≠ 0 := by
    apply (new_inside M inside table t).mpr
    simp only [otherSurvivors, mem_insert, mem_singleton] at ht
    exact Or.inr ht
  have subset : ({p,q} : Finset (Fin 19)) ⊆ survivals M b := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, hbp, survive _ hp⟩
    · exact mem_filter.mpr ⟨mem_univ _, hbq, survive _ hq⟩
  have lower : 2 ≤ innerWeight M b := by
    have h := card_le_card subset
    rw [card_pair hne] at h
    exact h
  have double := middle_weight_count M b meets (three b) inside outside table
  have two : innerWeight M b = 2 := by
    have h := bound (.inr (.inl b))
    omega
  refine ⟨b, by omega, (eq_of_subset_of_card_le subset ?_).symm, ?_⟩
  · rw [card_pair hne]
    exact two.le
  let removed := univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true ∧ word M (.inl p) = 0
  have part := card_filter_add_card_filter_not
    (s := univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true)
    (fun p => word M (.inl p) ≠ 0)
  simp only [filter_filter, ne_eq, not_not, three] at part
  change innerWeight M b + removed.card = 3 at part
  have oneRemoved : removed.card = 1 := by omega
  obtain ⟨r, hr, uniq⟩ := card_eq_one_iff_existsUnique.mp oneRemoved
  exact ⟨r, (mem_filter.mp hr).2, fun t ht => uniq t (mem_filter.mpr ⟨mem_univ _, ht⟩)⟩

private def exteriorMeeting (M : Matrix) (l m : Rows) : Prop :=
  l ≠ m ∧ ∃ p, word M p = 0 ∧ M l p = true ∧ M m p = true

private def marked : Finset (Fin 6) := {0, 4, 5}

private theorem count_marked_filter (M : Matrix) (p : Points) :
    (marked.filter (fun a => heavy M a p = true)).card = markedCount M p := by
  have h0 : (0 : Fin 6) ∉ ({4, 5} : Finset (Fin 6)) := by decide
  have h4 : (4 : Fin 6) ∉ ({5} : Finset (Fin 6)) := by decide
  simp only [marked, card_filter, sum_insert h0, sum_insert h4, sum_singleton, markedCount, bit]
  omega

private theorem middle_removed_mark (M : Matrix) (b : Fin 37)
    (removed : ∃! r : Fin 19, M (.inr (.inl b)) (.inl r) = true ∧ word M (.inl r) = 0)
    (inside : ∀ p, middle M (.inl p) + 2 * (support M (.inl p)).card = 9)
    (outside : ∀ p, middle M (.inr p) + 2 * (support M (.inr p)).card = 4)
    (table : ∀ p, support M (.inl p) = layout p) :
    ∃! a : Fin 6, a ∈ marked ∧ exteriorMeeting M (.inl a) (.inr (.inl b)) := by
  obtain ⟨r, ⟨onr, zeror⟩, unique⟩ := removed
  have count1 := marked_inside_count M inside table r
  rw [zeror] at count1
  have exactly : (marked.filter (fun a => heavy M a (.inl r) = true)).card = 1 := by
    rw [count_marked_filter]
    simpa using count1
  obtain ⟨a, ha, only⟩ := card_eq_one_iff_existsUnique.mp exactly
  refine ⟨a, ⟨(mem_filter.mp ha).1, by simp, .inl r, zeror, (mem_filter.mp ha).2, onr⟩, ?_⟩
  rintro t ⟨ht, _, p, hzero, hmarked, hp⟩
  cases p with
  | inl p =>
    have eq := unique p ⟨hp, hzero⟩
    exact only t (mem_filter.mpr ⟨ht, eq ▸ hmarked⟩)
  | inr p =>
    have count0 := marked_count_on_outer_middle M b p (outside p) hp
    rw [hzero] at count0
    have hpos : 0 < (marked.filter (fun a => heavy M a (.inr p) = true)).card :=
      card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hmarked⟩⟩
    rw [count_marked_filter] at hpos
    simp at count0
    omega

private theorem no_exterior_of_common_survival (M : Matrix)
    (meets : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (b c : Fin 37) {p : Fin 19} (hb : p ∈ survivals M b) (hc : p ∈ survivals M c) :
    ¬ exteriorMeeting M (.inr (.inl b)) (.inr (.inl c)) := by
  rintro ⟨hne, q, hq, hqb, hqc⟩
  obtain ⟨_, _, unique⟩ := meets (.inr (.inl b)) (.inr (.inl c)) hne
  have hp := (mem_filter.mp hb).2
  have eq := (unique q ⟨hqb,hqc⟩).trans
    (unique (.inl p) ⟨hp.1, (mem_filter.mp hc).2.1⟩).symm
  exact hp.2 (eq ▸ hq)

theorem layout9_three_middle_joins (M : Matrix)
    (rows : ∀ l, (univ.filter fun p => M l p = true).card = 11)
    (cols : ∀ p, (univ.filter fun l => M l p = true).card = 11)
    (meets : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (joins : ∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true)
    (five : ∀ a, (univ.filter fun p : Fin 19 => heavy M a (.inl p) = true).card = 5)
    (three : ∀ b : Fin 37,
      (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3)
    (one : ∀ c : Fin 68,
      (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1)
    (inside : ∀ p, middle M (.inl p) + 2 * (support M (.inl p)).card = 9)
    (outside : ∀ p, middle M (.inr p) + 2 * (support M (.inr p)).card = 4)
    (table : ∀ p, support M (.inl p) = layout p) :
    ∃ b c d : Fin 37, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      joinProfile M b 12 13 ∧ joinProfile M c 12 14 ∧ joinProfile M d 13 14 ∧
      ¬ exteriorMeeting M (.inr (.inl b)) (.inr (.inl c)) ∧
      ¬ exteriorMeeting M (.inr (.inl b)) (.inr (.inl d)) ∧
      ¬ exteriorMeeting M (.inr (.inl c)) (.inr (.inl d)) := by
  let er : Fin 111 ≃ Rows := Fintype.equivOfCardEq (by simp [Rows])
  let ep : Fin 111 ≃ Points := Fintype.equivOfCardEq (by simp [Points])
  obtain ⟨S, profile, same⟩ := layout9_profile M rows cols meets joins five inside outside table er ep
  have bound (l : Rows) : newWeight M l ≤ 4 := by
    let r := er.symm l
    have h := (profile.shape r)
    have hn := profile.noSix r
    change 2 ∣ (S.filter fun p => M (er r) (ep p) = true).card ∧
      (S.filter fun p => M (er r) (ep p) = true).card ≤ 6 at h
    rw [line_card_from_profile M er ep S same r, show er r = l from er.apply_symm_apply l] at h hn
    omega
  have join (p q : Fin 19) (hp : p ∈ otherSurvivors) (hq : q ∈ otherSurvivors) (h : p ≠ q) :=
    pair_join_has_four_points M p q hp hq h table three one meets joins inside outside bound
  obtain ⟨b, hb⟩ := join 12 13 (by decide) (by decide) (by decide)
  obtain ⟨c, hc⟩ := join 12 14 (by decide) (by decide) (by decide)
  obtain ⟨d, hd⟩ := join 13 14 (by decide) (by decide) (by decide)
  refine ⟨b, c, d, ?_, ?_, ?_, hb, hc, hd, ?_, ?_, ?_⟩
  · intro eq
    exact (show ({12,13} : Finset (Fin 19)) ≠ {12,14} by decide)
      (hb.2.1.symm.trans (eq ▸ hc.2.1))
  · intro eq
    exact (show ({12,13} : Finset (Fin 19)) ≠ {13,14} by decide)
      (hb.2.1.symm.trans (eq ▸ hd.2.1))
  · intro eq
    exact (show ({12,14} : Finset (Fin 19)) ≠ {13,14} by decide)
      (hc.2.1.symm.trans (eq ▸ hd.2.1))
  · apply no_exterior_of_common_survival M meets b c (p := 12) <;>
      first | (rw [hb.2.1]; decide) | (rw [hc.2.1]; decide)
  · apply no_exterior_of_common_survival M meets b d (p := 13) <;>
      first | (rw [hb.2.1]; decide) | (rw [hd.2.1]; decide)
  · apply no_exterior_of_common_survival M meets c d (p := 14) <;>
      first | (rw [hc.2.1]; decide) | (rw [hd.2.1]; decide)

private def meetsOff {Point Line : Type} (M : Line → Point → Bool) (S : Finset Point)
    (l m : Line) : Prop :=
  l ≠ m ∧ ∃ p ∉ S, M l p = true ∧ M m p = true

open scoped Classical in
theorem exterior_degree_of_four_secants {Point Line : Type} [DecidableEq Point] [DecidableEq Line]
    (M : Line → Point → Bool) (F : Finset Line) (S : Finset Point)
    (eight : F.card = 8)
    (four : ∀ l ∈ F, (S.filter fun p => M l p = true).card = 4)
    (two : ∀ p ∈ S, (F.filter fun l => M l p = true).card = 2)
    (meets : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (l : Line) (hl : l ∈ F) :
    (F.filter fun m => meetsOff M S l m).card = 3 := by
  classical
  let P := S.filter fun p => M l p = true
  let A := F.erase l
  let N := A.filter fun m => ∃ p ∈ S, M l p = true ∧ M m p = true
  have only (p : Point) (hp : p ∈ P) : ∃! m, m ∈ A ∧ M m p = true := by
    have h := mem_filter.mp hp
    let through := F.filter fun m => M m p = true
    have hlp : l ∈ through := mem_filter.mpr ⟨hl,h.2⟩
    have card1 : (through.erase l).card = 1 := by
      rw [card_erase_of_mem hlp]
      exact congrArg (· - 1) (two p h.1)
    obtain ⟨m, hm, unique⟩ := card_eq_one_iff_existsUnique.mp card1
    obtain ⟨neq, hmem⟩ := mem_erase.mp hm
    refine ⟨m, ⟨mem_erase.mpr ⟨neq, (mem_filter.mp hmem).1⟩, (mem_filter.mp hmem).2⟩, ?_⟩
    intro t ht
    have ht' := mem_erase.mp ht.1
    exact unique t (mem_erase.mpr ⟨ht'.1, mem_filter.mpr ⟨ht'.2, ht.2⟩⟩)
  let mate (p : Point) (hp : p ∈ P) := Classical.choose (only p hp).exists
  have mateSpec (p : Point) (hp : p ∈ P) :
      mate p hp ∈ A ∧ M (mate p hp) p = true :=
    Classical.choose_spec (only p hp).exists
  have cardN : P.card = N.card := by
    refine card_bij mate (fun p hp => ?_) (fun p hp q hq eq => ?_) (fun b hb => ?_)
    · exact mem_filter.mpr ⟨(mateSpec p hp).1, p, (mem_filter.mp hp).1,
        (mem_filter.mp hp).2, (mateSpec p hp).2⟩
    · have hm := mateSpec p hp
      obtain ⟨_, _, unique⟩ := meets l (mate p hp) (fun e => (mem_erase.mp hm.1).1 e.symm)
      exact (unique p ⟨(mem_filter.mp hp).2, hm.2⟩).trans
        (unique q ⟨(mem_filter.mp hq).2, eq ▸ (mateSpec q hq).2⟩).symm
    · obtain ⟨hm, p, hp, onl, onb⟩ := mem_filter.mp hb
      have hp' : p ∈ P := mem_filter.mpr ⟨hp,onl⟩
      obtain ⟨v, _, unique⟩ := only p hp'
      exact ⟨p, hp', (unique _ (mateSpec p hp')).trans (unique b ⟨hm,onb⟩).symm⟩
  have partition := card_filter_add_card_filter_not
    (s := A) (fun m => ∃ p ∈ S, M l p = true ∧ M m p = true)
  have cardA : A.card = 7 := by
    change (F.erase l).card = 7
    rw [card_erase_of_mem hl, eight]
  have countN : N.card = 4 := cardN.symm.trans (four l hl)
  have eq : F.filter (fun m => meetsOff M S l m) =
      A.filter (fun m => ¬∃ p ∈ S, M l p = true ∧ M m p = true) := by
    ext m
    constructor
    · intro hm
      obtain ⟨mFin, hne, p, hp, onl, onm⟩ := mem_filter.mp hm
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm hne, mFin⟩, ?_⟩
      rintro ⟨q, hq, lq, mq⟩
      obtain ⟨_, _, unique⟩ := meets l m hne
      have h := (unique p ⟨onl,onm⟩).trans (unique q ⟨lq,mq⟩).symm
      exact hp (h.symm ▸ hq)
    · intro hm
      obtain ⟨hm, avoid⟩ := mem_filter.mp hm
      obtain ⟨hne, hmem⟩ := mem_erase.mp hm
      obtain ⟨p, hp, _⟩ := meets l m (Ne.symm hne)
      exact mem_filter.mpr ⟨hmem, Ne.symm hne, p, (fun h => avoid ⟨p,h,hp⟩), hp⟩
  change N.card + _ = A.card at partition
  rw [eq]
  omega

private def newSupport (M : Matrix) : Finset Points :=
  univ.filter fun p => word M p ≠ 0

private def fourSecants (M : Matrix) : Finset Rows :=
  univ.filter fun l => newWeight M l = 4

private theorem reindex_finset_card {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (s : Finset α) (t : Finset β) (same : ∀ a, a ∈ s ↔ e a ∈ t) :
    s.card = t.card := by
  have eq : s = univ.filter (fun a => e a ∈ t) := by
    ext a
    by_cases h : e a ∈ t
    · exact iff_of_true ((same a).mpr h) (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact iff_of_false (fun hs => h ((same a).mp hs)) (fun hs => h (mem_filter.mp hs).2)
  rw [eq, card_transport e (fun b => b ∈ t), filter_mem_eq_inter, univ_inter]

private theorem native_four_profile (M : Matrix) (er : Fin 111 ≃ Rows) (ep : Fin 111 ≃ Points)
    (S : Finset (Fin 111)) (profile : ZeroSixProfile (fun l p => M (er l) (ep p)) S)
    (same : ∀ p, p ∈ S ↔ word M (ep p) ≠ 0) :
    (fourSecants M).card = 8 ∧
      ∀ p ∈ newSupport M, ((fourSecants M).filter fun l => M l p = true).card = 2 := by
  let I (l p : Fin 111) := M (er l) (ep p)
  let L (k : ℕ) := OrderTenCaseShapes.linesWithIntersection I S k
  have weight (l : Fin 111) : (OrderTen.pointsOnLine I S l).card = newWeight M (er l) :=
    line_card_from_profile M er ep S same l
  have zero6 : (L 6).card = 0 := by
    rw [card_eq_zero]
    ext l
    simp only [L, OrderTenCaseShapes.linesWithIntersection, mem_filter, mem_univ, true_and]
    exact iff_of_false (profile.noSix l) (by simp)
  have size4 : (L 4).card = 8 := by
    have h : (L 4).card + 3 * (L 6).card = 8 := profile.counts.1
    omega
  constructor
  · have aligned (l : Fin 111) : l ∈ L 4 ↔ er l ∈ fourSecants M := by
      simp only [L, OrderTenCaseShapes.linesWithIntersection, fourSecants, mem_filter, mem_univ,
        true_and, weight]
    exact (reindex_finset_card er (L 4) (fourSecants M) aligned).symm.trans size4
  intro p hp
  let q := ep.symm p
  have hq : q ∈ S := (same q).mpr (by simpa only [q, Equiv.apply_symm_apply] using (mem_filter.mp hp).2)
  have zero : (OrderTenCaseShapes.supportDegree I S 6 q).card = 0 := by
    rw [card_eq_zero]
    ext l
    simp only [OrderTenCaseShapes.mem_supportDegree]
    exact iff_of_false (fun h => profile.noSix l h.1) (by simp)
  have d : (OrderTenCaseShapes.supportDegree I S 4 q).card = 2 := by
    have h := profile.degree q hq
    change (OrderTenCaseShapes.supportDegree I S 4 q).card +
      2 * (OrderTenCaseShapes.supportDegree I S 6 q).card = 2 at h
    omega
  refine (reindex_finset_card er (OrderTenCaseShapes.supportDegree I S 4 q) _ ?_).symm.trans d
  intro l
  simp only [OrderTenCaseShapes.mem_supportDegree, weight, I, q, Equiv.apply_symm_apply,
    mem_filter, fourSecants, mem_univ, true_and]

private theorem exteriorMeeting_symm (M : Matrix) {l m : Rows} :
    exteriorMeeting M l m → exteriorMeeting M m l := by
  rintro ⟨hne, p, hp, hl, hm⟩
  exact ⟨Ne.symm hne, p, hp, hm, hl⟩

open scoped Classical in
private theorem native_exterior_degree (M : Matrix)
    (eight : (fourSecants M).card = 8)
    (two : ∀ p ∈ newSupport M, ((fourSecants M).filter fun l => M l p = true).card = 2)
    (meets : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (l : Rows) (hl : l ∈ fourSecants M) :
    ((fourSecants M).filter fun r => exteriorMeeting M l r).card = 3 := by
  classical
  have rel (r : Rows) : exteriorMeeting M l r ↔ meetsOff M (newSupport M) l r := by
    simp only [exteriorMeeting, meetsOff, newSupport, mem_filter, mem_univ, true_and, ne_eq, not_not]
  simp only [rel]
  apply exterior_degree_of_four_secants M _ _ eight ?_ two meets l hl
  intro r hr
  simpa only [newSupport, newWeight, filter_filter, and_comm] using (mem_filter.mp hr).2

private theorem marked_four_triangle (M : Matrix)
    (rows : ∀ l, (univ.filter fun p => M l p = true).card = 11)
    (meets : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (five : ∀ a, (univ.filter fun p : Fin 19 => heavy M a (.inl p) = true).card = 5)
    (inside : ∀ p, middle M (.inl p) + 2 * (support M (.inl p)).card = 9)
    (outside : ∀ p, middle M (.inr p) + 2 * (support M (.inr p)).card = 4)
    (table : ∀ p, support M (.inl p) = layout p) :
    (∀ a ∈ marked, Sum.inl a ∈ fourSecants M) ∧
    ∀ a ∈ marked, ∀ b ∈ marked, a ≠ b → exteriorMeeting M (.inl a) (.inl b) := by
  obtain ⟨h0, h4, h5, d04, d05, d45⟩ := marked_bands M rows meets five inside outside table
  have markedCases : ∀ a : Fin 6, a ∈ marked → a = 0 ∨ a = 4 ∨ a = 5 := by decide
  have size (a : Fin 6) (ha : a ∈ marked) : (band M a).card = 4 := by
    rcases markedCases a ha with rfl | rfl | rfl
    · exact h0
    · exact h4
    · exact h5
  have disjoint (a b : Fin 6) (ha : a ∈ marked) (hb : b ∈ marked) (hne : a ≠ b) :
      Disjoint (band M a) (band M b) := by
    rcases markedCases a ha with rfl | rfl | rfl
    · rcases markedCases b hb with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact d04
      · exact d05
    · rcases markedCases b hb with rfl | rfl | rfl
      · exact d04.symm
      · exact (hne rfl).elim
      · exact d45
    · rcases markedCases b hb with rfl | rfl | rfl
      · exact d05.symm
      · exact d45.symm
      · exact (hne rfl).elim
  refine ⟨?_, ?_⟩
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, by simpa only [newWeight, band, heavy, and_comm] using size a ha⟩
  · intro a ha b hb hne
    have hr : (Sum.inl a : Rows) ≠ Sum.inl b := fun e => hne (Sum.inl.inj e)
    obtain ⟨p, ⟨onA, onB⟩, _⟩ := meets (.inl a) (.inl b) hr
    refine ⟨hr, p, ?_, onA, onB⟩
    by_contra h
    exact disjoint_left.mp (disjoint a b ha hb hne)
      (mem_filter.mpr ⟨mem_univ _, h, onA⟩) (mem_filter.mpr ⟨mem_univ _, h, onB⟩)

open scoped Classical in
private theorem marked_neighbor_unique (M : Matrix)
    (mark4 : ∀ a ∈ marked, Sum.inl a ∈ fourSecants M)
    (triangle : ∀ a ∈ marked, ∀ b ∈ marked, a ≠ b → exteriorMeeting M (.inl a) (.inl b))
    (degree : ∀ l ∈ fourSecants M, ((fourSecants M).filter fun r => exteriorMeeting M l r).card = 3)
    (a : Fin 6) (ha : a ∈ marked) (b c : Fin 37)
    (hb : Sum.inr (.inl b) ∈ fourSecants M) (hc : Sum.inr (.inl c) ∈ fourSecants M)
    (eb : exteriorMeeting M (.inl a) (.inr (.inl b)))
    (ec : exteriorMeeting M (.inl a) (.inr (.inl c))) : b = c := by
  classical
  by_contra ne
  let emb : Fin 6 ↪ Rows := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
  let A := (marked.erase a).map emb
  let B : Finset Rows := {.inr (.inl b), .inr (.inl c)}
  have disj : Disjoint A B := by
    rw [disjoint_left]
    intro r hrA hrB
    obtain ⟨s, _, rfl⟩ := mem_map.mp hrA
    change Sum.inl s ∈ B at hrB
    simp [B] at hrB
  have cardA : A.card = 2 := by
    change ((marked.erase a).map emb).card = 2
    rw [card_map, card_erase_of_mem ha, show marked.card = 3 by decide]
  have cardB : B.card = 2 := card_pair (fun e => ne (Sum.inl.inj (Sum.inr.inj e)))
  have sub : A ∪ B ⊆ (fourSecants M).filter (fun r => exteriorMeeting M (.inl a) r) := by
    intro r hr
    rcases mem_union.mp hr with h | h
    · obtain ⟨s, hs, rfl⟩ := mem_map.mp h
      obtain ⟨hne, hs'⟩ := mem_erase.mp hs
      exact mem_filter.mpr ⟨mark4 s hs', triangle a ha s hs' hne.symm⟩
    · simp only [B, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact mem_filter.mpr ⟨hb, eb⟩
      · exact mem_filter.mpr ⟨hc, ec⟩
  have h := card_le_card sub
  rw [card_union_of_disjoint disj, cardA, cardB, degree _ (mark4 a ha)] at h
  omega

private theorem order_from_six {α : Type} [DecidableEq α] (F : Finset α) (eight : F.card = 8)
    (named : List α) (len : named.length = 6) (nodup : named.Nodup)
    (subset : ∀ a ∈ named, a ∈ F) :
    ∃ e : Fin 8 ≃ ↥F, ∀ i : Fin 8, ∀ hi : i.val < 6, (e i).val = named[i.val]'(by omega) := by
  classical
  have included : named.toFinset ⊆ F := by
    intro s hs
    exact subset s (List.mem_toFinset.mp hs)
  have residue : (F \ named.toFinset).card = 2 := by
    rw [card_sdiff_of_subset included, eight, List.toFinset_card_of_nodup nodup, len]
  obtain ⟨u, v, ne, rem⟩ := card_eq_two.mp residue
  have hu := mem_sdiff.mp (show u ∈ F \ named.toFinset by rw [rem]; simp)
  have hv := mem_sdiff.mp (show v ∈ F \ named.toFinset by rw [rem]; simp)
  let labels := named ++ [u,v]
  have labelLen : labels.length = 8 := by simp [labels, len]
  have labelNodup : labels.Nodup := by
    refine nodup.append (by simp [ne]) ?_
    rw [List.disjoint_left]
    intro x hx hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hu.2 (List.mem_toFinset.mpr hx)
    · exact hv.2 (List.mem_toFinset.mpr hx)
  have labelSub (s : α) (hs : s ∈ labels) : s ∈ F := by
    simp only [labels, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with hit | rfl | rfl
    · exact subset s hit
    · exact hu.1
    · exact hv.1
  let f (i : Fin 8) : ↥F := ⟨labels[i.val]'(by rw [labelLen]; exact i.isLt),
    labelSub _ (List.getElem_mem _)⟩
  have inj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact labelNodup.getElem_inj_iff.mp (congrArg Subtype.val h)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by rw [Fintype.card_fin, Fintype.card_coe, eight]⟩)
  refine ⟨e, fun i hi => ?_⟩
  exact List.getElem_append_left (show i.val < named.length by omega)

private theorem no_three_marked (M : Matrix) (p : Points)
    (inside : ∀ p, middle M (.inl p) + 2 * (support M (.inl p)).card = 9)
    (outside : ∀ p, middle M (.inr p) + 2 * (support M (.inr p)).card = 4)
    (table : ∀ p, support M (.inl p) = layout p) :
    ¬ (heavy M 0 p = true ∧ heavy M 4 p = true ∧ heavy M 5 p = true) := by
  cases p with
  | inr q => exact triple_free M q (outside q)
  | inl p =>
    rintro ⟨h0,h4,h5⟩
    have count := marked_inside_count M inside table p
    simp [markedCount, bit, h0, h4, h5] at count
    split at count <;> omega

theorem layout9_sparse_case5 (M : Matrix)
    (rows : ∀ l, (univ.filter fun p => M l p = true).card = 11)
    (cols : ∀ p, (univ.filter fun l => M l p = true).card = 11)
    (meets : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (joins : ∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true)
    (five : ∀ a, (univ.filter fun p : Fin 19 => heavy M a (.inl p) = true).card = 5)
    (three : ∀ b : Fin 37,
      (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3)
    (one : ∀ c : Fin 68,
      (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1)
    (inside : ∀ p, middle M (.inl p) + 2 * (support M (.inl p)).card = 9)
    (outside : ∀ p, middle M (.inr p) + 2 * (support M (.inr p)).card = 4)
    (table : ∀ p, support M (.inl p) = layout p) :
    ∃ order : Fin 8 ≃ ↥(fourSecants M),
      (∀ a b : Fin 8, a < b →
        (exteriorMeeting M (order a).val (order b).val ↔
          (0x2e69807 : ℕ).testBit (a.val * (15-a.val) / 2 + b.val - a.val - 1) = true)) ∧
      ∀ p : Points, word M p = 0 → ((fourSecants M).filter fun l => M l p = true).card ≤ 2 := by
  classical
  let F := fourSecants M
  let er : Fin 111 ≃ Rows := Fintype.equivOfCardEq (by simp [Rows])
  let ep : Fin 111 ≃ Points := Fintype.equivOfCardEq (by simp [Points])
  obtain ⟨S, profile, supportEq⟩ := layout9_profile M rows cols meets joins five inside outside table er ep
  obtain ⟨eight, two⟩ := native_four_profile M er ep S profile supportEq
  have degree := native_exterior_degree M eight two meets
  obtain ⟨mark4, triangle⟩ := marked_four_triangle M rows meets five inside outside table
  obtain ⟨b, c, d, bc, bd, cd, qb, qc, qd, nbc, nbd, ncd⟩ :=
    layout9_three_middle_joins M rows cols meets joins five three one inside outside table
  have hb : (Sum.inr (.inl b) : Rows) ∈ F := mem_filter.mpr ⟨mem_univ _, qb.1⟩
  have hc : (Sum.inr (.inl c) : Rows) ∈ F := mem_filter.mpr ⟨mem_univ _, qc.1⟩
  have hd : (Sum.inr (.inl d) : Rows) ∈ F := mem_filter.mpr ⟨mem_univ _, qd.1⟩
  obtain ⟨a0, ⟨ma0, on0⟩, _⟩ := middle_removed_mark M b qb.2.2 inside outside table
  obtain ⟨a1, ⟨ma1, on1⟩, _⟩ := middle_removed_mark M c qc.2.2 inside outside table
  obtain ⟨a2, ⟨ma2, on2⟩, _⟩ := middle_removed_mark M d qd.2.2 inside outside table
  have ne01 : a0 ≠ a1 := fun eq =>
    bc (marked_neighbor_unique M mark4 triangle degree a0 ma0 b c hb hc on0 (eq ▸ on1))
  have ne02 : a0 ≠ a2 := fun eq =>
    bd (marked_neighbor_unique M mark4 triangle degree a0 ma0 b d hb hd on0 (eq ▸ on2))
  have ne12 : a1 ≠ a2 := fun eq =>
    cd (marked_neighbor_unique M mark4 triangle degree a1 ma1 c d hc hd on1 (eq ▸ on2))
  let named : List Rows := [.inl a0, .inl a1, .inl a2, .inr (.inl b), .inr (.inl c), .inr (.inl d)]
  have distinct : named.Nodup := by
    simp [named, List.nodup_cons, ne01, ne02, ne12, bc, bd, cd]
  have within (l : Rows) (hl : l ∈ named) : l ∈ F := by
    simp only [named, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mark4 _ ma0
    · exact mark4 _ ma1
    · exact mark4 _ ma2
    · exact hb
    · exact hc
    · exact hd
  obtain ⟨e, fixed⟩ := order_from_six F eight named rfl distinct within
  have e0 : (e 0).val = Sum.inl a0 := fixed 0 (by decide)
  have e1 : (e 1).val = Sum.inl a1 := fixed 1 (by decide)
  have e2 : (e 2).val = Sum.inl a2 := fixed 2 (by decide)
  have e3 : (e 3).val = Sum.inr (.inl b) := fixed 3 (by decide)
  have e4 : (e 4).val = Sum.inr (.inl c) := fixed 4 (by decide)
  have e5 : (e 5).val = Sum.inr (.inl d) := fixed 5 (by decide)
  let G (i j : Fin 8) := exteriorMeeting M (e i).val (e j).val
  have graphDegree (i : Fin 8) : (univ.filter (G i)).card = 3 := by
    have h := degree (e i).val (e i).prop
    refine Eq.trans ?_ h
    refine card_bij (fun j _ => (e j).val) (fun j hj => ?_) (fun x _ y _ eq => ?_) (fun l hl => ?_)
    · exact mem_filter.mpr ⟨(e j).prop, (mem_filter.mp hj).2⟩
    · exact e.injective (Subtype.ext eq)
    · let l' : ↥F := ⟨l, (mem_filter.mp hl).1⟩
      refine ⟨e.symm l', mem_filter.mpr ⟨mem_univ _, ?_⟩, congrArg Subtype.val (e.apply_symm_apply l')⟩
      simpa only [G, Equiv.apply_symm_apply] using (mem_filter.mp hl).2
  have graphTriangle : G 0 1 ∧ G 0 2 ∧ G 1 2 := by
    simpa only [G, e0, e1, e2] using
      And.intro (triangle a0 ma0 a1 ma1 ne01)
        (And.intro (triangle a0 ma0 a2 ma2 ne02) (triangle a1 ma1 a2 ma2 ne12))
  have graphMatching : G 0 3 ∧ G 1 4 ∧ G 2 5 := by
    simpa only [G, e0, e1, e2, e3, e4, e5] using And.intro on0 (And.intro on1 on2)
  have independent : ¬ G 3 4 ∧ ¬ G 3 5 ∧ ¬ G 4 5 := by
    simpa only [G, e3, e4, e5] using And.intro nbc (And.intro nbd ncd)
  let _ : DecidableRel G := fun i j => Classical.propDecidable (G i j)
  have recognized := Weight16Case5Graph.recognize G (fun yes => exteriorMeeting_symm M yes)
    (fun i yes => yes.1 rfl) graphDegree graphTriangle graphMatching independent
  refine ⟨Weight16Case5Graph.canonicalOrder.trans e, ?_, ?_⟩
  · intro a b h
    exact (recognized _ _).trans (Weight16Case5Graph.canonical_mask a b h)
  intro p zero
  by_contra large
  obtain ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩ := two_lt_card_iff.mp (Nat.lt_of_not_ge large)
  let lift (l : Rows) (hl : l ∈ F.filter (fun l => M l p = true)) : Fin 8 :=
    e.symm ⟨l, (mem_filter.mp hl).1⟩
  have lab (l : Rows) (hl : l ∈ F.filter (fun l => M l p = true)) :
      (e (lift l hl)).val = l := congrArg Subtype.val (e.apply_symm_apply _)
  have edge (l m : Rows) (hl : l ∈ F.filter (fun l => M l p = true))
      (hm : m ∈ F.filter (fun l => M l p = true)) (hne : l ≠ m) :
      Weight16Case5Graph.adjacent (lift l hl) (lift m hm) := by
    apply (recognized _ _).mp
    change exteriorMeeting M (e (lift l hl)).val (e (lift m hm)).val
    rw [lab l hl, lab m hm]
    exact ⟨hne, p, zero, (mem_filter.mp hl).2, (mem_filter.mp hm).2⟩
  obtain ⟨mx, my, mz⟩ := Weight16Case5Graph.triangle_in_marked _ _ _
    (edge x y hx hy xy) (edge x z hx hz xz) (edge y z hy hz yz)
  have isMarked (i : Fin 8) (hi : i.val < 3) : ∃ a ∈ marked, (e i).val = Sum.inl a := by
    have cases : ∀ i : Fin 8, i.val < 3 → i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases cases i hi with rfl | rfl | rfl
    · exact ⟨a0,ma0,e0⟩
    · exact ⟨a1,ma1,e1⟩
    · exact ⟨a2,ma2,e2⟩
  obtain ⟨j, hj, ej⟩ := isMarked _ mx
  obtain ⟨k, hk, ek⟩ := isMarked _ my
  obtain ⟨l, hl, el⟩ := isMarked _ mz
  rw [lab x hx] at ej
  rw [lab y hy] at ek
  rw [lab z hz] at el
  have jk : j ≠ k := fun h => xy (ej.trans (h ▸ ek.symm))
  have jl : j ≠ l := fun h => xz (ej.trans (h ▸ el.symm))
  have kl : k ≠ l := fun h => yz (ek.trans (h ▸ el.symm))
  have all : ({j,k,l} : Finset (Fin 6)) = marked := by
    apply eq_of_subset_of_card_le
    · intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> assumption
    · rw [show marked.card = 3 by decide, card_insert_of_notMem (by simp [jk, jl]), card_pair kl]
  have incident (a : Fin 6) (ha : a ∈ marked) : heavy M a p = true := by
    rw [← all] at ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · simpa only [heavy, ej] using (mem_filter.mp hx).2
    · simpa only [heavy, ek] using (mem_filter.mp hy).2
    · simpa only [heavy, el] using (mem_filter.mp hz).2
  exact no_three_marked M p inside outside table
    ⟨incident 0 (by decide), incident 4 (by decide), incident 5 (by decide)⟩

private abbrev RowPair := {q : Fin 8 × Fin 8 // q.1 < q.2}
private abbrev Case5Point := (RowPair ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51

private def pairBit (q : RowPair) : Bool :=
  let a := q.val.1.val
  let b := q.val.2.val
  (0x2e69807 : ℕ).testBit (a * (15-a) / 2 + b - a - 1)


end Weight19Layout9

-- Case 5 (exterior graph 0x2e69807) where the exterior crossing of 4-secants 0 and 1
-- is collinear with the support crossings of (2, 3) and (4, 7).
def H1 : Prop :=
  ¬ ∃ (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)) (order : Fin 8 ↪ Fin 111),
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) ∧
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) ∧
    S.card = 16 ∧
    (∀ l, (S.filter fun p => incidence l p = true).card ∈ ({0, 2, 4} : Finset ℕ)) ∧
    (∀ a, (S.filter fun p => incidence (order a) p = true).card = 4) ∧
    (∀ a b : Fin 8, a < b →
      ((∃ p, p ∉ S ∧ incidence (order a) p = true ∧ incidence (order b) p = true) ↔
        (0x2e69807 : ℕ).testBit (a.val * (15 - a.val) / 2 + b.val - a.val - 1) = true)) ∧
    (∀ p, p ∉ S → (Finset.univ.filter fun a : Fin 8 => incidence (order a) p = true).card ≤ 2) ∧
    (∃ x p₁ p₂ l,
      incidence (order 0) x = true ∧ incidence (order 1) x = true ∧
      incidence (order 2) p₁ = true ∧ incidence (order 3) p₁ = true ∧
      incidence (order 4) p₂ = true ∧ incidence (order 7) p₂ = true ∧
      incidence l x = true ∧ incidence l p₁ = true ∧ incidence l p₂ = true)

-- Case 5 (exterior graph 0x2e69807) where the exterior crossing of 4-secants 0 and 1
-- is not collinear with the support crossings of (2, 3) and (4, 7).
def H2 : Prop :=
  ¬ ∃ (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)) (order : Fin 8 ↪ Fin 111),
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) ∧
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) ∧
    S.card = 16 ∧
    (∀ l, (S.filter fun p => incidence l p = true).card ∈ ({0, 2, 4} : Finset ℕ)) ∧
    (∀ a, (S.filter fun p => incidence (order a) p = true).card = 4) ∧
    (∀ a b : Fin 8, a < b →
      ((∃ p, p ∉ S ∧ incidence (order a) p = true ∧ incidence (order b) p = true) ↔
        (0x2e69807 : ℕ).testBit (a.val * (15 - a.val) / 2 + b.val - a.val - 1) = true)) ∧
    (∀ p, p ∉ S → (Finset.univ.filter fun a : Fin 8 => incidence (order a) p = true).card ≤ 2) ∧
    (¬ ∃ x p₁ p₂ l,
      incidence (order 0) x = true ∧ incidence (order 1) x = true ∧
      incidence (order 2) p₁ = true ∧ incidence (order 3) p₁ = true ∧
      incidence (order 4) p₂ = true ∧ incidence (order 7) p₂ = true ∧
      incidence l x = true ∧ incidence l p₁ = true ∧ incidence l p₂ = true)

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 i lo hi
  have i9 : i = 9 := Fin.ext (by omega)
  subst i
  rintro ⟨M, valid, table⟩
  rcases valid with ⟨rows, cols, meets, joins, five, three, one, inside, outside⟩
  let er : Fin 111 ≃ (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) := Fintype.equivOfCardEq (by decide)
  let ep : Fin 111 ≃ (Fin 19 ⊕ Fin 92) := Fintype.equivOfCardEq (by decide)
  let incidence (l p : Fin 111) : Bool := M (er l) (ep p)
  obtain ⟨S, profile, supportEq⟩ :=
    Weight19Layout9.layout9_profile M rows cols meets joins five inside outside table er ep
  obtain ⟨order0, graphEq, sparse⟩ :=
    Weight19Layout9.layout9_sparse_case5 M rows cols meets joins five three one inside outside table
  let order : Fin 8 ↪ Fin 111 :=
    ⟨fun a => er.symm (order0 a).val, fun a b hab => order0.injective (Subtype.ext (er.symm.injective hab))⟩
  have hOrder (a : Fin 8) : er (order a) = (order0 a).val := er.apply_symm_apply (order0 a).val
  have hInc (a : Fin 8) (p : Fin 111) : incidence (order a) p = M (order0 a).val (ep p) := by
    simp only [incidence, hOrder]
  have hShape : ∀ l, (S.filter fun p => incidence l p = true).card ∈ ({0, 2, 4} : Finset ℕ) := by
    intro l
    let k := (S.filter fun p => incidence l p = true).card
    have hs : 2 ∣ k ∧ k ≤ 6 := profile.shape l
    have hns : k ≠ 6 := profile.noSix l
    rcases hs.1 with ⟨m, hm⟩
    have hle : k ≤ 6 := hs.2
    have hcases : k = 0 ∨ k = 2 ∨ k = 4 := by omega
    rcases hcases with h | h | h <;> simp [k, h]
  have hFour : ∀ a, (S.filter fun p => incidence (order a) p = true).card = 4 := by
    intro a
    have hmem := (Finset.mem_filter.mp (order0 a).property).2
    have hfilt : (S.filter fun p => incidence (order a) p = true).card =
        (Finset.univ.filter fun p => M (order0 a).val p = true ∧ Weight19Layout9.word M p ≠ 0).card := by
      refine Finset.card_bij (fun p _ => ep p) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hinc⟩
        rw [hInc] at hinc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc, (supportEq p).mp hpS⟩
      · intro p₁ _ p₂ _ h
        exact ep.injective h
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨_, hqM, hqW⟩
        refine ⟨ep.symm q, Finset.mem_filter.mpr ⟨(supportEq (ep.symm q)).mpr ?_, ?_⟩,
          ep.apply_symm_apply q⟩
        · rw [ep.apply_symm_apply]; exact hqW
        · rw [hInc, ep.apply_symm_apply]; exact hqM
    exact hfilt.trans hmem
  have hGraph : ∀ a b : Fin 8, a < b →
      ((∃ p, p ∉ S ∧ incidence (order a) p = true ∧ incidence (order b) p = true) ↔
        (0x2e69807 : ℕ).testBit (a.val * (15 - a.val) / 2 + b.val - a.val - 1) = true) := by
    intro a b hab
    rw [← graphEq a b hab]
    have hne : (order0 a).val ≠ (order0 b).val :=
      fun h => ne_of_lt hab (order0.injective (Subtype.ext h))
    constructor
    · rintro ⟨p, hpS, ha, hb⟩
      rw [hInc] at ha hb
      refine ⟨hne, ep p, ?_, ha, hb⟩
      exact not_not.mp fun hneW => hpS ((supportEq p).mpr hneW)
    · rintro ⟨_, q, hq0, ha, hb⟩
      refine ⟨ep.symm q, ?_, ?_, ?_⟩
      · intro hmem
        have hqW := (supportEq (ep.symm q)).mp hmem
        rw [ep.apply_symm_apply] at hqW
        exact hqW hq0
      · rw [hInc, ep.apply_symm_apply]; exact ha
      · rw [hInc, ep.apply_symm_apply]; exact hb
  have hSparse : ∀ p, p ∉ S → (Finset.univ.filter fun a : Fin 8 => incidence (order a) p = true).card ≤ 2 := by
    intro p hpS
    have hw0 : Weight19Layout9.word M (ep p) = 0 :=
      not_not.mp fun hne => hpS ((supportEq p).mpr hne)
    have hle := sparse (ep p) hw0
    have hcard : (Finset.univ.filter fun a : Fin 8 => incidence (order a) p = true).card =
        ((Weight19Layout9.fourSecants M).filter fun l => M l (ep p) = true).card := by
      refine Finset.card_bij (fun a _ => (order0 a).val) ?_ ?_ ?_
      · intro a ha
        have hinc := (Finset.mem_filter.mp ha).2
        rw [hInc] at hinc
        exact Finset.mem_filter.mpr ⟨(order0 a).property, hinc⟩
      · intro a₁ _ a₂ _ h
        exact order0.injective (Subtype.ext h)
      · intro l hl
        rcases Finset.mem_filter.mp hl with ⟨hlF, hlM⟩
        refine ⟨order0.symm ⟨l, hlF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [hInc, congrArg Subtype.val (order0.apply_symm_apply ⟨l, hlF⟩)]
          exact hlM
        · exact congrArg Subtype.val (order0.apply_symm_apply ⟨l, hlF⟩)
    exact hcard.le.trans hle
  by_cases hcol : ∃ x p₁ p₂ l,
      incidence (order 0) x = true ∧ incidence (order 1) x = true ∧
      incidence (order 2) p₁ = true ∧ incidence (order 3) p₁ = true ∧
      incidence (order 4) p₂ = true ∧ incidence (order 7) p₂ = true ∧
      incidence l x = true ∧ incidence l p₁ = true ∧ incidence l p₂ = true
  · exact h1 ⟨incidence, S, order, profile.rowSizes, profile.colSizes, profile.rowPairs, profile.colPairs,
      profile.size, hShape, hFour, hGraph, hSparse, hcol⟩
  · exact h2 ⟨incidence, S, order, profile.rowSizes, profile.colSizes, profile.rowPairs, profile.colPairs,
      profile.size, hShape, hFour, hGraph, hSparse, hcol⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R2
