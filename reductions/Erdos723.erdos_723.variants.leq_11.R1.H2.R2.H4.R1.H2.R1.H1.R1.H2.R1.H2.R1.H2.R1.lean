import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Reduction `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1` of step `Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2`.
Splits the six 11-edge `A <= 2` pair-only weight-19 layouts by eliminating the two
`K_3`-missing layouts (`pats[1]` and `pats[4]`) via the zero-6-secant weight-16 shortcut
(`H1`), isolating `pats[0]` (`H2`), `pats[2]` (`H3`), and `pats[3]`/`pats[5]` (`H4`).
-/
-- Credit: @denstu473 (with weight-16 profile lemmas adapted from @avivorly)

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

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

namespace DisjointThreeWeight16

open Finset
open scoped Matrix

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Mat := Rows → Points → Bool

private def bit (b : Bool) : ℕ := if b then 1 else 0

private def coeff (a₀ a₁ a₂ : Fin 6) : Rows → ZMod 2
  | .inl a => if a = a₀ ∨ a = a₁ ∨ a = a₂ then 1 else 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

private def word (a₀ a₁ a₂ : Fin 6) (M : Mat) (p : Points) : ZMod 2 :=
  ∑ l, coeff a₀ a₁ a₂ l * (bit (M l p) : ZMod 2)

private def middle (M : Mat) (p : Points) : ℕ :=
  (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card

private def support (M : Mat) (p : Points) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) p = true

private theorem word_eq (a₀ a₁ a₂ : Fin 6) (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h12 : a₁ ≠ a₂)
    (M : Mat) (p : Points) :
    word a₀ a₁ a₂ M p = (middle M p : ZMod 2) +
      (bit (M (.inl a₀) p) : ZMod 2) + (bit (M (.inl a₁) p) : ZMod 2) +
      (bit (M (.inl a₂) p) : ZMod 2) := by
  unfold word
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hs : (∑ a : Fin 6, coeff a₀ a₁ a₂ (.inl a) * (bit (M (.inl a) p) : ZMod 2)) =
      (bit (M (.inl a₀) p) : ZMod 2) + (bit (M (.inl a₁) p) : ZMod 2) +
      (bit (M (.inl a₂) p) : ZMod 2) := by
    have hfilt : (∑ a : Fin 6, coeff a₀ a₁ a₂ (.inl a) * (bit (M (.inl a) p) : ZMod 2)) =
        ∑ a ∈ ({a₀, a₁, a₂} : Finset (Fin 6)), (bit (M (.inl a) p) : ZMod 2) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({a₀, a₁, a₂} : Finset (Fin 6)))]
      · apply Finset.sum_congr rfl
        intro a ha
        simp only [mem_insert, mem_singleton] at ha
        simp [coeff, ha]
      · intro a _ ha
        simp only [mem_insert, mem_singleton, not_or] at ha
        simp [coeff, ha.1, ha.2.1, ha.2.2]
    rw [hfilt, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ring
    · simp [h12]
    · simp [h01, h02]
  have hm : (∑ b : Fin 37, (bit (M (.inr (.inl b)) p) : ZMod 2)) = (middle M p : ZMod 2) := by
    simp only [middle, card_filter, bit, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hs]
  simp only [coeff, one_mul, zero_mul, sum_const_zero, add_zero, hm]
  ring

private theorem cast_middle (M : Mat) (p : Points) (n : ℕ) (h : middle M p + 2 * (support M p).card = n) :
    (middle M p : ZMod 2) = (n : ZMod 2) := by
  have hc := congrArg (fun k : ℕ => (k : ZMod 2)) h
  push_cast at hc
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, add_zero] at hc
  exact hc

private theorem split_card (p : Points → Prop) [DecidablePred p] :
    (univ.filter p).card =
      (univ.filter fun x : Fin 19 => p (.inl x)).card +
      (univ.filter fun y : Fin 92 => p (.inr y)).card := by
  simp only [card_filter, Fintype.sum_sum_type]

private theorem meet_exterior (M : Mat) (a b : Fin 6) (hab : a ≠ b)
    (meets : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (hdisj : ∀ p : Fin 19, ¬ (M (.inl a) (.inl p) = true ∧ M (.inl b) (.inl p) = true)) :
    (univ.filter fun q : Fin 92 => M (.inl a) (.inr q) = true ∧ M (.inl b) (.inr q) = true).card = 1 := by
  obtain ⟨p, hp, hu⟩ := meets (.inl a) (.inl b) (by simpa using hab)
  rcases p with x | q
  · exact (hdisj x hp).elim
  · have hset : (univ.filter fun r : Fin 92 => M (.inl a) (.inr r) = true ∧ M (.inl b) (.inr r) = true) = {q} := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hr => Sum.inr.inj (hu (.inr r) hr), fun hr => hr ▸ hp⟩
    rw [hset, card_singleton]

private theorem triple_free (M : Mat) (q : Fin 92) (a₀ a₁ a₂ : Fin 6)
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h12 : a₁ ≠ a₂)
    (outside : middle M (.inr q) + 2 * (support M (.inr q)).card = 4) :
    ¬ (M (.inl a₀) (.inr q) = true ∧ M (.inl a₁) (.inr q) = true ∧ M (.inl a₂) (.inr q) = true) := by
  rintro ⟨h0, h1, h2⟩
  have hsub : ({a₀, a₁, a₂} : Finset (Fin 6)) ⊆ support M (.inr q) := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    simp only [support, mem_filter, mem_univ, true_and]
    rcases ha with rfl | rfl | rfl <;> assumption
  have h3 : ({a₀, a₁, a₂} : Finset (Fin 6)).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [h12]
    · simp [h01, h02]
  have hle : 3 ≤ (support M (.inr q)).card := h3 ▸ card_le_card hsub
  omega

private theorem parity_count (x y z : Bool) (h : ¬ (x = true ∧ y = true ∧ z = true)) :
    bit x + bit y + bit z =
      bit (decide ((bit x : ZMod 2) + (bit y : ZMod 2) + (bit z : ZMod 2) ≠ 0)) +
      2 * (bit (x && y) + bit (x && z) + bit (y && z)) := by
  cases x <;> cases y <;> cases z <;> simp [bit] at h ⊢ <;> decide

private theorem weight_word (a₀ a₁ a₂ : Fin 6) (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h12 : a₁ ≠ a₂)
    (M : Mat)
    (rows : ∀ l, (univ.filter fun p => M l p = true).card = 11)
    (meets : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (five : ∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5)
    (inside : ∀ p : Fin 19, middle M (.inl p) + 2 * (support M (.inl p)).card = 9)
    (outside : ∀ q : Fin 92, middle M (.inr q) + 2 * (support M (.inr q)).card = 4)
    (d01 : ∀ p : Fin 19, ¬ (M (.inl a₀) (.inl p) = true ∧ M (.inl a₁) (.inl p) = true))
    (d02 : ∀ p : Fin 19, ¬ (M (.inl a₀) (.inl p) = true ∧ M (.inl a₂) (.inl p) = true))
    (d12 : ∀ p : Fin 19, ¬ (M (.inl a₁) (.inl p) = true ∧ M (.inl a₂) (.inl p) = true)) :
    (univ.filter fun p => word a₀ a₁ a₂ M p ≠ 0).card = 16 := by
  have inWeight : (univ.filter fun p : Fin 19 => word a₀ a₁ a₂ M (.inl p) ≠ 0).card = 4 := by
    have hpt (p : Fin 19) :
        bit (decide (word a₀ a₁ a₂ M (.inl p) ≠ 0)) +
        bit (M (.inl a₀) (.inl p)) + bit (M (.inl a₁) (.inl p)) + bit (M (.inl a₂) (.inl p)) = 1 := by
      have hm := cast_middle M (.inl p) 9 (inside p)
      rw [word_eq a₀ a₁ a₂ h01 h02 h12, hm]
      have h01p := d01 p; have h02p := d02 p; have h12p := d12 p
      cases h0 : M (.inl a₀) (.inl p) <;> cases h1 : M (.inl a₁) (.inl p) <;>
        cases h2 : M (.inl a₂) (.inl p) <;> simp [h0, h1, h2] at h01p h02p h12p ⊢ <;> decide
    have hsum := Finset.sum_congr (s₁ := (univ : Finset (Fin 19))) rfl (fun p _ => hpt p)
    simp only [Finset.sum_add_distrib, Finset.sum_const, card_fin, smul_eq_mul, mul_one,
      bit, ← Finset.card_filter, decide_eq_true_eq, five] at hsum
    omega
  have outWeight : (univ.filter fun q : Fin 92 => word a₀ a₁ a₂ M (.inr q) ≠ 0).card = 12 := by
    have six (a : Fin 6) : (univ.filter fun q : Fin 92 => M (.inl a) (.inr q) = true).card = 6 := by
      have h := rows (.inl a)
      rw [split_card, five a] at h
      omega
    have h01e := meet_exterior M a₀ a₁ h01 meets d01
    have h02e := meet_exterior M a₀ a₂ h02 meets d02
    have h12e := meet_exterior M a₁ a₂ h12 meets d12
    have hpt (q : Fin 92) :
        bit (M (.inl a₀) (.inr q)) + bit (M (.inl a₁) (.inr q)) + bit (M (.inl a₂) (.inr q)) =
          bit (decide (word a₀ a₁ a₂ M (.inr q) ≠ 0)) +
          2 * (bit (M (.inl a₀) (.inr q) && M (.inl a₁) (.inr q)) +
               bit (M (.inl a₀) (.inr q) && M (.inl a₂) (.inr q)) +
               bit (M (.inl a₁) (.inr q) && M (.inl a₂) (.inr q))) := by
      have h4 : ((4 : ℕ) : ZMod 2) = 0 := by decide
      rw [word_eq a₀ a₁ a₂ h01 h02 h12, cast_middle M (.inr q) 4 (outside q), h4, zero_add]
      exact parity_count (M (.inl a₀) (.inr q)) (M (.inl a₁) (.inr q))
        (M (.inl a₂) (.inr q)) (triple_free M q a₀ a₁ a₂ h01 h02 h12 (outside q))
    have hsum := Finset.sum_congr (s₁ := (univ : Finset (Fin 92))) rfl (fun q _ => hpt q)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, bit, ← Finset.card_filter,
      decide_eq_true_eq, Bool.and_eq_true, six, h01e, h02e, h12e] at hsum
    omega
  rw [split_card, inWeight, outWeight]

private theorem marked_point (x y z : Bool) (hx : x = true)
    (h : ¬ (x = true ∧ y = true ∧ z = true)) :
    ((bit x : ZMod 2) + (bit y : ZMod 2) + (bit z : ZMod 2) ≠ 0) ↔ y = false ∧ z = false := by
  subst x
  cases y <;> cases z <;> simp [bit] at h ⊢ <;> decide

private theorem marked_bands (a₀ a₁ a₂ : Fin 6) (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h12 : a₁ ≠ a₂)
    (M : Mat)
    (rows : ∀ l, (univ.filter fun p => M l p = true).card = 11)
    (meets : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (five : ∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5)
    (inside : ∀ p : Fin 19, middle M (.inl p) + 2 * (support M (.inl p)).card = 9)
    (outside : ∀ q : Fin 92, middle M (.inr q) + 2 * (support M (.inr q)).card = 4)
    (d01 : ∀ p : Fin 19, ¬ (M (.inl a₀) (.inl p) = true ∧ M (.inl a₁) (.inl p) = true))
    (d02 : ∀ p : Fin 19, ¬ (M (.inl a₀) (.inl p) = true ∧ M (.inl a₂) (.inl p) = true))
    (d12 : ∀ p : Fin 19, ¬ (M (.inl a₁) (.inl p) = true ∧ M (.inl a₂) (.inl p) = true)) :
    let band (a : Fin 6) := univ.filter fun p => word a₀ a₁ a₂ M p ≠ 0 ∧ M (.inl a) p = true
    (band a₀).card = 4 ∧ (band a₁).card = 4 ∧ (band a₂).card = 4 ∧
    Disjoint (band a₀) (band a₁) ∧ Disjoint (band a₀) (band a₂) ∧ Disjoint (band a₁) (band a₂) := by
  intro band
  have six (a : Fin 6) : (univ.filter fun q : Fin 92 => M (.inl a) (.inr q) = true).card = 6 := by
    have h := rows (.inl a); rw [split_card, five a] at h; omega
  have h01e := meet_exterior M a₀ a₁ h01 meets d01
  have h02e := meet_exterior M a₀ a₂ h02 meets d02
  have h12e := meet_exterior M a₁ a₂ h12 meets d12
  have h4 : ((4 : ℕ) : ZMod 2) = 0 := by decide
  have h9 : ((9 : ℕ) : ZMod 2) = 1 := by decide
  have band_card (x y z : Fin 6) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hperm : ∀ p, word a₀ a₁ a₂ M p = (middle M p : ZMod 2) +
        (bit (M (.inl x) p) : ZMod 2) + (bit (M (.inl y) p) : ZMod 2) + (bit (M (.inl z) p) : ZMod 2))
      (dxy : ∀ p : Fin 19, ¬ (M (.inl x) (.inl p) = true ∧ M (.inl y) (.inl p) = true))
      (dxz : ∀ p : Fin 19, ¬ (M (.inl x) (.inl p) = true ∧ M (.inl z) (.inl p) = true)) :
      (band x).card = 4 := by
    have hin : (univ.filter fun p : Fin 19 => word a₀ a₁ a₂ M (.inl p) ≠ 0 ∧ M (.inl x) (.inl p) = true).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro p _ ⟨hw, hx⟩
      apply hw
      rw [hperm, cast_middle M (.inl p) 9 (inside p), h9]
      have hy : M (.inl y) (.inl p) = false := Bool.eq_false_iff.mpr fun h => dxy p ⟨hx, h⟩
      have hz : M (.inl z) (.inl p) = false := Bool.eq_false_iff.mpr fun h => dxz p ⟨hx, h⟩
      simp [hx, hy, hz, bit]; decide
    have hout : (univ.filter fun q : Fin 92 => word a₀ a₁ a₂ M (.inr q) ≠ 0 ∧ M (.inl x) (.inr q) = true).card = 4 := by
      have hpt (q : Fin 92) :
          bit (M (.inl x) (.inr q)) =
            bit (decide (word a₀ a₁ a₂ M (.inr q) ≠ 0 ∧ M (.inl x) (.inr q) = true)) +
            bit (M (.inl x) (.inr q) && M (.inl y) (.inr q)) +
            bit (M (.inl x) (.inr q) && M (.inl z) (.inr q)) := by
        have ht := triple_free M q x y z hxy hxz hyz (outside q)
        rw [hperm, cast_middle M (.inr q) 4 (outside q), h4, zero_add]
        cases hx : M (.inl x) (.inr q) <;> cases hy : M (.inl y) (.inr q) <;>
          cases hz : M (.inl z) (.inr q) <;> simp [hx, hy, hz, bit] at ht ⊢ <;> decide
      have hsum := Finset.sum_congr (s₁ := (univ : Finset (Fin 92))) rfl (fun q _ => hpt q)
      have hxye := meet_exterior M x y hxy meets dxy
      have hxze := meet_exterior M x z hxz meets dxz
      simp only [Finset.sum_add_distrib, bit, ← Finset.card_filter, decide_eq_true_eq,
        Bool.and_eq_true, six, hxye, hxze] at hsum
      omega
    simp only [band, split_card, hin, hout]
  have disj_pair (x y z : Fin 6) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hperm : ∀ p, word a₀ a₁ a₂ M p = (middle M p : ZMod 2) +
        (bit (M (.inl x) p) : ZMod 2) + (bit (M (.inl y) p) : ZMod 2) + (bit (M (.inl z) p) : ZMod 2))
      (dxy : ∀ p : Fin 19, ¬ (M (.inl x) (.inl p) = true ∧ M (.inl y) (.inl p) = true)) :
      Disjoint (band x) (band y) := by
    rw [disjoint_left]
    intro p hpx hpy
    rcases mem_filter.mp hpx with ⟨_, hw, hx⟩
    rcases mem_filter.mp hpy with ⟨_, _, hy⟩
    rcases p with u | q
    · exact dxy u ⟨hx, hy⟩
    · apply hw
      rw [hperm, cast_middle M (.inr q) 4 (outside q), h4, zero_add]
      have ht := triple_free M q x y z hxy hxz hyz (outside q)
      have hz : M (.inl z) (.inr q) = false := Bool.eq_false_iff.mpr fun h => ht ⟨hx, hy, h⟩
      simp [hx, hy, hz, bit]; decide
  have p012 (p : Points) := word_eq a₀ a₁ a₂ h01 h02 h12 M p
  have p102 (p : Points) : word a₀ a₁ a₂ M p = (middle M p : ZMod 2) +
      (bit (M (.inl a₁) p) : ZMod 2) + (bit (M (.inl a₀) p) : ZMod 2) + (bit (M (.inl a₂) p) : ZMod 2) := by
    rw [p012]; ring
  have p201 (p : Points) : word a₀ a₁ a₂ M p = (middle M p : ZMod 2) +
      (bit (M (.inl a₂) p) : ZMod 2) + (bit (M (.inl a₀) p) : ZMod 2) + (bit (M (.inl a₁) p) : ZMod 2) := by
    rw [p012]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact band_card a₀ a₁ a₂ h01 h02 h12 p012 d01 d02
  · exact band_card a₁ a₀ a₂ h01.symm h12 h02 p102 (fun p h => d01 p ⟨h.2, h.1⟩) d12
  · exact band_card a₂ a₀ a₁ h02.symm h12.symm h01 p201 (fun p h => d02 p ⟨h.2, h.1⟩) (fun p h => d12 p ⟨h.2, h.1⟩)
  · exact disj_pair a₀ a₁ a₂ h01 h02 h12 p012 d01
  · exact disj_pair a₀ a₂ a₁ h02 h01 h12.symm (fun p => by rw [p012]; ring) d02
  · exact disj_pair a₁ a₂ a₀ h12 h01.symm h02.symm (fun p => by rw [p012]; ring) d12

private theorem card_transport {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : β → Prop) [DecidablePred p] :
    (univ.filter fun a => p (e a)).card = (univ.filter p).card := by
  simp only [card_filter]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem zero_six_of_disjoint_three (a₀ a₁ a₂ : Fin 6) (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h12 : a₁ ≠ a₂)
    (M : Mat)
    (rows : ∀ l, (univ.filter fun p => M l p = true).card = 11)
    (cols : ∀ p, (univ.filter fun l => M l p = true).card = 11)
    (meets : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (joins : ∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true)
    (five : ∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5)
    (inside : ∀ p : Fin 19, middle M (.inl p) + 2 * (support M (.inl p)).card = 9)
    (outside : ∀ q : Fin 92, middle M (.inr q) + 2 * (support M (.inr q)).card = 4)
    (d01 : ∀ p : Fin 19, ¬ (M (.inl a₀) (.inl p) = true ∧ M (.inl a₁) (.inl p) = true))
    (d02 : ∀ p : Fin 19, ¬ (M (.inl a₀) (.inl p) = true ∧ M (.inl a₂) (.inl p) = true))
    (d12 : ∀ p : Fin 19, ¬ (M (.inl a₁) (.inl p) = true ∧ M (.inl a₂) (.inl p) = true)) :
    ∃ (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)),
      (∀ l, (univ.filter fun p => incidence l p = true).card = 11) ∧
      (∀ p, (univ.filter fun l => incidence l p = true).card = 11) ∧
      (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) ∧
      (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) ∧
      S.card = 16 ∧
      (∀ l, (S.filter fun p => incidence l p = true).card ∈ ({0, 2, 4} : Finset ℕ)) := by
  let er : Fin 111 ≃ Rows := Fintype.equivOfCardEq (by decide)
  let ep : Fin 111 ≃ Points := Fintype.equivOfCardEq (by decide)
  let incidence (l p : Fin 111) : Bool := M (er l) (ep p)
  have rowSizes (l : Fin 111) : (univ.filter fun p => incidence l p = true).card = 11 :=
    (card_transport ep _).trans (rows (er l))
  have colSizes (p : Fin 111) : (univ.filter fun l => incidence l p = true).card = 11 :=
    (card_transport er _).trans (cols (ep p))
  have rowPairs (l m : Fin 111) (h : l ≠ m) :
      ∃! p, incidence l p = true ∧ incidence m p = true := by
    obtain ⟨p, hp, hu⟩ := meets (er l) (er m) (fun e => h (er.injective e))
    exact ⟨ep.symm p, by simpa [incidence] using hp, fun q hq => ep.injective (by simpa using hu (ep q) hq)⟩
  have colPairs (p q : Fin 111) (h : p ≠ q) :
      ∃! l, incidence l p = true ∧ incidence l q = true := by
    obtain ⟨l, hl, hu⟩ := joins (ep p) (ep q) (fun e => h (ep.injective e))
    exact ⟨er.symm l, by simpa [incidence] using hl, fun m hm => er.injective (by simpa using hu (er m) hm)⟩
  let a : Fin 111 → ZMod 2 := fun l => coeff a₀ a₁ a₂ (er l)
  let w := (OrderTen.extendedIncidence incidence)ᵀ *ᵥ a
  let S := OrderTen.pointSupport w
  have hw (p : Fin 111) : w p.succ = word a₀ a₁ a₂ M (ep p) := by
    change ((OrderTen.extendedIncidence incidence)ᵀ *ᵥ a) p.succ = _
    rw [OrderTenWeights.extended_word_explicit, Fin.cons_succ]
    unfold word
    apply Fintype.sum_equiv er
    intro l
    simp [a, bit, incidence]
  have supportEq (p : Fin 111) : p ∈ S ↔ word a₀ a₁ a₂ M (ep p) ≠ 0 := by
    simp only [S, OrderTen.pointSupport, mem_filter, mem_univ, true_and, hw]
  have size : S.card = 16 := by
    have hS : S = univ.filter (fun p : Fin 111 => word a₀ a₁ a₂ M (ep p) ≠ 0) := by
      ext p; simp only [mem_filter, mem_univ, true_and, supportEq]
    rw [hS]
    exact (card_transport ep (fun p => word a₀ a₁ a₂ M p ≠ 0)).trans
      (weight_word a₀ a₁ a₂ h01 h02 h12 M rows meets five inside outside d01 d02 d12)
  have shape := OrderTenCaseShapes.weight_sixteen_small_even incidence rowSizes rowPairs colSizes colPairs a size
  have degree := OrderTenCaseShapes.sixteen_even_point_degrees incidence colSizes colPairs S size shape
  obtain ⟨c0, c1, c2, j01, j02, j12⟩ := marked_bands a₀ a₁ a₂ h01 h02 h12 M rows meets five inside outside d01 d02 d12
  have noSix (m : Fin 111) : (S.filter fun p => incidence m p = true).card ≠ 6 := by
    intro hm
    let B (x : Fin 6) : Finset (Fin 111) := S.filter fun p => incidence (er.symm (.inl x)) p = true
    have cardB (x : Fin 6) : (B x).card = (univ.filter fun p => word a₀ a₁ a₂ M p ≠ 0 ∧ M (.inl x) p = true).card := by
      have hB : B x = univ.filter (fun p : Fin 111 => word a₀ a₁ a₂ M (ep p) ≠ 0 ∧ M (.inl x) (ep p) = true) := by
        ext p
        simp only [B, mem_filter, mem_univ, true_and, supportEq, incidence, Equiv.apply_symm_apply]
      rw [hB]
      exact card_transport ep (fun p => word a₀ a₁ a₂ M p ≠ 0 ∧ M (.inl x) p = true)
    have hB0 : (B a₀).card = 4 := (cardB a₀).trans c0
    have hB1 : (B a₁).card = 4 := (cardB a₁).trans c1
    have hB2 : (B a₂).card = 4 := (cardB a₂).trans c2
    have hDisj (x y : Fin 6) (hd : Disjoint (univ.filter fun p => word a₀ a₁ a₂ M p ≠ 0 ∧ M (.inl x) p = true)
        (univ.filter fun p => word a₀ a₁ a₂ M p ≠ 0 ∧ M (.inl y) p = true)) : Disjoint (B x) (B y) := by
      rw [disjoint_left] at hd ⊢
      intro p hpx hpy
      have h1 := mem_filter.mp hpx
      have h2 := mem_filter.mp hpy
      exact hd (mem_filter.mpr ⟨mem_univ _, (supportEq p).mp h1.1, by simpa [incidence] using h1.2⟩)
               (mem_filter.mpr ⟨mem_univ _, (supportEq p).mp h2.1, by simpa [incidence] using h2.2⟩)
    have hD01 := hDisj a₀ a₁ j01
    have hD02 := hDisj a₀ a₂ j02
    have hD12 := hDisj a₁ a₂ j12
    have avoid (x : Fin 6) (hBx : (B x).card = 4) : ∀ p ∈ B x, incidence m p = false := by
      intro p hp
      by_contra hmp
      have hmp' : incidence m p = true := Bool.eq_true_of_not_eq_false hmp
      have hpS : p ∈ S := (mem_filter.mp hp).1
      have hxp : incidence (er.symm (.inl x)) p = true := (mem_filter.mp hp).2
      have hdeg := degree p hpS
      have h4p : 0 < (OrderTenCaseShapes.supportDegree incidence S 4 p).card :=
        card_pos.mpr ⟨er.symm (.inl x), OrderTenCaseShapes.mem_supportDegree.mpr ⟨hBx, hxp⟩⟩
      have h6p : 0 < (OrderTenCaseShapes.supportDegree incidence S 6 p).card :=
        card_pos.mpr ⟨m, OrderTenCaseShapes.mem_supportDegree.mpr ⟨hm, hmp'⟩⟩
      omega
    have hU : (B a₀ ∪ B a₁ ∪ B a₂).card = 12 := by
      rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hD02, hD12⟩),
          card_union_of_disjoint hD01, hB0, hB1, hB2]
    have hsub : (S.filter fun p => incidence m p = true) ⊆ S \ (B a₀ ∪ B a₁ ∪ B a₂) := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpS, hmp⟩
      refine mem_sdiff.mpr ⟨hpS, ?_⟩
      intro hu
      simp only [mem_union] at hu
      rcases hu with (h0 | h1) | h2
      · exact Bool.false_ne_true ((avoid a₀ hB0 p h0).symm.trans hmp)
      · exact Bool.false_ne_true ((avoid a₁ hB1 p h1).symm.trans hmp)
      · exact Bool.false_ne_true ((avoid a₂ hB2 p h2).symm.trans hmp)
    have hUsub : B a₀ ∪ B a₁ ∪ B a₂ ⊆ S :=
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
    have hle := card_le_card hsub
    rw [hm, card_sdiff, inter_eq_left.mpr hUsub, size, hU] at hle
    omega
  refine ⟨incidence, S, rowSizes, colSizes, rowPairs, colPairs, size, ?_⟩
  intro l
  let k := (S.filter fun p => incidence l p = true).card
  have hs : 2 ∣ k ∧ k ≤ 6 := shape l
  have hns : k ≠ 6 := noSix l
  rcases hs.1 with ⟨t, ht⟩
  have hle : k ≤ 6 := hs.2
  have hcases : k = 0 ∨ k = 2 ∨ k = 4 := by omega
  rcases hcases with h | h | h <;> simp [k, h]

end DisjointThreeWeight16


open Finset

private theorem disjoint_of_missing (M : DisjointThreeWeight16.Mat) (e : Equiv.Perm (Fin 6))
    (pat : List Nat)
    (hle2 : ∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true).card ≤ 2)
    (himg : (((univ.filter fun p : Fin 19 => 2 ≤ (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true).card).image
      (fun p => univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true)).image
      fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) = pat.toFinset)
    (u v : Fin 6) (huv : u ≠ v) (hmiss : ((2 : Nat)^u.val + (2 : Nat)^v.val) ∉ pat.toFinset) :
    ∀ p : Fin 19, ¬ (M (.inl (e.symm u)) (.inl p) = true ∧ M (.inl (e.symm v)) (.inl p) = true) := by
  intro p ⟨hu, hv⟩
  let C := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
  have hsub : ({e.symm u, e.symm v} : Finset (Fin 6)) ⊆ C := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    simp only [C, mem_filter, mem_univ, true_and]
    rcases ha with rfl | rfl <;> assumption
  have hne : e.symm u ≠ e.symm v := fun h => huv (e.symm.injective h)
  have h2 : ({e.symm u, e.symm v} : Finset (Fin 6)).card = 2 := by
    rw [card_insert_of_notMem, card_singleton]; simp [hne]
  have hCeq : C = {e.symm u, e.symm v} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [h2]; exact hle2 p)).symm
  have hCmem : C ∈ (univ.filter fun p : Fin 19 => 2 ≤ (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true).card).image
      (fun p => univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) := by
    refine mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    change 2 ≤ C.card; rw [hCeq, h2]
  have hsum : (∑ a ∈ C.map e.toEmbedding, (2 : Nat)^a.val) = (2 : Nat)^u.val + (2 : Nat)^v.val := by
    rw [hCeq, map_insert, map_singleton, Equiv.toEmbedding_apply, Equiv.toEmbedding_apply,
        e.apply_symm_apply, e.apply_symm_apply, sum_insert, sum_singleton]
    simp [huv]
  have hin : ((2 : Nat)^u.val + (2 : Nat)^v.val) ∈ pat.toFinset := by
    rw [← himg, ← hsum]
    exact mem_image.mpr ⟨C, hCmem, rfl⟩
  exact hmiss hin

-- Eliminates both K3-missing graphs (pats[1] and pats[4]) via the weight-16 shortcut.
def H1 : Prop :=
  ¬ ∃ (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)),
    (∀ l, (univ.filter fun p => incidence l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => incidence l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) ∧
    S.card = 16 ∧
    (∀ l, (S.filter fun p => incidence l p = true).card ∈ ({0, 2, 4} : Finset ℕ))

-- Excludes pats[0] (K5 + e, |Aut| = 24).
def H2 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
    let C (p : Fin 19) := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
    let F := (univ.filter fun p => 2 ≤ (C p).card).image C
    let pat : List Nat := [3,5,6,9,10,12,17,18,20,24,33]
    ∃ e : Equiv.Perm (Fin 6), (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) = pat.toFinset

-- Excludes pats[2] (|Aut| = 12).
def H3 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
    let C (p : Fin 19) := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
    let F := (univ.filter fun p => 2 ≤ (C p).card).image C
    let pat : List Nat := [3,5,6,9,10,12,17,18,20,40,48]
    ∃ e : Equiv.Perm (Fin 6), (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) = pat.toFinset

-- Excludes the two remaining 11-edge graphs (pats[3] and pats[5]).
def H4 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let A (M : R → P → Bool) (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
  let B (M : R → P → Bool) (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
  ¬ ∃ M : R → P → Bool,
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B M (.inl p) + 2*A M (.inl p) = 9) ∧
    (∀ p : Fin 92, B M (.inr p) + 2*A M (.inr p) = 4) ∧
    (∀ p : Fin 19, A M (.inl p) ≤ 2) ∧
    let C (p : Fin 19) := univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
    let F := (univ.filter fun p => 2 ≤ (C p).card).image C
    let pats : List (List Nat) := [[3,5,6,9,10,12,17,18,36,40,48],[3,5,6,9,10,17,20,24,34,36,40]]
    ∃ e : Equiv.Perm (Fin 6), ∃ i : Fin 2, (F.image fun X => ∑ a ∈ X.map e.toEmbedding, (2 : Nat)^a.val) = (pats[i.val]!).toFinset

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  rintro ⟨M, rows, cols, meets, joins, five, three, one, inside, outside, hle2, e, i, himg⟩
  fin_cases i
  · exact h2 ⟨M, rows, cols, meets, joins, five, three, one, inside, outside, hle2, e, himg⟩
  · have d34 := disjoint_of_missing M e [3,5,6,9,10,12,17,18,20,33,34] hle2 himg 3 4 (by decide) (by decide)
    have d35 := disjoint_of_missing M e [3,5,6,9,10,12,17,18,20,33,34] hle2 himg 3 5 (by decide) (by decide)
    have d45 := disjoint_of_missing M e [3,5,6,9,10,12,17,18,20,33,34] hle2 himg 4 5 (by decide) (by decide)
    exact h1 (DisjointThreeWeight16.zero_six_of_disjoint_three (e.symm 3) (e.symm 4) (e.symm 5)
      (fun h => (by decide : (3 : Fin 6) ≠ 4) (e.symm.injective h))
      (fun h => (by decide : (3 : Fin 6) ≠ 5) (e.symm.injective h))
      (fun h => (by decide : (4 : Fin 6) ≠ 5) (e.symm.injective h))
      M rows cols meets joins five inside outside d34 d35 d45)
  · exact h3 ⟨M, rows, cols, meets, joins, five, three, one, inside, outside, hle2, e, himg⟩
  · exact h4 ⟨M, rows, cols, meets, joins, five, three, one, inside, outside, hle2, e, 0, himg⟩
  · have d23 := disjoint_of_missing M e [3,5,6,9,10,17,18,33,36,40,48] hle2 himg 2 3 (by decide) (by decide)
    have d24 := disjoint_of_missing M e [3,5,6,9,10,17,18,33,36,40,48] hle2 himg 2 4 (by decide) (by decide)
    have d34 := disjoint_of_missing M e [3,5,6,9,10,17,18,33,36,40,48] hle2 himg 3 4 (by decide) (by decide)
    exact h1 (DisjointThreeWeight16.zero_six_of_disjoint_three (e.symm 2) (e.symm 3) (e.symm 4)
      (fun h => (by decide : (2 : Fin 6) ≠ 3) (e.symm.injective h))
      (fun h => (by decide : (2 : Fin 6) ≠ 4) (e.symm.injective h))
      (fun h => (by decide : (3 : Fin 6) ≠ 4) (e.symm.injective h))
      M rows cols meets joins five inside outside d23 d24 d34)
  · exact h4 ⟨M, rows, cols, meets, joins, five, three, one, inside, outside, hle2, e, 1, himg⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
