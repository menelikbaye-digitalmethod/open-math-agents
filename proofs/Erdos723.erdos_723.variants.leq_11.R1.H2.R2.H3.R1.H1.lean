import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1

/-! The support and four-secants of a weight-sixteen word. -/
-- Credit: @avivorly

open Matrix Finset

namespace OrderSix

variable {n : ℕ}

def q1 (incidence : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if incidence i j = true then 1 else 0

lemma q2 (incidence : Fin n → Fin n → Bool) (size : ℕ)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = size)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true) :
    q1 incidence * (q1 incidence)ᵀ =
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

end OrderSix

open Matrix Finset

namespace OrderTen

def q3 (incidence : Fin 111 → Fin 111 → Bool) :
    Matrix (Fin 111) (Fin 112) ℤ :=
  Matrix.of fun i => Fin.cons 1 (fun j => OrderSix.q1 incidence i j)

def q4 (incidence : Fin 111 → Fin 111 → Bool) :
    Matrix (Fin 111) (Fin 112) (ZMod 2) :=
  (q3 incidence).map (Int.castRingHom (ZMod 2))

lemma q5 (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true) :
    q4 incidence * (q4 incidence)ᵀ = 0 := by
  let A := OrderSix.q1 incidence
  have gram : A * Aᵀ = Matrix.of (fun i j => if i = j then (11 : ℤ) else 1) :=
    OrderSix.q2 incidence 11 rowSize rowPairs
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
  simp only [Matrix.transpose_apply, q4, Matrix.map_apply, q3,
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
lemma q6 (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (x y : Fin 111 → ZMod 2) :
    ((q4 incidence)ᵀ *ᵥ x) ⬝ᵥ ((q4 incidence)ᵀ *ᵥ y) = 0 := by
  let B := q4 incidence
  have gram : B * Bᵀ = 0 := q5 incidence rowSize rowPairs
  change (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ y) = 0
  have pairing : (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ y) = x ⬝ᵥ ((B * Bᵀ) *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec x, mulVec_transpose]
  rw [pairing, gram, Matrix.zero_mulVec, dotProduct_zero]

lemma q7 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

lemma q8 {I : Type} [Fintype I] (u : I → ZMod 2) :
    hammingNorm u = ∑ i, if u i ≠ 0 then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter]
  simp [hammingNorm]

lemma q9 (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11) (i : Fin 111) :
    hammingNorm (q4 incidence i) = 12 := by
  rw [q8, Fin.sum_univ_succ]
  simp only [q4, Matrix.map_apply, q3, Matrix.of_apply,
    Fin.cons_zero, Fin.cons_succ]
  change (if ((1 : ℤ) : ZMod 2) ≠ 0 then (1 : ℕ) else 0) +
    (∑ j, if (OrderSix.q1 incidence i j : ZMod 2) ≠ 0 then (1 : ℕ) else 0) = 12
  have tail : (∑ j, if (OrderSix.q1 incidence i j : ZMod 2) ≠ 0 then (1 : ℕ) else 0) =
      (Finset.univ.filter fun j => incidence i j = true).card := by
    have indicator (j : Fin 111) :
        (if (OrderSix.q1 incidence i j : ZMod 2) ≠ 0 then (1 : ℕ) else 0) =
          (if incidence i j = true then 1 else 0) := by
      by_cases bit : incidence i j = true <;> simp [OrderSix.q1, bit]
    simp_rw [indicator]
    rw [← Finset.sum_filter]
    simp
  rw [tail, rowSize]
  decide

lemma q10 {I : Type} [Fintype I] (x y : I → ZMod 2) (orthogonal : x ⬝ᵥ y = 0) :
    2 ∣ (Finset.univ.filter fun j => x j ≠ 0 ∧ y j ≠ 0).card := by
  have dot_eq : x ⬝ᵥ y = ((Finset.univ.filter fun j => x j ≠ 0 ∧ y j ≠ 0).card : ZMod 2) := by
    calc
      _ = ∑ i, if x i ≠ 0 ∧ y i ≠ 0 then (1 : ZMod 2) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rcases q7 (x i) with hx | hx <;> rcases q7 (y i) with hy | hy <;>
          simp [hx, hy]
      _ = _ := by rw [← Finset.sum_filter]; simp
  rw [dot_eq] at orthogonal
  exact (ZMod.natCast_eq_zero_iff _ 2).mp orthogonal

lemma q11 {I : Type} [Fintype I] (x y : I → ZMod 2)
    (orthogonal : x ⬝ᵥ y = 0) (hx : 4 ∣ hammingNorm x) (hy : 4 ∣ hammingNorm y) :
    4 ∣ hammingNorm (x + y) := by
  have indicator (i : I) :
      (if (x + y) i ≠ 0 then (1 : ℕ) else 0) + 2 * (if x i ≠ 0 ∧ y i ≠ 0 then 1 else 0) =
        (if x i ≠ 0 then 1 else 0) + (if y i ≠ 0 then 1 else 0) := by
    rcases q7 (x i) with h | h <;> rcases q7 (y i) with k | k <;>
      simp [Pi.add_apply, h, k, show (1 : ZMod 2) + 1 = 0 by decide]
  have count := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => indicator i)
  have overlapSum : (∑ j, if x j ≠ 0 ∧ y j ≠ 0 then (1 : ℕ) else 0) =
      (Finset.univ.filter fun j => x j ≠ 0 ∧ y j ≠ 0).card := by
    rw [← Finset.sum_filter]
    simp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at count
  rw [← q8 (x + y), ← q8 x,
    ← q8 y, overlapSum] at count
  have overlap := q10 x y orthogonal
  omega

-- Every word of the extended binary incidence code has weight divisible by four.
lemma q12 (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ i, (Finset.univ.filter fun j => incidence i j = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (a : Fin 111 → ZMod 2) : 4 ∣ hammingNorm ((q4 incidence)ᵀ *ᵥ a) := by
  let B := q4 incidence
  have membership : Bᵀ *ᵥ a ∈ Submodule.span (ZMod 2) (Set.range Bᵀ.col) := by
    rw [← Matrix.range_mulVecLin]
    exact ⟨a, rfl⟩
  refine Submodule.span_induction (p := fun x _ => 4 ∣ hammingNorm x) ?_ ?_ ?_ ?_ membership
  · rintro _ ⟨i, rfl⟩
    change 4 ∣ hammingNorm (q4 incidence i)
    rw [q9 incidence rowSize]
    decide
  · simp
  · intro x y hx hy hweightX hweightY
    rw [← Matrix.range_mulVecLin] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact q11 _ _
      (q6 incidence rowSize rowPairs a b) hweightX hweightY
  · intro c x _ h
    rcases q7 c with rfl | rfl <;> simp [h]

def q13 (w : Fin 112 → ZMod 2) : Finset (Fin 111) :=
  Finset.univ.filter fun p => w p.succ ≠ 0

def q14 (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)) (l : Fin 111) :
    Finset (Fin 111) :=
  S.filter fun p => incidence l p = true

lemma q15 (w : Fin 112 → ZMod 2) :
    hammingNorm w = (if w 0 ≠ 0 then 1 else 0) + (q13 w).card := by
  rw [q8, Fin.sum_univ_succ]
  exact congrArg (fun n : ℕ => (if w 0 ≠ 0 then 1 else 0) + n)
    (q8 (fun p : Fin 111 => w p.succ)).symm

lemma q16 (incidence : Fin 111 → Fin 111 → Bool) (l : Fin 111) (w : Fin 112 → ZMod 2) :
    q4 incidence l ⬝ᵥ w = w 0 + ((q14 incidence (q13 w) l).card : ZMod 2) := by
  rw [dotProduct, Fin.sum_univ_succ]
  have head : q4 incidence l 0 = 1 := by
    simp [q4, q3]
  rw [head, one_mul]
  have sum_eq : (∑ j : Fin 111, q4 incidence l j.succ * w j.succ) =
      ((q14 incidence (q13 w) l).card : ZMod 2) := by
    calc
      _ = ∑ j : Fin 111, if w j.succ ≠ 0 ∧ incidence l j = true then (1 : ZMod 2) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        change (OrderSix.q1 incidence l j : ZMod 2) * w j.succ = _
        by_cases bit : incidence l j = true <;>
          rcases q7 (w j.succ) with hz | hz <;>
          simp [OrderSix.q1, bit, hz]
      _ = _ := by
        rw [← Finset.sum_filter]
        simp [q14, q13, Finset.filter_filter, and_comm]
  exact congrArg (w 0 + ·) sum_eq

lemma q17 (incidence : Fin 111 → Fin 111 → Bool)
    (columnSize : ∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11)
    (S : Finset (Fin 111)) :
    (∑ l, (q14 incidence S l).card) = S.card * 11 := by
  calc
    _ = ∑ l : Fin 111, ∑ p ∈ S, if incidence l p = true then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.sum_filter]
      simp [q14]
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

def q18 (w : Fin 112 → ZMod 2) : ℕ := (OrderTen.q13 w).card

lemma q19 (w : Fin 112 → ZMod 2) (even : 4 ∣ hammingNorm w) :
    (w 0 = 0 ↔ q18 w % 2 = 0) ∧ (q18 w % 4 = 0 ∨ q18 w % 4 = 3) := by
  have weight := OrderTen.q15 w
  change _ = _ + q18 w at weight
  rcases OrderTen.q7 (w 0) with h | h
  · simp only [h, ne_eq, not_true_eq_false, if_false, zero_add] at weight
    rw [weight] at even
    simp only [h, true_iff]
    omega
  · have oneNeZero : (1 : ZMod 2) ≠ 0 := by decide
    rw [h, if_pos oneNeZero] at weight
    rw [weight] at even
    simp only [h, oneNeZero, false_iff]
    omega

lemma q20 (incidence : Fin 111 → Fin 111 → Bool) (l p : Fin 111) :
    OrderTen.q4 incidence l p.succ = if incidence l p = true then 1 else 0 := by
  change (OrderSix.q1 incidence l p : ZMod 2) = _
  by_cases bit : incidence l p = true <;> simp [OrderSix.q1, bit]

lemma q21 (incidence : Fin 111 → Fin 111 → Bool) (l : Fin 111) :
    OrderTen.q4 incidence l 0 = 1 := by
  simp [OrderTen.q4, OrderTen.q3]

lemma q22 (incidence : Fin 111 → Fin 111 → Bool) (a : Fin 111 → ZMod 2) :
    (OrderTen.q4 incidence)ᵀ *ᵥ a =
      Fin.cons (∑ l, a l) (fun p => ∑ l, a l * (if incidence l p = true then 1 else 0)) := by
  funext i
  refine Fin.cases ?_ (fun p => ?_) i
  · simp [Matrix.mulVec, dotProduct, q21]
  · simp [Matrix.mulVec, dotProduct, q20, mul_comm]

end OrderTenWeights

open Matrix Finset

namespace OrderTenCaseShapes

-- Every ordered pair of distinct points is counted on its unique common line.
lemma q23 (incidence : Fin 111 → Fin 111 → Bool)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111)) :
    (∑ l, (OrderTen.q14 incidence S l).offDiag.card) = S.offDiag.card := by
  classical
  have on_line (l : Fin 111) : (OrderTen.q14 incidence S l).offDiag =
      S.offDiag.filter (fun pq => incidence l pq.1 = true ∧ incidence l pq.2 = true) := by
    ext pq
    simp only [Finset.mem_offDiag, OrderTen.q14, Finset.mem_filter]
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

def q24 (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111)) (k : ℕ) :
    Finset (Fin 111) := Finset.univ.filter fun l => (OrderTen.q14 incidence S l).card = k

def q25 (incidence : Fin 111 → Fin 111 → Bool) (p : Fin 111) : Finset (Fin 111) :=
  Finset.univ.filter fun l => incidence l p = true

lemma q26 (incidence : Fin 111 → Fin 111 → Bool)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111)) (p : Fin 111) (not_center : p ∉ S) :
    (∑ l ∈ q25 incidence p, (OrderTen.q14 incidence S l).card) = S.card := by
  classical
  calc
    _ = ∑ l ∈ q25 incidence p, ∑ q ∈ S, if incidence l q = true then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.sum_filter]
      simp [OrderTen.q14]
    _ = ∑ q ∈ S, (1 : ℕ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q hq
      have distinct : p ≠ q := fun equal => not_center (equal.symm ▸ hq)
      obtain ⟨l, on_both, unique⟩ := columnPairs p q distinct
      have one_line : (q25 incidence p).filter (fun k => incidence k q = true) = {l} := by
        ext k
        simp only [q25, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨unique k, fun eq => eq.symm ▸ on_both⟩
      rw [← Finset.sum_filter, one_line]
      simp
    _ = _ := by simp

end OrderTenCaseShapes

open Matrix Finset

namespace OrderTenCaseShapes

lemma q27 (incidence : Fin 111 → Fin 111 → Bool)
    (columnSize : ∀ p, (q25 incidence p).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111))
    (even_lines : ∀ l, 2 ∣ (OrderTen.q14 incidence S l).card) (l : Fin 111) :
    (OrderTen.q14 incidence S l).card ≤ S.card - 10 := by
  classical
  by_cases empty : (OrderTen.q14 incidence S l).card = 0
  · simp [empty]
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
  obtain ⟨in_S, on_l⟩ := Finset.mem_filter.mp hp
  let L := q25 incidence p
  have l_mem : l ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, on_l⟩
  have L_size : L.card = 11 := columnSize p
  let k := fun m => (OrderTen.q14 incidence (S.erase p) m).card
  have total : (∑ m ∈ L, k m) = S.card - 1 := by
    dsimp only [L, k]
    rw [q26 incidence columnPairs _ p (by simp),
      Finset.card_erase_of_mem in_S]
  have on_pencil (m : Fin 111) (hm : m ∈ L) :
      (OrderTen.q14 incidence S m).card = k m + 1 := by
    have p_mem : p ∈ OrderTen.q14 incidence S m :=
      Finset.mem_filter.mpr ⟨in_S, (Finset.mem_filter.mp hm).2⟩
    have erase_commutes : OrderTen.q14 incidence (S.erase p) m =
        (OrderTen.q14 incidence S m).erase p := by
      ext q
      simp [OrderTen.q14, and_assoc]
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

lemma q28 (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (a : Fin 111 → ZMod 2) (l : Fin 111) :
    let w := (OrderTen.q4 incidence)ᵀ *ᵥ a
    (OrderTen.q14 incidence (OrderTen.q13 w) l).card % 2 = (w 0).val := by
  intro w
  have ortho := OrderTen.q6 incidence rowSize rowPairs (Pi.single l 1) a
  rw [Matrix.mulVec_single_one] at ortho
  change OrderTen.q4 incidence l ⬝ᵥ w = 0 at ortho
  rw [OrderTen.q16] at ortho
  have eq := eq_neg_of_add_eq_zero_left ortho
  have sign : ∀ b : ZMod 2, -b = b := by decide
  have val := congrArg ZMod.val eq.symm
  rw [sign ((OrderTen.q14 incidence (OrderTen.q13 w) l).card : ZMod 2)] at val
  simpa only [ZMod.val_natCast] using val

def q29 (incidence : Fin 111 → Fin 111 → Bool) (S : Finset (Fin 111))
    (k : ℕ) (p : Fin 111) : Finset (Fin 111) :=
  OrderTen.q14 (Function.swap incidence) (q24 incidence S k) p

lemma q30 {incidence : Fin 111 → Fin 111 → Bool} {S : Finset (Fin 111)}
    {k : ℕ} {p l : Fin 111} :
    l ∈ q29 incidence S k p ↔
      (OrderTen.q14 incidence S l).card = k ∧ incidence l p = true := by
  unfold q29
  rw [OrderTen.q14, Finset.mem_filter]
  unfold q24
  rw [Finset.mem_filter]
  simp

lemma q31 (incidence : Fin 111 → Fin 111 → Bool)
    (columnSize : ∀ p, (q25 incidence p).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111)) (p : Fin 111) (inside : p ∈ S) :
    (∑ l ∈ q25 incidence p, (OrderTen.q14 incidence S l).card) = S.card + 10 := by
  have without := q26 incidence columnPairs (S.erase p) p (by simp)
  rw [Finset.card_erase_of_mem inside] at without
  have split (l : Fin 111) (hl : l ∈ q25 incidence p) :
      (OrderTen.q14 incidence S l).card =
        (OrderTen.q14 incidence (S.erase p) l).card + 1 := by
    have member : p ∈ OrderTen.q14 incidence S l :=
      Finset.mem_filter.mpr ⟨inside, (Finset.mem_filter.mp hl).2⟩
    have same : OrderTen.q14 incidence (S.erase p) l =
        (OrderTen.q14 incidence S l).erase p := by
      ext q
      simp [OrderTen.q14, and_assoc]
    rw [same, Finset.card_erase_of_mem member]
    have := Finset.card_pos.mpr ⟨p, member⟩
    omega
  calc
    _ = ∑ l ∈ q25 incidence p, ((OrderTen.q14 incidence (S.erase p) l).card + 1) :=
      Finset.sum_congr rfl split
    _ = _ := by
      rw [Finset.sum_add_distrib, without]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, columnSize]
      have := Finset.card_pos.mpr ⟨p, inside⟩
      omega


lemma q32 (incidence : Fin 111 → Fin 111 → Bool)
    (rowSize : ∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11)
    (rowPairs : ∀ i j, i ≠ j → ∃! k, incidence i k = true ∧ incidence j k = true)
    (columnSize : ∀ p, (q25 incidence p).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (a : Fin 111 → ZMod 2)
    (weight16 : OrderTenWeights.q18 ((OrderTen.q4 incidence)ᵀ *ᵥ a) = 16) :
    let S := OrderTen.q13 ((OrderTen.q4 incidence)ᵀ *ᵥ a)
    ∀ l, 2 ∣ (OrderTen.q14 incidence S l).card ∧
      (OrderTen.q14 incidence S l).card ≤ 6 := by
  intro S
  let w := (OrderTen.q4 incidence)ᵀ *ᵥ a
  have head : w 0 = 0 := by
    have even := (OrderTenWeights.q19 w
      (OrderTen.q12 incidence rowSize rowPairs a)).1
    exact even.mpr (by change OrderTenWeights.q18 w = 16 at weight16; omega)
  have even (l : Fin 111) : 2 ∣ (OrderTen.q14 incidence S l).card := by
    have same := q28 incidence rowSize rowPairs a l
    change (OrderTen.q14 incidence S l).card % 2 = (w 0).val at same
    rw [head, ZMod.val_zero] at same
    exact Nat.dvd_of_mod_eq_zero same
  intro l
  have bound := q27 incidence columnSize columnPairs S even l
  rw [show S.card = 16 from weight16] at bound
  exact ⟨even l, bound⟩

lemma q33 (incidence : Fin 111 → Fin 111 → Bool)
    (columnSize : ∀ p, (q25 incidence p).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111)) (size : S.card = 16)
    (shape : ∀ l, let k := (OrderTen.q14 incidence S l).card
      2 ∣ k ∧ k ≤ 6) :
    let n (j : Nat) := (q24 incidence S j).card
    n 4 + 3*n 6 = 8 ∧ n 2 = 72 + 3*n 6 ∧ n 0 + n 6 = 31 := by
  intro n
  let k := fun l => (OrderTen.q14 incidence S l).card
  have lk (l : Fin 111) : k l = 0 ∨ k l = 2 ∨ k l = 4 ∨ k l = 6 := by
    have bounds : 2 ∣ k l ∧ k l ≤ 6 := shape l
    omega
  have points : (∑ l, k l) = 176 := by
    change (∑ l, (OrderTen.q14 incidence S l).card) = _
    rw [OrderTen.q17 incidence columnSize, size]
  have pairs : (∑ l, (k l*k l - k l)) = 240 := by
    calc
      _ = ∑ l, (OrderTen.q14 incidence S l).offDiag.card := by simp only [k, Finset.offDiag_card]
      _ = S.offDiag.card := q23 incidence columnPairs S
      _ = _ := by rw [Finset.offDiag_card, size]
  have count (j : ℕ) : (∑ l : Fin 111, if k l = j then (1 : ℕ) else 0) = n j := by
    rw [← Finset.sum_filter]
    simp [n, q24, k]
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

lemma q34 (incidence : Fin 111 → Fin 111 → Bool)
    (columnSize : ∀ p, (q25 incidence p).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true)
    (S : Finset (Fin 111)) (size : S.card = 16)
    (shape : ∀ l, let k := (OrderTen.q14 incidence S l).card
      2 ∣ k ∧ k ≤ 6) (p : Fin 111) (hp : p ∈ S) :
    (q29 incidence S 4 p).card + 2 * (q29 incidence S 6 p).card = 2 := by
  let k := fun l => (OrderTen.q14 incidence S l).card
  let L := q25 incidence p
  have total : (∑ l ∈ L, k l) = 26 := by
    change (∑ l ∈ q25 incidence p, (OrderTen.q14 incidence S l).card) = _
    rw [q31 incidence columnSize columnPairs S p hp, size]
  have count (j : Nat) : (∑ l ∈ L, if k l = j then (1 : ℕ) else 0) = (q29 incidence S j p).card := by
    have split : (L.filter fun l => k l = j) = q29 incidence S j p := by
      ext l
      simp only [Finset.mem_filter, L, q25, Finset.mem_univ, true_and, q30, k, and_comm]
    rw [← Finset.sum_filter, split]
    simp
  have add (l : Fin 111) (hl : l ∈ L) :
      k l = 2 + 2 * (if k l = 4 then 1 else 0) + 4 * (if k l = 6 then 1 else 0) := by
    have hit : p ∈ OrderTen.q14 incidence S l :=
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

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1.H1 := by
  intro incidence rowSize columnSize rowPairs columnPairs
  dsimp only
  intro a weight
  let w := (OrderTen.q4 incidence)ᵀ *ᵥ a
  let S := OrderTen.q13 w
  have size : S.card = 16 := by
    have coordinates (p : Fin 111) : w p.succ =
        ∑ l, a l * (if incidence l p = true then 1 else 0) := by
      change ((OrderTen.q4 incidence)ᵀ *ᵥ a) p.succ = _
      rw [OrderTenWeights.q22, Fin.cons_succ]
    change hammingNorm (fun p : Fin 111 => w p.succ) = 16
    rw [funext coordinates]
    exact weight
  have shape := OrderTenCaseShapes.q32 incidence rowSize rowPairs
    columnSize columnPairs a size
  have counts := OrderTenCaseShapes.q33 incidence columnSize columnPairs S size shape
  refine ⟨S, size, shape, counts, ?_⟩
  intro p hp
  have degree := OrderTenCaseShapes.q34 incidence columnSize columnPairs S size shape p hp
  have countsAt (j : Nat) : OrderTenCaseShapes.q29 incidence S j p =
      Finset.univ.filter (fun l => (S.filter fun q => incidence l q = true).card = j ∧ incidence l p = true) := by
    ext l
    simp [OrderTenCaseShapes.q30, OrderTen.q14]
  rw [countsAt, countsAt] at degree
  exact degree
