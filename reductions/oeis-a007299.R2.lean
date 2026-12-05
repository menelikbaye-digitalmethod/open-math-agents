import OMAStatements.S_oeis_a007299
import Mathlib.NumberTheory.JacobiSum.Basic

namespace OMA.R_oeis_a007299_R2

open Finset Matrix OMA.S_oeis_a007299

def H1 : Prop := ∀ index : Fin 501, Odd index.val →
  ¬ IsPrimePow (4 * index.val - 1) → ¬ IsPrimePow (2 * index.val - 1) →
  ∃ table : Matrix (Fin (4 * index.val)) (Fin (4 * index.val)) ℤ, IsHadamardMatrix table

def H2 : Prop := ∀ index : ℕ, 500 < index → Odd index →
  ¬ IsPrimePow (4 * index - 1) → ¬ IsPrimePow (2 * index - 1) →
  ∃ code : Fin (4 * index) → Fin (4 * index - 1) → Bool,
    ∀ left right, left ≠ right → 2 * index ≤ (univ.filter fun col => code left col ≠ code right col).card

lemma reindex_witness {order : ℕ} {Index : Type*} [Fintype Index] [DecidableEq Index]
    (size : Fintype.card Index = order) (table : Matrix Index Index ℤ)
    (signs : ∀ row col, table row col = 1 ∨ table row col = -1)
    (gram : table * table.transpose = (order : ℤ) • 1) :
    ∃ result : Matrix (Fin order) (Fin order) ℤ, IsHadamardMatrix result := by
  let perm := (Fintype.equivFinOfCardEq size).symm
  refine ⟨table.submatrix perm perm, fun row col => signs (perm row) (perm col), ?_⟩
  change table.submatrix perm perm * table.transpose.submatrix perm perm = _
  rw [Matrix.submatrix_mul_equiv, gram, Matrix.submatrix_smul]
  change (order : ℤ) • (1 : Matrix Index Index ℤ).submatrix perm perm = _
  rw [Matrix.submatrix_one_equiv]

lemma sign_neg {entry : ℤ} (sign : entry = 1 ∨ entry = -1) : -entry = 1 ∨ -entry = -1 := by
  rcases sign with rfl | rfl <;> norm_num

lemma doubled_blocks {Index : Type*} [Fintype Index] [DecidableEq Index]
    {first second : Matrix Index Index ℤ} {weight : ℤ}
    (sumGram : first * first.transpose + second * second.transpose = weight • 1)
    (cross : first * second.transpose = second * first.transpose) :
    let table := Matrix.fromBlocks first second second (-first)
    table * table.transpose = weight • 1 := by
  intro table
  dsimp only [table]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one (l := Index) (m := Index), Matrix.fromBlocks_smul]
  simp [sumGram, cross, add_comm, Matrix.transpose_neg]

lemma doubled_signs {Index : Type*} {first second : Matrix Index Index ℤ}
    (left : ∀ row col, first row col = 1 ∨ first row col = -1)
    (right : ∀ row col, second row col = 1 ∨ second row col = -1) :
    ∀ row col, Matrix.fromBlocks first second second (-first) row col = 1 ∨
      Matrix.fromBlocks first second second (-first) row col = -1 := by
  rintro (row | row) (col | col)
  · exact left row col
  · exact right row col
  · exact right row col
  · exact sign_neg (left row col)

lemma doubling {order : ℕ} {table : Matrix (Fin order) (Fin order) ℤ}
    (good : IsHadamardMatrix table) :
    ∃ result : Matrix (Fin (2 * order)) (Fin (2 * order)) ℤ, IsHadamardMatrix result := by
  apply reindex_witness (Index := Fin order ⊕ Fin order) (by simp; omega)
    (Matrix.fromBlocks table table table (-table)) (doubled_signs good.1 good.1)
  apply doubled_blocks _ rfl
  rw [good.2, ← add_smul]
  push_cast
  congr 1 <;> ring

lemma character_correlation {FieldType : Type*} [Field FieldType] [Fintype FieldType] [DecidableEq FieldType]
    (oddChar : ringChar FieldType ≠ 2) (left right : FieldType) (different : left ≠ right) :
    ∑ col : FieldType, quadraticChar FieldType (col - left) * quadraticChar FieldType (col - right) = -1 := by
  classical
  let char := quadraticChar FieldType
  let scale := right - left
  have nonzero : scale ≠ 0 := sub_ne_zero.mpr different.symm
  let perm := (Equiv.mulLeft₀ scale nonzero).trans (Equiv.addRight left)
  have at_col (col : FieldType) : char (perm col - left) * char (perm col - right) =
      char (-1) * (char col * char (1 - col)) := by
    have first : perm col - left = scale * col := by change scale * col + left - left = _; ring
    have second : perm col - right = (-1) * scale * (1 - col) := by
      change (right - left) * col + left - right = -1 * (right - left) * (1 - col)
      ring
    rw [first, second, map_mul, map_mul, map_mul]
    have hs : char scale ^ 2 = 1 := quadraticChar_sq_one nonzero
    calc
      _ = char scale ^ 2 * (char (-1) * (char col * char (1 - col))) := by ring
      _ = _ := by rw [hs, one_mul]
  have jac : ∑ col : FieldType, char col * char (1 - col) = -char (-1) := by
    have hh := jacobiSum_nontrivial_inv (quadraticChar_ne_one oddChar)
    rw [(quadraticChar_isQuadratic FieldType).inv] at hh
    exact hh
  rw [← Equiv.sum_comp perm (fun col => char (col - left) * char (col - right))]
  simp only [at_col, ← Finset.mul_sum, jac]
  have hsq : char (-1) ^ 2 = 1 := quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
  nlinarith

lemma paley_conference (FieldType : Type*) [Field FieldType] [Fintype FieldType] [DecidableEq FieldType]
    (oddChar : ringChar FieldType ≠ 2) :
    ∃ core : Matrix (Option FieldType) (Option FieldType) ℤ,
      (∀ row, core row row = 0) ∧ (∀ row col, row ≠ col → core row col = 1 ∨ core row col = -1) ∧
      core * core.transpose = (Fintype.card FieldType : ℤ) • (1 : Matrix _ _ ℤ) ∧
      core.transpose = quadraticChar FieldType (-1) • core := by
  classical
  let char := quadraticChar FieldType
  let side := char (-1)
  let core : Matrix (Option FieldType) (Option FieldType) ℤ := fun row col =>
    match row, col with
    | none, none => 0
    | none, some _ => 1
    | some _, none => side
    | some left, some right => char (right - left)
  have signs : side = 1 ∨ side = -1 := quadraticChar_dichotomy (neg_ne_zero.mpr one_ne_zero)
  have square : side * side = 1 := by rcases signs with hh | hh <;> rw [hh] <;> norm_num
  have zeroSum (row : FieldType) : ∑ col : FieldType, char (col - row) = 0 := by
    simpa [sub_eq_add_neg] using (Equiv.sum_comp (Equiv.addRight (-row)) (fun col => char col)).trans (quadraticChar_sum_zero oddChar)
  have diagSum (row : FieldType) : ∑ col : FieldType, char (col - row) * char (col - row) =
      (Fintype.card FieldType : ℤ) - 1 := by
    calc
      _ = ∑ col : FieldType, ((1 : ℤ) - if col = row then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro col _
        by_cases eq : col = row
        · simp [eq, char]
        · rw [if_neg eq, sub_zero, ← sq]; exact quadraticChar_sq_one (sub_ne_zero.mpr eq)
      _ = _ := by simp [Finset.sum_sub_distrib]
  refine ⟨core, ?_, ?_, ?_, ?_⟩
  · rintro (_ | row) <;> simp [core, char]
  · rintro (_ | row) (_ | col) different
    · exact (different rfl).elim
    · exact Or.inl rfl
    · exact signs
    · exact quadraticChar_dichotomy (sub_ne_zero.mpr (fun eq => different (congrArg some eq.symm)))
  · ext row col
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Fintype.sum_option]
    cases row with
    | none => cases col <;> simp [core, zeroSum]
    | some left => cases col with
      | none => simp [core, zeroSum]
      | some right =>
        by_cases same : left = right
        · subst right
          simp [core, square, diagSum]
        · have cross : ∑ col, char (col - left) * char (col - right) = -1 := character_correlation oddChar left right same
          simp [core, square, same, cross]
  · ext row col
    cases row with
    | none => cases col with
      | none => change 0 = side * 0; simp
      | some right => change side = side * 1; simp
    | some left => cases col with
      | none => change 1 = side * side; exact square.symm
      | some right =>
        change char (left - right) = char (-1) * char (right - left)
        rw [← map_mul]; congr 1; ring

lemma conference_entries {Index : Type*} [DecidableEq Index] {core : Matrix Index Index ℤ}
    (diag : ∀ row, core row row = 0) (off : ∀ row col, row ≠ col → core row col = 1 ∨ core row col = -1) :
    (∀ row col, (core + 1) row col = 1 ∨ (core + 1) row col = -1) ∧
    (∀ row col, (core - 1) row col = 1 ∨ (core - 1) row col = -1) := by
  constructor <;> intro row col <;> by_cases same : row = col
  · subst col; simp [Matrix.one_apply, diag]
  · simpa [Matrix.one_apply, same] using off row col same
  · subst col; simp [Matrix.one_apply, diag]
  · simpa [Matrix.one_apply, same] using off row col same

lemma from_skew {Index : Type*} [Fintype Index] [DecidableEq Index] {weight : ℕ}
    (size : Fintype.card Index = weight + 1) {core : Matrix Index Index ℤ}
    (diag : ∀ row, core row row = 0) (off : ∀ row col, row ≠ col → core row col = 1 ∨ core row col = -1)
    (gram : core * core.transpose = (weight : ℤ) • 1) (skew : core.transpose = -core) :
    ∃ table : Matrix (Fin (weight + 1)) (Fin (weight + 1)) ℤ, IsHadamardMatrix table := by
  apply reindex_witness size (core + 1) (conference_entries diag off).1
  simp only [Matrix.transpose_add, Matrix.transpose_one, add_mul, mul_add, gram, Matrix.one_mul, Matrix.mul_one]
  rw [skew, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  abel

lemma from_symmetric {Index : Type*} [Fintype Index] [DecidableEq Index] {weight : ℕ}
    (size : Fintype.card Index = weight + 1) {core : Matrix Index Index ℤ}
    (diag : ∀ row, core row row = 0) (off : ∀ row col, row ≠ col → core row col = 1 ∨ core row col = -1)
    (gram : core * core.transpose = (weight : ℤ) • 1) (symm : core.transpose = core) :
    ∃ table : Matrix (Fin (2 * (weight + 1))) (Fin (2 * (weight + 1))) ℤ, IsHadamardMatrix table := by
  obtain ⟨plus, minus⟩ := conference_entries diag off
  apply reindex_witness (Index := Index ⊕ Index) (by simp [size]; omega)
    (Matrix.fromBlocks (core + 1) (core - 1) (core - 1) (-(core + 1))) (doubled_signs plus minus)
  apply doubled_blocks
  · simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, add_mul, mul_add,
      sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, gram]
    push_cast
    rw [show (2 : ℤ) * (weight : ℤ) + 2 = weight + weight + 1 + 1 by ring]
    simp only [add_smul, one_smul]
    abel
  · simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, symm, add_mul,
      mul_add, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel

lemma paley_orders {weight : ℕ} (power : IsPrimePow weight) (odd : weight % 2 = 1) :
    (weight % 4 = 3 → ∃ table : Matrix (Fin (weight + 1)) (Fin (weight + 1)) ℤ, IsHadamardMatrix table) ∧
    (weight % 4 = 1 → ∃ table : Matrix (Fin (2 * (weight + 1))) (Fin (2 * (weight + 1))) ℤ, IsHadamardMatrix table) := by
  classical
  obtain ⟨prime, exponent, hp, he, value⟩ := (isPrimePow_nat_iff weight).mp power
  letI : Fact prime.Prime := ⟨hp⟩
  letI : Fintype (GaloisField prime exponent) := Fintype.ofFinite _
  have card : Fintype.card (GaloisField prime exponent) = weight := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card prime exponent he.ne', value]
  have oddChar : ringChar (GaloisField prime exponent) ≠ 2 := by
    intro hh
    have parity := FiniteField.even_card_of_char_two hh
    omega
  obtain ⟨core, diag, off, gram, trans⟩ := paley_conference (GaloisField prime exponent) oddChar
  rw [card] at gram
  rw [quadraticChar_neg_one oddChar, card] at trans
  have size : Fintype.card (Option (GaloisField prime exponent)) = weight + 1 := by simp [card]
  constructor <;> intro modFour
  · rw [ZMod.χ₄_nat_three_mod_four modFour, neg_one_smul] at trans
    exact from_skew size diag off gram trans
  · rw [ZMod.χ₄_nat_one_mod_four modFour, one_smul] at trans
    exact from_symmetric size diag off gram trans

lemma plotkin_equality {Rows Cols : Type*} [Fintype Rows] [Fintype Cols] [DecidableEq Rows]
    (entries : Rows → Cols → ℤ) (anchor : Cols) (constant : ∀ row, entries row anchor = 1)
    (upper : ∀ left right, (∑ col, entries left col * entries right col) ≤
      if left = right then (Fintype.card Rows : ℤ) else 0) :
    ∀ left right, (∑ col, entries left col * entries right col) =
      if left = right then (Fintype.card Rows : ℤ) else 0 := by
  classical
  let dot (left right : Rows) := ∑ col, entries left col * entries right col
  let bound (left right : Rows) : ℤ := if left = right then Fintype.card Rows else 0
  have energy : ∑ left, ∑ right, dot left right = ∑ col, (∑ row, entries row col) ^ 2 := by
    calc
      _ = ∑ left, ∑ col, ∑ right, entries left col * entries right col := by
        apply Finset.sum_congr rfl; intro left _; exact Finset.sum_comm
      _ = ∑ col, ∑ left, ∑ right, entries left col * entries right col := Finset.sum_comm
      _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  have floor : (Fintype.card Rows : ℤ) ^ 2 ≤ ∑ left, ∑ right, dot left right := by
    rw [energy]
    have term := Finset.single_le_sum (s := (univ : Finset Cols))
      (f := fun col => (∑ row, entries row col) ^ 2) (fun col _ => sq_nonneg _) (mem_univ anchor)
    simpa [constant] using term
  have total : ∑ left, ∑ right, bound left right = (Fintype.card Rows : ℤ) ^ 2 := by
    simp [bound, pow_two]
  have nonneg (left right : Rows) : 0 ≤ bound left right - dot left right := sub_nonneg.mpr (upper left right)
  have rowNonneg (left : Rows) := Finset.sum_nonneg (s := (univ : Finset Rows)) (fun right _ => nonneg left right)
  have vanish : ∑ left, ∑ right, (bound left right - dot left right) = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg fun left _ => rowNonneg left)
    simp only [Finset.sum_sub_distrib, total]
    omega
  intro left right
  have rowZero := (Finset.sum_eq_zero_iff_of_nonneg (fun row _ => rowNonneg row)).mp vanish left (mem_univ left)
  have exactEntry := (Finset.sum_eq_zero_iff_of_nonneg (fun col _ => nonneg left col)).mp rowZero right (mem_univ right)
  exact (sub_eq_zero.mp exactEntry).symm

lemma code_witness {index : ℕ} (positive : 0 < index)
    (code : Fin (4 * index) → Fin (4 * index - 1) → Bool)
    (distance : ∀ left right, left ≠ right → 2 * index ≤ (univ.filter fun col => code left col ≠ code right col).card) :
    ∃ table : Matrix (Fin (4 * index)) (Fin (4 * index)) ℤ, IsHadamardMatrix table := by
  classical
  let sign (bit : Bool) : ℤ := if bit then -1 else 1
  let entries (row : Fin (4 * index)) (col : Option (Fin (4 * index - 1))) : ℤ :=
    match col with | none => 1 | some coord => sign (code row coord)
  have product (first second : Bool) : sign first * sign second =
      1 - 2 * (if first ≠ second then 1 else 0) := by cases first <;> cases second <;> decide
  have weight (left right : Fin (4 * index)) : (∑ col, entries left col * entries right col) =
      ((4 * index : ℕ) : ℤ) - 2 * ((univ.filter fun col => code left col ≠ code right col).card : ℤ) := by
    rw [Fintype.sum_option]
    simp only [entries, one_mul, product, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
    omega
  have upper (left right : Fin (4 * index)) : (∑ col, entries left col * entries right col) ≤
      if left = right then (Fintype.card (Fin (4 * index)) : ℤ) else 0 := by
    rw [weight]; by_cases same : left = right
    · subst right; simp
    · rw [if_neg same]; have hh := distance left right same; omega
  have exactDot := plotkin_equality entries none (fun _ => rfl) upper
  have size : Fintype.card (Option (Fin (4 * index - 1))) = 4 * index := by simp; omega
  let perm := (Fintype.equivFinOfCardEq size).symm
  let table : Matrix (Fin (4 * index)) (Fin (4 * index)) ℤ := fun row col => entries row (perm col)
  refine ⟨table, ?_, ?_⟩
  · intro row col
    change entries row (perm col) = 1 ∨ entries row (perm col) = -1
    cases perm col with
    | none => exact Or.inl rfl
    | some coord => cases hh : code row coord <;> simp [entries, sign, hh]
  · ext left right
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    change (∑ col, entries left (perm col) * entries right (perm col)) = _
    rw [Equiv.sum_comp perm (fun col => entries left col * entries right col)]
    by_cases same : left = right <;> simpa [same] using exactDot left right

lemma sign_tables_finite (order : ℕ) : Finite {table : Matrix (Fin order) (Fin order) ℤ // IsHadamardMatrix table} := by
  let encode (table : {table : Matrix (Fin order) (Fin order) ℤ // IsHadamardMatrix table}) :=
    fun row col => decide (table.val row col = 1)
  apply Finite.of_injective encode
  intro first second same
  apply Subtype.ext
  ext row col
  have agree := congrFun (congrFun same row) col
  change decide (first.val row col = 1) = decide (second.val row col = 1) at agree
  rcases first.property.1 row col with hf | hf <;> rcases second.property.1 row col with hs | hs <;>
    simp [hf, hs] at agree ⊢

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007299.main := by
  intro archive tail index
  have witness (order : ℕ) : ∃ table : Matrix (Fin (4 * order)) (Fin (4 * order)) ℤ, IsHadamardMatrix table := by
    induction order using Nat.strong_induction_on with
    | h order earlier =>
      by_cases zero : order = 0
      · subst order
        exact ⟨0, fun row => Fin.elim0 row, by ext row; exact Fin.elim0 row⟩
      rcases Nat.even_or_odd order with even | odd
      · obtain ⟨half, value⟩ := even
        obtain ⟨prior, valid⟩ := earlier half (by omega)
        rw [show 4 * order = 2 * (4 * half) by omega]
        exact doubling valid
      · have parity := Nat.odd_iff.mp odd
        by_cases largeField : IsPrimePow (4 * order - 1)
        · have result := (paley_orders largeField (by omega)).1 (by omega)
          rwa [show 4 * order - 1 + 1 = 4 * order by omega] at result
        by_cases smallField : IsPrimePow (2 * order - 1)
        · have result := (paley_orders smallField (by omega)).2 (by omega)
          rwa [show 2 * (2 * order - 1 + 1) = 4 * order by omega] at result
        by_cases bounded : order ≤ 500
        · exact archive ⟨order, by omega⟩ odd largeField smallField
        · obtain ⟨code, distance⟩ := tail order (by omega) odd largeField smallField
          exact code_witness (by omega) code distance
  obtain ⟨table, valid⟩ := witness index
  exact Nat.card_pos_iff.mpr ⟨⟨⟨table, valid⟩⟩, sign_tables_finite (4 * index)⟩

end OMA.R_oeis_a007299_R2
