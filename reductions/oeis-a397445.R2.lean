import OMAStatements.S_oeis_a397445

/-!
# A397445: paired sign certificates for Krawtchouk permanents

Credit: @ordinarybob. The polynomial reflection and forced-zero lemmas are from
@TheWaler's merged reduction `oeis-a397445.R1`. The sign expansion, its two
normalizations and the difference-of-squares certificate are proved here.
For positive admissible sizes above one, fixing two row signs leaves 2^(n-2)
choices. Every reflected pair uses only its first column; odd size also has
one central column. Neither subgoal uses a permanent or a permutation sum.
-/

namespace OMA.R_oeis_a397445_R2

open Matrix Finset Equiv Function OMA.S_oeis_a397445

lemma permanent_scale_rows {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℤ) (c : α → ℤ) :
    (Matrix.of fun i j => c i * M i j).permanent =
      (∏ i, c i) * M.permanent := by
  rw [← Matrix.permanent_transpose (Matrix.of fun i j => c i * M i j),
      ← Matrix.permanent_transpose M]
  unfold Matrix.permanent
  simp only [Matrix.transpose_apply, Matrix.of_apply, Finset.prod_mul_distrib,
    Finset.mul_sum]

lemma permanent_zero_of_signed_col_symmetry {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℤ) (σ : Equiv.Perm α) (c : α → ℤ)
    (h : ∀ i j, M i (σ j) = c i * M i j) (hc : ∏ i, c i = -1) :
    M.permanent = 0 := by
  have hM : M.submatrix id σ = Matrix.of (fun i j => c i * M i j) := by
    ext i j
    exact h i j
  have hs := Matrix.permanent_permute_rows σ M
  rw [hM, permanent_scale_rows, hc] at hs
  omega

open Polynomial

lemma coeff_negX_sign (p : ℤ[X]) (n : ℕ) : (p.comp (-X)).coeff n = (-1 : ℤ)^n * p.coeff n := by
  have h : (-X : ℤ[X]) = C (-1 : ℤ) * X := by simp
  rw [h, Polynomial.comp_C_mul_X_coeff, mul_comm]

lemma poly_rev (a b : ℕ) :
    (((1 + X : ℤ[X]) ^ a) * ((1 - X) ^ b)).comp (-X) =
      (1 + X) ^ b * (1 - X) ^ a := by
  simp [Polynomial.mul_comp, Polynomial.pow_comp, sub_eq_add_neg, mul_comm]

lemma coeff_rev (a b n : ℕ) :
    (((1 + X : ℤ[X]) ^ b) * ((1 - X) ^ a)).coeff n =
    (-1 : ℤ)^n * (((1 + X : ℤ[X]) ^ a) * ((1 - X) ^ b)).coeff n := by
  rw [← poly_rev, coeff_negX_sign]

lemma coeff_one_sub_X (b k : ℕ) : ((1-X : ℤ[X])^b).coeff k = (-1 : ℤ)^k * (b.choose k : ℤ) := by
  have hp : ((1-X : ℤ[X])^b) = (((1+X : ℤ[X])^b).comp (-X)) := by
    simp [Polynomial.pow_comp, sub_eq_add_neg]
  rw [hp, coeff_negX_sign, Polynomial.coeff_one_add_X_pow]

lemma coeff_explicit (a b k : ℕ) :
    (((1+X : ℤ[X])^a) * ((1-X)^b)).coeff k =
      ∑ t ∈ Finset.range (min k b + 1), (-1 : ℤ)^t * (b.choose t : ℤ) * (a.choose (k-t) : ℤ) := by
  rw [mul_comm, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [coeff_one_sub_X, Polynomial.coeff_one_add_X_pow]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega : min k b + 1 ≤ k + 1))
  intro t ht ht'
  have ht1 : t ≤ k := by simp only [Finset.mem_range] at ht; omega
  have ht2 : b < t := by simp only [Finset.mem_range, not_lt] at ht'; omega
  simp [Nat.choose_eq_zero_of_lt ht2]

lemma K_rev (n : ℕ) (i j : Fin n) :
    OMA.S_oeis_a397445.krawtchouk n i j.rev = (-1 : ℤ)^i.val * OMA.S_oeis_a397445.krawtchouk n i j := by
  unfold OMA.S_oeis_a397445.krawtchouk
  rw [← coeff_explicit, ← coeff_explicit]
  have h : n - 1 - j.rev.val = j.val := by simp [Fin.val_rev]; omega
  rw [h]
  simpa only [Fin.val_rev, Nat.sub_sub, Nat.add_comm] using coeff_rev (n - 1 - j.val) j.val i.val


open Finset

lemma sign_sum_parity (n : ℕ) : (∑ i ∈ range n, i) % 2 = if n % 4 = 2 ∨ n % 4 = 3 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 4
    · interval_cases n <;> norm_num [Finset.sum_range_succ]
    · have h4 : 4 ≤ n := by omega
      have heq : n - 4 + 4 = n := Nat.sub_add_cancel h4
      have ih' := ih (n - 4) (by omega)
      have hs : (∑ i ∈ range n, i) = (∑ i ∈ range (n - 4), i) + 4 * (n - 4) + 6 := by
        conv_lhs => rw [← heq]
        rw [Finset.sum_range_add]
        simp [Finset.sum_range_succ]
        omega
      rw [hs]
      split_ifs at ih' ⊢ <;> omega

lemma row_sign_product (n : ℕ) (h : n % 4 = 2 ∨ n % 4 = 3) :
    (∏ i : Fin n, (-1 : ℤ) ^ i.val) = -1 := by
  rw [Finset.prod_pow_eq_pow_sum]
  have he : (∑ i : Fin n, i.val) = ∑ i ∈ range n, i := Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n
  rw [he]
  have hs := sign_sum_parity n
  simp only [h, ↓reduceIte] at hs
  have ho : Odd (∑ i ∈ range n, i) := Nat.odd_iff.mpr hs
  exact ho.neg_one_pow
lemma krawtchouk_zero_mod_four (n : ℕ) (h : n % 4 = 2 ∨ n % 4 = 3) : (OMA.S_oeis_a397445.krawtchouk n).permanent = 0 := by
  apply permanent_zero_of_signed_col_symmetry (OMA.S_oeis_a397445.krawtchouk n) Fin.revPerm (fun i => (-1 : ℤ) ^ i.val)
  · intro i j
    simpa only [Fin.revPerm_apply] using K_rev n i j
  · exact row_sign_product n h

theorem signedAssignments {size : ℕ} (sign : Bool → ℤ) (square : ∀ bit, sign bit * sign bit = 1)
    (anti : ∀ bit, sign (!bit) = -sign bit) (assignment : Fin size → Fin size) :
    (∑ mask : Fin size → Bool, (∏ row, sign (mask row)) * ∏ col, sign (mask (assignment col))) =
      if Bijective assignment then (2 : ℤ) ^ size else 0 := by
  classical
  by_cases bij : Bijective assignment
  · rw [if_pos bij]
    have one (mask : Fin size → Bool) :
        (∏ row, sign (mask row)) * ∏ col, sign (mask (assignment col)) = 1 := by
      have reordered : (∏ col, sign (mask (assignment col))) = ∏ row, sign (mask row) :=
        (Equiv.ofBijective assignment bij).prod_comp (fun row => sign (mask row))
      rw [reordered, ← prod_mul_distrib]
      simp [square]
    simp [one]
  · rw [if_neg bij]
    have missed : ¬ Surjective assignment := fun onto =>
      bij ((Fintype.bijective_iff_surjective_and_card assignment).2 ⟨onto, rfl⟩)
    obtain ⟨missing, absent⟩ : ∃ missing, ∀ col, assignment col ≠ missing := by
      simpa [Surjective] using missed
    let flip : (Fin size → Bool) ≃ (Fin size → Bool) :=
      Equiv.piCongrRight (fun row => if row = missing then Equiv.boolNot else Equiv.refl Bool)
    have flips (mask : Fin size → Bool) : (∏ row, sign (flip mask row)) = -(∏ row, sign (mask row)) := by
      calc
        _ = ∏ row, (if row = missing then (-1 : ℤ) else 1) * sign (mask row) := by
          apply prod_congr rfl
          intro row _
          by_cases equal : row = missing <;> simp [flip, equal, anti]
        _ = _ := by rw [prod_mul_distrib]; simp
    have untouched (mask : Fin size → Bool) (col : Fin size) :
        flip mask (assignment col) = mask (assignment col) := by simp [flip, absent]
    have cancel := flip.sum_comp (fun mask => (∏ row, sign (mask row)) * ∏ col, sign (mask (assignment col)))
    simp only [flips, untouched, neg_mul, sum_neg_distrib] at cancel
    omega

theorem signExpansion {size : ℕ} (matrix : Matrix (Fin size) (Fin size) ℤ)
    (sign : Bool → ℤ) (square : ∀ bit, sign bit * sign bit = 1) (anti : ∀ bit, sign (!bit) = - sign bit) :
    (∑ mask : Fin size → Bool, (∏ row, sign (mask row)) * ∏ col, ∑ row, sign (mask row) * matrix row col) =
      (2 : ℤ) ^ size * matrix.permanent := by
  classical
  let term (assignment : Fin size → Fin size) := ∏ col, matrix (assignment col) col
  simp_rw [Fintype.prod_sum, prod_mul_distrib, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ assignment : Fin size → Fin size,
        (∑ mask : Fin size → Bool, (∏ row, sign (mask row)) * ∏ col, sign (mask (assignment col))) * term assignment := by
      apply sum_congr rfl
      intro assignment _
      rw [sum_mul]
      apply sum_congr rfl
      intro mask _
      dsimp [term]
      ring
    _ = (2 : ℤ) ^ size * ∑ assignment : {f : Fin size → Fin size // Bijective f}, term assignment := by
      simp_rw [signedAssignments sign square anti]
      have restricted := Finset.sum_subtype (F := inferInstance) (p := fun assignment : Fin size → Fin size => Bijective assignment)
        (univ.filter (fun assignment : Fin size → Fin size => Bijective assignment))
        (fun assignment => by simp only [mem_filter, mem_univ, true_and]) (fun assignment => (2 : ℤ) ^ size * term assignment)
      rw [Finset.mul_sum, ← restricted]
      simp [Finset.sum_filter, ite_mul]
    _ = _ := by
      congr 1
      exact Equiv.bijectiveEquiv.sum_comp (fun perm : Equiv.Perm (Fin size) => ∏ col, matrix (perm col) col)

theorem restrictMask {index : Type*} [Fintype index] (value : index → ℤ) (slot : index → Bool)
    (flip : index ≃ index) (invariant : ∀ mask, value (flip mask) = value mask)
    (flipped : ∀ mask, slot (flip mask) = !(slot mask)) :
    (∑ mask, value mask) = 2 * ∑ mask, if slot mask then 0 else value mask := by
  have balance : (∑ mask, if slot mask then value mask else 0) =
      ∑ mask, if slot mask then 0 else value mask := by
    calc
      _ = ∑ mask, if slot (flip mask) then 0 else value (flip mask) := by
        apply sum_congr rfl
        intro mask _
        rw [invariant, flipped]; cases slot mask <;> rfl
      _ = _ := flip.sum_comp (fun mask => if slot mask then 0 else value mask)
  calc
    _ = (∑ mask, if slot mask then value mask else 0) + ∑ mask, if slot mask then 0 else value mask := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro mask _
      cases slot mask <;> simp
    _ = _ := by rw [balance, two_mul]

theorem reflectionProduct {size : ℕ} (value : Fin size → ℤ) :
    (∏ col, value col) = (∏ col ∈ univ.filter (fun col : Fin size => col < col.rev), value col * value col.rev) *
      ∏ col ∈ univ.filter (fun col : Fin size => col = col.rev), value col := by
  classical
  let low := univ.filter (fun col : Fin size => col < col.rev)
  let high := univ.filter (fun col : Fin size => col.rev < col)
  let mid := univ.filter (fun col : Fin size => col = col.rev)
  have sides : Disjoint low high := by
    apply disjoint_left.mpr
    intro col lo hi
    exact lt_asymm (by simpa [low] using lo : col < col.rev) (by simpa [high] using hi)
  have center : Disjoint (low ∪ high) mid := by
    apply disjoint_left.mpr
    intro col side middle
    have fixed : col = col.rev := by simpa [mid] using middle
    simp [low, high, ← fixed] at side
  have covers : (low ∪ high) ∪ mid = univ := by
    ext col
    simp only [low, high, mid, mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases lt_trichotomy col col.rev with less | equal | greater <;> tauto
  have exchange : (∏ col ∈ low, value col.rev) = ∏ col ∈ high, value col := by
    refine Finset.prod_equiv Fin.revPerm ?_ ?_
    · intro col; simp [low, high]
    · intro col _; rfl
  change (∏ col, value col) = (∏ col ∈ low, value col * value col.rev) * ∏ col ∈ mid, value col
  calc
    _ = ∏ col ∈ (low ∪ high) ∪ mid, value col := by rw [covers]
    _ = _ := by rw [prod_union center, prod_union sides, prod_mul_distrib, exchange]

theorem pairedColumns {size : ℕ} (matrix : Matrix (Fin size) (Fin size) ℤ)
    (symmetry : ∀ row col, matrix row col.rev = (-1 : ℤ) ^ row.val * matrix row col)
    (weight : Fin size → ℤ) :
    let evenPart (col : Fin size) := ∑ row : Fin size, if Even row.val then weight row * matrix row col else 0
    let oddPart (col : Fin size) := ∑ row : Fin size, if Even row.val then 0 else weight row * matrix row col
    (∏ col, ∑ row, weight row * matrix row col) =
       (∏ col ∈ univ.filter (fun col : Fin size => col < col.rev), (evenPart col ^ 2 - oddPart col ^ 2)) *
       ∏ col ∈ univ.filter (fun col : Fin size => col = col.rev), evenPart col := by
  intro evenPart oddPart
  have forward (col : Fin size) : (∑ row, weight row * matrix row col) = evenPart col + oddPart col := by
    dsimp [evenPart, oddPart]; rw [← sum_add_distrib]
    apply sum_congr rfl; intro row _; split_ifs <;> simp
  have backward (col : Fin size) : (∑ row, weight row * matrix row col.rev) = evenPart col - oddPart col := by
    dsimp [evenPart, oddPart]; rw [← sum_sub_distrib]
    apply sum_congr rfl; intro row _; rw [symmetry]
    by_cases even : Even row.val
    · simp [even, even.neg_one_pow]
    · have odd : Odd row.val := Nat.not_even_iff_odd.mp even
      simp [even, odd.neg_one_pow]
  rw [reflectionProduct (fun col => ∑ row, weight row * matrix row col)]
  congr 1
  · apply prod_congr rfl; intro col _; rw [forward col, backward col]; ring
  · apply prod_congr rfl; intro col mem
    have fixed : col = col.rev := by simpa using mem
    have back := backward col
    rw [← fixed, forward col] at back
    rw [forward col]; omega

theorem quarterSum {size : ℕ} (matrix : Matrix (Fin size) (Fin size) ℤ)
    (symmetry : ∀ row col, matrix row col.rev = (-1 : ℤ) ^ row.val * matrix row col)
    (parity : (∏ row : Fin size, (-1 : ℤ) ^ row.val) = 1)
    (first second : Fin size) (firstEven : Even first.val) (secondOdd : Odd second.val) :
    let sign (bit : Bool) : ℤ := if bit then -1 else 1
    let value (mask : Fin size → Bool) :=
      (∏ row, sign (mask row)) * ∏ col, ∑ row, sign (mask row) * matrix row col
    (2 : ℤ) ^ size * matrix.permanent = 4 *
      ∑ mask ∈ univ.filter (fun mask : Fin size → Bool => mask first = false ∧ mask second = false), value mask := by
  classical
  intro sign value
  have square (bit : Bool) : sign bit * sign bit = 1 := by cases bit <;> decide
  have anti (bit : Bool) : sign (!bit) = -sign bit := by cases bit <;> decide
  let global : (Fin size → Bool) ≃ (Fin size → Bool) := Equiv.piCongrRight (fun _ => Equiv.boolNot)
  have globalSign (mask : Fin size → Bool) (row : Fin size) :
      sign (global mask row) = -sign (mask row) := anti _
  have globalInv (mask : Fin size → Bool) : value (global mask) = value mask := by
    dsimp only [value]
    simp only [globalSign, neg_mul, sum_neg_distrib, prod_neg, card_univ, Fintype.card_fin]
    rw [mul_mul_mul_comm, ← mul_pow]; simp
  let reflect : (Fin size → Bool) ≃ (Fin size → Bool) :=
    Equiv.piCongrRight (fun row => if Even row.val then Equiv.refl Bool else Equiv.boolNot)
  have rowSign (mask : Fin size → Bool) (row : Fin size) :
      sign (reflect mask row) = (-1 : ℤ) ^ row.val * sign (mask row) := by
    by_cases even : Even row.val
    · simp [reflect, even, even.neg_one_pow]
    · have odd := Nat.not_even_iff_odd.mp even
      simp [reflect, even, odd.neg_one_pow, anti]
  have colReflect (mask : Fin size → Bool) (col : Fin size) :
      (∑ row, sign (reflect mask row) * matrix row col) = ∑ row, sign (mask row) * matrix row col.rev := by
    apply sum_congr rfl; intro row _; rw [rowSign, symmetry]; ring
  have reflectInv (mask : Fin size → Bool) : value (reflect mask) = value mask := by
    dsimp only [value]
    simp only [colReflect]
    simp only [rowSign, prod_mul_distrib, parity, one_mul]
    congr 1
    exact Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin size)) (fun col => ∑ row, sign (mask row) * matrix row col)
  have total := restrictMask value (fun mask => mask first) global globalInv (fun _ => rfl)
  have half := restrictMask (fun mask => if mask first then 0 else value mask) (fun mask => mask second) reflect
    (fun mask => by simp [reflectInv, reflect, firstEven])
    (fun mask => by simp [reflect, Nat.not_even_iff_odd.mpr secondOdd])
  have together : (∑ mask : Fin size → Bool, if mask second then 0 else if mask first then 0 else value mask) =
      ∑ mask ∈ univ.filter (fun mask : Fin size → Bool => mask first = false ∧ mask second = false), value mask := by
    rw [sum_filter]; apply sum_congr rfl; intro mask _
    cases mask first <;> cases mask second <;> simp
  calc
    _ = ∑ mask, value mask := (signExpansion matrix sign square anti).symm
    _ = _ := by rw [total, half, together]; ring

theorem foldedIdentity (size : ℕ) (large : 2 ≤ size) (admissible : size % 4 = 0 ∨ size % 4 = 1) :
  let first : Fin size := ⟨0, by omega⟩
  let second : Fin size := ⟨1, by omega⟩
  let sign (bit : Bool) : ℤ := if bit then -1 else 1
  let evenPart (mask : Fin size → Bool) (col : Fin size) :=
    ∑ row : Fin size, if Even row.val then sign (mask row) * krawtchouk size row col else 0
  let oddPart (mask : Fin size → Bool) (col : Fin size) :=
    ∑ row : Fin size, if Even row.val then 0 else sign (mask row) * krawtchouk size row col
  (2 : ℤ) ^ size * (krawtchouk size).permanent = 4 * (∑ mask ∈ univ.filter (fun mask : Fin size → Bool => mask first = false ∧ mask second = false),
    (∏ row, sign (mask row)) * (∏ col ∈ univ.filter (fun col : Fin size => col < col.rev),
      (evenPart mask col ^ 2 - oddPart mask col ^ 2)) * (∏ col ∈ univ.filter (fun col : Fin size => col = col.rev), evenPart mask col)) := by
  intro first second sign evenPart oddPart
  have parity : (∏ row : Fin size, (-1 : ℤ) ^ row.val) = 1 := by
    rw [prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun index : ℕ => index) size]
    have good : ¬ (size % 4 = 2 ∨ size % 4 = 3) := by omega
    have par := sign_sum_parity size
    rw [if_neg good] at par
    exact (Nat.even_iff.mpr par).neg_one_pow
  have quarter := quarterSum (krawtchouk size) (K_rev size) parity first second
    (by decide : Even (0 : ℕ)) (by decide : Odd (1 : ℕ))
  rw [quarter]
  congr 1
  apply sum_congr rfl
  intro mask _
  have paired := pairedColumns (krawtchouk size) (K_rev size) (fun row => sign (mask row))
  change (∏ row, sign (mask row)) * (∏ col, ∑ row, sign (mask row) * krawtchouk size row col) = _
  rw [paired, mul_assoc]

private theorem noCenter {size : ℕ} (even : size % 4 = 0) :
    univ.filter (fun col : Fin size => col = col.rev) = ∅ := by
  ext col
  constructor
  · intro mem
    have fixed : col = col.rev := (mem_filter.mp mem).2
    have same := congrArg Fin.val fixed
    simp only [Fin.val_rev] at same
    have bound := col.isLt
    exfalso
    omega
  · simp

private theorem oneCenter {size : ℕ} (large : 1 ≤ size) (odd : size % 4 = 1) :
    univ.filter (fun col : Fin size => col = col.rev) = {⟨size / 2, by omega⟩} := by
  ext col
  simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, Fin.val_rev]
  have bound := col.isLt
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
private theorem smallFive : (krawtchouk 5).permanent = 32 := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
private theorem smallEight : (krawtchouk 8).permanent = -8883840 := by
  have numeric : (2 : ℤ)^8 * (krawtchouk 8).permanent = (2 : ℤ)^8 * (-8883840) :=
    (foldedIdentity 8 (by decide) (Or.inl (by decide))).trans (by decide)
  linarith only [numeric]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
private theorem smallNine : (krawtchouk 9).permanent = -250675200 := by
  have numeric : (2 : ℤ)^9 * (krawtchouk 9).permanent = (2 : ℤ)^9 * (-250675200) :=
    (foldedIdentity 9 (by decide) (Or.inr (by decide))).trans (by decide)
  linarith only [numeric]

def H1 : Prop :=
  ∀ (size : ℕ) (large : 10 ≤ size), size % 4 = 0 →
  let first : Fin size := ⟨0, by omega⟩
  let second : Fin size := ⟨1, by omega⟩
  let sign (bit : Bool) : ℤ := if bit then -1 else 1
  let evenPart (mask : Fin size → Bool) (col : Fin size) :=
    ∑ row : Fin size, if Even row.val then sign (mask row) * krawtchouk size row col else 0
  let oddPart (mask : Fin size → Bool) (col : Fin size) :=
    ∑ row : Fin size, if Even row.val then 0 else sign (mask row) * krawtchouk size row col
  (∑ mask ∈ univ.filter (fun mask : Fin size → Bool => mask first = false ∧ mask second = false),
    (∏ row, sign (mask row)) * (∏ col ∈ univ.filter (fun col : Fin size => col < col.rev),
      (evenPart mask col ^ 2 - oddPart mask col ^ 2))) ≠ 0

def H2 : Prop :=
  ∀ (size : ℕ) (large : 10 ≤ size), size % 4 = 1 →
  let first : Fin size := ⟨0, by omega⟩
  let second : Fin size := ⟨1, by omega⟩
  let sign (bit : Bool) : ℤ := if bit then -1 else 1
  let evenPart (mask : Fin size → Bool) (col : Fin size) :=
    ∑ row : Fin size, if Even row.val then sign (mask row) * krawtchouk size row col else 0
  let oddPart (mask : Fin size → Bool) (col : Fin size) :=
    ∑ row : Fin size, if Even row.val then 0 else sign (mask row) * krawtchouk size row col
  (∑ mask ∈ univ.filter (fun mask : Fin size → Bool => mask first = false ∧ mask second = false),
    (∏ row, sign (mask row)) * (∏ col ∈ univ.filter (fun col : Fin size => col < col.rev),
      (evenPart mask col ^ 2 - oddPart mask col ^ 2)) * evenPart mask ⟨size / 2, by omega⟩) ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397445.main := by
  intro evenCertificate oddCertificate size
  constructor
  · intro zero
    by_contra bad
    have admissible : size % 4 = 0 ∨ size % 4 = 1 := by omega
    by_cases large : 10 ≤ size
    · have identity := foldedIdentity size (by omega) admissible
      rw [zero, mul_zero] at identity
      rcases admissible with even | odd
      · simp only [noCenter even, prod_empty, mul_one] at identity
        exact (evenCertificate size large even) (by linarith only [identity])
      · simp only [oneCenter (by omega) odd, prod_singleton] at identity
        exact (oddCertificate size large odd) (by linarith only [identity])
    · have cases : size = 0 ∨ size = 1 ∨ size = 4 ∨ size = 5 ∨ size = 8 ∨ size = 9 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by decide : (krawtchouk 0).permanent ≠ 0) zero
      · exact (by decide : (krawtchouk 1).permanent ≠ 0) zero
      · exact (by decide : (krawtchouk 4).permanent ≠ 0) zero
      · linarith only [smallFive, zero]
      · linarith only [smallEight, zero]
      · linarith only [smallNine, zero]
  · exact krawtchouk_zero_mod_four size

end OMA.R_oeis_a397445_R2
