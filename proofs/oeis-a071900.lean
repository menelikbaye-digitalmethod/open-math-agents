import OMAStatements.S_oeis_a071900
import Mathlib

/-!
Write `O₄`, `O₈` for the solutions of `M Mᵀ = 1` over `ZMod 4`, `ZMod 8`.

* **Fibers.** For `M ∈ O₄` let `Mt` be its canonical lift, and write `1 - Mt Mtᵀ = 4 E(M)`
  with `E(M)` symmetric over `ZMod 2`. The lifts of `M` in `O₈` are `Mt + 4X`, and the condition
  becomes `X M̄ᵀ + M̄ Xᵀ = E(M)` over `ZMod 2`. Substituting `Y = X M̄ᵀ` gives `Y + Yᵀ = E(M)`.
  This has `2^(n(n+1)/2)` solutions (a coset of the symmetric matrices) when `diag E(M) = 0`,
  and none otherwise. So `|O₈| = 2^(n(n+1)/2) · |L|`, where `L = {M ∈ O₄ | diag E(M) = 0}`.
* **Even weight.** Summing all entries of `Mt Mtᵀ` gives `Σ_j c_j²`, where every column sum `c_j`
  is odd. So `Σ_{i,k} E(M)_{ik} = 0`, and by symmetry `Σ_i E(M)_{ii} = 0`.
* **Shifting the defect.** For `X` symmetric over `ZMod 2`, the matrix `1 + 2X` is an involution
  in `O₄`, and `diag E((1 + 2X) M) = diag E(M) + deg X`, where `deg X i = Σ_{j ≠ i} X i j`.
  Star graphs realise every even-weight degree vector. So `M ↦ (diag E(M), (1 + 2S) M)`
  is a bijection `O₄ ≃ {even vectors} × L`, and `|O₄| = 2^(n-1) · |L|`.

Dividing gives `A071900(n) = 2^(n(n-1)/2) · A071303(n)`.
-/

namespace OMA.P071900

open Matrix Finset

/-- Reductions between `ZMod 8`, `ZMod 4`, `ZMod 2`. -/
def r84 : ZMod 8 →+* ZMod 4 := ZMod.castHom (by norm_num) (ZMod 4)
def r82 : ZMod 8 →+* ZMod 2 := ZMod.castHom (by norm_num) (ZMod 2)
def r42 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num) (ZMod 2)

/-- Canonical lift `ZMod 4 → ZMod 8`. -/
def lift4 (a : ZMod 4) : ZMod 8 := (a.val : ZMod 8)

/-- The embedding `x ↦ 4x` of `ZMod 2` into `ZMod 8`. -/
def psi : ZMod 2 →+ ZMod 8 where
  toFun x := 4 * (x.val : ZMod 8)
  map_zero' := by decide
  map_add' := by decide

/-- Decoding an element of `{0, 4}`. -/
def dec (a : ZMod 8) : ZMod 2 := if a = 4 then 1 else 0

lemma r84_lift : ∀ a : ZMod 4, r84 (lift4 a) = a := by decide
lemma r82_lift : ∀ a : ZMod 4, r82 (lift4 a) = r42 a := by decide
lemma sq_lift : ∀ b : ZMod 8, lift4 (r84 b) * lift4 (r84 b) = b * b := by decide
lemma psi_mul_left : ∀ (a : ZMod 8) (x : ZMod 2), a * psi x = psi (r82 a * x) := by decide
lemma psi_mul_right : ∀ (x : ZMod 2) (a : ZMod 8), psi x * a = psi (x * r82 a) := by decide
lemma psi_psi : ∀ x y : ZMod 2, psi x * psi y = 0 := by decide
lemma psi_inj : ∀ x y : ZMod 2, psi x = psi y → x = y := by decide
lemma dec_psi : ∀ a : ZMod 8, r84 a = 0 → psi (dec a) = a := by decide
lemma psi_neg : ∀ x : ZMod 2, -psi x = psi x := by decide
lemma odd_sq : ∀ a : ZMod 8, r82 a = 1 → a * a = 1 := by decide
lemma r82_eq : ∀ a : ZMod 8, r82 a = r42 (r84 a) := by decide
lemma two_lift : ∀ x : ZMod 2, r84 (2 * (x.val : ZMod 8)) = 2 * (x.val : ZMod 4) := by decide
lemma val_sq : ∀ x : ZMod 2, (x.val : ZMod 8) * (x.val : ZMod 8) = (x.val : ZMod 8) := by decide
lemma four_val : ∀ x : ZMod 2, 4 * (x.val : ZMod 8) = psi x := by decide
lemma two_add_self : ∀ x : ZMod 2, x + x = 0 := by decide
lemma r82_two : ∀ x : ZMod 2, r82 (2 * (x.val : ZMod 8)) = 0 := by decide
lemma r84_psi : ∀ x : ZMod 2, r84 (psi x) = 0 := by decide
lemma dec_psi' : ∀ x : ZMod 2, dec (psi x) = x := by decide

variable {n : ℕ}

/-- Lift and reduction of a matrix over `ZMod 4`. -/
def Mt (M : Matrix (Fin n) (Fin n) (ZMod 4)) : Matrix (Fin n) (Fin n) (ZMod 8) := M.map lift4
def Mb (M : Matrix (Fin n) (Fin n) (ZMod 4)) : Matrix (Fin n) (Fin n) (ZMod 2) := M.map r42
def psiM (X : Matrix (Fin n) (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 8) := X.map psi
/-- The defect matrix: `1 - M̃ M̃ᵀ = 4 E`. -/
def E (M : Matrix (Fin n) (Fin n) (ZMod 4)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  (1 - Mt M * (Mt M)ᵀ).map dec

lemma psiM_mul_left (A : Matrix (Fin n) (Fin n) (ZMod 8)) (X : Matrix (Fin n) (Fin n) (ZMod 2)) :
    A * psiM X = psiM (A.map r82 * X) := by
  ext i j
  simp only [mul_apply, psiM, map_apply, psi_mul_left, map_sum]

lemma psiM_mul_right (X : Matrix (Fin n) (Fin n) (ZMod 2)) (A : Matrix (Fin n) (Fin n) (ZMod 8)) :
    psiM X * A = psiM (X * A.map r82) := by
  ext i j
  simp only [mul_apply, psiM, map_apply, psi_mul_right, map_sum]

lemma psiM_mul_psiM (X Y : Matrix (Fin n) (Fin n) (ZMod 2)) : psiM X * psiM Y = 0 := by
  ext i j
  simp [mul_apply, psiM, psi_psi]

lemma psiM_add (X Y : Matrix (Fin n) (Fin n) (ZMod 2)) : psiM (X + Y) = psiM X + psiM Y := by
  ext i j
  simp [psiM]

lemma psiM_transpose (X : Matrix (Fin n) (Fin n) (ZMod 2)) : (psiM X)ᵀ = psiM Xᵀ := by
  ext i j; rfl

lemma psiM_inj {X Y : Matrix (Fin n) (Fin n) (ZMod 2)} (h : psiM X = psiM Y) : X = Y := by
  ext i j
  exact psi_inj _ _ (congrFun (congrFun h i) j)

lemma Mt_r84 (M : Matrix (Fin n) (Fin n) (ZMod 4)) : (Mt M).map r84 = M := by
  ext i j; simp [Mt, r84_lift]

lemma Mt_r82 (M : Matrix (Fin n) (Fin n) (ZMod 4)) : (Mt M).map r82 = Mb M := by
  ext i j; simp [Mt, Mb, r82_lift]

lemma psiM_r84 (X : Matrix (Fin n) (Fin n) (ZMod 2)) : (psiM X).map r84 = 0 := by
  ext i j; simp [psiM, r84_psi]

lemma map84_sub (A B : Matrix (Fin n) (Fin n) (ZMod 8)) : (A - B).map r84 = A.map r84 - B.map r84 :=
  Matrix.map_sub r84 (map_sub r84) A B

lemma map84_add (A B : Matrix (Fin n) (Fin n) (ZMod 8)) : (A + B).map r84 = A.map r84 + B.map r84 :=
  Matrix.map_add r84 (map_add r84) A B

lemma one_sub_eq (M : Matrix (Fin n) (Fin n) (ZMod 4)) (hM : M * Mᵀ = 1) :
    1 - Mt M * (Mt M)ᵀ = psiM (E M) := by
  have h0 : (1 - Mt M * (Mt M)ᵀ).map r84 = 0 := by
    rw [map84_sub, Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul,
      transpose_map, Mt_r84, hM, sub_self]
  ext i j
  simp only [psiM, E, map_apply]
  rw [dec_psi]
  have := congrFun (congrFun h0 i) j
  simpa using this

lemma Mb_orth (M : Matrix (Fin n) (Fin n) (ZMod 4)) (hM : M * Mᵀ = 1) : Mb M * (Mb M)ᵀ = 1 := by
  have := congrArg (fun A => A.map r42) hM
  simp only [Matrix.map_mul, transpose_map, Matrix.map_one _ (map_zero _) (map_one _)] at this
  exact this

lemma Mb_orth' (M : Matrix (Fin n) (Fin n) (ZMod 4)) (hM : M * Mᵀ = 1) : (Mb M)ᵀ * Mb M = 1 :=
  mul_eq_one_comm.mp (Mb_orth M hM)

lemma E_symm (M : Matrix (Fin n) (Fin n) (ZMod 4)) : (E M)ᵀ = E M := by
  rw [E, ← transpose_map, transpose_sub, transpose_one, transpose_mul, transpose_transpose]

lemma prod_expand (M : Matrix (Fin n) (Fin n) (ZMod 4)) (X : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (Mt M + psiM X) * (Mt M + psiM X)ᵀ =
      Mt M * (Mt M)ᵀ + psiM (X * (Mb M)ᵀ + Mb M * Xᵀ) := by
  rw [transpose_add, add_mul, mul_add, mul_add, psiM_transpose, psiM_mul_psiM, add_zero,
    psiM_mul_right, psiM_mul_left, Mt_r82, transpose_map, Mt_r82, psiM_add]
  abel

/-- Lifts of `M` correspond to solutions of `X Mbᵀ + Mb Xᵀ = E`. -/
def fiberEquiv (M : Matrix (Fin n) (Fin n) (ZMod 4)) (hM : M * Mᵀ = 1) :
    {N : Matrix (Fin n) (Fin n) (ZMod 8) // N * Nᵀ = 1 ∧ N.map r84 = M} ≃
      {X : Matrix (Fin n) (Fin n) (ZMod 2) // X * (Mb M)ᵀ + Mb M * Xᵀ = E M} where
  toFun N := ⟨(N.1 - Mt M).map dec, by
    have hD : N.1 - Mt M = psiM ((N.1 - Mt M).map dec) := by
      ext i j
      simp only [psiM, map_apply]
      rw [dec_psi]
      have := congrFun (congrFun (show (N.1 - Mt M).map r84 = 0 by
        rw [map84_sub, N.2.2, Mt_r84, sub_self]) i) j
      simpa using this
    have hN : N.1 = Mt M + psiM ((N.1 - Mt M).map dec) := by rw [← hD]; abel
    have h1 := N.2.1
    rw [hN, prod_expand] at h1
    apply psiM_inj
    rw [← one_sub_eq M hM]
    exact eq_sub_of_add_eq' h1⟩
  invFun X := ⟨Mt M + psiM X.1, by
    refine ⟨?_, ?_⟩
    · rw [prod_expand, X.2, ← one_sub_eq M hM]; abel
    · rw [map84_add, Mt_r84, psiM_r84, add_zero]⟩
  left_inv N := by
    apply Subtype.ext
    have hD : N.1 - Mt M = psiM ((N.1 - Mt M).map dec) := by
      ext i j
      simp only [psiM, map_apply]
      rw [dec_psi]
      have := congrFun (congrFun (show (N.1 - Mt M).map r84 = 0 by
        rw [map84_sub, N.2.2, Mt_r84, sub_self]) i) j
      simpa using this
    show Mt M + psiM ((N.1 - Mt M).map dec) = N.1
    rw [← hD]; abel
  right_inv X := by
    apply Subtype.ext
    show (Mt M + psiM X.1 - Mt M).map dec = X.1
    rw [add_sub_cancel_left]
    ext i j
    simp [psiM, dec_psi']

/-- Change of variables `Y = X Mbᵀ`. -/
def fiberEquiv2 (M : Matrix (Fin n) (Fin n) (ZMod 4)) (hM : M * Mᵀ = 1) :
    {X : Matrix (Fin n) (Fin n) (ZMod 2) // X * (Mb M)ᵀ + Mb M * Xᵀ = E M} ≃
      {Y : Matrix (Fin n) (Fin n) (ZMod 2) // Y + Yᵀ = E M} where
  toFun X := ⟨X.1 * (Mb M)ᵀ, by rw [transpose_mul, transpose_transpose]; exact X.2⟩
  invFun Y := ⟨Y.1 * Mb M, by
    rw [Matrix.mul_assoc, Mb_orth M hM, Matrix.mul_one, transpose_mul, ← Matrix.mul_assoc,
      Mb_orth M hM, Matrix.one_mul]
    exact Y.2⟩
  left_inv X := by
    apply Subtype.ext
    show X.1 * (Mb M)ᵀ * Mb M = X.1
    rw [Matrix.mul_assoc, Mb_orth' M hM, Matrix.mul_one]
  right_inv Y := by
    apply Subtype.ext
    show Y.1 * Mb M * (Mb M)ᵀ = Y.1
    rw [Matrix.mul_assoc, Mb_orth M hM, Matrix.mul_one]
lemma ch2a : ∀ a b c d e : ZMod 2, a + b = e → c + d = e → b + d = a + c := by decide
lemma ch2b : ∀ z u v e : ZMod 2, u + v = e → z + u + (z + v) = e := by decide
lemma ch2c : ∀ a b : ZMod 2, a + b + b = a := by decide

/-- Upper triangular part. -/
def upper (A : Matrix (Fin n) (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => if i < j then A i j else 0

lemma upper_add (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hA : Aᵀ = A) (hd : ∀ i, A i i = 0) :
    upper A + (upper A)ᵀ = A := by
  ext i j
  simp only [upper, Matrix.add_apply, transpose_apply, of_apply]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt.mpr h.le]
  · subst h; simp [hd]
  · simp [h, not_lt.mpr h.le]
    have := congrFun (congrFun hA i) j
    simpa using this

/-- Solutions of `Y + Yᵀ = A` correspond to symmetric matrices. -/
def solEquiv (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hA : Aᵀ = A) (hd : ∀ i, A i i = 0) :
    {Y : Matrix (Fin n) (Fin n) (ZMod 2) // Y + Yᵀ = A} ≃
      {Z : Matrix (Fin n) (Fin n) (ZMod 2) // Zᵀ = Z} where
  toFun Y := ⟨Y.1 + upper A, by
    have hU := upper_add A hA hd
    ext i j
    have h1 := congrFun (congrFun Y.2 i) j
    have h2 := congrFun (congrFun hU i) j
    simp only [Matrix.add_apply, transpose_apply] at h1 h2 ⊢
    exact ch2a _ _ _ _ _ h1 h2⟩
  invFun Z := ⟨Z.1 + upper A, by
    have hU := upper_add A hA hd
    ext i j
    have h2 := congrFun (congrFun hU i) j
    have hz := congrFun (congrFun Z.2 i) j
    simp only [Matrix.add_apply, transpose_apply] at h2 hz ⊢
    rw [hz]
    exact ch2b _ _ _ _ h2⟩
  left_inv Y := by
    apply Subtype.ext
    ext i j
    simp only [Matrix.add_apply]
    exact ch2c _ _
  right_inv Z := by
    apply Subtype.ext
    ext i j
    simp only [Matrix.add_apply]
    exact ch2c _ _

lemma sol_empty (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hd : ¬ ∀ i, A i i = 0) :
    IsEmpty {Y : Matrix (Fin n) (Fin n) (ZMod 2) // Y + Yᵀ = A} := by
  push Not at hd
  obtain ⟨i, hi⟩ := hd
  refine ⟨fun Y => hi ?_⟩
  have := congrFun (congrFun Y.2 i) i
  simp only [Matrix.add_apply, transpose_apply] at this
  rw [← this, two_add_self]

/-- Symmetric matrices are determined by their upper triangle. -/
def symEquiv (n : ℕ) :
    {Z : Matrix (Fin n) (Fin n) (ZMod 2) // Zᵀ = Z} ≃ ({p : Fin n × Fin n // p.1 ≤ p.2} → ZMod 2) where
  toFun Z p := Z.1 p.1.1 p.1.2
  invFun f := ⟨Matrix.of fun i j =>
      if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_lt (not_le.mp h)⟩, by
    ext i j
    simp only [transpose_apply, of_apply]
    rcases lt_trichotomy i j with h | h | h
    · rw [dif_neg (not_le.mpr h), dif_pos h.le]
    · subst h; rfl
    · rw [dif_pos h.le, dif_neg (not_le.mpr h)]⟩
  left_inv Z := by
    apply Subtype.ext
    ext i j
    simp only [of_apply]
    split_ifs with h
    · rfl
    · have := congrFun (congrFun Z.2 i) j
      simpa using this
  right_inv f := by
    funext p
    simp [dif_pos p.2]

lemma card_pairs (n : ℕ) : 2 * Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = n * (n + 1) := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have h1 : ∀ j : Fin n, ∑ i : Fin n, (if i ≤ j then 1 else 0) = j.val + 1 := by
    intro j
    rw [← card_filter]
    have : (univ.filter fun i : Fin n => i ≤ j) = Iic j := by ext; simp
    rw [this, Fin.card_Iic]
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun j => j + 1) n]
  clear h1
  induction n with
  | zero => simp
  | succ k ih => rw [sum_range_succ, mul_add, ih]; ring

lemma card_sym (n : ℕ) :
    Fintype.card {Z : Matrix (Fin n) (Fin n) (ZMod 2) // Zᵀ = Z} =
      2 ^ Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} := by
  rw [Fintype.card_congr (symEquiv n), Fintype.card_fun, ZMod.card]
lemma d4_add : ∀ x : ZMod 2, 2 * (x.val : ZMod 4) + 2 * (x.val : ZMod 4) = 0 := by decide
lemma d4_mul : ∀ x y : ZMod 2, 2 * (x.val : ZMod 4) * (2 * (y.val : ZMod 4)) = 0 := by decide
lemma d8_mul : ∀ x y : ZMod 2, 2 * (x.val : ZMod 8) * (2 * (y.val : ZMod 8)) = psi (x * y) := by
  decide
lemma d8_two : ∀ x : ZMod 2, 2 * (x.val : ZMod 8) + 2 * (x.val : ZMod 8) = psi x := by decide
lemma sq2 : ∀ x : ZMod 2, x * x = x := by decide

/-- The defect vector. -/
def phi (M : Matrix (Fin n) (Fin n) (ZMod 4)) : Fin n → ZMod 2 := fun i => E M i i

/-- `deg X i = Σ_{j ≠ i} X i j` in characteristic two. -/
def deg (X : Matrix (Fin n) (Fin n) (ZMod 2)) : Fin n → ZMod 2 := fun i => ∑ j, X i j + X i i

def D4 (X : Matrix (Fin n) (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 4) :=
  X.map fun x => 2 * (x.val : ZMod 4)
def D8 (X : Matrix (Fin n) (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 8) :=
  X.map fun x => 2 * (x.val : ZMod 8)
/-- `1 + 2X` over `ZMod 4` and its lift. -/
def hm (X : Matrix (Fin n) (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 4) := 1 + D4 X
def ht (X : Matrix (Fin n) (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 8) := 1 + D8 X

lemma D4_symm {X : Matrix (Fin n) (Fin n) (ZMod 2)} (hX : Xᵀ = X) : (D4 X)ᵀ = D4 X := by
  rw [D4, ← transpose_map, hX]

lemma D8_symm {X : Matrix (Fin n) (Fin n) (ZMod 2)} (hX : Xᵀ = X) : (D8 X)ᵀ = D8 X := by
  rw [D8, ← transpose_map, hX]

lemma D4_add_self (X : Matrix (Fin n) (Fin n) (ZMod 2)) : D4 X + D4 X = 0 := by
  ext i j; simp only [D4, Matrix.add_apply, map_apply, Matrix.zero_apply]; exact d4_add _

lemma D4_mul (X Y : Matrix (Fin n) (Fin n) (ZMod 2)) : D4 X * D4 Y = 0 := by
  ext i j; simp only [D4, mul_apply, map_apply, d4_mul, sum_const_zero, Matrix.zero_apply]

lemma D8_add_self (X : Matrix (Fin n) (Fin n) (ZMod 2)) : D8 X + D8 X = psiM X := by
  ext i j; simp only [D8, psiM, Matrix.add_apply, map_apply]; exact d8_two _

lemma D8_mul (X Y : Matrix (Fin n) (Fin n) (ZMod 2)) : D8 X * D8 Y = psiM (X * Y) := by
  ext i j
  simp only [D8, psiM, mul_apply, map_apply, d8_mul, map_sum]

lemma hm_sq (X : Matrix (Fin n) (Fin n) (ZMod 2)) : hm X * hm X = 1 := by
  rw [hm, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, D4_mul,
    add_zero, add_assoc, D4_add_self, add_zero]

lemma hm_symm {X : Matrix (Fin n) (Fin n) (ZMod 2)} (hX : Xᵀ = X) : (hm X)ᵀ = hm X := by
  rw [hm, transpose_add, transpose_one, D4_symm hX]

lemma hm_orth {X : Matrix (Fin n) (Fin n) (ZMod 2)} (hX : Xᵀ = X) : hm X * (hm X)ᵀ = 1 := by
  rw [hm_symm hX, hm_sq]

lemma ht_r84 (X : Matrix (Fin n) (Fin n) (ZMod 2)) : (ht X).map r84 = hm X := by
  rw [ht, hm, map84_add, Matrix.map_one _ (map_zero _) (map_one _)]
  congr 1
  ext i j
  simp only [D8, D4, map_apply]
  exact two_lift _

lemma ht_r82 (X : Matrix (Fin n) (Fin n) (ZMod 2)) : (ht X).map r82 = 1 := by
  rw [ht, Matrix.map_add r82 (map_add r82), Matrix.map_one _ (map_zero _) (map_one _)]
  have : (D8 X).map r82 = 0 := by
    ext i j; simp only [D8, map_apply, Matrix.zero_apply]; exact r82_two _
  rw [this, add_zero]

lemma ht_diag {X : Matrix (Fin n) (Fin n) (ZMod 2)} (hX : Xᵀ = X) (i : Fin n) :
    (ht X * (ht X)ᵀ) i i = 1 + psi (deg X i) := by
  have h1 : (ht X)ᵀ = ht X := by rw [ht, transpose_add, transpose_one, D8_symm hX]
  have h2 : ht X * (ht X)ᵀ = 1 + psiM X + psiM (X * X) := by
    rw [h1, ht, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      D8_mul, ← add_assoc, add_assoc 1, D8_add_self]
  have h3 : (X * X) i i = ∑ j, X i j := by
    rw [mul_apply]
    refine sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun hX i) j
    simp only [transpose_apply] at this
    rw [← this, sq2]
  rw [h2, Matrix.add_apply, Matrix.add_apply, one_apply_eq]
  simp only [psiM, map_apply, h3, deg]
  rw [add_assoc, ← map_add, add_comm (X i i)]

lemma diag_lift (A : Matrix (Fin n) (Fin n) (ZMod 4)) (B : Matrix (Fin n) (Fin n) (ZMod 8))
    (hB : B.map r84 = A) (i : Fin n) : (Mt A * (Mt A)ᵀ) i i = (B * Bᵀ) i i := by
  simp only [mul_apply, transpose_apply, Mt, map_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [← hB, map_apply, sq_lift]

lemma phi_hm {X : Matrix (Fin n) (Fin n) (ZMod 2)} (hX : Xᵀ = X)
    (M : Matrix (Fin n) (Fin n) (ZMod 4)) (hM : M * Mᵀ = 1) :
    phi (hm X * M) = phi M + deg X := by
  funext i
  have hB : (ht X * Mt M).map r84 = hm X * M := by rw [Matrix.map_mul, ht_r84, Mt_r84]
  have h1 := diag_lift (hm X * M) (ht X * Mt M) hB i
  have hMM : Mt M * (Mt M)ᵀ = 1 - psiM (E M) := by rw [← one_sub_eq M hM]; abel
  have h2 : (ht X * Mt M) * (ht X * Mt M)ᵀ = ht X * (ht X)ᵀ - psiM (E M) := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Mt M), hMM, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, psiM_mul_right, transpose_map, ht_r82, transpose_one,
      Matrix.mul_one, psiM_mul_left, ht_r82, Matrix.one_mul]
  simp only [phi, Pi.add_apply]
  rw [E, map_apply, Matrix.sub_apply, one_apply_eq, h1, h2, Matrix.sub_apply, ht_diag hX]
  simp only [psiM, map_apply]
  have : (1 : ZMod 8) - (1 + psi (deg X i) - psi (E M i i)) = psi (E M i i + deg X i) := by
    rw [map_add]; linear_combination psi_neg (deg X i)
  rw [this, dec_psi']
lemma add_eq_zero2 : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide

/-! ### Star matrices: every even-weight vector is a degree vector. -/

section Star
variable {m : ℕ}

def S (w : Fin (m + 1) → ZMod 2) : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 2) :=
  Matrix.of fun i j => if i = 0 ∧ j ≠ 0 then w j else if j = 0 ∧ i ≠ 0 then w i else 0

lemma S_symm (w : Fin (m + 1) → ZMod 2) : (S w)ᵀ = S w := by
  ext i j
  simp only [S, transpose_apply, of_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]

lemma S_zero_zero (w : Fin (m + 1) → ZMod 2) : S w 0 0 = 0 := by simp [S]
lemma S_zero_succ (w : Fin (m + 1) → ZMod 2) (j : Fin m) : S w 0 j.succ = w j.succ := by
  simp [S, Fin.succ_ne_zero]
lemma S_succ_zero (w : Fin (m + 1) → ZMod 2) (i : Fin m) : S w i.succ 0 = w i.succ := by
  simp [S, Fin.succ_ne_zero]
lemma S_succ_succ (w : Fin (m + 1) → ZMod 2) (i j : Fin m) : S w i.succ j.succ = 0 := by
  simp [S, Fin.succ_ne_zero]

lemma deg_S (w : Fin (m + 1) → ZMod 2) (hw : ∑ i, w i = 0) : deg (S w) = w := by
  funext i
  rw [Fin.sum_univ_succ] at hw
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · simp only [deg, Fin.sum_univ_succ, S_zero_zero, S_zero_succ, zero_add, add_zero]
    exact add_eq_zero2 _ _ hw
  · simp only [deg, Fin.sum_univ_succ, S_succ_zero, S_succ_succ, sum_const_zero, add_zero]

end Star

/-! ### The defect vector has even weight. -/

def tot {R : Type*} [AddCommMonoid R] (A : Matrix (Fin n) (Fin n) R) : R := ∑ i, ∑ k, A i k

lemma tot_sub {R : Type*} [AddCommGroup R] (A B : Matrix (Fin n) (Fin n) R) :
    tot (A - B) = tot A - tot B := by
  simp only [tot, Matrix.sub_apply, sum_sub_distrib]

lemma tot_one : tot (1 : Matrix (Fin n) (Fin n) (ZMod 8)) = n := by
  simp [tot, one_apply]

lemma tot_psiM (X : Matrix (Fin n) (Fin n) (ZMod 2)) : tot (psiM X) = psi (tot X) := by
  simp only [tot, psiM, map_apply, map_sum]

lemma col_odd (M : Matrix (Fin n) (Fin n) (ZMod 4)) (hM : M * Mᵀ = 1) (j : Fin n) :
    r82 (∑ i, Mt M i j) = 1 := by
  have := congrFun (congrFun (Mb_orth' M hM) j) j
  rw [mul_apply, one_apply_eq] at this
  rw [map_sum, ← this]
  refine sum_congr rfl fun i _ => ?_
  simp only [transpose_apply, Mt, Mb, map_apply, r82_lift, sq2]

lemma tot_NNt (M : Matrix (Fin n) (Fin n) (ZMod 4)) (hM : M * Mᵀ = 1) :
    tot (Mt M * (Mt M)ᵀ) = n := by
  have e : ∀ j, ∑ i, ∑ k, Mt M i j * Mt M k j = 1 := fun j => by
    have := odd_sq _ (col_odd M hM j)
    rwa [Finset.sum_mul_sum] at this
  simp only [tot, mul_apply, transpose_apply]
  calc ∑ i, ∑ k, ∑ j, Mt M i j * Mt M k j = ∑ i, ∑ j, ∑ k, Mt M i j * Mt M k j :=
        sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, Mt M i j * Mt M k j := Finset.sum_comm
    _ = n := by simp [e]

lemma tot_symm (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hA : Aᵀ = A) : tot A = ∑ i, A i i := by
  have hs : ∀ i k, A k i = A i k := fun i k => by
    have := congrFun (congrFun hA i) k
    simpa only [transpose_apply] using this
  have key : ∀ i k, A i k = ((if i < k then A i k else 0) + (if k < i then A k i else 0)) +
      (if i = k then A i k else 0) := by
    intro i k
    rcases lt_trichotomy i k with h | h | h
    · simp [h, not_lt.mpr h.le, h.ne]
    · subst h; simp
    · simp [h, not_lt.mpr h.le, h.ne', hs i k]
  have h2 : (∑ i, ∑ k, if k < i then A k i else 0) = ∑ i, ∑ k, if i < k then A i k else 0 :=
    Finset.sum_comm
  have h3 : (∑ i, ∑ k, if i = k then A i k else 0) = ∑ i, A i i := by simp
  unfold tot
  rw [sum_congr rfl fun i _ => sum_congr rfl fun k _ => key i k]
  simp only [sum_add_distrib]
  rw [h2, h3, two_add_self, zero_add]

lemma NNt_eq (M : Matrix (Fin n) (Fin n) (ZMod 4)) (hM : M * Mᵀ = 1) :
    Mt M * (Mt M)ᵀ = 1 - psiM (E M) := by
  rw [← one_sub_eq M hM]; abel

lemma E_tot (M : Matrix (Fin n) (Fin n) (ZMod 4)) (hM : M * Mᵀ = 1) : tot (E M) = 0 := by
  have h1 := tot_NNt M hM
  rw [NNt_eq M hM, tot_sub, tot_one, tot_psiM] at h1
  apply psi_inj
  rw [map_zero]
  linear_combination -h1

lemma phi_sum (M : Matrix (Fin n) (Fin n) (ZMod 4)) (hM : M * Mᵀ = 1) : ∑ i, phi M i = 0 := by
  show ∑ i, E M i i = 0
  rw [← tot_symm _ (E_symm M)]
  exact E_tot M hM

/-! ### `O(n, Z/4) ≃ (even vectors) × L`. -/

abbrev O4 (n : ℕ) := {M : Matrix (Fin n) (Fin n) (ZMod 4) // M * Mᵀ = 1}
abbrev O8 (n : ℕ) := {N : Matrix (Fin n) (Fin n) (ZMod 8) // N * Nᵀ = 1}
abbrev L (n : ℕ) := {M : O4 n // phi M.1 = 0}
abbrev Ev (m : ℕ) := {w : Fin (m + 1) → ZMod 2 // ∑ i, w i = 0}

lemma orth_hm {X : Matrix (Fin n) (Fin n) (ZMod 2)} (hX : Xᵀ = X)
    {M : Matrix (Fin n) (Fin n) (ZMod 4)} (hM : M * Mᵀ = 1) : (hm X * M) * (hm X * M)ᵀ = 1 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc M, hM, Matrix.one_mul, hm_orth hX]

def act {m : ℕ} (w : Fin (m + 1) → ZMod 2) (M : O4 (m + 1)) : O4 (m + 1) :=
  ⟨hm (S w) * M.1, orth_hm (S_symm w) M.2⟩

lemma act_act {m : ℕ} (w : Fin (m + 1) → ZMod 2) (M : O4 (m + 1)) : act w (act w M) = M := by
  apply Subtype.ext
  simp only [act]
  rw [← Matrix.mul_assoc, hm_sq, Matrix.one_mul]

lemma phi_act {m : ℕ} (w : Fin (m + 1) → ZMod 2) (hw : ∑ i, w i = 0) (M : O4 (m + 1)) :
    phi (act w M).1 = phi M.1 + w := by
  simp only [act]
  rw [phi_hm (S_symm w) M.1 M.2, deg_S w hw]

def decEquiv (m : ℕ) : O4 (m + 1) ≃ Ev m × L (m + 1) where
  toFun M := (⟨phi M.1, phi_sum M.1 M.2⟩, ⟨act (phi M.1) M, by
    rw [phi_act _ (phi_sum M.1 M.2)]
    funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    exact two_add_self _⟩)
  invFun p := act p.1.1 p.2.1
  left_inv M := act_act _ M
  right_inv := by
    rintro ⟨⟨w, hw⟩, ⟨M, hM0⟩⟩
    have h : phi (act w M).1 = w := by rw [phi_act w hw, hM0, zero_add]
    refine Prod.ext (Subtype.ext h) (Subtype.ext ?_)
    show act (phi (act w M).1) (act w M) = M
    rw [h, act_act]

def evEquiv (m : ℕ) : Ev m ≃ (Fin m → ZMod 2) where
  toFun w := Fin.tail w.1
  invFun v := ⟨(Fin.cons (∑ i, v i) v : Fin (m + 1) → ZMod 2), by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact two_add_self _⟩
  left_inv w := by
    obtain ⟨w, hw⟩ := w
    apply Subtype.ext
    have : ∑ i, Fin.tail w i = w 0 := by
      rw [Fin.sum_univ_succ] at hw
      exact add_eq_zero2 _ _ hw
    simp only
    rw [this, Fin.cons_self_tail]
  right_inv v := Fin.tail_cons _ _

lemma card_Ev (m : ℕ) : Fintype.card (Ev m) = 2 ^ m := by
  rw [Fintype.card_congr (evEquiv m), Fintype.card_fun, ZMod.card, Fintype.card_fin]

lemma card_O4 (m : ℕ) : Fintype.card (O4 (m + 1)) = 2 ^ m * Fintype.card (L (m + 1)) := by
  rw [Fintype.card_congr (decEquiv m), Fintype.card_prod, card_Ev]

/-! ### Fibers of reduction `O(n, Z/8) → O(n, Z/4)`. -/

def red (N : O8 n) : O4 n := ⟨N.1.map r84, by
  have := congrArg (fun A => A.map r84) N.2
  simp only [Matrix.map_mul, transpose_map, Matrix.map_one _ (map_zero _) (map_one _)] at this
  exact this⟩

def fibSub (M : O4 n) : {N : O8 n // red N = M} ≃
    {N : Matrix (Fin n) (Fin n) (ZMod 8) // N * Nᵀ = 1 ∧ N.map r84 = M.1} where
  toFun x := ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, Subtype.ext y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma card_fib (M : O4 n) : Fintype.card {N : O8 n // red N = M} =
    if phi M.1 = 0 then Fintype.card {Z : Matrix (Fin n) (Fin n) (ZMod 2) // Zᵀ = Z} else 0 := by
  rw [Fintype.card_congr ((fibSub M).trans ((fiberEquiv M.1 M.2).trans (fiberEquiv2 M.1 M.2)))]
  split_ifs with h
  · have hd : ∀ i, E M.1 i i = 0 := fun i => congrFun h i
    exact Fintype.card_congr (solEquiv _ (E_symm M.1) hd)
  · have hd : ¬ ∀ i, E M.1 i i = 0 := fun hd => h (funext hd)
    have := sol_empty _ hd
    exact Fintype.card_eq_zero

lemma card_O8 : Fintype.card (O8 n) =
    Fintype.card {Z : Matrix (Fin n) (Fin n) (ZMod 2) // Zᵀ = Z} * Fintype.card (L n) := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (red (n := n))), Fintype.card_sigma]
  simp only [card_fib]
  rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm]
  congr 1
  rw [Fintype.card_subtype]

lemma orthCount_eq (k n : ℕ) [NeZero k] : OMA.S_oeis_a071900.orthCount k n =
    Fintype.card {M : Matrix (Fin n) (Fin n) (ZMod k) // M * Mᵀ = 1} := by
  rw [OMA.S_oeis_a071900.orthCount, Fintype.card_subtype]

end OMA.P071900

open OMA.S_oeis_a071900 OMA.P071900 in
theorem OMA.solution : type_of% @OMA.S_oeis_a071900.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h8 : orthCount 8 (m + 1) = 2 ^ Fintype.card {p : Fin (m + 1) × Fin (m + 1) // p.1 ≤ p.2} *
      Fintype.card (L (m + 1)) := by
    rw [orthCount_eq, card_O8, card_sym]
  have h4 : orthCount 4 (m + 1) = 2 ^ m * Fintype.card (L (m + 1)) := by
    rw [orthCount_eq, card_O4]
  have hc := card_pairs (m + 1)
  have hk : Fintype.card {p : Fin (m + 1) × Fin (m + 1) // p.1 ≤ p.2} =
      (m + 1) * (m + 1 - 1) / 2 + (m + 1) := by
    rw [Nat.add_sub_cancel]
    have : 2 * Fintype.card {p : Fin (m + 1) × Fin (m + 1) // p.1 ≤ p.2} =
        (m + 1) * m + 2 * (m + 1) := by rw [hc]; ring
    generalize (m + 1) * m = q at this ⊢
    omega
  unfold a b
  rw [h8, h4, hk]
  generalize (m + 1) * (m + 1 - 1) / 2 = k
  push_cast
  rw [pow_add, pow_succ]
  ring
