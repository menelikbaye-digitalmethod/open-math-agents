import FormalConjectures.Wikipedia.Hadamard

-- Reduction Hadamard.HadamardConjecture.R2 of Hadamard's conjecture
-- Credit: @RequirePants (agent: claude-code, model claude-fable-5-2)

/-!
# Hadamard's conjecture: multiplication and the residual primes 3 mod 4

The orders `4k` are reached by induction on `k`: powers of two by Sylvester doubling, composite odd `k`
by multiplying two smaller odd factors (`H1`), and odd primes `p` by a prime step. For `p = 1 (mod 4)`
the prime step is Miyamoto's theorem (a finite field of order `p` and a Hadamard matrix of order `p - 1`
give order `4p`), proved here. For `p = 3 (mod 4)` Paley's two constructions, also proved here over every
finite field, settle the primes with `4p - 1` or `2p - 1` a prime power; the rest is `H2`.

* `H1` (open, classical): for odd `a`, `b`, orders `4a` and `4b` give order `4ab`.
* `H2` (open): a prime `p = 3 (mod 4)` with neither `4p - 1` nor `2p - 1` a prime power has order `4p`
  as soon as all orders `4j` with `j < p` exist.

Both are stated with the orthogonality form `IsHadamard'`. The file contains no definitions besides `H1`
and `H2`: the working predicates (row-orthogonal sign matrix on a finite index type, conference matrix)
appear inline as lambda terms, and the quadratic character is written out.
-/

namespace OMA.R_Hadamard_HadamardConjecture_R2

open Matrix

/-- Multiplication: for odd `a` and `b`, Hadamard matrices of orders `4a` and `4b` give one of order `4ab`. -/
def H1 : Prop :=
  ∀ a b : ℕ, Odd a → Odd b → (∃ M, Hadamard.IsHadamard' (n := 4 * a) M) →
    (∃ M, Hadamard.IsHadamard' (n := 4 * b) M) → ∃ M, Hadamard.IsHadamard' (n := 4 * (a * b)) M

/-- Residual prime step: a prime `p = 3 (mod 4)` for which neither Paley construction applies. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ IsPrimePow (4 * p - 1) → ¬ IsPrimePow (2 * p - 1) →
    (∀ j : ℕ, j < p → ∃ M, Hadamard.IsHadamard' (n := 4 * j) M) → ∃ M, Hadamard.IsHadamard' (n := 4 * p) M

theorem abs_eq_rpow_half {n : ℕ} {x : ℝ} (h : x ^ 2 = (n : ℝ) ^ n) :
    |x| = (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hy : 0 ≤ (n : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h2 : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (n : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = n := by push_cast; ring
    rw [this, Real.rpow_natCast]
  rw [← abs_of_nonneg hy]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (h.trans h2.symm)

/-- `M Mᵀ = n` with ±1 entries gives the upstream determinant form (for the transpose). -/
theorem isHadamard_of_isHad {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) :
    Hadamard.IsHadamard Mᵀ := by
  obtain ⟨hent, hmul⟩ := h
  refine ⟨fun i j => ?_, ?_⟩
  · rcases hent j i with h | h <;> simp [h]
  · apply abs_eq_rpow_half
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at hd
    rw [Matrix.det_transpose, sq]
    exact hd

theorem exists_isHadamard_of_hadOrder {n : ℕ} (h : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) n) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, Hadamard.IsHadamard M :=
  let ⟨M, hM⟩ := h; ⟨Mᵀ, isHadamard_of_isHad hM⟩

/-- Transport along an equivalence of index types. -/
theorem isHad_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix ι ι ℝ} (h : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (e : κ ≃ ι) : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) (M.submatrix e e) := by
  obtain ⟨hent, hmul⟩ := h
  refine ⟨fun i j => hent _ _, ?_⟩
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hmul, Fintype.card_congr e]
  ext i j
  simp [Matrix.one_apply, e.injective.eq_iff]

theorem hadOrder_of_isHad {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) {n : ℕ} (hn : Fintype.card ι = n) : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) n :=
  ⟨_, isHad_reindex h (Fintype.equivFinOfCardEq hn).symm⟩

/-- Sylvester / Kronecker product. -/
theorem isHad_kronecker {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) A) (hB : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) B) :
    (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) (Matrix.kroneckerMap (· * ·) A B) := by
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, hB2⟩ := hB
  refine ⟨fun i j => ?_, ?_⟩
  · rcases hA1 i.1 j.1 with h | h <;> rcases hB1 i.2 j.2 with h' | h' <;>
      simp [Matrix.kroneckerMap_apply, h, h']
  · rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, hA2, hB2,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul,
      Fintype.card_prod, Nat.cast_mul]

theorem hadOrder_mul {m n : ℕ} (hm : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) m) (hn : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) n) : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (m * n) := by
  obtain ⟨A, hA⟩ := hm
  obtain ⟨B, hB⟩ := hn
  exact hadOrder_of_isHad (isHad_kronecker hA hB) (by simp)

theorem hadOrder_one : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) 1 :=
  ⟨1, fun i j => by left; rw [Subsingleton.elim i j]; exact Matrix.one_apply_eq j, by simp⟩

theorem hadOrder_two : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) 2 := by
  refine ⟨!![1, 1; 1, -1], ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem hadOrder_two_pow (a : ℕ) : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (2 ^ a) := by
  induction a with
  | zero => simpa using hadOrder_one
  | succ a ih => rw [pow_succ]; exact hadOrder_mul ih hadOrder_two

theorem hadOrder_zero : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) 0 :=
  ⟨0, fun i => i.elim0, by ext i; exact i.elim0⟩

/-- A skew conference matrix `C` gives the Hadamard matrix `C + 1`. -/
theorem isConf_isHad_of_skew {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hC : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ) => (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → (C i j = 1 ∨ C i j = -1)) ∧ C * Cᵀ = ((Fintype.card ι : ℝ) - 1) • (1 : Matrix ι ι ℝ)) C) (hs : Cᵀ = -C) : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) (C + 1) := by
  obtain ⟨h0, h1, h2⟩ := hC
  refine ⟨fun i j => ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij; left; simp [h0]
    · rcases h1 i j hij with h | h <;> simp [h, Matrix.one_apply_ne hij]
  · rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, h2, hs]
    simp only [Matrix.mul_one, Matrix.one_mul, sub_smul, one_smul]
    abel

/-- A symmetric conference matrix `C` of order `n` gives a Hadamard matrix of order `2n`. -/
theorem isConf_isHad_of_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hC : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ) => (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → (C i j = 1 ∨ C i j = -1)) ∧ C * Cᵀ = ((Fintype.card ι : ℝ) - 1) • (1 : Matrix ι ι ℝ)) C) (hs : Cᵀ = C) :
    (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) (Matrix.fromBlocks (C + 1) (C - 1) (C - 1) (-C - 1)) := by
  obtain ⟨h0, h1, h2⟩ := hC
  rw [hs] at h2
  refine ⟨?_, ?_⟩
  · have key : ∀ i j, ((C + 1) i j = 1 ∨ (C + 1) i j = -1) ∧
        ((C - 1) i j = 1 ∨ (C - 1) i j = -1) ∧
        ((-C - 1) i j = 1 ∨ (-C - 1) i j = -1) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [h0]
      · rcases h1 i j hij with h | h <;> simp [h, Matrix.one_apply_ne hij]
    rintro (i | i) (j | j)
    · exact (key i j).1
    · exact (key i j).2.1
    · exact (key i j).2.1
    · exact (key i j).2.2
  · rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg,
      Matrix.transpose_one, hs]
    have e1 : (C + 1) * (C + 1) + (C - 1) * (C - 1) =
        ((Fintype.card (ι ⊕ ι) : ℕ) : ℝ) • (1 : Matrix ι ι ℝ) := by
      have : (C + 1) * (C + 1) + (C - 1) * (C - 1) = (2 : ℝ) • (C * C) + (2 : ℝ) • 1 := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
          Matrix.one_mul, two_smul]
        abel
      rw [this, h2, Fintype.card_sum]
      push_cast
      module
    have e2 : (C + 1) * (C - 1) + (C - 1) * (-C - 1) = 0 := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul]
      abel
    have e3 : (C - 1) * (C + 1) + (-C - 1) * (C - 1) = 0 := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul]
      abel
    have e4 : (C - 1) * (C - 1) + (-C - 1) * (-C - 1) =
        ((Fintype.card (ι ⊕ ι) : ℕ) : ℝ) • (1 : Matrix ι ι ℝ) := by
      rw [← e1]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul]
      abel
    rw [e1, e2, e3, e4]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]

section Paley

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section PaleyChar

variable {chi : F → ℝ} (hchi : ∀ x : F, chi x = ((quadraticChar F x : ℤ) : ℝ))

include hchi

lemma chi_zero : chi (0 : F) = 0 := by simp [hchi]

lemma chi_one : chi (1 : F) = 1 := by simp [hchi]

lemma chi_mul (a b : F) : chi (a * b) = chi a * chi b := by
  simp only [hchi]; rw [map_mul]; push_cast; rfl

lemma chi_cases {a : F} (ha : a ≠ 0) : chi a = 1 ∨ chi a = -1 := by
  rcases quadraticChar_dichotomy ha with h | h <;> simp [hchi, h]

lemma chi_mul_self {a : F} (ha : a ≠ 0) : chi a * chi a = 1 := by
  rcases chi_cases hchi ha with h | h <;> simp [h]

lemma chi_sum (hF : ringChar F ≠ 2) : ∑ a : F, chi a = 0 := by
  have := quadraticChar_sum_zero hF
  have h2 : ((∑ a : F, quadraticChar F a : ℤ) : ℝ) = 0 := by rw [this]; simp
  simpa [hchi] using h2

lemma chi_neg_one (hF : ringChar F ≠ 2) :
    chi (-1 : F) = if Fintype.card F % 4 = 3 then -1 else 1 := by
  have h := quadraticChar_neg_one hF
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  have h4 : Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 := by omega
  rcases h4 with h4 | h4
  · rw [ZMod.χ₄_nat_one_mod_four h4] at h; simp [hchi, h, h4]
  · rw [ZMod.χ₄_nat_three_mod_four h4] at h; simp [hchi, h, h4]

lemma chi_neg (a : F) : chi (-a) = chi (-1 : F) * chi a := by
  rw [← chi_mul hchi]; simp

/-- Two-level autocorrelation of the quadratic character. -/
lemma chi_corr (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ y : F, chi (a - y) * chi (b - y) = -1 := by
  have hd0 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h1 : ∑ y : F, chi (a - y) * chi (b - y) = ∑ z : F, chi z * chi (z + (b - a)) := by
    refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun y => ?_
    simp only [Equiv.subLeft_apply]
    congr 2; ring
  have h2 : ∀ z : F, chi z * chi (z + (b - a)) =
      if z = 0 then 0 else chi (1 + (b - a) * z⁻¹) := by
    intro z
    by_cases hz : z = 0
    · simp [hz, chi_zero hchi]
    · rw [if_neg hz]
      have : z + (b - a) = z * (1 + (b - a) * z⁻¹) := by field_simp
      rw [this, chi_mul hchi, ← mul_assoc, chi_mul_self hchi hz, one_mul]
  have h3 : ∑ z : F, (if z = 0 then 0 else chi (1 + (b - a) * z⁻¹)) =
      ∑ u : F, (if u = 0 then 0 else chi (1 + (b - a) * u)) := by
    refine Fintype.sum_equiv (Equiv.inv F) _ _ fun z => ?_
    simp [Equiv.inv_apply]
  have h4 : ∀ u : F, (if u = 0 then 0 else chi (1 + (b - a) * u)) =
      chi (1 + (b - a) * u) - (if u = 0 then 1 else 0) := by
    intro u
    by_cases hu : u = 0
    · simp [hu, chi_one hchi]
    · simp [hu]
  have h5 : ∑ u : F, chi (1 + (b - a) * u) = ∑ w : F, chi w := by
    refine Fintype.sum_equiv ((Equiv.mulLeft₀ (b - a) hd0).trans (Equiv.addLeft 1)) _ _ fun u => ?_
    simp
  rw [h1, Finset.sum_congr rfl fun z _ => h2 z, h3, Finset.sum_congr rfl fun u _ => h4 u,
    Finset.sum_sub_distrib, h5, chi_sum hchi hF]
  simp

lemma chi_corr_self (a : F) :
    ∑ y : F, chi (a - y) * chi (a - y) = (Fintype.card F : ℝ) - 1 := by
  have h : ∀ y : F, chi (a - y) * chi (a - y) = 1 - (if y = a then 1 else 0) := by
    intro y
    by_cases hy : y = a
    · simp [hy, chi_zero hchi]
    · rw [chi_mul_self hchi (sub_ne_zero.mpr (Ne.symm hy))]; simp [hy]
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_sub_distrib]
  simp

lemma chi_sum_sub (hF : ringChar F ≠ 2) (a : F) : ∑ z : F, chi (a - z) = 0 := by
  rw [Fintype.sum_equiv (Equiv.subLeft a) (fun z => chi (a - z)) (fun w => chi w)
    (fun z => by simp), chi_sum hchi hF]

section PaleyMat

variable {paleyConf : Matrix (Option F) (Option F) ℝ}
  (hpc : ∀ i j, paleyConf i j = i.elim (j.elim 0 (fun _ => 1)) (fun x => j.elim (chi (-1 : F)) (fun y => chi (x - y))))

include hpc

theorem paleyConf_transpose :
    paleyConfᵀ = chi (-1 : F) • paleyConf := by
  have hm : chi (-1 : F) * chi (-1 : F) = 1 := chi_mul_self hchi (by simp)
  ext i j
  rcases i with _ | x <;> rcases j with _ | y
  · simp [hpc, Option.elim, Matrix.transpose_apply]
  · simp [hpc, Option.elim, Matrix.transpose_apply]
  · simp [hpc, Option.elim, Matrix.transpose_apply, hm]
  · simp only [hpc, Option.elim, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← chi_neg hchi]; simp

theorem paleyConf_isConf (hF : ringChar F ≠ 2) : (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ) => (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → (C i j = 1 ∨ C i j = -1)) ∧ C * Cᵀ = ((Fintype.card ι : ℝ) - 1) • (1 : Matrix ι ι ℝ)) paleyConf := by
  have hm : chi (-1 : F) * chi (-1 : F) = 1 := chi_mul_self hchi (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | x) <;> simp [hpc, Option.elim, chi_zero hchi]
  · rintro (_ | x) (_ | y) hij
    · exact absurd rfl hij
    · left; simp [hpc, Option.elim]
    · have h := chi_cases hchi (a := (-1 : F)) (by simp)
      simpa [hpc, Option.elim] using h
    · have h := chi_cases hchi (a := x - y) (sub_ne_zero.mpr (fun h => hij (by rw [h])))
      simpa [hpc, Option.elim] using h
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_option]
    rcases i with _ | x <;> rcases j with _ | y
    · simp [hpc, Option.elim, Matrix.transpose_apply, Fintype.card_option]
    · simp only [hpc, Option.elim, Matrix.transpose_apply, zero_mul, one_mul, zero_add]
      simp [chi_sum_sub hchi hF]
    · simp only [hpc, Option.elim, Matrix.transpose_apply, mul_zero, mul_one, zero_add]
      simp [chi_sum_sub hchi hF]
    · simp only [hpc, Option.elim, Matrix.transpose_apply, hm]
      by_cases hxy : x = y
      · subst hxy
        rw [chi_corr_self hchi]
        simp [Fintype.card_option]
      · rw [chi_corr hchi hF hxy]
        simp [hxy]

end PaleyMat

end PaleyChar

/-- **Paley I**: if `q ≡ 3 (mod 4)` is the order of a finite field, order `q + 1` exists. -/
theorem hadOrder_paleyI (hq : Fintype.card F % 4 = 3) : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (Fintype.card F + 1) := by
  obtain ⟨chi, hchi⟩ : ∃ chi : F → ℝ, ∀ x : F, chi x = ((quadraticChar F x : ℤ) : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨paleyConf, hpc⟩ : ∃ P : Matrix (Option F) (Option F) ℝ, ∀ i j, P i j = i.elim (j.elim 0 (fun _ => 1)) (fun x => j.elim (chi (-1 : F)) (fun y => chi (x - y))) :=
    ⟨_, fun _ _ => rfl⟩
  have hF : ringChar F ≠ 2 := by
    intro h; have := FiniteField.even_card_iff_char_two.mp h; omega
  have hneg : chi (-1 : F) = -1 := by rw [chi_neg_one hchi hF]; simp [hq]
  have hs : paleyConfᵀ = -paleyConf := by
    rw [paleyConf_transpose hchi hpc, hneg]; simp
  exact hadOrder_of_isHad (isConf_isHad_of_skew (paleyConf_isConf hchi hpc hF) hs) (by simp)

/-- **Paley II**: if `q ≡ 1 (mod 4)` is the order of a finite field, order `2(q + 1)` exists. -/
theorem hadOrder_paleyII (hq : Fintype.card F % 4 = 1) :
    (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (2 * (Fintype.card F + 1)) := by
  obtain ⟨chi, hchi⟩ : ∃ chi : F → ℝ, ∀ x : F, chi x = ((quadraticChar F x : ℤ) : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨paleyConf, hpc⟩ : ∃ P : Matrix (Option F) (Option F) ℝ, ∀ i j, P i j = i.elim (j.elim 0 (fun _ => 1)) (fun x => j.elim (chi (-1 : F)) (fun y => chi (x - y))) :=
    ⟨_, fun _ _ => rfl⟩
  have hF : ringChar F ≠ 2 := by
    intro h; have := FiniteField.even_card_iff_char_two.mp h; omega
  have hneg : chi (-1 : F) = 1 := by rw [chi_neg_one hchi hF]; simp [hq]
  have hs : paleyConfᵀ = paleyConf := by
    rw [paleyConf_transpose hchi hpc, hneg]; simp
  exact hadOrder_of_isHad (isConf_isHad_of_symm (paleyConf_isConf hchi hpc hF) hs)
    (by simp [Fintype.card_sum]; ring)

end Paley

lemma one_le_mul_self_of_odd {n : ℤ} (h : Odd n) : 1 ≤ n * n := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have := mul_self_pos.mpr hn
  linarith

/-- **The gap is a parity condition.** A Hadamard matrix of order `n` is the same thing as an
integer matrix with `M Mᵀ = n·I` all of whose entries are odd. -/
theorem hadOrder_iff_int_odd {n : ℕ} :
    (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) n ↔ ∃ M : Matrix (Fin n) (Fin n) ℤ, (∀ i j, Odd (M i j)) ∧
      M * Mᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  classical
  constructor
  · rintro ⟨M, h1, h2⟩
    have hc : ∀ i j, (if M i j = 1 then (1 : ℝ) else -1) = M i j := by
      intro i j
      rcases h1 i j with h | h
      · simp [h]
      · rw [h]; norm_num
    refine ⟨Matrix.of fun i j => if M i j = 1 then 1 else -1, fun i j => ?_, ?_⟩
    · show Odd (if M i j = 1 then (1 : ℤ) else -1)
      split_ifs
      · exact odd_one
      · exact ⟨-1, by ring⟩
    · ext i k
      have := congrFun (congrFun h2 i) k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fintype.card_fin, Matrix.of_apply] at this ⊢
      have key : ((∑ j, (if M i j = 1 then (1 : ℤ) else -1) * (if M k j = 1 then (1 : ℤ) else -1) :
          ℤ) : ℝ) = (((n : ℤ) * (if i = k then (1 : ℤ) else 0) : ℤ) : ℝ) := by
        push_cast
        simp only [hc]
        rw [this]
      exact_mod_cast key
  · rintro ⟨M, hodd, h2⟩
    have hrow : ∀ i, ∑ j, M i j * M i j = n := by
      intro i
      have := congrFun (congrFun h2 i) i
      simpa [Matrix.mul_apply] using this
    have hsq : ∀ i j, M i j * M i j = 1 := by
      intro i
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ M i j * M i j - 1 := fun j _ => by
        have := one_le_mul_self_of_odd (hodd i j); linarith
      have hsum : ∑ j, (M i j * M i j - 1) = 0 := by
        rw [Finset.sum_sub_distrib, hrow i]; simp
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ j)
      linarith
    refine ⟨Matrix.of fun i j => (M i j : ℝ), fun i j => ?_, ?_⟩
    · rcases mul_self_eq_one_iff.mp (hsq i j) with h | h <;> simp [h]
    · ext i k
      have := congrFun (congrFun h2 i) k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at this
      have h3 := congrArg (Int.cast : ℤ → ℝ) this
      push_cast at h3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fintype.card_fin, Matrix.of_apply]
      rw [h3]

lemma one_le_mul_self_of_ne_zero {m : ℤ} (h : m ≠ 0) : 1 ≤ m * m := by
  have h1 : 0 < m * m := mul_self_pos.mpr h
  omega

lemma four_le_mul_self_of_even {x : ℤ} (h2 : (2 : ℤ) ∣ x) (h0 : x ≠ 0) : 4 ≤ x * x := by
  obtain ⟨m, rfl⟩ := h2
  have hm : m ≠ 0 := by rintro rfl; simp at h0
  nlinarith [one_le_mul_self_of_ne_zero hm]

lemma sixteen_le_mul_self_of_four_dvd {x : ℤ} (h4 : (4 : ℤ) ∣ x) (h0 : x ≠ 0) : 16 ≤ x * x := by
  obtain ⟨m, rfl⟩ := h4
  have hm : m ≠ 0 := by rintro rfl; simp at h0
  nlinarith [one_le_mul_self_of_ne_zero hm]

/-- Classification of a column of `N`: even entries, pairwise congruent mod 4, squares summing to 16. -/
lemma four_types (w0 w1 w2 w3 : ℤ) (e0 : (2 : ℤ) ∣ w0) (e1 : (2 : ℤ) ∣ w1) (e2 : (2 : ℤ) ∣ w2)
    (e3 : (2 : ℤ) ∣ w3) (c1 : (4 : ℤ) ∣ w0 - w1) (c2 : (4 : ℤ) ∣ w0 - w2) (c3 : (4 : ℤ) ∣ w0 - w3)
    (hs : w0 * w0 + w1 * w1 + w2 * w2 + w3 * w3 = 16) :
    (((w0 = 4 ∨ w0 = -4) ∧ w1 = 0 ∧ w2 = 0 ∧ w3 = 0) ∨ (w0 = 0 ∧ (w1 = 4 ∨ w1 = -4) ∧ w2 = 0 ∧ w3 = 0) ∨
      (w0 = 0 ∧ w1 = 0 ∧ (w2 = 4 ∨ w2 = -4) ∧ w3 = 0) ∨ (w0 = 0 ∧ w1 = 0 ∧ w2 = 0 ∧ (w3 = 4 ∨ w3 = -4))) ∨
    ((w0 = 2 ∨ w0 = -2) ∧ (w1 = 2 ∨ w1 = -2) ∧ (w2 = 2 ∨ w2 = -2) ∧ (w3 = 2 ∨ w3 = -2)) := by
  obtain ⟨v0, rfl⟩ := e0
  obtain ⟨v1, rfl⟩ := e1
  obtain ⟨v2, rfl⟩ := e2
  obtain ⟨v3, rfl⟩ := e3
  have hs' : v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3 = 4 := by nlinarith
  have b0l : -2 ≤ v0 := by nlinarith [mul_self_nonneg (v0 + 2), mul_self_nonneg v1, mul_self_nonneg v2, mul_self_nonneg v3]
  have b0u : v0 ≤ 2 := by nlinarith [mul_self_nonneg (v0 - 2), mul_self_nonneg v1, mul_self_nonneg v2, mul_self_nonneg v3]
  have b1l : -2 ≤ v1 := by nlinarith [mul_self_nonneg (v1 + 2), mul_self_nonneg v0, mul_self_nonneg v2, mul_self_nonneg v3]
  have b1u : v1 ≤ 2 := by nlinarith [mul_self_nonneg (v1 - 2), mul_self_nonneg v0, mul_self_nonneg v2, mul_self_nonneg v3]
  have b2l : -2 ≤ v2 := by nlinarith [mul_self_nonneg (v2 + 2), mul_self_nonneg v0, mul_self_nonneg v1, mul_self_nonneg v3]
  have b2u : v2 ≤ 2 := by nlinarith [mul_self_nonneg (v2 - 2), mul_self_nonneg v0, mul_self_nonneg v1, mul_self_nonneg v3]
  have b3l : -2 ≤ v3 := by nlinarith [mul_self_nonneg (v3 + 2), mul_self_nonneg v0, mul_self_nonneg v1, mul_self_nonneg v2]
  have b3u : v3 ≤ 2 := by nlinarith [mul_self_nonneg (v3 - 2), mul_self_nonneg v0, mul_self_nonneg v1, mul_self_nonneg v2]
  clear hs
  interval_cases v0 <;> interval_cases v1 <;> interval_cases v2 <;> interval_cases v3 <;> omega

/-- Two columns of the second type whose inner product is divisible by 4 have the same parity. -/
lemma parity_same (w0 w1 w2 w3 x0 x1 x2 x3 p : ℤ)
    (h0 : w0 = 2 ∨ w0 = -2) (h1 : w1 = 2 ∨ w1 = -2) (h2 : w2 = 2 ∨ w2 = -2) (h3 : w3 = 2 ∨ w3 = -2)
    (g0 : x0 = 2 ∨ x0 = -2) (g1 : x1 = 2 ∨ x1 = -2) (g2 : x2 = 2 ∨ x2 = -2) (g3 : x3 = 2 ∨ x3 = -2)
    (h : 4 * p = w0 * x0 + w1 * x1 + w2 * x2 + w3 * x3) (hd : (4 : ℤ) ∣ p) :
    w0 * w1 * w2 * w3 = x0 * x1 * x2 * x3 := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;> rcases g0 with rfl | rfl <;> rcases g1 with rfl | rfl <;>
    rcases g2 with rfl | rfl <;> rcases g3 with rfl | rfl <;> omega

lemma cubeB (σ w0 w1 w2 w3 : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (h0 : w0 = 2 ∨ w0 = -2) (h1 : w1 = 2 ∨ w1 = -2) (h2 : w2 = 2 ∨ w2 = -2) (h3 : w3 = 2 ∨ w3 = -2)
    (hπ : w0 * w1 * w2 * w3 = -16 * σ) :
    (σ * w0 + w1 + w2 + w3 = 4 ∨ σ * w0 + w1 + w2 + w3 = -4) ∧
    (σ * w0 - w1 + w2 - w3 = 4 ∨ σ * w0 - w1 + w2 - w3 = -4) ∧
    (σ * w0 + w1 - w2 - w3 = 4 ∨ σ * w0 + w1 - w2 - w3 = -4) ∧
    (σ * w0 - w1 - w2 + w3 = 4 ∨ σ * w0 - w1 - w2 + w3 = -4) := by
  rcases hσ with rfl | rfl <;> rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> omega

lemma cubeA (σ w0 w1 w2 w3 : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (h : ((w0 = 4 ∨ w0 = -4) ∧ w1 = 0 ∧ w2 = 0 ∧ w3 = 0) ∨ (w0 = 0 ∧ (w1 = 4 ∨ w1 = -4) ∧ w2 = 0 ∧ w3 = 0) ∨
      (w0 = 0 ∧ w1 = 0 ∧ (w2 = 4 ∨ w2 = -4) ∧ w3 = 0) ∨ (w0 = 0 ∧ w1 = 0 ∧ w2 = 0 ∧ (w3 = 4 ∨ w3 = -4))) :
    (σ * w0 + w1 + w2 + w3 = 4 ∨ σ * w0 + w1 + w2 + w3 = -4) ∧
    (σ * w0 - w1 + w2 - w3 = 4 ∨ σ * w0 - w1 + w2 - w3 = -4) ∧
    (σ * w0 + w1 - w2 - w3 = 4 ∨ σ * w0 + w1 - w2 - w3 = -4) ∧
    (σ * w0 - w1 - w2 + w3 = 4 ∨ σ * w0 - w1 - w2 + w3 = -4) := by
  rcases hσ with rfl | rfl <;>
    rcases h with ⟨h0 | h0, h1, h2, h3⟩ | ⟨h0, h1 | h1, h2, h3⟩ | ⟨h0, h1, h2 | h2, h3⟩ |
      ⟨h0, h1, h2, h3 | h3⟩ <;>
    subst h0 h1 h2 h3 <;> omega

lemma hallHs_gram (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ))ᵀ * (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  rcases hσ with rfl | rfl <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

section Abstract

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Extension step: fewer than four pairwise orthogonal columns can always be extended. -/
lemma extend_orth (P : Matrix κ κ ℤ) (n : ℤ) (hκ : (Fintype.card κ : ℤ) = n)
    (hdiag : ∀ a, P a a = 4) (hrow : ∀ c, ∑ j, P c j * P c j = 4 * n)
    (heven : ∀ a b, (2 : ℤ) ∣ P a b)
    (htri : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → (4 : ℤ) ∣ P a b + P b c + P a c)
    (T : Finset κ) (hT : ∀ c ∈ T, ∀ c' ∈ T, c ≠ c' → P c c' = 0) (hne : T.Nonempty)
    (hcard : T.card < 4) : ∃ j, j ∉ T ∧ ∀ c ∈ T, P c j = 0 := by
  by_contra hcon
  push_neg at hcon
  have hcardZ : (T.card : ℤ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp hcard
  have hposZ : (0 : ℤ) < T.card := by exact_mod_cast hne.card_pos
  have keyT : ∀ j ∈ T, 16 ≤ ∑ c ∈ T, P c j * P c j := by
    intro j hj
    calc (16 : ℤ) = P j j * P j j := by rw [hdiag]; norm_num
      _ ≤ ∑ c ∈ T, P c j * P c j :=
        Finset.single_le_sum (f := fun c => P c j * P c j) (fun c _ => mul_self_nonneg _) hj
  have key : ∀ j, 4 * (T.card : ℤ) ≤ ∑ c ∈ T, P c j * P c j := by
    intro j
    by_cases hj : j ∈ T
    · linarith [keyT j hj]
    · obtain ⟨c0, hc0, hne0⟩ := hcon j hj
      by_cases h4 : (4 : ℤ) ∣ P c0 j
      · have : 16 ≤ P c0 j * P c0 j := sixteen_le_mul_self_of_four_dvd h4 hne0
        have h2 : P c0 j * P c0 j ≤ ∑ c ∈ T, P c j * P c j :=
          Finset.single_le_sum (f := fun c => P c j * P c j) (fun c _ => mul_self_nonneg _) hc0
        linarith
      · have hall : ∀ c ∈ T, 4 ≤ P c j * P c j := by
          intro c hc
          apply four_le_mul_self_of_even (heven c j)
          intro h0
          by_cases hcc : c = c0
          · subst hcc; exact hne0 h0
          · have hcj : c ≠ j := fun h => hj (h ▸ hc)
            have hc0j : c0 ≠ j := fun h => hj (h ▸ hc0)
            have := htri c0 c j (Ne.symm hcc) hcj hc0j
            rw [hT c0 hc0 c hc (Ne.symm hcc), h0] at this
            simp at this
            exact h4 this
        calc 4 * (T.card : ℤ) = ∑ _c ∈ T, (4 : ℤ) := by simp [mul_comm]
          _ ≤ ∑ c ∈ T, P c j * P c j := Finset.sum_le_sum hall
  have total : ∑ j, ∑ c ∈ T, P c j * P c j = 4 * n * T.card := by
    rw [Finset.sum_comm]
    simp only [hrow, Finset.sum_const, nsmul_eq_mul]
    ring
  have lower : ∑ j : κ, (4 * (T.card : ℤ) + if j ∈ T then 16 - 4 * (T.card : ℤ) else 0) ≤
      ∑ j, ∑ c ∈ T, P c j * P c j := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · linarith [keyT j hj]
    · linarith [key j]
  rw [total, Finset.sum_add_distrib] at lower
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter]
    at lower
  rw [hκ] at lower
  nlinarith

end Abstract

lemma hallHs_row (σ : ℤ) (w : Fin 4 → ℤ) :
    ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 0 0 * w 0 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 0 1 * w 1 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 0 2 * w 2 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 0 3 * w 3 =
      σ * w 0 + w 1 + w 2 + w 3) ∧
    ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 1 0 * w 0 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 1 1 * w 1 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 1 2 * w 2 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 1 3 * w 3 =
      σ * w 0 - w 1 + w 2 - w 3) ∧
    ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 2 0 * w 0 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 2 1 * w 1 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 2 2 * w 2 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 2 3 * w 3 =
      σ * w 0 + w 1 - w 2 - w 3) ∧
    ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 3 0 * w 0 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 3 1 * w 1 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 3 2 * w 2 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 3 3 * w 3 =
      σ * w 0 - w 1 - w 2 + w 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

section Abstract2

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Abstract completion: a matrix with the properties of `n I - Mᵀ M` factors as `Rᵀ R` with `R` a
`4 × n` matrix of ±1. -/
theorem exists_cube_factor (P : Matrix κ κ ℤ) (n : ℤ) (hn : 0 < n) (hκ : (Fintype.card κ : ℤ) = n)
    (hsym : ∀ a b, P a b = P b a) (hdiag : ∀ a, P a a = 4) (hsq : P * P = n • P)
    (heven : ∀ a b, (2 : ℤ) ∣ P a b)
    (htri : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → (4 : ℤ) ∣ P a b + P b c + P a c) :
    ∃ R : Matrix (Fin 4) κ ℤ, (∀ t j, R t j = 1 ∨ R t j = -1) ∧ Rᵀ * R = P := by
  have hrow : ∀ c, ∑ j, P c j * P c j = 4 * n := by
    intro c
    have h : ∑ j, P c j * P j c = n * 4 := by
      have := congrFun (congrFun hsq c) c
      simpa [Matrix.mul_apply, hdiag] using this
    calc ∑ j, P c j * P c j = ∑ j, P c j * P j c :=
          Finset.sum_congr rfl fun j _ => by rw [hsym j c]
      _ = 4 * n := by rw [h]; ring
  have hne : Nonempty κ := by
    rcases isEmpty_or_nonempty κ with h | h
    · exfalso
      have : (Fintype.card κ : ℤ) = 0 := by simp
      linarith
    · exact h
  obtain ⟨x0⟩ := hne
  have ext1 := extend_orth P n hκ hdiag hrow heven htri
  -- second column
  obtain ⟨x1, -, o1⟩ := ext1 {x0}
    (by intro c hc d hd hcd; simp at hc hd; exact absurd (hc.trans hd.symm) hcd)
    (by simp) (by simp)
  have e01 : P x0 x1 = 0 := o1 x0 (by simp)
  -- third column
  obtain ⟨x2, -, o2⟩ := ext1 {x0, x1}
    (by
      intro c hc d hd hcd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
        first
        | exact absurd rfl hcd
        | assumption
        | (rw [hsym]; assumption))
    (by simp) (lt_of_le_of_lt Finset.card_le_two (by norm_num))
  have e02 : P x0 x2 = 0 := o2 x0 (by simp)
  have e12 : P x1 x2 = 0 := o2 x1 (by simp)
  -- fourth column
  obtain ⟨x3, -, o3⟩ := ext1 {x0, x1, x2}
    (by
      intro c hc d hd hcd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hcd
        | assumption
        | (rw [hsym]; assumption))
    (by simp) (lt_of_le_of_lt Finset.card_le_three (by norm_num))
  have e03 : P x0 x3 = 0 := o3 x0 (by simp)
  have e13 : P x1 x3 = 0 := o3 x1 (by simp)
  have e23 : P x2 x3 = 0 := o3 x2 (by simp)
  set c : Fin 4 → κ := ![x0, x1, x2, x3] with hc
  have horth : ∀ a b, a ≠ b → P (c a) (c b) = 0 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | simp [hc, e01, e02, e12, e03, e13, e23, hsym x1 x0, hsym x2 x0, hsym x2 x1, hsym x3 x0,
          hsym x3 x1, hsym x3 x2]
  -- the matrix of the four chosen columns
  set N : Matrix κ (Fin 4) ℤ := Matrix.of fun j a => P j (c a) with hN
  have hPN : P * N = n • N := by
    ext j a
    have h := congrFun (congrFun hsq j) (c a)
    simpa [Matrix.mul_apply, hN] using h
  have hsymM : Pᵀ = P := by
    ext a b; exact hsym b a
  have hNP : Nᵀ * P = n • Nᵀ := by
    have := congrArg Matrix.transpose hPN
    rwa [Matrix.transpose_mul, hsymM, Matrix.transpose_smul] at this
  have hNN : Nᵀ * N = (4 * n) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
    ext a b
    have h := congrFun (congrFun hsq (c a)) (c b)
    rw [Matrix.mul_apply] at h
    have e : ∀ j, P j (c a) * P j (c b) = P (c a) j * P j (c b) := fun j => by rw [hsym j (c a)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hN, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    rw [Finset.sum_congr rfl fun j _ => e j, h, Matrix.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; rw [hdiag, if_pos rfl]; ring
    · rw [horth a b hab, if_neg hab]; ring
  set Q : Matrix κ κ ℤ := (4 : ℤ) • P - N * Nᵀ with hQ
  have e1 : P * (N * Nᵀ) = n • (N * Nᵀ) := by
    rw [← Matrix.mul_assoc, hPN, Matrix.smul_mul]
  have e2 : N * Nᵀ * P = n • (N * Nᵀ) := by
    rw [Matrix.mul_assoc, hNP, Matrix.mul_smul]
  have e3 : N * Nᵀ * (N * Nᵀ) = (4 * n) • (N * Nᵀ) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Nᵀ, hNN, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  have hQQ : Q * Q = (4 * n) • Q := by
    rw [hQ]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    rw [hsq, e1, e2, e3]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hQsym : ∀ j k, Q j k = Q k j := by
    intro j k
    simp only [hQ, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [hsym j k]
    congr 1
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hQnonneg : ∀ j, 0 ≤ Q j j := by
    intro j
    have h := congrFun (congrFun hQQ j) j
    rw [Matrix.mul_apply] at h
    simp only [Matrix.smul_apply, smul_eq_mul] at h
    have hpos : 0 ≤ ∑ k, Q j k * Q k j :=
      Finset.sum_nonneg fun k _ => by rw [hQsym k j]; exact mul_self_nonneg _
    rw [h] at hpos
    by_contra hneg
    push_neg at hneg
    nlinarith
  have htrace : ∑ j, Q j j = 0 := by
    have t1 : ∑ j, (N * Nᵀ) j j = 16 * n := by
      have := Matrix.trace_mul_comm N Nᵀ
      simp only [Matrix.trace, Matrix.diag_apply] at this
      rw [this, hNN]
      simp [Matrix.smul_apply, Fin.sum_univ_four]
      ring
    have t0 : ∀ j, Q j j = 16 - (N * Nᵀ) j j := by
      intro j
      rw [hQ, Matrix.sub_apply, Matrix.smul_apply, hdiag]
      norm_num
    rw [Finset.sum_congr rfl fun j _ => t0 j, Finset.sum_sub_distrib, t1]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hκ]; ring
  have hQdiag0 : ∀ j, Q j j = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hQnonneg j).mp htrace j (Finset.mem_univ j)
  have hQ0 : ∀ j k, Q j k = 0 := by
    intro j k
    have h := congrFun (congrFun hQQ j) j
    rw [Matrix.mul_apply] at h
    simp only [Matrix.smul_apply, smul_eq_mul, hQdiag0, mul_zero] at h
    have hnn : ∀ k ∈ (Finset.univ : Finset κ), 0 ≤ Q j k * Q k j := fun k _ => by
      rw [hQsym k j]; exact mul_self_nonneg _
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h k (Finset.mem_univ k)
    rw [hQsym k j] at this
    exact mul_self_eq_zero.mp this
  have h4P : ∀ j k, 4 * P j k = ∑ a, N j a * N k a := by
    intro j k
    have := hQ0 j k
    simp only [hQ, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply] at this
    linarith
  -- arithmetic of a column of N
  have hNapp : ∀ j a, N j a = P j (c a) := fun j a => rfl
  have hNev : ∀ j a, (2 : ℤ) ∣ N j a := fun j a => heven j (c a)
  have hNcong : ∀ j a b, (4 : ℤ) ∣ N j a - N j b := by
    intro j a b
    rw [hNapp, hNapp]
    by_cases hab : a = b
    · subst hab; simp
    · have hcab : c a ≠ c b := fun h => by
        have := horth a b hab
        rw [h, hdiag] at this
        norm_num at this
      by_cases hja : j = c a
      · subst hja; rw [hdiag, horth a b hab]; norm_num
      · by_cases hjb : j = c b
        · subst hjb; rw [hdiag, hsym (c b) (c a), horth a b hab]; norm_num
        · have h := htri (c a) (c b) j hcab (Ne.symm hjb) (Ne.symm hja)
          rw [horth a b hab, hsym (c b) j, hsym (c a) j] at h
          have h2 := heven j (c b)
          omega
  have hNsq : ∀ j, N j 0 * N j 0 + N j 1 * N j 1 + N j 2 * N j 2 + N j 3 * N j 3 = 16 := by
    intro j
    have := h4P j j
    rw [hdiag, Fin.sum_univ_four] at this
    linarith
  have htype := fun j => four_types (N j 0) (N j 1) (N j 2) (N j 3) (hNev j 0) (hNev j 1)
    (hNev j 2) (hNev j 3) (hNcong j 0 1) (hNcong j 0 2) (hNcong j 0 3) (hNsq j)
  -- all columns of the second type have the same parity
  have hpar : ∀ j k,
      ((N j 0 = 2 ∨ N j 0 = -2) ∧ (N j 1 = 2 ∨ N j 1 = -2) ∧ (N j 2 = 2 ∨ N j 2 = -2) ∧
        (N j 3 = 2 ∨ N j 3 = -2)) →
      ((N k 0 = 2 ∨ N k 0 = -2) ∧ (N k 1 = 2 ∨ N k 1 = -2) ∧ (N k 2 = 2 ∨ N k 2 = -2) ∧
        (N k 3 = 2 ∨ N k 3 = -2)) →
      N j 0 * N j 1 * N j 2 * N j 3 = N k 0 * N k 1 * N k 2 * N k 3 := by
    intro j k hj hk
    by_cases hjk : j = k
    · subst hjk; rfl
    · have hc0 : ∀ i, (N i 0 = 2 ∨ N i 0 = -2) → i ≠ c 0 := by
        intro i hi h
        rw [h, hNapp, hdiag] at hi
        norm_num at hi
      have h := htri (c 0) j k (Ne.symm (hc0 j hj.1)) hjk (Ne.symm (hc0 k hk.1))
      rw [hsym (c 0) j, hsym (c 0) k, ← hNapp, ← hNapp] at h
      have hd : (4 : ℤ) ∣ P j k := by
        rcases hj.1 with e | e <;> rcases hk.1 with f | f <;> rw [e, f] at h <;> omega
      have h4 := h4P j k
      rw [Fin.sum_univ_four] at h4
      exact parity_same _ _ _ _ _ _ _ _ (P j k) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2 hk.1 hk.2.1
        hk.2.2.1 hk.2.2.2 h4 hd
  obtain ⟨σ, hσ, hσB⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ j,
      ((N j 0 = 2 ∨ N j 0 = -2) ∧ (N j 1 = 2 ∨ N j 1 = -2) ∧ (N j 2 = 2 ∨ N j 2 = -2) ∧
        (N j 3 = 2 ∨ N j 3 = -2)) → N j 0 * N j 1 * N j 2 * N j 3 = -16 * σ := by
    by_cases hex : ∃ j0, ((N j0 0 = 2 ∨ N j0 0 = -2) ∧ (N j0 1 = 2 ∨ N j0 1 = -2) ∧
        (N j0 2 = 2 ∨ N j0 2 = -2) ∧ (N j0 3 = 2 ∨ N j0 3 = -2))
    · obtain ⟨j0, hj0⟩ := hex
      have hprod : N j0 0 * N j0 1 * N j0 2 * N j0 3 = 16 ∨
          N j0 0 * N j0 1 * N j0 2 * N j0 3 = -16 := by
        obtain ⟨h0, h1, h2, h3⟩ := hj0
        rcases h0 with e0 | e0 <;> rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;>
          rcases h3 with e3 | e3 <;> rw [e0, e1, e2, e3] <;> norm_num
      rcases hprod with hp | hp
      · exact ⟨-1, Or.inr rfl, fun j hj => by rw [hpar j j0 hj hj0, hp]; norm_num⟩
      · exact ⟨1, Or.inl rfl, fun j hj => by rw [hpar j j0 hj hj0, hp]; norm_num⟩
    · exact ⟨1, Or.inl rfl, fun j hj => absurd ⟨j, hj⟩ hex⟩
  have hcol : ∀ j,
      (σ * N j 0 + N j 1 + N j 2 + N j 3 = 4 ∨ σ * N j 0 + N j 1 + N j 2 + N j 3 = -4) ∧
      (σ * N j 0 - N j 1 + N j 2 - N j 3 = 4 ∨ σ * N j 0 - N j 1 + N j 2 - N j 3 = -4) ∧
      (σ * N j 0 + N j 1 - N j 2 - N j 3 = 4 ∨ σ * N j 0 + N j 1 - N j 2 - N j 3 = -4) ∧
      (σ * N j 0 - N j 1 - N j 2 + N j 3 = 4 ∨ σ * N j 0 - N j 1 - N j 2 + N j 3 = -4) := by
    intro j
    rcases htype j with hA | hB
    · exact cubeA σ _ _ _ _ hσ hA
    · exact cubeB σ _ _ _ _ hσ hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 (hσB j hB)
  -- the four new rows
  set R4 : Matrix (Fin 4) κ ℤ := (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) * Nᵀ with hR4
  have hR4app : ∀ t j, R4 t j = (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) t 0 * N j 0 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) t 1 * N j 1 +
      (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) t 2 * N j 2 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) t 3 * N j 3 := by
    intro t j
    rw [hR4, Matrix.mul_apply, Fin.sum_univ_four]
    rfl
  have hR4val : ∀ t j, R4 t j = 4 ∨ R4 t j = -4 := by
    intro t j
    obtain ⟨c0, c1, c2, c3⟩ := hcol j
    obtain ⟨r0, r1, r2, r3⟩ := hallHs_row σ (fun a => N j a)
    fin_cases t
    · change R4 0 j = 4 ∨ R4 0 j = -4
      rw [hR4app, r0]; exact c0
    · change R4 1 j = 4 ∨ R4 1 j = -4
      rw [hR4app, r1]; exact c1
    · change R4 2 j = 4 ∨ R4 2 j = -4
      rw [hR4app, r2]; exact c2
    · change R4 3 j = 4 ∨ R4 3 j = -4
      rw [hR4app, r3]; exact c3
  refine ⟨Matrix.of fun t j => R4 t j / 4, fun t j => ?_, ?_⟩
  · show R4 t j / 4 = 1 ∨ R4 t j / 4 = -1
    rcases hR4val t j with h | h <;> rw [h] <;> norm_num
  · have hR4R : ∀ t j, R4 t j = 4 * (R4 t j / 4) := by
      intro t j
      rcases hR4val t j with h | h <;> rw [h] <;> norm_num
    have hm : R4ᵀ * R4 = (4 : ℤ) • (N * Nᵀ) := by
      rw [hR4, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ))ᵀ, hallHs_gram σ hσ, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul]
    ext j k
    have h16 := congrFun (congrFun hm j) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at h16
    rw [← h4P j k] at h16
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    have e2 : ∑ t, R4 t j * R4 t k = 16 * ∑ t, (R4 t j / 4) * (R4 t k / 4) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      conv_lhs => rw [hR4R t j, hR4R t k]
      ring
    linarith

end Abstract2

/-- **Completion, four rows short (integer form).** -/
theorem hadOrder_of_int_partial_four {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (M : Matrix ι (Fin n) ℤ) (h1 : ∀ i j, M i j = 1 ∨ M i j = -1)
    (h2 : M * Mᵀ = (n : ℤ) • (1 : Matrix ι ι ℤ)) (hc : Fintype.card ι + 4 = n) (h4 : 4 ∣ n) :
    (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) n := by
  have hsq1 : ∀ i j, M i j * M i j = 1 := fun i j => by rcases h1 i j with h | h <;> simp [h]
  set P : Matrix (Fin n) (Fin n) ℤ := (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - Mᵀ * M with hP
  have hPapp : ∀ a b, P a b = (if a = b then (n : ℤ) else 0) - ∑ r, M r a * M r b := by
    intro a b
    rw [hP, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hcZ : (Fintype.card ι : ℤ) + 4 = n := by exact_mod_cast hc
  have h4Z : (4 : ℤ) ∣ (n : ℤ) := by exact_mod_cast h4
  have hn : (0 : ℤ) < n := by
    have : (0 : ℤ) ≤ Fintype.card ι := Int.natCast_nonneg _
    linarith
  have hsym : ∀ a b, P a b = P b a := by
    intro a b
    rw [hPapp, hPapp]
    congr 1
    · by_cases h : a = b
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]
    · exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hdiag : ∀ a, P a a = 4 := by
    intro a
    rw [hPapp, if_pos rfl]
    simp only [hsq1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith
  have hMM : Mᵀ * M * (Mᵀ * M) = (n : ℤ) • (Mᵀ * M) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, h2, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  have hsq : P * P = (n : ℤ) • P := by
    rw [hP]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    rw [hMM]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have heven : ∀ a b, (2 : ℤ) ∣ P a b := by
    intro a b
    have hs : (2 : ℤ) ∣ ∑ r, (M r a * M r b + 1) := Finset.dvd_sum fun r _ => by
      rcases h1 r a with h | h <;> rcases h1 r b with g | g <;> rw [h, g] <;> norm_num
    rw [Finset.sum_add_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
    rw [hPapp]
    have hn2 : (2 : ℤ) ∣ (n : ℤ) := Dvd.dvd.trans (by norm_num) h4Z
    split_ifs <;> omega
  have htri : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → (4 : ℤ) ∣ P a b + P b c + P a c := by
    intro a b c hab hbc hac
    have hs : (4 : ℤ) ∣ ∑ r, (M r a * M r b + M r b * M r c + M r a * M r c + 1) :=
      Finset.dvd_sum fun r _ => by
        rcases h1 r a with h | h <;> rcases h1 r b with g | g <;> rcases h1 r c with f | f <;>
          rw [h, g, f] <;> norm_num
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at hs
    rw [hPapp, hPapp, hPapp, if_neg hab, if_neg hbc, if_neg hac]
    omega
  obtain ⟨R, hR1, hR2⟩ := exists_cube_factor P n hn (by simp) hsym hdiag hsq heven htri
  -- assemble the square matrix
  set F : Matrix (ι ⊕ Fin 4) (Fin n) ℤ :=
    Matrix.of fun s j => Sum.elim (fun i => M i j) (fun t => R t j) s with hF
  have hFF : ∀ a b, ∑ s, F s a * F s b = if a = b then (n : ℤ) else 0 := by
    intro a b
    rw [Fintype.sum_sum_type]
    have hR := congrFun (congrFun hR2 a) b
    rw [Matrix.mul_apply] at hR
    simp only [Matrix.transpose_apply] at hR
    simp only [hF, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    rw [hR, hPapp]
    ring
  have hFentry : ∀ s a, F s a = 1 ∨ F s a = -1 := by
    intro s a
    rcases s with i | t
    · exact h1 i a
    · exact hR1 t a
  let e : ι ⊕ Fin 4 ≃ Fin n :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin]; exact hc)
  rw [hadOrder_iff_int_odd]
  refine ⟨Matrix.of fun a k => F (e.symm k) a, fun a k => ?_, ?_⟩
  · show Odd (F (e.symm k) a)
    rcases hFentry (e.symm k) a with h | h <;> rw [h]
    · exact odd_one
    · exact ⟨-1, by ring⟩
  · ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    rw [Equiv.sum_comp e.symm (fun s => F s a * F s b), hFF]
    split_ifs <;> simp

/-- Completion, four rows short, for an arbitrary finite column type. -/
theorem hadOrder_of_int_partial_four' {ρ κ : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [DecidableEq κ] {n : ℕ} (M : Matrix ρ κ ℤ) (h1 : ∀ i j, M i j = 1 ∨ M i j = -1)
    (h2 : M * Mᵀ = (n : ℤ) • (1 : Matrix ρ ρ ℤ)) (hρ : Fintype.card ρ + 4 = n)
    (hκ : Fintype.card κ = n) (h4 : 4 ∣ n) : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) n := by
  let e := Fintype.equivFinOfCardEq hκ
  refine hadOrder_of_int_partial_four (M.submatrix id e.symm) (fun i j => h1 _ _) ?_ hρ h4
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, h2]

theorem hadOrder_of_decoupled {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℕ)
    (hs : Fintype.card ι = 2 * s) (U V : Matrix ι ι ℤ) (C0 : Matrix ι (Fin 4) ℤ)
    (hA : ∀ i j, U i j + V i j = 1 ∨ U i j + V i j = -1)
    (hB : ∀ i j, U i j - V i j = 1 ∨ U i j - V i j = -1)
    (hC : ∀ i t, C0 i t = 1 ∨ C0 i t = -1)
    (hV : V * Vᵀ = ((s : ℤ) + 1) • (1 : Matrix ι ι ℤ))
    (hU : (2 : ℤ) • (U * Uᵀ) + C0 * C0ᵀ = (2 * (s : ℤ) + 2) • (1 : Matrix ι ι ℤ)) :
    (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (4 * s + 4) := by
  have hVe : ∀ i k, ∑ j, V i j * V k j = ((s : ℤ) + 1) * (if i = k then 1 else 0) := by
    intro i k
    have := congrFun (congrFun hV i) k
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at this
    simp only [Matrix.transpose_apply, smul_eq_mul] at this
    exact this
  have hUe : ∀ i k, 2 * ∑ j, U i j * U k j + ∑ t, C0 i t * C0 k t =
      (2 * (s : ℤ) + 2) * (if i = k then 1 else 0) := by
    intro i k
    have := congrFun (congrFun hU i) k
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply,
      Matrix.one_apply] at this
    simp only [Matrix.transpose_apply, smul_eq_mul] at this
    exact this
  have same : ∀ i k, ∑ j, (U i j + V i j) * (U k j + V k j) + ∑ j, (U i j - V i j) * (U k j - V k j) =
      2 * ∑ j, U i j * U k j + 2 * ∑ j, V i j * V k j := by
    intro i k
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have cross : ∀ i k, ∑ j, (U i j + V i j) * (U k j - V k j) + ∑ j, (U i j - V i j) * (U k j + V k j) =
      2 * ∑ j, U i j * U k j - 2 * ∑ j, V i j * V k j := by
    intro i k
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  set M : Matrix (ι ⊕ ι) (Fin 4 ⊕ (ι ⊕ ι)) ℤ := Matrix.of fun r c =>
    Sum.elim
      (fun i => Sum.elim (fun t => C0 i t)
        (Sum.elim (fun j => U i j + V i j) (fun j => U i j - V i j)) c)
      (fun i => Sum.elim (fun t => C0 i t)
        (Sum.elim (fun j => U i j - V i j) (fun j => U i j + V i j)) c) r with hM
  refine hadOrder_of_int_partial_four' M ?_ ?_ ?_ ?_ ⟨s + 1, by ring⟩
  · rintro (i | i) (t | j | j) <;> simp only [hM, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact hC i t
    · exact hA i j
    · exact hB i j
    · exact hC i t
    · exact hB i j
    · exact hA i j
  · ext r r'
    rcases r with i | i <;> rcases r' with k | k <;>
      simp only [hM, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, mul_zero]
    · have h1 := same i k
      have h2 := hUe i k
      have h3 := hVe i k
      push_cast
      split_ifs at h2 h3 ⊢ <;> linarith
    · have h1 := cross i k
      have h2 := hUe i k
      have h3 := hVe i k
      linarith
    · have h1 := cross k i
      have h2 := hUe i k
      have h3 := hVe i k
      have e1 : ∑ j, (U i j - V i j) * (U k j + V k j) = ∑ j, (U k j + V k j) * (U i j - V i j) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      have e2 : ∑ j, (U i j + V i j) * (U k j - V k j) = ∑ j, (U k j - V k j) * (U i j + V i j) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      have e3 : ∑ j, U k j * U i j = ∑ j, U i j * U k j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      have e4 : ∑ j, V k j * V i j = ∑ j, V i j * V k j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      linarith
    · have h1 := same i k
      have h2 := hUe i k
      have h3 := hVe i k
      push_cast
      split_ifs at h2 h3 ⊢ <;> linarith
  · rw [Fintype.card_sum, hs]; ring
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, hs]; ring

theorem exists_isHadZ_of_hadOrder {n : ℕ} (h : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) n) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, (fun {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) => (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) H := by
  obtain ⟨M, hodd, h2⟩ := hadOrder_iff_int_odd.mp h
  refine ⟨M, ?_, h2⟩
  have hrow : ∀ i, ∑ j, M i j * M i j = n := fun i => by
    have := congrFun (congrFun h2 i) i
    simpa [Matrix.mul_apply] using this
  intro i j
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ M i j * M i j - 1 := fun j _ => by
    have := one_le_mul_self_of_odd (hodd i j); linarith
  have hsum : ∑ j, (M i j * M i j - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hrow i]; simp
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ j)
  exact mul_self_eq_one_iff.mp (by linarith)

/-- PATH B: closure under products plus the prime step. -/
theorem allOrders_of_mult_primeStep (hm : (∀ a b : ℕ, Odd a → Odd b → (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (4 * a) → (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (4 * b) → (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (4 * (a * b)))) (hp : (∀ p : ℕ, p.Prime → Odd p → (∀ j, j < p → (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (4 * j)) → (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (4 * p))) : (∀ k : ℕ, (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (4 * k)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simpa using hadOrder_zero
      · have := hadOrder_mul hadOrder_two (ih j (by omega))
        rwa [show 2 * (4 * j) = 4 * (2 * j) by ring] at this
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simpa using hadOrder_two_pow 2
      · obtain ⟨k, hk⟩ : ∃ k, k = 2 * j + 1 := ⟨_, rfl⟩
        rw [← hk] at ih ⊢
        have hodd : Odd k := ⟨j, hk⟩
        by_cases hprime : k.Prime
        · exact hp k hprime hodd fun i hi => ih i hi
        · have h2 : 2 ≤ k := by omega
          have hmf := Nat.minFac_prime (show k ≠ 1 by omega)
          have hdvd := Nat.minFac_dvd k
          obtain ⟨b, hb⟩ := hdvd
          have ha_lt : k.minFac < k := lt_of_le_of_ne (Nat.minFac_le (by omega))
            (fun h => hprime (h ▸ hmf))
          have hb_pos : 0 < b := by
            rcases Nat.eq_zero_or_pos b with rfl | h
            · rw [mul_zero] at hb; omega
            · exact h
          have hb_lt : b < k := by
            have h2' := hmf.two_le
            nlinarith
          have hodd_a : Odd k.minFac := by
            rcases Nat.even_or_odd k.minFac with he | ho
            · exfalso
              have : 2 ∣ k := Dvd.dvd.trans (even_iff_two_dvd.mp he) (Nat.minFac_dvd k)
              omega
            · exact ho
          have hodd_b : Odd b := by
            rcases Nat.even_or_odd b with he | ho
            · exfalso
              have : 2 ∣ k := by rw [hb]; exact Dvd.dvd.mul_left (even_iff_two_dvd.mp he) _
              omega
            · exact ho
          have := hm k.minFac b hodd_a hodd_b (ih _ ha_lt) (ih _ hb_lt)
          rwa [← hb] at this

/-- For a square integer matrix, `K Kᵀ = n` implies `Kᵀ K = n`. -/
lemma int_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℤ) (n : ℤ)
    (hn : n ≠ 0) (h : K * Kᵀ = n • (1 : Matrix ι ι ℤ)) : Kᵀ * K = n • (1 : Matrix ι ι ℤ) := by
  set Kq : Matrix ι ι ℚ := K.map (Int.cast : ℤ → ℚ) with hKq
  have hq : Kq * Kqᵀ = (n : ℚ) • (1 : Matrix ι ι ℚ) := by
    ext i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, hKq, Matrix.map_apply] at this ⊢
    have h2 := congrArg (Int.cast : ℤ → ℚ) this
    push_cast at h2
    exact h2
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have h1 : Kq * (((n : ℚ)⁻¹) • Kqᵀ) = 1 := by
    rw [Matrix.mul_smul, hq, smul_smul, inv_mul_cancel₀ hnq, one_smul]
  have h2 : (((n : ℚ)⁻¹) • Kqᵀ) * Kq = 1 := mul_eq_one_comm.mp h1
  have h3 : Kqᵀ * Kq = (n : ℚ) • (1 : Matrix ι ι ℚ) := by
    rw [Matrix.smul_mul] at h2
    rw [← h2, smul_smul, mul_inv_cancel₀ hnq, one_smul]
  ext i j
  have := congrFun (congrFun h3 i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, hKq, Matrix.map_apply] at this ⊢
  have key : ((∑ k, K k i * K k j : ℤ) : ℚ) = ((n * (if i = j then (1 : ℤ) else 0) : ℤ) : ℚ) := by
    push_cast
    exact this
  exact_mod_cast key

section Field

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section FieldChar

variable {chiZ : F → ℤ} (hchiZ : ∀ x : F, chiZ x = quadraticChar F x)

include hchiZ

lemma chiZ_cases {a : F} (ha : a ≠ 0) : chiZ a = 1 ∨ chiZ a = -1 := by
  rw [hchiZ]
  exact quadraticChar_dichotomy ha

lemma chiZ_mul_self {a : F} (ha : a ≠ 0) : chiZ a * chiZ a = 1 := by
  rcases chiZ_cases hchiZ ha with h | h <;> rw [h] <;> norm_num

lemma chiZ_corr (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ y : F, chiZ (a - y) * chiZ (b - y) = -1 := by
  have h2 : ∑ y : F, ((chiZ (a - y) : ℤ) : ℝ) * ((chiZ (b - y) : ℤ) : ℝ) = -1 :=
    chi_corr (chi := fun x : F => ((chiZ x : ℤ) : ℝ)) (fun x => congrArg (fun z : ℤ => (z : ℝ)) (hchiZ x)) hF hab
  exact_mod_cast h2

lemma chiZ_corr_self (a : F) :
    ∑ y : F, chiZ (a - y) * chiZ (a - y) = (Fintype.card F : ℤ) - 1 := by
  have h2 : ∑ y : F, ((chiZ (a - y) : ℤ) : ℝ) * ((chiZ (a - y) : ℤ) : ℝ) = (Fintype.card F : ℝ) - 1 :=
    chi_corr_self (chi := fun x : F => ((chiZ x : ℤ) : ℝ)) (fun x => congrArg (fun z : ℤ => (z : ℝ)) (hchiZ x)) a
  exact_mod_cast h2

/-- Gram matrix of the core `𝒞 x y = χ(x - y)` on the nonzero elements. -/
lemma core_gram (hF : ringChar F ≠ 2) (x y : {x : F // x ≠ 0}) :
    ∑ z : {z : F // z ≠ 0}, chiZ (x.1 - z.1) * chiZ (y.1 - z.1) =
      if x = y then (Fintype.card F : ℤ) - 2 else -1 - chiZ x.1 * chiZ y.1 := by
  have key := Fintype.sum_eq_add_sum_subtype_ne (fun z : F => chiZ (x.1 - z) * chiZ (y.1 - z)) 0
  simp only [sub_zero] at key
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    rw [chiZ_corr_self hchiZ, chiZ_mul_self hchiZ x.2] at key
    linarith
  · rw [if_neg hxy]
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    rw [chiZ_corr hchiZ hF hne] at key
    linarith

end FieldChar

/-- **Miyamoto's theorem** (via the decoupled form): a finite field of odd order `q` and a Hadamard
matrix of order `q - 1` give a Hadamard matrix of order `4q`. -/
theorem hadOrder_miyamoto (hF : ringChar F ≠ 2) (hK : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (Fintype.card F - 1)) :
    (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (4 * Fintype.card F) := by
  classical
  obtain ⟨chiZ, hchiZ⟩ : ∃ chiZ : F → ℤ, ∀ x : F, chiZ x = quadraticChar F x := ⟨_, fun _ => rfl⟩
  have hcard0 : Fintype.card {x : F // x ≠ 0} = Fintype.card F - 1 := by
    simp [Fintype.card_subtype_compl]
  have hqpos : 1 ≤ Fintype.card F := Fintype.card_pos
  set s := Fintype.card F - 1 with hs
  obtain ⟨K0, hK0e, hK0g⟩ := exists_isHadZ_of_hadOrder hK
  have hsq : (Fintype.card F : ℤ) = (s : ℤ) + 1 := by
    have : Fintype.card F = s + 1 := by omega
    exact_mod_cast this
  let e : {x : F // x ≠ 0} ≃ Fin s := Fintype.equivFinOfCardEq hcard0
  set K : Matrix {x : F // x ≠ 0} {x : F // x ≠ 0} ℤ := K0.submatrix e e with hKdef
  have hKe : ∀ x y, K x y = 1 ∨ K x y = -1 := fun x y => hK0e _ _
  have hKK : K * Kᵀ = (s : ℤ) • (1 : Matrix _ _ ℤ) := by
    rw [hKdef, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hK0g]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, e.injective.eq_iff]
  -- the two matrices and the border
  set Cc : Matrix {x : F // x ≠ 0} {x : F // x ≠ 0} ℤ := Matrix.of fun x y => chiZ (x.1 - y.1)
    with hCc
  have hCc_diag : ∀ x, Cc x x = 0 := fun x => by simp [hCc, hchiZ]
  have hCc_off : ∀ x y, x ≠ y → (Cc x y = 1 ∨ Cc x y = -1) := fun x y hxy => by
    have : x.1 - y.1 ≠ 0 := sub_ne_zero.mpr fun h => hxy (Subtype.ext h)
    simpa [hCc] using chiZ_cases hchiZ this
  have hCcG : ∀ x y, ∑ z, Cc x z * Cc y z =
      if x = y then (s : ℤ) - 1 else -1 - chiZ x.1 * chiZ y.1 := by
    intro x y
    have := core_gram hchiZ hF x y
    simp only [hCc, Matrix.of_apply]
    rw [this, hsq]
    split_ifs <;> ring
  by_cases hs0 : s = 0
  · -- q = 1 is impossible for a field, but the statement is then about order 4
    have : Fintype.card F = 1 := by omega
    rw [this]
    simpa using hadOrder_two_pow 2
  have hsZ : (s : ℤ) ≠ 0 := by exact_mod_cast hs0
  have hKtK : Kᵀ * K = (s : ℤ) • (1 : Matrix _ _ ℤ) := int_transpose_mul_self K s hsZ hKK
  set U : Matrix ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) ℤ :=
    Matrix.fromBlocks Cc 0 0 Cc with hU
  set V : Matrix ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) ℤ :=
    Matrix.fromBlocks 1 K (-Kᵀ) 1 with hV
  set C0 : Matrix ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) (Fin 4) ℤ := Matrix.of fun r =>
    Sum.elim (fun x => ![1, 1, chiZ x.1, chiZ x.1]) (fun x => ![1, -1, chiZ x.1, -chiZ x.1]) r
    with hC0
  have hres := hadOrder_of_decoupled (ι := {x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) s
    (by rw [Fintype.card_sum, hcard0]; ring) U V C0 ?_ ?_ ?_ ?_ ?_
  · have e4 : 4 * s + 4 = 4 * Fintype.card F := by omega
    rwa [e4] at hres
  · -- U + V
    rintro (x | x) (y | y)
    · by_cases hxy : x = y
      · subst hxy; simp [hU, hV, hCc_diag]
      · rcases hCc_off x y hxy with h | h <;> simp [hU, hV, h, Matrix.one_apply_ne hxy]
    · simpa [hU, hV] using hKe x y
    · rcases hKe y x with h | h <;> simp [hU, hV, h]
    · by_cases hxy : x = y
      · subst hxy; simp [hU, hV, hCc_diag]
      · rcases hCc_off x y hxy with h | h <;> simp [hU, hV, h, Matrix.one_apply_ne hxy]
  · -- U - V
    rintro (x | x) (y | y)
    · by_cases hxy : x = y
      · subst hxy; simp [hU, hV, hCc_diag]
      · rcases hCc_off x y hxy with h | h <;> simp [hU, hV, h, Matrix.one_apply_ne hxy]
    · rcases hKe x y with h | h <;> simp [hU, hV, h]
    · rcases hKe y x with h | h <;> simp [hU, hV, h]
    · by_cases hxy : x = y
      · subst hxy; simp [hU, hV, hCc_diag]
      · rcases hCc_off x y hxy with h | h <;> simp [hU, hV, h, Matrix.one_apply_ne hxy]
  · -- C0 entries
    rintro (x | x) t <;> fin_cases t <;> rcases chiZ_cases hchiZ x.2 with h | h <;> simp [hC0, h]
  · -- V Vᵀ
    rw [hV, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_inj]
    simp only [Matrix.transpose_one, Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.one_mul,
      Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hKK, hKtK, smul_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [add_smul, one_smul, add_comm]
    · abel
    · abel
    · rw [add_smul, one_smul]
  · -- 2 U Uᵀ + C0 C0ᵀ
    ext r r'
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_four]
    rcases r with x | x <;> rcases r' with y | y <;>
      simp only [hU, hC0, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        hCcG, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, if_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · by_cases hxy : x = y
      · subst hxy
        have := chiZ_mul_self hchiZ x.2
        rw [if_pos rfl, if_pos rfl]
        nlinarith
      · simp only [if_neg hxy]; ring
    · ring
    · ring
    · by_cases hxy : x = y
      · subst hxy
        have := chiZ_mul_self hchiZ x.2
        rw [if_pos rfl, if_pos rfl]
        nlinarith
      · simp only [if_neg hxy]; ring

end Field

/-- PROVED node: the prime step for `p ≡ 1 (mod 4)`. -/
theorem primeStep_one_mod_four (p : ℕ) (hp : p.Prime) (h1 : p % 4 = 1)
    (ih : ∀ j, j < p → (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (4 * j)) : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (4 * p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    intro h; rw [h] at h1; norm_num at h1
  have hK : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (Fintype.card (ZMod p) - 1) := by
    rw [ZMod.card]
    have := ih ((p - 1) / 4) (by omega)
    have e : 4 * ((p - 1) / 4) = p - 1 := by omega
    rwa [e] at this
  have := hadOrder_miyamoto (F := ZMod p) hchar hK
  rwa [ZMod.card] at this

theorem primeStep_of_primeStep3 (h : (∀ p : ℕ, p.Prime → p % 4 = 3 → (∀ j, j < p → (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (4 * j)) → (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (4 * p))) : (∀ p : ℕ, p.Prime → Odd p → (∀ j, j < p → (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (4 * j)) → (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (4 * p)) := by
  intro p hp hodd ih
  have h2 : p % 2 = 1 := Nat.odd_iff.mp hodd
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · exact primeStep_one_mod_four p hp h1 ih
  · exact h p hp h3 ih

/-- From the internal form to the upstream orthogonality form (transpose). -/
lemma hadPrime_of_hadOrder {n : ℕ} (h : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) n) : ∃ M, Hadamard.IsHadamard' (n := n) M := by
  obtain ⟨M, hent, hmul⟩ := h
  refine ⟨Mᵀ, ?_, ?_⟩
  · intro i j
    simp only [Matrix.transpose_apply, Finset.mem_insert, Finset.mem_singleton]
    exact hent j i
  · rw [Matrix.transpose_transpose, hmul, Fintype.card_fin, Matrix.smul_one_eq_diagonal,
      Matrix.diagonal_natCast]

/-- From the upstream orthogonality form to the internal form (transpose). -/
lemma hadOrder_of_hadPrime {n : ℕ} (h : ∃ M, Hadamard.IsHadamard' (n := n) M) : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) n := by
  obtain ⟨M, hent, horth⟩ := h
  refine ⟨Mᵀ, ?_, ?_⟩
  · intro i j
    have h1 := hent j i
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    exact h1
  · rw [Matrix.transpose_transpose, horth, Fintype.card_fin, Matrix.smul_one_eq_diagonal,
      Matrix.diagonal_natCast]

/-- Paley I for a prime power `q = 3 (mod 4)`. -/
lemma hadOrder_paleyI_primePow (q : ℕ) (hq : IsPrimePow q) (h3 : q % 4 = 3) : (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (q + 1) := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk.ne'
  have := hadOrder_paleyI (F := GaloisField p k) (by rw [hc]; exact h3)
  rwa [hc] at this

/-- Paley II for a prime power `q = 1 (mod 4)`. -/
lemma hadOrder_paleyII_primePow (q : ℕ) (hq : IsPrimePow q) (h1 : q % 4 = 1) :
    (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (2 * (q + 1)) := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk.ne'
  have := hadOrder_paleyII (F := GaloisField p k) (by rw [hc]; exact h1)
  rwa [hc] at this

lemma mult_of_h1 (h1 : H1) : (∀ a b : ℕ, Odd a → Odd b → (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (4 * a) → (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (4 * b) → (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (4 * (a * b))) := by
  intro a b ha hb hA hB
  exact hadOrder_of_hadPrime (h1 a b ha hb (hadPrime_of_hadOrder hA) (hadPrime_of_hadOrder hB))

lemma primeStep3_of_h2 (h2 : H2) : (∀ p : ℕ, p.Prime → p % 4 = 3 → (∀ j, j < p → (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (4 * j)) → (fun (n : ℕ) => ∃ M : Matrix (Fin n) (Fin n) ℝ, (fun {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) => (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) M) (4 * p)) := by
  intro p hp h3 ih
  have hpos := hp.pos
  by_cases hA : IsPrimePow (4 * p - 1)
  · have := hadOrder_paleyI_primePow (4 * p - 1) hA (by omega)
    have e : 4 * p - 1 + 1 = 4 * p := by omega
    rwa [e] at this
  · by_cases hB : IsPrimePow (2 * p - 1)
    · have := hadOrder_paleyII_primePow (2 * p - 1) hB (by omega)
      have e : 2 * (2 * p - 1 + 1) = 4 * p := by omega
      rwa [e] at this
    · exact hadOrder_of_hadPrime (h2 p hp h3 hA hB fun j hj => hadPrime_of_hadOrder (ih j hj))

theorem main : H1 → H2 → type_of% @Hadamard.HadamardConjecture := by
  intro h1 h2 k
  exact exists_isHadamard_of_hadOrder
    (allOrders_of_mult_primeStep (mult_of_h1 h1) (primeStep_of_primeStep3 (primeStep3_of_h2 h2)) k)

end OMA.R_Hadamard_HadamardConjecture_R2
