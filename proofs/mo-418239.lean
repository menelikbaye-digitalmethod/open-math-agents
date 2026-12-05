import OMAStatements.S_mo_418239

/-!
# MathOverflow 418239: a trace inequality for positive semidefinite matrices

Write each `A i` as a sum of rank one matrices `v ⊗ v*`. For rank one matrices `E(σ)` is
`∏ j, G (σ j) j` with `G` the Gram matrix of the vectors (`cyc`), so the sum of `E(σ)` over all
`σ` is a sum of permanents of Gram matrices and `E(1)` is the sum of the products of their
diagonals. The claim is then Marcus's inequality `∏ i, G i i ≤ per G` (`marcus`; M. Marcus, The
permanent analogue of the Hadamard determinant theorem, Bull. Amer. Math. Soc. 69, 1963). It is
proved here by expanding the permanent along the first row and the first column (`per_double`): the
remainder is a quadratic form whose kernel, a mixed permanent, is positive semidefinite because
it is an inner product of symmetrized tensors (`fock`, `kernel_nonneg`).
-/

open OMA.S_mo_418239 Finset ComplexOrder

namespace OMA.P418239

/-- The symmetrized tensor `∑ σ, V (σ 0) ⊗ ⋯ ⊗ V (σ (k-1))`, by coordinates. -/
noncomputable def S {k d : ℕ} (V : Fin k → Fin d → ℂ) (K : Fin k → Fin d) : ℂ :=
  ∑ σ : Equiv.Perm (Fin k), ∏ i, V (σ i) (K i)

/-- The matrix of inner products of the vectors `V p` with the vectors `W q`. -/
noncomputable def mp {k d : ℕ} (V W : Fin k → Fin d → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  fun p q => ∑ x, V p x * star (W q x)

lemma fock {k d : ℕ} (V W : Fin k → Fin d → ℂ) :
    ∑ K, S V K * star (S W K) = k.factorial * (mp V W).permanent := by
  have h : ∀ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k), ∑ K : Fin k → Fin d,
      ∏ i, (V (τ i) (K i) * star (W (σ i) (K i))) = (mp V W).permanent := by
    intro σ
    have e : ∀ τ : Equiv.Perm (Fin k), ∑ K : Fin k → Fin d,
        ∏ i, (V (τ i) (K i) * star (W (σ i) (K i))) = ∏ i, mp V W (τ i) (σ i) := fun τ => by
      simp only [mp]; rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    simp_rw [e]
    refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun τ => ?_
    simpa using Equiv.prod_comp σ fun j => mp V W ((τ * σ⁻¹) j) j
  simp_rw [S, star_sum, star_prod, Finset.sum_mul_sum, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (univ : Finset (Fin k → Fin d)))]
  rw [Finset.sum_comm]
  simp_rw [h]
  simp [Fintype.card_perm]

lemma kernel_nonneg {k d : ℕ} {ι : Type*} [Fintype ι] (c : ι → ℂ) (V : ι → Fin k → Fin d → ℂ) :
    0 ≤ ∑ a, ∑ b, c a * star (c b) * (mp (V a) (V b)).permanent := by
  have h2 : (k.factorial : ℂ) * ∑ a, ∑ b, c a * star (c b) * (mp (V a) (V b)).permanent
      = ∑ K, (∑ a, c a * S (V a) K) * star (∑ a, c a * S (V a) K) := by
    have e : ∀ a b, (k.factorial : ℂ) * (c a * star (c b) * (mp (V a) (V b)).permanent)
        = ∑ K, c a * S (V a) K * (star (c b) * star (S (V b) K)) := fun a b => by
      rw [mul_left_comm, ← fock, Finset.mul_sum]
      exact Finset.sum_congr rfl fun K _ => by ring
    simp_rw [star_sum, star_mul', Finset.sum_mul_sum, Finset.mul_sum, e]
    rw [Finset.sum_comm (s := (univ : Finset (Fin k → Fin d)))]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have h3 : 0 ≤ (k.factorial : ℂ) * ∑ a, ∑ b, c a * star (c b) * (mp (V a) (V b)).permanent := by
    rw [h2]; exact Finset.sum_nonneg fun K _ => mul_star_self_nonneg _
  have h4 : ∀ X : ℂ, X = ((k.factorial : ℝ)⁻¹ : ℝ) * ((k.factorial : ℂ) * X) := fun X => by
    have := Nat.factorial_ne_zero k
    push_cast; field_simp
  rw [h4 (∑ a, ∑ b, c a * star (c b) * (mp (V a) (V b)).permanent)]
  exact mul_nonneg (Complex.zero_le_real.2 (by positivity)) h3

/-- The indices other than `p`, listed as `x ↦ swap 0 p (x + 1)`. -/
def r {n : ℕ} (p : Fin (n + 1)) (x : Fin n) : Fin (n + 1) := Equiv.swap 0 p x.succ

/-- The indices other than `0` and `i + 1`. -/
def s {N : ℕ} (i : Fin (N + 1)) (x : Fin N) : Fin (N + 2) := (r i x).succ

lemma per_col {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    M.permanent = ∑ p, M p 0 * (M.submatrix (r p) Fin.succ).permanent := by
  simp only [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ,
    Finset.sum_map, Finset.sum_product, Fin.prod_univ_succ, Equiv.toEmbedding_apply,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Finset.mul_sum, Matrix.submatrix_apply, r]

lemma per_row {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    M.permanent = ∑ q, M 0 q * (M.submatrix Fin.succ (r q)).permanent := by
  rw [← Matrix.permanent_transpose, per_col]
  exact Finset.sum_congr rfl fun q _ => by rw [← Matrix.permanent_transpose]; rfl

lemma per_double {N : ℕ} (M : Matrix (Fin (N + 2)) (Fin (N + 2)) ℂ) :
    M.permanent = M 0 0 * (M.submatrix Fin.succ Fin.succ).permanent
      + ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          M i.succ 0 * M 0 j.succ * (M.submatrix (s i) (s j)).permanent := by
  rw [per_col, Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : ∀ x : Fin N, r i.succ (Equiv.swap 0 i x.succ) = s i x := fun x =>
    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) fun h => Fin.succ_ne_zero x (by
      simpa using congrArg (Equiv.swap 0 i) (Fin.succ_injective _ h))
  have h3 : ((M.submatrix (r i.succ) Fin.succ).submatrix (Equiv.swap 0 i) id).submatrix
      Fin.succ = fun (c : Fin N → Fin (N + 1)) => M.submatrix (s i) (Fin.succ ∘ c) := by
    funext c; ext p y; simp only [Matrix.submatrix_apply, id, h2]; rfl
  rw [← Matrix.permanent_permute_cols (Equiv.swap 0 i), per_row, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h3]
  have h1 : r i.succ (Equiv.swap 0 i 0) = 0 := by simp [r]
  simp only [Matrix.submatrix_apply, id, h1, mul_assoc]
  rfl

/-- Marcus's inequality: the permanent of a Gram matrix is at least the product of its
diagonal entries. -/
lemma marcus {d : ℕ} : ∀ (n : ℕ) (w : Fin n → Fin d → ℂ), ∏ i, mp w w i i ≤ (mp w w).permanent
  | 0, w => by simp [Matrix.permanent]
  | 1, w => by simp [Matrix.permanent_unique]
  | N + 2, w => by
    have ih := marcus (N + 1) fun i => w i.succ
    have h00 : 0 ≤ mp w w 0 0 := Finset.sum_nonneg fun x _ => mul_star_self_nonneg _
    have hk := kernel_nonneg (fun i : Fin (N + 1) => mp w w i.succ 0) fun i p => w (s i p)
    have hs : ∀ j : Fin (N + 1), mp w w 0 j.succ = star (mp w w j.succ 0) := fun j => by
      simp [mp, mul_comm]
    rw [per_double, Fin.prod_univ_succ]
    refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ih h00) ?_
    simp_rw [hs]
    exact hk

lemma cyc {n d : ℕ} (w : Fin n → Fin d → ℂ) (σ : Equiv.Perm (Fin n)) :
    ∑ K : Fin n → Fin d, ∏ i, (w i (K i) * star (w i (K (σ i)))) = ∏ j, mp w w (σ j) j := by
  simp only [mp]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) _ _ fun K => ?_
  simp only [Finset.prod_mul_distrib]
  congr 1
  exact (Equiv.prod_comp σ fun i => w i (K i)).symm

end OMA.P418239

open OMA.P418239 in
theorem OMA.solution : type_of% @OMA.S_mo_418239.main := by
  intro n m A _ hA
  choose r v hv using fun i => Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (hA i)
  have hAe : ∀ i k l, A i k l = ∑ a : Fin (r i), v i a k * star (v i a l) := fun i k l => by
    rw [hv i]; simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hE : ∀ σ, E A σ = ∑ a : (∀ i, Fin (r i)),
      ∏ j, mp (fun i => v i (a i)) (fun i => v i (a i)) (σ j) j := by
    intro σ
    simp_rw [E, hAe, Finset.prod_univ_sum, Fintype.piFinset_univ]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => cyc (fun i => v i (a i)) σ
  have hle : E A 1 ≤ ∑ σ, E A σ := by
    simp_rw [hE]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun a _ => by
      simpa [Matrix.permanent] using marcus n (fun i => v i (a i))
  have h0 := sub_nonneg.2 hle
  rw [← Finset.sum_erase_eq_sub (mem_univ _), Complex.nonneg_iff] at h0
  exact ⟨h0.1, h0.2.symm⟩
