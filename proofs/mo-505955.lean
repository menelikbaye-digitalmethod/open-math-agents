import OMAStatements.S_mo_505955
import Mathlib

-- Problem: mo-505955, for an invertible complex matrix A some power of A, conjugated by a permutation matrix, has an LU decomposition
-- Upstream: formal-conjectures statements/mo-505955.lean:0 (declaration OMA.S_mo_505955.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: a proof for every n, with the identity permutation.
-- Step 1. Call a finitely generated space W of complex sequences good if the shift
-- (s (k) to s (k + 1)) maps W onto W. On a good space the shift is injective, so a sequence in
-- W that vanishes at every k >= 1 also vanishes at 0. Products and powers of good spaces are
-- good, since the shift is an algebra homomorphism for the pointwise product.
-- Step 2. For invertible A the span of the entry sequences k to (A^k) i l is good: the shift
-- of an entry sequence is a combination of entry sequences with the coefficients of A, and an
-- entry sequence is a combination of shifted ones with the coefficients of the inverse of A.
-- Step 3. The leading principal minor of size j of A^k is, as a sequence in k, a sum of products
-- of j entry sequences, so the product over j of all leading principal minors lies in a good
-- space. At k = 0 this product is 1. Hence it is nonzero at some k >= 1: all leading principal
-- minors of A^k are nonzero.
-- Step 4. A square matrix whose leading principal minors are all nonzero is a product of a
-- lower triangular and an upper triangular matrix (induction on the size, bordering).
-- So the conjecture of the question holds, and no permutation is needed.
-- The MathOverflow question 505955 had no answer when read through the Stack Exchange API on
-- 2026-11-29; the asker reports proofs for n = 2 and n = 3, and the comments mention a deleted
-- contribution that was not available. No search of the literature beyond that thread was
-- made, so no claim of priority is made.

namespace OMA.Mo505955

abbrev Sq : Type := ℕ → ℂ

/-- The shift of sequences, as an algebra homomorphism. -/
def sh : Sq →ₐ[ℂ] Sq where
  toFun s := fun k => s (k + 1)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- A finitely generated space of sequences that the shift maps onto itself. -/
def Good (W : Submodule ℂ Sq) : Prop := W.FG ∧ W.map sh.toLinearMap = W

theorem good_pow {W : Submodule ℂ Sq} (h : Good W) (d : ℕ) : Good (W ^ d) :=
  ⟨h.1.pow d, by rw [Submodule.map_pow, h.2]⟩

theorem good_zero {W : Submodule ℂ Sq} (h : Good W) {s : Sq} (hs : s ∈ W)
    (h0 : ∀ k, s (k + 1) = 0) : s 0 = 0 := by
  have : FiniteDimensional ℂ W := (Submodule.fg_iff_finiteDimensional W).1 h.1
  have hmem : ∀ x ∈ W, sh.toLinearMap x ∈ W := fun x hx => by
    rw [← h.2]
    exact Submodule.mem_map_of_mem hx
  have hsurj : Function.Surjective (sh.toLinearMap.restrict hmem) := by
    rintro ⟨y, hy⟩
    have hy' := hy
    rw [← h.2] at hy'
    obtain ⟨x, hx, hxy⟩ := hy'
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hinj : Function.Injective (sh.toLinearMap.restrict hmem) :=
    LinearMap.injective_iff_surjective.2 hsurj
  have h1 : (sh.toLinearMap.restrict hmem) ⟨s, hs⟩ = 0 := Subtype.ext (funext h0)
  have hs0 : (⟨s, hs⟩ : W) = 0 := hinj (h1.trans (map_zero _).symm)
  exact congrFun (congrArg Subtype.val hs0) 0

theorem prod_mem_pow_sum {ι : Type} (s : Finset ι) (W : Submodule ℂ Sq) (f : ι → Sq)
    (d : ι → ℕ) (h : ∀ i ∈ s, f i ∈ W ^ d i) : ∏ i ∈ s, f i ∈ W ^ (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
    exact Submodule.one_le.1 le_rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    exact Submodule.mul_mem_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

section
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)

/-- The sequence of the `(i, l)` entries of the powers of `A`. -/
def ent (i l : Fin n) : Sq := fun k => (A ^ k) i l

def WA : Submodule ℂ Sq := Submodule.span ℂ (Set.range fun p : Fin n × Fin n => ent A p.1 p.2)

theorem ent_mem (i l : Fin n) : ent A i l ∈ WA A := Submodule.subset_span ⟨(i, l), rfl⟩

theorem good_WA (hA : IsUnit A) : Good (WA A) := by
  refine ⟨Submodule.fg_span (Set.finite_range _), ?_⟩
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  unfold WA
  rw [Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨⟨i, l⟩, rfl⟩, rfl⟩
    have e : sh.toLinearMap (ent A i l) = ∑ m, A i m • ent A m l := by
      funext k
      show (A ^ (k + 1)) i l = (∑ m, A i m • ent A m l) k
      rw [pow_succ', Matrix.mul_apply, Finset.sum_apply]
      rfl
    rw [e]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (ent_mem A m l)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, l⟩, rfl⟩
    have e : ent A i l = ∑ m, A⁻¹ i m • sh.toLinearMap (ent A m l) := by
      funext k
      rw [Finset.sum_apply]
      show (A ^ k) i l = ∑ m, A⁻¹ i m * (A ^ (k + 1)) m l
      rw [← Matrix.mul_apply, pow_succ', ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdet,
        Matrix.one_mul]
    show ent A i l ∈ _
    rw [e]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, ⟨(m, l), rfl⟩, rfl⟩)

/-- The sequence of the leading principal minors of size `j` of the powers of `A`. -/
noncomputable def mn (j : Fin (n + 1)) : Sq := fun k =>
  ((A ^ k).submatrix (Fin.castLE (Nat.le_of_lt_succ j.2)) (Fin.castLE (Nat.le_of_lt_succ j.2))).det

theorem mn_mem (j : Fin (n + 1)) : mn A j ∈ WA A ^ (j : ℕ) := by
  have e : mn A j = ∑ σ : Equiv.Perm (Fin j), Equiv.Perm.sign σ •
      ∏ i : Fin j, ent A (Fin.castLE (Nat.le_of_lt_succ j.2) (σ i))
        (Fin.castLE (Nat.le_of_lt_succ j.2) i) := by
    funext k
    rw [Finset.sum_apply]
    show Matrix.det _ = _
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def, Pi.smul_apply, Finset.prod_apply]
    rfl
  rw [e]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  have h := prod_mem_pow_sum (Finset.univ : Finset (Fin j)) (WA A)
    (fun i => ent A (Fin.castLE (Nat.le_of_lt_succ j.2) (σ i))
      (Fin.castLE (Nat.le_of_lt_succ j.2) i)) (fun _ => 1)
    (fun i _ => by rw [pow_one]; exact ent_mem A _ _)
  simpa using h

theorem exists_pow (hA : IsUnit A) : ∃ k, 1 ≤ k ∧ ∀ j : Fin (n + 1), mn A j k ≠ 0 := by
  by_contra hcon
  have hall : ∀ k, ∃ j : Fin (n + 1), mn A j (k + 1) = 0 := by
    intro k
    by_contra hk
    exact hcon ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), fun j hj => hk ⟨j, hj⟩⟩
  have hF : ∏ j : Fin (n + 1), mn A j ∈ WA A ^ (∑ j : Fin (n + 1), (j : ℕ)) :=
    prod_mem_pow_sum Finset.univ (WA A) (mn A) (fun j => (j : ℕ)) (fun j _ => mn_mem A j)
  have h0 := good_zero (good_pow (good_WA A hA) _) hF (fun k => by
    obtain ⟨j, hj⟩ := hall k
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj)
  rw [Finset.prod_apply] at h0
  have h1 : ∀ j : Fin (n + 1), mn A j 0 = 1 := by
    intro j
    show Matrix.det _ = 1
    rw [pow_zero, Matrix.submatrix_one _ (Fin.castLE_injective _), Matrix.det_one]
  simp [h1] at h0

end

theorem lu_of_minors : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ),
    (∀ (j : ℕ) (h : j ≤ n), (M.submatrix (Fin.castLE h) (Fin.castLE h)).det ≠ 0) →
    ∃ L U : Matrix (Fin n) (Fin n) ℂ,
      (∀ i j, i < j → L i j = 0) ∧ (∀ i j, j < i → U i j = 0) ∧ M = L * U := by
  intro n
  induction n with
  | zero =>
    intro M _
    exact ⟨0, 0, fun _ _ _ => rfl, fun _ _ _ => rfl, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro M hM
    have hM' : ∀ (j : ℕ) (h : j ≤ n), ((M.submatrix Fin.castSucc Fin.castSucc).submatrix
        (Fin.castLE h) (Fin.castLE h)).det ≠ 0 := by
      intro j h
      have h1 := hM j (h.trans (Nat.le_succ n))
      rw [Matrix.submatrix_submatrix]
      have e : (Fin.castSucc ∘ Fin.castLE h : Fin j → Fin (n + 1)) =
          Fin.castLE (h.trans (Nat.le_succ n)) := by
        funext x
        exact Fin.ext rfl
      rw [e]
      exact h1
    obtain ⟨L', U', hL', hU', hLU⟩ := ih (M.submatrix Fin.castSucc Fin.castSucc) hM'
    have hdet : (L' * U').det ≠ 0 := by
      have h1 := hM' n le_rfl
      rw [← hLU]
      have e : (Fin.castLE (le_refl n) : Fin n → Fin n) = id := by
        funext x
        exact Fin.ext rfl
      rw [e, Matrix.submatrix_id_id] at h1
      exact h1
    rw [Matrix.det_mul] at hdet
    have hdL : IsUnit L'.det := isUnit_iff_ne_zero.2 (left_ne_zero_of_mul hdet)
    have hdU : IsUnit U'.det := isUnit_iff_ne_zero.2 (right_ne_zero_of_mul hdet)
    obtain ⟨x, hxU⟩ : ∃ x : Fin n → ℂ, Matrix.vecMul x U' = fun j => M (Fin.last n) j.castSucc :=
      ⟨Matrix.vecMul (fun j => M (Fin.last n) j.castSucc) U'⁻¹, by
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdU, Matrix.vecMul_one]⟩
    obtain ⟨y, hLy⟩ : ∃ y : Fin n → ℂ, Matrix.mulVec L' y = fun i => M i.castSucc (Fin.last n) :=
      ⟨Matrix.mulVec L'⁻¹ (fun i => M i.castSucc (Fin.last n)), by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdL, Matrix.one_mulVec]⟩
    refine ⟨Matrix.of fun i j => Fin.lastCases (Fin.lastCases (1 : ℂ) (fun j' => x j') j)
        (fun i' => Fin.lastCases (0 : ℂ) (fun j' => L' i' j') j) i,
      Matrix.of fun i j => Fin.lastCases
        (Fin.lastCases (M (Fin.last n) (Fin.last n) - ∑ m, x m * y m) (fun _ => (0 : ℂ)) j)
        (fun i' => Fin.lastCases (y i') (fun j' => U' i' j') j) i, ?_, ?_, ?_⟩
    · intro i j hij
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.2 (Fin.le_last j))
      | cast i' =>
        induction j using Fin.lastCases with
        | last => simp
        | cast j' =>
          simp only [Matrix.of_apply, Fin.lastCases_castSucc]
          exact hL' i' j' (Fin.castSucc_lt_castSucc_iff.1 hij)
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast j' => simp
      | cast i' =>
        induction j using Fin.lastCases with
        | last => exact absurd hij (not_lt.2 (Fin.le_last _))
        | cast j' =>
          simp only [Matrix.of_apply, Fin.lastCases_castSucc]
          exact hU' i' j' (Fin.castSucc_lt_castSucc_iff.1 hij)
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => simp
        | cast j' =>
          have h1 := congrFun hxU j'
          simp only [Matrix.vecMul, dotProduct] at h1
          simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero,
            add_zero]
          exact h1.symm
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          have h1 := congrFun hLy i'
          simp only [Matrix.mulVec, dotProduct] at h1
          simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul,
            add_zero]
          exact h1.symm
        | cast j' =>
          have h1 := congrFun (congrFun hLU i') j'
          rw [Matrix.mul_apply] at h1
          simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul,
            add_zero]
          exact h1

end OMA.Mo505955

theorem OMA.solution : type_of% @OMA.S_mo_505955.main := by
  intro n A hA
  obtain ⟨k, hk, hmn⟩ := OMA.Mo505955.exists_pow A hA
  obtain ⟨L, U, hL, hU, hLU⟩ := OMA.Mo505955.lu_of_minors n (A ^ k)
    (fun j h => hmn ⟨j, Nat.lt_succ_of_le h⟩)
  refine ⟨k, 1, hk, L, U, hL, hU, ?_⟩
  rw [← hLU]
  simp
