import OMAStatements.S_oeis_a330607
import Mathlib

-- Problem: A330607: T(n,k) = number of solutions to Sum_{i=1..n} x_i^2 == k (mod 5) with x_i in 0..4.
-- Upstream: formal-conjectures statements/oeis-a330607.lean:0 (declaration OMA.S_oeis_a330607.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Write O(n) for the n X n orthogonal matrices over ZMod 5 and S(n) for its unit vectors, so that
T(n,1) = |S(n)| and A071304(n) = |O(n)|/2. The first row of an orthogonal matrix is a unit vector,
every unit vector is the first row of some orthogonal matrix (a reflection), and the orthogonal
matrices with first row e_0 are the block matrices diag(1, A) with A ∈ O(n-1). Hence
|O(n)| = |S(n)| |O(n-1)|, and |O(n-1)| ≠ 0 since it contains the identity, which gives
T(n,1) = A071304(n)/A071304(n-1).

The helper lemmas oG ... oG_succ below are reused, unchanged, from the merged proof
proofs/oeis-a071304.lean on main (the recurrence A071304(n+1) = A071304(n) * b(n+1)). -/

namespace OMA.P_oeis_a330607

open Matrix

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Orthogonal `n x n` matrices. -/
def oG (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) : Finset (Matrix (Fin n) (Fin n) K) :=
  Finset.univ.filter (fun M => M * Mᵀ = 1)

/-- Unit vectors. -/
def sph (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) : Finset (Fin n → K) :=
  Finset.univ.filter (fun x => x ⬝ᵥ x = 1)

/-- The reflection along `w`. -/
def o_refl {m : ℕ} (w : Fin m → K) : Matrix (Fin m) (Fin m) K :=
  1 - (2 / (w ⬝ᵥ w)) • vecMulVec w w

theorem o_refl_transpose {m : ℕ} (w : Fin m → K) : (o_refl w)ᵀ = o_refl w := by
  simp [o_refl, transpose_sub, transpose_smul]

theorem o_refl_orth {m : ℕ} (w : Fin m → K) (hw : w ⬝ᵥ w ≠ 0) : o_refl w * (o_refl w)ᵀ = 1 := by
  rw [o_refl_transpose]
  have hV : vecMulVec w w * vecMulVec w w = (w ⬝ᵥ w) • vecMulVec w w := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  set c : K := 2 / (w ⬝ᵥ w) with hc
  have hcc : c * c * (w ⬝ᵥ w) = 2 * c := by rw [hc]; field_simp
  unfold o_refl
  rw [← hc, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm, hV, smul_smul,
    hcc]
  rw [two_mul, add_smul]
  abel

theorem o_refl_row0 {n : ℕ} (h2 : (2 : K) ≠ 0) (v : Fin (n + 1) → K) (hv : v ⬝ᵥ v = 1)
    (hw : (Pi.single 0 1 - v) ⬝ᵥ (Pi.single 0 1 - v) ≠ 0) :
    o_refl (Pi.single 0 1 - v) 0 = v := by
  set e : Fin (n + 1) → K := Pi.single 0 1 with he
  have hee : e ⬝ᵥ e = 1 := by simp [he]
  have hev : e ⬝ᵥ v = v 0 := by simp [he]
  have hve : v ⬝ᵥ e = v 0 := by simp [he]
  have hww : (e - v) ⬝ᵥ (e - v) = 2 * (1 - v 0) := by
    simp only [sub_dotProduct, dotProduct_sub, hee, hev, hve, hv]; ring
  have h1 : (1 : K) - v 0 ≠ 0 := by
    intro h; apply hw; rw [hww, h, mul_zero]
  have hw0 : (e - v) 0 = 1 - v 0 := by simp [he]
  funext j
  simp only [o_refl, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, hww, hw0]
  have key : 2 / (2 * (1 - v 0)) * ((1 - v 0) * (e - v) j) = (e - v) j := by
    field_simp
  rw [key]
  by_cases hj : j = 0
  · subst hj; simp [he]
  · simp [he, hj, Ne.symm hj]

theorem o_refl_row0' {n : ℕ} (h2 : (2 : K) ≠ 0) (v : Fin (n + 1) → K) (hv : v ⬝ᵥ v = 1)
    (hw : (Pi.single 0 1 + v) ⬝ᵥ (Pi.single 0 1 + v) ≠ 0) :
    o_refl (Pi.single 0 1 + v) 0 = -v := by
  set e : Fin (n + 1) → K := Pi.single 0 1 with he
  have hee : e ⬝ᵥ e = 1 := by simp [he]
  have hev : e ⬝ᵥ v = v 0 := by simp [he]
  have hve : v ⬝ᵥ e = v 0 := by simp [he]
  have hww : (e + v) ⬝ᵥ (e + v) = 2 * (1 + v 0) := by
    simp only [add_dotProduct, dotProduct_add, hee, hev, hve, hv]; ring
  have h1 : (1 : K) + v 0 ≠ 0 := by
    intro h; apply hw; rw [hww, h, mul_zero]
  have hw0 : (e + v) 0 = 1 + v 0 := by simp [he]
  funext j
  simp only [o_refl, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, hww, hw0]
  have key : 2 / (2 * (1 + v 0)) * ((1 + v 0) * (e + v) j) = (e + v) j := by
    field_simp
  rw [key]
  by_cases hj : j = 0
  · subst hj; simp [he]
  · simp [he, hj, Ne.symm hj]

theorem o_row_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) K) (i : Fin m) : (A * B) i = A i ᵥ* B := by
  funext j; simp [Matrix.mul_apply, vecMul, dotProduct]

theorem o_one_row {m : ℕ} (i : Fin m) : (1 : Matrix (Fin m) (Fin m) K) i = Pi.single i 1 := by
  funext j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]

theorem o_trans_exists {n : ℕ} (h2 : (2 : K) ≠ 0) (v : Fin (n + 1) → K) (hv : v ⬝ᵥ v = 1) :
    ∃ R : Matrix (Fin (n + 1)) (Fin (n + 1)) K, R * Rᵀ = 1 ∧ R 0 = v := by
  set e : Fin (n + 1) → K := Pi.single 0 1 with he
  have hee : e ⬝ᵥ e = 1 := by simp [he]
  have hev : e ⬝ᵥ v = v 0 := by simp [he]
  have hve : v ⬝ᵥ e = v 0 := by simp [he]
  have hsum : (e - v) ⬝ᵥ (e - v) + (e + v) ⬝ᵥ (e + v) = 4 := by
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, hee, hev, hve, hv]
    ring
  by_cases hw : (e - v) ⬝ᵥ (e - v) = 0
  · have hu : (e + v) ⬝ᵥ (e + v) ≠ 0 := by
      rw [hw, zero_add] at hsum; rw [hsum]
      intro h4; apply h2
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this] at h4
      exact (mul_self_eq_zero.1 h4)
    refine ⟨-o_refl (e + v), ?_, ?_⟩
    · rw [transpose_neg, neg_mul_neg]; exact o_refl_orth _ hu
    · rw [show (-o_refl (e + v)) 0 = -(o_refl (e + v) 0) from rfl, o_refl_row0' h2 v hv hu, neg_neg]
  · exact ⟨o_refl (e - v), o_refl_orth _ hw, o_refl_row0 h2 v hv hw⟩


theorem o_fiber_eq {n : ℕ} (h2 : (2 : K) ≠ 0) (v : Fin (n + 1) → K) (hv : v ⬝ᵥ v = 1) :
    ((oG K (n + 1)).filter (fun M => M 0 = v)).card =
      ((oG K (n + 1)).filter (fun M => M 0 = Pi.single 0 1)).card := by
  obtain ⟨R, hR, hR0⟩ := o_trans_exists h2 v hv
  have hR' : Rᵀ * R = 1 := mul_eq_one_comm.1 hR
  apply Finset.card_nbij' (fun M => M * Rᵀ) (fun M => M * R)
  · intro M hM
    simp only [Finset.mem_coe, oG, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    obtain ⟨hM1, hM2⟩ := hM
    refine ⟨?_, ?_⟩
    · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hR',
        Matrix.one_mul, hM1]
    · rw [o_row_mul, hM2, ← hR0, ← o_row_mul, hR, o_one_row]
  · intro M hM
    simp only [Finset.mem_coe, oG, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    obtain ⟨hM1, hM2⟩ := hM
    refine ⟨?_, ?_⟩
    · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R, hR, Matrix.one_mul, hM1]
    · rw [o_row_mul, hM2, single_vecMul, one_smul, ← hR0]; rfl
  · intro M _
    simp only
    rw [Matrix.mul_assoc, hR', Matrix.mul_one]
  · intro M _
    simp only
    rw [Matrix.mul_assoc, hR, Matrix.mul_one]


/-- The block matrix `diag(1, A)`. -/
def bext {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cons (Fin.cons (1 : K) (0 : Fin n → K)) (fun i => Fin.cons (0 : K) (A i)))

omit [Fintype K] [DecidableEq K] in
theorem bext_00 {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : bext A 0 0 = 1 := by simp [bext]
omit [Fintype K] [DecidableEq K] in
theorem bext_0s {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (j : Fin n) : bext A 0 j.succ = 0 := by
  simp [bext]
omit [Fintype K] [DecidableEq K] in
theorem bext_s0 {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i : Fin n) : bext A i.succ 0 = 0 := by
  simp [bext]
omit [Fintype K] [DecidableEq K] in
theorem bext_ss {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) : bext A i.succ j.succ = A i j := by
  simp [bext]

theorem o_block_card {n : ℕ} :
    ((oG K (n + 1)).filter (fun M => M 0 = Pi.single 0 1)).card = (oG K n).card := by
  have col0 : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) K, M * Mᵀ = 1 → M 0 = Pi.single 0 1 →
      ∀ i : Fin n, M i.succ 0 = 0 := by
    intro M h1 h2 i
    have := congrFun (congrFun h1 i.succ) 0
    rw [Matrix.mul_apply] at this
    simp only [transpose_apply, h2, Matrix.one_apply, Fin.succ_ne_zero, if_false] at this
    simpa [Pi.single_apply] using this
  apply Finset.card_nbij' (fun M => M.submatrix Fin.succ Fin.succ) bext
  · intro M hM
    simp only [Finset.mem_coe, oG, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    obtain ⟨h1, h2⟩ := hM
    ext i j
    have := congrFun (congrFun h1 i.succ) j.succ
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at this
    simp only [transpose_apply, col0 M h1 h2, zero_mul, zero_add, Matrix.one_apply,
      Fin.succ_inj] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa using this
  · intro A hA
    simp only [Finset.mem_coe, oG, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    refine ⟨?_, ?_⟩
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [bext_00, bext_0s]
      · simp [bext_00, bext_0s, bext_s0, Matrix.one_apply, (Fin.succ_ne_zero j').symm]
      · simp [bext_00, bext_0s, bext_s0, Matrix.one_apply, Fin.succ_ne_zero i']
      · have := congrFun (congrFun hA i') j'
        rw [Matrix.mul_apply] at this
        simp only [transpose_apply] at this
        simp [bext_s0, bext_ss, this, Matrix.one_apply]
    · funext j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp [bext_00]
      · simp [bext_0s, Pi.single_apply, Fin.succ_ne_zero j']
  · intro M hM
    simp only [Finset.mem_coe, oG, Finset.mem_filter, Finset.mem_univ, true_and] at hM
    obtain ⟨h1, h2⟩ := hM
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · rw [bext_00, h2]; simp
    · rw [bext_0s, h2]; simp [Pi.single_apply, Fin.succ_ne_zero j']
    · rw [bext_s0, col0 M h1 h2 i']
    · rw [bext_ss]; rfl
  · intro A _
    ext i j
    simp [bext_ss]

theorem oG_succ {n : ℕ} (h2 : (2 : K) ≠ 0) :
    (oG K (n + 1)).card = (sph K (n + 1)).card * (oG K n).card := by
  have H : ∀ M ∈ oG K (n + 1), M 0 ∈ sph K (n + 1) := by
    intro M hM
    simp only [oG, sph, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
    have := congrFun (congrFun hM 0) 0
    rw [Matrix.mul_apply] at this
    simpa [dotProduct] using this
  rw [Finset.card_eq_sum_card_fiberwise H]
  have : ∀ v ∈ sph K (n + 1), ((oG K (n + 1)).filter (fun M => M 0 = v)).card = (oG K n).card := by
    intro v hv
    simp only [sph, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [o_fiber_eq h2 v hv, o_block_card]
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]


theorem oG_even (h2 : (2 : K) ≠ 0) (hs : 2 ∣ (sph K 1).card) :
    ∀ n : ℕ, 1 ≤ n → 2 ∣ (oG K n).card := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rw [oG_succ h2]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact Dvd.dvd.mul_right hs _
    · exact Dvd.dvd.mul_left (ih h) _


instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem ncard_oG (n : ℕ) : {M : Matrix (Fin n) (Fin n) (ZMod 5) | M * M.transpose = 1}.ncard =
    (oG (ZMod 5) n).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext M
  simp [oG]

theorem key (n : ℕ) (x : Fin n → ZMod 5) :
    x ⬝ᵥ x = 1 ↔ (∑ i, (ZMod.val (x i)) ^ 2) % 5 = 1 := by
  have h : ((∑ i, (ZMod.val (x i)) ^ 2 : ℕ) : ZMod 5) = x ⬝ᵥ x := by
    push_cast
    simp only [ZMod.natCast_zmod_val, dotProduct, sq]
  rw [← h, show (1 : ZMod 5) = ((1 : ℕ) : ZMod 5) by norm_num, ZMod.natCast_eq_natCast_iff']

theorem T1_eq (n : ℕ) : OMA.S_oeis_a330607.T n 1 = (sph (ZMod 5) n).card := by
  unfold OMA.S_oeis_a330607.T sph
  apply Finset.card_bij (fun x _ => (x : Fin n → ZMod 5))
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (key n x).mpr (Finset.mem_filter.mp hx).2⟩
  · intro a _ b _ h
    exact h
  · intro y hy
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (key n y).mp (Finset.mem_filter.mp hy).2⟩, rfl⟩

theorem oG_ne (n : ℕ) : (oG (ZMod 5) n).card ≠ 0 := by
  apply Finset.card_ne_zero.mpr
  exact ⟨1, by simp [oG]⟩

end OMA.P_oeis_a330607

open OMA.P_oeis_a330607 in
theorem OMA.solution : type_of% @OMA.S_oeis_a330607.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  unfold OMA.S_oeis_a330607.A071304
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  rw [ncard_oG, ncard_oG, oG_succ h2, T1_eq]
  have hpos : ((oG (ZMod 5) m).card : ℚ) ≠ 0 := by exact_mod_cast oG_ne m
  push_cast
  first
    | (field_simp; done)
    | (field_simp; ring)
    | (rw [mul_div_assoc, div_div_div_cancel_right₀ (two_ne_zero), div_self hpos, mul_one])
