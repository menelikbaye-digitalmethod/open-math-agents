import OMAStatements.S_mo_369054
import Mathlib

namespace OMA.W256b
open Fin.NatCast Matrix

def Mp (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  if i.val + 1 < n then (if j.val = i.val + 1 then 1 else 0) else -1

theorem rangeSum (m i j : ℕ) (hi : i < m + 1) (hj : j < m + 1) :
    (∑ k ∈ Finset.range (m + 1), (if i ≤ k then (1 : ℤ) else 0) *
      (if k + 1 < m + 1 then (if j = k + 1 then 1 else 0) else -1)) =
      -(if j ≤ i then 1 else 0) := by
  rw [Finset.sum_range_succ]
  have hlast : (if i ≤ m then (1 : ℤ) else 0) *
      (if m + 1 < m + 1 then (if j = m + 1 then 1 else 0) else -1) = -1 := by
    rw [if_pos (by omega), if_neg (by omega)]; ring
  rw [hlast]
  by_cases hij : i < j
  · rw [Finset.sum_eq_single (j - 1)]
    · split_ifs <;> omega
    · intro b hb hb2
      simp at hb
      split_ifs <;> omega
    · intro h; simp at h; omega
  · rw [Finset.sum_eq_zero]
    · split_ifs <;> omega
    · intro k hk
      simp at hk
      split_ifs <;> omega

theorem CMp (n : ℕ) : OMA.S_mo_369054.C n * Mp n = -(OMA.S_mo_369054.C n).transpose := by
  ext i j
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply, OMA.S_mo_369054.C, Mp]
  have := rangeSum m i.val j.val i.2 j.2
  rw [← Fin.sum_univ_eq_sum_range] at this
  simp only [Fin.le_def]
  exact this

theorem M_eq (n : ℕ) : OMA.S_mo_369054.M n = Mp n := by
  have hdet : (OMA.S_mo_369054.C n).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [OMA.S_mo_369054.C]
    · intro i j hij
      simp [OMA.S_mo_369054.C]
      exact hij
  have hu : IsUnit (OMA.S_mo_369054.C n).det := by rw [hdet]; exact isUnit_one
  unfold OMA.S_mo_369054.M
  rw [← neg_neg (OMA.S_mo_369054.C n).transpose, ← CMp n, Matrix.mul_neg, neg_neg,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

def pr {n : ℕ} (u : Fin (n + 1) → ℤ) : Fin n → ℤ := fun i => u (Fin.castSucc i)

def sh {n : ℕ} (u : Fin (n + 1) → ℤ) : Fin (n + 1) → ℤ := fun i => u (i + 1)

theorem sh_sum {n : ℕ} (u : Fin (n + 1) → ℤ) : ∑ i, sh u i = ∑ i, u i :=
  Equiv.sum_comp (Equiv.addRight 1) u

theorem step {n : ℕ} (u : Fin (n + 1) → ℤ) (hu : ∑ i, u i = 0) :
    Mp n *ᵥ pr u = pr (sh u) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Mp, pr, sh]
  by_cases h : i.val + 1 < n
  · simp only [if_pos h]
    rw [Finset.sum_eq_single ⟨i.val + 1, h⟩]
    · simp only [if_true, one_mul]
      congr 1
      apply Fin.ext
      simp [Fin.val_add]
    · intro b _ hb
      rw [if_neg]; · ring
      intro hc; exact hb (Fin.ext hc)
    · simp
  · simp only [if_neg h, neg_one_mul, Finset.sum_neg_distrib]
    rw [Fin.sum_univ_castSucc] at hu
    have he : Fin.castSucc i + 1 = Fin.last n := by
      ext
      simp [Fin.val_add]
      have := i.2
      omega
    rw [he]
    linarith

theorem sh_iter {n : ℕ} (u : Fin (n + 1) → ℤ) (k : ℕ) :
    sh^[k] u = fun i => u (i + (k : Fin (n + 1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    simp only [sh, Nat.cast_succ]
    congr 1
    abel

theorem pow_step {n : ℕ} (u : Fin (n + 1) → ℤ) (hu : ∑ i, u i = 0) (k : ℕ) :
    (Mp n ^ k) *ᵥ pr u = pr (sh^[k] u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Function.iterate_succ_apply', step]
    clear ih
    induction k with
    | zero => simpa using hu
    | succ k ih2 => rw [Function.iterate_succ_apply', sh_sum, ih2]

theorem snoc_sum {n : ℕ} (v : Fin n → ℤ) :
    ∑ i, (Fin.snoc v (-∑ j, v j) : Fin (n + 1) → ℤ) i = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem pr_snoc {n : ℕ} (v : Fin n → ℤ) : pr (Fin.snoc v (-∑ j, v j) : Fin (n + 1) → ℤ) = v := by
  funext i; simp [pr]

end OMA.W256b

open Fin.NatCast Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_369054.main := by
  intro n hn
  rw [OMA.W256b.M_eq]
  constructor
  · apply Matrix.ext_of_mulVec_single
    intro i
    set v : Fin n → ℤ := Pi.single i 1
    rw [Matrix.one_mulVec]
    have := OMA.W256b.pow_step _ (OMA.W256b.snoc_sum v) (n + 1)
    rw [OMA.W256b.pr_snoc] at this
    rw [this, OMA.W256b.sh_iter]
    have h0 : ((n + 1 : ℕ) : Fin (n + 1)) = 0 := Fin.natCast_self (n + 1)
    rw [h0]
    simp only [add_zero]
    exact OMA.W256b.pr_snoc v
  · intro k hk1 hkn hk
    set v : Fin n → ℤ := Pi.single ⟨0, hn⟩ 1
    have := OMA.W256b.pow_step _ (OMA.W256b.snoc_sum v) k
    rw [OMA.W256b.pr_snoc, hk, Matrix.one_mulVec, OMA.W256b.sh_iter] at this
    have h1 := congrFun this ⟨0, hn⟩
    simp only [OMA.W256b.pr] at h1
    have hk' : (Fin.castSucc (⟨0, hn⟩ : Fin n) + (k : Fin (n + 1))) = ⟨k, by omega⟩ := by
      ext
      simp [Fin.val_add]
      omega
    rw [hk'] at h1
    have hv0 : v ⟨0, hn⟩ = 1 := by simp [v]
    rw [hv0] at h1
    rcases Nat.lt_or_ge k n with h | h
    · have : (⟨k, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨k, h⟩ := rfl
      rw [this, Fin.snoc_castSucc] at h1
      simp only [v] at h1
      rw [Pi.single_apply, if_neg (by intro hc; simp [Fin.ext_iff] at hc; omega)] at h1
      exact absurd h1 (by norm_num)
    · have : (⟨k, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp; omega
      rw [this, Fin.snoc_last] at h1
      simp [v] at h1
