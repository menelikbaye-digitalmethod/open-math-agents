import OMAStatements.S_mo_251920
import Mathlib

namespace MO251920Proof

open OMA.S_mo_251920

private noncomputable def wNat (k a b : ℕ) : R :=
  if a ≤ k ∧ k < b then q ^ (k - a) else 0

private noncomputable def wVec (n k : ℕ) : Idx n → R :=
  fun r => wNat k (r.1.1 : ℕ) (r.1.2 : ℕ)

private lemma sum_idx_E {n k a b : ℕ} (x : R) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n) :
    ∑ r : Idx n, wVec n k r * E a b x ((r.1.1 : ℕ), (r.1.2 : ℕ)) = wNat k a b * x := by
  let r0 : Idx n := ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), ha, hab⟩
  rw [Finset.sum_eq_single r0]
  · simp [wVec, E, r0]
  · intro r _ hne
    have hpair : ((r.1.1 : ℕ), (r.1.2 : ℕ)) ≠ (a, b) := by
      intro hp
      apply hne
      apply Subtype.ext
      ext <;> simp [r0]
      · exact (Prod.ext_iff.mp hp).1
      · exact (Prod.ext_iff.mp hp).2
    simp [E, hpair]
  · intro h; exact absurd (Finset.mem_univ r0) h

private lemma sum_idx_E_add {n k a b c d : ℕ} (x y : R)
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n)
    (hc : 1 ≤ c) (hcd : c < d) (hd : d ≤ n) :
    ∑ r : Idx n, wVec n k r * (E a b x + E c d y) ((r.1.1 : ℕ), (r.1.2 : ℕ)) =
      wNat k a b * x + wNat k c d * y := by
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib,
    sum_idx_E x ha hab hb, sum_idx_E y hc hcd hd]

private lemma wNat_diag_zero {k l : ℕ} (hlk : l ≠ k) : wNat k l (l + 1) = 0 := by
  unfold wNat
  rw [if_neg]
  omega

private lemma vecMul_w_K {n k l : ℕ} (hl1 : 1 ≤ l) (hln : l < n) (hlk : l ≠ k) :
    Matrix.vecMul (wVec n k) (K n l) = wVec n k := by
  funext c
  change ∑ r : Idx n, wVec n k r * img l (c.1.1 : ℕ) (c.1.2 : ℕ) ((r.1.1 : ℕ), (r.1.2 : ℕ)) =
    wNat k (c.1.1 : ℕ) (c.1.2 : ℕ)
  set i : ℕ := (c.1.1 : ℕ)
  set j : ℕ := (c.1.2 : ℕ)
  have hi1 : 1 ≤ i := c.2.1
  have hij : i < j := c.2.2
  have hjn : j ≤ n := by have := c.1.2.isLt; omega
  unfold img
  split_ifs with h1 h2 h3 h4 h5 h6
  · rw [sum_idx_E _ hl1 (by omega) (by omega), wNat_diag_zero hlk, zero_mul]
    rw [h1.1, h1.2, wNat_diag_zero hlk]
  · rw [sum_idx_E_add _ _ hi1 (by omega) (by omega) hi1 (by omega) (by omega)]
    rw [h2.1]
    unfold wNat
    by_cases hi : i ≤ k <;> by_cases hkl : k < l
    · have hkl1 : k < l + 1 := by omega
      simp only [hi, hkl, hkl1, and_self, ↓reduceIte]
      ring
    · have hkl1 : ¬ k < l + 1 := by omega
      simp [hkl, hkl1]
    · simp [hi]
    · simp [hi]
  · rw [sum_idx_E_add _ _ hi1 (by omega) (by omega) hl1 (by omega) (by omega)]
    rw [wNat_diag_zero hlk, zero_mul, add_zero, mul_one, h3.1]
    unfold wNat
    have heq : (i ≤ k ∧ k < l) ↔ (i ≤ k ∧ k < l + 1) := by omega
    simp only [heq]
  · rw [sum_idx_E_add _ _ hl1 (by omega) (by omega) (by omega) h4.2 (by omega)]
    rw [wNat_diag_zero hlk, zero_mul, zero_add, h4.1]
    unfold wNat
    by_cases hkl : l ≤ k <;> by_cases hkj : k < j
    · have hl1k : l + 1 ≤ k := by omega
      simp only [hkl, hkj, hl1k, and_self, ↓reduceIte]
      have hexp : k - (l + 1) + 1 = k - l := by omega
      rw [← pow_succ, hexp]
    · simp [hkj]
    · have hl1k : ¬ l + 1 ≤ k := by omega
      simp [hkl, hl1k]
    · simp [hkj]
  · rw [sum_idx_E_add _ _ hl1 (by omega) (by omega) (by omega) h5.2 (by omega)]
    rw [h5.1]
    unfold wNat
    by_cases hl1k : l + 1 ≤ k <;> by_cases hkj : k < j
    · have hlk : l ≤ k := by omega
      simp only [hl1k, hkj, hlk, and_self, ↓reduceIte]
      have hexp : k - (l + 1) + 1 = k - l := by omega
      have hmul : q ^ (k - l) = q ^ (k - (l + 1)) * q := by rw [← pow_succ, hexp]
      rw [hmul]
      ring
    · simp [hkj]
    · have hlk : ¬ l ≤ k := by omega
      simp [hl1k, hlk]
    · simp [hkj]
  · rw [sum_idx_E_add _ _ hi1 hij hjn hl1 (by omega) (by omega)]
    rw [wNat_diag_zero hlk, zero_mul, add_zero, mul_one]
  · rw [sum_idx_E _ hi1 hij hjn, mul_one]

end MO251920Proof

open OMA.S_mo_251920 MO251920Proof in
theorem OMA.solution : type_of% @OMA.S_mo_251920.main := by
  intro n k ⟨hk1, hkn⟩ b hb
  let w := wVec n k
  have hw_gen : ∀ g : Matrix (Idx n) (Idx n) R,
      g ∈ {g : Matrix (Idx n) (Idx n) R |
        ∃ l : ℕ, 1 ≤ l ∧ l < n ∧ l ≠ k ∧ (g = K n l ∨ (g * K n l = 1 ∧ K n l * g = 1))} →
      Matrix.vecMul w g = w := by
    rintro g ⟨l, hl1, hln, hlk, rfl | ⟨_, hKg⟩⟩
    · exact vecMul_w_K hl1 hln hlk
    · calc Matrix.vecMul w g
          = Matrix.vecMul (Matrix.vecMul w (K n l)) g := by rw [vecMul_w_K hl1 hln hlk]
        _ = Matrix.vecMul w (K n l * g) := Matrix.vecMul_vecMul _ _ _
        _ = Matrix.vecMul w 1 := by rw [hKg]
        _ = w := Matrix.vecMul_one _
  have hwb : Matrix.vecMul w b = w := by
    refine Submonoid.closure_induction hw_gen (Matrix.vecMul_one _) (fun x y _ _ hx hy => ?_) hb
    rw [← Matrix.vecMul_vecMul, hx, hy]
  have hw_sub : (b - 1).transpose.mulVec w = 0 := by
    rw [Matrix.mulVec_transpose, Matrix.vecMul_sub, hwb, Matrix.vecMul_one, sub_self]
  have hw0 : w ≠ 0 := by
    let r0 : Idx n := ⟨(⟨k, by omega⟩, ⟨n, by omega⟩), hk1, hkn⟩
    intro h
    have hval := congrFun h r0
    have h1 : w r0 = 1 := by simp [w, wVec, wNat, r0, hkn]
    rw [h1] at hval
    exact one_ne_zero hval
  rw [← Matrix.det_transpose]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw0, hw_sub⟩
