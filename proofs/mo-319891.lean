import OMAStatements.S_mo_319891
import Mathlib

open OMA.S_mo_319891 Matrix

namespace OMA_mo_319891_proof

/-! ### Basic commutator identities -/

private lemma br_add_right {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℚ) :
    br A (B + C) = br A B + br A C := by
  simp only [br, mul_add, add_mul]; abel

private lemma br_sub_right {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℚ) :
    br A (B - C) = br A B - br A C := by
  simp only [br, mul_sub, sub_mul]; abel

private lemma br_smul_right {n : ℕ} (c : ℚ) (A B : Matrix (Fin n) (Fin n) ℚ) :
    br A (c • B) = c • br A B := by
  simp only [br, mul_smul_comm, smul_mul_assoc, smul_sub]

private lemma br_smul_left {n : ℕ} (c : ℚ) (A B : Matrix (Fin n) (Fin n) ℚ) :
    br (c • A) B = c • br A B := by
  simp only [br, smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma br_zero_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : br A 0 = 0 := by
  simp [br]

private lemma br_zero_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : br 0 A = 0 := by
  simp [br]

private lemma br_neg_left {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    br (-A) B = -br A B := by
  simp only [br, neg_mul, mul_neg, sub_neg_eq_add, neg_sub]; abel

private lemma br_antisymm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    br A B = -br B A := by
  simp only [br, neg_sub]

private lemma br_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin n) (Fin n) ℚ) (f : ι → Matrix (Fin n) (Fin n) ℚ) :
    br A (∑ x ∈ s, f x) = ∑ x ∈ s, br A (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [br_zero_right]
  | insert x s hx ih => simp [Finset.sum_insert hx, br_add_right, ih]

private lemma br_jacobi {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℚ) :
    br A (br B C) = br (br A B) C + br B (br A C) := by
  simp only [br, mul_sub, sub_mul, Matrix.mul_assoc]
  abel

private lemma trace_br {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    Matrix.trace (br A B) = 0 := by
  rw [br, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-! ### Binomial identities -/

private lemma choose_sub_mul_eq (m k : ℕ) (hk : k ≤ m) :
    (m + 1 - k) * Nat.choose (m + 1) k = (m + 1) * Nat.choose m k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ m + 1 by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial hk
  have h3 : (m + 1 - k).factorial = (m + 1 - k) * (m - k).factorial := by
    have heq : m + 1 - k = (m - k) + 1 := by omega
    rw [heq, Nat.factorial_succ]
  have h4 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have hmul :
      ((m + 1 - k) * Nat.choose (m + 1) k) * (k.factorial * (m - k).factorial) =
      ((m + 1) * Nat.choose m k) * (k.factorial * (m - k).factorial) := by
    calc
      ((m + 1 - k) * Nat.choose (m + 1) k) * (k.factorial * (m - k).factorial)
          = Nat.choose (m + 1) k * k.factorial * ((m + 1 - k) * (m - k).factorial) := by ring
      _ = Nat.choose (m + 1) k * k.factorial * (m + 1 - k).factorial := by rw [← h3]
      _ = (m + 1).factorial := h1
      _ = (m + 1) * m.factorial := h4
      _ = (m + 1) * (Nat.choose m k * k.factorial * (m - k).factorial) := by rw [← h2]
      _ = ((m + 1) * Nat.choose m k) * (k.factorial * (m - k).factorial) := by ring
  have hpos : 0 < k.factorial * (m - k).factorial :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (m - k))
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private lemma succ_mul_choose_succ_eq (m k : ℕ) (hk : k < m) :
    (k + 1) * Nat.choose m (k + 1) = (m - k) * Nat.choose m k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ m by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ m by omega)
  have h3 : (m - k).factorial = (m - k) * (m - (k + 1)).factorial := by
    have heq : m - k = (m - (k + 1)) + 1 := by omega
    rw [heq, Nat.factorial_succ]
  have h4 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hmul :
      ((k + 1) * Nat.choose m (k + 1)) * (k.factorial * (m - (k + 1)).factorial) =
      ((m - k) * Nat.choose m k) * (k.factorial * (m - (k + 1)).factorial) := by
    calc
      ((k + 1) * Nat.choose m (k + 1)) * (k.factorial * (m - (k + 1)).factorial)
          = Nat.choose m (k + 1) * ((k + 1) * k.factorial) * (m - (k + 1)).factorial := by ring
      _ = Nat.choose m (k + 1) * (k + 1).factorial * (m - (k + 1)).factorial := by rw [← h4]
      _ = m.factorial := h1
      _ = Nat.choose m k * k.factorial * (m - k).factorial := h2.symm
      _ = Nat.choose m k * k.factorial * ((m - k) * (m - (k + 1)).factorial) := by rw [h3]
      _ = ((m - k) * Nat.choose m k) * (k.factorial * (m - (k + 1)).factorial) := by ring
  have hpos : 0 < k.factorial * (m - (k + 1)).factorial :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (m - (k + 1)))
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-! ### Principal sl(2) triple, highest-weight matrices, and diagonal support -/

private def fT (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun r s => if (r : ℕ) = (s : ℕ) + 1 then ((n - 1 - (s : ℕ) : ℕ) : ℚ) else 0

private def hT (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun r s => if r = s then ((n : ℚ) - 1 - 2 * (r : ℚ)) else 0

private def ek (n k : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun r s => if (s : ℕ) = (r : ℕ) + k then ((Nat.choose (s : ℕ) k : ℕ) : ℚ) else 0

private def iterE (n t : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  (fun X => br (eT n) X)^[t] M

private def iterF (n t : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  (fun X => br (fT n) X)^[t] M

private lemma iterE_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : iterE n 0 M = M := rfl

private lemma iterE_succ {n t : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    iterE n (t + 1) M = br (eT n) (iterE n t M) :=
  Function.iterate_succ_apply' _ t M

private lemma iterF_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : iterF n 0 M = M := rfl

private lemma iterF_succ {n t : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    iterF n (t + 1) M = br (fT n) (iterF n t M) :=
  Function.iterate_succ_apply' _ t M

private lemma iterF_zero_mat {n t : ℕ} : iterF n t (0 : Matrix (Fin n) (Fin n) ℚ) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterF_succ, ih, br_zero_right]

private lemma iterF_smul {n t : ℕ} (c : ℚ) (M : Matrix (Fin n) (Fin n) ℚ) :
    iterF n t (c • M) = c • iterF n t M := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterF_succ, ih, br_smul_right, ← iterF_succ]

private lemma iterF_add {n a b : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    iterF n (a + b) M = iterF n a (iterF n b M) :=
  Function.iterate_add_apply _ a b M

private lemma v_eq_iterE (n k : ℕ) (j : ℤ) :
    v n k j = iterE n (k + j).toNat (fk n k) := rfl

private def IsOnDiag {n : ℕ} (d : ℤ) (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∀ r s : Fin n, (s : ℤ) - (r : ℤ) ≠ d → M r s = 0

private lemma isOnDiag_zero {n : ℕ} (d : ℤ) : IsOnDiag d (0 : Matrix (Fin n) (Fin n) ℚ) := by
  intro r s _; rfl

private lemma isOnDiag_add {n : ℕ} {d : ℤ} {A B : Matrix (Fin n) (Fin n) ℚ}
    (hA : IsOnDiag d A) (hB : IsOnDiag d B) : IsOnDiag d (A + B) := by
  intro r s h
  simp [hA r s h, hB r s h]

private lemma isOnDiag_smul {n : ℕ} {d : ℤ} (c : ℚ) {A : Matrix (Fin n) (Fin n) ℚ}
    (hA : IsOnDiag d A) : IsOnDiag d (c • A) := by
  intro r s h
  simp [hA r s h]

private lemma isOnDiag_mul {n : ℕ} {d₁ d₂ : ℤ} {A B : Matrix (Fin n) (Fin n) ℚ}
    (hA : IsOnDiag d₁ A) (hB : IsOnDiag d₂ B) : IsOnDiag (d₁ + d₂) (A * B) := by
  intro r s h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : (t : ℤ) - (r : ℤ) = d₁
  · have ht2 : (s : ℤ) - (t : ℤ) ≠ d₂ := by omega
    rw [hB t s ht2, mul_zero]
  · rw [hA r t ht, zero_mul]

private lemma isOnDiag_br {n : ℕ} {d₁ d₂ : ℤ} {A B : Matrix (Fin n) (Fin n) ℚ}
    (hA : IsOnDiag d₁ A) (hB : IsOnDiag d₂ B) : IsOnDiag (d₁ + d₂) (br A B) := by
  intro r s h
  have h1 := isOnDiag_mul hA hB r s h
  have h2 := isOnDiag_mul hB hA r s (by omega)
  simp [br, h1, h2]

private lemma isOnDiag_eT (n : ℕ) : IsOnDiag 1 (eT n) := by
  intro r s h
  simp only [eT, Matrix.of_apply]
  rw [if_neg]
  omega

private lemma isOnDiag_fT (n : ℕ) : IsOnDiag (-1) (fT n) := by
  intro r s h
  simp only [fT, Matrix.of_apply]
  rw [if_neg]
  omega

private lemma isOnDiag_fk (n m : ℕ) : IsOnDiag (-(m : ℤ)) (fk n m) := by
  intro r s h
  simp only [fk, Matrix.of_apply]
  rw [if_neg]
  omega

private lemma isOnDiag_ek (n k : ℕ) : IsOnDiag (k : ℤ) (ek n k) := by
  intro r s h
  simp only [ek, Matrix.of_apply]
  rw [if_neg]
  omega

private lemma isOnDiag_iterE {n : ℕ} {d : ℤ} {M : Matrix (Fin n) (Fin n) ℚ}
    (hM : IsOnDiag d M) (t : ℕ) : IsOnDiag (d + t) (iterE n t M) := by
  induction t with
  | zero => simpa [iterE_zero] using hM
  | succ t ih =>
    rw [iterE_succ]
    have h := isOnDiag_br (isOnDiag_eT n) ih
    convert h using 1
    push_cast; ring

private lemma isOnDiag_v {n k : ℕ} {j : ℤ} (h : 0 ≤ (k : ℤ) + j) :
    IsOnDiag j (v n k j) := by
  rw [v_eq_iterE]
  have h1 := isOnDiag_iterE (isOnDiag_fk n k) ((k : ℤ) + j).toNat
  convert h1 using 1
  omega

/-! ### Step 1: sl(2) commutation relations -/

private lemma br_hT_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (r s : Fin n) :
    br (hT n) M r s = (2 * ((s : ℚ) - (r : ℚ))) * M r s := by
  simp only [br, Matrix.sub_apply, Matrix.mul_apply, hT, Matrix.of_apply]
  have hL : ∑ t : Fin n, (if r = t then ((n : ℚ) - 1 - 2 * (r : ℚ)) else 0) * M t s =
      ((n : ℚ) - 1 - 2 * (r : ℚ)) * M r s := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro t _ ht; simp [ht.symm]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hR : ∑ t : Fin n, M r t * (if t = s then ((n : ℚ) - 1 - 2 * (t : ℚ)) else 0) =
      M r s * ((n : ℚ) - 1 - 2 * (s : ℚ)) := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ s) h
  rw [hL, hR]
  ring

private lemma br_hT_of_isOnDiag {n : ℕ} {d : ℤ} {M : Matrix (Fin n) (Fin n) ℚ}
    (hM : IsOnDiag d M) : br (hT n) M = (2 * (d : ℚ)) • M := by
  ext r s
  rw [br_hT_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : (s : ℤ) - (r : ℤ) = d
  · have hq : (s : ℚ) - (r : ℚ) = (d : ℚ) := by exact_mod_cast h
    rw [hq]
  · rw [hM r s h, mul_zero, mul_zero]

private lemma br_eT_fT (n : ℕ) : br (eT n) (fT n) = hT n := by
  ext r s
  simp only [br, Matrix.sub_apply, Matrix.mul_apply, eT, fT, hT, Matrix.of_apply]
  have hEF :
      ∑ t : Fin n,
        (if (r : ℕ) + 1 = (t : ℕ) then ((r : ℕ) + 1 : ℚ) else 0) *
        (if (t : ℕ) = (s : ℕ) + 1 then ((n - 1 - (s : ℕ) : ℕ) : ℚ) else 0) =
      if r = s then (((r : ℕ) + 1 : ℚ) * ((n : ℚ) - 1 - (r : ℚ))) else 0 := by
    by_cases hrs : r = s
    · subst hrs
      rw [if_pos rfl]
      by_cases hlt : (r : ℕ) + 1 < n
      · let t0 : Fin n := ⟨(r : ℕ) + 1, hlt⟩
        rw [Finset.sum_eq_single t0]
        · simp only [t0, if_true]
          have hsub : ((n - 1 - (r : ℕ) : ℕ) : ℚ) = (n : ℚ) - 1 - (r : ℚ) := by
            have hle : (r : ℕ) + 1 ≤ n := hlt.le
            have hle1 : 1 ≤ n := by omega
            have hle2 : (r : ℕ) ≤ n - 1 := by omega
            rw [Nat.cast_sub hle2, Nat.cast_sub hle1]; simp
          rw [hsub]
        · intro t _ ht
          have hne : (r : ℕ) + 1 ≠ (t : ℕ) := fun heq => ht (Fin.ext heq.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ t0) h
      · have heq : (r : ℕ) + 1 = n := by omega
        have hzero : (n : ℚ) - 1 - (r : ℚ) = 0 := by
          have : ((r : ℕ) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast heq
          linarith
        rw [hzero, mul_zero]
        apply Finset.sum_eq_zero
        intro t _
        have hne : (r : ℕ) + 1 ≠ (t : ℕ) := by omega
        simp [hne]
    · rw [if_neg hrs]
      apply Finset.sum_eq_zero
      intro t _
      by_cases h1 : (r : ℕ) + 1 = (t : ℕ)
      · have h2 : (t : ℕ) ≠ (s : ℕ) + 1 := by
          intro h2; apply hrs; apply Fin.ext; omega
        simp [h1, h2]
      · simp [h1]
  have hFE :
      ∑ t : Fin n,
        (if (r : ℕ) = (t : ℕ) + 1 then ((n - 1 - (t : ℕ) : ℕ) : ℚ) else 0) *
        (if (t : ℕ) + 1 = (s : ℕ) then ((t : ℕ) + 1 : ℚ) else 0) =
      if r = s then (((n : ℚ) - (r : ℚ)) * (r : ℚ)) else 0 := by
    by_cases hrs : r = s
    · subst hrs
      rw [if_pos rfl]
      by_cases hpos : 0 < (r : ℕ)
      · let t0 : Fin n := ⟨(r : ℕ) - 1, by omega⟩
        rw [Finset.sum_eq_single t0]
        · have ht0 : (r : ℕ) = (t0 : ℕ) + 1 := by simp [t0]; omega
          rw [if_pos ht0, if_pos ht0.symm]
          have h1 : ((n - 1 - (t0 : ℕ) : ℕ) : ℚ) = (n : ℚ) - (r : ℚ) := by
            have heq : n - 1 - (t0 : ℕ) = n - (r : ℕ) := by simp [t0]; omega
            rw [heq, Nat.cast_sub r.isLt.le]
          have h2 : (((t0 : ℕ) : ℚ) + 1) = (r : ℚ) := by exact_mod_cast ht0.symm
          rw [h1, h2]
        · intro t _ ht
          have hne : (r : ℕ) ≠ (t : ℕ) + 1 := fun heq => ht (Fin.ext (by simp [t0]; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ t0) h
      · have hr0 : (r : ℕ) = 0 := by omega
        have hr0q : (r : ℚ) = 0 := by exact_mod_cast hr0
        rw [hr0q, mul_zero]
        apply Finset.sum_eq_zero
        intro t _
        have hne : (r : ℕ) ≠ (t : ℕ) + 1 := by omega
        simp [hne]
    · rw [if_neg hrs]
      apply Finset.sum_eq_zero
      intro t _
      by_cases h1 : (r : ℕ) = (t : ℕ) + 1
      · have h2 : (t : ℕ) + 1 ≠ (s : ℕ) := by
          intro h2; apply hrs; apply Fin.ext; omega
        simp [h1, h2]
      · simp [h1]
  rw [hEF, hFE]
  by_cases hrs : r = s
  · simp only [hrs, if_true]; ring
  · simp [hrs]

private lemma br_fT_eT (n : ℕ) : br (fT n) (eT n) = -hT n := by
  rw [br_antisymm, br_eT_fT]

/-! ### Step 2: Action of `ad(fT)` on `fk`, `iterE`, and `iterF` -/

private lemma br_fT_fk (n m : ℕ) : br (fT n) (fk n m) = 0 := by
  ext r s
  simp only [br, Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, fT, fk, Matrix.of_apply]
  apply sub_eq_zero.mpr
  by_cases hrs : (r : ℕ) = (s : ℕ) + m + 1
  · let t1 : Fin n := ⟨(s : ℕ) + m, by omega⟩
    let t2 : Fin n := ⟨(s : ℕ) + 1, by omega⟩
    have hL :
        ∑ t : Fin n,
          (if (r : ℕ) = (t : ℕ) + 1 then ((n - 1 - (t : ℕ) : ℕ) : ℚ) else 0) *
          (if (t : ℕ) = (s : ℕ) + m then ((Nat.choose (n - ((t : ℕ) + 1) + m) m : ℕ) : ℚ) else 0) =
        (((n - 1 - ((s : ℕ) + m) : ℕ) : ℚ) * ((Nat.choose (n - 1 - (s : ℕ)) m : ℕ) : ℚ)) := by
      rw [Finset.sum_eq_single t1]
      · have h1 : (r : ℕ) = (t1 : ℕ) + 1 := by simp [t1]; omega
        have h2 : (t1 : ℕ) = (s : ℕ) + m := by simp [t1]
        have h3 : n - ((t1 : ℕ) + 1) + m = n - 1 - (s : ℕ) := by simp [t1]; omega
        rw [if_pos h1, if_pos h2, h3, h2]
      · intro t _ ht
        have hne : (t : ℕ) ≠ (s : ℕ) + m := fun heq => ht (Fin.ext heq)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ t1) h
    have hR :
        ∑ t : Fin n,
          (if (r : ℕ) = (t : ℕ) + m then ((Nat.choose (n - ((r : ℕ) + 1) + m) m : ℕ) : ℚ) else 0) *
          (if (t : ℕ) = (s : ℕ) + 1 then ((n - 1 - (s : ℕ) : ℕ) : ℚ) else 0) =
        (((Nat.choose (n - 2 - (s : ℕ)) m : ℕ) : ℚ) * ((n - 1 - (s : ℕ) : ℕ) : ℚ)) := by
      rw [Finset.sum_eq_single t2]
      · have h1 : (r : ℕ) = (t2 : ℕ) + m := by simp [t2]; omega
        have h2 : (t2 : ℕ) = (s : ℕ) + 1 := by simp [t2]
        have h3 : n - ((r : ℕ) + 1) + m = n - 2 - (s : ℕ) := by omega
        rw [if_pos h1, if_pos h2, h3]
      · intro t _ ht
        have hne : (t : ℕ) ≠ (s : ℕ) + 1 := fun heq => ht (Fin.ext heq)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ t2) h
    rw [hL, hR]
    have hN : n - 1 - (s : ℕ) = (n - 2 - (s : ℕ)) + 1 := by omega
    have hsub : n - 1 - ((s : ℕ) + m) = (n - 2 - (s : ℕ)) + 1 - m := by omega
    have hmle : m ≤ n - 2 - (s : ℕ) := by omega
    have hnat := choose_sub_mul_eq (n - 2 - (s : ℕ)) m hmle
    rw [hsub, hN]
    have hq : (((n - 2 - (s : ℕ) + 1 - m) * Nat.choose (n - 2 - (s : ℕ) + 1) m : ℕ) : ℚ) =
        (((n - 2 - (s : ℕ) + 1) * Nat.choose (n - 2 - (s : ℕ)) m : ℕ) : ℚ) := by
      exact_mod_cast hnat
    push_cast at hq ⊢
    linarith
  · have hL :
        ∑ t : Fin n,
          (if (r : ℕ) = (t : ℕ) + 1 then ((n - 1 - (t : ℕ) : ℕ) : ℚ) else 0) *
          (if (t : ℕ) = (s : ℕ) + m then ((Nat.choose (n - ((t : ℕ) + 1) + m) m : ℕ) : ℚ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      by_cases h1 : (r : ℕ) = (t : ℕ) + 1
      · have h2 : (t : ℕ) ≠ (s : ℕ) + m := by omega
        simp [h1, h2]
      · simp [h1]
    have hR :
        ∑ t : Fin n,
          (if (r : ℕ) = (t : ℕ) + m then ((Nat.choose (n - ((r : ℕ) + 1) + m) m : ℕ) : ℚ) else 0) *
          (if (t : ℕ) = (s : ℕ) + 1 then ((n - 1 - (s : ℕ) : ℕ) : ℚ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      by_cases h1 : (r : ℕ) = (t : ℕ) + m
      · have h2 : (t : ℕ) ≠ (s : ℕ) + 1 := by omega
        simp [h1, h2]
      · simp [h1]
    rw [hL, hR]

private lemma br_fT_iterE_succ {n m : ℕ} {M : Matrix (Fin n) (Fin n) ℚ}
    (hdiag : IsOnDiag (-(m : ℤ)) M) (hf : br (fT n) M = 0) (t : ℕ) :
    br (fT n) (iterE n (t + 1) M) =
      ((((t + 1 : ℕ) : ℚ) * (2 * (m : ℚ) - (t : ℚ))) • iterE n t M) := by
  induction t with
  | zero =>
    rw [iterE_succ, iterE_zero, br_jacobi, br_fT_eT, br_neg_left,
        br_hT_of_isOnDiag hdiag, hf, br_zero_right, add_zero]
    push_cast
    rw [← neg_smul]
    congr 1
    ring
  | succ t ih =>
    rw [iterE_succ, br_jacobi, br_fT_eT, br_neg_left]
    have hdiag_t : IsOnDiag (-(m : ℤ) + ((t + 1 : ℕ) : ℤ)) (iterE n (t + 1) M) :=
      isOnDiag_iterE hdiag (t + 1)
    rw [br_hT_of_isOnDiag hdiag_t, ih, br_smul_right, ← iterE_succ]
    rw [← neg_smul, ← add_smul]
    congr 1
    push_cast
    ring

private lemma iterF_iterE_eq {n m : ℕ} {M : Matrix (Fin n) (Fin n) ℚ}
    (hdiag : IsOnDiag (-(m : ℤ)) M) (hf : br (fT n) M = 0) :
    ∀ t : ℕ, ∃ c : ℚ, iterF n t (iterE n t M) = c • M := by
  intro t
  induction t with
  | zero => exact ⟨1, by simp [iterF_zero, iterE_zero]⟩
  | succ t ih =>
    rcases ih with ⟨c, hc⟩
    refine ⟨(((t + 1 : ℕ) : ℚ) * (2 * (m : ℚ) - (t : ℚ))) * c, ?_⟩
    have hstep : iterF n (t + 1) (iterE n (t + 1) M) =
        iterF n t (br (fT n) (iterE n (t + 1) M)) := by
      rw [show t + 1 = t + 1 from rfl, iterF_add]
      rfl
    rw [hstep, br_fT_iterE_succ hdiag hf t, iterF_smul, hc, smul_smul]

private lemma iterF_iterE_pos {n m : ℕ} {M : Matrix (Fin n) (Fin n) ℚ}
    (hdiag : IsOnDiag (-(m : ℤ)) M) (hf : br (fT n) M = 0) :
    ∀ t : ℕ, t ≤ 2 * m → ∃ c : ℚ, 0 < c ∧ iterF n t (iterE n t M) = c • M := by
  intro t
  induction t with
  | zero => intro _; exact ⟨1, one_pos, by simp [iterF_zero, iterE_zero]⟩
  | succ t ih =>
    intro hle
    rcases ih (by omega) with ⟨c, hcpos, hc⟩
    have hfpos : (0 : ℚ) < ((t + 1 : ℕ) : ℚ) * (2 * (m : ℚ) - (t : ℚ)) := by
      apply mul_pos
      · positivity
      · have hlt : (t : ℚ) < 2 * (m : ℚ) := by
          have : t < 2 * m := by omega
          exact_mod_cast this
        linarith
    refine ⟨(((t + 1 : ℕ) : ℚ) * (2 * (m : ℚ) - (t : ℚ))) * c, mul_pos hfpos hcpos, ?_⟩
    have hstep : iterF n (t + 1) (iterE n (t + 1) M) =
        iterF n t (br (fT n) (iterE n (t + 1) M)) := by
      rw [iterF_add]; rfl
    rw [hstep, br_fT_iterE_succ hdiag hf t, iterF_smul, hc, smul_smul]

private lemma iterF_iterE_eq_zero {n m : ℕ} {M : Matrix (Fin n) (Fin n) ℚ}
    (hdiag : IsOnDiag (-(m : ℤ)) M) (hf : br (fT n) M = 0) {t k : ℕ} (h : t < k) :
    iterF n k (iterE n t M) = 0 := by
  rcases iterF_iterE_eq hdiag hf t with ⟨c, hc⟩
  have hk : k = (k - (t + 1)) + (t + 1) := by omega
  rw [hk, iterF_add, iterF_succ, hc, br_smul_right, hf, smul_zero, iterF_zero_mat]

/-! ### Step 3: Weighted positive-definite inner product and adjointness -/

private def W (n : ℕ) (r s : Fin n) : ℚ :=
  (Nat.choose (n - 1) s.val : ℚ) / (Nat.choose (n - 1) r.val : ℚ)

private lemma W_pos (n : ℕ) (r s : Fin n) : 0 < W n r s := by
  unfold W
  apply div_pos
  · exact_mod_cast Nat.choose_pos (show s.val ≤ n - 1 by omega)
  · exact_mod_cast Nat.choose_pos (show r.val ≤ n - 1 by omega)

private def ip (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  ∑ r : Fin n, ∑ s : Fin n, W n r s * X r s * Y r s

private lemma ip_symm (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℚ) : ip n X Y = ip n Y X := by
  unfold ip
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

private lemma ip_add_right (n : ℕ) (X Y Z : Matrix (Fin n) (Fin n) ℚ) :
    ip n X (Y + Z) = ip n X Y + ip n X Z := by
  unfold ip
  simp_rw [Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma ip_sub_right (n : ℕ) (X Y Z : Matrix (Fin n) (Fin n) ℚ) :
    ip n X (Y - Z) = ip n X Y - ip n X Z := by
  unfold ip
  simp_rw [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma ip_sub_left (n : ℕ) (X Y Z : Matrix (Fin n) (Fin n) ℚ) :
    ip n (X - Y) Z = ip n X Z - ip n Y Z := by
  rw [ip_symm, ip_sub_right, ip_symm n Z X, ip_symm n Z Y]

private lemma ip_smul_right (n : ℕ) (c : ℚ) (X Y : Matrix (Fin n) (Fin n) ℚ) :
    ip n X (c • Y) = c * ip n X Y := by
  unfold ip
  simp_rw [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

private lemma ip_smul_left (n : ℕ) (c : ℚ) (X Y : Matrix (Fin n) (Fin n) ℚ) :
    ip n (c • X) Y = c * ip n X Y := by
  rw [ip_symm, ip_smul_right, ip_symm]

private lemma ip_zero_right (n : ℕ) (X : Matrix (Fin n) (Fin n) ℚ) : ip n X 0 = 0 := by
  simp [ip]

private lemma ip_zero_left (n : ℕ) (X : Matrix (Fin n) (Fin n) ℚ) : ip n 0 X = 0 := by
  simp [ip]

private lemma ip_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    (X : Matrix (Fin n) (Fin n) ℚ) (f : ι → Matrix (Fin n) (Fin n) ℚ) :
    ip n X (∑ x ∈ s, f x) = ∑ x ∈ s, ip n X (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip_zero_right]
  | insert x s hx ih => simp [Finset.sum_insert hx, ip_add_right, ih]

private lemma ip_self_pos_of_ne_zero {n : ℕ} {X : Matrix (Fin n) (Fin n) ℚ} (hX : X ≠ 0) :
    0 < ip n X X := by
  have hex : ∃ r s : Fin n, X r s ≠ 0 := by
    by_contra h
    push Not at h
    exact hX (Matrix.ext h)
  rcases hex with ⟨r0, s0, hrs⟩
  unfold ip
  apply Finset.sum_pos'
  · intro r _
    exact Finset.sum_nonneg fun s _ => by
      have hw := (W_pos n r s).le
      have hsq : 0 ≤ X r s * X r s := mul_self_nonneg _
      nlinarith
  · refine ⟨r0, Finset.mem_univ r0, ?_⟩
    apply Finset.sum_pos'
    · intro s _
      have hw := (W_pos n r0 s).le
      have hsq : 0 ≤ X r0 s * X r0 s := mul_self_nonneg _
      nlinarith
    · refine ⟨s0, Finset.mem_univ s0, ?_⟩
      have hw := W_pos n r0 s0
      have hsq : 0 < X r0 s0 * X r0 s0 := mul_self_pos.mpr hrs
      nlinarith

private lemma eq_zero_of_ip_self_eq_zero {n : ℕ} {X : Matrix (Fin n) (Fin n) ℚ}
    (h : ip n X X = 0) : X = 0 := by
  by_contra hne
  exact (ne_of_gt (ip_self_pos_of_ne_zero hne)) h

private lemma W_eT_eq_W_fT (n : ℕ) (r t s : Fin n) :
    W n r s * eT n r t = W n t s * fT n t r := by
  simp only [eT, fT, Matrix.of_apply, W]
  by_cases h : (r : ℕ) + 1 = (t : ℕ)
  · have h' : (t : ℕ) = (r : ℕ) + 1 := h.symm
    rw [if_pos h, if_pos h']
    have hlt : (r : ℕ) < n - 1 := by omega
    have hnat := succ_mul_choose_succ_eq (n - 1) (r : ℕ) hlt
    have hq : ((((r : ℕ) + 1 : ℕ) : ℚ) * (Nat.choose (n - 1) ((r : ℕ) + 1) : ℚ)) =
        (((n - 1 - (r : ℕ) : ℕ) : ℚ) * (Nat.choose (n - 1) (r : ℕ) : ℚ)) := by
      exact_mod_cast hnat
    have hcr : (Nat.choose (n - 1) (r : ℕ) : ℚ) ≠ 0 :=
      ne_of_gt (by exact_mod_cast Nat.choose_pos (show (r : ℕ) ≤ n - 1 by omega))
    have hct : (Nat.choose (n - 1) (t : ℕ) : ℚ) ≠ 0 :=
      ne_of_gt (by exact_mod_cast Nat.choose_pos (show (t : ℕ) ≤ n - 1 by omega))
    rw [h'] at hct ⊢
    field_simp
    push_cast at hq ⊢
    nlinarith
  · have h' : (t : ℕ) ≠ (r : ℕ) + 1 := fun heq => h heq.symm
    rw [if_neg h, if_neg h', mul_zero, mul_zero]

private lemma W_eT_right_eq_W_fT_right (n : ℕ) (r t s : Fin n) :
    W n r s * eT n t s = W n r t * fT n s t := by
  simp only [eT, fT, Matrix.of_apply, W]
  by_cases h : (t : ℕ) + 1 = (s : ℕ)
  · have h' : (s : ℕ) = (t : ℕ) + 1 := h.symm
    rw [if_pos h, if_pos h']
    have hlt : (t : ℕ) < n - 1 := by omega
    have hnat := succ_mul_choose_succ_eq (n - 1) (t : ℕ) hlt
    have hq : ((((t : ℕ) + 1 : ℕ) : ℚ) * (Nat.choose (n - 1) ((t : ℕ) + 1) : ℚ)) =
        (((n - 1 - (t : ℕ) : ℕ) : ℚ) * (Nat.choose (n - 1) (t : ℕ) : ℚ)) := by
      exact_mod_cast hnat
    have hcr : (Nat.choose (n - 1) (r : ℕ) : ℚ) ≠ 0 :=
      ne_of_gt (by exact_mod_cast Nat.choose_pos (show (r : ℕ) ≤ n - 1 by omega))
    rw [h']
    field_simp
    push_cast at hq ⊢
    nlinarith
  · have h' : (s : ℕ) ≠ (t : ℕ) + 1 := fun heq => h heq.symm
    rw [if_neg h, if_neg h', mul_zero, mul_zero]

private lemma ip_eT_mul (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℚ) :
    ip n (eT n * X) Y = ip n X (fT n * Y) := by
  unfold ip
  simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  calc
    ∑ r : Fin n, ∑ s : Fin n, ∑ t : Fin n, W n r s * (eT n r t * X t s) * Y r s
        = ∑ r : Fin n, ∑ t : Fin n, ∑ s : Fin n, W n r s * (eT n r t * X t s) * Y r s := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ t : Fin n, ∑ r : Fin n, ∑ s : Fin n, W n r s * (eT n r t * X t s) * Y r s :=
          Finset.sum_comm
    _ = ∑ t : Fin n, ∑ s : Fin n, ∑ r : Fin n, W n r s * (eT n r t * X t s) * Y r s := by
          refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = ∑ t : Fin n, ∑ s : Fin n, ∑ r : Fin n, W n t s * X t s * (fT n t r * Y r s) := by
          refine Finset.sum_congr rfl fun t _ =>
            Finset.sum_congr rfl fun s _ =>
              Finset.sum_congr rfl fun r _ => ?_
          have h := W_eT_eq_W_fT n r t s
          calc
            W n r s * (eT n r t * X t s) * Y r s
                = (W n r s * eT n r t) * X t s * Y r s := by ring
            _ = (W n t s * fT n t r) * X t s * Y r s := by rw [h]
            _ = W n t s * X t s * (fT n t r * Y r s) := by ring

private lemma ip_mul_eT (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℚ) :
    ip n (X * eT n) Y = ip n X (Y * fT n) := by
  unfold ip
  simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  calc
    ∑ r : Fin n, ∑ s : Fin n, ∑ t : Fin n, W n r s * (X r t * eT n t s) * Y r s
        = ∑ r : Fin n, ∑ t : Fin n, ∑ s : Fin n, W n r s * (X r t * eT n t s) * Y r s := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ r : Fin n, ∑ t : Fin n, ∑ s : Fin n, W n r t * X r t * (Y r s * fT n s t) := by
          refine Finset.sum_congr rfl fun r _ =>
            Finset.sum_congr rfl fun t _ =>
              Finset.sum_congr rfl fun s _ => ?_
          have h := W_eT_right_eq_W_fT_right n r t s
          calc
            W n r s * (X r t * eT n t s) * Y r s
                = (W n r s * eT n t s) * X r t * Y r s := by ring
            _ = (W n r t * fT n s t) * X r t * Y r s := by rw [h]
            _ = W n r t * X r t * (Y r s * fT n s t) := by ring

private lemma ip_br_eT (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℚ) :
    ip n (br (eT n) X) Y = ip n X (br (fT n) Y) := by
  simp only [br, ip_sub_left, ip_sub_right, ip_eT_mul, ip_mul_eT]

private lemma ip_iterE_left (n t : ℕ) (X Y : Matrix (Fin n) (Fin n) ℚ) :
    ip n (iterE n t X) Y = ip n X (iterF n t Y) := by
  induction t generalizing Y with
  | zero => rfl
  | succ t ih =>
    rw [iterE_succ, ip_br_eT, ih,
      show iterF n (t + 1) Y = iterF n t (br (fT n) Y) from Function.iterate_succ_apply _ t Y]

private lemma ip_iterE_right (n t : ℕ) (X Y : Matrix (Fin n) (Fin n) ℚ) :
    ip n X (iterE n t Y) = ip n (iterF n t X) Y := by
  rw [ip_symm, ip_iterE_left, ip_symm]

/-! ### Orthogonality, linear independence, and basis expansions -/

private lemma fk_ne_zero {n m : ℕ} (hm : m < n) : fk n m ≠ 0 := by
  intro h
  have hval := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M ⟨m, hm⟩ ⟨0, by omega⟩) h
  simp only [fk, Matrix.of_apply, Matrix.zero_apply, zero_add, if_true] at hval
  have heq : n - (m + 1) + m = n - 1 := by omega
  rw [heq] at hval
  have hpos : (0 : ℚ) < (Nat.choose (n - 1) m : ℚ) := by
    exact_mod_cast Nat.choose_pos (show m ≤ n - 1 by omega)
  linarith

private lemma v_ne_zero {n l m : ℕ} (hml : m ≤ l) (hln : l < n) :
    v n l (-(m : ℤ)) ≠ 0 := by
  intro h
  rw [v_eq_iterE] at h
  have hnat : ((l : ℤ) + -(m : ℤ)).toNat = l - m := by omega
  rw [hnat] at h
  rcases iterF_iterE_pos (isOnDiag_fk n l) (br_fT_fk n l) (l - m) (by omega) with ⟨c, hcpos, hc⟩
  rw [h, iterF_zero_mat] at hc
  have hfk0 : fk n l = 0 := by
    have : c⁻¹ • (c • fk n l) = c⁻¹ • (0 : Matrix (Fin n) (Fin n) ℚ) :=
      congrArg (c⁻¹ • ·) hc.symm
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hcpos), one_smul, smul_zero] at this
    exact this
  exact fk_ne_zero hln hfk0

private lemma ip_v_eq_zero_of_lt {n m l₁ l₂ : ℕ} (hm1 : m ≤ l₁) (h12 : l₁ < l₂) :
    ip n (v n l₁ (-(m : ℤ))) (v n l₂ (-(m : ℤ))) = 0 := by
  rw [v_eq_iterE, v_eq_iterE]
  have h1 : ((l₁ : ℤ) + -(m : ℤ)).toNat = l₁ - m := by omega
  have h2 : ((l₂ : ℤ) + -(m : ℤ)).toNat = l₂ - m := by omega
  rw [h1, h2, ip_iterE_right]
  rw [iterF_iterE_eq_zero (isOnDiag_fk n l₁) (br_fT_fk n l₁) (by omega), ip_zero_left]

private lemma ip_v_eq_zero_of_ne {n m l₁ l₂ : ℕ} (hm1 : m ≤ l₁) (hm2 : m ≤ l₂) (hne : l₁ ≠ l₂) :
    ip n (v n l₁ (-(m : ℤ))) (v n l₂ (-(m : ℤ))) = 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact ip_v_eq_zero_of_lt hm1 h
  · rw [ip_symm]; exact ip_v_eq_zero_of_lt hm2 h

private lemma linearIndependent_of_orthogonal {n : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Matrix (Fin n) (Fin n) ℚ)
    (hne : ∀ x, u x ≠ 0)
    (horth : ∀ x y, x ≠ y → ip n (u x) (u y) = 0) :
    LinearIndependent ℚ u := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg x
  have h0 : ip n (u x) (∑ y : ι, g y • u y) = 0 := by rw [hg, ip_zero_right]
  rw [ip_sum_right] at h0
  rw [Finset.sum_eq_single x] at h0
  · rw [ip_smul_right] at h0
    have hpos := ip_self_pos_of_ne_zero (hne x)
    exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hpos)
  · intro y _ hyx
    rw [ip_smul_right, horth x y hyx.symm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ x) h

private def diagSubmodule (n m : ℕ) : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) where
  carrier := {M | IsOnDiag (-(m : ℤ)) M}
  add_mem' := fun hA hB => isOnDiag_add hA hB
  zero_mem' := isOnDiag_zero _
  smul_mem' := fun c _ hA => isOnDiag_smul c hA

private def diagEquiv (n m : ℕ) : diagSubmodule n m ≃ₗ[ℚ] (Fin (n - m) → ℚ) where
  toFun M s := M.1 ⟨s.val + m, by omega⟩ ⟨s.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨Matrix.of fun r s => if h : (r : ℕ) = (s : ℕ) + m then f ⟨s.val, by omega⟩ else 0, by
      intro r s h
      simp only [Matrix.of_apply]
      rw [dif_neg]
      omega⟩
  left_inv M := by
    apply Subtype.ext
    ext r s
    simp only [Matrix.of_apply]
    by_cases h : (r : ℕ) = (s : ℕ) + m
    · rw [dif_pos h]
      have hr : (⟨s.val + m, by omega⟩ : Fin n) = r := Fin.ext h.symm
      rw [hr]
    · rw [dif_neg h]
      exact (M.2 r s (by omega)).symm
  right_inv f := by
    ext s
    simp

private lemma finrank_diagSubmodule (n m : ℕ) :
    Module.finrank ℚ (diagSubmodule n m) = n - m := by
  rw [(diagEquiv n m).finrank_eq, Module.finrank_fin_fun]

private lemma exists_expansion_diag {n m : ℕ} (hm : m ≤ n - 1) (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℚ) (hM : IsOnDiag (-(m : ℤ)) M) :
    ∃ a : ℕ → ℚ, M = ∑ l ∈ Finset.Icc m (n - 1), a l • v n l (-(m : ℤ)) := by
  let S := Finset.Icc m (n - 1)
  have : Nonempty S := ⟨⟨m, Finset.mem_Icc.mpr ⟨le_refl m, hm⟩⟩⟩
  let u : S → diagSubmodule n m := fun l =>
    ⟨v n l.1 (-(m : ℤ)), isOnDiag_v (by have := (Finset.mem_Icc.mp l.2).1; omega)⟩
  have hli_mat : LinearIndependent ℚ (fun l : S => (u l).1) := by
    apply linearIndependent_of_orthogonal
    · intro l
      have hl := Finset.mem_Icc.mp l.2
      exact v_ne_zero hl.1 (by omega)
    · intro l₁ l₂ hne
      have h1 := Finset.mem_Icc.mp l₁.2
      have h2 := Finset.mem_Icc.mp l₂.2
      exact ip_v_eq_zero_of_ne h1.1 h2.1 (fun h => hne (Subtype.ext h))
  have hli : LinearIndependent ℚ u :=
    LinearIndependent.of_comp (diagSubmodule n m).subtype hli_mat
  have hcard : Fintype.card S = Module.finrank ℚ (diagSubmodule n m) := by
    rw [finrank_diagSubmodule, Fintype.card_coe]
    simp only [S, Nat.card_Icc]
    omega
  let b : Module.Basis S ℚ (diagSubmodule n m) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hrepr := b.sum_repr ⟨M, hM⟩
  refine ⟨fun l => if hl : l ∈ S then b.repr ⟨M, hM⟩ ⟨l, hl⟩ else 0, ?_⟩
  have hval := congrArg Subtype.val hrepr.symm
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
  refine hval.trans ?_
  symm
  rw [← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hbl : (b l : Matrix (Fin n) (Fin n) ℚ) = v n l.1 (-(m : ℤ)) := by
    simp [b, u]
  simp [l.2, hbl]

private def diagZeroTraceSubmodule (n : ℕ) : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) where
  carrier := {M | IsOnDiag 0 M ∧ Matrix.trace M = 0}
  add_mem' := fun hA hB => ⟨isOnDiag_add hA.1 hB.1, by simp [Matrix.trace_add, hA.2, hB.2]⟩
  zero_mem' := ⟨isOnDiag_zero 0, by simp⟩
  smul_mem' := fun c _ hA => ⟨isOnDiag_smul c hA.1, by simp [Matrix.trace_smul, hA.2]⟩

private def diagZeroTraceEquiv {n : ℕ} (hn : 2 ≤ n) :
    diagZeroTraceSubmodule n ≃ₗ[ℚ] (Fin (n - 1) → ℚ) where
  toFun M r := M.1 ⟨r.val, by omega⟩ ⟨r.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨Matrix.of fun r s =>
      if r = s then
        if h : (r : ℕ) < n - 1 then f ⟨r.val, h⟩ else -(∑ t : Fin (n - 1), f t)
      else 0, by
      refine ⟨?_, ?_⟩
      · intro r s h
        simp only [Matrix.of_apply]
        have hne : r ≠ s := fun heq => h (by simp [heq])
        simp [hne]
      · simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, if_true]
        let last : Fin n := ⟨n - 1, by omega⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
        have hlast : ¬ (last : ℕ) < n - 1 := by simp [last]
        rw [dif_neg hlast]
        have hsum :
            ∑ x ∈ Finset.univ.erase last,
              (if h : (x : ℕ) < n - 1 then f ⟨x.val, h⟩ else -(∑ t : Fin (n - 1), f t)) =
            ∑ t : Fin (n - 1), f t := by
          refine Finset.sum_bij (fun (x : Fin n) (hx : x ∈ Finset.univ.erase last) =>
            (⟨x.val, by
              have hne : x ≠ last := (Finset.mem_erase.mp hx).1
              have hval : (x : ℕ) ≠ n - 1 := fun h => hne (Fin.ext h)
              omega⟩ : Fin (n - 1))) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x₁ _ x₂ _ heq
            exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro t _
            refine ⟨⟨t.val, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
            intro heq
            have : t.val = n - 1 := congrArg Fin.val heq
            omega
          · intro x hx
            have hne : x ≠ last := (Finset.mem_erase.mp hx).1
            have hlt : (x : ℕ) < n - 1 := by
              have hval : (x : ℕ) ≠ n - 1 := fun h => hne (Fin.ext h)
              omega
            rw [dif_pos hlt]
        rw [hsum, neg_add_cancel]⟩
  left_inv M := by
    apply Subtype.ext
    ext r s
    simp only [Matrix.of_apply]
    by_cases hrs : r = s
    · subst hrs
      rw [if_pos rfl]
      by_cases hlt : (r : ℕ) < n - 1
      · rw [dif_pos hlt]
      · rw [dif_neg hlt]
        have hrval : (r : ℕ) = n - 1 := by omega
        have hr : r = ⟨n - 1, by omega⟩ := Fin.ext hrval
        have htr : ∑ x : Fin n, M.1 x x = 0 := M.2.2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at htr
        have hsum :
            ∑ t : Fin (n - 1), M.1 ⟨t.val, by omega⟩ ⟨t.val, by omega⟩ =
            ∑ x ∈ Finset.univ.erase r, M.1 x x := by
          refine Finset.sum_bij (fun (t : Fin (n - 1)) _ => (⟨t.val, by omega⟩ : Fin n))
            ?_ ?_ ?_ ?_
          · intro t _
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro heq
            have : t.val = r.val := congrArg Fin.val heq
            omega
          · intro t₁ _ t₂ _ heq
            exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro x hx
            have hne : x ≠ r := (Finset.mem_erase.mp hx).1
            have hval : (x : ℕ) < n - 1 := by
              have : (x : ℕ) ≠ n - 1 := fun h => hne (Fin.ext (by rw [hr]; exact h))
              omega
            exact ⟨⟨x.val, hval⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro _ _; rfl
        rw [hsum]
        linarith
    · rw [if_neg hrs]
      have hne : (s : ℤ) - (r : ℤ) ≠ 0 := by
        intro h; apply hrs; apply Fin.ext; omega
      exact (M.2.1 r s hne).symm
  right_inv f := by
    ext r
    simp [r.isLt]

private lemma finrank_diagZeroTraceSubmodule {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℚ (diagZeroTraceSubmodule n) = n - 1 := by
  rw [(diagZeroTraceEquiv hn).finrank_eq, Module.finrank_fin_fun]

private lemma exists_expansion_diag0 {n : ℕ} (hn : 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℚ) (hM : IsOnDiag 0 M) (htr : Matrix.trace M = 0) :
    ∃ b : ℕ → ℚ, M = ∑ l ∈ Finset.Icc 1 (n - 1), b l • v n l 0 := by
  let S := Finset.Icc 1 (n - 1)
  have : Nonempty S := ⟨⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩⟩
  let u : S → diagZeroTraceSubmodule n := fun l =>
    ⟨v n l.1 0, by
      refine ⟨isOnDiag_v (by omega), ?_⟩
      have hl : 1 ≤ l.1 := (Finset.mem_Icc.mp l.2).1
      rw [v_eq_iterE]
      have hnat : ((l.1 : ℤ) + 0).toNat = (l.1 - 1) + 1 := by omega
      rw [hnat, iterE_succ]
      exact trace_br _ _⟩
  have hli_mat : LinearIndependent ℚ (fun l : S => (u l).1) := by
    apply linearIndependent_of_orthogonal
    · intro l
      have hl := Finset.mem_Icc.mp l.2
      have hln : l.1 < n := by omega
      simpa [u] using v_ne_zero (m := 0) (Nat.zero_le l.1) hln
    · intro l₁ l₂ hne
      simpa [u] using ip_v_eq_zero_of_ne (m := 0) (Nat.zero_le l₁.1) (Nat.zero_le l₂.1)
        (fun h => hne (Subtype.ext h))
  have hli : LinearIndependent ℚ u :=
    LinearIndependent.of_comp (diagZeroTraceSubmodule n).subtype hli_mat
  have hcard : Fintype.card S = Module.finrank ℚ (diagZeroTraceSubmodule n) := by
    rw [finrank_diagZeroTraceSubmodule hn, Fintype.card_coe]
    simp only [S, Nat.card_Icc]
    omega
  let b : Module.Basis S ℚ (diagZeroTraceSubmodule n) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hrepr := b.sum_repr ⟨M, ⟨hM, htr⟩⟩
  refine ⟨fun l => if hl : l ∈ S then b.repr ⟨M, ⟨hM, htr⟩⟩ ⟨l, hl⟩ else 0, ?_⟩
  have hval := congrArg Subtype.val hrepr.symm
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
  refine hval.trans ?_
  symm
  rw [← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hbl : (b l : Matrix (Fin n) (Fin n) ℚ) = v n l.1 0 := by
    simp [b, u]
  simp [l.2, hbl]

private lemma exists_Exp1 {n i : ℕ} (hn : 2 ≤ n) (hi2 : i ≤ n - 1) :
    ∃ a : ℕ → ℚ, Exp1 n i a := by
  have hdiag : IsOnDiag (-(i : ℤ)) (br (fk n (n - 1)) (v n (n - i) ((n : ℤ) - 1 - i))) := by
    have h1 := isOnDiag_fk n (n - 1)
    have h2 : IsOnDiag ((n : ℤ) - 1 - i) (v n (n - i) ((n : ℤ) - 1 - i)) :=
      isOnDiag_v (by omega)
    have h := isOnDiag_br h1 h2
    convert h using 1
    omega
  exact exists_expansion_diag hi2 (by omega) _ hdiag

private lemma exists_Exp2 {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) :
    ∃ b : ℕ → ℚ, Exp2 n i b := by
  have hdiag : IsOnDiag (-((i : ℤ) - 1)) (br (fk n (n - 1)) (v n (n - i) ((n : ℤ) - i))) := by
    have h1 := isOnDiag_fk n (n - 1)
    have h2 : IsOnDiag ((n : ℤ) - i) (v n (n - i) ((n : ℤ) - i)) :=
      isOnDiag_v (by omega)
    have h := isOnDiag_br h1 h2
    convert h using 1
    omega
  by_cases hi : i = 1
  · subst hi
    have hdiag0 : IsOnDiag 0 (br (fk n (n - 1)) (v n (n - 1) ((n : ℤ) - 1))) := by
      simpa using hdiag
    rcases exists_expansion_diag0 hn _ hdiag0 (trace_br _ _) with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    unfold Exp2
    simpa using hb
  · have hmax : max (i - 1) 1 = i - 1 := by omega
    have hdiag' : IsOnDiag (-((i - 1 : ℕ) : ℤ))
        (br (fk n (n - 1)) (v n (n - i) ((n : ℤ) - i))) := by
      convert hdiag using 1
      omega
    rcases exists_expansion_diag (m := i - 1) (by omega) (by omega) _ hdiag' with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    unfold Exp2
    have hj : -((i : ℤ) - 1) = -((i - 1 : ℕ) : ℤ) := by omega
    rw [hmax, hj]
    exact hb

/-! ### Step 4: Proportionality of `a i` and `b i` -/

private lemma ip_fk_exp1 {n i : ℕ} {a : ℕ → ℚ} (hi2 : i ≤ n - 1) (h1 : Exp1 n i a) :
    ip n (fk n i) (br (fk n (n - 1)) (v n (n - i) ((n : ℤ) - 1 - i))) =
      a i * ip n (fk n i) (fk n i) := by
  rw [h1, ip_sum_right]
  rw [Finset.sum_eq_single i]
  · rw [ip_smul_right]
    have hv : v n i (-(i : ℤ)) = fk n i := by
      rw [v_eq_iterE]; simp [iterE_zero]
    rw [hv]
  · intro l hl hne
    have hl_ge : i ≤ l := (Finset.mem_Icc.mp hl).1
    rw [ip_smul_right]
    have hv : fk n i = v n i (-(i : ℤ)) := by
      rw [v_eq_iterE]; simp [iterE_zero]
    rw [hv, ip_v_eq_zero_of_ne (le_refl i) hl_ge hne.symm, mul_zero]
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨le_refl i, hi2⟩) h

private lemma br_fT_v_top {n k : ℕ} (hk : 1 ≤ k) :
    br (fT n) (v n k (k : ℤ)) = (2 * (k : ℚ)) • v n k ((k : ℤ) - 1) := by
  rw [v_eq_iterE, v_eq_iterE]
  have h1 : ((k : ℤ) + (k : ℤ)).toNat = (2 * k - 1) + 1 := by omega
  have h2 : ((k : ℤ) + ((k : ℤ) - 1)).toNat = 2 * k - 1 := by omega
  rw [h1, h2, br_fT_iterE_succ (isOnDiag_fk n k) (br_fT_fk n k)]
  congr 1
  have hsub : ((2 * k - 1 : ℕ) : ℚ) = 2 * (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  push_cast
  rw [hsub]
  ring

private lemma coeff_proportional {n i : ℕ} {a b : ℕ → ℚ}
    (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) (h1 : Exp1 n i a) (h2 : Exp2 n i b) :
    (2 * ((n - i : ℕ) : ℚ)) * a i = (2 * (i : ℚ)) * b i := by
  have hbr := congrArg (br (fT n)) h2
  have hLHS :
      br (fT n) (br (fk n (n - 1)) (v n (n - i) ((n : ℤ) - i))) =
      (2 * ((n - i : ℕ) : ℚ)) • br (fk n (n - 1)) (v n (n - i) ((n : ℤ) - 1 - i)) := by
    rw [br_jacobi, br_fT_fk, br_zero_left, zero_add]
    have hv1 : v n (n - i) ((n : ℤ) - i) = v n (n - i) ((n - i : ℕ) : ℤ) := by
      congr 1; omega
    have hv2 : v n (n - i) ((n : ℤ) - 1 - i) = v n (n - i) (((n - i : ℕ) : ℤ) - 1) := by
      congr 1; omega
    rw [hv1, hv2, br_fT_v_top (by omega), br_smul_right]
  rw [hLHS, br_sum_right] at hbr
  have hip := congrArg (ip n (fk n i)) hbr
  rw [ip_smul_right, ip_fk_exp1 hi2 h1, ip_sum_right] at hip
  have hRHS :
      ∑ l ∈ Finset.Icc (max (i - 1) 1) (n - 1),
        ip n (fk n i) (br (fT n) (b l • v n l (-((i : ℤ) - 1)))) =
      (2 * (i : ℚ)) * b i * ip n (fk n i) (fk n i) := by
    rw [Finset.sum_eq_single i]
    · rw [br_smul_right, ip_smul_right]
      rw [v_eq_iterE]
      have hnat : ((i : ℤ) + -((i : ℤ) - 1)).toNat = 0 + 1 := by omega
      rw [hnat, br_fT_iterE_succ (isOnDiag_fk n i) (br_fT_fk n i) 0, iterE_zero, ip_smul_right]
      push_cast; ring
    · intro l hl hne
      rw [br_smul_right, ip_smul_right]
      have hl_ge : max (i - 1) 1 ≤ l := (Finset.mem_Icc.mp hl).1
      by_cases hli : l < i
      · have hleq : l = i - 1 := by omega
        rw [v_eq_iterE]
        have hnat : ((l : ℤ) + -((i : ℤ) - 1)).toNat = 0 := by omega
        rw [hnat, iterE_zero, br_fT_fk, ip_zero_right, mul_zero]
      · have hgt : i < l := by omega
        rw [v_eq_iterE]
        have hnat : ((l : ℤ) + -((i : ℤ) - 1)).toNat = (l - i) + 1 := by omega
        rw [hnat, br_fT_iterE_succ (isOnDiag_fk n l) (br_fT_fk n l) (l - i), ip_smul_right]
        have hv1 : fk n i = v n i (-(i : ℤ)) := by rw [v_eq_iterE]; simp [iterE_zero]
        have hv2 : iterE n (l - i) (fk n l) = v n l (-(i : ℤ)) := by
          rw [v_eq_iterE]
          congr 1; omega
        rw [hv1, hv2, ip_v_eq_zero_of_ne (le_refl i) (by omega) hne.symm]
        ring
    · intro h
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, hi2⟩) h
  rw [hRHS] at hip
  have hpos : 0 < ip n (fk n i) (fk n i) := ip_self_pos_of_ne_zero (fk_ne_zero (by omega))
  have hmul : (2 * ((n - i : ℕ) : ℚ) * a i - 2 * (i : ℚ) * b i) * ip n (fk n i) (fk n i) = 0 := by
    linarith
  have hdiff := (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hpos)
  linarith

/-! ### Step 5: Highest-weight vector `ek` and nonvanishing of `a i` -/

private lemma highest_weight_unique {n k : ℕ} (hk : k < n) {M : Matrix (Fin n) (Fin n) ℚ}
    (hdiag : IsOnDiag (k : ℤ) M) (he : br (eT n) M = 0) :
    M = (M ⟨0, by omega⟩ ⟨k, hk⟩) • ek n k := by
  set c : ℚ := M ⟨0, by omega⟩ ⟨k, hk⟩
  have hrec : ∀ r : ℕ, (hr : r + k < n) →
      M ⟨r, by omega⟩ ⟨r + k, hr⟩ = c * (Nat.choose (r + k) k : ℚ) := by
    intro r
    induction r with
    | zero =>
      intro hr
      simp [c]
    | succ r ih =>
      intro hr
      have h0 := congrArg
        (fun A : Matrix (Fin n) (Fin n) ℚ => A ⟨r, by omega⟩ ⟨r + 1 + k, by omega⟩) he
      simp only [br, Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply, eT,
        Matrix.of_apply] at h0
      let t1 : Fin n := ⟨r + 1, by omega⟩
      let t2 : Fin n := ⟨r + k, by omega⟩
      have hL :
          ∑ t : Fin n,
            (if r + 1 = (t : ℕ) then ((r : ℚ) + 1) else 0) * M t ⟨r + 1 + k, by omega⟩ =
          ((r : ℚ) + 1) * M ⟨r + 1, by omega⟩ ⟨r + 1 + k, by omega⟩ := by
        rw [Finset.sum_eq_single t1]
        · simp [t1]
        · intro t _ ht
          have hne : r + 1 ≠ (t : ℕ) := fun heq => ht (Fin.ext heq.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ t1) h
      have hR :
          ∑ t : Fin n,
            M ⟨r, by omega⟩ t * (if (t : ℕ) + 1 = r + 1 + k then ((t : ℚ) + 1) else 0) =
          M ⟨r, by omega⟩ ⟨r + k, by omega⟩ * ((r + k : ℕ) + 1 : ℚ) := by
        rw [Finset.sum_eq_single t2]
        · have ht2 : (t2 : ℕ) + 1 = r + 1 + k := by simp [t2]; omega
          simp [t2, ht2]
        · intro t _ ht
          have hne : (t : ℕ) + 1 ≠ r + 1 + k := fun heq => ht (Fin.ext (by simp [t2]; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ t2) h
      rw [hL, hR] at h0
      have hprev := ih (by omega)
      have hnat := choose_sub_mul_eq (r + k) k (by omega)
      have hsub : r + k + 1 - k = r + 1 := by omega
      have hadd : r + 1 + k = r + k + 1 := by omega
      rw [hsub] at hnat
      have hq : (((r + 1) * Nat.choose (r + k + 1) k : ℕ) : ℚ) =
          (((r + k + 1) * Nat.choose (r + k) k : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast at hq
      have hrpos : ((r : ℚ) + 1) ≠ 0 := by positivity
      have hchoose : Nat.choose (r + 1 + k) k = Nat.choose (r + k + 1) k := by rw [hadd]
      rw [hchoose]
      have hstep :
          ((r : ℚ) + 1) * M ⟨r + 1, by omega⟩ ⟨r + 1 + k, hr⟩ =
          ((r : ℚ) + 1) * (c * (Nat.choose (r + k + 1) k : ℚ)) := by
        calc
          ((r : ℚ) + 1) * M ⟨r + 1, by omega⟩ ⟨r + 1 + k, hr⟩
              = c * ((Nat.choose (r + k) k : ℚ) * ((r : ℚ) + (k : ℚ) + 1)) := by
                rw [hprev] at h0; push_cast at h0; linarith
          _ = c * (((r : ℚ) + 1) * (Nat.choose (r + k + 1) k : ℚ)) := by
                have hbinom : (Nat.choose (r + k) k : ℚ) * ((r : ℚ) + (k : ℚ) + 1) =
                    ((r : ℚ) + 1) * (Nat.choose (r + k + 1) k : ℚ) := by linarith
                rw [hbinom]
          _ = ((r : ℚ) + 1) * (c * (Nat.choose (r + k + 1) k : ℚ)) := by ring
      exact mul_left_cancel₀ hrpos hstep
  ext r s
  simp only [Matrix.smul_apply, smul_eq_mul, ek, Matrix.of_apply]
  by_cases h : (s : ℕ) = (r : ℕ) + k
  · rw [if_pos h]
    have hr : (r : ℕ) + k < n := by omega
    have hval := hrec r.val hr
    have hs : s = ⟨r.val + k, hr⟩ := Fin.ext h
    have hr' : (⟨r.val, by omega⟩ : Fin n) = r := Fin.ext rfl
    rw [hr'] at hval
    rw [hs]
    simpa using hval
  · rw [if_neg h, mul_zero]
    exact hdiag r s (by omega)

private lemma v_top_eq_smul_ek {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n) :
    ∃ c : ℚ, c ≠ 0 ∧ v n k (k : ℤ) = c • ek n k := by
  have he : br (eT n) (v n k (k : ℤ)) = 0 := by
    apply eq_zero_of_ip_self_eq_zero
    rw [ip_br_eT, v_eq_iterE]
    have hnat : ((k : ℤ) + (k : ℤ)).toNat = 2 * k := by omega
    rw [hnat, ← iterE_succ, br_fT_iterE_succ (isOnDiag_fk n k) (br_fT_fk n k) (2 * k)]
    have hcoef : (((2 * k + 1 : ℕ) : ℚ) * (2 * (k : ℚ) - ((2 * k : ℕ) : ℚ))) = 0 := by
      push_cast; ring
    rw [hcoef, zero_smul, ip_zero_right]
  have hdiag : IsOnDiag (k : ℤ) (v n k (k : ℤ)) := isOnDiag_v (by omega)
  have huniq := highest_weight_unique hk2 hdiag he
  refine ⟨v n k (k : ℤ) ⟨0, by omega⟩ ⟨k, hk2⟩, ?_, huniq⟩
  intro hc
  rw [hc, zero_smul] at huniq
  rw [v_eq_iterE] at huniq
  have hnat : ((k : ℤ) + (k : ℤ)).toNat = 2 * k := by omega
  rw [hnat] at huniq
  rcases iterF_iterE_pos (isOnDiag_fk n k) (br_fT_fk n k) (2 * k) (le_refl _) with ⟨d, hdpos, hd⟩
  rw [huniq, iterF_zero_mat] at hd
  have hfk0 : fk n k = 0 := by
    have : d⁻¹ • (d • fk n k) = d⁻¹ • (0 : Matrix (Fin n) (Fin n) ℚ) :=
      congrArg (d⁻¹ • ·) hd.symm
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hdpos), one_smul, smul_zero] at this
    exact this
  exact fk_ne_zero hk2 hfk0

private lemma fk_top_mul_apply {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℚ) (r s : Fin n) :
    (fk n (n - 1) * M) r s = if (r : ℕ) = n - 1 then M ⟨0, by omega⟩ s else 0 := by
  simp only [Matrix.mul_apply, fk, Matrix.of_apply]
  by_cases hr : (r : ℕ) = n - 1
  · rw [if_pos hr]
    let t0 : Fin n := ⟨0, by omega⟩
    rw [Finset.sum_eq_single t0]
    · have h1 : (r : ℕ) = (t0 : ℕ) + (n - 1) := by simp [t0, hr]
      have h2 : n - ((r : ℕ) + 1) + (n - 1) = n - 1 := by omega
      rw [if_pos h1, h2, Nat.choose_self]
      simp [t0]
    · intro t _ ht
      have hne : (r : ℕ) ≠ (t : ℕ) + (n - 1) := by
        intro heq; apply ht; apply Fin.ext; simp [t0]; omega
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ t0) h
  · rw [if_neg hr]
    apply Finset.sum_eq_zero
    intro t _
    have hne : (r : ℕ) ≠ (t : ℕ) + (n - 1) := by omega
    simp [hne]

private lemma mul_fk_top_apply {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℚ) (r s : Fin n) :
    (M * fk n (n - 1)) r s = if (s : ℕ) = 0 then M r ⟨n - 1, by omega⟩ else 0 := by
  simp only [Matrix.mul_apply, fk, Matrix.of_apply]
  by_cases hs : (s : ℕ) = 0
  · rw [if_pos hs]
    let t0 : Fin n := ⟨n - 1, by omega⟩
    rw [Finset.sum_eq_single t0]
    · have h1 : (t0 : ℕ) = (s : ℕ) + (n - 1) := by simp [t0, hs]
      have h2 : n - ((t0 : ℕ) + 1) + (n - 1) = n - 1 := by simp [t0]; omega
      rw [if_pos h1, h2, Nat.choose_self]
      simp [t0]
    · intro t _ ht
      have hne : (t : ℕ) ≠ (s : ℕ) + (n - 1) := by
        intro heq; apply ht; apply Fin.ext; simp [t0]; omega
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ t0) h
  · rw [if_neg hs]
    apply Finset.sum_eq_zero
    intro t _
    have hne : (t : ℕ) ≠ (s : ℕ) + (n - 1) := by omega
    simp [hne]

private lemma ip_fk_br_fk_top_br_fT_ek_neg {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) :
    ip n (fk n i) (br (fk n (n - 1)) (br (fT n) (ek n (n - i)))) < 0 := by
  set k := n - i
  set M := br (fT n) (ek n k)
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ n - 1 := by omega
  have hsplit : ip n (fk n i) (br (fk n (n - 1)) M) =
      ip n (fk n i) (fk n (n - 1) * M) - ip n (fk n i) (M * fk n (n - 1)) := by
    simp only [br, ip_sub_right]
  rw [hsplit]
  have hterm1 : ip n (fk n i) (fk n (n - 1) * M) < 0 := by
    unfold ip
    let r0 : Fin n := ⟨n - 1, by omega⟩
    let s0 : Fin n := ⟨k - 1, by omega⟩
    rw [Finset.sum_eq_single r0]
    · rw [Finset.sum_eq_single s0]
      · rw [fk_top_mul_apply hn]
        simp only [r0, if_true]
        have hM1 : M ⟨0, by omega⟩ s0 = -(i : ℚ) := by
          simp only [M, br, Matrix.sub_apply, Matrix.mul_apply, fT, ek, Matrix.of_apply]
          have hL :
              ∑ t : Fin n,
                (if (0 : ℕ) = (t : ℕ) + 1 then ((n - 1 - (t : ℕ) : ℕ) : ℚ) else 0) *
                (if (s0 : ℕ) = (t : ℕ) + k then ((Nat.choose (s0 : ℕ) k : ℕ) : ℚ) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro t _
            simp
          have hR :
              ∑ t : Fin n,
                (if (t : ℕ) = 0 + k then ((Nat.choose (t : ℕ) k : ℕ) : ℚ) else 0) *
                (if (t : ℕ) = (s0 : ℕ) + 1 then ((n - 1 - (s0 : ℕ) : ℕ) : ℚ) else 0) = (i : ℚ) := by
            let t0 : Fin n := ⟨k, by omega⟩
            rw [Finset.sum_eq_single t0]
            · have h1 : (t0 : ℕ) = 0 + k := by simp [t0]
              have h2 : (t0 : ℕ) = (s0 : ℕ) + 1 := by simp [t0, s0]; omega
              have h3 : n - 1 - (s0 : ℕ) = i := by simp [s0]; omega
              rw [if_pos h1, if_pos h2, h3]
              simp [t0]
            · intro t _ ht
              have hne : (t : ℕ) ≠ 0 + k := fun heq => ht (Fin.ext (by simp [t0]; omega))
              rw [if_neg hne, zero_mul]
            · intro h; exact absurd (Finset.mem_univ t0) h
          rw [hL, hR, zero_sub]
        have hfk1 : fk n i r0 s0 = 1 := by
          simp only [fk, Matrix.of_apply, r0, s0]
          have h1 : n - 1 = k - 1 + i := by omega
          have h2 : n - (n - 1 + 1) + i = i := by omega
          rw [if_pos h1, h2, Nat.choose_self]
          norm_num
        rw [hM1, hfk1]
        have hw := W_pos n r0 s0
        have hiq : (0 : ℚ) < (i : ℚ) := by exact_mod_cast hi1
        nlinarith
      · intro s _ hs
        have hfk0 : fk n i r0 s = 0 := by
          simp only [fk, Matrix.of_apply, r0]
          have hne : n - 1 ≠ (s : ℕ) + i := by
            intro heq; apply hs; apply Fin.ext; simp [s0]; omega
          simp [hne]
        simp [hfk0]
      · intro h; exact absurd (Finset.mem_univ s0) h
    · intro r _ hr
      apply Finset.sum_eq_zero
      intro s _
      rw [fk_top_mul_apply hn]
      have hne : (r : ℕ) ≠ n - 1 := fun heq => hr (Fin.ext heq)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ r0) h
  have hterm2 : 0 < ip n (fk n i) (M * fk n (n - 1)) := by
    unfold ip
    let r0 : Fin n := ⟨i, by omega⟩
    let s0 : Fin n := ⟨0, by omega⟩
    rw [Finset.sum_eq_single r0]
    · rw [Finset.sum_eq_single s0]
      · rw [mul_fk_top_apply hn]
        simp only [s0, if_true]
        have hM2 : M r0 ⟨n - 1, by omega⟩ = (k : ℚ) * (Nat.choose (n - 1) k : ℚ) := by
          simp only [M, br, Matrix.sub_apply, Matrix.mul_apply, fT, ek, Matrix.of_apply]
          have hL :
              ∑ t : Fin n,
                (if (r0 : ℕ) = (t : ℕ) + 1 then ((n - 1 - (t : ℕ) : ℕ) : ℚ) else 0) *
                (if n - 1 = (t : ℕ) + k then ((Nat.choose (n - 1) k : ℕ) : ℚ) else 0) =
              (k : ℚ) * (Nat.choose (n - 1) k : ℚ) := by
            let t0 : Fin n := ⟨i - 1, by omega⟩
            rw [Finset.sum_eq_single t0]
            · have h1 : (r0 : ℕ) = (t0 : ℕ) + 1 := by simp [r0, t0]; omega
              have h2 : n - 1 = (t0 : ℕ) + k := by simp [t0]; omega
              have h3 : n - 1 - (t0 : ℕ) = k := by simp [t0]; omega
              rw [if_pos h1, if_pos h2, h3]
            · intro t _ ht
              have hne : (r0 : ℕ) ≠ (t : ℕ) + 1 := fun heq =>
                ht (Fin.ext (by simp [r0, t0] at heq ⊢; omega))
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ t0) h
          have hR :
              ∑ t : Fin n,
                (if (t : ℕ) = (r0 : ℕ) + k then ((Nat.choose (t : ℕ) k : ℕ) : ℚ) else 0) *
                (if (t : ℕ) = (n - 1) + 1 then ((n - 1 - (n - 1) : ℕ) : ℚ) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro t _
            have hne : (t : ℕ) ≠ n - 1 + 1 := by omega
            simp [hne]
          rw [hL, hR, sub_zero]
        have hfk2 : 0 < fk n i r0 s0 := by
          simp only [fk, Matrix.of_apply, r0, s0, zero_add, if_true]
          have h1 : n - (i + 1) + i = n - 1 := by omega
          rw [h1]
          exact_mod_cast Nat.choose_pos (show i ≤ n - 1 by omega)
        rw [hM2]
        have hw := W_pos n r0 s0
        have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk1
        have hcpos : (0 : ℚ) < (Nat.choose (n - 1) k : ℚ) := by
          exact_mod_cast Nat.choose_pos hk2
        positivity
      · intro s _ hs
        rw [mul_fk_top_apply hn]
        have hne : (s : ℕ) ≠ 0 := fun heq => hs (Fin.ext heq)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ s0) h
    · intro r _ hr
      apply Finset.sum_eq_zero
      intro s _
      rw [mul_fk_top_apply hn]
      by_cases hs : (s : ℕ) = 0
      · have hfk0 : fk n i r s = 0 := by
          simp only [fk, Matrix.of_apply, hs, zero_add]
          have hne : (r : ℕ) ≠ i := fun heq => hr (Fin.ext heq)
          simp [hne]
        simp [hfk0]
      · simp [hs]
    · intro h; exact absurd (Finset.mem_univ r0) h
  linarith

private lemma a_i_ne_zero {n i : ℕ} {a : ℕ → ℚ}
    (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) (h1 : Exp1 n i a) : a i ≠ 0 := by
  set k := n - i
  have hk1 : 1 ≤ k := by omega
  have hk2 : k < n := by omega
  rcases v_top_eq_smul_ek hk1 hk2 with ⟨c, hcne, hvk⟩
  have hrel : (2 * (k : ℚ)) • v n k ((k : ℤ) - 1) = c • br (fT n) (ek n k) := by
    rw [← br_fT_v_top hk1, hvk, br_smul_right]
  have hbr :
      (2 * (k : ℚ)) • br (fk n (n - 1)) (v n k ((k : ℤ) - 1)) =
      c • br (fk n (n - 1)) (br (fT n) (ek n k)) := by
    rw [← br_smul_right, hrel, br_smul_right]
  have hv_eq : v n k ((k : ℤ) - 1) = v n (n - i) ((n : ℤ) - 1 - i) := by
    congr 1; omega
  rw [hv_eq] at hbr
  have hip := congrArg (ip n (fk n i)) hbr
  rw [ip_smul_right, ip_smul_right, ip_fk_exp1 hi2 h1] at hip
  intro hai
  rw [hai, zero_mul, mul_zero] at hip
  have hneg := ip_fk_br_fk_top_br_fT_ek_neg hn hi1 hi2
  have hprod_ne : c * ip n (fk n i) (br (fk n (n - 1)) (br (fT n) (ek n k))) ≠ 0 :=
    mul_ne_zero hcne (ne_of_lt hneg)
  exact hprod_ne hip.symm

end OMA_mo_319891_proof

theorem OMA.solution : type_of% @OMA.S_mo_319891.main := by
  intro n i hn hi1 hi2
  refine ⟨⟨OMA_mo_319891_proof.exists_Exp1 hn hi2,
           OMA_mo_319891_proof.exists_Exp2 hn hi1 hi2⟩, ?_⟩
  intro a b h1 h2
  have hprop := OMA_mo_319891_proof.coeff_proportional hn hi1 hi2 h1 h2
  have hane := OMA_mo_319891_proof.a_i_ne_zero hn hi1 hi2 h1
  have hsq : 0 < a i * a i := mul_self_pos.mpr hane
  have hni : (0 : ℚ) < ((n - i : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < n - i by omega)
  have hiq : (0 : ℚ) < (i : ℚ) := by exact_mod_cast hi1
  have hmul : (2 * (i : ℚ)) * (a i * b i) = (2 * ((n - i : ℕ) : ℚ)) * (a i * a i) := by
    calc
      (2 * (i : ℚ)) * (a i * b i) = a i * (2 * (i : ℚ) * b i) := by ring
      _ = a i * (2 * ((n - i : ℕ) : ℚ) * a i) := by rw [← hprop]
      _ = (2 * ((n - i : ℕ) : ℚ)) * (a i * a i) := by ring
  have hpos : 0 < (2 * (i : ℚ)) * (a i * b i) := by
    rw [hmul]
    positivity
  nlinarith
