import OMAStatements.S_mo_456683
import Mathlib

open OMA.S_mo_456683

/-- The Jacobi operator attached to the path recurrence. -/
def OMA.Mop (x c : ℚ) (f : ℕ → ℚ) (l : ℕ) : ℚ :=
  (if l = 0 then 0 else f (l - 1)) + (if l = 0 then c + x else c) * f l + f (l + 1)

theorem OMA.pathGF_succ (x c : ℚ) (n k : ℕ) :
    pathGF x c (n + 1) k = OMA.Mop x c (pathGF x c n) k := by
  simp only [pathGF, OMA.Mop]

theorem OMA.pathGF_zero_of_lt (x c : ℚ) : ∀ n k : ℕ, n < k → pathGF x c n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have h0 : k ≠ 0 := by omega
    simp only [pathGF, if_neg h0]
  | succ n ih =>
    intro k hk
    have h0 : k ≠ 0 := by omega
    simp only [pathGF, if_neg h0]
    rw [ih (k - 1) (by omega), ih k (by omega), ih (k + 1) (by omega)]
    ring

theorem OMA.pathGF_diag (x c : ℚ) : ∀ n : ℕ, pathGF x c n n = 1 := by
  intro n
  induction n with
  | zero => simp [pathGF]
  | succ n ih =>
    have h0 : n + 1 ≠ 0 := by omega
    simp only [pathGF, if_neg h0, Nat.add_sub_cancel]
    rw [ih, OMA.pathGF_zero_of_lt x c n (n + 1) (by omega),
      OMA.pathGF_zero_of_lt x c n (n + 1 + 1) (by omega)]
    ring

theorem OMA.sbp (x c : ℚ) (u f : ℕ → ℚ) : ∀ N : ℕ,
    ∑ l ∈ Finset.range (N + 1), OMA.Mop x c u l * f l =
      ∑ l ∈ Finset.range (N + 1), u l * OMA.Mop x c f l + u (N + 1) * f N - u N * f (N + 1) := by
  intro N
  induction N with
  | zero =>
    simp [OMA.Mop]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ (fun l => OMA.Mop x c u l * f l) (N + 1), ih,
      Finset.sum_range_succ (fun l => u l * OMA.Mop x c f l) (N + 1)]
    have h0 : N + 1 ≠ 0 := by omega
    simp only [OMA.Mop, if_neg h0, Nat.add_sub_cancel]
    ring

theorem OMA.transfer (x c : ℚ) (i : ℕ) (f : ℕ → ℚ) :
    ∑ l ∈ Finset.range (i + 1 + 1), pathGF x c (i + 1) l * f l =
      ∑ l ∈ Finset.range (i + 1), pathGF x c i l * OMA.Mop x c f l := by
  have h := OMA.sbp x c (pathGF x c i) f (i + 1)
  rw [Finset.sum_range_succ (fun l => pathGF x c i l * OMA.Mop x c f l) (i + 1),
    OMA.pathGF_zero_of_lt x c i (i + 1) (by omega),
    OMA.pathGF_zero_of_lt x c i (i + 1 + 1) (by omega)] at h
  have e : ∀ l, pathGF x c (i + 1) l = OMA.Mop x c (pathGF x c i) l :=
    fun l => OMA.pathGF_succ x c i l
  simp only [e]
  linarith

theorem OMA.Mop_sum (x c : ℚ) (s : Finset ℕ) (F : ℕ → ℕ → ℚ) (l : ℕ) :
    OMA.Mop x c (fun l => ∑ m ∈ s, F m l) l = ∑ m ∈ s, OMA.Mop x c (F m) l := by
  simp only [OMA.Mop]
  by_cases h : l = 0
  · simp [h, Finset.sum_add_distrib, Finset.mul_sum]
  · simp [h, Finset.sum_add_distrib, Finset.mul_sum]

theorem OMA.Mop_smul (x c a : ℚ) (f : ℕ → ℚ) (l : ℕ) :
    OMA.Mop x c (fun l => a * f l) l = a * OMA.Mop x c f l := by
  simp only [OMA.Mop]
  split_ifs <;> ring

theorem OMA.pw (x : ℚ) (a b : ℕ) (h : a = b) : x ^ a = x ^ b := by rw [h]

theorem OMA.pw1 (x : ℚ) (a b : ℕ) (h : a = b + 1) : x ^ a = x * x ^ b := by
  rw [h, pow_succ']

theorem OMA.pw0 (x : ℚ) (a : ℕ) (h : a = 1) : x ^ a = x * 1 := by
  rw [h]; ring

theorem OMA.h_zero (k : ℕ) (x : ℚ) (l : ℕ) : hEntry k x l 0 = if l = k then 1 else 0 := by
  simp only [hEntry]
  split_ifs <;> first | omega | rfl

theorem OMA.hcore (k : ℕ) (hk : 1 ≤ k) (x : ℚ) (l m : ℕ) :
    hEntry k x l (m + 1) + (if m = 0 then 0 else hEntry k x l (m - 1)) =
      (if l = 0 then x * hEntry k x 0 m else hEntry k x (l - 1) m) + hEntry k x (l + 1) m := by
  simp only [hEntry]
  split_ifs <;>
  first
    | omega
    | (norm_num; done)
    | (congr 1 <;> first | (apply OMA.pw; omega) | (apply OMA.pw1; omega) | (apply OMA.pw0; omega) | rfl)

theorem OMA.hrec (k : ℕ) (hk : 1 ≤ k) (x c : ℚ) (l m : ℕ) :
    OMA.Mop 0 c (fun m => hEntry k x l m) m = OMA.Mop x c (fun l => hEntry k x l m) l := by
  have h := OMA.hcore k hk x l m
  simp only [OMA.Mop]
  by_cases hl : l = 0
  · subst hl
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte] at h ⊢
      linear_combination h
    · simp only [hm, ↓reduceIte] at h ⊢
      linear_combination h
  · by_cases hm : m = 0
    · subst hm
      simp only [hl, ↓reduceIte] at h ⊢
      linear_combination h
    · simp only [hl, hm, ↓reduceIte] at h ⊢
      linear_combination h

theorem OMA.main_id (k : ℕ) (hk : 1 ≤ k) (x c : ℚ) : ∀ j i : ℕ,
    pathGF x c (i + j) k =
      ∑ l ∈ Finset.range (i + 1), pathGF x c i l *
        ∑ m ∈ Finset.range (j + 1), pathGF 0 c j m * hEntry k x l m := by
  intro j
  induction j with
  | zero =>
    intro i
    have e0 : pathGF 0 c 0 0 = 1 := by simp [pathGF]
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, add_zero, OMA.h_zero, e0,
      one_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · exact OMA.pathGF_zero_of_lt x c i k (by omega)
  | succ j ih =>
    intro i
    have e : i + (j + 1) = (i + 1) + j := by ring
    rw [e, ih (i + 1), OMA.transfer x c i]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    congr 1
    rw [OMA.transfer 0 c j (fun m => hEntry k x l m), OMA.Mop_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [OMA.Mop_smul, OMA.hrec k hk x c l m]

theorem OMA.sum_ext_fin (f : ℕ → ℚ) (a n : ℕ) (han : a ≤ n) (hf : ∀ l, a ≤ l → f l = 0) :
    ∑ l ∈ Finset.range a, f l = ∑ l : Fin n, f l := by
  rw [← Finset.sum_range f]
  exact Finset.sum_subset (Finset.range_mono han) (fun l _ hl => hf l (by simpa using hl))

theorem OMA.solution : type_of% @OMA.S_mo_456683.main := by
  intro k hk n x c
  unfold hankelD hankelH
  have key : (Matrix.of fun i j : Fin n => pathGF x c ((i : ℕ) + j) k) =
      (Matrix.of fun i l : Fin n => pathGF x c i l) *
        (Matrix.of fun l m : Fin n => hEntry k x l m) *
        (Matrix.of fun m j : Fin n => pathGF 0 c j m) := by
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [OMA.main_id k hk x c j i]
    have hin : ∀ l : ℕ, ∑ m ∈ Finset.range ((j : ℕ) + 1), pathGF 0 c j m * hEntry k x l m
        = ∑ m : Fin n, pathGF 0 c j m * hEntry k x l m := fun l =>
      OMA.sum_ext_fin (fun m => pathGF 0 c j m * hEntry k x l m) ((j : ℕ) + 1) n (by omega)
        (fun m hm => by rw [OMA.pathGF_zero_of_lt 0 c j m (by omega)]; ring)
    simp only [hin]
    rw [OMA.sum_ext_fin
        (fun l => pathGF x c i l * ∑ m : Fin n, pathGF 0 c j m * hEntry k x l m)
        ((i : ℕ) + 1) n (by omega)
        (fun l hl => by rw [OMA.pathGF_zero_of_lt x c i l (by omega)]; ring)]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun l _ => ?_))
    ring
  have detL : (Matrix.of fun i l : Fin n => pathGF x c i l).det = 1 := by
    rw [Matrix.det_of_lowerTriangular]
    · simp [OMA.pathGF_diag]
    · intro i l hil
      simp only [Matrix.of_apply]
      exact OMA.pathGF_zero_of_lt x c i l (by simpa using hil)
  have detU : (Matrix.of fun m j : Fin n => pathGF 0 c j m).det = 1 := by
    rw [Matrix.det_of_upperTriangular]
    · simp [OMA.pathGF_diag]
    · intro m j hjm
      simp only [Matrix.of_apply]
      exact OMA.pathGF_zero_of_lt 0 c j m (by simpa using hjm)
  rw [key, Matrix.det_mul, Matrix.det_mul, detL, detU, one_mul, mul_one]
