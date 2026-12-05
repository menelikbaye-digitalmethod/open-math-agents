import OMAStatements.S_mo_400956

/-!
# Proof of characterization and count of lattices containing A_n and D_n (MO #400956)

We prove that for `n ≥ 2`, a full-rank Euclidean lattice `L ⊂ ℝ^n` contains isometric copies
of both `A_n` and `D_n` iff `n + 1` is a perfect square, and infinitely many such lattices
exist whenever `n + 1 = k^2` via `(1 / (m * (k + 1))) • D_n` (`m ≥ 1`).
-/

namespace OMA.P_mo_400956

open OMA.S_mo_400956

private lemma sum_two_ite {n : ℕ} {R : Type*} [CommRing R] (a b : Fin n) (hab : a ≠ b)
    (c1 c2 : R) (f : Fin n → R) :
    (∑ r : Fin n, (if r = a then c1 else if r = b then c2 else 0) * f r) =
      c1 * f a + c2 * f b := by
  have h1 : ∀ r : Fin n,
      (if r = a then c1 else if r = b then c2 else 0) * f r =
      (if r = a then c1 * f r else 0) + (if r = b then c2 * f r else 0) := by
    intro r
    by_cases ha : r = a
    · simp [ha, hab]
    · by_cases hb : r = b
      · simp [hb, hab.symm]
      · simp [ha, hb]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

private def gramA (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0

private lemma gramA_submatrix_zero (n : ℕ) :
    (gramA (n + 1)).submatrix Fin.succ (0 : Fin (n + 1)).succAbove = gramA n := by
  ext i j
  simp [gramA, Fin.succAbove_zero]

private lemma det_gramA (n : ℕ) : (gramA n).det = (n : ℝ) + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [gramA]
    · simp [gramA]; norm_num
    · rw [Matrix.det_succ_row_zero (gramA (n + 2))]
      have h0 : (-1 : ℝ) ^ (0 : ℕ) * gramA (n + 2) 0 0 *
          ((gramA (n + 2)).submatrix Fin.succ (0 : Fin (n + 2)).succAbove).det =
          2 * ((n : ℝ) + 2) := by
        rw [gramA_submatrix_zero (n + 1), ih (n + 1) (by omega)]
        simp [gramA]
        ring
      have h1 : (-1 : ℝ) ^ (1 : ℕ) * gramA (n + 2) 0 1 *
          ((gramA (n + 2)).submatrix Fin.succ (1 : Fin (n + 2)).succAbove).det =
          -((n : ℝ) + 1) := by
        let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
          (gramA (n + 2)).submatrix Fin.succ (1 : Fin (n + 2)).succAbove
        have hBdet : B.det = -((n : ℝ) + 1) := by
          rw [Matrix.det_succ_column_zero B]
          have hB0 : (-1 : ℝ) ^ (0 : ℕ) * B 0 0 *
              (B.submatrix (0 : Fin (n + 1)).succAbove Fin.succ).det = -((n : ℝ) + 1) := by
            have hBsub : B.submatrix (0 : Fin (n + 1)).succAbove Fin.succ = gramA n := by
              ext i j
              simp only [B, gramA, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_zero,
                Fin.succAbove]
              split_ifs <;> simp_all [Fin.ext_iff]
            rw [hBsub, ih n (by omega)]
            have hB00 : B 0 0 = -1 := by simp [B, gramA, Fin.succAbove]
            rw [hB00]
            ring
          have hBr : ∀ r : Fin n, (-1 : ℝ) ^ (r.succ : ℕ) * B r.succ 0 *
              (B.submatrix r.succ.succAbove Fin.succ).det = 0 := by
            intro r
            have hBr0 : B r.succ 0 = 0 := by simp [B, gramA, Fin.succAbove]
            rw [hBr0, mul_zero, zero_mul]
          rw [Fin.sum_univ_succ, Finset.sum_eq_zero (fun r _ => hBr r), add_zero]
          exact hB0
        have hg01 : gramA (n + 2) 0 1 = -1 := by simp [gramA, Fin.ext_iff]
        change (-1 : ℝ) ^ (1 : ℕ) * gramA (n + 2) 0 1 * B.det = -((n : ℝ) + 1)
        rw [hg01, hBdet]
        ring
      have hr : ∀ j : Fin n, (-1 : ℝ) ^ (j.succ.succ : ℕ) * gramA (n + 2) 0 j.succ.succ *
          ((gramA (n + 2)).submatrix Fin.succ j.succ.succ.succAbove).det = 0 := by
        intro j
        have hg : gramA (n + 2) 0 j.succ.succ = 0 := by simp [gramA, Fin.ext_iff]
        rw [hg, mul_zero, zero_mul]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hsum : ∑ j : Fin n, (-1 : ℝ) ^ ((j.succ.succ : Fin (n + 2)) : ℕ) *
          gramA (n + 2) 0 j.succ.succ *
          ((gramA (n + 2)).submatrix Fin.succ j.succ.succ.succAbove).det = 0 :=
        Finset.sum_eq_zero fun j _ => hr j
      calc
        (-1 : ℝ) ^ (0 : ℕ) * gramA (n + 2) 0 0 *
            ((gramA (n + 2)).submatrix Fin.succ (0 : Fin (n + 2)).succAbove).det +
          ((-1 : ℝ) ^ (1 : ℕ) * gramA (n + 2) 0 1 *
            ((gramA (n + 2)).submatrix Fin.succ (1 : Fin (n + 2)).succAbove).det +
          ∑ j : Fin n, (-1 : ℝ) ^ ((j.succ.succ : Fin (n + 2)) : ℕ) * gramA (n + 2) 0 j.succ.succ *
            ((gramA (n + 2)).submatrix Fin.succ j.succ.succ.succAbove).det)
          = 2 * ((n : ℝ) + 2) + (-((n : ℝ) + 1) + 0) := by rw [h0, h1, hsum]
        _ = (↑(n + 2) : ℝ) + 1 := by push_cast; ring

private noncomputable def vecA (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun k : Fin (n + 1) =>
    if k = ⟨i.1, by omega⟩ then 1 else if k = ⟨i.1 + 1, by omega⟩ then -1 else 0

private lemma vecA_mem (n : ℕ) (i : Fin n) : vecA n i ∈ rootA n := by
  refine ⟨fun k => if k = ⟨i.1, by omega⟩ then 1 else if k = ⟨i.1 + 1, by omega⟩ then -1 else 0,
    fun k => by simp [vecA], ?_⟩
  have hne : (⟨i.1, by omega⟩ : Fin (n + 1)) ≠ ⟨i.1 + 1, by omega⟩ := by simp [Fin.ext_iff]
  have h := sum_two_ite ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ hne (1 : ℤ) (-1) (fun _ => 1)
  simpa using h

private lemma inner_vecA (n : ℕ) (i j : Fin n) :
    @inner ℝ _ _ (vecA n i) (vecA n j) = gramA n i j := by
  rw [PiLp.inner_apply]
  have hne : (⟨i.1, by omega⟩ : Fin (n + 1)) ≠ ⟨i.1 + 1, by omega⟩ := by simp [Fin.ext_iff]
  have hpt : ∀ k : Fin (n + 1), inner ℝ ((vecA n i).ofLp k) ((vecA n j).ofLp k) =
      (if k = ⟨i.1, by omega⟩ then (1 : ℝ) else if k = ⟨i.1 + 1, by omega⟩ then -1 else 0) *
      ((vecA n j).ofLp k) := by
    intro k
    simp [vecA, RCLike.inner_apply, mul_comm]
  simp_rw [hpt, sum_two_ite ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ hne (1 : ℝ) (-1)]
  simp only [vecA, PiLp.toLp_apply, gramA, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> simp_all <;> try omega
  · ring

private def matD (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r j =>
    if hj : j.1 + 1 < n then
      if r = j then 1 else if r = ⟨j.1 + 1, hj⟩ then -1 else 0
    else
      if r.1 + 2 = n then 1 else if r.1 + 1 = n then 1 else 0

private lemma det_matD (n : ℕ) (hn : 2 ≤ n) : (matD n).det = 2 := by
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i r => if r ≤ i then 1 else 0
  have hL_tri : L.IsLowerTriangular := fun i r hir => by
    have hlt : i < r := hir
    simp [L, not_le.mpr hlt]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    exact Finset.prod_eq_one fun i _ => by simp [L]
  let U := L * matD n
  have hU_entry : ∀ i j : Fin n, U i j =
      if j.1 + 1 < n then (if i = j then 1 else 0)
      else (if i.1 + 2 = n then 1 else if i.1 + 1 = n then 2 else 0) := by
    intro i j
    simp only [U, Matrix.mul_apply, L, matD, Matrix.of_apply]
    by_cases hj : j.1 + 1 < n
    · simp only [hj, ↓reduceDIte, ↓reduceIte]
      have hne : j ≠ ⟨j.1 + 1, hj⟩ := by simp [Fin.ext_iff]
      have hpt : ∀ r : Fin n,
          (if r ≤ i then (1 : ℝ) else 0) * (if r = j then 1 else if r = ⟨j.1 + 1, hj⟩ then -1 else 0) =
          (if r = j then (1 : ℝ) else if r = ⟨j.1 + 1, hj⟩ then -1 else 0) *
            (if r ≤ i then 1 else 0) := fun r => mul_comm _ _
      simp_rw [hpt, sum_two_ite j ⟨j.1 + 1, hj⟩ hne (1 : ℝ) (-1) (fun r => if r ≤ i then 1 else 0)]
      by_cases hij : i = j
      · subst hij; simp [Fin.le_def]
      · simp only [Fin.ext_iff, Fin.le_def] at hij ⊢
        split_ifs <;> norm_num <;> omega
    · simp only [hj, ↓reduceDIte, ↓reduceIte]
      have hne : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
      have hpt : ∀ r : Fin n,
          (if r ≤ i then (1 : ℝ) else 0) *
            (if r.1 + 2 = n then (1 : ℝ) else if r.1 + 1 = n then 1 else 0) =
          (if r = ⟨n - 2, by omega⟩ then (1 : ℝ) else if r = ⟨n - 1, by omega⟩ then 1 else 0) *
            (if r ≤ i then 1 else 0) := by
        intro r
        rw [mul_comm]
        congr 1
        have h1 : (r.1 + 2 = n) ↔ (r = ⟨n - 2, by omega⟩) := by simp [Fin.ext_iff]; omega
        have h2 : (r.1 + 1 = n) ↔ (r = ⟨n - 1, by omega⟩) := by simp [Fin.ext_iff]; omega
        simp [h1, h2]
      simp_rw [hpt, sum_two_ite ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ hne (1 : ℝ) 1
        (fun r => if r ≤ i then 1 else 0)]
      simp only [Fin.le_def]
      split_ifs <;> norm_num <;> omega
  have hU_tri : U.IsUpperTriangular := by
    intro i j hij
    rw [hU_entry]
    have hij' : j.1 < i.1 := hij
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  have hU_det : U.det = 2 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    have hprod : ∏ i : Fin n, U i i = ∏ i : Fin n, if i.1 + 1 = n then (2 : ℝ) else 1 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hU_entry]
      by_cases hi : i.1 + 1 < n
      · rw [if_pos hi, if_pos rfl, if_neg (by omega)]
      · have hni : i.1 + 1 = n := by omega
        rw [if_neg hi, if_neg (by omega), if_pos hni, if_pos hni]
    rw [hprod, Finset.prod_eq_single ⟨n - 1, by omega⟩]
    · simp; omega
    · intro i _ hi
      have hlt := i.isLt
      rw [if_neg (by intro h; apply hi; exact Fin.ext (by dsimp; omega))]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmul : U.det = L.det * (matD n).det := Matrix.det_mul L (matD n)
  rw [hU_det, hL_det, one_mul] at hmul
  exact hmul.symm

private noncomputable def vecD (n : ℕ) (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun r : Fin n => matD n r j

private lemma vecD_mem (n : ℕ) (hn : 2 ≤ n) (j : Fin n) : vecD n j ∈ rootD n := by
  let x : Fin n → ℤ := fun r =>
    if hj : j.1 + 1 < n then
      if r = j then 1 else if r = ⟨j.1 + 1, hj⟩ then -1 else 0
    else
      if r = ⟨n - 2, by omega⟩ then 1 else if r = ⟨n - 1, by omega⟩ then 1 else 0
  refine ⟨x, fun r => ?_, ?_⟩
  · simp only [vecD, matD, Matrix.of_apply, PiLp.toLp_apply, x]
    by_cases hj : j.1 + 1 < n
    · simp only [hj, ↓reduceDIte]
      split_ifs <;> simp
    · simp only [hj, ↓reduceDIte]
      have h1 : (r.1 + 2 = n) ↔ (r = ⟨n - 2, by omega⟩) := by simp [Fin.ext_iff]; omega
      have h2 : (r.1 + 1 = n) ↔ (r = ⟨n - 1, by omega⟩) := by simp [Fin.ext_iff]; omega
      simp only [h1, h2]
      split_ifs <;> simp
  · by_cases hj : j.1 + 1 < n
    · have hx : ∀ r : Fin n, x r =
          (if r = j then (1 : ℤ) else if r = ⟨j.1 + 1, hj⟩ then -1 else 0) * 1 := by
        intro r; simp [x, hj]
      have hne : j ≠ ⟨j.1 + 1, hj⟩ := by simp [Fin.ext_iff]
      simp_rw [hx, sum_two_ite j ⟨j.1 + 1, hj⟩ hne (1 : ℤ) (-1) (fun _ => 1)]
      simp
    · have hx : ∀ r : Fin n, x r =
          (if r = ⟨n - 2, by omega⟩ then (1 : ℤ) else if r = ⟨n - 1, by omega⟩ then 1 else 0) * 1 := by
        intro r; simp [x, hj]
      have hne : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
      simp_rw [hx, sum_two_ite ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ hne (1 : ℤ) 1 (fun _ => 1)]
      exact ⟨1, by ring⟩

private lemma span_vecD_eq_rootD (n : ℕ) (hn : 2 ≤ n) :
    Submodule.span ℤ (Set.range (vecD n)) = rootD n := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact vecD_mem n hn j
  · rintro v ⟨x, hx, heven⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    rcases heven with ⟨s, hs⟩
    let pref : Fin n → ℤ := fun j => ∑ r ∈ Finset.univ.filter (fun r : Fin n => r ≤ j), x r
    let c : Fin n → ℤ := fun j =>
      if j.1 + 2 < n then pref j else if j.1 + 2 = n then pref j - s else s
    refine ⟨c, ?_⟩
    ext r
    have hsum_coord : (∑ j : Fin n, c j • vecD n j).ofLp r =
        ∑ j : Fin n, (c j : ℝ) * matD n r j := by
      simp [vecD, Finset.sum_apply]
    rw [hsum_coord, hx r]
    let d_z : Fin n → ℤ := fun j =>
      if hj : j.1 + 1 < n then
        if r = j then 1 else if r = ⟨j.1 + 1, hj⟩ then -1 else 0
      else
        if r.1 + 2 = n then 1 else if r.1 + 1 = n then 1 else 0
    have hmat_z : ∀ j : Fin n, (c j : ℝ) * matD n r j = ((c j * d_z j : ℤ) : ℝ) := by
      intro j
      simp only [matD, Matrix.of_apply, d_z]
      by_cases hj : j.1 + 1 < n <;> simp [hj]
    simp_rw [hmat_z]
    norm_cast
    have hterm : ∀ j : Fin n, c j * d_z j =
        (if j = r ∧ j.1 + 1 < n then c j else 0) -
          (if hj : j.1 + 1 < n then if (⟨j.1 + 1, hj⟩ : Fin n) = r then c j else 0 else 0) +
          (if j = ⟨n - 1, by omega⟩ ∧ (r.1 + 2 = n ∨ r.1 + 1 = n) then c j else 0) := by
      intro j
      simp only [d_z]
      by_cases hj : j.1 + 1 < n
      · have hjn : j ≠ ⟨n - 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [dif_pos hj, dif_pos hj]
        by_cases h1 : r = j
        · have h2 : r ≠ ⟨j.1 + 1, hj⟩ := by
            intro h; have := congrArg Fin.val (h1.symm.trans h); simp at this
          rw [if_pos h1, if_pos ⟨h1.symm, hj⟩, if_neg h2.symm, if_neg (fun h => hjn h.1)]; ring
        · by_cases h2 : r = ⟨j.1 + 1, hj⟩
          · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 h.1.symm), if_pos h2.symm,
              if_neg (fun h => hjn h.1)]; ring
          · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 h.1.symm), if_neg (fun h => h2 h.symm),
              if_neg (fun h => hjn h.1)]; ring
      · have hjlt := j.isLt
        have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [dif_neg hj, dif_neg hj]
        by_cases hr2 : r.1 + 2 = n
        · rw [if_pos hr2, if_neg (fun h => hj h.2), if_pos ⟨hjeq, Or.inl hr2⟩]; ring
        · by_cases hr1 : r.1 + 1 = n
          · rw [if_neg hr2, if_pos hr1, if_neg (fun h => hj h.2), if_pos ⟨hjeq, Or.inr hr1⟩]; ring
          · rw [if_neg hr2, if_neg hr1, if_neg (fun h => hj h.2),
              if_neg (fun h => by rcases h.2 with h' | h' <;> contradiction)]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hS1 : (∑ j : Fin n, if j = r ∧ j.1 + 1 < n then c j else 0) =
        if r.1 + 1 < n then c r else 0 := by
      by_cases h : r.1 + 1 < n
      · rw [if_pos h, Finset.sum_eq_single r]
        · simp [h]
        · intro j _ hj; simp [hj]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · rw [if_neg h, Finset.sum_eq_zero]
        intro j _; by_cases hjr : j = r <;> simp [hjr, h]
    have hS2 : (∑ j : Fin n, if hj : j.1 + 1 < n then
          if (⟨j.1 + 1, hj⟩ : Fin n) = r then c j else 0 else 0) =
        if 0 < r.1 then c ⟨r.1 - 1, by omega⟩ else 0 := by
      by_cases h : 0 < r.1
      · rw [if_pos h, Finset.sum_eq_single ⟨r.1 - 1, by omega⟩]
        · simp only [show r.1 - 1 + 1 < n by omega, ↓reduceDIte, Fin.ext_iff]
          rw [if_pos (by omega)]
        · intro j _ hj
          by_cases hj1 : j.1 + 1 < n
          · rw [dif_pos hj1, if_neg]
            intro hcontra; apply hj; exact Fin.ext (by
              dsimp; have hjlt := j.isLt
              have := congrArg Fin.val hcontra; simp at this; omega)
          · rw [dif_neg hj1]
        · intro hr; exact absurd (Finset.mem_univ _) hr
      · rw [if_neg h, Finset.sum_eq_zero]
        intro j _
        by_cases hj1 : j.1 + 1 < n
        · rw [dif_pos hj1, if_neg]
          intro hcontra
          have := congrArg Fin.val hcontra
          simp at this
          omega
        · rw [dif_neg hj1]
    have hS3 : (∑ j : Fin n, if j = ⟨n - 1, by omega⟩ ∧ (r.1 + 2 = n ∨ r.1 + 1 = n) then c j else 0) =
        if r.1 + 2 = n ∨ r.1 + 1 = n then c ⟨n - 1, by omega⟩ else 0 := by
      by_cases h : r.1 + 2 = n ∨ r.1 + 1 = n
      · rw [if_pos h, Finset.sum_eq_single ⟨n - 1, by omega⟩]
        · simp [h]
        · intro j _ hj; simp [hj]
        · intro hr; exact absurd (Finset.mem_univ _) hr
      · rw [if_neg h, Finset.sum_eq_zero]
        intro j _; simp [h]
    rw [hS1, hS2, hS3]
    have hpref : ∀ a b : Fin n, a.1 + 1 = b.1 → pref b - pref a = x b := by
      intro a b hab
      have hsub : (Finset.univ.filter fun u : Fin n => u ≤ b) =
          insert b (Finset.univ.filter fun u : Fin n => u ≤ a) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def]
        omega
      have hnot : b ∉ Finset.univ.filter (fun u : Fin n => u ≤ a) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      change (∑ u ∈ Finset.univ.filter (fun u : Fin n => u ≤ b), x u) -
          (∑ u ∈ Finset.univ.filter (fun u : Fin n => u ≤ a), x u) = x b
      rw [hsub, Finset.sum_insert hnot]
      ring
    have h_all : pref ⟨n - 2, by omega⟩ + x ⟨n - 1, by omega⟩ = s + s := by
      have huniv : (Finset.univ : Finset (Fin n)) =
          insert (⟨n - 1, by omega⟩ : Fin n)
            (Finset.univ.filter fun u : Fin n => u ≤ (⟨n - 2, by omega⟩ : Fin n)) := by
        ext u
        rw [Finset.mem_insert, Finset.mem_filter]
        refine ⟨fun _ => ?_, fun _ => Finset.mem_univ u⟩
        rcases eq_or_ne u.1 (n - 1) with h1 | h1
        · exact Or.inl (Fin.ext (by dsimp; exact h1))
        · exact Or.inr ⟨Finset.mem_univ u, Nat.le_sub_of_add_le (by have := u.isLt; omega)⟩
      have hnot : (⟨n - 1, by omega⟩ : Fin n) ∉
          Finset.univ.filter (fun u : Fin n => u ≤ (⟨n - 2, by omega⟩ : Fin n)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      have hs' := hs
      rw [huniv, Finset.sum_insert hnot] at hs'
      change (∑ u ∈ Finset.univ.filter (fun u : Fin n => u ≤ (⟨n - 2, by omega⟩ : Fin n)), x u) +
          x ⟨n - 1, by omega⟩ = s + s
      linarith
    have hr_cases : r.1 = 0 ∨ (1 ≤ r.1 ∧ r.1 + 2 < n) ∨ (1 ≤ r.1 ∧ r.1 + 2 = n) ∨
        r.1 + 1 = n := by omega
    rcases hr_cases with hr0 | ⟨hr1, hr2⟩ | ⟨hr1, hrn2⟩ | hrn1
    · have hreq : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hreq]
      rw [if_pos (by dsimp; omega), if_neg (by dsimp; omega), sub_zero]
      have hf0 : pref ⟨0, by omega⟩ = x ⟨0, by omega⟩ := by
        have hf : (Finset.univ.filter fun u : Fin n => u ≤ (⟨0, by omega⟩ : Fin n)) =
            {⟨0, by omega⟩} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, Fin.le_def]
          omega
        simp [pref, hf]
      by_cases hn2 : n = 2
      · subst hn2
        rw [if_pos (Or.inl (by simp))]
        have hc0 : c ⟨0, by omega⟩ = pref ⟨0, by omega⟩ - s := by
          dsimp only [c]; rw [if_neg (by simp), if_pos (by simp)]
        have hc1 : c ⟨1, by omega⟩ = s := by
          dsimp only [c]; rw [if_neg (by simp), if_neg (by simp)]
        rw [hc0, hc1, hf0]; ring
      · rw [if_neg (by dsimp; omega), add_zero]
        have hc0 : c ⟨0, by omega⟩ = pref ⟨0, by omega⟩ := by
          dsimp only [c]; rw [if_pos (by dsimp; omega)]
        rw [hc0, hf0]
    · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), add_zero]
      have hcr : c r = pref r := by dsimp only [c]; rw [if_pos hr2]
      have hcp : c ⟨r.1 - 1, by omega⟩ = pref ⟨r.1 - 1, by omega⟩ := by
        dsimp only [c]; rw [if_pos (by omega)]
      rw [hcr, hcp]
      exact hpref ⟨r.1 - 1, by omega⟩ r (by (try dsimp); omega)
    · rw [if_pos (by omega), if_pos (by omega), if_pos (Or.inl hrn2)]
      have hcr : c r = pref r - s := by dsimp only [c]; rw [if_neg (by omega), if_pos hrn2]
      have hcp : c ⟨r.1 - 1, by omega⟩ = pref ⟨r.1 - 1, by omega⟩ := by
        dsimp only [c]; rw [if_pos (by omega)]
      have hclast : c ⟨n - 1, by omega⟩ = s := by
        dsimp only [c]; rw [if_neg (by omega), if_neg (by omega)]
      rw [hcr, hcp, hclast]
      have hp := hpref ⟨r.1 - 1, by omega⟩ r (by (try dsimp); omega)
      linarith
    · rw [if_neg (by omega), if_pos (by omega), if_pos (Or.inr hrn1)]
      have hcp : c ⟨r.1 - 1, by omega⟩ = pref ⟨r.1 - 1, by omega⟩ - s := by
        dsimp only [c]; rw [if_neg (by omega), if_pos (by omega)]
      have hclast : c ⟨n - 1, by omega⟩ = s := by
        dsimp only [c]; rw [if_neg (by omega), if_neg (by omega)]
      have hrx : x r = x ⟨n - 1, by omega⟩ := congrArg x (Fin.ext (by (try dsimp); omega))
      have hprev : (⟨r.1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ :=
        Fin.ext (by (try dsimp); omega)
      rw [hcp, hclast, hprev, hrx]
      linarith

private lemma isSquare_of_mul_sq_eq_sq {m y z : ℕ} (hy : y ≠ 0) (h : m * y ^ 2 = z ^ 2) :
    IsSquare m := by
  by_cases hm : m = 0
  · subst hm; exact ⟨0, by simp⟩
  have hz : z ≠ 0 := by
    intro hz0
    rw [hz0, zero_pow (by decide)] at h
    exact absurd (mul_eq_zero.mp h) (by simp [hm, hy])
  have hfac : m.factorization + 2 • y.factorization = 2 • z.factorization := by
    have h1 := congrArg Nat.factorization h
    rw [Nat.factorization_mul hm (pow_ne_zero 2 hy), Nat.factorization_pow,
      Nat.factorization_pow] at h1
    exact h1
  refine ⟨m.factorization.prod fun p e => p ^ (e / 2), ?_⟩
  have heven : ∀ p, Even (m.factorization p) := by
    intro p
    have h1 := congrArg (fun f : ℕ →₀ ℕ => f p) hfac
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    exact ⟨z.factorization p - y.factorization p, by omega⟩
  rw [← sq]
  have hprod : (m.factorization.prod fun p e => p ^ (e / 2)) ^ 2 =
      ∏ p ∈ m.factorization.support, (p ^ (m.factorization p / 2)) ^ 2 := by
    simp [Finsupp.prod, Finset.prod_pow]
  rw [hprod]
  have hpow : ∀ p ∈ m.factorization.support, (p ^ (m.factorization p / 2)) ^ 2 =
      p ^ m.factorization p := by
    intro p _
    rw [← pow_mul]
    congr 1
    rcases heven p with ⟨k, hk⟩
    omega
  rw [Finset.prod_congr rfl hpow]
  exact (Nat.prod_factorization_pow_eq_self hm).symm

private noncomputable def scaledLattice (n k m : ℕ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range fun j : Fin n => (1 / ((m : ℝ) * ((k : ℝ) + 1))) • vecD n j)

private lemma scaledLattice_fullRank (n k m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    IsFullRankLattice n (scaledLattice n k m) := by
  let s : ℝ := 1 / ((m : ℝ) * ((k : ℝ) + 1))
  have hs : s ≠ 0 := by positivity
  let A : Matrix (Fin n) (Fin n) ℝ := s • matD n
  have hAdet : A.det = s ^ n * 2 := by
    rw [Matrix.det_smul, det_matD n hn, Fintype.card_fin]
  have hunit : IsUnit A.det := by
    rw [hAdet]
    exact IsUnit.mk0 _ (mul_ne_zero (pow_ne_zero n hs) (by norm_num))
  let e0 := PiLp.basisFun 2 ℝ (Fin n)
  let b := e0.map (Matrix.toLinearEquiv e0 A hunit)
  refine ⟨b, ?_⟩
  have hb : ∀ j : Fin n, b j = s • vecD n j := by
    intro j
    ext r
    simp only [b, Module.Basis.map_apply, Matrix.toLinearEquiv_apply, Matrix.toLin_apply,
      e0, PiLp.basisFun_apply]
    simp [A, vecD, Matrix.mulVec, dotProduct, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hir; simp [hir]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  simp only [scaledLattice]
  congr 1
  ext v
  simp only [Set.mem_range]
  dsimp only [s] at hb
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨j, hb j⟩
  · rintro ⟨j, rfl⟩; exact ⟨j, (hb j).symm⟩

private lemma rootD_le_scaledLattice (n k m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    rootD n ≤ scaledLattice n k m := by
  rw [← span_vecD_eq_rootD n hn, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have hmem : (1 / ((m : ℝ) * ((k : ℝ) + 1))) • vecD n j ∈ scaledLattice n k m :=
    Submodule.subset_span ⟨j, rfl⟩
  have hsmul := (scaledLattice n k m).smul_mem ((m * (k + 1) : ℕ) : ℤ) hmem
  have heq : (((m * (k + 1) : ℕ) : ℤ) • ((1 / ((m : ℝ) * ((k : ℝ) + 1))) • vecD n j)) =
      vecD n j := by
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hne : (m : ℝ) * ((k : ℝ) + 1) ≠ 0 := by positivity
    have h1 : (((m * (k + 1) : ℕ) : ℤ) : ℝ) * (1 / ((m : ℝ) * ((k : ℝ) + 1))) = 1 := by
      push_cast; field_simp [hne]
    rw [h1, one_smul]
  rwa [heq] at hsmul

private noncomputable def alpha (n k : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  if i.1 + 1 < n then vecD n i
  else WithLp.toLp 2 fun r : Fin n =>
    if r.1 + 1 < n then 1 / ((k : ℝ) + 1) else ((k : ℝ) + 2) / ((k : ℝ) + 1)

private lemma alpha_mem_scaledLattice (n k m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hsq : n + 1 = k * k) (i : Fin n) :
    alpha n k i ∈ scaledLattice n k m := by
  by_cases hi : i.1 + 1 < n
  · simp only [alpha, hi, ↓reduceIte]
    exact rootD_le_scaledLattice n k m hn hm (vecD_mem n hn i)
  · have h_scaled_mem : (((k : ℝ) + 1) • alpha n k i) ∈ rootD n := by
      refine ⟨fun r => if r.1 + 1 < n then 1 else (k : ℤ) + 2, fun r => ?_, ?_⟩
      · simp only [alpha, hi, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        split_ifs <;> field_simp [hk1] <;> push_cast <;> ring
      · have hsum : (∑ r : Fin n, (if r.1 + 1 < n then (1 : ℤ) else (k : ℤ) + 2)) =
            ((k : ℤ) + 2) + ∑ r ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n), (1 : ℤ) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))]
          simp only [show ¬((⟨n - 1, by omega⟩ : Fin n).1 + 1 < n) by simp; omega, ↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrn : r ≠ ⟨n - 1, by omega⟩ := Finset.ne_of_mem_erase hr
          rw [if_pos (by
            have hrl := r.isLt
            by_contra hcontra
            apply hrn
            exact Fin.ext (by dsimp; omega))]
        rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have h_eq : ((k : ℤ) + 2) + ((n - 1 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
          zify [show 1 ≤ n by omega]
          have hsqz : (n : ℤ) + 1 = (k : ℤ) * (k : ℤ) := by exact_mod_cast hsq
          linarith
        rw [h_eq]
        rcases Int.even_or_odd (k : ℤ) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (k + 1), by rw [ht]; ring⟩
        · exact ⟨k * (t + 1), by rw [ht]; ring⟩
    rw [← span_vecD_eq_rootD n hn, Submodule.mem_span_range_iff_exists_fun] at h_scaled_mem
    rcases h_scaled_mem with ⟨c, hc⟩
    have h_eq : alpha n k i = ∑ j : Fin n, ((m : ℤ) * c j) •
        ((1 / ((m : ℝ) * ((k : ℝ) + 1))) • vecD n j) := by
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hm1 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc
        alpha n k i = (1 / ((k : ℝ) + 1)) • (((k : ℝ) + 1) • alpha n k i) := by
            rw [smul_smul, one_div_mul_cancel hk1, one_smul]
        _ = (1 / ((k : ℝ) + 1)) • (∑ j : Fin n, c j • vecD n j) := by rw [hc]
        _ = ∑ j : Fin n, (1 / ((k : ℝ) + 1)) • (c j • vecD n j) := Finset.smul_sum
        _ = ∑ j : Fin n, ((m : ℤ) * c j) •
              ((1 / ((m : ℝ) * ((k : ℝ) + 1))) • vecD n j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, smul_smul]
            congr 1
            push_cast
            field_simp [hk1, hm1]
    rw [h_eq]
    exact Submodule.sum_mem _ fun j _ =>
      (scaledLattice n k m).smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma inner_alpha_lt (n : ℕ) (i : Fin n) (hi : i.1 + 1 < n) (w : EuclideanSpace ℝ (Fin n)) :
    @inner ℝ _ _ (vecD n i) w = w.ofLp i - w.ofLp ⟨i.1 + 1, hi⟩ := by
  rw [PiLp.inner_apply]
  have hne : i ≠ ⟨i.1 + 1, hi⟩ := by simp [Fin.ext_iff]
  have hpt : ∀ r : Fin n, inner ℝ ((vecD n i).ofLp r) (w.ofLp r) =
      (if r = i then (1 : ℝ) else if r = ⟨i.1 + 1, hi⟩ then -1 else 0) * w.ofLp r := by
    intro r
    simp [vecD, matD, hi, RCLike.inner_apply, mul_comm]
  simp_rw [hpt, sum_two_ite i ⟨i.1 + 1, hi⟩ hne (1 : ℝ) (-1)]
  ring

private lemma inner_alpha (n k : ℕ) (hn : 2 ≤ n) (hsq : n + 1 = k * k) (i j : Fin n) :
    @inner ℝ _ _ (alpha n k i) (alpha n k j) = gramA n i j := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hsq_r : (n : ℝ) + 1 = (k : ℝ) * (k : ℝ) := by exact_mod_cast hsq
  by_cases hi : i.1 + 1 < n <;> by_cases hj : j.1 + 1 < n
  · simp only [alpha, hi, hj, ↓reduceIte]
    rw [inner_alpha_lt n i hi]
    simp only [vecD, matD, Matrix.of_apply, PiLp.toLp_apply, hj, ↓reduceDIte,
      gramA, Fin.ext_iff]
    split_ifs <;> simp_all <;> try omega
    · ring
  · simp only [alpha, hi, hj, ↓reduceIte]
    rw [inner_alpha_lt n i hi]
    simp only [gramA, Matrix.of_apply, Fin.ext_iff]
    have hj_val : j.1 = n - 1 := by omega
    by_cases h2 : i.1 + 1 = n - 1
    · have hne : i.1 ≠ j.1 := by omega
      have hij_rel : i.1 + 1 = j.1 := by omega
      have hnj : ¬(j.1 + 1 < n) := hj
      simp [hnj, hne, hij_rel]
      field_simp [hk1]; ring
    · have hb : i.1 + 1 + 1 < n := by omega
      have hne : i.1 ≠ j.1 := by omega
      have hne1 : ¬ i.1 + 1 = j.1 := by omega
      have hne2 : ¬ j.1 + 1 = i.1 := by omega
      simp [hi, hb, hne, hne1, hne2]
  · simp only [alpha, hi, hj, ↓reduceIte]
    rw [real_inner_comm, inner_alpha_lt n j hj]
    simp only [gramA, Matrix.of_apply, Fin.ext_iff]
    have hi_val : i.1 = n - 1 := by omega
    by_cases h2 : j.1 + 1 = n - 1
    · have hne : i.1 ≠ j.1 := by omega
      have hji_rel : j.1 + 1 = i.1 := by omega
      have hne1 : ¬ i.1 + 1 = j.1 := by omega
      have hni : ¬(i.1 + 1 < n) := hi
      simp [hni, hne, hne1, hji_rel]
      field_simp [hk1]; ring
    · have hb : j.1 + 1 + 1 < n := by omega
      have hne : i.1 ≠ j.1 := by omega
      have hne1 : ¬ i.1 + 1 = j.1 := by omega
      have hne2 : ¬ j.1 + 1 = i.1 := by omega
      simp [hj, hb, hne, hne1, hne2]
  · have hij : i = j := Fin.ext (by omega)
    subst hij
    simp only [alpha, hi, ↓reduceIte, PiLp.inner_apply]
    have hpt : ∀ r : Fin n,
        inner ℝ ((WithLp.toLp 2 fun r : Fin n =>
          if r.1 + 1 < n then 1 / ((k : ℝ) + 1) else ((k : ℝ) + 2) / ((k : ℝ) + 1)).ofLp r)
          ((WithLp.toLp 2 fun r : Fin n =>
          if r.1 + 1 < n then 1 / ((k : ℝ) + 1) else ((k : ℝ) + 2) / ((k : ℝ) + 1)).ofLp r) =
        if r = ⟨n - 1, by omega⟩ then (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ 2
        else (1 / ((k : ℝ) + 1)) ^ 2 := by
      intro r
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      by_cases hr : r = ⟨n - 1, by omega⟩
      · rw [if_pos hr, if_neg (by rw [hr]; dsimp; omega)]
      · rw [if_neg hr, if_pos (by have hrl := r.isLt; by_contra h; apply hr; exact Fin.ext (by dsimp; omega))]
    simp_rw [hpt]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)),
      if_pos rfl]
    have hrest : ∑ r ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n),
        (if r = (⟨n - 1, by omega⟩ : Fin n) then (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ 2
        else (1 / ((k : ℝ) + 1)) ^ 2) =
        ((n - 1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)) ^ 2 := by
      rw [Finset.sum_congr rfl fun r hr => if_neg (Finset.ne_of_mem_erase hr),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hrest, Nat.cast_sub (by omega)]
    simp only [Nat.cast_one, gramA, Matrix.of_apply, ↓reduceIte]
    field_simp [hk1]
    nlinarith [hsq_r]

private noncomputable def coordA {n : ℕ} (u : rootA n) (i : Fin n) : ℤ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) => r.1 ≤ i.1), (Classical.choose u.2) r

private lemma coordA_spec {n : ℕ} (u : rootA n) :
    (∀ r : Fin (n + 1), (u : EuclideanSpace ℝ (Fin (n + 1))).ofLp r = (Classical.choose u.2) r) ∧
      ∑ r : Fin (n + 1), (Classical.choose u.2) r = 0 :=
  Classical.choose_spec u.2

private lemma coordA_add {n : ℕ} (u v : rootA n) (i : Fin n) :
    coordA (u + v) i = coordA u i + coordA v i := by
  simp only [coordA, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 := (coordA_spec (u + v)).1 r
  have h2 := (coordA_spec u).1 r
  have h3 := (coordA_spec v).1 r
  change ((u : EuclideanSpace ℝ (Fin (n + 1))) + (v : EuclideanSpace ℝ (Fin (n + 1)))).ofLp r = _ at h1
  rw [PiLp.add_apply, h2, h3] at h1
  exact Int.cast_injective (by push_cast; exact h1.symm)

private lemma sum_coordA_vecA {n : ℕ} (u : rootA n) :
    ∑ i : Fin n, coordA u i • vecA n i = (u : EuclideanSpace ℝ (Fin (n + 1))) := by
  ext r
  have hsum_coord : (∑ i : Fin n, coordA u i • vecA n i).ofLp r =
      ∑ i : Fin n, (coordA u i : ℝ) * (vecA n i).ofLp r := by
    simp [Finset.sum_apply]
  rw [hsum_coord, (coordA_spec u).1 r]
  have hxsum : ∑ q : Fin (n + 1), (Classical.choose u.2) q = 0 := (coordA_spec u).2
  have hpt : ∀ i : Fin n, (coordA u i : ℝ) * (vecA n i).ofLp r =
      ((coordA u i * (if r.1 = i.1 then (1 : ℤ) else if r.1 = i.1 + 1 then -1 else 0) : ℤ) : ℝ) := by
    intro i
    have hvec : (vecA n i).ofLp r =
        if r.1 = i.1 then (1 : ℝ) else if r.1 = i.1 + 1 then -1 else 0 := by
      simp only [vecA, PiLp.toLp_apply, Fin.ext_iff]
    rw [hvec]
    split_ifs <;> push_cast <;> ring
  simp_rw [hpt]
  rw [← Int.cast_sum]
  congr 1
  have hterm : ∀ i : Fin n,
      coordA u i * (if r.1 = i.1 then (1 : ℤ) else if r.1 = i.1 + 1 then -1 else 0) =
      (if i.1 = r.1 then coordA u i else 0) - (if i.1 + 1 = r.1 then coordA u i else 0) := by
    intro i
    by_cases h1 : r.1 = i.1 <;> by_cases h2 : r.1 = i.1 + 1 <;> (simp [h1, h2]; try omega)
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib]
  have hS1 : (∑ i : Fin n, if i.1 = r.1 then coordA u i else 0) =
      if hr : r.1 < n then coordA u ⟨r.1, hr⟩ else 0 := by
    by_cases hr : r.1 < n
    · rw [dif_pos hr, Finset.sum_eq_single ⟨r.1, hr⟩]
      · simp
      · intro i _ hi; rw [if_neg]; intro h; apply hi; exact Fin.ext h
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hr, Finset.sum_eq_zero]
      intro i _; rw [if_neg]; omega
  have hS2 : (∑ i : Fin n, if i.1 + 1 = r.1 then coordA u i else 0) =
      if hr : 0 < r.1 then coordA u ⟨r.1 - 1, by omega⟩ else 0 := by
    by_cases hr : 0 < r.1
    · rw [dif_pos hr, Finset.sum_eq_single ⟨r.1 - 1, by omega⟩]
      · simp; omega
      · intro i _ hi; rw [if_neg]; intro h; apply hi; exact Fin.ext (by dsimp; omega)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hr, Finset.sum_eq_zero]
      intro i _; rw [if_neg]; omega
  rw [hS1, hS2]
  by_cases hr0 : r.1 = 0
  · have hreq : r = ⟨0, Nat.succ_pos n⟩ := Fin.ext hr0
    subst hreq
    by_cases hn0 : n = 0
    · subst hn0; simp at hxsum; exact hxsum.symm
    · simp only [Nat.pos_of_ne_zero hn0, ↓reduceDIte, lt_self_iff_false, sub_zero, coordA]
      have hf : (Finset.univ.filter fun q : Fin (n + 1) => q.1 ≤ 0) = {⟨0, Nat.succ_pos n⟩} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hf, Finset.sum_singleton]
  · by_cases hrn : r.1 < n
    · have hrpos : 0 < r.1 := Nat.pos_of_ne_zero hr0
      rw [dif_pos hrn, dif_pos hrpos]
      simp only [coordA]
      have hsub : (Finset.univ.filter fun q : Fin (n + 1) => q.1 ≤ r.1) =
          insert r (Finset.univ.filter fun q : Fin (n + 1) => q.1 ≤ r.1 - 1) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hsub, Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)]
      ring
    · have hreq : r = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
      have hrpos : 0 < r.1 := by omega
      rw [dif_neg hrn, dif_pos hrpos, zero_sub]
      simp only [coordA]
      rw [← Finset.add_sum_erase Finset.univ (Classical.choose u.2)
        (Finset.mem_univ (⟨n, by omega⟩ : Fin (n + 1)))] at hxsum
      have hr_eq : r.1 = n := by have := r.isLt; omega
      have herase : Finset.univ.erase (⟨n, by omega⟩ : Fin (n + 1)) =
          Finset.univ.filter fun q : Fin (n + 1) => q.1 ≤ r.1 - 1 := by
        ext q
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
          ne_eq, Fin.ext_iff]
        have hq := q.isLt
        omega
      rw [herase] at hxsum
      rw [hreq] at hxsum ⊢
      linarith

private lemma alpha_embed_rootA (n k m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) (hsq : n + 1 = k * k) :
    ContainsIsometric (rootA n) (scaledLattice n k m) := by
  have hmem : ∀ i : Fin n, alpha n k i ∈ scaledLattice n k m :=
    fun i => alpha_mem_scaledLattice n k m hn hm hsq i
  let φ : rootA n →+ scaledLattice n k m :=
    { toFun := fun u => ∑ i : Fin n, coordA u i • ⟨alpha n k i, hmem i⟩
      map_zero' := by
        ext r
        simp only [ZeroMemClass.coe_zero]
        have hz : ∀ i : Fin n, coordA (0 : rootA n) i = 0 := by
          intro i
          simp only [coordA]
          refine Finset.sum_eq_zero fun q _ => ?_
          have hq := (coordA_spec (0 : rootA n)).1 q
          simp only [ZeroMemClass.coe_zero, PiLp.zero_apply] at hq
          exact_mod_cast hq.symm
        simp [hz]
      map_add' := fun u v => by
        ext r
        have hsum_add : (↑(∑ i : Fin n, coordA (u + v) i •
            (⟨alpha n k i, hmem i⟩ : scaledLattice n k m)) : EuclideanSpace ℝ (Fin n)) =
            ↑(∑ i : Fin n, (coordA u i • (⟨alpha n k i, hmem i⟩ : scaledLattice n k m) +
              coordA v i • (⟨alpha n k i, hmem i⟩ : scaledLattice n k m))) := by
          simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_add, SetLike.val_smul]
          simp only [← Int.cast_smul_eq_zsmul ℝ]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [coordA_add]
          push_cast
          rw [add_smul]
        rw [Finset.sum_add_distrib] at hsum_add
        simpa [Submodule.coe_add] using congrArg (fun w : EuclideanSpace ℝ (Fin n) => w.ofLp r)
          hsum_add }
  refine ⟨φ, fun u v => ?_⟩
  have h1 : (φ u : EuclideanSpace ℝ (Fin n)) = ∑ i : Fin n, (coordA u i : ℝ) • alpha n k i := by
    simp [φ, ← Int.cast_smul_eq_zsmul ℝ]
  have h2 : (φ v : EuclideanSpace ℝ (Fin n)) = ∑ j : Fin n, (coordA v j : ℝ) • alpha n k j := by
    simp [φ, ← Int.cast_smul_eq_zsmul ℝ]
  have hu : (u : EuclideanSpace ℝ (Fin (n + 1))) = ∑ i : Fin n, (coordA u i : ℝ) • vecA n i := by
    rw [← sum_coordA_vecA u]
    simp [← Int.cast_smul_eq_zsmul ℝ]
  have hv : (v : EuclideanSpace ℝ (Fin (n + 1))) = ∑ j : Fin n, (coordA v j : ℝ) • vecA n j := by
    rw [← sum_coordA_vecA v]
    simp [← Int.cast_smul_eq_zsmul ℝ]
  rw [h1, h2, hu, hv, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  rw [inner_alpha n k hn hsq i j, inner_vecA n i j]

private lemma scaledLattice_injective (n k : ℕ) (hn : 2 ≤ n) :
    Function.Injective (fun m : ℕ => scaledLattice n k (m + 1)) := by
  intro m1 m2 heq
  have h_le : ∀ a b : ℕ, scaledLattice n k (a + 1) = scaledLattice n k (b + 1) → b ≤ a := by
    intro a b hab
    have hv : (1 / (((b + 1 : ℕ) : ℝ) * ((k : ℝ) + 1))) • vecD n ⟨0, by omega⟩ ∈
        scaledLattice n k (a + 1) := by
      rw [hab]
      exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
    rw [scaledLattice, Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨c, hc⟩
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w.ofLp ⟨0, by omega⟩) hc
    have hsum : (∑ j : Fin n, c j • (1 / (((a + 1 : ℕ) : ℝ) * ((k : ℝ) + 1))) • vecD n j).ofLp
        ⟨0, by omega⟩ =
        ∑ j : Fin n, (c j : ℝ) * (1 / (((a + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) *
          (vecD n j).ofLp ⟨0, by omega⟩) := by
      simp [Finset.sum_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum] at h0
    have hd0 : ((1 / (((b + 1 : ℕ) : ℝ) * ((k : ℝ) + 1))) • vecD n ⟨0, by omega⟩).ofLp
        ⟨0, by omega⟩ = 1 / (((b + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) := by
      have h01 : (0 : ℕ) + 1 < n := by omega
      simp [vecD, matD, h01]
    rw [hd0] at h0
    have hint_j : ∀ j : Fin n, ∃ z : ℤ, (vecD n j).ofLp ⟨0, by omega⟩ = (z : ℝ) := by
      intro j
      rcases vecD_mem n hn j with ⟨x, hx, _⟩
      exact ⟨x ⟨0, by omega⟩, hx ⟨0, by omega⟩⟩
    choose z hz using hint_j
    let Z : ℤ := ∑ j : Fin n, c j * z j
    have hZ : (∑ j : Fin n, (c j : ℝ) * (1 / (((a + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) *
        (vecD n j).ofLp ⟨0, by omega⟩)) =
        (Z : ℝ) / (((a + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) := by
      simp only [Z, hz]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hZ] at h0
    have ha1 : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) := by positivity
    have hb1 : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) := by positivity
    have hmul2 : (Z : ℝ) * ((b + 1 : ℕ) : ℝ) = ((a + 1 : ℕ) : ℝ) := by
      field_simp [ha1.ne', hb1.ne'] at h0
      exact h0
    have hmulZ : Z * ((b + 1 : ℕ) : ℤ) = ((a + 1 : ℕ) : ℤ) := by exact_mod_cast hmul2
    have hZ_pos : 0 < Z := by
      by_contra hle0
      have : Z * ((b + 1 : ℕ) : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
    have hle : ((b + 1 : ℕ) : ℤ) ≤ ((a + 1 : ℕ) : ℤ) := by
      have h1 := le_mul_of_one_le_left (by omega : (0 : ℤ) ≤ ((b + 1 : ℕ) : ℤ)) (by omega : (1 : ℤ) ≤ Z)
      rwa [hmulZ] at h1
    omega
  exact le_antisymm (h_le m2 m1 heq.symm) (h_le m1 m2 heq)

private lemma inner_vecD_eq_gramD (n : ℕ) (i j : Fin n) :
    @inner ℝ _ _ (vecD n i) (vecD n j) = ((matD n).transpose * matD n) i j := by
  rw [PiLp.inner_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [vecD, Matrix.transpose_apply, RCLike.inner_apply, mul_comm]

private lemma containsIsometric_both_implies_isSquare (n : ℕ) (hn : 2 ≤ n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (hL : IsFullRankLattice n L)
    (hA : ContainsIsometric (rootA n) L)
    (hD : ContainsIsometric (rootD n) L) :
    IsSquare (n + 1) := by
  rcases hL with ⟨b, rfl⟩
  rcases hA with ⟨φA, hφA⟩
  rcases hD with ⟨φD, hφD⟩
  have hrepA : ∀ i : Fin n, ∃ c : Fin n → ℤ,
      ∑ r : Fin n, c r • b r = (φA ⟨vecA n i, vecA_mem n i⟩ : EuclideanSpace ℝ (Fin n)) := by
    intro i
    have hmem := (φA ⟨vecA n i, vecA_mem n i⟩).2
    rwa [Submodule.mem_span_range_iff_exists_fun] at hmem
  have hrepD : ∀ j : Fin n, ∃ c : Fin n → ℤ,
      ∑ r : Fin n, c r • b r = (φD ⟨vecD n j, vecD_mem n hn j⟩ : EuclideanSpace ℝ (Fin n)) := by
    intro j
    have hmem := (φD ⟨vecD n j, vecD_mem n hn j⟩).2
    rwa [Submodule.mem_span_range_iff_exists_fun] at hmem
  choose cA hcA using hrepA
  choose cD hcD using hrepD
  let CA : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun r i => cA i r
  let CD : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun r j => cD j r
  let Gb : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r s => @inner ℝ _ _ (b r) (b s)
  let CAr : Matrix (Fin n) (Fin n) ℝ := CA.map Int.cast
  let CDr : Matrix (Fin n) (Fin n) ℝ := CD.map Int.cast
  have hGA : gramA n = CAr.transpose * Gb * CAr := by
    ext i j
    rw [← inner_vecA n i j, ← hφA ⟨vecA n i, vecA_mem n i⟩ ⟨vecA n j, vecA_mem n j⟩,
      ← hcA i, ← hcA j]
    simp only [← Int.cast_smul_eq_zsmul ℝ, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      conj_trivial, Matrix.mul_apply, Matrix.transpose_apply, CAr, CA, Gb, Matrix.map_apply,
      Matrix.of_apply]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hGD : (matD n).transpose * matD n = CDr.transpose * Gb * CDr := by
    ext i j
    rw [← inner_vecD_eq_gramD n i j,
      ← hφD ⟨vecD n i, vecD_mem n hn i⟩ ⟨vecD n j, vecD_mem n hn j⟩,
      ← hcD i, ← hcD j]
    simp only [← Int.cast_smul_eq_zsmul ℝ, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      conj_trivial, Matrix.mul_apply, Matrix.transpose_apply, CDr, CD, Gb, Matrix.map_apply,
      Matrix.of_apply]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hdetA : ((n : ℝ) + 1) = (CA.det : ℝ) ^ 2 * Gb.det := by
    have h1 := congrArg Matrix.det hGA
    rw [det_gramA n, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
    have hmap : CAr.det = (CA.det : ℝ) := ((Int.castRingHom ℝ).map_det CA).symm
    rw [hmap] at h1
    linarith [show (CA.det : ℝ) * Gb.det * (CA.det : ℝ) = (CA.det : ℝ) ^ 2 * Gb.det by ring]
  have hdetD : (4 : ℝ) = (CD.det : ℝ) ^ 2 * Gb.det := by
    have h1 := congrArg Matrix.det hGD
    rw [Matrix.det_mul, Matrix.det_transpose, det_matD n hn, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose] at h1
    have hmap : CDr.det = (CD.det : ℝ) := ((Int.castRingHom ℝ).map_det CD).symm
    rw [hmap] at h1
    linarith [show (CD.det : ℝ) * Gb.det * (CD.det : ℝ) = (CD.det : ℝ) ^ 2 * Gb.det by ring]
  have hCD_ne : CD.det ≠ 0 := by
    intro h0
    rw [h0] at hdetD
    norm_num at hdetD
  have hmulR : ((n : ℝ) + 1) * (CD.det : ℝ) ^ 2 = (2 * (CA.det : ℝ)) ^ 2 := by
    calc
      ((n : ℝ) + 1) * (CD.det : ℝ) ^ 2
        = ((CA.det : ℝ) ^ 2 * Gb.det) * (CD.det : ℝ) ^ 2 := by rw [← hdetA]
      _ = (CA.det : ℝ) ^ 2 * ((CD.det : ℝ) ^ 2 * Gb.det) := by ring
      _ = (CA.det : ℝ) ^ 2 * 4 := by rw [← hdetD]
      _ = (2 * (CA.det : ℝ)) ^ 2 := by ring
  have hmulZ : ((n + 1 : ℕ) : ℤ) * CD.det ^ 2 = (2 * CA.det) ^ 2 := by exact_mod_cast hmulR
  have hmulN : (n + 1) * CD.det.natAbs ^ 2 = (2 * CA.det).natAbs ^ 2 := by
    have h1 := congrArg Int.natAbs hmulZ
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast] at h1
    exact h1
  exact isSquare_of_mul_sq_eq_sq (Int.natAbs_ne_zero.mpr hCD_ne) hmulN

end OMA.P_mo_400956

open OMA.P_mo_400956 OMA.S_mo_400956 in
theorem OMA.solution : type_of% @OMA.S_mo_400956.main := by
  intro n hn
  have hinf : IsSquare (n + 1) →
      Set.Infinite {L : Submodule ℤ (EuclideanSpace ℝ (Fin n)) |
        IsFullRankLattice n L ∧
        ContainsIsometric (rootA n) L ∧
        ContainsIsometric (rootD n) L} := by
    rintro ⟨k, hk⟩
    have hsq : n + 1 = k * k := hk
    refine Set.infinite_of_injective_forall_mem (scaledLattice_injective n k hn) fun m => ?_
    refine ⟨scaledLattice_fullRank n k (m + 1) hn (by omega),
      alpha_embed_rootA n k (m + 1) hn (by omega) hsq,
      ⟨Submodule.inclusion (rootD_le_scaledLattice n k (m + 1) hn (by omega)), fun _ _ => rfl⟩⟩
  refine ⟨⟨?_, fun hsq => ?_⟩, hinf⟩
  · rintro ⟨L, hL, hA, hD⟩
    exact containsIsometric_both_implies_isSquare n hn L hL hA hD
  · rcases (hinf hsq).nonempty with ⟨L, hL⟩
    exact ⟨L, hL⟩
