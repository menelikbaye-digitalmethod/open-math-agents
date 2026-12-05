import OMAStatements.S_oeis_a110491
import Mathlib

namespace OMA.S_oeis_a110491.Proof

open Matrix Finset

/-!
We prove Ratajczak's conjecture for OEIS A110491: for all `n ≥ 1`,
`((M n).det : ℝ) = a (n - 1)`, where `a k = iteratedDeriv k g 0` for
`g(x) = √(1 + 2x) / √(1 - 2x)`.

Part 1: Explicit LU factorization `M n = L n * U n` over `ℚ`, where `L n` is unit
lower-triangular and `U n` is upper-triangular with diagonal `1, 2, 2, 6, 6, 10, 10, ...`,
i.e. `d 0 = 1`, `d (2m) = 4m - 2` (`m ≥ 1`), `d (2m + 1) = 4m + 2`.
Hence `(M n).det = ∏ i ∈ range n, d i`.

Part 2: Near `0`, `g` is smooth and satisfies `(1 - 4x²) g'(x) = 2 g(x)`.
Applying Leibniz's rule (`iteratedDeriv_mul`) at `0` gives the recurrence
`a (k + 2) = 2 a (k + 1) + 4 (k + 1) k a k` with `a 0 = 1, a 1 = 2`,
which matches `∏ i ∈ range (k + 1), d i`.
-/

/-- Diagonal entries of `U n`: `1, 2, 2, 6, 6, 10, 10, ...`. -/
private def diagU (i : ℕ) : ℚ :=
  if i = 0 then 1
  else if i % 2 = 0 then 2 * (i : ℚ) - 2
  else 2 * (i : ℚ)

/-- Closed-form target sequence `P k = ∏ i ∈ range (k + 1), diagU i`. -/
private def P (k : ℕ) : ℚ :=
  ∏ i ∈ Finset.range (k + 1), diagU i

private lemma P_zero : P 0 = 1 := by
  simp [P, diagU]

private lemma P_one : P 1 = 2 := by
  simp [P, Finset.prod_range_succ, diagU]

private lemma P_succ (k : ℕ) : P (k + 1) = diagU (k + 1) * P k := by
  simp only [P, Finset.prod_range_succ, mul_comm]

private lemma P_rec (k : ℕ) :
    P (k + 2) = 2 * P (k + 1) + 4 * ((k : ℚ) + 1) * (k : ℚ) * P k := by
  rw [P_succ (k + 1), P_succ k]
  have hparity : (k + 1) % 2 = 0 ∨ (k + 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one (k + 1)
  rcases hparity with he | ho
  · have he2 : (k + 2) % 2 = 1 := by omega
    simp only [diagU, Nat.succ_ne_zero, ↓reduceIte, he, he2]
    push_cast; ring
  · have he2 : (k + 2) % 2 = 0 := by omega
    simp only [diagU, Nat.succ_ne_zero, ↓reduceIte, ho, he2, show ¬ (1 = 0) by omega]
    push_cast; ring

/-- Unit lower-triangular factor `L n` over `ℚ`. -/
private def L (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j =>
    if i = j then 1
    else if j.1 = 0 then 1
    else if j.1 < i.1 ∧ j.1 % 2 = 0 then -(1 : ℚ) / ((j.1 : ℚ) - 1)
    else 0

/-- Upper-triangular factor `U n` over `ℚ`. -/
private def U (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j =>
    if j.1 < i.1 then 0
    else if i.1 = 0 then (b (j.1 + 1) : ℚ)
    else if i.1 % 2 = 0 then (if j.1 % 2 = 0 then 2 * (i.1 : ℚ) - 2 else 0)
    else if j.1 % 2 = 1 then (i.1 : ℚ) + (j.1 : ℚ)
    else (i.1 : ℚ) - 1 - (j.1 : ℚ)

private lemma L_isLowerTriangular (n : ℕ) : (L n).IsLowerTriangular := by
  intro i j hij
  have hne : i ≠ j := ne_of_lt hij
  have hlt : i.1 < j.1 := hij
  have hj0 : j.1 ≠ 0 := by omega
  have hnot : ¬ (j.1 < i.1 ∧ j.1 % 2 = 0) := by omega
  simp only [L, Matrix.of_apply, hne, hj0, hnot, ↓reduceIte]

private lemma L_diag (n : ℕ) (i : Fin n) : L n i i = 1 := by
  simp [L]

private lemma U_isUpperTriangular (n : ℕ) : (U n).IsUpperTriangular := by
  intro i j hij
  have hlt : j.1 < i.1 := hij
  simp only [U, Matrix.of_apply, hlt, ↓reduceIte]

private lemma U_diag (n : ℕ) (i : Fin n) : U n i i = diagU i.1 := by
  simp only [U, Matrix.of_apply, lt_irrefl, ↓reduceIte, diagU]
  by_cases hi0 : i.1 = 0
  · simp [hi0, b]
  · simp only [hi0, ↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one i.1 with he | ho
    · simp [he]
    · simp only [ho, show ¬ (1 = 0) by omega, ↓reduceIte]; ring

private lemma b_eq_ite (k : ℕ) : (b k : ℚ) = if k % 2 = 0 then 1 else (k : ℚ) := by
  unfold b
  by_cases h : Even k
  · have hm : k % 2 = 0 := Nat.even_iff.mp h
    simp [h, hm]
  · have hm : k % 2 ≠ 0 := fun he => h (Nat.even_iff.mpr he)
    simp [h, hm]

private lemma L_mul_U (n : ℕ) : L n * U n = (M n).map (Int.cast : ℤ → ℚ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, M, Matrix.of_apply]
  by_cases hi0 : i.1 = 0
  · -- Row 0: only k = i contributes
    have hsum : ∑ k : Fin n, L n i k * U n k j = L n i i * U n i j := by
      refine Finset.sum_eq_single i ?_ (fun h => (h (Finset.mem_univ i)).elim)
      intro k _ hki
      have hk0 : k.1 ≠ 0 := by
        intro hk0; exact hki (Fin.ext (by omega))
      have hnot : ¬ (k.1 < i.1 ∧ k.1 % 2 = 0) := by omega
      simp only [L, Matrix.of_apply, hki.symm, hk0, hnot, ↓reduceIte, zero_mul]
    rw [hsum, L_diag, one_mul]
    simp only [U, Matrix.of_apply, hi0, Nat.not_lt_zero, ↓reduceIte, zero_add]
  · -- Row i ≥ 1: split k = 0, k = i, and even 0 < k < i
    let z0 : Fin n := ⟨0, by omega⟩
    have hi_ne_z0 : i ≠ z0 := fun h => hi0 (congrArg Fin.val h)
    let S : Finset (Fin n) :=
      Finset.univ.filter fun k => 0 < k.1 ∧ k.1 < i.1 ∧ k.1 ≤ j.1 ∧ k.1 % 2 = 0
    have hmem_z0 : z0 ∉ S := by simp [S, z0]
    have hmem_i : i ∉ S := by simp [S]
    have hterm_other : ∀ k : Fin n, k ≠ z0 → k ≠ i → k ∉ S → L n i k * U n k j = 0 := by
      intro k hkz hki hkS
      have hk0 : k.1 ≠ 0 := fun h => hkz (Fin.ext h)
      by_cases hlt : k.1 < i.1 ∧ k.1 % 2 = 0
      · have hkj : j.1 < k.1 := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hkS
          omega
        simp only [U, Matrix.of_apply, hkj, ↓reduceIte, mul_zero]
      · simp only [L, Matrix.of_apply, hki.symm, hk0, hlt, ↓reduceIte, zero_mul]
    have hsplit : ∑ k : Fin n, L n i k * U n k j =
        L n i z0 * U n z0 j + L n i i * U n i j + ∑ k ∈ S, L n i k * U n k j := by
      have hsub : insert z0 (insert i S) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by simp [hi_ne_z0.symm, hmem_z0]),
            Finset.sum_insert hmem_i, add_assoc]
      · intro k _ hk
        simp only [Finset.mem_insert, not_or] at hk
        exact hterm_other k hk.1 hk.2.1 hk.2.2
    rw [hsplit]
    have hL0 : L n i z0 = 1 := by
      simp only [L, Matrix.of_apply, hi_ne_z0, z0, ↓reduceIte]
    have hU0 : U n z0 j = (b (j.1 + 1) : ℚ) := by
      simp only [U, Matrix.of_apply, z0, Nat.not_lt_zero, ↓reduceIte]
    have hLi : L n i i = 1 := L_diag n i
    have hS_term : ∀ k ∈ S, L n i k * U n k j = if j.1 % 2 = 0 then -2 else 0 := by
      intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rcases hk with ⟨hk_pos, hk_lt_i, hk_le_j, hk_ev⟩
      have hik : i ≠ k := fun h => by rw [h] at hk_lt_i; exact lt_irrefl _ hk_lt_i
      have hk0 : k.1 ≠ 0 := by omega
      have hkj : ¬ j.1 < k.1 := by omega
      have hLk : L n i k = -(1 : ℚ) / ((k.1 : ℚ) - 1) := by
        simp only [L, Matrix.of_apply, hik, hk0, hk_lt_i, hk_ev, and_self, ↓reduceIte]
      have hUk : U n k j = if j.1 % 2 = 0 then 2 * (k.1 : ℚ) - 2 else 0 := by
        simp only [U, Matrix.of_apply, hkj, hk0, hk_ev, ↓reduceIte]
      rw [hLk, hUk]
      split_ifs with hj_ev
      · have hne : (k.1 : ℚ) - 1 ≠ 0 := by
          have : (2 : ℕ) ≤ k.1 := by omega
          have : (2 : ℚ) ≤ (k.1 : ℚ) := by exact_mod_cast this
          linarith
        field_simp [hne]
      · ring
    have hS_card : S.card = min ((i.1 - 1) / 2) (j.1 / 2) := by
      let K := min ((i.1 - 1) / 2) (j.1 / 2)
      have hbij : S = (Finset.Icc 1 K).attach.image (fun m =>
          (⟨2 * m.1, by
            have hm := (Finset.mem_Icc.mp m.2).2
            have hK : K ≤ (i.1 - 1) / 2 := min_le_left _ _
            have := i.isLt
            omega⟩ : Fin n)) := by
        ext k
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists]
        constructor
        · rintro ⟨hk_pos, hk_lt_i, hk_le_j, hk_ev⟩
          refine ⟨k.1 / 2, Finset.mem_Icc.mpr ⟨by omega, by dsimp [K]; omega⟩, ?_⟩
          exact Fin.ext (show 2 * (k.1 / 2) = k.1 by omega)
        · rintro ⟨m, hm, rfl⟩
          have hm' := Finset.mem_Icc.mp hm
          have hK1 : K ≤ (i.1 - 1) / 2 := min_le_left _ _
          have hK2 : K ≤ j.1 / 2 := min_le_right _ _
          exact ⟨show 0 < 2 * m by omega, show 2 * m < i.1 by omega,
            show 2 * m ≤ j.1 by omega, show (2 * m) % 2 = 0 by omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => by
          have := congrArg Fin.val h; dsimp at this; exact Subtype.ext (by omega)),
        Finset.card_attach, Nat.card_Icc]
      omega
    rw [hL0, hU0, hLi, one_mul, one_mul, Finset.sum_congr rfl hS_term,
      Finset.sum_const, hS_card, nsmul_eq_mul]
    -- Now verify the closed form against M n i j case by case
    have hbeven : (b (2 * (j.1 + 1)) : ℚ) = 1 := by
      rw [b_eq_ite]; simp [show (2 * (j.1 + 1)) % 2 = 0 by omega]
    by_cases hji : j.1 < i.1
    · -- Below diagonal: M n i j = 1
      rw [if_pos hji, hbeven]
      have hUij : U n i j = 0 := by simp only [U, Matrix.of_apply, hji, ↓reduceIte]
      rw [hUij, add_zero, b_eq_ite]
      rcases Nat.mod_two_eq_zero_or_one j.1 with hje | hjo
      · have hj1 : (j.1 + 1) % 2 = 1 := by omega
        have hmin : min ((i.1 - 1) / 2) (j.1 / 2) = j.1 / 2 := by omega
        have hj_eq : (j.1 : ℚ) = 2 * ((j.1 / 2 : ℕ) : ℚ) := by
          have : j.1 = 2 * (j.1 / 2) := by omega
          exact_mod_cast this
        simp only [hj1, hje, show ¬ (1 = 0) by omega, ↓reduceIte, hmin]
        push_cast; linarith
      · have hj1 : (j.1 + 1) % 2 = 0 := by omega
        simp [hj1, hjo]
    · -- On or above diagonal: i.1 ≤ j.1
      rw [if_neg hji]
      have hij : i.1 ≤ j.1 := by omega
      simp only [U, Matrix.of_apply, hji, hi0, ↓reduceIte]
      rw [b_eq_ite, b_eq_ite]
      rcases Nat.mod_two_eq_zero_or_one i.1 with hie | hio <;>
        rcases Nat.mod_two_eq_zero_or_one j.1 with hje | hjo
      · -- i even, j even => i + j + 1 odd, j + 1 odd
        have hmin : min ((i.1 - 1) / 2) (j.1 / 2) = i.1 / 2 - 1 := by omega
        have hi_eq : (i.1 : ℚ) = 2 * ((i.1 / 2 - 1 : ℕ) : ℚ) + 2 := by
          have : i.1 = 2 * (i.1 / 2 - 1) + 2 := by omega
          exact_mod_cast this
        have hj1 : (j.1 + 1) % 2 = 1 := by omega
        have hij1 : (i.1 + j.1 + 1) % 2 = 1 := by omega
        simp only [hie, hje, hj1, hij1, show ¬ (1 = 0) by omega, ↓reduceIte, hmin]
        push_cast; linarith
      · -- i even, j odd => i + j + 1 even, j + 1 even
        have hj1 : (j.1 + 1) % 2 = 0 := by omega
        have hij1 : (i.1 + j.1 + 1) % 2 = 0 := by omega
        simp [hie, hjo, hj1, hij1]
      · -- i odd, j even => i + j + 1 even, j + 1 odd
        have hmin : min ((i.1 - 1) / 2) (j.1 / 2) = (i.1 - 1) / 2 := by omega
        have hi_eq : (i.1 : ℚ) = 2 * (((i.1 - 1) / 2 : ℕ) : ℚ) + 1 := by
          have : i.1 = 2 * ((i.1 - 1) / 2) + 1 := by omega
          exact_mod_cast this
        have hj1 : (j.1 + 1) % 2 = 1 := by omega
        have hij1 : (i.1 + j.1 + 1) % 2 = 0 := by omega
        simp only [hio, hje, hj1, hij1, show ¬ (1 = 0) by omega, ↓reduceIte, hmin]
        push_cast; linarith
      · -- i odd, j odd => i + j + 1 odd, j + 1 even
        have hj1 : (j.1 + 1) % 2 = 0 := by omega
        have hij1 : (i.1 + j.1 + 1) % 2 = 1 := by omega
        simp only [hio, hjo, hj1, hij1, show ¬ (1 = 0) by omega, ↓reduceIte]
        push_cast; ring

private lemma det_M_eq_P (n : ℕ) (hn : 1 ≤ n) : ((M n).det : ℚ) = P (n - 1) := by
  have hmap : ((M n).det : ℚ) = ((M n).map (Int.cast : ℤ → ℚ)).det := by
    have h := RingHom.map_det (Int.castRingHom ℚ) (M n)
    simpa [RingHom.mapMatrix_apply] using h
  rw [hmap, ← L_mul_U n, Matrix.det_mul,
    Matrix.det_of_isLowerTriangular (L n) (L_isLowerTriangular n),
    Matrix.det_of_isUpperTriangular (U_isUpperTriangular n)]
  have hLdet : (∏ i : Fin n, L n i i) = 1 := by
    simp [L_diag]
  have hUdet : (∏ i : Fin n, U n i i) = ∏ i ∈ Finset.range n, diagU i := by
    simp only [U_diag]
    rw [Fin.prod_univ_eq_prod_range]
  rw [hLdet, one_mul, hUdet, P, Nat.sub_add_cancel hn]

/-!
Part 2: Smoothness and differential equation for `g(x) = √(1 + 2x) / √(1 - 2x)`.
-/

private noncomputable def g (x : ℝ) : ℝ :=
  Real.sqrt (1 + 2 * x) / Real.sqrt (1 - 2 * x)

private lemma contDiffAt_g {x : ℝ} (hx : |x| < 1 / 2) : ContDiffAt ℝ ⊤ g x := by
  have h1 : 1 + 2 * x ≠ 0 := by
    have := (abs_lt.mp hx).1; linarith
  have h2 : 1 - 2 * x ≠ 0 := by
    have := (abs_lt.mp hx).2; linarith
  have hsq2 : Real.sqrt (1 - 2 * x) ≠ 0 := by
    have hp : 0 < 1 - 2 * x := by have := (abs_lt.mp hx).2; linarith
    exact ne_of_gt (Real.sqrt_pos.mpr hp)
  have hf1 : ContDiffAt ℝ ⊤ (fun y : ℝ => 1 + 2 * y) x :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have hf2 : ContDiffAt ℝ ⊤ (fun y : ℝ => 1 - 2 * y) x :=
    contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
  exact (hf1.sqrt h1).div (hf2.sqrt h2) hsq2

private lemma hasDerivAt_g {x : ℝ} (hx : |x| < 1 / 2) :
    HasDerivAt g (2 * g x / (1 - 4 * x ^ 2)) x := by
  have h1pos : 0 < 1 + 2 * x := by have := (abs_lt.mp hx).1; linarith
  have h2pos : 0 < 1 - 2 * x := by have := (abs_lt.mp hx).2; linarith
  have h1ne : 1 + 2 * x ≠ 0 := ne_of_gt h1pos
  have h2ne : 1 - 2 * x ≠ 0 := ne_of_gt h2pos
  have hs1pos : 0 < Real.sqrt (1 + 2 * x) := Real.sqrt_pos.mpr h1pos
  have hs2pos : 0 < Real.sqrt (1 - 2 * x) := Real.sqrt_pos.mpr h2pos
  have hs1ne : Real.sqrt (1 + 2 * x) ≠ 0 := ne_of_gt hs1pos
  have hs2ne : Real.sqrt (1 - 2 * x) ≠ 0 := ne_of_gt hs2pos
  have hd1 : HasDerivAt (fun y : ℝ => 1 + 2 * y) 2 x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id x).const_mul 2)
  have hd2 : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul 2)
  have hds1 : HasDerivAt (fun y : ℝ => Real.sqrt (1 + 2 * y)) (2 / (2 * Real.sqrt (1 + 2 * x))) x :=
    hd1.sqrt h1ne
  have hds2 : HasDerivAt (fun y : ℝ => Real.sqrt (1 - 2 * y)) ((-2) / (2 * Real.sqrt (1 - 2 * x))) x :=
    hd2.sqrt h2ne
  have hdiv := hds1.fun_div hds2 hs2ne
  refine hdiv.congr_deriv ?_
  have h4 : 1 - 4 * x ^ 2 = (1 + 2 * x) * (1 - 2 * x) := by ring
  have h4ne : 1 - 4 * x ^ 2 ≠ 0 := by rw [h4]; exact mul_ne_zero h1ne h2ne
  have hsq1 : Real.sqrt (1 + 2 * x) ^ 2 = 1 + 2 * x := Real.sq_sqrt (le_of_lt h1pos)
  have hsq2 : Real.sqrt (1 - 2 * x) ^ 2 = 1 - 2 * x := Real.sq_sqrt (le_of_lt h2pos)
  unfold g
  have h4ne' : 1 - x ^ 2 * 4 ≠ 0 := fun h => h4ne (by linarith)
  field_simp [hs1ne, hs2ne, h4ne]
  rw [hsq1, hsq2]
  field_simp [h4ne, h4ne']
  ring

private lemma g_ode_eventually :
    (fun x : ℝ => (1 - 4 * x ^ 2) * deriv g x) =ᶠ[nhds (0 : ℝ)] (fun x => 2 * g x) := by
  have hopen : IsOpen (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := isOpen_Ioo
  have hmem : (0 : ℝ) ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by norm_num
  filter_upwards [hopen.mem_nhds hmem] with x hx
  have habs : |x| < 1 / 2 := abs_lt.mpr hx
  have h1 : 1 - 4 * x ^ 2 ≠ 0 := by
    have := hx.1; have := hx.2; nlinarith
  rw [(hasDerivAt_g habs).deriv]
  field_simp [h1]

private lemma contDiffAt_deriv_g : ContDiffAt ℝ ⊤ (deriv g) 0 := by
  have hopen : IsOpen (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := isOpen_Ioo
  have hmem : (0 : ℝ) ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by norm_num
  have hcd : ContDiffOn ℝ ⊤ g (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :=
    fun x hx => (contDiffAt_g (abs_lt.mpr hx)).contDiffWithinAt
  have hd : ContDiffOn ℝ ⊤ (deriv g) (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
    have h1 : ContDiffOn ℝ ⊤ (derivWithin g (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)))
        (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :=
      hcd.derivWithin hopen.uniqueDiffOn (by simp)
    refine h1.congr fun x hx => ?_
    exact (derivWithin_of_isOpen hopen hx).symm
  exact hd.contDiffAt (hopen.mem_nhds hmem)

private lemma iteratedDeriv_quad (k : ℕ) :
    iteratedDeriv k (fun x : ℝ => 1 - 4 * x ^ 2) 0 =
      if k = 0 then 1 else if k = 2 then -8 else 0 := by
  have hd1 : deriv (fun x : ℝ => (1 : ℝ) - 4 * x ^ 2) = fun x => -8 * x := by
    ext x
    have h := (hasDerivAt_const x (1 : ℝ)).fun_sub (((hasDerivAt_pow 2 x).const_mul 4))
    have h' : HasDerivAt (fun x : ℝ => (1 : ℝ) - 4 * x ^ 2) (-8 * x) x :=
      h.congr_deriv (by ring)
    exact h'.deriv
  have hd2 : deriv (fun x : ℝ => (-8 : ℝ) * x) = fun _ => (-8 : ℝ) := by
    ext x
    simpa using ((hasDerivAt_id x).const_mul (-8 : ℝ)).deriv
  have hd3 : deriv (fun _ : ℝ => (-8 : ℝ)) = fun _ => (0 : ℝ) := by
    ext x; exact deriv_const x (-8 : ℝ)
  match k with
  | 0 => simp [iteratedDeriv_zero]
  | 1 => rw [iteratedDeriv_one, hd1]; norm_num
  | 2 => rw [iteratedDeriv_succ', iteratedDeriv_one, hd1, hd2]; norm_num
  | n + 3 =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', hd1, hd2, hd3]
    simp [iteratedDeriv_const_zero]

private lemma a_rec (k : ℕ) :
    a (k + 2) = 2 * a (k + 1) + 4 * ((k : ℝ) + 1) * (k : ℝ) * a k := by
  have heq : iteratedDeriv (k + 1) (fun x : ℝ => (1 - 4 * x ^ 2) * deriv g x) 0 =
      iteratedDeriv (k + 1) (fun x : ℝ => 2 * g x) 0 :=
    g_ode_eventually.iteratedDeriv_eq (k + 1)
  have hR : iteratedDeriv (k + 1) (fun x : ℝ => 2 * g x) 0 = 2 * a (k + 1) := by
    simpa [a, g] using (iteratedDeriv_const_mul (n := k + 1) (c := (2 : ℝ))
      (f := g) (x := (0 : ℝ)))
  have hf_cd : ContDiffAt ℝ (↑(k + 1)) (fun x : ℝ => 1 - 4 * x ^ 2) 0 :=
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.pow 2)))
  have hdg_cd : ContDiffAt ℝ (↑(k + 1)) (deriv g) 0 :=
    contDiffAt_deriv_g.of_le le_top
  have hL : iteratedDeriv (k + 1) (fun x : ℝ => (1 - 4 * x ^ 2) * deriv g x) 0 =
      ∑ i ∈ Finset.range (k + 2),
        ((k + 1).choose i : ℝ) * iteratedDeriv i (fun x : ℝ => 1 - 4 * x ^ 2) 0 *
          iteratedDeriv (k + 1 - i) (deriv g) 0 := by
    simpa [Pi.mul_def] using iteratedDeriv_mul hf_cd hdg_cd
  rw [hL, hR] at heq
  -- Evaluate the sum over i ∈ range (k + 2): only i = 0 and (if k ≥ 1) i = 2 survive
  have hsum : ∑ i ∈ Finset.range (k + 2),
        ((k + 1).choose i : ℝ) * iteratedDeriv i (fun x : ℝ => 1 - 4 * x ^ 2) 0 *
          iteratedDeriv (k + 1 - i) (deriv g) 0 =
      a (k + 2) - 4 * ((k : ℝ) + 1) * (k : ℝ) * a k := by
    by_cases hk : k = 0
    · subst hk
      simp [Finset.sum_range_succ, iteratedDeriv_quad, iteratedDeriv_succ', a]
      rfl
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have h02 : ({0, 2} : Finset ℕ) ⊆ Finset.range (k + 2) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset h02]
      · rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 2)]
        rw [iteratedDeriv_quad 0, iteratedDeriv_quad 2]
        simp only [↓reduceIte, show ¬ (2 = 0) by omega, Nat.choose_zero_right, Nat.cast_one,
          one_mul, Nat.sub_zero]
        have hch2 : ((k + 1).choose 2 : ℝ) = ((k : ℝ) + 1) * (k : ℝ) / 2 := by
          have hnat : 2 * (k + 1).choose 2 = (k + 1) * k := by
            rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd
          have hq : (2 : ℝ) * ((k + 1).choose 2 : ℝ) = ((k : ℝ) + 1) * (k : ℝ) := by
            exact_mod_cast hnat
          linarith
        have hd0 : iteratedDeriv (k + 1) (deriv g) 0 = a (k + 2) := by
          rw [← iteratedDeriv_succ']; rfl
        have hd2 : iteratedDeriv (k + 1 - 2) (deriv g) 0 = a k := by
          have hsub : k + 1 - 2 + 1 = k := by omega
          rw [← iteratedDeriv_succ', hsub]; rfl
        rw [hd0, hd2, hch2]
        ring
      · intro i hi hni
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
        rw [iteratedDeriv_quad i, if_neg hni.1, if_neg hni.2]
        ring
  rw [hsum] at heq
  linarith

private lemma a_zero : a 0 = 1 := by
  simp [a, iteratedDeriv_zero]

private lemma a_one : a 1 = 2 := by
  rw [a, iteratedDeriv_one]
  change deriv g 0 = 2
  rw [(hasDerivAt_g (by norm_num : |(0 : ℝ)| < 1 / 2)).deriv]
  simp [g]

private lemma P_eq_a (k : ℕ) : (P k : ℝ) = a k := by
  have hboth : ∀ m : ℕ, (P m : ℝ) = a m ∧ (P (m + 1) : ℝ) = a (m + 1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [P_zero, a_zero]; norm_num
      · rw [P_one, a_one]; norm_num
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [P_rec m, a_rec m]
      push_cast
      rw [ih.1, ih.2]
  exact (hboth k).1

theorem proof_main : ∀ n : ℕ, 1 ≤ n → ((M n).det : ℝ) = a (n - 1) := by
  intro n hn
  have hq := det_M_eq_P n hn
  have hr : ((M n).det : ℝ) = (P (n - 1) : ℝ) := by
    have := congrArg (Rat.cast (K := ℝ)) hq
    simpa using this
  rw [hr, P_eq_a]

end OMA.S_oeis_a110491.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a110491.main :=
  OMA.S_oeis_a110491.Proof.proof_main
