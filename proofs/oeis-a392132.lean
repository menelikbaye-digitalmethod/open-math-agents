import OMAStatements.S_oeis_a392132

namespace OMA.A392132Disproof
open OMA.S_oeis_a392132 Matrix Filter

/-- The cyclic shift matrix on `Fin (k+1)`. -/
noncomputable def S (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  fun i j => if j = i + 1 then 1 else 0

lemma entry (k : ℕ) (a b : ℝ) (i j : Fin (k + 1)) :
    (a • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) + b • S k) i j =
      (if i = j then a else 0) + (if j = i + 1 then b else 0) := by
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, S, smul_eq_mul]
  split_ifs <;> simp

lemma two_term (k : ℕ) (a b : ℝ) :
    (a • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) + b • S k).det = a ^ (k + 1) - (-b) ^ (k + 1) := by
  rcases k with _ | k
  · rw [Matrix.det_fin_one, entry]
    simp
  rw [Matrix.det_succ_row _ (Fin.last (k + 1))]
  have hne : (Fin.last (k + 1)) ≠ (0 : Fin (k + 2)) := by
    intro h; have := congrArg Fin.val h; simp at this
  have hcs : ∀ i : Fin (k + 1), ((Fin.castSucc i + 1 : Fin (k + 2)) : ℕ) = i + 1 := by
    intro i; rw [Fin.val_add_one_of_lt (by simp [Fin.castSucc_lt_last])]; simp
  rw [Fintype.sum_eq_add (Fin.last (k + 1)) 0 hne]
  · rw [entry, entry]
    simp only [Fin.last_add_one, if_true, hne, if_false, hne.symm]
    have d1 : ((a • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) + b • S (k + 1)).submatrix
        (Fin.last (k + 1)).succAbove (Fin.last (k + 1)).succAbove).det = a ^ (k + 1) := by
      rw [Matrix.det_of_upperTriangular]
      · simp only [submatrix_apply, Fin.succAbove_last, entry]
        simp [Fin.ext_iff]
      · intro i j hij
        change (j : ℕ) < i at hij
        simp only [Fin.succAbove_last, submatrix_apply]
        rw [entry]
        simp only [Fin.ext_iff, Fin.val_castSucc, hcs]
        split_ifs <;> (first | omega | ring)
    have d2 : ((a • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) + b • S (k + 1)).submatrix
        (Fin.last (k + 1)).succAbove (0 : Fin (k + 2)).succAbove).det = b ^ (k + 1) := by
      rw [Matrix.det_of_lowerTriangular]
      · have hs : ∀ i : Fin (k + 1), i.succ = i.castSucc + 1 := by
          intro i; ext; rw [hcs]; simp
        have hn : ∀ i : Fin (k + 1), i.castSucc ≠ i.succ := by
          intro i h; have := congrArg Fin.val h; simp at this
        simp only [submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero, entry]
        simp [← hs, hn]
      · intro i j hij
        simp only [Fin.succAbove_last, Fin.succAbove_zero, submatrix_apply]
        rw [entry]
        have hij' : (i : ℕ) < j := OrderDual.toDual_lt_toDual.mp hij
        simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, hcs]
        split_ifs <;> (first | omega | ring)
    rw [d1, d2]
    simp only [Fin.val_last, Fin.val_zero]
    have : ((-1 : ℝ) ^ (k + 1 + (k + 1))) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [this]
    ring
  · intro j ⟨hj1, hj2⟩
    rw [entry, Fin.last_add_one, if_neg (Ne.symm hj1), if_neg hj2]; ring


lemma pell_rec (m : ℕ) : pell (m + 2) = 2 * pell (m + 1) + pell m := rfl

lemma pell_pos : ∀ m : ℕ, 1 ≤ m → 0 < pell m
  | 1, _ => by decide
  | m + 2, _ => by rw [pell_rec]; have := pell_pos (m + 1) (by omega); omega

lemma pell_mono (m : ℕ) : pell m ≤ pell (m + 1) := by
  rcases m with _ | m
  · decide
  · rw [pell_rec]; omega

lemma circ_val (k : ℕ) (i j : Fin (k + 1)) :
    circ (k + 1) i j = (pell ((j - i : Fin (k + 1)) : ℕ) : ℤ) := by
  simp only [circ, Matrix.of_apply]
  congr 2
  rw [Fin.coe_sub]
  have := i.isLt
  congr 1
  omega

lemma sub_one_val (k : ℕ) (hk : 1 ≤ k) (d : Fin (k + 1)) :
    ((d - 1 : Fin (k + 1)) : ℕ) = if (d : ℕ) = 0 then k else (d : ℕ) - 1 := by
  simpa only [Fin.val_eq_zero_iff] using Fin.coe_sub_one d

noncomputable def C (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  (Int.castRingHom ℝ).mapMatrix (circ (k + 1))

lemma C_val (k : ℕ) (i j : Fin (k + 1)) : C k i j = (pell ((j - i : Fin (k + 1)) : ℕ) : ℝ) := by
  simp [C, circ_val]

lemma S_mul (k : ℕ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (i j : Fin (k + 1)) :
    (S k * M) i j = M (i + 1) j := by
  simp [Matrix.mul_apply, S]

lemma LC (k : ℕ) (hk : 1 ≤ k) :
    (1 - (2 : ℝ) • S k - S k * S k) * C k =
      (-(pell (k + 1) : ℝ)) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) +
        (1 - (pell k : ℝ)) • S k := by
  ext i j
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.smul_mul]
  simp only [Matrix.sub_apply, Matrix.one_mul, Matrix.smul_apply, S_mul,
    C_val, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  have e1 : j - (i + 1) = (j - i) - 1 := (sub_sub j i 1).symm
  have e2 : j - (i + 1 + 1) = (j - i) - 1 - 1 := by simp [sub_sub, add_assoc]
  rw [e1, e2]
  simp only [S]
  set d := j - i with hd
  have hij : (i = j) ↔ (d : ℕ) = 0 := by
    rw [hd, Fin.val_eq_zero_iff, sub_eq_zero, eq_comm]
  have h1v : ((1 : Fin (k + 1)) : ℕ) = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hij1 : (j = i + 1) ↔ (d : ℕ) = 1 := by
    constructor
    · intro h; rw [hd, h, add_sub_cancel_left, h1v]
    · intro h
      have h' : d = 1 := Fin.ext (by rw [h, h1v])
      rw [hd] at h'
      rw [← h', add_sub_cancel]
  have v1 := sub_one_val k hk d
  have v2 := sub_one_val k hk (d - 1)
  rw [v1] at v2
  by_cases h0 : (d : ℕ) = 0
  · rw [if_pos h0] at v1 v2
    rw [if_neg (by omega)] at v2
    rw [if_pos (hij.2 h0), if_neg (by rw [hij1]; omega), v1, v2, h0]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [show k' + 1 + 1 = k' + 2 by ring, pell_rec]
    push_cast
    simp [pell] <;> ring
  · rw [if_neg h0] at v1 v2
    rw [if_neg (by rw [hij]; exact h0)]
    by_cases h1 : (d : ℕ) = 1
    · rw [if_pos (by omega)] at v2
      rw [if_pos (hij1.2 h1), v1, v2, h1]
      simp [pell] <;> ring
    · rw [if_neg (by omega)] at v2
      rw [if_neg (by rw [hij1]; exact h1), v1, v2]
      obtain ⟨m, hm⟩ : ∃ m, (d : ℕ) = m + 2 := ⟨(d : ℕ) - 2, by omega⟩
      rw [hm, show m + 2 - 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, pell_rec]
      push_cast
      ring

lemma det_C_neg (k : ℕ) (hk : 1 ≤ k) (hodd : Odd k) : (C k).det < 0 := by
  have hev : Even (k + 1) := hodd.add_one
  set c1 : ℝ := 1 - Real.sqrt 2 with hc1
  set c2 : ℝ := 1 + Real.sqrt 2 with hc2
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsl : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsu : Real.sqrt 2 < 2 := by nlinarith
  have hprodf : (c1 • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) + (1 : ℝ) • S k) *
      (c2 • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) + (1 : ℝ) • S k) =
      (c1 * c2) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) + (c1 + c2) • S k + S k * S k := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, one_smul]
    module
  have h12 : c1 * c2 = -1 := by rw [hc1, hc2]; nlinarith
  have hsum : c1 + c2 = 2 := by rw [hc1, hc2]; ring
  have hL : (1 - (2 : ℝ) • S k - S k * S k) =
      -((c1 • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) + (1 : ℝ) • S k) *
        (c2 • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) + (1 : ℝ) • S k)) := by
    rw [hprodf, h12, hsum]
    simp only [neg_smul, one_smul]
    abel
  have hdetL : (1 - (2 : ℝ) • S k - S k * S k).det = (c1 ^ (k + 1) - 1) * (c2 ^ (k + 1) - 1) := by
    rw [hL, Matrix.det_neg, Matrix.det_mul, two_term, two_term, Fintype.card_fin,
      hev.neg_one_pow]
    ring
  have hc1p : c1 ^ (k + 1) < 1 := by
    rw [← hev.pow_abs]
    apply pow_lt_one₀ (abs_nonneg _) _ (by omega)
    rw [abs_lt]; constructor <;> linarith
  have hc2p : 1 < c2 ^ (k + 1) := one_lt_pow₀ (by linarith) (by omega)
  have hLneg : (1 - (2 : ℝ) • S k - S k * S k).det < 0 := by
    rw [hdetL]; nlinarith
  have hM : ((-(pell (k + 1) : ℝ)) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) +
      (1 - (pell k : ℝ)) • S k).det > 0 := by
    rw [two_term, hev.neg_pow, hev.neg_pow]
    have hp1 : (1 : ℝ) ≤ pell k := by exact_mod_cast pell_pos k hk
    have hp2 : (pell k : ℝ) ≤ pell (k + 1) := by exact_mod_cast pell_mono k
    have : ((pell k : ℝ) - 1) ^ (k + 1) < (pell (k + 1) : ℝ) ^ (k + 1) :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
    have e : (1 - (pell k : ℝ)) ^ (k + 1) = ((pell k : ℝ) - 1) ^ (k + 1) := by
      rw [← hev.neg_pow]; ring_nf
    rw [e]; linarith
  have hprod := congrArg Matrix.det (LC k hk)
  rw [Matrix.det_mul] at hprod
  by_contra hC
  push_neg at hC
  have : (1 - (2 : ℝ) • S k - S k * S k).det * (C k).det ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hLneg.le hC
  linarith

lemma d_neg (k : ℕ) (hk : 1 ≤ k) (hodd : Odd k) : (d (k + 1) : ℝ) < 0 := by
  have h := det_C_neg k hk hodd
  rw [C, ← RingHom.map_det] at h
  exact h

lemma a_nonneg (n : ℕ) : (0 : ℝ) ≤ a n := by
  have : 0 ≤ a n := Finset.sum_nonneg fun σ _ =>
    Finset.prod_nonneg fun i _ => by simp [circ]
  exact_mod_cast this

theorem main : ¬ Tendsto (fun n : ℕ => (a n : ℝ) / (d n : ℝ)) atTop (nhds 1) := by
  intro h
  have hev := (tendsto_order.1 h).1 0 (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hk : Odd (2 * N + 3) := ⟨N + 1, by ring⟩
  have := hN (2 * N + 3 + 1) (by omega)
  have hn := d_neg (2 * N + 3) (by omega) hk
  have : (a (2 * N + 3 + 1) : ℝ) / (d (2 * N + 3 + 1) : ℝ) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (a_nonneg _) hn.le
  linarith

end OMA.A392132Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a392132.main) := by
  exact OMA.A392132Disproof.main
