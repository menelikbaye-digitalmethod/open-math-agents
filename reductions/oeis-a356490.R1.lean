import OMAStatements.S_oeis_a356490

/-! Determinants of the symmetric Toeplitz matrix of the first primes.
Credit: @dvelkow. -/

namespace OMA.R_oeis_a356490_R1

open OMA.S_oeis_a356490 Matrix

/-- At the remaining odd orders, the only possible prime absolute value is two. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → n % 4 = 1 → (M n).det.natAbs ≠ 2

/-- Even orders beyond the explicitly checked prime cases. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → Even n → ¬ (M n).det.natAbs.Prime

theorem sym_entry {n : ℕ} (i j : Fin n) : M n i j = M n j i := by
  have h : ((i : ℤ) - j).natAbs = ((j : ℤ) - i).natAbs := by
    rw [← Int.natAbs_neg, neg_sub]
  simp only [M, Matrix.of_apply, h]

theorem odd_off_diag {n : ℕ} {i j : Fin n} (h : i ≠ j) : Odd (M n i j) := by
  let d := ((i : ℤ) - j).natAbs
  have hd : 0 < d := by
    have hn : (i : ℤ) ≠ (j : ℤ) := by exact_mod_cast (Fin.val_ne_of_ne h)
    exact Nat.pos_of_ne_zero (fun he => hn (sub_eq_zero.mp (Int.natAbs_eq_zero.mp he)))
  have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime d
  have ht := Nat.nth_strictMono Nat.infinite_setOfPred_prime hd
  rw [Nat.nth_prime_zero_eq_two] at ht
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  use (k : ℤ)
  change ((Nat.nth Nat.Prime d : ℕ) : ℤ) = _
  exact_mod_cast hk

/-- Separate the constant and diagonal parts. The strictly upper triangular
correction and its transpose have the same sum. -/
theorem row_sum_form (n : ℕ) : ∃ u : Fin n → Fin n → ℤ, ∀ i,
    ∑ j, M n i j = (n + 1 : ℤ) + 2 * ((∑ j, u i j) + ∑ j, u j i) := by
  let u (i j : Fin n) : ℤ := if i < j then (M n i j - 1) / 2 else 0
  refine ⟨u, fun i => ?_⟩
  have entry (j : Fin n) : M n i j = 1 + (if i = j then 1 else 0) + 2 * (u i j + u j i) := by
    rcases lt_trichotomy i j with h | h | h
    · obtain ⟨k,hk⟩ := odd_off_diag h.ne
      simp [u,h,h.ne,not_lt_of_ge h.le,hk]
      omega
    · subst j
      simp [u,M]
    · obtain ⟨k,hk⟩ := odd_off_diag h.ne'
      simp [u,h,h.ne',not_lt_of_ge h.le,← sym_entry i j,hk]
      omega
  simp_rw [entry]
  simp [Finset.sum_add_distrib,← Finset.mul_sum]

theorem sum_columns_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (p : Fin n) :
    (A.updateCol p (fun i => ∑ j, A i j)).det = A.det := by
  simpa using Matrix.det_updateCol_sum A p (fun _ => (1 : ℤ))

theorem sum_rows_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (p : Fin n) :
    (A.updateRow p (fun j => ∑ i, A i j)).det = A.det := by
  rw [← Matrix.det_transpose, ← Matrix.updateCol_transpose, ← Matrix.det_transpose A]
  exact sum_columns_det A.transpose p

/-- Extract a factor two from the column of row sums. The new column is
their entrywise half, whose sum controls the second factor of two. -/
theorem half_column {n : ℕ} (hn : Odd n) (p : Fin n) :
    ∃ (B : Matrix (Fin n) (Fin n) ℤ), (M n).det = 2 * B.det ∧
      (∀ j, j ≠ p → 2 ∣ ∑ i, B i j) ∧
      (n % 4 = 3 → 2 ∣ ∑ i, B i p) := by
  obtain ⟨u,hu⟩ := row_sum_form n
  obtain ⟨k,hk⟩ := hn
  let v (i : Fin n) : ℤ := (k + 1 : ℤ) + (∑ j, u i j) + ∑ j, u j i
  have half (i : Fin n) : ∑ j, M n i j = 2 * v i := by
    rw [hu]
    have hz : (n : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
    dsimp [v]
    linarith
  let B := (M n).updateCol p v
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [← sum_columns_det (M n) p]
    have hv : (fun i => ∑ j, M n i j) = (2 : ℤ) • v := by
      funext i; simpa [Pi.smul_apply] using half i
    rw [hv, Matrix.det_updateCol_smul]
  · intro j hj
    refine ⟨v j, ?_⟩
    simpa only [B, Matrix.updateCol_ne hj, sym_entry j] using half j
  · intro hm
    have he : Even (k + 1) := by exact ⟨(k+1)/2, by omega⟩
    obtain ⟨r,hr⟩ := he
    have hr' : (k : ℤ) + 1 = (r : ℤ) + r := by exact_mod_cast hr
    refine ⟨(n : ℤ) * r + ∑ i, ∑ j, u i j, ?_⟩
    simp only [B,Matrix.updateCol_self,v,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hr']
    rw [Finset.sum_comm (f := fun i j => u j i)]
    ring

theorem four_dvd {n : ℕ} (h : n % 4 = 3) : 4 ∣ (M n).det := by
  let p : Fin n := ⟨0,by omega⟩
  have hn : Odd n := ⟨n/2,by omega⟩
  obtain ⟨B,hB,other,pivot⟩ := half_column hn p
  have allcols (j : Fin n) : 2 ∣ ∑ i, B i j := by
    by_cases hj : j = p
    · subst j; exact pivot h
    · exact other j hj
  choose w hw using allcols
  refine ⟨(B.updateRow p w).det, ?_⟩
  have hd : B.det = 2 * (B.updateRow p w).det := by
    rw [← sum_rows_det B p]
    have hv : (fun j => ∑ i, B i j) = (2 : ℤ) • w := by
      funext j; simpa [Pi.smul_apply] using hw j
    rw [hv, Matrix.det_updateRow_smul]
  rw [hB,hd]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356490.main := by
  intro ho he n
  have one : (M 1).det = 2 := by simp [M]
  have two : (M 2).det = -5 := by norm_num [Matrix.det_fin_two,M]
  have four : (M 4).det = -19 := by
    have hm : M 4 = !![(2 : ℤ),3,5,7;3,2,3,5;5,3,2,3;7,5,3,2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [M,Matrix.cons_val]
    rw [hm,Matrix.det_apply]
    decide +kernel
  by_cases hs : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4
  · rcases hs with rfl | rfl | rfl | rfl
    · rw [Matrix.det_isEmpty]; decide
    · rw [one]; decide
    · rw [two]; decide
    · rw [four]; decide
  · suffices hnp : ¬ (M n).det.natAbs.Prime by tauto
    intro hp
    rcases Nat.even_or_odd n with h | h
    · exact he n (by rcases h with ⟨k,hk⟩; omega) h hp
    · by_cases hm : n % 4 = 3
      · have hd : 4 ∣ (M n).det.natAbs := Int.natAbs_dvd_natAbs.mpr (four_dvd hm)
        rcases (Nat.dvd_prime hp).mp hd with hh | hh
        · omega
        · rw [← hh] at hp; norm_num at hp
      · obtain ⟨B,hB,-,-⟩ := half_column h (⟨0,by omega⟩ : Fin n)
        have hd : 2 ∣ (M n).det.natAbs := Int.natAbs_dvd_natAbs.mpr ⟨B.det,hB⟩
        have hh := (Nat.dvd_prime hp).mp hd
        obtain ⟨k,hk⟩ := h
        exact ho n (by omega) (by omega) (by omega)

end OMA.R_oeis_a356490_R1
