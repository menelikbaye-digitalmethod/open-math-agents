import OMAStatements.S_oeis_a356491

/-! Primality of prime Toeplitz permanents, split by parity of the order.
The odd-order case follows from a determinant computation over the field of two elements.
Credit: @dvelkow. -/

namespace OMA.R_oeis_a356491_R1

open OMA.S_oeis_a356491 Matrix

/-- Even orders divisible by four. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n % 4 = 0 → ¬ (M n).permanent.natAbs.Prime

/-- Even orders with odd half-size, beyond the prime at order two. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → n % 4 = 2 → ¬ (M n).permanent.natAbs.Prime

theorem diag_entry (n : ℕ) (i : Fin n) : M n i i = 2 := by
  simp [M, Nat.nth_prime_zero_eq_two]

theorem parity (n : ℕ) : ((M n).permanent : ZMod 2) = 1 + (n : ZMod 2) := by
  let A : Matrix (Fin n) (Fin n) (ZMod 2) := (M n).map (Int.castRingHom (ZMod 2))
  have hdet : ((M n).permanent : ZMod 2) = A.det := by
    rw [Matrix.det_apply, Matrix.permanent]
    push_cast
    apply Finset.sum_congr rfl
    intro σ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp [h, A]
    · simp [h, A, ZMod.neg_eq_self_mod_two]
  have hA : A = 1 + Matrix.replicateCol Unit (fun _ : Fin n => (1 : ZMod 2)) * Matrix.replicateRow Unit (fun _ : Fin n => (1 : ZMod 2)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [A, Matrix.mul_apply, diag_entry, Matrix.replicateCol, Matrix.replicateRow] <;> decide
    · let d := ((i : ℤ) - j).natAbs
      have hd : 0 < d := by
        have hn : (i : ℤ) ≠ (j : ℤ) := by exact_mod_cast (Fin.val_ne_of_ne h)
        exact Nat.pos_of_ne_zero (fun he => hn (sub_eq_zero.mp (Int.natAbs_eq_zero.mp he)))
      have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime d
      have hgt := Nat.nth_strictMono Nat.infinite_setOfPred_prime hd
      rw [Nat.nth_prime_zero_eq_two] at hgt
      obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
      change ((Nat.nth Nat.Prime d : ℕ) : ZMod 2) = _
      rw [hk]
      simp [Matrix.mul_apply, h, Matrix.replicateCol, Matrix.replicateRow, show (2 : ZMod 2) = 0 by decide]
  rw [hdet, hA, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct]

theorem lower_bound (n : ℕ) : (2 : ℤ)^n ≤ (M n).permanent := by
  have hn (σ : Equiv.Perm (Fin n)) : 0 ≤ ∏ i, M n (σ i) i :=
    Finset.prod_nonneg fun i _ => Int.natCast_nonneg _
  have ht := Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin n) => ∏ i, M n (σ i) i)
    (fun σ _ => hn σ) (Finset.mem_univ (1 : Equiv.Perm (Fin n)))
  simpa [Matrix.permanent, diag_entry] using ht

theorem odd_composite : ∀ n : ℕ, 3 ≤ n → Odd n → ¬ (M n).permanent.natAbs.Prime := by
  intro n hn ho hp
  obtain ⟨k, hk⟩ := ho
  have hz := parity n
  have z : ((M n).permanent : ZMod 2) = 0 := by
    rw [hz, hk]
    push_cast
    have htwo : (2 : ZMod 2) = 0 := by decide
    rw [htwo, zero_mul, zero_add]
    decide
  have dvdz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z
  have hd : 2 ∣ (M n).permanent.natAbs := by exact_mod_cast (Int.natAbs_dvd_natAbs.mpr dvdz)
  have eq := (Nat.dvd_prime hp).mp hd
  have hb := lower_bound n
  have hpow : (2 : ℤ)^3 ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn
  norm_num at hpow
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356491.main := by
  intro hzero htwo n
  have one : (M 1).permanent = 2 := by rw [Matrix.permanent_unique (M 1), diag_entry]
  have two : (M 2).permanent = 13 := by
    have mat : M 2 = !![(2 : ℤ),3;3,2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [M, Matrix.of_apply, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Matrix.cons_val]
    rw [mat]
    decide +kernel
  by_cases hsmall : n ≤ 2
  · interval_cases n
    · rw [Matrix.permanent_isEmpty]
      decide
    · rw [one]
      decide
    · rw [two]
      decide
  · have hlarge : ¬ (M n).permanent.natAbs.Prime := by
      rcases Nat.even_or_odd n with h | h
      · obtain ⟨k, hk⟩ := h
        by_cases h4 : n % 4 = 0
        · exact hzero n (by omega) h4
        · exact htwo n (by omega) (by omega)
      · exact odd_composite n (by omega) h
    simp [hlarge, show n ≠ 1 by omega, show n ≠ 2 by omega]

end OMA.R_oeis_a356491_R1
