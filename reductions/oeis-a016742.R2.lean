import OMAStatements.S_oeis_a016742
import Mathlib

/-!
# Reduction R2 of OEIS A016742

For `n ≥ 2`, a regular Hadamard matrix of order `n` exists if and only if `n` is an even square.

The forward direction (the order must be an even square) is classical and is already isolated as
`oeis-a016742.R1.H1`.  This reduction splits the open direction along the parity of the square
root `m` in `n = (2m)^2`:

* `H1` (open, the residual difficulty): every odd `o` carries a regular Hadamard matrix of order
  `(2o)^2`.  This is the Seberry–Yamada conjecture restricted to odd square roots.
* `H2` (multiplicativity): the Kronecker product of two regular Hadamard matrices is again a
  regular Hadamard matrix, so orders multiply.

`main` combines them.  Write `m = 2^k * o` with `o` odd; then
`(2m)^2 = 4^k * (2o)^2`, which is obtained by tensoring the odd-case matrix `k` times with the
order-`4` matrix `J₄ - 2I`.  The open content is thus reduced to odd square roots.

`H2` is also proved in this file (`H2_proved`), so the split loses nothing there: the only
remaining hypothesis is `H1`.
-/

namespace OMA.R_oeis_a016742_R2

open Matrix OMA.S_oeis_a016742
open scoped Kronecker

private def J4 : Matrix (Fin 4) (Fin 4) ℤ := fun i j => if i = j then -1 else 1

private lemma J4_regular : IsRegularHadamard J4 := by
  refine ⟨fun i j => ?_, ?_, 2, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · fin_cases i <;> decide
  · fin_cases j <;> decide

/-- Regularity stated for an arbitrary finite index type. -/
private def IsRH {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᵀ = (Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ) ∧
    ∃ s : ℤ, (∀ i, ∑ j, H i j = s) ∧ ∀ j, ∑ i, H i j = s

private lemma isRH_of_regular {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (h : IsRegularHadamard H) : IsRH H := by
  obtain ⟨h1, h2, s, hr, hc⟩ := h
  exact ⟨h1, by simpa using h2, s, hr, hc⟩

/-- A regular Hadamard matrix transported to `Fin n` along a bijection. -/
private lemma regular_of_isRH {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n)
    {H : Matrix ι ι ℤ} (h : IsRH H) :
    IsRegularHadamard (H.submatrix (⇑e.symm) (⇑e.symm)) := by
  obtain ⟨h1, h2, s, hr, hc⟩ := h
  have hcard : Fintype.card ι = n := by simpa using Fintype.card_congr e
  refine ⟨?_, ?_, s, ?_, ?_⟩
  · intro i j
    rw [Matrix.submatrix_apply]
    exact h1 _ _
  · have hprod : H.submatrix (⇑e.symm) (⇑e.symm) * (H.submatrix (⇑e.symm) (⇑e.symm))ᵀ
        = (Fintype.card ι : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
      rw [transpose_submatrix, submatrix_mul_equiv, h2, submatrix_smul]
      simp
    simpa [hcard] using hprod
  · intro i
    simp only [Matrix.submatrix_apply]
    rw [Equiv.sum_comp e.symm (fun j : ι => H (e.symm i) j)]
    exact hr _
  · intro j
    simp only [Matrix.submatrix_apply]
    rw [Equiv.sum_comp e.symm (fun i : ι => H i (e.symm j))]
    exact hc _

/-- The Kronecker product of two regular Hadamard matrices is regular Hadamard. -/
private lemma kronecker_isRH {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} (hA : IsRH A) (hB : IsRH B) :
    IsRH (A ⊗ₖ B) := by
  obtain ⟨hA1, hA2, sA, hAr, hAc⟩ := hA
  obtain ⟨hB1, hB2, sB, hBr, hBc⟩ := hB
  have h1 : ∀ i j, (A ⊗ₖ B) i j = 1 ∨ (A ⊗ₖ B) i j = -1 := by
    rintro ⟨i1, i2⟩ ⟨j1, j2⟩
    rw [Matrix.kronecker_apply]
    rcases hA1 i1 j1 with h | h <;> rcases hB1 i2 j2 with h' | h' <;> simp [h, h']
  have h2 : (A ⊗ₖ B) * (A ⊗ₖ B)ᵀ = (Fintype.card (ι × κ) : ℤ) • (1 : Matrix (ι × κ) (ι × κ) ℤ) := by
    rw [show (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ from (kroneckerMap_transpose (fun x y => x * y) A B).symm]
    rw [← mul_kronecker_mul, hA2, hB2, smul_kronecker, kronecker_smul, one_kronecker_one,
      smul_smul]
    rw [Fintype.card_prod]
    push_cast
    ring
  have hr : ∀ i : ι × κ, ∑ j, (A ⊗ₖ B) i j = sA * sB := by
    rintro ⟨i1, i2⟩
    rw [Fintype.sum_prod_type]
    simp only [Matrix.kronecker_apply]
    rw [← Fintype.sum_mul_sum, hAr i1, hBr i2]
  have hc : ∀ j : ι × κ, ∑ i, (A ⊗ₖ B) i j = sA * sB := by
    rintro ⟨j1, j2⟩
    rw [Fintype.sum_prod_type]
    simp only [Matrix.kronecker_apply]
    rw [← Fintype.sum_mul_sum, hAc j1, hBc j2]
  exact ⟨h1, h2, sA * sB, hr, hc⟩

/-- Odd orders: every odd `o` puts a regular Hadamard matrix on the even square `(2o)^2`. -/
def H1 : Prop :=
  ∀ o : ℕ, Odd o → ∃ H : Matrix (Fin ((2 * o) ^ 2)) (Fin ((2 * o) ^ 2)) ℤ, IsRegularHadamard H

/-- Kronecker multiplicativity: regular Hadamard matrices multiply. -/
def H2 : Prop :=
  ∀ a b : ℕ, 2 ≤ a → 2 ≤ b →
    (∃ A : Matrix (Fin a) (Fin a) ℤ, IsRegularHadamard A) →
    (∃ B : Matrix (Fin b) (Fin b) ℤ, IsRegularHadamard B) →
    ∃ C : Matrix (Fin (a * b)) (Fin (a * b)) ℤ, IsRegularHadamard C

theorem H2_proved : H2 := by
  rintro a b ha hb ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨(A ⊗ₖ B).submatrix (⇑finProdFinEquiv.symm) (⇑finProdFinEquiv.symm), ?_⟩
  exact regular_of_isRH finProdFinEquiv
    (kronecker_isRH (isRH_of_regular hA) (isRH_of_regular hB))

private lemma one_le_pow_four (k : ℕ) : 1 ≤ 4 ^ k := one_le_pow₀ (by norm_num)

/-- Transport a regular Hadamard matrix along an equality of orders. -/
private lemma isRegular_cast {a b : ℕ} (h : a = b) {H : Matrix (Fin a) (Fin a) ℤ}
    (hH : IsRegularHadamard H) :
    ∃ H' : Matrix (Fin b) (Fin b) ℤ, IsRegularHadamard H' := by
  subst h
  exact ⟨H, hH⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a016742.main := by
  intro h1 h2 n hn
  constructor
  · rintro ⟨H, hpm, hHH, s, hrow, hcol⟩
    have hentry : ∀ i k, ∑ j, H i j * H k j = if i = k then (n : ℤ) else 0 := by
      intro i k
      have := congrFun (congrFun hHH i) k
      simp only [mul_apply, transpose_apply, Matrix.smul_apply, one_apply, smul_eq_mul] at this
      rw [this]; split_ifs <;> simp
    have htot : (n : ℤ) * s ^ 2 = (n : ℤ) * n := by
      have e1 : ∑ i, ∑ k, ∑ j, H i j * H k j = ∑ j, (∑ i, H i j) * (∑ k, H k j) := by
        calc ∑ i, ∑ k, ∑ j, H i j * H k j = ∑ i, ∑ j, ∑ k, H i j * H k j := by
              refine Finset.sum_congr rfl (fun i _ => ?_); rw [Finset.sum_comm]
          _ = ∑ j, ∑ i, ∑ k, H i j * H k j := Finset.sum_comm
          _ = ∑ j, (∑ i, H i j) * (∑ k, H k j) := by
              refine Finset.sum_congr rfl (fun j _ => ?_); rw [Finset.sum_mul_sum]
      have e2 : ∑ i, ∑ k, ∑ j, H i j * H k j = (n : ℤ) * n := by
        simp only [hentry, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [e1] at e2
      simp only [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e2
      linarith
    have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hs2 : s ^ 2 = n := by
      have := mul_left_cancel₀ hn0 htot
      exact this
    have heven : Even n := by
      have h01 := hentry ⟨0, by omega⟩ ⟨1, by omega⟩
      rw [if_neg (by simp [Fin.ext_iff])] at h01
      have hz : ((∑ j, H ⟨0, by omega⟩ j * H ⟨1, by omega⟩ j : ℤ) : ZMod 2) = (n : ZMod 2) := by
        push_cast
        have : ∀ j, ((H ⟨0, by omega⟩ j : ℤ) : ZMod 2) * ((H ⟨1, by omega⟩ j : ℤ) : ZMod 2) = 1 := by
          intro j
          rcases hpm ⟨0, by omega⟩ j with h | h <;> rcases hpm ⟨1, by omega⟩ j with h' | h' <;>
            simp [h, h']
        simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [h01, Int.cast_zero] at hz
      exact (ZMod.natCast_eq_zero_iff_even).1 hz.symm
    have hseven : Even s := by
      have : Even (s ^ 2) := by rw [hs2]; exact_mod_cast heven
      exact (Int.even_pow.1 this).1
    obtain ⟨t, ht⟩ := hseven
    refine ⟨t.natAbs, ?_⟩
    have : ((n : ℕ) : ℤ) = ((2 * t.natAbs) ^ 2 : ℕ) := by
      push_cast
      rw [← hs2, ht, mul_pow, sq_abs]
      ring
    exact_mod_cast this
  · rintro ⟨m, hm⟩
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [hm] at hn
      norm_num at hn
    obtain ⟨k, o, ho, hmo⟩ := Nat.exists_eq_two_pow_mul_odd hm0
    rw [hmo] at hm
    rw [hm]
    have harith : (2 * (2 ^ k * o)) ^ 2 = 4 ^ k * (2 * o) ^ 2 := by
      have h : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [h, ← pow_mul]
      ring
    rw [harith]
    have key : ∀ k : ℕ,
        ∃ H : Matrix (Fin (4 ^ k * (2 * o) ^ 2)) (Fin (4 ^ k * (2 * o) ^ 2)) ℤ,
          IsRegularHadamard H := by
      intro k
      induction k with
      | zero =>
          obtain ⟨H0, hH0⟩ := h1 o ho
          exact isRegular_cast (by rw [pow_zero, one_mul]) hH0
      | succ k ih =>
          have ho1 : 1 ≤ o := by rcases ho with ⟨t, ht⟩; omega
          have hb : 2 ≤ 4 ^ k * (2 * o) ^ 2 := by
            have h4 : 4 ≤ (2 * o) ^ 2 := by nlinarith
            calc 2 ≤ 1 * 4 := by norm_num
              _ ≤ 4 ^ k * (2 * o) ^ 2 := Nat.mul_le_mul (one_le_pow_four k) h4
          obtain ⟨C, hC⟩ := h2 4 (4 ^ k * (2 * o) ^ 2) (by norm_num) hb ⟨J4, J4_regular⟩ ih
          exact isRegular_cast (by rw [pow_succ]; ring) hC
    exact key k

end OMA.R_oeis_a016742_R2
