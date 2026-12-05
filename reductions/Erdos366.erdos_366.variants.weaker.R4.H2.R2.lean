import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R4
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reduction Erdos366.erdos_366.variants.weaker.R4.H2.R2 of step Erdos366.erdos_366.variants.weaker.R4.H2
-- Credit: @wwise657

/-!
# Fundamental Pell Unit Power and Divisibility-Sequence Reduction for `Erdos366.erdos_366.variants.weaker.R4.H2`

Connects the real quadratic Pell step `OMA.R_Erdos366_erdos_366_variants_weaker_R4.H2` directly to
Mathlib's `Pell.Solution₁` and `Pell.IsFundamental`:
since `A` and `B` are coprime squarefree positive integers with `1 < A * B`, the discriminant
`D = A * B` is squarefree and hence non-square in `ℤ`. Therefore every witness `(W, 2 * A * B * X * Y)`
is a positive power `ε ^ k` (`0 < k`) of the unique fundamental Pell unit `ε : Pell.Solution₁ (A * B : ℤ)`,
and by the Pell divisibility sequence law (`a.y ∣ (a ^ k).y`), `ε.y ∣ 2 * A * B * X * Y`:

* `H1` (Fundamental Pell power equation extraction, standalone provable theorem):
  any `(ε ^ k)` with `(ε ^ k).x = W` and `(ε ^ k).y = 2 * A * B * X * Y` satisfies
  `W^2 = (A * B) * (2 * A * B * X * Y)^2 + 1`.
* `H2` (Fundamental Pell unit power system with `Pell.IsFundamental ε`, `0 < k`, and
  `ε.y ∣ 2 * A * B * X * Y`).

We prove the full converse `pell_fundamental_of_h2` inside this module, certifying `R4.H2 ↔ H2`.
-/

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R4_H2_R2

/-- Fundamental Pell power equation extraction: if `(ε ^ k).x = W` and
`(ε ^ k).y = 2 * A * B * X * Y` for `ε : Pell.Solution₁ (A * B : ℤ)`, then
`W^2 = (A * B) * (2 * A * B * X * Y)^2 + 1`. -/
def H1 : Prop :=
  ∀ (A B X Y W : ℕ) (ε : Pell.Solution₁ ((A * B : ℕ) : ℤ)) (k : ℕ),
    (ε ^ k).x = (W : ℤ) →
    (ε ^ k).y = ((2 * A * B * X * Y : ℕ) : ℤ) →
    W ^ 2 = (A * B) * (2 * A * B * X * Y) ^ 2 + 1

/-- Fundamental Pell unit power formulation of `R4.H2` with `Pell.IsFundamental ε`, `0 < k`, and
the Pell divisibility sequence constraint `ε.y ∣ 2 * A * B * X * Y`. -/
def H2 : Prop :=
  ∃ (A B X Y W k : ℕ) (ε : Pell.Solution₁ ((A * B : ℕ) : ℤ)),
    0 < A ∧ 0 < B ∧ 0 < X ∧ 0 < Y ∧ 0 < k ∧
    Squarefree A ∧ Squarefree B ∧ Nat.Coprime A B ∧ 1 < A * B ∧
    Pell.IsFundamental ε ∧
    (ε ^ k).x = (W : ℤ) ∧
    (ε ^ k).y = ((2 * A * B * X * Y : ℕ) : ℤ) ∧
    ε.y ∣ ((2 * A * B * X * Y : ℕ) : ℤ) ∧
    W = 2 * A ^ 3 * Y ^ 2 + 1 ∧
    Nat.Full 2 (A ^ 2 * Y) ∧ Nat.Full 2 (B ^ 2 * X)

lemma not_isSquare_of_squarefree_gt_one {D : ℕ} (hsf : Squarefree D) (hD1 : 1 < D) :
    ¬ IsSquare (D : ℤ) := by
  rintro ⟨r, hr⟩
  have hnat : r.natAbs * r.natAbs = D := by
    have hz : ((r.natAbs * r.natAbs : ℕ) : ℤ) = (D : ℤ) := by
      rw [hr]
      push_cast
      rw [← sq, ← sq, sq_abs]
    exact Nat.cast_injective hz
  have hunit : IsUnit r.natAbs := hsf r.natAbs (hnat ▸ dvd_refl D)
  have h1 : r.natAbs = 1 := Nat.isUnit_iff.mp hunit
  rw [h1] at hnat
  omega

lemma pell_y_dvd_pow {d : ℤ} (a : Pell.Solution₁ d) (k : ℕ) : a.y ∣ (a ^ k).y := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, Pell.Solution₁.y_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_refl a.y) _) (dvd_mul_of_dvd_left ih _)

/-- Converse certifying losslessness: every witness to `R4.H2` arises as a positive power of the
unique fundamental Pell unit `ε : Pell.Solution₁ (A * B : ℤ)`. -/
theorem pell_fundamental_of_h2
    (h : OMA.R_Erdos366_erdos_366_variants_weaker_R4.H2) : H2 := by
  obtain ⟨A, B, X, Y, W, hA, hB, hX, hY, hsfA, hsfB, hcop, hAB1, hpell, hW, hf2A, hf2B⟩ := h
  have hsfD : Squarefree (A * B) := Nat.squarefree_mul_iff.mpr ⟨hcop, hsfA, hsfB⟩
  have hDpos : (0 : ℤ) < ((A * B : ℕ) : ℤ) := by exact_mod_cast (show 0 < A * B by omega)
  have hDnsq : ¬ IsSquare ((A * B : ℕ) : ℤ) := not_isSquare_of_squarefree_gt_one hsfD hAB1
  obtain ⟨ε, hε⟩ := Pell.IsFundamental.exists_of_not_isSquare hDpos hDnsq
  have hsol_mem : (⟨(W : ℤ), ((2 * A * B * X * Y : ℕ) : ℤ)⟩ : ℤ√((A * B : ℕ) : ℤ)) ∈
      unitary (ℤ√((A * B : ℕ) : ℤ)) := by
    rw [← Pell.is_pell_solution_iff_mem_unitary]
    have hpell_z : (W : ℤ) ^ 2 = ((A * B : ℕ) : ℤ) * ((2 * A * B * X * Y : ℕ) : ℤ) ^ 2 + 1 := by
      exact_mod_cast hpell
    dsimp only
    linarith
  let sol : Pell.Solution₁ ((A * B : ℕ) : ℤ) := ⟨⟨(W : ℤ), ((2 * A * B * X * Y : ℕ) : ℤ)⟩, hsol_mem⟩
  have hsol_x : sol.x = (W : ℤ) := rfl
  have hsol_y : sol.y = ((2 * A * B * X * Y : ℕ) : ℤ) := rfl
  have hWpos : 0 < W := by omega
  have hsol_xpos : 0 < sol.x := by
    rw [hsol_x]
    exact_mod_cast hWpos
  have hsol_ynonneg : 0 ≤ sol.y := by
    rw [hsol_y]
    exact Int.natCast_nonneg _
  obtain ⟨k, hk⟩ := hε.eq_pow_of_nonneg hsol_xpos hsol_ynonneg
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', pow_zero] at hk
    have hy0 : sol.y = 0 := by
      rw [hk]
      simp
    have hypos : (0 : ℤ) < ((2 * A * B * X * Y : ℕ) : ℤ) := by
      exact_mod_cast (show 0 < 2 * A * B * X * Y by positivity)
    rw [hsol_y] at hy0
    linarith
  have hkx : (ε ^ k).x = (W : ℤ) := by
    rw [← hk]
    exact hsol_x
  have hky : (ε ^ k).y = ((2 * A * B * X * Y : ℕ) : ℤ) := by
    rw [← hk]
    exact hsol_y
  have hdvd : ε.y ∣ ((2 * A * B * X * Y : ℕ) : ℤ) := by
    rw [← hky]
    exact pell_y_dvd_pow ε k
  exact ⟨A, B, X, Y, W, k, ε, hA, hB, hX, hY, hk_pos, hsfA, hsfB, hcop, hAB1,
    hε, hkx, hky, hdvd, hW, hf2A, hf2B⟩

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R4.H2 := by
  rintro hExt ⟨A, B, X, Y, W, k, ε, hA, hB, hX, hY, _, hsfA, hsfB, hcop, hAB1,
    _, hkx, hky, _, hW, hf2A, hf2B⟩
  exact ⟨A, B, X, Y, W, hA, hB, hX, hY, hsfA, hsfB, hcop, hAB1,
    hExt A B X Y W ε k hkx hky, hW, hf2A, hf2B⟩

end OMA.R_Erdos366_erdos_366_variants_weaker_R4_H2_R2
