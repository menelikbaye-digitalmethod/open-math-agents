import OMAStatements.S_mo_319337
import Mathlib

-- For n = 4 the largest affine subspace of M_4(F_2) inside O(4) has dimension 3: an explicit
-- 3-dimensional example, and for the bound a translate of any direction injects into the 8
-- colours of a colouring of the 48 orthogonal matrices (both checked by decide).
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_319337
open OMA.S_mo_319337

/-- The 48 orthogonal 4 by 4 matrices over `ZMod 2`, the identity first. -/
def OL : Fin 48 → Matrix (Fin 4) (Fin 4) (ZMod 2) := ![!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0],
  !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1],
  !![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 1, 0, 0],
  !![1, 0, 0, 0; 0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0],
  !![1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0],
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0],
  !![0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0; 0, 0, 0, 1],
  !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0],
  !![0, 1, 0, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 0, 1, 0],
  !![0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0; 1, 0, 0, 0],
  !![0, 0, 1, 0; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1],
  !![0, 0, 1, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 1, 0, 0],
  !![0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1],
  !![0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1; 1, 0, 0, 0],
  !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0],
  !![0, 0, 1, 0; 0, 0, 0, 1; 0, 1, 0, 0; 1, 0, 0, 0],
  !![1, 1, 1, 0; 1, 1, 0, 1; 1, 0, 1, 1; 0, 1, 1, 1],
  !![1, 1, 1, 0; 1, 1, 0, 1; 0, 1, 1, 1; 1, 0, 1, 1],
  !![1, 1, 1, 0; 1, 0, 1, 1; 1, 1, 0, 1; 0, 1, 1, 1],
  !![1, 1, 1, 0; 1, 0, 1, 1; 0, 1, 1, 1; 1, 1, 0, 1],
  !![1, 1, 1, 0; 0, 1, 1, 1; 1, 1, 0, 1; 1, 0, 1, 1],
  !![1, 1, 1, 0; 0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 1],
  !![0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0],
  !![0, 0, 0, 1; 1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0],
  !![0, 0, 0, 1; 0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0],
  !![0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0],
  !![0, 0, 0, 1; 0, 0, 1, 0; 1, 0, 0, 0; 0, 1, 0, 0],
  !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0],
  !![1, 1, 0, 1; 1, 1, 1, 0; 1, 0, 1, 1; 0, 1, 1, 1],
  !![1, 1, 0, 1; 1, 1, 1, 0; 0, 1, 1, 1; 1, 0, 1, 1],
  !![1, 1, 0, 1; 1, 0, 1, 1; 1, 1, 1, 0; 0, 1, 1, 1],
  !![1, 1, 0, 1; 1, 0, 1, 1; 0, 1, 1, 1; 1, 1, 1, 0],
  !![1, 1, 0, 1; 0, 1, 1, 1; 1, 1, 1, 0; 1, 0, 1, 1],
  !![1, 1, 0, 1; 0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 1, 0],
  !![1, 0, 1, 1; 1, 1, 1, 0; 1, 1, 0, 1; 0, 1, 1, 1],
  !![1, 0, 1, 1; 1, 1, 1, 0; 0, 1, 1, 1; 1, 1, 0, 1],
  !![1, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0; 0, 1, 1, 1],
  !![1, 0, 1, 1; 1, 1, 0, 1; 0, 1, 1, 1; 1, 1, 1, 0],
  !![1, 0, 1, 1; 0, 1, 1, 1; 1, 1, 1, 0; 1, 1, 0, 1],
  !![1, 0, 1, 1; 0, 1, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0],
  !![0, 1, 1, 1; 1, 1, 1, 0; 1, 1, 0, 1; 1, 0, 1, 1],
  !![0, 1, 1, 1; 1, 1, 1, 0; 1, 0, 1, 1; 1, 1, 0, 1],
  !![0, 1, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0; 1, 0, 1, 1],
  !![0, 1, 1, 1; 1, 1, 0, 1; 1, 0, 1, 1; 1, 1, 1, 0],
  !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 1, 0; 1, 1, 0, 1],
  !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0]]
/-- A colouring of the list `OL`; the identity gets its own colour 7. -/
def colr : Fin 48 → Fin 8 := ![7, 2, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 2, 3, 1, 2, 2, 3, 3, 2, 1, 1, 3, 4, 2, 2, 5, 4, 4, 5, 5, 2, 4, 5, 2, 2, 6, 6, 2, 6, 4, 6, 2, 2, 6, 5, 0]


/-- Three matrices spanning a 3-dimensional space `V` with `1 + V` inside `O(4)`. -/
def E : Fin 3 → Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  ![!![1, 1, 0, 0; 1, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 1, 1; 0, 0, 1, 1; 1, 1, 0, 0; 1, 1, 0, 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 1; 0, 0, 1, 1]]

theorem E_orth : ∀ x y z : ZMod 2,
    (x • E 0 + y • E 1 + z • E 2 + 1) * (x • E 0 + y • E 1 + z • E 2 + 1).transpose = 1 := by
  decide +kernel

theorem E_indep : LinearIndependent (ZMod 2) E := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have key : ∀ x y z : ZMod 2, x • E 0 + y • E 1 + z • E 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
    decide +kernel
  obtain ⟨h0, h1, h2⟩ := key _ _ _ hg
  intro i
  fin_cases i <;> assumption

set_option synthInstance.maxSize 200000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 4000000 in
theorem stepA_rows : ∀ a0 a1 a2 a3 : ZMod 2, a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 = 1 →
    ∀ b0 b1 b2 b3 : ZMod 2, b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3 = 1 →
      a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 = 0 →
    ∀ c0 c1 c2 c3 : ZMod 2, c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 = 1 →
      a0 * c0 + a1 * c1 + a2 * c2 + a3 * c3 = 0 → b0 * c0 + b1 * c1 + b2 * c2 + b3 * c3 = 0 →
    ∀ d0 d1 d2 d3 : ZMod 2, d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3 = 1 →
      a0 * d0 + a1 * d1 + a2 * d2 + a3 * d3 = 0 → b0 * d0 + b1 * d1 + b2 * d2 + b3 * d3 = 0 →
      c0 * d0 + c1 * d1 + c2 * d2 + c3 * d3 = 0 →
    ∃ i : Fin 48, OL i = !![a0, a1, a2, a3; b0, b1, b2, b3; c0, c1, c2, c3; d0, d1, d2, d3] := by
  decide +kernel

theorem mul_tr_apply (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) (r s : Fin 4) :
    (M * M.transpose) r s = M r 0 * M s 0 + M r 1 * M s 1 + M r 2 * M s 2 + M r 3 * M s 3 := by
  simp [Matrix.mul_apply, Fin.sum_univ_four]

theorem orth_mem (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) (h : M * M.transpose = 1) :
    ∃ i : Fin 48, OL i = M := by
  have h' : ∀ r s : Fin 4, M r 0 * M s 0 + M r 1 * M s 1 + M r 2 * M s 2 + M r 3 * M s 3
      = (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) r s := by
    intro r s
    rw [← mul_tr_apply, h]
  obtain ⟨i, hi⟩ := stepA_rows (M 0 0) (M 0 1) (M 0 2) (M 0 3) ((h' 0 0).trans (by decide))
    (M 1 0) (M 1 1) (M 1 2) (M 1 3) ((h' 1 1).trans (by decide)) ((h' 0 1).trans (by decide))
    (M 2 0) (M 2 1) (M 2 2) (M 2 3) ((h' 2 2).trans (by decide)) ((h' 0 2).trans (by decide))
      ((h' 1 2).trans (by decide))
    (M 3 0) (M 3 1) (M 3 2) (M 3 3) ((h' 3 3).trans (by decide)) ((h' 0 3).trans (by decide))
      ((h' 1 3).trans (by decide)) ((h' 2 3).trans (by decide))
  refine ⟨i, hi.trans ?_⟩
  ext r s
  fin_cases r <;> fin_cases s <;> rfl

/-- Orthogonality written out entry by entry. -/
def orthE (N : Matrix (Fin 4) (Fin 4) (ZMod 2)) : Prop :=
  ∀ r s : Fin 4, N r 0 * N s 0 + N r 1 * N s 1 + N r 2 * N s 2 + N r 3 * N s 3 =
    if r = s then 1 else 0

instance (N : Matrix (Fin 4) (Fin 4) (ZMod 2)) : Decidable (orthE N) := by
  unfold orthE; infer_instance

theorem orthE_of (N : Matrix (Fin 4) (Fin 4) (ZMod 2)) (h : N * N.transpose = 1) : orthE N := by
  intro r s
  rw [← mul_tr_apply, h, Matrix.one_apply]

theorem pair_ok : ∀ i j : Fin 48, colr i = colr j → i ≠ j → ¬ orthE (OL i + OL j + 1) := by
  decide +kernel

theorem upper (k : ℕ) (W : AffineSubspace (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)))
    (hne : (W : Set (Matrix (Fin 4) (Fin 4) (ZMod 2))).Nonempty)
    (horth : ∀ A ∈ W, A * A.transpose = 1)
    (hk : Module.finrank (ZMod 2) W.direction = k) : k ≤ 3 := by
  classical
  obtain ⟨A, hA⟩ := hne
  have hAA : A * A.transpose = 1 := horth A hA
  have hAtA : A.transpose * A = 1 := mul_eq_one_comm.mp hAA
  have key : ∀ v ∈ W.direction,
      (A.transpose * (v + A)) * (A.transpose * (v + A)).transpose = 1 := by
    intro v hv
    have h1 := horth _ (AffineSubspace.vadd_mem_of_mem_direction hv hA)
    rw [vadd_eq_add] at h1
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc A.transpose * (v + A) * ((v + A).transpose * A)
        = A.transpose * ((v + A) * (v + A).transpose) * A := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one, hAtA]
  have hN : ∀ v, A.transpose * (v + A) = A.transpose * v + 1 := by
    intro v
    rw [Matrix.mul_add, hAtA]
  let φ : W.direction → Fin 48 := fun v => Classical.choose (orth_mem _ (key v.1 v.2))
  have hφ : ∀ v : W.direction, OL (φ v) = A.transpose * v.1 + 1 := fun v =>
    (Classical.choose_spec (orth_mem _ (key v.1 v.2))).trans (hN v.1)
  have hinj : Function.Injective (fun v : W.direction => colr (φ v)) := by
    intro v w hvw
    by_contra hvw'
    have hφne : φ v ≠ φ w := by
      intro he
      apply hvw'
      have h3 : A.transpose * v.1 = A.transpose * w.1 :=
        add_right_cancel ((hφ v).symm.trans ((congrArg OL he).trans (hφ w)))
      have h4 := congrArg (fun X => A * X) h3
      simp only [← Matrix.mul_assoc, hAA, Matrix.one_mul] at h4
      exact Subtype.ext h4
    have hsum : v.1 + w.1 ∈ W.direction := W.direction.add_mem v.2 w.2
    have hO := key _ hsum
    rw [hN] at hO
    have h11 : (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) + 1 = 0 := by decide
    have heq : OL (φ v) + OL (φ w) + 1 = A.transpose * (v.1 + w.1) + 1 := by
      rw [hφ v, hφ w, Matrix.mul_add]
      calc A.transpose * v.1 + 1 + (A.transpose * w.1 + 1) + 1
          = A.transpose * v.1 + A.transpose * w.1 + ((1 + 1) + 1) := by abel
        _ = A.transpose * v.1 + A.transpose * w.1 + 1 := by rw [h11, zero_add]
    have hE : orthE (OL (φ v) + OL (φ w) + 1) := by
      rw [heq]
      exact orthE_of _ hO
    exact pair_ok (φ v) (φ w) hvw hφne hE
  have hcard := Nat.card_le_card_of_injective _ hinj
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hk, Nat.card_eq_fintype_card,
    Fintype.card_fin] at hcard
  by_contra hlt
  have h4 : 4 ≤ k := by omega
  have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h4
  omega

theorem lower : 3 ∈ {k : ℕ | ∃ W : AffineSubspace (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)),
    (W : Set (Matrix (Fin 4) (Fin 4) (ZMod 2))).Nonempty ∧
    (∀ A ∈ W, A * A.transpose = 1) ∧ Module.finrank (ZMod 2) W.direction = k} := by
  refine ⟨AffineSubspace.mk' 1 (Submodule.span (ZMod 2) (Set.range E)),
    AffineSubspace.mk'_nonempty _ _, ?_, ?_⟩
  · intro A hA
    rw [AffineSubspace.mem_mk', vsub_eq_sub] at hA
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hA
    rw [Fin.sum_univ_three] at hc
    have hA' : A = c 0 • E 0 + c 1 • E 1 + c 2 • E 2 + 1 := by
      rw [hc, sub_add_cancel]
    rw [hA']
    exact E_orth _ _ _
  · rw [AffineSubspace.direction_mk', finrank_span_eq_card E_indep, Fintype.card_fin]

theorem solution : IsGreatest {k : ℕ | ∃ W : AffineSubspace (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)),
    (W : Set (Matrix (Fin 4) (Fin 4) (ZMod 2))).Nonempty ∧
    (∀ A ∈ W, A * A.transpose = 1) ∧ Module.finrank (ZMod 2) W.direction = k} 3 :=
  ⟨lower, fun k ⟨W, hne, horth, hk⟩ => upper k W hne horth hk⟩

end OMA.P_mo_319337

theorem OMA.solution : type_of% @OMA.S_mo_319337.main := OMA.P_mo_319337.solution
