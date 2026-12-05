import OMAStatements.S_mo_182845
import Mathlib

/-!
# The transfer matrix count of rooted alternating words

Write `T` for the transfer matrix and `K = 1 - X T`.

* `cnt n u v`, the number of move sequences of length `n` read from the state `u` that end in
  the state `v`, is the entry `(T^n) u v` (`cnt_eq_pow`): split a sequence into its first move
  and the rest.
* Hence `number n` is the sum over the admissible roots `a` and the accepting states `u` of
  `(T^n) (a, ∅) u` (`number_eq`).
* The matrix `G` of the power series `∑ n, (T^n) u v X^n` satisfies `K * G = 1` (`exists_G`), so
  `adjugate K = adjugate K * (K * G) = det K • G`.
* The constant coefficient of `det K` is the determinant of the constant coefficients of `K`,
  which form the identity matrix.
-/

namespace OMA.B182845

open OMA.S_mo_182845 Finset Matrix

variable {r s : ℕ}

/-- The number of move sequences of length `n` read from `u` that end in `v`. -/
def cnt (canonical : Bool) (n : ℕ) (u v : State r s) : ℚ :=
  ∑ w : Fin n → Move r s, if readWord canonical n u w = some v then 1 else 0

theorem transfer_apply (canonical : Bool) (u v : State r s) :
    transfer r s canonical u v =
      ∑ e : Move r s, if legal canonical u e ∧ advance u e = v then 1 else 0 :=
  rfl

theorem cnt_zero (canonical : Bool) (u v : State r s) :
    cnt canonical 0 u v = (1 : Matrix (State r s) (State r s) ℚ) u v := by
  unfold cnt
  by_cases h : u = v <;> simp [readWord, Matrix.one_apply, h]

theorem cnt_succ (canonical : Bool) (n : ℕ) (u v : State r s) :
    cnt canonical (n + 1) u v =
      ∑ e : Move r s, if legal canonical u e then cnt canonical n (advance u e) v else 0 := by
  unfold cnt
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Move r s)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  have key : ∀ w' : Fin n → Move r s,
      readWord canonical (n + 1) u ((Fin.consEquiv (fun _ : Fin (n + 1) => Move r s)) (e, w')) =
        if legal canonical u e then readWord canonical n (advance u e) w' else none := by
    intro w'
    show readWord canonical (n + 1) u (Fin.cons e w') = _
    rw [readWord, Fin.cons_zero, Fin.tail_cons]
  simp only [key]
  by_cases h : legal canonical u e = true
  · simp [h]
  · simp [h]

theorem cnt_eq_pow (canonical : Bool) : ∀ (n : ℕ) (u v : State r s),
    cnt canonical n u v = ((transfer r s canonical) ^ n) u v := by
  intro n
  induction n with
  | zero =>
    intro u v
    rw [cnt_zero, pow_zero]
  | succ n ih =>
    intro u v
    rw [cnt_succ, pow_succ', Matrix.mul_apply]
    simp only [transfer_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [ih]
    by_cases h : legal canonical u e = true
    · simp [h]
    · simp [h]

theorem number_eq (m : ℕ) (canonical : Bool) (n : ℕ) :
    (number r s m canonical n : ℚ) =
      ∑ a : Fin r, if starts canonical a then
        ∑ u : State r s, if finishes m a u then ((transfer r s canonical) ^ n) (a, ∅) u else 0
        else 0 := by
  unfold number
  push_cast
  apply Finset.sum_congr rfl
  intro a _
  by_cases hs : starts canonical a = true
  · rw [if_pos hs, if_pos hs]
    have h1 : ∀ w : Fin n → Move r s,
        (if (readWord canonical n (a, ∅) w).any (finishes m a) = true then (1 : ℚ) else 0) =
          ∑ u : State r s, if finishes m a u = true then
            (if readWord canonical n (a, ∅) w = some u then (1 : ℚ) else 0) else 0 := by
      intro w
      cases hw : readWord canonical n (a, ∅) w with
      | none => simp
      | some v =>
        rw [Finset.sum_eq_single v]
        · simp
        · intro u _ hu
          have hne : ¬ (some v = some u) := fun h => hu (Option.some.inj h).symm
          simp [hne]
        · intro h
          exact absurd (Finset.mem_univ v) h
    simp only [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hf : finishes m a u = true
    · simp only [hf, if_true]
      exact cnt_eq_pow canonical n (a, ∅) u
    · simp [hf]
  · rw [if_neg hs, if_neg hs]

/-- The matrix of the generating functions of the powers of `T` inverts `1 - X T`. -/
theorem exists_G (canonical : Bool) :
    ∃ G : Matrix (State r s) (State r s) (PowerSeries ℚ),
      (∀ u v n, PowerSeries.coeff n (G u v) = ((transfer r s canonical) ^ n) u v) ∧
      system r s canonical * G = 1 := by
  refine ⟨Matrix.of fun u v => PowerSeries.mk fun n => ((transfer r s canonical) ^ n) u v,
    fun u v n => by simp, ?_⟩
  have hK : system r s canonical =
      1 - (PowerSeries.X : PowerSeries ℚ) • (transfer r s canonical).map PowerSeries.C := rfl
  rw [hK, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  ext u v n
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, Matrix.mul_apply]
  cases n with
  | zero =>
    by_cases h : u = v <;> simp [Matrix.one_apply, h]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [Matrix.of_apply, PowerSeries.coeff_mk, map_sum, Matrix.map_apply,
      PowerSeries.coeff_C_mul]
    rw [pow_succ', Matrix.mul_apply, sub_self]
    by_cases h : u = v <;> simp [Matrix.one_apply, h, PowerSeries.coeff_one]

end OMA.B182845

open OMA.S_mo_182845 OMA.B182845 Finset Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_182845.main := by
  intro r s m canonical
  show PowerSeries.constantCoeff (system r s canonical).det = 1 ∧
    (system r s canonical).det * (PowerSeries.mk fun n => (number r s m canonical n : ℚ)) =
      ∑ a : Fin r, if starts canonical a then
        ∑ u : State r s, if finishes m a u then (system r s canonical).adjugate (a, ∅) u else 0
        else 0
  constructor
  · rw [RingHom.map_det]
    have hK1 : (PowerSeries.constantCoeff (R := ℚ)).mapMatrix (system r s canonical) = 1 := by
      ext u v
      by_cases h : u = v <;> simp [system, Matrix.one_apply, h]
    rw [hK1, Matrix.det_one]
  · obtain ⟨G, hG, hKG⟩ := exists_G (r := r) (s := s) canonical
    have hadj : (system r s canonical).adjugate = (system r s canonical).det • G := by
      calc (system r s canonical).adjugate
          = (system r s canonical).adjugate * (system r s canonical * G) := by
            rw [hKG, Matrix.mul_one]
        _ = ((system r s canonical).adjugate * system r s canonical) * G := by
            rw [Matrix.mul_assoc]
        _ = (system r s canonical).det • G := by
            rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    have hmk : (PowerSeries.mk fun n => (number r s m canonical n : ℚ)) =
        ∑ a : Fin r, if starts canonical a then
          ∑ u : State r s, if finishes m a u then G (a, ∅) u else 0 else 0 := by
      ext n
      rw [PowerSeries.coeff_mk, number_eq, map_sum]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hs : starts canonical a = true
      · rw [if_pos hs, if_pos hs, map_sum]
        apply Finset.sum_congr rfl
        intro u _
        by_cases hf : finishes m a u = true
        · rw [if_pos hf, if_pos hf, hG]
        · rw [if_neg hf, if_neg hf, map_zero]
      · rw [if_neg hs, if_neg hs, map_zero]
    rw [hmk, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hs : starts canonical a = true
    · rw [if_pos hs, if_pos hs, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hf : finishes m a u = true
      · rw [if_pos hf, if_pos hf, hadj, Matrix.smul_apply, smul_eq_mul]
      · rw [if_neg hf, if_neg hf, mul_zero]
    · rw [if_neg hs, if_neg hs, mul_zero]
