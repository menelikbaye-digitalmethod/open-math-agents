import OMAStatements.S_mo_424801
import Mathlib
open OMA.S_mo_424801
private noncomputable def c : ℕ → ℂ → ℂ
| 0, _ => 1
| k+1, z => c k z * (z-k) / (k+1)
private lemma shift (k : ℕ) (z : ℂ) : c (k+1) (z+1) = c (k+1) z + c k z := by
  induction k with
  | zero => simp [c]
  | succ k ih =>
    simp only [c, Nat.cast_succ] at ih ⊢
    rw [ih]
    have h1 : (k : ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : k+1 ≠ 0)
    have h2 : (k : ℂ)+1+1 ≠ 0 := by exact_mod_cast (by omega : k+1+1 ≠ 0)
    field_simp [h1,h2]
    <;> ring
private lemma diff (k : ℕ) : Differentiable ℂ (c k) := by
  induction k with
  | zero => exact differentiable_const _
  | succ k ih => exact (ih.mul (differentiable_id.sub (differentiable_const _))).div_const _
private noncomputable def f {n} (N : Mat n) (z : ℂ) : ℕ → Mat n
| 0 => 1
| k+1 => f N z k + c (k+1) z • N^(k+1)
private lemma recF {n} (N : Mat n) (z : ℂ) (k : ℕ) : f N (z+1) k + c k z • N^(k+1) = (1+N)*f N z k := by
  induction k with
  | zero => simp [f,c]
  | succ k ih =>
    calc
      f N (z+1) (k+1) + c (k+1) z • N^(k+2) =
          (f N (z+1) k + c k z • N^(k+1)) +
            (c (k+1) z • N^(k+1) + c (k+1) z • N^(k+2)) := by
              simp only [f, shift, add_smul, add_assoc]
              abel
      _ = (1+N)*f N z k +
            (c (k+1) z • N^(k+1) + c (k+1) z • N^(k+2)) := by rw [ih]
      _ = (1+N) * (f N z k + c (k+1) z • N^(k+1)) := by
              simp only [mul_add, add_mul, one_mul, Matrix.mul_smul]
              rw [← pow_succ']
      _ = (1+N)*f N z (k+1) := by rfl
private lemma factorF {n} (N : Mat n) (z : ℂ) (k : ℕ) : ∃ B : Mat n, Commute N B ∧ f N z k = 1 + N*B := by
  induction k with
  | zero => exact ⟨0, Commute.zero_right _, by simp [f]⟩
  | succ k ih =>
    obtain ⟨B,h,e⟩ := ih
    refine ⟨B + c (k+1) z • N^k, h.add_right (((Commute.refl N).pow_right k).smul_right _), ?_⟩
    simp [f,e,mul_add, ← pow_succ',add_assoc]
private lemma diffF {n} (N : Mat n) (k : ℕ) (i j : Fin n) :
    Differentiable ℂ (fun z => f N z k i j) := by
  induction k with
  | zero => exact differentiable_const _
  | succ k ih =>
    simp only [f, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ih.add ((diff _).mul (differentiable_const _))
theorem OMA.solution : type_of% @OMA.S_mo_424801.main := by
  intro n T hn
  let N := T-1
  obtain ⟨k,hk⟩ := hn
  have e : 1+N=T := by dsimp [N]; abel
  constructor
  · refine ⟨fun z => f N z k, ?_, ?_⟩
    · intro i j
      exact diffF N k i j
    · intro z _
      obtain ⟨B,h,hB⟩ := factorF N z k
      constructor
      · change IsUnit (f N z k)
        rw [hB]
        apply IsNilpotent.isUnit_one_add
        exact ⟨k, by rw [h.mul_pow, show N^k=0 from hk, zero_mul]⟩
      · have hh := recF N z k
        simpa [pow_succ, show N^k=0 from hk,e] using hh
  · constructor
    · rintro ⟨A,h⟩
      obtain ⟨u,hu⟩ := (h Complex.I (by simp)).1
      change ↑u = A at hu
      have hh := (h Complex.I (by simp)).2
      change A = T*A at hh
      let B : Mat n := ↑(u⁻¹)
      have hA : A * B = 1 := by rw [← hu]; exact u.val_inv
      calc
        T = T * 1 := by simp
        _ = T * (A * B) := by rw [hA]
        _ = (T*A) * B := by simp [mul_assoc]
        _ = A * B := by rw [← hh]
        _ = 1 := hA
    · rintro rfl
      exact ⟨1, fun _ _ => ⟨isUnit_one, by simp⟩⟩
