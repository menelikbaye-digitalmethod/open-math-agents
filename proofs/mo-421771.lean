import OMAStatements.S_mo_421771
import Mathlib
open OMA.S_mo_421771
private theorem bound (q : ℝ) (h : 0 ≤ q) (hq : q ≤ 1-q) (d : ℕ) (f : (Fin d → ℤ) → ℝ) (hf : ∀ s, f s ≤ 1) : avg q d f ≤ 1 := by
  induction d with
  | zero => exact hf _
  | succ d ih =>
    unfold avg
    have A := mul_le_mul_of_nonneg_left (ih (fun s => f (Fin.cons 1 s)) (fun _ => hf _)) (h.trans hq)
    have B := mul_le_mul_of_nonneg_left (ih (fun s => f (Fin.cons (-1) s)) (fun _ => hf _)) h
    linarith
private theorem gap (q : ℝ) (h : 0 ≤ q) (hq : q ≤ 1-q) (d : ℕ) (f : (Fin d → ℤ) → ℝ) (hf : ∀ s, f s ≤ 1) (s : Fin d → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (hz : f s = 0) : avg q d f ≤ 1-q^d := by
  induction d with
  | zero =>
    have he : (fun _ : Fin 0 => (1:ℤ)) = s := Subsingleton.elim _ _
    simp [avg, he, hz]
  | succ d ih =>
    have ht : Fin.cons (s 0) (Fin.tail s) = s := Fin.cons_self_tail s
    have K := ih (fun t => f (Fin.cons (s 0) t)) (fun _ => hf _) (Fin.tail s) (fun i => hs i.succ) (by simpa only [ht] using hz)
    rcases hs 0 with h1|h1 <;> rw [h1] at K
    · have A := mul_le_mul_of_nonneg_left K (h.trans hq)
      have B := mul_le_mul_of_nonneg_left (bound q h hq d (fun t => f (Fin.cons (-1) t)) (fun _ => hf _)) h
      have C := mul_le_mul_of_nonneg_right hq (pow_nonneg h d)
      unfold avg
      rw [pow_succ]
      nlinarith
    · have B := mul_le_mul_of_nonneg_left K h
      have A := mul_le_mul_of_nonneg_left (bound q h hq d (fun t => f (Fin.cons 1 t)) (fun _ => hf _)) (h.trans hq)
      unfold avg
      rw [pow_succ]
      nlinarith
theorem OMA.solution : type_of% @OMA.S_mo_421771.main := by
  intro d hd q hq hhalf Ω inst w hw hsum a lim
  have H (n : ℕ) (x : Ω n) : avg q d (win (a n x)) ≤ 1-q^d := by
    let s : Fin d → ℤ := fun i => if 0 < a n x i then -1 else 1
    apply gap q hq.le (by linarith) d _ (fun t => by unfold win; split <;> norm_num) s
    · intro i; dsimp [s]; split <;> simp
    · have hn : ∑ i, s i * a n x i ≤ 0 := Finset.sum_nonpos fun i _ => by dsimp [s]; split <;> rename_i hh <;> simp_all <;> omega
      simp [win, not_lt.mpr hn]
  have E (n : ℕ) : ∑ x, w n x * avg q d (win (a n x)) ≤ 1-q^d := calc
    _ ≤ ∑ x, w n x * (1-q^d) := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (H n x) (hw n x)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  have := le_of_tendsto' lim E
  linarith [pow_pos hq d]
