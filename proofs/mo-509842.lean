import OMAStatements.S_mo_509842
import Mathlib

open Finset
private theorem blocks (g : ℕ → ℂ) (d : ℕ) (h : ∀ i, g (d+i) = g i) (q : ℕ) :
    ∑ i ∈ range (d*q), g i = (q:ℂ) * ∑ i ∈ range d, g i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Nat.add_comm, sum_range_add]
    simp_rw [h]
    rw [ih]; push_cast; ring

private theorem small (g : ℕ → ℂ) (k : ℕ) (b : ℝ) (h : ∀ i, ‖g i‖ ≤ b) :
    ‖∑ i ∈ range k, g i‖ ≤ k*b := by
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s := range k) (fun i _ => h i)

theorem OMA.solution : type_of% @OMA.S_mo_509842.main := by
  intro P D M N hD
  dsimp only
  let t : ℂ := 2 * Real.pi * Complex.I
  let z (n : ℕ) := Complex.exp ((((P.eval (n:ℤ) : ℤ) : ℂ) / (D : ℂ)) * t)
  have hd : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hn (n : ℕ) : ‖z n‖ = 1 := by
    unfold z t
    convert Complex.norm_exp_ofReal_mul_I (((P.eval (n:ℤ):ℤ):ℝ) / D * (2 * Real.pi)) using 2 <;> push_cast <;> ring_nf
  have hz (n : ℕ) : z n ^ D = 1 := by
    unfold z; rw [← Complex.exp_nat_mul]; convert Complex.exp_int_mul_two_pi_mul_I (P.eval (n:ℤ)) using 2; unfold t; field_simp
  have hone (n : ℕ) : z n = 1 ↔ (D:ℤ) ∣ P.eval (n:ℤ) := by
    unfold z; rw [Complex.exp_eq_one_iff]; constructor
    · rintro ⟨k,hk⟩
      have ht : t ≠ 0 := by unfold t; exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
      have hh := mul_right_cancel₀ ht hk
      refine ⟨k, ?_⟩
      have hj := (div_eq_iff hd).mp hh
      rw [mul_comm] at hj
      exact_mod_cast hj
    · rintro ⟨k,hk⟩; refine ⟨k, ?_⟩; rw [hk]; push_cast; dsimp [t]; field_simp
  let A (n : ℕ) : ℂ := if (D:ℤ) ∣ P.eval (n:ℤ) then D else 0
  have ha (n : ℕ) : ∑ m ∈ range D, z n ^ m = A n := by
    by_cases h : (D:ℤ) ∣ P.eval (n:ℤ)
    · simp [A,h,(hone n).2 h]
    · have hh := geom_sum_mul (z n) D
      rw [hz, sub_self] at hh
      simpa [A,h] using (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (fun e => h ((hone n).1 e)))
  have hper (n : ℕ) : A (D+n) = A n := by
    have hx := P.sub_dvd_eval_sub ((D+n:ℕ):ℤ) (n:ℤ)
    push_cast at hx
    simp at hx
    have he : (D:ℤ) ∣ P.eval ((D+n:ℕ):ℤ) ↔ (D:ℤ) ∣ P.eval (n:ℤ) := by
      push_cast
      constructor
      · intro h; simpa using dvd_sub h hx
      · intro h; simpa using dvd_add hx h
    simp only [A,he]
  let R := ((range D).filter (fun n : ℕ => (D:ℤ) ∣ P.eval (n:ℤ))).card
  have hcount : ∑ n ∈ range D, A n = (D:ℂ)*R := by
    simp [A,R, ← sum_filter, mul_comm]
  let F (m : ℕ) := ∑ n ∈ range N, z n ^ m
  have hp (i : ℕ) : F (D+i) = F i := by simp [F,pow_add,hz]
  have hF : ∑ m ∈ range D, F m = ∑ n ∈ range N, A n := by unfold F; rw [sum_comm]; simp_rw [ha]
  have hsum : (∑ m ∈ range M, ∑ n ∈ range N, Complex.exp ((((m : ℂ) * ((P.eval (n:ℤ):ℤ):ℂ)) / (D:ℂ)) * t)) = ∑ m ∈ range M, F m := by
    apply sum_congr rfl; intro m _; apply sum_congr rfl; intro n _; unfold z; rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [hsum]
  rw [← Nat.div_add_mod M D, sum_range_add, blocks F D hp, hF, ← Nat.div_add_mod N D, sum_range_add, blocks A D hper, hcount]
  simp only [Nat.div_add_mod]
  change ‖_ - _ * _ * _ * (R:ℂ)‖ ≤ _
  let X := ∑ i ∈ range (N%D), A (D*(N/D)+i)
  let Y := ∑ i ∈ range (M%D), F (D*(M/D)+i)
  have hx : ‖X‖ ≤ (N%D:ℕ)* (D:ℝ) := small _ _ _ (by intro i; simp only [A]; split <;> simp)
  have hy : ‖Y‖ ≤ (M%D:ℕ)*(N:ℝ) := small _ _ _ (by intro i; unfold F; simpa using small (fun n => z n ^ (D*(M/D)+i)) N 1 (by intro n; simp [norm_pow,hn]))
  change ‖((M/D:ℕ):ℂ) * (((N/D:ℕ):ℂ) * (D* (R:ℂ)) + X) + Y - _‖ ≤ _
  have eqn : ((M/D:ℕ):ℂ) * (((N/D:ℕ):ℂ) * (D* (R:ℂ)) + X) + Y - (M/D:ℕ) * ((N/D:ℕ):ℂ) * D * R = Y + (M/D:ℕ)*X := by ring
  rw [eqn]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, Complex.norm_natCast]; nlinarith [mul_le_mul_of_nonneg_left hx (show (0:ℝ) ≤ (M/D:ℕ) by positivity)]
