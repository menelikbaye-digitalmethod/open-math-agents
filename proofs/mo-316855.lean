import OMAStatements.S_mo_316855
import Mathlib

open OMA.S_mo_316855
open scoped BigOperators

private theorem barrier_pos_aux (p N t : ℕ) (ht : 0 < t) (hu : t ≤ p*N) : 0 < barrier p N t := by
  unfold barrier
  apply mul_pos
  · exact_mod_cast ht
  · apply sub_pos.mpr
    exact_mod_cast (show t < p*N+1 by omega)

private theorem interp_aux {p N : ℕ} (b : Fin p) (i : Fin N) :
    ((N:ℝ)-i.val)/((N:ℝ)+1) * barrier p N (b.val*N) +
    ((i.val:ℝ)+1)/((N:ℝ)+1) * barrier p N (b.val*N+N+1) =
      barrier p N (coord b i) - ((i.val:ℝ)+1)*((N:ℝ)-i.val) := by
  unfold barrier coord
  push_cast
  field_simp
  <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_316855.main := by
  intro d p N hd hp hN h hh J w hw hsum htest z v hv hne heq
  classical
  have crange (b : Fin p) (i : Fin N) : 0 < coord b i ∧ coord b i ≤ p*N := by
    have hb := Nat.mul_le_mul_right N (Nat.succ_le_of_lt b.isLt)
    have hi := i.isLt
    rw [Nat.succ_mul] at hb
    unfold coord
    omega
  have bp (b : Fin p) (i : Fin N) : 0 < barrier p N (coord b i) :=
    barrier_pos_aux p N _ (crange b i).1 (crange b i).2
  let F : Fin d × Fin p × Fin N → ℝ := fun x => ‖v x.1 (coord x.2.1 x.2.2)‖ / barrier p N (coord x.2.1 x.2.2)
  obtain ⟨a₀,b₀,i₀,h₀⟩ := hne
  obtain ⟨x, hx, hm⟩ := Finset.exists_max_image Finset.univ F (show (Finset.univ : Finset (Fin d × Fin p × Fin N)).Nonempty from ⟨(a₀,b₀,i₀), Finset.mem_univ _⟩)
  let M := F x
  have hM : 0 < M := lt_of_lt_of_le (div_pos (norm_pos_iff.mpr h₀) (bp b₀ i₀)) (hm _ (Finset.mem_univ (a₀,b₀,i₀)))
  have hbound (a : Fin d) (b : Fin p) (i : Fin N) : ‖v a (coord b i)‖ ≤ M * barrier p N (coord b i) :=
    (div_le_iff₀ (bp b i)).mp (hm (a,b,i) (Finset.mem_univ _))
  have hall (a : Fin d) (t : ℕ) (ht : t ≤ p*N+1) : ‖v a t‖ ≤ M * barrier p N t := by
    rcases t with _ | t
    · simp [barrier, (hv a).1]
    by_cases he : t+1 = p*N+1
    · rw [he, (hv a).2]
      simp [barrier]
    have ht' : t < p*N := by omega
    have hdiv : t / N < p := (Nat.div_lt_iff_lt_mul hN).2 ht'
    let b : Fin p := ⟨t/N,hdiv⟩
    let i : Fin N := ⟨t%N,Nat.mod_lt _ hN⟩
    have hc : coord b i = t+1 := by
      unfold coord b i
      change t/N*N+t%N+1 = t+1
      have hn := Nat.mod_add_div t N
      rw [Nat.mul_comm N] at hn
      omega
    simpa only [hc] using hbound a b i
  rcases x with ⟨a,b,i⟩
  have hEq : ‖v a (coord b i)‖ = M * barrier p N (coord b i) := by
    apply (div_eq_iff (ne_of_gt (bp b i))).mp
    rfl
  let L : ℝ := ((N:ℝ)-i.val)/((N:ℝ)+1)
  let R : ℝ := ((i.val:ℝ)+1)/((N:ℝ)+1)
  have hL : 0 ≤ L := by
    have hi : (i.val:ℝ) ≤ N := by exact_mod_cast i.isLt.le
    dsimp [L]
    positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let S : ℝ := ∑ j, |green h i j| * w j * barrier p N (coord b j)
  have hleft : b.val*N ≤ p*N+1 := by
    have := Nat.mul_le_mul_right N b.isLt.le
    omega
  have hright : b.val*N+N+1 ≤ p*N+1 := by
    have hh' := Nat.mul_le_mul_right N (Nat.succ_le_of_lt b.isLt)
    rw [Nat.succ_mul] at hh'
    omega
  have hinner (k : Fin d) : ‖∑ j, ((green h i j * w j : ℝ) : ℂ) * v k (coord b j)‖ ≤ M*S := by
    calc
      _ ≤ ∑ j, ‖((green h i j * w j : ℝ) : ℂ) * v k (coord b j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, M * (|green h i j| * w j * barrier p N (coord b j)) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw j)]
        convert mul_le_mul_of_nonneg_left (hbound k b j) (mul_nonneg (abs_nonneg (green h i j)) (hw j)) using 1 <;> ring
      _ = M*S := by simp [S, Finset.mul_sum]
  have houter : ‖∑ k, (J a k : ℂ) * ∑ j, ((green h i j * w j : ℝ) : ℂ) * v k (coord b j)‖ ≤ M*((∑ k, |J a k|)*S) := by
    calc
      _ ≤ ∑ k, ‖(J a k : ℂ) * ∑ j, ((green h i j * w j : ℝ) : ℂ) * v k (coord b j)‖ := norm_sum_le _ _
      _ ≤ ∑ k, |J a k| * (M*S) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hinner k) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hact : ‖action J h w v a b i‖ ≤ L*(M*barrier p N (b.val*N)) + R*(M*barrier p N (b.val*N+N+1)) + M*((∑ k, |J a k|)*S) := by
    unfold action
    change ‖(L:ℂ) * v a (b.val*N) + (R:ℂ) * v a (b.val*N+N+1) + _‖ ≤ _
    refine (norm_add_le _ _).trans (add_le_add ?_ houter)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL]
      exact mul_le_mul_of_nonneg_left (hall a _ hleft) hL
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
      exact mul_le_mul_of_nonneg_left (hall a _ hright) hR
  have hsmall : ‖action J h w v a b i‖ < M * barrier p N (coord b i) := by
    apply hact.trans_lt
    have hi := interp_aux b i (p := p)
    change L * _ + R * _ = _ at hi
    have hs := mul_lt_mul_of_pos_left (htest a b i) hM
    change M * ((∑ k, |J a k|)*S) < _ at hs
    nlinarith [congrArg (fun y : ℝ => M*y) hi]
  rw [← heq a b i, norm_mul, hEq] at hsmall
  exact lt_of_mul_lt_mul_right (by simpa only [one_mul] using hsmall) (mul_nonneg hM.le (bp b i).le)
