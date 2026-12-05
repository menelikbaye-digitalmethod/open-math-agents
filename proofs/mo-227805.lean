import OMAStatements.S_mo_227805

namespace SquareMoments

def H (s : ℝ) : ℝ := 1 + 2*s + 2*s^2

noncomputable def K (U : ℝ) (z : ℂ) : ℝ := 1 + (3/2) * (H (U * Complex.normSq z) / H U) * z.re +
    ((1 + U * Complex.normSq z) / (1 + U)) * (z^2).re + (1/2) * (z^3).re

theorem kernel_bound (U : ℝ) (hU : 0 ≤ U) (z : ℂ) (ht : Complex.normSq z ≤ 1) :
    (7/16 : ℝ) * (1 - Complex.normSq z) ≤ K U z := by
  let t := Complex.normSq z
  let x := z.re
  let k := U / (1 + U)
  let l := 1 / H U
  let m := 2 * U^2 / H U
  let B := (1 + U*t) / (1+U)
  have hH : 0 < H U := by unfold H; positivity
  have hD : 0 < 1 + U := by positivity
  have hk : 0 ≤ k := div_nonneg hU hD.le
  have hk1 : k ≤ 1 := by dsimp [k]; apply (div_le_iff₀ hD).2; linarith
  have hl : 0 ≤ l := div_nonneg (by norm_num) hH.le
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hmk : m ≤ k := by
    apply (div_le_div_iff₀ hH hD).2
    unfold H
    nlinarith
  have hlk : l ≤ 1-k := by
    change 1 / H U ≤ 1 - U/(1+U)
    rw [show 1-U/(1+U) = 1/(1+U) by field_simp; ring]
    apply (div_le_div_iff₀ hH hD).2
    unfold H
    nlinarith [sq_nonneg U]
  have ht0 : 0 ≤ t := Complex.normSq_nonneg _
  have ht1 : t ≤ 1 := ht
  have hxx : x^2 ≤ t := by dsimp [x,t]; rw [Complex.normSq_apply]; nlinarith [sq_nonneg z.im]
  have hx₁ : x ≤ 1 := by nlinarith [sq_nonneg (x-1)]
  have hx₂ : -1 ≤ x := by nlinarith [sq_nonneg (x+1)]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have htB : 1-t*B = (1-t)*(1+k*t) := by dsimp [B,k]; field_simp; ring
  have hA : H (U*t)/H U - t = (1-t)*(l-m*t) := by
    dsimp [l,m]; field_simp [hH.ne']; unfold H; ring
  have hre₂ : (z^2).re = 2*x^2-t := by
    dsimp [x,t]; simp [pow_two, Complex.mul_re, Complex.normSq_apply]; ring
  have hre₃ : (z^3).re = 4*x^3-3*t*x := by
    dsimp [x,t]; simp [pow_succ, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]; ring
  have identity : K U z = (1-t)*(1+k*t+(3/2)*(l-m*t)*x)+2*x^2*(B+x) := by
    change 1+(3/2)*(H (U*t)/H U)*x+B*(z^2).re+(1/2)*(z^3).re = _
    rw [hre₂, hre₃, show H (U*t)/H U = t+(1-t)*(l-m*t) by linarith]
    linarith only [htB]
  rw [identity]
  change 7/16*(1-t) ≤ _
  have hrem : 0 ≤ 1-t := sub_nonneg.mpr ht1
  rcases le_total 0 x with hx | hx
  · have hxbound : (l-m*t)*x ≥ -(k*t) := by
      have mt : m*t ≤ k*t := mul_le_mul_of_nonneg_right hmk ht0
      have mtx : m*t*x ≤ m*t*1 := mul_le_mul_of_nonneg_left hx₁ (mul_nonneg hm ht0)
      nlinarith only [mt, mtx, mul_nonneg hl hx]
    have kbound : k*t ≤ 1 := (mul_le_mul_of_nonneg_right hk1 ht0).trans (by linarith)
    have hbr : 7/16 ≤ 1+k*t+(3/2)*(l-m*t)*x := by linarith
    have h := mul_le_mul_of_nonneg_left hbr hrem
    nlinarith only [h, mul_nonneg (sq_nonneg x) (add_nonneg hB hx)]
  · have bdef : B = 1-k*(1-t) := by dsimp [B,k]; field_simp; ring
    rw [bdef]
    have upper : 1-t ≤ 2*(1+x) := by nlinarith [sq_nonneg (1+x)]
    have one : (1-t)*x^2 ≤ 2*(1+x)*x^2 := mul_le_mul_of_nonneg_right upper (sq_nonneg x)
    have two : k*x^2 ≤ k*t := mul_le_mul_of_nonneg_left hxx hk
    have three : (1-k)*x ≤ (l-m*t)*x :=
      mul_le_mul_of_nonpos_right (by linarith [mul_nonneg hm ht0]) hx
    have four : 7/16 ≤ k+(1-k)*(1+3*x/2+x^2) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hk1) (sq_nonneg (x+3/4)), hk]
    have five : 7/16 ≤ x^2+1+k*t+(3/2)*(l-m*t)*x-2*k*x^2 := by
      linarith only [two,three,four]
    nlinarith only [mul_le_mul_of_nonneg_left five hrem,one]
theorem moment_sum (a b : Fin 4 → ℂ) (u : ℂ) (hu : u ≠ 0)
    (hab : ∀ j, b j * u = a j)
    (h₃ : ∑ j, a j ^ 3 = 0)
    (h₂ : ∑ j, (1+(Complex.normSq (a j) : ℂ))*a j^2 = 0)
    (h₁ : ∑ j, (1+2*(Complex.normSq (a j) : ℂ)+2*(Complex.normSq (a j) : ℂ)^2)*a j = 0) :
    ∑ j, K (Complex.normSq u) (b j) = 4 := by
  let U := Complex.normSq u
  have ht (j) : U * Complex.normSq (b j) = Complex.normSq (a j) := by
    rw [← hab j, map_mul, mul_comm]
  have one (f : Fin 4 → ℝ) (m : ℕ) (h : ∑ j, (f j : ℂ)*a j^m = 0) :
      ∑ j, f j * ((b j)^m).re = 0 := by
    have mulzero : (∑ j, (f j : ℂ)*b j^m) * u^m = 0 := by
      rw [Finset.sum_mul]
      convert h using 1
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc, ← mul_pow, hab]
    have he := (mul_eq_zero.mp mulzero).resolve_right (pow_ne_zero m hu)
    simpa [Complex.re_sum, Complex.mul_re] using congrArg Complex.re he
  have r₁ := one (fun j => H (Complex.normSq (a j))) 1 (by simpa [H] using h₁)
  have r₂ := one (fun j => 1+Complex.normSq (a j)) 2 (by simpa using h₂)
  have r₃ := one (fun _ => 1) 3 (by simpa using h₃)
  simp only [pow_one] at r₁
  simp only [one_mul] at r₃
  have eq (j) : K U (b j) = 1 + ((3/2)/H U)*(H (Complex.normSq (a j))*(b j).re) +
      (1/(1+U))*((1+Complex.normSq (a j))*((b j)^2).re) + (1/2)*((b j)^3).re := by
    rw [K, ht j]
    ring
  change ∑ j, K U (b j) = 4
  simp only [eq, Finset.sum_add_distrib, ← Finset.mul_sum, r₁, r₂, r₃]
  norm_num

theorem on_circle {z : ℂ} {U : ℝ} (hU : 0 ≤ U) (h : Complex.normSq z = 1) (hk : K U z = 0) :
    z = Complex.I ∨ z = -1 ∨ z = -Complex.I := by
  have hH : H U ≠ 0 := by unfold H; positivity
  have hD : 1 + U ≠ 0 := by positivity
  simp only [K, h, mul_one, div_self hH, div_self hD, one_mul, mul_one] at hk
  rw [Complex.normSq_apply] at h
  have hp : z.re ^ 2 * (1 + z.re) = 0 := by
    simp [pow_succ, Complex.mul_re, Complex.mul_im] at hk
    linear_combination hk/2 + (1/2+3/4*z.re)*(h)
  rcases mul_eq_zero.mp hp with hr | hr
  · have hre : z.re = 0 := by rcases eq_or_ne z.re 0 with h | h; exact h; exact (pow_ne_zero 2 h hr).elim
    have hi : z.im = 1 ∨ z.im = -1 := by
      apply (mul_eq_zero.mp (show (z.im-1)*(z.im+1) = 0 by rw [hre] at h; nlinarith)) |>.imp
      <;> intro hh <;> linarith
    rcases hi with hi | hi
    · left; exact Complex.ext (by simp [hre]) (by simp [hi])
    · right; right; exact Complex.ext (by simp [hre]) (by simp [hi])
  · right; left
    have hre : z.re = -1 := by linarith
    have hi : z.im = 0 := by rw [hre] at h; nlinarith [sq_nonneg z.im]
    exact Complex.ext (by simp [hre]) (by simp [hi])

end SquareMoments

open SquareMoments

theorem OMA.solution : type_of% @OMA.S_mo_227805.main := by
  intro a ha h₃ h₂ h₁
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j => Complex.normSq (a j)) Finset.univ_nonempty
  let u := a i
  let U := Complex.normSq u
  have hu : u ≠ 0 := by
    intro hzero
    have allzero (j : Fin 4) : a j = 0 := by
      apply Complex.normSq_eq_zero.mp
      have := hi j (Finset.mem_univ _)
      change a i = 0 at hzero
      rw [hzero, map_zero] at this
      exact le_antisymm this (Complex.normSq_nonneg _)
    exact (by decide : (0 : Fin 4) ≠ 1) (ha ((allzero 0).trans (allzero 1).symm))
  have hU : 0 < U := Complex.normSq_pos.mpr hu
  let b (j : Fin 4) := a j / u
  have hb (j) : b j * u = a j := div_mul_cancel₀ _ hu
  have hbi : b i = 1 := div_self hu
  have hsmall (j) : Complex.normSq (b j) ≤ 1 := by
    change Complex.normSq (a j / u) ≤ 1
    rw [map_div₀, div_le_one hU]
    exact hi _ (Finset.mem_univ _)
  have bound (j) := kernel_bound U hU.le (b j) (hsmall _)
  have nonnegK (j) : 0 ≤ K U (b j) :=
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (hsmall _))).trans (bound j)
  have total : ∑ j, K U (b j) = 4 := moment_sum a b u hu hb h₃ h₂ h₁
  have special : K U (b i) = 4 := by
    rw [hbi]
    have pos : H U ≠ 0 := by unfold H; positivity
    have den : 1 + U ≠ 0 := by positivity
    norm_num [K, pos, den]
  have removed := Finset.sum_erase_add (s := Finset.univ) (fun j => K U (b j)) (Finset.mem_univ i)
  rw [total, special] at removed
  have zeros (j : Fin 4) (hj : j ≠ i) : K U (b j) = 0 := by
    apply (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ.erase i) (fun l _ => nonnegK l)).mp
      (by linarith only [removed]) j
    simp [hj]
  have unit (j) : Complex.normSq (b j) = 1 := by
    by_cases hh : j = i
    · simp [hh, hbi]
    · have hz := zeros j hh
      have hbnd := bound j
      exact le_antisymm (hsmall j) (by linarith)
  refine ⟨‖u‖, u, norm_pos_iff.mpr hu, rfl, ?_, ?_⟩
  · intro j
    have hz := unit j
    rw [Complex.normSq_eq_norm_sq] at hz
    have hn : ‖b j‖ = 1 := by nlinarith [norm_nonneg (b j)]
    rw [← hb j, norm_mul, hn, one_mul]
  · apply Set.eq_of_subset_of_ncard_le
    · rintro _ ⟨j, rfl⟩
      by_cases hh : j = i
      · simp [hh, u]
      · obtain h | h | h := on_circle hU.le (unit j) (zeros j hh)
        all_goals rw [← hb j, h]
        all_goals simp
    · rw [Set.ncard_range_of_injective ha]
      have h₁ := Set.ncard_insert_le u ({Complex.I*u, -u, -(Complex.I*u)} : Set ℂ)
      have h₂ := Set.ncard_insert_le (Complex.I*u) ({-u, -(Complex.I*u)} : Set ℂ)
      have h₃ := Set.ncard_insert_le (-u) ({-(Complex.I*u)} : Set ℂ)
      simpa only [Nat.card_fin] using h₁.trans (by
        simp only [Set.ncard_singleton] at h₃
        omega)
    · exact (((Set.finite_singleton _).insert _).insert _).insert _
