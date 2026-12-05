import OMAStatements.S_mo_447497
import Mathlib

namespace OMA.W280

theorem key (f0 d : ℂ → ℂ) (hf0a : DifferentiableAt ℂ f0 1) (hda : DifferentiableAt ℂ d 1)
    (h1 : f0 1 = 1)
    (hmul : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → f0 (z * w) = f0 z * f0 w)
    (hd : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → d (z * w) = f0 z * d w + d z * f0 w) :
    ∀ z : ℂ, z ≠ 0 → d z = 0 := by
  have hne : ∀ z : ℂ, z ≠ 0 → f0 z ≠ 0 := by
    intro z hz h
    have := hmul z z⁻¹ hz (inv_ne_zero hz)
    rw [mul_inv_cancel₀ hz, h1, h, zero_mul] at this
    exact one_ne_zero this
  set ψ : ℂ → ℂ := fun s => d (Complex.exp s) / f0 (Complex.exp s) with hψ
  have hadd : ∀ s t, ψ (s + t) = ψ s + ψ t := by
    intro s t
    simp only [hψ, Complex.exp_add]
    have hs := Complex.exp_ne_zero s
    have ht := Complex.exp_ne_zero t
    rw [hd _ _ hs ht, hmul _ _ hs ht]
    have := hne _ hs
    have := hne _ ht
    field_simp
    ring
  have h0 : ψ 0 = 0 := by
    have := hadd 0 0
    simp only [add_zero] at this
    linear_combination -this
  have hdiff0 : DifferentiableAt ℂ ψ 0 := by
    have e : Complex.exp 0 = 1 := Complex.exp_zero
    have hA : DifferentiableAt ℂ (fun s => d (Complex.exp s)) 0 := by
      apply DifferentiableAt.comp (g := d) (f := Complex.exp)
      · rw [e]; exact hda
      · exact Complex.differentiableAt_exp
    have hB : DifferentiableAt ℂ (fun s => f0 (Complex.exp s)) 0 := by
      apply DifferentiableAt.comp (g := f0) (f := Complex.exp)
      · rw [e]; exact hf0a
      · exact Complex.differentiableAt_exp
    exact hA.div hB (by simp [e, h1])
  set c := deriv ψ 0 with hc
  have hder : ∀ s, HasDerivAt ψ c s := by
    intro s
    have h1' : HasDerivAt ψ c (s - s) := by rw [sub_self]; exact hdiff0.hasDerivAt
    have h2 : HasDerivAt (fun y => ψ (y - s)) c s := h1'.comp_sub_const s s
    have h3 : HasDerivAt (fun y => ψ s + ψ (y - s)) c s := h2.const_add (ψ s)
    have heq : (fun y => ψ s + ψ (y - s)) = ψ := by
      funext y; rw [← hadd]; congr 1; ring
    rwa [heq] at h3
  have hlin : ∀ s, ψ s = c * s := by
    intro s
    have hg : ∀ y, HasDerivAt (fun y => ψ y - c * y) 0 y := by
      intro y
      have := (hder y).sub ((hasDerivAt_id y).const_mul c)
      simp only [mul_one, sub_self] at this
      exact this
    have hdg : Differentiable ℂ (fun y => ψ y - c * y) := fun y => (hg y).differentiableAt
    have hconst := is_const_of_deriv_eq_zero hdg (fun y => (hg y).deriv) s 0
    simp only [h0, mul_zero, sub_zero] at hconst
    linear_combination hconst
  have hd1 : d 1 = 0 := by
    have := hd 1 1 one_ne_zero one_ne_zero
    rw [one_mul, h1] at this
    linear_combination -this
  have hc0 : c = 0 := by
    have := hlin (2 * Real.pi * Complex.I)
    simp only [hψ, Complex.exp_two_pi_mul_I, hd1, zero_div] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact h
    · exact absurd h Complex.two_pi_I_ne_zero
  intro z hz
  have := hlin (Complex.log z)
  simp only [hψ, Complex.exp_log hz, hc0, zero_mul] at this
  rcases div_eq_zero_iff.mp this with h | h
  · exact h
  · exact absurd h (hne z hz)

end OMA.W280

theorem OMA.solution : type_of% @OMA.S_mo_447497.main := by
  intro n f g hf hg h0
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk z hz
  rcases Nat.eq_zero_or_pos k with rfl | kpos
  · exact h0 z hz
  have hfa : DifferentiableAt ℂ (f k) 1 :=
    ((hf.1 k hk) 1 (by simp)).differentiableAt
  have hga : DifferentiableAt ℂ (g k) 1 :=
    ((hg.1 k hk) 1 (by simp)).differentiableAt
  have hf0a : DifferentiableAt ℂ (f 0) 1 :=
    ((hf.1 0 (Nat.zero_le _)) 1 (by simp)).differentiableAt
  have := OMA.W280.key (f 0) (fun z => f k z - g k z) hf0a (hfa.sub hga) hf.2.1 hf.2.2.2.1
    (by
      intro z w hz hw
      show f k (z * w) - g k (z * w) = f 0 z * (f k w - g k w) + (f k z - g k z) * f 0 w
      rw [hf.2.2.2.2 k kpos hk z w hz hw, hg.2.2.2.2 k kpos hk z w hz hw, ← h0 z hz, ← h0 w hw]
      have hs : ∑ j ∈ Finset.Ioo 0 k, f j z * f (k - j) w =
          ∑ j ∈ Finset.Ioo 0 k, g j z * g (k - j) w := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_Ioo] at hj
        rw [ih j hj.2 (by omega) z hz, ih (k - j) (by omega) (by omega) w hw]
      rw [hs]; ring) z hz
  exact sub_eq_zero.mp this
