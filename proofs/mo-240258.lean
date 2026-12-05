import OMAStatements.S_mo_240258
import Mathlib
open OMA.S_mo_240258
private lemma bounds {A : Type} [Ring A] [Algebra ℂ A] [StarRing A]
    (q : ℝ) (hq : q ≠ 1) (x : Entries A) (hr : Relations (q : ℂ) x)
    (ha : star x.a = x.d) (hb : star x.b = (q : ℂ)⁻¹ • x.c)
    (f : A →ₐ[ℂ] ℂ) (hf : ∀ z, f (star z) = star (f z)) :
    ∀ z ∈ x.gens, ‖f z‖ ≤ 1 := by
  have hd : f x.d = star (f x.a) := ha ▸ hf x.a
  have hbc : (q : ℂ)⁻¹ * f x.c = star (f x.b) := by simpa [hb, smul_eq_mul] using hf x.b
  have det := congrArg f hr.2.2.2.2.2.1
  simp only [map_sub, map_mul, map_smul, map_one, smul_eq_mul, hd] at det
  rw [show (q : ℂ)⁻¹ * (f x.b * f x.c) = f x.b * star (f x.b) by rw [← hbc]; ring] at det
  simp only [Complex.star_def, Complex.mul_conj] at det
  have hreal : Complex.normSq (f x.a) - Complex.normSq (f x.b) = 1 := by exact_mod_cast det
  have hne : f x.a ≠ 0 := by
    intro h
    rw [h, Complex.normSq_zero] at hreal
    linarith [Complex.normSq_nonneg (f x.b)]
  have hqi : (q : ℂ)⁻¹ ≠ 1 := by simpa using (show (q : ℂ) ≠ 1 by exact_mod_cast hq)
  have zeroOf (z : A) (h : x.a * z = (q : ℂ)⁻¹ • (z * x.a)) : f z = 0 := by
    have hh := congrArg f h
    simp only [map_mul, map_smul, smul_eq_mul] at hh
    have he : (1 - (q : ℂ)⁻¹) * (f x.a * f z) = 0 := by linear_combination hh
    rcases mul_eq_zero.mp he with k | k
    · exact (hqi (sub_eq_zero.mp k).symm).elim
    · exact (mul_eq_zero.mp k).resolve_left hne
  have hB := zeroOf _ hr.1
  have hC := zeroOf _ hr.2.1
  rw [hB, Complex.normSq_zero, sub_zero, Complex.normSq_eq_norm_sq] at hreal
  have hA : ‖f x.a‖ ≤ 1 := by nlinarith [norm_nonneg (f x.a)]
  intro z hz
  rcases hz with rfl | rfl | rfl | h
  · exact hA
  · simp [hB]
  · simp [hC]
  · change z = x.d at h
    simpa [h, hd] using hA

theorem OMA.solution : type_of% @OMA.S_mo_240258.main := by
  intro q p hq hq1 hp A B _ _ _ _ _ _ _ _ x y hx hy ha hb hc hd ua ub uc ud he
  obtain ⟨e⟩ := he
  let P (z : A) := ∃ C : ℝ, ∀ (f : A →ₐ[ℂ] ℂ), (∀ w, f (star w) = star (f w)) → ‖f z‖ ≤ C
  have all (z : A) : P z := by
    have hz : z ∈ Algebra.adjoin ℂ x.gens := hx.2.1.symm ▸ Algebra.mem_top
    induction hz using Algebra.adjoin_induction with
    | mem z hz => exact ⟨1, fun f hf => bounds q hq1 x hx.1 ha hb f hf z hz⟩
    | algebraMap r => exact ⟨‖r‖, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨C,hC⟩ := hu
      obtain ⟨D,hD⟩ := hv
      exact ⟨C+D, fun f hf => by rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (hC f hf) (hD f hf))⟩
    | mul u v _ _ hu hv =>
      obtain ⟨C,hC⟩ := hu
      obtain ⟨D,hD⟩ := hv
      exact ⟨C*D, fun f hf => by rw [map_mul,norm_mul]; exact mul_le_mul (hC f hf) (hD f hf) (norm_nonneg _) ((norm_nonneg _).trans (hC f hf))⟩
  obtain ⟨C,hC⟩ := all (e.symm y.a)
  let r : ℝ := |C|+1
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let t : Entries ℂ := ⟨r,0,0,(r : ℂ)⁻¹⟩
  obtain ⟨g,ga,gb,gc,gd⟩ := hy.2.2 ℂ t (by simp [Relations,t,smul_eq_mul,hr'])
  have gs (z : B) : g (star z) = star (g z) := by
    have hz : z ∈ Algebra.adjoin ℂ y.gens := hy.2.1.symm ▸ Algebra.mem_top
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with rfl | rfl | rfl | h
      · simp [ua,ga,t]
      · simp [ub,gb,t]
      · simp [uc,gc,t]
      · change z = y.d at h
        simp [h,ud,gd,t]
    | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
    | add u v _ _ hu hv => simp [hu,hv]
    | mul u v _ _ hu hv => simp [hu,hv, mul_comm]
  have bound := hC (g.comp e.toAlgEquiv.toAlgHom) (fun w => (congrArg g (e.map_star' w)).trans (gs (e w)))
  have hh : r ≤ C := by simpa [ga,t,abs_of_pos hr] using bound
  change |C| + 1 ≤ C at hh
  linarith [le_abs_self C]
