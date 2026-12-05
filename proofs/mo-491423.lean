import OMAStatements.S_mo_491423
import Mathlib

open OMA.S_mo_491423

/-- The first axis in `ℝ × ℝ` (with the sup norm). -/
noncomputable def mo491423_V : Submodule ℝ (ℝ × ℝ) :=
  LinearMap.ker (ContinuousLinearMap.snd ℝ ℝ ℝ : ℝ × ℝ →ₗ[ℝ] ℝ)

lemma mo491423_mem (v : ℝ × ℝ) : v ∈ mo491423_V ↔ v.2 = 0 := by
  simp [mo491423_V]

lemma mo491423_norm (v : ℝ × ℝ) : ‖v‖ = max |v.1| |v.2| := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]

lemma mo491423_unit (a b : ℝ) (ha : |a| = 1) (hb : |b| = 1) (hne : a ≠ b) : b = -a := by
  rcases abs_eq (zero_le_one) |>.mp ha with h1 | h1 <;>
    rcases abs_eq (zero_le_one) |>.mp hb with h2 | h2 <;>
    · subst h1; subst h2; first | (exact absurd rfl hne) | norm_num

lemma mo491423_qnorm (b : ℝ) :
    ‖(Submodule.Quotient.mk ((0 : ℝ), b) : (ℝ × ℝ) ⧸ mo491423_V)‖ = |b| := by
  apply le_antisymm
  · calc _ ≤ ‖((0 : ℝ), b)‖ := Submodule.Quotient.norm_mk_le _ _
      _ = |b| := by rw [mo491423_norm]; simp
  · apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨m, hm, hlt⟩ := Submodule.Quotient.norm_mk_lt
      (Submodule.Quotient.mk ((0 : ℝ), b) : (ℝ × ℝ) ⧸ mo491423_V) hε
    have hsub : m - ((0 : ℝ), b) ∈ mo491423_V := (Submodule.Quotient.eq _).mp hm
    rw [mo491423_mem] at hsub
    have hm2 : m.2 = b := by simp at hsub; linarith
    have : |b| ≤ ‖m‖ := by rw [mo491423_norm, hm2]; exact le_max_right _ _
    linarith

lemma mo491423_rep (q : (ℝ × ℝ) ⧸ mo491423_V) :
    ∃ b : ℝ, q = Submodule.Quotient.mk ((0 : ℝ), b) := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine ⟨m.2, (Submodule.Quotient.eq _).mpr ?_⟩
  rw [mo491423_mem]; simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491423.main) := by
  intro h
  have hclosed : IsClosed (mo491423_V : Set (ℝ × ℝ)) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).isClosed_ker
  have hV : UniformConvexSpace mo491423_V := by
    refine ⟨fun ε hε => ⟨1, one_pos, fun x hx y hy hxy => ?_⟩⟩
    have hx2 : (x : ℝ × ℝ).2 = 0 := (mo491423_mem _).mp x.2
    have hy2 : (y : ℝ × ℝ).2 = 0 := (mo491423_mem _).mp y.2
    have hxn : |(x : ℝ × ℝ).1| = 1 := by
      have := hx; rw [Submodule.coe_norm, mo491423_norm, hx2] at this; simpa using this
    have hyn : |(y : ℝ × ℝ).1| = 1 := by
      have := hy; rw [Submodule.coe_norm, mo491423_norm, hy2] at this; simpa using this
    have hne : (x : ℝ × ℝ).1 ≠ (y : ℝ × ℝ).1 := by
      intro e
      have : x = y := by
        apply Subtype.ext; exact Prod.ext e (by rw [hx2, hy2])
      rw [this, sub_self, norm_zero] at hxy
      linarith
    have hyx := mo491423_unit _ _ hxn hyn hne
    have : x + y = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_zero]
      exact Prod.ext (by simp [hyx]) (by simp [hx2, hy2])
    rw [this, norm_zero]; norm_num
  have hQ : UniformConvexSpace ((ℝ × ℝ) ⧸ mo491423_V) := by
    refine ⟨fun ε hε => ⟨1, one_pos, fun x hx y hy hxy => ?_⟩⟩
    obtain ⟨a, rfl⟩ := mo491423_rep x
    obtain ⟨b, rfl⟩ := mo491423_rep y
    rw [mo491423_qnorm] at hx hy
    have hne : a ≠ b := by
      intro e; rw [e, sub_self, norm_zero] at hxy; linarith
    have hba := mo491423_unit _ _ hx hy hne
    rw [← Submodule.Quotient.mk_add, hba]
    have : ((0 : ℝ), a) + ((0 : ℝ), -a) = ((0 : ℝ), (0 : ℝ)) := by
      ext <;> simp
    rw [this, mo491423_qnorm]; norm_num
  have hX := h (ℝ × ℝ) mo491423_V hclosed hV hQ
  obtain ⟨δ, hδ, hδ'⟩ := hX.uniform_convex (ε := 1) one_pos
  have h1 : ‖((1 : ℝ), (1 : ℝ))‖ = 1 := by rw [mo491423_norm]; simp
  have h2 : ‖((1 : ℝ), (-1 : ℝ))‖ = 1 := by rw [mo491423_norm]; simp
  have h3 : (1 : ℝ) ≤ ‖((1 : ℝ), (1 : ℝ)) - ((1 : ℝ), (-1 : ℝ))‖ := by
    rw [Prod.mk_sub_mk, mo491423_norm]; norm_num
  have h4 := hδ' h1 h2 h3
  rw [Prod.mk_add_mk, mo491423_norm] at h4
  norm_num at h4
  linarith
