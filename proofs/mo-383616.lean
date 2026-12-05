import OMAStatements.S_mo_383616
import Mathlib

open OMA.S_mo_383616

noncomputable def OMA.R (a : ℝ) : Equiv.Perm ℝ := Equiv.subLeft a

theorem OMA.R_apply (a x : ℝ) : OMA.R a x = a - x := rfl

theorem OMA.R_refl (a : ℝ) : IsPlaneReflection ℝ (OMA.R a) := by
  refine ⟨1, a / 2, by simp, fun x => ?_⟩
  simp [OMA.R_apply]
  ring

theorem OMA.form (g : Equiv.Perm ℝ) (hg : g ∈ Subgroup.closure {r | IsPlaneReflection ℝ r}) :
    ∃ e t : ℝ, (e = 1 ∨ e = -1) ∧ ∀ x, g x = e * x + t := by
  induction hg using Subgroup.closure_induction with
  | mem r hr =>
    obtain ⟨u, c, hu, hr⟩ := hr
    have hu2 : u * u = 1 := by
      have h1 : |u| = 1 := by simpa [Real.norm_eq_abs] using hu
      have h2 := abs_mul_abs_self u
      rw [h1] at h2
      linarith
    refine ⟨-1, 2 * c * u, Or.inr rfl, fun x => ?_⟩
    rw [hr x]
    simp only [smul_eq_mul]
    have hi : inner ℝ x u = x * u := by simp [mul_comm]
    rw [hi]
    linear_combination (-2 * x) * hu2
  | one => exact ⟨1, 0, Or.inl rfl, fun x => by simp⟩
  | mul g h _ _ ihg ihh =>
    obtain ⟨e1, t1, he1, h1⟩ := ihg
    obtain ⟨e2, t2, he2, h2⟩ := ihh
    refine ⟨e1 * e2, e1 * t2 + t1, ?_, fun x => ?_⟩
    · rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> norm_num
    · rw [Equiv.Perm.mul_apply, h2, h1]; ring
  | inv g _ ih =>
    obtain ⟨e, t, he, h⟩ := ih
    refine ⟨e, -(e * t), he, fun x => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, h]
    rcases he with rfl | rfl <;> ring

theorem OMA.pow_trans (σ : Equiv.Perm ℝ) (d : ℝ) (h : ∀ x, σ x = x + d) (m : ℕ) (x : ℝ) :
    (σ ^ m) x = x + m * d := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, h]; push_cast; ring


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383616.main) := by
  intro h
  have hcox := h ℝ {r | IsPlaneReflection ℝ r} (fun r hr => hr)
  obtain ⟨B, M, ⟨cs⟩⟩ := hcox.nonempty_system
  have memR : ∀ a, OMA.R a ∈ Subgroup.closure {r : Equiv.Perm ℝ | IsPlaneReflection ℝ r} :=
    fun a => Subgroup.subset_closure (OMA.R_refl a)
  -- the sign character
  have hsgn : M.IsLiftable (fun _ : B => (-1 : ℤˣ)) := by
    intro i i'; simp
  have hne : ∀ i, cs.simple i ≠ 1 := by
    intro i hi
    have h1 := cs.lift_apply_simple hsgn i
    rw [hi, map_one] at h1
    exact absurd h1 (by decide)
  -- every simple reflection is a reflection x ↦ -x + t
  have hrefl : ∀ i, ∃ t : ℝ, ∀ x, (cs.simple i : Equiv.Perm ℝ) x = -x + t := by
    intro i
    obtain ⟨e, t, he, hf⟩ := OMA.form _ (cs.simple i).2
    rcases he with rfl | rfl
    · exfalso
      apply hne i
      have hsq := cs.simple_mul_simple_self i
      have h0 : ((cs.simple i * cs.simple i : Subgroup.closure {r : Equiv.Perm ℝ | IsPlaneReflection ℝ r}) : Equiv.Perm ℝ) 0 = 0 := by
        rw [hsq]; rfl
      rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, hf, hf] at h0
      have ht : t = 0 := by linarith
      apply Subtype.ext
      ext x
      rw [hf, ht]
      simp
    · exact ⟨t, fun x => by rw [hf]; ring⟩
  choose t ht using hrefl
  -- distinct translation parts force M i j = 0
  have hM : ∀ i j, t i ≠ t j → M.M i j = 0 := by
    intro i j hij
    have hp := cs.simple_mul_simple_pow i j
    have hc : ((((cs.simple i * cs.simple j) ^ (M.M i j) : Subgroup.closure {r : Equiv.Perm ℝ | IsPlaneReflection ℝ r})) : Equiv.Perm ℝ) 0 = 0 := by
      rw [hp]; rfl
    rw [Subgroup.coe_pow, Subgroup.coe_mul] at hc
    rw [OMA.pow_trans _ (t i - t j) (fun x => by rw [Equiv.Perm.mul_apply, ht, ht]; ring)] at hc
    have hd : t i - t j ≠ 0 := sub_ne_zero.mpr hij
    have : ((M.M i j : ℕ) : ℝ) = 0 := by
      rcases mul_eq_zero.mp (by linarith : ((M.M i j : ℕ) : ℝ) * (t i - t j) = 0) with h | h
      · exact h
      · exact absurd h hd
    exact_mod_cast this
  -- every homomorphism to ℤˣ is constant on reflections of the group
  have hconst : ∀ (φ : Subgroup.closure {r : Equiv.Perm ℝ | IsPlaneReflection ℝ r} →* ℤˣ)
      (w : Subgroup.closure {r : Equiv.Perm ℝ | IsPlaneReflection ℝ r}) (τ : ℝ),
      (∀ x, (w : Equiv.Perm ℝ) x = -x + τ) → φ w = φ ⟨OMA.R 0, memR 0⟩ := by
    intro φ w τ hw
    have key : w * ⟨OMA.R 0, memR 0⟩ =
        ⟨OMA.R (τ / 2) * OMA.R 0, Subgroup.mul_mem _ (memR _) (memR _)⟩ *
        ⟨OMA.R (τ / 2) * OMA.R 0, Subgroup.mul_mem _ (memR _) (memR _)⟩ := by
      apply Subtype.ext
      ext x
      simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, OMA.R_apply, hw]
      ring
    have h2 := congrArg φ key
    rw [map_mul, map_mul, Int.units_mul_self] at h2
    rw [eq_inv_of_mul_eq_one_left h2, Int.units_inv_eq_self]
  -- all translation parts agree
  have hall : ∀ i0 j, t j = t i0 := by
    intro i0 j
    let f : B → ℤˣ := fun k => if t k = t i0 then -1 else 1
    have hf : M.IsLiftable f := by
      intro a b
      by_cases hab : t a = t b
      · have : f a = f b := by simp only [f, hab]
        rw [this, Int.units_mul_self, one_pow]
      · rw [hM a b hab, pow_zero]
    have e1 := cs.lift_apply_simple hf i0
    have e2 := cs.lift_apply_simple hf j
    rw [hconst _ _ (t i0) (ht i0)] at e1
    rw [hconst _ _ (t j) (ht j), e1] at e2
    by_contra hne'
    simp only [f, hne', if_true, if_false] at e2
    exact absurd e2 (by decide)
  -- the group would be {1, s}, but it contains the translation x ↦ x + 1
  have hP : ∀ w : Subgroup.closure {r : Equiv.Perm ℝ | IsPlaneReflection ℝ r},
      (w : Equiv.Perm ℝ) = 1 ∨ ∃ j, (w : Equiv.Perm ℝ) = (cs.simple j : Equiv.Perm ℝ) := by
    intro w
    refine cs.simple_induction (p := fun w => (w : Equiv.Perm ℝ) = 1 ∨
      ∃ j, (w : Equiv.Perm ℝ) = (cs.simple j : Equiv.Perm ℝ)) w (fun i => Or.inr ⟨i, rfl⟩) (Or.inl rfl) ?_
    rintro a b (ha | ⟨j, ha⟩) (hb | ⟨k, hb⟩)
    · left; rw [Subgroup.coe_mul, ha, hb, one_mul]
    · right; exact ⟨k, by rw [Subgroup.coe_mul, ha, hb, one_mul]⟩
    · right; exact ⟨j, by rw [Subgroup.coe_mul, ha, hb, mul_one]⟩
    · left
      rw [Subgroup.coe_mul, ha, hb]
      ext x
      rw [Equiv.Perm.mul_apply, ht, ht, hall j k]
      simp
  rcases hP ⟨OMA.R 1 * OMA.R 0, Subgroup.mul_mem _ (memR _) (memR _)⟩ with h1 | ⟨j, h1⟩
  · have := congrArg (fun g : Equiv.Perm ℝ => g 0) h1
    simp [OMA.R_apply] at this
  · have a0 := congrArg (fun g : Equiv.Perm ℝ => g 0) h1
    have a1 := congrArg (fun g : Equiv.Perm ℝ => g 1) h1
    simp only [Equiv.Perm.mul_apply, OMA.R_apply, ht] at a0 a1
    linarith
