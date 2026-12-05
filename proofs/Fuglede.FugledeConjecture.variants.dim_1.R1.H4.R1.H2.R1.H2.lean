import OMAReductions.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1
import Mathlib

lemma OMA.exp_eq_char (M : ℕ) [NeZero M] (a b w : ZMod M) :
    Complex.exp (2 * Real.pi * Complex.I *
      (((a.val : ℝ) - (b.val : ℝ)) * (w.val : ℝ) / (M : ℝ)) : ℂ)
      = ZMod.stdAddChar ((a - b) * w) := by
  have h : ((a - b) * w : ZMod M) =
      ((((a.val : ℤ) - (b.val : ℤ)) * (w.val : ℤ) : ℤ) : ZMod M) := by
    push_cast
    simp
  rw [h, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

lemma OMA.char_left (N L : ℕ) [NeZero N] [NeZero L] (hcop : N.Coprime L)
    (z : ZMod (N * L)) :
    ZMod.stdAddChar ((L : ZMod (N * L)) * z) =
      ZMod.stdAddChar (ZMod.chineseRemainder hcop z).1 := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective z
  have h1 : ((L : ZMod (N * L)) * (j : ZMod (N * L))) = (((L : ℤ) * j : ℤ) : ZMod (N * L)) := by
    push_cast
    rfl
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [h1, ZMod.stdAddChar_coe, map_intCast (ZMod.chineseRemainder hcop) j, Prod.fst_intCast,
    ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp

lemma OMA.char_right (N L : ℕ) [NeZero N] [NeZero L] (hcop : N.Coprime L)
    (z : ZMod (N * L)) :
    ZMod.stdAddChar ((N : ZMod (N * L)) * z) =
      ZMod.stdAddChar (ZMod.chineseRemainder hcop z).2 := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective z
  have h1 : ((N : ZMod (N * L)) * (j : ZMod (N * L))) = (((N : ℤ) * j : ℤ) : ZMod (N * L)) := by
    push_cast
    rfl
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [h1, ZMod.stdAddChar_coe, map_intCast (ZMod.chineseRemainder hcop) j, Prod.snd_intCast,
    ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp

theorem OMA.solution : OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1.H2 := by
  classical
  intro N L hN hL hcop p r hp Λ A hΛ hA layer W hW
  set e := ZMod.chineseRemainder hcop with he
  -- transfer of sums over W
  have sumW : ∀ F : ZMod N × ZMod L → ℂ,
      ∑ w ∈ W, F (e w) = ∑ l : ZMod L, ∑ a ∈ A (layer l), F (a, l) := by
    intro F
    have h1 : ∑ w ∈ W, F (e w) =
        ∑ q ∈ (Finset.univ.filter fun q : ZMod N × ZMod L => q.1 ∈ A (layer q.2)), F q := by
      apply Finset.sum_equiv e.toEquiv
      · intro w
        simp [hW w]
      · intro w _
        rfl
    rw [h1, Finset.sum_filter, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro l _
    show (∑ x, if x ∈ A (layer l) then F (x, l) else 0) = _
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have cardW : W.card = L * p := by
    have h := sumW (fun _ => 1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, (hA _).1, Finset.card_univ,
      ZMod.card] at h
    exact_mod_cast h
  let ξ : ZMod N × ZMod L → ZMod (N * L) := fun q =>
    (L : ZMod (N * L)) * e.symm (q.1, 0) + (N : ZMod (N * L)) * e.symm (0, q.2)
  have eξ : ∀ q, e (ξ q) = ((L : ZMod N) * q.1, (N : ZMod L) * q.2) := by
    intro q
    simp only [ξ, map_add, map_mul, map_natCast, RingEquiv.apply_symm_apply]
    ext <;> simp
  have ξinj : Function.Injective ξ := by
    intro q1 q2 h
    have h' := congrArg e h
    rw [eξ, eξ, Prod.mk.injEq] at h'
    have u1 : IsUnit (L : ZMod N) := (ZMod.isUnit_iff_coprime L N).mpr hcop.symm
    have u2 : IsUnit (N : ZMod L) := (ZMod.isUnit_iff_coprime N L).mpr hcop
    exact Prod.ext (u1.mul_left_cancel h'.1) (u2.mul_left_cancel h'.2)
  have key : ∀ q1 q2 : ZMod N × ZMod L, ∀ w : ZMod (N * L),
      (ZMod.stdAddChar ((ξ q1 - ξ q2) * w) : ℂ) =
        ZMod.stdAddChar ((q1.1 - q2.1) * (e w).1) *
          ZMod.stdAddChar ((q1.2 - q2.2) * (e w).2) := by
    intro q1 q2 w
    have h : (ξ q1 - ξ q2) * w =
        (L : ZMod (N * L)) * (e.symm (q1.1 - q2.1, 0) * w) +
          (N : ZMod (N * L)) * (e.symm (0, q1.2 - q2.2) * w) := by
      have a1 : e.symm (q1.1 - q2.1, 0) = e.symm (q1.1, 0) - e.symm (q2.1, 0) := by
        rw [← map_sub]; simp
      have a2 : e.symm (0, q1.2 - q2.2) = e.symm (0, q1.2) - e.symm (0, q2.2) := by
        rw [← map_sub]; simp
      rw [a1, a2]
      simp only [ξ]
      ring
    rw [h, AddChar.map_add_eq_mul, OMA.char_left N L hcop, OMA.char_right N L hcop]
    simp [← he]
  refine ⟨(Λ ×ˢ (Finset.univ : Finset (ZMod L))).image ξ, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ξinj, Finset.card_product, hΛ, Finset.card_univ,
      ZMod.card, cardW, mul_comm]
  · intro ξ₁ h₁ ξ₂ h₂ hne
    obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨q2, hq2, rfl⟩ := Finset.mem_image.mp h₂
    have hq : q1 ≠ q2 := fun h => hne (by rw [h])
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at hq1 hq2
    simp_rw [OMA.exp_eq_char, key]
    rw [sumW (fun q => (ZMod.stdAddChar ((q1.1 - q2.1) * q.1) : ℂ) *
        ZMod.stdAddChar ((q1.2 - q2.2) * q.2))]
    by_cases h1 : q1.1 = q2.1
    · have h2 : q1.2 - q2.2 ≠ 0 := by
        intro h
        exact hq (Prod.ext h1 (sub_eq_zero.mp h))
      have hs := AddChar.sum_mulShift (q1.2 - q2.2) (ZMod.isPrimitive_stdAddChar L)
      rw [if_neg h2] at hs
      simp only [h1, sub_self, zero_mul, AddChar.map_zero_eq_one, one_mul, Finset.sum_const,
        nsmul_eq_mul, (hA _).1]
      rw [← Finset.mul_sum]
      simp_rw [mul_comm (q1.2 - q2.2)]
      rw [hs]
      simp
    · apply Finset.sum_eq_zero
      intro l _
      show ∑ a ∈ A (layer l), (ZMod.stdAddChar ((q1.1 - q2.1) * a) : ℂ) *
        ZMod.stdAddChar ((q1.2 - q2.2) * l) = 0
      rw [← Finset.sum_mul]
      have := (hA (layer l)).2 q1.1 hq1 q2.1 hq2 h1
      simp_rw [OMA.exp_eq_char] at this
      rw [this, zero_mul]
