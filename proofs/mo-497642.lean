import OMAStatements.S_mo_497642

-- Problem: linearly ordered extensions of ℚ (MathOverflow 497642)
-- Credit: @yhay81
-- Counterexample, following the comments on the question: let F be the free abelian group on the
-- elements of ℚ and φ : F → ℚ the sum map. Order F by φ first and then lexicographically, which
-- makes F a linearly ordered abelian group and φ surjective and order-preserving. A section
-- s : ℚ → F would make s 1 ≠ 0 divisible by every n in F, but F has no such elements.

namespace OMA.P497642

/-- The free abelian group on the elements of `ℚ`. -/
def F : Type := ℚ →₀ ℤ

noncomputable instance : AddCommGroup F := inferInstanceAs (AddCommGroup (ℚ →₀ ℤ))

/-- The underlying finitely supported function. -/
def co (x : F) : ℚ →₀ ℤ := x

lemma co_add (a b : F) : co (a + b) = co a + co b := rfl

lemma co_nsmul (n : ℕ) (a : F) : co (n • a) = n • co a := rfl

/-- The sum map `F → ℚ`. -/
noncomputable def phi : F →+ ℚ := Finsupp.liftAddHom (fun q => zmultiplesHom ℚ q)

lemma phi_single (q : ℚ) (n : ℤ) : phi (Finsupp.single q n : ℚ →₀ ℤ) = n • q := by
  exact (Finsupp.liftAddHom_apply_single (fun q => zmultiplesHom ℚ q) q n).trans
    (zmultiplesHom_apply ℚ q n)

/-- Order by `phi` first, then lexicographically. -/
noncomputable def emb (x : F) : ℚ ×ₗ Lex (ℚ →₀ ℤ) := toLex (phi x, toLex (co x))

lemma emb_inj : Function.Injective emb := by
  intro x y h
  have := congrArg (fun z => (ofLex z).2) h
  exact this

noncomputable instance : LinearOrder F := LinearOrder.lift' emb emb_inj

lemma le_def (x y : F) : x ≤ y ↔ emb x ≤ emb y := Iff.rfl

lemma add_le_left (a b c : F) (h : a ≤ b) : c + a ≤ c + b := by
  rw [le_def, emb, emb, Prod.Lex.toLex_le_toLex, map_add, map_add]
  rw [le_def, emb, emb, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h1, h2⟩
  · left
    simpa using h
  · right
    refine ⟨by simp only at h1 ⊢; rw [h1], ?_⟩
    simp only at h2 ⊢
    rw [co_add, co_add]
    exact add_le_add_right h2 (toLex (co c))

noncomputable instance : IsOrderedAddMonoid F where
  add_le_add_left a b h c := by
    first
      | exact add_le_left a b c h
      | simpa [add_comm] using add_le_left a b c h

lemma phi_mono : Monotone phi := by
  intro x y h
  rw [le_def, emb, emb, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h1, _⟩
  · exact h.le
  · exact h1.le

lemma phi_surj : Function.Surjective phi := by
  intro q
  exact ⟨(Finsupp.single q 1 : ℚ →₀ ℤ), by simp [phi_single]⟩

lemma no_section (s : ℚ →+ F) (hs : ∀ q, phi (s q) = q) : False := by
  have hv : s 1 ≠ 0 := by
    intro h0
    have := hs 1
    rw [h0, map_zero] at this
    exact zero_ne_one this
  obtain ⟨q0, hq0⟩ : ∃ q0, co (s 1) q0 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv (Finsupp.ext hc : co (s 1) = co 0)
  set c : ℤ := co (s 1) q0 with hc
  set n : ℕ := c.natAbs + 1 with hn
  have hsplit : s 1 = n • s (1 / (n : ℚ)) := by
    rw [← map_nsmul, nsmul_eq_mul]
    congr 1
    have hn0 : (n : ℚ) ≠ 0 := by positivity
    rw [mul_one_div, div_self hn0]
  have hdvd : (n : ℤ) ∣ c := by
    refine ⟨co (s (1 / (n : ℚ))) q0, ?_⟩
    rw [hc, hsplit]
    rw [co_nsmul, Finsupp.smul_apply, nsmul_eq_mul]
  have h1 : n ∣ c.natAbs := Int.natCast_dvd.mp hdvd
  have h2 : 0 < c.natAbs := Int.natAbs_pos.mpr hq0
  have := Nat.le_of_dvd h2 h1
  omega

end OMA.P497642

open OMA.P497642 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497642.main) := by
  intro h
  obtain ⟨s, hs⟩ := h F phi phi_mono phi_surj
  exact no_section s hs
