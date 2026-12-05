import OMAStatements.S_mo_375339

/-!
If an affine map sends the parabola onto itself, then `(a x + b x² + e)² = c x + d x² + f` for all
`x`; the fourth finite difference gives `b² = 0`, and then the values at `0, ±1` give `f = e²`,
`d = a²`, `c = 2 a e`, so the map is `tau a e` (and `a ≠ 0` by the determinant). Conversely
`tau s t (x, x²) = (s x + t, (s x + t)²)` and `x = (u - t)/s` gives surjectivity. The
composition law is a direct computation.
-/

open OMA.S_mo_375339 in
theorem OMA.solution : type_of% @OMA.S_mo_375339.main := by
  refine ⟨fun a b c d e f hdet => ⟨fun h => ?_, fun ⟨s, t, hs, ht⟩ => ?_⟩, fun s t s' t' => ?_⟩
  · have hP : ∀ x : ℝ, c * x + d * x ^ 2 + f = (a * x + b * x ^ 2 + e) ^ 2 := by
      intro x
      have hm : aff a b c d e f (x, x ^ 2) ∈ P := by
        rw [← h]; exact ⟨(x, x ^ 2), rfl, rfl⟩
      simpa [aff, P] using hm
    have h0 := hP 0
    have h1 := hP 1
    have h2 := hP (-1)
    have h3 := hP 2
    have h4 := hP (-2)
    have hb2 : b ^ 2 = 0 := by nlinarith
    have hb : b = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hb2
    subst hb
    have hf : f = e ^ 2 := by nlinarith
    have hd : d = a ^ 2 := by nlinarith
    have hc : c = 2 * a * e := by nlinarith
    subst hf hd hc
    refine ⟨a, e, fun ha => hdet (by rw [ha]; ring), ?_⟩
    funext p
    simp only [aff, tau]
    ext <;> ring
  · rw [ht]
    ext ⟨u, v⟩
    constructor
    · rintro ⟨⟨x, y⟩, hxy, he⟩
      simp only [tau, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [P, Set.mem_setOf_eq] at hxy ⊢
      rw [hxy]
      ring
    · intro huv
      simp only [P, Set.mem_setOf_eq] at huv
      refine ⟨((u - t) / s, ((u - t) / s) ^ 2), rfl, ?_⟩
      simp only [tau]
      ext
      · field_simp; ring
      · rw [huv]; field_simp; ring
  · funext p
    simp only [tau, Function.comp]
    ext <;> ring
