import OMAStatements.S_mo_381266

namespace Mo381266Proof

open OMA.S_mo_381266

private lemma half_sq_strongConvexOn :
    StrongConvexOn (Set.univ : Set ℝ) 1 (fun x : ℝ => x ^ 2 / 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have h1 : 1 - a - b = 0 := by linarith
  have h2 : a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - a * b * (1 / 2 * (x - y) ^ 2) - (a * x + b * y) ^ 2 / 2
      = (1 - a - b) * (a * x ^ 2 + b * y ^ 2) / 2 := by ring
  rw [h1] at h2
  linarith

private lemma isLeast_population (a : ℝ) : IsLeast (population a) (a ^ 2 / 2) := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun x => x ^ 2 / 2, fun y => y ^ 2 / 2, half_sq_strongConvexOn, half_sq_strongConvexOn, ?_, ?_⟩
    · intro x y; nlinarith [sq_nonneg (x - y)]
    · ring
  · rintro v ⟨f, g, _, _, hfg, rfl⟩
    have h0 := hfg 0 0
    have ha := hfg a a
    linarith

private lemma isLeast_empirical_const {n : ℕ} (hn : 0 < n) (c : ℝ) :
    IsLeast (empirical (fun _ : Fin n => c) (fun _ : Fin n => c)) (c ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_⟩
  · refine ⟨fun _ => c ^ 2 / 2, fun _ => c ^ 2 / 2, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
    · intro i j; linarith
    · intro i j; simp
    · intro i j; simp
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn'.ne']
      ring
  · rintro v ⟨f, g, df, dg, hfg, _, _, rfl⟩
    have hsum : (n : ℝ) * c ^ 2 ≤ (∑ i : Fin n, f i) + ∑ i : Fin n, g i := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin n, c ^ 2 ≤ f i + g i := fun i => by
        have := hfg i i
        nlinarith
      calc (n : ℝ) * c ^ 2 = ∑ _i : Fin n, c ^ 2 := by simp
        _ ≤ ∑ i : Fin n, (f i + g i) := Finset.sum_le_sum (fun i _ => h1 i)
    rw [le_div_iff₀ hn']
    linarith

end Mo381266Proof

open OMA.S_mo_381266 Mo381266Proof in
theorem OMA.solution : type_of% @OMA.S_mo_381266.main := by
  intro n hn B
  let a : ℝ := max 1 (2 * |B| + 2)
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ha_ge : 2 * |B| + 2 ≤ a := le_max_right _ _
  have hB : B < a ^ 2 / 2 := by
    have h1 : B ≤ |B| := le_abs_self B
    have h2 : 0 ≤ |B| := abs_nonneg B
    nlinarith
  refine ⟨a, ha_pos, a ^ 2 / 2, 0, a ^ 2, isLeast_population a, ?_, isLeast_empirical_const hn a, ?_, ?_⟩
  · simpa using isLeast_empirical_const hn 0
  · linarith
  · linarith
