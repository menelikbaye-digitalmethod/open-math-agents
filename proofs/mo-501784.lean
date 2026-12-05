import OMAStatements.S_mo_501784

private noncomputable def pt (x y : ℤ) : ℂ := ⟨x - y / 2, y * Real.sqrt 3 / 2⟩
private def X : Fin 5 → ℤ | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 2
private def Y : Fin 5 → ℤ | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2
private noncomputable def f (i : Fin 5) : ℂ := pt (X i) (Y i)
private def D (i j : Fin 5) : ℤ :=
  (X i - X j) ^ 2 - (X i - X j) * (Y i - Y j) + (Y i - Y j) ^ 2

private lemma deq (k i j : Fin 5) : dist (f k) (f i) = dist (f k) (f j) ↔ D k i = D k j := by
  have dsq (x y x' y' : ℤ) : dist (pt x y) (pt x' y') ^ 2 =
      (((x - x') ^ 2 - (x - x') * (y - y') + (y - y') ^ 2 : ℤ) : ℝ) := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [pt, Complex.sub_re, Complex.sub_im]; push_cast
    linear_combination ((y : ℝ) - y') ^ 2 / 4 * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, f, f, f, dsq, dsq, Int.cast_inj]; rfl

private lemma comb : ∀ i j : Fin 5, i ≠ j →
    (Finset.univ.filter fun k => D k i = D k j).card = 1 := by decide +kernel

private lemma finj : Function.Injective f := fun i j h =>
  (by decide +kernel : ∀ i j : Fin 5, D i i = D i j → i = j) i j ((deq i i j).mp (by rw [h]))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501784.main) := by
  intro h
  let S := Finset.univ.image f
  have hcard : S.card = 5 := Finset.card_image_of_injective _ finj
  obtain ⟨-, c, r, hr, θ, hS⟩ := h S (by rw [hcard]; decide) fun A hA B hB hAB => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (comb i j fun e => hAB (e ▸ rfl))
    have hkm : k ∈ Finset.univ.filter fun k => D k i = D k j := hk ▸ Finset.mem_singleton_self k
    refine ⟨f k, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), (deq k i j).mpr (Finset.mem_filter.mp hkm).2⟩, ?_⟩
    rintro _ ⟨hy, hd⟩; obtain ⟨k', -, rfl⟩ := Finset.mem_image.mp hy
    have hk' : k' ∈ ({k} : Finset (Fin 5)) := hk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (deq k' i j).mp hd⟩
    rw [Finset.mem_singleton.mp hk']
  have hsq (m : Fin 5) : ((f m).re - c.re) ^ 2 + ((f m).im - c.im) ^ 2 = r ^ 2 := by
    have hm : f m ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ m)
    rw [hS] at hm
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hm
    have hd : ‖f m - c‖ = r := by
      rw [← hk, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    rw [← hd, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  have h1 := hsq 1; have h2 := hsq 2; have h3 := hsq 3
  simp only [f, pt, X, Y] at h1 h2 h3
  norm_num at h1 h2 h3
  nlinarith
