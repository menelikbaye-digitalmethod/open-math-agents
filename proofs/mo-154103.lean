import OMAStatements.S_mo_154103
import Mathlib

theorem OMA.wind154103 (g : ℝ → ℝ) (hg : Continuous g) (h : ∀ t, ∃ m : ℤ, |g t - m| ≤ 1 / 4)
    (n : ℤ) (hn : |g 0 - n| ≤ 1 / 4) : ∀ t, |g t - n| ≤ 1 / 4 := by
  have key : ∀ m : ℤ, m ≠ n → (1 : ℝ) ≤ |(m : ℝ) - n| := by
    intro m hm
    have : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.2 hm)
    exact_mod_cast this
  intro t
  by_contra hc
  push_neg at hc
  obtain ⟨m1, hm1⟩ := h t
  have hne : m1 ≠ n := by
    rintro rfl
    linarith
  have h1 := key m1 hne
  have htri : |(m1 : ℝ) - n| ≤ |g t - n| + |g t - m1| := by
    have : (m1 : ℝ) - n = (g t - n) - (g t - m1) := by ring
    rw [this]
    exact abs_sub _ _
  have h34 : 3 / 4 ≤ |g t - n| := by linarith
  have hcont : ContinuousOn (fun u => |g u - n|) (Set.uIcc 0 t) :=
    ((hg.sub continuous_const).abs).continuousOn
  have hmem : (1 / 2 : ℝ) ∈ Set.uIcc (|g 0 - n|) (|g t - n|) :=
    Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
  obtain ⟨u, _, hu⟩ := intermediate_value_uIcc hcont hmem
  simp only at hu
  obtain ⟨m2, hm2⟩ := h u
  have hne2 : m2 ≠ n := by
    rintro rfl
    linarith
  have h2 := key m2 hne2
  have htri2 : |(m2 : ℝ) - n| ≤ |g u - n| + |g u - m2| := by
    have : (m2 : ℝ) - n = (g u - n) - (g u - m2) := by ring
    rw [this]
    exact abs_sub _ _
  linarith

theorem OMA.normle154103 (x : ℝ) (h : ‖(x : UnitAddCircle)‖ ≤ 1 / 4) :
    ∃ m : ℤ, |x - m| ≤ 1 / 4 :=
  ⟨round x, by rw [UnitAddCircle.norm_eq] at h; exact h⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154103.main) := by
  intro H
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let X := ↥(Set.Icc (1 : ℝ) 2) × UnitAddCircle
  have hmk : Continuous (fun x : ℝ => (x : UnitAddCircle)) := by
    first
      | exact AddCircle.continuous_mk'
      | exact continuous_quotient_mk'
      | exact continuous_coinduced_rng
  let φ : Flow ℝ X :=
    { toFun := fun t p => (p.1, p.2 + ((p.1.1 * t : ℝ) : UnitAddCircle))
      cont' := by
        refine (continuous_snd.fst).prodMk ((continuous_snd.snd).add (hmk.comp ?_))
        exact (continuous_subtype_val.comp continuous_snd.fst).mul continuous_fst
      map_add' := by
        intro t₁ t₂ p
        refine Prod.ext rfl ?_
        simp only [mul_add, AddCircle.coe_add]
        abel
      map_zero' := by
        intro p
        refine Prod.ext rfl ?_
        simp }
  have hφ : ∀ t (p : X), φ t p = (p.1, p.2 + ((p.1.1 * t : ℝ) : UnitAddCircle)) :=
    fun t p => rfl
  have hKH : OMA.S_mo_154103.KatokHasselblattAsQuoted φ := by
    refine ⟨1 / 4, by norm_num, ?_⟩
    intro x y s hs hs0 h1 h2
    have hr1 : (1 : ℝ) ≤ x.1.1 := x.1.2.1
    have hr2 : x.1.1 ≤ 2 := x.1.2.2
    have hr'1 : (1 : ℝ) ≤ y.1.1 := y.1.2.1
    have hr'2 : y.1.1 ≤ 2 := y.1.2.2
    -- self tracking
    have hex : ∀ t, ∃ m : ℤ, |x.1.1 * (t - s t) - m| ≤ 1 / 4 := by
      intro t
      apply OMA.normle154103
      have := (le_max_right _ _).trans (h1 t)
      rw [hφ, hφ, dist_eq_norm] at this
      have e : (x.2 + ((x.1.1 * t : ℝ) : UnitAddCircle)) - (x.2 + ((x.1.1 * s t : ℝ) : UnitAddCircle))
          = ((x.1.1 * (t - s t) : ℝ) : UnitAddCircle) := by
        rw [mul_sub, AddCircle.coe_sub]
        abel
      rw [e] at this
      exact this
    have hself : ∀ t, |x.1.1 * (t - s t)| ≤ 1 / 4 := by
      have hw0 := OMA.wind154103 (fun t => x.1.1 * (t - s t)) (by fun_prop) hex 0 (by simp [hs0])
      intro t
      simpa using hw0 t
    have hts : ∀ t, |t - s t| ≤ 1 / 4 := by
      intro t
      have := hself t
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < x.1.1)] at this
      nlinarith [abs_nonneg (t - s t)]
    obtain ⟨c, hc⟩ : ∃ c : ℝ, (c : UnitAddCircle) = y.2 - x.2 := QuotientAddGroup.mk_surjective _
    have hg2 : ∀ t, ∃ m : ℤ, |(x.1.1 * t - y.1.1 * s t - c) - m| ≤ 1 / 4 := by
      intro t
      apply OMA.normle154103
      have := (le_max_right _ _).trans (h2 t)
      rw [hφ, hφ, dist_eq_norm] at this
      have e : (x.2 + ((x.1.1 * t : ℝ) : UnitAddCircle)) - (y.2 + ((y.1.1 * s t : ℝ) : UnitAddCircle))
          = ((x.1.1 * t - y.1.1 * s t - c : ℝ) : UnitAddCircle) := by
        rw [AddCircle.coe_sub, AddCircle.coe_sub, hc]
        abel
      rw [e] at this
      exact this
    obtain ⟨m0, hm0⟩ := hg2 0
    have hw := OMA.wind154103 (fun t => x.1.1 * t - y.1.1 * s t - c) (by fun_prop) hg2 m0 hm0
    have hrr : x.1.1 = y.1.1 := by
      by_contra hne
      have hd : x.1.1 - y.1.1 ≠ 0 := sub_ne_zero.2 hne
      set T := (|c| + |(m0 : ℝ)| + 2) / (x.1.1 - y.1.1) with hT
      have hdT : (x.1.1 - y.1.1) * T = |c| + |(m0 : ℝ)| + 2 := by
        rw [hT]; field_simp
      have h3 : |x.1.1 * T - y.1.1 * s T - c - m0| ≤ 1 / 4 := hw T
      have h4 := hts T
      have e : x.1.1 * T - y.1.1 * s T - c - m0 =
          (x.1.1 - y.1.1) * T + y.1.1 * (T - s T) - c - m0 := by ring
      rw [e, hdT] at h3
      have h5 : |y.1.1 * (T - s T)| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y.1.1)]
        nlinarith [abs_nonneg (T - s T)]
      have h6 := abs_le.1 h5
      have h7 := abs_le.1 h3
      have h8 := le_abs_self c
      have h9 := le_abs_self (m0 : ℝ)
      linarith
    refine ⟨c / x.1.1, ?_⟩
    rw [hφ]
    refine Prod.ext (Subtype.ext hrr.symm) ?_
    have hx0 : x.1.1 ≠ 0 := by linarith
    show y.2 = x.2 + ((x.1.1 * (c / x.1.1) : ℝ) : UnitAddCircle)
    rw [mul_div_cancel₀ c hx0, hc]
    abel
  have hBW : ¬ OMA.S_mo_154103.BowenWalters φ := by
    intro hB
    obtain ⟨δ, hδ, hb⟩ := hB 1 one_pos
    set η := min δ 1 with hη
    have hη0 : 0 < η := lt_min hδ one_pos
    have hη1 : η ≤ 1 := min_le_right _ _
    have hηδ : η ≤ δ := min_le_left _ _
    let x : X := (⟨1, by norm_num, by norm_num⟩, 0)
    let y : X := (⟨1 + η, by linarith, by linarith⟩, 0)
    let s : ℝ → ℝ := fun t => t / (1 + η)
    have hs : Continuous s := by fun_prop
    have hs0 : s 0 = 0 := by simp [s]
    have htrack : ∀ t, dist (φ t x) (φ (s t) y) ≤ δ := by
      intro t
      rw [hφ, hφ, Prod.dist_eq]
      apply max_le
      · rw [Subtype.dist_eq, Real.dist_eq]
        simp only [x, y]
        rw [show (1 : ℝ) - (1 + η) = -η by ring, abs_neg, abs_of_pos hη0]
        exact hηδ
      · have e : (1 + η) * s t = 1 * t := by
          simp only [s]
          field_simp
        simp only [x, y]
        rw [e, dist_self]
        exact hδ.le
    obtain ⟨t0, _, hy⟩ := hb x y s hs hs0 htrack
    have := congrArg (fun p : X => p.1.1) hy
    simp only [hφ, x, y] at this
    linarith
  exact hBW ((H X φ).2 hKH)
