import OMAStatements.S_mo_209932
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_209932.main := by
  intro X _ hex hcat σ τ hσ hτ T t ht
  dsimp only
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain hzero | hpos := hT.eq_or_lt
  · have ht0 : t = 0 := le_antisymm (ht.2.trans_eq hzero.symm) ht.1
    subst T
    subst t
    constructor
    · linarith [dist_nonneg (x := σ 0) (y := τ 0)]
    · have hn : 0 ≤ sSup ((fun r : ℝ => dist (σ (0+r)) (τ (0+r))) '' Set.Icc 0 1) := by
        apply Real.sSup_nonneg
        rintro _ ⟨r, _, rfl⟩
        exact dist_nonneg
      linarith
  let s := t/T
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hpos.le, (div_le_one hpos).2 ht.2⟩
  have hst : s*T = t := div_mul_cancel₀ _ hpos.ne'
  have common : ∀ (x y z m n : X) (a : ℝ), a ∈ Set.Icc 0 1 →
      dist x m = a * dist x y → dist m y = (1-a) * dist x y →
      dist x n = a * dist x z → dist n z = (1-a) * dist x z →
      dist m n ≤ a * dist y z := by
    intro x y z m n a ha hm hmy hn hnz
    have A := hcat x z n m a ha hn hnz
    have B := hcat x y m z a ha hm hmy
    rw [dist_comm m x, hm, dist_comm m z] at A
    rw [dist_comm z x, dist_comm z y] at B
    have C := mul_le_mul_of_nonneg_left B ha.1
    have H : dist m n ^ 2 ≤ (a * dist y z)^2 := by
      nlinarith only [A, C]
    exact le_of_sq_le_sq H (mul_nonneg ha.1 dist_nonneg)
  have point : ∀ r : ℝ, dist (σ (t+r)) (τ (t+r)) ≤
      (1-s)*dist (σ r) (τ r) + s*dist (σ (T+r)) (τ (T+r)) := by
    intro r
    have ends (γ : ℝ → X) (hγ : ∀ u v, dist (γ u) (γ v) = |u-v|) :
        dist (γ r) (γ (t+r)) = s * dist (γ r) (γ (T+r)) ∧
        dist (γ (t+r)) (γ (T+r)) = (1-s) * dist (γ r) (γ (T+r)) := by
      simp only [hγ]
      rw [show r-(t+r) = -t by ring, abs_neg, abs_of_nonneg ht.1,
          show r-(T+r) = -T by ring, abs_neg, abs_of_nonneg hT,
          show t+r-(T+r) = -(T-t) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      constructor <;> linarith
    obtain ⟨sm, sm'⟩ := ends σ hσ
    obtain ⟨tm, tm'⟩ := ends τ hτ
    obtain ⟨n, hn, hn'⟩ := hex (σ r) (τ (T+r)) s hs
    have L := common (σ r) (σ (T+r)) (τ (T+r)) (σ (t+r)) n s hs sm sm' hn hn'
    have hr : 1-s ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
    have R := common (τ (T+r)) (σ r) (τ r) n (τ (t+r)) (1-s) hr
      (by simpa [dist_comm] using hn')
      (by simpa [dist_comm] using hn)
      (by simpa [dist_comm] using tm')
      (by simpa [dist_comm] using tm)
    linarith [dist_triangle (σ (t+r)) n (τ (t+r))]
  have bd (a : ℝ) : BddAbove ((fun r : ℝ => dist (σ (a+r)) (τ (a+r))) '' Set.Icc 0 1) := by
    refine ⟨dist (σ a) (τ a) + 2, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have hh := dist_triangle4 (σ (a+r)) (σ a) (τ a) (τ (a+r))
    rw [hσ, hτ, show a+r-a = r by ring, show a-(a+r) = -r by ring, abs_neg, abs_of_nonneg hr.1] at hh
    linarith [hr.2]
  have endpoint (a r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
      dist (σ (a+r)) (τ (a+r)) ≤ sSup ((fun r : ℝ => dist (σ (a+r)) (τ (a+r))) '' Set.Icc 0 1) :=
    le_csSup (bd a) ⟨r, hr, rfl⟩
  constructor
  · have hh := point 0
    simp only [add_zero] at hh
    nlinarith [mul_nonneg hs.1 (dist_nonneg (x := σ 0) (y := τ 0)),
      mul_nonneg (sub_nonneg.mpr hs.2) (dist_nonneg (x := σ T) (y := τ T))]
  · apply csSup_le (Set.Nonempty.image _ ⟨0, by simp⟩)
    rintro _ ⟨r, hr, rfl⟩
    have E0 := mul_le_mul_of_nonneg_left (endpoint 0 r hr) (sub_nonneg.mpr hs.2)
    have ET := mul_le_mul_of_nonneg_left (endpoint T r hr) hs.1
    have N0 := dist_nonneg.trans (endpoint 0 r hr)
    have NT := dist_nonneg.trans (endpoint T r hr)
    have P := point r
    simp only [zero_add] at E0 N0 ⊢
    nlinarith [mul_nonneg hs.1 N0, mul_nonneg (sub_nonneg.mpr hs.2) NT]
