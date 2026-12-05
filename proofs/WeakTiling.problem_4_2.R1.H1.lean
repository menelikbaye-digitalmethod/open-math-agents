import OMAReductions.R_WeakTiling_problem_4_2_R1

/-!
Proof of `OMA.R_WeakTiling_problem_4_2_R1.H1`: every real weak tiling of a finite union
of separated open intervals induces an anchored finite-rank endpoint balance model via
the atomic part of `Measure.dirac 0 + ν` and the signed semigroup support theorem.
-/

namespace T

open MeasureTheory Set ENNReal Filter Topology

section LatticeRep

/-- Any finite tuple of real numbers lies in the integer span of a finite ℚ-linearly
independent family of real numbers. -/
private theorem F :
    ∀ (m : ℕ) (f : Fin m → ℝ),
      ∃ (d : ℕ) (r : Fin d → ℝ) (c : Fin m → Fin d → ℤ),
        (∀ q : Fin d → ℚ, (∑ k, (q k : ℝ) * r k = 0) → ∀ k, q k = 0) ∧
        (∀ j, ∑ k, (c j k : ℝ) * r k = f j)
  | 0, _ =>
    ⟨0, Fin.elim0, Fin.elim0, fun _ _ k ↦ k.elim0, fun j ↦ j.elim0⟩
  | m + 1, f => by
    obtain ⟨d, r, c, σ, α⟩ := F m (fun j ↦ f j.castSucc)
    by_cases hspan : ∃ q : Fin d → ℚ, ∑ k, (q k : ℝ) * r k = f (Fin.last m)
    · obtain ⟨q, hq⟩ := hspan
      let Q : ℕ := ∏ k : Fin d, (q k).den
      have q49 : 0 < Q := Finset.prod_pos fun k _ ↦ (q k).pos
      have q70 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q49.ne'
      have q81 : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q49.ne'
      let r' : Fin d → ℝ := fun k ↦ r k / (Q : ℝ)
      let q57 : Fin d → ℤ := fun k ↦ (q k).num * ((Q / (q k).den : ℕ) : ℤ)
      let c' : Fin (m + 1) → Fin d → ℤ :=
        Fin.snoc (fun j k ↦ (Q : ℤ) * c j k) q57
      refine ⟨d, r', c', ?_, ?_⟩
      · intro s hs k
        have q112 : ∑ i, ((s i / (Q : ℚ) : ℚ) : ℝ) * r i = 0 := by
          rw [← hs]
          apply Finset.sum_congr rfl
          intro i _
          simp only [r', Rat.cast_div, Rat.cast_natCast]
          ring
        have h0 := σ (fun i ↦ s i / (Q : ℚ)) q112 k
        exact (div_eq_zero_iff.mp h0).resolve_right q81
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · rw [← hq]
          simp only [c', Fin.snoc_last]
          apply Finset.sum_congr rfl
          intro k _
          have q108 : (q k).den ∣ Q :=
            Finset.dvd_prod_of_mem (fun i ↦ (q i).den) (Finset.mem_univ k)
          have q93 : ((Q / (q k).den : ℕ) : ℝ) * ((q k).den : ℝ) = (Q : ℝ) := by
            exact_mod_cast Nat.div_mul_cancel q108
          have q60 : ((q k).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q k).pos.ne'
          simp only [q57, r', Int.cast_mul, Int.cast_natCast, Rat.cast_def]
          field_simp [q70, q60]
          rw [← q93]
          ring
        · intro i
          simp only [c', Fin.snoc_castSucc, r', Int.cast_mul, Int.cast_natCast]
          rw [← α i]
          apply Finset.sum_congr rfl
          intro k _
          field_simp [q70]
    · let r' : Fin (d + 1) → ℝ := Fin.snoc r (f (Fin.last m))
      let c' : Fin (m + 1) → Fin (d + 1) → ℤ :=
        Fin.snoc (fun j ↦ Fin.snoc (c j) 0) (Fin.snoc (fun _ ↦ 0) 1)
      refine ⟨d + 1, r', c', ?_, ?_⟩
      · intro s hs
        rw [Fin.sum_univ_castSucc] at hs
        simp only [r', Fin.snoc_castSucc, Fin.snoc_last] at hs
        have q52 : s (Fin.last d) = 0 := by
          by_contra q83
          have q100 : (s (Fin.last d) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr q83
          apply hspan
          refine ⟨fun k ↦ -(s k.castSucc) / s (Fin.last d), ?_⟩
          have I : ∑ k : Fin d, ((-(s k.castSucc) / s (Fin.last d) : ℚ) : ℝ) * r k =
              -(∑ k : Fin d, (s k.castSucc : ℝ) * r k) / (s (Fin.last d) : ℝ) := by
            rw [← Finset.sum_neg_distrib, Finset.sum_div]
            apply Finset.sum_congr rfl
            intro k _
            simp only [Rat.cast_div, Rat.cast_neg]
            ring
          rw [I, div_eq_iff q100]
          linarith
        have q71 : ∑ k : Fin d, (s k.castSucc : ℝ) * r k = 0 := by
          simpa [q52] using hs
        intro k
        refine Fin.lastCases q52 (fun i ↦ σ (fun i ↦ s i.castSucc) q71 i) k
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp [c', r', Fin.sum_univ_castSucc]
        · intro i
          simp only [c', r', Fin.snoc_castSucc, Fin.sum_univ_castSucc, Fin.snoc_last,
            Int.cast_zero, zero_mul, add_zero]
          exact α i

end LatticeRep

section WeakTilingModel

private theorem J {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, a i < b i) (hb : ∀ i j, i < j → b i < a j) (hn : 0 < n) :
    (∀ i : Fin n, a ⟨0, hn⟩ ≤ a i) ∧ (∀ i : Fin n, b i ≤ b ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
  constructor
  · intro i
    by_cases h : (⟨0, hn⟩ : Fin n) = i
    · rw [h]
    · have Z : (⟨0, hn⟩ : Fin n) < i := lt_of_le_of_ne (Nat.zero_le i.val) h
      exact le_of_lt ((ha ⟨0, hn⟩).trans (hb ⟨0, hn⟩ i Z))
  · intro i
    let e : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    by_cases h : i = e
    · rw [h]
    · have Z : i < e := lt_of_le_of_ne (Nat.le_sub_one_of_lt i.isLt) h
      exact le_of_lt ((hb i e Z).trans (ha e))

private theorem G {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ)
    (ha : ∀ i, a i < b i) (hb : ∀ i j, i < j → b i < a j)
    (ν : Measure ℝ) (hν : WeakTiling.IsWeakTilingMeasure (⋃ i, Ioo (a i) (b i)) ν) :
    let Ω := ⋃ i, Ioo (a i) (b i)
    let μ := Measure.dirac (0 : ℝ) + ν
    let S (x : ℝ) := {t : ℝ | x - t ∈ Ω}
    IsLocallyFiniteMeasure μ ∧
    (∀ x, μ (S x) < ⊤) ∧
    (∀ᵐ x ∂volume, μ (S x) = 1 ∧ (x ∈ Ω → ν (S x) = 0)) := by
  intro Ω μ S
  have q47 : IsLocallyFiniteMeasure ν := hν.2.2.1
  have : IsLocallyFiniteMeasure ν := q47
  have : IsLocallyFiniteMeasure μ := by
    constructor
    intro x
    obtain ⟨s, hs, Z⟩ := q47.1 x
    refine ⟨s, hs, ?_⟩
    dsimp [μ]
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, Z⟩
  obtain ⟨q58, q59⟩ := J ha hb hn
  let i₀ : Fin n := ⟨0, hn⟩
  let e : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hS_sub (x : ℝ) : S x ⊆ Icc (x - b e) (x - a i₀) := by
    intro t ht
    rcases Set.mem_iUnion.mp ht with ⟨i, hi₁, hi₂⟩
    exact ⟨by linarith [q59 i], by linarith [q58 i]⟩
  have hμS_lt (x : ℝ) : μ (S x) < ⊤ :=
    lt_of_le_of_lt (measure_mono (hS_sub x)) isCompact_Icc.measure_lt_top
  have hνS_lt (x : ℝ) : ν (S x) < ⊤ :=
    lt_of_le_of_lt (measure_mono (hS_sub x)) isCompact_Icc.measure_lt_top
  refine ⟨inferInstance, hμS_lt, ?_⟩
  have Λ : MeasurableSet Ω := hν.2.1
  filter_upwards [hν.2.2.2] with x hx
  have q107 : MeasurableSet (S x) :=
    Λ.preimage (measurable_const.sub measurable_id)
  have hI : (∫ t, Ω.indicator (fun _ ↦ (1 : ℝ)) (x - t) ∂ν) = (ν (S x)).toReal := by
    have q91 : (fun t ↦ Ω.indicator (fun _ ↦ (1 : ℝ)) (x - t)) =
        (S x).indicator (fun _ ↦ (1 : ℝ)) := by
      funext t
      by_cases ht : x - t ∈ Ω <;> simp [Set.indicator, S, ht]
    rw [q91, integral_indicator_const (1 : ℝ) q107, smul_eq_mul, mul_one, Measure.real_def]
  rw [hI] at hx
  have q69 : ν (S x) ≠ ⊤ := (hνS_lt x).ne
  by_cases K : x ∈ Ω
  · have hc : x ∉ Ωᶜ := fun h ↦ h K
    rw [Set.indicator_of_notMem hc] at hx
    have q65 : ν (S x) = 0 := by
      have := congrArg ENNReal.ofReal hx
      rw [ENNReal.ofReal_toReal q69, ENNReal.ofReal_zero] at this
      exact this
    have q74 : (0 : ℝ) ∈ S x := by simpa [S] using K
    have q80 : μ (S x) = 1 := by
      simp [μ, Measure.add_apply, Measure.dirac_apply_of_mem q74, q65]
    exact ⟨q80, fun _ ↦ q65⟩
  · have hc : x ∈ Ωᶜ := K
    rw [Set.indicator_of_mem hc] at hx
    have q116 : ν (S x) = 1 := by
      have := congrArg ENNReal.ofReal hx
      rw [ENNReal.ofReal_toReal q69, ENNReal.ofReal_one] at this
      exact this
    have q74 : (0 : ℝ) ∉ S x := by simpa [S] using K
    have q80 : μ (S x) = 1 := by
      simp [μ, Measure.add_apply, Measure.dirac_apply' _ q107, Set.indicator_of_notMem q74, q116]
    exact ⟨q80, fun h ↦ (K h).elim⟩

private theorem o {n : ℕ} (a b : Fin n → ℝ)
    (ν : Measure ℝ)
    (q54 : ∀ᵐ y ∂volume, y ∈ (⋃ i, Ioo (a i) (b i)) →
      ν {t : ℝ | y - t ∈ ⋃ i, Ioo (a i) (b i)} = 0)
    {x t : ℝ} (hx : x ∈ ⋃ i, Ioo (a i) (b i)) (hxt : x - t ∈ ⋃ i, Ioo (a i) (b i)) :
    ν {t} = 0 := by
  let Ω := ⋃ i, Ioo (a i) (b i)
  have κ : IsOpen Ω := isOpen_iUnion fun _ ↦ isOpen_Ioo
  let U := Ω ∩ (fun y ↦ y - t) ⁻¹' Ω
  have q48 : IsOpen U := κ.inter (κ.preimage (continuous_id.sub continuous_const))
  have q79 : U.Nonempty := ⟨x, hx, hxt⟩
  have q61 : volume U ≠ 0 := q48.measure_ne_zero volume q79
  have q114 : ∃ y ∈ U, y ∈ Ω → ν {s : ℝ | y - s ∈ Ω} = 0 := by
    by_contra hall
    push Not at hall
    have ι : U ⊆ {y : ℝ | ¬ (y ∈ Ω → ν {s : ℝ | y - s ∈ Ω} = 0)} := fun y hy ↦ by
      obtain ⟨q77, q83⟩ := hall y hy
      exact fun h ↦ q83 (h q77)
    have h0 : volume {y : ℝ | ¬ (y ∈ Ω → ν {s : ℝ | y - s ∈ Ω} = 0)} = 0 :=
      ae_iff.mp q54
    exact q61 (le_antisymm ((measure_mono ι).trans (le_of_eq h0)) zero_le)
  obtain ⟨y, ⟨q77, hytΩ⟩, hy0⟩ := q114
  have ι : ({t} : Set ℝ) ⊆ {s : ℝ | y - s ∈ Ω} := by
    intro s hs
    rw [Set.mem_singleton_iff.mp hs]
    exact hytΩ
  exact le_antisymm ((measure_mono ι).trans (le_of_eq (hy0 q77))) zero_le

private theorem O {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ)
    (ha : ∀ i, a i < b i) (hb : ∀ i j, i < j → b i < a j)
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    (θ : ∀ᵐ x ∂volume, μ {t : ℝ | x - t ∈ ⋃ i, Ioo (a i) (b i)} = 1) :
    ∀ p : ℝ, ∑ i, μ {p - a i} = ∑ i, μ {p - b i} := by
  let Ω := ⋃ i, Ioo (a i) (b i)
  let S (x : ℝ) := {t : ℝ | x - t ∈ Ω}
  have hS_eq (x : ℝ) : S x = ⋃ i : Fin n, Ioo (x - b i) (x - a i) := by
    ext t
    simp only [S, Ω, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ioo]
    exact exists_congr fun i ↦ by constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hS_sum (x : ℝ) : μ (S x) = ∑ i : Fin n, μ (Ioo (x - b i) (x - a i)) := by
    rw [hS_eq x, measure_iUnion, tsum_fintype]
    · intro i j q110
      rw [Function.onFun, Set.disjoint_left]
      intro t q94 q95
      rcases lt_or_gt_of_ne q110 with h | h
      · have := hb i j h; linarith [q94.1, q95.2]
      · have := hb j i h; linarith [q95.1, q94.2]
    · intro i; exact measurableSet_Ioo
  let δ : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ b i - a i)
  have η : 0 < δ :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ sub_pos.mpr (ha i)
  have hδ_le (i : Fin n) : δ ≤ b i - a i := Finset.inf'_le _ (Finset.mem_univ i)
  have hdiff {y₁ y₂ : ℝ} (h₁ : μ (S y₁) = 1) (h₂ : μ (S y₂) = 1)
      (h12 : y₁ < y₂) (hsmall : y₂ - y₁ < δ) :
      ∑ i : Fin n, μ (Ioc (y₁ - b i) (y₂ - b i)) =
        ∑ i : Fin n, μ (Ico (y₁ - a i) (y₂ - a i)) := by
    have hlocal (i : Fin n) :
        μ (Ioo (y₂ - b i) (y₂ - a i)) + μ (Ioc (y₁ - b i) (y₂ - b i)) =
          μ (Ioo (y₁ - b i) (y₁ - a i)) + μ (Ico (y₁ - a i) (y₂ - a i)) := by
      have hlen : y₂ - y₁ < b i - a i := lt_of_lt_of_le hsmall (hδ_le i)
      have q63 : Disjoint (Ioo (y₂ - b i) (y₂ - a i)) (Ioc (y₁ - b i) (y₂ - b i)) := by
        rw [Set.disjoint_left]
        intro t q85 q89
        linarith [q85.1, q89.2]
      have q64 : Disjoint (Ioo (y₁ - b i) (y₁ - a i)) (Ico (y₁ - a i) (y₂ - a i)) := by
        rw [Set.disjoint_left]
        intro t q85 q89
        linarith [q85.2, q89.1]
      have q51 : Ioo (y₂ - b i) (y₂ - a i) ∪ Ioc (y₁ - b i) (y₂ - b i) =
          Ioo (y₁ - b i) (y₂ - a i) := by
        ext t
        simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ioc]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
        · intro ⟨h1, h2⟩
          by_cases h : y₂ - b i < t
          · exact Or.inl ⟨h, h2⟩
          · exact Or.inr ⟨h1, le_of_not_gt h⟩
      have q56 : Ioo (y₁ - b i) (y₁ - a i) ∪ Ico (y₁ - a i) (y₂ - a i) =
          Ioo (y₁ - b i) (y₂ - a i) := by
        ext t
        simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ico]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
        · intro ⟨h1, h2⟩
          by_cases h : t < y₁ - a i
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr ⟨le_of_not_gt h, h2⟩
      rw [← measure_union q63 measurableSet_Ioc, q51,
          ← measure_union q64 measurableSet_Ico, q56]
    have I := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hlocal i)
    simp only [Finset.sum_add_distrib, ← hS_sum, h₁, h₂] at I
    exact (ENNReal.add_right_inj one_ne_top).mp I
  have hex_good (u v : ℝ) (huv : u < v) : ∃ y ∈ Ioo u v, μ (S y) = 1 := by
    have ε : volume (Ioo u v) ≠ 0 :=
      isOpen_Ioo.measure_ne_zero volume ⟨(u + v) / 2, by constructor <;> linarith⟩
    by_contra hall
    push Not at hall
    have ι : Ioo u v ⊆ {y : ℝ | μ (S y) ≠ 1} := fun y hy ↦ hall y hy
    have h0 : volume {y : ℝ | μ (S y) ≠ 1} = 0 := ae_iff.mp θ
    exact ε (le_antisymm ((measure_mono ι).trans (le_of_eq h0)) zero_le)
  intro p
  have hex₁ (k : ℕ) : ∃ y ∈ Ioo (p - δ / 2 ^ (k + 2)) (p - δ / 2 ^ (k + 3)), μ (S y) = 1 := by
    apply hex_good
    have h2 : (0 : ℝ) < 2 ^ (k + 2) := by positivity
    have q82 : δ / 2 ^ (k + 3) < δ / 2 ^ (k + 2) := by
      rw [pow_succ]
      have : δ / (2 ^ (k + 2) * 2) = (δ / 2 ^ (k + 2)) / 2 := by ring
      rw [this]
      exact half_lt_self (div_pos η h2)
    linarith
  have hex₂ (k : ℕ) : ∃ y ∈ Ioo (p + δ / 2 ^ (k + 3)) (p + δ / 2 ^ (k + 2)), μ (S y) = 1 := by
    apply hex_good
    have h2 : (0 : ℝ) < 2 ^ (k + 2) := by positivity
    have q82 : δ / 2 ^ (k + 3) < δ / 2 ^ (k + 2) := by
      rw [pow_succ]
      have : δ / (2 ^ (k + 2) * 2) = (δ / 2 ^ (k + 2)) / 2 := by ring
      rw [this]
      exact half_lt_self (div_pos η h2)
    linarith
  choose y₁ hy₁_mem hy₁_eq using hex₁
  choose y₂ hy₂_mem hy₂_eq using hex₂
  have γ : Monotone y₁ := monotone_nat_of_le_succ fun k ↦
    le_of_lt ((hy₁_mem k).2.trans (hy₁_mem (k + 1)).1)
  have β : Antitone y₂ := antitone_nat_of_succ_le fun k ↦
    le_of_lt ((hy₂_mem (k + 1)).2.trans (hy₂_mem k).1)
  have V : Tendsto (fun k : ℕ ↦ δ / 2 ^ (k + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 := h1.const_mul (δ / 4)
    rw [mul_zero] at h2
    refine h2.congr fun k ↦ ?_
    rw [pow_add, inv_pow]
    field_simp
    ring
  have hB_inter (i : Fin n) : (⋂ k : ℕ, Ioc (y₁ k - b i) (y₂ k - b i)) = {p - b i} := by
    ext t
    simp only [Set.mem_iInter, Set.mem_Ioc, Set.mem_singleton_iff]
    constructor
    · intro ht
      have Φ : ∀ k : ℕ, |t - (p - b i)| ≤ δ / 2 ^ (k + 2) := fun k ↦ by
        have h1 := (hy₁_mem k).1
        have h2 := (hy₂_mem k).2
        have q117 := ht k
        rw [abs_le]
        constructor <;> linarith
      have ψ : |t - (p - b i)| ≤ 0 :=
        ge_of_tendsto V (Filter.Eventually.of_forall Φ)
      have h0 : t - (p - b i) = 0 := abs_eq_zero.mp (le_antisymm ψ (abs_nonneg _))
      linarith
    · rintro rfl k
      have h1 : (0 : ℝ) < δ / 2 ^ (k + 3) := by positivity
      exact ⟨by linarith [(hy₁_mem k).2], by linarith [(hy₂_mem k).1]⟩
  have hD_inter (i : Fin n) : (⋂ k : ℕ, Ico (y₁ k - a i) (y₂ k - a i)) = {p - a i} := by
    ext t
    simp only [Set.mem_iInter, Set.mem_Ico, Set.mem_singleton_iff]
    constructor
    · intro ht
      have Φ : ∀ k : ℕ, |t - (p - a i)| ≤ δ / 2 ^ (k + 2) := fun k ↦ by
        have h1 := (hy₁_mem k).1
        have h2 := (hy₂_mem k).2
        have q117 := ht k
        rw [abs_le]
        constructor <;> linarith
      have ψ : |t - (p - a i)| ≤ 0 :=
        ge_of_tendsto V (Filter.Eventually.of_forall Φ)
      have h0 : t - (p - a i) = 0 := abs_eq_zero.mp (le_antisymm ψ (abs_nonneg _))
      linarith
    · rintro rfl k
      have h1 : (0 : ℝ) < δ / 2 ^ (k + 3) := by positivity
      exact ⟨by linarith [(hy₁_mem k).2], by linarith [(hy₂_mem k).1]⟩
  have hB_tend (i : Fin n) :
      Tendsto (fun k : ℕ ↦ μ (Ioc (y₁ k - b i) (y₂ k - b i))) atTop (𝓝 (μ {p - b i})) := by
    rw [← hB_inter i]
    apply MeasureTheory.tendsto_measure_iInter_atTop
    · intro k; exact measurableSet_Ioc.nullMeasurableSet
    · intro k l Δ
      exact Set.Ioc_subset_Ioc (sub_le_sub_right (γ Δ) _)
        (sub_le_sub_right (β Δ) _)
    · refine ⟨0, ?_⟩
      exact (lt_of_le_of_lt (measure_mono Set.Ioc_subset_Icc_self) isCompact_Icc.measure_lt_top).ne
  have hD_tend (i : Fin n) :
      Tendsto (fun k : ℕ ↦ μ (Ico (y₁ k - a i) (y₂ k - a i))) atTop (𝓝 (μ {p - a i})) := by
    rw [← hD_inter i]
    apply MeasureTheory.tendsto_measure_iInter_atTop
    · intro k; exact measurableSet_Ico.nullMeasurableSet
    · intro k l Δ
      exact Set.Ico_subset_Ico (sub_le_sub_right (γ Δ) _)
        (sub_le_sub_right (β Δ) _)
    · refine ⟨0, ?_⟩
      exact (lt_of_le_of_lt (measure_mono Set.Ico_subset_Icc_self) isCompact_Icc.measure_lt_top).ne
  have heq_k (k : ℕ) :
      ∑ i : Fin n, μ (Ioc (y₁ k - b i) (y₂ k - b i)) =
        ∑ i : Fin n, μ (Ico (y₁ k - a i) (y₂ k - a i)) := by
    apply hdiff (hy₁_eq k) (hy₂_eq k)
    · have h1 : (0 : ℝ) < δ / 2 ^ (k + 3) := by positivity
      linarith [(hy₁_mem k).2, (hy₂_mem k).1]
    · have q105 : (4 : ℝ) ≤ 2 ^ (k + 2) := by
        have : (2 : ℝ) ^ 2 ≤ 2 ^ (k + 2) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 2 k)
        linarith
      have hdiv : δ / 2 ^ (k + 2) ≤ δ / 4 :=
        div_le_div_of_nonneg_left η.le (by norm_num) q105
      linarith [(hy₁_mem k).1, (hy₂_mem k).2]
  have q86 : Tendsto (fun k ↦ ∑ i : Fin n, μ (Ioc (y₁ k - b i) (y₂ k - b i))) atTop
      (𝓝 (∑ i : Fin n, μ {p - b i})) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ hB_tend i
  have q87 : Tendsto (fun k ↦ ∑ i : Fin n, μ (Ico (y₁ k - a i) (y₂ k - a i))) atTop
      (𝓝 (∑ i : Fin n, μ {p - a i})) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ hD_tend i
  exact (tendsto_nhds_unique (q86.congr heq_k) q87).symm

private theorem C {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ)
    (ha : ∀ i, a i < b i) (hb : ∀ i j, i < j → b i < a j)
    (W : ℝ → ℝ≥0∞)
    (ξ : ∀ p : ℝ, ∑ i, W (p - a i) = ∑ i, W (p - b i))
    (hdisj : ∀ t : ℝ, t ≠ 0 → W t ≠ 0 → ∀ x ∈ (⋃ i, Ioo (a i) (b i)),
      x - t ∉ (⋃ i, Ioo (a i) (b i))) :
    ∀ t : ℝ, W t ≠ 0 →
      t = 0 ∨
      (0 < t ∧ ∃ c : Fin n → ℕ, t = ∑ j, (c j : ℝ) * (b j - a j)) ∨
      (t < 0 ∧ ∃ c : Fin n → ℕ, t = -(∑ j, (c j : ℝ) * (b j - a j))) := by
  let Ω := ⋃ i, Ioo (a i) (b i)
  let L (j : Fin n) : ℝ := b j - a j
  let A : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ L
  have hLpos (j : Fin n) : 0 < L j := sub_pos.mpr (ha j)
  have B : 0 < A :=
    (Finset.lt_inf'_iff _).mpr fun j _ ↦ hLpos j
  have hLmin_le (j : Fin n) : A ≤ L j := Finset.inf'_le _ (Finset.mem_univ j)
  obtain ⟨q58, q59⟩ := J ha hb hn
  let i₀ : Fin n := ⟨0, hn⟩
  let e : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hnocross_right (s : ℝ) (hs : W s ≠ 0) (j : Fin n) :
      ¬ (a j + s < b e ∧ b e < b j + s) := by
    rintro ⟨h1, h2⟩
    have q55 : s ≠ 0 := by
      intro h0
      subst h0
      linarith [q59 j]
    let m := max (a e) (a j + s)
    have hm : m < b e := max_lt (ha e) h1
    let x := (m + b e) / 2
    have K : x ∈ Ω :=
      Set.mem_iUnion.mpr ⟨e, by dsimp [x, m]; linarith [le_max_left (a e) (a j + s)],
        by dsimp [x]; linarith⟩
    have Γ : x - s ∈ Ω :=
      Set.mem_iUnion.mpr ⟨j, by dsimp [x, m]; linarith [le_max_right (a e) (a j + s)],
        by dsimp [x]; linarith⟩
    exact hdisj s q55 hs x K Γ
  have hnocross_left (s : ℝ) (hs : W s ≠ 0) (j : Fin n) :
      ¬ (a j + s < a i₀ ∧ a i₀ < b j + s) := by
    rintro ⟨h1, h2⟩
    have q55 : s ≠ 0 := by
      intro h0
      subst h0
      linarith [q58 j]
    let m := min (b i₀) (b j + s)
    have hm : a i₀ < m := lt_min (ha i₀) h2
    let x := (a i₀ + m) / 2
    have K : x ∈ Ω :=
      Set.mem_iUnion.mpr ⟨i₀, by dsimp [x]; linarith,
        by dsimp [x, m]; linarith [min_le_left (b i₀) (b j + s)]⟩
    have Γ : x - s ∈ Ω :=
      Set.mem_iUnion.mpr ⟨j, by dsimp [x]; linarith,
        by dsimp [x, m]; linarith [min_le_right (b i₀) (b j + s)]⟩
    exact hdisj s q55 hs x K Γ
  have φ : ∀ (m : ℕ) (x : ℝ), b e ≤ x → x < b e + (m : ℝ) * A →
      (∃ k, W (x - a k) ≠ 0) → ∃ c : Fin n → ℕ, x = b e + ∑ j, (c j : ℝ) * L j := by
    intro m
    induction m with
    | zero =>
      intro x q90 q72 _
      simp at q72
      linarith
    | succ m ih =>
      intro x q90 q72 ⟨k, hk⟩
      by_cases hxeq : x = b e
      · refine ⟨0, by simp [hxeq]⟩
      · have hxgt : b e < x := lt_of_le_of_ne q90 (Ne.symm hxeq)
        have R : ∑ j, W (x - b j) ≠ 0 := by
          rw [← ξ x]
          intro h0
          exact hk ((Finset.sum_eq_zero_iff.mp h0) k (Finset.mem_univ k))
        have Θ : ∃ j, W (x - b j) ≠ 0 := by
          by_contra h
          push Not at h
          exact R (Finset.sum_eq_zero fun j _ ↦ h j)
        obtain ⟨j, hj⟩ := Θ
        let s := x - b j
        let x' := a j + s
        have hx'eq : x' = x - L j := by dsimp [x', s, L]; ring
        have q88 : b e ≤ x' := by
          by_contra Z
          push Not at Z
          exact hnocross_right s hj j ⟨Z, by dsimp [s]; linarith⟩
        have q73 : x' < b e + (m : ℝ) * A := by
          have := hLmin_le j
          push_cast at q72
          linarith
        obtain ⟨c', ω⟩ := ih x' q88 q73 ⟨j, by simpa [x', s] using hj⟩
        refine ⟨fun i ↦ if i = j then c' i + 1 else c' i, ?_⟩
        have I : (∑ i : Fin n, ((if i = j then c' i + 1 else c' i : ℕ) : ℝ) * L i) =
            (∑ i : Fin n, (c' i : ℝ) * L i) + L j := by
          have h1 : ∀ i : Fin n,
              ((if i = j then c' i + 1 else c' i : ℕ) : ℝ) * L i =
                (c' i : ℝ) * L i + if i = j then L i else 0 := by
            intro i
            split_ifs <;> push_cast <;> ring
          simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [I]
        linarith
  have χ : ∀ (m : ℕ) (y : ℝ), y ≤ a i₀ → a i₀ - (m : ℝ) * A < y →
      (∃ k, W (y - b k) ≠ 0) → ∃ c : Fin n → ℕ, y = a i₀ - ∑ j, (c j : ℝ) * L j := by
    intro m
    induction m with
    | zero =>
      intro y q101 q76 _
      simp at q76
      linarith
    | succ m ih =>
      intro y q101 q76 ⟨k, hk⟩
      by_cases hyeq : y = a i₀
      · refine ⟨0, by simp [hyeq]⟩
      · have hylt : y < a i₀ := lt_of_le_of_ne q101 hyeq
        have R : ∑ j, W (y - a j) ≠ 0 := by
          rw [ξ y]
          intro h0
          exact hk ((Finset.sum_eq_zero_iff.mp h0) k (Finset.mem_univ k))
        have Θ : ∃ j, W (y - a j) ≠ 0 := by
          by_contra h
          push Not at h
          exact R (Finset.sum_eq_zero fun j _ ↦ h j)
        obtain ⟨j, hj⟩ := Θ
        let s := y - a j
        let y' := b j + s
        have hy'eq : y' = y + L j := by dsimp [y', s, L]; ring
        have q84 : y' ≤ a i₀ := by
          by_contra hgt
          push Not at hgt
          exact hnocross_left s hj j ⟨by dsimp [s]; linarith, hgt⟩
        have q78 : a i₀ - (m : ℝ) * A < y' := by
          have := hLmin_le j
          push_cast at q76
          linarith
        obtain ⟨c', ω⟩ := ih y' q84 q78 ⟨j, by simpa [y', s] using hj⟩
        refine ⟨fun i ↦ if i = j then c' i + 1 else c' i, ?_⟩
        have I : (∑ i : Fin n, ((if i = j then c' i + 1 else c' i : ℕ) : ℝ) * L i) =
            (∑ i : Fin n, (c' i : ℝ) * L i) + L j := by
          have h1 : ∀ i : Fin n,
              ((if i = j then c' i + 1 else c' i : ℕ) : ℝ) * L i =
                (c' i : ℝ) * L i + if i = j then L i else 0 := by
            intro i
            split_ifs <;> push_cast <;> ring
          simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [I]
        linarith
  intro t ht
  rcases lt_trichotomy t 0 with hneg | rfl | ε
  · right; right
    refine ⟨hneg, ?_⟩
    have htle : t ≤ -(b i₀ - a i₀) := by
      by_contra hgt
      push Not at hgt
      let x := (a i₀ + b i₀ + t) / 2
      have K : x ∈ Ω := Set.mem_iUnion.mpr ⟨i₀, by dsimp [x]; linarith, by dsimp [x]; linarith⟩
      have q53 : x - t ∈ Ω :=
        Set.mem_iUnion.mpr ⟨i₀, by dsimp [x]; linarith, by dsimp [x]; linarith⟩
      exact hdisj t hneg.ne ht x K q53
    let y := b i₀ + t
    have q103 : y ≤ a i₀ := by dsimp [y]; linarith
    obtain ⟨m, hm⟩ := exists_nat_gt ((a i₀ - y) / A)
    have q104 : a i₀ - (m : ℝ) * A < y := by
      have := (div_lt_iff₀ B).mp hm
      linarith
    obtain ⟨c', ω⟩ := χ m y q103 q104 ⟨i₀, by simpa [y] using ht⟩
    refine ⟨fun i ↦ if i = i₀ then c' i + 1 else c' i, ?_⟩
    have I : (∑ i : Fin n, ((if i = i₀ then c' i + 1 else c' i : ℕ) : ℝ) * L i) =
        (∑ i : Fin n, (c' i : ℝ) * L i) + L i₀ := by
      have h1 : ∀ i : Fin n,
          ((if i = i₀ then c' i + 1 else c' i : ℕ) : ℝ) * L i =
            (c' i : ℝ) * L i + if i = i₀ then L i else 0 := by
        intro i
        split_ifs <;> push_cast <;> ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [I]
    dsimp [y, L] at ω ⊢
    linarith
  · exact Or.inl rfl
  · right; left
    refine ⟨ε, ?_⟩
    have htge : b e - a e ≤ t := by
      by_contra Z
      push Not at Z
      let x := (a e + t + b e) / 2
      have K : x ∈ Ω :=
        Set.mem_iUnion.mpr ⟨e, by dsimp [x]; linarith, by dsimp [x]; linarith⟩
      have q53 : x - t ∈ Ω :=
        Set.mem_iUnion.mpr ⟨e, by dsimp [x]; linarith, by dsimp [x]; linarith⟩
      exact hdisj t ε.ne' ht x K q53
    let x := a e + t
    have q92 : b e ≤ x := by dsimp [x]; linarith
    obtain ⟨m, hm⟩ := exists_nat_gt ((x - b e) / A)
    have q96 : x < b e + (m : ℝ) * A := by
      have := (div_lt_iff₀ B).mp hm
      linarith
    obtain ⟨c', ω⟩ := φ m x q92 q96 ⟨e, by simpa [x] using ht⟩
    refine ⟨fun i ↦ if i = e then c' i + 1 else c' i, ?_⟩
    have I : (∑ i : Fin n, ((if i = e then c' i + 1 else c' i : ℕ) : ℝ) * L i) =
        (∑ i : Fin n, (c' i : ℝ) * L i) + L e := by
      have h1 : ∀ i : Fin n,
          ((if i = e then c' i + 1 else c' i : ℕ) : ℝ) * L i =
            (c' i : ℝ) * L i + if i = e then L i else 0 := by
        intro i
        split_ifs <;> push_cast <;> ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [I]
    dsimp [x, L] at ω ⊢
    linarith

private theorem prove_H1 : OMA.R_WeakTiling_problem_4_2_R1.H1 := by
  intro n hn3 a b ha hb ν hν
  have hn : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn⟩
  let Ω := ⋃ i, Ioo (a i) (b i)
  let μ := Measure.dirac (0 : ℝ) + ν
  let W : ℝ → ℝ≥0∞ := fun t ↦ μ {t}
  obtain ⟨q75, _, θ⟩ := G hn a b ha hb ν hν
  have : IsLocallyFiniteMeasure μ := q75
  have q54 : ∀ᵐ y ∂volume, y ∈ Ω → ν {t : ℝ | y - t ∈ Ω} = 0 :=
    θ.mono fun _ h ↦ h.2
  have q68 : ∀ᵐ y ∂volume, μ {t : ℝ | y - t ∈ Ω} = 1 :=
    θ.mono fun _ h ↦ h.1
  have ξ : ∀ p : ℝ, ∑ i, W (p - a i) = ∑ i, W (p - b i) :=
    O hn a b ha hb μ q68
  have π : ∀ x ∈ Ω, ∀ t : ℝ, x - t ∈ Ω → ν {t} = 0 :=
    fun _ hx _ hxt ↦ o a b ν q54 hx hxt
  have q118 : W 0 = 1 := by
    let x₀ := (a i₀ + b i₀) / 2
    have q106 : x₀ ∈ Ω :=
      Set.mem_iUnion.mpr ⟨i₀, by dsimp [x₀]; linarith [ha i₀], by dsimp [x₀]; linarith [ha i₀]⟩
    have q65 : ν {0} = 0 := π x₀ q106 0 (by simpa using q106)
    simp [W, μ, Measure.add_apply, q65]
  have hWfin (t : ℝ) : W t ≠ ⊤ := isCompact_singleton.measure_lt_top.ne
  have hdisj (t : ℝ) (ht : t ≠ 0) (hWt : W t ≠ 0) (x : ℝ) (hx : x ∈ Ω) (hxt : x - t ∈ Ω) :
      False := by
    have q109 : ν {t} = W t := by
      simp [W, μ, Measure.add_apply, Pi.single_eq_of_ne ht.symm]
    exact hWt (q109.symm.trans (π x hx t hxt))
  have N := C hn a b ha hb W ξ hdisj
  let L (j : Fin n) : ℝ := b j - a j
  let E : Set ℝ := Set.range fun p : (Fin n × (Fin n → ℤ)) × Bool ↦
    (if p.2 then a p.1.1 else b p.1.1) + ∑ j, (p.1.2 j : ℝ) * L j
  have υ : E.Countable := Set.countable_range _
  have q50 : volume E = 0 := υ.measure_zero volume
  have q66 : ∃ z₀ ∈ Ioo (a i₀) (b i₀), z₀ ∉ E := by
    have ε : volume (Ioo (a i₀) (b i₀)) ≠ 0 :=
      isOpen_Ioo.measure_ne_zero volume
        ⟨(a i₀ + b i₀) / 2, by constructor <;> linarith [ha i₀]⟩
    by_contra hall
    push Not at hall
    exact ε (le_antisymm ((measure_mono hall).trans (le_of_eq q50)) zero_le)
  obtain ⟨z₀, Y, ζ⟩ := q66
  let f : Fin (2 * n + 1) → ℝ := fun idx ↦
    if h1 : idx.val < n then a ⟨idx.val, h1⟩
    else if h2 : idx.val < 2 * n then b ⟨idx.val - n, by omega⟩
    else z₀
  obtain ⟨d, r, c, σ, α⟩ := F (2 * n + 1) f
  let u : Fin n → Fin d → ℤ := fun i ↦ c ⟨i.val, by omega⟩
  let v : Fin n → Fin d → ℤ := fun i ↦ c ⟨n + i.val, by omega⟩
  let z : Fin d → ℤ := c ⟨2 * n, by omega⟩
  let x : (Fin d → ℤ) → ℝ := fun p ↦ ∑ k, (p k : ℝ) * r k
  have hx_add (p q : Fin d → ℤ) : x (p + q) = x p + x q := by
    simp [x, add_mul, Finset.sum_add_distrib]
  have hx_sub (p q : Fin d → ℤ) : x (p - q) = x p - x q := by
    simp [x, sub_mul, Finset.sum_sub_distrib]
  have hx_neg (p : Fin d → ℤ) : x (-p) = -x p := by
    simp [x, Finset.sum_neg_distrib]
  have X : x 0 = 0 := by simp [x]
  have P : Function.Injective x := by
    intro p q q115
    have h0 : ∑ k, (((p k - q k : ℤ) : ℚ) : ℝ) * r k = 0 := by
      have : ∑ k, ((p k : ℝ) - (q k : ℝ)) * r k = 0 := by
        simpa only [x, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using q115
      push_cast
      exact this
    funext k
    have hk := σ (fun k ↦ ((p k - q k : ℤ) : ℚ)) h0 k
    have hk' : p k - q k = 0 := by exact_mod_cast hk
    omega
  have hu (i : Fin n) : x (u i) = a i := by
    have h := α ⟨i.val, by omega⟩
    simpa [x, u, f, i.isLt] using h
  have hv (i : Fin n) : x (v i) = b i := by
    have h := α ⟨n + i.val, by omega⟩
    have h1 : ¬ (n + i.val < n) := by omega
    have h2 : n + i.val < 2 * n := by omega
    have h3 : (⟨n + i.val - n, by omega⟩ : Fin n) = i := by
      ext; dsimp; omega
    simpa [x, v, f, h1, h2, h3] using h
  have hz : x z = z₀ := by
    have h := α ⟨2 * n, by omega⟩
    have h1 : ¬ (2 * n < n) := by omega
    have h2 : ¬ (2 * n < 2 * n) := by omega
    simpa [x, z, f, h1, h2] using h
  let H : Fin n → Fin d → ℤ := fun j ↦ v j - u j
  have hell (j : Fin n) : x (H j) = L j := by
    rw [show H j = v j - u j from rfl, hx_sub, hv, hu]
  have hx_sum_nat (g : Fin n → ℕ) :
      x (∑ j : Fin n, fun k ↦ (g j : ℤ) * H j k) = ∑ j : Fin n, (g j : ℝ) * L j := by
    have q99 : ∀ (s : Finset (Fin n)),
        x (∑ j ∈ s, fun k ↦ (g j : ℤ) * H j k) = ∑ j ∈ s, (g j : ℝ) * L j := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [x]
      | insert j s hjs ih =>
        rw [Finset.sum_insert hjs, Finset.sum_insert hjs, hx_add, ih]
        congr 1
        rw [← hell j]
        simp only [x, Int.cast_mul, Int.cast_natCast, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
    exact q99 Finset.univ
  let A : ℝ := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ L
  have hLpos (j : Fin n) : 0 < L j := sub_pos.mpr (ha j)
  have B : 0 < A :=
    (Finset.lt_inf'_iff _).mpr fun j _ ↦ hLpos j
  have hLmin_le (j : Fin n) : A ≤ L j := Finset.inf'_le _ (Finset.mem_univ j)
  let M : ℝ := 1 + ∑ j : Fin n, ∑ k : Fin d, |(H j k : ℝ)|
  have q67 : 0 < M := by
    have hnn : 0 ≤ ∑ j : Fin n, ∑ k : Fin d, |(H j k : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp [M]
    linarith
  have hM_ge (j : Fin n) : ∑ k : Fin d, |(H j k : ℝ)| ≤ M := by
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun i : Fin n ↦ ∑ k : Fin d, |(H i k : ℝ)|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    dsimp [M]
    linarith
  let D : ℝ := M / A
  have τ : 0 < D := div_pos q67 B
  let w : (Fin d → ℤ) → ℝ≥0∞ := fun p ↦ W (x p)
  refine ⟨d, r, u, v, z, w, D, τ, hu, hv, fun p ↦ hWfin (x p), ?_, ?_, ?_, ?_, ?_⟩
  · change W (x 0) = 1
    rw [X]
    exact q118
  · intro p q62
    have hbound_nat (g : Fin n → ℕ) :
        (∑ k : Fin d, |(∑ j : Fin n, (g j : ℝ) * (H j k : ℝ))|) ≤
          D * (∑ j : Fin n, (g j : ℝ) * L j) := by
      calc
        ∑ k : Fin d, |∑ j : Fin n, (g j : ℝ) * (H j k : ℝ)|
            ≤ ∑ k : Fin d, ∑ j : Fin n, |(g j : ℝ) * (H j k : ℝ)| :=
              Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, ∑ k : Fin d, (g j : ℝ) * |(H j k : ℝ)| := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro j _
              apply Finset.sum_congr rfl
              intro k _
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (g j))]
        _ = ∑ j : Fin n, (g j : ℝ) * ∑ k : Fin d, |(H j k : ℝ)| := by
              apply Finset.sum_congr rfl
              intro j _
              rw [← Finset.mul_sum]
        _ ≤ ∑ j : Fin n, (g j : ℝ) * M := by
              apply Finset.sum_le_sum
              intro j _
              exact mul_le_mul_of_nonneg_left (hM_ge j) (Nat.cast_nonneg (g j))
        _ = D * ∑ j : Fin n, (g j : ℝ) * A := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              dsimp [D]
              field_simp [B.ne']
        _ ≤ D * ∑ j : Fin n, (g j : ℝ) * L j := by
              apply mul_le_mul_of_nonneg_left _ τ.le
              apply Finset.sum_le_sum
              intro j _
              exact mul_le_mul_of_nonneg_left (hLmin_le j) (Nat.cast_nonneg (g j))
    rcases N (x p) q62 with hx0 | ⟨hxpos, g, hg⟩ | ⟨hxneg, g, hg⟩
    · have q111 : p = 0 := P (hx0.trans X.symm)
      subst q111
      simp
    · have ο : p = ∑ j : Fin n, fun k ↦ (g j : ℤ) * H j k :=
        P (hg.trans (hx_sum_nat g).symm)
      have hcoord (k : Fin d) : (p k : ℝ) = ∑ j : Fin n, (g j : ℝ) * (H j k : ℝ) := by
        rw [ο]
        simp [Finset.sum_apply]
      calc
        ∑ k : Fin d, |(p k : ℝ)|
            = ∑ k : Fin d, |∑ j : Fin n, (g j : ℝ) * (H j k : ℝ)| := by
              apply Finset.sum_congr rfl
              intro k _
              rw [hcoord k]
        _ ≤ D * ∑ j : Fin n, (g j : ℝ) * L j := hbound_nat g
        _ = D * |x p| := by rw [← hg, abs_of_pos hxpos]
    · have ο : p = -(∑ j : Fin n, fun k ↦ (g j : ℤ) * H j k) :=
        P (by rw [hx_neg, hx_sum_nat]; exact hg)
      have hcoord (k : Fin d) : (p k : ℝ) = -(∑ j : Fin n, (g j : ℝ) * (H j k : ℝ)) := by
        rw [ο]
        simp [Finset.sum_apply]
      calc
        ∑ k : Fin d, |(p k : ℝ)|
            = ∑ k : Fin d, |∑ j : Fin n, (g j : ℝ) * (H j k : ℝ)| := by
              apply Finset.sum_congr rfl
              intro k _
              rw [hcoord k, abs_neg]
        _ ≤ D * ∑ j : Fin n, (g j : ℝ) * L j := hbound_nat g
        _ = D * |x p| := by rw [abs_of_neg hxneg, hg, neg_neg]
  · intro p
    have h1 : ∑ i : Fin n, w (p - u i) = ∑ i : Fin n, W (x p - a i) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [w]
      rw [hx_sub, hu]
    have h2 : ∑ i : Fin n, w (p - v i) = ∑ i : Fin n, W (x p - b i) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [w]
      rw [hx_sub, hv]
    rw [h1, h2]
    exact ξ (x p)
  · exact ⟨i₀, by change a i₀ < x z; rw [hz]; exact Y.1,
      by change x z < b i₀; rw [hz]; exact Y.2⟩
  · intro p hp q62 i
    change x z < a i + x p ∨ b i + x p < x z
    rw [hz]
    have ρ : x p ≠ 0 := fun h ↦ hp (P (h.trans X.symm))
    have Ξ : ¬ (a i + x p < z₀ ∧ z₀ < b i + x p) := by
      rintro ⟨h1, h2⟩
      have q113 : z₀ ∈ Ω := Set.mem_iUnion.mpr ⟨i₀, Y⟩
      have q97 : z₀ - x p ∈ Ω := Set.mem_iUnion.mpr ⟨i, by linarith, by linarith⟩
      exact hdisj (x p) ρ q62 z₀ q113 q97
    have Ψ : ∃ g : Fin n → ℤ, x p = ∑ j, (g j : ℝ) * L j := by
      rcases N (x p) q62 with hx0 | ⟨_, g, hg⟩ | ⟨_, g, hg⟩
      · exact (ρ hx0).elim
      · exact ⟨fun j ↦ (g j : ℤ), by simpa using hg⟩
      · exact ⟨fun j ↦ -((g j : ℤ)), by simp [hg, Finset.sum_neg_distrib, L]⟩
    obtain ⟨g, hg⟩ := Ψ
    have q102 : z₀ ≠ a i + x p := fun h ↦
      ζ ⟨((i, g), true), by simpa [hg] using h.symm⟩
    have q98 : z₀ ≠ b i + x p := fun h ↦
      ζ ⟨((i, g), false), by simpa [hg] using h.symm⟩
    rcases lt_or_gt_of_ne q102 with h | h
    · exact Or.inl h
    · rcases lt_or_gt_of_ne q98 with h' | h'
      · exact (Ξ ⟨h, h'⟩).elim
      · exact Or.inr h'

end WeakTilingModel

end T

theorem OMA.solution : OMA.R_WeakTiling_problem_4_2_R1.H1 :=
  T.prove_H1
