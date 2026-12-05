import OMAStatements.S_mo_98493

-- Problem: The multiplication game on the free group
-- Upstream: formal-conjectures statements/mo-98493.lean:0 (declaration OMA.S_mo_98493.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO98493Proof

open OMA.S_mo_98493
open scoped BigOperators

def FAPSet : Set (Set GroupOfMoves → ℝ) :=
  {m | m ∅ = 0 ∧ m Set.univ = 1 ∧ (∀ s, 0 ≤ m s) ∧
       (∀ s t, Disjoint s t → m (s ∪ t) = m s + m t)}

def toFAP (m : Set GroupOfMoves → ℝ) (hm : m ∈ FAPSet) : FinitelyAdditiveProbability :=
  ⟨m, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2⟩

lemma mass_mem_FAPSet (μ : FinitelyAdditiveProbability) : μ.mass ∈ FAPSet :=
  ⟨μ.empty, μ.univ, μ.nonneg, μ.union⟩

lemma fap_mono {m : Set GroupOfMoves → ℝ} (hm : m ∈ FAPSet)
    {s t : Set GroupOfMoves} (hst : s ⊆ t) : m s ≤ m t := by
  have h1 : t = s ∪ (t \ s) := (Set.union_sdiff_cancel hst).symm
  rw [h1, hm.2.2.2 s (t \ s) disjoint_sdiff_self_right]
  linarith [hm.2.2.1 (t \ s)]

lemma fap_le_one {m : Set GroupOfMoves → ℝ} (hm : m ∈ FAPSet) (s : Set GroupOfMoves) :
    m s ≤ 1 := by
  calc m s ≤ m Set.univ := fap_mono hm (Set.subset_univ s)
    _ = 1 := hm.2.1

noncomputable def diracMass (g : GroupOfMoves) : Set GroupOfMoves → ℝ :=
  fun s => by classical exact if g ∈ s then 1 else 0

lemma diracMass_mem (g : GroupOfMoves) : diracMass g ∈ FAPSet := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [diracMass]
  · simp [diracMass]
  · intro s
    simp only [diracMass]
    split_ifs <;> norm_num
  · intro s t hst
    simp only [diracMass, Set.mem_union]
    by_cases hs : g ∈ s
    · have ht : g ∉ t := Set.disjoint_left.mp hst hs
      simp [hs, ht]
    · by_cases ht : g ∈ t
      · simp [hs, ht]
      · simp [hs, ht]

lemma fapSet_nonempty : FAPSet.Nonempty :=
  ⟨diracMass 1, diracMass_mem 1⟩

lemma fapSet_convex : Convex ℝ FAPSet := by
  intro m₁ hm₁ m₂ hm₂ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hm₁.1, hm₂.1]
  · simp [hm₁.2.1, hm₂.2.1, hab]
  · intro s
    exact add_nonneg (mul_nonneg ha (hm₁.2.2.1 s)) (mul_nonneg hb (hm₂.2.2.1 s))
  · intro s t hst
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hm₁.2.2.2 s t hst, hm₂.2.2.2 s t hst]
    ring

lemma fapSet_isClosed : IsClosed FAPSet := by
  have h1 : IsClosed {m : Set GroupOfMoves → ℝ | m ∅ = 0} :=
    isClosed_eq (continuous_apply ∅) continuous_const
  have h2 : IsClosed {m : Set GroupOfMoves → ℝ | m Set.univ = 1} :=
    isClosed_eq (continuous_apply Set.univ) continuous_const
  have h3_eq : {m : Set GroupOfMoves → ℝ | ∀ s, 0 ≤ m s} =
      ⋂ s : Set GroupOfMoves, {m | 0 ≤ m s} := by
    ext m
    simp
  have h3 : IsClosed {m : Set GroupOfMoves → ℝ | ∀ s, 0 ≤ m s} := by
    rw [h3_eq]
    exact isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)
  have h4_eq : {m : Set GroupOfMoves → ℝ |
      ∀ s t, Disjoint s t → m (s ∪ t) = m s + m t} =
      ⋂ s : Set GroupOfMoves, ⋂ t : Set GroupOfMoves, ⋂ (_ : Disjoint s t),
        {m | m (s ∪ t) = m s + m t} := by
    ext m
    simp
  have h4 : IsClosed {m : Set GroupOfMoves → ℝ |
      ∀ s t, Disjoint s t → m (s ∪ t) = m s + m t} := by
    rw [h4_eq]
    exact isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply (s ∪ t))
          ((continuous_apply s).add (continuous_apply t))
  exact h1.inter (h2.inter (h3.inter h4))

lemma fapSet_isCompact : IsCompact FAPSet := by
  have hsub : FAPSet ⊆ Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro m hm s _
    exact ⟨hm.2.2.1 s, fap_le_one hm s⟩
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset fapSet_isClosed hsub

lemma convexComb_mem {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (μ : ι → Set GroupOfMoves → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hμ : ∀ i, μ i ∈ FAPSet) :
    (fun s => ∑ i, w i * μ i s) ∈ FAPSet := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [fun i => (hμ i).1]
  · simp [fun i => (hμ i).2.1, hsum]
  · intro s
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ((hμ i).2.2.1 s)
  · intro s t hst
    simp_rw [fun i => (hμ i).2.2.2 s t hst, mul_add, Finset.sum_add_distrib]

noncomputable def evalInt (m : Set GroupOfMoves → ℝ) (f : GroupOfMoves → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, m {y | t < f y}

lemma superlevel_antitone {m : Set GroupOfMoves → ℝ} (hm : m ∈ FAPSet)
    (f : GroupOfMoves → ℝ) : Antitone (fun t : ℝ => m {y | t < f y}) := by
  intro a b hab
  exact fap_mono hm fun y hy => lt_of_le_of_lt hab hy

lemma superlevel_intervalIntegrable {m : Set GroupOfMoves → ℝ} (hm : m ∈ FAPSet)
    (f : GroupOfMoves → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => m {y | t < f y}) MeasureTheory.volume a b :=
  (superlevel_antitone hm f).intervalIntegrable

lemma evalInt_mono {m : Set GroupOfMoves → ℝ} (hm : m ∈ FAPSet)
    {f g : GroupOfMoves → ℝ} (hfg : ∀ y, f y ≤ g y) :
    evalInt m f ≤ evalInt m g :=
  intervalIntegral.integral_mono_on zero_le_one
    (superlevel_intervalIntegrable hm f 0 1)
    (superlevel_intervalIntegrable hm g 0 1)
    fun _ _ => fap_mono hm fun y hy => lt_of_lt_of_le hy (hfg y)

lemma evalInt_const {m : Set GroupOfMoves → ℝ} (hm : m ∈ FAPSet)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    evalInt m (fun _ => c) = c := by
  unfold evalInt
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (superlevel_intervalIntegrable hm (fun _ => c) 0 c)
    (superlevel_intervalIntegrable hm (fun _ => c) c 1)]
  have h1 : ∫ t in (0 : ℝ)..c, m {y | t < c} = ∫ _ in (0 : ℝ)..c, (1 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ c :=
      MeasureTheory.ae_iff.mpr (by simp)
    filter_upwards [hne] with t htc ht
    rw [Set.uIoc_of_le hc0] at ht
    have hlt : t < c := lt_of_le_of_ne ht.2 htc
    have hset : {y : GroupOfMoves | t < c} = Set.univ := by
      ext y
      simp [hlt]
    rw [hset, hm.2.1]
  have h2 : ∫ t in c..(1 : ℝ), m {y | t < c} = ∫ _ in c..(1 : ℝ), (0 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le hc1] at ht
    have hset : {y : GroupOfMoves | t < c} = ∅ := by
      ext y
      simp [not_lt.mpr (le_of_lt ht.1)]
    rw [hset, hm.1]
  rw [h1, h2]
  simp

lemma evalInt_dirac (g : GroupOfMoves) {f : GroupOfMoves → ℝ}
    (hf0 : 0 ≤ f g) (hf1 : f g ≤ 1) :
    evalInt (diracMass g) f = f g := by
  have heq : evalInt (diracMass g) f = evalInt (diracMass g) (fun _ => f g) := by
    unfold evalInt
    apply intervalIntegral.integral_congr
    intro t _
    classical
    simp [diracMass]
  rw [heq, evalInt_const (diracMass_mem g) hf0 hf1]

lemma evalInt_linear_comb {m₁ m₂ : Set GroupOfMoves → ℝ}
    (hm₁ : m₁ ∈ FAPSet) (hm₂ : m₂ ∈ FAPSet) (a b : ℝ) (f : GroupOfMoves → ℝ) :
    evalInt (a • m₁ + b • m₂) f = a * evalInt m₁ f + b * evalInt m₂ f := by
  unfold evalInt
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_add
    ((superlevel_intervalIntegrable hm₁ f 0 1).const_mul a)
    ((superlevel_intervalIntegrable hm₂ f 0 1).const_mul b),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

lemma evalInt_continuousOn (f : GroupOfMoves → ℝ) :
    ContinuousOn (fun m => evalInt m f) FAPSet := by
  let approx : ℕ → (Set GroupOfMoves → ℝ) → ℝ := fun n m =>
    (1 / ((n + 1 : ℕ) : ℝ)) *
      ∑ k ∈ Finset.range (n + 1), m {y | ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) < f y}
  have hcont : ∀ n, ContinuousOn (approx n) FAPSet := by
    intro n
    apply Continuous.continuousOn
    exact continuous_const.mul (continuous_finsetSum _ fun k _ => continuous_apply _)
  have hbound : ∀ n, ∀ m ∈ FAPSet,
      |evalInt m f - approx n m| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
    intro n m hm
    set N : ℕ := n + 1
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    let pts : ℕ → ℝ := fun k => (k : ℝ) / (N : ℝ)
    have hsplit : evalInt m f =
        ∑ k ∈ Finset.range N, ∫ t in pts k..pts (k + 1), m {y | t < f y} := by
      unfold evalInt
      have h0 : pts 0 = 0 := by simp [pts]
      have h1 : pts N = 1 := by simp [pts, hNpos.ne']
      rw [← h0, ← h1]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
        superlevel_intervalIntegrable hm f (pts k) (pts (k + 1))).symm
    have hlo : approx n m ≤ evalInt m f := by
      rw [hsplit]
      have hterm : ∀ k ∈ Finset.range N,
          (1 / (N : ℝ)) * m {y | pts (k + 1) < f y} ≤
            ∫ t in pts k..pts (k + 1), m {y | t < f y} := by
        intro k _
        have hle : pts k ≤ pts (k + 1) := by
          dsimp [pts]
          gcongr
          omega
        have hsub : pts (k + 1) - pts k = 1 / (N : ℝ) := by
          dsimp [pts]
          push_cast
          ring
        calc (1 / (N : ℝ)) * m {y | pts (k + 1) < f y}
            = ∫ _ in pts k..pts (k + 1), m {y | pts (k + 1) < f y} := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hsub]
          _ ≤ ∫ t in pts k..pts (k + 1), m {y | t < f y} := by
              apply intervalIntegral.integral_mono_on hle intervalIntegrable_const
                (superlevel_intervalIntegrable hm f _ _)
              intro t ht
              exact superlevel_antitone hm f ht.2
      calc approx n m
          = ∑ k ∈ Finset.range N, (1 / (N : ℝ)) * m {y | pts (k + 1) < f y} := by
            simp [approx, pts, Finset.mul_sum, N]
        _ ≤ ∑ k ∈ Finset.range N, ∫ t in pts k..pts (k + 1), m {y | t < f y} :=
            Finset.sum_le_sum hterm
    have hhi : evalInt m f ≤ approx n m + 1 / (N : ℝ) := by
      rw [hsplit]
      have hterm : ∀ k ∈ Finset.range N,
          ∫ t in pts k..pts (k + 1), m {y | t < f y} ≤
            (1 / (N : ℝ)) * m {y | pts k < f y} := by
        intro k _
        have hle : pts k ≤ pts (k + 1) := by
          dsimp [pts]
          gcongr
          omega
        have hsub : pts (k + 1) - pts k = 1 / (N : ℝ) := by
          dsimp [pts]
          push_cast
          ring
        calc ∫ t in pts k..pts (k + 1), m {y | t < f y}
            ≤ ∫ _ in pts k..pts (k + 1), m {y | pts k < f y} := by
              apply intervalIntegral.integral_mono_on hle
                (superlevel_intervalIntegrable hm f _ _) intervalIntegrable_const
              intro t ht
              exact superlevel_antitone hm f ht.1
          _ = (1 / (N : ℝ)) * m {y | pts k < f y} := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hsub]
      have hsum_le : ∑ k ∈ Finset.range N, ∫ t in pts k..pts (k + 1), m {y | t < f y} ≤
          (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, m {y | pts k < f y} := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm
      have htele :
          ∑ k ∈ Finset.range N, m {y | pts k < f y} -
            ∑ k ∈ Finset.range N, m {y | pts (k + 1) < f y} =
          m {y | pts 0 < f y} - m {y | pts N < f y} := by
        have := Finset.sum_range_sub' (fun k => m {y | pts k < f y}) N
        simpa [Finset.sum_sub_distrib] using this
      have hdiff_le : m {y | pts 0 < f y} - m {y | pts N < f y} ≤ 1 := by
        linarith [fap_le_one hm {y | pts 0 < f y}, hm.2.2.1 {y | pts N < f y}]
      have hmul : (1 / (N : ℝ)) *
          (∑ k ∈ Finset.range N, m {y | pts k < f y} -
            ∑ k ∈ Finset.range N, m {y | pts (k + 1) < f y}) ≤ 1 / (N : ℝ) := by
        rw [htele]
        nlinarith [one_div_pos.mpr hNpos]
      have happrox_eq : approx n m =
          (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, m {y | pts (k + 1) < f y} := by
        simp [approx, pts, N]
      linarith
    rw [abs_le]
    constructor <;> linarith
  have hunif : TendstoUniformlyOn approx (fun m => evalInt m f) Filter.atTop FAPSet := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn m hm
    rw [Real.dist_eq]
    calc |evalInt m f - approx n m| ≤ 1 / ((n + 1 : ℕ) : ℝ) := hbound n m hm
      _ ≤ 1 / ((N₀ + 1 : ℕ) : ℝ) := by
        gcongr
      _ < ε := by simpa using hN₀
  exact hunif.continuousOn (Filter.Eventually.of_forall hcont).frequently

def rowPayoff (W : Set GroupOfMoves) (m : Set GroupOfMoves → ℝ) (y : GroupOfMoves) : ℝ :=
  m {x | x * y ∈ W}

noncomputable def minRow (W : Set GroupOfMoves) (m : Set GroupOfMoves → ℝ) : ℝ :=
  ⨅ y : GroupOfMoves, rowPayoff W m y

noncomputable def gameVal (W : Set GroupOfMoves) : ℝ :=
  sSup (minRow W '' FAPSet)

lemma rowPayoff_nonneg (W : Set GroupOfMoves) {m : Set GroupOfMoves → ℝ}
    (hm : m ∈ FAPSet) (y : GroupOfMoves) : 0 ≤ rowPayoff W m y :=
  hm.2.2.1 _

lemma rowPayoff_le_one (W : Set GroupOfMoves) {m : Set GroupOfMoves → ℝ}
    (hm : m ∈ FAPSet) (y : GroupOfMoves) : rowPayoff W m y ≤ 1 :=
  fap_le_one hm _

lemma rowPayoff_bddBelow (W : Set GroupOfMoves) {m : Set GroupOfMoves → ℝ}
    (hm : m ∈ FAPSet) : BddBelow (Set.range (rowPayoff W m)) :=
  ⟨0, by rintro _ ⟨y, rfl⟩; exact rowPayoff_nonneg W hm y⟩

lemma minRow_nonneg (W : Set GroupOfMoves) {m : Set GroupOfMoves → ℝ}
    (hm : m ∈ FAPSet) : 0 ≤ minRow W m :=
  le_ciInf fun y => rowPayoff_nonneg W hm y

lemma minRow_le_one (W : Set GroupOfMoves) {m : Set GroupOfMoves → ℝ}
    (hm : m ∈ FAPSet) : minRow W m ≤ 1 :=
  (ciInf_le (rowPayoff_bddBelow W hm) 1).trans (rowPayoff_le_one W hm 1)

lemma minRow_image_nonempty (W : Set GroupOfMoves) : (minRow W '' FAPSet).Nonempty :=
  fapSet_nonempty.image (minRow W)

lemma minRow_image_bddAbove (W : Set GroupOfMoves) : BddAbove (minRow W '' FAPSet) :=
  ⟨1, by rintro _ ⟨m, hm, rfl⟩; exact minRow_le_one W hm⟩

lemma minRow_le_evalInt (W : Set GroupOfMoves) {m n : Set GroupOfMoves → ℝ}
    (hm : m ∈ FAPSet) (hn : n ∈ FAPSet) :
    minRow W m ≤ evalInt n (rowPayoff W m) := by
  calc minRow W m
      = evalInt n (fun _ => minRow W m) :=
        (evalInt_const hn (minRow_nonneg W hm) (minRow_le_one W hm)).symm
    _ ≤ evalInt n (rowPayoff W m) :=
        evalInt_mono hn fun y => ciInf_le (rowPayoff_bddBelow W hm) y

lemma exists_optimal_row (W : Set GroupOfMoves) :
    ∃ μ₀ ∈ FAPSet, minRow W μ₀ = gameVal W := by
  let K : ℕ → Set (Set GroupOfMoves → ℝ) := fun n =>
    FAPSet ∩ ⋂ y : GroupOfMoves,
      {m | gameVal W - 1 / ((n : ℝ) + 1) ≤ rowPayoff W m y}
  have hK_closed : ∀ n, IsClosed (K n) := by
    intro n
    refine fapSet_isClosed.inter (isClosed_iInter fun y => ?_)
    exact isClosed_le continuous_const (continuous_apply {x | x * y ∈ W})
  have hK_compact : ∀ n, IsCompact (K n) := fun n =>
    fapSet_isCompact.of_isClosed_subset (hK_closed n) Set.inter_subset_left
  have hK_anti : ∀ n, K (n + 1) ⊆ K n := by
    intro n m hm
    refine ⟨hm.1, Set.mem_iInter.mpr fun y => ?_⟩
    have hy : gameVal W - 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ rowPayoff W m y :=
      Set.mem_iInter.mp hm.2 y
    have hdiv : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      gcongr
      linarith
    show gameVal W - 1 / ((n : ℝ) + 1) ≤ rowPayoff W m y
    linarith
  have hK_nonempty : ∀ n, (K n).Nonempty := by
    intro n
    have hlt : gameVal W - 1 / ((n : ℝ) + 1) < gameVal W := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨v, ⟨m, hm, rfl⟩, hmv⟩ := exists_lt_of_lt_csSup (minRow_image_nonempty W) hlt
    refine ⟨m, hm, Set.mem_iInter.mpr fun y => ?_⟩
    exact le_trans (le_of_lt hmv) (ciInf_le (rowPayoff_bddBelow W hm) y)
  obtain ⟨μ₀, hμ₀⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hK_anti hK_nonempty (hK_compact 0) hK_closed
  have hμ₀_mem : μ₀ ∈ FAPSet := (Set.mem_iInter.mp hμ₀ 0).1
  refine ⟨μ₀, hμ₀_mem, le_antisymm (le_csSup (minRow_image_bddAbove W) ⟨μ₀, hμ₀_mem, rfl⟩) ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
  have hle : gameVal W - 1 / ((n : ℝ) + 1) ≤ minRow W μ₀ :=
    le_ciInf fun y => Set.mem_iInter.mp (Set.mem_iInter.mp hμ₀ n).2 y
  linarith

lemma finite_col_exists (W : Set GroupOfMoves) (F : Finset (Set GroupOfMoves → ℝ))
    (hF : ∀ m ∈ F, m ∈ FAPSet) :
    ∃ n ∈ FAPSet, ∀ m ∈ F, evalInt n (rowPayoff W m) ≤ gameVal W := by
  classical
  by_cases hFe : F.Nonempty
  · let ι := {m // m ∈ F}
    have : Nonempty ι := ⟨⟨hFe.choose, hFe.choose_spec⟩⟩
    let Φ : (Set GroupOfMoves → ℝ) → (ι → ℝ) := fun n i => evalInt n (rowPayoff W i.1)
    let S : Set (ι → ℝ) := Φ '' FAPSet
    let D : Set (ι → ℝ) := {x | ∀ i, x i ≤ gameVal W}
    have hΦ_cont : ContinuousOn Φ FAPSet :=
      continuousOn_pi.mpr fun i => evalInt_continuousOn (rowPayoff W i.1)
    have hS_comp : IsCompact S := fapSet_isCompact.image_of_continuousOn hΦ_cont
    have hS_conv : Convex ℝ S := by
      rintro _ ⟨n₁, hn₁, rfl⟩ _ ⟨n₂, hn₂, rfl⟩ a b ha hb hab
      refine ⟨a • n₁ + b • n₂, fapSet_convex hn₁ hn₂ ha hb hab, ?_⟩
      ext i
      exact evalInt_linear_comb hn₁ hn₂ a b (rowPayoff W i.1)
    have hD_eq : D = ⋂ i : ι, {x : ι → ℝ | x i ≤ gameVal W} := by
      ext x
      simp [D]
    have hD_closed : IsClosed D := by
      rw [hD_eq]
      exact isClosed_iInter fun i : ι => isClosed_le (continuous_apply i) continuous_const
    have hD_conv : Convex ℝ D := by
      intro x hx y hy a b ha hb hab i
      have h1 : x i ≤ gameVal W := hx i
      have h2 : y i ≤ gameVal W := hy i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * x i + b * y i ≤ a * gameVal W + b * gameVal W := by gcongr
        _ = (a + b) * gameVal W := by ring
        _ = gameVal W := by rw [hab, one_mul]
    by_contra hno
    push Not at hno
    have hdisj : Disjoint D S := by
      rw [Set.disjoint_left]
      rintro x hx ⟨n, hn, rfl⟩
      obtain ⟨m, hmF, hgt⟩ := hno n hn
      exact not_le_of_gt hgt (hx ⟨m, hmF⟩)
    obtain ⟨L, u₁, u₂, hLD, hu12, hLS⟩ :=
      geometric_hahn_banach_closed_compact hD_conv hD_closed hS_conv hS_comp hdisj
    let e : ι → (ι → ℝ) := fun i => Pi.single i (1 : ℝ)
    let c : ι → ℝ := fun i => L (e i)
    have hL_eq : ∀ x : ι → ℝ, L x = ∑ i : ι, x i * c i := by
      intro x
      have hx : x = ∑ i : ι, x i • e i := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp [e]
        · intro i _ hij
          simp [e, hij.symm]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
    have hvD : (fun _ : ι => gameVal W) ∈ D := fun _ => le_rfl
    have hc_nonneg : ∀ i : ι, 0 ≤ c i := by
      intro i
      by_contra hci
      push Not at hci
      set t : ℝ := (|u₁ - L (fun _ => gameVal W)| + 1) / (-c i)
      have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
      let y : ι → ℝ := (fun _ => gameVal W) - t • e i
      have hyD : y ∈ D := by
        intro j
        simp only [y, e, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs
        · linarith
        · linarith
      have hLy : L y < u₁ := hLD y hyD
      have hLy_eq : L y = L (fun _ => gameVal W) - t * c i := by
        simp only [y, map_sub, map_smul, smul_eq_mul, c]
      have htc : -t * c i = |u₁ - L (fun _ => gameVal W)| + 1 := by
        dsimp [t]
        field_simp [ne_of_lt hci]
      have hge : u₁ - L (fun _ => gameVal W) ≤ |u₁ - L (fun _ => gameVal W)| :=
        le_abs_self _
      linarith
    have hZ_pos : 0 < ∑ i : ι, c i := by
      have hZ_nonneg : 0 ≤ ∑ i : ι, c i := Finset.sum_nonneg fun i _ => hc_nonneg i
      refine lt_of_le_of_ne hZ_nonneg ?_
      intro hZ0
      have hc0 : ∀ i : ι, c i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hc_nonneg j).mp hZ0.symm i (Finset.mem_univ i)
      have hL0 : ∀ x, L x = 0 := fun x => by simp [hL_eq, hc0]
      have h1 : (0 : ℝ) < u₁ := by simpa [hL0] using hLD _ hvD
      have h2 : u₂ < 0 := by
        simpa [hL0] using hLS (Φ (diracMass 1)) ⟨diracMass 1, diracMass_mem 1, rfl⟩
      linarith
    set Z : ℝ := ∑ i : ι, c i
    let w : ι → ℝ := fun i => c i / Z
    have hw_nonneg : ∀ i, 0 ≤ w i := fun i => div_nonneg (hc_nonneg i) (le_of_lt hZ_pos)
    have hw_sum : ∑ i : ι, w i = 1 := by
      simp only [w, ← Finset.sum_div]
      exact div_self hZ_pos.ne'
    have hval_lt : gameVal W < u₂ / Z := by
      have h1 : Z * gameVal W < u₁ := by
        have hLv : L (fun _ : ι => gameVal W) = Z * gameVal W := by
          rw [hL_eq, ← Finset.mul_sum]
          ring
        linarith [hLD _ hvD]
      rw [lt_div_iff₀ hZ_pos]
      linarith
    let μ_bar : Set GroupOfMoves → ℝ := fun s => ∑ i : ι, w i * i.1 s
    have hμ_bar_mem : μ_bar ∈ FAPSet :=
      convexComb_mem w (fun i => i.1) hw_nonneg hw_sum fun i => hF i.1 i.2
    have hrow_gt : ∀ y : GroupOfMoves, u₂ / Z < rowPayoff W μ_bar y := by
      intro y
      have hS_mem : Φ (diracMass y) ∈ S := ⟨diracMass y, diracMass_mem y, rfl⟩
      have hgt : u₂ < L (Φ (diracMass y)) := hLS _ hS_mem
      rw [hL_eq] at hgt
      have hdirac : ∀ i : ι, Φ (diracMass y) i = rowPayoff W i.1 y := fun i =>
        evalInt_dirac y (rowPayoff_nonneg W (hF i.1 i.2) y) (rowPayoff_le_one W (hF i.1 i.2) y)
      simp_rw [hdirac] at hgt
      rw [div_lt_iff₀ hZ_pos]
      have hmul : rowPayoff W μ_bar y * Z = ∑ i : ι, rowPayoff W i.1 y * c i := by
        simp only [rowPayoff, μ_bar, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [w]
        field_simp [hZ_pos.ne']
      linarith
    have hmin_ge : u₂ / Z ≤ minRow W μ_bar :=
      le_ciInf fun y => le_of_lt (hrow_gt y)
    have hmin_le : minRow W μ_bar ≤ gameVal W :=
      le_csSup (minRow_image_bddAbove W) ⟨μ_bar, hμ_bar_mem, rfl⟩
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hFe
    subst hFe
    exact ⟨diracMass 1, diracMass_mem 1, by simp⟩

lemma exists_optimal_col (W : Set GroupOfMoves) :
    ∃ ν₀ ∈ FAPSet, ∀ m ∈ FAPSet, evalInt ν₀ (rowPayoff W m) ≤ gameVal W := by
  classical
  let B : (↥FAPSet) → Set (Set GroupOfMoves → ℝ) := fun m =>
    FAPSet ∩ {n | evalInt n (rowPayoff W m.1) ≤ gameVal W}
  have hB_closed : ∀ m : ↥FAPSet, IsClosed (B m) := by
    intro m
    have hpre : ContinuousOn (fun n => evalInt n (rowPayoff W m.1)) FAPSet :=
      evalInt_continuousOn (rowPayoff W m.1)
    exact hpre.preimage_isClosed_of_isClosed fapSet_isClosed isClosed_Iic
  by_contra hno
  push Not at hno
  have hempty : FAPSet ∩ ⋂ m : ↥FAPSet, B m = ∅ := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_and]
    intro hn hall
    obtain ⟨m, hm, hgt⟩ := hno n hn
    have := (hall ⟨m, hm⟩).2
    exact not_le_of_gt hgt this
  obtain ⟨t, ht⟩ := fapSet_isCompact.elim_finite_subfamily_closed B hB_closed hempty
  let F : Finset (Set GroupOfMoves → ℝ) := t.image Subtype.val
  have hF : ∀ m ∈ F, m ∈ FAPSet := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨⟨m', hm'⟩, _, rfl⟩
    exact hm'
  obtain ⟨n, hn, hnF⟩ := finite_col_exists W F hF
  have hn_mem : n ∈ FAPSet ∩ ⋂ m ∈ t, B m := by
    refine ⟨hn, Set.mem_iInter₂.mpr fun m hm => ⟨hn, ?_⟩⟩
    exact hnF m.1 (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
  rw [ht] at hn_mem
  exact hn_mem

end MO98493Proof

theorem OMA.solution : type_of% @OMA.S_mo_98493.main := by
  intro W
  obtain ⟨μ₀, hμ₀, hμ₀_val⟩ := MO98493Proof.exists_optimal_row W
  obtain ⟨ν₀, hν₀, hν₀_val⟩ := MO98493Proof.exists_optimal_col W
  refine ⟨MO98493Proof.toFAP μ₀ hμ₀, MO98493Proof.toFAP ν₀ hν₀, ?_⟩
  intro μ ν
  have hle : MO98493Proof.evalInt ν₀ (MO98493Proof.rowPayoff W μ₀) ≤ MO98493Proof.gameVal W :=
    hν₀_val μ₀ hμ₀
  have hge : MO98493Proof.gameVal W ≤ MO98493Proof.evalInt ν₀ (MO98493Proof.rowPayoff W μ₀) := by
    rw [← hμ₀_val]
    exact MO98493Proof.minRow_le_evalInt W hμ₀ hν₀
  have heq : MO98493Proof.evalInt ν₀ (MO98493Proof.rowPayoff W μ₀) = MO98493Proof.gameVal W :=
    le_antisymm hle hge
  constructor
  · change MO98493Proof.evalInt ν₀ (MO98493Proof.rowPayoff W μ.mass) ≤
      MO98493Proof.evalInt ν₀ (MO98493Proof.rowPayoff W μ₀)
    rw [heq]
    exact hν₀_val μ.mass (MO98493Proof.mass_mem_FAPSet μ)
  · change MO98493Proof.evalInt ν₀ (MO98493Proof.rowPayoff W μ₀) ≤
      MO98493Proof.evalInt ν.mass (MO98493Proof.rowPayoff W μ₀)
    rw [heq, ← hμ₀_val]
    exact MO98493Proof.minRow_le_evalInt W hμ₀ (MO98493Proof.mass_mem_FAPSet ν)
