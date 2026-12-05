import OMAStatements.S_mo_479433

/-!
# Proof of mo-479433

We show that for any uncountable `S : Type`, the open unit `ℓ¹`-ball
`l1Ball S := {t : S →₀ ℝ | ∑ s ∈ t.support, |t s| < 1}` is open in `inductiveTop S` (`𝒞`),
but not open in `boxTop S` (`ℬ`).

1. Defining `colimTop S := ⨆ S₀ : Finset S, TopologicalSpace.coinduced (extend S₀) Pi.topologicalSpace`,
   we prove `∀ S₀, TopologicalSpace.induced (extend S₀) (colimTop S) = Pi.topologicalSpace`, so
   `inductiveTop S ≤ colimTop S` and every `colimTop S`-open set is `inductiveTop S`-open.
2. Pulling back `l1Ball S` along `extend S₀` yields `{v : S₀ → ℝ | ∑ s : S₀, |v s| < 1}`,
   which is open in the finite product topology on `S₀ → ℝ`, proving `IsOpen[inductiveTop S] (l1Ball S)`.
3. On the other hand, if `l1Ball S` were open in `boxTop S`, since `0 ∈ l1Ball S`, there would
   exist an open box `{t | ∀ s, t s ∈ O s} ⊆ l1Ball S` around `0`. Choosing `f : S → ℕ` with
   `Metric.ball 0 (1 / (f s + 1)) ⊆ O s`, uncountability of `S` provides some `N : ℕ` with
   `f ⁻¹' {N}` infinite; picking a `2 * (N + 1)`-element subset `F ⊆ f ⁻¹' {N}` and setting
   `t := ∑ s ∈ F, Finsupp.single s (1 / (2 * (N + 1)))` yields `t ∈ {t | ∀ s, t s ∈ O s}` yet
   `∑ s ∈ t.support, |t s| = 1`, contradicting `t ∈ l1Ball S`.
-/

namespace OMA.P_mo_479433

open OMA.S_mo_479433

private noncomputable def l1Ball (S : Type) : Set (S →₀ ℝ) :=
  {t : S →₀ ℝ | ∑ s ∈ t.support, |t s| < 1}

private noncomputable abbrev colimTop (S : Type) : TopologicalSpace (S →₀ ℝ) :=
  ⨆ S₀ : Finset S, TopologicalSpace.coinduced (extend S₀) Pi.topologicalSpace

private lemma extend_apply_mem {S : Type} (S₀ : Finset S) (v : S₀ → ℝ) {s : S} (hs : s ∈ S₀) :
    extend S₀ v s = v ⟨s, hs⟩ := by
  simp [extend, Finsupp.onFinset_apply, hs]

private lemma extend_apply_not_mem {S : Type} (S₀ : Finset S) (v : S₀ → ℝ) {s : S} (hs : s ∉ S₀) :
    extend S₀ v s = 0 := by
  simp [extend, Finsupp.onFinset_apply, hs]

private lemma colimTop_induced_eq (S : Type) (S₀ : Finset S) :
    TopologicalSpace.induced (extend S₀) (colimTop S) = Pi.topologicalSpace := by
  apply le_antisymm
  · rw [TopologicalSpace.le_def]
    intro V hV
    let W : Set (S →₀ ℝ) := {t : S →₀ ℝ | (fun s : S₀ => t s.1) ∈ V}
    have hpre : extend S₀ ⁻¹' W = V := by
      ext v
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, W]
      have hfun : (fun s : S₀ => extend S₀ v s.1) = v := by
        ext s
        exact extend_apply_mem S₀ v s.2
      rw [hfun]
    have hW : @IsOpen (S →₀ ℝ) (colimTop S) W := by
      rw [colimTop, isOpen_iSup_iff]
      intro S₁
      let g : (S₁ → ℝ) → (S₀ → ℝ) := fun u s => extend S₁ u s.1
      have hg : Continuous g := by
        refine continuous_pi fun s => ?_
        by_cases hs : s.1 ∈ S₁
        · have hcoord : (fun u : S₁ → ℝ => extend S₁ u s.1) = fun u => u ⟨s.1, hs⟩ := by
            ext u
            exact extend_apply_mem S₁ u hs
          rw [hcoord]
          exact continuous_apply (⟨s.1, hs⟩ : S₁)
        · have hcoord : (fun u : S₁ → ℝ => extend S₁ u s.1) = fun _ => 0 := by
            ext u
            exact extend_apply_not_mem S₁ u hs
          rw [hcoord]
          exact continuous_const
      change IsOpen (g ⁻¹' V)
      exact hV.preimage hg
    rw [← hpre]
    exact ⟨W, hW, rfl⟩
  · rw [← continuous_iff_le_induced, continuous_iff_coinduced_le]
    exact le_iSup
      (fun T : Finset S => TopologicalSpace.coinduced (extend T) Pi.topologicalSpace) S₀

private lemma isOpen_colimTop_l1Ball (S : Type) :
    @IsOpen (S →₀ ℝ) (colimTop S) (l1Ball S) := by
  rw [colimTop, isOpen_iSup_iff]
  intro S₀
  have hpre : extend S₀ ⁻¹' l1Ball S =
      (fun v : S₀ → ℝ => ∑ s : S₀, |v s|) ⁻¹' Set.Iio 1 := by
    ext v
    simp only [Set.mem_preimage, Set.mem_Iio, l1Ball, Set.mem_ofPred_eq]
    have hsupp : (extend S₀ v).support ⊆ S₀ := by
      unfold extend
      exact Finsupp.support_onFinset_subset
    have hsum1 : ∑ s ∈ (extend S₀ v).support, |extend S₀ v s| =
        ∑ s ∈ S₀, |extend S₀ v s| := by
      refine Finset.sum_subset hsupp ?_
      intro s _ hs
      have h0 : extend S₀ v s = 0 := by
        simpa [Finsupp.mem_support_iff, not_not] using hs
      simp [h0]
    have hsum2 : ∑ s ∈ S₀, |extend S₀ v s| = ∑ s : S₀, |v s| := by
      rw [← Finset.sum_attach (s := S₀) (f := fun s => |extend S₀ v s|)]
      rw [← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl ?_
      intro s _
      rw [extend_apply_mem S₀ v s.2]
    rw [hsum1, hsum2]
  change IsOpen (extend S₀ ⁻¹' l1Ball S)
  rw [hpre]
  refine isOpen_Iio.preimage ?_
  exact continuous_finsetSum Finset.univ fun s _ => (continuous_apply s).abs

private lemma isOpen_inductiveTop_l1Ball (S : Type) :
    @IsOpen (S →₀ ℝ) (inductiveTop S) (l1Ball S) := by
  have hle : inductiveTop S ≤ colimTop S := sInf_le (colimTop_induced_eq S)
  rw [TopologicalSpace.le_def] at hle
  exact hle _ (isOpen_colimTop_l1Ball S)

private noncomputable def subBoxes (S : Type) : Set (Set (S →₀ ℝ)) :=
  {B : Set (S →₀ ℝ) | ∃ O : S → Set ℝ, (∀ s, IsOpen (O s)) ∧ B = {t : S →₀ ℝ | ∀ s, t s ∈ O s}}

private lemma boxTop_eq_generateFrom (S : Type) :
    boxTop S = TopologicalSpace.generateFrom (subBoxes S) := by
  rw [boxTop, boxPiTop, induced_generateFrom_eq]
  congr 1
  ext B
  constructor
  · rintro ⟨P, ⟨O, hO, rfl⟩, rfl⟩
    refine ⟨O, hO, ?_⟩
    ext t
    simp
  · rintro ⟨O, hO, rfl⟩
    refine ⟨Set.pi Set.univ O, ⟨O, hO, rfl⟩, ?_⟩
    ext t
    simp

private lemma isTopologicalBasis_subBoxes (S : Type) :
    @TopologicalSpace.IsTopologicalBasis (S →₀ ℝ) (boxTop S) (subBoxes S) := by
  refine @TopologicalSpace.IsTopologicalBasis.mk (S →₀ ℝ) (boxTop S) (subBoxes S) ?_ ?_ ?_
  · rintro B₁ ⟨O₁, hO₁, rfl⟩ B₂ ⟨O₂, hO₂, rfl⟩ t ht
    refine ⟨{u : S →₀ ℝ | ∀ s, u s ∈ O₁ s ∩ O₂ s}, ⟨fun s => O₁ s ∩ O₂ s, ?_, rfl⟩, ?_, ?_⟩
    · intro s
      exact (hO₁ s).inter (hO₂ s)
    · exact fun s => ⟨ht.1 s, ht.2 s⟩
    · intro u hu
      exact ⟨fun s => (hu s).1, fun s => (hu s).2⟩
  · ext t
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    refine ⟨Set.univ, ⟨fun _ => Set.univ, fun _ => isOpen_univ, ?_⟩, Set.mem_univ t⟩
    ext u
    simp
  · exact boxTop_eq_generateFrom S

private lemma not_isOpen_boxTop_l1Ball (S : Type) (hS : ¬ Countable S) :
    ¬ @IsOpen (S →₀ ℝ) (boxTop S) (l1Ball S) := by
  classical
  intro hopen
  have hbasis := isTopologicalBasis_subBoxes S
  have h0 : (0 : S →₀ ℝ) ∈ l1Ball S := by
    simp [l1Ball]
  obtain ⟨B, ⟨O, hO, rfl⟩, h0B, hBsub⟩ :=
    (@TopologicalSpace.IsTopologicalBasis.isOpen_iff (S →₀ ℝ) (boxTop S) (l1Ball S) (subBoxes S)
      hbasis).mp hopen 0 h0
  have hrad : ∀ s : S, ∃ n : ℕ, Metric.ball (0 : ℝ) (1 / ((n : ℝ) + 1)) ⊆ O s := by
    intro s
    have hs0 : (0 : ℝ) ∈ O s := h0B s
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hO s) 0 hs0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ⟨n, (Metric.ball_subset_ball hn.le).trans hball⟩
  choose f hf using hrad
  have hinf : ∃ N : ℕ, (f ⁻¹' {N}).Infinite := by
    by_contra hfin
    push Not at hfin
    have huni : (Set.univ : Set S) = ⋃ n : ℕ, f ⁻¹' {n} := by
      ext s
      simp
    have hcount : (Set.univ : Set S).Countable := by
      rw [huni]
      exact Set.countable_iUnion fun n => (hfin n).countable
    exact hS (Set.countable_univ_iff.mp hcount)
  obtain ⟨N, hN⟩ := hinf
  obtain ⟨F, hFsub, hFcard⟩ := hN.exists_subset_card_eq (2 * (N + 1))
  let c : ℝ := 1 / ((2 : ℝ) * ((N : ℝ) + 1))
  let t : S →₀ ℝ := ∑ s ∈ F, Finsupp.single s c
  have hc_pos : 0 < c := by positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have ht_apply : ∀ s : S, t s = if s ∈ F then c else 0 := by
    intro s
    simp only [t, Finsupp.finsetSum_apply, Finsupp.single_apply]
    by_cases hs : s ∈ F
    · rw [if_pos hs, Finset.sum_eq_single s]
      · simp
      · intro x _ hxs
        simp [hxs]
      · intro hcontr
        exact (hcontr hs).elim
    · rw [if_neg hs]
      refine Finset.sum_eq_zero ?_
      intro x hx
      have hxs : x ≠ s := fun h => hs (h ▸ hx)
      simp [hxs]
  have htB : t ∈ {u : S →₀ ℝ | ∀ s, u s ∈ O s} := by
    intro s
    rw [ht_apply s]
    by_cases hs : s ∈ F
    · rw [if_pos hs]
      have hfs : f s = N := hFsub hs
      refine hf s ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc_pos, hfs]
      dsimp only [c]
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      linarith [div_pos one_pos hpos,
        show (1 : ℝ) / ((2 : ℝ) * ((N : ℝ) + 1)) < 1 / ((N : ℝ) + 1) by
          rw [div_lt_div_iff₀ (by positivity) hpos]
          linarith]
    · rw [if_neg hs]
      exact h0B s
  have htU : t ∈ l1Ball S := hBsub htB
  have hsupp : t.support = F := by
    ext s
    rw [Finsupp.mem_support_iff, ht_apply s]
    by_cases hs : s ∈ F
    · simp [hs, hc_ne]
    · simp [hs]
  have hsum : ∑ s ∈ t.support, |t s| = 1 := by
    rw [hsupp]
    calc
      ∑ s ∈ F, |t s| = ∑ _s ∈ F, c := by
        refine Finset.sum_congr rfl ?_
        intro s hs
        rw [ht_apply s, if_pos hs, abs_of_pos hc_pos]
      _ = (F.card : ℝ) * c := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by
        rw [hFcard]
        dsimp only [c]
        push_cast
        have hne : (2 : ℝ) * ((N : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne]
  simp only [l1Ball, Set.mem_ofPred_eq, hsum, lt_self_iff_false] at htU

theorem main_proof : ∀ S : Type, ¬ Countable S → boxTop S ≠ inductiveTop S := by
  intro S hS heq
  have hopen : @IsOpen (S →₀ ℝ) (boxTop S) (l1Ball S) := by
    rw [heq]
    exact isOpen_inductiveTop_l1Ball S
  exact not_isOpen_boxTop_l1Ball S hS hopen

end OMA.P_mo_479433

theorem OMA.solution : type_of% @OMA.S_mo_479433.main :=
  OMA.P_mo_479433.main_proof
