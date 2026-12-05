import OMAStatements.S_mo_165194
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.UniformSpace.HeineCantor

open Set Finset

namespace OMA.P_mo_165194

private lemma finset_sum_triangle {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf0 : f 0 = 0) (hf_add : ∀ x y, f (x + y) ≤ f x + f y)
    {ι : Type*} (s : Finset ι) (g : ι → (Fin n → ℝ)) :
    f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf0]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (hf_add _ _).trans (add_le_add le_rfl ih)

private lemma steinitz_rounding {n N : ℕ} (v : Fin N → (Fin n → ℝ)) (x : Fin n → ℝ)
    (hx : ∑ i : Fin N, v i = (2 : ℝ) • x) :
    ∃ α : Fin N → ℝ,
      (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧
      (∑ i : Fin N, α i • v i = x) ∧
      (Finset.univ.filter (fun i : Fin N => 0 < α i ∧ α i < 1)).card ≤ n := by
  classical
  let S : Set (Fin N → ℝ) :=
    { α | (∀ i, 0 ≤ α i ∧ α i ≤ 1) ∧ ∑ i : Fin N, α i • v i = x }
  let F : (Fin N → ℝ) → Finset (Fin N) :=
    fun α => Finset.univ.filter (fun i : Fin N => 0 < α i ∧ α i < 1)
  have hS_ne : (fun _ : Fin N => (1 / 2 : ℝ)) ∈ S := by
    refine ⟨fun _ => ⟨by norm_num, by norm_num⟩, ?_⟩
    have hsm : ∑ i : Fin N, (1 / 2 : ℝ) • v i = (1 / 2 : ℝ) • ∑ i : Fin N, v i := by
      rw [Finset.smul_sum]
    rw [hsm, hx, smul_smul]
    norm_num
  let P : ℕ → Prop := fun k => ∃ α ∈ S, (F α).card = k
  have hP : ∃ k, P k := ⟨(F (fun _ => 1 / 2)).card, _, hS_ne, rfl⟩
  obtain ⟨α, hαS, hαk⟩ := Nat.find_spec hP
  have hLI : LinearIndependent ℝ (fun i : F α => v i.1) := by
    by_contra hnot
    obtain ⟨g, hg_sum, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hnot
    let c : Fin N → ℝ := fun i => if h : i ∈ F α then g ⟨i, h⟩ else 0
    have hc_zero_outside : ∀ i, i ∉ F α → c i = 0 := fun i hi => dif_neg hi
    have hc_sum : ∑ i : Fin N, c i • v i = 0 := by
      have h1 : ∑ i ∈ F α, c i • v i = ∑ i : Fin N, c i • v i :=
        Finset.sum_subset (Finset.subset_univ (F α)) fun i _ hiF => by
          simp [hc_zero_outside i hiF]
      rw [← h1, ← Finset.sum_coe_sort (F α)]
      convert hg_sum using 2 with i
      simp [c]
    let T : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => c i ≠ 0)
    have hT_sub : T ⊆ F α := by
      intro i hi
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hiF
      exact hi (hc_zero_outside i hiF)
    have hT_ne : T.Nonempty := by
      refine ⟨i₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa [c, i₀.2] using hi₀
    let step : Fin N → ℝ := fun i => if 0 < c i then (1 - α i) / c i else α i / (-c i)
    have hstep_pos : ∀ i ∈ T, 0 < step i := by
      intro i hi
      have hiF := Finset.mem_filter.mp (hT_sub hi)
      have hαi : 0 < α i ∧ α i < 1 := hiF.2
      have hci : c i ≠ 0 := (Finset.mem_filter.mp hi).2
      dsimp [step]
      split_ifs with hpos
      · exact div_pos (sub_pos.mpr hαi.2) hpos
      · exact div_pos hαi.1 (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hci))
    obtain ⟨j₀, hj₀T, hj₀min⟩ := Finset.exists_min_image T step hT_ne
    let t₀ : ℝ := step j₀
    have ht₀ : 0 < t₀ := hstep_pos j₀ hj₀T
    let α' : Fin N → ℝ := fun i => α i + t₀ * c i
    have hα'_S : α' ∈ S := by
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hci : c i = 0
        · simp [α', hci, hαS.1 i]
        · have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
          have hle : t₀ ≤ step i := hj₀min i hiT
          rcases lt_or_gt_of_ne hci with hneg | hpos
          · have hstep_eq : step i = α i / (-c i) := if_neg (not_lt.mpr hneg.le)
            rw [hstep_eq] at hle
            have hmul : t₀ * (-c i) ≤ α i := (le_div_iff₀ (neg_pos.mpr hneg)).mp hle
            refine ⟨by dsimp [α']; linarith, by dsimp [α']; nlinarith [(hαS.1 i).2]⟩
          · have hstep_eq : step i = (1 - α i) / c i := if_pos hpos
            rw [hstep_eq] at hle
            have hmul : t₀ * c i ≤ 1 - α i := (le_div_iff₀ hpos).mp hle
            refine ⟨by dsimp [α']; nlinarith [(hαS.1 i).1], by dsimp [α']; linarith⟩
      · calc
          ∑ i : Fin N, α' i • v i
              = ∑ i : Fin N, (α i • v i + t₀ • (c i • v i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [α']
            rw [add_smul, mul_smul]
          _ = ∑ i : Fin N, α i • v i + t₀ • ∑ i : Fin N, c i • v i := by
            rw [Finset.sum_add_distrib, Finset.smul_sum]
          _ = x := by rw [hαS.2, hc_sum, smul_zero, add_zero]
    have hF_ssub : F α' ⊂ F α := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨j₀, hT_sub hj₀T, ?_⟩
        intro hj₀'
        have hα'j₀ : ¬ (0 < α' j₀ ∧ α' j₀ < 1) := by
          have hcj₀ : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀T).2
          dsimp [α', t₀, step]
          split_ifs with hpos
          · have : α j₀ + (1 - α j₀) / c j₀ * c j₀ = 1 := by field_simp [hcj₀.symm]; ring
            rw [this]
            simp
          · have : α j₀ + α j₀ / (-c j₀) * c j₀ = 0 := by field_simp [hcj₀.symm]; ring
            rw [this]
            simp
        exact hα'j₀ (Finset.mem_filter.mp hj₀').2
      · intro i hi
        by_contra hiF
        have hci : c i = 0 := hc_zero_outside i hiF
        have hmem : α' i = α i := by simp [α', hci]
        have hi' := (Finset.mem_filter.mp hi).2
        rw [hmem] at hi'
        exact hiF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩)
    have hlt : (F α').card < Nat.find hP := by
      rw [← hαk]
      exact Finset.card_lt_card hF_ssub
    exact Nat.find_min hP hlt ⟨α', hα'_S, rfl⟩
  refine ⟨α, hαS.1, hαS.2, ?_⟩
  have hle := hLI.fintype_card_le_finrank
  rw [Fintype.card_coe, Module.finrank_fin_fun] at hle
  exact hle

private lemma f_two_mul_aux {n : ℕ} (M : MetricSpace (Fin n → ℝ))
    (hcont : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => @dist _ M.toDist p.1 p.2))
    (htrans : ∀ x y z : Fin n → ℝ, @dist _ M.toDist (x + z) (y + z) = @dist _ M.toDist x y)
    (hlen : ∀ x y : Fin n → ℝ,
      ENNReal.ofReal (@dist _ M.toDist x y) =
        ⨅ (γ : Path x y),
          @eVariationOn unitInterval inferInstance (Fin n → ℝ) M.toPseudoEMetricSpace γ Set.univ)
    (x : Fin n → ℝ) :
    let f : (Fin n → ℝ) → ℝ := fun u => @dist _ M.toDist u 0
    f ((2 : ℝ) • x) = 2 * f x := by
  intro f
  have hf_nonneg : ∀ u, 0 ≤ f u := fun u => @dist_nonneg _ M.toPseudoMetricSpace u 0
  have hf0 : f 0 = 0 := @dist_self _ M.toPseudoMetricSpace 0
  have hf_add : ∀ u w, f (u + w) ≤ f u + f w := by
    intro u w
    dsimp [f]
    calc
      @dist _ M.toDist (u + w) 0
          ≤ @dist _ M.toDist (u + w) w + @dist _ M.toDist w 0 :=
        @dist_triangle _ M.toPseudoMetricSpace (u + w) w 0
      _ = @dist _ M.toDist u 0 + @dist _ M.toDist w 0 := by
        have h := htrans (u + w) w (-w)
        simp only [add_neg_cancel_right, add_neg_cancel] at h
        rw [h]
  have h_upper : f ((2 : ℝ) • x) ≤ 2 * f x := by
    have h2 : (2 : ℝ) • x = x + x := by rw [two_smul]
    rw [h2, two_mul]
    exact hf_add x x
  have h_lower : 2 * f x ≤ f ((2 : ℝ) • x) := by
    by_cases hn : n = 0
    · subst hn
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0, smul_zero, hf0]
      norm_num
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hε3 : 0 < ε / 3 := by positivity
    have hf_cont : Continuous f :=
      hcont.comp (continuous_id.prodMk continuous_const)
    have hf_at0 : ContinuousAt f 0 := hf_cont.continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_at0 (ε / 3) hε3
    let η : ℝ := δ / n
    have hη_pos : 0 < η := div_pos hδ_pos hn_pos
    have hlen_lt :
        (⨅ (γ : Path (0 : Fin n → ℝ) ((2 : ℝ) • x)),
          @eVariationOn unitInterval inferInstance (Fin n → ℝ) M.toPseudoEMetricSpace γ
            Set.univ) < ENNReal.ofReal (f ((2 : ℝ) • x) + ε / 3) := by
      rw [← hlen 0 ((2 : ℝ) • x), @dist_comm _ M.toPseudoMetricSpace 0 ((2 : ℝ) • x)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hf_nonneg ((2 : ℝ) • x)])).mpr
        (by linarith)
    obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp hlen_lt
    have huc : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous γ.continuous
    obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuous_iff.mp huc η hη_pos
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr_pos
    have hN_pos : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
    let N' : ℕ := N + 1
    let u : ℕ → unitInterval := fun k =>
      ⟨min ((k : ℝ) / N') 1, by positivity, min_le_right _ _⟩
    have hu_mono : Monotone u := by
      intro a b hab
      change min ((a : ℝ) / N') 1 ≤ min ((b : ℝ) / N') 1
      exact min_le_min (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity)) le_rfl
    have hsum_edist :
        ∑ i ∈ Finset.range N',
          @edist _ M.toEDist (γ (u (i + 1))) (γ (u i)) ≤
        @eVariationOn unitInterval inferInstance (Fin n → ℝ) M.toPseudoEMetricSpace γ
          Set.univ :=
      @eVariationOn.sum_le unitInterval inferInstance (Fin n → ℝ) M.toPseudoEMetricSpace γ
        Set.univ N' u hu_mono (fun _ => Set.mem_univ _)
    let v : Fin N' → (Fin n → ℝ) := fun i => γ (u (i.1 + 1)) - γ (u i.1)
    have hsum_v : ∑ i : Fin N', v i = (2 : ℝ) • x := by
      rw [Fin.sum_univ_eq_sum_range (fun i => γ (u (i + 1)) - γ (u i)) N']
      rw [Finset.sum_range_sub (fun i => γ (u i)) N']
      have hu0 : u 0 = 0 := Subtype.ext (by simp [u])
      have huN : u N' = 1 := Subtype.ext (by simp [u])
      rw [hu0, huN, γ.source, γ.target, sub_zero]
    have hsum_f : ∑ i : Fin N', f (v i) < f ((2 : ℝ) • x) + ε / 3 := by
      have h_eq :
          ∑ i ∈ Finset.range N', @edist _ M.toEDist (γ (u (i + 1))) (γ (u i)) =
          ENNReal.ofReal (∑ i : Fin N', f (v i)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hf_nonneg (v i))]
        rw [Fin.sum_univ_eq_sum_range (fun i => ENNReal.ofReal (f (γ (u (i + 1)) - γ (u i)))) N']
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [@edist_dist _ M.toPseudoMetricSpace]
        congr 1
        dsimp [f]
        have h := htrans (γ (u (i + 1))) (γ (u i)) (-γ (u i))
        simp only [add_neg_cancel] at h
        rw [← sub_eq_add_neg] at h
        exact h.symm
      have hlt_enn : ENNReal.ofReal (∑ i : Fin N', f (v i)) <
          ENNReal.ofReal (f ((2 : ℝ) • x) + ε / 3) := by
        rw [← h_eq]
        exact lt_of_le_of_lt hsum_edist hγ
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hf_nonneg ((2 : ℝ) • x)])).mp hlt_enn
    have hv_small : ∀ i : Fin N', dist (v i) 0 < η := by
      intro i
      dsimp [v]
      rw [dist_zero_right, ← dist_eq_norm']
      have hdist_u : dist (u (i.1 + 1)) (u i.1) < r := by
        have h1 : (i.1 : ℝ) / N' ≤ 1 :=
          (div_le_one (by positivity)).mpr (Nat.cast_le.mpr i.isLt.le)
        have h2 : ((i.1 + 1 : ℕ) : ℝ) / N' ≤ 1 :=
          (div_le_one (by positivity)).mpr (Nat.cast_le.mpr i.isLt)
        change |(u (i.1 + 1) : ℝ) - (u i.1 : ℝ)| < r
        dsimp [u]
        rw [min_eq_left h2, min_eq_left h1]
        have hdiff : ((i.1 + 1 : ℕ) : ℝ) / N' - (i.1 : ℝ) / N' = 1 / (N + 1 : ℝ) := by
          push_cast [N']
          ring
        rw [hdiff, abs_of_pos (by positivity)]
        exact hN
      rw [dist_comm]
      exact hr hdist_u
    obtain ⟨α, hα_bd, hα_sum, hF_card⟩ := steinitz_rounding v x hsum_v
    let F : Finset (Fin N') := Finset.univ.filter (fun i : Fin N' => 0 < α i ∧ α i < 1)
    let I₁ : Finset (Fin N') := Finset.univ.filter (fun i : Fin N' => α i = 1)
    let I₀ : Finset (Fin N') := Finset.univ.filter (fun i : Fin N' => α i = 0)
    let A : Fin n → ℝ := ∑ i ∈ I₁, v i
    let B : Fin n → ℝ := ∑ i ∈ I₀, v i
    have hsplit_sum : ∀ {M₀ : Type} [AddCommMonoid M₀] (g : Fin N' → M₀),
        ∑ i : Fin N', g i = ∑ i ∈ I₁, g i + ∑ i ∈ I₀, g i + ∑ i ∈ F, g i := by
      intro M₀ _ g
      have hdisj10 : Disjoint I₁ I₀ := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h0
        linarith
      have hdisj10F : Disjoint (I₁ ∪ I₀) F := by
        rw [Finset.disjoint_left]
        intro i hi10 hiF
        simp only [I₁, I₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi10
        have hFmem := (Finset.mem_filter.mp hiF).2
        rcases hi10 with h1 | h0 <;> linarith
      have hunion : I₁ ∪ I₀ ∪ F = Finset.univ := by
        ext i
        simp only [I₁, I₀, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        rcases (hα_bd i).1.eq_or_lt with h0 | h0pos
        · exact Or.inl (Or.inr h0.symm)
        · rcases (hα_bd i).2.eq_or_lt with h1 | h1lt
          · exact Or.inl (Or.inl h1)
          · exact Or.inr ⟨h0pos, h1lt⟩
      rw [← hunion, Finset.sum_union hdisj10F, Finset.sum_union hdisj10]
    have hxA : x - A = ∑ i ∈ F, α i • v i := by
      have h := hsplit_sum (fun i => α i • v i)
      rw [hα_sum] at h
      have h1 : ∑ i ∈ I₁, α i • v i = A := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.mp hi).2, one_smul]
      have h0 : ∑ i ∈ I₀, α i • v i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [(Finset.mem_filter.mp hi).2, zero_smul]
      rw [h1, h0, add_zero] at h
      exact (eq_sub_of_add_eq' h.symm).symm
    have hxB : x - B = ∑ i ∈ F, (1 - α i) • v i := by
      have h2 := hsplit_sum v
      rw [hsum_v] at h2
      have h2' : A + ∑ i ∈ F, v i = (2 : ℝ) • x - B := by
        refine eq_sub_of_add_eq ?_
        calc
          A + ∑ i ∈ F, v i + B = A + B + ∑ i ∈ F, v i := by abel
          _ = (2 : ℝ) • x := h2.symm
      have h1 : x = A + ∑ i ∈ F, α i • v i := eq_add_of_sub_eq' hxA
      calc
        x - B = (2 : ℝ) • x - B - x := by rw [two_smul]; abel
        _ = (A + ∑ i ∈ F, v i) - (A + ∑ i ∈ F, α i • v i) := by rw [← h2', ← h1]
        _ = ∑ i ∈ F, v i - ∑ i ∈ F, α i • v i := by abel
        _ = ∑ i ∈ F, (1 - α i) • v i := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sub_smul, one_smul]
    have hf_small_sum : ∀ (w : Fin N' → ℝ), (∀ i ∈ F, 0 ≤ w i ∧ w i ≤ 1) →
        f (∑ i ∈ F, w i • v i) < ε / 3 := by
      intro w hw
      by_cases hFne : F.Nonempty
      · have hdist_lt : dist (∑ i ∈ F, w i • v i) 0 < δ := by
          rw [dist_zero_right]
          calc
            ‖∑ i ∈ F, w i • v i‖ ≤ ∑ i ∈ F, ‖w i • v i‖ := norm_sum_le F _
            _ = ∑ i ∈ F, |w i| * ‖v i‖ := by
              refine Finset.sum_congr rfl fun i _ => norm_smul _ _
            _ ≤ ∑ i ∈ F, ‖v i‖ := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hwi : |w i| ≤ 1 := by
                rw [abs_of_nonneg (hw i hi).1]
                exact (hw i hi).2
              calc
                |w i| * ‖v i‖ ≤ 1 * ‖v i‖ := mul_le_mul_of_nonneg_right hwi (norm_nonneg _)
                _ = ‖v i‖ := one_mul _
            _ < ∑ _i ∈ F, η := by
              refine Finset.sum_lt_sum_of_nonempty hFne fun i _ => ?_
              simpa [dist_zero_right] using hv_small i
            _ = (F.card : ℝ) * η := by simp
            _ ≤ (n : ℝ) * η := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hF_card) hη_pos.le
            _ = δ := by dsimp [η]; field_simp [hn_pos.ne']
        have h1 := hδ hdist_lt
        rwa [hf0, Real.dist_eq, sub_zero, abs_of_nonneg (hf_nonneg _)] at h1
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.sum_empty, hf0]
        exact hε3
    have hfxA_lt : f (x - A) < ε / 3 := by
      rw [hxA]
      exact hf_small_sum α (fun i _ => hα_bd i)
    have hfxB_lt : f (x - B) < ε / 3 := by
      rw [hxB]
      exact hf_small_sum (fun i => 1 - α i)
        (fun i _ => ⟨sub_nonneg.mpr (hα_bd i).2, sub_le_self _ (hα_bd i).1⟩)
    have hfx_le_A : f x ≤ f A + f (x - A) := by
      have h := hf_add A (x - A)
      rwa [add_sub_cancel] at h
    have hfx_le_B : f x ≤ f B + f (x - B) := by
      have h := hf_add B (x - B)
      rwa [add_sub_cancel] at h
    have hfA_le : f A ≤ ∑ i ∈ I₁, f (v i) := finset_sum_triangle f hf0 hf_add I₁ v
    have hfB_le : f B ≤ ∑ i ∈ I₀, f (v i) := finset_sum_triangle f hf0 hf_add I₀ v
    have hsum_AB : ∑ i ∈ I₁, f (v i) + ∑ i ∈ I₀, f (v i) ≤ ∑ i : Fin N', f (v i) := by
      have h := hsplit_sum (fun i => f (v i))
      have hF_nonneg : 0 ≤ ∑ i ∈ F, f (v i) := Finset.sum_nonneg fun i _ => hf_nonneg (v i)
      linarith
    linarith
  exact le_antisymm h_upper h_lower

theorem norm_of_length_metric (n : ℕ) (M : MetricSpace (Fin n → ℝ))
    (hcont : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => @dist _ M.toDist p.1 p.2))
    (htrans : ∀ x y z : Fin n → ℝ, @dist _ M.toDist (x + z) (y + z) = @dist _ M.toDist x y)
    (hlen : ∀ x y : Fin n → ℝ,
      ENNReal.ofReal (@dist _ M.toDist x y) =
        ⨅ (γ : Path x y),
          @eVariationOn unitInterval inferInstance (Fin n → ℝ) M.toPseudoEMetricSpace γ Set.univ) :
    ∃ norm : (Fin n → ℝ) → ℝ,
      (∀ x, 0 ≤ norm x) ∧
      (∀ x, norm x = 0 ↔ x = 0) ∧
      (∀ (c : ℝ) (x : Fin n → ℝ), norm (c • x) = |c| * norm x) ∧
      (∀ x y, norm (x + y) ≤ norm x + norm y) ∧
      (∀ x y, @dist _ M.toDist x y = norm (x - y)) := by
  let f : (Fin n → ℝ) → ℝ := fun u => @dist _ M.toDist u 0
  have hf_nonneg : ∀ u, 0 ≤ f u := fun u => @dist_nonneg _ M.toPseudoMetricSpace u 0
  have hf_eq_zero : ∀ u, f u = 0 ↔ u = 0 := fun u => @dist_eq_zero _ M u 0
  have hf0 : f 0 = 0 := (hf_eq_zero 0).mpr rfl
  have hf_neg : ∀ u, f (-u) = f u := by
    intro u
    dsimp [f]
    have h := htrans (-u) 0 u
    simp only [neg_add_cancel, zero_add] at h
    rw [← h, @dist_comm _ M.toPseudoMetricSpace 0 u]
  have hf_add : ∀ u w, f (u + w) ≤ f u + f w := by
    intro u w
    dsimp [f]
    calc
      @dist _ M.toDist (u + w) 0
          ≤ @dist _ M.toDist (u + w) w + @dist _ M.toDist w 0 :=
        @dist_triangle _ M.toPseudoMetricSpace (u + w) w 0
      _ = @dist _ M.toDist u 0 + @dist _ M.toDist w 0 := by
        have h := htrans (u + w) w (-w)
        simp only [add_neg_cancel_right, add_neg_cancel] at h
        rw [h]
  have hdist_sub : ∀ x y, @dist _ M.toDist x y = f (x - y) := by
    intro x y
    have h := htrans x y (-y)
    simp only [add_neg_cancel] at h
    rw [← h, sub_eq_add_neg]
  have hf_two : ∀ x, f ((2 : ℝ) • x) = 2 * f x :=
    f_two_mul_aux M hcont htrans hlen
  have hf_pow2 : ∀ (k : ℕ) (x : Fin n → ℝ), f (((2 ^ k : ℕ) : ℝ) • x) = ((2 ^ k : ℕ) : ℝ) * f x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
        intro x
        have hsm : (((2 ^ (k + 1) : ℕ) : ℝ) • x) = (2 : ℝ) • (((2 ^ k : ℕ) : ℝ) • x) := by
          rw [smul_smul]
          congr 1
          push_cast
          ring
        rw [hsm, hf_two, ih]
        push_cast
        ring
  have hf_nat_le : ∀ (m : ℕ) (x : Fin n → ℝ), f ((m : ℝ) • x) ≤ (m : ℝ) * f x := by
    intro m
    induction m with
    | zero => intro x; simp [hf0]
    | succ m ih =>
        intro x
        have hsm : ((m + 1 : ℕ) : ℝ) • x = (m : ℝ) • x + x := by
          rw [Nat.cast_succ, add_smul, one_smul]
        rw [hsm]
        calc
          f ((m : ℝ) • x + x) ≤ f ((m : ℝ) • x) + f x := hf_add _ _
          _ ≤ (m : ℝ) * f x + f x := add_le_add (ih x) le_rfl
          _ = ((m + 1 : ℕ) : ℝ) * f x := by push_cast; ring
  have hf_nat : ∀ (m : ℕ) (x : Fin n → ℝ), f ((m : ℝ) • x) = (m : ℝ) * f x := by
    intro m x
    refine le_antisymm (hf_nat_le m x) ?_
    have hle : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
    have hsplit : (((2 ^ m : ℕ) : ℝ) • x) = (m : ℝ) • x + (((2 ^ m - m : ℕ) : ℝ) • x) := by
      rw [← add_smul]
      congr 1
      rw [Nat.cast_sub hle]
      ring
    have h1 := hf_pow2 m x
    rw [hsplit] at h1
    have h2 : f ((m : ℝ) • x + (((2 ^ m - m : ℕ) : ℝ) • x)) ≤
        f ((m : ℝ) • x) + (((2 ^ m - m : ℕ) : ℝ) * f x) :=
      (hf_add _ _).trans (add_le_add le_rfl (hf_nat_le (2 ^ m - m) x))
    rw [h1, Nat.cast_sub hle] at h2
    linarith
  have hf_rat : ∀ (q : ℚ) (x : Fin n → ℝ), 0 ≤ q → f ((q : ℝ) • x) = (q : ℝ) * f x := by
    intro q x hq
    have hq_eq : (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
      have hnum : q.num = (q.num.natAbs : ℤ) := (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)).symm
      rw [Rat.cast_def, hnum]
      simp
    have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
    have hmul : (q.den : ℝ) * f ((q : ℝ) • x) = (q.num.natAbs : ℝ) * f x := by
      rw [← hf_nat q.den ((q : ℝ) • x), smul_smul, hq_eq, mul_div_cancel₀ _ hden_pos.ne']
      exact hf_nat q.num.natAbs x
    rw [hq_eq] at hmul ⊢
    rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne']
    linarith [hmul]
  have hf_cont : Continuous f := hcont.comp (continuous_id.prodMk continuous_const)
  have hf_nonneg_mul : ∀ (c : ℝ) (x : Fin n → ℝ), 0 ≤ c → f (c • x) = c * f x := by
    intro c x hc
    rcases hc.eq_or_lt with rfl | hc_pos
    · simp [hf0]
    have hg : Continuous (fun t : ℝ => f (t • x)) :=
      hf_cont.comp (continuous_id.smul continuous_const)
    have hdiff_lt : ∀ ε : ℝ, 0 < ε → |f (c • x) - c * f x| < ε := by
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg.continuousAt (ε / 2) (by positivity)
      let η : ℝ := min δ ((ε / 2) / (f x + 1))
      have hη_pos : 0 < η := lt_min hδ_pos (div_pos (by positivity) (by linarith [hf_nonneg x]))
      have hlt : max 0 (c - η) < c := max_lt hc_pos (sub_lt_self c hη_pos)
      obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlt
      have hq_nonneg : 0 ≤ q := Rat.cast_nonneg.mp (le_trans (le_max_left 0 (c - η)) hq_lo.le)
      have hqc_abs : |(q : ℝ) - c| < η := by
        rw [abs_lt]
        have h1 : c - η < (q : ℝ) := lt_of_le_of_lt (le_max_right 0 (c - η)) hq_lo
        constructor <;> linarith
      have h1 : |f ((q : ℝ) • x) - f (c • x)| < ε / 2 := by
        simpa [Real.dist_eq] using hδ (lt_of_lt_of_le hqc_abs (min_le_left _ _))
      have h2 : |(q : ℝ) * f x - c * f x| < ε / 2 := by
        rw [← sub_mul, abs_mul, abs_of_nonneg (hf_nonneg x)]
        have hη2 : η ≤ (ε / 2) / (f x + 1) := min_le_right _ _
        have h3 : |(q : ℝ) - c| < (ε / 2) / (f x + 1) := lt_of_lt_of_le hqc_abs hη2
        calc
          |(q : ℝ) - c| * f x ≤ |(q : ℝ) - c| * (f x + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ < ((ε / 2) / (f x + 1)) * (f x + 1) :=
            mul_lt_mul_of_pos_right h3 (by linarith [hf_nonneg x])
          _ = ε / 2 := div_mul_cancel₀ _ (by linarith [hf_nonneg x])
      rw [hf_rat q x hq_nonneg] at h1
      calc
        |f (c • x) - c * f x|
            = |(f (c • x) - (q : ℝ) * f x) + ((q : ℝ) * f x - c * f x)| := by ring_nf
        _ ≤ |f (c • x) - (q : ℝ) * f x| + |(q : ℝ) * f x - c * f x| := abs_add_le _ _
        _ = |((q : ℝ) * f x) - f (c • x)| + |(q : ℝ) * f x - c * f x| := by rw [abs_sub_comm]
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    by_contra hne
    have hpos : 0 < |f (c • x) - c * f x| := abs_pos.mpr (sub_ne_zero.mpr hne)
    exact (hdiff_lt _ hpos).false
  refine ⟨f, hf_nonneg, hf_eq_zero, fun c x => ?_, hf_add, hdist_sub⟩
  by_cases hc : 0 ≤ c
  · rw [abs_of_nonneg hc]
    exact hf_nonneg_mul c x hc
  · have hc_neg : c < 0 := not_le.mp hc
    rw [abs_of_neg hc_neg]
    have hsm : c • x = (-c) • (-x) := by rw [smul_neg, neg_smul, neg_neg]
    rw [hsm, hf_nonneg_mul (-c) (-x) (neg_pos.mpr hc_neg).le, hf_neg]


end OMA.P_mo_165194

theorem OMA.solution : type_of% @OMA.S_mo_165194.main :=
  OMA.P_mo_165194.norm_of_length_metric
