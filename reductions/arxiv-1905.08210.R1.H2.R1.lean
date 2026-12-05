import OMAReductions.R_arxiv_1905_08210_R1
import Mathlib

/-!
Sidorenko's doubly nonnegative density conjecture for `6 ≤ n`, `3 ≤ |E(G)|`: stars and matchings.

Proves `OMA.R_arxiv_1905_08210_R1.H2` unconditionally for all stars (`∃ c, ∀ e ∈ edgePairs G,
e.1 = c ∨ e.2 = c`, via degree-marginal power convexity `∫ d(a)^k ≥ (∫ d(a))^k`) and all matchings
(pairwise vertex-disjoint `edgePairs G`, where `t G g = nrm g ^ |E(G)|` by iterated Fubini), and
splits remaining graphs into bipartite (`H1`) and non-bipartite (`H2`) regimes.
-/

namespace OMA.R_arxiv_1905_08210_R1_H2_R1

open MeasureTheory OMA.S_arxiv_1905_08210

-- Credit: @max-otc, @Corcholog
lemma volume_unitInterval_univ : (volume (Set.univ : Set unitInterval)) = 1 := by
  change Measure.comap (Subtype.val : unitInterval → ℝ) volume Set.univ = 1
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun s hs => (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
    _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
  simp [Real.volume_Icc]

lemma isProb_unitInterval : IsProbabilityMeasure (volume : Measure unitInterval) :=
  ⟨volume_unitInterval_univ⟩

lemma integrable_g (g : unitInterval → unitInterval → ℝ)
    (hmeas : Measurable (fun p : unitInterval × unitInterval => g p.1 p.2))
    (hbdd : ∃ M : ℝ, ∀ x y, |g x y| ≤ M) :
    Integrable (fun p : unitInterval × unitInterval => g p.1 p.2) volume := by
  have : IsProbabilityMeasure (volume : Measure unitInterval) := isProb_unitInterval
  rcases hbdd with ⟨M, hM⟩
  refine Integrable.of_bound hmeas.aestronglyMeasurable M (Filter.Eventually.of_forall ?_)
  intro p
  simpa [Real.norm_eq_abs] using hM p.1 p.2

lemma pow_tangent_le (k : ℕ) (μ y : ℝ) (hμ : 0 ≤ μ) (hy : 0 ≤ y) :
    μ ^ k + (k : ℝ) * μ ^ (k - 1) * (y - μ) ≤ y ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.reduceAdd, Nat.sub_self, pow_zero, pow_one, Nat.cast_one, one_mul]
      linarith
    | succ r =>
      have hsq : 0 ≤ ((r + 1 : ℕ) : ℝ) * μ ^ r * (y - μ) ^ 2 :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hμ r)) (sq_nonneg _)
      have ih' : μ ^ (r + 1) + ((r + 1 : ℕ) : ℝ) * μ ^ r * (y - μ) ≤ y ^ (r + 1) := by
        simpa using ih
      calc
        μ ^ (r + 1 + 1) + ((r + 1 + 1 : ℕ) : ℝ) * μ ^ (r + 1 + 1 - 1) * (y - μ)
          = μ ^ (r + 2) + ((r + 2 : ℕ) : ℝ) * μ ^ (r + 1) * (y - μ) := rfl
        _ ≤ μ ^ (r + 2) + ((r + 2 : ℕ) : ℝ) * μ ^ (r + 1) * (y - μ) +
              ((r + 1 : ℕ) : ℝ) * μ ^ r * (y - μ) ^ 2 := le_add_of_nonneg_right hsq
        _ = y * (μ ^ (r + 1) + ((r + 1 : ℕ) : ℝ) * μ ^ r * (y - μ)) := by push_cast; ring
        _ ≤ y * y ^ (r + 1) := mul_le_mul_of_nonneg_left ih' hy
        _ = y ^ (r + 1 + 1) := by ring

lemma pow_integral_le_integral_pow (d : unitInterval → ℝ) (k : ℕ)
    (hd_meas : AEStronglyMeasurable d volume)
    (hd_nn : ∀ a : unitInterval, 0 ≤ d a)
    (hd_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ a : unitInterval, d a ≤ B) :
    (∫ a : unitInterval, d a) ^ k ≤ ∫ a : unitInterval, d a ^ k := by
  have : IsProbabilityMeasure (volume : Measure unitInterval) := isProb_unitInterval
  rcases hd_bdd with ⟨B, _hB0, hB⟩
  have hd_int : Integrable d volume := by
    refine Integrable.of_bound hd_meas B (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hd_nn a)]
    exact hB a
  have hdk_int : Integrable (fun a : unitInterval => d a ^ k) volume := by
    refine Integrable.of_bound (hd_meas.pow k) (B ^ k) (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hd_nn a) k)]
    exact pow_le_pow_left₀ (hd_nn a) (hB a) k
  let μ : ℝ := ∫ a : unitInterval, d a
  have hμ : 0 ≤ μ := integral_nonneg hd_nn
  let C : ℝ := (k : ℝ) * μ ^ (k - 1)
  have hsub_int : Integrable (fun a : unitInterval => d a - μ) volume :=
    hd_int.sub (integrable_const μ)
  have hmul_int : Integrable (fun a : unitInterval => C * (d a - μ)) volume :=
    hsub_int.const_mul C
  have hlin_int : Integrable (fun a : unitInterval => μ ^ k + C * (d a - μ)) volume :=
    (integrable_const (μ ^ k)).add hmul_int
  have hmono : (∫ a : unitInterval, (μ ^ k + C * (d a - μ))) ≤ ∫ a : unitInterval, d a ^ k :=
    integral_mono hlin_int hdk_int (fun a => pow_tangent_le k μ (d a) hμ (hd_nn a))
  have hlhs : (∫ a : unitInterval, (μ ^ k + C * (d a - μ))) = μ ^ k := by
    rw [integral_add (integrable_const (μ ^ k)) hmul_int,
      integral_const_mul, integral_sub hd_int (integrable_const μ),
      integral_const, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_smul, one_smul]
    change μ ^ k + C * (μ - μ) = μ ^ k
    ring
  linarith

lemma star_case (n : ℕ) (G : SimpleGraph (Fin n)) (g : unitInterval → unitInterval → ℝ)
    (c : Fin n) (hc : ∀ e ∈ edgePairs G, e.1 = c ∨ e.2 = c)
    (hmeas : Measurable (fun p : unitInterval × unitInterval => g p.1 p.2))
    (hnn : ∀ x y : unitInterval, 0 ≤ g x y)
    (hsym : ∀ x y : unitInterval, g x y = g y x)
    (hbdd : ∃ M : ℝ, ∀ x y : unitInterval, |g x y| ≤ M) :
    nrm g ^ (edgePairs G).card ≤ t G g := by
  have : IsProbabilityMeasure (volume : Measure unitInterval) := isProb_unitInterval
  let φ : Fin n × Fin n → Fin n := fun e => if e.1 = c then e.2 else e.1
  let S : Finset (Fin n) := (edgePairs G).image φ
  have he_prop : ∀ e ∈ edgePairs G, φ e ≠ c ∧ e = (if c < φ e then (c, φ e) else (φ e, c)) := by
    intro e he
    have hlt : e.1 < e.2 := by classical exact (Finset.mem_filter.mp he).2.1
    rcases hc e he with h1 | h2
    · have hφ : φ e = e.2 := if_pos h1
      have hlt' : c < φ e := by rw [hφ, ← h1]; exact hlt
      refine ⟨ne_of_gt hlt', ?_⟩
      rw [if_pos hlt', hφ]
      exact Prod.ext h1 rfl
    · have hne1 : e.1 ≠ c := by rw [← h2]; exact ne_of_lt hlt
      have hφ : φ e = e.1 := if_neg hne1
      have hlt' : φ e < c := by rw [hφ, ← h2]; exact hlt
      refine ⟨ne_of_lt hlt', ?_⟩
      rw [if_neg (not_lt_of_gt hlt'), hφ]
      exact Prod.ext rfl h2
  have hc_not_mem : c ∉ S := by
    intro hcS
    rcases Finset.mem_image.mp hcS with ⟨e, he, hφc⟩
    exact (he_prop e he).1 hφc
  have hinj : Set.InjOn φ (edgePairs G) := by
    intro e₁ he₁ e₂ he₂ heq
    rw [(he_prop e₁ he₁).2, (he_prop e₂ he₂).2, heq]
  have hS_card : S.card = (edgePairs G).card := Finset.card_image_of_injOn hinj
  have hprod_S : ∀ x : Fin n → unitInterval,
      (∏ e ∈ edgePairs G, g (x e.1) (x e.2)) = ∏ v ∈ S, g (x c) (x v) := by
    intro x
    rw [Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun e he => ?_
    have he_eq := (he_prop e he).2
    by_cases hlt : c < φ e
    · rw [if_pos hlt] at he_eq
      rw [congrArg Prod.fst he_eq, congrArg Prod.snd he_eq]
    · rw [if_neg hlt] at he_eq
      rw [congrArg Prod.fst he_eq, congrArg Prod.snd he_eq, hsym]
  have hint_g : Integrable (fun p : unitInterval × unitInterval => g p.1 p.2) volume :=
    integrable_g g hmeas hbdd
  rcases hbdd with ⟨M, hM⟩
  let B : ℝ := max M 0
  have hB0 : 0 ≤ B := le_max_right M 0
  have hg_le_B : ∀ x y : unitInterval, g x y ≤ B :=
    fun x y => (le_abs_self _).trans ((hM x y).trans (le_max_left M 0))
  let d : unitInterval → ℝ := fun a => ∫ u : unitInterval, g a u
  have hd_meas : AEStronglyMeasurable d volume :=
    hint_g.aestronglyMeasurable.integral_prod_right'
  have hd_nn : ∀ a : unitInterval, 0 ≤ d a := fun a => integral_nonneg (fun u => hnn a u)
  have hd_le_B : ∀ a : unitInterval, d a ≤ B := by
    intro a
    have hmeas_a : Measurable (fun u : unitInterval => g a u) :=
      hmeas.comp (measurable_const.prodMk measurable_id)
    have hint_a : Integrable (fun u : unitInterval => g a u) volume := by
      refine Integrable.of_bound hmeas_a.aestronglyMeasurable B (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn a u)]
      exact hg_le_B a u
    calc
      d a = ∫ u : unitInterval, g a u := rfl
      _ ≤ ∫ _u : unitInterval, B := integral_mono hint_a (integrable_const B) (fun u => hg_le_B a u)
      _ = B := by simp [Measure.real_def]
  let p : Fin n → Prop := fun i => i = c
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => unitInterval) p
  have h1 :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => (volume : Measure unitInterval)) p
  let S_sub : Finset {i : Fin n // ¬ p i} :=
    S.attach.map ⟨fun v => ⟨v.1, fun hv => hc_not_mem (hv ▸ v.2)⟩, by
      intro v₁ v₂ hv
      dsimp only at hv
      have hv' : v₁.1 = v₂.1 := congrArg (Subtype.val : {i : Fin n // ¬ p i} → Fin n) hv
      exact Subtype.ext hv'⟩
  have hS_sub_card : S_sub.card = S.card := by simp [S_sub]
  let H : (({i : Fin n // p i} → unitInterval) × ({i : Fin n // ¬ p i} → unitInterval)) → ℝ :=
    fun y => ∏ j ∈ S_sub, g (y.1 ⟨c, rfl⟩) (y.2 j)
  have hH_meas : Measurable H :=
    Finset.measurable_prod S_sub fun j _ =>
      hmeas.comp (((measurable_pi_apply (⟨c, rfl⟩ : {i : Fin n // p i}) :
          Measurable fun u : {i : Fin n // p i} → unitInterval => u ⟨c, rfl⟩).comp
          measurable_fst).prodMk
        ((measurable_pi_apply j :
          Measurable fun w : {i : Fin n // ¬ p i} → unitInterval => w j).comp
          measurable_snd))
  have ht_eq : t G g = ∫ a : unitInterval, d a ^ S.card := by
    unfold t
    simp_rw [hprod_S]
    have hHe1 : ∀ x : Fin n → unitInterval, (∏ v ∈ S, g (x c) (x v)) = H (e1 x) := by
      intro x
      dsimp only [H, S_sub]
      rw [Finset.prod_map]
      exact (Finset.prod_attach S (fun v => g (x c) (x v))).symm
    simp_rw [hHe1]
    have hpull := (integral_map h1.measurable.aemeasurable (f := H)
      (by rw [h1.map_eq]; exact hH_meas.aestronglyMeasurable)).symm
    rw [h1.map_eq] at hpull
    change (∫ x : Fin n → unitInterval, (fun y => H y) (e1 x)
      ∂Measure.pi (fun _ : Fin n => (volume : Measure unitInterval))) = _
    rw [hpull]
    refine (integral_prod H ?_).trans ?_
    · refine Integrable.of_bound hH_meas.aestronglyMeasurable (B ^ S_sub.card)
        (Filter.Eventually.of_forall fun y => ?_)
      have hH_nn : 0 ≤ H y := Finset.prod_nonneg fun j _ => hnn _ _
      have hH_le : H y ≤ B ^ S_sub.card := by
        calc
          H y ≤ ∏ _j ∈ S_sub, B :=
            Finset.prod_le_prod (fun j _ => hnn _ _) (fun j _ => hg_le_B _ _)
          _ = B ^ S_sub.card := Finset.prod_const B
      rw [Real.norm_eq_abs, abs_of_nonneg hH_nn]
      exact hH_le
    · have hinner : ∀ u : {i : Fin n // p i} → unitInterval,
          (∫ w : {i : Fin n // ¬ p i} → unitInterval, H (u, w)
            ∂Measure.pi (fun _ => (volume : Measure unitInterval))) = d (u ⟨c, rfl⟩) ^ S.card := by
        intro u
        let F_u : {i : Fin n // ¬ p i} → unitInterval → ℝ :=
          fun j val => if j ∈ S_sub then g (u ⟨c, rfl⟩) val else 1
        have hFu : ∀ w : {i : Fin n // ¬ p i} → unitInterval,
            H (u, w) = ∏ j : {i : Fin n // ¬ p i}, F_u j (w j) := by
          intro w
          simp only [H, F_u, Finset.prod_ite_mem, Finset.univ_inter]
        simp_rw [hFu]
        rw [integral_fintype_prod_eq_prod]
        have hfac : ∀ j : {i : Fin n // ¬ p i},
            (∫ val : unitInterval, F_u j val) = if j ∈ S_sub then d (u ⟨c, rfl⟩) else 1 := by
          intro j
          by_cases hj : j ∈ S_sub
          · simp [F_u, hj, d]
          · simp [F_u, hj, Measure.real_def]
        simp_rw [hfac, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hS_sub_card]
      simp_rw [hinner]
      have heval :=
        @measurePreserving_eval (Subtype p) (fun _ => unitInterval) (Subtype.fintype p) _
          (fun _ => (volume : Measure unitInterval)) _ ⟨c, rfl⟩
      have hmap := integral_map heval.measurable.aemeasurable
        (f := fun a : unitInterval => d a ^ S.card)
        (by rw [heval.map_eq]; exact hd_meas.pow S.card)
      rw [heval.map_eq] at hmap
      exact hmap.symm
  have hnrm : nrm g = ∫ a : unitInterval, d a := integral_prod _ hint_g
  rw [ht_eq, ← hS_card, hnrm]
  exact pow_integral_le_integral_pow d S.card hd_meas hd_nn ⟨B, hB0, hd_le_B⟩

lemma integral_matching_aux (n : ℕ) (E : Finset (Fin n × Fin n))
    (g : unitInterval → unitInterval → ℝ)
    (hne : ∀ e ∈ E, e.1 ≠ e.2)
    (hdisj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
    (hmeas : Measurable (fun p : unitInterval × unitInterval => g p.1 p.2)) :
    (∫ x : Fin n → unitInterval, ∏ e ∈ E, g (x e.1) (x e.2)) = nrm g ^ E.card := by
  have : IsProbabilityMeasure (volume : Measure unitInterval) := isProb_unitInterval
  induction E using Finset.induction_on with
  | empty =>
    simp [Measure.real_def]
  | insert e₀ E' he₀_not_mem ih =>
    have he₀_ne : e₀.1 ≠ e₀.2 := hne e₀ (Finset.mem_insert_self e₀ E')
    have hne' : ∀ e ∈ E', e.1 ≠ e.2 :=
      fun e he => hne e (Finset.mem_insert_of_mem he)
    have hdisj' : ∀ e₁ ∈ E', ∀ e₂ ∈ E', e₁ ≠ e₂ →
        e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 :=
      fun e₁ he₁ e₂ he₂ h12 =>
        hdisj e₁ (Finset.mem_insert_of_mem he₁) e₂ (Finset.mem_insert_of_mem he₂) h12
    let p : Fin n → Prop := fun i => i = e₀.1 ∨ i = e₀.2
    have hp1 : ∀ e ∈ E', ¬ p e.1 := by
      intro e he hp
      have hee₀ : e₀ ≠ e := fun h => he₀_not_mem (h ▸ he)
      have hd := hdisj e₀ (Finset.mem_insert_self e₀ E') e (Finset.mem_insert_of_mem he) hee₀
      rcases hp with h1 | h2
      · exact hd.1 h1.symm
      · exact hd.2.2.1 h2.symm
    have hp2 : ∀ e ∈ E', ¬ p e.2 := by
      intro e he hp
      have hee₀ : e₀ ≠ e := fun h => he₀_not_mem (h ▸ he)
      have hd := hdisj e₀ (Finset.mem_insert_self e₀ E') e (Finset.mem_insert_of_mem he) hee₀
      rcases hp with h1 | h2
      · exact hd.2.1 h1.symm
      · exact hd.2.2.2 h2.symm
    let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => unitInterval) p
    have h1 :=
      measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => (volume : Measure unitInterval)) p
    let F₁ : ({i : Fin n // p i} → unitInterval) → ℝ :=
      fun u => g (u ⟨e₀.1, Or.inl rfl⟩) (u ⟨e₀.2, Or.inr rfl⟩)
    let F₂ : ({i : Fin n // ¬ p i} → unitInterval) → ℝ :=
      fun w => ∏ e ∈ E'.attach, g (w ⟨e.1.1, hp1 e.1 e.2⟩) (w ⟨e.1.2, hp2 e.1 e.2⟩)
    have hF₁_meas : Measurable F₁ :=
      hmeas.comp
        ((measurable_pi_apply (⟨e₀.1, Or.inl rfl⟩ : {i : Fin n // p i}) :
          Measurable fun u : {i : Fin n // p i} → unitInterval => u ⟨e₀.1, Or.inl rfl⟩).prodMk
        (measurable_pi_apply (⟨e₀.2, Or.inr rfl⟩ : {i : Fin n // p i}) :
          Measurable fun u : {i : Fin n // p i} → unitInterval => u ⟨e₀.2, Or.inr rfl⟩))
    have hF₂_meas : Measurable F₂ :=
      Finset.measurable_prod E'.attach fun e _ =>
        hmeas.comp
          ((measurable_pi_apply (⟨e.1.1, hp1 e.1 e.2⟩ : {i : Fin n // ¬ p i}) :
            Measurable fun w : {i : Fin n // ¬ p i} → unitInterval => w ⟨e.1.1, hp1 e.1 e.2⟩).prodMk
          (measurable_pi_apply (⟨e.1.2, hp2 e.1 e.2⟩ : {i : Fin n // ¬ p i}) :
            Measurable fun w : {i : Fin n // ¬ p i} → unitInterval => w ⟨e.1.2, hp2 e.1 e.2⟩))
    have hprod_meas : Measurable
        (fun y : ({i : Fin n // p i} → unitInterval) × ({i : Fin n // ¬ p i} → unitInterval) =>
          F₁ y.1 * F₂ y.2) :=
      (hF₁_meas.comp measurable_fst).mul (hF₂_meas.comp measurable_snd)
    have hsplit_x : ∀ x : Fin n → unitInterval,
        (∏ e ∈ insert e₀ E', g (x e.1) (x e.2)) = F₁ (e1 x).1 * F₂ (e1 x).2 := by
      intro x
      rw [Finset.prod_insert he₀_not_mem]
      congr 1
      exact (Finset.prod_attach E' (fun e => g (x e.1) (x e.2))).symm
    simp_rw [hsplit_x]
    have hpull : (∫ x : Fin n → unitInterval, F₁ (e1 x).1 * F₂ (e1 x).2) =
        (∫ u : {i : Fin n // p i} → unitInterval, F₁ u
          ∂Measure.pi (fun _ => (volume : Measure unitInterval))) *
          (∫ w : {i : Fin n // ¬ p i} → unitInterval, F₂ w
            ∂Measure.pi (fun _ => (volume : Measure unitInterval))) := by
      have hmap : (∫ x : Fin n → unitInterval, F₁ (e1 x).1 * F₂ (e1 x).2) =
          ∫ y, F₁ y.1 * F₂ y.2
            ∂((Measure.pi fun _ : {i : Fin n // p i} => (volume : Measure unitInterval)).prod
              (Measure.pi fun _ : {i : Fin n // ¬ p i} => (volume : Measure unitInterval))) := by
        change (∫ x : Fin n → unitInterval, (fun y => F₁ y.1 * F₂ y.2) (e1 x)
          ∂Measure.pi (fun _ : Fin n => (volume : Measure unitInterval))) = _
        rw [← h1.map_eq,
          integral_map h1.measurable.aemeasurable
            (by rw [h1.map_eq]; exact hprod_meas.aestronglyMeasurable)]
      rw [hmap, integral_prod_mul F₁ F₂]
    rw [hpull]
    let eA : Fin 2 ≃ {i : Fin n // p i} :=
      Equiv.ofBijective
        (fun j : Fin 2 => match j with
          | 0 => ⟨e₀.1, Or.inl rfl⟩
          | 1 => ⟨e₀.2, Or.inr rfl⟩)
        ⟨fun a b hab => by
          fin_cases a <;> fin_cases b <;> simp at hab ⊢
          · exact absurd hab he₀_ne
          · exact absurd hab.symm he₀_ne,
         fun ⟨i, hi⟩ => by
          rcases hi with rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩⟩
    have hmpA : MeasurePreserving
        (fun u : {i : Fin n // p i} → unitInterval =>
          (u ⟨e₀.1, Or.inl rfl⟩, u ⟨e₀.2, Or.inr rfl⟩))
        (Measure.pi fun _ : {i : Fin n // p i} => (volume : Measure unitInterval))
        (volume : Measure (unitInterval × unitInterval)) := by
      have hcomp := (MeasureTheory.volume_preserving_finTwoArrow unitInterval).comp
        (measurePreserving_piCongrLeft (fun _ => (volume : Measure unitInterval)) eA.symm)
      convert hcomp using 1
      funext u
      simp [eA, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      exact ⟨rfl, rfl⟩
    have hI₁ : (∫ u : {i : Fin n // p i} → unitInterval, F₁ u
        ∂Measure.pi (fun _ => (volume : Measure unitInterval))) = nrm g := by
      unfold nrm
      rw [← hmpA.map_eq,
        integral_map hmpA.measurable.aemeasurable (by rw [hmpA.map_eq]; exact hmeas.aestronglyMeasurable)]
    have hsnd : MeasurePreserving (fun x : Fin n → unitInterval => (e1 x).2)
        (Measure.pi fun _ : Fin n => (volume : Measure unitInterval))
        (Measure.pi fun _ : {i : Fin n // ¬ p i} => (volume : Measure unitInterval)) :=
      measurePreserving_snd.comp h1
    have hI₂ : (∫ w : {i : Fin n // ¬ p i} → unitInterval, F₂ w
        ∂Measure.pi (fun _ => (volume : Measure unitInterval))) = nrm g ^ E'.card := by
      rw [← hsnd.map_eq,
        integral_map hsnd.measurable.aemeasurable (by rw [hsnd.map_eq]; exact hF₂_meas.aestronglyMeasurable)]
      have hF₂_eq : ∀ x : Fin n → unitInterval,
          F₂ (e1 x).2 = ∏ e ∈ E', g (x e.1) (x e.2) :=
        fun x => Finset.prod_attach E' (fun e => g (x e.1) (x e.2))
      simp_rw [hF₂_eq]
      exact ih hne' hdisj'
    have hcard : (insert e₀ E').card = E'.card + 1 := by simp [he₀_not_mem]
    rw [hI₁, hI₂, hcard, pow_succ']

lemma matching_case (n : ℕ) (G : SimpleGraph (Fin n)) (g : unitInterval → unitInterval → ℝ)
    (hmatch : ∀ e₁ ∈ edgePairs G, ∀ e₂ ∈ edgePairs G, e₁ ≠ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
    (hmeas : Measurable (fun p : unitInterval × unitInterval => g p.1 p.2)) :
    nrm g ^ (edgePairs G).card ≤ t G g := by
  have hne : ∀ e ∈ edgePairs G, e.1 ≠ e.2 :=
    fun e he => by classical exact ne_of_lt (Finset.mem_filter.mp he).2.1
  unfold t
  rw [integral_matching_aux n (edgePairs G) g hne hmatch hmeas]

/-- Bipartite non-star, non-matching graphs on `6 ≤ n` vertices with `3 ≤ |E(G)|`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (g : unitInterval → unitInterval → ℝ),
    6 ≤ n → 3 ≤ (edgePairs G).card →
    G.Colorable 2 →
    (¬ ∃ c : Fin n, ∀ e ∈ edgePairs G, e.1 = c ∨ e.2 = c) →
    (¬ ∀ e₁ ∈ edgePairs G, ∀ e₂ ∈ edgePairs G, e₁ ≠ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) →
    Measurable (fun p : unitInterval × unitInterval => g p.1 p.2) →
    (∀ x y, 0 ≤ g x y) → (∀ x y, g x y = g y x) →
    (∃ M : ℝ, ∀ x y, |g x y| ≤ M) →
    NonnegSpectrum g →
    nrm g ^ (edgePairs G).card ≤ t G g

/-- Non-bipartite graphs on `6 ≤ n` vertices with `3 ≤ |E(G)|` on doubly nonnegative kernels. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (g : unitInterval → unitInterval → ℝ),
    6 ≤ n → 3 ≤ (edgePairs G).card →
    ¬ G.Colorable 2 →
    Measurable (fun p : unitInterval × unitInterval => g p.1 p.2) →
    (∀ x y, 0 ≤ g x y) → (∀ x y, g x y = g y x) →
    (∃ M : ℝ, ∀ x y, |g x y| ≤ M) →
    NonnegSpectrum g →
    nrm g ^ (edgePairs G).card ≤ t G g

theorem main : H1 → H2 → OMA.R_arxiv_1905_08210_R1.H2 := by
  intro h1 h2 n G g hn6 hc3 hmeas hnn hsym hbdd hspec
  by_cases hcol : G.Colorable 2
  · by_cases hstar : ∃ c : Fin n, ∀ e ∈ edgePairs G, e.1 = c ∨ e.2 = c
    · rcases hstar with ⟨c, hc⟩
      exact star_case n G g c hc hmeas hnn hsym hbdd
    · by_cases hmatch : ∀ e₁ ∈ edgePairs G, ∀ e₂ ∈ edgePairs G, e₁ ≠ e₂ →
          e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2
      · exact matching_case n G g hmatch hmeas
      · exact h1 n G g hn6 hc3 hcol hstar hmatch hmeas hnn hsym hbdd hspec
  · exact h2 n G g hn6 hc3 hcol hmeas hnn hsym hbdd hspec

end OMA.R_arxiv_1905_08210_R1_H2_R1
