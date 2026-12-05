import OMAReductions.R_Erdos101_erdos_101_R6_H2_R1

/-!
# Four-partite rainbow partitioning of dual 4-fold concurrency vertices (`Erdos101.R6.H2.R1.H1`)

Averaging over all `4 ^ A.card` functions `χ : A → Fin 4`, each four-element concurrency fiber
`F_q = {a ∈ A : q 1 = a 0 * q 0 - a 1}` receives all four distinct colors on exactly
`24 * 4 ^ (A.card - 4)` colorings (probability `24 / 256 = 3 / 32`). By pigeonhole, some coloring
produces pairwise-disjoint `A0, A1, A2, A3 ⊆ A` and `Q' ⊆ Q` with `|Q'| ≥ (3 / 32) η |A|^2`.
-/

namespace OMA.E101_R6_H2_R1_H1

open EuclideanGeometry Finset
open scoped Classical

private lemma card_colorings_rainbow {A F : Finset ℝ²} (hFA : F ⊆ A) (hF4 : F.card = 4) :
    32 * ((Finset.univ : Finset (A → Fin 4)).filter (fun χ =>
      ∀ i : Fin 4, (F.filter (fun a => ∃ h : a ∈ A, χ ⟨a, h⟩ = i)).card = 1)).card =
      3 * 4 ^ A.card := by
  -- Biject good colorings with (bijections F ≃ Fin 4) × ((A \ F) → Fin 4)
  let Good := (Finset.univ : Finset (A → Fin 4)).filter (fun χ =>
    ∀ i : Fin 4, (F.filter (fun a => ∃ h : a ∈ A, χ ⟨a, h⟩ = i)).card = 1)
  let R := A \ F
  let BijF := (Finset.univ : Finset (F → Fin 4)).filter Function.Bijective
  let Rest := (Finset.univ : Finset (R → Fin 4))
  have hBij_card : BijF.card = 24 := by
    have heq : BijF.card = Fintype.card (F ≃ Fin 4) := by
      refine Finset.card_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro f₁ _ f₂ _ h; funext x; exact congrFun (congrArg DFunLike.coe h) x
      · intro e _
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.bijective⟩, by ext x; rfl⟩
    have eF : F ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp [hF4])
    rw [heq, Fintype.card_congr (Equiv.equivCongr eF (Equiv.refl (Fin 4))), Fintype.card_perm]
    simp [Nat.factorial]
  have hRest_card : Rest.card = 4 ^ (A.card - 4) := by
    simp only [Rest, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFA, hF4]
  have hGood_card : Good.card = BijF.card * Rest.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun χ _ => (fun x : F => χ ⟨x.1, hFA x.2⟩, fun y : R => χ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩))
      ?_ ?_ ?_
    · intro χ hχ
      have h1 := (Finset.mem_filter.mp hχ).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      have hsurj : Function.Surjective (fun x : F => χ ⟨x.1, hFA x.2⟩) := by
        intro i
        have hpos : 0 < (F.filter (fun a => ∃ h : a ∈ A, χ ⟨a, h⟩ = i)).card := by rw [h1 i]; decide
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
        obtain ⟨haF, _, hχa⟩ := Finset.mem_filter.mp ha
        exact ⟨⟨a, haF⟩, hχa⟩
      exact ⟨(Finite.injective_iff_surjective_of_equiv
        (Fintype.equivFinOfCardEq (by simp [hF4]))).mpr hsurj, hsurj⟩
    · intro χ₁ _ χ₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      funext ⟨a, ha⟩
      by_cases haF : a ∈ F
      · exact congrFun h1 ⟨a, haF⟩
      · exact congrFun h2 ⟨a, Finset.mem_sdiff.mpr ⟨ha, haF⟩⟩
    · rintro ⟨f, g⟩ hfg
      obtain ⟨hf, _⟩ := Finset.mem_product.mp hfg
      have hbij : Function.Bijective f := (Finset.mem_filter.mp hf).2
      let χ : A → Fin 4 := fun x =>
        if hx : x.1 ∈ F then f ⟨x.1, hx⟩ else g ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
      refine ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, ?_⟩
      · obtain ⟨⟨a₀, ha₀F⟩, ha₀eq⟩ := hbij.2 i
        have hfilt : F.filter (fun a => ∃ h : a ∈ A, χ ⟨a, h⟩ = i) = {a₀} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨haF, hA', hχa⟩
            simp only [χ, dif_pos haF] at hχa
            have : (⟨a, haF⟩ : F) = ⟨a₀, ha₀F⟩ := hbij.1 (hχa.trans ha₀eq.symm)
            exact congrArg Subtype.val this
          · rintro rfl
            exact ⟨ha₀F, hFA ha₀F, by simp [χ, dif_pos ha₀F, ha₀eq]⟩
        rw [hfilt, Finset.card_singleton]
      · ext x
        · simp [χ, dif_pos x.2]
        · have hxF : x.1 ∉ F := (Finset.mem_sdiff.mp x.2).2
          simp [χ, dif_neg hxF]
  have h4le : 4 ≤ A.card := hF4 ▸ Finset.card_le_card hFA
  have hpow : 4 ^ A.card = 256 * 4 ^ (A.card - 4) := by
    have : A.card = 4 + (A.card - 4) := by omega
    conv_lhs => rw [this, pow_add]
    norm_num
  rw [hGood_card, hBij_card, hRest_card, hpow]
  ring

theorem rainbow_dual_partition : OMA.R_Erdos101_erdos_101_R6_H2_R1.H1 := by
  intro η hη
  refine ⟨(3 : ℝ) / 32 * η, by positivity, 0, ?_⟩
  intro A Q _ _ hQ4 hQcard
  let inc : ℝ² → ℝ² → Prop := fun q a => q 1 = a 0 * q 0 - a 1
  let part : (A → Fin 4) → Fin 4 → Finset ℝ² := fun χ i =>
    A.filter (fun a => ∃ h : a ∈ A, χ ⟨a, h⟩ = i)
  let Qgood : (A → Fin 4) → Finset ℝ² := fun χ =>
    Q.filter (fun q => ∀ i : Fin 4, ((part χ i).filter (inc q)).card = 1)
  have hsum : ∑ χ : A → Fin 4, 32 * (Qgood χ).card = 3 * 4 ^ A.card * Q.card := by
    have h1 : ∑ χ : A → Fin 4, 32 * (Qgood χ).card =
        32 * ∑ q ∈ Q, ((Finset.univ : Finset (A → Fin 4)).filter
          (fun χ => ∀ i : Fin 4, ((part χ i).filter (inc q)).card = 1)).card := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Qgood, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [h1, Finset.mul_sum]
    have heach : ∀ q ∈ Q, 32 * ((Finset.univ : Finset (A → Fin 4)).filter
        (fun χ => ∀ i : Fin 4, ((part χ i).filter (inc q)).card = 1)).card = 3 * 4 ^ A.card := by
      intro q hq
      have hsame : ∀ (χ : A → Fin 4) (i : Fin 4),
          (part χ i).filter (inc q) =
          (A.filter (inc q)).filter (fun a => ∃ h : a ∈ A, χ ⟨a, h⟩ = i) := by
        intro χ i; ext a; simp [part, and_assoc, and_comm]
      simp_rw [hsame]
      exact card_colorings_rainbow (Finset.filter_subset _ _) (hQ4 q hq)
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
  have huniv_ne : (Finset.univ : Finset (A → Fin 4)).Nonempty :=
    ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨χ, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun χ : A → Fin 4 => (Qgood χ).card) huniv_ne
  have hcard_univ : (Finset.univ : Finset (A → Fin 4)).card = 4 ^ A.card := by
    simp
  have hge_nat : 3 * Q.card ≤ 32 * (Qgood χ).card := by
    have hle : ∑ ψ : A → Fin 4, 32 * (Qgood ψ).card ≤
        4 ^ A.card * (32 * (Qgood χ).card) := by
      calc
        ∑ ψ : A → Fin 4, 32 * (Qgood ψ).card
            ≤ ∑ _ψ : A → Fin 4, 32 * (Qgood χ).card :=
              Finset.sum_le_sum fun ψ _ => Nat.mul_le_mul_left 32 (hmax ψ (Finset.mem_univ _))
        _ = 4 ^ A.card * (32 * (Qgood χ).card) := by rw [Finset.sum_const, smul_eq_mul, hcard_univ]
    rw [hsum] at hle
    have h4pos : 0 < 4 ^ A.card := by positivity
    have hmul : 4 ^ A.card * (3 * Q.card) ≤ 4 ^ A.card * (32 * (Qgood χ).card) := by linarith
    exact Nat.le_of_mul_le_mul_left hmul h4pos
  have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (part χ i) (part χ j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro a hi hj
    obtain ⟨_, ha, h1⟩ := Finset.mem_filter.mp hi
    obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hj
    exact hij (h1.symm.trans h2)
  refine ⟨part χ 0, part χ 1, part χ 2, part χ 3, Qgood χ,
    Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _,
    Finset.filter_subset _ _, Finset.filter_subset _ _,
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 0 3 (by decide),
    hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 2 3 (by decide), ?_, ?_⟩
  · have hgeR : 3 * (Q.card : ℝ) ≤ 32 * ((Qgood χ).card : ℝ) := by exact_mod_cast hge_nat
    linarith
  · intro q hq
    have h := (Finset.mem_filter.mp hq).2
    exact ⟨h 0, h 1, h 2, h 3⟩

end OMA.E101_R6_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R1.H1 :=
  OMA.E101_R6_H2_R1_H1.rainbow_dual_partition
