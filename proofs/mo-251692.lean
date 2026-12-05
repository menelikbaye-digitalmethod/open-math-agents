import OMAStatements.S_mo_251692
import Mathlib

namespace OMA.Proof_mo_251692

open OMA.S_mo_251692 (FinAddProbMeasure IsAmenable IsInnerAmenable)

section MeasureBasics

variable {X : Type*}

private lemma mono (μ : FinAddProbMeasure X) {s t : Set X} (h : s ⊆ t) :
    μ.toFun s ≤ μ.toFun t := by
  have hst : t = s ∪ (t \ s) := (Set.union_sdiff_cancel h).symm
  rw [hst, μ.additive _ _ disjoint_sdiff_self_right]
  linarith [μ.nonneg (t \ s)]

private lemma le_one (μ : FinAddProbMeasure X) (s : Set X) :
    μ.toFun s ≤ 1 := by
  calc μ.toFun s ≤ μ.toFun Set.univ := mono μ (Set.subset_univ s)
    _ = 1 := μ.univ

private lemma compl_eq (μ : FinAddProbMeasure X) (s : Set X) :
    μ.toFun sᶜ = 1 - μ.toFun s := by
  have h := μ.additive s sᶜ disjoint_compl_right
  rw [Set.union_compl_self, μ.univ] at h
  linarith

private lemma sum_biUnion {ι : Type*} (μ : FinAddProbMeasure X) (s : Finset ι) (A : ι → Set X)
    (hdisj : Set.PairwiseDisjoint (s : Set ι) A) :
    μ.toFun (⋃ i ∈ s, A i) = ∑ i ∈ s, μ.toFun (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [μ.empty]
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hda : Disjoint (A a) (⋃ i ∈ s, A i) := by
      refine Set.disjoint_iUnion₂_right.mpr ?_
      intro i hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (ne_of_mem_of_not_mem hi ha).symm
    rw [μ.additive _ _ hda, ih (hdisj.subset (Finset.subset_insert a s))]

end MeasureBasics

section SimpleIntegral

variable {X : Type*}

private def simpleInt (μ : FinAddProbMeasure X) (S : Finset ℝ) (φ : X → ℝ) : ℝ :=
  ∑ v ∈ S, v * μ.toFun {x | φ x = v}

private lemma simpleInt_eq_pair_left (μ : FinAddProbMeasure X) (S T : Finset ℝ) (φ ψ : X → ℝ)
    (hψ : ∀ x, ψ x ∈ T) :
    simpleInt μ S φ = ∑ p ∈ S ×ˢ T, p.1 * μ.toFun {x | φ x = p.1 ∧ ψ x = p.2} := by
  unfold simpleInt
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl ?_
  intro v _
  have hset : {x | φ x = v} = ⋃ w ∈ T, {x | φ x = v ∧ ψ x = w} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun hx => ⟨ψ x, hψ x, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  have hdisj : Set.PairwiseDisjoint (T : Set ℝ) (fun w => {x | φ x = v ∧ ψ x = w}) := by
    intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨_, h2⟩
    exact hne (h1.symm.trans h2)
  rw [hset, sum_biUnion μ T _ hdisj, Finset.mul_sum]

private lemma simpleInt_eq_pair_right (μ : FinAddProbMeasure X) (S T : Finset ℝ) (φ ψ : X → ℝ)
    (hφ : ∀ x, φ x ∈ S) :
    simpleInt μ T ψ = ∑ p ∈ S ×ˢ T, p.2 * μ.toFun {x | φ x = p.1 ∧ ψ x = p.2} := by
  unfold simpleInt
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl ?_
  intro w _
  have hset : {x | ψ x = w} = ⋃ v ∈ S, {x | φ x = v ∧ ψ x = w} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun hx => ⟨φ x, hφ x, rfl, hx⟩, fun ⟨_, _, _, hx⟩ => hx⟩
  have hdisj : Set.PairwiseDisjoint (S : Set ℝ) (fun v => {x | φ x = v ∧ ψ x = w}) := by
    intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro x ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (h1.symm.trans h2)
  rw [hset, sum_biUnion μ S _ hdisj, Finset.mul_sum]

private lemma simpleInt_mono (μ : FinAddProbMeasure X) (S T : Finset ℝ) (φ ψ : X → ℝ)
    (hφ : ∀ x, φ x ∈ S) (hψ : ∀ x, ψ x ∈ T) (hle : ∀ x, φ x ≤ ψ x) :
    simpleInt μ S φ ≤ simpleInt μ T ψ := by
  rw [simpleInt_eq_pair_left μ S T φ ψ hψ, simpleInt_eq_pair_right μ S T φ ψ hφ]
  refine Finset.sum_le_sum ?_
  intro p _
  by_cases hne : ({x | φ x = p.1 ∧ ψ x = p.2} : Set X).Nonempty
  · rcases hne with ⟨x, hx1, hx2⟩
    have hp : p.1 ≤ p.2 := hx1 ▸ hx2 ▸ hle x
    exact mul_le_mul_of_nonneg_right hp (μ.nonneg _)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, μ.empty, mul_zero, mul_zero]

private lemma simpleInt_add (μ : FinAddProbMeasure X) (S T U : Finset ℝ) (φ ψ : X → ℝ)
    (hφ : ∀ x, φ x ∈ S) (hψ : ∀ x, ψ x ∈ T)
    (hU : ∀ p ∈ S ×ˢ T, p.1 + p.2 ∈ U) :
    simpleInt μ U (fun x => φ x + ψ x) = simpleInt μ S φ + simpleInt μ T ψ := by
  classical
  rw [simpleInt_eq_pair_left μ S T φ ψ hψ, simpleInt_eq_pair_right μ S T φ ψ hφ,
    ← Finset.sum_add_distrib]
  have hadd :
      ∑ p ∈ S ×ˢ T,
          (p.1 * μ.toFun {x | φ x = p.1 ∧ ψ x = p.2} +
            p.2 * μ.toFun {x | φ x = p.1 ∧ ψ x = p.2}) =
      ∑ p ∈ S ×ˢ T, (p.1 + p.2) * μ.toFun {x | φ x = p.1 ∧ ψ x = p.2} := by
    refine Finset.sum_congr rfl ?_
    intro p _
    ring
  rw [hadd, ← Finset.sum_fiberwise_of_maps_to hU]
  unfold simpleInt
  refine Finset.sum_congr rfl ?_
  intro u _
  have hinner :
      ∑ p ∈ (S ×ˢ T).filter (fun p => p.1 + p.2 = u),
          (p.1 + p.2) * μ.toFun {x | φ x = p.1 ∧ ψ x = p.2} =
      u * ∑ p ∈ (S ×ˢ T).filter (fun p => p.1 + p.2 = u),
          μ.toFun {x | φ x = p.1 ∧ ψ x = p.2} := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  rw [hinner]
  congr 1
  have hset :
      {x | φ x + ψ x = u} =
      ⋃ p ∈ (S ×ˢ T).filter (fun p => p.1 + p.2 = u), {x | φ x = p.1 ∧ ψ x = p.2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_product, exists_prop]
    constructor
    · intro hx
      exact ⟨(φ x, ψ x), ⟨⟨hφ x, hψ x⟩, hx⟩, rfl, rfl⟩
    · rintro ⟨⟨v, w⟩, ⟨_, hvw⟩, hv, hw⟩
      rw [hv, hw, hvw]
  have hdisj :
      Set.PairwiseDisjoint (((S ×ˢ T).filter (fun p => p.1 + p.2 = u)) : Set (ℝ × ℝ))
        (fun p => {x | φ x = p.1 ∧ ψ x = p.2}) := by
    intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro x ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
    apply hne
    ext
    · exact h1a.symm.trans h2a
    · exact h1b.symm.trans h2b
  rw [hset, sum_biUnion μ _ _ hdisj]

private lemma simpleInt_const (μ : FinAddProbMeasure X) (c : ℝ) :
    simpleInt μ {c} (fun _ => c) = c := by
  simp [simpleInt, μ.univ]

private lemma simpleInt_comp (μ : FinAddProbMeasure X) (S : Finset ℝ) (φ : X → ℝ)
    (e : X ≃ X) (he : ∀ s, μ.toFun (e ⁻¹' s) = μ.toFun s) :
    simpleInt μ S (φ ∘ e) = simpleInt μ S φ := by
  unfold simpleInt
  refine Finset.sum_congr rfl ?_
  intro v _
  have hset : {x | (φ ∘ e) x = v} = e ⁻¹' {x | φ x = v} := rfl
  rw [hset, he]

private def LowerSums (μ : FinAddProbMeasure X) (f : X → ℝ) : Set ℝ :=
  { r | ∃ (S : Finset ℝ) (φ : X → ℝ),
      (∀ x, φ x ∈ S) ∧ (∀ x, φ x ≤ f x) ∧ r = simpleInt μ S φ }

private noncomputable def finInt (μ : FinAddProbMeasure X) (f : X → ℝ) : ℝ :=
  sSup (LowerSums μ f)

private lemma mem_lowerSums_const (μ : FinAddProbMeasure X) {f : X → ℝ} {a : ℝ}
    (ha : ∀ x, a ≤ f x) : a ∈ LowerSums μ f :=
  ⟨{a}, fun _ => a, fun _ => Finset.mem_singleton_self a, ha, (simpleInt_const μ a).symm⟩

private lemma lowerSums_bddAbove (μ : FinAddProbMeasure X) {f : X → ℝ} {b : ℝ}
    (hb : ∀ x, f x ≤ b) : b ∈ upperBounds (LowerSums μ f) := by
  rintro r ⟨S, φ, hS, hle, rfl⟩
  calc simpleInt μ S φ ≤ simpleInt μ {b} (fun _ => b) :=
        simpleInt_mono μ S {b} φ (fun _ => b) hS (fun _ => Finset.mem_singleton_self b)
          (fun x => (hle x).trans (hb x))
    _ = b := simpleInt_const μ b

private lemma finInt_nonneg (μ : FinAddProbMeasure X) {f : X → ℝ} {b : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hfb : ∀ x, f x ≤ b) : 0 ≤ finInt μ f :=
  le_csSup ⟨b, lowerSums_bddAbove μ hfb⟩ (mem_lowerSums_const μ hf0)

private lemma finInt_le_const (μ : FinAddProbMeasure X) {f : X → ℝ} {a b : ℝ}
    (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) : finInt μ f ≤ b :=
  csSup_le ⟨a, mem_lowerSums_const μ hfa⟩ (lowerSums_bddAbove μ hfb)

private lemma finInt_zero (μ : FinAddProbMeasure X) : finInt μ (fun _ => 0) = 0 :=
  le_antisymm
    (finInt_le_const μ (fun _ => le_rfl) (fun _ => le_rfl))
    (finInt_nonneg μ (fun _ => le_rfl) (fun _ => le_rfl))

private lemma finInt_comp (μ : FinAddProbMeasure X) (f : X → ℝ)
    (e : X ≃ X) (he : ∀ s, μ.toFun (e ⁻¹' s) = μ.toFun s) :
    finInt μ (f ∘ e) = finInt μ f := by
  unfold finInt
  congr 1
  ext r
  constructor
  · rintro ⟨S, φ, hS, hle, rfl⟩
    refine ⟨S, φ ∘ e.symm, fun x => hS (e.symm x), ?_, ?_⟩
    · intro x
      have h := hle (e.symm x)
      simpa using h
    · have hcomp : (φ ∘ e.symm) ∘ e = φ := by
        ext x
        simp
      rw [← simpleInt_comp μ S (φ ∘ e.symm) e he, hcomp]
  · rintro ⟨S, φ, hS, hle, rfl⟩
    exact ⟨S, φ ∘ e, fun x => hS (e x), fun x => hle (e x),
      (simpleInt_comp μ S φ e he).symm⟩

private lemma exists_simple_approx {f : X → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    {n : ℕ} (hn : 0 < n) :
    ∃ (S : Finset ℝ) (φ : X → ℝ),
      (∀ x, φ x ∈ S) ∧ (∀ x, φ x ≤ f x) ∧ (∀ x, f x ≤ φ x + 1 / (n : ℝ)) := by
  classical
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨(Finset.range (n + 1)).image (fun k : ℕ => (k : ℝ) / (n : ℝ)),
    fun x => (⌊(n : ℝ) * f x⌋₊ : ℝ) / (n : ℝ), ?_, ?_, ?_⟩
  · intro x
    refine Finset.mem_image.mpr ⟨⌊(n : ℝ) * f x⌋₊, ?_, rfl⟩
    rw [Finset.mem_range]
    have hle : ⌊(n : ℝ) * f x⌋₊ ≤ n := by
      refine Nat.floor_le_of_le ?_
      calc (n : ℝ) * f x ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left (hf1 x) hnR.le
        _ = (n : ℝ) := mul_one _
    omega
  · intro x
    rw [div_le_iff₀ hnR]
    calc (⌊(n : ℝ) * f x⌋₊ : ℝ) ≤ (n : ℝ) * f x :=
          Nat.floor_le (mul_nonneg hnR.le (hf0 x))
      _ = f x * (n : ℝ) := mul_comm _ _
  · intro x
    have hlt : (n : ℝ) * f x < (⌊(n : ℝ) * f x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiv : ((n : ℝ) * f x) / (n : ℝ) ≤ ((⌊(n : ℝ) * f x⌋₊ : ℝ) + 1) / (n : ℝ) :=
      div_le_div_of_nonneg_right hlt.le hnR.le
    rw [mul_div_cancel_left₀ _ hnR.ne', add_div] at hdiv
    exact hdiv

private lemma finInt_add (μ : FinAddProbMeasure X) {f g : X → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    finInt μ (fun x => f x + g x) = finInt μ f + finInt μ g := by
  classical
  have hbf : BddAbove (LowerSums μ f) := ⟨1, lowerSums_bddAbove μ hf1⟩
  have hbg : BddAbove (LowerSums μ g) := ⟨1, lowerSums_bddAbove μ hg1⟩
  have hbfg : BddAbove (LowerSums μ (fun x => f x + g x)) :=
    ⟨2, lowerSums_bddAbove μ (fun x => by linarith [hf1 x, hg1 x])⟩
  have hnef : (LowerSums μ f).Nonempty := ⟨0, mem_lowerSums_const μ hf0⟩
  have hneg : (LowerSums μ g).Nonempty := ⟨0, mem_lowerSums_const μ hg0⟩
  have hnefg : (LowerSums μ (fun x => f x + g x)).Nonempty :=
    ⟨0, mem_lowerSums_const μ (fun x => by linarith [hf0 x, hg0 x])⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add ?_
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
      rw [hn0, Nat.cast_zero] at hn
      have : (0 : ℝ) < 2 / ε := div_pos (by norm_num) hε
      linarith
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have h2n : 2 / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hnR]
      have h1 := (div_lt_iff₀ hε).mp hn
      linarith
    obtain ⟨S₁, φ₁, hS₁, hφ₁_le, hφ₁_up⟩ := exists_simple_approx hf0 hf1 hn_pos
    obtain ⟨S₂, φ₂, hS₂, hφ₂_le, hφ₂_up⟩ := exists_simple_approx hg0 hg1 hn_pos
    have hI₁ : simpleInt μ S₁ φ₁ ≤ finInt μ f :=
      le_csSup hbf ⟨S₁, φ₁, hS₁, hφ₁_le, rfl⟩
    have hI₂ : simpleInt μ S₂ φ₂ ≤ finInt μ g :=
      le_csSup hbg ⟨S₂, φ₂, hS₂, hφ₂_le, rfl⟩
    let U₁₂ : Finset ℝ := (S₁ ×ˢ S₂).image (fun p => p.1 + p.2)
    let c : ℝ := 2 / (n : ℝ)
    let U : Finset ℝ := (U₁₂ ×ˢ {c}).image (fun p => p.1 + p.2)
    have hU₁₂_mem : ∀ p ∈ S₁ ×ˢ S₂, p.1 + p.2 ∈ U₁₂ :=
      fun p hp => Finset.mem_image_of_mem _ hp
    have hU_mem : ∀ p ∈ U₁₂ ×ˢ {c}, p.1 + p.2 ∈ U :=
      fun p hp => Finset.mem_image_of_mem _ hp
    have hsum₁₂ : ∀ x, φ₁ x + φ₂ x ∈ U₁₂ :=
      fun x => hU₁₂_mem (φ₁ x, φ₂ x) (Finset.mem_product.mpr ⟨hS₁ x, hS₂ x⟩)
    have hsumU : ∀ x, (φ₁ x + φ₂ x) + c ∈ U :=
      fun x => hU_mem (φ₁ x + φ₂ x, c)
        (Finset.mem_product.mpr ⟨hsum₁₂ x, Finset.mem_singleton_self c⟩)
    refine csSup_le hnefg ?_
    rintro r ⟨T, θ, hT, hθ_le, rfl⟩
    have hθ_bound : ∀ x, θ x ≤ (φ₁ x + φ₂ x) + c := by
      intro x
      have h1 := hθ_le x
      have h2 := hφ₁_up x
      have h3 := hφ₂_up x
      have hc : c = 1 / (n : ℝ) + 1 / (n : ℝ) := by
        dsimp [c]
        ring
      linarith
    calc simpleInt μ T θ
        ≤ simpleInt μ U (fun x => (φ₁ x + φ₂ x) + c) :=
          simpleInt_mono μ T U θ (fun x => (φ₁ x + φ₂ x) + c) hT hsumU hθ_bound
      _ = simpleInt μ U₁₂ (fun x => φ₁ x + φ₂ x) + simpleInt μ {c} (fun _ => c) :=
          simpleInt_add μ U₁₂ {c} U (fun x => φ₁ x + φ₂ x) (fun _ => c)
            hsum₁₂ (fun _ => Finset.mem_singleton_self c) hU_mem
      _ = (simpleInt μ S₁ φ₁ + simpleInt μ S₂ φ₂) + c := by
          rw [simpleInt_add μ S₁ S₂ U₁₂ φ₁ φ₂ hS₁ hS₂ hU₁₂_mem, simpleInt_const]
      _ ≤ finInt μ f + finInt μ g + ε := by linarith
  · have hstep : finInt μ f ≤ finInt μ (fun x => f x + g x) - finInt μ g := by
      refine csSup_le hnef ?_
      rintro r₁ ⟨S₁, φ₁, hS₁, hφ₁, rfl⟩
      have hstep2 : finInt μ g ≤ finInt μ (fun x => f x + g x) - simpleInt μ S₁ φ₁ := by
        refine csSup_le hneg ?_
        rintro r₂ ⟨S₂, φ₂, hS₂, hφ₂, rfl⟩
        let U : Finset ℝ := (S₁ ×ˢ S₂).image (fun p => p.1 + p.2)
        have hU_mem : ∀ p ∈ S₁ ×ˢ S₂, p.1 + p.2 ∈ U :=
          fun p hp => Finset.mem_image_of_mem _ hp
        have hmem : simpleInt μ S₁ φ₁ + simpleInt μ S₂ φ₂ ∈
            LowerSums μ (fun x => f x + g x) := by
          refine ⟨U, fun x => φ₁ x + φ₂ x, ?_, ?_, ?_⟩
          · intro x
            exact hU_mem (φ₁ x, φ₂ x) (Finset.mem_product.mpr ⟨hS₁ x, hS₂ x⟩)
          · intro x
            linarith [hφ₁ x, hφ₂ x]
          · exact (simpleInt_add μ S₁ S₂ U φ₁ φ₂ hS₁ hS₂ hU_mem).symm
        have hle : simpleInt μ S₁ φ₁ + simpleInt μ S₂ φ₂ ≤ finInt μ (fun x => f x + g x) :=
          le_csSup hbfg hmem
        linarith
      linarith
    linarith

private lemma finInt_indicator_ne_one {G : Type*} [One G] (μ : FinAddProbMeasure G)
    (h1 : μ.toFun {1} = 0) {f : G → ℝ}
    (hf1_eq : f 1 = 0) (hfne : ∀ g, g ≠ 1 → f g = 1) :
    finInt μ f = 1 := by
  classical
  have hf0 : ∀ g, 0 ≤ f g := by
    intro g
    by_cases hg : g = 1
    · rw [hg, hf1_eq]
    · rw [hfne g hg]; norm_num
  have hf1 : ∀ g, f g ≤ 1 := by
    intro g
    by_cases hg : g = 1
    · rw [hg, hf1_eq]; norm_num
    · rw [hfne g hg]
  apply le_antisymm
  · exact finInt_le_const μ hf0 hf1
  · refine le_csSup ⟨1, lowerSums_bddAbove μ hf1⟩ ?_
    refine ⟨({0, 1} : Finset ℝ), f, ?_, fun _ => le_rfl, ?_⟩
    · intro g
      by_cases hg : g = 1
      · rw [hg, hf1_eq]; simp
      · rw [hfne g hg]; simp
    · unfold simpleInt
      have h01 : (0 : ℝ) ≠ 1 := by norm_num
      rw [Finset.sum_pair h01, zero_mul, zero_add, one_mul]
      have hset : {g : G | f g = 1} = ({1} : Set G)ᶜ := by
        ext g
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
        by_cases hg : g = 1
        · simp [hg, hf1_eq]
        · simp [hg, hfne g hg]
      rw [hset, compl_eq μ {1}, h1, sub_zero]

end SimpleIntegral

section SubgroupAmenable

private def rightCosetSetoid {K : Type*} [Group K] (L : Subgroup K) : Setoid K where
  r x y := x * y⁻¹ ∈ L
  iseqv := {
    refl := fun x => by simp
    symm := fun {x y} h => by
      have hinv := L.inv_mem h
      simpa [mul_inv_rev] using hinv
    trans := fun {x y z} hxy hyz => by
      have hmul := L.mul_mem hxy hyz
      simpa [mul_assoc] using hmul
  }

private lemma isAmenable_subgroup {K : Type*} [Group K] (L : Subgroup K)
    (hK : IsAmenable K) : IsAmenable L := by
  rcases hK with ⟨m, hm⟩
  let S := rightCosetSetoid L
  let rep : K → K := fun k => @Quotient.out K S (Quotient.mk S k)
  have hrep_mem : ∀ k : K, k * (rep k)⁻¹ ∈ L := fun k =>
    Quotient.exact (@Quotient.out_eq K S (Quotient.mk S k)).symm
  have hrep_mul : ∀ (l : L) (k : K), rep ((l : K) * k) = rep k := by
    intro l k
    dsimp [rep]
    congr 1
    apply Quotient.sound
    show ((l : K) * k) * k⁻¹ ∈ L
    simp [mul_assoc, l.property]
  let π : K → L := fun k => ⟨k * (rep k)⁻¹, hrep_mem k⟩
  have hπ_mul : ∀ (l : L) (k : K), π ((l : K) * k) = l * π k := by
    intro l k
    apply Subtype.ext
    change ((l : K) * k) * (rep ((l : K) * k))⁻¹ = (l : K) * (k * (rep k)⁻¹)
    rw [hrep_mul l k, mul_assoc]
  refine ⟨{
    toFun := fun A => m.toFun (π ⁻¹' A)
    nonneg := fun A => m.nonneg _
    empty := by simp [m.empty]
    univ := by simp [m.univ]
    additive := fun A B hAB => by
      rw [Set.preimage_union, m.additive _ _ (hAB.preimage π)]
  }, ?_⟩
  intro l A
  change m.toFun (π ⁻¹' ((fun x => l * x) '' A)) = m.toFun (π ⁻¹' A)
  have hpre : π ⁻¹' ((fun x => l * x) '' A) = (fun k => (l : K) * k) '' (π ⁻¹' A) := by
    ext k
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨a, ha, hka⟩
      refine ⟨(l : K)⁻¹ * k, ?_, by simp⟩
      have h1 : π ((l⁻¹ : L) * k) = l⁻¹ * π k := hπ_mul l⁻¹ k
      change π ((l : K)⁻¹ * k) ∈ A
      have h2 : ((l⁻¹ : L) : K) = (l : K)⁻¹ := rfl
      rw [← h2, h1, ← hka]
      simpa using ha
    · rintro ⟨k', hk', rfl⟩
      exact ⟨π k', hk', (hπ_mul l k').symm⟩
  rw [hpre, hm (l : K) (π ⁻¹' A)]

private lemma isAmenable_of_injective_hom {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) (hB : IsAmenable B) : IsAmenable A := by
  obtain ⟨m, hm⟩ := isAmenable_subgroup f.range hB
  have hinj : Function.Injective f.rangeRestrict := by
    intro x y hxy
    exact hf (congrArg Subtype.val hxy)
  refine ⟨{
    toFun := fun s => m.toFun (f.rangeRestrict '' s)
    nonneg := fun s => m.nonneg _
    empty := by simp [m.empty]
    univ := by
      rw [Set.image_univ, f.rangeRestrict_surjective.range_eq, m.univ]
    additive := fun s t hst => by
      rw [Set.image_union, m.additive _ _ (Set.disjoint_image_of_injective hinj hst)]
  }, ?_⟩
  intro a s
  change m.toFun (f.rangeRestrict '' ((fun x => a * x) '' s)) = m.toFun (f.rangeRestrict '' s)
  have himg : f.rangeRestrict '' ((fun x => a * x) '' s) =
      (fun y => f.rangeRestrict a * y) '' (f.rangeRestrict '' s) := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨f.rangeRestrict x, ⟨x, hx, rfl⟩, (map_mul f.rangeRestrict a x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨a * x, ⟨x, hx, rfl⟩, map_mul f.rangeRestrict a x⟩
  rw [himg, hm (f.rangeRestrict a) (f.rangeRestrict '' s)]

end SubgroupAmenable

section OrbitLifting

private def conjSetoid {G : Type*} [Group G] (H : Subgroup G) : Setoid G where
  r x y := ∃ h : H, (h : G) * y * (h : G)⁻¹ = x
  iseqv := {
    refl := fun x => ⟨1, by simp⟩
    symm := fun {x y} ⟨h, hh⟩ => ⟨h⁻¹, by
      change (h : G)⁻¹ * x * ((h : G)⁻¹)⁻¹ = y
      rw [← hh]
      group⟩
    trans := fun {x y z} ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ => ⟨h₁ * h₂, by
      change ((h₁ : G) * (h₂ : G)) * z * ((h₁ : G) * (h₂ : G))⁻¹ = x
      rw [mul_inv_rev, ← hh₁, ← hh₂]
      group⟩
  }

private def stabSubgroup {G : Type*} [Group G] (H : Subgroup G) (x : G) : Subgroup H where
  carrier := { u : H | (u : G) * x * (u : G)⁻¹ = x }
  one_mem' := by simp
  mul_mem' := fun {u v} hu hv => by
    change ((u : G) * (v : G)) * x * ((u : G) * (v : G))⁻¹ = x
    calc ((u : G) * (v : G)) * x * ((u : G) * (v : G))⁻¹
        = (u : G) * ((v : G) * x * (v : G)⁻¹) * (u : G)⁻¹ := by group
      _ = (u : G) * x * (u : G)⁻¹ := by rw [hv]
      _ = x := hu
  inv_mem' := fun {u} hu => by
    change (u : G)⁻¹ * x * ((u : G)⁻¹)⁻¹ = x
    calc (u : G)⁻¹ * x * ((u : G)⁻¹)⁻¹
        = (u : G)⁻¹ * ((u : G) * x * (u : G)⁻¹) * (u : G) := by rw [hu, inv_inv]
      _ = x := by group

private lemma stab_isAmenable {G : Type*} [Group G] (H : Subgroup G)
    (hC : ∀ g : G, g ≠ 1 → IsAmenable (Subgroup.centralizer ({g} : Set G)))
    {x : G} (hx : x ≠ 1) : IsAmenable (stabSubgroup H x) := by
  let incl : stabSubgroup H x →* Subgroup.centralizer ({x} : Set G) := {
    toFun := fun u => ⟨(u.1 : G), by
      rw [Subgroup.mem_centralizer_iff]
      intro a ha
      rw [Set.mem_singleton_iff.mp ha]
      have hu : (u.1 : G) * x * (u.1 : G)⁻¹ = x := u.2
      calc x * (u.1 : G) = ((u.1 : G) * x * (u.1 : G)⁻¹) * (u.1 : G) := by rw [hu]
        _ = (u.1 : G) * x := by group⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl
  }
  have hinj : Function.Injective incl := by
    intro u v huv
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : Subgroup.centralizer ({x} : Set G) => (z : G)) huv
  exact isAmenable_of_injective_hom incl hinj (hC x hx)

private theorem main_proof :
    ∀ (G : Type*) [Group G] (H : Subgroup G),
      ¬ IsAmenable H →
      (∀ g : G, g ≠ 1 → IsAmenable (Subgroup.centralizer ({g} : Set G))) →
      ¬ IsInnerAmenable G := by
  classical
  intro G _ H hH hC ⟨μ, hμ1, hμconj⟩
  apply hH
  let S := conjSetoid H
  let rep : G → G := fun g => @Quotient.out G S (Quotient.mk S g)
  have hrep_rel : ∀ g : G, ∃ h : H, (h : G) * rep g * (h : G)⁻¹ = g := fun g =>
    Quotient.exact (@Quotient.out_eq G S (Quotient.mk S g)).symm
  have hrep_ne : ∀ {g : G}, g ≠ 1 → rep g ≠ 1 := by
    intro g hg h1
    rcases hrep_rel g with ⟨h, hh⟩
    rw [h1] at hh
    apply hg
    simpa using hh.symm
  have hrep_conj : ∀ (a : H) (g : G), rep ((a : G) * g * (a : G)⁻¹) = rep g := by
    intro a g
    dsimp [rep]
    congr 1
    apply Quotient.sound
    exact ⟨a, rfl⟩
  let stabMeas : ∀ (t : G), t ≠ 1 → FinAddProbMeasure (stabSubgroup H t) :=
    fun t ht => Classical.choose (stab_isAmenable H hC ht)
  have hstabInv : ∀ (t : G) (ht : t ≠ 1) (w : stabSubgroup H t) (A : Set (stabSubgroup H t)),
      (stabMeas t ht).toFun ((fun u => w * u) '' A) = (stabMeas t ht).toFun A :=
    fun t ht => Classical.choose_spec (stab_isAmenable H hC ht)
  let Fat : ∀ (t : G), t ≠ 1 → H → Set H → ℝ :=
    fun t ht h E => (stabMeas t ht).toFun { u : stabSubgroup H t | h * u.1 ∈ E }
  have hFat_congr_t : ∀ {t₁ t₂ : G} (ht₁ : t₁ ≠ 1) (ht₂ : t₂ ≠ 1) (h : H) (E : Set H),
      t₁ = t₂ → Fat t₁ ht₁ h E = Fat t₂ ht₂ h E := by
    intro t₁ t₂ ht₁ ht₂ h E ht_eq
    subst ht_eq
    rfl
  have hFat_well_def : ∀ (t : G) (ht : t ≠ 1) (h₁ h₂ : H) (E : Set H),
      (h₁ : G) * t * (h₁ : G)⁻¹ = (h₂ : G) * t * (h₂ : G)⁻¹ →
      Fat t ht h₁ E = Fat t ht h₂ E := by
    intro t ht h₁ h₂ E hconj
    have hw_mem : ((h₂⁻¹ * h₁ : H) : G) * t * ((h₂⁻¹ * h₁ : H) : G)⁻¹ = t := by
      change ((h₂ : G)⁻¹ * (h₁ : G)) * t * ((h₂ : G)⁻¹ * (h₁ : G))⁻¹ = t
      calc ((h₂ : G)⁻¹ * (h₁ : G)) * t * ((h₂ : G)⁻¹ * (h₁ : G))⁻¹
          = (h₂ : G)⁻¹ * ((h₁ : G) * t * (h₁ : G)⁻¹) * (h₂ : G) := by group
        _ = (h₂ : G)⁻¹ * ((h₂ : G) * t * (h₂ : G)⁻¹) * (h₂ : G) := by rw [hconj]
        _ = t := by group
    let w : stabSubgroup H t := ⟨h₂⁻¹ * h₁, hw_mem⟩
    have hset : { u : stabSubgroup H t | h₁ * u.1 ∈ E } =
        (fun v : stabSubgroup H t => w⁻¹ * v) '' { v : stabSubgroup H t | h₂ * v.1 ∈ E } := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hu
        refine ⟨w * u, ?_, by simp⟩
        change h₂ * ((h₂⁻¹ * h₁) * u.1) ∈ E
        simpa [mul_assoc] using hu
      · rintro ⟨v, hv, rfl⟩
        change h₁ * ((h₂⁻¹ * h₁)⁻¹ * v.1) ∈ E
        simpa [mul_assoc] using hv
    dsimp [Fat]
    rw [hset, hstabInv t ht w⁻¹]
  let conjWit : G → H := fun g => Classical.choose (hrep_rel g)
  have hconjWit : ∀ g : G, (conjWit g : G) * rep g * (conjWit g : G)⁻¹ = g :=
    fun g => Classical.choose_spec (hrep_rel g)
  let F : Set H → G → ℝ :=
    fun E g => if hg : g ≠ 1 then Fat (rep g) (hrep_ne hg) (conjWit g) E else 0
  have hF_nonneg : ∀ E g, 0 ≤ F E g := by
    intro E g
    dsimp [F]
    by_cases hg : g ≠ 1
    · rw [dif_pos hg]
      exact (stabMeas (rep g) (hrep_ne hg)).nonneg _
    · rw [dif_neg hg]
  have hF_le_one : ∀ E g, F E g ≤ 1 := by
    intro E g
    dsimp [F]
    by_cases hg : g ≠ 1
    · rw [dif_pos hg]
      exact le_one (stabMeas (rep g) (hrep_ne hg)) _
    · rw [dif_neg hg]
      norm_num
  have hF_empty : F ∅ = fun _ => 0 := by
    ext g
    dsimp [F]
    by_cases hg : g ≠ 1
    · rw [dif_pos hg]
      exact (stabMeas (rep g) (hrep_ne hg)).empty
    · rw [dif_neg hg]
  have hF_univ_one : F Set.univ 1 = 0 := by
    simp [F]
  have hF_univ_ne : ∀ g, g ≠ 1 → F Set.univ g = 1 := by
    intro g hg
    dsimp [F]
    rw [dif_pos hg]
    exact (stabMeas (rep g) (hrep_ne hg)).univ
  have hF_add : ∀ {E₁ E₂ : Set H}, Disjoint E₁ E₂ →
      F (E₁ ∪ E₂) = fun g => F E₁ g + F E₂ g := by
    intro E₁ E₂ hdisj
    ext g
    dsimp [F]
    by_cases hg : g ≠ 1
    · rw [dif_pos hg, dif_pos hg, dif_pos hg]
      dsimp [Fat]
      have hset : { u : stabSubgroup H (rep g) | conjWit g * u.1 ∈ E₁ ∪ E₂ } =
          { u : stabSubgroup H (rep g) | conjWit g * u.1 ∈ E₁ } ∪
          { u : stabSubgroup H (rep g) | conjWit g * u.1 ∈ E₂ } := rfl
      have hdisj' : Disjoint
          { u : stabSubgroup H (rep g) | conjWit g * u.1 ∈ E₁ }
          { u : stabSubgroup H (rep g) | conjWit g * u.1 ∈ E₂ } := by
        rw [Set.disjoint_left]
        intro u hu1 hu2
        exact Set.disjoint_left.mp hdisj hu1 hu2
      rw [hset, (stabMeas (rep g) (hrep_ne hg)).additive _ _ hdisj']
    · rw [dif_neg hg, dif_neg hg, dif_neg hg, add_zero]
  have hF_equiv : ∀ (a : H) (E : Set H) (g : G),
      F ((fun x => a * x) '' E) ((a : G) * g * (a : G)⁻¹) = F E g := by
    intro a E g
    by_cases hg : g = 1
    · subst hg
      have h1 : (a : G) * 1 * (a : G)⁻¹ = 1 := by group
      rw [h1]
      simp [F]
    · have hg' : (a : G) * g * (a : G)⁻¹ ≠ 1 := by
        intro h0
        apply hg
        calc g = (a : G)⁻¹ * ((a : G) * g * (a : G)⁻¹) * (a : G) := by group
          _ = (a : G)⁻¹ * 1 * (a : G) := by rw [h0]
          _ = 1 := by group
      dsimp [F]
      rw [dif_pos hg', dif_pos hg]
      have hreq : rep ((a : G) * g * (a : G)⁻¹) = rep g := hrep_conj a g
      rw [hFat_congr_t (hrep_ne hg') (hrep_ne hg) (conjWit ((a : G) * g * (a : G)⁻¹)) _ hreq]
      have hconj_eq :
          (conjWit ((a : G) * g * (a : G)⁻¹) : G) * rep g *
            (conjWit ((a : G) * g * (a : G)⁻¹) : G)⁻¹ =
          ((a * conjWit g : H) : G) * rep g * ((a * conjWit g : H) : G)⁻¹ := by
        have h1 := hconjWit ((a : G) * g * (a : G)⁻¹)
        rw [hreq] at h1
        rw [h1]
        have h2 := hconjWit g
        change (a : G) * g * (a : G)⁻¹ =
          ((a : G) * (conjWit g : G)) * rep g * ((a : G) * (conjWit g : G))⁻¹
        calc (a : G) * g * (a : G)⁻¹
            = (a : G) * ((conjWit g : G) * rep g * (conjWit g : G)⁻¹) * (a : G)⁻¹ := by
                rw [h2]
          _ = ((a : G) * (conjWit g : G)) * rep g * ((a : G) * (conjWit g : G))⁻¹ := by
                group
      rw [hFat_well_def (rep g) (hrep_ne hg) _ (a * conjWit g) _ hconj_eq]
      dsimp [Fat]
      congr 1
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨x, hx, hax⟩
        have hEq : x = conjWit g * u.1 := mul_left_cancel (a := a) (by rw [hax, mul_assoc])
        exact hEq ▸ hx
      · intro hu
        exact ⟨conjWit g * u.1, hu, by simp [mul_assoc]⟩
  refine ⟨{
    toFun := fun E => finInt μ (F E)
    nonneg := fun E => finInt_nonneg μ (hF_nonneg E) (hF_le_one E)
    empty := by rw [hF_empty, finInt_zero]
    univ := finInt_indicator_ne_one μ hμ1 hF_univ_one hF_univ_ne
    additive := fun E₁ E₂ hdisj => by
      rw [hF_add hdisj, finInt_add μ (hF_nonneg E₁) (hF_le_one E₁) (hF_nonneg E₂) (hF_le_one E₂)]
  }, ?_⟩
  intro a E
  change finInt μ (F ((fun x => a * x) '' E)) = finInt μ (F E)
  let e : G ≃ G := {
    toFun := fun g => (a : G) * g * (a : G)⁻¹
    invFun := fun g => (a : G)⁻¹ * g * (a : G)
    left_inv := fun g => by group
    right_inv := fun g => by group
  }
  have he : ∀ s : Set G, μ.toFun (e ⁻¹' s) = μ.toFun s := by
    intro s
    have hpre : e ⁻¹' s = (fun x => (a : G)⁻¹ * x * ((a : G)⁻¹)⁻¹) '' s := by
      ext g
      simp only [Set.mem_preimage, Set.mem_image, e, Equiv.coe_fn_mk, inv_inv]
      constructor
      · intro hg
        exact ⟨(a : G) * g * (a : G)⁻¹, hg, by group⟩
      · rintro ⟨x, hx, rfl⟩
        convert hx using 1
        group
    rw [hpre, hμconj (a : G)⁻¹ s]
  have hcomp : F E = F ((fun x => a * x) '' E) ∘ e := by
    ext g
    exact (hF_equiv a E g).symm
  rw [hcomp, finInt_comp μ (F ((fun x => a * x) '' E)) e he]

end OrbitLifting

end OMA.Proof_mo_251692

theorem OMA.solution : type_of% @OMA.S_mo_251692.main :=
  OMA.Proof_mo_251692.main_proof
