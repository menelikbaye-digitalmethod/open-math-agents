import OMAStatements.S_aist_arithmetic_kakeya_conjecture

-- Reduction aist-arithmetic-kakeya-conjecture.R1 of Arithmetic Kakeya conjecture (Katz-Tao)
-- Credit: @IvanWest33
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_aist_arithmetic_kakeya_conjecture_R1

open scoped BigOperators

/-! ### Part 1: Finite Shannon entropy calculus, submodularity, and conditional gluing -/

private lemma fiber_sum_nonneg {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (f : Ω → α) (z : α) :
    0 ≤ ∑ i ∈ Finset.univ.filter (fun i => f i = z), w i :=
  Finset.sum_nonneg fun i _ => hw i

private lemma sum_fiber_eq_of_superset {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (w : Ω → ℝ) (f : Ω → α) (S : Finset α) (hS : ∀ i : Ω, w i ≠ 0 → f i ∈ S) :
    (∑ z ∈ S, ∑ i ∈ Finset.univ.filter (fun i => f i = z), w i) = ∑ i : Ω, w i := by
  calc
    (∑ z ∈ S, ∑ i ∈ Finset.univ.filter (fun i => f i = z), w i)
        = ∑ z ∈ S, ∑ i : Ω, if f i = z then w i else 0 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_filter]
    _ = ∑ i : Ω, ∑ z ∈ S, if f i = z then w i else 0 := Finset.sum_comm
    _ = ∑ i : Ω, w i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hwi : w i = 0
          · simp [hwi]
          · have hi : f i ∈ S := hS i hwi
            simp [hi]

private lemma fiber_sum_le_total {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (f : Ω → α) (z : α) :
    (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i) ≤ ∑ i : Ω, w i :=
  Finset.sum_le_univ_sum_of_nonneg hw

private lemma finEntropy_eq_of_superset {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (w : Ω → ℝ) (f : Ω → α) (S : Finset α) (hS : ∀ i : Ω, w i ≠ 0 → f i ∈ S) :
    (-∑ z ∈ Finset.univ.image f,
        (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i)) =
    -∑ z ∈ S,
        (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i) := by
  congr 1
  have h1 :
      (∑ z ∈ Finset.univ.image f,
          (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i)) =
      ∑ z ∈ Finset.univ.image f ∪ S,
          (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i) := by
    refine Finset.sum_subset Finset.subset_union_left ?_
    intro z _ hz
    have hzero : (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      exfalso
      exact hz (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩)
    simp [hzero]
  have h2 :
      (∑ z ∈ S,
          (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i)) =
      ∑ z ∈ Finset.univ.image f ∪ S,
          (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i) := by
    refine Finset.sum_subset Finset.subset_union_right ?_
    intro z _ hz
    have hzero : (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      by_contra hwi
      exact hz ((Finset.mem_filter.mp hi).2 ▸ hS i hwi)
    simp [hzero]
  rw [h1, h2]

private lemma entropy_eq_fin {n : ℕ} [DecidableEq ℝ] (w output : Fin n → ℝ) :
    OMA.S_aist_arithmetic_kakeya_conjecture.entropy w output =
    -∑ z ∈ Finset.univ.image output,
      (∑ i ∈ Finset.univ.filter (fun i => output i = z), w i) *
        Real.log (∑ i ∈ Finset.univ.filter (fun i => output i = z), w i) := by
  unfold OMA.S_aist_arithmetic_kakeya_conjecture.entropy
  congr 1
  refine Finset.sum_congr (by ext z; simp) fun z _ => ?_
  have hfilt :
      @Finset.filter (Fin n) (fun i => output i = z)
        (fun i => Classical.propDecidable (output i = z)) Finset.univ =
      Finset.univ.filter (fun i => output i = z) := by
    ext i
    simp
  simp [hfilt]

private lemma finEntropy_nonneg {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i : Ω, w i) = 1) (f : Ω → α) :
    0 ≤ -∑ z ∈ Finset.univ.image f,
      (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i) *
        Real.log (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i) := by
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun z _ => ?_
  set m := ∑ i ∈ Finset.univ.filter (fun i => f i = z), w i
  have hm0 : 0 ≤ m := fiber_sum_nonneg w hw f z
  have hm1 : m ≤ 1 := hsum ▸ fiber_sum_le_total w hw f z
  rcases hm0.eq_or_lt with hm0' | hmpos
  · simp [← hm0']
  · exact mul_nonpos_of_nonneg_of_nonpos hmpos.le (Real.log_nonpos hmpos.le hm1)

private lemma finEntropy_congr_on_supp {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (w : Ω → ℝ) (f₁ f₂ : Ω → α) (h : ∀ i : Ω, w i ≠ 0 → f₁ i = f₂ i) :
    (-∑ z ∈ Finset.univ.image f₁,
        (∑ i ∈ Finset.univ.filter (fun i => f₁ i = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => f₁ i = z), w i)) =
    -∑ z ∈ Finset.univ.image f₂,
        (∑ i ∈ Finset.univ.filter (fun i => f₂ i = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => f₂ i = z), w i) := by
  set S := Finset.univ.image f₁ ∪ Finset.univ.image f₂
  rw [finEntropy_eq_of_superset w f₁ S (fun i _ => Finset.mem_union_left _ (Finset.mem_image_of_mem f₁ (Finset.mem_univ i)))]
  rw [finEntropy_eq_of_superset w f₂ S (fun i _ => Finset.mem_union_right _ (Finset.mem_image_of_mem f₂ (Finset.mem_univ i)))]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  have hf :
      (∑ i ∈ Finset.univ.filter (fun i => f₁ i = z), w i) =
        ∑ i ∈ Finset.univ.filter (fun i => f₂ i = z), w i := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hwi : w i = 0
    · simp [hwi]
    · simp [h i hwi]
  rw [hf]

private lemma sum_mul_log_le_mul_log_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i * Real.log (a i)) ≤ (∑ i ∈ s, a i) * Real.log (∑ i ∈ s, a i) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rcases (ha i hi).eq_or_lt with h0 | hpos
  · simp [← h0]
  · refine mul_le_mul_of_nonneg_left ?_ hpos.le
    exact Real.log_le_log hpos (Finset.single_le_sum ha hi)

private lemma finEntropy_comp_le {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (f : Ω → α) (g : α → β) :
    (-∑ b ∈ Finset.univ.image (g ∘ f),
        (∑ i ∈ Finset.univ.filter (fun i => g (f i) = b), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => g (f i) = b), w i)) ≤
    -∑ a ∈ Finset.univ.image f,
        (∑ i ∈ Finset.univ.filter (fun i => f i = a), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => f i = a), w i) := by
  rw [neg_le_neg_iff]
  have himg : Finset.univ.image (g ∘ f) = (Finset.univ.image f).image g := by
    ext b
    simp [Function.comp]
  rw [himg]
  have hpart :
      (∑ a ∈ Finset.univ.image f,
          (∑ i ∈ Finset.univ.filter (fun i => f i = a), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => f i = a), w i)) =
      ∑ b ∈ (Finset.univ.image f).image g,
        ∑ a ∈ (Finset.univ.image f).filter (fun a => g a = b),
          (∑ i ∈ Finset.univ.filter (fun i => f i = a), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => f i = a), w i) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem g ha) _
  rw [hpart]
  refine Finset.sum_le_sum fun b _ => ?_
  have hmass :
      (∑ a ∈ (Finset.univ.image f).filter (fun a => g a = b),
          ∑ i ∈ Finset.univ.filter (fun i => f i = a), w i) =
      ∑ i ∈ Finset.univ.filter (fun i => g (f i) = b), w i := by
    calc
      (∑ a ∈ (Finset.univ.image f).filter (fun a => g a = b),
          ∑ i ∈ Finset.univ.filter (fun i => f i = a), w i)
          = ∑ a ∈ (Finset.univ.image f).filter (fun a => g a = b),
              ∑ i : Ω, if f i = a then w i else 0 := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_filter]
      _ = ∑ i : Ω, ∑ a ∈ (Finset.univ.image f).filter (fun a => g a = b),
              if f i = a then w i else 0 := Finset.sum_comm
      _ = ∑ i : Ω, if g (f i) = b then w i else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hgf : g (f i) = b
            · have hmem : f i ∈ (Finset.univ.image f).filter (fun a => g a = b) :=
                Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ i), hgf⟩
              simp [hgf, hmem]
            · simp only [hgf, ↓reduceIte]
              refine Finset.sum_eq_zero fun a ha => ?_
              split_ifs with hfa
              · exact absurd (hfa ▸ (Finset.mem_filter.mp ha).2) hgf
              · rfl
      _ = ∑ i ∈ Finset.univ.filter (fun i => g (f i) = b), w i := by
            rw [Finset.sum_filter]
  rw [← hmass]
  exact sum_mul_log_le_mul_log_sum _ _ fun a _ => fiber_sum_nonneg w hw f a

private lemma finEntropy_eq_of_ker_eq {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (w : Ω → ℝ) (f : Ω → α) (g : Ω → β) (hker : ∀ i j : Ω, f i = f j ↔ g i = g j) :
    (-∑ a ∈ Finset.univ.image f,
        (∑ i ∈ Finset.univ.filter (fun i => f i = a), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => f i = a), w i)) =
    -∑ b ∈ Finset.univ.image g,
        (∑ i ∈ Finset.univ.filter (fun i => g i = b), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => g i = b), w i) := by
  congr 1
  refine Finset.sum_bij (fun a ha => g (Classical.choose (Finset.mem_image.mp ha))) ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_image_of_mem g (Finset.mem_univ _)
  · intro a₁ ha₁ a₂ ha₂ heq
    have h₁ := (Classical.choose_spec (Finset.mem_image.mp ha₁)).2
    have h₂ := (Classical.choose_spec (Finset.mem_image.mp ha₂)).2
    rw [← h₁, ← h₂]
    exact (hker _ _).mpr heq
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
    refine ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i), ?_⟩
    have hspec := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem f (Finset.mem_univ i)))).2
    exact (hker _ _).mp hspec
  · intro a ha
    set i₀ : Ω := Classical.choose (Finset.mem_image.mp ha)
    have hspec : f i₀ = a := (Classical.choose_spec (Finset.mem_image.mp ha)).2
    have hfilt :
        Finset.univ.filter (fun i => f i = a) =
          Finset.univ.filter (fun i => g i = g i₀) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hspec]
      exact hker i i₀
    rw [hfilt]

private lemma finEntropy_eq_of_same_masses {Ω₁ Ω₂ α : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [DecidableEq α]
    (w₁ : Ω₁ → ℝ) (w₂ : Ω₂ → ℝ) (f₁ : Ω₁ → α) (f₂ : Ω₂ → α)
    (hmass : ∀ z : α,
      (∑ i ∈ Finset.univ.filter (fun i => f₁ i = z), w₁ i) =
        ∑ j ∈ Finset.univ.filter (fun j => f₂ j = z), w₂ j) :
    (-∑ z ∈ Finset.univ.image f₁,
        (∑ i ∈ Finset.univ.filter (fun i => f₁ i = z), w₁ i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => f₁ i = z), w₁ i)) =
    -∑ z ∈ Finset.univ.image f₂,
        (∑ j ∈ Finset.univ.filter (fun j => f₂ j = z), w₂ j) *
          Real.log (∑ j ∈ Finset.univ.filter (fun j => f₂ j = z), w₂ j) := by
  set S := Finset.univ.image f₁ ∪ Finset.univ.image f₂
  rw [finEntropy_eq_of_superset w₁ f₁ S (fun i _ => Finset.mem_union_left _ (Finset.mem_image_of_mem f₁ (Finset.mem_univ i)))]
  rw [finEntropy_eq_of_superset w₂ f₂ S (fun j _ => Finset.mem_union_right _ (Finset.mem_image_of_mem f₂ (Finset.mem_univ j)))]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hmass z]

private lemma finEntropy_submodular {Ω α β γ : Type*}
    [Fintype Ω] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i : Ω, w i) = 1)
    (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    (-∑ z ∈ Finset.univ.image (fun i => (A i, B i, C i)),
        (∑ i ∈ Finset.univ.filter (fun i => (A i, B i, C i) = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => (A i, B i, C i) = z), w i)) +
    (-∑ c ∈ Finset.univ.image C,
        (∑ i ∈ Finset.univ.filter (fun i => C i = c), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => C i = c), w i)) ≤
    (-∑ z ∈ Finset.univ.image (fun i => (A i, C i)),
        (∑ i ∈ Finset.univ.filter (fun i => (A i, C i) = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => (A i, C i) = z), w i)) +
    (-∑ z ∈ Finset.univ.image (fun i => (B i, C i)),
        (∑ i ∈ Finset.univ.filter (fun i => (B i, C i) = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => (B i, C i) = z), w i)) := by
  set SA := Finset.univ.image A
  set SB := Finset.univ.image B
  set SC := Finset.univ.image C
  have hABC_sup : ∀ i : Ω, w i ≠ 0 → (A i, B i, C i) ∈ SA ×ˢ (SB ×ˢ SC) := fun i _ =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem A (Finset.mem_univ i),
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem B (Finset.mem_univ i),
        Finset.mem_image_of_mem C (Finset.mem_univ i)⟩⟩
  have hAC_sup : ∀ i : Ω, w i ≠ 0 → (A i, C i) ∈ SA ×ˢ SC := fun i _ =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem A (Finset.mem_univ i),
      Finset.mem_image_of_mem C (Finset.mem_univ i)⟩
  have hBC_sup : ∀ i : Ω, w i ≠ 0 → (B i, C i) ∈ SB ×ˢ SC := fun i _ =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem B (Finset.mem_univ i),
      Finset.mem_image_of_mem C (Finset.mem_univ i)⟩
  rw [finEntropy_eq_of_superset w (fun i => (A i, B i, C i)) (SA ×ˢ (SB ×ˢ SC)) hABC_sup,
      finEntropy_eq_of_superset w (fun i => (A i, C i)) (SA ×ˢ SC) hAC_sup,
      finEntropy_eq_of_superset w (fun i => (B i, C i)) (SB ×ˢ SC) hBC_sup]
  let pABC : α → β → γ → ℝ := fun a b c =>
    ∑ i ∈ Finset.univ.filter (fun i => (A i, B i, C i) = (a, b, c)), w i
  let pAC : α → γ → ℝ := fun a c =>
    ∑ i ∈ Finset.univ.filter (fun i => (A i, C i) = (a, c)), w i
  let pBC : β → γ → ℝ := fun b c =>
    ∑ i ∈ Finset.univ.filter (fun i => (B i, C i) = (b, c)), w i
  let pC : γ → ℝ := fun c =>
    ∑ i ∈ Finset.univ.filter (fun i => C i = c), w i
  have hpABC_nn : ∀ a b c, 0 ≤ pABC a b c := fun a b c =>
    fiber_sum_nonneg w hw (fun i => (A i, B i, C i)) (a, b, c)
  have hpAC_nn : ∀ a c, 0 ≤ pAC a c := fun a c =>
    fiber_sum_nonneg w hw (fun i => (A i, C i)) (a, c)
  have hpBC_nn : ∀ b c, 0 ≤ pBC b c := fun b c =>
    fiber_sum_nonneg w hw (fun i => (B i, C i)) (b, c)
  have hpC_nn : ∀ c, 0 ≤ pC c := fun c => fiber_sum_nonneg w hw C c
  have hsum_b : ∀ a c, (∑ b ∈ SB, pABC a b c) = pAC a c := by
    intro a c
    calc
      (∑ b ∈ SB, pABC a b c)
          = ∑ b ∈ SB, ∑ i : Ω, if (A i, B i, C i) = (a, b, c) then w i else 0 := by
              refine Finset.sum_congr rfl fun b _ => ?_
              exact Finset.sum_filter _ _
      _ = ∑ i : Ω, ∑ b ∈ SB, if (A i, B i, C i) = (a, b, c) then w i else 0 := Finset.sum_comm
      _ = ∑ i : Ω, if (A i, C i) = (a, c) then w i else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hac : (A i, C i) = (a, c)
            · rcases Prod.mk.inj hac with ⟨hAi, hCi⟩
              have hBi : B i ∈ SB := Finset.mem_image_of_mem B (Finset.mem_univ i)
              simp [hAi, hCi, hBi]
            · simp only [hac, ↓reduceIte]
              refine Finset.sum_eq_zero fun b _ => ?_
              split_ifs with h
              · rcases Prod.mk.inj h with ⟨hAi, hbc⟩
                rcases Prod.mk.inj hbc with ⟨_, hCi⟩
                exact absurd (Prod.ext hAi hCi) hac
              · rfl
      _ = pAC a c := (Finset.sum_filter _ _).symm
  have hsum_a : ∀ b c, (∑ a ∈ SA, pABC a b c) = pBC b c := by
    intro b c
    calc
      (∑ a ∈ SA, pABC a b c)
          = ∑ a ∈ SA, ∑ i : Ω, if (A i, B i, C i) = (a, b, c) then w i else 0 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              exact Finset.sum_filter _ _
      _ = ∑ i : Ω, ∑ a ∈ SA, if (A i, B i, C i) = (a, b, c) then w i else 0 := Finset.sum_comm
      _ = ∑ i : Ω, if (B i, C i) = (b, c) then w i else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hbc : (B i, C i) = (b, c)
            · rcases Prod.mk.inj hbc with ⟨hBi, hCi⟩
              have hAi : A i ∈ SA := Finset.mem_image_of_mem A (Finset.mem_univ i)
              simp [hAi, hBi, hCi]
            · simp only [hbc, ↓reduceIte]
              refine Finset.sum_eq_zero fun a _ => ?_
              split_ifs with h
              · rcases Prod.mk.inj h with ⟨_, hbc'⟩
                exact absurd hbc' hbc
              · rfl
      _ = pBC b c := (Finset.sum_filter _ _).symm
  have hsum_ac : ∀ c, (∑ a ∈ SA, pAC a c) = pC c := by
    intro c
    calc
      (∑ a ∈ SA, pAC a c)
          = ∑ a ∈ SA, ∑ i : Ω, if (A i, C i) = (a, c) then w i else 0 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              exact Finset.sum_filter _ _
      _ = ∑ i : Ω, ∑ a ∈ SA, if (A i, C i) = (a, c) then w i else 0 := Finset.sum_comm
      _ = ∑ i : Ω, if C i = c then w i else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hc : C i = c
            · have hAi : A i ∈ SA := Finset.mem_image_of_mem A (Finset.mem_univ i)
              simp [hc, hAi]
            · simp only [hc, ↓reduceIte]
              refine Finset.sum_eq_zero fun a _ => ?_
              split_ifs with h
              · exact absurd (Prod.mk.inj h).2 hc
              · rfl
      _ = pC c := (Finset.sum_filter _ _).symm
  have hsum_bc : ∀ c, (∑ b ∈ SB, pBC b c) = pC c := by
    intro c
    calc
      (∑ b ∈ SB, pBC b c)
          = ∑ b ∈ SB, ∑ i : Ω, if (B i, C i) = (b, c) then w i else 0 := by
              refine Finset.sum_congr rfl fun b _ => ?_
              exact Finset.sum_filter _ _
      _ = ∑ i : Ω, ∑ b ∈ SB, if (B i, C i) = (b, c) then w i else 0 := Finset.sum_comm
      _ = ∑ i : Ω, if C i = c then w i else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hc : C i = c
            · have hBi : B i ∈ SB := Finset.mem_image_of_mem B (Finset.mem_univ i)
              simp [hc, hBi]
            · simp only [hc, ↓reduceIte]
              refine Finset.sum_eq_zero fun b _ => ?_
              split_ifs with h
              · exact absurd (Prod.mk.inj h).2 hc
              · rfl
      _ = pC c := (Finset.sum_filter _ _).symm
  have hsum_c : (∑ c ∈ SC, pC c) = 1 := by
    rw [sum_fiber_eq_of_superset w C SC (fun i _ => Finset.mem_image_of_mem C (Finset.mem_univ i)), hsum]
  have hS1 :
      (∑ z ∈ SA ×ˢ (SB ×ˢ SC),
          (∑ i ∈ Finset.univ.filter (fun i => (A i, B i, C i) = z), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => (A i, B i, C i) = z), w i)) =
      ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, pABC a b c * Real.log (pABC a b c) := by
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product]
    calc
      (∑ a ∈ SA, ∑ b ∈ SB, ∑ c ∈ SC, pABC a b c * Real.log (pABC a b c))
          = ∑ a ∈ SA, ∑ c ∈ SC, ∑ b ∈ SB, pABC a b c * Real.log (pABC a b c) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, pABC a b c * Real.log (pABC a b c) := Finset.sum_comm
  have hS2 :
      (∑ z ∈ SA ×ˢ SC,
          (∑ i ∈ Finset.univ.filter (fun i => (A i, C i) = z), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => (A i, C i) = z), w i)) =
      ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, pABC a b c * Real.log (pAC a c) := by
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul, hsum_b a c]
  have hS3 :
      (∑ z ∈ SB ×ˢ SC,
          (∑ i ∈ Finset.univ.filter (fun i => (B i, C i) = z), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => (B i, C i) = z), w i)) =
      ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, pABC a b c * Real.log (pBC b c) := by
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, hsum_a b c]
  have hS4 :
      (∑ c ∈ SC, pC c * Real.log (pC c)) =
      ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, pABC a b c * Real.log (pC c) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    calc
      pC c * Real.log (pC c)
          = (∑ a ∈ SA, pAC a c) * Real.log (pC c) := by rw [hsum_ac c]
      _ = ∑ a ∈ SA, pAC a c * Real.log (pC c) := Finset.sum_mul _ _ _
      _ = ∑ a ∈ SA, (∑ b ∈ SB, pABC a b c) * Real.log (pC c) := by
            refine Finset.sum_congr rfl fun a _ => by rw [hsum_b a c]
      _ = ∑ a ∈ SA, ∑ b ∈ SB, pABC a b c * Real.log (pC c) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
  change -(∑ z ∈ SA ×ˢ (SB ×ˢ SC),
        (∑ i ∈ Finset.univ.filter (fun i => (A i, B i, C i) = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => (A i, B i, C i) = z), w i)) +
      -(∑ c ∈ SC, pC c * Real.log (pC c)) ≤
    -(∑ z ∈ SA ×ˢ SC,
        (∑ i ∈ Finset.univ.filter (fun i => (A i, C i) = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => (A i, C i) = z), w i)) +
      -(∑ z ∈ SB ×ˢ SC,
        (∑ i ∈ Finset.univ.filter (fun i => (B i, C i) = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => (B i, C i) = z), w i))
  rw [hS1, hS2, hS3, hS4]
  suffices hdiff :
      (∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB,
        (pABC a b c * Real.log (pAC a c) + pABC a b c * Real.log (pBC b c) -
          pABC a b c * Real.log (pABC a b c) - pABC a b c * Real.log (pC c))) ≤ 0 by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hdiff
    linarith
  have hterm : ∀ c ∈ SC, ∀ a ∈ SA, ∀ b ∈ SB,
      pABC a b c * Real.log (pAC a c) + pABC a b c * Real.log (pBC b c) -
        pABC a b c * Real.log (pABC a b c) - pABC a b c * Real.log (pC c) ≤
      pAC a c * pBC b c / pC c - pABC a b c := by
    intro c hc a ha b hb
    rcases (hpABC_nn a b c).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp only [zero_mul, sub_zero, add_zero]
      exact div_nonneg (mul_nonneg (hpAC_nn a c) (hpBC_nn b c)) (hpC_nn c)
    · have hpAC_pos : 0 < pAC a c := by
        calc 0 < pABC a b c := hpos
        _ ≤ ∑ b' ∈ SB, pABC a b' c := Finset.single_le_sum (fun b' _ => hpABC_nn a b' c) hb
        _ = pAC a c := hsum_b a c
      have hpBC_pos : 0 < pBC b c := by
        calc 0 < pABC a b c := hpos
        _ ≤ ∑ a' ∈ SA, pABC a' b c := Finset.single_le_sum (fun a' _ => hpABC_nn a' b c) ha
        _ = pBC b c := hsum_a b c
      have hpC_pos : 0 < pC c := by
        calc 0 < pAC a c := hpAC_pos
        _ ≤ ∑ a' ∈ SA, pAC a' c := Finset.single_le_sum (fun a' _ => hpAC_nn a' c) ha
        _ = pC c := hsum_ac c
      have hratio_pos : 0 < (pAC a c * pBC b c) / (pABC a b c * pC c) :=
        div_pos (mul_pos hpAC_pos hpBC_pos) (mul_pos hpos hpC_pos)
      have hlog := Real.log_le_sub_one_of_pos hratio_pos
      have hlog_eq :
          Real.log ((pAC a c * pBC b c) / (pABC a b c * pC c)) =
            Real.log (pAC a c) + Real.log (pBC b c) - Real.log (pABC a b c) - Real.log (pC c) := by
        rw [Real.log_div (mul_pos hpAC_pos hpBC_pos).ne' (mul_pos hpos hpC_pos).ne',
            Real.log_mul hpAC_pos.ne' hpBC_pos.ne',
            Real.log_mul hpos.ne' hpC_pos.ne']
        ring
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hmul_rhs :
          pABC a b c * (pAC a c * pBC b c / (pABC a b c * pC c) - 1) =
            pAC a c * pBC b c / pC c - pABC a b c := by
        field_simp [hpos.ne', hpC_pos.ne']
      linarith
  calc
    (∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB,
        (pABC a b c * Real.log (pAC a c) + pABC a b c * Real.log (pBC b c) -
          pABC a b c * Real.log (pABC a b c) - pABC a b c * Real.log (pC c)))
        ≤ ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, (pAC a c * pBC b c / pC c - pABC a b c) :=
          Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun a ha =>
            Finset.sum_le_sum fun b hb => hterm c hc a ha b hb
    _ = (∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, pAC a c * pBC b c / pC c) -
          ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, pABC a b c := by
          simp only [Finset.sum_sub_distrib]
    _ = (∑ c ∈ SC, pC c * pC c / pC c) - ∑ c ∈ SC, pC c := by
          congr 1
          · refine Finset.sum_congr rfl fun c _ => ?_
            calc
              (∑ a ∈ SA, ∑ b ∈ SB, pAC a c * pBC b c / pC c)
                  = ∑ a ∈ SA, (∑ b ∈ SB, pAC a c * pBC b c) / pC c := by
                      refine Finset.sum_congr rfl fun a _ => (Finset.sum_div _ _ _).symm
              _ = ∑ a ∈ SA, (pAC a c * ∑ b ∈ SB, pBC b c) / pC c := by
                    refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
              _ = ∑ a ∈ SA, (pAC a c * pC c) / pC c := by
                    refine Finset.sum_congr rfl fun a _ => by rw [hsum_bc c]
              _ = (∑ a ∈ SA, pAC a c * pC c) / pC c := (Finset.sum_div _ _ _).symm
              _ = ((∑ a ∈ SA, pAC a c) * pC c) / pC c := by rw [← Finset.sum_mul]
              _ = pC c * pC c / pC c := by rw [hsum_ac c]
          · refine Finset.sum_congr rfl fun c _ => ?_
            simp_rw [hsum_b _ c, hsum_ac c]
    _ = (∑ c ∈ SC, pC c) - ∑ c ∈ SC, pC c := by
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hc0 : pC c = 0
          · simp [hc0]
          · field_simp [hc0]
    _ = 0 := sub_self _

private lemma finEntropy_pair_le {Ω α β : Type*}
    [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i : Ω, w i) = 1)
    (A : Ω → α) (B : Ω → β) :
    (-∑ z ∈ Finset.univ.image (fun i => (A i, B i)),
        (∑ i ∈ Finset.univ.filter (fun i => (A i, B i) = z), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => (A i, B i) = z), w i)) ≤
    (-∑ a ∈ Finset.univ.image A,
        (∑ i ∈ Finset.univ.filter (fun i => A i = a), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => A i = a), w i)) +
    (-∑ b ∈ Finset.univ.image B,
        (∑ i ∈ Finset.univ.filter (fun i => B i = b), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => B i = b), w i)) := by
  have hsub := finEntropy_submodular w hw hsum A B (fun _ : Ω => (0 : Fin 1))
  have hAB :
      (-∑ z ∈ Finset.univ.image (fun i => (A i, B i, (0 : Fin 1))),
          (∑ i ∈ Finset.univ.filter (fun i => (A i, B i, (0 : Fin 1)) = z), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => (A i, B i, (0 : Fin 1)) = z), w i)) =
      -∑ z ∈ Finset.univ.image (fun i => (A i, B i)),
          (∑ i ∈ Finset.univ.filter (fun i => (A i, B i) = z), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => (A i, B i) = z), w i) :=
    finEntropy_eq_of_ker_eq w _ _ (fun i j => by simp)
  have hA :
      (-∑ z ∈ Finset.univ.image (fun i => (A i, (0 : Fin 1))),
          (∑ i ∈ Finset.univ.filter (fun i => (A i, (0 : Fin 1)) = z), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => (A i, (0 : Fin 1)) = z), w i)) =
      -∑ a ∈ Finset.univ.image A,
          (∑ i ∈ Finset.univ.filter (fun i => A i = a), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => A i = a), w i) :=
    finEntropy_eq_of_ker_eq w _ _ (fun i j => by simp)
  have hB :
      (-∑ z ∈ Finset.univ.image (fun i => (B i, (0 : Fin 1))),
          (∑ i ∈ Finset.univ.filter (fun i => (B i, (0 : Fin 1)) = z), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => (B i, (0 : Fin 1)) = z), w i)) =
      -∑ b ∈ Finset.univ.image B,
          (∑ i ∈ Finset.univ.filter (fun i => B i = b), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => B i = b), w i) :=
    finEntropy_eq_of_ker_eq w _ _ (fun i j => by simp)
  have hC :
      (-∑ c ∈ Finset.univ.image (fun _ : Ω => (0 : Fin 1)),
          (∑ i ∈ Finset.univ.filter (fun _ : Ω => (0 : Fin 1) = c), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun _ : Ω => (0 : Fin 1) = c), w i)) = 0 := by
    rw [finEntropy_eq_of_superset w (fun _ : Ω => (0 : Fin 1)) {(0 : Fin 1)} (fun _ _ => by simp)]
    simp [hsum]
  rw [hAB, hA, hB, hC] at hsub
  linarith

/-! ### Conditional gluing / copy lemma -/

private lemma cond_glue_nonneg {Ω₁ Ω₂ γ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [DecidableEq γ]
    (w₁ : Ω₁ → ℝ) (hw₁ : ∀ i, 0 ≤ w₁ i)
    (w₂ : Ω₂ → ℝ) (hw₂ : ∀ j, 0 ≤ w₂ j)
    (Z₁ : Ω₁ → γ) (Z₂ : Ω₂ → γ) (p : Ω₁ × Ω₂) :
    0 ≤ (if Z₁ p.1 = Z₂ p.2 then
      w₁ p.1 * w₂ p.2 / (∑ i ∈ Finset.univ.filter (fun i => Z₁ i = Z₁ p.1), w₁ i)
    else 0) := by
  split_ifs
  · exact div_nonneg (mul_nonneg (hw₁ p.1) (hw₂ p.2)) (fiber_sum_nonneg w₁ hw₁ Z₁ (Z₁ p.1))
  · exact le_rfl

private lemma cond_glue_marginal_fst {Ω₁ Ω₂ γ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [DecidableEq γ]
    (w₁ : Ω₁ → ℝ) (hw₁ : ∀ i, 0 ≤ w₁ i)
    (w₂ : Ω₂ → ℝ) (Z₁ : Ω₁ → γ) (Z₂ : Ω₂ → γ)
    (hmass : ∀ z : γ,
      (∑ i ∈ Finset.univ.filter (fun i => Z₁ i = z), w₁ i) =
        ∑ j ∈ Finset.univ.filter (fun j => Z₂ j = z), w₂ j)
    (i : Ω₁) :
    (∑ j : Ω₂, if Z₁ i = Z₂ j then
        w₁ i * w₂ j / (∑ i' ∈ Finset.univ.filter (fun i' => Z₁ i' = Z₁ i), w₁ i')
      else 0) = w₁ i := by
  set m := ∑ i' ∈ Finset.univ.filter (fun i' => Z₁ i' = Z₁ i), w₁ i'
  have hsum_j :
      (∑ j : Ω₂, if Z₁ i = Z₂ j then w₁ i * w₂ j / m else 0) =
        w₁ i * (∑ j ∈ Finset.univ.filter (fun j => Z₂ j = Z₁ i), w₂ j) / m := by
    have :
        (∑ j : Ω₂, if Z₁ i = Z₂ j then w₁ i * w₂ j / m else 0) =
        ∑ j ∈ Finset.univ.filter (fun j => Z₂ j = Z₁ i), w₁ i * w₂ j / m := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => by simp [eq_comm]
    rw [this, ← Finset.sum_div, ← Finset.mul_sum]
  rw [hsum_j, ← hmass (Z₁ i)]
  by_cases hm0 : m = 0
  · have hwi0 : w₁ i = 0 := by
      have hle : w₁ i ≤ m :=
        Finset.single_le_sum (fun i' _ => hw₁ i') (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
      linarith [hw₁ i]
    simp [hm0, hwi0]
  · exact mul_div_cancel_right₀ (w₁ i) hm0

private lemma cond_glue_marginal_snd {Ω₁ Ω₂ γ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [DecidableEq γ]
    (w₁ : Ω₁ → ℝ) (w₂ : Ω₂ → ℝ) (hw₂ : ∀ j, 0 ≤ w₂ j)
    (Z₁ : Ω₁ → γ) (Z₂ : Ω₂ → γ)
    (hmass : ∀ z : γ,
      (∑ i ∈ Finset.univ.filter (fun i => Z₁ i = z), w₁ i) =
        ∑ j ∈ Finset.univ.filter (fun j => Z₂ j = z), w₂ j)
    (j : Ω₂) :
    (∑ i : Ω₁, if Z₁ i = Z₂ j then
        w₁ i * w₂ j / (∑ i' ∈ Finset.univ.filter (fun i' => Z₁ i' = Z₁ i), w₁ i')
      else 0) = w₂ j := by
  set m := ∑ i' ∈ Finset.univ.filter (fun i' => Z₁ i' = Z₂ j), w₁ i'
  have hsum_i :
      (∑ i : Ω₁, if Z₁ i = Z₂ j then
          w₁ i * w₂ j / (∑ i' ∈ Finset.univ.filter (fun i' => Z₁ i' = Z₁ i), w₁ i')
        else 0) =
      (∑ i ∈ Finset.univ.filter (fun i => Z₁ i = Z₂ j), w₁ i) * w₂ j / m := by
    have :
        (∑ i : Ω₁, if Z₁ i = Z₂ j then
            w₁ i * w₂ j / (∑ i' ∈ Finset.univ.filter (fun i' => Z₁ i' = Z₁ i), w₁ i')
          else 0) =
        ∑ i ∈ Finset.univ.filter (fun i => Z₁ i = Z₂ j), w₁ i * w₂ j / m := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · simp [h, m]
      · rfl
    rw [this, ← Finset.sum_div, ← Finset.sum_mul]
  rw [hsum_i]
  by_cases hm0 : m = 0
  · have hwj0 : w₂ j = 0 := by
      have hm2 : (∑ j' ∈ Finset.univ.filter (fun j' => Z₂ j' = Z₂ j), w₂ j') = 0 := by
        rw [← hmass (Z₂ j)]
        exact hm0
      have hle : w₂ j ≤ ∑ j' ∈ Finset.univ.filter (fun j' => Z₂ j' = Z₂ j), w₂ j' :=
        Finset.single_le_sum (fun j' _ => hw₂ j') (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)
      linarith [hw₂ j]
    simp [hm0, hwj0]
  · change m * w₂ j / m = w₂ j
    field_simp [hm0]

private lemma cond_glue_sum_eq_one {Ω₁ Ω₂ γ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [DecidableEq γ]
    (w₁ : Ω₁ → ℝ) (hw₁ : ∀ i, 0 ≤ w₁ i) (hsum₁ : (∑ i : Ω₁, w₁ i) = 1)
    (w₂ : Ω₂ → ℝ) (Z₁ : Ω₁ → γ) (Z₂ : Ω₂ → γ)
    (hmass : ∀ z : γ,
      (∑ i ∈ Finset.univ.filter (fun i => Z₁ i = z), w₁ i) =
        ∑ j ∈ Finset.univ.filter (fun j => Z₂ j = z), w₂ j) :
    (∑ p : Ω₁ × Ω₂, if Z₁ p.1 = Z₂ p.2 then
        w₁ p.1 * w₂ p.2 / (∑ i ∈ Finset.univ.filter (fun i => Z₁ i = Z₁ p.1), w₁ i)
      else 0) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [cond_glue_marginal_fst w₁ hw₁ w₂ Z₁ Z₂ hmass]
  exact hsum₁

private lemma cond_glue_fiber_fst {Ω₁ Ω₂ α γ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [DecidableEq α] [DecidableEq γ]
    (w₁ : Ω₁ → ℝ) (hw₁ : ∀ i, 0 ≤ w₁ i)
    (w₂ : Ω₂ → ℝ) (Z₁ : Ω₁ → γ) (Z₂ : Ω₂ → γ)
    (hmass : ∀ z : γ,
      (∑ i ∈ Finset.univ.filter (fun i => Z₁ i = z), w₁ i) =
        ∑ j ∈ Finset.univ.filter (fun j => Z₂ j = z), w₂ j)
    (f₁ : Ω₁ → α) (a : α) :
    (∑ p ∈ Finset.univ.filter (fun p : Ω₁ × Ω₂ => f₁ p.1 = a),
      if Z₁ p.1 = Z₂ p.2 then
        w₁ p.1 * w₂ p.2 / (∑ i ∈ Finset.univ.filter (fun i => Z₁ i = Z₁ p.1), w₁ i)
      else 0) =
    ∑ i ∈ Finset.univ.filter (fun i => f₁ i = a), w₁ i := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : f₁ i = a
  · simp [h, cond_glue_marginal_fst w₁ hw₁ w₂ Z₁ Z₂ hmass i]
  · simp [h]

private lemma cond_glue_fiber_snd {Ω₁ Ω₂ β γ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [DecidableEq β] [DecidableEq γ]
    (w₁ : Ω₁ → ℝ) (w₂ : Ω₂ → ℝ) (hw₂ : ∀ j, 0 ≤ w₂ j)
    (Z₁ : Ω₁ → γ) (Z₂ : Ω₂ → γ)
    (hmass : ∀ z : γ,
      (∑ i ∈ Finset.univ.filter (fun i => Z₁ i = z), w₁ i) =
        ∑ j ∈ Finset.univ.filter (fun j => Z₂ j = z), w₂ j)
    (f₂ : Ω₂ → β) (b : β) :
    (∑ p ∈ Finset.univ.filter (fun p : Ω₁ × Ω₂ => f₂ p.2 = b),
      if Z₁ p.1 = Z₂ p.2 then
        w₁ p.1 * w₂ p.2 / (∑ i ∈ Finset.univ.filter (fun i => Z₁ i = Z₁ p.1), w₁ i)
      else 0) =
    ∑ j ∈ Finset.univ.filter (fun j => f₂ j = b), w₂ j := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : f₂ j = b
  · simp [h, cond_glue_marginal_snd w₁ w₂ hw₂ Z₁ Z₂ hmass j]
  · simp [h]

private lemma cond_glue_joint_entropy {Ω₁ Ω₂ α β γ : Type*}
    [Fintype Ω₁] [Fintype Ω₂] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (w₁ : Ω₁ → ℝ) (hw₁ : ∀ i, 0 ≤ w₁ i)
    (w₂ : Ω₂ → ℝ) (hw₂ : ∀ j, 0 ≤ w₂ j)
    (Z₁ : Ω₁ → γ) (Z₂ : Ω₂ → γ)
    (hmass : ∀ z : γ,
      (∑ i ∈ Finset.univ.filter (fun i => Z₁ i = z), w₁ i) =
        ∑ j ∈ Finset.univ.filter (fun j => Z₂ j = z), w₂ j)
    (f₁ : Ω₁ → α) (f₂ : Ω₂ → β) (g₁ : α → γ) (g₂ : β → γ)
    (hf₁ : ∀ i : Ω₁, Z₁ i = g₁ (f₁ i)) (hf₂ : ∀ j : Ω₂, Z₂ j = g₂ (f₂ j)) :
    let W : Ω₁ × Ω₂ → ℝ := fun p =>
      if Z₁ p.1 = Z₂ p.2 then
        w₁ p.1 * w₂ p.2 / (∑ i ∈ Finset.univ.filter (fun i => Z₁ i = Z₁ p.1), w₁ i)
      else 0
    (-∑ z ∈ Finset.univ.image (fun p : Ω₁ × Ω₂ => (f₁ p.1, f₂ p.2)),
        (∑ p ∈ Finset.univ.filter (fun p : Ω₁ × Ω₂ => (f₁ p.1, f₂ p.2) = z), W p) *
          Real.log (∑ p ∈ Finset.univ.filter (fun p : Ω₁ × Ω₂ => (f₁ p.1, f₂ p.2) = z), W p)) =
    (-∑ a ∈ Finset.univ.image f₁,
        (∑ i ∈ Finset.univ.filter (fun i => f₁ i = a), w₁ i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => f₁ i = a), w₁ i)) +
    (-∑ b ∈ Finset.univ.image f₂,
        (∑ j ∈ Finset.univ.filter (fun j => f₂ j = b), w₂ j) *
          Real.log (∑ j ∈ Finset.univ.filter (fun j => f₂ j = b), w₂ j)) -
    (-∑ c ∈ Finset.univ.image Z₁,
        (∑ i ∈ Finset.univ.filter (fun i => Z₁ i = c), w₁ i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => Z₁ i = c), w₁ i)) := by
  intro W
  set SA := Finset.univ.image f₁
  set SB := Finset.univ.image f₂
  set SC := Finset.univ.image Z₁ ∪ Finset.univ.image Z₂
  have hWsup : ∀ p : Ω₁ × Ω₂, W p ≠ 0 → (f₁ p.1, f₂ p.2) ∈ SA ×ˢ SB := fun p _ =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem f₁ (Finset.mem_univ p.1),
      Finset.mem_image_of_mem f₂ (Finset.mem_univ p.2)⟩
  rw [finEntropy_eq_of_superset W (fun p => (f₁ p.1, f₂ p.2)) (SA ×ˢ SB) hWsup,
      finEntropy_eq_of_superset w₁ Z₁ SC
        (fun i _ => Finset.mem_union_left _ (Finset.mem_image_of_mem Z₁ (Finset.mem_univ i)))]
  let p₁ : α → ℝ := fun a => ∑ i ∈ Finset.univ.filter (fun i => f₁ i = a), w₁ i
  let p₂ : β → ℝ := fun b => ∑ j ∈ Finset.univ.filter (fun j => f₂ j = b), w₂ j
  let q : γ → ℝ := fun c => ∑ i ∈ Finset.univ.filter (fun i => Z₁ i = c), w₁ i
  let P : α → β → ℝ := fun a b =>
    ∑ p ∈ Finset.univ.filter (fun p : Ω₁ × Ω₂ => (f₁ p.1, f₂ p.2) = (a, b)), W p
  have hp₁_nn : ∀ a, 0 ≤ p₁ a := fun a => fiber_sum_nonneg w₁ hw₁ f₁ a
  have hp₂_nn : ∀ b, 0 ≤ p₂ b := fun b => fiber_sum_nonneg w₂ hw₂ f₂ b
  have hq_nn : ∀ c, 0 ≤ q c := fun c => fiber_sum_nonneg w₁ hw₁ Z₁ c
  have hP_eq : ∀ a b, P a b = if g₁ a = g₂ b then p₁ a * p₂ b / q (g₁ a) else 0 := by
    intro a b
    dsimp only [P, W]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    by_cases hEq : g₁ a = g₂ b
    · simp only [if_pos hEq]
      calc
        (∑ i : Ω₁, ∑ j : Ω₂, if (f₁ i, f₂ j) = (a, b) then
            if Z₁ i = Z₂ j then w₁ i * w₂ j / q (Z₁ i) else 0 else 0)
            = ∑ i : Ω₁, ∑ j : Ω₂, if f₁ i = a ∧ f₂ j = b then w₁ i * w₂ j / q (g₁ a) else 0 := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                by_cases h : f₁ i = a ∧ f₂ j = b
                · rcases h with ⟨hi, hj⟩
                  have hZ : Z₁ i = Z₂ j := by rw [hf₁, hf₂, hi, hj, hEq]
                  have hZ1 : Z₁ i = g₁ a := by rw [hf₁, hi]
                  simp only [hi, hj, and_self, ↓reduceIte]
                  rw [if_pos hZ, hZ1]
                · have hne : (f₁ i, f₂ j) ≠ (a, b) := fun heq => h (Prod.mk.inj heq)
                  simp [h, hne]
        _ = ∑ i : Ω₁, if f₁ i = a then
              (∑ j : Ω₂, if f₂ j = b then w₁ i * w₂ j / q (g₁ a) else 0) else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hi : f₁ i = a
                · simp [hi]
                · simp [hi]
        _ = ∑ i : Ω₁, if f₁ i = a then w₁ i * p₂ b / q (g₁ a) else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : f₁ i = a
              · simp only [hi, ↓reduceIte]
                have : (∑ j : Ω₂, if f₂ j = b then w₁ i * w₂ j / q (g₁ a) else 0) =
                    ∑ j ∈ Finset.univ.filter (fun j => f₂ j = b), w₁ i * w₂ j / q (g₁ a) :=
                  (Finset.sum_filter _ _).symm
                rw [this, ← Finset.sum_div, ← Finset.mul_sum]
              · simp [hi]
        _ = p₁ a * p₂ b / q (g₁ a) := by
              rw [← Finset.sum_filter, ← Finset.sum_div, ← Finset.sum_mul]
    · simp only [if_neg hEq]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h1 h2
      · rcases Prod.mk.inj h1 with ⟨hi, hj⟩
        rw [hf₁, hf₂, hi, hj] at h2
        exact absurd h2 hEq
      · rfl
      · rfl
  have hsum_p₁ : ∀ c, (∑ a ∈ SA, if g₁ a = c then p₁ a else 0) = q c := by
    intro c
    calc
      (∑ a ∈ SA, if g₁ a = c then p₁ a else 0)
          = ∑ a ∈ SA, ∑ i : Ω₁, if g₁ a = c then (if f₁ i = a then w₁ i else 0) else 0 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              split_ifs
              · exact Finset.sum_filter _ _
              · simp
      _ = ∑ i : Ω₁, ∑ a ∈ SA, if g₁ a = c then (if f₁ i = a then w₁ i else 0) else 0 :=
            Finset.sum_comm
      _ = ∑ i : Ω₁, if Z₁ i = c then w₁ i else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hmem : f₁ i ∈ SA := Finset.mem_image_of_mem f₁ (Finset.mem_univ i)
            rw [hf₁ i]
            by_cases hc : g₁ (f₁ i) = c
            · simp only [hc, ↓reduceIte]
              rw [Finset.sum_eq_single (f₁ i)]
              · simp [hc]
              · intro a _ hne
                split_ifs with _ h2
                · exact absurd h2 hne.symm
                · rfl
                · rfl
              · intro hnot
                exact absurd hmem hnot
            · simp only [hc, ↓reduceIte]
              refine Finset.sum_eq_zero fun a _ => ?_
              split_ifs with h1 h2
              · exact absurd (h2 ▸ h1) hc
              · rfl
              · rfl
      _ = q c := (Finset.sum_filter _ _).symm
  have hsum_p₂ : ∀ c, (∑ b ∈ SB, if g₂ b = c then p₂ b else 0) = q c := by
    intro c
    dsimp only [q]
    rw [hmass c]
    calc
      (∑ b ∈ SB, if g₂ b = c then p₂ b else 0)
          = ∑ b ∈ SB, ∑ j : Ω₂, if g₂ b = c then (if f₂ j = b then w₂ j else 0) else 0 := by
              refine Finset.sum_congr rfl fun b _ => ?_
              split_ifs
              · exact Finset.sum_filter _ _
              · simp
      _ = ∑ j : Ω₂, ∑ b ∈ SB, if g₂ b = c then (if f₂ j = b then w₂ j else 0) else 0 :=
            Finset.sum_comm
      _ = ∑ j : Ω₂, if Z₂ j = c then w₂ j else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hmem : f₂ j ∈ SB := Finset.mem_image_of_mem f₂ (Finset.mem_univ j)
            rw [hf₂ j]
            by_cases hc : g₂ (f₂ j) = c
            · simp only [hc, ↓reduceIte]
              rw [Finset.sum_eq_single (f₂ j)]
              · simp [hc]
              · intro b _ hne
                split_ifs with _ h2
                · exact absurd h2 hne.symm
                · rfl
                · rfl
              · intro hnot
                exact absurd hmem hnot
            · simp only [hc, ↓reduceIte]
              refine Finset.sum_eq_zero fun b _ => ?_
              split_ifs with h1 h2
              · exact absurd (h2 ▸ h1) hc
              · rfl
              · rfl
      _ = ∑ j ∈ Finset.univ.filter (fun j => Z₂ j = c), w₂ j := (Finset.sum_filter _ _).symm
  have hmain_sum :
      (∑ z ∈ SA ×ˢ SB, P z.1 z.2 * Real.log (P z.1 z.2)) =
        (∑ a ∈ SA, p₁ a * Real.log (p₁ a)) + (∑ b ∈ SB, p₂ b * Real.log (p₂ b)) -
          ∑ c ∈ SC, q c * Real.log (q c) := by
    rw [Finset.sum_product]
    have hsplit : ∀ a ∈ SA, ∀ b ∈ SB,
        P a b * Real.log (P a b) =
          P a b * Real.log (p₁ a) + P a b * Real.log (p₂ b) - P a b * Real.log (q (g₁ a)) := by
      intro a ha b hb
      rw [hP_eq a b]
      by_cases hEq : g₁ a = g₂ b
      · simp only [if_pos hEq]
        by_cases hp10 : p₁ a = 0
        · simp [hp10]
        · by_cases hp20 : p₂ b = 0
          · simp [hp20]
          · have hp1pos : 0 < p₁ a := lt_of_le_of_ne (hp₁_nn a) (Ne.symm hp10)
            have hp2pos : 0 < p₂ b := lt_of_le_of_ne (hp₂_nn b) (Ne.symm hp20)
            have hqpos : 0 < q (g₁ a) := by
              rw [← hsum_p₁ (g₁ a)]
              calc 0 < p₁ a := hp1pos
              _ = (if g₁ a = g₁ a then p₁ a else 0) := by simp
              _ ≤ ∑ a' ∈ SA, if g₁ a' = g₁ a then p₁ a' else 0 :=
                    Finset.single_le_sum (f := fun a' => if g₁ a' = g₁ a then p₁ a' else 0)
                      (fun a' _ => by split_ifs; exact hp₁_nn a'; exact le_rfl) ha
            rw [Real.log_div (mul_pos hp1pos hp2pos).ne' hqpos.ne',
                Real.log_mul hp1pos.ne' hp2pos.ne']
            ring
      · simp only [if_neg hEq, zero_mul, add_zero, sub_zero]
    have h1 :
        (∑ a ∈ SA, ∑ b ∈ SB, P a b * Real.log (P a b)) =
        (∑ a ∈ SA, ∑ b ∈ SB, P a b * Real.log (p₁ a)) +
        (∑ a ∈ SA, ∑ b ∈ SB, P a b * Real.log (p₂ b)) -
        (∑ a ∈ SA, ∑ b ∈ SB, P a b * Real.log (q (g₁ a))) := by
      calc
        (∑ a ∈ SA, ∑ b ∈ SB, P a b * Real.log (P a b))
            = ∑ a ∈ SA, ∑ b ∈ SB,
                (P a b * Real.log (p₁ a) + P a b * Real.log (p₂ b) - P a b * Real.log (q (g₁ a))) :=
              Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hsplit a ha b hb
        _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1]
    have hPb_all : ∀ a ∈ SA, (∑ b ∈ SB, P a b) = p₁ a := by
      intro a ha
      calc
        (∑ b ∈ SB, P a b)
            = ∑ b ∈ SB, if g₁ a = g₂ b then p₁ a * p₂ b / q (g₁ a) else 0 :=
              Finset.sum_congr rfl fun b _ => hP_eq a b
        _ = ∑ b ∈ SB, p₁ a * (if g₂ b = g₁ a then p₂ b else 0) / q (g₁ a) := by
              refine Finset.sum_congr rfl fun b _ => by
                by_cases h : g₁ a = g₂ b <;> simp [h, eq_comm]
        _ = p₁ a * (∑ b ∈ SB, if g₂ b = g₁ a then p₂ b else 0) / q (g₁ a) := by
              rw [← Finset.sum_div, ← Finset.mul_sum]
        _ = p₁ a * q (g₁ a) / q (g₁ a) := by rw [hsum_p₂ (g₁ a)]
        _ = p₁ a := by
              by_cases hq0 : q (g₁ a) = 0
              · have hp10 : p₁ a = 0 := by
                  have hle : p₁ a ≤ q (g₁ a) := by
                    rw [← hsum_p₁ (g₁ a)]
                    have := Finset.single_le_sum (f := fun a' => if g₁ a' = g₁ a then p₁ a' else 0)
                      (fun a' _ => by split_ifs; exact hp₁_nn a'; exact le_rfl) ha
                    simpa using this
                  linarith [hp₁_nn a]
                simp [hq0, hp10]
              · exact mul_div_cancel_right₀ (p₁ a) hq0
    have hA_term : (∑ a ∈ SA, ∑ b ∈ SB, P a b * Real.log (p₁ a)) = ∑ a ∈ SA, p₁ a * Real.log (p₁ a) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.sum_mul, hPb_all a ha]
    have hB_term : (∑ a ∈ SA, ∑ b ∈ SB, P a b * Real.log (p₂ b)) = ∑ b ∈ SB, p₂ b * Real.log (p₂ b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [← Finset.sum_mul]
      have hPa : (∑ a ∈ SA, P a b) = p₂ b := by
        calc
          (∑ a ∈ SA, P a b)
              = ∑ a ∈ SA, if g₁ a = g₂ b then p₁ a * p₂ b / q (g₁ a) else 0 :=
                Finset.sum_congr rfl fun a _ => hP_eq a b
          _ = ∑ a ∈ SA, (if g₁ a = g₂ b then p₁ a else 0) * p₂ b / q (g₂ b) := by
                refine Finset.sum_congr rfl fun a _ => by
                  by_cases h : g₁ a = g₂ b <;> simp [h]
          _ = (∑ a ∈ SA, if g₁ a = g₂ b then p₁ a else 0) * p₂ b / q (g₂ b) := by
                rw [← Finset.sum_div, ← Finset.sum_mul]
          _ = q (g₂ b) * p₂ b / q (g₂ b) := by rw [hsum_p₁ (g₂ b)]
          _ = p₂ b := by
                by_cases hq0 : q (g₂ b) = 0
                · have hp20 : p₂ b = 0 := by
                    have hle : p₂ b ≤ q (g₂ b) := by
                      rw [← hsum_p₂ (g₂ b)]
                      have := Finset.single_le_sum (f := fun b' => if g₂ b' = g₂ b then p₂ b' else 0)
                        (fun b' _ => by split_ifs; exact hp₂_nn b'; exact le_rfl) hb
                      simpa using this
                    linarith [hp₂_nn b]
                  simp [hq0, hp20]
                · field_simp [hq0]
      rw [hPa]
    have hC_term :
        (∑ a ∈ SA, ∑ b ∈ SB, P a b * Real.log (q (g₁ a))) = ∑ c ∈ SC, q c * Real.log (q c) := by
      calc
        (∑ a ∈ SA, ∑ b ∈ SB, P a b * Real.log (q (g₁ a)))
            = ∑ a ∈ SA, p₁ a * Real.log (q (g₁ a)) := by
                refine Finset.sum_congr rfl fun a ha => by rw [← Finset.sum_mul, hPb_all a ha]
        _ = ∑ c ∈ SC, ∑ a ∈ SA.filter (fun a => g₁ a = c), p₁ a * Real.log (q (g₁ a)) := by
              symm
              refine Finset.sum_fiberwise_of_maps_to (fun a ha => ?_) _
              rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
              exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hf₁ i⟩)
        _ = ∑ c ∈ SC, q c * Real.log (q c) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              have : (∑ a ∈ SA.filter (fun a => g₁ a = c), p₁ a * Real.log (q (g₁ a))) =
                  (∑ a ∈ SA.filter (fun a => g₁ a = c), p₁ a) * Real.log (q c) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
              rw [this, Finset.sum_filter, hsum_p₁ c]
    rw [hA_term, hB_term, hC_term]
  change -(∑ z ∈ SA ×ˢ SB, P z.1 z.2 * Real.log (P z.1 z.2)) =
    -(∑ a ∈ SA, p₁ a * Real.log (p₁ a)) + -(∑ b ∈ SB, p₂ b * Real.log (p₂ b)) -
      -(∑ c ∈ SC, q c * Real.log (q c))
  rw [hmain_sum]
  ring

/-! ### Part 2: Katz-Tao (2002) Theorem 4.1 iterative corner entropy bound (`alpha^3 - 4*alpha + 2 = 0`) -/

private noncomputable def finH {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (w : Ω → ℝ) (f : Ω → α) : ℝ :=
  -∑ z ∈ Finset.univ.image f,
    (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i) *
      Real.log (∑ i ∈ Finset.univ.filter (fun i => f i = z), w i)

private def slopeFun {Ω : Type*} (x y : Ω → ℝ) : Option ℚ → Ω → ℝ
  | none => y
  | some r => fun i => x i + (r : ℝ) * y i

private lemma finH_scale_eq {Ω : Type*} [Fintype Ω] [DecidableEq ℝ]
    (w f : Ω → ℝ) (c : ℝ) (hc : c ≠ 0) :
    finH w (fun i => c * f i) = finH w f :=
  finEntropy_eq_of_ker_eq w (fun i => c * f i) f (fun _ _ => mul_right_inj' hc)

private lemma finH_comp_equiv {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Fintype Ω₂] [DecidableEq α]
    (e : Ω₁ ≃ Ω₂) (w : Ω₂ → ℝ) (f : Ω₂ → α) :
    finH (w ∘ e) (f ∘ e) = finH w f := by
  refine finEntropy_eq_of_same_masses (w ∘ e) w (f ∘ e) f fun z => ?_
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Fintype.sum_equiv e _ _ (fun i => by simp)

private lemma finH_cond_chain_rule {Ω α β : Type*}
    [Fintype Ω] [DecidableEq α] [DecidableEq β] [DecidableEq ℝ]
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (f : Ω → α) (ν : Ω → β) :
    finH w (fun i => (f i, ν i)) - finH w ν =
      ∑ z ∈ Finset.univ.image ν,
        if (∑ i ∈ Finset.univ.filter (fun i => ν i = z), w i) = 0 then 0
        else (∑ i ∈ Finset.univ.filter (fun i => ν i = z), w i) *
          finH (fun i => if ν i = z then
            w i / (∑ i' ∈ Finset.univ.filter (fun i' => ν i' = z), w i') else 0) f := by
  let p : β → ℝ := fun z => ∑ i ∈ Finset.univ.filter (fun i => ν i = z), w i
  let wCond : β → Ω → ℝ := fun z i => if ν i = z then w i / p z else 0
  change finH w (fun i => (f i, ν i)) - finH w ν =
    ∑ z ∈ Finset.univ.image ν, if p z = 0 then 0 else p z * finH (wCond z) f
  set SA := Finset.univ.image f
  set SB := Finset.univ.image ν
  have hsup : ∀ i : Ω, w i ≠ 0 → (f i, ν i) ∈ SA ×ˢ SB := fun i _ =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ i),
      Finset.mem_image_of_mem ν (Finset.mem_univ i)⟩
  have hjoint : finH w (fun i => (f i, ν i)) =
      -∑ z ∈ SB, ∑ a ∈ SA,
        (∑ i ∈ Finset.univ.filter (fun i => (f i, ν i) = (a, z)), w i) *
          Real.log (∑ i ∈ Finset.univ.filter (fun i => (f i, ν i) = (a, z)), w i) := by
    unfold finH
    rw [finEntropy_eq_of_superset w (fun i => (f i, ν i)) (SA ×ˢ SB) hsup,
      Finset.sum_product, Finset.sum_comm]
  rw [hjoint]
  unfold finH
  have hsub :
      -(∑ z ∈ SB, ∑ a ∈ SA,
          (∑ i ∈ Finset.univ.filter (fun i => (f i, ν i) = (a, z)), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => (f i, ν i) = (a, z)), w i)) -
      -(∑ z ∈ SB, p z * Real.log (p z)) =
      ∑ z ∈ SB, (p z * Real.log (p z) -
        ∑ a ∈ SA,
          (∑ i ∈ Finset.univ.filter (fun i => (f i, ν i) = (a, z)), w i) *
            Real.log (∑ i ∈ Finset.univ.filter (fun i => (f i, ν i) = (a, z)), w i)) := by
    rw [sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  change -(∑ z ∈ SB, ∑ a ∈ SA,
      (∑ i ∈ Finset.univ.filter (fun i => (f i, ν i) = (a, z)), w i) *
        Real.log (∑ i ∈ Finset.univ.filter (fun i => (f i, ν i) = (a, z)), w i)) -
      -(∑ z ∈ SB, p z * Real.log (p z)) = _
  rw [hsub]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hmarg :
      (∑ a ∈ SA, ∑ i ∈ Finset.univ.filter (fun i => (f i, ν i) = (a, z)), w i) = p z := by
    calc
      (∑ a ∈ SA, ∑ i ∈ Finset.univ.filter (fun i => (f i, ν i) = (a, z)), w i)
          = ∑ a ∈ SA, ∑ i : Ω, if f i = a ∧ ν i = z then w i else 0 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ => by simp
      _ = ∑ i : Ω, ∑ a ∈ SA, if f i = a ∧ ν i = z then w i else 0 := Finset.sum_comm
      _ = ∑ i : Ω, if ν i = z then w i else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hν : ν i = z
            · have hmem : f i ∈ SA := Finset.mem_image_of_mem f (Finset.mem_univ i)
              simp [hν, hmem]
            · simp [hν]
      _ = p z := by rw [← Finset.sum_filter]
  by_cases hp0 : p z = 0
  · simp only [hp0, ↓reduceIte, zero_mul, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hm_nn : ∀ a' ∈ SA,
        0 ≤ ∑ i ∈ Finset.univ.filter (fun i => (f i, ν i) = (a', z)), w i :=
      fun a' _ => fiber_sum_nonneg w hw (fun i => (f i, ν i)) (a', z)
    have hmz : (∑ i ∈ Finset.univ.filter (fun i => (f i, ν i) = (a, z)), w i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hm_nn).mp (hmarg.trans hp0) a ha
    rw [hmz]
    simp
  · simp only [hp0, ↓reduceIte]
    have hp_pos : 0 < p z := lt_of_le_of_ne (fiber_sum_nonneg w hw ν z) (Ne.symm hp0)
    have hq_eq : ∀ a : α,
        (∑ i ∈ Finset.univ.filter (fun i => f i = a), wCond z i) =
          (∑ i ∈ Finset.univ.filter (fun i => (f i, ν i) = (a, z)), w i) / p z := by
      intro a
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [wCond]
      by_cases hf : f i = a <;> by_cases hν : ν i = z <;> simp [hf, hν]
    have hterm :
        (∑ a ∈ SA,
            (∑ i ∈ Finset.univ.filter (fun i => (f i, ν i) = (a, z)), w i) *
              Real.log (∑ i ∈ Finset.univ.filter (fun i => (f i, ν i) = (a, z)), w i)) =
        p z * (∑ a ∈ SA,
            (∑ i ∈ Finset.univ.filter (fun i => f i = a), wCond z i) *
              Real.log (∑ i ∈ Finset.univ.filter (fun i => f i = a), wCond z i)) +
          p z * Real.log (p z) := by
      have hterm2 : p z * Real.log (p z) =
          ∑ a ∈ SA,
            (∑ i ∈ Finset.univ.filter (fun i => (f i, ν i) = (a, z)), w i) * Real.log (p z) := by
        rw [← Finset.sum_mul, hmarg]
      rw [Finset.mul_sum, hterm2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hq_eq a]
      set m := ∑ i ∈ Finset.univ.filter (fun i => (f i, ν i) = (a, z)), w i
      have hm_nn : 0 ≤ m := fiber_sum_nonneg w hw (fun i => (f i, ν i)) (a, z)
      rcases hm_nn.eq_or_lt with hm0 | hm_pos
      · rw [← hm0]
        simp
      · rw [Real.log_div hm_pos.ne' hp_pos.ne']
        field_simp [hp_pos.ne']
        ring
    rw [hterm]
    ring

private lemma list_sum_map_mul_const {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map (fun a => c * f a)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [ih, mul_add]

private lemma list_sum_map_div_const {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map (fun a => f a / c)).sum = (L.map f).sum / c := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [ih, add_div]

private lemma list_sum_map_add {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map (fun a => f a + g a)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [ih]; ring

private lemma list_sum_map_sub {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map (fun a => f a - g a)).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [ih]; ring

private lemma list_sum_map_le {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ a ∈ L, f a ≤ g a) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

private lemma list_sum_map_finset_sum {α ι : Type*} (L : List α) (S : Finset ι) (f : α → ι → ℝ) :
    (L.map (fun a => ∑ z ∈ S, f a z)).sum = ∑ z ∈ S, (L.map (fun a => f a z)).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]

private def LinAK (β : ℝ) : Prop :=
  ∃ terms : List (Option ℚ × ℝ),
    (∀ p ∈ terms, p.1 ≠ some (-1) ∧ 0 ≤ p.2) ∧
    (terms.map Prod.snd).sum = β ∧
    ∀ (n : ℕ) (w x y : Fin n → ℝ) [DecidableEq ℝ],
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      finH w (fun i => x i - y i) ≤
        (terms.map (fun p => p.2 * finH w (slopeFun x y p.1))).sum

private lemma linAK_on_fintype {Ω : Type*} [Fintype Ω] [DecidableEq ℝ]
    (terms : List (Option ℚ × ℝ))
    (hineq : ∀ (n : ℕ) (w x y : Fin n → ℝ) [DecidableEq ℝ],
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      finH w (fun i => x i - y i) ≤
        (terms.map (fun p => p.2 * finH w (slopeFun x y p.1))).sum)
    (w x y : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i : Ω, w i) = 1) :
    finH w (fun i => x i - y i) ≤
      (terms.map (fun p => p.2 * finH w (slopeFun x y p.1))).sum := by
  let e : Ω ≃ Fin (Fintype.card Ω) := Fintype.equivFin Ω
  have hw' : ∀ j, 0 ≤ (w ∘ e.symm) j := fun j => hw (e.symm j)
  have hsum' : (∑ j : Fin (Fintype.card Ω), (w ∘ e.symm) j) = 1 := by
    rw [← hsum]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have h := hineq (Fintype.card Ω) (w ∘ e.symm) (x ∘ e.symm) (y ∘ e.symm) hw' hsum'
  have hL : finH (w ∘ e.symm) (fun j => (x ∘ e.symm) j - (y ∘ e.symm) j) =
      finH w (fun i => x i - y i) :=
    finH_comp_equiv e.symm w (fun i => x i - y i)
  have hR : (terms.map (fun p => p.2 * finH (w ∘ e.symm) (slopeFun (x ∘ e.symm) (y ∘ e.symm) p.1))).sum =
      (terms.map (fun p => p.2 * finH w (slopeFun x y p.1))).sum := by
    congr 1
    refine List.map_congr_left fun p _ => ?_
    cases p.1 with
    | none =>
      exact congrArg (p.2 * ·) (finH_comp_equiv e.symm w y)
    | some r =>
      exact congrArg (p.2 * ·) (finH_comp_equiv e.symm w (fun i => x i + (r : ℝ) * y i))
  rw [hL, hR] at h
  exact h

private lemma linAK_cond {Ω β : Type*} [Fintype Ω] [DecidableEq ℝ] [DecidableEq β]
    (terms : List (Option ℚ × ℝ))
    (hineq : ∀ (n : ℕ) (w x y : Fin n → ℝ) [DecidableEq ℝ],
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      finH w (fun i => x i - y i) ≤
        (terms.map (fun p => p.2 * finH w (slopeFun x y p.1))).sum)
    (w x y : Ω → ℝ) (ν : Ω → β) (hw : ∀ i, 0 ≤ w i) :
    finH w (fun i => (x i - y i, ν i)) - finH w ν ≤
      (terms.map (fun p => p.2 * (finH w (fun i => (slopeFun x y p.1 i, ν i)) - finH w ν))).sum := by
  let pm : β → ℝ := fun z => ∑ i ∈ Finset.univ.filter (fun i => ν i = z), w i
  let wCond : β → Ω → ℝ := fun z i => if ν i = z then w i / pm z else 0
  have hL : finH w (fun i => (x i - y i, ν i)) - finH w ν =
      ∑ z ∈ Finset.univ.image ν, if pm z = 0 then 0 else pm z * finH (wCond z) (fun i => x i - y i) :=
    finH_cond_chain_rule w hw (fun i => x i - y i) ν
  rw [hL]
  have hR :
      (terms.map (fun p => p.2 * (finH w (fun i => (slopeFun x y p.1 i, ν i)) - finH w ν))).sum =
      ∑ z ∈ Finset.univ.image ν,
        (terms.map (fun p => p.2 * (if pm z = 0 then 0 else pm z * finH (wCond z) (slopeFun x y p.1)))).sum := by
    have h1 :
        (terms.map (fun p => p.2 * (finH w (fun i => (slopeFun x y p.1 i, ν i)) - finH w ν))).sum =
        (terms.map (fun p => ∑ z ∈ Finset.univ.image ν,
          p.2 * (if pm z = 0 then 0 else pm z * finH (wCond z) (slopeFun x y p.1)))).sum := by
      congr 1
      refine List.map_congr_left fun p _ => ?_
      have hterm : finH w (fun i => (slopeFun x y p.1 i, ν i)) - finH w ν =
          ∑ z ∈ Finset.univ.image ν,
            if pm z = 0 then 0 else pm z * finH (wCond z) (slopeFun x y p.1) :=
        finH_cond_chain_rule w hw (slopeFun x y p.1) ν
      rw [hterm, Finset.mul_sum]
    rw [h1, list_sum_map_finset_sum]
  rw [hR]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hp0 : pm z = 0
  · simp [hp0]
  · simp only [hp0, ↓reduceIte]
    have hp_nn : 0 ≤ pm z := fiber_sum_nonneg w hw ν z
    have hwc_nn : ∀ i, 0 ≤ wCond z i := fun i => by
      dsimp only [wCond]
      split_ifs
      · exact div_nonneg (hw i) hp_nn
      · exact le_rfl
    have hwc_sum : (∑ i : Ω, wCond z i) = 1 := by
      have : (∑ i : Ω, wCond z i) =
          (∑ i ∈ Finset.univ.filter (fun i => ν i = z), w i) / pm z := by
        rw [Finset.sum_filter, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by dsimp only [wCond]; split_ifs <;> simp
      rw [this]
      exact div_self hp0
    have hstep := linAK_on_fintype terms hineq (wCond z) x y hwc_nn hwc_sum
    have hmul := mul_le_mul_of_nonneg_left hstep hp_nn
    rw [← list_sum_map_mul_const] at hmul
    have hcomm :
        (terms.map (fun p => pm z * (p.2 * finH (wCond z) (slopeFun x y p.1)))).sum =
        (terms.map (fun p => p.2 * (pm z * finH (wCond z) (slopeFun x y p.1)))).sum := by
      congr 1
      refine List.map_congr_left fun p _ => by ring
    rwa [hcomm] at hmul

private lemma linAK_base : LinAK 2 := by
  refine ⟨[(none, 1), (some 1, 1)], ?_, by norm_num, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by simp, by norm_num⟩
    · exact ⟨by norm_num, by norm_num⟩
  · intro n w x y _ hw hsum
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
    have h1 : finH w (fun i => x i - y i) ≤ finH w (fun i => (y i, x i + y i)) := by
      have hcomp : (fun i => x i - y i) = (fun p : ℝ × ℝ => p.2 - 2 * p.1) ∘ (fun i => (y i, x i + y i)) := by
        ext i; simp; ring
      rw [hcomp]
      exact finEntropy_comp_le w hw (fun i => (y i, x i + y i)) (fun p => p.2 - 2 * p.1)
    have h2 : finH w (fun i => (y i, x i + y i)) ≤ finH w y + finH w (fun i => x i + y i) :=
      finEntropy_pair_le w hw hsum y (fun i => x i + y i)
    have hslope1 : slopeFun x y (some 1) = fun i => x i + y i := by
      ext i; simp [slopeFun]
    rw [hslope1]
    exact le_trans h1 h2

private lemma exists_nat_gt_list_rat (L : List ℚ) : ∃ q : ℕ, ∀ s ∈ L, s < (q : ℚ) := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a tl ih =>
    rcases ih with ⟨q₁, hq₁⟩
    rcases exists_nat_gt a with ⟨q₂, hq₂⟩
    refine ⟨max q₁ q₂, fun s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact lt_of_lt_of_le hq₂ (by exact_mod_cast le_max_right q₁ q₂)
    · exact lt_of_lt_of_le (hq₁ s hs') (by exact_mod_cast le_max_left q₁ q₂)

private lemma linAK_mono {β₁ β₂ : ℝ} (h : β₁ ≤ β₂) (h1 : LinAK β₁) : LinAK β₂ := by
  rcases h1 with ⟨terms, hterms, hsum_w, hineq⟩
  refine ⟨(some 0, β₂ - β₁) :: terms, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨by norm_num, by linarith⟩
    · exact hterms p hp'
  · simp [hsum_w]
  · intro n w x y _ hw hsum
    simp only [List.map_cons, List.sum_cons]
    have h0 : 0 ≤ (β₂ - β₁) * finH w (slopeFun x y (some 0)) :=
      mul_nonneg (by linarith) (finEntropy_nonneg w hw hsum _)
    linarith [hineq n w x y hw hsum]

private lemma list_sum_map_flatMap {α β : Type*} (L : List α) (g : α → List β) (f : β → ℝ) :
    ((L.flatMap g).map f).sum = (L.map (fun a => ((g a).map f).sum)).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma linAK_avoid {β : ℝ} (hβ : LinAK β) (F : Finset ℚ) :
    ∃ terms : List (ℚ × ℝ),
      (∀ p ∈ terms, p.1 ≠ -1 ∧ p.1 ∉ F ∧ 0 ≤ p.2) ∧
      (terms.map Prod.snd).sum = β ∧
      ∀ (n : ℕ) (w x y : Fin n → ℝ) [DecidableEq ℝ],
        (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        finH w (fun i => x i - y i) ≤
          (terms.map (fun p => p.2 * finH w (fun i => x i + (p.1 : ℝ) * y i))).sum := by
  rcases hβ with ⟨terms, hterms, hsum_w, hineq⟩
  rcases exists_nat_gt_list_rat F.toList with ⟨c₀, hc₀⟩
  let c : ℕ := max c₀ 1
  have hc_pos : (0 : ℚ) < (c : ℚ) := by
    have : 1 ≤ c := le_max_right c₀ 1
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  have hc_gt : ∀ f ∈ F, f < (c : ℚ) := fun f hf =>
    lt_of_lt_of_le (hc₀ f (Finset.mem_toList.mpr hf)) (by exact_mod_cast le_max_left c₀ 1)
  let bad : List ℚ :=
    terms.flatMap (fun p => match p.1 with
      | none => []
      | some r => (-(1 + r)⁻¹) :: F.toList.map (fun f => (f - r) / (((c : ℚ) - f) * (1 + r))))
  rcases exists_nat_gt_list_rat bad with ⟨t₀, ht₀⟩
  let t : ℕ := max t₀ 1
  have ht_pos : (0 : ℚ) < (t : ℚ) := by
    have : 1 ≤ t := le_max_right t₀ 1
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  have ht_gt : ∀ q ∈ bad, q < (t : ℚ) := fun q hq =>
    lt_of_lt_of_le (ht₀ q hq) (by exact_mod_cast le_max_left t₀ 1)
  let mapSlope : Option ℚ → ℚ
    | none => (1 + (c : ℚ) * (t : ℚ)) / (t : ℚ)
    | some r => (r + (c : ℚ) * (1 + r) * (t : ℚ)) / (1 + (1 + r) * (t : ℚ))
  have hmap_props : ∀ p ∈ terms, mapSlope p.1 ≠ -1 ∧ mapSlope p.1 ∉ F ∧
      ∀ r : ℚ, p.1 = some r → (1 : ℚ) + (1 + r) * (t : ℚ) ≠ 0 := by
    intro p hp
    cases hopt : p.1 with
    | none =>
      have hgt_c : (c : ℚ) < (1 + (c : ℚ) * (t : ℚ)) / (t : ℚ) := by
        rw [lt_div_iff₀ ht_pos]
        linarith
      refine ⟨by dsimp only [mapSlope]; linarith, ?_, fun _ h => by cases h⟩
      intro hmem
      have := hc_gt _ hmem
      dsimp only [mapSlope] at this
      linarith
    | some r =>
      have hne1 : r ≠ -1 := fun h => (hterms p hp).1 (by rw [hopt, h])
      have h1r : (1 : ℚ) + r ≠ 0 := fun h => hne1 (by linarith)
      have hden : (1 : ℚ) + (1 + r) * (t : ℚ) ≠ 0 := by
        intro h0
        have hmem : -(1 + r)⁻¹ ∈ bad := by
          refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
          simp [hopt]
        have hlt := ht_gt _ hmem
        have hteq : (t : ℚ) = -(1 + r)⁻¹ := by
          field_simp [h1r]
          linarith
        linarith
      have hne_neg1 : (r + (c : ℚ) * (1 + r) * (t : ℚ)) / (1 + (1 + r) * (t : ℚ)) ≠ -1 := by
        intro h0
        have hmul := (div_eq_iff hden).mp h0
        have hfac : (1 + r) * (1 + ((c : ℚ) + 1) * (t : ℚ)) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact h1r h1
        · nlinarith [hc_pos, ht_pos]
      have hnotF : (r + (c : ℚ) * (1 + r) * (t : ℚ)) / (1 + (1 + r) * (t : ℚ)) ∉ F := by
        intro hmem
        set f := (r + (c : ℚ) * (1 + r) * (t : ℚ)) / (1 + (1 + r) * (t : ℚ))
        have hf_lt : f < (c : ℚ) := hc_gt f hmem
        have hcf : (c : ℚ) - f ≠ 0 := by linarith
        have hmem_bad : (f - r) / (((c : ℚ) - f) * (1 + r)) ∈ bad := by
          refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
          simp only [hopt, List.mem_cons, List.mem_map, Finset.mem_toList]
          exact Or.inr ⟨f, hmem, rfl⟩
        have hlt := ht_gt _ hmem_bad
        have hmul : r + (c : ℚ) * (1 + r) * (t : ℚ) = f * (1 + (1 + r) * (t : ℚ)) :=
          (div_eq_iff hden).mp rfl
        have hteq : (t : ℚ) = (f - r) / (((c : ℚ) - f) * (1 + r)) := by
          field_simp [hcf, h1r]
          linarith
        linarith
      refine ⟨hne_neg1, hnotF, fun r' hr' => ?_⟩
      cases hr'
      exact hden
  let terms' : List (ℚ × ℝ) := terms.map (fun p => (mapSlope p.1, p.2))
  refine ⟨terms', ?_, ?_, ?_⟩
  · intro p' hp'
    rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
    exact ⟨(hmap_props p hp).1, (hmap_props p hp).2.1, (hterms p hp).2⟩
  · dsimp only [terms']
    rw [List.map_map]
    exact hsum_w
  · intro n w x y _ hw hsum
    let U : Fin n → ℝ := fun i => (1 + (t : ℝ)) * x i + ((c : ℝ) * (t : ℝ)) * y i
    let V : Fin n → ℝ := fun i => (t : ℝ) * x i + (1 + (c : ℝ) * (t : ℝ)) * y i
    have hUV : (fun i => U i - V i) = (fun i => x i - y i) := by
      ext i; dsimp only [U, V]; ring
    have h := hineq n w U V hw hsum
    rw [hUV] at h
    have hR :
        (terms.map (fun p => p.2 * finH w (slopeFun U V p.1))).sum =
        (terms'.map (fun p => p.2 * finH w (fun i => x i + (p.1 : ℝ) * y i))).sum := by
      dsimp only [terms']
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      dsimp only [Function.comp_apply]
      cases hopt : p.1 with
      | none =>
        have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht_pos.ne'
        have hVeq : V = (fun i => (t : ℝ) *
            (x i + ((((1 + (c : ℚ) * (t : ℚ)) / (t : ℚ) : ℚ) : ℝ)) * y i)) := by
          ext i
          dsimp only [V]
          push_cast
          field_simp [htR]
        simp only [slopeFun, mapSlope]
        rw [hVeq, finH_scale_eq w _ (t : ℝ) htR]
      | some r =>
        have hdenQ : (1 : ℚ) + (1 + r) * (t : ℚ) ≠ 0 := (hmap_props p hp).2.2 r hopt
        have hdenR : (1 : ℝ) + (1 + (r : ℝ)) * (t : ℝ) ≠ 0 := by exact_mod_cast hdenQ
        have hcomb :
            (fun i => U i + (r : ℝ) * V i) =
              (fun i => (1 + (1 + (r : ℝ)) * (t : ℝ)) *
                (x i + ((((r + (c : ℚ) * (1 + r) * (t : ℚ)) / (1 + (1 + r) * (t : ℚ)) : ℚ) : ℝ)) * y i)) := by
          ext i
          dsimp only [U, V]
          push_cast
          have hcancel :
              (1 + (1 + (r : ℝ)) * (t : ℝ)) *
                (((r : ℝ) + (c : ℝ) * (1 + (r : ℝ)) * (t : ℝ)) / (1 + (1 + (r : ℝ)) * (t : ℝ))) =
              (r : ℝ) + (c : ℝ) * (1 + (r : ℝ)) * (t : ℝ) := mul_div_cancel₀ _ hdenR
          calc (1 + (t : ℝ)) * x i + (c : ℝ) * (t : ℝ) * y i +
                (r : ℝ) * ((t : ℝ) * x i + (1 + (c : ℝ) * (t : ℝ)) * y i)
              = (1 + (1 + (r : ℝ)) * (t : ℝ)) * x i +
                  ((r : ℝ) + (c : ℝ) * (1 + (r : ℝ)) * (t : ℝ)) * y i := by ring
            _ = (1 + (1 + (r : ℝ)) * (t : ℝ)) * x i +
                  ((1 + (1 + (r : ℝ)) * (t : ℝ)) *
                    (((r : ℝ) + (c : ℝ) * (1 + (r : ℝ)) * (t : ℝ)) / (1 + (1 + (r : ℝ)) * (t : ℝ)))) * y i := by
                  rw [hcancel]
            _ = (1 + (1 + (r : ℝ)) * (t : ℝ)) *
                  (x i + (((r : ℝ) + (c : ℝ) * (1 + (r : ℝ)) * (t : ℝ)) / (1 + (1 + (r : ℝ)) * (t : ℝ))) * y i) := by
                  ring
        simp only [slopeFun, mapSlope]
        rw [hcomb, finH_scale_eq w _ _ hdenR]
    rwa [hR] at h

private def ValidTriple (t : ℚ × ℚ × ℚ) : Prop :=
  t.1 ≠ -1 ∧ t.2.1 ≠ -1 ∧ t.2.2 ≠ -1 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

private noncomputable def glueWeight {n : ℕ} [DecidableEq ℝ] (w x y : Fin n → ℝ) (r : ℚ) :
    Fin n × Fin n → ℝ := fun p =>
  if x p.1 + (r : ℝ) * y p.1 = x p.2 + (r : ℝ) * y p.2 then
    w p.1 * w p.2 /
      (∑ i ∈ Finset.univ.filter (fun i => x i + (r : ℝ) * y i = x p.1 + (r : ℝ) * y p.1), w i)
  else 0

private noncomputable def tripleI {n : ℕ} [DecidableEq ℝ] (w x y : Fin n → ℝ)
    (t : ℚ × ℚ × ℚ) : ℝ :=
  finH w (fun i => x i + (t.2.1 : ℝ) * y i) +
  finH w (fun i => x i + (t.2.2 : ℝ) * y i) -
  finH (glueWeight w x y t.1)
    (fun p => (x p.1 + (t.2.2 : ℝ) * y p.1, x p.2 + (t.2.1 : ℝ) * y p.2))

private lemma tripleI_nonneg {n : ℕ} [DecidableEq ℝ] (w x y : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) = 1) (t : ℚ × ℚ × ℚ) :
    0 ≤ tripleI w x y t := by
  let W := glueWeight w x y t.1
  have hW_nn : ∀ p, 0 ≤ W p :=
    cond_glue_nonneg w hw w hw (fun i => x i + (t.1 : ℝ) * y i) (fun i => x i + (t.1 : ℝ) * y i)
  have hW_sum : (∑ p : Fin n × Fin n, W p) = 1 :=
    cond_glue_sum_eq_one w hw hsum w (fun i => x i + (t.1 : ℝ) * y i)
      (fun i => x i + (t.1 : ℝ) * y i) (fun _ => rfl)
  have hpair := finEntropy_pair_le W hW_nn hW_sum
    (fun p => x p.1 + (t.2.2 : ℝ) * y p.1) (fun p => x p.2 + (t.2.1 : ℝ) * y p.2)
  have h1 : finH W (fun p => x p.1 + (t.2.2 : ℝ) * y p.1) =
      finH w (fun i => x i + (t.2.2 : ℝ) * y i) :=
    finEntropy_eq_of_same_masses _ w _ _
      (cond_glue_fiber_fst w hw w (fun i => x i + (t.1 : ℝ) * y i)
        (fun i => x i + (t.1 : ℝ) * y i) (fun _ => rfl) (fun i => x i + (t.2.2 : ℝ) * y i))
  have h2 : finH W (fun p => x p.2 + (t.2.1 : ℝ) * y p.2) =
      finH w (fun i => x i + (t.2.1 : ℝ) * y i) :=
    finEntropy_eq_of_same_masses _ w _ _
      (cond_glue_fiber_snd w w hw (fun i => x i + (t.1 : ℝ) * y i)
        (fun i => x i + (t.1 : ℝ) * y i) (fun _ => rfl) (fun i => x i + (t.2.1 : ℝ) * y i))
  change finH W (fun p => (x p.1 + (t.2.2 : ℝ) * y p.1, x p.2 + (t.2.1 : ℝ) * y p.2)) ≤
    finH W (fun p => x p.1 + (t.2.2 : ℝ) * y p.1) +
    finH W (fun p => x p.2 + (t.2.1 : ℝ) * y p.2) at hpair
  unfold tripleI
  linarith

private lemma tripleI_le {n : ℕ} [DecidableEq ℝ] (w x y : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) = 1) (t : ℚ × ℚ × ℚ) :
    tripleI w x y t ≤
      finH w (fun i => x i + (t.2.1 : ℝ) * y i) + finH w (fun i => x i + (t.2.2 : ℝ) * y i) := by
  let W := glueWeight w x y t.1
  have hW_nn : ∀ p, 0 ≤ W p :=
    cond_glue_nonneg w hw w hw (fun i => x i + (t.1 : ℝ) * y i) (fun i => x i + (t.1 : ℝ) * y i)
  have hW_sum : (∑ p : Fin n × Fin n, W p) = 1 :=
    cond_glue_sum_eq_one w hw hsum w (fun i => x i + (t.1 : ℝ) * y i)
      (fun i => x i + (t.1 : ℝ) * y i) (fun _ => rfl)
  have hE_nn : 0 ≤ finH W (fun p => (x p.1 + (t.2.2 : ℝ) * y p.1, x p.2 + (t.2.1 : ℝ) * y p.2)) :=
    finEntropy_nonneg W hW_nn hW_sum _
  unfold tripleI
  linarith

private lemma corner_step_canonical {n : ℕ} [DecidableEq ℝ] (w x y : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) = 1)
    {β : ℝ} (hβ1 : 1 < β) (s : ℚ)
    (terms4 : List (ℚ × ℝ))
    (hterms4 : ∀ p ∈ terms4, p.1 ≠ -1 ∧ p.1 ≠ 0 ∧ p.1 ≠ s ∧ 0 ≤ p.2)
    (hsum4 : (terms4.map Prod.snd).sum = β)
    (hineq4 : ∀ (m : ℕ) (w' x' y' : Fin m → ℝ) [DecidableEq ℝ],
      (∀ i, 0 ≤ w' i) → (∑ i, w' i) = 1 →
      finH w' (fun i => x' i - y' i) ≤
        (terms4.map (fun p => p.2 * finH w' (fun i => x' i + (p.1 : ℝ) * y' i))).sum)
    (termsR : ℚ → List (ℚ × ℝ))
    (htermsR : ∀ p ∈ terms4, ∀ q ∈ termsR p.1, q.1 ≠ -1 ∧ q.1 ≠ -s / p.1 ∧ 0 ≤ q.2)
    (hsumR : ∀ p ∈ terms4, ((termsR p.1).map Prod.snd).sum = β)
    (hineqR : ∀ p ∈ terms4, ∀ (m : ℕ) (w' x' y' : Fin m → ℝ) [DecidableEq ℝ],
      (∀ i, 0 ≤ w' i) → (∑ i, w' i) = 1 →
      finH w' (fun i => x' i - y' i) ≤
        ((termsR p.1).map (fun q => q.2 * finH w' (fun i => x' i + (q.1 : ℝ) * y' i))).sum) :
    let W0 : Fin n × Fin n → ℝ := fun p =>
      if x p.1 = x p.2 then
        w p.1 * w p.2 / (∑ i ∈ Finset.univ.filter (fun i => x i = x p.1), w i)
      else 0
    let Winf : Fin n × Fin n → ℝ := fun p =>
      if y p.1 = y p.2 then
        w p.1 * w p.2 / (∑ i ∈ Finset.univ.filter (fun i => y i = y p.1), w i)
      else 0
    let I0 : ℝ := finH w y + finH w (fun i => x i + (s : ℝ) * y i) -
      finH W0 (fun p => (x p.1 + (s : ℝ) * y p.1, y p.2))
    let rDual : ℚ → ℚ → ℚ := fun r4 r => (-1 - r) / (1 - s / r4)
    let Iinf : ℚ → ℚ → ℝ := fun r4 r =>
      finH w (fun i => x i + (r : ℝ) * y i) +
      finH w (fun i => x i + ((rDual r4 r : ℚ) : ℝ) * y i) -
      finH Winf (fun p => (x p.1 + ((rDual r4 r : ℚ) : ℝ) * y p.1, x p.2 + (r : ℝ) * y p.2))
    (β ^ 2 + 3 * β - 2) * finH w (fun i => x i - y i) +
      (terms4.map (fun p => p.2 * ((termsR p.1).map (fun q => q.2 * Iinf p.1 q.1)).sum)).sum ≤
      (β - 1) * finH w x + (2 * β - 1) * finH w y +
      (β - 1) * (terms4.map (fun p => p.2 * finH w (fun i => x i + (p.1 : ℝ) * y i))).sum +
      (terms4.map (fun p => p.2 * ((termsR p.1).map (fun q => q.2 *
        (finH w (fun i => x i + (q.1 : ℝ) * y i) +
          finH w (fun i => x i + ((rDual p.1 q.1 : ℚ) : ℝ) * y i)))).sum)).sum +
      (β - 1) ^ 2 * I0 := by
  intro W0 Winf I0 rDual Iinf
  let a := finH w x
  let b := finH w y
  let Hs := finH w (fun i => x i + (s : ℝ) * y i)
  let D := finH w (fun i => x i - y i)
  let L := finH w (fun i => (x i, y i))
  have hDL : D ≤ L := finEntropy_comp_le w hw (fun i => (x i, y i)) (fun p => p.1 - p.2)
  -- Properties of W0 (vertical pairs, x₁ = x₂)
  have hW0_nn : ∀ p, 0 ≤ W0 p := cond_glue_nonneg w hw w hw x x
  have hW0_sum : (∑ p : Fin n × Fin n, W0 p) = 1 :=
    cond_glue_sum_eq_one w hw hsum w x x (fun _ => rfl)
  have hW0_supp : ∀ p, W0 p ≠ 0 → x p.1 = x p.2 := fun p hp => by
    by_contra hne; exact hp (by simp [W0, hne])
  have hW0_joint : finH W0 (fun p => ((x p.1, y p.1), (x p.2, y p.2))) = 2 * L - a := by
    have h := cond_glue_joint_entropy w hw w hw x x (fun _ => rfl)
      (fun i => (x i, y i)) (fun i => (x i, y i)) Prod.fst Prod.fst (fun _ => rfl) (fun _ => rfl)
    change finH W0 (fun p => ((x p.1, y p.1), (x p.2, y p.2))) = L + L - a at h
    linarith
  have hW0_fst : ∀ {α : Type} [DecidableEq α] (f : Fin n → α),
      finH W0 (fun p => f p.1) = finH w f := fun f =>
    finEntropy_eq_of_same_masses W0 w (fun p => f p.1) f
      (cond_glue_fiber_fst w hw w x x (fun _ => rfl) f)
  have hW0_snd_mass : ∀ z : ℝ,
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => y p.2 = z), W0 p) =
        ∑ i ∈ Finset.univ.filter (fun i => y i = z), w i :=
    cond_glue_fiber_snd w w hw x x (fun _ => rfl) y
  -- Properties of Winf (horizontal pairs, y₁ = y₂)
  have hWinf_nn : ∀ p, 0 ≤ Winf p := cond_glue_nonneg w hw w hw y y
  have hWinf_sum : (∑ p : Fin n × Fin n, Winf p) = 1 :=
    cond_glue_sum_eq_one w hw hsum w y y (fun _ => rfl)
  have hWinf_supp : ∀ p, Winf p ≠ 0 → y p.1 = y p.2 := fun p hp => by
    by_contra hne; exact hp (by simp [Winf, hne])
  have hWinf_joint : finH Winf (fun p => ((x p.1, y p.1), (x p.2, y p.2))) = 2 * L - b := by
    have h := cond_glue_joint_entropy w hw w hw y y (fun _ => rfl)
      (fun i => (x i, y i)) (fun i => (x i, y i)) Prod.snd Prod.snd (fun _ => rfl) (fun _ => rfl)
    change finH Winf (fun p => ((x p.1, y p.1), (x p.2, y p.2))) = L + L - b at h
    linarith
  have hWinf_snd : ∀ {α : Type} [DecidableEq α] (f : Fin n → α),
      finH Winf (fun p => f p.2) = finH w f := fun f =>
    finEntropy_eq_of_same_masses Winf w (fun p => f p.2) f
      (cond_glue_fiber_snd w w hw y y (fun _ => rfl) f)
  -- Corner space WC on (Fin n × Fin n) × Fin n gluing W0 and w along y₂ = y₃
  let WC : (Fin n × Fin n) × Fin n → ℝ := fun q =>
    if y q.1.2 = y q.2 then
      W0 q.1 * w q.2 / (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => y p.2 = y q.1.2), W0 p)
    else 0
  have hWC_nn : ∀ q, 0 ≤ WC q := cond_glue_nonneg W0 hW0_nn w hw (fun p => y p.2) y
  have hWC_sum : (∑ q : (Fin n × Fin n) × Fin n, WC q) = 1 :=
    cond_glue_sum_eq_one W0 hW0_nn hW0_sum w (fun p => y p.2) y hW0_snd_mass
  have hWC_supp : ∀ q, WC q ≠ 0 → x q.1.1 = x q.1.2 ∧ y q.1.2 = y q.2 := by
    intro q hq
    have hy : y q.1.2 = y q.2 := by
      by_contra hne; exact hq (by simp [WC, hne])
    have hW0ne : W0 q.1 ≠ 0 := by
      intro h0; exact hq (by simp [WC, hy, h0])
    exact ⟨hW0_supp q.1 hW0ne, hy⟩
  have hWC_joint :
      finH WC (fun q => (((x q.1.1, y q.1.1), (x q.1.2, y q.1.2)), (x q.2, y q.2))) =
        3 * L - a - b := by
    have h := cond_glue_joint_entropy W0 hW0_nn w hw (fun p => y p.2) y hW0_snd_mass
      (fun p => ((x p.1, y p.1), (x p.2, y p.2))) (fun i => (x i, y i))
      (fun pp => pp.2.2) Prod.snd (fun _ => rfl) (fun _ => rfl)
    have hyW0 : finH W0 (fun p => y p.2) = b :=
      finEntropy_eq_of_same_masses W0 w (fun p => y p.2) y hW0_snd_mass
    change finH WC (fun q => (((x q.1.1, y q.1.1), (x q.1.2, y q.1.2)), (x q.2, y q.2))) =
      finH W0 (fun p => ((x p.1, y p.1), (x p.2, y p.2))) + L - finH W0 (fun p => y p.2) at h
    rw [hW0_joint, hyW0] at h
    linarith
  have hWC_g1g2 : ∀ {α : Type} [DecidableEq α] (f : Fin n × Fin n → α),
      finH WC (fun q => f q.1) = finH W0 f := fun f =>
    finEntropy_eq_of_same_masses WC W0 (fun q => f q.1) f
      (cond_glue_fiber_fst W0 hW0_nn w (fun p => y p.2) y hW0_snd_mass f)
  have hWC_g3 : ∀ {α : Type} [DecidableEq α] (f : Fin n → α),
      finH WC (fun q => f q.2) = finH w f := fun f =>
    finEntropy_eq_of_same_masses WC w (fun q => f q.2) f
      (cond_glue_fiber_snd W0 w hw (fun p => y p.2) y hW0_snd_mass f)
  have hWC_g1 : ∀ {α : Type} [DecidableEq α] (f : Fin n → α),
      finH WC (fun q => f q.1.1) = finH w f := fun f => by
    rw [hWC_g1g2 (fun p => f p.1), hW0_fst f]
  have hWC_g2g3 : ∀ {α : Type} [DecidableEq α] (f : Fin n × Fin n → α),
      finH WC (fun q => f (q.1.2, q.2)) = finH Winf f := by
    intro α _ f
    refine finEntropy_eq_of_same_masses WC Winf (fun q => f (q.1.2, q.2)) f fun z => ?_
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    have hreord :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if f (j, k) = z then WC ((i, j), k) else 0) =
        ∑ j : Fin n, ∑ k : Fin n, if f (j, k) = z then ∑ i : Fin n, WC ((i, j), k) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hjk : f (j, k) = z <;> simp [hjk]
    rw [hreord]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hjk : f (j, k) = z
    · simp only [hjk, ↓reduceIte]
      have hmarg : (∑ i : Fin n, WC ((i, j), k)) = Winf (j, k) := by
        dsimp only [WC, Winf]
        by_cases hy : y j = y k
        · simp only [hy, ↓reduceIte]
          rw [← Finset.sum_div, ← Finset.sum_mul, hW0_snd_mass (y k)]
          have hW0j : (∑ i : Fin n, W0 (i, j)) = w j :=
            cond_glue_marginal_snd w w hw x x (fun _ => rfl) j
          rw [hW0j]
        · simp [hy]
      exact hmarg
    · simp [hjk]
  -- Define μ on WC
  let μ : (Fin n × Fin n) × Fin n → ℝ := fun q => x q.1.1 + (s : ℝ) * y q.1.1 + x q.2 - y q.2
  -- Bound 1: D - I0 <= H_WC(μ)
  have hμ_lb : D - I0 ≤ finH WC μ := by
    let E0 : ℝ := finH W0 (fun p => (x p.1 + (s : ℝ) * y p.1, y p.2))
    have hsub1 := finEntropy_submodular WC hWC_nn hWC_sum
      (fun q => (x q.1.1, y q.1.1))
      (fun q => ((x q.2, y q.2), μ q))
      (fun q => (x q.1.1 + (s : ℝ) * y q.1.1, y q.2))
    have hABC1 :
        finH WC (fun q => ((x q.1.1, y q.1.1), ((x q.2, y q.2), μ q), (x q.1.1 + (s : ℝ) * y q.1.1, y q.2))) =
          3 * L - a - b := by
      rw [← hWC_joint]
      have hle1 :
          finH WC (fun q => ((x q.1.1, y q.1.1), ((x q.2, y q.2), μ q), (x q.1.1 + (s : ℝ) * y q.1.1, y q.2))) ≤
          finH WC (fun q => (((x q.1.1, y q.1.1), (x q.1.2, y q.1.2)), (x q.2, y q.2))) := by
        have hcomp :
            (fun q => ((x q.1.1, y q.1.1), ((x q.2, y q.2), μ q), (x q.1.1 + (s : ℝ) * y q.1.1, y q.2))) =
            (fun t : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
              (t.1.1, (t.2, t.1.1.1 + (s : ℝ) * t.1.1.2 + t.2.1 - t.2.2),
                (t.1.1.1 + (s : ℝ) * t.1.1.2, t.2.2))) ∘
            (fun q => (((x q.1.1, y q.1.1), (x q.1.2, y q.1.2)), (x q.2, y q.2))) := by
          ext q <;> rfl
        rw [hcomp]
        exact finEntropy_comp_le WC hWC_nn _ _
      have hle2 :
          finH WC (fun q => (((x q.1.1, y q.1.1), (x q.1.2, y q.1.2)), (x q.2, y q.2))) ≤
          finH WC (fun q => ((x q.1.1, y q.1.1), ((x q.2, y q.2), μ q), (x q.1.1 + (s : ℝ) * y q.1.1, y q.2))) := by
        have hcongr :
            finH WC (fun q => (((x q.1.1, y q.1.1), (x q.1.2, y q.1.2)), (x q.2, y q.2))) =
            finH WC ((fun t : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
              ((t.1, (t.1.1, t.2.1.1.2)), t.2.1.1)) ∘
              (fun q => ((x q.1.1, y q.1.1), ((x q.2, y q.2), μ q), (x q.1.1 + (s : ℝ) * y q.1.1, y q.2)))) :=
          finEntropy_congr_on_supp WC _ _ fun q hq => by
            rcases hWC_supp q hq with ⟨hx, hy⟩
            simp [hx, hy]
        rw [hcongr]
        exact finEntropy_comp_le WC hWC_nn _ _
      exact le_antisymm hle1 hle2
    have hAC1 :
        finH WC (fun q => ((x q.1.1, y q.1.1), (x q.1.1 + (s : ℝ) * y q.1.1, y q.2))) = 2 * L - a := by
      rw [← hW0_joint, ← hWC_g1g2 (fun p => ((x p.1, y p.1), (x p.2, y p.2)))]
      have hle1 :
          finH WC (fun q => ((x q.1.1, y q.1.1), (x q.1.1 + (s : ℝ) * y q.1.1, y q.2))) ≤
          finH WC (fun q => ((x q.1.1, y q.1.1), (x q.1.2, y q.1.2))) := by
        have hcongr :
            finH WC (fun q => ((x q.1.1, y q.1.1), (x q.1.1 + (s : ℝ) * y q.1.1, y q.2))) =
            finH WC ((fun t : (ℝ × ℝ) × (ℝ × ℝ) => (t.1, (t.1.1 + (s : ℝ) * t.1.2, t.2.2))) ∘
              (fun q => ((x q.1.1, y q.1.1), (x q.1.2, y q.1.2)))) :=
          finEntropy_congr_on_supp WC _ _ fun q hq => by
            rcases hWC_supp q hq with ⟨_, hy⟩
            simp [hy]
        rw [hcongr]
        exact finEntropy_comp_le WC hWC_nn _ _
      have hle2 :
          finH WC (fun q => ((x q.1.1, y q.1.1), (x q.1.2, y q.1.2))) ≤
          finH WC (fun q => ((x q.1.1, y q.1.1), (x q.1.1 + (s : ℝ) * y q.1.1, y q.2))) := by
        have hcongr :
            finH WC (fun q => ((x q.1.1, y q.1.1), (x q.1.2, y q.1.2))) =
            finH WC ((fun t : (ℝ × ℝ) × (ℝ × ℝ) => (t.1, (t.1.1, t.2.2))) ∘
              (fun q => ((x q.1.1, y q.1.1), (x q.1.1 + (s : ℝ) * y q.1.1, y q.2)))) :=
          finEntropy_congr_on_supp WC _ _ fun q hq => by
            rcases hWC_supp q hq with ⟨hx, hy⟩
            simp [hx, hy]
        rw [hcongr]
        exact finEntropy_comp_le WC hWC_nn _ _
      exact le_antisymm hle1 hle2
    have hC1 : finH WC (fun q => (x q.1.1 + (s : ℝ) * y q.1.1, y q.2)) = E0 := by
      dsimp only [E0]
      rw [← hWC_g1g2 (fun p => (x p.1 + (s : ℝ) * y p.1, y p.2))]
      exact finEntropy_congr_on_supp WC _ _ fun q hq => by
        rcases hWC_supp q hq with ⟨_, hy⟩
        simp [hy]
    have hBC1 :
        finH WC (fun q => (((x q.2, y q.2), μ q), (x q.1.1 + (s : ℝ) * y q.1.1, y q.2))) =
        finH WC (fun q => ((x q.1.1 + (s : ℝ) * y q.1.1, μ q), (x q.2, y q.2), x q.2 - y q.2)) :=
      finEntropy_eq_of_ker_eq WC _ _ fun p q => by
        constructor
        · intro h
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          rcases Prod.mk.inj h1 with ⟨h3, hμ⟩
          rcases Prod.mk.inj h3 with ⟨hx3, hy3⟩
          rcases Prod.mk.inj h2 with ⟨hs, _⟩
          simp [hx3, hy3, hμ, hs]
        · intro h
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          rcases Prod.mk.inj h1 with ⟨hs, hμ⟩
          rcases Prod.mk.inj h2 with ⟨h3, _⟩
          rcases Prod.mk.inj h3 with ⟨hx3, hy3⟩
          simp [hx3, hy3, hμ, hs]
    have hsub2 := finEntropy_submodular WC hWC_nn hWC_sum
      (fun q => (x q.1.1 + (s : ℝ) * y q.1.1, μ q))
      (fun q => (x q.2, y q.2))
      (fun q => x q.2 - y q.2)
    have hAC2 :
        finH WC (fun q => ((x q.1.1 + (s : ℝ) * y q.1.1, μ q), x q.2 - y q.2)) =
        finH WC (fun q => (x q.1.1 + (s : ℝ) * y q.1.1, μ q)) :=
      finEntropy_eq_of_ker_eq WC _ _ fun p q => by
        constructor
        · intro h; exact (Prod.mk.inj h).1
        · intro h
          rcases Prod.mk.inj h with ⟨hs, hμ⟩
          refine Prod.ext (Prod.ext hs hμ) ?_
          dsimp only [μ] at hμ
          linarith
    have hBC2 : finH WC (fun q => ((x q.2, y q.2), x q.2 - y q.2)) = L := by
      dsimp only [L]
      rw [← hWC_g3 (fun i => (x i, y i))]
      exact finEntropy_eq_of_ker_eq WC _ _ fun p q => by
        constructor
        · intro h; exact (Prod.mk.inj h).1
        · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩; simp [h1, h2]
    have hC2 : finH WC (fun q => x q.2 - y q.2) = D := hWC_g3 (fun i => x i - y i)
    have hpair := finEntropy_pair_le WC hWC_nn hWC_sum (fun q => x q.1.1 + (s : ℝ) * y q.1.1) μ
    have hHs : finH WC (fun q => x q.1.1 + (s : ℝ) * y q.1.1) = Hs :=
      hWC_g1 (fun i => x i + (s : ℝ) * y i)
    change finH WC (fun q => ((x q.1.1, y q.1.1), ((x q.2, y q.2), μ q), (x q.1.1 + (s : ℝ) * y q.1.1, y q.2))) +
      finH WC (fun q => (x q.1.1 + (s : ℝ) * y q.1.1, y q.2)) ≤
      finH WC (fun q => ((x q.1.1, y q.1.1), (x q.1.1 + (s : ℝ) * y q.1.1, y q.2))) +
      finH WC (fun q => (((x q.2, y q.2), μ q), (x q.1.1 + (s : ℝ) * y q.1.1, y q.2))) at hsub1
    change finH WC (fun q => ((x q.1.1 + (s : ℝ) * y q.1.1, μ q), (x q.2, y q.2), x q.2 - y q.2)) +
      finH WC (fun q => x q.2 - y q.2) ≤
      finH WC (fun q => ((x q.1.1 + (s : ℝ) * y q.1.1, μ q), x q.2 - y q.2)) +
      finH WC (fun q => ((x q.2, y q.2), x q.2 - y q.2)) at hsub2
    change finH WC (fun q => (x q.1.1 + (s : ℝ) * y q.1.1, μ q)) ≤
      finH WC (fun q => x q.1.1 + (s : ℝ) * y q.1.1) + finH WC μ at hpair
    dsimp only [I0, E0, b, Hs] at *
    linarith
  -- Bound 2: L + 2*D - a - b <= H_WC(x₁ - y₁, μ)
  have hDμ_lb : L + 2 * D - a - b ≤ finH WC (fun q => (x q.1.1 - y q.1.1, μ q)) := by
    have hsub1 := finEntropy_submodular WC hWC_nn hWC_sum
      (fun q => ((x q.1.1, y q.1.1), μ q)) (fun q => (x q.2, y q.2)) (fun q => x q.2 - y q.2)
    have hABC1 :
        finH WC (fun q => (((x q.1.1, y q.1.1), μ q), (x q.2, y q.2), x q.2 - y q.2)) = 3 * L - a - b := by
      rw [← hWC_joint]
      have hle1 :
          finH WC (fun q => (((x q.1.1, y q.1.1), μ q), (x q.2, y q.2), x q.2 - y q.2)) ≤
          finH WC (fun q => (((x q.1.1, y q.1.1), (x q.1.2, y q.1.2)), (x q.2, y q.2))) := by
        have hcomp :
            (fun q => (((x q.1.1, y q.1.1), μ q), (x q.2, y q.2), x q.2 - y q.2)) =
            (fun t : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
              ((t.1.1, t.1.1.1 + (s : ℝ) * t.1.1.2 + t.2.1 - t.2.2), t.2, t.2.1 - t.2.2)) ∘
            (fun q => (((x q.1.1, y q.1.1), (x q.1.2, y q.1.2)), (x q.2, y q.2))) := by
          ext q <;> rfl
        rw [hcomp]
        exact finEntropy_comp_le WC hWC_nn _ _
      have hle2 :
          finH WC (fun q => (((x q.1.1, y q.1.1), (x q.1.2, y q.1.2)), (x q.2, y q.2))) ≤
          finH WC (fun q => (((x q.1.1, y q.1.1), μ q), (x q.2, y q.2), x q.2 - y q.2)) := by
        have hcongr :
            finH WC (fun q => (((x q.1.1, y q.1.1), (x q.1.2, y q.1.2)), (x q.2, y q.2))) =
            finH WC ((fun t : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) × ℝ =>
              ((t.1.1, (t.1.1.1, t.2.1.2)), t.2.1)) ∘
              (fun q => (((x q.1.1, y q.1.1), μ q), (x q.2, y q.2), x q.2 - y q.2))) :=
          finEntropy_congr_on_supp WC _ _ fun q hq => by
            rcases hWC_supp q hq with ⟨hx, hy⟩
            simp [hx, hy]
        rw [hcongr]
        exact finEntropy_comp_le WC hWC_nn _ _
      exact le_antisymm hle1 hle2
    have hAC1 :
        finH WC (fun q => (((x q.1.1, y q.1.1), μ q), x q.2 - y q.2)) =
        finH WC (fun q => ((x q.1.1, y q.1.1), μ q)) :=
      finEntropy_eq_of_ker_eq WC _ _ fun p q => by
        constructor
        · intro h; exact (Prod.mk.inj h).1
        · intro h
          rcases Prod.mk.inj h with ⟨h1, hμ⟩
          rcases Prod.mk.inj h1 with ⟨hx1, hy1⟩
          refine Prod.ext (Prod.ext (Prod.ext hx1 hy1) hμ) ?_
          dsimp only [μ] at hμ
          rw [hx1, hy1] at hμ
          dsimp only
          linarith
    have hBC1 : finH WC (fun q => ((x q.2, y q.2), x q.2 - y q.2)) = L := by
      dsimp only [L]
      rw [← hWC_g3 (fun i => (x i, y i))]
      exact finEntropy_eq_of_ker_eq WC _ _ fun p q => by
        constructor
        · intro h; exact (Prod.mk.inj h).1
        · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩; simp [h1, h2]
    have hC1 : finH WC (fun q => x q.2 - y q.2) = D := hWC_g3 (fun i => x i - y i)
    have hsub2 := finEntropy_submodular WC hWC_nn hWC_sum
      (fun q => (x q.1.1, y q.1.1)) μ (fun q => x q.1.1 - y q.1.1)
    have hABC2 :
        finH WC (fun q => ((x q.1.1, y q.1.1), μ q, x q.1.1 - y q.1.1)) =
        finH WC (fun q => ((x q.1.1, y q.1.1), μ q)) :=
      finEntropy_eq_of_ker_eq WC _ _ fun p q => by
        constructor
        · intro h
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext h1 (Prod.mk.inj h2).1
        · intro h
          rcases Prod.mk.inj h with ⟨h1, hμ⟩
          rcases Prod.mk.inj h1 with ⟨hx1, hy1⟩
          simp [hx1, hy1, hμ]
    have hAC2 : finH WC (fun q => ((x q.1.1, y q.1.1), x q.1.1 - y q.1.1)) = L := by
      dsimp only [L]
      rw [← hWC_g1 (fun i => (x i, y i))]
      exact finEntropy_eq_of_ker_eq WC _ _ fun p q => by
        constructor
        · intro h; exact (Prod.mk.inj h).1
        · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩; simp [h1, h2]
    have hBC2 : finH WC (fun q => (μ q, x q.1.1 - y q.1.1)) =
        finH WC (fun q => (x q.1.1 - y q.1.1, μ q)) :=
      finEntropy_eq_of_ker_eq WC _ _ fun p q => by
        constructor <;> (intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1)
    have hC2 : finH WC (fun q => x q.1.1 - y q.1.1) = D := hWC_g1 (fun i => x i - y i)
    change finH WC (fun q => (((x q.1.1, y q.1.1), μ q), (x q.2, y q.2), x q.2 - y q.2)) +
      finH WC (fun q => x q.2 - y q.2) ≤
      finH WC (fun q => (((x q.1.1, y q.1.1), μ q), x q.2 - y q.2)) +
      finH WC (fun q => ((x q.2, y q.2), x q.2 - y q.2)) at hsub1
    change finH WC (fun q => ((x q.1.1, y q.1.1), μ q, x q.1.1 - y q.1.1)) +
      finH WC (fun q => x q.1.1 - y q.1.1) ≤
      finH WC (fun q => ((x q.1.1, y q.1.1), x q.1.1 - y q.1.1)) +
      finH WC (fun q => (μ q, x q.1.1 - y q.1.1)) at hsub2
    linarith
  -- Bound 3: For each (r4, d) ∈ terms4, bound (β - 1) * H_WC(x₁ + r4 y₁, μ)
  have hbranch : ∀ p ∈ terms4,
      (β - 1) * finH WC (fun q => (x q.1.1 + (p.1 : ℝ) * y q.1.1, μ q)) ≤
        (β - 1) * finH w (fun i => x i + (p.1 : ℝ) * y i) +
        ((termsR p.1).map (fun q => q.2 *
          (finH w (fun i => x i + (q.1 : ℝ) * y i) +
            finH w (fun i => x i + ((rDual p.1 q.1 : ℚ) : ℝ) * y i) - Iinf p.1 q.1))).sum -
        (L + D - b) := by
    intro p hp
    have hr4_ne0 : (p.1 : ℝ) ≠ 0 := by exact_mod_cast (hterms4 p hp).2.1
    let lam : ℚ := 1 - s / p.1
    have hlam_ne0 : lam ≠ 0 := by
      intro h0
      have : s / p.1 = 1 := by dsimp only [lam] at h0; linarith
      have : s = p.1 := (div_eq_one_iff_eq (hterms4 p hp).2.1).mp this
      exact (hterms4 p hp).2.2.1 this.symm
    have hlamR_ne0 : (lam : ℝ) ≠ 0 := by exact_mod_cast hlam_ne0
    let ν : Fin n × Fin n → ℝ := fun u => (lam : ℝ) * x u.1 + x u.2 - y u.2
    -- Step 3a: H_WC(x₁ + r4 y₁, μ) <= H(x + r4 y) + H_Winf(ν)
    have hpair_r4 :
        finH WC (fun q => (x q.1.1 + (p.1 : ℝ) * y q.1.1, μ q)) ≤
          finH w (fun i => x i + (p.1 : ℝ) * y i) + finH Winf ν := by
      have hcongr :
          finH WC (fun q => (x q.1.1 + (p.1 : ℝ) * y q.1.1, μ q)) =
          finH WC ((fun u : ℝ × ℝ => (u.1, ((s : ℝ) / (p.1 : ℝ)) * u.1 + u.2)) ∘
            (fun q => (x q.1.1 + (p.1 : ℝ) * y q.1.1, ν (q.1.2, q.2)))) :=
        finEntropy_congr_on_supp WC _ _ fun q hq => by
          rcases hWC_supp q hq with ⟨hx, _⟩
          refine Prod.ext rfl ?_
          dsimp only [Function.comp_apply, μ, ν, lam]
          rw [← hx]
          push_cast
          field_simp [hr4_ne0]
          ring
      have hle1 :
          finH WC (fun q => (x q.1.1 + (p.1 : ℝ) * y q.1.1, μ q)) ≤
          finH WC (fun q => (x q.1.1 + (p.1 : ℝ) * y q.1.1, ν (q.1.2, q.2))) := by
        rw [hcongr]
        exact finEntropy_comp_le WC hWC_nn _ _
      have hle2 := finEntropy_pair_le WC hWC_nn hWC_sum
        (fun q => x q.1.1 + (p.1 : ℝ) * y q.1.1) (fun q => ν (q.1.2, q.2))
      change finH WC (fun q => (x q.1.1 + (p.1 : ℝ) * y q.1.1, ν (q.1.2, q.2))) ≤
        finH WC (fun q => x q.1.1 + (p.1 : ℝ) * y q.1.1) +
        finH WC (fun q => ν (q.1.2, q.2)) at hle2
      rw [hWC_g1 (fun i => x i + (p.1 : ℝ) * y i), hWC_g2g3 ν] at hle2
      exact le_trans hle1 hle2
    -- Step 3b: L + D - b <= H_Winf(x₂ - y₂, ν)
    have hDν : L + D - b ≤ finH Winf (fun u => (x u.2 - y u.2, ν u)) := by
      have hsub := finEntropy_submodular Winf hWinf_nn hWinf_sum
        (fun u => (x u.2, y u.2)) (fun u => (x u.2 - y u.2, ν u)) (fun u => x u.2 - y u.2)
      have hABC : finH Winf (fun u => ((x u.2, y u.2), (x u.2 - y u.2, ν u), x u.2 - y u.2)) = 2 * L - b := by
        rw [← hWinf_joint]
        have hle1 :
            finH Winf (fun u => ((x u.2, y u.2), (x u.2 - y u.2, ν u), x u.2 - y u.2)) ≤
            finH Winf (fun u => ((x u.1, y u.1), (x u.2, y u.2))) := by
          have hcomp :
              (fun u => ((x u.2, y u.2), (x u.2 - y u.2, ν u), x u.2 - y u.2)) =
              (fun t : (ℝ × ℝ) × (ℝ × ℝ) =>
                (t.2, (t.2.1 - t.2.2, (lam : ℝ) * t.1.1 + t.2.1 - t.2.2), t.2.1 - t.2.2)) ∘
              (fun u => ((x u.1, y u.1), (x u.2, y u.2))) := by
            ext u <;> rfl
          rw [hcomp]
          exact finEntropy_comp_le Winf hWinf_nn _ _
        have hle2 :
            finH Winf (fun u => ((x u.1, y u.1), (x u.2, y u.2))) ≤
            finH Winf (fun u => ((x u.2, y u.2), (x u.2 - y u.2, ν u), x u.2 - y u.2)) := by
          have hcongr :
              finH Winf (fun u => ((x u.1, y u.1), (x u.2, y u.2))) =
              finH Winf ((fun t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ =>
                (((t.2.1.2 - t.2.1.1) / (lam : ℝ), t.1.2), t.1)) ∘
                (fun u => ((x u.2, y u.2), (x u.2 - y u.2, ν u), x u.2 - y u.2))) :=
            finEntropy_congr_on_supp Winf _ _ fun u hu => by
              refine Prod.ext (Prod.ext ?_ (hWinf_supp u hu)) rfl
              dsimp only [Function.comp_apply, ν]
              field_simp [hlamR_ne0]
              ring
          rw [hcongr]
          exact finEntropy_comp_le Winf hWinf_nn _ _
        exact le_antisymm hle1 hle2
      have hAC : finH Winf (fun u => ((x u.2, y u.2), x u.2 - y u.2)) = L := by
        dsimp only [L]
        rw [← hWinf_snd (fun i => (x i, y i))]
        exact finEntropy_eq_of_ker_eq Winf _ _ fun u v => by
          constructor
          · intro h; exact (Prod.mk.inj h).1
          · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩; simp [h1, h2]
      have hBC : finH Winf (fun u => ((x u.2 - y u.2, ν u), x u.2 - y u.2)) =
          finH Winf (fun u => (x u.2 - y u.2, ν u)) :=
        finEntropy_eq_of_ker_eq Winf _ _ fun u v => by
          constructor
          · intro h; exact (Prod.mk.inj h).1
          · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩; simp [h1, h2]
      have hC : finH Winf (fun u => x u.2 - y u.2) = D := hWinf_snd (fun i => x i - y i)
      change finH Winf (fun u => ((x u.2, y u.2), (x u.2 - y u.2, ν u), x u.2 - y u.2)) +
        finH Winf (fun u => x u.2 - y u.2) ≤
        finH Winf (fun u => ((x u.2, y u.2), x u.2 - y u.2)) +
        finH Winf (fun u => ((x u.2 - y u.2, ν u), x u.2 - y u.2)) at hsub
      linarith
    -- Step 3c: For each r ∈ termsR p.1, H_Winf(x₂ + r y₂, ν) <= H_Winf(x₁ + r' y₁, x₂ + r y₂)
    have hE_ub : ∀ q ∈ termsR p.1,
        finH Winf (fun u => (x u.2 + (q.1 : ℝ) * y u.2, ν u)) ≤
          finH w (fun i => x i + (q.1 : ℝ) * y i) +
          finH w (fun i => x i + ((rDual p.1 q.1 : ℚ) : ℝ) * y i) - Iinf p.1 q.1 := by
      intro q _
      have hcongr :
          finH Winf (fun u => (x u.2 + (q.1 : ℝ) * y u.2, ν u)) =
          finH Winf ((fun t : ℝ × ℝ => (t.2, t.2 + (lam : ℝ) * t.1)) ∘
            (fun u => (x u.1 + ((rDual p.1 q.1 : ℚ) : ℝ) * y u.1, x u.2 + (q.1 : ℝ) * y u.2))) :=
        finEntropy_congr_on_supp Winf _ _ fun u hu => by
          refine Prod.ext rfl ?_
          dsimp only [Function.comp_apply, ν]
          rw [hWinf_supp u hu]
          have hcancel : (lam : ℝ) * ((rDual p.1 q.1 : ℚ) : ℝ) = -1 - (q.1 : ℝ) := by
            have hq_eq : lam * rDual p.1 q.1 = -1 - q.1 := by
              dsimp only [rDual, lam]
              exact mul_div_cancel₀ _ hlam_ne0
            exact_mod_cast hq_eq
          calc (lam : ℝ) * x u.1 + x u.2 - y u.2
              = x u.2 + (q.1 : ℝ) * y u.2 + (lam : ℝ) * x u.1 + (-1 - (q.1 : ℝ)) * y u.2 := by ring
            _ = x u.2 + (q.1 : ℝ) * y u.2 + (lam : ℝ) * x u.1 + ((lam : ℝ) * ((rDual p.1 q.1 : ℚ) : ℝ)) * y u.2 := by
                  rw [hcancel]
            _ = x u.2 + (q.1 : ℝ) * y u.2 + (lam : ℝ) * (x u.1 + ((rDual p.1 q.1 : ℚ) : ℝ) * y u.2) := by ring
      have hle :
          finH Winf (fun u => (x u.2 + (q.1 : ℝ) * y u.2, ν u)) ≤
          finH Winf (fun u => (x u.1 + ((rDual p.1 q.1 : ℚ) : ℝ) * y u.1, x u.2 + (q.1 : ℝ) * y u.2)) := by
        rw [hcongr]
        exact finEntropy_comp_le Winf hWinf_nn _ _
      dsimp only [Iinf]
      linarith
    -- Step 3d: Apply linAK_cond on Winf with termsR p.1
    let termsROpt : List (Option ℚ × ℝ) := (termsR p.1).map (fun q => (some q.1, q.2))
    have hineqROpt :
        ∀ (m : ℕ) (w' x' y' : Fin m → ℝ) [DecidableEq ℝ],
          (∀ i, 0 ≤ w' i) → (∑ i, w' i) = 1 →
          finH w' (fun i => x' i - y' i) ≤
            (termsROpt.map (fun q => q.2 * finH w' (slopeFun x' y' q.1))).sum := by
      intro m w' x' y' _ hw' hsum'
      dsimp only [termsROpt]
      rw [List.map_map]
      exact hineqR p hp m w' x' y' hw' hsum'
    have hcondR := linAK_cond termsROpt hineqROpt Winf (fun u => x u.2) (fun u => y u.2) ν hWinf_nn
    have hcondR_rhs :
        (termsROpt.map (fun q => q.2 * (finH Winf (fun u => (slopeFun (fun v => x v.2) (fun v => y v.2) q.1 u, ν u)) - finH Winf ν))).sum =
        ((termsR p.1).map (fun q => q.2 * finH Winf (fun u => (x u.2 + (q.1 : ℝ) * y u.2, ν u)))).sum -
          β * finH Winf ν := by
      dsimp only [termsROpt]
      rw [List.map_map]
      have h1 :
          ((termsR p.1).map ((fun q : Option ℚ × ℝ =>
              q.2 * (finH Winf (fun u => (slopeFun (fun v => x v.2) (fun v => y v.2) q.1 u, ν u)) - finH Winf ν)) ∘
            (fun q : ℚ × ℝ => (some q.1, q.2)))).sum =
          ((termsR p.1).map (fun q => q.2 * finH Winf (fun u => (x u.2 + (q.1 : ℝ) * y u.2, ν u)) -
            q.2 * finH Winf ν)).sum := by
        congr 1
        refine List.map_congr_left fun q _ => by simp [slopeFun, mul_sub]
      rw [h1, list_sum_map_sub]
      have h2 : ((termsR p.1).map (fun q => q.2 * finH Winf ν)).sum = β * finH Winf ν := by
        have : ((termsR p.1).map (fun q => q.2 * finH Winf ν)).sum =
            ((termsR p.1).map (fun q => finH Winf ν * q.2)).sum := by
          congr 1
          refine List.map_congr_left fun q _ => mul_comm _ _
        rw [this, list_sum_map_mul_const, hsumR p hp, mul_comm]
      rw [h2]
    rw [hcondR_rhs] at hcondR
    have hsumR_ub :
        ((termsR p.1).map (fun q => q.2 * finH Winf (fun u => (x u.2 + (q.1 : ℝ) * y u.2, ν u)))).sum ≤
        ((termsR p.1).map (fun q => q.2 *
          (finH w (fun i => x i + (q.1 : ℝ) * y i) +
            finH w (fun i => x i + ((rDual p.1 q.1 : ℚ) : ℝ) * y i) - Iinf p.1 q.1))).sum :=
      list_sum_map_le (termsR p.1) _ _ fun q hq =>
        mul_le_mul_of_nonneg_left (hE_ub q hq) (htermsR p hp q hq).2.2
    have hmul_pair : (β - 1) * finH WC (fun q => (x q.1.1 + (p.1 : ℝ) * y q.1.1, μ q)) ≤
        (β - 1) * finH w (fun i => x i + (p.1 : ℝ) * y i) + (β - 1) * finH Winf ν := by
      have := mul_le_mul_of_nonneg_left hpair_r4 (by linarith : 0 ≤ β - 1)
      linarith
    linarith
  -- Apply linAK_cond on WC with terms4
  let terms4Opt : List (Option ℚ × ℝ) := terms4.map (fun p => (some p.1, p.2))
  have hineq4Opt :
      ∀ (m : ℕ) (w' x' y' : Fin m → ℝ) [DecidableEq ℝ],
        (∀ i, 0 ≤ w' i) → (∑ i, w' i) = 1 →
        finH w' (fun i => x' i - y' i) ≤
          (terms4Opt.map (fun p => p.2 * finH w' (slopeFun x' y' p.1))).sum := by
    intro m w' x' y' _ hw' hsum'
    dsimp only [terms4Opt]
    rw [List.map_map]
    exact hineq4 m w' x' y' hw' hsum'
  have hcond4 := linAK_cond terms4Opt hineq4Opt WC (fun q => x q.1.1) (fun q => y q.1.1) μ hWC_nn
  have hcond4_rhs :
      (terms4Opt.map (fun p => p.2 * (finH WC (fun q => (slopeFun (fun v => x v.1.1) (fun v => y v.1.1) p.1 q, μ q)) - finH WC μ))).sum =
      (terms4.map (fun p => p.2 * finH WC (fun q => (x q.1.1 + (p.1 : ℝ) * y q.1.1, μ q)))).sum -
        β * finH WC μ := by
    dsimp only [terms4Opt]
    rw [List.map_map]
    have h1 :
        (terms4.map ((fun p : Option ℚ × ℝ =>
            p.2 * (finH WC (fun q => (slopeFun (fun v => x v.1.1) (fun v => y v.1.1) p.1 q, μ q)) - finH WC μ)) ∘
          (fun p : ℚ × ℝ => (some p.1, p.2)))).sum =
        (terms4.map (fun p => p.2 * finH WC (fun q => (x q.1.1 + (p.1 : ℝ) * y q.1.1, μ q)) -
          p.2 * finH WC μ)).sum := by
      congr 1
      refine List.map_congr_left fun p _ => by simp [slopeFun, mul_sub]
    rw [h1, list_sum_map_sub]
    have h2 : (terms4.map (fun p => p.2 * finH WC μ)).sum = β * finH WC μ := by
      have : (terms4.map (fun p => p.2 * finH WC μ)).sum =
          (terms4.map (fun p => finH WC μ * p.2)).sum := by
        congr 1
        refine List.map_congr_left fun p _ => mul_comm _ _
      rw [this, list_sum_map_mul_const, hsum4, mul_comm]
    rw [h2]
  rw [hcond4_rhs] at hcond4
  -- Multiply hcond4 by (β - 1) and substitute hbranch, hDμ_lb, hμ_lb
  have hcond4_mul :
      (β - 1) * finH WC (fun q => (x q.1.1 - y q.1.1, μ q)) + (β - 1) ^ 2 * finH WC μ ≤
      (terms4.map (fun p => p.2 * ((β - 1) * finH WC (fun q => (x q.1.1 + (p.1 : ℝ) * y q.1.1, μ q))))).sum := by
    have h1 : (β - 1) * (finH WC (fun q => (x q.1.1 - y q.1.1, μ q)) + (β - 1) * finH WC μ) ≤
        (β - 1) * (terms4.map (fun p => p.2 * finH WC (fun q => (x q.1.1 + (p.1 : ℝ) * y q.1.1, μ q)))).sum :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [← list_sum_map_mul_const] at h1
    have hcomm :
        (terms4.map (fun p => (β - 1) * (p.2 * finH WC (fun q => (x q.1.1 + (p.1 : ℝ) * y q.1.1, μ q))))).sum =
        (terms4.map (fun p => p.2 * ((β - 1) * finH WC (fun q => (x q.1.1 + (p.1 : ℝ) * y q.1.1, μ q))))).sum := by
      congr 1
      refine List.map_congr_left fun p _ => by ring
    rw [hcomm] at h1
    linarith
  have hsum4_ub :
      (terms4.map (fun p => p.2 * ((β - 1) * finH WC (fun q => (x q.1.1 + (p.1 : ℝ) * y q.1.1, μ q))))).sum ≤
      (β - 1) * (terms4.map (fun p => p.2 * finH w (fun i => x i + (p.1 : ℝ) * y i))).sum +
      (terms4.map (fun p => p.2 * ((termsR p.1).map (fun q => q.2 *
        (finH w (fun i => x i + (q.1 : ℝ) * y i) +
          finH w (fun i => x i + ((rDual p.1 q.1 : ℚ) : ℝ) * y i)))).sum)).sum -
      (terms4.map (fun p => p.2 * ((termsR p.1).map (fun q => q.2 * Iinf p.1 q.1)).sum)).sum -
      β * (L + D - b) := by
    have hle := list_sum_map_le terms4 _ _ fun p hp =>
      mul_le_mul_of_nonneg_left (hbranch p hp) (hterms4 p hp).2.2.2
    have hsplit :
        (terms4.map (fun p => p.2 * ((β - 1) * finH w (fun i => x i + (p.1 : ℝ) * y i) +
          ((termsR p.1).map (fun q => q.2 *
            (finH w (fun i => x i + (q.1 : ℝ) * y i) +
              finH w (fun i => x i + ((rDual p.1 q.1 : ℚ) : ℝ) * y i) - Iinf p.1 q.1))).sum -
          (L + D - b)))).sum =
        (β - 1) * (terms4.map (fun p => p.2 * finH w (fun i => x i + (p.1 : ℝ) * y i))).sum +
        (terms4.map (fun p => p.2 * ((termsR p.1).map (fun q => q.2 *
          (finH w (fun i => x i + (q.1 : ℝ) * y i) +
            finH w (fun i => x i + ((rDual p.1 q.1 : ℚ) : ℝ) * y i)))).sum)).sum -
        (terms4.map (fun p => p.2 * ((termsR p.1).map (fun q => q.2 * Iinf p.1 q.1)).sum)).sum -
        β * (L + D - b) := by
      have hsub_in : ∀ p : ℚ × ℝ,
          ((termsR p.1).map (fun q => q.2 *
            (finH w (fun i => x i + (q.1 : ℝ) * y i) +
              finH w (fun i => x i + ((rDual p.1 q.1 : ℚ) : ℝ) * y i) - Iinf p.1 q.1))).sum =
          ((termsR p.1).map (fun q => q.2 *
            (finH w (fun i => x i + (q.1 : ℝ) * y i) +
              finH w (fun i => x i + ((rDual p.1 q.1 : ℚ) : ℝ) * y i)))).sum -
          ((termsR p.1).map (fun q => q.2 * Iinf p.1 q.1)).sum := by
        intro p
        rw [← list_sum_map_sub]
        congr 1
        refine List.map_congr_left fun q _ => by ring
      have heq1 :
          (terms4.map (fun p => p.2 * ((β - 1) * finH w (fun i => x i + (p.1 : ℝ) * y i) +
            ((termsR p.1).map (fun q => q.2 *
              (finH w (fun i => x i + (q.1 : ℝ) * y i) +
                finH w (fun i => x i + ((rDual p.1 q.1 : ℚ) : ℝ) * y i) - Iinf p.1 q.1))).sum -
            (L + D - b)))).sum =
          (terms4.map (fun p =>
            (((β - 1) * (p.2 * finH w (fun i => x i + (p.1 : ℝ) * y i)) +
              p.2 * ((termsR p.1).map (fun q => q.2 *
                (finH w (fun i => x i + (q.1 : ℝ) * y i) +
                  finH w (fun i => x i + ((rDual p.1 q.1 : ℚ) : ℝ) * y i)))).sum) -
              p.2 * ((termsR p.1).map (fun q => q.2 * Iinf p.1 q.1)).sum) -
              (L + D - b) * p.2)).sum := by
        congr 1
        refine List.map_congr_left fun p _ => by rw [hsub_in p]; ring
      rw [heq1, list_sum_map_sub, list_sum_map_sub, list_sum_map_add,
        list_sum_map_mul_const, list_sum_map_mul_const, hsum4]
      ring
    linarith
  have hLHS_lb :
      (β - 1) * (L + 2 * D - a - b) + (β - 1) ^ 2 * (D - I0) ≤
      (β - 1) * finH WC (fun q => (x q.1.1 - y q.1.1, μ q)) + (β - 1) ^ 2 * finH WC μ := by
    have h1 := mul_le_mul_of_nonneg_left hDμ_lb (by linarith : 0 ≤ β - 1)
    have h2 := mul_le_mul_of_nonneg_left hμ_lb (sq_nonneg (β - 1))
    linarith
  have hLD_comb : (β ^ 2 + 3 * β - 2) * D ≤ (2 * β - 1) * L + (β ^ 2 + β - 1) * D := by
    nlinarith [hDL, hβ1]
  dsimp only [a, b, D] at *
  nlinarith

private lemma corner_step_triple {β : ℝ} (hβ1 : 1 < β) (hβ : LinAK β)
    (t : ℚ × ℚ × ℚ) (ht : ValidTriple t) :
    ∃ (slopes : List (ℚ × ℝ)) (children : List ((ℚ × ℚ × ℚ) × ℝ)),
      (∀ p ∈ slopes, p.1 ≠ -1 ∧ 0 ≤ p.2) ∧
      (slopes.map Prod.snd).sum = 3 * β ^ 2 + 2 * β - 2 ∧
      (∀ q ∈ children, ValidTriple q.1 ∧ 0 ≤ q.2) ∧
      (children.map Prod.snd).sum = β ^ 2 ∧
      ∀ (n : ℕ) (w x y : Fin n → ℝ) [DecidableEq ℝ],
        (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        (β ^ 2 + 3 * β - 2) * finH w (fun i => x i - y i) +
          (children.map (fun q => q.2 * tripleI w x y q.1)).sum ≤
          (slopes.map (fun p => p.2 * finH w (fun i => x i + (p.1 : ℝ) * y i))).sum +
          (β - 1) ^ 2 * tripleI w x y t := by
  rcases t with ⟨r₁, r₂, r₃⟩
  rcases ht with ⟨hr₁1, hr₂1, hr₃1, hr12, hr13, hr23⟩
  have h1r₁ : (1 : ℚ) + r₁ ≠ 0 := fun h => hr₁1 (by linarith)
  have h1r₂ : (1 : ℚ) + r₂ ≠ 0 := fun h => hr₂1 (by linarith)
  have h1r₃ : (1 : ℚ) + r₃ ≠ 0 := fun h => hr₃1 (by linarith)
  have hr21_ne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr12.symm
  have hr23_ne : r₂ - r₃ ≠ 0 := sub_ne_zero.mpr hr23
  let s : ℚ := (1 + r₂) * (r₃ - r₁) / ((1 + r₁) * (r₂ - r₃))
  let pole : ℚ := -(1 + r₂) / (1 + r₁)
  let φ : ℚ → ℚ := fun u => (r₁ * (1 + r₂) + u * r₂ * (1 + r₁)) / ((1 + r₂) + u * (1 + r₁))
  have hφ_den : ∀ u : ℚ, u ≠ pole → (1 + r₂) + u * (1 + r₁) ≠ 0 := by
    intro u hu h0
    apply hu
    dsimp only [pole]
    field_simp [h1r₁]
    linarith
  have hφ_ne_neg1 : ∀ u : ℚ, u ≠ -1 → u ≠ pole → φ u ≠ -1 := by
    intro u hu1 hup h0
    have hden := hφ_den u hup
    have hmul := (div_eq_iff hden).mp h0
    have hfac : (1 + r₁) * (1 + r₂) * (1 + u) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h12 | hu'
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact h1r₁ h1
      · exact h1r₂ h2
    · exact hu1 (by linarith)
  have hφ_ne_r₂ : ∀ u : ℚ, u ≠ pole → φ u ≠ r₂ := by
    intro u hup h0
    have hden := hφ_den u hup
    have hmul := (div_eq_iff hden).mp h0
    have hfac : (1 + r₂) * (r₂ - r₁) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact h1r₂ h1
    · exact hr21_ne h2
  have hφ_inj : ∀ u v : ℚ, u ≠ pole → v ≠ pole → φ u = φ v → u = v := by
    intro u v hup hvp h0
    have hdu := hφ_den u hup
    have hdv := hφ_den v hvp
    have hmul : (r₁ * (1 + r₂) + u * r₂ * (1 + r₁)) * ((1 + r₂) + v * (1 + r₁)) =
        (r₁ * (1 + r₂) + v * r₂ * (1 + r₁)) * ((1 + r₂) + u * (1 + r₁)) := by
      have h1 := (div_eq_div_iff hdu hdv).mp h0
      exact h1
    have hfac : (1 + r₁) * (1 + r₂) * (r₂ - r₁) * (u - v) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h123 | huv
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact False.elim (h1r₁ h1)
        · exact False.elim (h1r₂ h2)
      · exact False.elim (hr21_ne h3)
    · linarith
  -- Choose terms4 avoiding {0, s, pole}
  rcases linAK_avoid hβ ({0, s, pole} : Finset ℚ) with ⟨terms4, hterms4, hsum4, hineq4⟩
  -- For each r4, choose termsR r4 avoiding {-s/r4, pole, -1 - (1 - s/r4)*pole, -1/(2 - s/r4)}
  let F_r : ℚ → Finset ℚ := fun r4 =>
    {-s / r4, pole, -1 - (1 - s / r4) * pole, -1 / (2 - s / r4)}
  let termsR : ℚ → List (ℚ × ℝ) := fun r4 => Classical.choose (linAK_avoid hβ (F_r r4))
  have htermsR_spec : ∀ r4 : ℚ,
      (∀ q ∈ termsR r4, q.1 ≠ -1 ∧ q.1 ∉ F_r r4 ∧ 0 ≤ q.2) ∧
      ((termsR r4).map Prod.snd).sum = β ∧
      ∀ (n : ℕ) (w x y : Fin n → ℝ) [DecidableEq ℝ],
        (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        finH w (fun i => x i - y i) ≤
          ((termsR r4).map (fun q => q.2 * finH w (fun i => x i + (q.1 : ℝ) * y i))).sum :=
    fun r4 => Classical.choose_spec (linAK_avoid hβ (F_r r4))
  let rDual : ℚ → ℚ → ℚ := fun r4 r => (-1 - r) / (1 - s / r4)
  let slopes : List (ℚ × ℝ) :=
    [(r₁, β - 1), (r₂, 2 * β - 1)] ++
    terms4.map (fun p => (φ p.1, (β - 1) * p.2)) ++
    terms4.flatMap (fun p => (termsR p.1).map (fun q => (φ q.1, p.2 * q.2))) ++
    terms4.flatMap (fun p => (termsR p.1).map (fun q => (φ (rDual p.1 q.1), p.2 * q.2)))
  let children : List ((ℚ × ℚ × ℚ) × ℝ) :=
    terms4.flatMap (fun p => (termsR p.1).map (fun q => ((r₂, φ q.1, φ (rDual p.1 q.1)), p.2 * q.2)))
  have hdual_props : ∀ p ∈ terms4, ∀ q ∈ termsR p.1,
      rDual p.1 q.1 ≠ -1 ∧ rDual p.1 q.1 ≠ pole ∧ q.1 ≠ rDual p.1 q.1 := by
    intro p hp q hq
    have hp_notF := (hterms4 p hp).2.1
    have hr4_ne0 : p.1 ≠ 0 := fun h => hp_notF (by simp [h])
    have hr4_nes : p.1 ≠ s := fun h => hp_notF (by simp [h])
    have hlam : (1 : ℚ) - s / p.1 ≠ 0 := by
      intro h0
      have : s / p.1 = 1 := by linarith
      exact hr4_nes ((div_eq_one_iff_eq hr4_ne0).mp this).symm
    have hq_notF := (htermsR_spec p.1).1 q hq
    have hq_ne1 : q.1 ≠ -s / p.1 := fun h => hq_notF.2.1 (by simp [F_r, h])
    have hq_ne2 : q.1 ≠ -1 - (1 - s / p.1) * pole := fun h => hq_notF.2.1 (by simp [F_r, h])
    have hq_ne3 : q.1 ≠ -1 / (2 - s / p.1) := fun h => hq_notF.2.1 (by simp [F_r, h])
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have hmul := (div_eq_iff hlam).mp h0
      have : q.1 = -s / p.1 := by rw [neg_div]; linarith
      exact hq_ne1 this
    · intro h0
      have hmul := (div_eq_iff hlam).mp h0
      have : q.1 = -1 - (1 - s / p.1) * pole := by linarith [mul_comm pole (1 - s / p.1)]
      exact hq_ne2 this
    · intro h0
      have hmul := (div_eq_iff hlam).mp h0.symm
      have hlin : (2 - s / p.1) * q.1 = -1 := by linarith
      by_cases h2 : (2 : ℚ) - s / p.1 = 0
      · rw [h2, zero_mul] at hlin; norm_num at hlin
      · exact hq_ne3 (eq_div_of_mul_eq h2 (by rw [mul_comm]; exact hlin))
  refine ⟨slopes, children, ?_, ?_, ?_, ?_, ?_⟩
  · -- All slopes are ≠ -1 and have weight ≥ 0
    intro u hu
    simp only [slopes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_flatMap] at hu
    rcases hu with (((rfl | rfl) | ⟨p, hp, rfl⟩) | ⟨p, hp, q, hq, rfl⟩) | ⟨p, hp, q, hq, rfl⟩
    · exact ⟨hr₁1, by linarith⟩
    · exact ⟨hr₂1, by linarith⟩
    · have hpF := (hterms4 p hp).2.1
      have hp_pole : p.1 ≠ pole := fun h => hpF (by simp [h])
      exact ⟨hφ_ne_neg1 p.1 (hterms4 p hp).1 hp_pole, mul_nonneg (by linarith) (hterms4 p hp).2.2⟩
    · have hqS := (htermsR_spec p.1).1 q hq
      have hq_pole : q.1 ≠ pole := fun h => hqS.2.1 (by simp [F_r, h])
      exact ⟨hφ_ne_neg1 q.1 hqS.1 hq_pole, mul_nonneg (hterms4 p hp).2.2 hqS.2.2⟩
    · have hd := hdual_props p hp q hq
      have hqS := (htermsR_spec p.1).1 q hq
      exact ⟨hφ_ne_neg1 (rDual p.1 q.1) hd.1 hd.2.1, mul_nonneg (hterms4 p hp).2.2 hqS.2.2⟩
  · -- Sum of slope weights = 3*β^2 + 2*β - 2
    simp only [slopes, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, List.map_map]
    have h1 : (terms4.map ((Prod.snd : ℚ × ℝ → ℝ) ∘ fun p => (φ p.1, (β - 1) * p.2))).sum =
        (β - 1) * β := by
      have : (terms4.map ((Prod.snd : ℚ × ℝ → ℝ) ∘ fun p => (φ p.1, (β - 1) * p.2))).sum =
          (terms4.map (fun p => (β - 1) * p.2)).sum := rfl
      rw [this, list_sum_map_mul_const, hsum4]
    have h2 : ((terms4.flatMap (fun p => (termsR p.1).map (fun q => (φ q.1, p.2 * q.2)))).map Prod.snd).sum =
        β ^ 2 := by
      rw [list_sum_map_flatMap]
      have hcongr :
          (terms4.map (fun p => (((termsR p.1).map (fun q => (φ q.1, p.2 * q.2))).map Prod.snd).sum)).sum =
          (terms4.map (fun p => β * p.2)).sum := by
        congr 1
        refine List.map_congr_left fun p _ => ?_
        rw [List.map_map]
        have : ((termsR p.1).map ((Prod.snd : ℚ × ℝ → ℝ) ∘ fun q => (φ q.1, p.2 * q.2))).sum =
            ((termsR p.1).map (fun q => p.2 * q.2)).sum := rfl
        rw [this, list_sum_map_mul_const, (htermsR_spec p.1).2.1, mul_comm]
      rw [hcongr, list_sum_map_mul_const, hsum4]
      ring
    have h3 : ((terms4.flatMap (fun p => (termsR p.1).map (fun q => (φ (rDual p.1 q.1), p.2 * q.2)))).map Prod.snd).sum =
        β ^ 2 := by
      rw [list_sum_map_flatMap]
      have hcongr :
          (terms4.map (fun p => (((termsR p.1).map (fun q => (φ (rDual p.1 q.1), p.2 * q.2))).map Prod.snd).sum)).sum =
          (terms4.map (fun p => β * p.2)).sum := by
        congr 1
        refine List.map_congr_left fun p _ => ?_
        rw [List.map_map]
        have : ((termsR p.1).map ((Prod.snd : ℚ × ℝ → ℝ) ∘ fun q => (φ (rDual p.1 q.1), p.2 * q.2))).sum =
            ((termsR p.1).map (fun q => p.2 * q.2)).sum := rfl
        rw [this, list_sum_map_mul_const, (htermsR_spec p.1).2.1, mul_comm]
      rw [hcongr, list_sum_map_mul_const, hsum4]
      ring
    rw [h1, h2, h3]
    ring
  · -- Every child triple is valid with weight ≥ 0
    intro u hu
    simp only [children, List.mem_flatMap, List.mem_map] at hu
    rcases hu with ⟨p, hp, q, hq, rfl⟩
    have hqS := (htermsR_spec p.1).1 q hq
    have hq_pole : q.1 ≠ pole := fun h => hqS.2.1 (by simp [F_r, h])
    have hd := hdual_props p hp q hq
    refine ⟨⟨hr₂1, hφ_ne_neg1 q.1 hqS.1 hq_pole, hφ_ne_neg1 (rDual p.1 q.1) hd.1 hd.2.1,
      (hφ_ne_r₂ q.1 hq_pole).symm, (hφ_ne_r₂ (rDual p.1 q.1) hd.2.1).symm,
      fun heq => hd.2.2 (hφ_inj q.1 (rDual p.1 q.1) hq_pole hd.2.1 heq)⟩,
      mul_nonneg (hterms4 p hp).2.2 hqS.2.2⟩
  · -- Sum of child weights = β^2
    dsimp only [children]
    rw [list_sum_map_flatMap]
    have hcongr :
        (terms4.map (fun p => (((termsR p.1).map (fun q => ((r₂, φ q.1, φ (rDual p.1 q.1)), p.2 * q.2))).map Prod.snd).sum)).sum =
        (terms4.map (fun p => β * p.2)).sum := by
      congr 1
      refine List.map_congr_left fun p _ => ?_
      rw [List.map_map]
      have : ((termsR p.1).map ((Prod.snd : (ℚ × ℚ × ℚ) × ℝ → ℝ) ∘ fun q => ((r₂, φ q.1, φ (rDual p.1 q.1)), p.2 * q.2))).sum =
          ((termsR p.1).map (fun q => p.2 * q.2)).sum := rfl
      rw [this, list_sum_map_mul_const, (htermsR_spec p.1).2.1, mul_comm]
    rw [hcongr, list_sum_map_mul_const, hsum4]
    ring
  · -- Main inequality for any (n, w, x, y)
    intro n w x y _ hw hsum
    have h1r₁R : (1 : ℝ) + (r₁ : ℝ) ≠ 0 := by exact_mod_cast h1r₁
    have h1r₂R : (1 : ℝ) + (r₂ : ℝ) ≠ 0 := by exact_mod_cast h1r₂
    have hr21R : (r₂ : ℝ) - (r₁ : ℝ) ≠ 0 := by exact_mod_cast hr21_ne
    have hr23R : (r₂ : ℝ) - (r₃ : ℝ) ≠ 0 := by exact_mod_cast hr23_ne
    let cU : ℝ := (1 + (r₂ : ℝ)) / ((r₂ : ℝ) - (r₁ : ℝ))
    let cV : ℝ := (1 + (r₁ : ℝ)) / ((r₂ : ℝ) - (r₁ : ℝ))
    have hcU : cU ≠ 0 := div_ne_zero h1r₂R hr21R
    have hcV : cV ≠ 0 := div_ne_zero h1r₁R hr21R
    let U : Fin n → ℝ := fun i => cU * (x i + (r₁ : ℝ) * y i)
    let V : Fin n → ℝ := fun i => cV * (x i + (r₂ : ℝ) * y i)
    have hUV : (fun i => U i - V i) = (fun i => x i - y i) := by
      ext i; dsimp only [U, V, cU, cV]; field_simp [hr21R]; ring
    have hU_comb : ∀ u : ℚ, u ≠ pole →
        ∃ c : ℝ, c ≠ 0 ∧ (fun i => U i + (u : ℝ) * V i) = (fun i => c * (x i + (φ u : ℝ) * y i)) := by
      intro u hup
      have hdenQ := hφ_den u hup
      have hdenR : (1 + (r₂ : ℝ)) + (u : ℝ) * (1 + (r₁ : ℝ)) ≠ 0 := by exact_mod_cast hdenQ
      refine ⟨((1 + (r₂ : ℝ)) + (u : ℝ) * (1 + (r₁ : ℝ))) / ((r₂ : ℝ) - (r₁ : ℝ)),
        div_ne_zero hdenR hr21R, ?_⟩
      ext i
      dsimp only [U, V, cU, cV, φ]
      push_cast
      field_simp [hr21R, hdenR]
      ring
    have hUs : (fun i => U i + (s : ℝ) * V i) =
        (fun i => ((1 + (r₂ : ℝ)) / ((r₂ : ℝ) - (r₃ : ℝ))) * (x i + (r₃ : ℝ) * y i)) := by
      ext i
      dsimp only [U, V, cU, cV, s]
      push_cast
      field_simp [hr21R, h1r₁R, hr23R]
      ring
    have hcs : (1 + (r₂ : ℝ)) / ((r₂ : ℝ) - (r₃ : ℝ)) ≠ 0 := div_ne_zero h1r₂R hr23R
    have hcan := corner_step_canonical w U V hw hsum hβ1 s terms4
      (fun p hp => ⟨(hterms4 p hp).1, fun h => (hterms4 p hp).2.1 (by simp [h]),
        fun h => (hterms4 p hp).2.1 (by simp [h]), (hterms4 p hp).2.2⟩)
      hsum4 hineq4 termsR
      (fun p _ q hq => ⟨(htermsR_spec p.1).1 q hq |>.1,
        fun h => ((htermsR_spec p.1).1 q hq).2.1 (by simp [F_r, h]),
        ((htermsR_spec p.1).1 q hq).2.2⟩)
      (fun p _ => (htermsR_spec p.1).2.1)
      (fun p _ => (htermsR_spec p.1).2.2)
    -- Rewrite U, V entropies and glue weights back to x, y
    have hW0_eq : (fun p : Fin n × Fin n =>
        if U p.1 = U p.2 then w p.1 * w p.2 / (∑ i ∈ Finset.univ.filter (fun i => U i = U p.1), w i) else 0) =
        glueWeight w x y r₁ := by
      ext p
      dsimp only [glueWeight, U]
      have hker : ∀ i j : Fin n, cU * (x i + (r₁ : ℝ) * y i) = cU * (x j + (r₁ : ℝ) * y j) ↔
          x i + (r₁ : ℝ) * y i = x j + (r₁ : ℝ) * y j := fun _ _ => mul_right_inj' hcU
      by_cases h : x p.1 + (r₁ : ℝ) * y p.1 = x p.2 + (r₁ : ℝ) * y p.2
      · simp only [h, ↓reduceIte]
        congr 2
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hker i p.2
      · have h' : cU * (x p.1 + (r₁ : ℝ) * y p.1) ≠ cU * (x p.2 + (r₁ : ℝ) * y p.2) := fun hc => h ((hker _ _).mp hc)
        simp [h, h']
    have hWinf_eq : (fun p : Fin n × Fin n =>
        if V p.1 = V p.2 then w p.1 * w p.2 / (∑ i ∈ Finset.univ.filter (fun i => V i = V p.1), w i) else 0) =
        glueWeight w x y r₂ := by
      ext p
      dsimp only [glueWeight, V]
      have hker : ∀ i j : Fin n, cV * (x i + (r₂ : ℝ) * y i) = cV * (x j + (r₂ : ℝ) * y j) ↔
          x i + (r₂ : ℝ) * y i = x j + (r₂ : ℝ) * y j := fun _ _ => mul_right_inj' hcV
      by_cases h : x p.1 + (r₂ : ℝ) * y p.1 = x p.2 + (r₂ : ℝ) * y p.2
      · simp only [h, ↓reduceIte]
        congr 2
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hker i p.2
      · have h' : cV * (x p.1 + (r₂ : ℝ) * y p.1) ≠ cV * (x p.2 + (r₂ : ℝ) * y p.2) := fun hc => h ((hker _ _).mp hc)
        simp [h, h']
    have hHU : finH w U = finH w (fun i => x i + (r₁ : ℝ) * y i) := finH_scale_eq w _ cU hcU
    have hHV : finH w V = finH w (fun i => x i + (r₂ : ℝ) * y i) := finH_scale_eq w _ cV hcV
    have hHUs : finH w (fun i => U i + (s : ℝ) * V i) = finH w (fun i => x i + (r₃ : ℝ) * y i) := by
      rw [hUs]; exact finH_scale_eq w _ _ hcs
    have hI0_eq :
        finH w V + finH w (fun i => U i + (s : ℝ) * V i) -
          finH (fun p : Fin n × Fin n =>
            if U p.1 = U p.2 then w p.1 * w p.2 / (∑ i ∈ Finset.univ.filter (fun i => U i = U p.1), w i) else 0)
            (fun p => (U p.1 + (s : ℝ) * V p.1, V p.2)) =
        tripleI w x y (r₁, r₂, r₃) := by
      rw [hW0_eq, hHV, hHUs]
      unfold tripleI
      congr 1
      have hpair_eq :
          (fun p : Fin n × Fin n => (U p.1 + (s : ℝ) * V p.1, V p.2)) =
          (fun p : Fin n × Fin n => (((1 + (r₂ : ℝ)) / ((r₂ : ℝ) - (r₃ : ℝ))) * (x p.1 + (r₃ : ℝ) * y p.1),
            cV * (x p.2 + (r₂ : ℝ) * y p.2))) := by
        ext p
        · exact congrFun hUs p.1
        · rfl
      rw [hpair_eq]
      exact finEntropy_eq_of_ker_eq _ _ _ fun p q => by
        simp [mul_right_inj' hcs, mul_right_inj' hcV]
    have hH_slope : ∀ u : ℚ, u ≠ pole →
        finH w (fun i => U i + (u : ℝ) * V i) = finH w (fun i => x i + (φ u : ℝ) * y i) := by
      intro u hup
      rcases hU_comb u hup with ⟨c, hc, hcomb⟩
      rw [hcomb]
      exact finH_scale_eq w _ c hc
    have hIinf_eq : ∀ p ∈ terms4, ∀ q ∈ termsR p.1,
        (finH w (fun i => U i + (q.1 : ℝ) * V i) +
          finH w (fun i => U i + ((rDual p.1 q.1 : ℚ) : ℝ) * V i) -
          finH (fun p : Fin n × Fin n =>
            if V p.1 = V p.2 then w p.1 * w p.2 / (∑ i ∈ Finset.univ.filter (fun i => V i = V p.1), w i) else 0)
            (fun u => (U u.1 + ((rDual p.1 q.1 : ℚ) : ℝ) * V u.1, U u.2 + (q.1 : ℝ) * V u.2))) =
        tripleI w x y (r₂, φ q.1, φ (rDual p.1 q.1)) := by
      intro p hp q hq
      have hq_pole : q.1 ≠ pole := fun h => ((htermsR_spec p.1).1 q hq).2.1 (by simp [F_r, h])
      have hd_pole : rDual p.1 q.1 ≠ pole := (hdual_props p hp q hq).2.1
      rw [hWinf_eq, hH_slope q.1 hq_pole, hH_slope (rDual p.1 q.1) hd_pole]
      unfold tripleI
      congr 1
      rcases hU_comb q.1 hq_pole with ⟨c1, hc1, hcomb1⟩
      rcases hU_comb (rDual p.1 q.1) hd_pole with ⟨c2, hc2, hcomb2⟩
      have hpair_eq :
          (fun u : Fin n × Fin n => (U u.1 + ((rDual p.1 q.1 : ℚ) : ℝ) * V u.1, U u.2 + (q.1 : ℝ) * V u.2)) =
          (fun u : Fin n × Fin n => (c2 * (x u.1 + (φ (rDual p.1 q.1) : ℝ) * y u.1),
            c1 * (x u.2 + (φ q.1 : ℝ) * y u.2))) := by
        ext u
        · exact congrFun hcomb2 u.1
        · exact congrFun hcomb1 u.2
      rw [hpair_eq]
      exact finEntropy_eq_of_ker_eq _ _ _ fun u v => by
        simp [mul_right_inj' hc1, mul_right_inj' hc2]
    -- Match LHS and RHS of hcan with slopes and children
    dsimp only at hcan
    rw [hI0_eq, hUV, hHU, hHV] at hcan
    have hchild_sum :
        (children.map (fun q => q.2 * tripleI w x y q.1)).sum =
        (terms4.map (fun p => p.2 * ((termsR p.1).map (fun q => q.2 *
          (finH w (fun i => U i + (q.1 : ℝ) * V i) +
            finH w (fun i => U i + ((rDual p.1 q.1 : ℚ) : ℝ) * V i) -
            finH (fun p : Fin n × Fin n =>
              if V p.1 = V p.2 then w p.1 * w p.2 / (∑ i ∈ Finset.univ.filter (fun i => V i = V p.1), w i) else 0)
              (fun u => (U u.1 + ((rDual p.1 q.1 : ℚ) : ℝ) * V u.1, U u.2 + (q.1 : ℝ) * V u.2))))).sum)).sum := by
      dsimp only [children]
      rw [list_sum_map_flatMap]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      rw [List.map_map, ← list_sum_map_mul_const]
      congr 1
      refine List.map_congr_left fun q hq => ?_
      dsimp only [Function.comp_apply]
      rw [hIinf_eq p hp q hq, mul_assoc]
    have hslopes_sum :
        (slopes.map (fun p => p.2 * finH w (fun i => x i + (p.1 : ℝ) * y i))).sum =
        (β - 1) * finH w (fun i => x i + (r₁ : ℝ) * y i) +
        (2 * β - 1) * finH w (fun i => x i + (r₂ : ℝ) * y i) +
        (β - 1) * (terms4.map (fun p => p.2 * finH w (fun i => U i + (p.1 : ℝ) * V i))).sum +
        (terms4.map (fun p => p.2 * ((termsR p.1).map (fun q => q.2 *
          (finH w (fun i => U i + (q.1 : ℝ) * V i) +
            finH w (fun i => U i + ((rDual p.1 q.1 : ℚ) : ℝ) * V i)))).sum)).sum := by
      simp only [slopes, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, List.map_map]
      have ht4 :
          (terms4.map ((fun p : ℚ × ℝ => p.2 * finH w (fun i => x i + (p.1 : ℝ) * y i)) ∘
            fun p => (φ p.1, (β - 1) * p.2))).sum =
          (β - 1) * (terms4.map (fun p => p.2 * finH w (fun i => U i + (p.1 : ℝ) * V i))).sum := by
        rw [← list_sum_map_mul_const]
        congr 1
        refine List.map_congr_left fun p hp => ?_
        have hp_pole : p.1 ≠ pole := fun h => (hterms4 p hp).2.1 (by simp [h])
        dsimp only [Function.comp_apply]
        rw [hH_slope p.1 hp_pole]
        ring
      have htR12 :
          ((terms4.flatMap (fun p => (termsR p.1).map (fun q => (φ q.1, p.2 * q.2)))).map
            (fun p => p.2 * finH w (fun i => x i + (p.1 : ℝ) * y i))).sum +
          ((terms4.flatMap (fun p => (termsR p.1).map (fun q => (φ (rDual p.1 q.1), p.2 * q.2)))).map
            (fun p => p.2 * finH w (fun i => x i + (p.1 : ℝ) * y i))).sum =
          (terms4.map (fun p => p.2 * ((termsR p.1).map (fun q => q.2 *
            (finH w (fun i => U i + (q.1 : ℝ) * V i) +
              finH w (fun i => U i + ((rDual p.1 q.1 : ℚ) : ℝ) * V i)))).sum)).sum := by
        rw [list_sum_map_flatMap, list_sum_map_flatMap, ← list_sum_map_add]
        congr 1
        refine List.map_congr_left fun p hp => ?_
        rw [List.map_map, List.map_map, ← list_sum_map_add, ← list_sum_map_mul_const]
        congr 1
        refine List.map_congr_left fun q hq => ?_
        have hq_pole : q.1 ≠ pole := fun h => ((htermsR_spec p.1).1 q hq).2.1 (by simp [F_r, h])
        have hd_pole : rDual p.1 q.1 ≠ pole := (hdual_props p hp q hq).2.1
        dsimp only [Function.comp_apply]
        rw [hH_slope q.1 hq_pole, hH_slope (rDual p.1 q.1) hd_pole]
        ring
      rw [ht4]
      linarith [htR12]
    dsimp only [rDual] at hchild_sum hslopes_sum
    linarith

private lemma expand_frontier {β : ℝ} (hβ1 : 1 < β) (hβ : LinAK β)
    (F : List ((ℚ × ℚ × ℚ) × ℝ))
    (hF : ∀ q ∈ F, ValidTriple q.1 ∧ 0 ≤ q.2) :
    let ρ : ℝ := β ^ 2 / (β - 1) ^ 2
    ∃ (stepSlopes : List (ℚ × ℝ)) (nextF : List ((ℚ × ℚ × ℚ) × ℝ)),
      (∀ p ∈ stepSlopes, p.1 ≠ -1 ∧ 0 ≤ p.2) ∧
      (stepSlopes.map Prod.snd).sum = (3 * β ^ 2 + 2 * β - 2) * (F.map Prod.snd).sum ∧
      (∀ q ∈ nextF, ValidTriple q.1 ∧ 0 ≤ q.2) ∧
      (nextF.map Prod.snd).sum = ρ * (F.map Prod.snd).sum ∧
      ∀ (n : ℕ) (w x y : Fin n → ℝ) [DecidableEq ℝ],
        (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        (F.map Prod.snd).sum * (β ^ 2 + 3 * β - 2) * finH w (fun i => x i - y i) +
          (β - 1) ^ 2 * (nextF.map (fun q => q.2 * tripleI w x y q.1)).sum ≤
          (stepSlopes.map (fun p => p.2 * finH w (fun i => x i + (p.1 : ℝ) * y i))).sum +
          (β - 1) ^ 2 * (F.map (fun q => q.2 * tripleI w x y q.1)).sum := by
  intro ρ
  have hβ1_pos : 0 < β - 1 := by linarith
  have hsq_pos : 0 < (β - 1) ^ 2 := sq_pos_of_pos hβ1_pos
  induction F with
  | nil =>
    refine ⟨[], [], by simp, by simp, by simp, by simp, ?_⟩
    intro n w x y _ _ _
    simp
  | cons a tl ih =>
    rcases a with ⟨t, wt⟩
    have ha := hF (t, wt) (by simp)
    rcases ih (fun q hq => hF q (by simp [hq])) with
      ⟨tlSlopes, tlNext, htlS, htlS_sum, htlN, htlN_sum, htlIneq⟩
    rcases corner_step_triple hβ1 hβ t ha.1 with
      ⟨s_t, ch_t, hs_t, hs_t_sum, hch_t, hch_t_sum, hineq_t⟩
    refine ⟨s_t.map (fun p => (p.1, wt * p.2)) ++ tlSlopes,
      ch_t.map (fun q => (q.1, wt * q.2 / (β - 1) ^ 2)) ++ tlNext,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · rcases List.mem_map.mp hp1 with ⟨u, hu, rfl⟩
        exact ⟨(hs_t u hu).1, mul_nonneg ha.2 (hs_t u hu).2⟩
      · exact htlS p hp2
    · simp only [List.map_append, List.sum_append, List.map_map, List.map_cons, List.sum_cons]
      have h1 : (s_t.map ((Prod.snd : ℚ × ℝ → ℝ) ∘ fun p => (p.1, wt * p.2))).sum =
          wt * (3 * β ^ 2 + 2 * β - 2) := by
        have : (s_t.map ((Prod.snd : ℚ × ℝ → ℝ) ∘ fun p => (p.1, wt * p.2))).sum =
            (s_t.map (fun p => wt * p.2)).sum := rfl
        rw [this, list_sum_map_mul_const, hs_t_sum]
      rw [h1, htlS_sum]
      ring
    · intro q hq
      rcases List.mem_append.mp hq with hq1 | hq2
      · rcases List.mem_map.mp hq1 with ⟨u, hu, rfl⟩
        exact ⟨(hch_t u hu).1, div_nonneg (mul_nonneg ha.2 (hch_t u hu).2) hsq_pos.le⟩
      · exact htlN q hq2
    · simp only [List.map_append, List.sum_append, List.map_map, List.map_cons, List.sum_cons]
      have h1 : (ch_t.map ((Prod.snd : (ℚ × ℚ × ℚ) × ℝ → ℝ) ∘ fun q => (q.1, wt * q.2 / (β - 1) ^ 2))).sum =
          wt * β ^ 2 / (β - 1) ^ 2 := by
        have : (ch_t.map ((Prod.snd : (ℚ × ℚ × ℚ) × ℝ → ℝ) ∘ fun q => (q.1, wt * q.2 / (β - 1) ^ 2))).sum =
            (ch_t.map (fun q => (wt * q.2) / (β - 1) ^ 2)).sum := rfl
        rw [this, list_sum_map_div_const, list_sum_map_mul_const, hch_t_sum]
      rw [h1, htlN_sum]
      dsimp only [ρ]
      ring
    · intro n w x y _ hw hsum
      have ht_mul := mul_le_mul_of_nonneg_left (hineq_t n w x y hw hsum) ha.2
      have htl_step := htlIneq n w x y hw hsum
      simp only [List.map_append, List.sum_append, List.map_map, List.map_cons, List.sum_cons]
      have hs_eq :
          (s_t.map ((fun p : ℚ × ℝ => p.2 * finH w (fun i => x i + (p.1 : ℝ) * y i)) ∘
            fun p => (p.1, wt * p.2))).sum =
          wt * (s_t.map (fun p => p.2 * finH w (fun i => x i + (p.1 : ℝ) * y i))).sum := by
        rw [← list_sum_map_mul_const]
        congr 1
        refine List.map_congr_left fun p _ => by dsimp only [Function.comp_apply]; ring
      have hch_eq :
          (β - 1) ^ 2 * (ch_t.map ((fun q : (ℚ × ℚ × ℚ) × ℝ => q.2 * tripleI w x y q.1) ∘
            fun q => (q.1, wt * q.2 / (β - 1) ^ 2))).sum =
          wt * (ch_t.map (fun q => q.2 * tripleI w x y q.1)).sum := by
        rw [← list_sum_map_mul_const, ← list_sum_map_mul_const]
        congr 1
        refine List.map_congr_left fun q _ => by
          dsimp only [Function.comp_apply]
          field_simp [hsq_pos.ne']
      rw [hs_eq, mul_add, hch_eq]
      linarith

private lemma corner_telescope {β : ℝ} (hβ1 : 1 < β) (hβ : LinAK β) (M : ℕ) :
    let ρ : ℝ := β ^ 2 / (β - 1) ^ 2
    let t₀ : ℚ × ℚ × ℚ := (0, 1, 2)
    ∃ (accSlopes : List (ℚ × ℝ)) (frontier : List ((ℚ × ℚ × ℚ) × ℝ)),
      (∀ p ∈ accSlopes, p.1 ≠ -1 ∧ 0 ≤ p.2) ∧
      (accSlopes.map Prod.snd).sum = (3 * β ^ 2 + 2 * β - 2) * (∑ k ∈ Finset.range M, ρ ^ k) ∧
      (∀ q ∈ frontier, ValidTriple q.1 ∧ 0 ≤ q.2) ∧
      (frontier.map Prod.snd).sum = ρ ^ M ∧
      ∀ (n : ℕ) (w x y : Fin n → ℝ) [DecidableEq ℝ],
        (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        (∑ k ∈ Finset.range M, ρ ^ k) * (β ^ 2 + 3 * β - 2) * finH w (fun i => x i - y i) +
          (β - 1) ^ 2 * (frontier.map (fun q => q.2 * tripleI w x y q.1)).sum ≤
          (accSlopes.map (fun p => p.2 * finH w (fun i => x i + (p.1 : ℝ) * y i))).sum +
          (β - 1) ^ 2 * tripleI w x y t₀ := by
  intro ρ t₀
  have ht₀ : ValidTriple t₀ := by
    dsimp only [ValidTriple, t₀]
    norm_num
  induction M with
  | zero =>
    refine ⟨[], [(t₀, 1)], by simp, by simp, ?_, by simp, ?_⟩
    · intro q hq
      simp only [List.mem_singleton] at hq
      rw [hq]
      exact ⟨ht₀, zero_le_one⟩
    · intro n w x y _ _ _
      simp
  | succ M ih =>
    rcases ih with ⟨accS, front, haccS, haccS_sum, hfront, hfront_sum, hih⟩
    rcases expand_frontier hβ1 hβ front hfront with
      ⟨stepS, nextF, hstepS, hstepS_sum, hnextF, hnextF_sum, hstepIneq⟩
    refine ⟨accS ++ stepS, nextF, ?_, ?_, hnextF, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact haccS p h1
      · exact hstepS p h2
    · rw [List.map_append, List.sum_append, haccS_sum, hstepS_sum, hfront_sum,
        Finset.sum_range_succ]
      ring
    · rw [hnextF_sum, hfront_sum]
      dsimp only [ρ]
      rw [pow_succ']
      ring
    · intro n w x y _ hw hsum
      have h1 := hih n w x y hw hsum
      have h2 := hstepIneq n w x y hw hsum
      rw [hfront_sum] at h2
      rw [List.map_append, List.sum_append, Finset.sum_range_succ]
      linarith

private lemma linAK_corner_step {β η : ℝ} (hβ1 : 1 < β) (hβ : LinAK β) (hη : 0 < η) :
    LinAK ((3 * β ^ 2 + 2 * β - 2) / (β ^ 2 + 3 * β - 2) + η) := by
  have hden_pos : 0 < β ^ 2 + 3 * β - 2 := by nlinarith
  have hsq_pos : 0 < (β - 1) ^ 2 := sq_pos_of_pos (by linarith)
  rcases exists_nat_gt (2 * (β - 1) ^ 2 / (η * (β ^ 2 + 3 * β - 2))) with ⟨M₀, hM₀⟩
  let M : ℕ := max M₀ 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 1 ≤ M := le_max_right M₀ 1
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  have hM_gt : 2 * (β - 1) ^ 2 / (η * (β ^ 2 + 3 * β - 2)) < (M : ℝ) :=
    lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_left M₀ 1)
  let ρ : ℝ := β ^ 2 / (β - 1) ^ 2
  have hρ_ge1 : 1 ≤ ρ := by
    dsimp only [ρ]
    rw [one_le_div hsq_pos]
    nlinarith
  let SM : ℝ := ∑ k ∈ Finset.range M, ρ ^ k
  have hSM_ge : (M : ℝ) ≤ SM := by
    dsimp only [SM]
    calc
      (M : ℝ) = ∑ _k ∈ Finset.range M, (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.range M, ρ ^ k := Finset.sum_le_sum fun k _ => one_le_pow₀ hρ_ge1
  have hSM_pos : 0 < SM := lt_of_lt_of_le hM_pos hSM_ge
  have hSMden_pos : 0 < SM * (β ^ 2 + 3 * β - 2) := mul_pos hSM_pos hden_pos
  have herr_le : 2 * (β - 1) ^ 2 / (SM * (β ^ 2 + 3 * β - 2)) ≤ η := by
    rw [div_le_iff₀ hSMden_pos]
    have h1 : 2 * (β - 1) ^ 2 < (M : ℝ) * (η * (β ^ 2 + 3 * β - 2)) :=
      (div_lt_iff₀ (mul_pos hη hden_pos)).mp hM_gt
    have h2 : (M : ℝ) * (η * (β ^ 2 + 3 * β - 2)) ≤ SM * (η * (β ^ 2 + 3 * β - 2)) :=
      mul_le_mul_of_nonneg_right hSM_ge (mul_nonneg hη.le hden_pos.le)
    linarith
  rcases corner_telescope hβ1 hβ M with ⟨accS, front, haccS, haccS_sum, hfront, _, htele⟩
  have hlin_raw : LinAK ((3 * β ^ 2 + 2 * β - 2) / (β ^ 2 + 3 * β - 2) +
      2 * (β - 1) ^ 2 / (SM * (β ^ 2 + 3 * β - 2))) := by
    let allTerms : List (Option ℚ × ℝ) :=
      accS.map (fun p => (some p.1, p.2 / (SM * (β ^ 2 + 3 * β - 2)))) ++
      [(some 1, (β - 1) ^ 2 / (SM * (β ^ 2 + 3 * β - 2))),
       (some 2, (β - 1) ^ 2 / (SM * (β ^ 2 + 3 * β - 2)))]
    refine ⟨allTerms, ?_, ?_, ?_⟩
    · intro p hp
      simp only [allTerms, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with ⟨u, hu, rfl⟩ | rfl | rfl
      · exact ⟨fun h => (haccS u hu).1 (Option.some.inj h),
          div_nonneg (haccS u hu).2 hSMden_pos.le⟩
      · exact ⟨by norm_num, div_nonneg hsq_pos.le hSMden_pos.le⟩
      · exact ⟨by norm_num, div_nonneg hsq_pos.le hSMden_pos.le⟩
    · simp only [allTerms, List.map_append, List.sum_append, List.map_map, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have h1 : (accS.map ((Prod.snd : Option ℚ × ℝ → ℝ) ∘
          fun p => (some p.1, p.2 / (SM * (β ^ 2 + 3 * β - 2))))).sum =
          (3 * β ^ 2 + 2 * β - 2) / (β ^ 2 + 3 * β - 2) := by
        have : (accS.map ((Prod.snd : Option ℚ × ℝ → ℝ) ∘
            fun p => (some p.1, p.2 / (SM * (β ^ 2 + 3 * β - 2))))).sum =
            (accS.map (fun p => p.2 / (SM * (β ^ 2 + 3 * β - 2)))).sum := rfl
        rw [this, list_sum_map_div_const, haccS_sum]
        change (3 * β ^ 2 + 2 * β - 2) * SM / (SM * (β ^ 2 + 3 * β - 2)) = _
        field_simp [hSM_pos.ne', hden_pos.ne']
      rw [h1]
      ring
    · intro n w x y _ hw hsum
      have htel := htele n w x y hw hsum
      have hfront_nn : 0 ≤ (front.map (fun q => q.2 * tripleI w x y q.1)).sum := by
        have hzero : (0 : ℝ) = (front.map (fun _ => (0 : ℝ))).sum := by
          induction front with
          | nil => simp
          | cons _ _ ih => simp
        rw [hzero]
        exact list_sum_map_le front _ _ fun q hq =>
          mul_nonneg (hfront q hq).2 (tripleI_nonneg w x y hw hsum q.1)
      have ht0_le := tripleI_le w x y hw hsum (0, 1, 2)
      have hdrop :
          SM * (β ^ 2 + 3 * β - 2) * finH w (fun i => x i - y i) ≤
            (accS.map (fun p => p.2 * finH w (fun i => x i + (p.1 : ℝ) * y i))).sum +
            (β - 1) ^ 2 * finH w (fun i => x i + ((1 : ℚ) : ℝ) * y i) +
            (β - 1) ^ 2 * finH w (fun i => x i + ((2 : ℚ) : ℝ) * y i) := by
        have hmul_f : 0 ≤ (β - 1) ^ 2 * (front.map (fun q => q.2 * tripleI w x y q.1)).sum :=
          mul_nonneg hsq_pos.le hfront_nn
        have hmul_t0 := mul_le_mul_of_nonneg_left ht0_le hsq_pos.le
        change SM * (β ^ 2 + 3 * β - 2) * finH w (fun i => x i - y i) + _ ≤ _ at htel
        linarith
      have hgoal_rhs :
          (allTerms.map (fun p => p.2 * finH w (slopeFun x y p.1))).sum =
          ((accS.map (fun p => p.2 * finH w (fun i => x i + (p.1 : ℝ) * y i))).sum +
            (β - 1) ^ 2 * finH w (fun i => x i + ((1 : ℚ) : ℝ) * y i) +
            (β - 1) ^ 2 * finH w (fun i => x i + ((2 : ℚ) : ℝ) * y i)) /
          (SM * (β ^ 2 + 3 * β - 2)) := by
        simp only [allTerms, List.map_append, List.sum_append, List.map_map, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have h1 : (accS.map ((fun p : Option ℚ × ℝ => p.2 * finH w (slopeFun x y p.1)) ∘
            fun p => (some p.1, p.2 / (SM * (β ^ 2 + 3 * β - 2))))).sum =
            (accS.map (fun p => p.2 * finH w (fun i => x i + (p.1 : ℝ) * y i))).sum /
              (SM * (β ^ 2 + 3 * β - 2)) := by
          rw [← list_sum_map_div_const]
          congr 1
          refine List.map_congr_left fun p _ => by simp [slopeFun, div_mul_eq_mul_div]
        rw [h1]
        simp only [slopeFun]
        ring
      rw [hgoal_rhs]
      exact (le_div_iff₀ hSMden_pos).mpr (by linarith)
  exact linAK_mono (by linarith) hlin_raw

/-! ### Part 3: Projective / Mobius elimination of the infinite slope and unconditional cubic threshold -/

private lemma entropy_scale_eq {n : ℕ} (w f : Fin n → ℝ) (c : ℝ) (hc : c ≠ 0) :
    OMA.S_aist_arithmetic_kakeya_conjecture.entropy w (fun i => c * f i) =
      OMA.S_aist_arithmetic_kakeya_conjecture.entropy w f := by
  classical
  rw [entropy_eq_fin, entropy_eq_fin]
  exact finEntropy_eq_of_ker_eq w (fun i => c * f i) f (fun i j => mul_right_inj' hc)

private lemma exists_nat_gt_finset_rat (S : Finset ℚ) : ∃ q : ℕ, ∀ s ∈ S, s < (q : ℚ) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S _ ih =>
    rcases ih with ⟨q₁, hq₁⟩
    rcases exists_nat_gt a with ⟨q₂, hq₂⟩
    refine ⟨max q₁ q₂, fun s hs => ?_⟩
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact lt_of_lt_of_le hq₂ (by exact_mod_cast le_max_right q₁ q₂)
    · exact lt_of_lt_of_le (hq₁ s hs') (by exact_mod_cast le_max_left q₁ q₂)

private lemma mobius_eliminate_infinity_slope (slopes : Finset ℚ) (ε : ℝ)
    (_hne : slopes.Nonempty) (hneg1 : (-1 : ℚ) ∉ slopes)
    (hinf : ∀ (n : ℕ) (w x y : Fin n → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      OMA.S_aist_arithmetic_kakeya_conjecture.entropy w (fun i => x i - y i) ≤
        (1 + ε) * OMA.S_aist_arithmetic_kakeya_conjecture.entropy w y ∨
      ∃ r ∈ slopes, OMA.S_aist_arithmetic_kakeya_conjecture.entropy w (fun i => x i - y i) ≤
        (1 + ε) * OMA.S_aist_arithmetic_kakeya_conjecture.entropy w (fun i => x i + (r : ℝ) * y i)) :
    ∃ slopes' : Finset ℚ, slopes'.Nonempty ∧ (-1 : ℚ) ∉ slopes' ∧
      ∀ (n : ℕ) (w x y : Fin n → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        ∃ r ∈ slopes', OMA.S_aist_arithmetic_kakeya_conjecture.entropy w (fun i => x i - y i) ≤
          (1 + ε) * OMA.S_aist_arithmetic_kakeya_conjecture.entropy w (fun i => x i + (r : ℝ) * y i) := by
  let bad : Finset ℚ := slopes.image (fun r => -(1 + r)⁻¹)
  rcases exists_nat_gt_finset_rat bad with ⟨q₀, hq₀⟩
  let q : ℕ := max q₀ 1
  have hq_pos : (0 : ℚ) < (q : ℚ) := by
    have : 1 ≤ q := le_max_right q₀ 1
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  have hq_denom : ∀ r ∈ slopes, (1 : ℚ) + (q : ℚ) * (1 + r) ≠ 0 := by
    intro r hr hzero
    have h1r : (1 : ℚ) + r ≠ 0 := by
      intro h0
      have hr1 : r = -1 := by linarith
      exact hneg1 (hr1 ▸ hr)
    have hlt : -(1 + r)⁻¹ < (q : ℚ) := by
      have h1 : -(1 + r)⁻¹ < (q₀ : ℚ) := hq₀ _ (Finset.mem_image_of_mem _ hr)
      exact lt_of_lt_of_le h1 (by exact_mod_cast le_max_left q₀ 1)
    have hq_eq : (q : ℚ) = -(1 + r)⁻¹ := by
      have : (q : ℚ) * (1 + r) = -1 := by linarith
      field_simp [h1r]
      linarith
    linarith
  let slopes' : Finset ℚ :=
    insert (((q : ℚ) + 1) / (q : ℚ))
      (slopes.image (fun r => (r + (q : ℚ) * (1 + r)) / (1 + (q : ℚ) * (1 + r))))
  refine ⟨slopes', Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro hmem
    rcases Finset.mem_insert.mp hmem with heq | himg
    · have : (0 : ℚ) < ((q : ℚ) + 1) / (q : ℚ) := div_pos (by linarith) hq_pos
      linarith
    · rcases Finset.mem_image.mp himg with ⟨r, hr, heq⟩
      have hden := hq_denom r hr
      have h1r : (1 : ℚ) + r ≠ 0 := by
        intro h0
        have hr1 : r = -1 := by linarith
        exact hneg1 (hr1 ▸ hr)
      have hmul : r + (q : ℚ) * (1 + r) = -(1 + (q : ℚ) * (1 + r)) := by
        have := (div_eq_iff hden).mp heq
        linarith
      have hfac : (1 + r) * (1 + 2 * (q : ℚ)) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h0
      · exact h1r h0
      · linarith
  · intro n w x y hw hsum
    let U : Fin n → ℝ := fun i => (1 + (q : ℝ)) * x i + (q : ℝ) * y i
    let V : Fin n → ℝ := fun i => (q : ℝ) * x i + ((q : ℝ) + 1) * y i
    have hUV : (fun i => U i - V i) = (fun i => x i - y i) := by
      ext i; dsimp only [U, V]; ring
    rcases hinf n w U V hw hsum with hy | ⟨r, hr, hbound⟩
    · refine ⟨((q : ℚ) + 1) / (q : ℚ), Finset.mem_insert_self _ _, ?_⟩
      rw [hUV] at hy
      have hVeq : V = (fun i => (q : ℝ) * (x i + ((((q : ℚ) + 1) / (q : ℚ) : ℚ) : ℝ) * y i)) := by
        ext i
        have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
        dsimp only [V]
        push_cast
        field_simp [hqR]
      rw [hVeq, entropy_scale_eq w _ (q : ℝ) (by exact_mod_cast hq_pos.ne')] at hy
      exact hy
    · refine ⟨(r + (q : ℚ) * (1 + r)) / (1 + (q : ℚ) * (1 + r)),
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr), ?_⟩
      rw [hUV] at hbound
      have hdenQ := hq_denom r hr
      have hdenR : (1 : ℝ) + (q : ℝ) * (1 + (r : ℝ)) ≠ 0 := by exact_mod_cast hdenQ
      have hcomb :
          (fun i => U i + (r : ℝ) * V i) =
            (fun i => (1 + (q : ℝ) * (1 + (r : ℝ))) *
              (x i + ((((r + (q : ℚ) * (1 + r)) / (1 + (q : ℚ) * (1 + r)) : ℚ) : ℝ) * y i))) := by
        ext i
        dsimp only [U, V]
        push_cast
        field_simp [hdenR]
        ring
      rw [hcomb, entropy_scale_eq w _ _ hdenR] at hbound
      exact hbound

private lemma linAK_of_cubic_pos (γ : ℝ) (hγ1 : 1 < γ)
    (hpoly : 0 < γ ^ 3 - 4 * γ + 2) : LinAK γ := by
  by_cases h2 : 2 ≤ γ
  · exact linAK_mono h2 linAK_base
  · push Not at h2
    have hγ_gt : (3 : ℝ) / 2 < γ := by
      by_contra hle
      push Not at hle
      have hfac : γ ^ 3 - 4 * γ + 2 = (γ - 1) * (γ ^ 2 + γ - 3) - 1 := by ring
      nlinarith
    let Pγ : ℝ := γ ^ 3 - 4 * γ + 2
    let Δ : ℝ := Pγ / 16
    have hΔ_pos : 0 < Δ := by dsimp only [Δ, Pγ]; linarith
    have hstep_drop : ∀ k : ℕ, LinAK γ ∨ ∃ β : ℝ, γ ≤ β ∧ β ≤ 2 - (k : ℝ) * Δ ∧ LinAK β := by
      intro k
      induction k with
      | zero =>
        right
        exact ⟨2, h2.le, by simp, linAK_base⟩
      | succ k ih =>
        rcases ih with hdone | ⟨β, hβ_ge, hβ_le, hlinβ⟩
        · exact Or.inl hdone
        · have hβ1 : 1 < β := lt_of_lt_of_le hγ1 hβ_ge
          have hβ_le2 : β ≤ 2 := by
            have : (0 : ℝ) ≤ (k : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg k) hΔ_pos.le
            linarith
          have hPβ : Pγ ≤ β ^ 3 - 4 * β + 2 := by
            have hdiff : (β ^ 3 - 4 * β + 2) - Pγ = (β - γ) * (β ^ 2 + β * γ + γ ^ 2 - 4) := by
              dsimp only [Pγ]; ring
            have hquad : 0 ≤ β ^ 2 + β * γ + γ ^ 2 - 4 := by nlinarith
            nlinarith [mul_nonneg (sub_nonneg.mpr hβ_ge) hquad]
          have hden_pos : 0 < β ^ 2 + 3 * β - 2 := by nlinarith
          have hden_le8 : β ^ 2 + 3 * β - 2 ≤ 8 := by nlinarith
          let β' : ℝ := (3 * β ^ 2 + 2 * β - 2) / (β ^ 2 + 3 * β - 2) + Δ
          have hlinβ' : LinAK β' := linAK_corner_step hβ1 hlinβ hΔ_pos
          have hdrop : β' ≤ β - Δ := by
            have hdiff : β - (3 * β ^ 2 + 2 * β - 2) / (β ^ 2 + 3 * β - 2) =
                (β ^ 3 - 4 * β + 2) / (β ^ 2 + 3 * β - 2) := by
              rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hden_pos.ne']
              ring
            have hge2Δ : 2 * Δ ≤ (β ^ 3 - 4 * β + 2) / (β ^ 2 + 3 * β - 2) := by
              rw [le_div_iff₀ hden_pos]
              dsimp only [Δ]
              nlinarith
            dsimp only [β']
            linarith
          by_cases hdone' : β' ≤ γ
          · exact Or.inl (linAK_mono hdone' hlinβ')
          · push Not at hdone'
            right
            refine ⟨β', hdone'.le, ?_, hlinβ'⟩
            push_cast
            linarith
    rcases exists_nat_gt (2 / Δ) with ⟨k, hk⟩
    have hkΔ : 2 < (k : ℝ) * Δ := (div_lt_iff₀ hΔ_pos).mp hk
    rcases hstep_drop k with hdone | ⟨β, hβ_ge, hβ_le, _⟩
    · exact hdone
    · linarith

private lemma main_of_cubic_pos (ε : ℝ) (hε : 0 < ε)
    (hpoly : 0 < (1 + ε) ^ 3 - 4 * (1 + ε) + 2) :
    ∃ slopes : Finset ℚ, slopes.Nonempty ∧ (-1 : ℚ) ∉ slopes ∧
      ∀ (n : ℕ) (weight x y : Fin n → ℝ),
        (∀ i, 0 ≤ weight i) → (∑ i, weight i) = 1 →
        ∃ r ∈ slopes, OMA.S_aist_arithmetic_kakeya_conjecture.entropy weight (fun i => x i - y i) ≤
          (1 + ε) * OMA.S_aist_arithmetic_kakeya_conjecture.entropy weight
            (fun i => x i + (r : ℝ) * y i) := by
  have hlin : LinAK (1 + ε) := linAK_of_cubic_pos (1 + ε) (by linarith) hpoly
  rcases linAK_avoid hlin ∅ with ⟨terms, hterms, hsum_w, hineq⟩
  let slopes : Finset ℚ := (terms.map Prod.fst).toFinset
  have hne : slopes.Nonempty := by
    cases hterms_eq : terms with
    | nil =>
      rw [hterms_eq] at hsum_w
      simp at hsum_w
      linarith
    | cons a tl =>
      refine ⟨a.1, ?_⟩
      simp [slopes, hterms_eq]
  have hneg1 : (-1 : ℚ) ∉ slopes := by
    intro hmem
    simp only [slopes, List.mem_toFinset, List.mem_map] at hmem
    rcases hmem with ⟨p, hp, heq⟩
    exact (hterms p hp).1 heq
  refine ⟨slopes, hne, hneg1, ?_⟩
  intro n w x y hw hsum
  classical
  rcases Finset.exists_max_image slopes (fun r => finH w (fun i => x i + (r : ℝ) * y i)) hne with
    ⟨r₀, hr₀, hmax⟩
  refine ⟨r₀, hr₀, ?_⟩
  rw [entropy_eq_fin, entropy_eq_fin]
  change finH w (fun i => x i - y i) ≤ (1 + ε) * finH w (fun i => x i + (r₀ : ℝ) * y i)
  have hbound := hineq n w x y hw hsum
  have hsum_le :
      (terms.map (fun p => p.2 * finH w (fun i => x i + (p.1 : ℝ) * y i))).sum ≤
        (1 + ε) * finH w (fun i => x i + (r₀ : ℝ) * y i) := by
    have h1 :
        (terms.map (fun p => p.2 * finH w (fun i => x i + (p.1 : ℝ) * y i))).sum ≤
        (terms.map (fun p => p.2 * finH w (fun i => x i + (r₀ : ℝ) * y i))).sum := by
      refine list_sum_map_le terms _ _ fun p hp => ?_
      have hp_mem : p.1 ∈ slopes := by
        simp only [slopes, List.mem_toFinset, List.mem_map]
        exact ⟨p, hp, rfl⟩
      exact mul_le_mul_of_nonneg_left (hmax p.1 hp_mem) (hterms p hp).2.2
    have h2 :
        (terms.map (fun p => p.2 * finH w (fun i => x i + (r₀ : ℝ) * y i))).sum =
        (1 + ε) * finH w (fun i => x i + (r₀ : ℝ) * y i) := by
      have : (terms.map (fun p => p.2 * finH w (fun i => x i + (r₀ : ℝ) * y i))).sum =
          (terms.map (fun p => finH w (fun i => x i + (r₀ : ℝ) * y i) * p.2)).sum := by
        congr 1
        refine List.map_congr_left fun p _ => mul_comm _ _
      rw [this, list_sum_map_mul_const, hsum_w, mul_comm]
    linarith
  exact le_trans hbound hsum_le

/-! ### Part 4: Freiman isomorphism theorem (real-valued -> integer-valued random variables) -/

private lemma int_base_unique (B : ℤ) (hB : 1 < B) :
    ∀ (d : ℕ) (c : Fin d → ℤ),
      (∀ k : Fin d, |c k| < B) →
      (∑ k : Fin d, c k * B ^ (k : ℕ)) = 0 →
      ∀ k : Fin d, c k = 0 := by
  intro d
  induction d with
  | zero => intro c _ _ k; exact Fin.elim0 k
  | succ d ih =>
    intro c hlt hsum
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
    have hsum' : c 0 + B * (∑ k : Fin d, c k.succ * B ^ (k : ℕ)) = 0 := by
      rw [Finset.mul_sum]
      have hcongr :
          (∑ k : Fin d, B * (c k.succ * B ^ (k : ℕ))) =
            ∑ k : Fin d, c k.succ * (B * B ^ (k : ℕ)) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [hcongr]
      exact hsum
    have hdvd : B ∣ c 0 := ⟨-(∑ k : Fin d, c k.succ * B ^ (k : ℕ)), by linarith⟩
    have hc0 : c 0 = 0 := by
      rcases hdvd with ⟨t, ht⟩
      have habs : |t| * B < B := by
        have h1 := hlt 0
        rw [ht, abs_mul, abs_of_pos (by linarith : (0 : ℤ) < B)] at h1
        linarith
      have ht0 : t = 0 := by
        by_contra hne
        have : 1 ≤ |t| := Int.one_le_abs hne
        nlinarith
      simp [ht, ht0]
    have htail : (∑ k : Fin d, c k.succ * B ^ (k : ℕ)) = 0 := by
      rw [hc0, zero_add] at hsum'
      exact (mul_eq_zero.mp hsum').resolve_left (by linarith)
    have hrest := ih (fun k => c k.succ) (fun k => hlt k.succ) htail
    intro k
    refine Fin.cases hc0 hrest k

private lemma freiman_real_to_int (slopes : Finset ℚ) {n : ℕ} (x y : Fin n → ℝ) :
    ∃ X Y : Fin n → ℤ,
      (∀ i j : Fin n, y i = y j ↔ (Y i : ℝ) = (Y j : ℝ)) ∧
      (∀ r ∈ insert (-1 : ℚ) slopes, ∀ i j : Fin n,
        x i + (r : ℝ) * y i = x j + (r : ℝ) * y j ↔
          (X i : ℝ) + (r : ℝ) * (Y i : ℝ) = (X j : ℝ) + (r : ℝ) * (Y j : ℝ)) := by
  classical
  let S : Finset ℝ := Finset.univ.image x ∪ Finset.univ.image y
  let V : Submodule ℚ ℝ := Submodule.span ℚ (S : Set ℝ)
  have : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ S.finite_toSet
  let b := Module.finBasis ℚ V
  let d := Module.finrank ℚ V
  have hxV : ∀ i : Fin n, x i ∈ V := fun i =>
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i))))
  have hyV : ∀ i : Fin n, y i ∈ V := fun i =>
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ i))))
  let cx : Fin n → Fin d → ℚ := fun i k => b.repr ⟨x i, hxV i⟩ k
  let cy : Fin n → Fin d → ℚ := fun i k => b.repr ⟨y i, hyV i⟩ k
  have hx_eq : ∀ i : Fin n, x i = ∑ k : Fin d, (cx i k : ℝ) * (b k : ℝ) := by
    intro i
    have h := b.sum_repr ⟨x i, hxV i⟩
    have hval : ((∑ k : Fin d, cx i k • b k : V) : ℝ) = x i := congrArg Subtype.val h
    rw [← hval, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ((cx i k • (b k : ℝ)) : ℝ) = (cx i k : ℝ) * (b k : ℝ)
    rw [Rat.smul_def]
  have hy_eq : ∀ i : Fin n, y i = ∑ k : Fin d, (cy i k : ℝ) * (b k : ℝ) := by
    intro i
    have h := b.sum_repr ⟨y i, hyV i⟩
    have hval : ((∑ k : Fin d, cy i k • b k : V) : ℝ) = y i := congrArg Subtype.val h
    rw [← hval, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ((cy i k • (b k : ℝ)) : ℝ) = (cy i k : ℝ) * (b k : ℝ)
    rw [Rat.smul_def]
  have hlin : ∀ c : Fin d → ℚ, (∑ k : Fin d, (c k : ℝ) * (b k : ℝ)) = 0 ↔ ∀ k, c k = 0 := by
    intro c
    constructor
    · intro h0
      have hv : (∑ k : Fin d, c k • b k : V) = 0 := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        simpa [Rat.smul_def] using h0
      exact Fintype.linearIndependent_iff.mp b.linearIndependent c hv
    · intro h0
      simp [h0]
  -- Clear denominators of cx, cy
  let D : ℕ := (∏ i : Fin n, ∏ k : Fin d, (cx i k).den) * (∏ i : Fin n, ∏ k : Fin d, (cy i k).den)
  have hD_pos : 0 < D := by
    refine Nat.mul_pos ?_ ?_
    · exact Finset.prod_pos fun i _ => Finset.prod_pos fun k _ => (cx i k).pos
    · exact Finset.prod_pos fun i _ => Finset.prod_pos fun k _ => (cy i k).pos
  let ux : Fin n → Fin d → ℤ := fun i k => (cx i k).num * ((D / (cx i k).den : ℕ) : ℤ)
  let uy : Fin n → Fin d → ℤ := fun i k => (cy i k).num * ((D / (cy i k).den : ℕ) : ℤ)
  have hux : ∀ i k, (ux i k : ℚ) = (D : ℚ) * cx i k := by
    intro i k
    have hdvd : (cx i k).den ∣ D := by
      refine dvd_mul_of_dvd_left ?_ _
      exact dvd_trans
        (Finset.dvd_prod_of_mem (fun k' => (cx i k').den) (Finset.mem_univ k))
        (Finset.dvd_prod_of_mem (fun i' => ∏ k' : Fin d, (cx i' k').den) (Finset.mem_univ i))
    have hden_ne : ((cx i k).den : ℚ) ≠ 0 := by exact_mod_cast (cx i k).den_nz
    have hmul : ((D / (cx i k).den : ℕ) : ℚ) * ((cx i k).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    calc
      (ux i k : ℚ) = ((cx i k).num : ℚ) * ((D / (cx i k).den : ℕ) : ℚ) := by
        dsimp only [ux]; push_cast; rfl
      _ = ((cx i k).num : ℚ) * ((D : ℚ) / ((cx i k).den : ℚ)) := by
        congr 1; exact eq_div_of_mul_eq hden_ne hmul
      _ = (D : ℚ) * (((cx i k).num : ℚ) / ((cx i k).den : ℚ)) := by ring
      _ = (D : ℚ) * cx i k := by rw [Rat.num_div_den]
  have huy : ∀ i k, (uy i k : ℚ) = (D : ℚ) * cy i k := by
    intro i k
    have hdvd : (cy i k).den ∣ D := by
      refine dvd_mul_of_dvd_right ?_ _
      exact dvd_trans
        (Finset.dvd_prod_of_mem (fun k' => (cy i k').den) (Finset.mem_univ k))
        (Finset.dvd_prod_of_mem (fun i' => ∏ k' : Fin d, (cy i' k').den) (Finset.mem_univ i))
    have hden_ne : ((cy i k).den : ℚ) ≠ 0 := by exact_mod_cast (cy i k).den_nz
    have hmul : ((D / (cy i k).den : ℕ) : ℚ) * ((cy i k).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    calc
      (uy i k : ℚ) = ((cy i k).num : ℚ) * ((D / (cy i k).den : ℕ) : ℚ) := by
        dsimp only [uy]; push_cast; rfl
      _ = ((cy i k).num : ℚ) * ((D : ℚ) / ((cy i k).den : ℚ)) := by
        congr 1; exact eq_div_of_mul_eq hden_ne hmul
      _ = (D : ℚ) * (((cy i k).num : ℚ) / ((cy i k).den : ℚ)) := by ring
      _ = (D : ℚ) * cy i k := by rw [Rat.num_div_den]
  -- Clear denominators of slopes ∪ {-1}
  let S' : Finset ℚ := insert (-1 : ℚ) slopes
  let Q : ℕ := ∏ r ∈ S', r.den
  have hQ_pos : 0 < Q := Finset.prod_pos fun r _ => r.pos
  let nr : ℚ → ℤ := fun r => r.num * ((Q / r.den : ℕ) : ℤ)
  have hnr : ∀ r ∈ S', (nr r : ℚ) = (Q : ℚ) * r := by
    intro r hr
    have hdvd : r.den ∣ Q := Finset.dvd_prod_of_mem (fun r' => r'.den) hr
    have hden_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    have hmul : ((Q / r.den : ℕ) : ℚ) * (r.den : ℚ) = (Q : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    calc
      (nr r : ℚ) = (r.num : ℚ) * ((Q / r.den : ℕ) : ℚ) := by
        dsimp only [nr]; push_cast; rfl
      _ = (r.num : ℚ) * ((Q : ℚ) / (r.den : ℚ)) := by
        congr 1; exact eq_div_of_mul_eq hden_ne hmul
      _ = (Q : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by ring
      _ = (Q : ℚ) * r := by rw [Rat.num_div_den]
  -- Choose base B
  let M : ℕ := ∑ i : Fin n, ∑ k : Fin d, ((ux i k).natAbs + (uy i k).natAbs)
  let R : ℕ := ∑ r ∈ S', (nr r).natAbs
  let B : ℤ := 2 * ((Q : ℤ) + (R : ℤ) + 1) * ((M : ℤ) + 1) + 2
  have hB_gt : 1 < B := by
    have h1 : (0 : ℤ) ≤ ((Q : ℤ) + (R : ℤ) + 1) * ((M : ℤ) + 1) := by positivity
    dsimp only [B]
    linarith
  have hux_le : ∀ i k, |ux i k| ≤ (M : ℤ) := by
    intro i k
    have h1 : (ux i k).natAbs ≤ ∑ k' : Fin d, ((ux i k').natAbs + (uy i k').natAbs) :=
      le_trans (Nat.le_add_right _ _)
        (Finset.single_le_sum (f := fun k' : Fin d => (ux i k').natAbs + (uy i k').natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    have h2 : (∑ k' : Fin d, ((ux i k').natAbs + (uy i k').natAbs)) ≤ M :=
      Finset.single_le_sum (f := fun i' : Fin n => ∑ k' : Fin d, ((ux i' k').natAbs + (uy i' k').natAbs))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast le_trans h1 h2
  have huy_le : ∀ i k, |uy i k| ≤ (M : ℤ) := by
    intro i k
    have h1 : (uy i k).natAbs ≤ ∑ k' : Fin d, ((ux i k').natAbs + (uy i k').natAbs) :=
      le_trans (Nat.le_add_left _ _)
        (Finset.single_le_sum (f := fun k' : Fin d => (ux i k').natAbs + (uy i k').natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    have h2 : (∑ k' : Fin d, ((ux i k').natAbs + (uy i k').natAbs)) ≤ M :=
      Finset.single_le_sum (f := fun i' : Fin n => ∑ k' : Fin d, ((ux i' k').natAbs + (uy i' k').natAbs))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast le_trans h1 h2
  have hnr_le : ∀ r ∈ S', |nr r| ≤ (R : ℤ) := by
    intro r hr
    have h1 : (nr r).natAbs ≤ R :=
      Finset.single_le_sum (f := fun r' : ℚ => (nr r').natAbs) (fun _ _ => Nat.zero_le _) hr
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1
  let X : Fin n → ℤ := fun i => ∑ k : Fin d, ux i k * B ^ (k : ℕ)
  let Y : Fin n → ℤ := fun i => ∑ k : Fin d, uy i k * B ^ (k : ℕ)
  refine ⟨X, Y, ?_, ?_⟩
  · intro i j
    have h1 : y i = y j ↔ ∀ k : Fin d, cy i k - cy j k = 0 := by
      rw [← sub_eq_zero, hy_eq i, hy_eq j, ← Finset.sum_sub_distrib]
      have : (∑ k : Fin d, ((cy i k : ℝ) * (b k : ℝ) - (cy j k : ℝ) * (b k : ℝ))) =
          ∑ k : Fin d, (((cy i k - cy j k : ℚ) : ℝ) * (b k : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      rw [this, hlin]
    have h2 : (∀ k : Fin d, cy i k - cy j k = 0) ↔ ∀ k : Fin d, uy i k - uy j k = 0 := by
      refine forall_congr' fun k => ?_
      have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
      constructor
      · intro h
        have : ((uy i k - uy j k : ℤ) : ℚ) = 0 := by
          push_cast
          rw [huy i k, huy j k]
          have : (D : ℚ) * cy i k - (D : ℚ) * cy j k = (D : ℚ) * (cy i k - cy j k) := by ring
          rw [this, h, mul_zero]
        exact_mod_cast this
      · intro h
        have : (D : ℚ) * (cy i k - cy j k) = 0 := by
          calc (D : ℚ) * (cy i k - cy j k) = (uy i k : ℚ) - (uy j k : ℚ) := by rw [huy, huy]; ring
          _ = ((uy i k - uy j k : ℤ) : ℚ) := by push_cast; rfl
          _ = 0 := by exact_mod_cast h
        exact (mul_eq_zero.mp this).resolve_left hD_ne
    have h3 : (∀ k : Fin d, uy i k - uy j k = 0) ↔ Y i = Y j := by
      constructor
      · intro h
        dsimp only [Y]
        refine Finset.sum_congr rfl fun k _ => by rw [sub_eq_zero.mp (h k)]
      · intro h
        have hsum : (∑ k : Fin d, (uy i k - uy j k) * B ^ (k : ℕ)) = 0 := by
          calc (∑ k : Fin d, (uy i k - uy j k) * B ^ (k : ℕ))
              = (∑ k : Fin d, uy i k * B ^ (k : ℕ)) - ∑ k : Fin d, uy j k * B ^ (k : ℕ) := by
                  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = Y i - Y j := rfl
          _ = 0 := sub_eq_zero.mpr h
        refine int_base_unique B hB_gt d (fun k => uy i k - uy j k) (fun k => ?_) hsum
        have hi := huy_le i k
        have hj := huy_le j k
        have htri : |uy i k - uy j k| ≤ |uy i k| + |uy j k| := abs_sub _ _
        dsimp only [B]
        nlinarith
    rw [h1, h2, h3]
    exact_mod_cast Iff.rfl
  · intro r hr i j
    have h1 : x i + (r : ℝ) * y i = x j + (r : ℝ) * y j ↔
        ∀ k : Fin d, (cx i k - cx j k) + r * (cy i k - cy j k) = 0 := by
      rw [← sub_eq_zero, hx_eq i, hx_eq j, hy_eq i, hy_eq j]
      have : (∑ k : Fin d, (cx i k : ℝ) * (b k : ℝ)) +
            (r : ℝ) * (∑ k : Fin d, (cy i k : ℝ) * (b k : ℝ)) -
            ((∑ k : Fin d, (cx j k : ℝ) * (b k : ℝ)) +
            (r : ℝ) * (∑ k : Fin d, (cy j k : ℝ) * (b k : ℝ))) =
          ∑ k : Fin d, ((((cx i k - cx j k) + r * (cy i k - cy j k) : ℚ) : ℝ) * (b k : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      rw [this, hlin]
    have h2 : (∀ k : Fin d, (cx i k - cx j k) + r * (cy i k - cy j k) = 0) ↔
        ∀ k : Fin d, (Q : ℤ) * (ux i k - ux j k) + nr r * (uy i k - uy j k) = 0 := by
      refine forall_congr' fun k => ?_
      have hDQ_ne : (Q : ℚ) * (D : ℚ) ≠ 0 := mul_ne_zero (by exact_mod_cast hQ_pos.ne') (by exact_mod_cast hD_pos.ne')
      have heqQ : (((Q : ℤ) * (ux i k - ux j k) + nr r * (uy i k - uy j k) : ℤ) : ℚ) =
          ((Q : ℚ) * (D : ℚ)) * ((cx i k - cx j k) + r * (cy i k - cy j k)) := by
        push_cast
        rw [hux i k, hux j k, huy i k, huy j k, hnr r hr]
        ring
      constructor
      · intro h
        have : (((Q : ℤ) * (ux i k - ux j k) + nr r * (uy i k - uy j k) : ℤ) : ℚ) = 0 := by
          rw [heqQ, h, mul_zero]
        exact_mod_cast this
      · intro h
        have : ((Q : ℚ) * (D : ℚ)) * ((cx i k - cx j k) + r * (cy i k - cy j k)) = 0 := by
          rw [← heqQ]; exact_mod_cast h
        exact (mul_eq_zero.mp this).resolve_left hDQ_ne
    have h3 : (∀ k : Fin d, (Q : ℤ) * (ux i k - ux j k) + nr r * (uy i k - uy j k) = 0) ↔
        (Q : ℤ) * (X i - X j) + nr r * (Y i - Y j) = 0 := by
      have hsum_eq :
          (∑ k : Fin d, ((Q : ℤ) * (ux i k - ux j k) + nr r * (uy i k - uy j k)) * B ^ (k : ℕ)) =
          (Q : ℤ) * (X i - X j) + nr r * (Y i - Y j) := by
        dsimp only [X, Y]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      constructor
      · intro h
        rw [← hsum_eq]
        exact Finset.sum_eq_zero fun k _ => by rw [h k, zero_mul]
      · intro h
        rw [← hsum_eq] at h
        refine int_base_unique B hB_gt d _ (fun k => ?_) h
        have htri1 : |(Q : ℤ) * (ux i k - ux j k) + nr r * (uy i k - uy j k)| ≤
            |(Q : ℤ) * (ux i k - ux j k)| + |nr r * (uy i k - uy j k)| := abs_add_le _ _
        have hQabs : |(Q : ℤ)| = (Q : ℤ) := abs_of_nonneg (Nat.cast_nonneg Q)
        rw [abs_mul, abs_mul, hQabs] at htri1
        have hdx : |ux i k - ux j k| ≤ 2 * (M : ℤ) := by
          have := abs_sub (ux i k) (ux j k)
          linarith [hux_le i k, hux_le j k]
        have hdy : |uy i k - uy j k| ≤ 2 * (M : ℤ) := by
          have := abs_sub (uy i k) (uy j k)
          linarith [huy_le i k, huy_le j k]
        have hnr' := hnr_le r hr
        have h1' : (Q : ℤ) * |ux i k - ux j k| ≤ (Q : ℤ) * (2 * (M : ℤ)) :=
          mul_le_mul_of_nonneg_left hdx (Nat.cast_nonneg Q)
        have h2' : |nr r| * |uy i k - uy j k| ≤ (R : ℤ) * (2 * (M : ℤ)) :=
          mul_le_mul hnr' hdy (abs_nonneg _) (Nat.cast_nonneg R)
        dsimp only [B]
        nlinarith
    have h4 : (Q : ℤ) * (X i - X j) + nr r * (Y i - Y j) = 0 ↔
        (X i : ℝ) + (r : ℝ) * (Y i : ℝ) = (X j : ℝ) + (r : ℝ) * (Y j : ℝ) := by
      have hQ_ne : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
      have hnrR : (nr r : ℝ) = (Q : ℝ) * (r : ℝ) := by exact_mod_cast hnr r hr
      constructor
      · intro h
        have hR : ((Q : ℤ) * (X i - X j) + nr r * (Y i - Y j) : ℝ) = 0 := by exact_mod_cast h
        push_cast at hR
        rw [hnrR] at hR
        have hfac : (Q : ℝ) * (((X i : ℝ) + (r : ℝ) * (Y i : ℝ)) - ((X j : ℝ) + (r : ℝ) * (Y j : ℝ))) = 0 := by
          linarith
        linarith [(mul_eq_zero.mp hfac).resolve_left hQ_ne]
      · intro h
        have hR : (((Q : ℤ) * (X i - X j) + nr r * (Y i - Y j) : ℤ) : ℝ) = 0 := by
          push_cast
          rw [hnrR]
          calc
            (Q : ℝ) * ((X i : ℝ) - (X j : ℝ)) + (Q : ℝ) * (r : ℝ) * ((Y i : ℝ) - (Y j : ℝ)) =
                (Q : ℝ) * (((X i : ℝ) + (r : ℝ) * (Y i : ℝ)) - ((X j : ℝ) + (r : ℝ) * (Y j : ℝ))) := by ring
            _ = 0 := by rw [h, sub_self, mul_zero]
        exact_mod_cast hR
    rw [h1, h2, h3, h4]

private lemma freiman_lift (slopes : Finset ℚ) (ε : ℝ)
    (hint : ∀ (n : ℕ) (w : Fin n → ℝ) (X Y : Fin n → ℤ),
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      OMA.S_aist_arithmetic_kakeya_conjecture.entropy w (fun i => (X i : ℝ) - (Y i : ℝ)) ≤
        (1 + ε) * OMA.S_aist_arithmetic_kakeya_conjecture.entropy w (fun i => (Y i : ℝ)) ∨
      ∃ r ∈ slopes,
        OMA.S_aist_arithmetic_kakeya_conjecture.entropy w (fun i => (X i : ℝ) - (Y i : ℝ)) ≤
          (1 + ε) * OMA.S_aist_arithmetic_kakeya_conjecture.entropy w
            (fun i => (X i : ℝ) + (r : ℝ) * (Y i : ℝ)))
    (n : ℕ) (w x y : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) = 1) :
    OMA.S_aist_arithmetic_kakeya_conjecture.entropy w (fun i => x i - y i) ≤
      (1 + ε) * OMA.S_aist_arithmetic_kakeya_conjecture.entropy w y ∨
    ∃ r ∈ slopes, OMA.S_aist_arithmetic_kakeya_conjecture.entropy w (fun i => x i - y i) ≤
      (1 + ε) * OMA.S_aist_arithmetic_kakeya_conjecture.entropy w (fun i => x i + (r : ℝ) * y i) := by
  classical
  rcases freiman_real_to_int slopes x y with ⟨X, Y, hYker, hRker⟩
  have hDiff_eq :
      OMA.S_aist_arithmetic_kakeya_conjecture.entropy w (fun i => x i - y i) =
        OMA.S_aist_arithmetic_kakeya_conjecture.entropy w (fun i => (X i : ℝ) - (Y i : ℝ)) := by
    rw [entropy_eq_fin, entropy_eq_fin]
    refine finEntropy_eq_of_ker_eq w _ _ (fun i j => ?_)
    have h := hRker (-1) (Finset.mem_insert_self _ _) i j
    simpa [sub_eq_add_neg] using h
  have hY_eq :
      OMA.S_aist_arithmetic_kakeya_conjecture.entropy w y =
        OMA.S_aist_arithmetic_kakeya_conjecture.entropy w (fun i => (Y i : ℝ)) := by
    rw [entropy_eq_fin, entropy_eq_fin]
    exact finEntropy_eq_of_ker_eq w _ _ hYker
  rcases hint n w X Y hw hsum with hy | ⟨r, hr, hbound⟩
  · left
    rw [hDiff_eq, hY_eq]
    exact hy
  · right
    refine ⟨r, hr, ?_⟩
    have hR_eq :
        OMA.S_aist_arithmetic_kakeya_conjecture.entropy w (fun i => x i + (r : ℝ) * y i) =
          OMA.S_aist_arithmetic_kakeya_conjecture.entropy w (fun i => (X i : ℝ) + (r : ℝ) * (Y i : ℝ)) := by
      rw [entropy_eq_fin, entropy_eq_fin]
      exact finEntropy_eq_of_ker_eq w _ _ (hRker r (Finset.mem_insert_of_mem hr))
    rw [hDiff_eq, hR_eq]
    exact hbound

/-! ### Part 5: Simplex-density and replication uniformization (uniform -> arbitrary real weights) -/

private lemma replication_uniformize {n : ℕ} (a : Fin n → ℕ) (x y : Fin n → ℤ)
    (_hM : 0 < ∑ i : Fin n, a i) :
    ∃ (X Y : Fin (∑ i : Fin n, a i) → ℤ),
      ∀ (f : ℤ × ℤ → ℝ),
        OMA.S_aist_arithmetic_kakeya_conjecture.entropy
            (fun i : Fin n => (a i : ℝ) / ((∑ i : Fin n, a i : ℕ) : ℝ))
            (fun i => f (x i, y i)) =
        OMA.S_aist_arithmetic_kakeya_conjecture.entropy
            (fun _ : Fin (∑ i : Fin n, a i) => (1 : ℝ) / ((∑ i : Fin n, a i : ℕ) : ℝ))
            (fun j => f (X j, Y j)) := by
  classical
  let M := ∑ i : Fin n, a i
  have hcard : Fintype.card (Sigma fun i : Fin n => Fin (a i)) = M := by
    simp [M]
  let e : (Sigma fun i : Fin n => Fin (a i)) ≃ Fin M :=
    (Fintype.equivFin (Sigma fun i : Fin n => Fin (a i))).trans (finCongr hcard)
  let X : Fin M → ℤ := fun j => x (e.symm j).1
  let Y : Fin M → ℤ := fun j => y (e.symm j).1
  refine ⟨X, Y, fun f => ?_⟩
  rw [entropy_eq_fin, entropy_eq_fin]
  refine finEntropy_eq_of_same_masses _ _ _ _ fun z => ?_
  calc
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => f (x i, y i) = z), (a i : ℝ) / (M : ℝ))
        = ∑ i : Fin n, if f (x i, y i) = z then (a i : ℝ) / (M : ℝ) else 0 := Finset.sum_filter _ _
    _ = ∑ i : Fin n, ∑ _t : Fin (a i), if f (x i, y i) = z then (1 : ℝ) / (M : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : f (x i, y i) = z
          · simp [h, div_eq_mul_inv]
          · simp [h]
    _ = ∑ s : (Sigma fun i : Fin n => Fin (a i)),
          if f (x s.1, y s.1) = z then (1 : ℝ) / (M : ℝ) else 0 :=
          (Fintype.sum_sigma (fun s : Sigma (fun i : Fin n => Fin (a i)) =>
            if f (x s.1, y s.1) = z then (1 : ℝ) / (M : ℝ) else 0)).symm
    _ = ∑ j : Fin M, if f (X j, Y j) = z then (1 : ℝ) / (M : ℝ) else 0 := by
          refine Fintype.sum_equiv e _ _ fun s => ?_
          simp [X, Y]
    _ = ∑ j ∈ Finset.univ.filter (fun j : Fin M => f (X j, Y j) = z), (1 : ℝ) / (M : ℝ) :=
          (Finset.sum_filter _ _).symm

private lemma entropy_tendsto_weights {n : ℕ} (w : Fin n → ℝ) (q : ℕ → Fin n → ℝ)
    (hq : ∀ i : Fin n, Filter.Tendsto (fun k => q k i) Filter.atTop (nhds (w i)))
    (g : Fin n → ℝ) :
    Filter.Tendsto (fun k => OMA.S_aist_arithmetic_kakeya_conjecture.entropy (q k) g)
      Filter.atTop (nhds (OMA.S_aist_arithmetic_kakeya_conjecture.entropy w g)) := by
  classical
  simp_rw [entropy_eq_fin]
  refine Filter.Tendsto.neg ?_
  refine tendsto_finsetSum _ fun z _ => ?_
  have hmass : Filter.Tendsto
      (fun k => ∑ i ∈ Finset.univ.filter (fun i => g i = z), q k i)
      Filter.atTop (nhds (∑ i ∈ Finset.univ.filter (fun i => g i = z), w i)) :=
    tendsto_finsetSum _ fun i _ => hq i
  exact (Real.continuous_mul_log.tendsto _).comp hmass

private lemma exists_frequently_mem_finset {α : Type*} (S : Finset α) (P : α → ℕ → Prop)
    (h : ∀ k : ℕ, ∃ s ∈ S, P s k) :
    ∃ s ∈ S, ∀ N : ℕ, ∃ k ≥ N, P s k := by
  classical
  by_contra hno
  push Not at hno
  have hbound : ∃ N : ℕ, ∀ s ∈ S, ∀ k ≥ N, ¬ P s k := by
    refine ⟨S.sup (fun s => if hs : s ∈ S then Classical.choose (hno s hs) else 0), ?_⟩
    intro s hs k hk
    have hle : Classical.choose (hno s hs) ≤
        S.sup (fun s => if hs : s ∈ S then Classical.choose (hno s hs) else 0) := by
      have := Finset.le_sup (f := fun s => if hs : s ∈ S then Classical.choose (hno s hs) else 0) hs
      simpa [hs] using this
    exact Classical.choose_spec (hno s hs) k (le_trans hle hk)
  rcases hbound with ⟨N, hN⟩
  rcases h N with ⟨s, hs, hPs⟩
  exact hN s hs N le_rfl hPs

private lemma le_of_frequently_le {L R : ℕ → ℝ} {l r : ℝ}
    (hL : Filter.Tendsto L Filter.atTop (nhds l))
    (hR : Filter.Tendsto R Filter.atTop (nhds r))
    (hfreq : ∀ N : ℕ, ∃ k ≥ N, L k ≤ R k) : l ≤ r := by
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ k in Filter.atTop, R k < L k := hR.eventually_lt hL hlt
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  rcases hfreq N with ⟨k, hk, hle⟩
  linarith [hN k hk]

private lemma uniform_int_implies_weighted_int (slopes : Finset ℚ) (ε : ℝ)
    (hunif : ∀ (M : ℕ) (X Y : Fin M → ℤ), 0 < M →
      OMA.S_aist_arithmetic_kakeya_conjecture.entropy
          (fun _ : Fin M => (1 : ℝ) / (M : ℝ)) (fun i => (X i : ℝ) - (Y i : ℝ)) ≤
        (1 + ε) * OMA.S_aist_arithmetic_kakeya_conjecture.entropy
          (fun _ : Fin M => (1 : ℝ) / (M : ℝ)) (fun i => (Y i : ℝ)) ∨
      ∃ r ∈ slopes,
        OMA.S_aist_arithmetic_kakeya_conjecture.entropy
            (fun _ : Fin M => (1 : ℝ) / (M : ℝ)) (fun i => (X i : ℝ) - (Y i : ℝ)) ≤
          (1 + ε) * OMA.S_aist_arithmetic_kakeya_conjecture.entropy
            (fun _ : Fin M => (1 : ℝ) / (M : ℝ)) (fun i => (X i : ℝ) + (r : ℝ) * (Y i : ℝ)))
    (n : ℕ) (w : Fin n → ℝ) (x y : Fin n → ℤ)
    (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i : Fin n, w i) = 1) :
    OMA.S_aist_arithmetic_kakeya_conjecture.entropy w (fun i => (x i : ℝ) - (y i : ℝ)) ≤
      (1 + ε) * OMA.S_aist_arithmetic_kakeya_conjecture.entropy w (fun i => (y i : ℝ)) ∨
    ∃ r ∈ slopes,
      OMA.S_aist_arithmetic_kakeya_conjecture.entropy w (fun i => (x i : ℝ) - (y i : ℝ)) ≤
        (1 + ε) * OMA.S_aist_arithmetic_kakeya_conjecture.entropy w
          (fun i => (x i : ℝ) + (r : ℝ) * (y i : ℝ)) := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    simp at hsum
  let a : ℕ → Fin n → ℕ := fun k i => Nat.floor (((k : ℝ) + 1) * w i) + 1
  let M : ℕ → ℕ := fun k => ∑ i : Fin n, a k i
  let q : ℕ → Fin n → ℝ := fun k i => (a k i : ℝ) / (M k : ℝ)
  have hM_pos : ∀ k : ℕ, 0 < M k := fun k => by
    have : (∑ _i : Fin n, 1) ≤ ∑ i : Fin n, a k i := Finset.sum_le_sum fun i _ => Nat.succ_le_succ (Nat.zero_le _)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    exact lt_of_lt_of_le hn_pos this
  have hinv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ha_tendsto : ∀ i : Fin n, Filter.Tendsto (fun k : ℕ => (a k i : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds (w i)) := by
    intro i
    have hlow : ∀ k : ℕ, w i ≤ (a k i : ℝ) / ((k : ℝ) + 1) := by
      intro k
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [le_div_iff₀ hk]
      have hlt : ((k : ℝ) + 1) * w i < (Nat.floor (((k : ℝ) + 1) * w i) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      dsimp only [a]
      push_cast
      linarith
    have hhigh : ∀ k : ℕ, (a k i : ℝ) / ((k : ℝ) + 1) ≤ w i + 1 / ((k : ℝ) + 1) := by
      intro k
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hfl : (Nat.floor (((k : ℝ) + 1) * w i) : ℝ) ≤ ((k : ℝ) + 1) * w i :=
        Nat.floor_le (mul_nonneg hk.le (hw i))
      dsimp only [a]
      push_cast
      rw [div_le_iff₀ hk]
      have : (w i + 1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) = ((k : ℝ) + 1) * w i + 1 := by
        field_simp [hk.ne']
      linarith
    have hupper : Filter.Tendsto (fun k : ℕ => w i + 1 / ((k : ℝ) + 1)) Filter.atTop (nhds (w i)) := by
      simpa using tendsto_const_nhds.add hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hlow hhigh
  have hM_tendsto : Filter.Tendsto (fun k : ℕ => (M k : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 1) := by
    have heq : (fun k : ℕ => (M k : ℝ) / ((k : ℝ) + 1)) =
        fun k : ℕ => ∑ i : Fin n, (a k i : ℝ) / ((k : ℝ) + 1) := by
      ext k
      dsimp only [M]
      rw [Nat.cast_sum, Finset.sum_div]
    rw [heq]
    have hts := tendsto_finsetSum (s := (Finset.univ : Finset (Fin n))) fun i _ => ha_tendsto i
    rwa [hsum] at hts
  have hq_tendsto : ∀ i : Fin n, Filter.Tendsto (fun k => q k i) Filter.atTop (nhds (w i)) := by
    intro i
    have heq : (fun k : ℕ => q k i) =
        fun k : ℕ => ((a k i : ℝ) / ((k : ℝ) + 1)) / ((M k : ℝ) / ((k : ℝ) + 1)) := by
      ext k
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      dsimp only [q]
      field_simp [hk]
    rw [heq]
    have hdiv := (ha_tendsto i).div hM_tendsto one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  -- For each k, apply replication + hunif
  let Sopt : Finset (Option ℚ) := insert none (slopes.image some)
  let P : Option ℚ → ℕ → Prop := fun s k =>
    match s with
    | none =>
      OMA.S_aist_arithmetic_kakeya_conjecture.entropy (q k) (fun i => (x i : ℝ) - (y i : ℝ)) ≤
        (1 + ε) * OMA.S_aist_arithmetic_kakeya_conjecture.entropy (q k) (fun i => (y i : ℝ))
    | some r =>
      OMA.S_aist_arithmetic_kakeya_conjecture.entropy (q k) (fun i => (x i : ℝ) - (y i : ℝ)) ≤
        (1 + ε) * OMA.S_aist_arithmetic_kakeya_conjecture.entropy (q k)
          (fun i => (x i : ℝ) + (r : ℝ) * (y i : ℝ))
  have hall : ∀ k : ℕ, ∃ s ∈ Sopt, P s k := by
    intro k
    rcases replication_uniformize (a k) x y (hM_pos k) with ⟨X, Y, hrep⟩
    rcases hunif (M k) X Y (hM_pos k) with hy | ⟨r, hr, hbound⟩
    · refine ⟨none, Finset.mem_insert_self _ _, ?_⟩
      dsimp only [P, q]
      have h1 := hrep (fun p => (p.1 : ℝ) - (p.2 : ℝ))
      have h2 := hrep (fun p => (p.2 : ℝ))
      simpa [M] using (h1.trans_le (hy.trans_eq (congrArg ((1 + ε) * ·) h2.symm)))
    · refine ⟨some r, Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hr), ?_⟩
      dsimp only [P, q]
      have h1 := hrep (fun p => (p.1 : ℝ) - (p.2 : ℝ))
      have h2 := hrep (fun p => (p.1 : ℝ) + (r : ℝ) * (p.2 : ℝ))
      simpa [M] using (h1.trans_le (hbound.trans_eq (congrArg ((1 + ε) * ·) h2.symm)))
  rcases exists_frequently_mem_finset Sopt P hall with ⟨s, hs, hfreq⟩
  have hL := entropy_tendsto_weights w q hq_tendsto (fun i => (x i : ℝ) - (y i : ℝ))
  rcases Finset.mem_insert.mp hs with rfl | himg
  · left
    have hR := (entropy_tendsto_weights w q hq_tendsto (fun i => (y i : ℝ))).const_mul (1 + ε)
    exact le_of_frequently_le hL hR hfreq
  · rcases Finset.mem_image.mp himg with ⟨r, hr, rfl⟩
    right
    refine ⟨r, hr, ?_⟩
    have hR := (entropy_tendsto_weights w q hq_tendsto
      (fun i => (x i : ℝ) + (r : ℝ) * (y i : ℝ))).const_mul (1 + ε)
    exact le_of_frequently_le hL hR hfreq

/-! ### Subgoals and main reduction -/

/-- Green-Ruzsa (2017) set-to-entropy lifting theorem: a Katz-Tao cardinality bound over finite
nonempty subsets of `ℤ × ℤ` implies the corresponding Shannon entropy bound for every uniform
integer-valued distribution on `Fin M` (`M > 0`), with the same finite slope set and exponent. -/
def H1 : Prop :=
  ∀ (slopes : Finset ℚ) (δ : ℝ), slopes.Nonempty → (-1 : ℚ) ∉ slopes → 0 < δ →
    (∀ G : Finset (ℤ × ℤ), G.Nonempty →
      ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤ ((G.image Prod.snd).card : ℝ) ^ (1 + δ) ∨
      ∃ r ∈ slopes, ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
        ((G.image (fun p => (p.1 : ℚ) + r * (p.2 : ℚ))).card : ℝ) ^ (1 + δ)) →
    ∀ (M : ℕ) (x y : Fin M → ℤ), 0 < M →
      OMA.S_aist_arithmetic_kakeya_conjecture.entropy
          (fun _ : Fin M => (1 : ℝ) / (M : ℝ)) (fun i => (x i : ℝ) - (y i : ℝ)) ≤
        (1 + δ) * OMA.S_aist_arithmetic_kakeya_conjecture.entropy
          (fun _ : Fin M => (1 : ℝ) / (M : ℝ)) (fun i => (y i : ℝ)) ∨
      ∃ r ∈ slopes,
        OMA.S_aist_arithmetic_kakeya_conjecture.entropy
            (fun _ : Fin M => (1 : ℝ) / (M : ℝ)) (fun i => (x i : ℝ) - (y i : ℝ)) ≤
          (1 + δ) * OMA.S_aist_arithmetic_kakeya_conjecture.entropy
            (fun _ : Fin M => (1 : ℝ) / (M : ℝ)) (fun i => (x i : ℝ) + (r : ℝ) * (y i : ℝ))

/-- Katz-Tao (2002) set-theoretic arithmetic Kakeya conjecture for the remaining open range
`δ > 0` with `(1 + δ) ^ 3 - 4 * (1 + δ) + 2 ≤ 0` (i.e., `1 + δ ≤ α_* ≈ 1.67513087...`, the
unimproved Katz-Tao 2002 Theorem 4.1 threshold), over finite nonempty subsets of `ℤ × ℤ` with the
infinite slope (`Prod.snd`) permitted. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → (1 + δ) ^ 3 - 4 * (1 + δ) + 2 ≤ 0 →
    ∃ slopes : Finset ℚ, slopes.Nonempty ∧ (-1 : ℚ) ∉ slopes ∧
      ∀ G : Finset (ℤ × ℤ), G.Nonempty →
        ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤ ((G.image Prod.snd).card : ℝ) ^ (1 + δ) ∨
        ∃ r ∈ slopes, ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
          ((G.image (fun p => (p.1 : ℚ) + r * (p.2 : ℚ))).card : ℝ) ^ (1 + δ)

theorem main : H1 → H2 → type_of% @OMA.S_aist_arithmetic_kakeya_conjecture.main := by
  intro h1 h2 ε hε
  by_cases hpoly : 0 < (1 + ε) ^ 3 - 4 * (1 + ε) + 2
  · exact main_of_cubic_pos ε hε hpoly
  · push Not at hpoly
    rcases h2 ε hε hpoly with ⟨slopes, hne, hneg1, hset⟩
    have hunif := h1 slopes ε hne hneg1 hε hset
    have hweighted_int := uniform_int_implies_weighted_int slopes ε hunif
    have hweighted_real := freiman_lift slopes ε hweighted_int
    exact mobius_eliminate_infinity_slope slopes ε hne hneg1 hweighted_real

end OMA.R_aist_arithmetic_kakeya_conjecture_R1
