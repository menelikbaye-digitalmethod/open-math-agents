import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1
import Mathlib

/-!
# Pre-verified proof of PR #39973 H1 (`Erdos101.erdos_101.R1.H1.R1.H1.R1.H1`)
Credit: @DPS0340
-/

namespace Scratch39973H1

open EuclideanGeometry
open scoped Classical Finset

theorem h1 :
    ∀ τ : ℝ, 0 < τ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
      ∀ W : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), τ * (W.card : ℝ)^2 ≤ A.card →
        (∀ L ∈ A, (∃ p ∈ W, ∃ q ∈ W, p ≠ q ∧ L = line[ℝ, p, q]) ∧
          3 ≤ (W.filter (fun p => p ∈ L)).card) →
        (∀ p ∈ W, τ * (W.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
        ∃ W1 W2 W3 : Finset ℝ²,
          W1 ⊆ W ∧ W2 ⊆ W ∧ W3 ⊆ W ∧
          Disjoint W1 W2 ∧ Disjoint W1 W3 ∧ Disjoint W2 W3 ∧
          ∃ T : Finset (ℝ² × ℝ² × ℝ²), η * (W.card : ℝ)^2 ≤ T.card ∧
            (∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1]) ∧
            (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) := by
  intro τ hτ
  refine ⟨τ / 27, by positivity, 0, ?_⟩
  intro W _ _ A hAcard hA _
  let pickP : ∀ L, L ∈ A → Finset ℝ² := fun L hL =>
    (Finset.exists_subset_card_eq (hA L hL).2).choose
  have hPsub : ∀ L (hL : L ∈ A), pickP L hL ⊆ W.filter (fun p => p ∈ L) := fun L hL =>
    (Finset.exists_subset_card_eq (hA L hL).2).choose_spec.1
  have hPcard : ∀ L (hL : L ∈ A), (pickP L hL).card = 3 := fun L hL =>
    (Finset.exists_subset_card_eq (hA L hL).2).choose_spec.2
  let pickE : ∀ L (hL : L ∈ A), Fin 3 ≃ ↥(pickP L hL) := fun L hL =>
    (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hPcard L hL, Fintype.card_fin])).symm
  let triple : AffineSubspace ℝ ℝ² → ℝ² × ℝ² × ℝ² := fun L =>
    if hL : L ∈ A then
      ((pickE L hL 0 : ℝ²), (pickE L hL 1 : ℝ²), (pickE L hL 2 : ℝ²))
    else (0, 0, 0)
  have htriple_mem : ∀ L (hL : L ∈ A) (i : Fin 3), (pickE L hL i : ℝ²) ∈ W ∧ (pickE L hL i : ℝ²) ∈ L := by
    intro L hL i
    exact Finset.mem_filter.mp (hPsub L hL (pickE L hL i).2)
  have htriple_line : ∀ L (hL : L ∈ A), line[ℝ, (triple L).1, (triple L).2.1] = L := by
    intro L hL
    simp only [triple, dif_pos hL]
    obtain ⟨p, _, q, _, _, hL_eq⟩ := (hA L hL).1
    have h0L : (pickE L hL 0 : ℝ²) ∈ L := (htriple_mem L hL 0).2
    have h1L : (pickE L hL 1 : ℝ²) ∈ L := (htriple_mem L hL 1).2
    have hne : (pickE L hL 0 : ℝ²) ≠ (pickE L hL 1 : ℝ²) := by
      intro heq
      have h01 : (0 : Fin 3) = 1 := (pickE L hL).injective (Subtype.ext heq)
      exact absurd h01 (by decide)
    have h0L' : (pickE L hL 0 : ℝ²) ∈ line[ℝ, p, q] := hL_eq ▸ h0L
    have h1L' : (pickE L hL 1 : ℝ²) ∈ line[ℝ, p, q] := hL_eq ▸ h1L
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne h0L' h1L' hne).trans hL_eq.symm
  let part (f : ↥W → Fin 3) (i : Fin 3) : Finset ℝ² :=
    W.filter (fun p => ∃ h : p ∈ W, f ⟨p, h⟩ = i)
  let good (f : ↥W → Fin 3) (L : AffineSubspace ℝ ℝ²) : Prop :=
    (triple L).1 ∈ part f 0 ∧ (triple L).2.1 ∈ part f 1 ∧ (triple L).2.2 ∈ part f 2
  have hL_cnt : ∀ L ∈ A,
      Fintype.card (↥W → Fin 3) ≤
        27 * (Finset.univ.filter (fun f : ↥W → Fin 3 => good f L)).card := by
    intro L hL
    let P := pickP L hL
    have hPW : P ⊆ W := (hPsub L hL).trans (Finset.filter_subset _ W)
    let e : Fin 3 ≃ ↥P := pickE L hL
    let ι : (↥(W \ P) → Fin 3) → (↥W → Fin 3) := fun g x =>
      if hx : (x : ℝ²) ∈ P then e.symm ⟨x, hx⟩
      else g ⟨x, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
    have hinj : Function.Injective ι := by
      intro g₁ g₂ h
      funext y
      have hy := Finset.mem_sdiff.mp y.2
      have hx := congr_fun h ⟨y.1, hy.1⟩
      simp only [ι, dif_neg hy.2] at hx
      exact hx
    have hgood : ∀ g : ↥(W \ P) → Fin 3, good (ι g) L := by
      intro g
      have hmem_i : ∀ i : Fin 3, (e i : ℝ²) ∈ part (ι g) i := by
        intro i
        have hW : (e i : ℝ²) ∈ W := (htriple_mem L hL i).1
        have hP : (e i : ℝ²) ∈ P := (e i).2
        refine Finset.mem_filter.mpr ⟨hW, hW, ?_⟩
        simp only [ι, dif_pos hP]
        exact e.symm_apply_apply i
      simp only [good, triple, dif_pos hL]
      exact ⟨hmem_i 0, hmem_i 1, hmem_i 2⟩
    have hsub : Finset.univ.image ι ⊆ Finset.univ.filter (fun f : ↥W → Fin 3 => good f L) := by
      intro f hf
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood g⟩
    have hle : Fintype.card (↥(W \ P) → Fin 3) ≤
        (Finset.univ.filter (fun f : ↥W → Fin 3 => good f L)).card := by
      calc Fintype.card (↥(W \ P) → Fin 3)
          = (Finset.univ : Finset (↥(W \ P) → Fin 3)).card := (Finset.card_univ).symm
        _ = (Finset.univ.image ι).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (Finset.univ.filter (fun f : ↥W → Fin 3 => good f L)).card := Finset.card_le_card hsub
    have hadd : (W \ P).card + 3 = W.card := by
      rw [← hPcard L hL]
      exact Finset.card_sdiff_add_card_eq_card hPW
    have hcards : Fintype.card (↥W → Fin 3) = 27 * Fintype.card (↥(W \ P) → Fin 3) := by
      simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [← hadd, pow_add]
      norm_num
      ring
    omega
  have hsum :
      A.card * Fintype.card (↥W → Fin 3) ≤
        ∑ f : ↥W → Fin 3, 27 * (A.filter (fun L => good f L)).card := by
    calc A.card * Fintype.card (↥W → Fin 3)
        = ∑ _L ∈ A, Fintype.card (↥W → Fin 3) := by simp
      _ ≤ ∑ L ∈ A, 27 * (Finset.univ.filter (fun f : ↥W → Fin 3 => good f L)).card :=
          Finset.sum_le_sum fun L hL => hL_cnt L hL
      _ = 27 * ∑ L ∈ A, (Finset.univ.filter (fun f : ↥W → Fin 3 => good f L)).card := by
          rw [Finset.mul_sum]
      _ = 27 * ∑ f ∈ (Finset.univ : Finset (↥W → Fin 3)), (A.filter (fun L => good f L)).card := by
          congr 1
          exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L f => good f L)
      _ = ∑ f : ↥W → Fin 3, 27 * (A.filter (fun L => good f L)).card := by
          rw [Finset.mul_sum]
  have hex : ∃ f : ↥W → Fin 3, A.card ≤ 27 * (A.filter (fun L => good f L)).card := by
    by_contra h
    push Not at h
    have hlt : ∑ f : ↥W → Fin 3, 27 * (A.filter (fun L => good f L)).card <
        ∑ _f : ↥W → Fin 3, A.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => h f)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    rw [mul_comm (Fintype.card _)] at hlt
    omega
  obtain ⟨f, hf⟩ := hex
  have hdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (part f i) (part f j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hp2
    exact hij (h1.symm.trans h2)
  let B := A.filter (fun L => good f L)
  let T := B.image triple
  have hBsub : B ⊆ A := Finset.filter_subset _ A
  have htriple_inj : Set.InjOn triple (B : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ hL₁ L₂ hL₂ heq
    have h₁ : L₁ ∈ A := hBsub hL₁
    have h₂ : L₂ ∈ A := hBsub hL₂
    calc L₁ = line[ℝ, (triple L₁).1, (triple L₁).2.1] := (htriple_line L₁ h₁).symm
      _ = line[ℝ, (triple L₂).1, (triple L₂).2.1] := by rw [heq]
      _ = L₂ := htriple_line L₂ h₂
  have hTcard : T.card = B.card := Finset.card_image_of_injOn htriple_inj
  refine ⟨part f 0, part f 1, part f 2,
    Finset.filter_subset _ W, Finset.filter_subset _ W, Finset.filter_subset _ W,
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 1 2 (by decide),
    T, ?_, ?_, ?_⟩
  · rw [hTcard]
    have hfR : (A.card : ℝ) ≤ 27 * (B.card : ℝ) := by exact_mod_cast hf
    linarith
  · intro e he
    obtain ⟨L, hLB, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hLA, hgoodL⟩ := Finset.mem_filter.mp hLB
    refine ⟨hgoodL.1, hgoodL.2.1, hgoodL.2.2, ?_⟩
    rw [htriple_line L hLA]
    simp only [triple, dif_pos hLA]
    exact (htriple_mem L hLA 2).2
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨L₂, hL₂, rfl⟩ := Finset.mem_image.mp he₂
    have hL12 : L₁ = L₂ := by
      dsimp only at heq
      rw [htriple_line L₁ (hBsub hL₁), htriple_line L₂ (hBsub hL₂)] at heq
      exact heq
    rw [hL12]

end Scratch39973H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1.H1 := Scratch39973H1.h1
