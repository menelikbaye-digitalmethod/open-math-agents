import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4
import Mathlib

/-!
# Pre-verified proof of PR #41907 H1 (`Erdos101.erdos_101.R2.H1.R4.H1`)
Credit: @DPS0340
-/

namespace Scratch41907H1

open EuclideanGeometry
open scoped Classical Finset

private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

theorem h1 :
    ∀ τ : ℝ, 0 < τ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
      ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      (∀ p ∈ V, τ * (V.card : ℝ) ≤
        {L ∈ linesWithPointsFor 4 (V : Set ℝ²) | p ∈ L}.ncard) →
      ∃ V0 V1 V2 : Finset ℝ²,
        V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧
        Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V1 V2 ∧
        ∃ T : Finset (V × V × V), ρ * (V.card : ℝ) ^ 2 ≤ T.card ∧
          (T : Set (V × V × V)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
          ∀ e ∈ T, (e.1 : ℝ²) ∈ V0 ∧ (e.2.1 : ℝ²) ∈ V1 ∧ (e.2.2 : ℝ²) ∈ V2 ∧
            line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
            (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := by
  intro τ hτ
  refine ⟨τ / 108, by positivity, 0, ?_⟩
  intro V _ _ hdeg
  let hfin := four_lines_finite V
  let A := hfin.toFinset
  have hA_mem : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun L hL =>
    hfin.mem_toFinset.mp hL
  have hA_card : τ * (V.card : ℝ) ^ 2 ≤ 4 * (A.card : ℝ) := by
    have hdeg_all : ∀ p ∈ V, τ * (V.card : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ) := by
      intro p hp
      have hset : ((A.filter (fun L => p ∈ L) : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)) =
          {L ∈ linesWithPointsFor 4 (V : Set ℝ²) | p ∈ L} := by
        ext L
        simp [A, hfin.mem_toFinset]
      have hnc : {L ∈ linesWithPointsFor 4 (V : Set ℝ²) | p ∈ L}.ncard =
          (A.filter (fun L => p ∈ L)).card := by
        rw [← hset, Set.ncard_coe_finset]
      have hp' := hdeg p hp
      rw [hnc] at hp'
      exact hp'
    have hsum_lb : τ * (V.card : ℝ) ^ 2 ≤ ∑ p ∈ V, ((A.filter (fun L => p ∈ L)).card : ℝ) := by
      calc τ * (V.card : ℝ) ^ 2
          = ∑ _p ∈ V, τ * (V.card : ℝ) := by simp [sq]; ring
        _ ≤ ∑ p ∈ V, ((A.filter (fun L => p ∈ L)).card : ℝ) :=
            Finset.sum_le_sum fun p hp => hdeg_all p hp
    have hcount_nat :
        (∑ L ∈ A, (V.filter (fun p => p ∈ L)).card) =
          ∑ p ∈ V, (A.filter (fun L => p ∈ L)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
    have hfour_nat : (∑ L ∈ A, (V.filter (fun p => p ∈ L)).card) = 4 * A.card := by
      rw [Finset.sum_congr rfl fun L hL => four_points (hA_mem L hL)]
      simp [mul_comm]
    have hcount_real :
        (∑ p ∈ V, ((A.filter (fun L => p ∈ L)).card : ℝ)) = 4 * (A.card : ℝ) := by
      have hnat : (∑ p ∈ V, (A.filter (fun L => p ∈ L)).card) = 4 * A.card :=
        hcount_nat.symm.trans hfour_nat
      exact_mod_cast hnat
    linarith
  have hA3 : ∀ L ∈ A, 3 ≤ (V.filter (fun p => p ∈ L)).card := fun L hL => by
    rw [four_points (hA_mem L hL)]
    omega
  let pickP : ∀ L, L ∈ A → Finset ℝ² := fun L hL =>
    (Finset.exists_subset_card_eq (hA3 L hL)).choose
  have hPsub : ∀ L (hL : L ∈ A), pickP L hL ⊆ V.filter (fun p => p ∈ L) := fun L hL =>
    (Finset.exists_subset_card_eq (hA3 L hL)).choose_spec.1
  have hPcard : ∀ L (hL : L ∈ A), (pickP L hL).card = 3 := fun L hL =>
    (Finset.exists_subset_card_eq (hA3 L hL)).choose_spec.2
  let pickE : ∀ L (hL : L ∈ A), Fin 3 ≃ ↥(pickP L hL) := fun L hL =>
    (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hPcard L hL, Fintype.card_fin])).symm
  have hpick_mem : ∀ L (hL : L ∈ A) (i : Fin 3),
      (pickE L hL i : ℝ²) ∈ V ∧ (pickE L hL i : ℝ²) ∈ L := fun L hL i =>
    Finset.mem_filter.mp (hPsub L hL (pickE L hL i).2)
  have hpick_line : ∀ L (hL : L ∈ A),
      line[ℝ, (pickE L hL 0 : ℝ²), (pickE L hL 1 : ℝ²)] = L := by
    intro L hL
    have hne : (pickE L hL 0 : ℝ²) ≠ (pickE L hL 1 : ℝ²) := by
      intro heq
      have h01 : (0 : Fin 3) = 1 := (pickE L hL).injective (Subtype.ext heq)
      exact absurd h01 (by decide)
    exact line_through (hA_mem L hL) (hpick_mem L hL 0).2 (hpick_mem L hL 1).2 hne
  let part (f : ↥V → Fin 3) (i : Fin 3) : Finset ℝ² :=
    V.filter (fun p => ∃ h : p ∈ V, f ⟨p, h⟩ = i)
  let good (f : ↥V → Fin 3) (L : AffineSubspace ℝ ℝ²) : Prop :=
    ∃ hL : L ∈ A,
      (pickE L hL 0 : ℝ²) ∈ part f 0 ∧
      (pickE L hL 1 : ℝ²) ∈ part f 1 ∧
      (pickE L hL 2 : ℝ²) ∈ part f 2
  have hL_cnt : ∀ L ∈ A,
      Fintype.card (↥V → Fin 3) ≤
        27 * (Finset.univ.filter (fun f : ↥V → Fin 3 => good f L)).card := by
    intro L hL
    let P := pickP L hL
    have hPV : P ⊆ V := (hPsub L hL).trans (Finset.filter_subset _ V)
    let e : Fin 3 ≃ ↥P := pickE L hL
    let ι : (↥(V \ P) → Fin 3) → (↥V → Fin 3) := fun g x =>
      if hx : (x : ℝ²) ∈ P then e.symm ⟨x, hx⟩
      else g ⟨x, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
    have hinj : Function.Injective ι := by
      intro g₁ g₂ h
      funext y
      have hy := Finset.mem_sdiff.mp y.2
      have hx := congr_fun h ⟨y.1, hy.1⟩
      simp only [ι, dif_neg hy.2] at hx
      exact hx
    have hgood : ∀ g : ↥(V \ P) → Fin 3, good (ι g) L := by
      intro g
      have hmem_i : ∀ i : Fin 3, (e i : ℝ²) ∈ part (ι g) i := by
        intro i
        have hV : (e i : ℝ²) ∈ V := (hpick_mem L hL i).1
        have hP : (e i : ℝ²) ∈ P := (e i).2
        refine Finset.mem_filter.mpr ⟨hV, hV, ?_⟩
        simp only [ι, dif_pos hP]
        exact e.symm_apply_apply i
      exact ⟨hL, hmem_i 0, hmem_i 1, hmem_i 2⟩
    have hsub : Finset.univ.image ι ⊆ Finset.univ.filter (fun f : ↥V → Fin 3 => good f L) := by
      intro f hf
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood g⟩
    have hle : Fintype.card (↥(V \ P) → Fin 3) ≤
        (Finset.univ.filter (fun f : ↥V → Fin 3 => good f L)).card := by
      calc Fintype.card (↥(V \ P) → Fin 3)
          = (Finset.univ : Finset (↥(V \ P) → Fin 3)).card := (Finset.card_univ).symm
        _ = (Finset.univ.image ι).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (Finset.univ.filter (fun f : ↥V → Fin 3 => good f L)).card := Finset.card_le_card hsub
    have hadd : (V \ P).card + 3 = V.card := by
      rw [← hPcard L hL]
      exact Finset.card_sdiff_add_card_eq_card hPV
    have hcards : Fintype.card (↥V → Fin 3) = 27 * Fintype.card (↥(V \ P) → Fin 3) := by
      simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [← hadd, pow_add]
      norm_num
      ring
    omega
  have hsum :
      A.card * Fintype.card (↥V → Fin 3) ≤
        ∑ f : ↥V → Fin 3, 27 * (A.filter (fun L => good f L)).card := by
    calc A.card * Fintype.card (↥V → Fin 3)
        = ∑ _L ∈ A, Fintype.card (↥V → Fin 3) := by simp
      _ ≤ ∑ L ∈ A, 27 * (Finset.univ.filter (fun f : ↥V → Fin 3 => good f L)).card :=
          Finset.sum_le_sum fun L hL => hL_cnt L hL
      _ = 27 * ∑ L ∈ A, (Finset.univ.filter (fun f : ↥V → Fin 3 => good f L)).card := by
          rw [Finset.mul_sum]
      _ = 27 * ∑ f ∈ (Finset.univ : Finset (↥V → Fin 3)), (A.filter (fun L => good f L)).card := by
          congr 1
          exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L f => good f L)
      _ = ∑ f : ↥V → Fin 3, 27 * (A.filter (fun L => good f L)).card := by
          rw [Finset.mul_sum]
  have hex : ∃ f : ↥V → Fin 3, A.card ≤ 27 * (A.filter (fun L => good f L)).card := by
    by_contra h
    push Not at h
    have hlt : ∑ f : ↥V → Fin 3, 27 * (A.filter (fun L => good f L)).card <
        ∑ _f : ↥V → Fin 3, A.card :=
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
  have hBsub : B ⊆ A := Finset.filter_subset _ A
  let mkTriple : ↥B → ↥V × ↥V × ↥V := fun x =>
    let hA := hBsub x.2
    (⟨(pickE x.1 hA 0 : ℝ²), (hpick_mem x.1 hA 0).1⟩,
     ⟨(pickE x.1 hA 1 : ℝ²), (hpick_mem x.1 hA 1).1⟩,
     ⟨(pickE x.1 hA 2 : ℝ²), (hpick_mem x.1 hA 2).1⟩)
  have hmk_line : ∀ x : ↥B, line[ℝ, ((mkTriple x).1 : ℝ²), ((mkTriple x).2.1 : ℝ²)] = x.1 := fun x =>
    hpick_line x.1 (hBsub x.2)
  have hmk_inj : Function.Injective mkTriple := by
    intro x y hxy
    apply Subtype.ext
    calc x.1 = line[ℝ, ((mkTriple x).1 : ℝ²), ((mkTriple x).2.1 : ℝ²)] := (hmk_line x).symm
      _ = line[ℝ, ((mkTriple y).1 : ℝ²), ((mkTriple y).2.1 : ℝ²)] := by rw [hxy]
      _ = y.1 := hmk_line y
  let T : Finset (↥V × ↥V × ↥V) := B.attach.image mkTriple
  have hTcard : T.card = B.card := by
    rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_attach]
  refine ⟨part f 0, part f 1, part f 2,
    Finset.filter_subset _ V, Finset.filter_subset _ V, Finset.filter_subset _ V,
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 1 2 (by decide),
    T, ?_, ?_, ?_⟩
  · rw [hTcard]
    have hfR : (A.card : ℝ) ≤ 27 * (B.card : ℝ) := by exact_mod_cast hf
    linarith
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp he₂
    have hx : x₁ = x₂ := by
      apply Subtype.ext
      dsimp only at heq
      rw [hmk_line x₁, hmk_line x₂] at heq
      exact heq
    rw [hx]
  · intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hLA, hgood⟩ := Finset.mem_filter.mp x.2
    obtain ⟨_, h0, h1, h2⟩ := hgood
    refine ⟨h0, h1, h2, ?_, ?_⟩
    · rw [hmk_line x]; exact hA_mem x.1 hLA
    · rw [hmk_line x]; exact (hpick_mem x.1 hLA 2).2

end Scratch41907H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4.H1 := Scratch41907H1.h1
