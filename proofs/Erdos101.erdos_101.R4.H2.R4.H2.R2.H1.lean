import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R4.H2.R4.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R4.H2.R4.H2.R2

/-! Prune by degree on `S = W0 ∪ W1 ∪ W2 ∪ W3`. While some point of `S` lies on fewer than `(c / 4) |V|` of
the remaining lines (and on at least one), delete the lines through it. Each point is used at most once, so
fewer than `(c / 4) |V| ^ 2` lines are deleted and at least `(3 c / 4) |V| ^ 2` survive. `Ui` is the set of
points of `Wi` still on a line. A surviving line keeps its point in each `Wi`, so it meets each `Ui` once.
Each point lies on at most `|V|` four-point lines (`pencil_bound` of the merged reduction
`Erdos101.erdos_101.R4`) and the degrees over `Ui` add up to the number of lines
(`rainbow_double_count_V0` of `Erdos101.erdos_101.R4.H2.R4`), so `|Ui| |V| ≥ (3 c / 4) |V| ^ 2`. -/

namespace OMA.W9E101CoreC

/-- Pruning by a degree threshold `d`: lines through low-degree points are deleted, each point once. -/
theorem prune {α β : Type} (inc : α → β → Prop) [∀ p, DecidablePred (inc p)] (d : ℝ) (hd : 0 ≤ d) :
    ∀ (n : ℕ) (S : Finset α), S.card ≤ n → ∀ A : Finset β,
      ∃ C ⊆ A, (A.card : ℝ) - d * (S.card : ℝ) ≤ (C.card : ℝ) ∧
        ∀ p ∈ S, 0 < (C.filter (fun L => inc p L)).card →
          d ≤ ((C.filter (fun L => inc p L)).card : ℝ) := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS A
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    refine ⟨A, Finset.Subset.refl A, ?_, ?_⟩
    · rw [hS0]
      simp
    · intro p hp
      rw [hS0] at hp
      simp at hp
  | succ n ih =>
    intro S hS A
    by_cases hbad : ∃ p ∈ S, 0 < (A.filter (fun L => inc p L)).card ∧
        ((A.filter (fun L => inc p L)).card : ℝ) < d
    · obtain ⟨p, hpS, _, hlt⟩ := hbad
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hpS⟩
      have hcardS : (S.erase p).card ≤ n := by
        rw [Finset.card_erase_of_mem hpS]
        omega
      obtain ⟨C, hCA, hCcard, hCdeg⟩ :=
        ih (S.erase p) hcardS (A.filter (fun L => ¬ inc p L))
      refine ⟨C, hCA.trans (Finset.filter_subset _ _), ?_, ?_⟩
      · have hsplit : (A.filter (fun L => inc p L)).card
            + (A.filter (fun L => ¬ inc p L)).card = A.card := by
          first
            | exact Finset.card_filter_add_card_filter_not _
            | exact Finset.filter_card_add_filter_neg_card_eq_card _
        have hsplitR : ((A.filter (fun L => inc p L)).card : ℝ)
            + ((A.filter (fun L => ¬ inc p L)).card : ℝ) = (A.card : ℝ) := by
          exact_mod_cast hsplit
        have hSc : ((S.erase p).card : ℝ) = (S.card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hpS, Nat.cast_sub hSpos, Nat.cast_one]
        rw [hSc] at hCcard
        nlinarith
      · intro q hqS hq
        by_cases hqp : q = p
        · exfalso
          rw [hqp] at hq
          obtain ⟨L, hL⟩ := Finset.card_pos.mp hq
          have hL' := Finset.mem_filter.mp hL
          exact (Finset.mem_filter.mp (hCA hL'.1)).2 hL'.2
        · exact hCdeg q (Finset.mem_erase.mpr ⟨hqp, hqS⟩) hq
    · refine ⟨A, Finset.Subset.refl A, ?_, ?_⟩
      · have h0 : 0 ≤ d * (S.card : ℝ) := mul_nonneg hd (Nat.cast_nonneg _)
        linarith
      · intro p hp hpos
        by_contra hlt
        exact hbad ⟨p, hp, hpos, not_le.mp hlt⟩

end OMA.W9E101CoreC

open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R2.H1 := by
  classical
  intro c hc _ V W0 W1 W2 W3 A0 h0V h1V h2V h3V _ _ _ _ _ _ hrain hA0
  have hd : (0 : ℝ) ≤ (c / 4) * (V.card : ℝ) := by positivity
  obtain ⟨S, hS⟩ : ∃ S : Finset ℝ², S = W0 ∪ W1 ∪ W2 ∪ W3 := ⟨_, rfl⟩
  have hSV : S ⊆ V := by
    rw [hS]
    exact Finset.union_subset (Finset.union_subset (Finset.union_subset h0V h1V) h2V) h3V
  have hSVc : (S.card : ℝ) ≤ (V.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hSV
  obtain ⟨C, hCA0, hCcard, hCdeg⟩ := OMA.W9E101CoreC.prune
    (fun (p : ℝ²) (L : AffineSubspace ℝ ℝ²) => p ∈ L)
    ((c / 4) * (V.card : ℝ)) hd S.card S le_rfl A0
  have hCfour : ∀ L ∈ C, L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
    fun L hL => (hrain L (hCA0 hL)).1
  have hCbig3 : (3 * c / 4) * (V.card : ℝ) ^ 2 ≤ (C.card : ℝ) := by
    have h1 : (c / 4) * (V.card : ℝ) * (S.card : ℝ)
        ≤ (c / 4) * (V.card : ℝ) * (V.card : ℝ) :=
      mul_le_mul_of_nonneg_left hSVc hd
    nlinarith
  have hCbig : (c / 4) * (V.card : ℝ) ^ 2 ≤ (C.card : ℝ) := by
    nlinarith [mul_nonneg hc.le (sq_nonneg (V.card : ℝ))]
  obtain ⟨Uf, hUf⟩ : ∃ Uf : Finset ℝ² → Finset ℝ², ∀ Wi,
      Uf Wi = Wi.filter (fun p => 0 < (C.filter (fun L => p ∈ L)).card) :=
    ⟨_, fun _ => rfl⟩
  have hsub : ∀ Wi, Uf Wi ⊆ Wi := by
    intro Wi
    rw [hUf]
    exact Finset.filter_subset _ _
  have hone : ∀ Wi : Finset ℝ², (∀ L ∈ A0, (Wi.filter (fun p => p ∈ L)).card = 1) →
      ∀ L ∈ C, ((Uf Wi).filter (fun p => p ∈ L)).card = 1 := by
    intro Wi hWi L hL
    have heq : (Uf Wi).filter (fun p => p ∈ L) = Wi.filter (fun p => p ∈ L) := by
      ext p
      rw [Finset.mem_filter, Finset.mem_filter, hUf, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hp, _⟩, hpL⟩
        exact ⟨hp, hpL⟩
      · rintro ⟨hp, hpL⟩
        exact ⟨⟨hp, Finset.card_pos.mpr ⟨L, Finset.mem_filter.mpr ⟨hL, hpL⟩⟩⟩, hpL⟩
    rw [heq]
    exact hWi L (hCA0 hL)
  have hsize : ∀ Wi : Finset ℝ², Wi ⊆ V →
      (∀ L ∈ A0, (Wi.filter (fun p => p ∈ L)).card = 1) →
      (c / 4) * (V.card : ℝ) ≤ ((Uf Wi).card : ℝ) := by
    intro Wi hWiV hWi
    have hsum := OMA.R_Erdos101_erdos_101_R4_H2_R4.rainbow_double_count_V0 (hone Wi hWi)
    have hdeg : ∀ p ∈ Uf Wi, (C.filter (fun L => p ∈ L)).card ≤ V.card := by
      intro p hp
      have h3 := OMA.R_Erdos101_erdos_101_R4.pencil_bound hCfour (hWiV (hsub Wi hp))
      omega
    have hle : C.card ≤ (Uf Wi).card * V.card := by
      calc C.card = ∑ p ∈ Uf Wi, (C.filter (fun L => p ∈ L)).card := hsum.symm
        _ ≤ ∑ _p ∈ Uf Wi, V.card := Finset.sum_le_sum hdeg
        _ = (Uf Wi).card * V.card := by rw [Finset.sum_const, smul_eq_mul]
    have hleR : (C.card : ℝ) ≤ ((Uf Wi).card : ℝ) * (V.card : ℝ) := by
      exact_mod_cast hle
    rcases Nat.eq_zero_or_pos V.card with hV0 | hVpos
    · rw [hV0]
      simp
    · have hVposR : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hVpos
      have h1 : (c / 4) * (V.card : ℝ) * (V.card : ℝ)
          ≤ ((Uf Wi).card : ℝ) * (V.card : ℝ) := by
        nlinarith
      exact le_of_mul_le_mul_right h1 hVposR
  have hdegU : ∀ Wi : Finset ℝ², Wi ⊆ S → ∀ p ∈ Uf Wi,
      (c / 4) * (V.card : ℝ) ≤ ((C.filter (fun L => p ∈ L)).card : ℝ) := by
    intro Wi hWiS p hp
    have hp' := hp
    rw [hUf] at hp'
    obtain ⟨hpW, hpos⟩ := Finset.mem_filter.mp hp'
    exact hCdeg p (hWiS hpW) hpos
  have h0S : W0 ⊆ S := by
    intro p hp
    rw [hS]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
  have h1S : W1 ⊆ S := by
    intro p hp
    rw [hS]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hp))
  have h2S : W2 ⊆ S := by
    intro p hp
    rw [hS]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
  have h3S : W3 ⊆ S := by
    intro p hp
    rw [hS]
    exact Finset.mem_union_right _ hp
  have r0 : ∀ L ∈ A0, (W0.filter (fun p => p ∈ L)).card = 1 := fun L hL => (hrain L hL).2.1
  have r1 : ∀ L ∈ A0, (W1.filter (fun p => p ∈ L)).card = 1 := fun L hL => (hrain L hL).2.2.1
  have r2 : ∀ L ∈ A0, (W2.filter (fun p => p ∈ L)).card = 1 :=
    fun L hL => (hrain L hL).2.2.2.1
  have r3 : ∀ L ∈ A0, (W3.filter (fun p => p ∈ L)).card = 1 :=
    fun L hL => (hrain L hL).2.2.2.2
  exact ⟨Uf W0, Uf W1, Uf W2, Uf W3, C, hsub W0, hsub W1, hsub W2, hsub W3, hCA0,
    fun L hL => ⟨hone W0 r0 L hL, hone W1 r1 L hL, hone W2 r2 L hL, hone W3 r3 L hL⟩,
    hCbig, hsize W0 h0V r0, hsize W1 h1V r1, hsize W2 h2V r2, hsize W3 h3V r3,
    hdegU W0 h0S, hdegU W1 h1S, hdegU W2 h2S, hdegU W3 h3S⟩
