import OMAReductions.R_Erdos101_erdos_101_R4_H2_R1_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R4.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R4.H2.R1.H2.R3

/-! Prune by degree on `S = V0 ∪ V1 ∪ V2 ∪ V3`, where a point of `Vi` meets a tuple when it is its `i`-th
entry. While some point meets fewer than `(ρ / 4) |V|` of the remaining tuples (and at least one), delete the
tuples through it. Each point is used at most once, so fewer than `(ρ / 4) |V| ^ 2` tuples are deleted and at
least `(3 ρ / 4) |V| ^ 2` survive. `Ai` is the set of points of `Vi` still on a tuple. Two entries determine a
tuple, so `|Q'| ≤ |Ai| |V|`, which gives the size of `Ai`. -/

namespace OMA.W9E101CoreE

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

/-- The same pruning, stated without a fixed decidability instance for the degree. -/
theorem prune2 {α β : Type} (inc : α → β → Prop) (d : ℝ) (hd : 0 ≤ d)
    (S : Finset α) (A : Finset β) :
    ∃ C ⊆ A, (A.card : ℝ) - d * (S.card : ℝ) ≤ (C.card : ℝ) ∧
      ∀ p ∈ S, ∀ F : Finset β, (∀ L, L ∈ F ↔ L ∈ C ∧ inc p L) → 0 < F.card →
        d ≤ (F.card : ℝ) := by
  classical
  obtain ⟨C, hCA, hCcard, hCdeg⟩ := prune inc d hd S.card S le_rfl A
  refine ⟨C, hCA, hCcard, ?_⟩
  intro p hp F hF hpos
  have hFe : F = C.filter (fun L => inc p L) := by
    ext L
    rw [hF L, Finset.mem_filter]
  rw [hFe] at hpos ⊢
  exact hCdeg p hp hpos

end OMA.W9E101CoreE

open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R1_H2_R3.H1 := by
  classical
  intro ρ hρ _ V V0 V1 V2 V3 Q h0V h1V h2V h3V d01 d02 d03 d12 d13 d23 hmem hinj hQ
  have hd : (0 : ℝ) ≤ (ρ / 4) * (V.card : ℝ) := by positivity
  obtain ⟨S, hS⟩ : ∃ S : Finset ℝ², S = V0 ∪ V1 ∪ V2 ∪ V3 := ⟨_, rfl⟩
  have hSV : S ⊆ V := by
    rw [hS]
    exact Finset.union_subset (Finset.union_subset (Finset.union_subset h0V h1V) h2V) h3V
  have hSVc : (S.card : ℝ) ≤ (V.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hSV
  have h0S : V0 ⊆ S := by
    intro p hp
    rw [hS]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
  have h1S : V1 ⊆ S := by
    intro p hp
    rw [hS]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hp))
  have h2S : V2 ⊆ S := by
    intro p hp
    rw [hS]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
  have h3S : V3 ⊆ S := by
    intro p hp
    rw [hS]
    exact Finset.mem_union_right _ hp
  obtain ⟨C, hCQ, hCcard, hCdeg⟩ := OMA.W9E101CoreE.prune2
    (fun (p : ℝ²) (q : ℝ² × ℝ² × ℝ² × ℝ²) => (p ∈ V0 ∧ q.1 = p) ∨ (p ∈ V1 ∧ q.2.1 = p) ∨ (p ∈ V2 ∧ q.2.2.1 = p) ∨ (p ∈ V3 ∧ q.2.2.2 = p))
    ((ρ / 4) * (V.card : ℝ)) hd S Q
  have hCbig3 : (3 * ρ / 4) * (V.card : ℝ) ^ 2 ≤ (C.card : ℝ) := by
    have h1 : (ρ / 4) * (V.card : ℝ) * (S.card : ℝ)
        ≤ (ρ / 4) * (V.card : ℝ) * (V.card : ℝ) :=
      mul_le_mul_of_nonneg_left hSVc hd
    nlinarith
  have hCbig : (ρ / 4) * (V.card : ℝ) ^ 2 ≤ (C.card : ℝ) := by
    nlinarith [mul_nonneg hρ.le (sq_nonneg (V.card : ℝ))]
  have key0 : ∀ p ∈ V0, 0 < (C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.1 = p)).card →
      (ρ / 4) * (V.card : ℝ) ≤ ((C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.1 = p)).card : ℝ) := by
    intro p hp hpos
    have hn1 : p ∉ V1 := Finset.disjoint_left.mp d01 hp
    have hn2 : p ∉ V2 := Finset.disjoint_left.mp d02 hp
    have hn3 : p ∉ V3 := Finset.disjoint_left.mp d03 hp
    refine hCdeg p (h0S hp) _ ?_ hpos
    intro q
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hqC, hq⟩
      exact ⟨hqC, Or.inl ⟨hp, hq⟩⟩
    · rintro ⟨hqC, hq⟩
      refine ⟨hqC, ?_⟩
      rcases hq with h | h | h | h
      · exact h.2
      · exact absurd h.1 hn1
      · exact absurd h.1 hn2
      · exact absurd h.1 hn3
  have key1 : ∀ p ∈ V1, 0 < (C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.1 = p)).card →
      (ρ / 4) * (V.card : ℝ) ≤ ((C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.1 = p)).card : ℝ) := by
    intro p hp hpos
    have hn0 : p ∉ V0 := Finset.disjoint_right.mp d01 hp
    have hn2 : p ∉ V2 := Finset.disjoint_left.mp d12 hp
    have hn3 : p ∉ V3 := Finset.disjoint_left.mp d13 hp
    refine hCdeg p (h1S hp) _ ?_ hpos
    intro q
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hqC, hq⟩
      exact ⟨hqC, Or.inr (Or.inl ⟨hp, hq⟩)⟩
    · rintro ⟨hqC, hq⟩
      refine ⟨hqC, ?_⟩
      rcases hq with h | h | h | h
      · exact absurd h.1 hn0
      · exact h.2
      · exact absurd h.1 hn2
      · exact absurd h.1 hn3
  have key2 : ∀ p ∈ V2, 0 < (C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.2.1 = p)).card →
      (ρ / 4) * (V.card : ℝ) ≤ ((C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.2.1 = p)).card : ℝ) := by
    intro p hp hpos
    have hn0 : p ∉ V0 := Finset.disjoint_right.mp d02 hp
    have hn1 : p ∉ V1 := Finset.disjoint_right.mp d12 hp
    have hn3 : p ∉ V3 := Finset.disjoint_left.mp d23 hp
    refine hCdeg p (h2S hp) _ ?_ hpos
    intro q
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hqC, hq⟩
      exact ⟨hqC, Or.inr (Or.inr (Or.inl ⟨hp, hq⟩))⟩
    · rintro ⟨hqC, hq⟩
      refine ⟨hqC, ?_⟩
      rcases hq with h | h | h | h
      · exact absurd h.1 hn0
      · exact absurd h.1 hn1
      · exact h.2
      · exact absurd h.1 hn3
  have key3 : ∀ p ∈ V3, 0 < (C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.2.2 = p)).card →
      (ρ / 4) * (V.card : ℝ) ≤ ((C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.2.2 = p)).card : ℝ) := by
    intro p hp hpos
    have hn0 : p ∉ V0 := Finset.disjoint_right.mp d03 hp
    have hn1 : p ∉ V1 := Finset.disjoint_right.mp d13 hp
    have hn2 : p ∉ V2 := Finset.disjoint_right.mp d23 hp
    refine hCdeg p (h3S hp) _ ?_ hpos
    intro q
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hqC, hq⟩
      exact ⟨hqC, Or.inr (Or.inr (Or.inr ⟨hp, hq⟩))⟩
    · rintro ⟨hqC, hq⟩
      refine ⟨hqC, ?_⟩
      rcases hq with h | h | h | h
      · exact absurd h.1 hn0
      · exact absurd h.1 hn1
      · exact absurd h.1 hn2
      · exact h.2
  -- the parts
  have hm : ∀ q ∈ C,
      q.1 ∈ V0.filter (fun p => 0 < (C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.1 = p)).card) ∧
      q.2.1 ∈ V1.filter (fun p => 0 < (C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.1 = p)).card) ∧
      q.2.2.1 ∈ V2.filter (fun p => 0 < (C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.2.1 = p)).card) ∧
      q.2.2.2 ∈ V3.filter (fun p => 0 < (C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.2.2 = p)).card) := by
    intro q hq
    have hq' := hmem q (hCQ hq)
    exact ⟨Finset.mem_filter.mpr ⟨hq'.1,
        Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩⟩,
      Finset.mem_filter.mpr ⟨hq'.2.1,
        Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩⟩,
      Finset.mem_filter.mpr ⟨hq'.2.2.1,
        Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩⟩,
      Finset.mem_filter.mpr ⟨hq'.2.2.2,
        Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩⟩⟩
  -- sizes: two entries determine a tuple
  have hsize : ∀ A X : Finset ℝ², X ⊆ V → C.card ≤ A.card * X.card →
      (ρ / 4) * (V.card : ℝ) ≤ (A.card : ℝ) := by
    intro A X hXV hle
    have hle2 : C.card ≤ A.card * V.card :=
      hle.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hXV))
    have hleR : (C.card : ℝ) ≤ (A.card : ℝ) * (V.card : ℝ) := by
      exact_mod_cast hle2
    rcases Nat.eq_zero_or_pos V.card with hV0 | hVpos
    · rw [hV0]
      simp
    · have hVposR : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hVpos
      have h1 : (ρ / 4) * (V.card : ℝ) * (V.card : ℝ) ≤ (A.card : ℝ) * (V.card : ℝ) := by
        nlinarith
      exact le_of_mul_le_mul_right h1 hVposR
  have hc0 : C.card ≤ (V0.filter (fun p => 0 < (C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.1 = p)).card)).card
      * V1.card := by
    have h := Finset.card_le_card_of_injOn (s := C)
      (t := (V0.filter (fun p => 0 < (C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.1 = p)).card)) ×ˢ V1)
      (fun q => (q.1, q.2.1))
      (fun q hq => Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨(hm q (Finset.mem_coe.mp hq)).1, (hmem q (hCQ (Finset.mem_coe.mp hq))).2.1⟩))
      (fun q hq r hr h => hinj q (hCQ (Finset.mem_coe.mp hq)) r (hCQ (Finset.mem_coe.mp hr))
        (Or.inl ⟨(Prod.ext_iff.mp h).1, (Prod.ext_iff.mp h).2⟩))
    rwa [Finset.card_product] at h
  have hc1 : C.card ≤ (V1.filter (fun p => 0 < (C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.1 = p)).card)).card
      * V0.card := by
    have h := Finset.card_le_card_of_injOn (s := C)
      (t := (V1.filter (fun p => 0 < (C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.1 = p)).card)) ×ˢ V0)
      (fun q => (q.2.1, q.1))
      (fun q hq => Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨(hm q (Finset.mem_coe.mp hq)).2.1, (hmem q (hCQ (Finset.mem_coe.mp hq))).1⟩))
      (fun q hq r hr h => hinj q (hCQ (Finset.mem_coe.mp hq)) r (hCQ (Finset.mem_coe.mp hr))
        (Or.inl ⟨(Prod.ext_iff.mp h).2, (Prod.ext_iff.mp h).1⟩))
    rwa [Finset.card_product] at h
  have hc2 : C.card ≤ (V2.filter (fun p => 0 < (C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.2.1 = p)).card)).card
      * V0.card := by
    have h := Finset.card_le_card_of_injOn (s := C)
      (t := (V2.filter (fun p => 0 < (C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.2.1 = p)).card)) ×ˢ V0)
      (fun q => (q.2.2.1, q.1))
      (fun q hq => Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨(hm q (Finset.mem_coe.mp hq)).2.2.1, (hmem q (hCQ (Finset.mem_coe.mp hq))).1⟩))
      (fun q hq r hr h => hinj q (hCQ (Finset.mem_coe.mp hq)) r (hCQ (Finset.mem_coe.mp hr))
        (Or.inr (Or.inl ⟨(Prod.ext_iff.mp h).2, (Prod.ext_iff.mp h).1⟩)))
    rwa [Finset.card_product] at h
  have hc3 : C.card ≤ (V3.filter (fun p => 0 < (C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.2.2 = p)).card)).card
      * V0.card := by
    have h := Finset.card_le_card_of_injOn (s := C)
      (t := (V3.filter (fun p => 0 < (C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.2.2 = p)).card)) ×ˢ V0)
      (fun q => (q.2.2.2, q.1))
      (fun q hq => Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨(hm q (Finset.mem_coe.mp hq)).2.2.2, (hmem q (hCQ (Finset.mem_coe.mp hq))).1⟩))
      (fun q hq r hr h => hinj q (hCQ (Finset.mem_coe.mp hq)) r (hCQ (Finset.mem_coe.mp hr))
        (Or.inr (Or.inr (Or.inl ⟨(Prod.ext_iff.mp h).2, (Prod.ext_iff.mp h).1⟩))))
    rwa [Finset.card_product] at h
  exact ⟨V0.filter (fun p => 0 < (C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.1 = p)).card),
    V1.filter (fun p => 0 < (C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.1 = p)).card),
    V2.filter (fun p => 0 < (C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.2.1 = p)).card),
    V3.filter (fun p => 0 < (C.filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² => q.2.2.2 = p)).card),
    C, Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _,
    Finset.filter_subset _ _, hCQ, hm, hCbig,
    hsize _ V1 h1V hc0, hsize _ V0 h0V hc1, hsize _ V0 h0V hc2, hsize _ V0 h0V hc3,
    fun p hp => key0 p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2,
    fun p hp => key1 p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2,
    fun p hp => key2 p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2,
    fun p hp => key3 p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2⟩
