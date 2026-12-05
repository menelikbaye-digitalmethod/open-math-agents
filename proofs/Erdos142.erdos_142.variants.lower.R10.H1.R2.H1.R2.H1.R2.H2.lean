import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R2
import Mathlib

/-!
# Covering a dyadic interval by translates

Double counting bounds the fraction of uncovered points that a single shift can cover.
Taking shifts in batches gives a cover after `m + 1` rounds of halving.
-/

open Finset

/-- If each step leaves at most `k / (k + 1)` of the points, then `k` steps suffice to halve
the remaining set. A set of size at most `2 ^ m` is covered after `m + 1` such rounds. -/
private theorem dyadicCover {α β : Type*} (P : α → β → Prop) [∀ x t, Decidable (P x t)]
    (D : Finset α) (m k : ℕ) (hD : D.card ≤ 2 ^ m) (hk : 0 < k)
    (hstep : ∀ U ⊆ D, ∃ t, (k + 1) * (U.filter fun x => ¬ P x t).card ≤ k * U.card) :
    ∃ T : Finset β, T.card ≤ (m + 1) * k ∧ ∀ x ∈ D, ∃ t ∈ T, P x t := by
  classical
  have batch (j : ℕ) (U : Finset α) (hU : U ⊆ D) :
      ∃ (T : Finset β) (V : Finset α), T.card ≤ j ∧ V ⊆ U ∧
        (k + j) * V.card ≤ k * U.card ∧ ∀ x ∈ U, x ∈ V ∨ ∃ t ∈ T, P x t := by
    induction j generalizing U with
    | zero =>
      exact ⟨∅, U, by simp, Subset.rfl, by simp, fun _ hx => Or.inl hx⟩
    | succ j ih =>
      obtain ⟨t, ht⟩ := hstep U hU
      let W := U.filter fun x => ¬ P x t
      have hW : W ⊆ U := filter_subset _ _
      obtain ⟨T, V, hT, hV, hcard, hcover⟩ := ih W (hW.trans hU)
      refine ⟨insert t T, V, (card_insert_le t T).trans (Nat.add_le_add_right hT 1),
        hV.trans hW, ?_, ?_⟩
      · calc
          (k + (j + 1)) * V.card = (k + j) * V.card + V.card := by
            rw [← Nat.add_assoc, Nat.add_mul, Nat.one_mul]
          _ ≤ k * W.card + W.card := Nat.add_le_add hcard (card_le_card hV)
          _ = (k + 1) * W.card := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ k * U.card := ht
      · intro x hx
        by_cases hxt : P x t
        · exact Or.inr ⟨t, mem_insert_self _ _, hxt⟩
        · rcases hcover x (mem_filter.mpr ⟨hx, hxt⟩) with hxV | ⟨u, hu, hxu⟩
          · exact Or.inl hxV
          · exact Or.inr ⟨u, mem_insert_of_mem hu, hxu⟩
  have rounds (j : ℕ) :
      ∃ (T : Finset β) (V : Finset α), T.card ≤ j * k ∧ V ⊆ D ∧
        2 ^ j * V.card ≤ D.card ∧ ∀ x ∈ D, x ∈ V ∨ ∃ t ∈ T, P x t := by
    induction j with
    | zero =>
      exact ⟨∅, D, by simp, Subset.rfl, by simp, fun _ hx => Or.inl hx⟩
    | succ j ih =>
      obtain ⟨T, V, hT, hV, hcard, hcover⟩ := ih
      obtain ⟨T', W, hT', hW, hbatch, hcover'⟩ := batch k V hV
      have hhalf : 2 * W.card ≤ V.card := by
        apply Nat.le_of_mul_le_mul_left _ hk
        rw [← Nat.mul_assoc, Nat.mul_two]
        exact hbatch
      refine ⟨T ∪ T', W, ?_, hW.trans hV, ?_, ?_⟩
      · rw [Nat.succ_mul]
        exact (card_union_le _ _).trans (Nat.add_le_add hT hT')
      · rw [pow_succ, Nat.mul_assoc]
        exact (Nat.mul_le_mul_left _ hhalf).trans hcard
      · intro x hx
        rcases hcover x hx with hxV | ⟨t, ht, hxt⟩
        · rcases hcover' x hxV with hxW | ⟨t, ht, hxt⟩
          · exact Or.inl hxW
          · exact Or.inr ⟨t, mem_union_right _ ht, hxt⟩
        · exact Or.inr ⟨t, mem_union_left _ ht, hxt⟩
  obtain ⟨T, V, hT, -, hV, hcover⟩ := rounds (m + 1)
  have hVzero : V.card = 0 := by
    by_contra hne
    have hlarge : 2 ^ (m + 1) ≤ 2 ^ (m + 1) * V.card := by
      simpa using Nat.mul_le_mul_left (2 ^ (m + 1)) (Nat.one_le_iff_ne_zero.mpr hne)
    have hle := hlarge.trans (hV.trans hD)
    rw [pow_succ] at hle
    have hpos : 0 < (2 : ℕ) ^ m := by positivity
    omega
  exact ⟨T, hT, fun x hx => (hcover x hx).resolve_left (by simp [card_eq_zero.mp hVzero])⟩

/-- A shift covering the most points covers at least the average. The shift-counting argument
is adapted from `proofs/Erdos142.erdos_142.variants.lower.R10.H1.R2.H2.lean`. -/
private theorem exists_covering_shift {N : ℕ} (hN : 0 < N) (S U : Finset ℕ)
    (hS : ∀ s ∈ S, s < 2 * N) (hSU : ∀ x ∈ U, ∀ s ∈ S, x ≤ s) :
    ∃ t : ℕ, U.card * S.card ≤ (2 * N) * (U.filter fun x => x + t ∈ S).card := by
  let A := range (2 * N)
  let P (x t : ℕ) := x + t ∈ S
  have hdegree : ∀ x ∈ U, S.card ≤ (A.bipartiteAbove P x).card := by
    intro x hx
    apply card_le_card_of_injOn (fun s => s - x)
    · intro s hs
      change s - x ∈ A.bipartiteAbove P x
      refine (mem_bipartiteAbove P).mpr ⟨mem_range.mpr ((Nat.sub_le _ _).trans_lt (hS s hs)), ?_⟩
      change x + (s - x) ∈ S
      rwa [Nat.add_sub_of_le (hSU x hx s hs)]
    · intro s hs u hu he
      have hxs := hSU x hx s hs
      have hxu := hSU x hx u hu
      dsimp at he
      omega
  obtain ⟨t, -, hmax⟩ := exists_max_image A (fun t => (U.bipartiteBelow P t).card)
    (nonempty_range_iff.mpr (by omega))
  refine ⟨t, ?_⟩
  simpa only [A, card_range, bipartiteBelow, P] using card_mul_le_card_mul P hdegree hmax

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R2.H2 := by
  refine ⟨4, by norm_num, ?_⟩
  intro m S hs hshell
  let N := 2 ^ m
  have hN : 0 < N := by dsimp [N]; positivity
  have hSlt (s : ℕ) (hs : s ∈ S) : s < 2 * N := by
    simpa only [N, hshell s hs, pow_succ, Nat.mul_comm] using Nat.lt_log2_self (n := s)
  have hxs (x : ℕ) (hx : x < N) (s : ℕ) (hs : s ∈ S) : x ≤ s := by
    by_cases hz : s = 0
    · subst s
      have hm : m = 0 := by simpa [Nat.log2_zero] using (hshell 0 hs).symm
      simpa [N, hm] using hx
    · have hlow := Nat.log2_self_le hz
      rw [hshell s hs] at hlow
      exact hx.le.trans hlow
  let k := (2 * N) / S.card + 1
  have hkpos : 0 < k := by dsimp [k]; positivity
  have hklo : 2 * N ≤ k * S.card :=
    ((Nat.div_lt_iff_lt_mul hs.card_pos).mp (Nat.lt_succ_self _)).le
  have hShi : S.card ≤ 2 * N := by
    rw [← card_range (2 * N)]
    exact card_le_card fun s hs => mem_range.mpr (hSlt s hs)
  have hkhi : k * S.card ≤ 4 * N := by
    dsimp [k]
    rw [Nat.add_mul, Nat.one_mul]
    have hdiv := Nat.div_mul_le_self (2 * N) S.card
    omega
  have hstep (U : Finset ℕ) (hU : U ⊆ range N) :
      ∃ t : ℕ, (k + 1) * (U.filter fun x => x + t ∉ S).card ≤ k * U.card := by
    obtain ⟨t, ht⟩ := exists_covering_shift hN S U hSlt
      (fun x hx => hxs x (mem_range.mp (hU hx)))
    let V := U.filter fun x => x + t ∈ S
    let W := U.filter fun x => x + t ∉ S
    have hV : U.card ≤ k * V.card := by
      apply Nat.le_of_mul_le_mul_right _ hs.card_pos
      calc
        U.card * S.card ≤ (2 * N) * V.card := ht
        _ ≤ (k * S.card) * V.card := Nat.mul_le_mul_right _ hklo
        _ = (k * V.card) * S.card := by ac_rfl
    have hW : W.card ≤ U.card := card_filter_le _ _
    have hsplit : V.card + W.card = U.card := card_filter_add_card_filter_not _
    refine ⟨t, ?_⟩
    calc
      (k + 1) * W.card = k * W.card + W.card := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ k * W.card + k * V.card := Nat.add_le_add_left (hW.trans hV) _
      _ = k * U.card := by rw [← Nat.mul_add, Nat.add_comm W.card, hsplit]
  obtain ⟨T, hT, hcover⟩ :=
    dyadicCover (fun x t => x + t ∈ S) (range N) m k (by simp [N]) hkpos hstep
  have hchoose (x : ℕ) : ∃ t : T, x % N + (t : ℕ) ∈ S := by
    obtain ⟨t, ht, hxt⟩ := hcover (x % N) (mem_range.mpr (Nat.mod_lt x hN))
    exact ⟨⟨t, ht⟩, hxt⟩
  choose shift hshift using hchoose
  let col (x : ℕ) : ℕ := (T.equivFin (shift x)).val
  refine ⟨T.card, col, fun x => x + (shift x : ℕ), ?_, ?_, ?_⟩
  · have hbound : T.card * S.card ≤ 4 * (m + 1) * N := calc
      T.card * S.card ≤ ((m + 1) * k) * S.card := Nat.mul_le_mul_right _ hT
      _ = (m + 1) * (k * S.card) := Nat.mul_assoc _ _ _
      _ ≤ (m + 1) * (4 * N) := Nat.mul_le_mul_left _ hkhi
      _ = 4 * (m + 1) * N := by ac_rfl
    exact_mod_cast (show T.card * S.card ≤ 4 * (m + 1) * 2 ^ m from hbound)
  · intro x hx
    refine ⟨(T.equivFin (shift x)).isLt, ?_⟩
    have hxN : x < N := hx
    simpa only [Nat.mod_eq_of_lt hxN] using hshift x
  · intro x _ y _ hxy
    have heq : shift x = shift y := T.equivFin.injective (Fin.ext hxy)
    change x + (shift x : ℕ) + y = y + (shift y : ℕ) + x
    rw [heq]
    ac_rfl
