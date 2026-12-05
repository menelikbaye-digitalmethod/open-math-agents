import OMAStatements.S_mo_164725
import Mathlib

/-! The original formalization is in PR #44133. Choose one radix wide enough
to encode the factor multiplicities of every polynomial and every pairwise
product in the input family. -/

open Polynomial Finset UniqueFactorizationMonoid

private theorem digit_add {α : Type*} (B : ℕ) (L : List α) (f g : α → ℕ) :
    Nat.ofDigits B (L.map fun q => f q + g q) =
      Nat.ofDigits B (L.map f) + Nat.ofDigits B (L.map g) := by
  induction L with
  | nil => simp
  | cons q L ih => simp only [List.map_cons, Nat.ofDigits_cons, ih]; ring

theorem OMA.solution : type_of% @OMA.S_mo_164725.main := by
  intro K _ F h
  classical
  let S := F ∪ image₂ (· * ·) F F
  let L := (S.biUnion fun f => (normalizedFactors f).toFinset).toList
  let M := S.sup fun f => (normalizedFactors f).card
  let B := M + 2
  let w (f : Polynomial K) := Nat.ofDigits B (L.map (normalizedFactors f).count)
  have inc {a} (ha : a ∈ F) : a ∈ S := mem_union_left _ ha
  have prod {a b} (ha : a ∈ F) (hb : b ∈ F) : a*b ∈ S :=
    mem_union_right _ (mem_image₂_of_mem ha hb)
  have bound {a} (ha : a ∈ S) : ∀ j ∈ L.map (normalizedFactors a).count, j < B := by
    rintro j hj
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hj
    have hm : (normalizedFactors a).card ≤ M :=
      le_sup (f := fun f => (normalizedFactors f).card) ha
    have := Multiset.count_le_card q (normalizedFactors a)
    dsimp [B]
    omega
  have support {a q} (ha : a ∈ S) (hq : q ∈ normalizedFactors a) : q ∈ L := by
    exact mem_toList.mpr (mem_biUnion.mpr ⟨a, ha, Multiset.mem_toFinset.mpr hq⟩)
  have decode {a b} (ha : a ∈ S) (hb : b ∈ S) (hm : a.Monic) (hn : b.Monic)
      (hw : w a = w b) : a = b := by
    have radix : 1 < B := by dsimp [B]; omega
    have ds := Nat.ofDigits_inj_of_len_eq radix (by simp) (bound ha) (bound hb) hw
    apply eq_of_monic_of_associated hm hn
    apply (associated_iff_normalizedFactors_eq_normalizedFactors hm.ne_zero hn.ne_zero).2
    apply Multiset.ext.2
    intro q
    by_cases hq : q ∈ L
    · exact List.map_inj_left.1 ds q hq
    · simp [Multiset.count_eq_zero_of_notMem (fun h => hq (support ha h)),
        Multiset.count_eq_zero_of_notMem (fun h => hq (support hb h))]
  have add {a b} (ha : a ∈ F) (hb : b ∈ F) : w (a*b) = w a + w b := by
    dsimp [w]
    rw [normalizedFactors_mul (h a ha).ne_zero (h b hb).ne_zero]
    simp_rw [Multiset.count_add]
    exact digit_add B L _ _
  refine ⟨w, fun a ha b hb => decode (inc ha) (inc hb) (h a ha) (h b hb), ?_⟩
  intro a ha b hb c hc d hd
  rw [← add ha hb, ← add hc hd]
  exact ⟨congrArg w, decode (prod ha hb) (prod hc hd) ((h a ha).mul (h b hb)) ((h c hc).mul (h d hd))⟩
