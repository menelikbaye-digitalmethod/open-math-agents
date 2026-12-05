import OMAStatements.S_mo_87037
import Mathlib
open Finset

open OMA.S_mo_87037

theorem mo87037_ext (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (hA : A.Nonempty) :
    ∀ (n i₀ : ℕ) (a : ℕ → ZMod p),
      (univ \ (range i₀).biUnion (fun j => A.image (fun y => y + a j))).card ≤ n →
      (∀ i < i₀, ∃ x ∈ A, ∀ j < i, x + a i ∉ A.image (fun y => y + a j)) →
      ∃ (k : ℕ) (b : ℕ → ZMod p),
        (∀ i < k, ∃ x ∈ A, ∀ j < i, x + b i ∉ A.image (fun y => y + b j)) ∧
        (range k).biUnion (fun j => A.image (fun y => y + b j)) = univ := by
  intro n
  induction n with
  | zero =>
    intro i₀ a hc hg
    refine ⟨i₀, a, hg, ?_⟩
    rw [Nat.le_zero, card_eq_zero, sdiff_eq_empty_iff_subset] at hc
    exact univ_subset_iff.mp hc
  | succ n ih =>
    intro i₀ a hc hg
    set U := (range i₀).biUnion (fun j => A.image (fun y => y + a j)) with hUdef
    by_cases hU : U = univ
    · exact ⟨i₀, a, hg, hU⟩
    obtain ⟨t, ht⟩ : ∃ t, t ∉ U := by
      by_contra hcon
      push Not at hcon
      exact hU (eq_univ_iff_forall.mpr hcon)
    obtain ⟨x0, hx0⟩ := hA
    let b : ℕ → ZMod p := fun j => if j = i₀ then t - x0 else a j
    have hb : ∀ j < i₀, b j = a j := fun j hj => if_neg (by omega)
    have hbi : b i₀ = t - x0 := if_pos rfl
    have hUb : (range i₀).biUnion (fun j => A.image (fun y => y + b j)) = U := by
      apply biUnion_congr rfl
      intro j hj
      rw [hb j (mem_range.mp hj)]
    have hU' : (range (i₀ + 1)).biUnion (fun j => A.image (fun y => y + b j)) =
        U ∪ A.image (fun y => y + (t - x0)) := by
      rw [range_add_one, biUnion_insert, hUb, hbi, union_comm]
    apply ih (i₀ + 1) b
    · rw [hU']
      have hlt : (univ \ (U ∪ A.image (fun y => y + (t - x0)))) ⊂ univ \ U := by
        rw [ssubset_iff_of_subset (sdiff_subset_sdiff le_rfl subset_union_left)]
        refine ⟨t, by simp [ht], ?_⟩
        simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or, not_and,
          not_not]
        intro _
        exact mem_image.mpr ⟨x0, hx0, by ring⟩
      have := card_lt_card hlt
      omega
    · intro i hi
      by_cases hii : i < i₀
      · obtain ⟨x, hx, hxj⟩ := hg i hii
        refine ⟨x, hx, fun j hj => ?_⟩
        rw [hb i hii, hb j (by omega)]
        exact hxj j hj
      · have hi0 : i = i₀ := by omega
        subst hi0
        refine ⟨x0, hx0, fun j hj => ?_⟩
        rw [hbi, hb j hj, show x0 + (t - x0) = t by ring]
        intro hmem
        apply ht
        rw [hUdef, mem_biUnion]
        exact ⟨j, mem_range.mpr hj, hmem⟩

theorem OMA.solution : type_of% @OMA.S_mo_87037.main := by
  intro p _ A hA
  obtain ⟨k, b, hg, hU⟩ := mo87037_ext p A hA p 0 (fun _ => 0)
    (by simp [ZMod.card]) (fun i hi => absurd hi (Nat.not_lt_zero _))
  refine ⟨k, b, ?_, hg⟩
  have h1 : p = ((range k).biUnion (fun j => A.image (fun y => y + b j))).card := by
    rw [hU, card_univ, ZMod.card]
  have h2 : ((range k).biUnion (fun j => A.image (fun y => y + b j))).card ≤ k * A.card := by
   calc ((range k).biUnion (fun j => A.image (fun y => y + b j))).card
      ≤ ∑ j ∈ range k, (A.image (fun y => y + b j)).card := card_biUnion_le
    _ ≤ ∑ j ∈ range k, A.card := sum_le_sum (fun j _ => card_image_le)
    _ = k * A.card := by rw [sum_const, card_range, smul_eq_mul]
  omega
