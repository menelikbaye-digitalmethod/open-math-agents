import OMAStatements.S_mo_488706
import Mathlib

/-!
Proof of mo-488706 (inclusion-exclusion). For a set `s` of cells, the permutations whose graph
contains `s` number `(n - |s|)!` when `s` is a partial permutation (extend it to some `π₀` by
`Equiv.extendSubtype`; the others are `π₀ σ` with `σ` fixing the rows of `s`) and `0` otherwise,
which is `weight s`. Swapping the sums, the right side is `∑_π ∑_{t ⊆ A(π)} (-1)^|t|` with `A(π)`
the forbidden patterns contained in the graph of `π`, which is `1` exactly when `A(π) = ∅`, i.e.
when `π` is admissible.
-/

open OMA.S_mo_488706 Finset
open scoped Classical

namespace OMA.P_mo_488706

variable {n : ℕ}

/-- Permutations whose graph contains `s`. -/
noncomputable def extP (s : Finset (Cell n)) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun π => ∀ c ∈ s, π c.1 = c.2

theorem ext_card_incompat (s : Finset (Cell n)) (h : ¬ Compatible s) : (extP s).card = 0 := by
  rw [card_eq_zero]
  unfold extP
  rw [filter_eq_empty_iff]
  intro π _ hπ
  apply h
  constructor
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only at hab
    apply Subtype.ext
    apply Prod.ext hab
    rw [← hπ a ha, ← hπ b hb, hab]
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only at hab
    apply Subtype.ext
    have : a.1 = b.1 := π.injective (by rw [hπ a ha, hπ b hb, hab])
    exact Prod.ext this hab

theorem ext_card_compat (s : Finset (Cell n)) (h : Compatible s) :
    (extP s).card = (n - s.card).factorial := by
  obtain ⟨hr, hc⟩ := h
  set R := s.image Prod.fst
  set C := s.image Prod.snd
  have hRs : R.card = s.card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    have := @hr ⟨a, ha⟩ ⟨b, hb⟩ hab
    exact congrArg Subtype.val this
  have hfb : Function.Bijective (fun c : s => (⟨c.1.1, mem_image_of_mem _ c.2⟩ : {x // x ∈ R})) := by
    refine ⟨fun a b hab => hr (congrArg Subtype.val hab), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨c, hc', rfl⟩ := mem_image.1 hx
    exact ⟨⟨c, hc'⟩, rfl⟩
  have hgb : Function.Bijective (fun c : s => (⟨c.1.2, mem_image_of_mem _ c.2⟩ : {x // x ∈ C})) := by
    refine ⟨fun a b hab => hc (congrArg Subtype.val hab), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨c, hc', rfl⟩ := mem_image.1 hx
    exact ⟨⟨c, hc'⟩, rfl⟩
  let e : {x // x ∈ R} ≃ {x // x ∈ C} :=
    (Equiv.ofBijective _ hfb).symm.trans (Equiv.ofBijective _ hgb)
  let π₀ : Equiv.Perm (Fin n) := e.extendSubtype
  have hπ₀ : ∀ c ∈ s, π₀ c.1 = c.2 := by
    intro c hcs
    have h1 := Equiv.extendSubtype_apply_of_mem e c.1 (mem_image_of_mem _ hcs)
    simp only [π₀]
    rw [h1]
    have : (Equiv.ofBijective _ hfb).symm ⟨c.1, mem_image_of_mem _ hcs⟩ = ⟨c, hcs⟩ := by
      rw [Equiv.symm_apply_eq]; rfl
    simp only [e, Equiv.trans_apply, this]
    rfl
  -- ext s ≃ permutations fixing R pointwise
  have key : (extP s).card = Fintype.card {σ : Equiv.Perm (Fin n) // ∀ a, ¬ (a ∉ R) → σ a = a} := by
    rw [Fintype.card_subtype]
    apply card_bij (fun π _ => π₀⁻¹ * π)
    · intro π hπ
      simp only [extP, mem_filter, mem_univ, true_and] at hπ ⊢
      intro a ha
      push Not at ha
      obtain ⟨c, hcs, rfl⟩ := mem_image.1 ha
      rw [Equiv.Perm.mul_apply, hπ c hcs, ← hπ₀ c hcs]; simp
    · intro a _ b _ hab
      exact mul_left_cancel hab
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ
      refine ⟨π₀ * σ, ?_, by simp⟩
      simp only [extP, mem_filter, mem_univ, true_and]
      intro c hcs
      rw [Equiv.Perm.mul_apply, hσ c.1 (not_not.2 (mem_image_of_mem Prod.fst hcs)), hπ₀ c hcs]
  rw [key, ← Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm (fun a => a ∉ R)),
    Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hRs]

theorem weight_eq (s : Finset (Cell n)) : weight s = ((extP s).card : ℤ) := by
  unfold weight
  split_ifs with h
  · rw [ext_card_compat s h]
  · rw [ext_card_incompat s h]; simp

end OMA.P_mo_488706

open OMA.P_mo_488706 in
theorem OMA.solution : type_of% @OMA.S_mo_488706.main := by
  intro n
  classical
  let A : Equiv.Perm (Fin n) → Finset (Finset (Cell n)) := fun π =>
    (patterns n).filter fun d => ∀ c ∈ d, π c.1 = c.2
  have hadm : ∀ π : Equiv.Perm (Fin n), Admissible π ↔ A π = ∅ := by
    intro π
    rw [filter_eq_empty_iff]
    constructor
    · rintro ⟨h1, h2⟩ d hd hcont
      simp only [patterns, mem_filter, mem_univ, true_and] at hd
      rcases hd with ⟨i, rfl⟩ | ⟨i, j, u, v, hij, huv, rfl⟩
      · exact h1 i (hcont (i, i) (mem_singleton_self _))
      · have hu := hcont (i, u) (by simp)
        have hv := hcont (j, v) (by simp)
        have := h2 i j hij
        simp only at hu hv
        rw [hu, hv] at this
        unfold Nat.dist at this
        omega
    · intro h
      refine ⟨fun i hi => h (show ({(i, i)} : Finset (Cell n)) ∈ patterns n from ?_) ?_,
        fun i j hij => ?_⟩
      · simp [patterns, Forbidden]
      · intro c hc; rw [mem_singleton] at hc; subst hc; exact hi
      · by_contra hle
        have hne : (π i).val ≠ (π j).val := fun e =>
          (by omega : i ≠ j) (π.injective (Fin.ext e)) |>.elim
        apply h (show ({(i, π i), (j, π j)} : Finset (Cell n)) ∈ patterns n from ?_)
        · intro c hc
          simp only [mem_insert, mem_singleton] at hc
          rcases hc with rfl | rfl <;> rfl
        · simp only [patterns, mem_filter, mem_univ, true_and, Forbidden]
          right
          refine ⟨i, j, π i, π j, hij, ?_, rfl⟩
          unfold Nat.dist at hle
          omega
  have hsub : ∀ (π : Equiv.Perm (Fin n)) (t : Finset (Finset (Cell n))), t ⊆ patterns n →
      ((∀ c ∈ t.biUnion id, π c.1 = c.2) ↔ t ⊆ A π) := by
    intro π t ht
    constructor
    · intro h d hd
      simp only [A, mem_filter]
      exact ⟨ht hd, fun c hc => h c (mem_biUnion.2 ⟨d, hd, hc⟩)⟩
    · intro h c hc
      obtain ⟨d, hd, hcd⟩ := mem_biUnion.1 hc
      exact (mem_filter.1 (h hd)).2 c hcd
  have hcount : (count n : ℤ) = ∑ π : Equiv.Perm (Fin n), if A π = ∅ then (1 : ℤ) else 0 := by
    rw [count, card_filter]
    push_cast
    apply sum_congr rfl
    intro π _
    rw [if_congr (hadm π) rfl rfl]
  rw [hcount]
  calc (∑ π : Equiv.Perm (Fin n), if A π = ∅ then (1 : ℤ) else 0)
      = ∑ π : Equiv.Perm (Fin n), ∑ t ∈ (A π).powerset, (-1 : ℤ) ^ t.card := by
        apply sum_congr rfl; intro π _; rw [sum_powerset_neg_one_pow_card]
    _ = ∑ π : Equiv.Perm (Fin n), ∑ t ∈ (patterns n).powerset,
          if (∀ c ∈ t.biUnion id, π c.1 = c.2) then (-1 : ℤ) ^ t.card else 0 := by
        apply sum_congr rfl; intro π _
        rw [← sum_filter]
        apply sum_congr _ (fun _ _ => rfl)
        ext t
        simp only [mem_powerset, mem_filter]
        constructor
        · intro h
          have ht : t ⊆ patterns n := h.trans (filter_subset _ _)
          exact ⟨ht, (hsub π t ht).2 h⟩
        · rintro ⟨ht, h⟩
          exact (hsub π t ht).1 h
    _ = ∑ t ∈ (patterns n).powerset, ∑ π : Equiv.Perm (Fin n),
          if (∀ c ∈ t.biUnion id, π c.1 = c.2) then (-1 : ℤ) ^ t.card else 0 := sum_comm
    _ = ∑ t ∈ (patterns n).powerset, (-1 : ℤ) ^ t.card * weight (t.biUnion id) := by
        apply sum_congr rfl; intro t _
        rw [weight_eq, extP, card_filter]
        push_cast
        rw [mul_sum]
        apply sum_congr rfl; intro π _
        split_ifs <;> simp
