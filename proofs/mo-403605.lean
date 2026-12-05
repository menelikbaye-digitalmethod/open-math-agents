import OMAStatements.S_mo_403605
import Mathlib

namespace MO403605
open OMA.S_mo_403605

/-- an `F_σδ` subset of a compact space is Lindelöf -/
lemma isLindelof_of_FSigmaDelta {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (F : ℕ → ℕ → Set Y) (hF : ∀ n m, IsClosed (F n m)) :
    IsLindelof (⋂ n, ⋃ m, F n m) := by
  set A := ⋂ n, ⋃ m, F n m with hAdef
  rw [isLindelof_iff_countable_subcover]
  intro ι U hU hcov
  by_contra hbad
  -- `Good S`: `A ∩ S` has a countable subcover
  let Good : Set Y → Prop := fun S => ∃ t : Set ι, t.Countable ∧ A ∩ S ⊆ ⋃ i ∈ t, U i
  have hA : ¬ Good Set.univ := by
    rintro ⟨t, ht, hsub⟩
    exact hbad ⟨t, ht, by simpa using hsub⟩
  -- splitting step
  have split : ∀ (S : Set Y) (k : ℕ), ¬ Good S → ∃ m, ¬ Good (S ∩ F k m) := by
    intro S k hS
    by_contra hall
    push_neg at hall
    choose t ht hsub using hall
    apply hS
    refine ⟨⋃ m, t m, Set.countable_iUnion ht, ?_⟩
    intro y ⟨hyA, hyS⟩
    have : y ∈ ⋃ m, F k m := Set.mem_iInter.mp hyA k
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp this
    have := hsub m ⟨hyA, hyS, hm⟩
    simp only [Set.mem_iUnion] at this ⊢
    obtain ⟨i, hi, hiU⟩ := this
    exact ⟨i, ⟨m, hi⟩, hiU⟩
  choose mf hmf using split
  -- the decreasing sequence of closed sets
  let C : ℕ → {S : Set Y // ¬ Good S ∧ IsClosed S} := fun k =>
    Nat.rec ⟨Set.univ, hA, isClosed_univ⟩
      (fun k Ck => ⟨Ck.1 ∩ F k (mf Ck.1 k Ck.2.1), hmf _ _ _, Ck.2.2.inter (hF _ _)⟩) k
  have hCsucc : ∀ k, (C (k + 1)).1 = (C k).1 ∩ F k (mf (C k).1 k (C k).2.1) := fun k => rfl
  have hCmono : ∀ k, (C (k + 1)).1 ⊆ (C k).1 := fun k => by
    rw [hCsucc]; exact Set.inter_subset_left
  set K := ⋂ k, (C k).1
  have hKA : K ⊆ A := by
    intro y hy
    refine Set.mem_iInter.mpr fun n => Set.mem_iUnion.mpr ⟨mf (C n).1 n (C n).2.1, ?_⟩
    have := Set.mem_iInter.mp hy (n + 1)
    rw [hCsucc] at this
    exact this.2
  have hKc : IsCompact K := (isClosed_iInter fun k => (C k).2.2).isCompact
  obtain ⟨t, htK⟩ := hKc.elim_finite_subcover U hU (hKA.trans hcov)
  set V := ⋃ i ∈ t, U i
  have hVo : IsOpen V := isOpen_biUnion fun i _ => hU i
  -- some `C k` lies in `V`
  have : ∃ k, (C k).1 ⊆ V := by
    by_contra hno
    push_neg at hno
    have hne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => (C k).1 \ V) (fun k => Set.diff_subset_diff_left (hCmono k))
      (fun k => Set.diff_nonempty.mpr (hno k))
      ((C 0).2.2.sdiff hVo).isCompact (fun k => (C k).2.2.sdiff hVo)
    obtain ⟨y, hy⟩ := hne
    have hyK : y ∈ K := Set.mem_iInter.mpr fun k => (Set.mem_iInter.mp hy k).1
    exact (Set.mem_iInter.mp hy 0).2 (htK hyK)
  obtain ⟨k, hk⟩ := this
  apply (C k).2.1
  refine ⟨(t : Set ι), t.countable_toSet, ?_⟩
  intro y hy
  have := hk hy.2
  simp only [V, Set.mem_iUnion] at this
  obtain ⟨i, hi, hiU⟩ := this
  simp only [Set.mem_iUnion]
  exact ⟨i, by simpa using hi, hiU⟩

/-- an uncountable discrete space -/
def D : Type := ℝ

instance : TopologicalSpace D := ⊥
instance : DiscreteTopology D := ⟨rfl⟩

lemma D_uncountable : ¬ (Set.univ : Set D).Countable := Cardinal.not_countable_real

theorem disproof : ¬ (∀ (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SigmaCompactSpace X] (A : Set X), IsOpen A → IsKAnalytic A) := by
  intro h
  obtain ⟨Z, _, ⟨Y, _, _, B, ⟨F, hF, rfl⟩, ⟨e⟩⟩, f, hf, hfs⟩ :=
    h (OnePoint D) (Set.range OnePoint.some) OnePoint.isOpen_range_coe
  -- `Z` is Lindelöf
  have hB : IsLindelof (⋂ n, ⋃ m, F n m) := isLindelof_of_FSigmaDelta F hF
  have hBs : IsLindelof (Set.univ : Set (⋂ n, ⋃ m, F n m : Set Y)) :=
    isLindelof_univ_iff.mpr (isLindelof_iff_lindelofSpace.mp hB)
  have hZ : IsLindelof (Set.univ : Set Z) := by
    have := hBs.image e.symm.continuous
    rwa [Set.image_univ_of_surjective e.symm.surjective] at this
  -- so the range of `some` is Lindelöf in `OnePoint D`
  have hR : IsLindelof (Set.range (OnePoint.some : D → OnePoint D)) := by
    have := (hZ.image hf).image continuous_subtype_val
    rwa [Set.image_univ_of_surjective hfs, Set.image_univ, Subtype.range_coe] at this
  rw [isLindelof_iff_countable_subcover] at hR
  obtain ⟨t, ht, hsub⟩ := hR (fun d : D => {(d : OnePoint D)})
    (fun d => by
      have : ({(d : OnePoint D)} : Set (OnePoint D)) = OnePoint.some '' {d} := by simp
      rw [this, OnePoint.isOpen_image_coe]
      exact isOpen_discrete _)
    (by
      rintro _ ⟨d, rfl⟩
      exact Set.mem_iUnion.mpr ⟨d, rfl⟩)
  apply D_uncountable
  refine ht.mono fun d _ => ?_
  have := hsub ⟨d, rfl⟩
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at this
  obtain ⟨i, hi, hdi⟩ := this
  rw [OnePoint.coe_eq_coe] at hdi
  rwa [hdi]

end MO403605

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403605.main) := MO403605.disproof
