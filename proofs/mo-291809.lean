import OMAStatements.S_mo_291809

open Set
open OMA.S_mo_291809

noncomputable section


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291809.main) := by
  classical
  intro h
  let U : Unit → ℕ → Set Unit := fun _ _ => univ
  have hbase : localBase U := by
    constructor
    · intro x n
      simp [U]
    · intro x O ho hx
      refine ⟨0, ?_⟩
      intro y hy
      cases x; cases y
      exact hx
  have hunit : cellularBound Unit 1 := by
    intro F hF hpair
    have hsub : Subsingleton F := by
      constructor
      intro a b
      apply Subtype.ext
      ext x
      cases x
      have ha := (hF a a.property).2
      have hb := (hF b b.property).2
      rcases ha with ⟨⟨⟩, ha⟩
      rcases hb with ⟨⟨⟩, hb⟩
      simp [ha, hb]
    letI := hsub
    have hh := Cardinal.mk_le_of_injective (f := fun (_ : F) => ()) (fun a b _ => Subsingleton.elim a b)
    simpa using hh
  let s : Set (Unit × List ℕ) := basic U 0 ((), [0])
  let t : Set (Unit × List ℕ) := basic U 0 ((), [1])
  let F : Set (Set (Unit × List ℕ)) := {s, t}
  have hs : @IsOpen _ (reedTopology U) s := by
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    exact ⟨0, ((), [0]), rfl⟩
  have ht : @IsOpen _ (reedTopology U) t := by
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    exact ⟨0, ((), [1]), rfl⟩
  have hdis : Disjoint s t := by
    rw [Set.disjoint_left]
    intro q hqs hqt
    simp only [s, t, basic, mem_setOf_eq] at hqs hqt
    rcases hqs with rfl | ⟨x, xs, hxs, hall, hx, rfl⟩ <;>
      rcases hqt with h | ⟨y, ys, hys, hally, hy, h⟩ <;> simp_all
  have hne : s ≠ t := by
    intro hst
    have : ((), [0]) ∈ t := by
      rw [← hst]
      exact Or.inl rfl
    have : ((), [0]) ∈ s := Or.inl rfl
    exact Set.disjoint_left.mp hdis this (by assumption)
  have hFopen : ∀ z ∈ F, @IsOpen _ (reedTopology U) z ∧ z.Nonempty := by
    intro z hz
    simp only [F, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨hs, ⟨((), [0]), Or.inl rfl⟩⟩
    · exact ⟨ht, ⟨((), [1]), Or.inl rfl⟩⟩
  have hFpair : F.Pairwise Disjoint := by
    simp only [F, Set.pairwise_insert, Set.pairwise_singleton, true_and, mem_singleton_iff]
    intro z hz hsz
    subst z
    exact ⟨hdis, hdis.symm⟩
  have hcard : Cardinal.mk F ≤ 1 := (h Unit U hbase 1).mp hunit F hFopen hFpair
  let f : Fin 2 → F := fun i => if i = 0 then ⟨s, by simp [F]⟩ else ⟨t, by simp [F]⟩
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  have hc := Cardinal.mk_le_of_injective hf
  have : (2 : Cardinal.{0}) ≤ 1 := by simpa using hc.trans hcard
  norm_num at this

