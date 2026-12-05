import OMAStatements.S_mo_404781

open Set OMA.S_mo_404781

private theorem isOpen_star {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)}
    (h𝒰 : OpenCover 𝒰) (A : Set X) : IsOpen (star A 𝒰) := by
  apply isOpen_sUnion
  intro U hU
  exact h𝒰.1 U hU.1

private theorem starMenger_of_pSpace_of_stronglyStarLindelof
    {X : Type*} [TopologicalSpace X] (hP : PSpace X)
    (hStrong : StronglyStarLindelof X) : StarMenger X := by
  classical
  intro 𝒰 h𝒰
  have hcover (n : ℕ) (x : X) : ∃ U ∈ 𝒰 n, x ∈ U := by
    apply mem_sUnion.mp
    rw [(h𝒰 n).2]
    exact mem_univ x
  choose pick hpick hxpick using hcover
  let W (x : X) : Set X := ⋂ n, pick n x
  have hW : OpenCover (range W) := by
    constructor
    · rintro U ⟨x, rfl⟩
      have hopen : IsOpen (⋂₀ range (fun n => pick n x)) := by
        apply hP _ (countable_range _)
        rintro U ⟨n, rfl⟩
        exact (h𝒰 n).1 _ (hpick n x)
      simpa only [sInter_range] using hopen
    · apply eq_univ_of_forall
      intro x
      exact mem_sUnion_of_mem (mem_iInter.mpr (fun n => hxpick n x)) (mem_range_self x)
  obtain ⟨A, hA, hAstar⟩ := hStrong (range W) hW
  obtain ⟨index, hindex⟩ := Set.countable_iff_exists_injective.mp hA
  let fibers (n : ℕ) : Set A := {a | index a = n}
  let 𝒱 (n : ℕ) : Set (Set X) := (fun a : A => pick n a) '' fibers n
  have h𝒱 (n : ℕ) : (𝒱 n).Finite ∧ 𝒱 n ⊆ 𝒰 n := by
    constructor
    · have hs : (fibers n).Subsingleton := by
        intro a ha b hb
        exact hindex ((show index a = n from ha).trans (show index b = n from hb).symm)
      exact hs.finite.image _
    · rintro _ ⟨a, _, rfl⟩
      exact hpick n a
  refine ⟨𝒱, h𝒱, ?_, ?_⟩
  · rintro _ ⟨n, V, hV, rfl⟩
    exact isOpen_star (h𝒰 n) V
  · apply eq_univ_of_forall
    intro x
    have hx : x ∈ star A (range W) := by
      rw [hAstar]
      exact mem_univ x
    rcases mem_sUnion.mp hx with ⟨U, ⟨hU, a, haU, haA⟩, hxU⟩
    rcases hU with ⟨y, rfl⟩
    let aIn : A := ⟨a, haA⟩
    let n := index aIn
    have hV : pick n a ∈ 𝒱 n := ⟨aIn, rfl, rfl⟩
    have hMeet : (pick n y ∩ pick n a).Nonempty :=
      ⟨a, mem_iInter.mp haU n, hxpick n a⟩
    have hxStar : x ∈ star (pick n a) (𝒰 n) :=
      mem_sUnion_of_mem (mem_iInter.mp hxU n) ⟨hpick n y, hMeet⟩
    exact mem_sUnion_of_mem hxStar ⟨n, pick n a, hV, rfl⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_404781.main) := by
  rintro ⟨X, t, _, _, hP, hStrong, hNot⟩
  exact hNot (@starMenger_of_pSpace_of_stronglyStarLindelof X t hP hStrong)
