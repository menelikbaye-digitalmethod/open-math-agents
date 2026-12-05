import OMAReductions.R_Erdos151_erdos_151_R1

namespace OMA.R_Erdos151_erdos_151_R1_H2_R2

open SimpleGraph

set_option maxHeartbeats 1800000 in
private theorem extract_cluster {vertices : Type*} [Fintype vertices] [DecidableEq vertices]
    (subject : SimpleGraph vertices) (forbidden : ¬ ∃ hit : SimpleGraph vertices, hit.CliqueFree 3 ∧
      ∀ face, subject.IsBigMaximalClique face → ∃ left ∈ face, ∃ right ∈ face, hit.Adj left right) :
    let hard := {face : Finset vertices // subject.IsBigMaximalClique face ∧ ¬ ∃ edge : Finset vertices,
      edge.card = 2 ∧ edge ⊆ face ∧ ∀ other, subject.IsBigMaximalClique other → edge ⊆ other → face = other}
    ∃ faces : Finset hard, 3 ≤ faces.card ∧
      (∀ smaller : Finset hard, smaller < faces → 2 * smaller.card ≤ (smaller.biUnion fun face => face.val).card) ∧
      (((faces.biUnion fun face => face.val).card + 1 = 2 * faces.card ∧ ∀ owner ∈ faces,
          (faces.biUnion fun face => face.val).card ≤ ((faces.erase owner).biUnion fun face => face.val).card + 1) ∨
       ((faces.biUnion fun face => face.val).card + 2 = 2 * faces.card ∧ ∀ owner ∈ faces,
          (faces.erase owner).biUnion (fun face => face.val) = faces.biUnion (fun face => face.val))) := by
  classical
  let pairGraph (edges : Finset (Finset vertices)) : SimpleGraph vertices :=
    { Adj := fun first second => first ≠ second ∧ {first, second} ∈ edges
      symm := ⟨fun first second h => ⟨h.1.symm, by simpa [Finset.pair_comm] using h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }

  have extend_triangle
      {graph : SimpleGraph vertices} {first second third : vertices} (one : graph.Adj first second)
      (two : graph.Adj first third) (three : graph.Adj second third) :
      ∃ maximal : Finset vertices, graph.IsBigMaximalClique maximal ∧ {first, second, third} ⊆ maximal := by
    have start : graph.IsNClique 3 {first, second, third} := is3Clique_triple_iff.mpr ⟨one, two, three⟩
    let family : Set (Finset vertices) := {candidate | graph.IsClique (candidate : Set vertices)}
    have belongs : {first, second, third} ∈ family := start.isClique
    obtain ⟨maximal, inside, full⟩ := (Set.toFinite family).exists_le_maximal belongs
    have grows := Finset.card_le_card inside
    have card := start.card_eq
    exact ⟨maximal, ⟨full, by omega⟩, inside⟩

  have mixed_triangle_free
      (graph : SimpleGraph vertices) (single matched : Finset (Finset vertices))
      (inGraph : pairGraph (single ∪ matched) ≤ graph)
      (onePer : ∀ face : Finset vertices, graph.IsBigMaximalClique face →
        ∀ first ∈ single, ∀ second ∈ single, first ⊆ face → second ⊆ face → first = second)
      (apart : ∀ first ∈ matched, ∀ second ∈ matched, first ≠ second → Disjoint first second) :
      (pairGraph (single ∪ matched)).CliqueFree 3 := by
    intro triangle existsTriangle
    obtain ⟨first, second, third, one, two, three, _⟩ := is3Clique_iff.mp existsTriangle
    obtain ⟨face, full, inside⟩ := extend_triangle (inGraph one) (inGraph two) (inGraph three)
    have firstIn : first ∈ face := inside (by simp)
    have secondIn : second ∈ face := inside (by simp)
    have thirdIn : third ∈ face := inside (by simp)
    have distinct (pivot near far : vertices) (pn : pivot ≠ near) (pf : pivot ≠ far) (nf : near ≠ far) :
        ({pivot, near} : Finset vertices) ≠ {pivot, far} := by
      intro equal
      have member : near ∈ ({pivot, far} : Finset vertices) := equal ▸ (by simp : near ∈ ({pivot, near} : Finset vertices))
      simpa [pn.symm, nf] using member
    have different12 := distinct first second third one.ne two.ne three.ne
    have different13 : ({first, second} : Finset vertices) ≠ {second, third} := by
      rw [Finset.pair_comm first second]; exact distinct second first third one.ne.symm three.ne two.ne
    have different23 : ({first, third} : Finset vertices) ≠ {second, third} := by
      rw [Finset.pair_comm first third, Finset.pair_comm second third]; exact distinct third first second two.ne.symm three.ne.symm one.ne
    have near12 : ({first, second} : Finset vertices) ⊆ face := Finset.insert_subset firstIn (Finset.singleton_subset_iff.mpr secondIn)
    have near13 : ({first, third} : Finset vertices) ⊆ face := Finset.insert_subset firstIn (Finset.singleton_subset_iff.mpr thirdIn)
    have near23 : ({second, third} : Finset vertices) ⊆ face := Finset.insert_subset secondIn (Finset.singleton_subset_iff.mpr thirdIn)
    have noBlue (edgeA edgeB : Finset vertices) (vertex : vertices) (ha : vertex ∈ edgeA) (hb : vertex ∈ edgeB)
        (neq : edgeA ≠ edgeB) (ma : edgeA ∈ matched) (mb : edgeB ∈ matched) : False :=
      Finset.disjoint_left.mp (apart _ ma _ mb neq) ha hb
    rcases Finset.mem_union.mp one.2 with red1 | blue1 <;> rcases Finset.mem_union.mp two.2 with red2 | blue2 <;>
      rcases Finset.mem_union.mp three.2 with red3 | blue3
    all_goals first
      | exact different12 (onePer face full _ red1 _ red2 near12 near13)
      | exact different13 (onePer face full _ red1 _ red3 near12 near23)
      | exact different23 (onePer face full _ red2 _ red3 near13 near23)
      | exact noBlue _ _ first (by simp) (by simp) different12 blue1 blue2
      | exact noBlue _ _ second (by simp) (by simp) different13 blue1 blue3
      | exact noBlue _ _ third (by simp) (by simp) different23 blue2 blue3

  let LocalEdge (graph : SimpleGraph vertices) (face edge : Finset vertices) : Prop :=
    edge.card = 2 ∧ edge ⊆ face ∧ ∀ other, graph.IsBigMaximalClique other → edge ⊆ other → face = other

  let Difficult (graph : SimpleGraph vertices) :=
    {face : Finset vertices // graph.IsBigMaximalClique face ∧ ¬ ∃ edge, LocalEdge graph face edge}

  have hitting_of_representatives
      (graph : SimpleGraph vertices) (represent : Difficult graph × Bool → vertices)
      (unique : Function.Injective represent) (stays : ∀ index, represent index ∈ index.1.val) :
      ∃ hit : SimpleGraph vertices, hit.CliqueFree 3 ∧ ∀ face, graph.IsBigMaximalClique face →
        ∃ left ∈ face, ∃ right ∈ face, hit.Adj left right := by
    classical
    let Easy := {face : Finset vertices // graph.IsBigMaximalClique face ∧ ∃ edge, LocalEdge graph face edge}
    choose picked good using (fun face : Easy => face.property.2)
    let paired := fun face : Difficult graph => ({represent (face, false), represent (face, true)} : Finset vertices)
    let single := Finset.univ.image picked
    let matched := Finset.univ.image paired
    have distinct (face : Difficult graph) : represent (face, false) ≠ represent (face, true) := by
      intro eq
      have := congrArg Prod.snd (unique eq)
      contradiction
    have contained (face : Difficult graph) : paired face ⊆ face.val := by
      exact Finset.insert_subset (stays (face, false)) (Finset.singleton_subset_iff.mpr (stays (face, true)))
    have legitimate (edge : Finset vertices) (mem : edge ∈ single ∪ matched) :
        ∃ face, graph.IsBigMaximalClique face ∧ edge ⊆ face := by
      rcases Finset.mem_union.mp mem with red | blue
      · obtain ⟨owner, _, rfl⟩ := Finset.mem_image.mp red
        exact ⟨owner.val, owner.property.1, (good owner).2.1⟩
      · obtain ⟨owner, _, rfl⟩ := Finset.mem_image.mp blue
        exact ⟨owner.val, owner.property.1, contained owner⟩
    have inGraph : pairGraph (single ∪ matched) ≤ graph := by
      intro left right link
      obtain ⟨face, full, inside⟩ := legitimate _ link.2
      exact full.1.1 (inside (by simp)) (inside (by simp)) link.1
    have onePer (face : Finset vertices) (full : graph.IsBigMaximalClique face) (first : Finset vertices) (one : first ∈ single)
        (second : Finset vertices) (two : second ∈ single) (firstIn : first ⊆ face) (secondIn : second ⊆ face) : first = second := by
      obtain ⟨owner, _, rfl⟩ := Finset.mem_image.mp one
      obtain ⟨other, _, rfl⟩ := Finset.mem_image.mp two
      have eq : owner = other := Subtype.ext (((good owner).2.2 face full firstIn).trans ((good other).2.2 face full secondIn).symm)
      exact congrArg picked eq
    have apart (first : Finset vertices) (one : first ∈ matched) (second : Finset vertices) (two : second ∈ matched)
        (different : first ≠ second) : Disjoint first second := by
      obtain ⟨owner, _, rfl⟩ := Finset.mem_image.mp one
      obtain ⟨other, _, rfl⟩ := Finset.mem_image.mp two
      apply Finset.disjoint_left.mpr
      intro vertex inFirst inSecond
      simp only [paired, Finset.mem_insert, Finset.mem_singleton] at inFirst inSecond
      rcases inFirst with eq1 | eq1 <;> rcases inSecond with eq2 | eq2
      all_goals exact different (congrArg paired (congrArg Prod.fst (unique (eq1.symm.trans eq2))))
    refine ⟨pairGraph (single ∪ matched), mixed_triangle_free graph single matched inGraph onePer apart, ?_⟩
    intro face full
    by_cases has : ∃ edge, LocalEdge graph face edge
    · let owner : Easy := ⟨face, full, has⟩
      obtain ⟨left, right, different, form⟩ := Finset.card_eq_two.mp (good owner).1
      have inside : ({left, right} : Finset vertices) ⊆ face := form ▸ (good owner).2.1
      exact ⟨left, inside (by simp), right, inside (by simp), different,
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨owner, Finset.mem_univ _, form⟩)⟩
    · let owner : Difficult graph := ⟨face, full, has⟩
      exact ⟨represent (owner, false), stays _, represent (owner, true), stays _, distinct owner,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨owner, Finset.mem_univ _, rfl⟩)⟩

  have large_difficult {graph : SimpleGraph vertices} (face : Difficult graph) : 3 ≤ face.val.card := by
    by_contra! small
    apply face.property.2
    have two := face.property.1.2
    refine ⟨face.val, by omega, le_rfl, ?_⟩
    intro other full inside
    exact le_antisymm inside (face.property.1.1.2 full.1.1 inside)

  have deficient_many {graph : SimpleGraph vertices}
      (faces : Finset (Difficult graph)) (defect : (faces.biUnion fun face => face.val).card < 2 * faces.card) : 3 ≤ faces.card := by
    classical
    by_contra! few
    by_cases empty : faces.card = 0
    · omega
    by_cases one : faces.card = 1
    · obtain ⟨owner, rfl⟩ := Finset.card_eq_one.mp one
      simp at defect
      have := large_difficult owner
      omega
    obtain ⟨first, second, different, rfl⟩ := Finset.card_eq_two.mp (show faces.card = 2 by omega)
    have notSub : ¬ first.val ⊆ second.val := by
      intro inside
      exact different (Subtype.ext (le_antisymm inside (first.property.1.1.2 second.property.1.1.1 inside)))
    have proper : second.val < first.val ∪ second.val := by
      refine lt_of_le_of_ne Finset.subset_union_right ?_
      intro eq
      exact notSub (eq ▸ Finset.subset_union_left)
    have extra := Finset.card_lt_card proper
    have size := large_difficult second
    simp [different] at defect
    omega

  have hall_obstruction (graph : SimpleGraph vertices)
      (noCover : ¬ ∃ hit : SimpleGraph vertices, hit.CliqueFree 3 ∧ ∀ face, graph.IsBigMaximalClique face →
        ∃ left ∈ face, ∃ right ∈ face, hit.Adj left right) :
      ∃ faces : Finset (Difficult graph), 3 ≤ faces.card ∧ (faces.biUnion fun face => face.val).card < 2 * faces.card := by
    classical
    by_contra none
    have enough (faces : Finset (Difficult graph)) : 2 * faces.card ≤ (faces.biUnion fun face => face.val).card := by
      by_contra! defect
      exact none ⟨faces, deficient_many faces defect, defect⟩
    have doubled (indices : Finset (Difficult graph × Bool)) : indices.card ≤ (indices.biUnion fun pair => pair.1.val).card := by
      let owners := indices.image Prod.fst
      have inPairs : indices ⊆ owners ×ˢ (Finset.univ : Finset Bool) := by
        intro pair present
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ present, Finset.mem_univ _⟩
      have size : indices.card ≤ 2 * owners.card := by simpa [Nat.mul_comm] using Finset.card_le_card inPairs
      have eq : (owners.biUnion fun face => face.val) = (indices.biUnion fun pair => pair.1.val) := by
        ext point
        simp only [owners, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨owner, ⟨pair, present, rfl⟩, inside⟩; exact ⟨pair, present, inside⟩
        · rintro ⟨pair, present, inside⟩; exact ⟨pair.1, ⟨pair, present, rfl⟩, inside⟩
      exact size.trans (eq ▸ enough owners)
    obtain ⟨represent, inject, stays⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun pair : Difficult graph × Bool => pair.1.val)).mp doubled
    exact noCover (hitting_of_representatives graph represent inject stays)

  have minimal_cluster (graph : SimpleGraph vertices)
      (noCover : ¬ ∃ hit : SimpleGraph vertices, hit.CliqueFree 3 ∧ ∀ face, graph.IsBigMaximalClique face →
        ∃ left ∈ face, ∃ right ∈ face, hit.Adj left right) :
      ∃ faces : Finset (Difficult graph), 3 ≤ faces.card ∧
        (∀ smaller : Finset (Difficult graph), smaller < faces → 2 * smaller.card ≤ (smaller.biUnion fun face => face.val).card) ∧
        (((faces.biUnion fun face => face.val).card + 1 = 2 * faces.card ∧ ∀ owner ∈ faces,
            (faces.biUnion fun face => face.val).card ≤ ((faces.erase owner).biUnion fun face => face.val).card + 1) ∨
         ((faces.biUnion fun face => face.val).card + 2 = 2 * faces.card ∧ ∀ owner ∈ faces,
            (faces.erase owner).biUnion (fun face => face.val) = faces.biUnion (fun face => face.val))) := by
    classical
    obtain ⟨initial, _, deficit⟩ := hall_obstruction graph noCover
    let bad : Set (Finset (Difficult graph)) := {faces | (faces.biUnion fun face => face.val).card < 2 * faces.card}
    have present : initial ∈ bad := deficit
    obtain ⟨faces, _, smallest⟩ := (Set.toFinite bad).exists_le_minimal present
    have short : (faces.biUnion fun face => face.val).card < 2 * faces.card := smallest.1
    have many := deficient_many faces short
    have enough (smaller : Finset (Difficult graph)) (proper : smaller < faces) :
        2 * smaller.card ≤ (smaller.biUnion fun face => face.val).card := by
      by_contra! deficit
      exact proper.not_ge (smallest.2 deficit proper.le)
    have boundary (owner : Difficult graph) (mem : owner ∈ faces) :
        2 * (faces.card - 1) ≤ ((faces.erase owner).biUnion fun face => face.val).card := by
      have reduced := enough (faces.erase owner) (Finset.erase_ssubset mem)
      rwa [Finset.card_erase_of_mem mem] at reduced
    have subset (owner : Difficult graph) :
        (faces.erase owner).biUnion (fun face => face.val) ⊆ faces.biUnion (fun face => face.val) := by
      intro vertex inside
      obtain ⟨face, present, belongs⟩ := Finset.mem_biUnion.mp inside
      exact Finset.mem_biUnion.mpr ⟨face, Finset.mem_of_mem_erase present, belongs⟩
    obtain ⟨someFace, someMem⟩ := Finset.card_pos.mp (show 0 < faces.card by omega)
    have bound := (boundary someFace someMem).trans (Finset.card_le_card (subset someFace))
    refine ⟨faces, many, enough, ?_⟩
    by_cases one : (faces.biUnion fun face => face.val).card + 1 = 2 * faces.card
    · refine Or.inl ⟨one, ?_⟩
      intro owner mem
      have := boundary owner mem
      omega
    · refine Or.inr ⟨by omega, ?_⟩
      intro owner mem
      apply Finset.eq_of_subset_of_card_le (subset owner)
      have := boundary owner mem
      omega

  exact minimal_cluster subject forbidden

def H1 : Prop := ∀ (size : ℕ) (graph : SimpleGraph (Fin (size + 1))),
  Erdos151.H size < Erdos151.H (size + 1) → ¬ graph.CliqueFree 4 →
  (¬ ∃ hit : SimpleGraph (Fin (size + 1)), hit.CliqueFree 3 ∧ ∀ face, graph.IsBigMaximalClique face →
    ∃ left ∈ face, ∃ right ∈ face, hit.Adj left right) →
  let hard := {face : Finset (Fin (size + 1)) // graph.IsBigMaximalClique face ∧ ¬ ∃ edge : Finset (Fin (size + 1)),
    edge.card = 2 ∧ edge ⊆ face ∧ ∀ other, graph.IsBigMaximalClique other → edge ⊆ other → face = other}
  ∀ faces : Finset hard, 3 ≤ faces.card →
    (∀ smaller : Finset hard, smaller < faces → 2 * smaller.card ≤ (smaller.biUnion fun face => face.val).card) →
    (faces.biUnion fun face => face.val).card + 1 = 2 * faces.card →
    (∀ owner ∈ faces, (faces.biUnion fun face => face.val).card ≤ ((faces.erase owner).biUnion fun face => face.val).card + 1) →
    cliqueTransversalNumber graph ≤ (size + 1) - Erdos151.H (size + 1)

def H2 : Prop := ∀ (size : ℕ) (graph : SimpleGraph (Fin (size + 1))),
  Erdos151.H size < Erdos151.H (size + 1) → ¬ graph.CliqueFree 4 →
  (¬ ∃ hit : SimpleGraph (Fin (size + 1)), hit.CliqueFree 3 ∧ ∀ face, graph.IsBigMaximalClique face →
    ∃ left ∈ face, ∃ right ∈ face, hit.Adj left right) →
  let hard := {face : Finset (Fin (size + 1)) // graph.IsBigMaximalClique face ∧ ¬ ∃ edge : Finset (Fin (size + 1)),
    edge.card = 2 ∧ edge ⊆ face ∧ ∀ other, graph.IsBigMaximalClique other → edge ⊆ other → face = other}
  ∀ faces : Finset hard, 3 ≤ faces.card →
    (∀ smaller : Finset hard, smaller < faces → 2 * smaller.card ≤ (smaller.biUnion fun face => face.val).card) →
    (faces.biUnion fun face => face.val).card + 2 = 2 * faces.card →
    (∀ owner ∈ faces, (faces.erase owner).biUnion (fun face => face.val) = faces.biUnion (fun face => face.val)) →
    cliqueTransversalNumber graph ≤ (size + 1) - Erdos151.H (size + 1)

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R1.H2 := by
  intro one two size graph jump four forbidden
  obtain ⟨faces, many, minimal, caseOne | caseTwo⟩ := extract_cluster graph forbidden
  · exact one size graph jump four forbidden faces many minimal caseOne.1 caseOne.2
  · exact two size graph jump four forbidden faces many minimal caseTwo.1 caseTwo.2

end OMA.R_Erdos151_erdos_151_R1_H2_R2
