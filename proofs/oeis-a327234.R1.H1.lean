import OMAReductions.R_oeis_a327234_R1

-- Credit: @eltociear
open Finset OMA.S_oeis_a327234

private lemma decode (A : Finset ℕ) (hA : ∀ i ∈ A, 0 < i) :
    binIdx (∑ i ∈ A, 2^(i-1)) = A := by
  let f := fun i : ℕ => i-1
  have inj : Set.InjOn f A := by
    intro a ha b hb he
    have := hA a ha
    have := hA b hb
    dsimp [f] at he
    omega
  have eqn : (∑ i ∈ A, 2^(i-1)) = ∑ j ∈ A.image f, 2^j := (sum_image inj).symm
  rw [eqn, binIdx, Finset.toFinset_bitIndices_sum_two_pow, image_image]
  apply Finset.ext
  intro x
  simp only [mem_image, Function.comp_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa [f, Nat.sub_add_cancel (hA i hi)] using hi
  · intro hx
    exact ⟨x, hx, Nat.sub_add_cancel (hA x hx)⟩

private lemma decode_graph (n : ℕ) : setSystem (bii (completeGraph n)) = completeGraph n := by
  classical
  let S := completeGraph n
  let code := fun e : Finset ℕ => ∑ v ∈ e, 2^(v-1)
  have dec (e) (he : e ∈ S) : binIdx (code e) = e :=
    decode e fun i hi => (mem_Icc.mp ((mem_powersetCard.mp he).1 hi)).1
  have pos (e) (he : e ∈ S) : 0 < code e := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < e.card by rw [(mem_powersetCard.mp he).2]; decide)
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,hi,by positivity⟩
  have inj : Set.InjOn code S := by
    intro e he f hf h
    rw [← dec e he, ← dec f hf, h]
  change (binIdx (∑ e ∈ S, 2^(code e-1))).image binIdx = S
  rw [← sum_image (f := fun j : ℕ => 2^(j-1)) inj, decode, image_image]
  · ext e
    simp only [mem_image, Function.comp_apply]
    constructor
    · rintro ⟨f,hf,rfl⟩
      rwa [dec f hf]
    · exact fun he => ⟨e,he,dec e he⟩
  · intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact pos e he

private lemma pair_edge {n a b : ℕ} (ha : a ∈ Icc 1 n) (hb : b ∈ Icc 1 n) (hne : a ≠ b) :
    {a,b} ∈ completeGraph n := by
  apply mem_powersetCard.mpr
  exact ⟨by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption, by simp [hne]⟩

private lemma verts {n : ℕ} (hn : 1 < n) : vertices (completeGraph n) = Icc 1 n := by
  ext a
  simp only [vertices, mem_biUnion, id_eq]
  constructor
  · rintro ⟨e,he,ha⟩
    exact (mem_powersetCard.mp he).1 ha
  · intro ha
    by_cases h : a = 1
    · exact ⟨{a,2}, pair_edge ha (mem_Icc.mpr ⟨by omega,hn⟩) (by omega), by simp⟩
    · exact ⟨{a,1}, pair_edge ha (mem_Icc.mpr ⟨by omega,by omega⟩) h, by simp⟩

private lemma connected_after {n : ℕ} (hn : 1 < n) (D : Finset ℕ) (hD : D.card < n) :
    IsConnected (removeVertices (completeGraph n) D) := by
  classical
  let R := removeVertices (completeGraph n) D
  have keep {e : Finset ℕ} (he : e ∈ completeGraph n) {a} (ha : a ∈ e) (hd : a ∉ D) :
      e \ D ∈ R :=
    mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp ⟨a,mem_sdiff.mpr ⟨ha,hd⟩⟩,mem_image_of_mem _ he⟩
  have point {e : Finset ℕ} (he : e ∈ R) :
      ∃ a ∈ e, a ∈ Icc 1 n ∧ a ∉ D := by
    obtain ⟨hne,him⟩ := mem_erase.mp he
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨f,hf,rfl⟩ := mem_image.mp him
    exact ⟨a,ha,(mem_powersetCard.mp hf).1 (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩
  have outside : ¬ Icc 1 n ⊆ D := by
    intro h
    have := card_le_card h
    simp at this
    omega
  obtain ⟨a,ha,hd⟩ := Finset.not_subset.mp outside
  obtain ⟨e,he,hae⟩ := mem_biUnion.mp ((verts hn).symm ▸ ha : a ∈ vertices (completeGraph n))
  refine ⟨⟨_,keep he hae hd⟩,?_⟩
  intro e he f hf
  obtain ⟨i,hi,hiV,hiD⟩ := point he
  obtain ⟨j,hj,hjV,hjD⟩ := point hf
  by_cases hij : i = j
  · subst j
    exact Relation.ReflTransGen.single ⟨he,hf,i,mem_inter.mpr ⟨hi,hj⟩⟩
  · let g : Finset ℕ := {i,j}
    have hig : i ∈ g := by simp [g]
    have hjg : j ∈ g := by simp [g]
    have hg := keep (pair_edge hiV hjV hij) hig hiD
    exact (Relation.ReflTransGen.single ⟨he,hg,i,mem_inter.mpr ⟨hi,mem_sdiff.mpr ⟨hig,hiD⟩⟩⟩).tail
      ⟨hg,hf,j,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hjg,hjD⟩,hj⟩⟩

theorem OMA.solution : OMA.R_oeis_a327234_R1.H1 := by
  intro n hn
  change cutConnectivity (setSystem (bii (completeGraph n))) = n
  rw [decode_graph, cutConnectivity]
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨Icc 1 n, by rw [verts hn], by simp, ?_⟩
    rintro ⟨⟨e,he⟩,_⟩
    obtain ⟨hne,him⟩ := mem_erase.mp he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp him
    exact hne (Finset.sdiff_eq_empty_iff_subset.mpr (mem_powersetCard.mp hf).1)

  · rintro k ⟨D,_,rfl,h⟩
    exact le_of_not_gt fun hlt => h (connected_after hn D hlt)
