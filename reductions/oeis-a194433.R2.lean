import OMAStatements.S_oeis_a194433

-- Reduction oeis-a194433.R2 of A194433: Number of toothpicks and D-toothpicks added at n-th stage to the structure of A194432.
-- Credit: @galaxyloveVermei

namespace OMA.R_oeis_a194433_R2
open OMA.S_oeis_a194433

lemma mem_vertices_of_mem_neighbors (S : Finset Edge) (v w : Point)
    (h : w ∈ neighbors S v) : v ∈ vertices S := by
  unfold neighbors at h
  simp only [Finset.mem_image] at h
  obtain ⟨e, he, heq⟩ := h
  unfold vertices
  rw [Finset.mem_biUnion]
  refine ⟨e, (Finset.mem_filter.mp he).1, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : e.1 = v
  · exact Or.inl h1.symm
  · right
    have hp := (Finset.mem_filter.mp he).2
    simp [h1] at hp
    exact hp.symm

lemma raw_mem_iff (S : Finset Edge) (e : Edge) :
    e ∈ rawCandidates S ↔ ∃ v ∈ vertices S, ∃ u ∈ neighbors S v,
       (neighbors S v).card = 1 ∧ ∃ nd ∈ (branchDirs (v.1-u.1, v.2-u.2)).toFinset,
         e = mkEdge v (v.1+nd.1, v.2+nd.2) := by
  simp [rawCandidates]
  aesop

lemma branchDiag (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∀ nd ∈ (branchDirs (a,b)).toFinset, nd = (a,0) ∨ nd = (0,b) := by
  unfold branchDirs
  simp [ha, hb]

lemma arm_axis (v : Point) (dir : ℤ) :
    isDiag (mkEdge v (v.1 + dir, v.2)) = false ∧ isDiag (mkEdge v (v.1, v.2 + dir)) = false := by
  constructor
  · unfold isDiag mkEdge ptLe
    split <;> simp
  · unfold isDiag mkEdge ptLe
    split <;> simp

lemma sg_ne_zero (sg : ℤ → ℤ) (hsg : ∀ z, sg z = 1 ∨ sg z = -1) (z : ℤ) : sg z ≠ 0 := by
  rcases hsg z with h|h <;> rw [h] <;> norm_num

lemma edge_has_endpoint (v w : Point) (e : Edge) (heq : e = mkEdge v w) :
    e.1 = v ∨ e.2 = v := by
  subst e
  unfold mkEdge ptLe
  split <;> simp

lemma free_eq_arms
    (S : Finset Edge) (sg : ℤ → ℤ) (C : Finset Point)
    (hsg : ∀ z, sg z = 1 ∨ sg z = -1)
    (h1 : ∀ v ∈ C, neighbors S v = {(v.1 - sg v.1, v.2 - sg v.2)} ∧ ∀ e ∈ S, e.1 ≠ v ∧ e.2 ≠ v)
    (h2 : ∀ v ∈ vertices S, v ∉ C → (neighbors S v).card = 1 →
      ∀ u ∈ neighbors S v, ∀ nd ∈ (branchDirs (v.1-u.1, v.2-u.2)).toFinset,
        let e := mkEdge v (v.1+nd.1, v.2+nd.2)
        e ∈ S ∨ (isDiag e = true ∧ oppDiag e ∈ S)) :
    freeCandidates S = C.biUnion (fun v => {mkEdge v (v.1+sg v.1, v.2), mkEdge v (v.1, v.2+sg v.2)}) := by
  apply Finset.ext
  intro e
  rw [freeCandidates]
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hraw, hnotS, hnotOpp⟩
    rw [raw_mem_iff] at hraw
    obtain ⟨v, hv, u, hu, hcard, nd, hnd, rfl⟩ := hraw
    by_cases hvC : v ∈ C
    · have hn := (h1 v hvC).1
      have hu' : u = (v.1 - sg v.1, v.2 - sg v.2) := by simpa [hn] using hu
      subst u
      have hne1 := sg_ne_zero sg hsg v.1
      have hne2 := sg_ne_zero sg hsg v.2
      have hbranch := branchDiag (sg v.1) (sg v.2) hne1 hne2
      have hnd' := hbranch nd (by simpa using hnd)
      rw [Finset.mem_biUnion]
      refine ⟨v, hvC, ?_⟩
      rcases hnd' with hnd' | hnd'
      · rw [hnd']
        simp
      · rw [hnd']
        simp
    · exfalso
      have hblk := h2 v hv hvC hcard u hu nd hnd
      dsimp only at hblk
      rcases hblk with hb | ⟨hbdiag, hbopp⟩
      · exact hnotS hb
      · exact hnotOpp ⟨hbdiag, hbopp⟩
  · intro hA
    rw [Finset.mem_biUnion] at hA
    obtain ⟨v, hvC, hAe⟩ := hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hAe
    have hn := (h1 v hvC).1
    have hnotS := (h1 v hvC).2
    have hv := mem_vertices_of_mem_neighbors S v (v.1 - sg v.1, v.2 - sg v.2) (by rw [hn]; simp)
    rcases hAe with hAe | hAe
    · subst e
      constructor
      · rw [raw_mem_iff]
        refine ⟨v, hv, (v.1 - sg v.1, v.2 - sg v.2), by rw [hn]; simp, by rw [hn]; simp,
          (Prod.mk (sg v.1) (0 : ℤ)), ?_, ?_⟩
        · have hne1 := sg_ne_zero sg hsg v.1
          have hne2 := sg_ne_zero sg hsg v.2
          unfold branchDirs
          simp [hne1, hne2]
        · ring_nf
      · constructor
        · intro hS
          have hends := edge_has_endpoint v (v.1 + sg v.1, v.2) (mkEdge v (v.1 + sg v.1, v.2)) rfl
          rcases hends with hends | hends
          · exact (hnotS _ hS).1 hends
          · exact (hnotS _ hS).2 hends
        · intro hdiag
          have hax := (arm_axis v (sg v.1)).1
          rw [hax] at hdiag
          simp at hdiag
    · subst e
      constructor
      · rw [raw_mem_iff]
        refine ⟨v, hv, (v.1 - sg v.1, v.2 - sg v.2), by rw [hn]; simp, by rw [hn]; simp,
          (Prod.mk (0 : ℤ) (sg v.2)), ?_, ?_⟩
        · have hne1 := sg_ne_zero sg hsg v.1
          have hne2 := sg_ne_zero sg hsg v.2
          unfold branchDirs
          simp [hne1, hne2]
        · ring_nf
      · constructor
        · intro hS
          have hends := edge_has_endpoint v (v.1, v.2 + sg v.2) (mkEdge v (v.1, v.2 + sg v.2)) rfl
          rcases hends with hends | hends
          · exact (hnotS _ hS).1 hends
          · exact (hnotS _ hS).2 hends
        · intro hdiag
          have hax := (arm_axis v (sg v.2)).2
          rw [hax] at hdiag
          simp at hdiag


def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let S := structureAt (2 ^ k)
    let P : ℤ := (2 : ℤ) ^ k
    let Q : ℤ := (2 : ℤ) ^ (k - 1)
    let sg : ℤ → ℤ := fun z => if 0 ≤ z then 1 else -1
    let inward : Point → Point := fun v => (v.1 - sg v.1, v.2 - sg v.2)
    let C : Finset Point := (let ss : Finset ℤ := {P, -P, Q, -Q}
      ((ss.product ss).filter fun v => ((v.1 = P ∨ v.1 = -P) ∧ (v.2 = Q ∨ v.2 = -Q)) ∨
        ((v.1 = Q ∨ v.1 = -Q) ∧ (v.2 = P ∨ v.2 = -P))))
    ∀ v ∈ C, neighbors S v = {inward v} ∧ ∀ e ∈ S, e.1 ≠ v ∧ e.2 ≠ v

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let S := structureAt (2 ^ k)
    let P : ℤ := (2 : ℤ) ^ k
    let Q : ℤ := (2 : ℤ) ^ (k - 1)
    let C : Finset Point := (let ss : Finset ℤ := {P, -P, Q, -Q}
      ((ss.product ss).filter fun v => ((v.1 = P ∨ v.1 = -P) ∧ (v.2 = Q ∨ v.2 = -Q)) ∨
        ((v.1 = Q ∨ v.1 = -Q) ∧ (v.2 = P ∨ v.2 = -P))))
    ∀ v ∈ vertices S, v ∉ C → (neighbors S v).card = 1 →
      ∀ u ∈ neighbors S v, ∀ nd ∈ (branchDirs (v.1-u.1, v.2-u.2)).toFinset,
        let e := mkEdge v (v.1+nd.1, v.2+nd.2)
        e ∈ S ∨ (isDiag e = true ∧ oppDiag e ∈ S)

def H3 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let S := structureAt (2 ^ k)
    let P : ℤ := (2 : ℤ) ^ k
    let Q : ℤ := (2 : ℤ) ^ (k - 1)
    let sg : ℤ → ℤ := fun z => if 0 ≤ z then 1 else -1
    let C : Finset Point := (let ss : Finset ℤ := {P, -P, Q, -Q}
      ((ss.product ss).filter fun v => ((v.1 = P ∨ v.1 = -P) ∧ (v.2 = Q ∨ v.2 = -Q)) ∨
        ((v.1 = Q ∨ v.1 = -Q) ∧ (v.2 = P ∨ v.2 = -P))))
    let A : Finset Edge := C.biUnion (fun v => {mkEdge v (v.1+sg v.1, v.2), mkEdge v (v.1, v.2+sg v.2)})
    A.card = 16 ∧ Disjoint A S

lemma a_pow_index (k : ℕ) (hk : 1 ≤ k) :
    a (2 ^ k + 1) = (addedEdges (structureAt (2 ^ k))).card := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero k (by norm_num))
  have heq : 2 ^ k + 1 = (2 ^ k - 1) + 2 := by omega
  rw [heq]
  have hsub : 2 ^ k - 1 + 1 = 2 ^ k := by omega
  simp [a, hsub]

lemma added_eq_free_of_free_arms (S : Finset Edge) (sg : ℤ → ℤ) (C : Finset Point) (hsg : ∀ z, sg z = 1 ∨ sg z = -1)
    (h1 : ∀ v ∈ C, neighbors S v = {(v.1 - sg v.1, v.2 - sg v.2)} ∧ ∀ e ∈ S, e.1 ≠ v ∧ e.2 ≠ v)
    (h2 : ∀ v ∈ vertices S, v ∉ C → (neighbors S v).card = 1 →
      ∀ u ∈ neighbors S v, ∀ nd ∈ (branchDirs (v.1-u.1, v.2-u.2)).toFinset,
        let e := mkEdge v (v.1+nd.1, v.2+nd.2)
        e ∈ S ∨ (isDiag e = true ∧ oppDiag e ∈ S)) :
    addedEdges S = C.biUnion (fun v => {mkEdge v (v.1+sg v.1, v.2), mkEdge v (v.1, v.2+sg v.2)}) := by
  unfold addedEdges
  rw [free_eq_arms S sg C hsg h1 h2]
  simp only [Finset.filter_eq_self]
  intro e he
  rw [Finset.mem_biUnion] at he
  obtain ⟨v, hv, hAe⟩ := he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hAe
  rcases hAe with hAe | hAe
  · subst e
    intro hd
    have hax := (arm_axis v (sg v.1)).1
    rw [hax] at hd
    simp at hd
  · subst e
    intro hd
    have hax := (arm_axis v (sg v.2)).2
    rw [hax] at hd
    simp at hd

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a194433.main := by
  intro h1 h2 h3
  intro k hk
  let S := structureAt (2 ^ k)
  let P : ℤ := (2 : ℤ) ^ k
  let Q : ℤ := (2 : ℤ) ^ (k - 1)
  let sg : ℤ → ℤ := fun z => if 0 ≤ z then 1 else -1
  let C : Finset Point := (let ss : Finset ℤ := {P, -P, Q, -Q}
    ((ss.product ss).filter fun v => ((v.1 = P ∨ v.1 = -P) ∧ (v.2 = Q ∨ v.2 = -Q)) ∨
      ((v.1 = Q ∨ v.1 = -Q) ∧ (v.2 = P ∨ v.2 = -P))))
  let A : Finset Edge := C.biUnion (fun v => {mkEdge v (v.1+sg v.1, v.2), mkEdge v (v.1, v.2+sg v.2)})
  have hsg : ∀ z, sg z = 1 ∨ sg z = -1 := by intro z; unfold sg; split <;> simp
  have h1k := h1 k hk
  have h2k := h2 k hk
  have h3k := h3 k hk
  dsimp only at h1k h2k h3k
  rw [a_pow_index k hk]
  rw [added_eq_free_of_free_arms S sg C hsg h1k h2k]
  exact h3k.1

end OMA.R_oeis_a194433_R2
