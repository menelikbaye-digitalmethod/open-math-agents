import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R1_H2_R1

open Finset Erdos142

/-- Greedy disjoint packing for any finite family of nonempty configurations. -/
theorem pack_configurations {α : Type*} [DecidableEq α]
    (E : Finset α → Prop) (he : ¬ E ∅) (A : Finset α) :
    ∃ P : Finset (Finset α), (∀ Q ∈ P, E Q) ∧
      (P : Set (Finset α)).Pairwise Disjoint ∧ P.biUnion id ⊆ A ∧
      ∀ Q ⊆ A \ P.biUnion id, ¬ E Q := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases done : ∃ Q ⊆ A, E Q
    · obtain ⟨Q,hQA,hQ⟩ := done
      have hne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun eq => he (eq ▸ hQ))
      have hlt : A \ Q ⊂ A := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
        intro eq
        obtain ⟨x,hx⟩ := hne
        have hm : x ∈ A \ Q := eq.symm ▸ hQA hx
        exact (Finset.mem_sdiff.mp hm).2 hx
      obtain ⟨P, configs, separate, sub, remfree⟩ := ih (A \ Q) hlt
      have sep (R : Finset α) (hR : R ∈ P) : Disjoint Q R := by
        rw [Finset.disjoint_left]
        intro x hx hxr
        exact (mem_sdiff.mp (sub (mem_biUnion.mpr ⟨R,hR,hxr⟩))).2 hx
      refine ⟨insert Q P, ?_, ?_, ?_, ?_⟩
      · intro R hR
        rcases mem_insert.mp hR with rfl | hR
        · exact hQ
        · exact configs R hR
      · rw [Finset.coe_insert]
        exact separate.insert (fun R hR _ => ⟨sep R hR, (sep R hR).symm⟩)
      · intro x hx
        obtain ⟨R,hR,hxR⟩ := mem_biUnion.mp hx
        rcases mem_insert.mp hR with rfl | hR
        · exact hQA hxR
        · exact (mem_sdiff.mp (sub (mem_biUnion.mpr ⟨R,hR,hxR⟩))).1
      · have er : A \ (insert Q P).biUnion id = (A \ Q) \ P.biUnion id := by
          ext x
          simp [Finset.biUnion_insert, not_or, and_assoc]
        simpa only [er] using remfree
    · refine ⟨∅, by simp, by simp, by simp, ?_⟩
      simpa using (show ∀ Q ⊆ A, ¬ E Q from fun Q hQE hQ => done ⟨Q,hQE,hQ⟩)

/-- A finite remainder containing no three-point progression as a finite subset
is progression-free in the upstream set formulation. -/
theorem leftover_free {R : Finset ℕ}
    (h : ∀ Q ⊆ R, ¬ (Q : Set ℕ).IsAPOfLength 3) :
    (R : Set ℕ).IsAPOfLengthFree 3 := by
  intro S hSR hS
  have hfin := R.finite_toSet.subset hSR
  let Q := hfin.toFinset
  have hcoe : (Q : Set ℕ) = S := hfin.coe_toFinset
  exact False.elim (h Q (by simpa only [← Finset.coe_subset, hcoe] using hSR)
    (by simpa only [hcoe] using hS))

/-- A tiled set with no three equally spaced translates of a single tile.
Equivalently, for each row difference the starting points contain no triple. -/
def H1 : Prop :=
  let Grid := fun F : Finset (Finset ℕ) => ∃ (Q : Finset ℕ) (e : ℕ), 0 < e ∧
      F = {Q, Q.image (fun x => x+e), Q.image (fun x => x+2*e)}
  ∃ K : ℕ, ∀ (N : ℕ) (P : Finset (Finset ℕ)),
    (∀ Q ∈ P, (Q : Set ℕ).IsAPOfLength 3) →
    (P : Set (Finset ℕ)).Pairwise Disjoint →
    (∀ F ⊆ P, ¬ Grid F) →
    let B := P.biUnion id
    0 < N → B ⊆ Icc 1 N → (B : Set ℕ).IsAPOfLengthFree 4 → r 3 N < B.card →
    (∀ k M a s : ℕ, 0 < M → M < N → 3 ^ k * M ≤ N → 0 < s →
      N * (2 ^ k) ^ 2 * ((Icc 1 M).filter (fun x => a + s * (x - 1) ∈ B)).card ^ 3
        < M * (2 * B.card + r 3 N) ^ 3) →
    B.card ^ 3 ≤ K * N * (r 3 N) ^ 2

/-- A tiled set packed completely into disjoint three-by-three additive grids. -/
def H2 : Prop :=
  let Grid := fun F : Finset (Finset ℕ) => ∃ (Q : Finset ℕ) (e : ℕ), 0 < e ∧
      F = {Q, Q.image (fun x => x+e), Q.image (fun x => x+2*e)}
  ∃ K : ℕ, ∀ (N : ℕ) (P : Finset (Finset ℕ)),
    (∀ Q ∈ P, (Q : Set ℕ).IsAPOfLength 3) →
    (P : Set (Finset ℕ)).Pairwise Disjoint →
    (∃ G : Finset (Finset (Finset ℕ)), (∀ F ∈ G, Grid F) ∧
      (G : Set (Finset (Finset ℕ))).Pairwise Disjoint ∧ P = G.biUnion id) →
    let B := P.biUnion id
    0 < N → B ⊆ Icc 1 N → (B : Set ℕ).IsAPOfLengthFree 4 → r 3 N < B.card →
    (∀ k M a s : ℕ, 0 < M → M < N → 3 ^ k * M ≤ N → 0 < s →
      N * (2 ^ k) ^ 2 * ((Icc 1 M).filter (fun x => a + s * (x - 1) ∈ B)).card ^ 3
        < M * (2 * B.card + r 3 N) ^ 3) →
    B.card ^ 3 ≤ K * N * (r 3 N) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R1.H2 := by
  classical
  rintro ⟨K₁, irregular⟩ ⟨K₂, regular⟩
  refine ⟨27 * (K₁+K₂+1), ?_⟩
  intro N A hN hA h4 hlocal
  let Trip := fun Q : Finset ℕ => (Q : Set ℕ).IsAPOfLength 3
  let Grid := fun F : Finset (Finset ℕ) => ∃ (Q : Finset ℕ) (e : ℕ), 0 < e ∧
      F = {Q, Q.image (fun x => x+e), Q.image (fun x => x+2*e)}
  obtain ⟨P, tiles, dis, sub, rem⟩ := pack_configurations Trip
    (by simpa [Trip] using (Set.not_isAPOfLength_empty (by decide : 0 < (3 : ℕ∞)) :
        ¬ (∅ : Set ℕ).IsAPOfLength 3)) A
  obtain ⟨G, grids, gdis, gsub, other⟩ := pack_configurations Grid
    (by rintro ⟨Q,e,_,eq⟩; have : Q ∈ (∅ : Finset (Finset ℕ)) := eq ▸ mem_insert_self _ _; simp at this) P
  let U := P \ G.biUnion id
  let V := G.biUnion id
  have uP : U ⊆ P := sdiff_subset
  have vP : V ⊆ P := gsub
  have union : U.biUnion id ∪ V.biUnion id = P.biUnion id := by
    rw [← Finset.union_biUnion]
    have eq : U ∪ V = P := Finset.sdiff_union_of_subset vP
    rw [eq]
  have hrest : (A \ P.biUnion id).card ≤ r 3 N :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard
      (Finset.sdiff_subset.trans hA) (leftover_free rem)
  have sum : A.card ≤ (U.biUnion id).card + (V.biUnion id).card + r 3 N := by
    have h := Finset.card_union_le (U.biUnion id) (V.biUnion id)
    rw [union] at h
    have := card_sdiff_add_card_eq_card sub
    omega
  have inherit (Z : Finset (Finset ℕ)) (hZ : Z ⊆ P)
      (large : A.card ≤ 2*(Z.biUnion id).card + r 3 N) :
      Z.biUnion id ⊆ Icc 1 N ∧ ((Z.biUnion id : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 ∧
      (∀ k M a s : ℕ, 0 < M → M < N → 3^k*M ≤ N → 0 < s →
        N * (2^k)^2 * ((Icc 1 M).filter (fun x => a+s*(x-1) ∈ Z.biUnion id)).card^3 <
          M*(2*(Z.biUnion id).card + r 3 N)^3) := by
    have hZA : Z.biUnion id ⊆ A := by
      intro x hx
      obtain ⟨Q, hQ, hxQ⟩ := mem_biUnion.mp hx
      exact sub (mem_biUnion.mpr ⟨Q,hZ hQ,hxQ⟩)
    refine ⟨hZA.trans hA, fun T hT => h4 T (fun x hx => hZA (hT hx)), ?_⟩
    intro k M a s hM hMN hk hs
    have little := hlocal k M a s hM hMN hk hs
    have mono : ((Icc 1 M).filter (fun x => a+s*(x-1) ∈ Z.biUnion id)).card ≤
        ((Icc 1 M).filter (fun x => a+s*(x-1) ∈ A)).card :=
      card_le_card (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, hZA (mem_filter.mp hx).2⟩)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mono _))
      (lt_of_lt_of_le little (Nat.mul_le_mul_left M (Nat.pow_le_pow_left large _)))
  have finish (Z K : ℕ) (hb : A.card ≤ 3*Z) (hK : K ≤ K₁+K₂+1)
      (hz : Z^3 ≤ K*N*(r 3 N)^2) :
      A.card^3 ≤ 27*(K₁+K₂+1)*N*(r 3 N)^2 := by
    calc
      A.card^3 ≤ (3*Z)^3 := Nat.pow_le_pow_left hb _
      _ = 27*Z^3 := by ring
      _ ≤ 27*(K*N*(r 3 N)^2) := Nat.mul_le_mul_left 27 hz
      _ ≤ 27*(K₁+K₂+1)*N*(r 3 N)^2 := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        gcongr
  by_cases small : A.card ≤ 3 * r 3 N
  · have hAN : A.card ≤ N := (card_le_card hA).trans_eq (Nat.card_Icc 1 N)
    calc
      A.card^3 = A.card * A.card^2 := by ring
      _ ≤ N*(3*r 3 N)^2 := Nat.mul_le_mul hAN (Nat.pow_le_pow_left small _)
      _ = 9*N*(r 3 N)^2 := by ring
      _ ≤ 27*(K₁+K₂+1)*N*(r 3 N)^2 := by gcongr; omega
  by_cases more : (V.biUnion id).card ≤ (U.biUnion id).card
  · have large : A.card ≤ 2*(U.biUnion id).card + r 3 N := by omega
    obtain ⟨bound,four,localU⟩ := inherit U uP large
    apply finish (U.biUnion id).card K₁ (by omega) (by omega)
    exact irregular N U (fun Q hQ => tiles Q (uP hQ)) (dis.mono uP) other
      hN bound four (by omega) localU
  · have large : A.card ≤ 2*(V.biUnion id).card + r 3 N := by omega
    obtain ⟨bound,four,localV⟩ := inherit V vP large
    apply finish (V.biUnion id).card K₂ (by omega) (by omega)
    exact regular N V (fun Q hQ => tiles Q (vP hQ)) (dis.mono vP)
      ⟨G,grids,gdis,rfl⟩ hN bound four (by omega) localV

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R1_H1_R1_H2_R1
