import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1

/-! For simple odd primes, join p and q when p divides q + 1. The endpoints of a
maximal matching meet every edge. Each endpoint accounts for itself and for
the simple odd prime divisors of its successor. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1

/-- Bound the size of a family of divisibility pairs with all endpoints distinct. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    ∀ F : Finset (Finset ℕ), (F : Set (Finset ℕ)).Pairwise Disjoint →
      (∀ e ∈ F, ∃ p ∈ S, ∃ q ∈ S, p ∣ 1 + q ∧ e = {p, q}) → F.card ≤ M

/-- Bound the number of eligible prime factors of a single shifted prime. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 →
      ((1 + q).primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ D

/-- A maximum disjoint subfamily meets every nonempty member of the original family. -/
private lemma disjoint_subfamily_cover (E : Finset (Finset ℕ)) :
    ∃ F ⊆ E, (F : Set (Finset ℕ)).Pairwise Disjoint ∧
      ∀ e ∈ E, e.Nonempty → ∃ x ∈ e, x ∈ F.biUnion id := by
  classical
  let families := E.powerset.filter
    (fun F : Finset (Finset ℕ) => (F : Set (Finset ℕ)).Pairwise Disjoint)
  have hempty : ∅ ∈ families := by simp [families]
  obtain ⟨F, hF, hmax⟩ := families.exists_max_image Finset.card ⟨∅, hempty⟩
  obtain ⟨hsub, hdis⟩ := Finset.mem_filter.mp hF
  have hFE := Finset.mem_powerset.mp hsub
  refine ⟨F, hFE, hdis, ?_⟩
  intro e he hne
  by_cases hin : e ∈ F
  · obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, Finset.mem_biUnion.mpr ⟨e, hin, hx⟩⟩
  · by_contra hmiss
    have hsep (t : Finset ℕ) (ht : t ∈ F) : Disjoint e t := by
      exact Finset.disjoint_left.mpr fun x hx hxt =>
        hmiss ⟨x, hx, Finset.mem_biUnion.mpr ⟨t, ht, hxt⟩⟩
    have hins : insert e F ∈ families := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset he hFE), ?_⟩
      rw [Finset.coe_insert, Set.pairwise_insert_of_symm]
      exact ⟨hdis, fun t ht _ => hsep t ht⟩
    have hle := hmax _ hins
    rw [Finset.card_insert_of_notMem hin] at hle
    omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1.H2 := by
  classical
  rintro ⟨M, hM⟩ ⟨D, hD⟩
  refine ⟨(M * 2) * (D + 1), ?_⟩
  intro n hn _
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let E := S.powerset.filter (fun e => ∃ p ∈ S, ∃ q ∈ S, p ∣ 1 + q ∧ e = {p, q})
  obtain ⟨F, hFE, hdis, hhit⟩ := disjoint_subfamily_cover E
  have hsize := hM n hn F hdis (fun e he => (Finset.mem_filter.mp (hFE he)).2)
  let C := F.biUnion id
  have hC : C ⊆ S := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp (hFE he)).1 hxe
  have hcard : C.card ≤ M * 2 := by
    apply (Finset.card_biUnion_le_card_mul F id 2 ?_).trans (Nat.mul_le_mul_right 2 hsize)
    intro e he
    obtain ⟨p, _, q, _, _, rfl⟩ := (Finset.mem_filter.mp (hFE he)).2
    exact Finset.card_le_two
  let block := fun q : ℕ =>
    insert q ((1 + q).primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
  have hblock : ∀ q ∈ C, (block q).card ≤ D + 1 := by
    intro q hq
    obtain ⟨hqn, hodd, hone⟩ := Finset.mem_filter.mp (hC hq)
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hD n hn q hqn hodd hone) 1)
  refine (Finset.card_le_card ?_).trans ((Finset.card_biUnion_le_card_mul C block _ hblock).trans
    (Nat.mul_le_mul_right _ hcard))
  intro p hp
  obtain ⟨hpn, hp2, hp1, q, hqn, hq2, _, hq1, _, hdvd⟩ := Finset.mem_filter.mp hp
  have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hpn, hp2, hp1⟩
  have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hqn, hq2, hq1⟩
  have he : {p, q} ∈ E := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, p, hpS, q, hqS, hdvd, rfl⟩
    exact Finset.insert_subset hpS (Finset.singleton_subset_iff.mpr hqS)
  obtain ⟨x, hx, hxC⟩ := hhit _ he (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp hx with rfl | hxq
  · exact Finset.mem_biUnion.mpr ⟨x, hxC, Finset.mem_insert_self _ _⟩
  · obtain rfl := Finset.mem_singleton.mp hxq
    have hpf : p ∈ (1 + x).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpn, hdvd, by omega⟩
    exact Finset.mem_biUnion.mpr ⟨x, hxC, Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨hpf, hp2, hp1⟩)⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1
