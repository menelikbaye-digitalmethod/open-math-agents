import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R19.H2.R2.H1: a dense focal link from a dense family of triples. The degrees
-- of the points of S sum to 3|T| >= 3c|S|^3, so some point p0 lies in at least 3c|S|^2 triples of T.
-- Each such triple is {p0, y, z} for an ordered pair (y, z) of distinct points of S - {p0}. Over all
-- subsets V of S - {p0}, an ordered pair of distinct points has y in V and z outside V for exactly a
-- quarter of the subsets, so some V has at least a quarter of these pairs crossing from V to its
-- complement. With V1 = {p0}, V2 = V and V3 = (S - {p0}) - V this gives (3c/4)|S|^2 >= (2c/9)|S|^2.

namespace OMAStepE101Link

open Finset

/-- A quarter of the subsets of `s` contain `y` and miss `z`. -/
theorem card_filter_mem_notMem {α : Type*} [DecidableEq α] (s : Finset α) {y z : α}
    [DecidablePred (fun V : Finset α => y ∈ V ∧ z ∉ V)]
    (hy : y ∈ s) (hz : z ∈ s) (hyz : y ≠ z) :
    (s.powerset.filter (fun V => y ∈ V ∧ z ∉ V)).card = 2 ^ (s.card - 2) := by
  have h : (s.powerset.filter (fun V => y ∈ V ∧ z ∉ V)).card =
      ((s.erase y).erase z).powerset.card := by
    refine Finset.card_nbij' (fun V => V.erase y) (fun W => insert y W) ?_ ?_ ?_ ?_
    · intro V hV
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hV
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
      intro x hx
      obtain ⟨hxy, hxV⟩ := Finset.mem_erase.mp hx
      refine Finset.mem_erase.mpr ⟨fun hxz => hV.2.2 (hxz ▸ hxV), Finset.mem_erase.mpr ⟨hxy, hV.1 hxV⟩⟩
    · intro W hW
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
        Finset.coe_subset] at hW
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq]
      refine ⟨Finset.insert_subset hy fun x hx => ?_, Finset.mem_insert_self y W, fun hzW => ?_⟩
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hW hx)).2).2
      · rcases Finset.mem_insert.mp hzW with h | h
        · exact hyz h.symm
        · exact (Finset.mem_erase.mp (hW h)).1 rfl
    · intro V hV
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hV
      exact Finset.insert_erase hV.2.1
    · intro W hW
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
        Finset.coe_subset] at hW
      have hyW : y ∉ W := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hW h)).2).1 rfl
      exact Finset.erase_insert hyW
  have hz' : z ∈ s.erase y := Finset.mem_erase.mpr ⟨fun h => hyz h.symm, hz⟩
  rw [h, Finset.card_powerset, Finset.card_erase_of_mem hz', Finset.card_erase_of_mem hy]
  congr 1

/-- The three points of a triple of cardinality three are distinct. -/
theorem triple_ne {α : Type*} [DecidableEq α] {a b c : α}
    (h : ({a, b, c} : Finset α).card = 3) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨fun hab => ?_, fun hac => ?_, fun hbc => ?_⟩
  · subst hab
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_self a {c})] at h
    have := Finset.card_le_two (a := a) (b := c)
    omega
  · subst hac
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))] at h
    have := Finset.card_le_two (a := b) (b := a)
    omega
  · subst hbc
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self b)] at h
    have := Finset.card_le_two (a := a) (b := b)
    omega

end OMAStepE101Link

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2.H1 := by
  intro c hc S hS T hT hcard
  have hmemT : ∀ t ∈ T, t ⊆ S ∧ t.card = 3 := fun t ht => Finset.mem_powersetCard.mp (hT ht)
  have hsumN : ∑ p ∈ S, (T.filter (fun t => p ∈ t)).card = 3 * T.card := by
    have h1 : ∑ p ∈ S, (T.filter (fun t => p ∈ t)).card =
        ∑ t ∈ T, (S.filter (fun p => p ∈ t)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have h2 : ∑ t ∈ T, (S.filter (fun p => p ∈ t)).card = ∑ t ∈ T, 3 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have := hmemT t ht
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr this.1, this.2]
    rw [h1, h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsumR : ∑ p ∈ S, ((T.filter (fun t => p ∈ t)).card : ℝ) = 3 * (T.card : ℝ) := by
    exact_mod_cast hsumN
  have hnpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS
  obtain ⟨p₀, hp₀S, hdeg⟩ : ∃ p ∈ S,
      3 * c * (S.card : ℝ) ^ 2 ≤ ((T.filter (fun t => p ∈ t)).card : ℝ) := by
    apply Finset.exists_le_of_sum_le (Finset.card_pos.mp hS)
    rw [hsumR, Finset.sum_const, nsmul_eq_mul]
    have : (S.card : ℝ) * (3 * c * (S.card : ℝ) ^ 2) = 3 * (c * (S.card : ℝ) ^ 3) := by ring
    rw [this]
    linarith
  set S' := S.erase p₀ with hS'
  set L := (S' ×ˢ S').filter (fun yz : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ({p₀, yz.1, yz.2} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T) with hL
  have hdegL : (T.filter (fun t => p₀ ∈ t)).card ≤ L.card := by
    have hsub : T.filter (fun t => p₀ ∈ t) ⊆
        L.image (fun yz : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ({p₀, yz.1, yz.2} : Finset (EuclideanSpace ℝ (Fin 2)))) := by
      intro t ht
      obtain ⟨htT, hp₀t⟩ := Finset.mem_filter.mp ht
      obtain ⟨htS, ht3⟩ := hmemT t htT
      have h2 : (t.erase p₀).card = 2 := by rw [Finset.card_erase_of_mem hp₀t, ht3]
      obtain ⟨y, z, hyz, he⟩ := Finset.card_eq_two.mp h2
      have hteq : t = {p₀, y, z} := by
        rw [← Finset.insert_erase hp₀t, he]
      have hy : y ∈ t.erase p₀ := by rw [he]; exact Finset.mem_insert_self y {z}
      have hz : z ∈ t.erase p₀ := by
        rw [he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
      refine Finset.mem_image.mpr ⟨(y, z), ?_, hteq.symm⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, htS (Finset.mem_erase.mp hy).2⟩
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1, htS (Finset.mem_erase.mp hz).2⟩
      · rw [← hteq]
        exact htT
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hLmem : ∀ yz ∈ L, yz.1 ∈ S' ∧ yz.2 ∈ S' ∧ yz.1 ≠ yz.2 := by
    intro yz hyz
    obtain ⟨hprod, hT'⟩ := Finset.mem_filter.mp hyz
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
    exact ⟨h1, h2, (OMAStepE101Link.triple_ne (hmemT _ hT').2).2.2⟩
  have hLpos : (0 : ℝ) < (L.card : ℝ) := by
    have : (0 : ℝ) < 3 * c * (S.card : ℝ) ^ 2 := by positivity
    exact lt_of_lt_of_le this (hdeg.trans (by exact_mod_cast hdegL))
  obtain ⟨yz₀, hyz₀⟩ : L.Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast hLpos
  have hS'2 : 2 ≤ S'.card := by
    obtain ⟨h1, h2, h3⟩ := hLmem yz₀ hyz₀
    have hsub : ({yz₀.1, yz₀.2} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ S' := by
      intro x hx
      rcases Finset.mem_insert.mp hx with h | h
      · rw [h]; exact h1
      · rw [Finset.mem_singleton.mp h]; exact h2
    have := Finset.card_le_card hsub
    rw [Finset.card_pair h3] at this
    exact this
  have hcount : ∀ V ∈ S'.powerset,
      ((V ×ˢ (S' \ V)).filter
        (fun yz : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ({p₀, yz.1, yz.2} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T)).card =
      ∑ yz ∈ L, (if yz.1 ∈ V ∧ yz.2 ∉ V then 1 else 0) := by
    intro V hV
    have hVS : V ⊆ S' := Finset.mem_powerset.mp hV
    rw [← Finset.card_filter]
    congr 1
    ext yz
    simp only [hL, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨⟨hVS h1, h2⟩, h4⟩, h1, h3⟩
    · rintro ⟨⟨⟨_, h2⟩, h4⟩, h5, h6⟩
      exact ⟨⟨h5, h2, h6⟩, h4⟩
  have hinner : ∀ yz ∈ L,
      ∑ V ∈ S'.powerset, (if yz.1 ∈ V ∧ yz.2 ∉ V then 1 else 0) = 2 ^ (S'.card - 2) := by
    intro yz hyz
    rw [← Finset.card_filter]
    obtain ⟨h1, h2, h3⟩ := hLmem yz hyz
    exact OMAStepE101Link.card_filter_mem_notMem S' h1 h2 h3
  have htotal : ∑ V ∈ S'.powerset, ((V ×ˢ (S' \ V)).filter
      (fun yz : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ({p₀, yz.1, yz.2} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T)).card =
      L.card * 2 ^ (S'.card - 2) := by
    rw [Finset.sum_congr rfl hcount, Finset.sum_comm, Finset.sum_congr rfl hinner,
      Finset.sum_const, smul_eq_mul]
  obtain ⟨V, hVP, hV⟩ : ∃ V ∈ S'.powerset, L.card ≤ 4 * ((V ×ˢ (S' \ V)).filter
      (fun yz : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ({p₀, yz.1, yz.2} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T)).card := by
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    have hlt := Finset.sum_lt_sum_of_nonempty ⟨∅, Finset.empty_mem_powerset S'⟩ hcon
    rw [← Finset.mul_sum, htotal, Finset.sum_const, smul_eq_mul, Finset.card_powerset] at hlt
    obtain ⟨m, hm⟩ : ∃ m, S'.card = m + 2 := ⟨S'.card - 2, by omega⟩
    rw [hm, Nat.add_sub_cancel] at hlt
    have heq : 4 * (L.card * 2 ^ m) = 2 ^ (m + 2) * L.card := by ring
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  refine ⟨{p₀}, V, S' \ V, Finset.singleton_subset_iff.mpr hp₀S,
    (Finset.mem_powerset.mp hVP).trans (Finset.erase_subset p₀ S),
    Finset.sdiff_subset.trans (Finset.erase_subset p₀ S), ?_, ?_, Finset.disjoint_sdiff,
    p₀, Finset.mem_singleton_self p₀, ?_⟩
  · rw [Finset.disjoint_singleton_left]
    exact fun h => Finset.notMem_erase p₀ S (Finset.mem_powerset.mp hVP h)
  · rw [Finset.disjoint_singleton_left]
    exact fun h => Finset.notMem_erase p₀ S (Finset.mem_sdiff.mp h).1
  · have h1 : (L.card : ℝ) ≤ 4 * (((V ×ˢ (S' \ V)).filter
        (fun yz : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => ({p₀, yz.1, yz.2} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T)).card : ℝ) := by
      exact_mod_cast hV
    have h2 : 3 * c * (S.card : ℝ) ^ 2 ≤ (L.card : ℝ) := hdeg.trans (by exact_mod_cast hdegL)
    have h3 : 0 ≤ c * (S.card : ℝ) ^ 2 := by positivity
    linarith
