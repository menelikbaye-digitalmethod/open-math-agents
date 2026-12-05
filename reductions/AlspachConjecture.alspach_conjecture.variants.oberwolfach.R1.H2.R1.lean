import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_oberwolfach_R1

-- Reduction AlspachConjecture.alspach_conjecture.variants.oberwolfach.R1.H2.R1
-- of step AlspachConjecture.alspach_conjecture.variants.oberwolfach.R1.H2.
--
-- Eliminates n = 3 and n = 5 directly (every 2-regular graph on 3 or 5 vertices is
-- isomorphic to C_3 or C_5), reducing to odd n ≥ 7, and splits into:
--   H1: F contains a triangle;
--   H2: F is triangle-free.

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_oberwolfach_R1_H2_R1

open SimpleGraph AlspachConjecture

private lemma iso_cycle3 (F : SimpleGraph (Fin 3)) [DecidableRel F.Adj]
    (hdeg : ∀ v, F.degree v = 2) : Nonempty (F ≃g cycleGraph 3) := by
  have hadj : ∀ u v : Fin 3, F.Adj u v ↔ u ≠ v := by
    intro u v
    refine ⟨F.ne_of_adj, fun huv => ?_⟩
    have hsub : F.neighborFinset u ⊆ Finset.univ.erase u := by
      intro w hw
      rw [mem_neighborFinset] at hw
      exact Finset.mem_erase.mpr ⟨(F.ne_of_adj hw).symm, Finset.mem_univ _⟩
    have hcard : (F.neighborFinset u).card = (Finset.univ.erase u).card := by
      rw [← SimpleGraph.degree, hdeg u, Finset.card_erase_of_mem (Finset.mem_univ u)]
      simp
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    rw [← mem_neighborFinset, heq]
    exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩
  refine ⟨⟨Equiv.refl (Fin 3), ?_⟩⟩
  intro u v
  rw [cycleGraph_three_eq_top, top_adj, hadj]
  rfl

private lemma neighborFinset_eq_pair {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    {v x y : Fin n} (hdeg : F.degree v = 2) (hxy : x ≠ y)
    (hvx : F.Adj v x) (hvy : F.Adj v y) :
    F.neighborFinset v = {x, y} := by
  have hsub : {x, y} ⊆ F.neighborFinset v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset]
    rcases hw with rfl | rfl <;> assumption
  have hcard : (F.neighborFinset v).card ≤ ({x, y} : Finset (Fin n)).card := by
    rw [← SimpleGraph.degree, hdeg, Finset.card_pair hxy]
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

private lemma iso_cycle5_ordered (F : SimpleGraph (Fin 5)) [DecidableRel F.Adj]
    (hdeg : ∀ v, F.degree v = 2) {a b c d : Fin 5}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hbc_ne : b ≠ c) (hbd_ne : b ≠ d) (hcd_ne : c ≠ d)
    (huniv : ∀ w : Fin 5, w = 0 ∨ w = a ∨ w = b ∨ w = c ∨ w = d)
    (h0a : F.Adj 0 a) (h0b : F.Adj 0 b) (h0c : ¬ F.Adj 0 c) (h0d : ¬ F.Adj 0 d)
    (hcd : F.Adj c d) (hac : F.Adj a c) :
    Nonempty (F ≃g cycleGraph 5) := by
  have hNa : F.neighborFinset a = {0, c} :=
    neighborFinset_eq_pair F (hdeg a) hc0.symm h0a.symm hac
  have had : ¬ F.Adj a d := by
    intro had
    have hd : d ∈ F.neighborFinset a := (mem_neighborFinset F a d).mpr had
    rw [hNa] at hd
    simp [hd0, hcd_ne.symm] at hd
  have hNd_sub : F.neighborFinset d ⊆ {b, c} := by
    intro w hw
    rw [mem_neighborFinset] at hw
    rcases huniv w with rfl | rfl | rfl | rfl | rfl
    · exact absurd hw.symm h0d
    · exact absurd hw.symm had
    · simp
    · simp
    · exact absurd rfl (F.ne_of_adj hw)
  have hNd : F.neighborFinset d = {b, c} := by
    have hcard : ({b, c} : Finset (Fin 5)).card ≤ (F.neighborFinset d).card := by
      rw [← SimpleGraph.degree, hdeg d, Finset.card_pair hbc_ne]
    exact Finset.eq_of_subset_of_card_le hNd_sub hcard
  have hdb : F.Adj d b := (mem_neighborFinset F d b).mp (by rw [hNd]; simp)
  have hN0 : F.neighborFinset 0 = {a, b} :=
    neighborFinset_eq_pair F (hdeg 0) hab_ne h0a h0b
  have hNc : F.neighborFinset c = {a, d} :=
    neighborFinset_eq_pair F (hdeg c) had_ne hac.symm hcd
  have hNb : F.neighborFinset b = {0, d} :=
    neighborFinset_eq_pair F (hdeg b) hd0.symm h0b.symm hdb.symm
  have h0a_ne : 0 ≠ a := ha0.symm
  have h0b_ne : 0 ≠ b := hb0.symm
  have h0c_ne : 0 ≠ c := hc0.symm
  have h0d_ne : 0 ≠ d := hd0.symm
  have hba_ne : b ≠ a := hab_ne.symm
  have hca_ne : c ≠ a := hac_ne.symm
  have hda_ne : d ≠ a := had_ne.symm
  have hcb_ne : c ≠ b := hbc_ne.symm
  have hdb_ne : d ≠ b := hbd_ne.symm
  have hdc_ne : d ≠ c := hcd_ne.symm
  let f : Fin 5 → Fin 5 := ![0, a, c, d, b]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let e : Fin 5 ≃ Fin 5 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hcycle5 : ∀ i j : Fin 5, (cycleGraph 5).Adj i j ↔
      ((i = 0 ∧ (j = 1 ∨ j = 4)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
       (i = 2 ∧ (j = 1 ∨ j = 3)) ∨ (i = 3 ∧ (j = 2 ∨ j = 4)) ∨
       (i = 4 ∧ (j = 3 ∨ j = 0))) := by
    decide
  have he_iso : cycleGraph 5 ≃g F := by
    refine ⟨e, ?_⟩
    intro i j
    change F.Adj (f i) (f j) ↔ (cycleGraph 5).Adj i j
    rw [hcycle5]
    fin_cases i
    · dsimp; change F.Adj 0 (f j) ↔ _; rw [← mem_neighborFinset, hN0]; fin_cases j <;> simp_all [f]
    · dsimp; change F.Adj a (f j) ↔ _; rw [← mem_neighborFinset, hNa]; fin_cases j <;> simp_all [f]
    · dsimp; change F.Adj c (f j) ↔ _; rw [← mem_neighborFinset, hNc]; fin_cases j <;> simp_all [f]
    · dsimp; change F.Adj d (f j) ↔ _; rw [← mem_neighborFinset, hNd]; fin_cases j <;> simp_all [f]
    · dsimp; change F.Adj b (f j) ↔ _; rw [← mem_neighborFinset, hNb]; fin_cases j <;> simp_all [f]
  exact ⟨he_iso.symm⟩

private lemma iso_cycle5 (F : SimpleGraph (Fin 5)) [DecidableRel F.Adj]
    (hdeg : ∀ v, F.degree v = 2) : Nonempty (F ≃g cycleGraph 5) := by
  have hdeg0 : (F.neighborFinset 0).card = 2 := by rw [← SimpleGraph.degree]; exact hdeg 0
  obtain ⟨a, b, hab_ne, hN0⟩ := Finset.card_eq_two.mp hdeg0
  have h0a : F.Adj 0 a := (mem_neighborFinset F 0 a).mp (by rw [hN0]; simp)
  have h0b : F.Adj 0 b := (mem_neighborFinset F 0 b).mp (by rw [hN0]; simp)
  have ha0 : a ≠ 0 := (F.ne_of_adj h0a).symm
  have hb0 : b ≠ 0 := (F.ne_of_adj h0b).symm
  have hScard : ({0, a, b} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hab_ne]
    simp [ha0.symm, hb0.symm]
  have hcomp_card : (Finset.univ \ ({0, a, b} : Finset (Fin 5))).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hScard]
  obtain ⟨c, d, hcd_ne, hcomp⟩ := Finset.card_eq_two.mp hcomp_card
  have hc_mem : c ∈ Finset.univ \ ({0, a, b} : Finset (Fin 5)) := by rw [hcomp]; simp
  have hd_mem : d ∈ Finset.univ \ ({0, a, b} : Finset (Fin 5)) := by rw [hcomp]; simp
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hc_mem hd_mem
  obtain ⟨hc0', hac_ne', hbc_ne'⟩ := hc_mem
  obtain ⟨hd0', had_ne', hbd_ne'⟩ := hd_mem
  have hc0 : c ≠ 0 := hc0'
  have hd0 : d ≠ 0 := hd0'
  have hac_ne : a ≠ c := Ne.symm hac_ne'
  have had_ne : a ≠ d := Ne.symm had_ne'
  have hbc_ne : b ≠ c := Ne.symm hbc_ne'
  have hbd_ne : b ≠ d := Ne.symm hbd_ne'
  have huniv : ∀ w : Fin 5, w = 0 ∨ w = a ∨ w = b ∨ w = c ∨ w = d := by
    intro w
    by_cases hw : w ∈ ({0, a, b} : Finset (Fin 5))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> tauto
    · have hw' : w ∈ Finset.univ \ ({0, a, b} : Finset (Fin 5)) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
      rw [hcomp] at hw'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
      rcases hw' with rfl | rfl <;> tauto
  have h0c : ¬ F.Adj 0 c := by
    intro h
    have hcN : c ∈ F.neighborFinset 0 := (mem_neighborFinset F 0 c).mpr h
    rw [hN0] at hcN
    simp [hac_ne.symm, hbc_ne.symm] at hcN
  have h0d : ¬ F.Adj 0 d := by
    intro h
    have hdN : d ∈ F.neighborFinset 0 := (mem_neighborFinset F 0 d).mpr h
    rw [hN0] at hdN
    simp [had_ne.symm, hbd_ne.symm] at hdN
  have hab : ¬ F.Adj a b := by
    intro hab
    have hNa := neighborFinset_eq_pair F (hdeg a) hb0.symm h0a.symm hab
    have hNb := neighborFinset_eq_pair F (hdeg b) ha0.symm h0b.symm hab.symm
    have hac_not : ¬ F.Adj a c := by
      intro hac
      have hcN : c ∈ F.neighborFinset a := (mem_neighborFinset F a c).mpr hac
      rw [hNa] at hcN
      simp [hc0, hbc_ne.symm] at hcN
    have hbc_not : ¬ F.Adj b c := by
      intro hbc
      have hcN : c ∈ F.neighborFinset b := (mem_neighborFinset F b c).mpr hbc
      rw [hNb] at hcN
      simp [hc0, hac_ne.symm] at hcN
    have hNc_sub : F.neighborFinset c ⊆ {d} := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rcases huniv w with rfl | rfl | rfl | rfl | rfl
      · exact absurd hw.symm h0c
      · exact absurd hw.symm hac_not
      · exact absurd hw.symm hbc_not
      · exact absurd rfl (F.ne_of_adj hw)
      · simp
    have hle := Finset.card_le_card hNc_sub
    rw [← SimpleGraph.degree, hdeg c, Finset.card_singleton] at hle
    omega
  have hcd : F.Adj c d := by
    by_contra hcd
    have hNc_sub : F.neighborFinset c ⊆ {a, b} := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rcases huniv w with rfl | rfl | rfl | rfl | rfl
      · exact absurd hw.symm h0c
      · simp
      · simp
      · exact absurd rfl (F.ne_of_adj hw)
      · exact absurd hw hcd
    have hNd_sub : F.neighborFinset d ⊆ {a, b} := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rcases huniv w with rfl | rfl | rfl | rfl | rfl
      · exact absurd hw.symm h0d
      · simp
      · simp
      · exact absurd hw.symm hcd
      · exact absurd rfl (F.ne_of_adj hw)
    have hNc : F.neighborFinset c = {a, b} := by
      have hcard : ({a, b} : Finset (Fin 5)).card ≤ (F.neighborFinset c).card := by
        rw [← SimpleGraph.degree, hdeg c, Finset.card_pair hab_ne]
      exact Finset.eq_of_subset_of_card_le hNc_sub hcard
    have hNd : F.neighborFinset d = {a, b} := by
      have hcard : ({a, b} : Finset (Fin 5)).card ≤ (F.neighborFinset d).card := by
        rw [← SimpleGraph.degree, hdeg d, Finset.card_pair hab_ne]
      exact Finset.eq_of_subset_of_card_le hNd_sub hcard
    have hac : F.Adj a c := ((mem_neighborFinset F c a).mp (by rw [hNc]; simp)).symm
    have had : F.Adj a d := ((mem_neighborFinset F d a).mp (by rw [hNd]; simp)).symm
    have hNa_sub : ({0, c, d} : Finset (Fin 5)) ⊆ F.neighborFinset a := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl | rfl
      · exact h0a.symm
      · exact hac
      · exact had
    have hle := Finset.card_le_card hNa_sub
    have h3 : ({0, c, d} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hcd_ne]
      simp [hc0.symm, hd0.symm]
    rw [h3, ← SimpleGraph.degree, hdeg a] at hle
    omega
  have hac_or_hbc : F.Adj a c ∨ F.Adj b c := by
    by_contra hnone
    push Not at hnone
    have hNc_sub : F.neighborFinset c ⊆ {d} := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rcases huniv w with rfl | rfl | rfl | rfl | rfl
      · exact absurd hw.symm h0c
      · exact absurd hw.symm hnone.1
      · exact absurd hw.symm hnone.2
      · exact absurd rfl (F.ne_of_adj hw)
      · simp
    have hle := Finset.card_le_card hNc_sub
    rw [← SimpleGraph.degree, hdeg c, Finset.card_singleton] at hle
    omega
  rcases hac_or_hbc with hac | hbc
  · exact iso_cycle5_ordered F hdeg ha0 hb0 hc0 hd0 hab_ne hac_ne had_ne hbc_ne hbd_ne hcd_ne
      huniv h0a h0b h0c h0d hcd hac
  · have huniv' : ∀ w : Fin 5, w = 0 ∨ w = b ∨ w = a ∨ w = c ∨ w = d := by
      intro w; rcases huniv w with rfl | rfl | rfl | rfl | rfl <;> tauto
    exact iso_cycle5_ordered F hdeg hb0 ha0 hc0 hd0 hab_ne.symm hbc_ne hbd_ne hac_ne had_ne hcd_ne
      huniv' h0b h0a h0c h0d hcd hbc

/-- The Oberwolfach problem for odd `n ≥ 7` when the 2-factor `F` contains a triangle. -/
def H1 : Prop :=
  ∀ (n : ℕ), Odd n → 7 ≤ n →
    ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], (∀ v, F.degree v = 2) →
    IsEmpty (F ≃g oberwolfachException9) → IsEmpty (F ≃g oberwolfachException11) →
    IsEmpty (F ≃g cycleGraph n) →
    (∃ a b c : Fin n, F.Adj a b ∧ F.Adj b c ∧ F.Adj c a) →
    ∃ D : Fin ((n - 1) / 2) → SimpleGraph (Fin n),
      (∀ i, Nonempty (D i ≃g F)) ∧
      ∀ u v, (completeGraph (Fin n)).Adj u v ↔ ∃! i, (D i).Adj u v

/-- The Oberwolfach problem for odd `n ≥ 7` when the 2-factor `F` is triangle-free. -/
def H2 : Prop :=
  ∀ (n : ℕ), Odd n → 7 ≤ n →
    ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], (∀ v, F.degree v = 2) →
    IsEmpty (F ≃g oberwolfachException9) → IsEmpty (F ≃g oberwolfachException11) →
    IsEmpty (F ≃g cycleGraph n) →
    (∀ a b c : Fin n, F.Adj a b → F.Adj b c → ¬ F.Adj c a) →
    ∃ D : Fin ((n - 1) / 2) → SimpleGraph (Fin n),
      (∀ i, Nonempty (D i ≃g F)) ∧
      ∀ u v, (completeGraph (Fin n)).Adj u v ↔ ∃! i, (D i).Adj u v

theorem main : H1 → H2 → OMA.R_AlspachConjecture_alspach_conjecture_variants_oberwolfach_R1.H2 := by
  intro h1 h2 n hn h3 F _ hdeg h9 h11 hc
  have h7 : 7 ≤ n := by
    by_contra hlt
    have hn_le : n ≤ 6 := by omega
    obtain ⟨k, rfl⟩ := hn
    have hk : k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl
    · exact False.elim (hc.false (iso_cycle3 F hdeg).some)
    · exact False.elim (hc.false (iso_cycle5 F hdeg).some)
  by_cases htri : ∃ a b c : Fin n, F.Adj a b ∧ F.Adj b c ∧ F.Adj c a
  · exact h1 n hn h7 F hdeg h9 h11 hc htri
  · push Not at htri
    exact h2 n hn h7 F hdeg h9 h11 hc htri

end OMA.R_AlspachConjecture_alspach_conjecture_variants_oberwolfach_R1_H2_R1
