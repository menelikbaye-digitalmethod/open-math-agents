import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Pure-kernel 4-hypothesis reduction of
`Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3`
(`0x35a5807` one-triple family, `H3`).

Classifies the unique exterior intersection point `p56` of heavy lines `5` and `6`:
since `t₁ = {2, 4, 7}` is the unique triple-heavy exterior point, `A M p56 = {5, 6}`
and `B M p56` induces a 4-chord heavy-disjoint perfect matching of the 8 coordinates
not incident with heavy lines `5` or `6`. Exhaustive case analysis shows there are
exactly 4 valid matchings (`M1..M4`), yielding hypotheses `H1..H4`.
-/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3
-- Credit: @denstu473

open Finset

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

private abbrev P := Fin 111
private abbrev R := Fin 8 ⊕ Fin 72

private def A (M : R → P → Bool) (p : P) : Finset (Fin 8) :=
  univ.filter fun l : Fin 8 => M (.inl l) p = true

private def B (M : R → P → Bool) (p : P) : Finset (Fin 72) :=
  univ.filter fun l : Fin 72 => M (.inr l) p = true

private def E : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),
   (2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]

private def C : List (Fin 8 × Fin 8) :=
  (E.zipIdx.filter fun x => !(0x35a5807 : Nat).testBit x.2).map Prod.fst

private def heavyPair (i : Fin 16) : Finset (Fin 8) :=
  {C[i.val]!.1, C[i.val]!.2}

private def heavyPairFast : Fin 16 → Finset (Fin 8) :=
  ![{0,4},{0,5},{0,6},{0,7},{1,2},{1,3},{1,4},{1,5},
    {2,3},{2,5},{2,6},{3,4},{3,7},{4,6},{5,7},{6,7}]

private def valid (M : R → P → Bool) (S : Finset P) : Prop :=
  S.card = 16 ∧ (∀ l, (univ.filter fun p => M l p).card = 11) ∧
  (∀ a : Fin 8, (S.filter fun p => M (.inl a) p).card = 4) ∧
  (∀ b : Fin 72, (S.filter fun p => M (.inr b) p).card = 2) ∧
  (∀ p ∈ S, (A M p).card = 2 ∧ (B M p).card = 9) ∧
  (∀ p ∉ S, 2 * (A M p).card + (B M p).card = 8) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∀ l m, M l p = true → M l q = true → M m p = true → M m q = true → l = m) ∧
  (∀ p ∉ S, (A M p).card ≤ 3) ∧ (univ.filter fun p => p ∉ S ∧ (A M p).card = 3).card = 1

private def word (M : R → P → Bool) (S : Finset P) (e : Equiv.Perm (Fin 8)) : Nat :=
  let G (a b : Fin 8) := decide (b ≠ a ∧ ∃ p ∉ S, M (.inl (e a)) p = true ∧ M (.inl (e b)) p = true)
  (E.zipIdx.map fun ((a, b), i) => if G a b then 2 ^ i else 0).foldr Nat.lor 0

private def rem56 : Finset (Fin 16) := {0, 3, 4, 5, 6, 8, 11, 12}

private def M1 : Finset (Finset (Fin 16)) := {{0, 5}, {3, 8}, {4, 11}, {6, 12}}
private def M2 : Finset (Finset (Fin 16)) := {{0, 5}, {3, 11}, {4, 12}, {6, 8}}
private def M3 : Finset (Finset (Fin 16)) := {{0, 8}, {3, 5}, {4, 11}, {6, 12}}
private def M4 : Finset (Finset (Fin 16)) := {{0, 12}, {3, 5}, {4, 11}, {6, 8}}

private def CaseAt56 (target : Finset (Finset (Fin 16))) : Prop :=
  ¬ ∃ M S, valid M S ∧
    word M S (Equiv.refl _) = 0x35a5807 ∧
    (∀ p ∉ S, (A M p).card = 3 → A M p = {2, 4, 7}) ∧
    ∃ (c : Fin 16 ≃ ↥S) (r : Fin 72 → Fin 16 × Fin 16) (q p56 : P),
      (∀ i, A M (c i).val = heavyPair i) ∧
      (∀ b i, M (.inr b) (c i).val = true ↔ i = (r b).1 ∨ i = (r b).2) ∧
      q ∉ S ∧ A M q = {3, 5} ∧ (B M q).image r = {(0, 15), (2, 4), (3, 13), (6, 10)} ∧
      p56 ∉ S ∧ A M p56 = {5, 6} ∧
      (B M p56).image (fun b => ({(r b).1, (r b).2} : Finset (Fin 16))) = target

private lemma heavyPair_eq (i : Fin 16) : heavyPair i = heavyPairFast i := by
  fin_cases i <;> decide

private lemma no_heavy56 (i : Fin 16) : ¬ ((5 : Fin 8) ∈ heavyPair i ∧ (6 : Fin 8) ∈ heavyPair i) := by
  rw [heavyPair_eq i]; fin_cases i <;> decide

private lemma mem_rem56_iff (i : Fin 16) :
    i ∈ rem56 ↔ (5 : Fin 8) ∉ heavyPair i ∧ (6 : Fin 8) ∉ heavyPair i := by
  rw [heavyPair_eq i]; fin_cases i <;> decide

private lemma chord_ok_rem56 {i j : Fin 16} (hi : i ∈ rem56) (hj : j ∈ rem56)
    (hdisj : Disjoint (heavyPair i) (heavyPair j)) :
    (i = 5 → j = 0 ∨ j = 3) ∧
    (i = 11 → j = 3 ∨ j = 4) ∧
    (i = 12 → j = 0 ∨ j = 4 ∨ j = 6) ∧
    (i = 8 → j = 0 ∨ j = 3 ∨ j = 6) := by
  rw [heavyPair_eq i, heavyPair_eq j] at hdisj
  have hcheck : ∀ i j : Fin 16, i ∈ rem56 → j ∈ rem56 → Disjoint (heavyPairFast i) (heavyPairFast j) →
      (i = 5 → j = 0 ∨ j = 3) ∧
      (i = 11 → j = 3 ∨ j = 4) ∧
      (i = 12 → j = 0 ∨ j = 4 ∨ j = 6) ∧
      (i = 8 → j = 0 ∨ j = 3 ∨ j = 6) := by decide
  exact hcheck i j hi hj hdisj

private lemma classify_matching56 (U : Finset (Finset (Fin 16)))
    (hcard : U.card = 4)
    (h2 : ∀ e ∈ U, e.card = 2)
    (hsub : ∀ e ∈ U, e ⊆ rem56)
    (hdisj : ∀ e ∈ U, ∀ f ∈ U, e ≠ f → Disjoint e f)
    (hchord : ∀ e ∈ U, ∀ i ∈ e, ∀ j ∈ e, i ≠ j → Disjoint (heavyPair i) (heavyPair j)) :
    U = M1 ∨ U = M2 ∨ U = M3 ∨ U = M4 := by
  have hcov : U.biUnion id = rem56 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩
      exact hsub e he hxe
    · have hpw : (U : Set (Finset (Fin 16))).PairwiseDisjoint id := by
        intro e he f hf hne; exact hdisj e he f hf hne
      rw [Finset.card_biUnion hpw]
      have hsum : ∑ e ∈ U, (id e).card = 8 := by
        calc ∑ e ∈ U, e.card = ∑ _e ∈ U, 2 := Finset.sum_congr rfl fun e he => h2 e he
          _ = U.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ = 8 := by rw [hcard]
      have hrem8 : rem56.card = 8 := by decide
      omega
  have partner : ∀ i ∈ rem56, ∃ j ∈ rem56, i ≠ j ∧ {i, j} ∈ U ∧ Disjoint (heavyPair i) (heavyPair j) := by
    intro i hi
    rw [← hcov] at hi
    rcases Finset.mem_biUnion.mp hi with ⟨e, heU, hie⟩
    rcases Finset.card_eq_two.mp (h2 e heU) with ⟨a, b, hab, rfl⟩
    dsimp only [id] at hie
    simp only [Finset.mem_insert, Finset.mem_singleton] at hie
    rcases hie with rfl | rfl
    · refine ⟨b, hsub _ heU (by simp), hab, heU, hchord _ heU i (by simp) b (by simp) hab⟩
    · refine ⟨a, hsub _ heU (by simp), hab.symm, ?_, hchord _ heU i (by simp) a (by simp) hab.symm⟩
      rwa [Finset.pair_comm]
  have uniq_of_mem : ∀ (x : Fin 16) {e f : Finset (Fin 16)}, e ∈ U → f ∈ U → x ∈ e → x ∈ f → e = f := by
    intro x e f he hf hxe hxf
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj e he f hf hne) hxe hxf
  have eq_of_four : ∀ {e1 e2 e3 e4 : Finset (Fin 16)},
      e1 ∈ U → e2 ∈ U → e3 ∈ U → e4 ∈ U →
      e1 ≠ e2 → e1 ≠ e3 → e1 ≠ e4 → e2 ≠ e3 → e2 ≠ e4 → e3 ≠ e4 →
      U = {e1, e2, e3, e4} := by
    intro e1 e2 e3 e4 h1 h2' h3 h4 h12 h13 h14 h23 h24 h34
    have hsub4 : ({e1, e2, e3, e4} : Finset (Finset (Fin 16))) ⊆ U := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hc4 : ({e1, e2, e3, e4} : Finset (Finset (Fin 16))).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h12, h13, h14, h23, h24, h34]
    exact (Finset.eq_of_subset_of_card_le hsub4 (by omega)).symm
  rcases partner 5 (by decide) with ⟨p5, hp5r, _, hp5U, hp5d⟩
  rcases partner 11 (by decide) with ⟨p11, hp11r, _, hp11U, hp11d⟩
  rcases partner 12 (by decide) with ⟨p12, hp12r, _, hp12U, hp12d⟩
  rcases partner 8 (by decide) with ⟨p8, hp8r, _, hp8U, hp8d⟩
  have h5v : p5 = 0 ∨ p5 = 3 := (chord_ok_rem56 (by decide) hp5r hp5d).1 rfl
  have h11v : p11 = 3 ∨ p11 = 4 := (chord_ok_rem56 (by decide) hp11r hp11d).2.1 rfl
  have h12v : p12 = 0 ∨ p12 = 4 ∨ p12 = 6 := (chord_ok_rem56 (by decide) hp12r hp12d).2.2.1 rfl
  have h8v : p8 = 0 ∨ p8 = 3 ∨ p8 = 6 := (chord_ok_rem56 (by decide) hp8r hp8d).2.2.2 rfl
  rcases h5v with rfl | rfl
  · have h05 : ({0, 5} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
    rcases h11v with rfl | rfl
    · have h311 : ({3, 11} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
      rcases h12v with rfl | rfl | rfl
      · exact absurd (uniq_of_mem 0 hp12U h05 (by decide) (by decide)) (by decide)
      · have h412 : ({4, 12} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
        rcases h8v with rfl | rfl | rfl
        · exact absurd (uniq_of_mem 0 hp8U h05 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 3 hp8U h311 (by decide) (by decide)) (by decide)
        · have h68 : ({6, 8} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
          exact Or.inr (Or.inl (eq_of_four h05 h311 h412 h68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
      · rcases h8v with rfl | rfl | rfl
        · exact absurd (uniq_of_mem 0 hp8U h05 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 3 hp8U h311 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 6 hp8U hp12U (by decide) (by decide)) (by decide)
    · have h411 : ({4, 11} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
      rcases h12v with rfl | rfl | rfl
      · exact absurd (uniq_of_mem 0 hp12U h05 (by decide) (by decide)) (by decide)
      · exact absurd (uniq_of_mem 4 hp12U h411 (by decide) (by decide)) (by decide)
      · have h612 : ({6, 12} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
        rcases h8v with rfl | rfl | rfl
        · exact absurd (uniq_of_mem 0 hp8U h05 (by decide) (by decide)) (by decide)
        · have h38 : ({3, 8} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
          exact Or.inl (eq_of_four h05 h38 h411 h612 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        · exact absurd (uniq_of_mem 6 hp8U h612 (by decide) (by decide)) (by decide)
  · have h35 : ({3, 5} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
    rcases h11v with rfl | rfl
    · exact absurd (uniq_of_mem 3 hp11U h35 (by decide) (by decide)) (by decide)
    · have h411 : ({4, 11} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
      rcases h12v with rfl | rfl | rfl
      · have h012 : ({0, 12} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
        rcases h8v with rfl | rfl | rfl
        · exact absurd (uniq_of_mem 0 hp8U h012 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 3 hp8U h35 (by decide) (by decide)) (by decide)
        · have h68 : ({6, 8} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
          exact Or.inr (Or.inr (Or.inr (eq_of_four h012 h35 h411 h68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))
      · exact absurd (uniq_of_mem 4 hp12U h411 (by decide) (by decide)) (by decide)
      · have h612 : ({6, 12} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
        rcases h8v with rfl | rfl | rfl
        · have h08 : ({0, 8} : Finset (Fin 16)) ∈ U := by rwa [Finset.pair_comm]
          exact Or.inr (Or.inr (Or.inl (eq_of_four h08 h35 h411 h612 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))
        · exact absurd (uniq_of_mem 3 hp8U h35 (by decide) (by decide)) (by decide)
        · exact absurd (uniq_of_mem 6 hp8U h612 (by decide) (by decide)) (by decide)

def H1 : Prop := CaseAt56 M1
def H2 : Prop := CaseAt56 M2
def H3 : Prop := CaseAt56 M3
def H4 : Prop := CaseAt56 M4

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  rintro ⟨M, S, hval, hword, htri, c, r, q, hc, hr, hqS, hqA, hqB⟩
  rcases hval with ⟨hScard, hRow, hSheavy, hSmed, hInS, hOutS, hLL, hPP, hAle3, hA3card⟩
  rcases hLL (.inl 5) (.inl 6) (by decide) with ⟨p56, ⟨hp5, hp6⟩, _⟩
  have hp56S : p56 ∉ S := by
    intro hmem
    let i := c.symm ⟨p56, hmem⟩
    have hci : (c i).val = p56 := by simp [i]
    have hAeq : A M p56 = heavyPair i := by rw [← hci]; exact hc i
    have h5m : (5 : Fin 8) ∈ heavyPair i := by rw [← hAeq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp5⟩
    have h6m : (6 : Fin 8) ∈ heavyPair i := by rw [← hAeq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp6⟩
    exact no_heavy56 i ⟨h5m, h6m⟩
  have hp56A : A M p56 = {5, 6} := by
    have hsub : ({5, 6} : Finset (Fin 8)) ⊆ A M p56 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp5⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp6⟩
    have hcard56 : ({5, 6} : Finset (Fin 8)).card = 2 := by decide
    have hge2 : 2 ≤ (A M p56).card := by
      have := Finset.card_le_card hsub
      omega
    have hle3 : (A M p56).card ≤ 3 := hAle3 p56 hp56S
    have hne3 : (A M p56).card ≠ 3 := by
      intro hc3
      have heq := htri p56 hp56S hc3
      have h5m : (5 : Fin 8) ∈ ({2, 4, 7} : Finset (Fin 8)) := by
        rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp5⟩
      exact absurd h5m (by decide)
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hp56Bcard : (B M p56).card = 4 := by
    have h8 : 2 * (A M p56).card + (B M p56).card = 8 := hOutS p56 hp56S
    rw [hp56A] at h8
    have h2 : ({5, 6} : Finset (Fin 8)).card = 2 := by decide
    omega
  let f : Fin 72 → Finset (Fin 16) := fun b => {(r b).1, (r b).2}
  let U : Finset (Finset (Fin 16)) := (B M p56).image f
  have hrb_ne : ∀ b : Fin 72, (r b).1 ≠ (r b).2 := by
    intro b heq
    have hS2 := hSmed b
    have hsub : (S.filter fun p => M (.inr b) p = true) ⊆ {(c (r b).1).val} := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hbp⟩
      let i := c.symm ⟨p, hpS⟩
      have hci : (c i).val = p := by simp [i]
      have hbi : M (.inr b) (c i).val = true := by rwa [hci]
      rcases (hr b i).mp hbi with h1' | h2'
      · rw [← hci, h1']; simp
      · rw [← hci, h2', ← heq]; simp
    have := Finset.card_le_card hsub
    simp at this
    omega
  have h_disj_b : ∀ b1 ∈ B M p56, ∀ b2 ∈ B M p56, b1 ≠ b2 → Disjoint (f b1) (f b2) := by
    intro b1 hb1 b2 hb2 hne
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have hm1 : M (.inr b1) (c i).val = true := (hr b1 i).mpr (by simpa [f] using hi1)
    have hm2 : M (.inr b2) (c i).val = true := (hr b2 i).mpr (by simpa [f] using hi2)
    have hp1 : M (.inr b1) p56 = true := (Finset.mem_filter.mp hb1).2
    have hp2 : M (.inr b2) p56 = true := (Finset.mem_filter.mp hb2).2
    have hneq : (c i).val ≠ p56 := fun h => hp56S (h ▸ (c i).2)
    exact hne (Sum.inr.inj (hPP (c i).val p56 hneq (.inr b1) (.inr b2) hm1 hp1 hm2 hp2))
  have hU_card : U.card = 4 := by
    rw [Finset.card_image_of_injOn]
    · exact hp56Bcard
    · intro b1 hb1 b2 hb2 heq
      by_contra hne
      have hd := h_disj_b b1 hb1 b2 hb2 hne
      rw [heq] at hd
      have hmem : (r b2).1 ∈ f b2 := by simp [f]
      exact Finset.disjoint_left.mp hd hmem hmem
  have hU_2 : ∀ e ∈ U, e.card = 2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨b, _, rfl⟩
    exact Finset.card_pair (hrb_ne b)
  have hU_sub : ∀ e ∈ U, e ⊆ rem56 := by
    intro e he i hi
    rcases Finset.mem_image.mp he with ⟨b, hb, rfl⟩
    have hmb : M (.inr b) (c i).val = true := (hr b i).mpr (by simpa [f] using hi)
    have hpb : M (.inr b) p56 = true := (Finset.mem_filter.mp hb).2
    have hneq : (c i).val ≠ p56 := fun h => hp56S (h ▸ (c i).2)
    rw [mem_rem56_iff]
    have hci' : A M (c i).val = heavyPair i := hc i
    constructor
    · intro h5
      rw [← hci'] at h5
      have hm5 : M (.inl 5) (c i).val = true := (Finset.mem_filter.mp h5).2
      cases (hPP (c i).val p56 hneq (.inl 5) (.inr b) hm5 hp5 hmb hpb)
    · intro h6
      rw [← hci'] at h6
      have hm6 : M (.inl 6) (c i).val = true := (Finset.mem_filter.mp h6).2
      cases (hPP (c i).val p56 hneq (.inl 6) (.inr b) hm6 hp6 hmb hpb)
  have hU_disj : ∀ e ∈ U, ∀ g ∈ U, e ≠ g → Disjoint e g := by
    intro e he g hg hne
    rcases Finset.mem_image.mp he with ⟨b1, hb1, rfl⟩
    rcases Finset.mem_image.mp hg with ⟨b2, hb2, rfl⟩
    have hbne : b1 ≠ b2 := fun h => hne (by rw [h])
    exact h_disj_b b1 hb1 b2 hb2 hbne
  have hU_chord : ∀ e ∈ U, ∀ i ∈ e, ∀ j ∈ e, i ≠ j → Disjoint (heavyPair i) (heavyPair j) := by
    intro e he i hi j hj hij
    rcases Finset.mem_image.mp he with ⟨b, _, rfl⟩
    rw [Finset.disjoint_left]
    intro a hai haj
    have hci' : A M (c i).val = heavyPair i := hc i
    have hcj' : A M (c j).val = heavyPair j := hc j
    rw [← hci'] at hai
    rw [← hcj'] at haj
    have hmai : M (.inl a) (c i).val = true := (Finset.mem_filter.mp hai).2
    have hmaj : M (.inl a) (c j).val = true := (Finset.mem_filter.mp haj).2
    have hmbi : M (.inr b) (c i).val = true := (hr b i).mpr (by simpa [f] using hi)
    have hmbj : M (.inr b) (c j).val = true := (hr b j).mpr (by simpa [f] using hj)
    have hneq : (c i).val ≠ (c j).val := fun h => hij (c.injective (Subtype.ext h))
    cases (hPP (c i).val (c j).val hneq (.inl a) (.inr b) hmai hmaj hmbi hmbj)
  have hval' : valid M S := ⟨hScard, hRow, hSheavy, hSmed, hInS, hOutS, hLL, hPP, hAle3, hA3card⟩
  rcases classify_matching56 U hU_card hU_2 hU_sub hU_disj hU_chord with hM | hM | hM | hM
  · exact h1 ⟨M, S, hval', hword, htri, c, r, q, p56, hc, hr, hqS, hqA, hqB, hp56S, hp56A, hM⟩
  · exact h2 ⟨M, S, hval', hword, htri, c, r, q, p56, hc, hr, hqS, hqA, hqB, hp56S, hp56A, hM⟩
  · exact h3 ⟨M, S, hval', hword, htri, c, r, q, p56, hc, hr, hqS, hqA, hqB, hp56S, hp56A, hM⟩
  · exact h4 ⟨M, S, hval', hword, htri, c, r, q, p56, hc, hr, hqS, hqA, hqB, hp56S, hp56A, hM⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
