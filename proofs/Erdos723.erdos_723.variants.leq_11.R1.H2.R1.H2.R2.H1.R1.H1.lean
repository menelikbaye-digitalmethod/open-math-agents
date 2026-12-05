import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Choose

private def ReducedFamily (mate : Fin 99 → Fin 12) (R : Fin 99 → Finset (Finset (Fin 12))) : Prop :=
  (∀ t, mate t ≠ 0) ∧
  (∀ t e, e ∈ R t → e.card = 2 ∧ 0 ∉ e ∧ mate t ∉ e) ∧
  (∀ t i, i ≠ 0 → i ≠ mate t → ∃! e, e ∈ R t ∧ i ∈ e) ∧
  (∀ j, j ≠ 0 → ∀ e : Finset (Fin 12), e.card = 2 → 0 ∉ e → j ∉ e →
    ∃! t, mate t = j ∧ e ∈ R t) ∧
  (∀ e f : Finset (Fin 12), e.card = 2 → f.card = 2 → 0 ∉ e → 0 ∉ f → Disjoint e f →
    ∃! t, e ∈ R t ∧ f ∈ R t)

private theorem extractFamily :
  ∀ F : Fin 99 → Finset (Finset (Fin 12)),
    (∀ t e, e ∈ F t → e.card = 2) →
    (∀ t i, ∃! e, e ∈ F t ∧ i ∈ e) →
    (∀ e f : Finset (Fin 12), e.card = 2 → f.card = 2 → Disjoint e f →
      ∃! t, e ∈ F t ∧ f ∈ F t) →
    ∃ mate R, ReducedFamily mate R := by
  classical
  intro F sizes cover pairs
  have chooseMate (t : Fin 99) : ∃ j : Fin 12, j ≠ 0 ∧ {0, j} ∈ F t := by
    obtain ⟨e, ⟨he, hzero⟩, _⟩ := cover t 0
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (sizes t e he)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzero
    rcases hzero with hx | hy
    · subst x
      exact ⟨y, Ne.symm hxy, he⟩
    · subst y
      exact ⟨x, hxy, by simpa only [Finset.pair_comm x 0] using he⟩
  choose mate hne hpair using chooseMate
  let R (t : Fin 99) : Finset (Finset (Fin 12)) := (F t).filter (fun e => 0 ∉ e)
  have memR (t : Fin 99) (e : Finset (Fin 12)) : e ∈ R t ↔ e ∈ F t ∧ 0 ∉ e :=
    Finset.mem_filter
  have partner (t : Fin 99) (j : Fin 12) :
      ({0, j} : Finset (Fin 12)) ∈ F t ↔ mate t = j := by
    constructor
    · intro h
      have hEq := (cover t 0).unique ⟨hpair t, by simp⟩ ⟨h, by simp⟩
      have hm : mate t ∈ ({0, j} : Finset (Fin 12)) := hEq ▸ (by simp)
      simpa [hne t] using hm
    · rintro rfl
      exact hpair t
  refine ⟨mate, R, hne, ?_, ?_, ?_, ?_⟩
  · intro t e he
    obtain ⟨hef, h0⟩ := (memR t e).mp he
    refine ⟨sizes t e hef, h0, ?_⟩
    intro hm
    have eq := (cover t (mate t)).unique ⟨hef, hm⟩ ⟨hpair t, by simp⟩
    apply h0
    rw [eq]
    simp
  · intro t i hi0 him
    obtain ⟨e, ⟨hef, hie⟩, uniq⟩ := cover t i
    have h0 : (0 : Fin 12) ∉ e := by
      intro hz
      have eq := (cover t 0).unique ⟨hef, hz⟩ ⟨hpair t, by simp⟩
      rw [eq] at hie
      simpa [hi0, him] using hie
    refine ⟨e, ⟨(memR t e).mpr ⟨hef, h0⟩, hie⟩, ?_⟩
    rintro f ⟨hf, hif⟩
    exact uniq f ⟨((memR t f).mp hf).1, hif⟩
  · intro j hj e hcard hz hj'
    have hd : Disjoint ({0, j} : Finset (Fin 12)) e := by
      apply Finset.disjoint_left.mpr
      intro k hk hke
      rcases (by simpa using hk : k = 0 ∨ k = j) with rfl | rfl
      · exact hz hke
      · exact hj' hke
    obtain ⟨t, ⟨hp, he⟩, uniq⟩ := pairs {0,j} e (Finset.card_pair hj.symm) hcard hd
    refine ⟨t, ⟨(partner t j).mp hp, (memR t e).mpr ⟨he, hz⟩⟩, ?_⟩
    rintro u ⟨hum, hue⟩
    exact uniq u ⟨(partner u j).mpr hum, ((memR u e).mp hue).1⟩
  · intro e f he hf he0 hf0 hd
    obtain ⟨t, ⟨het, hft⟩, uniq⟩ := pairs e f he hf hd
    refine ⟨t, ⟨(memR t e).mpr ⟨het, he0⟩, (memR t f).mpr ⟨hft, hf0⟩⟩, ?_⟩
    rintro u ⟨heu, hfu⟩
    exact uniq u ⟨((memR u e).mp heu).1, ((memR u f).mp hfu).1⟩

-- For a fixed j and an auxiliary point i, each admissible partner of i
-- determines exactly one row whose edge through zero is {0,j}.
private theorem ninePartners (mate : Fin 99 → Fin 12) (R : Fin 99 → Finset (Finset (Fin 12)))
    (shape : ReducedFamily mate R) (j : Fin 12) (hj : j ≠ 0) :
    (Finset.univ.filter (fun t => mate t = j)).card = 9 := by
  classical
  obtain ⟨_, edges, cover, pairs, _⟩ := shape
  obtain ⟨i, hi0, hij⟩ : ∃ i : Fin 12, i ≠ 0 ∧ i ≠ j := by
    by_cases h : j = 1
    · exact ⟨2, by decide, h ▸ (by decide)⟩
    · exact ⟨1, by decide, Ne.symm h⟩
  let rows := Finset.univ.filter (fun t => mate t = j)
  let options : Finset (Fin 12) := ((Finset.univ.erase 0).erase j).erase i
  have hrows (t : Fin 99) : t ∈ rows ↔ mate t = j := by simp [rows]
  have hopt (k : Fin 12) : k ∈ options ↔ k ≠ i ∧ k ≠ j ∧ k ≠ 0 := by simp [options]
  have optcard : options.card = 9 := by
    simp [options, Finset.card_erase_of_mem, hi0, hij, hj]
  have has (t : ↥rows) : ∃ k : ↥options, ({i, k.val} : Finset (Fin 12)) ∈ R t.val := by
    have ht := (hrows _).mp t.property
    obtain ⟨e, ⟨he, hie⟩, _⟩ := cover t i hi0 (by simpa [ht] using hij)
    obtain ⟨hcard, he0, hem⟩ := edges _ _ he
    rw [ht] at hem
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hcard
    simp only [Finset.mem_insert, Finset.mem_singleton] at hie
    rcases hie with ha | hb
    · subst a
      refine ⟨⟨b, (hopt b).mpr ⟨hab.symm, ?_, ?_⟩⟩, he⟩
      · rintro rfl
        exact hem (by simp)
      · rintro rfl
        exact he0 (by simp)
    · subst b
      refine ⟨⟨a, (hopt a).mpr ⟨hab, ?_, ?_⟩⟩, ?_⟩
      · rintro rfl
        exact hem (by simp)
      · rintro rfl
        exact he0 (by simp)
      · simpa only [Finset.pair_comm a i] using he
  choose f hf using has
  have belongs (k : ↥options) :
      ∃! t, mate t = j ∧ ({i, k.val} : Finset (Fin 12)) ∈ R t := by
    obtain ⟨hki, hkj, hk0⟩ := (hopt _).mp k.property
    exact pairs j hj {i,k.val} (Finset.card_pair hki.symm)
      (by simp [hi0.symm, hk0.symm]) (by simp [hij.symm, hkj.symm])
  have inj : Function.Injective f := by
    intro t u h
    apply Subtype.ext
    exact (belongs (f t)).unique ⟨(hrows _).mp t.property, hf t⟩
      ⟨(hrows _).mp u.property, h ▸ hf u⟩
  have surj : Function.Surjective f := by
    intro k
    obtain ⟨t, ⟨ht, he⟩, _⟩ := belongs k
    let row : ↥rows := ⟨t, (hrows t).mpr ht⟩
    refine ⟨row, Subtype.ext ?_⟩
    have eq : ({i, (f row).val} : Finset (Fin 12)) = {i, k.val} :=
      (cover t i hi0 (by simpa [ht] using hij)).unique
        ⟨hf row, by simp⟩ ⟨he, by simp⟩
    have mem : (f row).val ∈ ({i, k.val} : Finset (Fin 12)) := eq ▸ (by simp)
    have hi := ((hopt _).mp (f row).property).1
    simpa [hi] using mem
  have count := Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)
  simpa only [Fintype.card_coe] using count.trans (by simpa only [Fintype.card_coe] using optcard)

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro F sizes cover pairs
  obtain ⟨mate, R, shape⟩ := extractFamily F sizes cover pairs
  exact ⟨mate, R, shape, ninePartners mate R shape⟩
