import OMAStatements.S_mo_172159
import Mathlib

open OMA.S_mo_172159

namespace OMA.P_mo_172159

private lemma errorSet_symm {A : Type} [DecidableEq A] {n : ℕ} (a b : Fin n → A) :
    errorSet a b = errorSet b a := by
  ext i
  simp [errorSet, ne_comm]

private lemma errorSet_self {A : Type} [DecidableEq A] {n : ℕ} (a : Fin n → A) :
    errorSet a a = ∅ := by
  ext i
  simp [errorSet]

private lemma errorSet_triangle {A : Type} [DecidableEq A] {n : ℕ} (a b c : Fin n → A) :
    errorSet a c ⊆ errorSet a b ∪ errorSet b c := by
  intro i hi
  simp only [errorSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
  by_contra h
  push Not at h
  exact hi (h.1.trans h.2)

private lemma hammingDist_triangle {A : Type} [DecidableEq A] {n : ℕ} (a b c : Fin n → A) :
    OMA.S_mo_172159.hammingDist a c ≤
      OMA.S_mo_172159.hammingDist a b + OMA.S_mo_172159.hammingDist b c := by
  calc
    (errorSet a c).card ≤ (errorSet a b ∪ errorSet b c).card :=
      Finset.card_le_card (errorSet_triangle a b c)
    _ ≤ (errorSet a b).card + (errorSet b c).card :=
      Finset.card_union_le _ _

private lemma classic_iff_dist {A : Type} [Fintype A] [DecidableEq A] {k n : ℕ} (t : ℕ)
    (enc : (Fin k → A) → (Fin n → A)) (hA : 2 ≤ Fintype.card A) :
    ClassicCorrectable enc t ↔
      ∀ c₁ c₂, c₁ ≠ c₂ → 2 * t + 1 ≤ OMA.S_mo_172159.hammingDist (enc c₁) (enc c₂) := by
  have hne : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  constructor
  · rintro ⟨dec, hdec⟩ c₁ c₂ hne_c
    by_contra hlt
    push Not at hlt
    set D : Finset (Fin n) := errorSet (enc c₁) (enc c₂)
    have hD_card : D.card ≤ 2 * t := by
      have : D.card < 2 * t + 1 := hlt
      omega
    obtain ⟨D₁, hD₁_sub, hD₁_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right t D.card)
    let b : Fin n → A := fun i => if i ∈ D₁ then enc c₂ i else enc c₁ i
    have hE₁ : errorSet (enc c₁) b = D₁ := by
      ext i
      simp only [errorSet, Finset.mem_filter, Finset.mem_univ, true_and, b]
      by_cases hi : i ∈ D₁
      · simp only [hi, ↓reduceIte, iff_true]
        have hiD : i ∈ D := hD₁_sub hi
        simpa [D, errorSet] using hiD
      · simp [hi]
    have hE₂ : errorSet (enc c₂) b = D \ D₁ := by
      ext i
      simp only [errorSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, b]
      by_cases hi : i ∈ D₁
      · simp [hi]
      · simp only [hi, ↓reduceIte, not_false_eq_true, and_true, D, errorSet,
          Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
    have hc₁_le : (errorSet (enc c₁) b).card ≤ t := by
      rw [hE₁, hD₁_card]
      exact Nat.min_le_left t D.card
    have hc₂_le : (errorSet (enc c₂) b).card ≤ t := by
      rw [hE₂, Finset.card_sdiff, Finset.inter_eq_left.mpr hD₁_sub, hD₁_card]
      omega
    have h1 := hdec c₁ b hc₁_le
    have h2 := hdec c₂ b hc₂_le
    exact hne_c (h1.symm.trans h2)
  · intro hdist
    classical
    let dec : (Fin n → A) → (Fin k → A) := fun b =>
      if h : ∃ c, (errorSet (enc c) b).card ≤ t then h.choose else fun _ => Classical.choice hne
    refine ⟨dec, fun c b hcb => ?_⟩
    have hex : ∃ c', (errorSet (enc c') b).card ≤ t := ⟨c, hcb⟩
    have hch : (errorSet (enc (dec b)) b).card ≤ t := by
      simp only [dec, dif_pos hex]
      exact hex.choose_spec
    by_contra hne_dec
    have h1 := hdist (dec b) c hne_dec
    have h2 := hammingDist_triangle (enc (dec b)) b (enc c)
    have h3 : OMA.S_mo_172159.hammingDist b (enc c) = OMA.S_mo_172159.hammingDist (enc c) b := by
      simp [OMA.S_mo_172159.hammingDist, errorSet_symm]
    unfold OMA.S_mo_172159.hammingDist at h1 h2 h3
    omega

private lemma erasure_iff_dist {A : Type} [Fintype A] [DecidableEq A] {k n : ℕ} (t : ℕ)
    (enc : (Fin k → A) → (Fin n → A)) (hA : 2 ≤ Fintype.card A) :
    ErasureCorrectable enc t ↔
      ∀ c₁ c₂, c₁ ≠ c₂ → t + 1 ≤ OMA.S_mo_172159.hammingDist (enc c₁) (enc c₂) := by
  have hne : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  constructor
  · rintro ⟨dec, hdec⟩ c₁ c₂ hne_c
    by_contra hlt
    push Not at hlt
    set S : Finset (Fin n) := errorSet (enc c₁) (enc c₂)
    have hS : S.card ≤ t := by
      have : S.card < t + 1 := hlt
      omega
    have h1 := hdec c₁ (enc c₁) S (by simp [errorSet_self]) hS
    have h2 := hdec c₂ (enc c₁) S (by rw [errorSet_symm]) hS
    exact hne_c (h1.symm.trans h2)
  · intro hdist
    classical
    let dec : (Fin n → A) → Finset (Fin n) → (Fin k → A) := fun b S =>
      if h : ∃ c, errorSet (enc c) b ⊆ S ∧ S.card ≤ t then h.choose
      else fun _ => Classical.choice hne
    refine ⟨dec, fun c b S hsub hcard => ?_⟩
    have hex : ∃ c', errorSet (enc c') b ⊆ S ∧ S.card ≤ t := ⟨c, hsub, hcard⟩
    have hch : errorSet (enc (dec b S)) b ⊆ S := by
      simp only [dec, dif_pos hex]
      exact hex.choose_spec.1
    by_contra hne_dec
    have h1 := hdist (dec b S) c hne_dec
    have hsub' : errorSet (enc (dec b S)) (enc c) ⊆ S := by
      refine (errorSet_triangle (enc (dec b S)) b (enc c)).trans ?_
      rw [errorSet_symm b (enc c)]
      exact Finset.union_subset hch hsub
    have hle : OMA.S_mo_172159.hammingDist (enc (dec b S)) (enc c) ≤ S.card :=
      Finset.card_le_card hsub'
    omega

private lemma erasure_imp_known {A : Type} [DecidableEq A] {k n : ℕ} (t : ℕ)
    (enc : (Fin k → A) → (Fin n → A)) :
    ErasureCorrectable enc t → KnownErrorSetCorrectable enc t := by
  rintro ⟨dec, hdec⟩
  exact ⟨dec, fun c b hle => hdec c b (errorSet (enc c) b) Finset.Subset.rfl hle⟩

private lemma known_iff_dist_of_three_le {A : Type} [Fintype A] [DecidableEq A] {k n : ℕ} (t : ℕ)
    (enc : (Fin k → A) → (Fin n → A)) (hA : 3 ≤ Fintype.card A) :
    KnownErrorSetCorrectable enc t ↔
      ∀ c₁ c₂, c₁ ≠ c₂ → t + 1 ≤ OMA.S_mo_172159.hammingDist (enc c₁) (enc c₂) := by
  constructor
  · rintro ⟨dec, hdec⟩ c₁ c₂ hne_c
    by_contra hlt
    push Not at hlt
    set E : Finset (Fin n) := errorSet (enc c₁) (enc c₂)
    have hE : E.card ≤ t := by
      have : E.card < t + 1 := hlt
      omega
    have hex_other : ∀ i : Fin n, ∃ x : A, x ≠ enc c₁ i ∧ x ≠ enc c₂ i := by
      intro i
      have hcard_pair : ({enc c₁ i, enc c₂ i} : Finset A).card ≤ 2 :=
        Finset.card_le_two
      have hlt_univ : ({enc c₁ i, enc c₂ i} : Finset A).card < (Finset.univ : Finset A).card := by
        rw [Finset.card_univ]
        omega
      obtain ⟨x, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
      refine ⟨x, ?_, ?_⟩
      · intro h
        exact hx.2 (by simp [h])
      · intro h
        exact hx.2 (by simp [h])
    classical
    let b : Fin n → A := fun i =>
      if i ∈ E then (hex_other i).choose else enc c₁ i
    have hE₁ : errorSet (enc c₁) b = E := by
      ext i
      simp only [errorSet, Finset.mem_filter, Finset.mem_univ, true_and, b]
      by_cases hi : i ∈ E
      · simp only [hi, ↓reduceIte, iff_true]
        exact (hex_other i).choose_spec.1.symm
      · simp [hi]
    have hE₂ : errorSet (enc c₂) b = E := by
      ext i
      simp only [errorSet, Finset.mem_filter, Finset.mem_univ, true_and, b]
      by_cases hi : i ∈ E
      · simp only [hi, ↓reduceIte, iff_true]
        exact (hex_other i).choose_spec.2.symm
      · simp only [hi, ↓reduceIte, iff_false, not_not]
        have heq : enc c₁ i = enc c₂ i := by
          by_contra hne
          exact hi (by simp [E, errorSet, hne])
        exact heq.symm
    have h1 := hdec c₁ b (by rw [hE₁]; exact hE)
    have h2 := hdec c₂ b (by rw [hE₂]; exact hE)
    rw [hE₁] at h1
    rw [hE₂] at h2
    exact hne_c (h1.symm.trans h2)
  · intro hdist
    exact erasure_imp_known t enc ((erasure_iff_dist t enc (by omega)).mpr hdist)

private lemma known_iff_injective_of_card_two {A : Type} [Fintype A] [DecidableEq A] {k n : ℕ}
    (t : ℕ) (enc : (Fin k → A) → (Fin n → A)) (hA : Fintype.card A = 2) :
    KnownErrorSetCorrectable enc t ↔ Function.Injective enc := by
  have hne : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  constructor
  · rintro ⟨dec, hdec⟩ c₁ c₂ heq
    have h1 := hdec c₁ (enc c₁) (by simp [errorSet_self])
    have h2 := hdec c₂ (enc c₁) (by rw [← heq, errorSet_self]; simp)
    rw [errorSet_self] at h1
    have hE2 : errorSet (enc c₂) (enc c₁) = ∅ := by
      rw [← heq, errorSet_self]
    rw [hE2] at h2
    exact h1.symm.trans h2
  · intro hinj
    classical
    have hex_unique : ∀ x : A, ∃ y : A, y ≠ x ∧ ∀ z : A, z ≠ x → z = y := by
      intro x
      have hcard : (Finset.univ.erase x : Finset A).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hA]
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
      have hy_mem : y ∈ Finset.univ.erase x := by
        rw [hy]
        exact Finset.mem_singleton_self y
      refine ⟨y, (Finset.mem_erase.mp hy_mem).1, fun z hz => ?_⟩
      have hz_mem : z ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩
      rw [hy] at hz_mem
      exact Finset.mem_singleton.mp hz_mem
    let flip : A → A := fun x => (hex_unique x).choose
    let recWord : (Fin n → A) → Finset (Fin n) → (Fin n → A) := fun b E i =>
      if i ∈ E then flip (b i) else b i
    have hrec : ∀ c b, recWord b (errorSet (enc c) b) = enc c := by
      intro c b
      funext i
      simp only [recWord, errorSet, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : enc c i ≠ b i
      · rw [if_pos hi]
        exact ((hex_unique (b i)).choose_spec.2 (enc c i) hi).symm
      · rw [if_neg hi]
        exact (not_not.mp hi).symm
    let dec : (Fin n → A) → Finset (Fin n) → (Fin k → A) := fun b E =>
      if h : ∃ c, enc c = recWord b E then h.choose else fun _ => Classical.choice hne
    refine ⟨dec, fun c b _ => ?_⟩
    have hex : ∃ c', enc c' = recWord b (errorSet (enc c) b) := ⟨c, (hrec c b).symm⟩
    have hch : enc (dec b (errorSet (enc c) b)) = recWord b (errorSet (enc c) b) := by
      simp only [dec, dif_pos hex]
      exact hex.choose_spec
    rw [hrec c b] at hch
    exact hinj hch

end OMA.P_mo_172159

theorem OMA.solution : type_of% @OMA.S_mo_172159.main := by
  intro A _ _ k n t enc
  refine ⟨fun hA2 => ?_, fun hA3 => ?_, fun hA2eq => ?_⟩
  · have hC := OMA.P_mo_172159.classic_iff_dist t enc hA2
    have hE := OMA.P_mo_172159.erasure_iff_dist t enc hA2
    have hE2 := OMA.P_mo_172159.erasure_iff_dist (2 * t) enc hA2
    exact ⟨hC, hE, hC.trans hE2.symm⟩
  · have hA2 : 2 ≤ Fintype.card A := by omega
    have hK := OMA.P_mo_172159.known_iff_dist_of_three_le t enc hA3
    have hK2 := OMA.P_mo_172159.known_iff_dist_of_three_le (2 * t) enc hA3
    have hC := OMA.P_mo_172159.classic_iff_dist t enc hA2
    exact ⟨hK, hC.trans hK2.symm⟩
  · exact OMA.P_mo_172159.known_iff_injective_of_card_two t enc hA2eq
