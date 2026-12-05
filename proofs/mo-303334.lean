import OMAStatements.S_mo_303334

namespace OMA.P303334

open OMA.S_mo_303334

open Classical in
theorem count_eq (K : Finset (ℝ × ℝ)) (P : Finset ℝ) :
    count K P = ∑ ab ∈ K, if hits P ab then 1 else 0 := by
  unfold count
  rw [Finset.card_filter]

theorem count_mono (K : Finset (ℝ × ℝ)) {P Q : Finset ℝ} (h : P ⊆ Q) :
    count K P ≤ count K Q := by
  classical
  unfold count
  apply Finset.card_le_card
  intro ab hab
  rw [Finset.mem_filter] at hab ⊢
  obtain ⟨p, hp, h1, h2⟩ := hab.2
  exact ⟨hab.1, p, h hp, h1, h2⟩

theorem count_empty (K : Finset (ℝ × ℝ)) : count K ∅ = 0 := by
  classical
  unfold count
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ab _ h
  obtain ⟨p, hp, _⟩ := h
  simp at hp

/-- Position of a real number relative to a finite set `E` of endpoints. -/
noncomputable def kappa (E : Finset ℝ) (y : ℝ) : ℕ := by
  classical
  exact (E.filter (fun e => e < y)).card + (E.filter (fun e => e ≤ y)).card

theorem kappa_mono (E : Finset ℝ) {y x : ℝ} (h : y ≤ x) : kappa E y ≤ kappa E x := by
  classical
  unfold kappa
  have h1 : (E.filter (fun e => e < y)).card ≤ (E.filter (fun e => e < x)).card := by
    apply Finset.card_le_card
    intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨he.1, lt_of_lt_of_le he.2 h⟩
  have h2 : (E.filter (fun e => e ≤ y)).card ≤ (E.filter (fun e => e ≤ x)).card := by
    apply Finset.card_le_card
    intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨he.1, le_trans he.2 h⟩
  omega

theorem hits_union {P Q : Finset ℝ} {ab : ℝ × ℝ} : hits (P ∪ Q) ab ↔ hits P ab ∨ hits Q ab := by
  classical
  constructor
  · rintro ⟨p, hp, h⟩
    rcases Finset.mem_union.1 hp with h' | h'
    · exact Or.inl ⟨p, h', h⟩
    · exact Or.inr ⟨p, h', h⟩
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    · exact ⟨p, Finset.mem_union_left _ hp, h⟩
    · exact ⟨p, Finset.mem_union_right _ hp, h⟩

theorem ite_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then (1 : ℕ) else 0) = (if q then 1 else 0) := by
  by_cases hq : q
  · rw [if_pos (h.2 hq), if_pos hq]
  · rw [if_neg (fun hp => hq (h.1 hp)), if_neg hq]

theorem pt_le (P0 QL QR : Finset ℝ) (x : ℝ) (hxP0 : x ∈ P0) (hQL : ∀ q ∈ QL, q < x)
    (hQR : ∀ q ∈ QR, x < q) (ab : ℝ × ℝ) :
    (if hits (P0 ∪ QR) ab then 1 else 0) + (if hits QL ab then 1 else 0) ≤
      (if hits P0 ab then 1 else 0) + (if hits (QL ∪ QR) ab then 1 else 0) := by
  by_cases hR : hits QR ab
  · have a1 : (if hits (P0 ∪ QR) ab then 1 else 0) = 1 := if_pos (hits_union.2 (Or.inr hR))
    have a2 : (if hits (QL ∪ QR) ab then 1 else 0) = 1 := if_pos (hits_union.2 (Or.inr hR))
    by_cases hL : hits QL ab
    · have hA : hits P0 ab := by
        obtain ⟨q, hq, hq1, hq2⟩ := hL
        obtain ⟨r, hr, hr1, hr2⟩ := hR
        exact ⟨x, hxP0, lt_trans hq1 (hQL q hq), lt_trans (hQR r hr) hr2⟩
      have a3 : (if hits P0 ab then 1 else 0) = 1 := if_pos hA
      have a4 : (if hits QL ab then 1 else 0) = 1 := if_pos hL
      omega
    · have a4 : (if hits QL ab then 1 else 0) = 0 := if_neg hL
      omega
  · have h1 : hits (P0 ∪ QR) ab ↔ hits P0 ab :=
      hits_union.trans ⟨fun h => h.resolve_right hR, Or.inl⟩
    have h2 : hits (QL ∪ QR) ab ↔ hits QL ab :=
      hits_union.trans ⟨fun h => h.resolve_right hR, Or.inl⟩
    have e1 := ite_iff h1
    have e2 := ite_iff h2
    omega

theorem pt_eq (P0 QL QR : Finset ℝ) (x : ℝ) (hxP0 : x ∈ P0) (hQL : ∀ q ∈ QL, q < x)
    (hQR : ∀ q ∈ QR, x < q) (ab : ℝ × ℝ) (hno : ¬ (hits P0 ab ∧ hits QR ab)) :
    (if hits (P0 ∪ QR) ab then 1 else 0) + (if hits QL ab then 1 else 0) =
      (if hits P0 ab then 1 else 0) + (if hits (QL ∪ QR) ab then 1 else 0) := by
  by_cases hR : hits QR ab
  · have hnA : ¬ hits P0 ab := fun hA => hno ⟨hA, hR⟩
    have hnL : ¬ hits QL ab := by
      rintro ⟨q, hq, hq1, hq2⟩
      obtain ⟨r, hr, hr1, hr2⟩ := hR
      exact hnA ⟨x, hxP0, lt_trans hq1 (hQL q hq), lt_trans (hQR r hr) hr2⟩
    have a1 : (if hits (P0 ∪ QR) ab then 1 else 0) = 1 := if_pos (hits_union.2 (Or.inr hR))
    have a2 : (if hits (QL ∪ QR) ab then 1 else 0) = 1 := if_pos (hits_union.2 (Or.inr hR))
    have a3 : (if hits P0 ab then 1 else 0) = 0 := if_neg hnA
    have a4 : (if hits QL ab then 1 else 0) = 0 := if_neg hnL
    omega
  · have h1 : hits (P0 ∪ QR) ab ↔ hits P0 ab :=
      hits_union.trans ⟨fun h => h.resolve_right hR, Or.inl⟩
    have h2 : hits (QL ∪ QR) ab ↔ hits QL ab :=
      hits_union.trans ⟨fun h => h.resolve_right hR, Or.inl⟩
    have e1 := ite_iff h1
    have e2 := ite_iff h2
    omega

end OMA.P303334

set_option maxHeartbeats 1000000 in
open OMA.S_mo_303334 OMA.P303334 in
theorem OMA.solution : type_of% @OMA.S_mo_303334.main := by
  classical
  intro I J hIJ hle hex
  let E : Finset ℝ := (I ∪ J).image Prod.fst ∪ (I ∪ J).image Prod.snd
  have hE1 : ∀ ab ∈ I ∪ J, ab.1 ∈ E := fun ab h =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
  have hE2 : ∀ ab ∈ I ∪ J, ab.2 ∈ E := fun ab h =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  -- tight sets are nonempty
  have tight_ne : ∀ P : Finset ℝ, count I P = count J P + 1 → P.Nonempty := by
    intro P hP
    rcases P.eq_empty_or_nonempty with h | h
    · rw [h, count_empty, count_empty] at hP
      omega
    · exact h
  -- minimal position of the maximum of a tight set
  have hk : ∃ k, ∃ P : Finset ℝ, ∃ hP : count I P = count J P + 1,
      kappa E (P.max' (tight_ne P hP)) = k := by
    obtain ⟨P, hP⟩ := hex
    exact ⟨_, P, hP, rfl⟩
  let k0 := Nat.find hk
  have hc : ∃ c, ∃ P : Finset ℝ, ∃ hP : count I P = count J P + 1,
      kappa E (P.max' (tight_ne P hP)) = k0 ∧ P.card = c := by
    obtain ⟨P, hP, h⟩ := Nat.find_spec hk
    exact ⟨_, P, hP, h, rfl⟩
  obtain ⟨P0, hP0, hk0, hc0⟩ := Nat.find_spec hc
  have kmin : ∀ P : Finset ℝ, ∀ hP : count I P = count J P + 1,
      k0 ≤ kappa E (P.max' (tight_ne P hP)) := by
    intro P hP
    exact Nat.find_min' hk ⟨P, hP, rfl⟩
  have cmin : ∀ P : Finset ℝ, ∀ hP : count I P = count J P + 1,
      kappa E (P.max' (tight_ne P hP)) = k0 → Nat.find hc ≤ P.card := by
    intro P hP h
    exact Nat.find_min' hc ⟨P, hP, h, rfl⟩
  set x := P0.max' (tight_ne P0 hP0) with hx
  have hxP0 : x ∈ P0 := Finset.max'_mem _ _
  have hP0le : ∀ p ∈ P0, p ≤ x := fun p hp => Finset.le_max' _ _ hp
  -- step 1: some interval of I contains x
  have hS : count I (P0.erase x) ≤ count J (P0.erase x) := by
    have h1 := hle (P0.erase x)
    by_contra hcon
    have htight : count I (P0.erase x) = count J (P0.erase x) + 1 := by omega
    have hmaxle : (P0.erase x).max' (tight_ne _ htight) ≤ x :=
      hP0le _ (Finset.mem_of_mem_erase (Finset.max'_mem _ _))
    have k1 := kmin _ htight
    have k2 : kappa E ((P0.erase x).max' (tight_ne _ htight)) ≤ kappa E x :=
      kappa_mono E hmaxle
    have k4 : kappa E x = k0 := hk0
    have k3 : kappa E ((P0.erase x).max' (tight_ne _ htight)) = k0 := by omega
    have c1 := cmin _ htight k3
    have c2 : (P0.erase x).card < P0.card := Finset.card_erase_lt_of_mem hxP0
    omega
  have hJS : count J (P0.erase x) ≤ count J P0 := count_mono J (Finset.erase_subset _ _)
  have hex1 : ∃ ab ∈ I, ab.1 < x ∧ x < ab.2 := by
    by_contra hcon
    push_neg at hcon
    have hsub : I.filter (hits P0) ⊆ I.filter (hits (P0.erase x)) := by
      intro ab hab
      rw [Finset.mem_filter] at hab ⊢
      refine ⟨hab.1, ?_⟩
      obtain ⟨p, hp, h1, h2⟩ := hab.2
      have hpx : p ≠ x := by
        intro hpx
        rw [hpx] at h1 h2
        exact absurd h2 (not_lt.2 (hcon ab hab.1 h1))
      exact ⟨p, Finset.mem_erase.2 ⟨hpx, hp⟩, h1, h2⟩
    have e0 := Finset.card_le_card hsub
    have e1 : (I.filter (hits P0)).card = (J.filter (hits P0)).card + 1 := hP0
    have e2 : (I.filter (hits (P0.erase x))).card ≤ (J.filter (hits (P0.erase x))).card := hS
    have e3 : (J.filter (hits (P0.erase x))).card ≤ (J.filter (hits P0)).card := hJS
    omega
  have hIx : (I.filter (fun ab => ab.1 < x ∧ x < ab.2)).Nonempty := by
    obtain ⟨ab, hab, h⟩ := hex1
    exact ⟨ab, Finset.mem_filter.2 ⟨hab, h⟩⟩
  obtain ⟨ab0, hab0, hmax⟩ := Finset.exists_max_image _ Prod.snd hIx
  rw [Finset.mem_filter] at hab0
  obtain ⟨hab0I, ha0, hb0⟩ := hab0
  refine ⟨ab0, hab0I, ?_⟩
  intro Q hQ
  by_contra hQab
  -- split Q
  let QL := Q.filter (fun q => q < x)
  let QR := Q.filter (fun q => x < q)
  have hxQ : x ∉ Q := fun h => hQab ⟨x, h, ha0, hb0⟩
  have hQsplit : Q = QL ∪ QR := by
    ext q
    simp only [QL, QR, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      rcases lt_trichotomy q x with h | h | h
      · exact Or.inl ⟨hq, h⟩
      · exact absurd (h ▸ hq) hxQ
      · exact Or.inr ⟨hq, h⟩
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hQL : ∀ q ∈ QL, q < x := fun q hq => (Finset.mem_filter.1 hq).2
  have hQR : ∀ q ∈ QR, x < q := fun q hq => (Finset.mem_filter.1 hq).2
  -- QL is not tight
  have hQLle : count I QL ≤ count J QL := by
    have h1 := hle QL
    by_contra hcon
    have htight : count I QL = count J QL + 1 := by omega
    have hyx : QL.max' (tight_ne _ htight) < x := hQL _ (Finset.max'_mem _ _)
    have k1 := kmin _ htight
    have k2 : kappa E (QL.max' (tight_ne _ htight)) ≤ kappa E x := kappa_mono E hyx.le
    have k4 : kappa E x = k0 := hk0
    have k3 : kappa E (QL.max' (tight_ne _ htight)) = kappa E x := by omega
    have hyQ : QL.max' (tight_ne _ htight) ∈ Q :=
      (Finset.mem_filter.1 (Finset.max'_mem QL (tight_ne _ htight))).1
    have hcE : ab0.1 ∈ E := hE1 ab0 (Finset.mem_union_left _ hab0I)
    have hlow : ab0.1 < QL.max' (tight_ne _ htight) := by
      by_contra h
      push_neg at h
      unfold kappa at k3
      have s1 : E.filter (fun e => e < QL.max' (tight_ne _ htight)) ⊂
          E.filter (fun e => e < x) := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
        · intro e he
          rw [Finset.mem_filter] at he ⊢
          exact ⟨he.1, lt_trans he.2 hyx⟩
        · intro heq
          have hm : ab0.1 ∈ E.filter (fun e => e < x) := Finset.mem_filter.2 ⟨hcE, ha0⟩
          rw [← heq, Finset.mem_filter] at hm
          linarith [hm.2]
      have s2 : E.filter (fun e => e ≤ QL.max' (tight_ne _ htight)) ⊆
          E.filter (fun e => e ≤ x) := by
        intro e he
        rw [Finset.mem_filter] at he ⊢
        exact ⟨he.1, le_trans he.2 hyx.le⟩
      have := Finset.card_lt_card s1
      have := Finset.card_le_card s2
      omega
    exact hQab ⟨_, hyQ, hlow, lt_trans hyx hb0⟩
  -- pointwise inequalities
  have hpt : ∀ ab : ℝ × ℝ,
      (if hits (P0 ∪ QR) ab then 1 else 0) + (if hits QL ab then 1 else 0) ≤
        (if hits P0 ab then 1 else 0) + (if hits Q ab then 1 else 0) := by
    intro ab
    rw [hQsplit]
    exact pt_le P0 QL QR x hxP0 hQL hQR ab
  have hptI : ∀ ab ∈ I,
      (if hits (P0 ∪ QR) ab then 1 else 0) + (if hits QL ab then 1 else 0) =
        (if hits P0 ab then 1 else 0) + (if hits Q ab then 1 else 0) := by
    intro ab hab
    have hno : ¬ (hits P0 ab ∧ hits QR ab) := by
      rintro ⟨⟨p, hp, hp1, hp2⟩, ⟨r, hr, hr1, hr2⟩⟩
      have hxab : ab.1 < x ∧ x < ab.2 :=
        ⟨lt_of_lt_of_le hp1 (hP0le p hp), lt_trans (hQR r hr) hr2⟩
      have hb : ab.2 ≤ ab0.2 := hmax ab (Finset.mem_filter.2 ⟨hab, hxab⟩)
      have hrQ : r ∈ Q := (Finset.mem_filter.1 hr).1
      exact hQab ⟨r, hrQ, lt_trans ha0 (hQR r hr), lt_of_lt_of_le hr2 hb⟩
    rw [hQsplit]
    exact pt_eq P0 QL QR x hxP0 hQL hQR ab hno
  have sumJ : count J (P0 ∪ QR) + count J QL ≤ count J P0 + count J Q := by
    rw [count_eq, count_eq, count_eq, count_eq, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun ab _ => hpt ab)
  have sumI : count I (P0 ∪ QR) + count I QL = count I P0 + count I Q := by
    rw [count_eq, count_eq, count_eq, count_eq, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hptI
  have h3 := hle (P0 ∪ QR)
  omega
