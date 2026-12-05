import OMAStatements.S_mo_365839

namespace OMA.S_mo_365839

open Finset

private def owner (m p : ℕ) : ℕ :=
  if p < 7 * m then p / 7 else p % m

private def nextOwner (m i : ℕ) : ℕ :=
  if i + 1 < m then i + 1 else 0

private def hub (m i : ℕ) : Finset ℕ :=
  (range (13 * m)).filter fun p => owner m p = i

private def piece (m i r : ℕ) : Finset ℕ :=
  if r = 0 then hub m i else {7 * i + 1, 7 * i + (r + 2)}

private def family (m : ℕ) : Finset (Finset ℕ) :=
  (range m ×ˢ range 4).image fun s => piece m s.1 s.2

private theorem mem_hub {m i p : ℕ} :
    p ∈ hub m i ↔ p < 13 * m ∧ owner m p = i := by
  simp [hub]

private theorem owner_lt {m : ℕ} (hm : 0 < m) (p : ℕ) : owner m p < m := by
  unfold owner
  split
  · omega
  · exact Nat.mod_lt _ hm

private theorem mem_family {m : ℕ} {S : Finset ℕ} :
    S ∈ family m ↔ ∃ i < m, ∃ r < 4, S = piece m i r := by
  constructor
  · intro h
    obtain ⟨⟨i, r⟩, hi, rfl⟩ := mem_image.mp h
    obtain ⟨hi, hr⟩ := mem_product.mp hi
    exact ⟨i, mem_range.mp hi, r, mem_range.mp hr, rfl⟩
  · rintro ⟨i, hi, r, hr, rfl⟩
    exact mem_image.mpr ⟨(i, r), mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hr⟩, rfl⟩

private theorem mem_block {m i j : ℕ} (hi : i < m) (hj : j < 7) :
    7 * i + j ∈ hub m i := by
  apply mem_hub.mpr
  refine ⟨by omega, ?_⟩
  rw [owner, if_pos (by omega)]
  omega

private theorem common_mem {m i r : ℕ} (hi : i < m) :
    7 * i + 1 ∈ piece m i r := by
  by_cases hr : r = 0
  · simpa [piece, hr] using mem_block hi (j := 1) (by decide)
  · simp [piece, hr]

private theorem piece_subset {m i r : ℕ} (hi : i < m) (hr : r < 4) :
    piece m i r ⊆ hub m i := by
  by_cases hz : r = 0
  · simp [piece, hz]
  intro p hp
  rw [piece, if_neg hz] at hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact mem_block hi (by decide)
  · exact mem_block hi (by omega)

private theorem piece_injective {m i j r s : ℕ} (hi : i < m) (hj : j < m)
    (hr : r < 4) (hs : s < 4) (he : piece m i r = piece m j s) : i = j ∧ r = s := by
  have hleft := common_mem (r := r) hi
  have hright := piece_subset hj hs (he ▸ hleft)
  have hgroup := (mem_hub.mp (piece_subset hi hr hleft)).2.symm.trans (mem_hub.mp hright).2
  subst j
  refine ⟨rfl, ?_⟩
  by_cases hzero : r = 0
  · subst r
    by_contra hs0
    have hx : 7 * i + 0 ∈ piece m i 0 := by simpa [piece] using mem_block hi (j := 0) (by decide)
    have hy : 7 * i + 0 ∈ piece m i s := he ▸ hx
    simp only [piece, if_neg (Ne.symm hs0), mem_insert, mem_singleton] at hy
    omega
  by_cases hs0 : s = 0
  · subst s
    have hx : 7 * i + 0 ∈ piece m i 0 := by simpa [piece] using mem_block hi (j := 0) (by decide)
    have hy : 7 * i + 0 ∈ piece m i r := he.symm ▸ hx
    simp only [piece, if_neg hzero, mem_insert, mem_singleton] at hy
    omega
  have hx : 7 * i + (r + 2) ∈ piece m i r := by simp [piece, hzero]
  have hy : 7 * i + (r + 2) ∈ piece m i s := he ▸ hx
  simp only [piece, if_neg hs0, mem_insert, mem_singleton] at hy
  omega

private theorem next_ne {m i : ℕ} (hm : 2 ≤ m) (hi : i < m) : nextOwner m i ≠ i := by
  unfold nextOwner
  split
  · omega
  · omega

private theorem owner_succ {m : ℕ} (hm : 2 ≤ m) (p : ℕ) :
    owner m (p + 1) =
      if 7 * m ≤ p ∨ p % 7 = 6 then nextOwner m (owner m p) else owner m p := by
  by_cases hp : 7 * m ≤ p
  · have hn : ¬ p + 1 < 7 * m := by omega
    rw [if_pos (Or.inl hp), nextOwner]
    simp only [owner, if_neg hn, if_neg (not_lt.mpr hp)]
    have h1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
    rw [Nat.add_mod p 1 m, h1]
    have hlt := Nat.mod_lt p (show 0 < m by omega)
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · have hh : p % m + 1 = m := by omega
      rw [hh, Nat.mod_self]
  have hp0 : p < 7 * m := by omega
  by_cases hs : p + 1 < 7 * m
  · simp only [owner, if_pos hs, if_pos hp0]
    by_cases hr : p % 7 = 6
    · rw [if_pos (Or.inr hr), nextOwner, if_pos (by omega)]
      omega
    · rw [if_neg (by omega)]
      omega
  have hh : p + 1 = 7 * m := by omega
  have hr : p % 7 = 6 := by omega
  have hl : ¬ p / 7 + 1 < m := by omega
  rw [if_pos (Or.inr hr), nextOwner]
  simp [owner, hp0, hl, hh]

private theorem close_owners {m p q : ℕ} (hm : 2 ≤ m) (hpq : p ≤ q + 1)
    (hqp : q ≤ p + 1) :
    owner m p = owner m q ∨
      nextOwner m (owner m p) = owner m q ∨
      nextOwner m (owner m q) = owner m p := by
  have h : q = p ∨ q = p + 1 ∨ p = q + 1 := by omega
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · by_cases ha : 7 * m ≤ p ∨ p % 7 = 6
    · rw [owner_succ hm p, if_pos ha]
      exact Or.inr (Or.inl rfl)
    · rw [owner_succ hm p, if_neg ha]
      exact Or.inl rfl
  · by_cases ha : 7 * m ≤ q ∨ q % 7 = 6
    · rw [owner_succ hm q, if_pos ha]
      exact Or.inr (Or.inr rfl)
    · rw [owner_succ hm q, if_neg ha]
      exact Or.inl rfl

private theorem owner_near_small_piece {m i r p q : ℕ} (hi : i < m)
    (hr : r < 4) (hz : r ≠ 0) (hp : p ∈ piece m i r)
    (hpq : p ≤ q + 1) (hqp : q ≤ p + 1) : owner m q = i := by
  simp only [piece, if_neg hz, mem_insert, mem_singleton] at hp
  have hlow : 7 * i ≤ q := by omega
  have hhigh : q < 7 * i + 7 := by omega
  rw [owner, if_pos (by omega)]
  omega

private def cell (m i j : ℕ) : ℕ :=
  if j < 7 then 7 * i + j else j * m + i

private theorem cell_mem {m i j : ℕ} (hi : i < m) (hj : j < 13) :
    cell m i j ∈ hub m i := by
  by_cases hl : j < 7
  · simpa [cell, hl] using mem_block hi hl
  have hlo : 7 * m ≤ j * m := Nat.mul_le_mul_right m (by omega)
  have hhi : (j + 1) * m ≤ 13 * m := Nat.mul_le_mul_right m (by omega)
  rw [cell, if_neg hl]
  apply mem_hub.mpr
  refine ⟨by rw [Nat.add_mul] at hhi; omega, ?_⟩
  rw [owner, if_neg (by omega), Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]

private theorem cell_inj {m i j k : ℕ} (hm : 0 < m) (hi : i < m)
    (he : cell m i j = cell m i k) : j = k := by
  by_cases hj : j < 7
  · by_cases hk : k < 7
    · simp only [cell, if_pos hj, if_pos hk] at he
      omega
    · have hge := Nat.mul_le_mul_right m (show 7 ≤ k by omega)
      simp only [cell, if_pos hj, if_neg hk] at he
      omega
  by_cases hk : k < 7
  · have hge := Nat.mul_le_mul_right m (show 7 ≤ j by omega)
    simp only [cell, if_neg hj, if_pos hk] at he
    omega
  simp only [cell, if_neg hj, if_neg hk] at he
  exact (Nat.mul_right_cancel hm) (Nat.add_right_cancel he)

private theorem hub_card {m i : ℕ} (hm : 0 < m) (hi : i < m) :
    (hub m i).card = 13 := by
  have hEq : hub m i = (range 13).image (cell m i) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp, ho⟩ := mem_hub.mp hp
      by_cases hl : p < 7 * m
      · have hmod : p % 7 < 7 := Nat.mod_lt _ (by decide)
        rw [owner, if_pos hl] at ho
        exact mem_image.mpr ⟨p % 7, mem_range.mpr (by omega), by
          rw [cell, if_pos hmod, ← ho]
          omega⟩
      · have hd : 7 ≤ p / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
        have hu : p / m < 13 := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [Nat.mul_comm] using hp)
        rw [owner, if_neg hl] at ho
        have hmd := Nat.mod_add_div p m
        exact mem_image.mpr ⟨p / m, mem_range.mpr hu, by
          rw [cell, if_neg (by omega), ← ho]
          simpa [Nat.add_comm, Nat.mul_comm] using hmd⟩
    · intro hp
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
      exact cell_mem hi (mem_range.mp hj)
  rw [hEq, card_image_of_injective _ (fun _ _ => cell_inj hm hi), card_range]

private theorem hub_boundary {m i : ℕ} (hm : 2 ≤ m) (hi : i < m) :
    7 ≤ (boundary (hub m i)).card := by
  let f := fun j : ℕ => cell m i (j + 6)
  have hsub : (range 7).image f ⊆ boundary (hub m i) := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    have hj' := mem_range.mp hj
    have hp' := cell_mem hi (j := j + 6) (by omega)
    refine mem_filter.mpr ⟨hp', ?_⟩
    intro hnext
    have howner := (mem_hub.mp hp').2
    have ha : 7 * m ≤ f j ∨ f j % 7 = 6 := by
      by_cases hz : j = 0
      · subst j
        right
        change cell m i (0 + 6) % 7 = 6
        simp [cell]
      · left
        have hge := Nat.mul_le_mul_right m (show 7 ≤ j + 6 by omega)
        simpa only [f, cell, if_neg (show ¬ j + 6 < 7 by omega)] using
          (show 7 * m ≤ (j + 6) * m + i by omega)
    have hs := owner_succ hm (f j)
    rw [if_pos ha, howner, (mem_hub.mp hnext).2] at hs
    exact next_ne hm hi hs.symm
  have hinj : Function.Injective f := by
    intro j k h
    have h' := cell_inj (show 0 < m by omega) hi h
    omega
  simpa [card_image_of_injective _ hinj] using card_le_card hsub

private theorem leaf_cards {m i r : ℕ} (hr : r < 4) (hz : r ≠ 0) :
    (piece m i r).card = 2 ∧ boundary (piece m i r) = piece m i r := by
  rw [piece, if_neg hz]
  constructor
  · apply card_eq_two.mpr
    exact ⟨_, _, by omega, rfl⟩
  · ext p
    change (p ∈ ({7 * i + 1, 7 * i + (r + 2)} : Finset ℕ).filter
      (fun n => n + 1 ∉ ({7 * i + 1, 7 * i + (r + 2)} : Finset ℕ))) ↔ _
    simp only [mem_filter, mem_insert, mem_singleton]
    omega

private theorem piece_owner {m i r p : ℕ} (hi : i < m) (hr : r < 4)
    (hp : p ∈ piece m i r) : owner m p = i :=
  (mem_hub.mp (piece_subset hi hr hp)).2

private theorem groups_have_hubs {m : ℕ} {D : Finset (Finset ℕ)}
    (hD : D ⊆ family m) (hconn : Connected D)
    {i j r s : ℕ} (hi : i < m) (hj : j < m) (hr : r < 4) (hs : s < 4)
    (hij : i ≠ j) (hTi : piece m i r ∈ D) (hTj : piece m j s ∈ D) :
    hub m i ∈ D := by
  classical
  by_contra hn
  let U := D.filter fun S => ∃ p ∈ S, owner m p = i
  have hT : piece m i r ∈ U :=
    mem_filter.mpr ⟨hTi, 7 * i + 1, common_mem hi, piece_owner hi hr (common_mem hi)⟩
  have hV : piece m j s ∈ D \ U := by
    refine mem_sdiff.mpr ⟨hTj, ?_⟩
    intro hh
    obtain ⟨p, hp, he⟩ := (mem_filter.mp hh).2
    exact hij (he.symm.trans (piece_owner hj hs hp))
  obtain ⟨S, hSU, T, hTU, _, p, hp, q, hq, hpq, hqp⟩ :=
    hconn.2 U (filter_subset _ D) ⟨_, hT⟩ ⟨_, hV⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_family.mp (hD (mem_filter.mp hSU).1)
  obtain ⟨x, hx, hxi⟩ := (mem_filter.mp hSU).2
  have he : a = i := (piece_owner ha hb hx).symm.trans hxi
  subst a
  have hzero : b ≠ 0 := by
    intro hb0
    exact hn (by simpa [piece, hb0] using (mem_filter.mp hSU).1)
  exact (mem_sdiff.mp hTU).2 (mem_filter.mpr ⟨(mem_sdiff.mp hTU).1,
    q, hq, owner_near_small_piece ha hb hzero hp hpq hqp⟩)

private theorem no_cross {m a b i j : ℕ} (hb : b < m) (_hab : a < b)
    (hi : i < m) (hin : a < i ∧ i ≤ b) (hout : ¬ (a < j ∧ j ≤ b))
    (hbj : j ≠ nextOwner m b) (hai : i ≠ nextOwner m a) :
    ¬ (i = j ∨ nextOwner m i = j ∨ nextOwner m j = i) := by
  rintro (rfl | he | he)
  · exact hout hin
  · have hib : i = b := by
      by_cases hw : i + 1 < m
      · simp only [nextOwner, if_pos hw] at he
        omega
      · omega
    subst i
    exact hbj he.symm
  · by_cases hw : j + 1 < m
    · have he' : j + 1 = i := by simpa [nextOwner, hw] using he
      have hja : j = a := by omega
      subst j
      exact hai he.symm
    · simp only [nextOwner, if_neg hw] at he
      omega

private def active (m : ℕ) (D : Finset (Finset ℕ)) (i : ℕ) : Prop :=
  ∃ S ∈ D, ∃ p ∈ S, owner m p = i

private def transition (m : ℕ) (D : Finset (Finset ℕ)) (i : ℕ) : Prop :=
  active m D i ∧ ¬ active m D (nextOwner m i)

private theorem equal_owners {m : ℕ} {S : Finset ℕ} {p q : ℕ}
    (hS : S ∈ family m) (hp : p ∈ S) (hq : q ∈ S) : owner m p = owner m q := by
  obtain ⟨i, hi, r, hr, rfl⟩ := mem_family.mp hS
  exact (piece_owner hi hr hp).trans (piece_owner hi hr hq).symm

private theorem transitions_ordered_impossible {m a b : ℕ} {D : Finset (Finset ℕ)}
    (hm : 2 ≤ m) (hD : D ⊆ family m) (hc : Connected D)
    (hab : a < b) (hb : b < m) (ha' : transition m D a) (hb' : transition m D b) :
    False := by
  classical
  let U := D.filter fun S => ∃ p ∈ S, a < owner m p ∧ owner m p ≤ b
  obtain ⟨Sa, hSa, pa, hpa, hoa⟩ := ha'.1
  obtain ⟨Sb, hSb, pb, hpb, hob⟩ := hb'.1
  have hU : Sb ∈ U := mem_filter.mpr ⟨hSb, pb, hpb, by omega, by omega⟩
  have hV : Sa ∈ D \ U := by
    refine mem_sdiff.mpr ⟨hSa, ?_⟩
    intro hh
    obtain ⟨q, hq, hlo, _⟩ := (mem_filter.mp hh).2
    have he := equal_owners (hD hSa) hpa hq
    omega
  obtain ⟨S, hSU, T, hTU, _, p, hp, q, hq, hpq, hqp⟩ :=
    hc.2 U (filter_subset _ D) ⟨_, hU⟩ ⟨_, hV⟩
  have hS : S ∈ D := (mem_filter.mp hSU).1
  have hT : T ∈ D := (mem_sdiff.mp hTU).1
  obtain ⟨x, hx, hlo, hhi⟩ := (mem_filter.mp hSU).2
  have hin : a < owner m p ∧ owner m p ≤ b := by
    rw [equal_owners (hD hS) hp hx]
    exact ⟨hlo, hhi⟩
  have hout : ¬ (a < owner m q ∧ owner m q ≤ b) := by
    intro hh
    exact (mem_sdiff.mp hTU).2 (mem_filter.mpr ⟨hT, q, hq, hh⟩)
  have hbn : owner m q ≠ nextOwner m b := by
    intro he
    exact hb'.2 ⟨T, hT, q, hq, he⟩
  have han : owner m p ≠ nextOwner m a := by
    intro he
    exact ha'.2 ⟨S, hS, p, hp, he⟩
  exact no_cross hb hab (owner_lt (by omega) p)
    hin hout hbn han (close_owners hm hpq hqp)

private theorem union_bounded {m : ℕ} {D : Finset (Finset ℕ)} (hD : D ⊆ family m)
    {p : ℕ} (hp : p ∈ D.biUnion id) : p < 13 * m := by
  obtain ⟨S, hS, hp⟩ := mem_biUnion.mp hp
  obtain ⟨i, hi, r, hr, rfl⟩ := mem_family.mp (hD hS)
  exact (mem_hub.mp (piece_subset hi hr hp)).1

private theorem active_full {m i : ℕ} {D : Finset (Finset ℕ)}
    (hD : D ⊆ family m) (hc : Connected D)
    (hwide : ¬ ∃ k < m, ∀ T ∈ D, T ⊆ hub m k) (ha : active m D i) :
    hub m i ∈ D := by
  obtain ⟨S, hS, p, hp, ho⟩ := ha
  obtain ⟨k, hk, r, hr, rfl⟩ := mem_family.mp (hD hS)
  have he : k = i := (piece_owner hk hr hp).symm.trans ho
  subst k
  have hother : ∃ T ∈ D, ¬ T ⊆ hub m i := by
    by_contra hh
    push Not at hh
    exact hwide ⟨i, hk, hh⟩
  obtain ⟨T, hT, hbad⟩ := hother
  obtain ⟨j, hj, s, hs, rfl⟩ := mem_family.mp (hD hT)
  have hne : i ≠ j := by
    rintro rfl
    exact hbad (piece_subset hk hs)
  exact groups_have_hubs hD hc hk hj hr hs hne hS hT

private theorem connected_boundary {m : ℕ} {D : Finset (Finset ℕ)}
    (hm : 2 ≤ m) (hD : D ⊆ family m) (hc : Connected D) :
    (boundary (D.biUnion id)).card ≤ 14 := by
  classical
  by_cases hsingle : ∃ i < m, ∀ T ∈ D, T ⊆ hub m i
  · obtain ⟨i, hi, hsub⟩ := hsingle
    have h : boundary (D.biUnion id) ⊆ hub m i := by
      intro p hp
      obtain ⟨S, hS, hpS⟩ := mem_biUnion.mp (mem_filter.mp hp).1
      exact hsub S hS hpS
    have hh := card_le_card h
    rw [hub_card (by omega) hi] at hh
    exact hh.trans (by decide)
  have hboundary : ∀ p ∈ boundary (D.biUnion id), p = 13 * m - 1 ∨
      (owner m p < m ∧ transition m D (owner m p) ∧ p ∈ hub m (owner m p)) := by
    intro p hp
    obtain ⟨hp, hpNext⟩ := mem_filter.mp hp
    have hrange := union_bounded hD hp
    by_cases hlast : p = 13 * m - 1
    · exact Or.inl hlast
    have hpact : active m D (owner m p) := by
      obtain ⟨S, hS, hpS⟩ := mem_biUnion.mp hp
      exact ⟨S, hS, p, hpS, rfl⟩
    have hmissing : ¬ active m D (owner m (p + 1)) := by
      intro ha
      exact hpNext (mem_biUnion.mpr ⟨hub m (owner m (p + 1)),
        active_full hD hc hsingle ha, mem_hub.mpr ⟨by omega, rfl⟩⟩)
    have hsucc := owner_succ hm p
    split at hsucc
    · exact Or.inr ⟨owner_lt (by omega) p, ⟨hpact, hsucc ▸ hmissing⟩,
        mem_hub.mpr ⟨hrange, rfl⟩⟩
    · exact False.elim (hmissing (hsucc.symm ▸ hpact))
  by_cases he : ∃ i < m, transition m D i
  · obtain ⟨i, hi, ht⟩ := he
    have h : boundary (D.biUnion id) ⊆ insert (13 * m - 1) (hub m i) := by
      intro p hp
      rcases hboundary p hp with hh | ⟨howner, htrans, hmem⟩
      · exact mem_insert.mpr (Or.inl hh)
      have heq : owner m p = i := by
        rcases lt_trichotomy (owner m p) i with hlt | heq | hgt
        · exact False.elim (transitions_ordered_impossible hm hD hc hlt hi htrans ht)
        · exact heq
        · exact False.elim (transitions_ordered_impossible hm hD hc hgt howner ht htrans)
      exact mem_insert.mpr (Or.inr (heq ▸ hmem))
    calc
      _ ≤ (insert (13 * m - 1) (hub m i)).card := card_le_card h
      _ ≤ (hub m i).card + 1 := card_insert_le _ _
      _ = 14 := by rw [hub_card (by omega) hi]
  · have h : boundary (D.biUnion id) ⊆ {13 * m - 1} := by
      intro p hp
      rcases hboundary p hp with hh | ⟨hi, ht, _⟩
      · exact mem_singleton.mpr hh
      · exact False.elim (he ⟨_, hi, ht⟩)
    exact (card_le_card h).trans (by simp)

private theorem family_cover {m : ℕ} (hm : 0 < m) :
    (family m).biUnion id = range (13 * m) := by
  ext p
  constructor
  · intro hp
    exact mem_range.mpr (union_bounded (by intro S hS; exact hS) hp)
  · intro hp
    have hi := owner_lt hm p
    refine mem_biUnion.mpr ⟨hub m (owner m p), ?_, mem_hub.mpr ⟨mem_range.mp hp, rfl⟩⟩
    exact mem_family.mpr ⟨owner m p, hi, 0, by decide, by simp [piece]⟩

private theorem family_multiplicity {m : ℕ} (_hm : 0 < m) (p : ℕ) :
    ((family m).filter fun S => p ∈ S).card ≤ 4 := by
  have hsub : (family m).filter (fun S => p ∈ S) ⊆ (range 4).image (piece m (owner m p)) := by
    intro S hS
    obtain ⟨hh, hp⟩ := mem_filter.mp hS
    obtain ⟨i, hi, r, hr, rfl⟩ := mem_family.mp hh
    exact mem_image.mpr ⟨r, mem_range.mpr hr, by rw [piece_owner hi hr hp]⟩
  calc
    _ ≤ ((range 4).image (piece m (owner m p))).card := card_le_card hsub
    _ ≤ (range 4).card := card_image_le
    _ = 4 := card_range 4

private theorem family_degree {m i r : ℕ} (hi : i < m) (hr : r < 4) :
    3 ≤ degree (family m) (piece m i r) := by
  classical
  unfold degree
  let R := (range 4).erase r
  have hinj : Set.InjOn (piece m i) ↑R := by
    intro a ha b hb hab
    have ha' := mem_range.mp (mem_erase.mp (show a ∈ R from ha)).2
    have hb' := mem_range.mp (mem_erase.mp (show b ∈ R from hb)).2
    exact (piece_injective hi hi ha' hb' hab).2
  have hcard : (R.image (piece m i)).card = 3 := by
    rw [card_image_iff.mpr hinj]
    simp [R, card_erase_of_mem (mem_range.mpr hr)]
  have hsub : R.image (piece m i) ⊆ (family m).filter (Adjacent (piece m i r)) := by
    intro S hS
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hS
    obtain ⟨hne, hs⟩ := mem_erase.mp hs
    have hs' := mem_range.mp hs
    refine mem_filter.mpr ⟨mem_family.mpr ⟨i, hi, s, hs', rfl⟩, ?_⟩
    refine ⟨?_, 7 * i + 1, common_mem hi, 7 * i + 1, common_mem hi, by omega, by omega⟩
    exact fun he => hne (piece_injective hi hi hr hs' he).2.symm
  rw [← hcard]
  exact card_le_card hsub

private theorem counterexample : type_of% @OMA.S_mo_365839.main := by
  classical
  intro B
  let m := B + 2
  have hm : 2 ≤ m := by omega
  refine ⟨13 * m, by omega, family m, family_cover (by omega), ?_,
    family_multiplicity (by omega), ?_, fun _ hs hc => connected_boundary hm hs hc⟩
  · intro S hS
    obtain ⟨i, hi, r, hr, rfl⟩ := mem_family.mp hS
    by_cases hr0 : r = 0
    · subst r
      rw [piece, if_pos rfl, hub_card (by omega) hi]
      have h := hub_boundary hm hi
      omega
    · obtain ⟨hc, hb⟩ := leaf_cards (m := m) (i := i) hr hr0
      rw [hb, hc]
      decide
  · intro S hS
    obtain ⟨i, hi, r, hr, rfl⟩ := mem_family.mp hS
    exact family_degree hi hr

end OMA.S_mo_365839

theorem OMA.solution : type_of% @OMA.S_mo_365839.main :=
  OMA.S_mo_365839.counterexample
