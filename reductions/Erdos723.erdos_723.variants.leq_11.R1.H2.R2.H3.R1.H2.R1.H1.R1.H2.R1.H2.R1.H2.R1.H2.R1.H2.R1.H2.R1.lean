import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Pure-kernel 3-hypothesis symmetry reduction of
`Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2`
(`0xfc02187`, `K_{4,4}` pivot leaf).

Uses the full order-16 stabilizer of `pivot = {(0,4), (1,5)}` in `Aut(K_{4,4})`
(`swap 2 3`, `swap 6 7`, `swap 0 1 * swap 4 5`, and transpose `0↔4, 1↔5, 2↔6, 3↔7`)
to collapse all 36 valid `(t_{2,3}, t_{6,7})` size-6 clique matching pairs into 6
canonical orbit representatives grouped into 3 hypotheses `H1`, `H2`, `H3`.
-/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @denstu473

open Finset

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private abbrev Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
private abbrev P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51

private def pt (i j : Fin 8) (h : i < j) : P := .inl (.inl ⟨(i, j), h⟩)

private def S : Finset P :=
  ((univ : Finset Q).filter (fun e =>
    (0xfc02187 : ℕ).testBit (e.1.1.val * (15 - e.1.1.val) / 2 + e.1.2.val - e.1.1.val - 1) = false)).image
    (fun e => (Sum.inl (Sum.inl e) : P))

private def star (a : Fin 8) : Finset P :=
  S.filter (fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false) p = true)

private def C : Finset (Finset P) :=
  S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)

private def row : Fin 8 ⊕ ↥C → Finset P := Sum.elim star Subtype.val

private def gridPt (r c : Fin 4) : P :=
  pt ⟨r.val, by omega⟩ ⟨c.val + 4, by omega⟩ (by simp [Fin.lt_def]; omega)

private def HasRowMatch (F : Finset (Finset (Fin 8 ⊕ ↥C))) (π : Fin 4 → Fin 4) : Prop :=
  ∃ t ∈ F, Sum.inl (2 : Fin 8) ∈ t ∧ Sum.inl (3 : Fin 8) ∈ t ∧
    ∀ j : Fin 4, ∃ c : ↥C, Sum.inr c ∈ t ∧ c.val = {gridPt 0 j, gridPt 1 (π j)}

private def HasColMatch (F : Finset (Finset (Fin 8 ⊕ ↥C))) (π : Fin 4 → Fin 4) : Prop :=
  ∃ t ∈ F, Sum.inl (6 : Fin 8) ∈ t ∧ Sum.inl (7 : Fin 8) ∈ t ∧
    ∀ i : Fin 4, ∃ c : ↥C, Sum.inr c ∈ t ∧ c.val = {gridPt i 0, gridPt (π i) 1}

private def p2031 : Fin 4 → Fin 4 := ![2, 0, 3, 1]
private def p2301 : Fin 4 → Fin 4 := ![2, 3, 0, 1]
private def p2310 : Fin 4 → Fin 4 := ![2, 3, 1, 0]

private def ValidF (b : ↥C) (F : Finset (Finset (Fin 8 ⊕ ↥C))) : Prop :=
  b.val = {pt 0 4 (by decide), pt 1 5 (by decide)} ∧
  let pivot : Fin 8 ⊕ ↥C := .inr b
  (F.filter (fun t => t.card = 6)).card = 12 ∧
  (F.filter (fun t => t.card = 7)).card = 32 ∧
  (F.filter (fun t => t.card = 8)).card = 5 ∧
  (∀ t ∈ F, t.card = 6 ∨ t.card = 7 ∨ (t.card = 8 ∧ pivot ∈ t)) ∧
  (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l) ∧
  (∀ t ∈ F, ∀ u ∈ F, t ≠ u → ∀ l ∈ t, ∀ m ∈ t, l ∈ u → m ∈ u → l = m) ∧
  (∀ a l, Sum.inl a ≠ l → Disjoint (star a) (row l) →
    ∃! t, t ∈ F ∧ Sum.inl a ∈ t ∧ l ∈ t) ∧
  (∀ t ∈ F, t.card = 6 → pivot ∉ t)

/- ### Order-16 stabilizer of `pivot = {(0,4), (1,5)}` in `Aut(K_{4,4})` -/

private def gR23 : Equiv.Perm (Fin 8) := Equiv.swap 2 3
private def gC67 : Equiv.Perm (Fin 8) := Equiv.swap 6 7
private def g01 : Equiv.Perm (Fin 8) := Equiv.swap 0 1 * Equiv.swap 4 5
private def gT : Equiv.Perm (Fin 8) :=
  Equiv.swap 0 4 * Equiv.swap 1 5 * Equiv.swap 2 6 * Equiv.swap 3 7

private def stabElem (k : Fin 16) : Equiv.Perm (Fin 8) :=
  (if k.val % 2 = 1 then gR23 else 1) *
  (if (k.val / 2) % 2 = 1 then gC67 else 1) *
  (if (k.val / 4) % 2 = 1 then g01 else 1) *
  (if (k.val / 8) % 2 = 1 then gT else 1)

private def isGridEdge (i j : Fin 8) : Bool :=
  (i.val < 4 && 4 ≤ j.val) || (j.val < 4 && 4 ≤ i.val)

private def mkQ (i j : Fin 8) (hij : i ≠ j) : Q :=
  if h : i < j then ⟨(i, j), h⟩
  else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩

private lemma mkQ_comm (i j : Fin 8) (hij : i ≠ j) :
    mkQ j i hij.symm = mkQ i j hij := by
  by_cases h : i < j
  · have h2 : ¬ j < i := not_lt_of_gt h
    simp [mkQ, h, h2]
  · have h2 : j < i := lt_of_le_of_ne (not_lt.mp h) hij.symm
    simp [mkQ, h, h2]

private def actQFn (g : Equiv.Perm (Fin 8)) (e : Q) : Q :=
  mkQ (g e.1.1) (g e.1.2) (fun h => ne_of_lt e.2 (g.injective h))

private lemma actQFn_inv (g : Equiv.Perm (Fin 8)) (e : Q) :
    actQFn g⁻¹ (actQFn g e) = e := by
  dsimp [actQFn, mkQ]
  split_ifs with h1 h2 h3
  · ext <;> simp
  · exact (h2 (by simpa using e.2)).elim
  · exact (not_lt_of_gt e.2 (by simpa using h3)).elim
  · ext <;> simp

private def actQ (g : Equiv.Perm (Fin 8)) : Q ≃ Q where
  toFun := actQFn g
  invFun := actQFn g⁻¹
  left_inv := actQFn_inv g
  right_inv := fun e => by simpa using actQFn_inv g⁻¹ e

private def actP (g : Equiv.Perm (Fin 8)) : P ≃ P :=
  Equiv.sumCongr (Equiv.sumCongr (actQ g) (Equiv.refl _)) (Equiv.refl _)

private lemma stab_preserves_bit (k : Fin 16) :
    ∀ e : Q,
      (0xfc02187 : ℕ).testBit ((actQ (stabElem k) e).1.1.val * (15 - (actQ (stabElem k) e).1.1.val) / 2 +
        (actQ (stabElem k) e).1.2.val - (actQ (stabElem k) e).1.1.val - 1) =
      (0xfc02187 : ℕ).testBit (e.1.1.val * (15 - e.1.1.val) / 2 + e.1.2.val - e.1.1.val - 1) := by
  fin_cases k <;> decide

private lemma stab_preserves_S (k : Fin 16) :
    S.map (actP (stabElem k)).toEmbedding = S := by
  ext p
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, S, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, ⟨e, he, rfl⟩, rfl⟩
    refine ⟨actQ (stabElem k) e, ?_, rfl⟩
    rw [stab_preserves_bit k e]
    exact he
  · rintro ⟨e, he, rfl⟩
    refine ⟨Sum.inl (Sum.inl ((actQ (stabElem k)).symm e)),
      ⟨(actQ (stabElem k)).symm e, ?_, rfl⟩, ?_⟩
    · have h := stab_preserves_bit k ((actQ (stabElem k)).symm e)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm.trans he
    · simp [actP]

private lemma stab_star_mem (k : Fin 16) (a : Fin 8) (e : Q) :
    (stabElem k a = (actQ (stabElem k) e).1.1 ∨ stabElem k a = (actQ (stabElem k) e).1.2) ↔
    (a = e.1.1 ∨ a = e.1.2) := by
  dsimp [actQ, actQFn, mkQ]
  split_ifs
  · constructor
    · rintro (h | h)
      · exact Or.inl ((stabElem k).injective h)
      · exact Or.inr ((stabElem k).injective h)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
  · constructor
    · rintro (h | h)
      · exact Or.inr ((stabElem k).injective h)
      · exact Or.inl ((stabElem k).injective h)
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl rfl

private lemma stab_maps_star (k : Fin 16) (a : Fin 8) :
    (star a).map (actP (stabElem k)).toEmbedding = star (stabElem k a) := by
  ext p
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, star, Finset.mem_filter]
  constructor
  · rintro ⟨q, ⟨hqS, hqa⟩, rfl⟩
    have hpS : actP (stabElem k) q ∈ S := by
      rw [← stab_preserves_S k]
      exact Finset.mem_map.mpr ⟨q, hqS, rfl⟩
    refine ⟨hpS, ?_⟩
    rcases Finset.mem_image.mp hqS with ⟨e, _, rfl⟩
    simpa [actP, stab_star_mem k a e] using hqa
  · rintro ⟨hpS, hpa⟩
    have hqS : (actP (stabElem k)).symm p ∈ S := by
      have hpS' : p ∈ S.map (actP (stabElem k)).toEmbedding := by
        rw [stab_preserves_S k]; exact hpS
      rcases Finset.mem_map.mp hpS' with ⟨q, hqS, rfl⟩
      simpa using hqS
    refine ⟨(actP (stabElem k)).symm p, ⟨hqS, ?_⟩, Equiv.apply_symm_apply _ _⟩
    rcases Finset.mem_image.mp hqS with ⟨e, _, heq⟩
    have hp_eq : p = Sum.inl (Sum.inl (actQ (stabElem k) e)) := by
      rw [← Equiv.apply_symm_apply (actP (stabElem k)) p, ← heq]
      rfl
    rw [hp_eq] at hpa
    rw [← heq]
    simpa [actP, stab_star_mem k a e] using hpa

private lemma stab_preserves_C (k : Fin 16) (s : Finset P) :
    s ∈ C ↔ s.map (actP (stabElem k)).toEmbedding ∈ C := by
  simp only [C, Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨hsS, hsc⟩, hnot⟩
    refine ⟨⟨?_, by simp [hsc]⟩, ?_⟩
    · intro p hp
      rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩
      rw [← stab_preserves_S k]
      exact Finset.mem_map.mpr ⟨q, hsS hq, rfl⟩
    · rintro ⟨a, ha⟩
      apply hnot
      refine ⟨(stabElem k).symm a, ?_, hsc⟩
      intro q hq
      have h1 : actP (stabElem k) q ∈ star a := ha.1 (Finset.mem_map.mpr ⟨q, hq, rfl⟩)
      have h2 : (star ((stabElem k).symm a)).map (actP (stabElem k)).toEmbedding = star a := by
        simpa using stab_maps_star k ((stabElem k).symm a)
      rw [← h2] at h1
      rcases Finset.mem_map.mp h1 with ⟨q', hq', hqq'⟩
      have := (actP (stabElem k)).injective hqq'
      rwa [← this]
  · rintro ⟨⟨hsS, hsc⟩, hnot⟩
    have hsc' : s.card = 2 := by simpa using hsc
    refine ⟨⟨?_, hsc'⟩, ?_⟩
    · intro q hq
      have h1 : actP (stabElem k) q ∈ S := hsS (Finset.mem_map.mpr ⟨q, hq, rfl⟩)
      rw [← stab_preserves_S k] at h1
      rcases Finset.mem_map.mp h1 with ⟨q', hq', hqq'⟩
      have := (actP (stabElem k)).injective hqq'
      rwa [← this]
    · rintro ⟨a, ha⟩
      apply hnot
      refine ⟨stabElem k a, ?_, hsc⟩
      rw [← stab_maps_star k a]
      intro p hp
      rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact Finset.mem_map.mpr ⟨q, ha.1 hq, rfl⟩

private def actC (k : Fin 16) : ↥C ≃ ↥C where
  toFun c := ⟨c.val.map (actP (stabElem k)).toEmbedding, (stab_preserves_C k c.val).mp c.2⟩
  invFun c := ⟨c.val.map (actP (stabElem k)).symm.toEmbedding, by
    rw [stab_preserves_C k]
    have : (c.val.map (actP (stabElem k)).symm.toEmbedding).map (actP (stabElem k)).toEmbedding = c.val := by
      ext p; simp
    rw [this]; exact c.2⟩
  left_inv c := by ext p; simp
  right_inv c := by ext p; simp

private def actLine (k : Fin 16) : (Fin 8 ⊕ ↥C) ≃ (Fin 8 ⊕ ↥C) :=
  Equiv.sumCongr (stabElem k) (actC k)

private lemma actLine_row (k : Fin 16) (l : Fin 8 ⊕ ↥C) :
    row (actLine k l) = (row l).map (actP (stabElem k)).toEmbedding := by
  cases l with
  | inl a => exact (stab_maps_star k a).symm
  | inr c => rfl

private lemma stab_fixes_pivot (k : Fin 16) :
    ({pt 0 4 (by decide), pt 1 5 (by decide)} : Finset P).map (actP (stabElem k)).toEmbedding =
    {pt 0 4 (by decide), pt 1 5 (by decide)} := by
  fin_cases k <;> decide

private def actF (k : Fin 16) (F : Finset (Finset (Fin 8 ⊕ ↥C))) :
    Finset (Finset (Fin 8 ⊕ ↥C)) :=
  F.map (Finset.mapEmbedding (actLine k).toEmbedding).toEmbedding

private lemma actF_valid (k : Fin 16) (b : ↥C) (F : Finset (Finset (Fin 8 ⊕ ↥C)))
    (hV : ValidF b F) : ValidF b (actF k F) := by
  rcases hV with ⟨hb, h6, h7, h8, hcards, hcov, hinter, huniq, hnopiv⟩
  have hactb : actC k b = b := by
    apply Subtype.ext
    dsimp [actC]
    rw [hb, stab_fixes_pivot k]
  have hactpiv : actLine k (.inr b) = .inr b := by
    simp [actLine, hactb]
  have hmap_card : ∀ t : Finset (Fin 8 ⊕ ↥C),
      (t.map (actLine k).toEmbedding).card = t.card := fun t => Finset.card_map _
  have hfilt_card : ∀ n, ((actF k F).filter (fun t => t.card = n)).card =
      (F.filter (fun t => t.card = n)).card := by
    intro n
    have : (actF k F).filter (fun t => t.card = n) =
        (F.filter (fun t => t.card = n)).map (Finset.mapEmbedding (actLine k).toEmbedding).toEmbedding := by
      ext t
      simp only [actF, Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hc⟩
        exact ⟨u, ⟨hu, by simpa [hmap_card] using hc⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hc⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, by simpa [hmap_card] using hc⟩
    rw [this, Finset.card_map]
  refine ⟨hb, by rw [hfilt_card 6, h6], by rw [hfilt_card 7, h7], by rw [hfilt_card 8, h8],
    ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_map.mp ht with ⟨u, hu, rfl⟩
    have hu_eq : (Finset.mapEmbedding (actLine k).toEmbedding).toEmbedding u =
        u.map (actLine k).toEmbedding := rfl
    rw [hu_eq, hmap_card]
    rcases hcards u hu with h | h | ⟨h, hp⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨h, ?_⟩)
      rw [← hactpiv]
      exact Finset.mem_map.mpr ⟨.inr b, hp, rfl⟩
  · intro t ht s hs
    rcases Finset.mem_map.mp ht with ⟨u, hu, rfl⟩
    have hs' : (actP (stabElem k)).symm s ∈ S := by
      have : s ∈ S.map (actP (stabElem k)).toEmbedding := by rw [stab_preserves_S k]; exact hs
      rcases Finset.mem_map.mp this with ⟨q, hq, rfl⟩
      simpa using hq
    rcases hcov u hu _ hs' with ⟨l0, ⟨hl0u, hl0s⟩, hl0uniq⟩
    refine ⟨actLine k l0, ⟨Finset.mem_map.mpr ⟨l0, hl0u, rfl⟩, ?_⟩, ?_⟩
    · rw [actLine_row]
      exact Finset.mem_map.mpr ⟨(actP (stabElem k)).symm s, hl0s, Equiv.apply_symm_apply _ _⟩
    · rintro l ⟨hl, hls⟩
      rcases Finset.mem_map.mp hl with ⟨l', hl'u, rfl⟩
      rw [Equiv.toEmbedding_apply, actLine_row] at hls
      rcases Finset.mem_map.mp hls with ⟨s', hs'l, hs'eq⟩
      have hs'eq' : s' = (actP (stabElem k)).symm s := by
        rw [← hs'eq]; exact (Equiv.symm_apply_apply _ _).symm
      rw [hs'eq'] at hs'l
      exact congrArg (actLine k) (hl0uniq l' ⟨hl'u, hs'l⟩)
  · intro t ht u hu htu l hlt m hmt hlu hmu
    rcases Finset.mem_map.mp ht with ⟨t', ht', rfl⟩
    rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
    have hne : t' ≠ u' := fun h => htu (by rw [h])
    rcases Finset.mem_map.mp hlt with ⟨l', hl't, rfl⟩
    rcases Finset.mem_map.mp hmt with ⟨m', hm't, rfl⟩
    rcases Finset.mem_map.mp hlu with ⟨l'', hl''u, hl''eq⟩
    rcases Finset.mem_map.mp hmu with ⟨m'', hm''u, hm''eq⟩
    have hl'u : l' ∈ u' := by
      have := (actLine k).injective hl''eq; rwa [← this]
    have hm'u : m' ∈ u' := by
      have := (actLine k).injective hm''eq; rwa [← this]
    exact congrArg (actLine k) (hinter t' ht' u' hu' hne l' hl't m' hm't hl'u hm'u)
  · intro a l hne hdisj
    let a' := (stabElem k).symm a
    let l' := (actLine k).symm l
    have hne' : Sum.inl a' ≠ l' := by
      intro h
      apply hne
      have := congrArg (actLine k) h
      simpa [a', l', actLine] using this
    have hdisj' : Disjoint (star a') (row l') := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 : actP (stabElem k) p ∈ star a := by
        have := stab_maps_star k a'
        simp only [a', Equiv.apply_symm_apply] at this
        rw [← this]
        exact Finset.mem_map.mpr ⟨p, hp1, rfl⟩
      have h2 : actP (stabElem k) p ∈ row l := by
        have := actLine_row k l'
        simp only [l', Equiv.apply_symm_apply] at this
        rw [this]
        exact Finset.mem_map.mpr ⟨p, hp2, rfl⟩
      exact Finset.disjoint_left.mp hdisj h1 h2
    rcases huniq a' l' hne' hdisj' with ⟨t0, ⟨ht0F, ha't0, hl't0⟩, ht0uniq⟩
    refine ⟨t0.map (actLine k).toEmbedding, ⟨Finset.mem_map.mpr ⟨t0, ht0F, rfl⟩, ?_, ?_⟩, ?_⟩
    · have : Sum.inl a = actLine k (Sum.inl a') := by simp [a', actLine]
      rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl a', ha't0, rfl⟩
    · have : l = actLine k l' := by simp [l']
      rw [this]; exact Finset.mem_map.mpr ⟨l', hl't0, rfl⟩
    · rintro t ⟨htF, hat, hlt⟩
      rcases Finset.mem_map.mp htF with ⟨u, huF, rfl⟩
      have ha'u : Sum.inl a' ∈ u := by
        rcases Finset.mem_map.mp hat with ⟨x, hxu, hx⟩
        have : x = Sum.inl a' := (actLine k).injective (by simpa [a', actLine] using hx)
        rwa [← this]
      have hl'u : l' ∈ u := by
        rcases Finset.mem_map.mp hlt with ⟨x, hxu, hx⟩
        have : x = l' := (actLine k).injective (by simpa [l'] using hx)
        rwa [← this]
      rw [ht0uniq u ⟨huF, ha'u, hl'u⟩]
      rfl
  · intro t ht hc hpiv
    rcases Finset.mem_map.mp ht with ⟨u, hu, rfl⟩
    have hu_eq : (Finset.mapEmbedding (actLine k).toEmbedding).toEmbedding u =
        u.map (actLine k).toEmbedding := rfl
    rw [hu_eq, hmap_card] at hc
    rw [hu_eq] at hpiv
    rcases Finset.mem_map.mp hpiv with ⟨x, hxu, hx⟩
    have hx' : x = .inr b := (actLine k).injective (by simpa [hactpiv] using hx)
    exact hnopiv u hu hc (hx' ▸ hxu)

/- ### Extracting the two forced derangements `(πR, πC)` -/

private lemma gridPt_mem_S (r c : Fin 4) : gridPt r c ∈ S := by
  fin_cases r <;> fin_cases c <;> decide

private lemma gridPt_mem_star_row (r c : Fin 4) (a : Fin 4) :
    gridPt r c ∈ star ⟨a.val, by omega⟩ ↔ r = a := by
  fin_cases r <;> fin_cases c <;> fin_cases a <;> decide

private lemma gridPt_mem_star_col (r c : Fin 4) (a : Fin 4) :
    gridPt r c ∈ star ⟨a.val + 4, by omega⟩ ↔ c = a := by
  fin_cases r <;> fin_cases c <;> fin_cases a <;> decide

private lemma gridPt_inj {r1 c1 r2 c2 : Fin 4} (h : gridPt r1 c1 = gridPt r2 c2) :
    r1 = r2 ∧ c1 = c2 := by
  fin_cases r1 <;> fin_cases c1 <;> fin_cases r2 <;> fin_cases c2 <;> simp_all [gridPt, pt]

private lemma mem_S_exists_gridPt (p : P) (hp : p ∈ S) :
    ∃ r c : Fin 4, p = gridPt r c := by
  have hS : S = (univ : Finset (Fin 4 × Fin 4)).image (fun rc => gridPt rc.1 rc.2) := by decide
  rw [hS] at hp
  rcases Finset.mem_image.mp hp with ⟨⟨r, c⟩, _, rfl⟩
  exact ⟨r, c, rfl⟩

private lemma chord_disjoint_coords (c : ↥C) (r1 c1 r2 c2 : Fin 4)
    (h1 : gridPt r1 c1 ∈ c.val) (h2 : gridPt r2 c2 ∈ c.val) (hne : gridPt r1 c1 ≠ gridPt r2 c2) :
    r1 ≠ r2 ∧ c1 ≠ c2 := by
  have hC := c.2
  simp only [C, Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_biUnion, Finset.mem_univ,
    true_and] at hC
  have hpair : c.val = {gridPt r1 c1, gridPt r2 c2} := by
    have hsub : {gridPt r1 c1, gridPt r2 c2} ⊆ c.val := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hc2 : ({gridPt r1 c1, gridPt r2 c2} : Finset P).card = 2 :=
      Finset.card_pair hne
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  constructor
  · intro hr
    subst hr
    apply hC.2
    refine ⟨⟨r1.val, by omega⟩, ?_, hC.1.2⟩
    rw [hpair]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (gridPt_mem_star_row r1 c1 r1).mpr rfl
    · exact (gridPt_mem_star_row r1 c2 r1).mpr rfl
  · intro hc
    subst hc
    apply hC.2
    refine ⟨⟨c1.val + 4, by omega⟩, ?_, hC.1.2⟩
    rw [hpair]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (gridPt_mem_star_col r1 c1 c1).mpr rfl
    · exact (gridPt_mem_star_col r2 c1 c1).mpr rfl

private lemma star_card_4 (a : Fin 8) : (star a).card = 4 := by
  fin_cases a <;> decide

private lemma row_card (l : Fin 8 ⊕ ↥C) : (row l).card = if l.isLeft then 4 else 2 := by
  cases l with
  | inl a => simp [row, star_card_4]
  | inr c =>
    have hC := c.2
    simp only [C, Finset.mem_sdiff, Finset.mem_powersetCard] at hC
    simp [row, hC.1.2]

private lemma row_subset_S (l : Fin 8 ⊕ ↥C) : row l ⊆ S := by
  cases l with
  | inl a => exact Finset.filter_subset _ _
  | inr c =>
    have hC := c.2
    simp only [C, Finset.mem_sdiff, Finset.mem_powersetCard] at hC
    exact hC.1.1

private lemma clique_size6_of_two_stars (b : ↥C) (F : Finset (Finset (Fin 8 ⊕ ↥C)))
    (hV : ValidF b F) (t : Finset (Fin 8 ⊕ ↥C)) (ht : t ∈ F)
    (a1 a2 : Fin 8) (hne : a1 ≠ a2) (h1 : Sum.inl a1 ∈ t) (h2 : Sum.inl a2 ∈ t) :
    t.card = 6 ∧ ∀ a : Fin 8, Sum.inl a ∈ t → a = a1 ∨ a = a2 := by
  classical
  rcases hV with ⟨_, _, _, _, hcards, hcov, _, _, _⟩
  have hsum : ∑ l ∈ t, (row l).card = 16 := by
    have hpart : S = t.biUnion row := by
      ext s
      simp only [Finset.mem_biUnion]
      constructor
      · intro hs
        rcases hcov t ht s hs with ⟨l, ⟨hlt, hsl⟩, _⟩
        exact ⟨l, hlt, hsl⟩
      · rintro ⟨l, _, hsl⟩
        exact row_subset_S l hsl
    have hdisj : (t : Set (Fin 8 ⊕ ↥C)).PairwiseDisjoint row := by
      intro l1 hl1 l2 hl2 hne'
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      rcases hcov t ht s (row_subset_S l1 hs1) with ⟨l0, _, huniq⟩
      exact hne' ((huniq l1 ⟨hl1, hs1⟩).trans (huniq l2 ⟨hl2, hs2⟩).symm)
    have hS16 : S.card = 16 := by decide
    rw [← Finset.card_biUnion hdisj, ← hpart, hS16]
  let L := t.filter (fun l => l.isLeft)
  let R := t.filter (fun l => !l.isLeft)
  have hLR_card : L.card + R.card = t.card := by
    have hU : L ∪ R = t := by
      ext l
      simp only [L, R, Finset.mem_union, Finset.mem_filter]
      cases hl : l.isLeft <;> simp
    have hD : Disjoint L R := by
      rw [Finset.disjoint_left]; intro l h1 h2
      simp only [L, R, Finset.mem_filter] at h1 h2; simp [h1.2] at h2
    rw [← Finset.card_union_of_disjoint hD, hU]
  have hLR_sum : 4 * L.card + 2 * R.card = 16 := by
    have hU : L ∪ R = t := by
      ext l
      simp only [L, R, Finset.mem_union, Finset.mem_filter]
      cases hl : l.isLeft <;> simp
    have hD : Disjoint L R := by
      rw [Finset.disjoint_left]; intro l h1 h2
      simp only [L, R, Finset.mem_filter] at h1 h2; simp [h1.2] at h2
    rw [← hU, Finset.sum_union hD] at hsum
    have hL : ∑ l ∈ L, (row l).card = 4 * L.card := by
      calc ∑ l ∈ L, (row l).card = ∑ _l ∈ L, 4 := by
            refine Finset.sum_congr rfl ?_
            intro l hl; rw [row_card, (Finset.mem_filter.mp hl).2]; rfl
        _ = L.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 4 * L.card := mul_comm _ _
    have hR : ∑ l ∈ R, (row l).card = 2 * R.card := by
      calc ∑ l ∈ R, (row l).card = ∑ _l ∈ R, 2 := by
            refine Finset.sum_congr rfl ?_
            intro l hl
            have hf : l.isLeft = false := by simpa using (Finset.mem_filter.mp hl).2
            rw [row_card, hf]; rfl
        _ = R.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * R.card := mul_comm _ _
    rw [hL, hR] at hsum
    exact hsum
  have hL_ge : 2 ≤ L.card := by
    have hsub : ({Sum.inl a1, Sum.inl a2} : Finset (Fin 8 ⊕ ↥C)) ⊆ L := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [L, h1, h2]
    have hc2 : ({Sum.inl a1, Sum.inl a2} : Finset (Fin 8 ⊕ ↥C)).card = 2 :=
      Finset.card_pair (by intro h; exact hne (Sum.inl.inj h))
    have := Finset.card_le_card hsub
    omega
  have ht_ge : 6 ≤ t.card := by
    rcases hcards t ht with h | h | ⟨h, _⟩ <;> omega
  have hL_eq : L.card = 2 := by omega
  have ht_eq : t.card = 6 := by omega
  refine ⟨ht_eq, ?_⟩
  have hL_pair : L = {Sum.inl a1, Sum.inl a2} := by
    have hsub : ({Sum.inl a1, Sum.inl a2} : Finset (Fin 8 ⊕ ↥C)) ⊆ L := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [L, h1, h2]
    have hc2 : ({Sum.inl a1, Sum.inl a2} : Finset (Fin 8 ⊕ ↥C)).card = 2 :=
      Finset.card_pair (by intro h; exact hne (Sum.inl.inj h))
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  intro a ha
  have : Sum.inl a ∈ L := Finset.mem_filter.mpr ⟨ha, rfl⟩
  rw [hL_pair] at this
  simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq] at this
  exact this

private lemma exists_row_derangement (b : ↥C) (F : Finset (Finset (Fin 8 ⊕ ↥C)))
    (hV : ValidF b F) :
    ∃ π : Fin 4 → Fin 4, Function.Bijective π ∧ (∀ j, π j ≠ j) ∧ π 0 ≠ 1 ∧ HasRowMatch F π := by
  have hdisj23 : Disjoint (star 2) (star 3) := by decide
  rcases hV.2.2.2.2.2.2.2.1 2 (Sum.inl 3) (by decide) hdisj23 with ⟨t, ⟨htF, h2t, h3t⟩, _⟩
  have ⟨ht6, hstars⟩ := clique_size6_of_two_stars b F hV t htF 2 3 (by decide) h2t h3t
  have hnopiv : Sum.inr b ∉ t := hV.2.2.2.2.2.2.2.2 t htF ht6
  have hcov := hV.2.2.2.2.2.1 t htF
  have hmatch : ∀ j : Fin 4, ∃ k : Fin 4, k ≠ j ∧
      ∃ c : ↥C, Sum.inr c ∈ t ∧ c.val = {gridPt 0 j, gridPt 1 k} := by
    intro j
    rcases hcov (gridPt 0 j) (gridPt_mem_S 0 j) with ⟨l, ⟨hlt, hsl⟩, _⟩
    cases l with
    | inl a =>
      rcases hstars a hlt with rfl | rfl
      · have := (gridPt_mem_star_row 0 j 2).mp hsl; cases this
      · have := (gridPt_mem_star_row 0 j 3).mp hsl; cases this
    | inr c =>
      have hc2 : c.val.card = 2 := by
        have := c.2; simp only [C, Finset.mem_sdiff, Finset.mem_powersetCard] at this; exact this.1.2
      rcases Finset.card_eq_two.mp hc2 with ⟨p1, p2, hpne, hceq⟩
      have hother : ∃ q ∈ c.val, q ≠ gridPt 0 j := by
        have hmem : gridPt 0 j ∈ ({p1, p2} : Finset P) := hceq ▸ hsl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact ⟨p2, hceq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p2), fun he => hpne (h.symm.trans he.symm)⟩
        · exact ⟨p1, hceq ▸ Finset.mem_insert_self p1 {p2}, fun he => hpne (he.trans h)⟩
      rcases hother with ⟨q, hqc, hqne⟩
      rcases mem_S_exists_gridPt q (row_subset_S (.inr c) hqc) with ⟨r, k, rfl⟩
      have hdisj2 : Disjoint (star 2) c.val := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        rcases hcov s (row_subset_S (.inl 2) hs1) with ⟨l0, _, hu⟩
        have := (hu (.inl 2) ⟨h2t, hs1⟩).trans (hu (.inr c) ⟨hlt, hs2⟩).symm
        cases this
      have hdisj3 : Disjoint (star 3) c.val := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        rcases hcov s (row_subset_S (.inl 3) hs1) with ⟨l0, _, hu⟩
        have := (hu (.inl 3) ⟨h3t, hs1⟩).trans (hu (.inr c) ⟨hlt, hs2⟩).symm
        cases this
      have hrne2 : r ≠ 2 := fun hr => by
        subst hr; exact Finset.disjoint_left.mp hdisj2 ((gridPt_mem_star_row 2 k 2).mpr rfl) hqc
      have hrne3 : r ≠ 3 := fun hr => by
        subst hr; exact Finset.disjoint_left.mp hdisj3 ((gridPt_mem_star_row 3 k 3).mpr rfl) hqc
      have ⟨hrne0, hkne⟩ := chord_disjoint_coords c 0 j r k hsl hqc hqne.symm
      have hr1 : r = 1 := by fin_cases r <;> simp_all
      subst hr1
      have hpair : c.val = {gridPt 0 j, gridPt 1 k} := by
        have hsub : {gridPt 0 j, gridPt 1 k} ⊆ c.val := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hqne.symm, hc2])).symm
      exact ⟨k, hkne.symm, c, hlt, hpair⟩
  choose π hπne hC hCt hCeq using hmatch
  have hinj : Function.Injective π := by
    intro j1 j2 heq
    by_contra hne
    have h1 := hCeq j1
    have h2 := hCeq j2
    have hmem1 : gridPt 1 (π j1) ∈ (hC j1).val := by rw [h1]; simp
    have hmem2 : gridPt 1 (π j1) ∈ (hC j2).val := by rw [h2, heq]; simp
    rcases hcov (gridPt 1 (π j1)) (gridPt_mem_S 1 (π j1)) with ⟨l0, _, hu⟩
    have hceq : hC j1 = hC j2 := Sum.inr.inj ((hu (.inr (hC j1)) ⟨hCt j1, hmem1⟩).trans
      (hu (.inr (hC j2)) ⟨hCt j2, hmem2⟩).symm)
    have hmem0 : gridPt 0 j1 ∈ ({gridPt 0 j2, gridPt 1 (π j2)} : Finset P) := by
      rw [← h2, ← hceq, h1]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem0
    rcases hmem0 with h | h
    · exact hne (gridPt_inj h).2
    · exact absurd (gridPt_inj h).1 (by decide)
  have hbij : Function.Bijective π := ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hπ0 : π 0 ≠ 1 := by
    intro h01
    have heq : (hC 0).val = b.val := by
      rw [hCeq 0, h01, hV.1]; rfl
    have hcb : hC 0 = b := Subtype.ext heq
    exact hnopiv (hcb ▸ hCt 0)
  exact ⟨π, hbij, hπne, hπ0, ⟨t, htF, h2t, h3t, fun j => ⟨hC j, hCt j, hCeq j⟩⟩⟩

private lemma exists_col_derangement (b : ↥C) (F : Finset (Finset (Fin 8 ⊕ ↥C)))
    (hV : ValidF b F) :
    ∃ π : Fin 4 → Fin 4, Function.Bijective π ∧ (∀ i, π i ≠ i) ∧ π 0 ≠ 1 ∧ HasColMatch F π := by
  have hV' := actF_valid 8 b F hV
  rcases exists_row_derangement b (actF 8 F) hV' with ⟨π, hbij, hne, h01, ⟨t, ht, h2t, h3t, hc⟩⟩
  rcases Finset.mem_map.mp ht with ⟨u, huF, rfl⟩
  have hT2 : stabElem 8 6 = 2 := by decide
  have hT3 : stabElem 8 7 = 3 := by decide
  have hTgrid : ∀ r c : Fin 4, actP (stabElem 8) (gridPt r c) = gridPt c r := by
    intro r c; fin_cases r <;> fin_cases c <;> decide
  have h6u : Sum.inl 6 ∈ u := by
    rcases Finset.mem_map.mp h2t with ⟨x, hxu, hx⟩
    have : x = Sum.inl 6 := (actLine 8).injective (by simpa [actLine, hT2] using hx)
    rwa [← this]
  have h7u : Sum.inl 7 ∈ u := by
    rcases Finset.mem_map.mp h3t with ⟨x, hxu, hx⟩
    have : x = Sum.inl 7 := (actLine 8).injective (by simpa [actLine, hT3] using hx)
    rwa [← this]
  refine ⟨π, hbij, hne, h01, ⟨u, huF, h6u, h7u, ?_⟩⟩
  intro i
  rcases hc i with ⟨c, hct, hceq⟩
  rcases Finset.mem_map.mp hct with ⟨x, hxu, hx⟩
  cases x with
  | inl a => simp [actLine] at hx
  | inr c0 =>
    have hc0 : actC 8 c0 = c := Sum.inr.inj (α := Fin 8) (by simpa [actLine] using hx)
    refine ⟨c0, hxu, ?_⟩
    have hmap : c0.val.map (actP (stabElem 8)).toEmbedding = {gridPt 0 i, gridPt 1 (π i)} := by
      have := congrArg Subtype.val hc0
      simpa [actC, hceq] using this
    have htarget : ({gridPt i 0, gridPt (π i) 1} : Finset P).map (actP (stabElem 8)).toEmbedding =
        {gridPt 0 i, gridPt 1 (π i)} := by
      simp [hTgrid]
    have := hmap.trans htarget.symm
    ext p
    have hiff := Finset.ext_iff.mp this (actP (stabElem 8) p)
    simpa [Finset.mem_map] using hiff

/- ### Orbit reduction via `decide` on the 36 derangement pairs -/

private def allowedList : List (Fin 4 → Fin 4) :=
  [![2, 0, 3, 1], ![2, 3, 0, 1], ![2, 3, 1, 0], ![3, 0, 1, 2], ![3, 2, 0, 1], ![3, 2, 1, 0]]

private lemma derang_mem_allowed (π : Fin 4 → Fin 4)
    (hbij : Function.Bijective π) (hne : ∀ i, π i ≠ i) (h01 : π 0 ≠ 1) :
    π ∈ allowedList := by
  have h0 : π 0 = 2 ∨ π 0 = 3 := by
    have := hne 0; generalize hv : π 0 = v at this h01 ⊢; fin_cases v <;> simp_all
  have h1 : π 1 = 0 ∨ π 1 = 2 ∨ π 1 = 3 := by
    have := hne 1; generalize hv : π 1 = v at this ⊢; fin_cases v <;> simp_all
  have h2 : π 2 = 0 ∨ π 2 = 1 ∨ π 2 = 3 := by
    have := hne 2; generalize hv : π 2 = v at this ⊢; fin_cases v <;> simp_all
  have h3 : π 3 = 0 ∨ π 3 = 1 ∨ π 3 = 2 := by
    have := hne 3; generalize hv : π 3 = v at this ⊢; fin_cases v <;> simp_all
  have hne01 : π 0 ≠ π 1 := fun h => by have := hbij.1 h; cases this
  have hne02 : π 0 ≠ π 2 := fun h => by have := hbij.1 h; cases this
  have hne03 : π 0 ≠ π 3 := fun h => by have := hbij.1 h; cases this
  have hne12 : π 1 ≠ π 2 := fun h => by have := hbij.1 h; cases this
  have hne13 : π 1 ≠ π 3 := fun h => by have := hbij.1 h; cases this
  have hne23 : π 2 ≠ π 3 := fun h => by have := hbij.1 h; cases this
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
  all_goals
    first
    | (exfalso; simp_all; done)
    | (have hπ : π = ![π 0, π 1, π 2, π 3] := funext fun x => by fin_cases x <;> rfl
       rw [hπ, h0, h1, h2, h3]; decide)

private lemma act_rowMatch_c67 (F : Finset (Finset (Fin 8 ⊕ ↥C))) (π : Fin 4 → Fin 4)
    (h : HasRowMatch F π) :
    HasRowMatch (actF 2 F) (fun j => Equiv.swap (2 : Fin 4) 3 (π (Equiv.swap (2 : Fin 4) 3 j))) := by
  rcases h with ⟨t, htF, h2t, h3t, hc⟩
  have hg2 : stabElem 2 2 = 2 := by decide
  have hg3 : stabElem 2 3 = 3 := by decide
  have hgrid : ∀ r c : Fin 4, actP (stabElem 2) (gridPt r c) = gridPt r (Equiv.swap 2 3 c) := by
    intro r c; fin_cases r <;> fin_cases c <;> decide
  refine ⟨t.map (actLine 2).toEmbedding, Finset.mem_map.mpr ⟨t, htF, rfl⟩, ?_, ?_, ?_⟩
  · have : Sum.inl 2 = actLine 2 (Sum.inl 2) := by simp [actLine, hg2]
    rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl 2, h2t, rfl⟩
  · have : Sum.inl 3 = actLine 2 (Sum.inl 3) := by simp [actLine, hg3]
    rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl 3, h3t, rfl⟩
  · intro j
    rcases hc (Equiv.swap 2 3 j) with ⟨c, hct, hceq⟩
    refine ⟨actC 2 c, Finset.mem_map.mpr ⟨.inr c, hct, rfl⟩, ?_⟩
    dsimp [actC]
    rw [hceq]
    simp [hgrid]

private lemma act_colMatch_c67 (F : Finset (Finset (Fin 8 ⊕ ↥C))) (π : Fin 4 → Fin 4)
    (h : HasColMatch F π) : HasColMatch (actF 2 F) π := by
  rcases h with ⟨t, htF, h6t, h7t, hc⟩
  have hg6 : stabElem 2 6 = 7 := by decide
  have hg7 : stabElem 2 7 = 6 := by decide
  have hgrid0 : ∀ r : Fin 4, actP (stabElem 2) (gridPt r 0) = gridPt r 0 := by
    intro r; fin_cases r <;> decide
  have hgrid1 : ∀ r : Fin 4, actP (stabElem 2) (gridPt r 1) = gridPt r 1 := by
    intro r; fin_cases r <;> decide
  refine ⟨t.map (actLine 2).toEmbedding, Finset.mem_map.mpr ⟨t, htF, rfl⟩, ?_, ?_, ?_⟩
  · have : Sum.inl 6 = actLine 2 (Sum.inl 7) := by simp [actLine, hg7]
    rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl 7, h7t, rfl⟩
  · have : Sum.inl 7 = actLine 2 (Sum.inl 6) := by simp [actLine, hg6]
    rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl 6, h6t, rfl⟩
  · intro i
    rcases hc i with ⟨c, hct, hceq⟩
    refine ⟨actC 2 c, Finset.mem_map.mpr ⟨.inr c, hct, rfl⟩, ?_⟩
    dsimp [actC]
    rw [hceq]
    simp [hgrid0, hgrid1]

private lemma act_rowMatch_r23 (F : Finset (Finset (Fin 8 ⊕ ↥C))) (π : Fin 4 → Fin 4)
    (h : HasRowMatch F π) : HasRowMatch (actF 1 F) π := by
  rcases h with ⟨t, htF, h2t, h3t, hc⟩
  have hg2 : stabElem 1 2 = 3 := by decide
  have hg3 : stabElem 1 3 = 2 := by decide
  have hgrid0 : ∀ c : Fin 4, actP (stabElem 1) (gridPt 0 c) = gridPt 0 c := by
    intro c; fin_cases c <;> decide
  have hgrid1 : ∀ c : Fin 4, actP (stabElem 1) (gridPt 1 c) = gridPt 1 c := by
    intro c; fin_cases c <;> decide
  refine ⟨t.map (actLine 1).toEmbedding, Finset.mem_map.mpr ⟨t, htF, rfl⟩, ?_, ?_, ?_⟩
  · have : Sum.inl 2 = actLine 1 (Sum.inl 3) := by simp [actLine, hg3]
    rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl 3, h3t, rfl⟩
  · have : Sum.inl 3 = actLine 1 (Sum.inl 2) := by simp [actLine, hg2]
    rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl 2, h2t, rfl⟩
  · intro j
    rcases hc j with ⟨c, hct, hceq⟩
    refine ⟨actC 1 c, Finset.mem_map.mpr ⟨.inr c, hct, rfl⟩, ?_⟩
    dsimp [actC]
    rw [hceq]
    simp [hgrid0, hgrid1]

private lemma act_colMatch_r23 (F : Finset (Finset (Fin 8 ⊕ ↥C))) (π : Fin 4 → Fin 4)
    (h : HasColMatch F π) :
    HasColMatch (actF 1 F) (fun i => Equiv.swap (2 : Fin 4) 3 (π (Equiv.swap (2 : Fin 4) 3 i))) := by
  rcases h with ⟨t, htF, h6t, h7t, hc⟩
  have hg6 : stabElem 1 6 = 6 := by decide
  have hg7 : stabElem 1 7 = 7 := by decide
  have hgrid : ∀ r c : Fin 4, actP (stabElem 1) (gridPt r c) = gridPt (Equiv.swap 2 3 r) c := by
    intro r c; fin_cases r <;> fin_cases c <;> decide
  refine ⟨t.map (actLine 1).toEmbedding, Finset.mem_map.mpr ⟨t, htF, rfl⟩, ?_, ?_, ?_⟩
  · have : Sum.inl 6 = actLine 1 (Sum.inl 6) := by simp [actLine, hg6]
    rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl 6, h6t, rfl⟩
  · have : Sum.inl 7 = actLine 1 (Sum.inl 7) := by simp [actLine, hg7]
    rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl 7, h7t, rfl⟩
  · intro i
    rcases hc (Equiv.swap 2 3 i) with ⟨c, hct, hceq⟩
    refine ⟨actC 1 c, Finset.mem_map.mpr ⟨.inr c, hct, rfl⟩, ?_⟩
    dsimp [actC]
    rw [hceq]
    simp [hgrid]

private lemma act_rowMatch_T (F : Finset (Finset (Fin 8 ⊕ ↥C))) (π : Fin 4 → Fin 4)
    (h : HasColMatch F π) : HasRowMatch (actF 8 F) π := by
  rcases h with ⟨t, htF, h6t, h7t, hc⟩
  have hg6 : stabElem 8 6 = 2 := by decide
  have hg7 : stabElem 8 7 = 3 := by decide
  have hgrid : ∀ r c : Fin 4, actP (stabElem 8) (gridPt r c) = gridPt c r := by
    intro r c; fin_cases r <;> fin_cases c <;> decide
  refine ⟨t.map (actLine 8).toEmbedding, Finset.mem_map.mpr ⟨t, htF, rfl⟩, ?_, ?_, ?_⟩
  · have : Sum.inl 2 = actLine 8 (Sum.inl 6) := by simp [actLine, hg6]
    rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl 6, h6t, rfl⟩
  · have : Sum.inl 3 = actLine 8 (Sum.inl 7) := by simp [actLine, hg7]
    rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl 7, h7t, rfl⟩
  · intro j
    rcases hc j with ⟨c, hct, hceq⟩
    refine ⟨actC 8 c, Finset.mem_map.mpr ⟨.inr c, hct, rfl⟩, ?_⟩
    dsimp [actC]
    rw [hceq]
    simp [hgrid]

private lemma act_colMatch_T (F : Finset (Finset (Fin 8 ⊕ ↥C))) (π : Fin 4 → Fin 4)
    (h : HasRowMatch F π) : HasColMatch (actF 8 F) π := by
  rcases h with ⟨t, htF, h2t, h3t, hc⟩
  have hg2 : stabElem 8 2 = 6 := by decide
  have hg3 : stabElem 8 3 = 7 := by decide
  have hgrid : ∀ r c : Fin 4, actP (stabElem 8) (gridPt r c) = gridPt c r := by
    intro r c; fin_cases r <;> fin_cases c <;> decide
  refine ⟨t.map (actLine 8).toEmbedding, Finset.mem_map.mpr ⟨t, htF, rfl⟩, ?_, ?_, ?_⟩
  · have : Sum.inl 6 = actLine 8 (Sum.inl 2) := by simp [actLine, hg2]
    rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl 2, h2t, rfl⟩
  · have : Sum.inl 7 = actLine 8 (Sum.inl 3) := by simp [actLine, hg3]
    rw [this]; exact Finset.mem_map.mpr ⟨Sum.inl 3, h3t, rfl⟩
  · intro i
    rcases hc i with ⟨c, hct, hceq⟩
    refine ⟨actC 8 c, Finset.mem_map.mpr ⟨.inr c, hct, rfl⟩, ?_⟩
    dsimp [actC]
    rw [hceq]
    simp [hgrid]

private lemma conj23_eq (π₁ π₂ : Fin 4 → Fin 4)
    (h : ∀ j : Fin 4, Equiv.swap (2 : Fin 4) 3 (π₁ (Equiv.swap (2 : Fin 4) 3 j)) = π₂ j) :
    (fun j => Equiv.swap (2 : Fin 4) 3 (π₁ (Equiv.swap (2 : Fin 4) 3 j))) = π₂ :=
  funext h

def H1 : Prop :=
  ¬ ∃ (b : ↥C) (F : Finset (Finset (Fin 8 ⊕ ↥C))), ValidF b F ∧
    HasRowMatch F p2031 ∧ (HasColMatch F p2031 ∨ HasColMatch F p2301 ∨ HasColMatch F p2310)

def H2 : Prop :=
  ¬ ∃ (b : ↥C) (F : Finset (Finset (Fin 8 ⊕ ↥C))), ValidF b F ∧
    HasRowMatch F p2301 ∧ (HasColMatch F p2301 ∨ HasColMatch F p2310)

def H3 : Prop :=
  ¬ ∃ (b : ↥C) (F : Finset (Finset (Fin 8 ⊕ ↥C))), ValidF b F ∧
    HasRowMatch F p2310 ∧ HasColMatch F p2310

theorem main :
    H1 → H2 → H3 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  rintro ⟨b, hb, F, h6, h7, h8, hcards, hcov, hinter, huniq, hnopiv⟩
  have hV : ValidF b F := ⟨hb, h6, h7, h8, hcards, hcov, hinter, huniq, hnopiv⟩
  rcases exists_row_derangement b F hV with ⟨πR, hRbij, hRne, hR01, hRm⟩
  rcases exists_col_derangement b F hV with ⟨πC, hCbij, hCne, hC01, hCm⟩
  have hRmem := derang_mem_allowed πR hRbij hRne hR01
  have hCmem := derang_mem_allowed πC hCbij hCne hC01
  -- First normalize πR into {p2031, p2301, p2310} using gC67 (actF 2), which fixes πC!
  have hNormR : ∃ F1, ValidF b F1 ∧
      (HasRowMatch F1 p2031 ∨ HasRowMatch F1 p2301 ∨ HasRowMatch F1 p2310) ∧
      HasColMatch F1 πC := by
    simp only [allowedList, List.mem_cons, List.not_mem_nil, or_false] at hRmem
    rcases hRmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨F, hV, Or.inl hRm, hCm⟩
    · exact ⟨F, hV, Or.inr (Or.inl hRm), hCm⟩
    · exact ⟨F, hV, Or.inr (Or.inr hRm), hCm⟩
    · refine ⟨actF 2 F, actF_valid 2 b F hV, Or.inl ?_, act_colMatch_c67 F πC hCm⟩
      have hR2 := act_rowMatch_c67 F _ hRm
      rwa [conj23_eq _ p2031 (by decide)] at hR2
    · refine ⟨actF 2 F, actF_valid 2 b F hV, Or.inr (Or.inr ?_), act_colMatch_c67 F πC hCm⟩
      have hR2 := act_rowMatch_c67 F _ hRm
      rwa [conj23_eq _ p2310 (by decide)] at hR2
    · refine ⟨actF 2 F, actF_valid 2 b F hV, Or.inr (Or.inl ?_), act_colMatch_c67 F πC hCm⟩
      have hR2 := act_rowMatch_c67 F _ hRm
      rwa [conj23_eq _ p2301 (by decide)] at hR2
  rcases hNormR with ⟨F1, hV1, hRm1, hCm1⟩
  -- Next normalize πC into {p2031, p2301, p2310} using gR23 (actF 1), which fixes πR!
  have hNormC : ∃ F2, ValidF b F2 ∧
      (HasRowMatch F2 p2031 ∨ HasRowMatch F2 p2301 ∨ HasRowMatch F2 p2310) ∧
      (HasColMatch F2 p2031 ∨ HasColMatch F2 p2301 ∨ HasColMatch F2 p2310) := by
    have hR1_lift : ∀ G, (G = actF 1 F1) →
        (HasRowMatch G p2031 ∨ HasRowMatch G p2301 ∨ HasRowMatch G p2310) := by
      rintro _ rfl
      rcases hRm1 with h | h | h
      · exact Or.inl (act_rowMatch_r23 F1 p2031 h)
      · exact Or.inr (Or.inl (act_rowMatch_r23 F1 p2301 h))
      · exact Or.inr (Or.inr (act_rowMatch_r23 F1 p2310 h))
    simp only [allowedList, List.mem_cons, List.not_mem_nil, or_false] at hCmem
    rcases hCmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨F1, hV1, hRm1, Or.inl hCm1⟩
    · exact ⟨F1, hV1, hRm1, Or.inr (Or.inl hCm1)⟩
    · exact ⟨F1, hV1, hRm1, Or.inr (Or.inr hCm1)⟩
    · refine ⟨actF 1 F1, actF_valid 1 b F1 hV1, hR1_lift _ rfl, Or.inl ?_⟩
      have hC2 := act_colMatch_r23 F1 _ hCm1
      rwa [conj23_eq _ p2031 (by decide)] at hC2
    · refine ⟨actF 1 F1, actF_valid 1 b F1 hV1, hR1_lift _ rfl, Or.inr (Or.inr ?_)⟩
      have hC2 := act_colMatch_r23 F1 _ hCm1
      rwa [conj23_eq _ p2310 (by decide)] at hC2
    · refine ⟨actF 1 F1, actF_valid 1 b F1 hV1, hR1_lift _ rfl, Or.inr (Or.inl ?_)⟩
      have hC2 := act_colMatch_r23 F1 _ hCm1
      rwa [conj23_eq _ p2301 (by decide)] at hC2
  rcases hNormC with ⟨F2, hV2, hRm2, hCm2⟩
  -- Finally apply transpose gT (actF 8) to order the 3×3 pairs into the 6 upper-triangular orbits!
  rcases hRm2 with hR | hR | hR
  · exact h1 ⟨b, F2, hV2, hR, hCm2⟩
  · rcases hCm2 with hC | hC | hC
    · exact h1 ⟨b, actF 8 F2, actF_valid 8 b F2 hV2, act_rowMatch_T F2 p2031 hC,
        Or.inr (Or.inl (act_colMatch_T F2 p2301 hR))⟩
    · exact h2 ⟨b, F2, hV2, hR, Or.inl hC⟩
    · exact h2 ⟨b, F2, hV2, hR, Or.inr hC⟩
  · rcases hCm2 with hC | hC | hC
    · exact h1 ⟨b, actF 8 F2, actF_valid 8 b F2 hV2, act_rowMatch_T F2 p2031 hC,
        Or.inr (Or.inr (act_colMatch_T F2 p2310 hR))⟩
    · exact h2 ⟨b, actF 8 F2, actF_valid 8 b F2 hV2, act_rowMatch_T F2 p2301 hC,
        Or.inr (act_colMatch_T F2 p2310 hR)⟩
    · exact h3 ⟨b, F2, hV2, hR, hC⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
