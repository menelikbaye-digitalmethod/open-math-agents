import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1

/-! A reduction using a line-count gap and rectangle quotients that may vary by anchor. -/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical Finset BigOperators

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ)^2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) + ε * (S.card : ℝ)^2 ≤
          (linesWithPointsFor 2 (S : Set ℝ²)).ncard

def H2 : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) + ε * (S.card : ℝ)^2 ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ)^2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
        ∃ (E : Finset (S × S)) (w : S × S → S) (c : ℝ² → Fin 3)
          (g : S × S → ℝ) (d : S × S → ℝˣ),
          (E : Set (S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (w e : ℝ²)]) ∧
          (∀ e ∈ E, c e.1 = 0 ∧ c (w e) = 1 ∧ c e.2 = 2 ∧
            line[ℝ, (e.1 : ℝ²), (w e : ℝ²)] ∈ A ∧
            (e.2 : ℝ²) = g e • (e.1 : ℝ²) + (1 - g e) • (w e : ℝ²)) ∧
          (let R (o e : S × S) : Prop :=
            (o.1, e.2) ∈ E ∧ (e.1, o.2) ∈ E ∧
              g e * g o = (d o : ℝ) * (g (e.1, o.2) * g (o.1, e.2))
           κ * (S.card : ℝ)^4 ≤ ((E ×ˢ E).filter (fun p => R p.1 p.2)).card)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 →
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H2 := by
  classical
  intro hgap hrect
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H2
  intro hbound δ hδ
  obtain ⟨ε, hε, Ng, hNg⟩ := hgap δ hδ
  obtain ⟨κ, hκ, Nr, hNr⟩ := hrect δ ε hδ hε
  refine ⟨κ, hκ, max Ng (max Nr 5), ?_⟩
  intro S hN hnc hMel A hA hAprop
  have hr5 : max Nr 5 ≤ S.card := (le_max_right _ _).trans hN
  have h5 : 5 ≤ S.card := (le_max_right _ _).trans hr5
  have hn : 0 < (S.card : ℝ) := by
    exact_mod_cast (show 0 < S.card by omega)
  have hsurplus := hNg S ((le_max_left _ _).trans hN) hnc (hMel h5)
    A hA (fun L hL => (hAprop L hL).1)
  obtain ⟨E, w, c, g, d, hEl, hgeom, hcount⟩ :=
    hNr S ((le_max_left _ _).trans hr5) hnc hsurplus A hA hAprop
  let tr : S × S ↪ S × S × S :=
    ⟨fun e => (e.1, w e, e.2), by
      intro e f h
      exact congrArg (fun t : S × S × S => (t.1, t.2.2)) h⟩
  have hmapLine (F : Finset (S × S)) (hF : F ⊆ E) :
      (↑(F.map tr) : Set (S × S × S)).InjOn
        (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) := by
    intro t ht t' ht' hl
    change t ∈ F.map tr at ht
    change t' ∈ F.map tr at ht'
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp ht'
    exact congrArg (fun z : S × S => tr z) (hEl (hF he) (hF he') hl)
  have hEbound : E.card ≤ S.card ^ 2 := by
    simpa only [Finset.card_map] using hbound S (E.map tr) (hmapLine E (by
      intro e he
      exact he))
  let R (o e : S × S) : Prop :=
    (o.1, e.2) ∈ E ∧ (e.1, o.2) ∈ E ∧
      g e * g o = (d o : ℝ) * (g (e.1, o.2) * g (o.1, e.2))
  let U (o : S × S) := E.filter (R o)
  have hcountR : κ * (S.card : ℝ)^4 ≤
      ((E ×ˢ E).filter (fun p => R p.1 p.2)).card := by
    simpa only [R] using hcount
  have hEne : E.Nonempty := by
    by_contra h
    have h0 : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hle : κ * (S.card : ℝ)^4 ≤ 0 := by
      simpa [h0] using hcountR
    exact (not_lt_of_ge hle) (by positivity)
  obtain ⟨o, ho, hmax⟩ := Finset.exists_max_image E (fun e => (U e).card) hEne
  have hpartition : (E ×ˢ E).filter (fun p => R p.1 p.2) =
      E.biUnion (fun e => ({e} : Finset (S × S)) ×ˢ U e) := by
    ext p
    rcases p with ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_singleton, U]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      exact ⟨x, hx, rfl, hy, hxy⟩
    · rintro ⟨x', hx', h, hy, hxy⟩
      subst x'
      exact ⟨⟨hx', hy⟩, hxy⟩
  have hcountNat : ((E ×ˢ E).filter (fun p => R p.1 p.2)).card ≤
      E.card * (U o).card := by
    rw [hpartition]
    calc
      _ ≤ ∑ e ∈ E, (({e} : Finset (S × S)) ×ˢ U e).card := by
        first | exact Finset.card_biUnion_le | exact Finset.card_biUnion_le _ _
      _ = ∑ e ∈ E, (U e).card := by simp
      _ ≤ ∑ _e ∈ E, (U o).card := Finset.sum_le_sum hmax
      _ = E.card * (U o).card := by simp [Finset.sum_const]
  have hEreal : (E.card : ℝ) ≤ (S.card : ℝ)^2 := by exact_mod_cast hEbound
  have hUdense : κ * (S.card : ℝ)^2 ≤ (U o).card := by
    have hsq : 0 < (S.card : ℝ)^2 := by positivity
    have hle : (S.card : ℝ)^2 * (κ * (S.card : ℝ)^2) ≤
        (S.card : ℝ)^2 * ((U o).card : ℝ) := by
      calc
        _ = κ * (S.card : ℝ)^4 := by ring
        _ ≤ (((E ×ˢ E).filter (fun p => R p.1 p.2)).card : ℝ) := hcountR
        _ ≤ (E.card : ℝ) * ((U o).card : ℝ) := by exact_mod_cast hcountNat
        _ ≤ _ := mul_le_mul_of_nonneg_right hEreal (by positivity)
    exact le_of_not_gt (fun h => (not_lt_of_ge hle) (mul_lt_mul_of_pos_left h hsq))
  have hsub : U o ⊆ E := Finset.filter_subset _ _

  have hdistinct (e : S × S) (he : e ∈ E) :
      e.1 ≠ w e ∧ e.1 ≠ e.2 ∧ w e ≠ e.2 := by
    obtain ⟨h0, h1, h2, _, _⟩ := hgeom e he
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hh := congrArg (fun u : S => c (u : ℝ²)) h
      exact (by decide : (0 : Fin 3) ≠ 1) (by simpa only [h0, h1] using hh)
    · intro h
      have hh := congrArg (fun u : S => c (u : ℝ²)) h
      exact (by decide : (0 : Fin 3) ≠ 2) (by simpa only [h0, h2] using hh)
    · intro h
      have hh := congrArg (fun u : S => c (u : ℝ²)) h
      exact (by decide : (1 : Fin 3) ≠ 2) (by simpa only [h1, h2] using hh)
  have hnz (e : S × S) (he : e ∈ E) : g e ≠ 0 ∧ 1 - g e ≠ 0 := by
    obtain ⟨_, h02, h12⟩ := hdistinct e he
    obtain ⟨_, _, _, _, hv⟩ := hgeom e he
    constructor
    · intro hz
      have hvw : (e.2 : ℝ²) = (w e : ℝ²) := by simpa [hz] using hv
      exact h12 (Subtype.ext hvw.symm)
    · intro hz
      have h1 : g e = 1 := by linarith
      have hvu : (e.2 : ℝ²) = (e.1 : ℝ²) := by simpa [h1] using hv
      exact h02 (Subtype.ext hvu.symm)
  let au (e : S × S) : ℝˣ := if h : g e ≠ 0 then Units.mk0 (g e) h else 1
  let bu (e : S × S) : ℝˣ := if h : 1 - g e ≠ 0 then Units.mk0 (1 - g e) h else 1
  have hau (e : S × S) (he : e ∈ E) : (au e : ℝ) = g e := by
    simp only [au, dif_pos (hnz e he).1] <;> rfl
  have hbu (e : S × S) (he : e ∈ E) : (bu e : ℝ) = 1 - g e := by
    simp only [bu, dif_pos (hnz e he).2] <;> rfl
  let T := (U o).map tr
  let a (t : S × S × S) := au (t.1, t.2.2)
  let b (t : S × S × S) := bu (t.1, t.2.2)
  have hTl := hmapLine (U o) hsub
  have hends (p q : ℝ²) : p ∈ line[ℝ, p, q] ∧ q ∈ line[ℝ, p, q] :=
    ⟨subset_affineSpan ℝ _ (by simp), subset_affineSpan ℝ _ (by simp)⟩
  have hspan (p q : ℝ²) (L : AffineSubspace ℝ ℝ²) (hp : p ∈ L) (hq : q ∈ L) :
      line[ℝ, p, q] ≤ L := by
    apply affineSpan_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hp
    · exact hq
  have hcomb (L : AffineSubspace ℝ ℝ²) (p q : ℝ²) (hp : p ∈ L) (hq : q ∈ L)
      (t : ℝ) : (1 - t) • p + t • q ∈ L := by
    have hm : AffineMap.lineMap p q t ∈ L := AffineMap.lineMap_mem t hp hq
    first
    | simpa only [AffineMap.lineMap_apply_module, add_comm] using hm
    | convert hm using 1 <;>
        simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
          smul_sub, sub_smul, one_smul, sub_eq_add_neg] <;> abel
  have hrecover (p q r : ℝ²) (t : ℝ) (ht : t ≠ 0)
      (hr : r = (1 - t) • p + t • q) : q = (1 - t⁻¹) • p + t⁻¹ • r := by
    have hs : (1 - t⁻¹) + t⁻¹ * (1 - t) = 0 := by
      rw [mul_sub, mul_one, inv_mul_cancel₀ ht]
      ring
    calc
      q = ((1 - t⁻¹) + t⁻¹ * (1 - t)) • p + q := by simp [hs]
      _ = (1 - t⁻¹) • p + t⁻¹ • r := by
        rw [hr]
        simp only [add_smul, smul_add, smul_smul, inv_mul_cancel₀ ht, one_smul, add_assoc]
  have htriangle (t : S × S × S) (ht : t ∈ T) :
      line[ℝ, (t.2.1 : ℝ²), (t.2.2 : ℝ²)] = line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] ∧
      line[ℝ, (t.1 : ℝ²), (t.2.2 : ℝ²)] = line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] := by
    change t ∈ (U o).map tr at ht
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp ht
    have heE := hsub he
    let p : ℝ² := e.1
    let q : ℝ² := w e
    let r : ℝ² := e.2
    change line[ℝ, q, r] = line[ℝ, p, q] ∧ line[ℝ, p, r] = line[ℝ, p, q]
    have hv : r = g e • p + (1 - g e) • q := (hgeom e heE).2.2.2.2
    have hv' : r = (1 - (1 - g e)) • p + (1 - g e) • q := by
      rw [show 1 - (1 - g e) = g e by ring]
      exact hv
    have hpEq := hrecover q p r (g e) (hnz e heE).1 (by simpa only [add_comm] using hv)
    have hqEq := hrecover p q r (1 - g e) (hnz e heE).2 hv'
    have hrMem : r ∈ line[ℝ, p, q] := by
      rw [hv']
      exact hcomb _ _ _ (hends p q).1 (hends p q).2 _
    refine ⟨le_antisymm (hspan _ _ _ (hends p q).2 hrMem) ?_,
      le_antisymm (hspan _ _ _ (hends p q).1 hrMem) ?_⟩
    · apply hspan
      · rw [hpEq]
        exact hcomb _ _ _ (hends q r).1 (hends q r).2 _
      · exact (hends q r).1
    · apply hspan
      · exact (hends p r).1
      · rw [hqEq]
        exact hcomb _ _ _ (hends p r).1 (hends p r).2 _
  have hdis : ExplicitDisjoint T := by
    constructor
    · intro u m v u' ht ht'
      have hl := (htriangle (u, m, v) ht).1.symm.trans (htriangle (u', m, v) ht').1
      exact congrArg Prod.fst (hTl ht ht' hl)
    · intro u m v m' ht ht'
      have hl := (htriangle (u, m, v) ht).2.symm.trans (htriangle (u, m', v) ht').2
      exact congrArg (fun t : S × S × S => t.2.1) (hTl ht ht' hl)
    · intro u m v v' ht ht'
      exact congrArg (fun t : S × S × S => t.2.2) (hTl ht ht' rfl)
  have hTgeom (t : S × S × S) (ht : t ∈ T) :
      (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
      (c t.1 = 0 ∧ c t.2.1 = 1 ∧ c t.2.2 = 2) ∧
      ((a t : ℝ) + (b t : ℝ) = 1 ∧
        (t.2.2 : ℝ²) = (a t : ℝ) • (t.1 : ℝ²) + (b t : ℝ) • (t.2.1 : ℝ²)) := by
    change t ∈ (U o).map tr at ht
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp ht
    have heE := hsub he
    obtain ⟨h01, h02, h12⟩ := hdistinct e heE
    obtain ⟨h0, h1, h2, hL, hv⟩ := hgeom e heE
    refine ⟨⟨h01, h02, h12, (hAprop _ hL).1⟩, ⟨h0, h1, h2⟩, ?_⟩
    change (au e : ℝ) + (bu e : ℝ) = 1 ∧
      (e.2 : ℝ²) = (au e : ℝ) • (e.1 : ℝ²) + (bu e : ℝ) • (w e : ℝ²)
    rw [hau e heE, hbu e heE]
    exact ⟨by ring, hv⟩

  let φ (x : ℝ²) : ℝˣ :=
    if hx : x ∈ S then
      if c x = 0 then d o * au (⟨x, hx⟩, o.2)
      else au o / au (o.1, ⟨x, hx⟩)
    else 1
  have hφ (x : S) : φ (x : ℝ²) =
      if c x = 0 then d o * au (x, o.2) else au o / au (o.1, x) := by
    simp only [φ, dif_pos x.property]
  have hfactor (e : S × S) (he : e ∈ U o) : au e = φ e.1 / φ e.2 := by
    obtain ⟨heE, hR⟩ := Finset.mem_filter.mp he
    change R o e at hR
    obtain ⟨hcross₁, hcross₂, hbalance⟩ := hR
    have hu : au e * au o = d o * (au (e.1, o.2) * au (o.1, e.2)) := by
      apply Units.ext
      change (au e : ℝ) * (au o : ℝ) =
        (d o : ℝ) * ((au (e.1, o.2) : ℝ) * (au (o.1, e.2) : ℝ))
      rw [hau e heE, hau o ho, hau _ hcross₂, hau _ hcross₁]
      exact hbalance
    obtain ⟨h0, _, h2, _, _⟩ := hgeom e heE
    have h20 : c e.2 ≠ 0 := by rw [h2]; decide
    rw [hφ e.1, hφ e.2, if_pos h0, if_neg h20]
    calc
      au e = (au e * au o) / au o := by simp
      _ = d o * (au (e.1, o.2) * au (o.1, e.2)) / au o := by rw [hu]
      _ = _ := by simp only [div_div_eq_mul_div, mul_assoc]
  let r : (ℝ² × ℝˣ) → (ℝ² × ℝˣ) → Prop := fun p q =>
    ∃ t ∈ T, (t.2.2 : ℝ²) = p.1 ∧ (t.1 : ℝ²) = q.1 ∧ a t = q.2 / p.2
  let f (p : ℝ² × ℝˣ) : ℝˣ := p.2 / φ p.1
  have hstep : ∀ p q, r p q → f p = f q := by
    rintro p q ⟨t, ht, hv, hu, ha⟩
    change t ∈ (U o).map tr at ht
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp ht
    have h : q.2 / p.2 = φ q.1 / φ p.1 := by
      rw [← ha, ← hu, ← hv]
      exact hfactor e he
    have hq : φ q.1 * (p.2 / φ p.1) = q.2 := by
      calc
        _ = (φ q.1 / φ p.1) * p.2 := by
          simp only [div_eq_mul_inv]
          ac_rfl
        _ = (q.2 / p.2) * p.2 := by rw [← h]
        _ = q.2 := by simp
    change p.2 / φ p.1 = q.2 / φ q.1
    calc
      _ = (φ q.1 * (p.2 / φ p.1)) / φ q.1 := by
        rw [mul_comm (φ q.1) (p.2 / φ p.1)]
        simp
      _ = _ := by rw [hq]
  have hclosure : ∀ p q, Relation.EqvGen r p q → f p = f q := by
    intro p q hpq
    induction hpq with
    | rel p q h => exact hstep p q h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨T, a, b, ⟨hdis, hTl, fun t ht => (hTgeom t ht).1,
    ⟨c, fun t ht => (hTgeom t ht).2.1⟩, fun t ht => (hTgeom t ht).2.2⟩, ?_, ?_⟩
  · simpa only [T, Finset.card_map] using hUdense
  · intro x i j hij
    change Relation.EqvGen r (x, i) (x, j) at hij
    have h := congrArg (fun s : ℝˣ => s * φ x) (hclosure (x, i) (x, j) hij)
    simpa [f] using h

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1
