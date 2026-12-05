import OMAReductions.R_opg_behzads_conjecture_R2_H1_R1

-- Reduction opg-behzads-conjecture.R2.H1.R1.H3.R1 of step opg-behzads-conjecture.R2.H1.R1.H3
-- Credit: @Balllvin

/-!
# Reduction of `Δ = 5` Total Colouring to Good Matchings and `5`-Edge-Colouring with Forbidden Colours

This file reduces `OMA.R_opg_behzads_conjecture_R2_H1_R1.H3` (every connected finite simple graph
on `Fin n` with `3 ≤ δ` and `Δ = 5` admits a `7`-total colouring) to two independent, classical
combinatorial statements on `Fin n`:

* `H1`: every connected `5`-regular graph on `Fin n` admits two edge-disjoint matchings `M₅, M₆`
  covering every vertex such that both unmatched sets `S₅, S₆` are independent;
* `H2`: every finite simple graph `H` on `Fin n` with a partial proper `5`-vertex-colouring
  `b : Fin n → Fin 6` (where `5` means no forbidden colour) satisfying
  `H.degree z + [b z < 5] ≤ 4` for every vertex `z` admits a proper `5`-edge-colouring avoiding
  `b` at every incident vertex (the `q = 5` counterpart of the `q = 4` lemma used for `Δ ≤ 4`).

All remaining ingredients are proved completely inline:
1. Explicit `7`-total colouring for all graphs on `Fin 6` (via `2v mod 7` and `(u + v) mod 7`);
2. Deficit-doubling regularization on `Fin (2 * n)` (applied up to twice) reducing `3 ≤ δ, Δ = 5`
   and `n ≠ 6` to connected `5`-regular graphs on `Fin m` with `m ≥ 7`;
3. Full Brooks' theorem for connected `5`-regular graphs on at least `7` vertices
   (cut-vertex block gluing plus Lovász minimal-cut-component cherry extraction);
4. Assembly of a `7`-total colouring from `H1`, Brooks' `5`-vertex-colouring, and `H2`.
-/

namespace OMA.R_opg_behzads_conjecture_R2_H1_R1_H3_R1

open SimpleGraph OMA.S_opg_behzads_conjecture

/-- Every connected `5`-regular graph on `Fin n` admits edge-disjoint matchings `M₅, M₆`
covering every vertex such that both unmatched sets are independent. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → G.IsRegularOfDegree 5 →
      ∃ M₅ M₆ : Finset (Sym2 (Fin n)),
        (∀ e ∈ M₅, e ∈ G.edgeSet) ∧
        (∀ e ∈ M₅, ∀ f ∈ M₅, ∀ v, v ∈ e → v ∈ f → e = f) ∧
        (∀ e ∈ M₆, e ∈ G.edgeSet) ∧
        (∀ e ∈ M₆, ∀ f ∈ M₆, ∀ v, v ∈ e → v ∈ f → e = f) ∧
        Disjoint M₅ M₆ ∧
        (∀ v, (∃ e ∈ M₅, v ∈ e) ∨ (∃ e ∈ M₆, v ∈ e)) ∧
        (∀ u v, G.Adj u v → (∃ e ∈ M₅, u ∈ e) ∨ (∃ e ∈ M₅, v ∈ e)) ∧
        (∀ u v, G.Adj u v → (∃ e ∈ M₆, u ∈ e) ∨ (∃ e ∈ M₆, v ∈ e))

/-- `q = 5` edge colouring with one forbidden vertex colour: if `H.degree z + [b z < 5] ≤ 4` for
every vertex `z` and `b` is proper on `{z | b z < 5}`, then `H` has a proper `5`-edge-colouring
avoiding `b` at every endpoint. -/
def H2 : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (b : Fin n → Fin 6),
    (∀ u v, H.Adj u v → (b u).val < 5 → b u ≠ b v) →
    (∀ z, H.degree z + (if (b z).val < 5 then 1 else 0) ≤ 4) →
      ∃ ce : H.edgeSet → Fin 5,
        (∀ e f : H.edgeSet, e ≠ f →
          (∃ v, v ∈ (e : Sym2 (Fin n)) ∧ v ∈ (f : Sym2 (Fin n))) → ce e ≠ ce f) ∧
        (∀ (e : H.edgeSet) (v : Fin n), v ∈ (e : Sym2 (Fin n)) → (ce e).val ≠ (b v).val)

section Helpers

-- ============================================================================
-- Section 1: Degree helpers and colour avoidance in `Fin 5`
-- ============================================================================

private noncomputable def dg {V : Type} [Fintype V] (H : SimpleGraph V) (z : V) : ℕ := by
  classical exact (Finset.univ.filter (H.Adj z)).card

private lemma dg_eq_card {V : Type} [Fintype V] {H : SimpleGraph V} (z : V)
    [DecidablePred (H.Adj z)] :
    dg H z = (Finset.univ.filter (H.Adj z)).card := by
  unfold dg; convert rfl

private lemma dg_eq_degree {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (z : V) :
    dg H z = H.degree z := by
  rw [dg_eq_card, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

private lemma dg_erase_one {V : Type} [Fintype V] {H H' : SimpleGraph V} (h : H' ≤ H)
    {z a : V} (ha : H.Adj z a) (hna : ¬ H'.Adj z a) :
    dg H' z + 1 ≤ dg H z := by
  classical
  rw [dg_eq_card, dg_eq_card]
  have hsub : Finset.univ.filter (H'.Adj z) ⊆ (Finset.univ.filter (H.Adj z)).erase a := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact Finset.mem_erase.mpr ⟨fun hwa => hna (hwa ▸ hw),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h hw⟩⟩
  have hma : a ∈ Finset.univ.filter (H.Adj z) := by simp [ha]
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hma] at h1
  have hpos : 0 < (Finset.univ.filter (H.Adj z)).card := Finset.card_pos.mpr ⟨a, hma⟩
  omega

private lemma dg_erase_two {V : Type} [Fintype V] {H H' : SimpleGraph V} (h : H' ≤ H)
    {z a c : V} (ha : H.Adj z a) (hc : H.Adj z c) (hac : a ≠ c)
    (hna : ¬ H'.Adj z a) (hnc : ¬ H'.Adj z c) :
    dg H' z + 2 ≤ dg H z := by
  classical
  rw [dg_eq_card, dg_eq_card]
  have hsub : Finset.univ.filter (H'.Adj z) ⊆ ((Finset.univ.filter (H.Adj z)).erase a).erase c := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine Finset.mem_erase.mpr ⟨fun hwc => hnc (hwc ▸ hw), ?_⟩
    exact Finset.mem_erase.mpr ⟨fun hwa => hna (hwa ▸ hw),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h hw⟩⟩
  have hma : a ∈ Finset.univ.filter (H.Adj z) := by simp [ha]
  have hmc : c ∈ (Finset.univ.filter (H.Adj z)).erase a :=
    Finset.mem_erase.mpr ⟨hac.symm, by simp [hc]⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmc, Finset.card_erase_of_mem hma] at h1
  have h2 : 2 ≤ (Finset.univ.filter (H.Adj z)).card := by
    have hp : ({a, c} : Finset V) ⊆ Finset.univ.filter (H.Adj z) := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [ha, hc]
    have hc2 : ({a, c} : Finset V).card = 2 := Finset.card_pair hac
    linarith [Finset.card_le_card hp]
  omega

private lemma exists_avoid5 (S : Finset ℕ) (h : (S.filter (· < 5)).card < 5) :
    ∃ c < 5, c ∉ S := by
  have hne : (Finset.range 5 \ S.filter (· < 5)).Nonempty := by
    rw [← Finset.card_pos]
    have hle : (S.filter (· < 5) ∩ Finset.range 5).card ≤ (S.filter (· < 5)).card :=
      Finset.card_le_card Finset.inter_subset_left
    have hsdiff := Finset.card_sdiff_add_card_inter (Finset.range 5) (S.filter (· < 5))
    rw [Finset.card_range, Finset.inter_comm] at hsdiff
    omega
  obtain ⟨c, hc⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter, not_and] at hc
  exact ⟨c, hc.1, fun hS => hc.2 hS hc.1⟩

-- ============================================================================
-- Section 2: Brooks' theorem for connected 5-regular graphs on ≥ 7 vertices
-- ============================================================================

private lemma induce_reachable_of_walk {W : Type} {H : SimpleGraph W} {P Q : Set W}
    {a b : P} (p : (H.induce P).Walk a b) (hQ : ∀ v ∈ p.support, v.1 ∈ Q) :
    (H.induce Q).Reachable ⟨a.1, hQ a (Walk.start_mem_support p)⟩
      ⟨b.1, hQ b (Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy rest ih =>
    have hx : x.1 ∈ Q := hQ x (by simp)
    have hy : y.1 ∈ Q := hQ y (by simp)
    exact Reachable.trans (Adj.reachable (show (H.induce Q).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ from hxy))
      (ih fun v hv => hQ v (by simp [hv]))

private lemma induce_reachable_of_base_walk {W : Type} {H : SimpleGraph W} {Q : Set W}
    {a b : W} (p : H.Walk a b) (hQ : ∀ v ∈ p.support, v ∈ Q) :
    (H.induce Q).Reachable ⟨a, hQ a (Walk.start_mem_support p)⟩
      ⟨b, hQ b (Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy rest ih =>
    have hx : x ∈ Q := hQ x (by simp)
    have hy : y ∈ Q := hQ y (by simp)
    exact Reachable.trans (Adj.reachable (show (H.induce Q).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy))
      (ih fun v hv => hQ v (by simp [hv]))

private lemma dg_induce_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (v : (S : Set V)) [DecidablePred (G.Adj v.1)] :
    dg (G.induce (S : Set V)) v = (S.filter (G.Adj v.1)).card := by
  classical
  rw [dg_eq_card]
  have hbij : (Finset.univ.filter ((G.induce (S : Set V)).Adj v)).image Subtype.val =
      S.filter (G.Adj v.1) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      comap_adj, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨⟨y, hy⟩, hadj, rfl⟩; exact ⟨hy, hadj⟩
    · rintro ⟨hx, hadj⟩; exact ⟨⟨x, hx⟩, hadj, rfl⟩
  rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]

/-- Reverse-distance greedy `5`-colouring of a connected subset `T` towards root `r ∈ T`,
extending any proper colouring `c₀` on `V \ T` to all of `V \ {r}`. -/
private lemma color_connected_to_root5 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) :
    ∀ (n : ℕ) (T : Finset V), T.card = n → ∀ (hr : r ∈ T),
      (∀ v (hv : v ∈ T), (G.induce (T : Set V)).Reachable ⟨r, hr⟩ ⟨v, hv⟩) →
      (∀ v ∈ T, v ≠ r → dg G v ≤ 5) →
      ∀ c₀ : V → ℕ, (∀ u ∉ T, ∀ v ∉ T, G.Adj u v → c₀ u ≠ c₀ v) →
      ∃ c : V → ℕ,
        (∀ v ∉ T, c v = c₀ v) ∧
        (∀ v ∈ T, v ≠ r → c v < 5) ∧
        (∀ u v, G.Adj u v → u ≠ r → v ≠ r → c u ≠ c v) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hcard hr hreach hdeg c₀ hc₀
  by_cases hall : ∀ w ∈ T, w = r
  · refine ⟨c₀, fun _ _ => rfl, fun v hv hne => absurd (hall v hv) hne, ?_⟩
    intro u v huv hur hvr
    have hu : u ∉ T := fun h => hur (hall u h)
    have hv : v ∉ T := fun h => hvr (hall v h)
    exact hc₀ u hu v hv huv
  push Not at hall
  obtain ⟨w₀, hw₀T, hw₀ne⟩ := hall
  set GT := G.induce (T : Set V) with hGT
  have hexw : ∀ v (hv : v ∈ T), ∃ k, ∃ p : GT.Walk ⟨r, hr⟩ ⟨v, hv⟩, p.length = k := by
    intro v hv
    obtain ⟨p⟩ := hreach v hv
    exact ⟨p.length, p, rfl⟩
  let distT : V → ℕ := fun v => if hv : v ∈ T then Nat.find (hexw v hv) else 0
  have hdist_spec : ∀ v (hv : v ∈ T), ∃ p : GT.Walk ⟨r, hr⟩ ⟨v, hv⟩, p.length = distT v := by
    intro v hv; simp only [distT, dif_pos hv]; exact Nat.find_spec (hexw v hv)
  have hdist_min : ∀ v (hv : v ∈ T) (p : GT.Walk ⟨r, hr⟩ ⟨v, hv⟩), distT v ≤ p.length := by
    intro v hv p; simp only [distT, dif_pos hv]; exact Nat.find_min' (hexw v hv) ⟨p, rfl⟩
  have hdist_r : distT r = 0 :=
    Nat.eq_zero_of_le_zero (hdist_min r hr Walk.nil)
  have hdist_pos : ∀ v (hv : v ∈ T), v ≠ r → 1 ≤ distT v := by
    intro v hv hne
    obtain ⟨p, hp⟩ := hdist_spec v hv
    cases p with
    | nil => exact absurd rfl hne
    | cons _ _ => simp only [Walk.length_cons] at hp; omega
  obtain ⟨u, huT, humax⟩ := Finset.exists_max_image T distT ⟨r, hr⟩
  have hdu1 : 1 ≤ distT u := (hdist_pos w₀ hw₀T hw₀ne).trans (humax w₀ hw₀T)
  have hune : u ≠ r := fun h => by rw [h, hdist_r] at hdu1; omega
  set T' := T.erase u with hT'
  have hr' : r ∈ T' := Finset.mem_erase.mpr ⟨hune.symm, hr⟩
  have hcard' : T'.card < n := by
    rw [← hcard, hT', Finset.card_erase_of_mem huT]
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨u, huT⟩
    omega
  have hu_nb : ∃ w ∈ T', G.Adj u w := by
    obtain ⟨pu, _⟩ := hdist_spec u huT
    cases pu.reverse with
    | nil => exact absurd rfl hune
    | @cons _ w _ hadj _ =>
      have hwu : w.1 ≠ u := (G.ne_of_adj hadj).symm
      exact ⟨w.1, Finset.mem_erase.mpr ⟨hwu, w.2⟩, hadj⟩
  have hreach' : ∀ v (hv : v ∈ T'), (G.induce (T' : Set V)).Reachable ⟨r, hr'⟩ ⟨v, hv⟩ := by
    intro v hv'
    have hvT : v ∈ T := Finset.mem_of_mem_erase hv'
    have hvu : v ≠ u := (Finset.mem_erase.mp hv').1
    obtain ⟨pv, hpv⟩ := hdist_spec v hvT
    have hnot_u : ⟨u, huT⟩ ∉ pv.support := by
      intro hmem
      have hspec := Walk.take_spec pv hmem
      have hlen := congrArg Walk.length hspec
      rw [Walk.length_append] at hlen
      have hdrop_pos : 1 ≤ (pv.dropUntil ⟨u, huT⟩ hmem).length := by
        cases pv.dropUntil ⟨u, huT⟩ hmem with
        | nil => exact absurd rfl hvu
        | cons _ _ => simp
      have hle_take : distT u ≤ (pv.takeUntil ⟨u, huT⟩ hmem).length :=
        hdist_min u huT (pv.takeUntil ⟨u, huT⟩ hmem)
      have hmax_v : distT v ≤ distT u := humax v hvT
      omega
    have hQ : ∀ x ∈ pv.support, x.1 ∈ (T' : Set V) := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, x.2⟩
      intro hxu
      have hxe : x = ⟨u, huT⟩ := Subtype.ext hxu
      exact hnot_u (hxe ▸ hx)
    exact induce_reachable_of_walk pv hQ
  obtain ⟨w, hwT', huw⟩ := hu_nb
  have hwT : w ∈ T := Finset.mem_of_mem_erase hwT'
  set Nout := Finset.univ.filter (fun v => G.Adj u v ∧ v ∉ T) with hNout
  have hNout_card : Nout.card ≤ 4 := by
    have hsub : Nout ⊆ (Finset.univ.filter (G.Adj u)).erase w := by
      intro v hv
      simp only [hNout, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hv.2 (h ▸ hwT), hv.1⟩
    have hmw : w ∈ Finset.univ.filter (G.Adj u) := by simp [huw]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmw] at h1
    have hd := hdeg u huT hune
    rw [dg_eq_card] at hd
    have hpos : 1 ≤ (Finset.univ.filter (G.Adj u)).card := Finset.card_pos.mpr ⟨w, hmw⟩
    omega
  set Forb := Nout.image c₀ with hForb
  have hForb_card : (Forb.filter (· < 5)).card < 5 := by
    have h1 := (Finset.card_filter_le Forb (· < 5)).trans (Finset.card_image_le (s := Nout) (f := c₀))
    omega
  obtain ⟨col, hcol5, hcol_not⟩ := exists_avoid5 Forb hForb_card
  have hcol_ne : ∀ v, v ∉ T → G.Adj u v → col ≠ c₀ v := by
    intro v hv huv h
    exact hcol_not (Finset.mem_image.mpr ⟨v, by simp [hNout, huv, hv], h.symm⟩)
  let c₁ : V → ℕ := Function.update c₀ u col
  have hc₁ : ∀ a ∉ T', ∀ b ∉ T', G.Adj a b → c₁ a ≠ c₁ b := by
    intro a ha b hb hab
    have ha' : a = u ∨ a ∉ T := by
      by_cases h : a = u
      · exact Or.inl h
      · exact Or.inr (fun hT => ha (Finset.mem_erase.mpr ⟨h, hT⟩))
    have hb' : b = u ∨ b ∉ T := by
      by_cases h : b = u
      · exact Or.inl h
      · exact Or.inr (fun hT => hb (Finset.mem_erase.mpr ⟨h, hT⟩))
    rcases ha' with rfl | haT <;> rcases hb' with rfl | hbT
    · exact absurd hab (G.loopless.irrefl _)
    · have hbu : b ≠ a := fun h => hbT (h ▸ huT)
      simp only [c₁, Function.update_self, Function.update_of_ne hbu]
      exact hcol_ne b hbT hab
    · have hau : a ≠ b := fun h => haT (h ▸ huT)
      simp only [c₁, Function.update_self, Function.update_of_ne hau]
      exact (hcol_ne a haT hab.symm).symm
    · have hau : a ≠ u := fun h => haT (h ▸ huT)
      have hbu : b ≠ u := fun h => hbT (h ▸ huT)
      simp only [c₁, Function.update_of_ne hau, Function.update_of_ne hbu]
      exact hc₀ a haT b hbT hab
  obtain ⟨c, hc_out, hc_lt, hc_prop⟩ := ih T'.card hcard' T' rfl hr' hreach'
    (fun v hv => hdeg v (Finset.mem_of_mem_erase hv)) c₁ hc₁
  refine ⟨c, ?_, ?_, hc_prop⟩
  · intro v hv
    have hvu : v ≠ u := fun h => hv (h ▸ huT)
    have hv' : v ∉ T' := fun h => hv (Finset.mem_of_mem_erase h)
    rw [hc_out v hv']
    dsimp only [c₁]
    rw [Function.update_of_ne hvu]
  · intro v hv hvr
    by_cases hvu : v = u
    · subst hvu
      have hu' : v ∉ T' := Finset.notMem_erase v T
      rw [hc_out v hu']
      dsimp only [c₁]
      rw [Function.update_self]
      exact hcol5
    · exact hc_lt v (Finset.mem_erase.mpr ⟨hvu, hv⟩) hvr

open Classical in
/-- A connected induced subgraph with max degree `≤ 5` and a root of degree `≤ 4` is `5`-colourable. -/
private lemma color_induced_low_root5 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (r : V) (hr : r ∈ S)
    (hreach : ∀ v (hv : v ∈ S), (G.induce (S : Set V)).Reachable ⟨r, hr⟩ ⟨v, hv⟩)
    (hdeg : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ 5)
    (hrdeg : (S.filter (G.Adj r)).card ≤ 4) :
    ∃ c : V → ℕ, (∀ v ∈ S, c v < 5) ∧
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
  let SV := {v : V // v ∈ S}
  set GS : SimpleGraph SV := G.induce (S : Set V) with hGS
  have hreach_univ : ∀ v (hv : v ∈ (Finset.univ : Finset SV)),
      (GS.induce ((Finset.univ : Finset SV) : Set SV)).Reachable
        ⟨⟨r, hr⟩, Finset.mem_univ _⟩ ⟨v, hv⟩ := by
    intro v _
    obtain ⟨p⟩ := hreach v.1 v.2
    exact induce_reachable_of_base_walk p (fun _ _ => Finset.mem_univ _)
  have hdeg_GS : ∀ v : SV, dg GS v ≤ 5 := by
    intro v; rw [hGS, dg_induce_eq]; exact hdeg v.1 v.2
  obtain ⟨c, _, hc_lt, hc_prop⟩ := color_connected_to_root5 GS ⟨r, hr⟩ _ Finset.univ rfl
    (Finset.mem_univ _) hreach_univ (fun v _ _ => hdeg_GS v) (fun _ => 0)
    (fun u hu => absurd (Finset.mem_univ u) hu)
  set N := Finset.univ.filter (GS.Adj ⟨r, hr⟩) with hN
  have hNc : ((N.image c).filter (· < 5)).card < 5 := by
    have h1 := (Finset.card_filter_le (N.image c) (· < 5)).trans (Finset.card_image_le (s := N) (f := c))
    have h2 : N.card = dg GS ⟨r, hr⟩ := (dg_eq_card (H := GS) ⟨r, hr⟩).symm
    have h3 : dg GS ⟨r, hr⟩ ≤ 4 := by rw [hGS, dg_induce_eq]; exact hrdeg
    omega
  obtain ⟨col, hcol5, hcol_not⟩ := exists_avoid5 (N.image c) hNc
  have hcol_ne : ∀ v, GS.Adj ⟨r, hr⟩ v → col ≠ c v := by
    intro v hv h
    exact hcol_not (Finset.mem_image.mpr ⟨v, by simp [hN, hv], h.symm⟩)
  let cS : SV → ℕ := Function.update c ⟨r, hr⟩ col
  refine ⟨fun v => if hv : v ∈ S then cS ⟨v, hv⟩ else 0, ?_, ?_⟩
  · intro v hv
    simp only [dif_pos hv, cS]
    by_cases hvr : (⟨v, hv⟩ : SV) = ⟨r, hr⟩
    · rw [hvr, Function.update_self]; exact hcol5
    · rw [Function.update_of_ne hvr]; exact hc_lt ⟨v, hv⟩ (Finset.mem_univ _) hvr
  · intro u hu v hv huv
    simp only [dif_pos hu, dif_pos hv, cS]
    have huvS : GS.Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
    by_cases hur : (⟨u, hu⟩ : SV) = ⟨r, hr⟩ <;> by_cases hvr : (⟨v, hv⟩ : SV) = ⟨r, hr⟩
    · rw [hur, hvr] at huvS; exact absurd huvS (GS.loopless.irrefl _)
    · rw [hur, Function.update_self, Function.update_of_ne hvr]
      exact hcol_ne ⟨v, hv⟩ (hur ▸ huvS)
    · rw [hvr, Function.update_self, Function.update_of_ne hur]
      exact (hcol_ne ⟨u, hu⟩ (hvr ▸ huvS.symm)).symm
    · rw [Function.update_of_ne hur, Function.update_of_ne hvr]
      exact hc_prop ⟨u, hu⟩ ⟨v, hv⟩ huvS hur hvr

private lemma exists_adj_in_comp_of_connected {W : Type} {H : SimpleGraph W}
    (hconn : H.Connected) (x u : W) (hu : u ≠ x) :
    ∃ (w : W) (hw : w ≠ x),
      (H.induce {v | v ≠ x}).Reachable ⟨u, hu⟩ ⟨w, hw⟩ ∧ H.Adj w x := by
  have aux : ∀ a c (p : H.Walk a c) (hc : c = x) (ha : a ≠ x),
      ∃ (w : W) (hw : w ≠ x),
        (H.induce {v | v ≠ x}).Reachable ⟨a, ha⟩ ⟨w, hw⟩ ∧ H.Adj w x := by
    intro a c p
    induction p with
    | nil => intro hc ha; exact absurd hc ha
    | @cons a b c hab rest ih =>
      intro hc ha
      by_cases hb : b = x
      · subst hb
        exact ⟨a, ha, Reachable.refl _, hab⟩
      · obtain ⟨w, hw, hreach, hwx⟩ := ih hc hb
        exact ⟨w, hw, Reachable.trans
          (Adj.reachable (show (H.induce {v | v ≠ x}).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)) hreach, hwx⟩
  obtain ⟨p⟩ := hconn u x
  exact aux u x p rfl hu

/-- A connected `5`-regular graph with a cut-vertex `x` is `5`-vertex-colourable. -/
private lemma brooks_five_cut_vertex {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (hreg : ∀ v, dg G v = 5)
    (x : V) (hcut : ¬ (G.induce {v | v ≠ x}).Connected) :
    ∃ c : V → ℕ, (∀ v, c v < 5) ∧ ∀ u v, G.Adj u v → c u ≠ c v := by
  classical
  set Hx := G.induce {v : V | v ≠ x} with hHx
  have hne_Hx : Nonempty {v : V | v ≠ x} := by
    have h5 := hreg x; rw [dg_eq_card] at h5
    have hpos : (Finset.univ.filter (G.Adj x)).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y, hy⟩ := hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨⟨y, (G.ne_of_adj hy).symm⟩⟩
  have hdisconn : ∃ a b : {v : V | v ≠ x}, ¬ Hx.Reachable a b := by
    by_contra hall
    push Not at hall
    exact hcut ⟨hall⟩
  have hcomp_col : ∀ comp : Hx.ConnectedComponent,
      ∃ c : V → ℕ,
        c x = 0 ∧
        (∀ v (hv : v ≠ x), Hx.connectedComponentMk ⟨v, hv⟩ = comp → c v < 5) ∧
        (∀ v (hv : v ≠ x), Hx.connectedComponentMk ⟨v, hv⟩ = comp → G.Adj x v → c v ≠ 0) ∧
        (∀ u (hu : u ≠ x) v (hv : v ≠ x),
          Hx.connectedComponentMk ⟨u, hu⟩ = comp → Hx.connectedComponentMk ⟨v, hv⟩ = comp →
          G.Adj u v → c u ≠ c v) := by
    intro comp
    let S : Finset V := Finset.univ.filter (fun v =>
      v = x ∨ ∃ hv : v ≠ x, Hx.connectedComponentMk ⟨v, hv⟩ = comp)
    have hxS : x ∈ S := by simp [S]
    obtain ⟨a, b, hab⟩ := hdisconn
    have hother : ∃ u : {v : V | v ≠ x}, Hx.connectedComponentMk u ≠ comp := by
      by_cases ha : Hx.connectedComponentMk a = comp
      · refine ⟨b, fun hb => hab (ConnectedComponent.eq.mp (ha.trans hb.symm))⟩
      · exact ⟨a, ha⟩
    obtain ⟨⟨u₀, hu₀⟩, hu₀comp⟩ := hother
    obtain ⟨w₀, hw₀, hreach_w₀, hwx⟩ := exists_adj_in_comp_of_connected hconn x u₀ hu₀
    have hw₀S : w₀ ∉ S := by
      intro hmem
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with rfl | ⟨_, hwcomp⟩
      · exact hw₀ rfl
      · exact hu₀comp ((ConnectedComponent.eq.mpr hreach_w₀).trans hwcomp)
    have hxdeg : (S.filter (G.Adj x)).card ≤ 4 := by
      have hsub : S.filter (G.Adj x) ⊆ (Finset.univ.filter (G.Adj x)).erase w₀ := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨fun h => hw₀S (h ▸ hv.1), hv.2⟩
      have hmw : w₀ ∈ Finset.univ.filter (G.Adj x) := by simp [hwx.symm]
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmw] at h1
      have h5 := hreg x; rw [dg_eq_card] at h5
      omega
    have hdegS : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ 5 := by
      intro v _
      have h1 : (S.filter (G.Adj v)).card ≤ (Finset.univ.filter (G.Adj v)).card :=
        Finset.card_le_card (fun y hy => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy.2)
      have h5 := hreg v; rw [dg_eq_card] at h5
      omega
    have hreachS : ∀ v (hv : v ∈ S), (G.induce (S : Set V)).Reachable ⟨x, hxS⟩ ⟨v, hv⟩ := by
      intro v hvS
      by_cases hvx : v = x
      · subst hvx; exact Reachable.refl _
      · have hvcomp : Hx.connectedComponentMk ⟨v, hvx⟩ = comp := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvS
          rcases hvS with rfl | ⟨_, h⟩
          · exact absurd rfl hvx
          · exact h
        obtain ⟨w, hw, hreach_vw, hwx'⟩ := exists_adj_in_comp_of_connected hconn x v hvx
        have hwcomp : Hx.connectedComponentMk ⟨w, hw⟩ = comp :=
          (ConnectedComponent.eq.mpr hreach_vw).symm.trans hvcomp
        have hwS : w ∈ S := by simp [S, hw, hwcomp]
        obtain ⟨p⟩ := hreach_vw
        have hQ : ∀ y ∈ p.support, y.1 ∈ (S : Set V) := by
          intro y hy
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine Or.inr ⟨y.2, ?_⟩
          have hry : Hx.Reachable ⟨v, hvx⟩ y := ⟨p.takeUntil y hy⟩
          exact (ConnectedComponent.eq.mpr hry).symm.trans hvcomp
        have hvwS : (G.induce (S : Set V)).Reachable ⟨v, hvS⟩ ⟨w, hwS⟩ :=
          induce_reachable_of_walk p hQ
        have hwxS : (G.induce (S : Set V)).Reachable ⟨w, hwS⟩ ⟨x, hxS⟩ :=
          Adj.reachable (show (G.induce (S : Set V)).Adj ⟨w, hwS⟩ ⟨x, hxS⟩ from hwx')
        exact (hvwS.trans hwxS).symm
    obtain ⟨cS, hcS_lt, hcS_prop⟩ := color_induced_low_root5 G S x hxS hreachS hdegS hxdeg
    let k0 : ℕ := cS x
    let perm : ℕ → ℕ := fun k => if k = k0 then 0 else if k = 0 then k0 else k
    have hperm_lt : ∀ k < 5, perm k < 5 := by
      intro k hk; dsimp only [perm]; have := hcS_lt x hxS; split_ifs <;> omega
    have hperm_inj : ∀ a b, perm a = perm b → a = b := by
      intro a b h; dsimp only [perm] at h; split_ifs at h <;> omega
    refine ⟨fun v => perm (cS v), ?_, ?_, ?_, ?_⟩
    · simp only [perm, k0, if_true]
    · intro v hv hvcomp
      exact hperm_lt _ (hcS_lt v (by simp [S, hv, hvcomp]))
    · intro v hv hvcomp hxv h0
      dsimp only at h0
      have hne := hcS_prop x hxS v (by simp [S, hv, hvcomp]) hxv
      have heq : perm (cS v) = perm (cS x) := by rw [h0]; simp [perm, k0]
      exact hne (hperm_inj _ _ heq).symm
    · intro u hu v hv hucomp hvcomp huv heq
      exact hcS_prop u (by simp [S, hu, hucomp]) v (by simp [S, hv, hvcomp]) huv (hperm_inj _ _ heq)
  choose f hf_x hf_lt hf_adjx hf_prop using hcomp_col
  refine ⟨fun v => if hv : v = x then 0 else f (Hx.connectedComponentMk ⟨v, hv⟩) v, ?_, ?_⟩
  · intro v
    by_cases hv : v = x
    · simp [hv]
    · simp only [dif_neg hv]; exact hf_lt _ v hv rfl
  · intro u v huv
    by_cases hu : u = x <;> by_cases hv : v = x
    · subst hu; subst hv; exact absurd huv (G.loopless.irrefl _)
    · subst hu; simp only [dif_neg hv, ↓reduceDIte]
      exact (hf_adjx _ v hv rfl huv).symm
    · subst hv; simp only [dif_neg hu, ↓reduceDIte]
      exact hf_adjx _ u hu rfl huv.symm
    · simp only [dif_neg hu, dif_neg hv]
      have hcomp : Hx.connectedComponentMk ⟨u, hu⟩ = Hx.connectedComponentMk ⟨v, hv⟩ :=
        ConnectedComponent.eq.mpr (Adj.reachable (show Hx.Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv))
      rw [hcomp]
      exact hf_prop _ u hu v hv hcomp rfl huv

private def IsCutComp {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (c : W) (C : Finset W) : Prop :=
  c ∉ C ∧ C.Nonempty ∧ ((Finset.univ.erase c) \ C).Nonempty ∧
  (∀ u ∈ C, ∀ v, H.Adj u v → v ∈ C ∨ v = c)

private lemma cutComp_of_cutVertex {W : Type} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (c : W) (hcut : ¬ (H.induce {w | w ≠ c}).Connected)
    (u₀ : W) (hu₀ : u₀ ≠ c) :
    ∃ C : Finset W, IsCutComp H c C ∧ u₀ ∈ C ∧
      ∀ v, v ∈ C ↔ ∃ hv : v ≠ c, (H.induce {w | w ≠ c}).Reachable ⟨u₀, hu₀⟩ ⟨v, hv⟩ := by
  classical
  set Hc := H.induce {w : W | w ≠ c} with hHc
  have hne : Nonempty {w : W | w ≠ c} := ⟨⟨u₀, hu₀⟩⟩
  have hdis : ∃ w₀ : {w : W | w ≠ c}, ¬ Hc.Reachable ⟨u₀, hu₀⟩ w₀ := by
    by_contra hall
    push Not at hall
    exact hcut ⟨fun a b => (hall a).symm.trans (hall b)⟩
  obtain ⟨⟨w₀, hw₀⟩, hw₀_not⟩ := hdis
  let C : Finset W := Finset.univ.filter (fun v => ∃ hv : v ≠ c, Hc.Reachable ⟨u₀, hu₀⟩ ⟨v, hv⟩)
  refine ⟨C, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; rintro ⟨h, _⟩; exact h rfl
  · exact ⟨u₀, by simp [C, hu₀]⟩
  · refine ⟨w₀, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hw₀, Finset.mem_univ _⟩, ?_⟩⟩
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨_, hr⟩; exact hw₀_not hr
  · intro u hu v huv
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨huc, hreach_u⟩ := hu
    by_cases hvc : v = c
    · exact Or.inr hvc
    · refine Or.inl ?_
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hvc, hreach_u.trans (Adj.reachable (show Hc.Adj ⟨u, huc⟩ ⟨v, hvc⟩ from huv))⟩
  · simp [C, hu₀]
  · intro v; simp [C]

private lemma minimal_cutComp_no_cutVertex {W : Type} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hconn : H.Connected) {c : W} {C : Finset W}
    (hCC : IsCutComp H c C)
    (hmin : ∀ c' C', IsCutComp H c' C' → ¬ (C' ⊂ C)) :
    ∀ x ∈ C, (H.induce {w | w ≠ x}).Connected := by
  classical
  intro x hxC
  by_contra hcut
  have hcx : c ≠ x := fun h => hCC.1 (h ▸ hxC)
  set Hx := H.induce {w : W | w ≠ x} with hHx
  have hout_reach : ∀ w (hw : w ∉ C), Hx.Reachable ⟨w, fun h => hw (h ▸ hxC)⟩ ⟨c, hcx⟩ := by
    intro w hw
    have aux : ∀ a d (p : H.Walk a d) (hd : d = c) (ha : a ∉ C),
        Hx.Reachable ⟨a, fun h => ha (h ▸ hxC)⟩ ⟨c, hcx⟩ := by
      intro a d p
      induction p with
      | nil =>
        intro hd ha
        subst hd
        exact Reachable.refl _
      | @cons a b d hab rest ih =>
        intro hd ha
        by_cases hac : a = c
        · subst hac; exact Reachable.refl _
        · have hb : b ∉ C := by
            intro hbC
            rcases hCC.2.2.2 b hbC a hab.symm with haC | rfl
            · exact ha haC
            · exact hac rfl
          have hstep : Hx.Adj ⟨a, fun h => ha (h ▸ hxC)⟩ ⟨b, fun h => hb (h ▸ hxC)⟩ := hab
          exact (Adj.reachable hstep).trans (ih hd hb)
    obtain ⟨p⟩ := hconn w c
    exact aux w c p rfl hw
  have hne_x : Nonempty {w : W | w ≠ x} := ⟨⟨c, hcx⟩⟩
  have hdis : ∃ u₀ : {w : W | w ≠ x}, ¬ Hx.Reachable u₀ ⟨c, hcx⟩ := by
    by_contra hall
    push Not at hall
    exact hcut ⟨fun a b => (hall a).trans (hall b).symm⟩
  obtain ⟨⟨u₀, hu₀⟩, hu₀_not⟩ := hdis
  obtain ⟨C', hC', _, hC'_iff⟩ := cutComp_of_cutVertex x hcut u₀ hu₀
  have hsub : C' ⊆ C := by
    intro w hw
    by_contra hwC
    obtain ⟨hwx, hreach_u₀w⟩ := (hC'_iff w).mp hw
    exact hu₀_not (hreach_u₀w.trans (hout_reach w hwC))
  have hssub : C' ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hC'.1 (heq ▸ hxC)⟩
  exact hmin x C' hC' hssub

/-- Every `2`-connected `5`-regular graph on `N ≥ 7` vertices has a cherry `x - y - z` with
`¬ G.Adj x z` and `G - {x, z}` connected. -/
private lemma exists_good_cherry5 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : 7 ≤ Fintype.card V)
    (hreg : ∀ v, dg G v = 5) (h2conn : ∀ x : V, (G.induce {v | v ≠ x}).Connected) :
    ∃ y x z : V, x ≠ z ∧ G.Adj y x ∧ G.Adj y z ∧ ¬ G.Adj x z ∧
      (G.induce {v | v ≠ x ∧ v ≠ z}).Connected := by
  classical
  by_cases h3conn : ∀ a b : V, (G.induce {v | v ≠ a ∧ v ≠ b}).Connected
  · by_contra hno
    push Not at hno
    have hcl : ∀ y x z, x ≠ z → G.Adj y x → G.Adj y z → G.Adj x z := by
      intro y x z hxz hyx hyz
      by_contra hnot
      exact hno y x z hxz hyx hyz hnot (h3conn x z)
    have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := hneV
    let K : Finset V := insert v₀ (Finset.univ.filter (G.Adj v₀))
    have hv₀_not : v₀ ∉ Finset.univ.filter (G.Adj v₀) := by simp
    have hKcard : K.card = 6 := by
      rw [Finset.card_insert_of_notMem hv₀_not]
      have h5 := hreg v₀; rw [dg_eq_card] at h5; omega
    have hclosed : ∀ u ∈ K, ∀ w, G.Adj u w → w ∈ K := by
      intro u hu w huw
      rcases Finset.mem_insert.mp hu with rfl | huN
      · exact Finset.mem_insert_of_mem (by simp [huw])
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huN
        have hsub : K.erase u ⊆ Finset.univ.filter (G.Adj u) := by
          intro t ht
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          rcases Finset.mem_insert.mp ht.2 with rfl | htN
          · exact huN.symm
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htN
            exact hcl v₀ u t ht.1.symm huN htN
        have hcard_eq : (K.erase u).card = (Finset.univ.filter (G.Adj u)).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem (by simp [huN])), hKcard]
          have h5 := hreg u; rw [dg_eq_card] at h5; omega
        have heq : K.erase u = Finset.univ.filter (G.Adj u) :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have hw_mem : w ∈ K.erase u := by rw [heq]; simp [huw]
        exact Finset.mem_of_mem_erase hw_mem
    have hex_out : ∃ w : V, w ∉ K := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ K := fun x _ => hall x
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, hKcard] at this
      omega
    obtain ⟨w, hw⟩ := hex_out
    have hstay : ∀ a b : V, G.Walk a b → a ∈ K → b ∈ K := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons x y z hxy _ ih => intro hx; exact ih (hclosed x hx y hxy)
    obtain ⟨p⟩ := hconn v₀ w
    exact hw (hstay v₀ w p (Finset.mem_insert_self _ _))
  push Not at h3conn
  obtain ⟨a, b, hab_cut⟩ := h3conn
  have hab : a ≠ b := by
    rintro rfl
    have heq : {v : V | v ≠ a ∧ v ≠ a} = {v : V | v ≠ a} := by ext v; simp
    rw [heq] at hab_cut
    exact hab_cut (h2conn a)
  let W := {v : V | v ≠ a}
  set H : SimpleGraph W := G.induce W with hH
  have hHconn : H.Connected := h2conn a
  let bW : W := ⟨b, hab.symm⟩
  have hbW_cut : ¬ (H.induce {w : W | w ≠ bW}).Connected := by
    intro hconn_Hb
    apply hab_cut
    have hne : Nonempty {v : V | v ≠ a ∧ v ≠ b} := by
      obtain ⟨⟨⟨v, hva⟩, hvb⟩⟩ := hconn_Hb.nonempty
      exact ⟨⟨v, hva, fun h => hvb (Subtype.ext h)⟩⟩
    refine ⟨fun u v => ?_⟩
    have hu : (⟨u.1, u.2.1⟩ : W) ≠ bW := fun h => u.2.2 (congrArg Subtype.val h)
    have hv : (⟨v.1, v.2.1⟩ : W) ≠ bW := fun h => v.2.2 (congrArg Subtype.val h)
    obtain ⟨p⟩ := hconn_Hb ⟨⟨u.1, u.2.1⟩, hu⟩ ⟨⟨v.1, v.2.1⟩, hv⟩
    have hwalk : ∀ x y : {w : W | w ≠ bW}, (H.induce {w : W | w ≠ bW}).Walk x y →
        (G.induce {v : V | v ≠ a ∧ v ≠ b}).Reachable
          ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩
          ⟨y.1.1, y.1.2, fun h => y.2 (Subtype.ext h)⟩ := by
      intro x y q
      induction q with
      | nil => exact Reachable.refl _
      | @cons x' y' z' hxy _ ih =>
        have hGadj : G.Adj x'.1.1 y'.1.1 := by simpa [hH] using hxy
        exact (Adj.reachable (show (G.induce {v : V | v ≠ a ∧ v ≠ b}).Adj
          ⟨x'.1.1, x'.1.2, fun h => x'.2 (Subtype.ext h)⟩
          ⟨y'.1.1, y'.1.2, fun h => y'.2 (Subtype.ext h)⟩ from hGadj)).trans ih
    exact hwalk _ _ p
  have hex_pair : ∃ p : W × Finset W, IsCutComp H p.1 p.2 := by
    have hex_u : ∃ u : W, u ≠ bW := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ {a, b} := by
        intro v _
        by_cases hva : v = a
        · simp [hva]
        · have := hall ⟨v, hva⟩
          have hvb : v = b := congrArg Subtype.val this
          simp [hvb]
      have := (Finset.card_le_card hsub).trans (Finset.card_le_two)
      rw [Finset.card_univ] at this; omega
    obtain ⟨u₀, hu₀⟩ := hex_u
    obtain ⟨C₀, hC₀, _, _⟩ := cutComp_of_cutVertex bW hbW_cut u₀ hu₀
    exact ⟨(bW, C₀), hC₀⟩
  let Pairs1 : Finset (W × Finset W) := Finset.univ.filter (fun p => IsCutComp H p.1 p.2)
  have hP1ne : Pairs1.Nonempty := by
    obtain ⟨p, hp⟩ := hex_pair
    exact ⟨p, by simp [Pairs1, hp]⟩
  obtain ⟨⟨c₁, C₁⟩, hP1mem, hP1min⟩ := Finset.exists_min_image Pairs1 (fun p => p.2.card) hP1ne
  simp only [Pairs1, Finset.mem_filter, Finset.mem_univ, true_and] at hP1mem
  have hC₁_nocut : ∀ x ∈ C₁, (H.induce {w | w ≠ x}).Connected :=
    minimal_cutComp_no_cutVertex hHconn hP1mem fun c' C' hCC' hss => by
      have hmem : (c', C') ∈ Pairs1 := by simp [Pairs1, hCC']
      have hle := hP1min (c', C') hmem
      have hlt := Finset.card_lt_card hss
      dsimp only at hle; omega
  have hc₁_cut : ¬ (H.induce {w : W | w ≠ c₁}).Connected := by
    intro hconn1
    obtain ⟨u₁, hu₁⟩ := hP1mem.2.1
    obtain ⟨w₁, hw₁⟩ := hP1mem.2.2.1
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true] at hw₁
    have hu₁ne : u₁ ≠ c₁ := fun h => hP1mem.1 (h ▸ hu₁)
    obtain ⟨p⟩ := hconn1 ⟨u₁, hu₁ne⟩ ⟨w₁, hw₁.1⟩
    have hstay : ∀ x y : {w : W | w ≠ c₁}, (H.induce {w : W | w ≠ c₁}).Walk x y →
        x.1 ∈ C₁ → y.1 ∈ C₁ := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons x' y' _ hxy _ ih =>
        intro hxC
        rcases hP1mem.2.2.2 x'.1 hxC y'.1 hxy with hyC | hyc
        · exact ih hyC
        · exact absurd hyc y'.2
    exact hw₁.2 (hstay _ _ p hu₁)
  let Pairs2 : Finset (W × Finset W) :=
    Finset.univ.filter (fun p => IsCutComp H p.1 p.2 ∧ Disjoint p.2 C₁)
  have hP2ne : Pairs2.Nonempty := by
    obtain ⟨w₁, hw₁⟩ := hP1mem.2.2.1
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true] at hw₁
    obtain ⟨C₀, hC₀, _, hC₀_iff⟩ := cutComp_of_cutVertex c₁ hc₁_cut w₁ hw₁.1
    have hdisj : Disjoint C₀ C₁ := by
      rw [Finset.disjoint_left]
      intro u hu0 hu1
      obtain ⟨huc, hreach⟩ := (hC₀_iff u).mp hu0
      obtain ⟨p⟩ := hreach.symm
      have hstay : ∀ x y : {w : W | w ≠ c₁}, (H.induce {w : W | w ≠ c₁}).Walk x y →
          x.1 ∈ C₁ → y.1 ∈ C₁ := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons x' y' _ hxy _ ih =>
          intro hxC
          rcases hP1mem.2.2.2 x'.1 hxC y'.1 hxy with hyC | hyc
          · exact ih hyC
          · exact absurd hyc y'.2
      exact hw₁.2 (hstay _ _ p hu1)
    exact ⟨(c₁, C₀), by simp [Pairs2, hC₀, hdisj]⟩
  obtain ⟨⟨c₂, C₂⟩, hP2mem, hP2min⟩ := Finset.exists_min_image Pairs2 (fun p => p.2.card) hP2ne
  simp only [Pairs2, Finset.mem_filter, Finset.mem_univ, true_and] at hP2mem
  obtain ⟨hC₂_cc, hdisj21⟩ := hP2mem
  have hC₂_nocut : ∀ z ∈ C₂, (H.induce {w | w ≠ z}).Connected :=
    minimal_cutComp_no_cutVertex hHconn hC₂_cc fun c' C' hCC' hss => by
      have hdisj' : Disjoint C' C₁ := Finset.disjoint_of_subset_left hss.subset hdisj21
      have hmem : (c', C') ∈ Pairs2 := by simp [Pairs2, hCC', hdisj']
      have hle := hP2min (c', C') hmem
      have hlt := Finset.card_lt_card hss
      dsimp only at hle; omega
  have hc₁_not_C₂ : c₁ ∉ C₂ := fun h => hc₁_cut (hC₂_nocut c₁ h)
  have hex_adj_a : ∀ c C, IsCutComp H c C → ∃ u ∈ C, G.Adj a u.1 := by
    intro c C hCC
    by_contra hno
    push Not at hno
    obtain ⟨u₀, hu₀⟩ := hCC.2.1
    have hu₀ne : u₀.1 ≠ c.1 := fun h => hCC.1 (Subtype.ext h ▸ hu₀)
    have hane : a ≠ c.1 := c.2.symm
    obtain ⟨p⟩ := (h2conn c.1) ⟨u₀.1, hu₀ne⟩ ⟨a, hane⟩
    have hstay : ∀ x y : {v : V | v ≠ c.1}, (G.induce {v : V | v ≠ c.1}).Walk x y →
        (∃ hxa : x.1 ≠ a, (⟨x.1, hxa⟩ : W) ∈ C) →
        (∃ hya : y.1 ≠ a, (⟨y.1, hya⟩ : W) ∈ C) := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons x' y' _ hxy _ ih =>
        rintro ⟨hxa, hxC⟩
        have hya : y'.1 ≠ a := fun h => hno ⟨x'.1, hxa⟩ hxC (h ▸ hxy.symm)
        have hHad : H.Adj ⟨x'.1, hxa⟩ ⟨y'.1, hya⟩ := hxy
        rcases hCC.2.2.2 _ hxC _ hHad with hyC | hyc
        · exact ih ⟨hya, hyC⟩
        · exact absurd (congrArg Subtype.val hyc) y'.2
    obtain ⟨haa, _⟩ := hstay _ _ p ⟨u₀.2, hu₀⟩
    exact haa rfl
  obtain ⟨x, hxC₁, hax⟩ := hex_adj_a c₁ C₁ hP1mem
  obtain ⟨z, hzC₂, haz⟩ := hex_adj_a c₂ C₂ hC₂_cc
  have hxz : x ≠ z := fun h => Finset.disjoint_left.mp hdisj21 (h ▸ hzC₂) hxC₁
  have hxz_val : x.1 ≠ z.1 := fun h => hxz (Subtype.ext h)
  have hnot_adj : ¬ G.Adj x.1 z.1 := by
    intro hadj
    rcases hP1mem.2.2.2 x hxC₁ z hadj with hz1 | hzc1
    · exact Finset.disjoint_left.mp hdisj21 hzC₂ hz1
    · exact hc₁_not_C₂ (hzc1 ▸ hzC₂)
  have hc₁x : c₁ ≠ x := fun h => hP1mem.1 (h ▸ hxC₁)
  have hc₁z : c₁ ≠ z := fun h => hc₁_not_C₂ (h ▸ hzC₂)
  have hH_xz_reach : ∀ w : W, (hwx : w ≠ x) → (hwz : w ≠ z) →
      (H.induce {u : W | u ≠ x ∧ u ≠ z}).Reachable ⟨w, hwx, hwz⟩ ⟨c₁, hc₁x, hc₁z⟩ := by
    intro w hwx hwz
    by_cases hwC₁ : w ∈ C₁
    · obtain ⟨p⟩ := (hC₁_nocut x hxC₁) ⟨w, hwx⟩ ⟨c₁, hc₁x⟩
      have hne_z_of_in : ∀ t : W, (t ∈ C₁ ∨ t = c₁) → t ≠ z := by
        intro t ht htz
        rcases ht with h1 | h1
        · exact Finset.disjoint_left.mp hdisj21 hzC₂ (htz ▸ h1)
        · exact hc₁z (h1.symm.trans htz)
      have aux : ∀ u v : {t : W | t ≠ x}, (q : (H.induce {t : W | t ≠ x}).Walk u v) →
          v = ⟨c₁, hc₁x⟩ → (hu : u.1 ∈ C₁ ∨ u.1 = c₁) →
          (H.induce {t : W | t ≠ x ∧ t ≠ z}).Reachable
            ⟨u.1, u.2, hne_z_of_in u.1 hu⟩ ⟨c₁, hc₁x, hc₁z⟩ := by
        intro u v q
        induction q with
        | @nil u =>
          intro hv hu
          have huc : u.1 = c₁ := congrArg Subtype.val hv
          have hsub : (⟨u.1, u.2, hne_z_of_in u.1 hu⟩ : {t : W | t ≠ x ∧ t ≠ z}) =
              ⟨c₁, hc₁x, hc₁z⟩ := Subtype.ext huc
          rw [hsub]
        | @cons u' v' w' huv rest ih =>
          intro hw' hu
          by_cases huc : u'.1 = c₁
          · have hsub : (⟨u'.1, u'.2, hne_z_of_in u'.1 hu⟩ : {t : W | t ≠ x ∧ t ≠ z}) =
                ⟨c₁, hc₁x, hc₁z⟩ := Subtype.ext huc
            rw [hsub]
          · have huC : u'.1 ∈ C₁ := hu.resolve_right huc
            have hv : v'.1 ∈ C₁ ∨ v'.1 = c₁ := hP1mem.2.2.2 u'.1 huC v'.1 huv
            exact (Adj.reachable (show (H.induce {t : W | t ≠ x ∧ t ≠ z}).Adj
              ⟨u'.1, u'.2, hne_z_of_in u'.1 hu⟩ ⟨v'.1, v'.2, hne_z_of_in v'.1 hv⟩ from huv)).trans
              (ih hw' hv)
      exact aux ⟨w, hwx⟩ ⟨c₁, hc₁x⟩ p rfl (Or.inl hwC₁)
    · obtain ⟨p⟩ := (hC₂_nocut z hzC₂) ⟨w, hwz⟩ ⟨c₁, hc₁z⟩
      have hne_x_of_out : ∀ t : W, t ∉ C₁ → t ≠ x := fun t ht htx => ht (htx ▸ hxC₁)
      have aux : ∀ u v : {t : W | t ≠ z}, (q : (H.induce {t : W | t ≠ z}).Walk u v) →
          v = ⟨c₁, hc₁z⟩ → (hu : u.1 ∉ C₁) →
          (H.induce {t : W | t ≠ x ∧ t ≠ z}).Reachable
            ⟨u.1, hne_x_of_out u.1 hu, u.2⟩ ⟨c₁, hc₁x, hc₁z⟩ := by
        intro u v q
        induction q with
        | @nil u =>
          intro hv hu
          have huc : u.1 = c₁ := congrArg Subtype.val hv
          have hsub : (⟨u.1, hne_x_of_out u.1 hu, u.2⟩ : {t : W | t ≠ x ∧ t ≠ z}) =
              ⟨c₁, hc₁x, hc₁z⟩ := Subtype.ext huc
          rw [hsub]
        | @cons u' v' w' huv rest ih =>
          intro hw' hu
          by_cases huc : u'.1 = c₁
          · have hsub : (⟨u'.1, hne_x_of_out u'.1 hu, u'.2⟩ : {t : W | t ≠ x ∧ t ≠ z}) =
                ⟨c₁, hc₁x, hc₁z⟩ := Subtype.ext huc
            rw [hsub]
          · have hv : v'.1 ∉ C₁ := by
              intro hvC
              rcases hP1mem.2.2.2 v'.1 hvC u'.1 huv.symm with huC | rfl
              · exact hu huC
              · exact huc rfl
            exact (Adj.reachable (show (H.induce {t : W | t ≠ x ∧ t ≠ z}).Adj
              ⟨u'.1, hne_x_of_out u'.1 hu, u'.2⟩ ⟨v'.1, hne_x_of_out v'.1 hv, v'.2⟩ from huv)).trans
              (ih hw' hv)
      exact aux ⟨w, hwz⟩ ⟨c₁, hc₁z⟩ p rfl hwC₁
  refine ⟨a, x.1, z.1, hxz_val, hax, haz, hnot_adj, ?_⟩
  have hc₁_mem : c₁.1 ≠ x.1 ∧ c₁.1 ≠ z.1 :=
    ⟨fun h => hc₁x (Subtype.ext h), fun h => hc₁z (Subtype.ext h)⟩
  have hne_Gxz : Nonempty {v : V | v ≠ x.1 ∧ v ≠ z.1} := ⟨⟨c₁.1, hc₁_mem⟩⟩
  have hreach_c₁ : ∀ v : {v : V | v ≠ x.1 ∧ v ≠ z.1},
      (G.induce {v : V | v ≠ x.1 ∧ v ≠ z.1}).Reachable v ⟨c₁.1, hc₁_mem⟩ := by
    have hlift : ∀ w : W, (hwx : w ≠ x) → (hwz : w ≠ z) →
        (G.induce {v : V | v ≠ x.1 ∧ v ≠ z.1}).Reachable
          ⟨w.1, fun h => hwx (Subtype.ext h), fun h => hwz (Subtype.ext h)⟩ ⟨c₁.1, hc₁_mem⟩ := by
      intro w hwx hwz
      obtain ⟨p⟩ := hH_xz_reach w hwx hwz
      have aux : ∀ u v : {t : W | t ≠ x ∧ t ≠ z},
          (H.induce {t : W | t ≠ x ∧ t ≠ z}).Walk u v →
          (G.induce {t : V | t ≠ x.1 ∧ t ≠ z.1}).Reachable
            ⟨u.1.1, fun h => u.2.1 (Subtype.ext h), fun h => u.2.2 (Subtype.ext h)⟩
            ⟨v.1.1, fun h => v.2.1 (Subtype.ext h), fun h => v.2.2 (Subtype.ext h)⟩ := by
        intro u v q
        induction q with
        | nil => exact Reachable.refl _
        | @cons u' v' _ huv _ ih =>
          have hGadj : G.Adj u'.1.1 v'.1.1 := by simpa [hH] using huv
          exact (Adj.reachable (show (G.induce {t : V | t ≠ x.1 ∧ t ≠ z.1}).Adj
            ⟨u'.1.1, fun h => u'.2.1 (Subtype.ext h), fun h => u'.2.2 (Subtype.ext h)⟩
            ⟨v'.1.1, fun h => v'.2.1 (Subtype.ext h), fun h => v'.2.2 (Subtype.ext h)⟩
            from hGadj)).trans ih
      exact aux _ _ p
    intro ⟨v, hvx, hvz⟩
    by_cases hva : v = a
    · subst hva
      have hex_nb : ∃ u, G.Adj v u ∧ u ≠ x.1 ∧ u ≠ z.1 := by
        by_contra hno
        push Not at hno
        have hsub : Finset.univ.filter (G.Adj v) ⊆ {x.1, z.1} := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          by_cases h1 : u = x.1
          · simp [h1]
          · simp [hno u hu h1]
        have h1 := (Finset.card_le_card hsub).trans Finset.card_le_two
        have h5 := hreg v; rw [dg_eq_card] at h5
        omega
      obtain ⟨u, hvu, hux, huz⟩ := hex_nb
      have hua : u ≠ v := (G.ne_of_adj hvu).symm
      have hstep : (G.induce {t : V | t ≠ x.1 ∧ t ≠ z.1}).Adj
          ⟨v, hvx, hvz⟩ ⟨u, hux, huz⟩ := hvu
      exact (Adj.reachable hstep).trans
        (hlift ⟨u, hua⟩ (fun h => hux (congrArg Subtype.val h))
          (fun h => huz (congrArg Subtype.val h)))
    · exact hlift ⟨v, hva⟩ (fun h => hvx (congrArg Subtype.val h))
        (fun h => hvz (congrArg Subtype.val h))
  exact ⟨fun u v => (hreach_c₁ u).trans (hreach_c₁ v).symm⟩

/-- Brooks' theorem for connected `5`-regular graphs on at least `7` vertices. -/
private theorem brooks_five {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : 7 ≤ Fintype.card V)
    (hreg : ∀ v, dg G v = 5) :
    ∃ c : V → ℕ, (∀ v, c v < 5) ∧ ∀ u v, G.Adj u v → c u ≠ c v := by
  classical
  by_cases h2conn : ∀ x : V, (G.induce {v | v ≠ x}).Connected
  · obtain ⟨y, x, z, hxz, hyx, hyz, hnot_adj, hconn_xz⟩ :=
      exists_good_cherry5 G hconn hcard hreg h2conn
    set T : Finset V := (Finset.univ.erase x).erase z with hT
    have hyx' : y ≠ x := G.ne_of_adj hyx
    have hyz' : y ≠ z := G.ne_of_adj hyz
    have hyT : y ∈ T := Finset.mem_erase.mpr ⟨hyz', Finset.mem_erase.mpr ⟨hyx', Finset.mem_univ _⟩⟩
    have hT_eq : (T : Set V) = {v : V | v ≠ x ∧ v ≠ z} := by
      ext v; simp [hT]
    have hreachT : ∀ v (hv : v ∈ T), (G.induce (T : Set V)).Reachable ⟨y, hyT⟩ ⟨v, hv⟩ := by
      intro v hv
      have hv' : v ≠ x ∧ v ≠ z := by
        have h1 : v ∈ (T : Set V) := hv
        rw [hT_eq] at h1; exact h1
      have hy' : y ≠ x ∧ y ≠ z := ⟨hyx', hyz'⟩
      obtain ⟨p⟩ := hconn_xz ⟨y, hy'⟩ ⟨v, hv'⟩
      have hQ : ∀ t ∈ p.support, t.1 ∈ (T : Set V) := fun t _ => by
        rw [hT_eq]; exact t.2
      exact induce_reachable_of_walk p hQ
    have hc₀ : ∀ u ∉ T, ∀ v ∉ T, G.Adj u v → (0 : ℕ) ≠ 0 := by
      intro u hu v hv huv
      exfalso
      have hu' : u = x ∨ u = z := by
        by_contra h; push Not at h
        exact hu (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ _⟩⟩)
      have hv' : v = x ∨ v = z := by
        by_contra h; push Not at h
        exact hv (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ _⟩⟩)
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact G.loopless.irrefl _ huv
      · exact hnot_adj huv
      · exact hnot_adj huv.symm
      · exact G.loopless.irrefl _ huv
    obtain ⟨c, hc_out, hc_lt, hc_prop⟩ := color_connected_to_root5 G y T.card T rfl hyT hreachT
      (fun v _ _ => (hreg v).le) (fun _ => 0) hc₀
    have hxT : x ∉ T := by simp [hT]
    have hzT : z ∉ T := by simp [hT]
    have hcx : c x = 0 := hc_out x hxT
    have hcz : c z = 0 := hc_out z hzT
    set Ny := Finset.univ.filter (G.Adj y) with hNy
    have himg_eq : (Ny.erase z).image c = Ny.image c := by
      apply Finset.Subset.antisymm
      · exact Finset.image_subset_image (Finset.erase_subset z Ny)
      · intro k hk
        rcases Finset.mem_image.mp hk with ⟨v, hv, rfl⟩
        by_cases hvz : v = z
        · subst hvz
          exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxz, by simp [hNy, hyx]⟩,
            hcx.trans hcz.symm⟩
        · exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hvz, hv⟩, rfl⟩
    have hforb : ((Ny.image c).filter (· < 5)).card < 5 := by
      have h1 : ((Ny.image c).filter (· < 5)).card ≤ ((Ny.erase z).image c).card := by
        rw [← himg_eq]; exact Finset.card_filter_le _ _
      have h2 := h1.trans (Finset.card_image_le (s := Ny.erase z) (f := c))
      have hmz : z ∈ Ny := by simp [hNy, hyz]
      rw [Finset.card_erase_of_mem hmz] at h2
      have h5 := hreg y; rw [dg_eq_card, ← hNy] at h5
      omega
    obtain ⟨col, hcol5, hcol_not⟩ := exists_avoid5 (Ny.image c) hforb
    have hcol_ne : ∀ v, G.Adj y v → col ≠ c v := by
      intro v hv h
      exact hcol_not (Finset.mem_image.mpr ⟨v, by simp [hNy, hv], h.symm⟩)
    refine ⟨Function.update c y col, ?_, ?_⟩
    · intro v
      by_cases hvy : v = y
      · subst hvy; simp [hcol5]
      · simp only [Function.update_of_ne hvy]
        by_cases hvT : v ∈ T
        · exact hc_lt v hvT hvy
        · rw [hc_out v hvT]; omega
    · intro u v huv
      by_cases hu : u = y <;> by_cases hv : v = y
      · subst hu; subst hv; exact absurd huv (G.loopless.irrefl _)
      · subst hu; simp only [Function.update_self, Function.update_of_ne hv]; exact hcol_ne v huv
      · subst hv; simp only [Function.update_self, Function.update_of_ne hu]
        exact (hcol_ne u huv.symm).symm
      · simp only [Function.update_of_ne hu, Function.update_of_ne hv]
        exact hc_prop u v huv hu hv
  · push Not at h2conn
    obtain ⟨x, hcut⟩ := h2conn
    exact brooks_five_cut_vertex G hconn hreg x hcut

-- ============================================================================
-- Section 3: 7-total colouring of connected 5-regular graphs on Fin n (n ≥ 7)
-- ============================================================================

private theorem five_regular_total_col (h1 : H1) (h2 : H2)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hn7 : 7 ≤ n) (hreg : G.IsRegularOfDegree 5) :
    ∃ (cv : Fin n → Fin 7) (ce : G.edgeSet → Fin 7), IsTotalColoring G cv ce := by
  classical
  obtain ⟨M₅, M₆, hM₅e, hM₅m, hM₆e, hM₆m, hdisj, hcov, hind5, hind6⟩ := h1 n G hconn hreg
  obtain ⟨c5, hc5_lt, hc5_prop⟩ := brooks_five G hconn (by rw [Fintype.card_fin]; exact hn7)
    (fun v => by rw [dg_eq_degree]; exact hreg v)
  let b : Fin n → Fin 6 := fun v =>
    if (∃ e ∈ M₅, v ∈ e) ∧ (∃ e ∈ M₆, v ∈ e) then ⟨c5 v, by have := hc5_lt v; omega⟩
    else ⟨5, by omega⟩
  set H := G.deleteEdges ((M₅ ∪ M₆ : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) with hH
  have adjH : ∀ x y, H.Adj x y ↔ G.Adj x y ∧ s(x, y) ∉ M₅ ∧ s(x, y) ∉ M₆ := by
    intro x y
    simp only [hH, deleteEdges_adj, Finset.mem_coe, Finset.mem_union, not_or]
  have hb_prop : ∀ u v, H.Adj u v → (b u).val < 5 → b u ≠ b v := by
    intro u v huv hbu heq
    have huvG : G.Adj u v := ((adjH u v).mp huv).1
    have hval : (b u).val = (b v).val := congrArg Fin.val heq
    by_cases hu : (∃ e ∈ M₅, u ∈ e) ∧ (∃ e ∈ M₆, u ∈ e)
    · have hbu_eq : (b u).val = c5 u := by simp [b, hu]
      rw [hbu_eq] at hval
      by_cases hv : (∃ e ∈ M₅, v ∈ e) ∧ (∃ e ∈ M₆, v ∈ e)
      · have hbv_eq : (b v).val = c5 v := by simp [b, hv]
        rw [hbv_eq] at hval
        exact hc5_prop u v huvG hval
      · have hbv_eq : (b v).val = 5 := by simp [b, hv]
        rw [hbv_eq] at hval
        have := hc5_lt u; omega
    · have hbu_eq : (b u).val = 5 := by simp [b, hu]
      omega
  have hb_deg : ∀ z, H.degree z + (if (b z).val < 5 then 1 else 0) ≤ 4 := by
    intro z
    rw [← dg_eq_degree]
    by_cases hz5 : ∃ e ∈ M₅, z ∈ e
    · by_cases hz6 : ∃ e ∈ M₆, z ∈ e
      · obtain ⟨e5, he5, hze5⟩ := hz5
        obtain ⟨e6, he6, hze6⟩ := hz6
        obtain ⟨w5, rfl⟩ := Sym2.mem_iff_exists.mp hze5
        obtain ⟨w6, rfl⟩ := Sym2.mem_iff_exists.mp hze6
        have hzw5 : G.Adj z w5 := hM₅e _ he5
        have hzw6 : G.Adj z w6 := hM₆e _ he6
        have hwne : w5 ≠ w6 := fun h => Finset.disjoint_left.mp hdisj he5 (h ▸ he6)
        have hlt := dg_erase_two (show H ≤ G from deleteEdges_le _) hzw5 hzw6 hwne
          (fun h => ((adjH z w5).mp h).2.1 he5) (fun h => ((adjH z w6).mp h).2.2 he6)
        have h5 : dg G z = 5 := by rw [dg_eq_degree]; exact hreg z
        split_ifs <;> omega
      · obtain ⟨e5, he5, hze5⟩ := hz5
        obtain ⟨w5, rfl⟩ := Sym2.mem_iff_exists.mp hze5
        have hzw5 : G.Adj z w5 := hM₅e _ he5
        have hlt := dg_erase_one (show H ≤ G from deleteEdges_le _) hzw5
          (fun h => ((adjH z w5).mp h).2.1 he5)
        have h5 : dg G z = 5 := by rw [dg_eq_degree]; exact hreg z
        have hbz : ¬ (b z).val < 5 := by
          dsimp only [b]; rw [if_neg (fun h => hz6 h.2)]; simp
        rw [if_neg hbz]
        omega
    · have hz6 : ∃ e ∈ M₆, z ∈ e := (hcov z).resolve_left hz5
      obtain ⟨e6, he6, hze6⟩ := hz6
      obtain ⟨w6, rfl⟩ := Sym2.mem_iff_exists.mp hze6
      have hzw6 : G.Adj z w6 := hM₆e _ he6
      have hlt := dg_erase_one (show H ≤ G from deleteEdges_le _) hzw6
        (fun h => ((adjH z w6).mp h).2.2 he6)
      have h5 : dg G z = 5 := by rw [dg_eq_degree]; exact hreg z
      have hbz : ¬ (b z).val < 5 := by
        dsimp only [b]; rw [if_neg (fun h => hz5 h.1)]; simp
      rw [if_neg hbz]
      omega
  obtain ⟨ceH, hceH_prop, hceH_avoid⟩ := h2 n H b hb_prop hb_deg
  let cv : Fin n → Fin 7 := fun v =>
    if (∃ e ∈ M₅, v ∈ e) then
      if (∃ e ∈ M₆, v ∈ e) then ⟨c5 v, by have := hc5_lt v; omega⟩ else ⟨6, by omega⟩
    else ⟨5, by omega⟩
  have hcv_both : ∀ v, (∃ e ∈ M₅, v ∈ e) → (∃ e ∈ M₆, v ∈ e) → (cv v).val = c5 v := by
    intro v h5 h6; dsimp only [cv]; rw [if_pos h5, if_pos h6]
  have hcv_only5 : ∀ v, (∃ e ∈ M₅, v ∈ e) → ¬ (∃ e ∈ M₆, v ∈ e) → (cv v).val = 6 := by
    intro v h5 h6; dsimp only [cv]; rw [if_pos h5, if_neg h6]
  have hcv_not5 : ∀ v, ¬ (∃ e ∈ M₅, v ∈ e) → (cv v).val = 5 := by
    intro v h5; dsimp only [cv]; rw [if_neg h5]
  have hmemH : ∀ e : G.edgeSet, e.1 ∉ M₅ → e.1 ∉ M₆ → e.1 ∈ H.edgeSet := by
    rintro ⟨e, he⟩ h5 h6
    induction e using Sym2.ind with
    | _ x y => exact (adjH x y).mpr ⟨he, h5, h6⟩
  let ce : G.edgeSet → Fin 7 := fun e =>
    if h5 : e.1 ∈ M₅ then ⟨5, by omega⟩
    else if h6 : e.1 ∈ M₆ then ⟨6, by omega⟩
    else ⟨(ceH ⟨e.1, hmemH e h5 h6⟩).val, by omega⟩
  have hce_5 : ∀ e : G.edgeSet, e.1 ∈ M₅ → (ce e).val = 5 := by
    intro e h5; dsimp only [ce]; rw [dif_pos h5]
  have hce_6 : ∀ e : G.edgeSet, e.1 ∉ M₅ → e.1 ∈ M₆ → (ce e).val = 6 := by
    intro e h5 h6; dsimp only [ce]; rw [dif_neg h5, dif_pos h6]
  have hce_H : ∀ (e : G.edgeSet) (h5 : e.1 ∉ M₅) (h6 : e.1 ∉ M₆),
      (ce e).val = (ceH ⟨e.1, hmemH e h5 h6⟩).val := by
    intro e h5 h6; dsimp only [ce]; rw [dif_neg h5, dif_neg h6]
  refine ⟨cv, ce, ?_, ?_, ?_⟩
  · intro u v huv hcol
    have hval : (cv u).val = (cv v).val := congrArg Fin.val hcol
    by_cases hu5 : ∃ e ∈ M₅, u ∈ e <;> by_cases hv5 : ∃ e ∈ M₅, v ∈ e
    · by_cases hu6 : ∃ e ∈ M₆, u ∈ e <;> by_cases hv6 : ∃ e ∈ M₆, v ∈ e
      · rw [hcv_both u hu5 hu6, hcv_both v hv5 hv6] at hval
        exact hc5_prop u v huv hval
      · rw [hcv_both u hu5 hu6, hcv_only5 v hv5 hv6] at hval
        have := hc5_lt u; omega
      · rw [hcv_only5 u hu5 hu6, hcv_both v hv5 hv6] at hval
        have := hc5_lt v; omega
      · rcases hind6 u v huv with h | h
        · exact hu6 h
        · exact hv6 h
    · rw [hcv_not5 v hv5] at hval
      by_cases hu6 : ∃ e ∈ M₆, u ∈ e
      · rw [hcv_both u hu5 hu6] at hval
        have := hc5_lt u; omega
      · rw [hcv_only5 u hu5 hu6] at hval; omega
    · rw [hcv_not5 u hu5] at hval
      by_cases hv6 : ∃ e ∈ M₆, v ∈ e
      · rw [hcv_both v hv5 hv6] at hval
        have := hc5_lt v; omega
      · rw [hcv_only5 v hv5 hv6] at hval; omega
    · rcases hind5 u v huv with h | h
      · exact hu5 h
      · exact hv5 h
  · rintro e f hef ⟨v, hve, hvf⟩ hcol
    have hval : (ce e).val = (ce f).val := congrArg Fin.val hcol
    by_cases he5 : e.1 ∈ M₅ <;> by_cases hf5 : f.1 ∈ M₅
    · exact hef (Subtype.ext (hM₅m e.1 he5 f.1 hf5 v hve hvf))
    · rw [hce_5 e he5] at hval
      by_cases hf6 : f.1 ∈ M₆
      · rw [hce_6 f hf5 hf6] at hval; omega
      · rw [hce_H f hf5 hf6] at hval
        have := (ceH ⟨f.1, hmemH f hf5 hf6⟩).isLt; omega
    · rw [hce_5 f hf5] at hval
      by_cases he6 : e.1 ∈ M₆
      · rw [hce_6 e he5 he6] at hval; omega
      · rw [hce_H e he5 he6] at hval
        have := (ceH ⟨e.1, hmemH e he5 he6⟩).isLt; omega
    · by_cases he6 : e.1 ∈ M₆ <;> by_cases hf6 : f.1 ∈ M₆
      · exact hef (Subtype.ext (hM₆m e.1 he6 f.1 hf6 v hve hvf))
      · rw [hce_6 e he5 he6, hce_H f hf5 hf6] at hval
        have := (ceH ⟨f.1, hmemH f hf5 hf6⟩).isLt; omega
      · rw [hce_H e he5 he6, hce_6 f hf5 hf6] at hval
        have := (ceH ⟨e.1, hmemH e he5 he6⟩).isLt; omega
      · rw [hce_H e he5 he6, hce_H f hf5 hf6] at hval
        have hneH : (⟨e.1, hmemH e he5 he6⟩ : H.edgeSet) ≠ ⟨f.1, hmemH f hf5 hf6⟩ :=
          fun h => hef (Subtype.ext (congrArg (fun x : H.edgeSet => x.1) h))
        exact hceH_prop _ _ hneH ⟨v, hve, hvf⟩ (Fin.ext hval)
  · intro e v hve hcol
    have hval : (ce e).val = (cv v).val := congrArg Fin.val hcol
    by_cases he5 : e.1 ∈ M₅
    · rw [hce_5 e he5] at hval
      have hv5 : ∃ e' ∈ M₅, v ∈ e' := ⟨e.1, he5, hve⟩
      by_cases hv6 : ∃ e' ∈ M₆, v ∈ e'
      · rw [hcv_both v hv5 hv6] at hval
        have := hc5_lt v; omega
      · rw [hcv_only5 v hv5 hv6] at hval; omega
    · by_cases he6 : e.1 ∈ M₆
      · rw [hce_6 e he5 he6] at hval
        have hv6 : ∃ e' ∈ M₆, v ∈ e' := ⟨e.1, he6, hve⟩
        by_cases hv5 : ∃ e' ∈ M₅, v ∈ e'
        · rw [hcv_both v hv5 hv6] at hval
          have := hc5_lt v; omega
        · rw [hcv_not5 v hv5] at hval; omega
      · rw [hce_H e he5 he6] at hval
        have hlt := (ceH ⟨e.1, hmemH e he5 he6⟩).isLt
        by_cases hv5 : ∃ e' ∈ M₅, v ∈ e'
        · by_cases hv6 : ∃ e' ∈ M₆, v ∈ e'
          · rw [hcv_both v hv5 hv6] at hval
            have hav := hceH_avoid ⟨e.1, hmemH e he5 he6⟩ v hve
            have hbv : (b v).val = c5 v := by dsimp only [b]; rw [if_pos ⟨hv5, hv6⟩]
            omega
          · rw [hcv_only5 v hv5 hv6] at hval; omega
        · rw [hcv_not5 v hv5] at hval; omega

-- ============================================================================
-- Section 4: `Fin 6` explicit colouring and deficit-doubling on `Fin (2 * n)`
-- ============================================================================

/-- Explicit `7`-total colouring for any simple graph on `Fin 6`. -/
private lemma fin6_total_col (G : SimpleGraph (Fin 6)) :
    ∃ (cv : Fin 6 → Fin 7) (ce : G.edgeSet → Fin 7), IsTotalColoring G cv ce := by
  let cv : Fin 6 → Fin 7 := fun v => ⟨(2 * v.val) % 7, by omega⟩
  let ce : G.edgeSet → Fin 7 := fun e =>
    Sym2.lift ⟨fun u v : Fin 6 => (⟨(u.val + v.val) % 7, by omega⟩ : Fin 7),
      fun u v => by apply Fin.ext; dsimp only; rw [Nat.add_comm]⟩ e.1
  refine ⟨cv, ce, ?_, ?_, ?_⟩
  · intro u v huv hcol
    have hne : u.val ≠ v.val := fun h => G.ne_of_adj huv (Fin.ext h)
    have hval : (2 * u.val) % 7 = (2 * v.val) % 7 := congrArg Fin.val hcol
    omega
  · rintro ⟨e, he⟩ ⟨f, hf⟩ hef ⟨v, hve, hvf⟩ hcol
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvf
    have huw : u.val ≠ w.val := fun h =>
      hef (Subtype.ext (congrArg (fun t => s(v, t)) (Fin.ext h)))
    have hval : (v.val + u.val) % 7 = (v.val + w.val) % 7 := congrArg Fin.val hcol
    omega
  · rintro ⟨e, he⟩ v hve hcol
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
    have hvu : v.val ≠ u.val := fun h => G.ne_of_adj he (Fin.ext h)
    have hval : (v.val + u.val) % 7 = (2 * v.val) % 7 := congrArg Fin.val hcol
    omega

/-- Double cover linking twin vertices of degree `< 5`. -/
private def doubleCover5 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    SimpleGraph (Fin n ⊕ Fin n) where
  Adj
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr u, Sum.inr v => G.Adj u v
    | Sum.inl u, Sum.inr v => u = v ∧ G.degree u < 5
    | Sum.inr u, Sum.inl v => u = v ∧ G.degree u < 5
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact h.symm
    · exact ⟨h.1.symm, h.1 ▸ h.2⟩
    · exact ⟨h.1.symm, h.1 ▸ h.2⟩
    · exact h.symm⟩
  loopless := ⟨by
    rintro (u | u) h
    · exact G.loopless.irrefl u h
    · exact G.loopless.irrefl u h⟩

private lemma doubleCover5_connected {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) {v₀ : Fin n} (hv₀ : G.degree v₀ < 5) :
    (doubleCover5 G).Connected := by
  have hne : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl v₀⟩
  have hlift_l : ∀ u v : Fin n, (doubleCover5 G).Reachable (Sum.inl u) (Sum.inl v) := by
    intro u v
    obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b _ hab _ ih =>
      exact (Adj.reachable (show (doubleCover5 G).Adj (Sum.inl a) (Sum.inl b) from hab)).trans ih
  have hlift_r : ∀ u v : Fin n, (doubleCover5 G).Reachable (Sum.inr u) (Sum.inr v) := by
    intro u v
    obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b _ hab _ ih =>
      exact (Adj.reachable (show (doubleCover5 G).Adj (Sum.inr a) (Sum.inr b) from hab)).trans ih
  have hbridge : (doubleCover5 G).Reachable (Sum.inl v₀) (Sum.inr v₀) :=
    Adj.reachable (show (doubleCover5 G).Adj (Sum.inl v₀) (Sum.inr v₀) from ⟨rfl, hv₀⟩)
  refine ⟨fun x y => ?_⟩
  cases x with
  | inl u =>
    cases y with
    | inl v => exact hlift_l u v
    | inr v => exact ((hlift_l u v₀).trans hbridge).trans (hlift_r v₀ v)
  | inr u =>
    cases y with
    | inl v => exact ((hlift_r u v₀).trans hbridge.symm).trans (hlift_l v₀ v)
    | inr v => exact hlift_r u v

private lemma doubleCover5_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n ⊕ Fin n) :
    dg (doubleCover5 G) x =
      G.degree (Sum.elim id id x) + (if G.degree (Sum.elim id id x) < 5 then 1 else 0) := by
  have hd : ∀ u : Fin n, dg G u = G.degree u := dg_eq_degree G
  cases x with
  | inl u =>
    dsimp only [Sum.elim_inl, id_eq]
    have hcard_eq : dg (doubleCover5 G) (Sum.inl u) =
        G.degree u + (if G.degree u < 5 then 1 else 0) := by
      let B : Finset (Fin n ⊕ Fin n) := if G.degree u < 5 then {Sum.inr u} else ∅
      have hB : B.card = if G.degree u < 5 then 1 else 0 := by
        dsimp only [B]; split_ifs <;> simp
      classical
      rw [dg_eq_card]
      let A : Finset (Fin n ⊕ Fin n) := (Finset.univ.filter (G.Adj u)).image Sum.inl
      have heq : Finset.univ.filter ((doubleCover5 G).Adj (Sum.inl u)) = A ∪ B := by
        ext (v | v)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Sum.inl.injEq, exists_eq_right, A, B]
          change G.Adj u v ↔ G.Adj u v ∨ Sum.inl v ∈ (if G.degree u < 5 then {Sum.inr u} else ∅)
          split_ifs <;> simp
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, reduceCtorEq, and_false, exists_false, false_or, A, B]
          change (u = v ∧ G.degree u < 5) ↔ Sum.inr v ∈ (if G.degree u < 5 then {Sum.inr u} else ∅)
          split_ifs with hlt <;> simp [hlt, eq_comm]
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro y hyA hyB
        rcases Finset.mem_image.mp hyA with ⟨w, _, rfl⟩
        dsimp only [B] at hyB
        split_ifs at hyB <;> simp at hyB
      rw [heq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective, ← dg_eq_card, hd u, hB]
    exact hcard_eq
  | inr u =>
    dsimp only [Sum.elim_inr, id_eq]
    have hcard_eq : dg (doubleCover5 G) (Sum.inr u) =
        G.degree u + (if G.degree u < 5 then 1 else 0) := by
      let B : Finset (Fin n ⊕ Fin n) := if G.degree u < 5 then {Sum.inl u} else ∅
      have hB : B.card = if G.degree u < 5 then 1 else 0 := by
        dsimp only [B]; split_ifs <;> simp
      classical
      rw [dg_eq_card]
      let A : Finset (Fin n ⊕ Fin n) := (Finset.univ.filter (G.Adj u)).image Sum.inr
      have heq : Finset.univ.filter ((doubleCover5 G).Adj (Sum.inr u)) = A ∪ B := by
        ext (v | v)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, reduceCtorEq, and_false, exists_false, false_or, A, B]
          change (u = v ∧ G.degree u < 5) ↔ Sum.inl v ∈ (if G.degree u < 5 then {Sum.inl u} else ∅)
          split_ifs with hlt <;> simp [hlt, eq_comm]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Sum.inr.injEq, exists_eq_right, A, B]
          change G.Adj u v ↔ G.Adj u v ∨ Sum.inr v ∈ (if G.degree u < 5 then {Sum.inl u} else ∅)
          split_ifs <;> simp
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro y hyA hyB
        rcases Finset.mem_image.mp hyA with ⟨w, _, rfl⟩
        dsimp only [B] at hyB
        split_ifs at hyB <;> simp at hyB
      rw [heq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inr_injective, ← dg_eq_card, hd u, hB]
    exact hcard_eq

private lemma doubleCover5_pullback {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : ∃ (cv : Fin n ⊕ Fin n → Fin 7) (ce : (doubleCover5 G).edgeSet → Fin 7),
      IsTotalColoring (doubleCover5 G) cv ce) :
    ∃ (cv : Fin n → Fin 7) (ce : G.edgeSet → Fin 7), IsTotalColoring G cv ce := by
  obtain ⟨cv', ce', h1, h2, h3⟩ := h
  have hmap : ∀ e : G.edgeSet, Sym2.map Sum.inl e.1 ∈ (doubleCover5 G).edgeSet := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact he
  refine ⟨fun v => cv' (Sum.inl v), fun e => ce' ⟨Sym2.map Sum.inl e.1, hmap e⟩, ?_, ?_, ?_⟩
  · intro u v huv
    exact h1 (Sum.inl u) (Sum.inl v) huv
  · rintro e f hef ⟨v, hve, hvf⟩
    refine h2 ⟨Sym2.map Sum.inl e.1, hmap e⟩ ⟨Sym2.map Sum.inl f.1, hmap f⟩ ?_ ?_
    · intro heq
      apply hef
      apply Subtype.ext
      exact Sym2.map.injective Sum.inl_injective (congrArg Subtype.val heq)
    · exact ⟨Sum.inl v, Sym2.mem_map.mpr ⟨v, hve, rfl⟩, Sym2.mem_map.mpr ⟨v, hvf, rfl⟩⟩
  · intro e v hve
    exact h3 ⟨Sym2.map Sum.inl e.1, hmap e⟩ (Sum.inl v) (Sym2.mem_map.mpr ⟨v, hve, rfl⟩)

private lemma iso_pullback_total7 {V W : Type} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G')
    (h : ∃ (cv : W → Fin 7) (ce : G'.edgeSet → Fin 7), IsTotalColoring G' cv ce) :
    ∃ (cv : V → Fin 7) (ce : G.edgeSet → Fin 7), IsTotalColoring G cv ce := by
  obtain ⟨cv', ce', h1, h2, h3⟩ := h
  refine ⟨fun v => cv' (φ v), fun e => ce' (φ.mapEdgeSet e), ?_, ?_, ?_⟩
  · intro u v huv
    exact h1 (φ u) (φ v) (φ.map_adj_iff.mpr huv)
  · rintro e f hef ⟨v, hve, hvf⟩
    refine h2 (φ.mapEdgeSet e) (φ.mapEdgeSet f) (fun heq => hef (φ.mapEdgeSet.injective heq)) ?_
    exact ⟨φ v, Sym2.mem_map.mpr ⟨v, hve, rfl⟩, Sym2.mem_map.mpr ⟨v, hvf, rfl⟩⟩
  · intro e v hve
    exact h3 (φ.mapEdgeSet e) (φ v) (Sym2.mem_map.mpr ⟨v, hve, rfl⟩)

private lemma iso_degree_eq {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (φ : G ≃g G') (v : V) : G.degree v = G'.degree (φ v) := by
  rw [← G.card_neighborSet_eq_degree, ← G'.card_neighborSet_eq_degree]
  exact Fintype.card_congr (φ.mapNeighborSet v)

/-- One deficit-raising doubling step on `Fin n` producing a connected graph on `Fin (n + n)`. -/
private lemma double_step_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) {v₀ : Fin n} (hv₀ : G.degree v₀ < 5) :
    ∃ (G' : SimpleGraph (Fin (n + n))) (_ : DecidableRel G'.Adj),
      G'.Connected ∧
      (∀ x : Fin (n + n), ∃ u : Fin n,
        G'.degree x = G.degree u + (if G.degree u < 5 then 1 else 0)) ∧
      ((∃ (cv : Fin (n + n) → Fin 7) (ce : G'.edgeSet → Fin 7), IsTotalColoring G' cv ce) →
        ∃ (cv : Fin n → Fin 7) (ce : G.edgeSet → Fin 7), IsTotalColoring G cv ce) := by
  classical
  let e : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  let G' : SimpleGraph (Fin (n + n)) := (doubleCover5 G).comap e.symm
  let φ : G' ≃g doubleCover5 G := SimpleGraph.Iso.comap e.symm (doubleCover5 G)
  have hconn' : G'.Connected := φ.connected_iff.mpr (doubleCover5_connected G hconn hv₀)
  refine ⟨G', inferInstance, hconn', ?_, ?_⟩
  · intro x
    refine ⟨Sum.elim id id (φ x), ?_⟩
    rw [iso_degree_eq φ x, ← dg_eq_degree]
    exact doubleCover5_degree G (φ x)
  · intro hcol
    exact doubleCover5_pullback G (iso_pullback_total7 φ.symm hcol)

/-- Any connected graph on `Fin n` with `n ≥ 7` and all degrees in `[d, 5]` admits a `7`-total
colouring given `H1` and `H2`. -/
private lemma total_col_of_deficit (h1 : H1) (h2 : H2) :
    ∀ (k : ℕ) (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → 7 ≤ n → (∀ v, G.degree v ≤ 5) → (∀ v, 5 ≤ G.degree v + k) →
        ∃ (cv : Fin n → Fin 7) (ce : G.edgeSet → Fin 7), IsTotalColoring G cv ce := by
  intro k
  induction k with
  | zero =>
    intro n G _ hconn hn7 hup hlo
    have hreg : G.IsRegularOfDegree 5 := fun v => le_antisymm (hup v) (by simpa using hlo v)
    exact five_regular_total_col h1 h2 G hconn hn7 hreg
  | succ k ih =>
    intro n G _ hconn hn7 hup hlo
    by_cases hreg : ∀ v, G.degree v = 5
    · exact five_regular_total_col h1 h2 G hconn hn7 hreg
    · push Not at hreg
      obtain ⟨v₀, hv₀ne⟩ := hreg
      have hv₀ : G.degree v₀ < 5 := by have := hup v₀; omega
      obtain ⟨G', _, hconn', hdeg', hpull⟩ := double_step_fin G hconn hv₀
      have hup' : ∀ x, G'.degree x ≤ 5 := by
        intro x; obtain ⟨u, hu⟩ := hdeg' x; have := hup u; rw [hu]; split_ifs <;> omega
      have hlo' : ∀ x, 5 ≤ G'.degree x + k := by
        intro x; obtain ⟨u, hu⟩ := hdeg' x; have := hlo u; rw [hu]; split_ifs <;> omega
      exact hpull (ih (n + n) G' hconn' (by omega) hup' hlo')

end Helpers

theorem main : H1 → H2 → OMA.R_opg_behzads_conjecture_R2_H1_R1.H3 := by
  intro h1 h2 n G _ hconn hmin hmax
  have hne : Nonempty (Fin n) := hconn.nonempty
  obtain ⟨v_max, hv_max⟩ := G.exists_maximal_degree_vertex
  have hn6 : 6 ≤ n := by
    have hlt := G.degree_lt_card_verts v_max
    rw [Fintype.card_fin, ← hv_max, hmax] at hlt
    omega
  by_cases h6 : n = 6
  · subst h6
    exact fin6_total_col G
  · have hup : ∀ v : Fin n, G.degree v ≤ 5 := fun v => (G.degree_le_maxDegree v).trans hmax.le
    have hlo : ∀ v : Fin n, 5 ≤ G.degree v + 2 := fun v => by
      have := hmin.trans (G.minDegree_le_degree v); omega
    exact total_col_of_deficit h1 h2 2 n G hconn (by omega) hup hlo

end OMA.R_opg_behzads_conjecture_R2_H1_R1_H3_R1
