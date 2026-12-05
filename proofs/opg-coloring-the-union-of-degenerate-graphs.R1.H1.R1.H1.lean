import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R1_H1_R1

/-!
# Brooks' theorem for maximum degree five

The connected regular case and its greedy colouring and cut-component lemmas are
adapted from section 4 of @carterleffen's merged Lean proof
`proofs/opg-behzads-conjecture.R2.H1.R1.H2.lean`. The argument colours the ends
of an induced path of length two alike, then colours towards its central vertex.
The final steps handle components of smaller degree and the complete graph on six vertices.

References: R. L. Brooks, *On Colouring the Nodes of a Network* (1941);
L. Lovász, *Three Short Proofs in Graph Theory* (1975).
-/

namespace OMA.BrooksFive

open SimpleGraph

variable {V : Type} [Fintype V]

open Classical in
/-- Degree of a vertex with classical decidability. -/
private noncomputable def dg (H : SimpleGraph V) (z : V) : ℕ :=
  (Finset.univ.filter (H.Adj z)).card

private lemma exists_avoid5 (S : Finset ℕ) (h : (S.filter (· < 5)).card < 5) :
    ∃ c, c < 5 ∧ c ∉ S := by
  by_contra hc
  push Not at hc
  have : Finset.range 5 ⊆ S.filter (· < 5) := by
    intro c hc'
    rw [Finset.mem_range] at hc'
    exact Finset.mem_filter.mpr ⟨hc c hc', hc'⟩
  have := Finset.card_le_card this
  simp at this
  omega
private lemma dg_eq_card {H : SimpleGraph V} (z : V) [DecidablePred (H.Adj z)] :
    dg H z = (Finset.univ.filter (H.Adj z)).card := by
  unfold dg; congr 1; ext; simp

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
private lemma color_connected_to_root {V : Type} [Fintype V] [DecidableEq V]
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
  -- `u` has a neighbour in `T'`, obtained from the last step of a shortest walk `r → u`.
  have hu_nb : ∃ w ∈ T', G.Adj u w := by
    obtain ⟨pu, _⟩ := hdist_spec u huT
    cases pu.reverse with
    | nil => exact absurd rfl hune
    | @cons _ w _ hadj _ =>
      have hwu : w.1 ≠ u := (G.ne_of_adj hadj).symm
      exact ⟨w.1, Finset.mem_erase.mpr ⟨hwu, w.2⟩, hadj⟩
  -- Every `v ∈ T'` remains reachable from `r` inside `G[T']`.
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
  -- Colour `u` avoiding already-coloured neighbours in `V \ T`.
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
private lemma color_induced_low_root {V : Type} [Fintype V] [DecidableEq V]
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
  obtain ⟨c, _, hc_lt, hc_prop⟩ := color_connected_to_root GS ⟨r, hr⟩ _ Finset.univ rfl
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

/-- In a connected graph `G`, every vertex `u ≠ x` reaches in `G - x` some neighbour of `x`. -/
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
    -- Find another component `comp' ≠ comp` to witness a neighbour of `x` outside `S`.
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
    obtain ⟨cS, hcS_lt, hcS_prop⟩ := color_induced_low_root G S x hxS hreachS hdegS hxdeg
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

/-- A proper cut-component pair `(c, C)` of a graph `H`: `c ∉ C`, `C` is a nonempty proper
union of components of `H - c` (in fact connected), with no edges between `C` and `W \ (C ∪ {c})`. -/
private def IsCutComp {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (c : W) (C : Finset W) : Prop :=
  c ∉ C ∧ C.Nonempty ∧ ((Finset.univ.erase c) \ C).Nonempty ∧
  (∀ u ∈ C, ∀ v, H.Adj u v → v ∈ C ∨ v = c)

/-- If `c` is a cut-vertex of `H` and `u₀ ≠ c`, the connected component of `u₀` in `H - c`
forms a cut-component pair `(c, C)` with `u₀ ∈ C`. -/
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

/-- Minimal cut-component lemma (Lovász): if `(c, C)` is a cut-component pair of connected `H`
with no cut-component pair `(c', C')` having `C' ⊂ C`, then no vertex of `C` is a cut-vertex of `H`. -/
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
  -- Every vertex `w ∉ C` reaches `c` in `H - x`.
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
  -- Since `H - x` is disconnected, some `u₀ ≠ x` cannot reach `c` in `H - x`.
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
private lemma exists_good_cherry {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : 7 ≤ Fintype.card V)
    (hreg : ∀ v, dg G v = 5) (h2conn : ∀ x : V, (G.induce {v | v ≠ x}).Connected) :
    ∃ y x z : V, x ≠ z ∧ G.Adj y x ∧ G.Adj y z ∧ ¬ G.Adj x z ∧
      (G.induce {v | v ≠ x ∧ v ≠ z}).Connected := by
  classical
  -- Subcase (ii): `G` is 3-connected.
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
  -- Subcase (iii): `G` is 2-connected with a 2-cut `{a, b}`.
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
  -- Pick a cut-component pair `(c₁, C₁)` of `H` of minimum cardinality.
  have hex_pair : ∃ p : W × Finset W, IsCutComp H p.1 p.2 := by
    have h5 := hreg b; rw [dg_eq_card] at h5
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
  -- Pick a second cut-component pair `(c₂, C₂)` disjoint from `C₁` of minimum cardinality.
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
  -- Each of `C₁, C₂` contains a neighbour of `a` in `G` (by 2-connectivity of `G`).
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
  -- Show `H - {x, z}` is connected (every `w ∈ W \ {x, z}` reaches `c₁`).
  have hc₁x : c₁ ≠ x := fun h => hP1mem.1 (h ▸ hxC₁)
  have hc₁z : c₁ ≠ z := fun h => hc₁_not_C₂ (h ▸ hzC₂)
  have hH_xz_reach : ∀ w : W, (hwx : w ≠ x) → (hwz : w ≠ z) →
      (H.induce {u : W | u ≠ x ∧ u ≠ z}).Reachable ⟨w, hwx, hwz⟩ ⟨c₁, hc₁x, hc₁z⟩ := by
    intro w hwx hwz
    by_cases hwC₁ : w ∈ C₁
    · -- Walk in `H - x` from `w ∈ C₁` to `c₁` stays in `C₁ ∪ {c₁}`, hence avoids `z`.
      obtain ⟨p⟩ := (hC₁_nocut x hxC₁) ⟨w, hwx⟩ ⟨c₁, hc₁x⟩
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
    · -- Walk in `H - z` from `w ∉ C₁` to `c₁` never enters `C₁` before hitting `c₁`, hence avoids `x`.
      obtain ⟨p⟩ := (hC₂_nocut z hzC₂) ⟨w, hwz⟩ ⟨c₁, hc₁z⟩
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
  -- Lift connectedness from `H - {x, z}` to `G - {x.1, z.1}` using `deg(a) = 5 > 2`.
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
      exists_good_cherry G hconn hcard hreg h2conn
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
    obtain ⟨c, hc_out, hc_lt, hc_prop⟩ := color_connected_to_root G y T.card T rfl hyT hreachT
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

private lemma degree_eq_dg (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v = dg G v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, dg_eq_card]

private lemma connected_case [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hmax : ∀ v, G.degree v ≤ 5) (hn : ¬ G.Colorable 5) :
    ∃ s : Finset V, G.IsNClique 6 s := by
  classical
  by_cases hreg : ∀ v, G.degree v = 5
  · by_cases hlarge : 7 ≤ Fintype.card V
    · obtain ⟨c, hlt, hproper⟩ := brooks_five G hc hlarge
        (fun v => (degree_eq_dg G v).symm.trans (hreg v))
      exact (hn ⟨Coloring.mk (fun v => ⟨c v, hlt v⟩) (fun h eq => hproper _ _ h (congrArg Fin.val eq))⟩).elim
    · obtain ⟨v⟩ := hc.nonempty
      have hv := G.degree_lt_card_verts v
      have hr := hreg v
      have hcard : Fintype.card V = 6 := by omega
      refine ⟨Finset.univ, ⟨?_, by simpa using hcard⟩⟩
      intro a _ b _ hab
      exact (G.degree_eq_card_sub_one a).mp (by rw [hreg a, hcard]) hab
  · push Not at hreg
    obtain ⟨r, hr⟩ := hreg
    have hrdeg : dg G r ≤ 4 := by
      rw [← degree_eq_dg]
      have := hmax r
      omega
    obtain ⟨c, hlt, hproper⟩ := color_induced_low_root G Finset.univ r (Finset.mem_univ _)
      (fun v _ => induce_reachable_of_base_walk (hc r v).some (fun _ _ => Finset.mem_univ _))
      (fun v _ => by rw [← dg_eq_card, ← degree_eq_dg]; exact hmax v)
      (by rw [← dg_eq_card]; exact hrdeg)
    exact (hn ⟨Coloring.mk (fun v => ⟨c v, hlt v (Finset.mem_univ _)⟩)
      (fun h eq => hproper _ (Finset.mem_univ _) _ (Finset.mem_univ _) h (congrArg Fin.val eq))⟩).elim

end OMA.BrooksFive

open SimpleGraph OMA.BrooksFive in
theorem OMA.solution : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H1_R1.H1 := by
  intro V _ _ G _ hmax hn
  classical
  rw [colorable_iff_forall_connectedComponent] at hn
  push Not at hn
  obtain ⟨C, hC⟩ := hn
  have hdeg (v : C) : C.toSimpleGraph.degree v ≤ 5 := by
    refine le_trans ?_ (hmax v.1)
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    exact Fintype.card_le_of_injective
      (fun w : C.toSimpleGraph.neighborSet v => (⟨w.1.1, w.2⟩ : G.neighborSet v.1))
      (by
        intro i j h
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun z : G.neighborSet v.1 => (z : V)) h)
  obtain ⟨s, hs⟩ := connected_case _ C.connected_toSimpleGraph hdeg hC
  exact ⟨_, (isNClique_induce_iff C.supp s 6).mp hs⟩
