import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R1_H1_R1

/-!
# A single high-degree vertex in a vertex-critical graph

The greedy colouring and minimal cut-component lemmas are adapted from section 4 of
@carterleffen's `proofs/opg-behzads-conjecture.R2.H1.R1.H2.lean`. The two-connectivity
theorem for vertex-critical graphs is due to @shunendo181-boop in the ancestor reduction.

Delete the unique vertex of degree six. Across an edge from a neighbour of the deleted
vertex to a non-neighbour, that non-neighbour must be a cut vertex: otherwise the non-neighbour and the deleted vertex can
receive the same colour, and a greedy colouring finishes. Thus each minimal end component
consists entirely of neighbours of the deleted vertex. Two disjoint such ends each have
at least four vertices, which exceeds its degree.
-/

namespace OMA.DiracOne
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


/-- Precolour nonadjacent vertices `x,z` alike and finish towards their common neighbour `y`.
Only vertices other than `x` need a degree bound. -/
private lemma color_cherry [DecidableEq V] (G : SimpleGraph V) (x y z : V)
    (hxz : x ≠ z) (hyx : G.Adj y x) (hyz : G.Adj y z) (hnot_adj : ¬ G.Adj x z)
    (hconn_xz : (G.induce {v | v ≠ x ∧ v ≠ z}).Connected)
    (hmax : ∀ v, v ≠ x → dg G v ≤ 5) : G.Colorable 5 := by
  classical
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
    (fun v hv _ => hmax v (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1) (fun _ => 0) hc₀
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
    have h5 := hmax y hyx'; rw [dg_eq_card, ← hNy] at h5
    omega
  obtain ⟨col, hcol5, hcol_not⟩ := exists_avoid5 (Ny.image c) hforb
  have hcol_ne : ∀ v, G.Adj y v → col ≠ c v := by
    intro v hv h
    exact hcol_not (Finset.mem_image.mpr ⟨v, by simp [hNy, hv], h.symm⟩)
  let f := Function.update c y col
  suffices hh : (∀ v, f v < 5) ∧ (∀ u v, G.Adj u v → f u ≠ f v) by
    exact ⟨Coloring.mk (fun v => ⟨f v, hh.1 v⟩) (fun h eq => hh.2 _ _ h (congrArg Fin.val eq))⟩
  dsimp only [f]
  constructor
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

/-- A graph with a cut vertex has two disjoint minimal ends. -/
private lemma two_ends {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (hHconn : H.Connected) (hex_pair : ∃ p : W × Finset W, IsCutComp H p.1 p.2) :
    ∃ c₁ C₁ c₂ C₂, IsCutComp H c₁ C₁ ∧ IsCutComp H c₂ C₂ ∧ Disjoint C₁ C₂ ∧
      (∀ x ∈ C₁, (H.induce {w | w ≠ x}).Connected) ∧
      (∀ x ∈ C₂, (H.induce {w | w ≠ x}).Connected) := by
  classical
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
  exact ⟨_, _, _, _, hP1mem, hC₂_cc, hdisj21.symm, hC₁_nocut, hC₂_nocut⟩
private lemma degree_eq_dg (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v = dg G v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, dg_eq_card]


end OMA.DiracOne


namespace OMA.DiracOne
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma noncut_propagates (G : SimpleGraph V) [DecidableRel G.Adj] (a : V)
    (hmax : ∀ v, v ≠ a → G.degree v ≤ 5) (hn : ¬ G.Colorable 5)
    (x y : {w : V // w ≠ a})
    (hx : ((G.induce {v | v ≠ a}).induce {w | w ≠ x}).Connected)
    (hxy : G.Adj x.1 y.1) (hay : G.Adj a y.1) : G.Adj a x.1 := by
  classical
  by_contra hax
  let W := {w : V // w ≠ a}
  let H := G.induce {v : V | v ≠ a}
  let D := {w : W | w ≠ x}
  let T := {v : V | v ≠ a ∧ v ≠ x.1}
  let f : H.induce D →g G.induce T := {
    toFun := fun w => ⟨w.1.1, w.1.2, fun h => w.2 (Subtype.ext h)⟩
    map_rel' := fun h => h }
  have hf : Function.Surjective f := by
    intro w
    exact ⟨⟨⟨w.1, w.2.1⟩, fun h => w.2.2 (congrArg Subtype.val h)⟩, rfl⟩
  apply hn
  apply color_cherry G a y.1 x.1 x.2.symm hay.symm hxy.symm hax
  · exact hx.map f hf
  · intro v hv
    rw [← degree_eq_dg]
    exact hmax v hv

omit [DecidableEq V] in
/-- Two disjoint minimal ends in the deletion of the exceptional vertex need
at least eight of its neighbours. -/
private lemma universal_of_single_high (G : SimpleGraph V) [DecidableRel G.Adj] (a : V)
    (ha : G.degree a < 8) (hlow : ∀ v, v ≠ a → G.degree v = 5)
    (hcard : 7 ≤ Fintype.card V) (hn : ¬ G.Colorable 5)
    (h2conn : ∀ v : V, (G.induce {w : V | w ≠ v}).Connected)
    (hapos : 0 < G.degree a) : G.IsUniversal a := by
  classical
  let W := {v : V // v ≠ a}
  let H : SimpleGraph W := G.induce {v | v ≠ a}
  have hHconn : H.Connected := h2conn a
  let A (w : W) := G.Adj a w.1
  have prop (x y : W) (hx : (H.induce {w | w ≠ x}).Connected)
      (hxy : H.Adj x y) (hy : A y) : A x :=
    noncut_propagates G a (fun v hv => (hlow v hv).le) hn x y hx hxy hy
  by_cases hall : ∀ x : W, (H.induce {w | w ≠ x}).Connected
  · obtain ⟨r, hr⟩ := Finset.card_pos.mp (hapos : 0 < (G.neighborFinset a).card)
    have har : G.Adj a r := by simpa using hr
    let r' : W := ⟨r, har.ne.symm⟩
    intro v hav
    obtain ⟨p⟩ := hHconn r' ⟨v, hav.symm⟩
    have stay {x y : W} (p : H.Walk x y) : A x → A y := by
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun hx => ih (prop _ _ (hall _) h.symm hx)
    exact stay p har
  · exfalso
    push Not at hall
    obtain ⟨b, hb⟩ := hall
    have hother : ∃ u : W, u ≠ b := by
      by_contra h
      push Not at h
      have hsub : (Finset.univ : Finset V) ⊆ {a, b.1} := by
        intro v _
        by_cases hv : v = a
        · simp [hv]
        · have e := congrArg Subtype.val (h ⟨v, hv⟩)
          simpa using (show v = a ∨ v = b.1 from Or.inr e)
      have := (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [Finset.card_univ] at this
      omega
    obtain ⟨u, hu⟩ := hother
    obtain ⟨C₀, hC₀, _, _⟩ := cutComp_of_cutVertex b hb u hu
    obtain ⟨c₁, C₁, c₂, C₂, h₁, h₂, hd, hn₁, hn₂⟩ :=
      two_ends H hHconn ⟨(b, C₀), hC₀⟩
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
          have hya : y'.1 ≠ a := fun h => by
            apply hno ⟨x'.1, hxa⟩ hxC
            have hz : G.Adj y'.1 x'.1 := hxy.symm
            simpa only [h] using hz
          have hHad : H.Adj ⟨x'.1, hxa⟩ ⟨y'.1, hya⟩ := hxy
          rcases hCC.2.2.2 _ hxC _ hHad with hyC | hyc
          · exact ih ⟨hya, hyC⟩
          · exact absurd (congrArg Subtype.val hyc) y'.2
      obtain ⟨haa, _⟩ := hstay _ _ p ⟨u₀.2, hu₀⟩
      exact haa rfl
    have end_adj {c : W} {C : Finset W} (hC : IsCutComp H c C)
        (hnC : ∀ x ∈ C, (H.induce {w | w ≠ x}).Connected) : ∀ x ∈ C, A x := by
      intro x hx
      by_contra hxA
      let S := C.filter fun w => ¬ A w
      have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx, hxA⟩
      have hsub : S ⊆ C := Finset.filter_subset _ _
      have hS : IsCutComp H c S := by
        refine ⟨fun h => hC.1 (hsub h), ⟨x, hxS⟩, ?_, ?_⟩
        · obtain ⟨w, hw⟩ := hC.2.2.1
          exact ⟨w, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1,
            fun h => (Finset.mem_sdiff.mp hw).2 (hsub h)⟩⟩
        · intro z hz y hzy
          obtain ⟨hzC, hzA⟩ := Finset.mem_filter.mp hz
          rcases hC.2.2.2 z hzC y hzy with hy | hy
          · exact Or.inl (Finset.mem_filter.mpr ⟨hy, fun h => hzA (prop z y (hnC z hzC) hzy h)⟩)
          · exact Or.inr hy
      obtain ⟨w, hw, haw⟩ := hex_adj_a c S hS
      exact (Finset.mem_filter.mp hw).2 haw
    have end_size {c : W} {C : Finset W} (hC : IsCutComp H c C) : 4 ≤ C.card := by
      obtain ⟨w, hw⟩ := hC.2.1
      let S := insert a (insert c.1 (C.image Subtype.val))
      have hwS : w.1 ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ hw))
      have hsub : G.neighborFinset w.1 ⊆ S.erase w.1 := by
        intro z hz
        have hwz := (G.mem_neighborFinset _ _).mp hz
        refine Finset.mem_erase.mpr ⟨hwz.ne.symm, ?_⟩
        by_cases hza : z = a
        · exact hza ▸ Finset.mem_insert_self _ _
        · obtain h | h := hC.2.2.2 w hw ⟨z, hza⟩ hwz
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))
          · exact Finset.mem_insert_of_mem ((congrArg Subtype.val h) ▸ Finset.mem_insert_self _ _)
      have h₁ := Finset.card_le_card hsub
      rw [card_neighborFinset_eq_degree, hlow w.1 w.2, Finset.card_erase_of_mem hwS] at h₁
      have h₂ := Finset.card_insert_le a (insert c.1 (C.image Subtype.val))
      have h₃ := Finset.card_insert_le c.1 (C.image Subtype.val)
      have h₄ := Finset.card_image_le (s := C) (f := Subtype.val)
      dsimp only [S] at h₁
      omega
    have hs : ((C₁ ∪ C₂).image Subtype.val) ⊆ G.neighborFinset a := by
      rintro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      apply (G.mem_neighborFinset _ _).mpr
      rcases Finset.mem_union.mp hx with hx | hx
      · exact end_adj h₁ hn₁ x hx
      · exact end_adj h₂ hn₂ x hx
    have hsize := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_union_of_disjoint hd,
      card_neighborFinset_eq_degree] at hsize
    have := end_size h₁
    have := end_size h₂
    omega
end OMA.DiracOne


namespace OMA.DiracOne
open SimpleGraph

variable {V : Type} [Fintype V]

/-- On seven vertices the two ends of a missing edge are twins when both
have degree five. Any colouring with one end removed extends to the other. -/
private lemma universal_six_absurd (G : SimpleGraph V) [DecidableRel G.Adj] (a : V)
    (ha : G.degree a = 6) (hlow : ∀ v, v ≠ a → G.degree v = 5)
    (huniv : G.IsUniversal a) (hn : ¬ G.Colorable 5)
    (hcrit : ∀ v : V, (G.induce {w : V | w ≠ v}).Colorable 5) : False := by
  classical
  have hnV := (G.degree_eq_card_sub_one a).mpr huniv
  have hcard : Fintype.card V = 7 := by omega
  obtain ⟨x, hax⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset a).card by
    rw [card_neighborFinset_eq_degree, ha]; decide)
  have hxa := ((G.mem_neighborFinset _ _).mp hax).ne.symm
  have hnx : ¬ G.IsUniversal x := by
    intro hx
    have := (G.degree_eq_card_sub_one x).mpr hx
    rw [hlow x hxa, hcard] at this
    contradiction
  change ¬ (∀ ⦃y : V⦄, x ≠ y → G.Adj x y) at hnx
  push Not at hnx
  obtain ⟨y, hxy, hmiss⟩ := hnx
  have hya : y ≠ a := fun e => hmiss (e ▸ (huniv hxa.symm).symm)
  let S := (Finset.univ.erase x).erase y
  have hsub : G.neighborFinset y ⊆ S := by
    intro w hw
    have hyw := (G.mem_neighborFinset _ _).mp hw
    exact Finset.mem_erase.mpr ⟨hyw.ne.symm,
      Finset.mem_erase.mpr ⟨fun e => hmiss (e ▸ hyw.symm), Finset.mem_univ _⟩⟩
  have hS : G.neighborFinset y = S := by
    apply Finset.eq_of_subset_of_card_le hsub
    have hy : y ∈ (Finset.univ.erase x : Finset V) := by simp [hxy.symm]
    rw [card_neighborFinset_eq_degree, hlow y hya]
    simp [S, Finset.card_erase_of_mem hy, hcard]
  have htwins (v : V) (hxv : G.Adj x v) : G.Adj y v := by
    apply (G.mem_neighborFinset _ _).mp
    rw [hS]
    exact Finset.mem_erase.mpr ⟨fun e => hmiss (e ▸ hxv),
      Finset.mem_erase.mpr ⟨hxv.ne.symm, Finset.mem_univ _⟩⟩
  let f (v : V) : {w : V // w ≠ x} := if h : v = x then ⟨y, hxy.symm⟩ else ⟨v, h⟩
  apply hn
  apply Colorable.of_hom (G' := G.induce {w : V | w ≠ x}) (n := 5) ?_ (hcrit x)
  refine ⟨f, ?_⟩
  intro u v huv
  change G.Adj (f u).1 (f v).1
  by_cases hu : u = x <;> by_cases hv : v = x
  · exact (huv.ne (hu.trans hv.symm)).elim
  · subst u; simpa [f, hv] using htwins v huv
  · subst v; simpa [f, hu] using (htwins u huv.symm).symm
  · simpa [f, hu, hv] using huv

private lemma single_high_of_excess_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v, 5 ≤ G.degree v) (hs : ∑ v, (G.degree v - 5) = 1) :
    ∃ a : V, G.degree a = 6 ∧ ∀ v, v ≠ a → G.degree v = 5 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, 0 < G.degree a - 5 := by
    by_contra h
    push Not at h
    have hzero : ∀ v, G.degree v - 5 = 0 := fun v => Nat.eq_zero_of_le_zero (h v)
    simp [hzero] at hs
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset V)
    (fun v => G.degree v - 5) (Finset.mem_univ a)
  change (G.degree a - 5) + _ = _ at hsplit
  rw [hs] at hsplit
  have hzero : ∑ v ∈ Finset.univ.erase a, (G.degree v - 5) = 0 := by omega
  refine ⟨a, by omega, ?_⟩
  intro v hv
  have := Finset.sum_eq_zero_iff.mp hzero v (by simp [hv])
  have := hmin v
  omega
end OMA.DiracOne

open OMA.DiracOne in
theorem OMA.solution : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H1_R1.H2 := by
  intro V _ _ G _ hcard hn hcrit hmin hs
  obtain ⟨a, ha, hlow⟩ := single_high_of_excess_one G hmin hs
  have h2conn := OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1.two_connected_of_critical
    G (by omega) hn hcrit
  have huniv := universal_of_single_high G a (by omega) hlow hcard hn h2conn (by omega)
  exact universal_six_absurd G a ha hlow huniv hn hcrit
