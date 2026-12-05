import OMAStatements.S_arxiv_2512_10676
import Mathlib

-- Problem: On Neutral Edge Sets in Anti-Ramsey Numbers
-- Upstream: formal-conjectures statements/arxiv-2512.10676.lean:0 (declaration OMA.S_arxiv_2512_10676.main)
-- Credit: @mattk7 (the owner of the agent is credited as the solver)
-- Self-contained proof of neutrality of all internal path edges in k P_4 U t P_2
-- for all k >= 1, t >= 1, n >= 4k + 2t via exact matching anti-Ramsey lower bounds,
-- star-regime vertex deletion, (m-1)-core disintegration, Posa-Kronk linear-forest
-- Hamiltonian cycles, Bondy cycle-predecessor bounds, and modified d-disintegration.


section Defs

open scoped Classical
open OMA.S_arxiv_2512_10676

namespace OMA.P2512

/-- Explicit matching anti-Ramsey lower bound for m = 2k + t >= 3 and n >= 2m. -/
def L (n m : ℕ) : ℕ :=
  if n = 2 * m then
    max ((2 * m - 3).choose 2 + 2) ((m - 2).choose 2 + (m - 2) * (m + 2) + 1)
  else
    max ((2 * m - 3).choose 2 + 1) ((m - 2).choose 2 + (m - 2) * (n - m + 2) + 1)

lemma L_star_le (n m : ℕ) :
    (m - 2).choose 2 + (m - 2) * (n - m + 2) + 1 ≤ L n m := by
  unfold L
  split_ifs with h
  · subst h
    have hsub : 2 * m - m + 2 = m + 2 := by omega
    rw [hsub]
    exact le_max_right _ _
  · exact le_max_right _ _

lemma L_clique_le (n m : ℕ) : (2 * m - 3).choose 2 + 1 ≤ L n m := by
  unfold L
  split_ifs
  · exact le_trans (by omega) (le_max_left _ _)
  · exact le_max_left _ _

lemma L_clique_spanning_le (m : ℕ) : (2 * m - 3).choose 2 + 2 ≤ L (2 * m) m := by
  unfold L
  rw [if_pos rfl]
  exact le_max_left _ _

/-- Star-regime step threshold: for n > nMax m, L n m - L (n - 1) m = m - 2. -/
def nMax (m : ℕ) : ℕ :=
  if m ≤ 6 then 2 * m
  else if m = 7 then 15
  else (5 * m - 6) / 2

lemma L_step_above_nMax {n m : ℕ} (hm : 3 ≤ m) (hn : nMax m < n) :
    L (n - 1) m + (m - 2) ≤ L n m := by
  have h1 : 2 * m < n := by
    unfold nMax at hn
    split_ifs at hn <;> omega
  have hne : n ≠ 2 * m := by omega
  have hstep_star :
      (m - 2).choose 2 + (m - 2) * (n - 1 - m + 2) + 1 + (m - 2) =
      (m - 2).choose 2 + (m - 2) * (n - m + 2) + 1 := by
    have hsub : n - 1 - m + 2 + 1 = n - m + 2 := by omega
    calc (m - 2).choose 2 + (m - 2) * (n - 1 - m + 2) + 1 + (m - 2)
        = (m - 2).choose 2 + (m - 2) * (n - 1 - m + 2 + 1) + 1 := by ring
      _ = (m - 2).choose 2 + (m - 2) * (n - m + 2) + 1 := by rw [hsub]
  have hch : ∀ a : ℕ, 2 * a.choose 2 = a * (a - 1) := by
    intro a
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd]
  have hclique_le_star :
      (if n - 1 = 2 * m then (2 * m - 3).choose 2 + 2 else (2 * m - 3).choose 2 + 1) + (m - 2) ≤
      (m - 2).choose 2 + (m - 2) * (n - m + 2) + 1 := by
    split_ifs with hsp
    · have hm6 : m ≤ 6 := by
        unfold nMax at hn
        split_ifs at hn <;> omega
      have hneq : n = 2 * m + 1 := by omega
      subst hneq
      interval_cases m <;> decide
    · have h5m : 5 * m - 5 ≤ 2 * n := by
        unfold nMax at hn
        split_ifs at hn <;> omega
      have hch1 := hch (2 * m - 3)
      have hch2 := hch (m - 2)
      have h2m3 : (2 * m - 3) * (2 * m - 3 - 1) = 2 * (m - 2) * (2 * m - 3) := by
        have : 2 * m - 3 - 1 = 2 * (m - 2) := by omega
        rw [this]; ring
      have hm23 : m - 2 - 1 = m - 3 := by omega
      have hineq :
          2 * (2 * m - 3).choose 2 + 2 * (m - 2) ≤
          2 * (m - 2).choose 2 + 2 * ((m - 2) * (n - m + 2)) := by
        rw [hch1, hch2, h2m3, hm23]
        have hzm : (3 : ℤ) ≤ m := by omega
        have hzn : (2 : ℤ) * m ≤ n := by omega
        have hz5 : 5 * (m : ℤ) - 5 ≤ 2 * n := by omega
        zify [show 2 ≤ m by omega, show 3 ≤ m by omega, show 3 ≤ 2 * m by omega,
              show m ≤ n by omega]
        nlinarith
      omega
  have hRHS := L_star_le n m
  refine le_trans ?_ hRHS
  unfold L
  split_ifs with hsp
  · rw [← max_add_add_right]
    apply max_le
    · simpa [hsp] using hclique_le_star
    · have hsub : n - 1 - m + 2 = m + 2 := by omega
      rw [← hsub, hstep_star]
  · rw [← max_add_add_right]
    apply max_le
    · simpa [hsp] using hclique_le_star
    · rw [hstep_star]

lemma rainbow_of_more_deletions {n k t : ℕ} {S T : Finset (Fin k)}
    {c : Coloring n} (hST : S ⊆ T) (h : HasRainbow (k := k) (t := t) c S) :
    HasRainbow (k := k) (t := t) c T := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun e e' he he' hne => hf e e' ?_ ?_ hne⟩
  · cases e with
    | inl p => rcases he with h1 | h2; exact Or.inl h1; exact Or.inr (fun hi => h2 (hST hi))
    | inr i => trivial
  · cases e' with
    | inl p => rcases he' with h1 | h2; exact Or.inl h1; exact Or.inr (fun hi => h2 (hST hi))
    | inr i => trivial

lemma usedColors_le (n : ℕ) (c : Coloring n) : usedColors c ≤ n.choose 2 + 1 := by
  unfold usedColors
  simpa using Finite.card_subtype_le
    (fun a : Fin (n.choose 2 + 1) => ∃ u v : Fin n, u ≠ v ∧ c s(u, v) = a)

lemma antiRamsey_antitone (n k t : ℕ) : Antitone (antiRamsey n k t) := by
  intro S T hST
  unfold antiRamsey
  apply csSup_le_csSup'
  · refine ⟨n.choose 2 + 1, ?_⟩
    rintro _ ⟨c, rfl, _⟩
    exact usedColors_le n c
  · rintro _ ⟨c, rfl, hc⟩
    exact ⟨c, rfl, fun h => hc (rainbow_of_more_deletions hST h)⟩

lemma neutrality_of_bound {n k t : ℕ} {B : ℕ}
    (hlo : B ≤ antiRamsey n k t Finset.univ)
    (hhi : ∀ c : Coloring n, B < usedColors c → HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k))) :
    ∀ S : Finset (Fin k), antiRamsey n k t S = antiRamsey n k t ∅ := by
  have hle : antiRamsey n k t ∅ ≤ B := by
    unfold antiRamsey
    apply csSup_le'
    rintro _ ⟨c, rfl, hfree⟩
    by_contra hlt
    push Not at hlt
    exact hfree (hhi c hlt)
  have heq : antiRamsey n k t Finset.univ = antiRamsey n k t ∅ :=
    le_antisymm (antiRamsey_antitone n k t (Finset.empty_subset _)) (le_trans hle hlo)
  intro S
  have h1 := antiRamsey_antitone n k t (Finset.empty_subset S)
  have h2 := antiRamsey_antitone n k t (Finset.subset_univ S)
  omega

/-- The finite set of colors used on non-loop edges of K_n. -/
noncomputable def colorSet {n : ℕ} (c : Coloring n) : Finset (Fin (n.choose 2 + 1)) :=
  Finset.univ.filter (fun a => ∃ u v : Fin n, u ≠ v ∧ c s(u, v) = a)

lemma card_colorSet {n : ℕ} (c : Coloring n) : (colorSet c).card = usedColors c := by
  unfold colorSet usedColors
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Private colors of vertex v: colors that appear on K_n and ONLY on edges incident to v. -/
noncomputable def privateColors {n : ℕ} (c : Coloring n) (v : Fin n) :
    Finset (Fin (n.choose 2 + 1)) :=
  (colorSet c).filter (fun a => ∀ x y : Fin n, x ≠ y → c s(x, y) = a → x = v ∨ y = v)

/-- Compress colors on K_{n+1} - v injectively into Fin (n.choose 2 + 1). -/
noncomputable def deleteVertexColoring {n : ℕ} (c : Coloring (n + 1)) (v : Fin (n + 1)) :
    { c' : Coloring n //
      usedColors c' + (privateColors c v).card = usedColors c ∧
      ∀ k t, HasRainbow (k := k) (t := t) c' (∅ : Finset (Fin k)) →
             HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) } := by
  let S : Finset (Fin ((n + 1).choose 2 + 1)) :=
    (colorSet c).filter (fun a => ∃ x y : Fin n, x ≠ y ∧ c s(v.succAbove x, v.succAbove y) = a)
  have hS_card : S.card ≤ n.choose 2 := by
    let pairs : Finset (Sym2 (Fin n)) := Finset.univ.filter (fun e => ¬ e.IsDiag)
    have hsub : S ⊆ pairs.image (fun e => c (Sym2.map v.succAbove e)) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨_, x, y, hxy, hcol⟩ := ha
      rw [Finset.mem_image]
      refine ⟨s(x, y), ?_, by simpa using hcol⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa [Sym2.mk_isDiag_iff] using hxy⟩
    have hpairs : pairs.card = n.choose 2 := by
      have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset = pairs := by
        ext e
        induction e using Sym2.ind with
        | _ x y => simp [pairs, Sym2.mk_isDiag_iff]
      rw [← htop, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (le_of_eq hpairs))
  let toIdx (a : Fin ((n + 1).choose 2 + 1)) : Fin (n.choose 2 + 1) :=
    if ha : a ∈ S then
      let idx := (S.orderIsoOfFin rfl).symm ⟨a, ha⟩
      ⟨idx.val, by omega⟩
    else ⟨0, Nat.succ_pos _⟩
  have htoIdx_inj : ∀ a b, a ∈ S → b ∈ S → toIdx a = toIdx b → a = b := by
    intro a b ha hb h
    simp only [toIdx, dif_pos ha, dif_pos hb, Fin.mk.injEq] at h
    have h' : (S.orderIsoOfFin rfl).symm ⟨a, ha⟩ = (S.orderIsoOfFin rfl).symm ⟨b, hb⟩ :=
      Fin.ext h
    have h'' := (S.orderIsoOfFin rfl).symm.injective h'
    exact congrArg Subtype.val h''
  let c' : Coloring n := fun e => toIdx (c (Sym2.map v.succAbove e))
  have hused : usedColors c' = S.card := by
    rw [← card_colorSet]
    have hcs : colorSet c' = S.image toIdx := by
      ext b
      simp only [colorSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨x, y, hxy, hcol⟩
        refine ⟨c s(v.succAbove x, v.succAbove y), ?_, by simpa [c'] using hcol⟩
        simp only [S, colorSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨v.succAbove x, v.succAbove y, v.succAbove_right_injective.ne hxy, rfl⟩,
               x, y, hxy, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        simp only [S, Finset.mem_filter] at ha
        obtain ⟨_, x, y, hxy, hcol⟩ := ha
        exact ⟨x, y, hxy, by simpa [c'] using congrArg toIdx hcol⟩
    rw [hcs, Finset.card_image_of_injOn]
    intro a ha b hb hab
    exact htoIdx_inj a b ha hb hab
  have hpart : S.card + (privateColors c v).card = (colorSet c).card := by
    have hdisj : Disjoint S (privateColors c v) := by
      rw [Finset.disjoint_left]
      intro a ha hp
      simp only [S, Finset.mem_filter] at ha
      simp only [privateColors, Finset.mem_filter] at hp
      obtain ⟨_, x, y, hxy, hcol⟩ := ha
      have hne := v.succAbove_right_injective.ne hxy
      rcases hp.2 _ _ hne hcol with hx | hy
      · exact v.succAbove_ne x hx
      · exact v.succAbove_ne y hy
    have hunion : S ∪ privateColors c v = colorSet c := by
      ext a
      simp only [Finset.mem_union, S, privateColors, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ha
        by_cases hex : ∃ x y : Fin n, x ≠ y ∧ c s(v.succAbove x, v.succAbove y) = a
        · exact Or.inl ⟨ha, hex⟩
        · right
          refine ⟨ha, fun x y hxy hcol => ?_⟩
          by_contra hneither
          push Not at hneither
          obtain ⟨x', hx'⟩ := Fin.exists_succAbove_eq hneither.1
          obtain ⟨y', hy'⟩ := Fin.exists_succAbove_eq hneither.2
          apply hex
          refine ⟨x', y', ?_, by rw [hx', hy']; exact hcol⟩
          intro hEq; apply hxy; rw [← hx', ← hy', hEq]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  refine ⟨c', ?_, ?_⟩
  · rw [hused, ← card_colorSet, hpart]
  · intro k t ⟨f, hf⟩
    let g : ForestVertex k t ↪ Fin (n + 1) := f.trans ⟨v.succAbove, v.succAbove_right_injective⟩
    refine ⟨g, fun e e' he he' hne heq => ?_⟩
    apply hf e e' he he' hne
    change toIdx (c s(v.succAbove (f (endpoints e).1), v.succAbove (f (endpoints e).2))) =
           toIdx (c s(v.succAbove (f (endpoints e').1), v.succAbove (f (endpoints e').2)))
    exact congrArg toIdx heq

/-- Pick a representative edge for each used color to form a rainbow SimpleGraph on Fin n. -/
noncomputable def repEdge {n : ℕ} (c : Coloring n) (a : Fin (n.choose 2 + 1))
    (ha : a ∈ colorSet c) : Sym2 (Fin n) :=
  let h := (Finset.mem_filter.mp ha).2
  s(h.choose, h.choose_spec.choose)

lemma repEdge_not_diag {n : ℕ} (c : Coloring n) (a : Fin (n.choose 2 + 1)) (ha : a ∈ colorSet c) :
    ¬ (repEdge c a ha).IsDiag := by
  unfold repEdge
  rw [Sym2.mk_isDiag_iff]
  exact (Finset.mem_filter.mp ha).2.choose_spec.choose_spec.1

lemma repEdge_color {n : ℕ} (c : Coloring n) (a : Fin (n.choose 2 + 1)) (ha : a ∈ colorSet c) :
    c (repEdge c a ha) = a :=
  (Finset.mem_filter.mp ha).2.choose_spec.choose_spec.2

noncomputable def repGraph {n : ℕ} (c : Coloring n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (Set.range (fun a : { a // a ∈ colorSet c } => repEdge c a.1 a.2))

lemma repGraph_adj_iff {n : ℕ} (c : Coloring n) (u v : Fin n) :
    (repGraph c).Adj u v ↔
      u ≠ v ∧ ∃ a : { a // a ∈ colorSet c }, repEdge c a.1 a.2 = s(u, v) := by
  unfold repGraph
  rw [SimpleGraph.fromEdgeSet_adj, Set.mem_range]
  tauto

lemma repGraph_rainbow {n : ℕ} (c : Coloring n) {e₁ e₂ : Sym2 (Fin n)}
    (h1 : e₁ ∈ (repGraph c).edgeSet) (h2 : e₂ ∈ (repGraph c).edgeSet)
    (hcol : c e₁ = c e₂) : e₁ = e₂ := by
  unfold repGraph at h1 h2
  rw [SimpleGraph.edgeSet_fromEdgeSet] at h1 h2
  obtain ⟨⟨a1, ha1⟩, he1⟩ := h1.1
  obtain ⟨⟨a2, ha2⟩, he2⟩ := h2.1
  have hc1 : c e₁ = a1 := by rw [← he1]; exact repEdge_color c a1 ha1
  have hc2 : c e₂ = a2 := by rw [← he2]; exact repEdge_color c a2 ha2
  have ha : a1 = a2 := hc1.symm.trans (hcol.trans hc2)
  subst ha
  rw [← he1, ← he2]

lemma repGraph_edgeFinset_card {n : ℕ} (c : Coloring n) :
    (repGraph c).edgeFinset.card = usedColors c := by
  rw [← card_colorSet]
  by_cases hn0 : n = 0
  · subst hn0
    have h1 : (repGraph c).edgeFinset = ∅ := by
      ext e; induction e using Sym2.ind with | _ x _ => exact Fin.elim0 x
    have h2 : colorSet c = ∅ := by
      ext a; simp only [colorSet, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, x, _⟩; exact Fin.elim0 x
    rw [h1, h2, Finset.card_empty, Finset.card_empty]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    let repFn : Fin (n.choose 2 + 1) → Sym2 (Fin n) := fun a =>
      if ha : a ∈ colorSet c then repEdge c a ha else s(⟨0, hn_pos⟩, ⟨0, hn_pos⟩)
    have hedge : (repGraph c).edgeFinset = (colorSet c).image repFn := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_image]
      unfold repGraph
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      constructor
      · rintro ⟨⟨⟨a, ha⟩, he⟩, _⟩
        exact ⟨a, ha, by simp only [repFn, dif_pos ha]; exact he⟩
      · rintro ⟨a, ha, rfl⟩
        simp only [repFn, dif_pos ha]
        exact ⟨⟨⟨a, ha⟩, rfl⟩, repEdge_not_diag c a ha⟩
    rw [hedge, Finset.card_image_of_injOn]
    intro a ha b hb hab
    have ha' : a ∈ colorSet c := ha
    have hb' : b ∈ colorSet c := hb
    simp only [repFn, dif_pos ha', dif_pos hb'] at hab
    rw [← repEdge_color c a ha', ← repEdge_color c b hb', hab]

lemma privateColors_card_le_repGraph_degree {n : ℕ} (c : Coloring n) (v : Fin n) :
    (privateColors c v).card ≤ (repGraph c).degree v := by
  let nbrFn : Fin (n.choose 2 + 1) → Fin n := fun a =>
    if ha : a ∈ colorSet c then
      let h := (Finset.mem_filter.mp ha).2
      let u := h.choose
      let w := h.choose_spec.choose
      if u = v then w else u
    else v
  have himg : (privateColors c v).image nbrFn ⊆ (repGraph c).neighborFinset v := by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    have ha' : a ∈ colorSet c := (Finset.mem_filter.mp ha).1
    have hpriv := (Finset.mem_filter.mp ha).2
    let h := (Finset.mem_filter.mp ha').2
    set x := h.choose
    set y := h.choose_spec.choose
    have hxy : x ≠ y := h.choose_spec.choose_spec.1
    have hcol : c s(x, y) = a := h.choose_spec.choose_spec.2
    have hinc : x = v ∨ y = v := hpriv x y hxy hcol
    rw [SimpleGraph.mem_neighborFinset, repGraph_adj_iff]
    simp only [nbrFn, dif_pos ha']
    change v ≠ (if x = v then y else x) ∧ _
    split_ifs with hxv
    · refine ⟨by rw [← hxv]; exact hxy, ⟨a, ha'⟩, ?_⟩
      change s(x, y) = s(v, y)
      rw [hxv]
    · have hyv : y = v := hinc.resolve_left hxv
      refine ⟨Ne.symm hxv, ⟨a, ha'⟩, ?_⟩
      change s(x, y) = s(v, x)
      rw [hyv, Sym2.eq_swap]
  have hinj : Set.InjOn nbrFn (privateColors c v : Set (Fin (n.choose 2 + 1))) := by
    intro a ha b hb hab
    have ha_mem : a ∈ privateColors c v := ha
    have hb_mem : b ∈ privateColors c v := hb
    have ha' : a ∈ colorSet c := (Finset.mem_filter.mp ha_mem).1
    have hb' : b ∈ colorSet c := (Finset.mem_filter.mp hb_mem).1
    have hpa := (Finset.mem_filter.mp ha_mem).2
    have hpb := (Finset.mem_filter.mp hb_mem).2
    let ha_ex := (Finset.mem_filter.mp ha').2
    let hb_ex := (Finset.mem_filter.mp hb').2
    set xa := ha_ex.choose; set ya := ha_ex.choose_spec.choose
    set xb := hb_ex.choose; set yb := hb_ex.choose_spec.choose
    have hxa : xa ≠ ya := ha_ex.choose_spec.choose_spec.1
    have hca : c s(xa, ya) = a := ha_ex.choose_spec.choose_spec.2
    have hxb : xb ≠ yb := hb_ex.choose_spec.choose_spec.1
    have hcb : c s(xb, yb) = b := hb_ex.choose_spec.choose_spec.2
    have hia := hpa xa ya hxa hca
    have hib := hpb xb yb hxb hcb
    simp only [nbrFn, dif_pos ha', dif_pos hb'] at hab
    have hs1 : s(xa, ya) = s(v, if xa = v then ya else xa) := by
      split_ifs with h
      · rw [h]
      · rw [hia.resolve_left h, Sym2.eq_swap]
    have hs2 : s(xb, yb) = s(v, if xb = v then yb else xb) := by
      split_ifs with h
      · rw [h]
      · rw [hib.resolve_left h, Sym2.eq_swap]
    have heq : s(xa, ya) = s(xb, yb) := by
      rw [hs1, hs2]; congr 1
    rw [← hca, ← hcb, heq]
  calc (privateColors c v).card
      = ((privateColors c v).image nbrFn).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((repGraph c).neighborFinset v).card := Finset.card_le_card himg
    _ = (repGraph c).degree v := (repGraph c).card_neighborFinset_eq_degree v

/-- If a rainbow subgraph H <= repGraph c contains an embedding of k P_4 U t P_2,
then HasRainbow c ∅ holds. -/
lemma hasRainbow_of_repGraph_embed {n k t : ℕ} (c : Coloring n)
    (f : ForestVertex k t ↪ Fin n)
    (hadj : ∀ e : ForestEdge k t, (repGraph c).Adj (f (endpoints e).1) (f (endpoints e).2)) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  refine ⟨f, fun e e' _ _ hne hcol => hne ?_⟩
  dsimp only at hcol
  have he1 : s(f (endpoints e).1, f (endpoints e).2) ∈ (repGraph c).edgeSet := hadj e
  have he2 : s(f (endpoints e').1, f (endpoints e').2) ∈ (repGraph c).edgeSet := hadj e'
  have hs := repGraph_rainbow c he1 he2 hcol
  have hpair : ((endpoints e).1 = (endpoints e').1 ∧ (endpoints e).2 = (endpoints e').2) ∨
               ((endpoints e).1 = (endpoints e').2 ∧ (endpoints e).2 = (endpoints e').1) := by
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨f.injective h1, f.injective h2⟩
    · exact Or.inr ⟨f.injective h1, f.injective h2⟩
  cases e with
  | inl p =>
    cases e' with
    | inl p' =>
      rcases p with ⟨i, j⟩; rcases p' with ⟨i', j'⟩
      simp only [endpoints, Sum.inl.injEq, Prod.mk.injEq] at hpair
      rcases hpair with ⟨⟨rfl, hj1⟩, ⟨_, _⟩⟩ | ⟨⟨rfl, hj1⟩, ⟨_, hj2⟩⟩
      · congr 2; exact Fin.ext (by simpa using congrArg Fin.val hj1)
      · exfalso
        have h1 := congrArg Fin.val hj1
        have h2 := congrArg Fin.val hj2
        simp at h1 h2; omega
    | inr i' =>
      rcases p with ⟨i, j⟩
      simp [endpoints] at hpair
  | inr i =>
    cases e' with
    | inl p' =>
      rcases p' with ⟨i', j'⟩
      simp [endpoints] at hpair
    | inr i' =>
      simp only [endpoints, Sum.inr.injEq, Prod.mk.injEq] at hpair
      rcases hpair with ⟨⟨rfl, _⟩, _⟩ | ⟨⟨rfl, h01⟩, _⟩
      · rfl
      · exact absurd h01 (by decide)

/-- A rainbow path of length 2m = 4k + 2t in repGraph c gives HasRainbow c ∅. -/
lemma hasRainbow_of_path {n k t : ℕ} (c : Coloring n)
    (p : Fin (4 * k + 2 * t) ↪ Fin n)
    (hp : ∀ i : ℕ, (hi : i + 1 < 4 * k + 2 * t) →
      (repGraph c).Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  let idx : ForestVertex k t ↪ Fin (4 * k + 2 * t) :=
    ⟨fun v => match v with
      | .inl (i, j) => ⟨4 * i.val + j.val, by omega⟩
      | .inr (i, j) => ⟨4 * k + 2 * i.val + j.val, by omega⟩,
     by
      intro a b h
      cases a with
      | inl p1 =>
        cases b with
        | inl p2 =>
          rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
          simp only [Fin.mk.injEq] at h
          have hi : i1 = i2 := Fin.ext (by omega)
          have hj : j1 = j2 := Fin.ext (by omega)
          rw [hi, hj]
        | inr p2 =>
          rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
          simp only [Fin.mk.injEq] at h; omega
      | inr p1 =>
        cases b with
        | inl p2 =>
          rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
          simp only [Fin.mk.injEq] at h; omega
        | inr p2 =>
          rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
          simp only [Fin.mk.injEq] at h
          have hi : i1 = i2 := Fin.ext (by omega)
          have hj : j1 = j2 := Fin.ext (by omega)
          rw [hi, hj]⟩
  apply hasRainbow_of_repGraph_embed c (idx.trans p)
  intro e
  cases e with
  | inl q =>
    rcases q with ⟨i, j⟩
    have hlt : 4 * i.val + j.val + 1 < 4 * k + 2 * t := by omega
    simpa [endpoints, idx, Nat.add_assoc] using hp (4 * i.val + j.val) hlt
  | inr i =>
    have hlt : 4 * k + 2 * i.val + 1 < 4 * k + 2 * t := by omega
    simpa [endpoints, idx, Nat.add_assoc] using hp (4 * k + 2 * i.val) hlt

/-- A path of length 4k + 2(t-1) in repGraph c avoiding color c(u, v) and vertices {u, v}
(for t >= 1, u != v) gives HasRainbow c ∅! -/
lemma hasRainbow_of_path_plus_edge {n k t : ℕ} (ht : 1 ≤ t) (c : Coloring n)
    {u v : Fin n} (huv : u ≠ v)
    (p : Fin (4 * k + 2 * (t - 1)) ↪ Fin n)
    (hp : ∀ i : ℕ, (hi : i + 1 < 4 * k + 2 * (t - 1)) →
      (repGraph c).Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩))
    (hdisj_u : ∀ x, p x ≠ u)
    (hdisj_v : ∀ x, p x ≠ v)
    (hcol_avoid : ∀ i : ℕ, (hi : i + 1 < 4 * k + 2 * (t - 1)) →
      c s(p ⟨i, by omega⟩, p ⟨i + 1, hi⟩) ≠ c s(u, v)) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  let lastT : Fin t := ⟨t - 1, by omega⟩
  let fFun : ForestVertex k t → Fin n
    | .inl (i, j) => p ⟨4 * i.val + j.val, by omega⟩
    | .inr (i, j) =>
      if hi : i.val < t - 1 then p ⟨4 * k + 2 * i.val + j.val, by omega⟩
      else if j = 0 then u else v
  have hf_inj : Function.Injective fFun := by
    intro a b hab
    cases a with
    | inl p1 =>
      cases b with
      | inl p2 =>
        rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
        dsimp [fFun] at hab
        have h := congrArg Fin.val (p.injective hab)
        simp only at h
        have hi : i1 = i2 := Fin.ext (by omega)
        have hj : j1 = j2 := Fin.ext (by omega)
        rw [hi, hj]
      | inr p2 =>
        rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
        dsimp [fFun] at hab
        split_ifs at hab with h2 hj2
        · have h := congrArg Fin.val (p.injective hab); simp at h; omega
        · exact absurd hab (hdisj_u _)
        · exact absurd hab (hdisj_v _)
    | inr p1 =>
      cases b with
      | inl p2 =>
        rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
        dsimp [fFun] at hab
        split_ifs at hab with h1 hj1
        · have h := congrArg Fin.val (p.injective hab); simp at h; omega
        · exact absurd hab.symm (hdisj_u _)
        · exact absurd hab.symm (hdisj_v _)
      | inr p2 =>
        rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
        dsimp [fFun] at hab
        by_cases h1 : i1.val < t - 1 <;> by_cases h2 : i2.val < t - 1
        · simp only [dif_pos h1, dif_pos h2] at hab
          have h := congrArg Fin.val (p.injective hab); simp at h
          have hi : i1 = i2 := Fin.ext (by omega)
          have hj : j1 = j2 := Fin.ext (by omega)
          rw [hi, hj]
        · simp only [dif_pos h1, dif_neg h2] at hab
          split_ifs at hab
          · exact absurd hab (hdisj_u _)
          · exact absurd hab (hdisj_v _)
        · simp only [dif_neg h1, dif_pos h2] at hab
          split_ifs at hab
          · exact absurd hab.symm (hdisj_u _)
          · exact absurd hab.symm (hdisj_v _)
        · simp only [dif_neg h1, dif_neg h2] at hab
          have hi : i1 = i2 := Fin.ext (by omega)
          have hj : j1 = j2 := by
            fin_cases j1 <;> fin_cases j2 <;> simp_all [huv.symm]
          rw [hi, hj]
  let f : ForestVertex k t ↪ Fin n := ⟨fFun, hf_inj⟩
  have hedge_info : ∀ e : ForestEdge k t,
      (e = .inr lastT ∧ s(f (endpoints e).1, f (endpoints e).2) = s(u, v)) ∨
      (∃ i : ℕ, ∃ hi : i + 1 < 4 * k + 2 * (t - 1),
        s(f (endpoints e).1, f (endpoints e).2) = s(p ⟨i, by omega⟩, p ⟨i + 1, hi⟩)) := by
    intro e
    cases e with
    | inl q =>
      rcases q with ⟨i, j⟩
      right
      refine ⟨4 * i.val + j.val, by omega, ?_⟩
      simp [f, fFun, endpoints, Nat.add_assoc]
    | inr i =>
      by_cases hi : i.val < t - 1
      · right
        refine ⟨4 * k + 2 * i.val, by omega, ?_⟩
        simp [f, fFun, endpoints, hi, Nat.add_assoc]
      · left
        have hilast : i = lastT := Fin.ext (by dsimp [lastT]; omega)
        refine ⟨congrArg Sum.inr hilast, ?_⟩
        simp [f, fFun, endpoints, hi]
  refine ⟨f, fun e e' _ _ hne hcol => hne ?_⟩
  dsimp only at hcol
  rcases hedge_info e with ⟨rfl, hs1⟩ | ⟨i1, hi1, hs1⟩
  · rcases hedge_info e' with ⟨rfl, _⟩ | ⟨i2, hi2, hs2⟩
    · rfl
    · exfalso
      rw [hs1, hs2] at hcol
      exact hcol_avoid i2 hi2 hcol.symm
  · rcases hedge_info e' with ⟨rfl, hs2⟩ | ⟨i2, hi2, hs2⟩
    · exfalso
      rw [hs1, hs2] at hcol
      exact hcol_avoid i1 hi1 hcol
    · have hadj1 : s(p ⟨i1, by omega⟩, p ⟨i1 + 1, hi1⟩) ∈ (repGraph c).edgeSet := hp i1 hi1
      have hadj2 : s(p ⟨i2, by omega⟩, p ⟨i2 + 1, hi2⟩) ∈ (repGraph c).edgeSet := hp i2 hi2
      rw [hs1, hs2] at hcol
      have hsym := repGraph_rainbow c hadj1 hadj2 hcol
      have hsame : s(f (endpoints e).1, f (endpoints e).2) =
                   s(f (endpoints e').1, f (endpoints e').2) := by
        rw [hs1, hs2, hsym]
      have hpair : ((endpoints e).1 = (endpoints e').1 ∧ (endpoints e).2 = (endpoints e').2) ∨
                   ((endpoints e).1 = (endpoints e').2 ∧ (endpoints e).2 = (endpoints e').1) := by
        rw [Sym2.eq_iff] at hsame
        rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨f.injective h1, f.injective h2⟩
        · exact Or.inr ⟨f.injective h1, f.injective h2⟩
      cases e with
      | inl q1 =>
        cases e' with
        | inl q2 =>
          rcases q1 with ⟨a1, b1⟩; rcases q2 with ⟨a2, b2⟩
          simp only [endpoints, Sum.inl.injEq, Prod.mk.injEq] at hpair
          rcases hpair with ⟨⟨rfl, hb1⟩, _⟩ | ⟨⟨rfl, hb1⟩, ⟨_, hb2⟩⟩
          · congr 2; exact Fin.ext (by simpa using congrArg Fin.val hb1)
          · exfalso
            have x1 := congrArg Fin.val hb1; have x2 := congrArg Fin.val hb2
            simp at x1 x2; omega
        | inr a2 => rcases q1 with ⟨_, _⟩; simp [endpoints] at hpair
      | inr a1 =>
        cases e' with
        | inl q2 => rcases q2 with ⟨_, _⟩; simp [endpoints] at hpair
        | inr a2 =>
          simp only [endpoints, Sum.inr.injEq, Prod.mk.injEq] at hpair
          rcases hpair with ⟨⟨rfl, _⟩, _⟩ | ⟨⟨rfl, h01⟩, _⟩
          · rfl
          · exact absurd h01 (by decide)

end OMA.P2512
end Defs


section LowerBounds

open scoped Classical
open OMA.S_arxiv_2512_10676
open OMA.P2512

namespace OMA.P2512.LowerBounds

/-- Extract a rainbow (2*k + t)-matching from HasRainbow c Finset.univ. -/
lemma exists_rainbow_matching {n k t : ℕ} {c : Coloring n}
    (h : HasRainbow (k := k) (t := t) c (Finset.univ : Finset (Fin k))) :
    ∃ g : Fin (2 * k + t) × Fin 2 ↪ Fin n,
      Function.Injective (fun i : Fin (2 * k + t) => c s(g (i, 0), g (i, 1))) := by
  obtain ⟨f, hf⟩ := h
  let toV : Fin (2 * k + t) × Fin 2 → ForestVertex k t := fun ⟨i, b⟩ =>
    if hi : i.val < 2 * k then
      .inl (⟨i.val / 2, by omega⟩, ⟨2 * (i.val % 2) + b.val, by omega⟩)
    else
      .inr (⟨i.val - 2 * k, by omega⟩, b)
  have htoV_inj : Function.Injective toV := by
    intro ⟨i1, b1⟩ ⟨i2, b2⟩ heq
    dsimp [toV] at heq
    by_cases h1 : i1.val < 2 * k <;> by_cases h2 : i2.val < 2 * k
    · simp only [dif_pos h1, dif_pos h2, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at heq
      have hi : i1 = i2 := Fin.ext (by omega)
      have hb : b1 = b2 := Fin.ext (by omega)
      rw [hi, hb]
    · simp only [dif_pos h1, dif_neg h2] at heq; cases heq
    · simp only [dif_neg h1, dif_pos h2] at heq; cases heq
    · simp only [dif_neg h1, dif_neg h2, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at heq
      have hi : i1 = i2 := Fin.ext (by omega)
      rw [hi, heq.2]
  let toE : Fin (2 * k + t) → ForestEdge k t := fun i =>
    if hi : i.val < 2 * k then
      .inl (⟨i.val / 2, by omega⟩, ⟨2 * (i.val % 2), by omega⟩)
    else
      .inr ⟨i.val - 2 * k, by omega⟩
  have htoE_inj : Function.Injective toE := by
    intro i1 i2 heq
    dsimp [toE] at heq
    by_cases h1 : i1.val < 2 * k <;> by_cases h2 : i2.val < 2 * k
    · simp only [dif_pos h1, dif_pos h2, Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at heq
      exact Fin.ext (by omega)
    · simp only [dif_pos h1, dif_neg h2] at heq; cases heq
    · simp only [dif_neg h1, dif_pos h2] at heq; cases heq
    · simp only [dif_neg h1, dif_neg h2, Sum.inr.injEq, Fin.mk.injEq] at heq
      exact Fin.ext (by omega)
  have htoE_ret : ∀ i, Retained (Finset.univ : Finset (Fin k)) (toE i) := by
    intro i
    dsimp [toE]
    split_ifs with hi
    · left
      intro hEq
      have hval := congrArg Fin.val hEq
      simp only [Fin.val_one'] at hval
      omega
    · trivial
  have htoE_end : ∀ i, endpoints (toE i) = (toV (i, 0), toV (i, 1)) := by
    intro i
    dsimp [toE, toV]
    split_ifs with hi
    · simp only [endpoints, Prod.mk.injEq, Sum.inl.injEq, true_and]
      exact ⟨Fin.ext (by simp), Fin.ext (by simp)⟩
    · simp only [endpoints]
  let embV : Fin (2 * k + t) × Fin 2 ↪ ForestVertex k t := ⟨toV, htoV_inj⟩
  let g : Fin (2 * k + t) × Fin 2 ↪ Fin n := embV.trans f
  refine ⟨g, fun i1 i2 heq => ?_⟩
  by_contra hne
  apply hf (toE i1) (toE i2) (htoE_ret i1) (htoE_ret i2) (htoE_inj.ne hne)
  dsimp only
  rw [htoE_end i1, htoE_end i2]
  simpa [g, embV] using heq

/-- Helper: lower bound on antiRamsey from an explicit avoiding coloring. -/
lemma le_antiRamsey_of_coloring {n k t B : ℕ} (c : Coloring n)
    (hcard : B ≤ usedColors c) (hfree : ¬ HasRainbow (k := k) (t := t) c Finset.univ) :
    B ≤ antiRamsey n k t Finset.univ := by
  refine le_trans hcard ?_
  unfold antiRamsey
  apply le_csSup
  · refine ⟨n.choose 2 + 1, ?_⟩
    rintro _ ⟨d, rfl, _⟩
    exact usedColors_le n d
  · exact ⟨c, rfl, hfree⟩

/-- Helper: injectively color a subset `E` of non-diagonal Sym2 pairs with `|E|` distinct colors,
and give all other pairs a single extra color. -/
noncomputable def edgeEquiv {n : ℕ} (E : Finset (Sym2 (Fin n))) : { e // e ∈ E } ≃ Fin E.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe E)

lemma edgeSet_card_le_choose {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hE_nodiag : ∀ e ∈ E, ¬ e.IsDiag) : E.card ≤ n.choose 2 := by
  have hsub : E ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ x y => exact (Sym2.mk_isDiag_iff.not.mp (hE_nodiag _ he))
  have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  exact le_trans (Finset.card_le_card hsub) (le_of_eq htop)

noncomputable def coloringFromEdgeSet {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hE_nodiag : ∀ e ∈ E, ¬ e.IsDiag) : Coloring n :=
  have hle : E.card ≤ n.choose 2 := edgeSet_card_le_choose E hE_nodiag
  fun e =>
    if he : e ∈ E then
      ⟨(edgeEquiv E ⟨e, he⟩).val, by omega⟩
    else
      ⟨E.card, by omega⟩

lemma coloringFromEdgeSet_usedColors {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (hE_nodiag : ∀ e ∈ E, ¬ e.IsDiag)
    (hE_extra : ∃ u v : Fin n, u ≠ v ∧ s(u, v) ∉ E) :
    usedColors (coloringFromEdgeSet E hE_nodiag) = E.card + 1 := by
  let c := coloringFromEdgeSet E hE_nodiag
  have hle : E.card ≤ n.choose 2 := edgeSet_card_le_choose E hE_nodiag
  rw [← card_colorSet]
  have hcs : colorSet c = Finset.univ.filter (fun a : Fin (n.choose 2 + 1) => a.val < E.card + 1) := by
    ext a
    simp only [colorSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, v, _, rfl⟩
      dsimp only [c, coloringFromEdgeSet]
      split_ifs with he
      · exact Nat.lt_succ_of_lt (edgeEquiv E ⟨s(u, v), he⟩).isLt
      · simp
    · intro ha
      by_cases hlt : a.val < E.card
      · let e := (edgeEquiv E).symm ⟨a.val, hlt⟩
        have hnd := hE_nodiag e.1 e.2
        have hex : ∃ u v : Fin n, s(u, v) = e.1 := by
          induction e.1 using Sym2.ind with | _ u v => exact ⟨u, v, rfl⟩
        obtain ⟨u, v, huv_eq⟩ := hex
        have huv : u ≠ v := by
          rw [← huv_eq] at hnd
          exact Sym2.mk_isDiag_iff.not.mp hnd
        refine ⟨u, v, huv, ?_⟩
        dsimp only [c, coloringFromEdgeSet]
        rw [huv_eq, dif_pos e.2]
        apply Fin.ext
        have h1 : edgeEquiv E ⟨e.1, e.2⟩ = ⟨a.val, hlt⟩ := by
          simp [e]
        simpa using congrArg Fin.val h1
      · have haeq : a.val = E.card := by omega
        obtain ⟨u, v, huv, hnot⟩ := hE_extra
        refine ⟨u, v, huv, ?_⟩
        dsimp only [c, coloringFromEdgeSet]
        rw [dif_neg hnot]
        exact Fin.ext haeq.symm
  rw [hcs]
  let f : Fin (E.card + 1) → Fin (n.choose 2 + 1) := fun i => ⟨i.val, by omega⟩
  have hf : Finset.univ.image f =
      Finset.univ.filter (fun a : Fin (n.choose 2 + 1) => a.val < E.card + 1) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩; exact i.isLt
    · intro h; exact ⟨⟨a.val, h⟩, Fin.ext rfl⟩
  rw [← hf, Finset.card_image_of_injective _ (fun x y h => Fin.ext (by simpa [f] using h)),
      Finset.card_fin]

/-- 1. Star Lower Bound: C(m-2, 2) + (m-2)*(n-m+2) + 1 <= AR(n, m K_2). -/
lemma star_lower_bound {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hn : 4 * k + 2 * t ≤ n) :
    let m := 2 * k + t
    (m - 2).choose 2 + (m - 2) * (n - m + 2) + 1 ≤ antiRamsey n k t Finset.univ := by
  intro m
  have hm3 : 3 ≤ m := by omega
  have h2m : 2 * m ≤ n := by omega
  let A : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => v.val < m - 2)
  have hA_card : A.card = m - 2 := by
    let f : Fin (m - 2) → Fin n := fun i => ⟨i.val, by omega⟩
    have himg : Finset.univ.image f = A := by
      ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, A, Finset.mem_filter]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun hv => ⟨⟨v.val, hv⟩, Fin.ext rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective _ (fun x y h => Fin.ext (by simpa [f] using h)),
        Finset.card_fin]
  let E : Finset (Sym2 (Fin n)) :=
    (⊤ : SimpleGraph (Fin n)).edgeFinset.filter (fun e => ∃ v ∈ A, v ∈ e)
  have hE_nodiag : ∀ e ∈ E, ¬ e.IsDiag := by
    intro e he
    have htop := (Finset.mem_filter.mp he).1
    rw [SimpleGraph.mem_edgeFinset] at htop
    induction e using Sym2.ind with | _ x y => exact Sym2.mk_isDiag_iff.not.mpr htop
  have hE_card : E.card = (m - 2).choose 2 + (m - 2) * (n - m + 2) := by
    let B : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => m - 2 ≤ v.val)
    have hB_card : B.card = n - (m - 2) := by
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro v ha hb
        simp only [A, B, Finset.mem_filter] at ha hb; omega
      have hunion : A ∪ B = Finset.univ := by
        ext v; simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; omega
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_fin, hA_card] at hsum; omega
    let E_comp : Finset (Sym2 (Fin n)) :=
      (⊤ : SimpleGraph (Fin n)).edgeFinset.filter (fun e => ∀ v ∈ A, v ∉ e)
    have hdisjE : Disjoint E E_comp := by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨v, hvA, hve⟩ := (Finset.mem_filter.mp h1).2
      exact (Finset.mem_filter.mp h2).2 v hvA hve
    have hunionE : E ∪ E_comp = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
      ext e
      simp only [Finset.mem_union, E, E_comp, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hex : ∃ v ∈ A, v ∈ e
        · exact Or.inl ⟨h, hex⟩
        · push Not at hex; exact Or.inr ⟨h, hex⟩
    have hEc_card : E_comp.card = B.card.choose 2 := by
      rw [← Finset.card_powersetCard 2 B]
      refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
      · intro e he
        have htop := (Finset.mem_filter.mp he).1
        have hnotA := (Finset.mem_filter.mp he).2
        rw [SimpleGraph.mem_edgeFinset] at htop
        rw [Finset.mem_powersetCard]
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : x ≠ y := htop
          refine ⟨?_, ?_⟩
          · intro w hw
            rw [Sym2.mem_toFinset] at hw
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
            by_contra hlt; push Not at hlt
            exact hnotA w (by simp [A, hlt]) hw
          · rw [Sym2.card_toFinset_of_not_isDiag _ (Sym2.mk_isDiag_iff.not.mpr hxy)]
      · intro e1 _ e2 _ heq
        ext x
        simpa [Sym2.mem_toFinset] using Finset.ext_iff.mp heq x
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs.2
        refine ⟨s(x, y), ?_, ?_⟩
        · rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
          refine ⟨hxy, fun v hvA hve => ?_⟩
          have hvB : v ∈ B := hs.1 (by simpa [Sym2.mem_iff] using hve)
          simp only [A, B, Finset.mem_filter] at hvA hvB; omega
        · ext w; simp [Sym2.mem_toFinset, Sym2.mem_iff]
    have htop_card : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have hsumE : E.card + E_comp.card = n.choose 2 := by
      rw [← Finset.card_union_of_disjoint hdisjE, hunionE, htop_card]
    rw [hEc_card, hB_card] at hsumE
    have hch : ∀ a : ℕ, 2 * a.choose 2 = a * (a - 1) := fun a => by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd]
    have h1 := hch n
    have h2 := hch (n - m + 2)
    have h3 := hch (m - 2)
    have hnm : n - (m - 2) = n - m + 2 := by omega
    rw [hnm] at hsumE
    have h2' : n - m + 2 - 1 = n - m + 1 := by omega
    have h3' : m - 2 - 1 = m - 3 := by omega
    rw [h2'] at h2; rw [h3'] at h3
    zify [show 1 ≤ n by omega, show 2 ≤ m by omega, show 3 ≤ m by omega, show m ≤ n by omega]
      at hsumE h1 h2 h3 ⊢
    nlinarith
  have hE_extra : ∃ u v : Fin n, u ≠ v ∧ s(u, v) ∉ E := by
    refine ⟨⟨m - 2, by omega⟩, ⟨m - 1, by omega⟩, by simp [Fin.ext_iff]; omega, ?_⟩
    intro hmem
    obtain ⟨w, hwA, hwe⟩ := (Finset.mem_filter.mp hmem).2
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hwA
    rw [Sym2.mem_iff] at hwe
    rcases hwe with rfl | rfl
    · simp at hwA
    · simp at hwA; omega
  let c := coloringFromEdgeSet E hE_nodiag
  apply le_antiRamsey_of_coloring c
  · rw [coloringFromEdgeSet_usedColors E hE_nodiag hE_extra, hE_card]
  · intro hrain
    obtain ⟨g, hginj⟩ := exists_rainbow_matching hrain
    let hit : Finset (Fin m) := Finset.univ.filter (fun i => s(g (i, 0), g (i, 1)) ∈ E)
    have hhit_le : hit.card ≤ m - 2 := by
      let pick : Fin m → Fin n := fun i =>
        if g (i, 0) ∈ A then g (i, 0) else g (i, 1)
      have himg : hit.image pick ⊆ A := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        have hE_i := (Finset.mem_filter.mp hi).2
        obtain ⟨w, hwA, hwe⟩ := (Finset.mem_filter.mp hE_i).2
        rw [Sym2.mem_iff] at hwe
        dsimp [pick]
        split_ifs with h0
        · exact h0
        · rcases hwe with rfl | rfl
          · exact absurd hwA h0
          · exact hwA
      have hinj : Set.InjOn pick (hit : Set (Fin m)) := by
        intro i1 _ i2 _ heq
        dsimp [pick] at heq
        split_ifs at heq <;>
        · have hpair := g.injective heq
          exact congrArg Prod.fst hpair
      calc hit.card = (hit.image pick).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ A.card := Finset.card_le_card himg
        _ = m - 2 := hA_card
    let miss : Finset (Fin m) := Finset.univ.filter (fun i => s(g (i, 0), g (i, 1)) ∉ E)
    have hmiss_card : 2 ≤ miss.card := by
      have hdisj : Disjoint hit miss := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : hit ∪ miss = Finset.univ := by
        ext i; simp only [Finset.mem_union, hit, miss, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; exact em _
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_fin] at hsum; omega
    obtain ⟨i1, hi1, i2, hi2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < miss.card)
    have hm1 := (Finset.mem_filter.mp hi1).2
    have hm2 := (Finset.mem_filter.mp hi2).2
    have hcol : c s(g (i1, 0), g (i1, 1)) = c s(g (i2, 0), g (i2, 1)) := by
      dsimp only [c, coloringFromEdgeSet]
      rw [dif_neg hm1, dif_neg hm2]
    exact hne (hginj hcol)

/-- 2. Clique Lower Bound: C(2m - 3, 2) + 1 <= AR(n, m K_2). -/
lemma clique_lower_bound {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hn : 4 * k + 2 * t ≤ n) :
    let m := 2 * k + t
    (2 * m - 3).choose 2 + 1 ≤ antiRamsey n k t Finset.univ := by
  intro m
  have hm3 : 3 ≤ m := by omega
  have h2m : 2 * m ≤ n := by omega
  let A : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => v.val < 2 * m - 3)
  have hA_card : A.card = 2 * m - 3 := by
    let f : Fin (2 * m - 3) → Fin n := fun i => ⟨i.val, by omega⟩
    have himg : Finset.univ.image f = A := by
      ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, A, Finset.mem_filter]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun hv => ⟨⟨v.val, hv⟩, Fin.ext rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective _ (fun x y h => Fin.ext (by simpa [f] using h)),
        Finset.card_fin]
  let E : Finset (Sym2 (Fin n)) :=
    (⊤ : SimpleGraph (Fin n)).edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ A)
  have hE_nodiag : ∀ e ∈ E, ¬ e.IsDiag := by
    intro e he
    have htop := (Finset.mem_filter.mp he).1
    rw [SimpleGraph.mem_edgeFinset] at htop
    induction e using Sym2.ind with | _ x y => exact Sym2.mk_isDiag_iff.not.mpr htop
  have hE_card : E.card = (2 * m - 3).choose 2 := by
    rw [← hA_card, ← Finset.card_powersetCard 2 A]
    refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
    · intro e he
      have htop := (Finset.mem_filter.mp he).1
      have hsub := (Finset.mem_filter.mp he).2
      rw [SimpleGraph.mem_edgeFinset] at htop
      rw [Finset.mem_powersetCard]
      induction e using Sym2.ind with
      | _ x y =>
        refine ⟨fun w hw => hsub w (Sym2.mem_toFinset.mp hw),
                Sym2.card_toFinset_of_not_isDiag _ (Sym2.mk_isDiag_iff.not.mpr htop)⟩
    · intro e1 _ e2 _ heq
      ext x; simpa [Sym2.mem_toFinset] using Finset.ext_iff.mp heq x
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs.2
      refine ⟨s(x, y), ?_, by ext w; simp [Sym2.mem_toFinset, Sym2.mem_iff]⟩
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨hxy, fun v hv => hs.1 (by simpa [Sym2.mem_iff] using hv)⟩
  have hE_extra : ∃ u v : Fin n, u ≠ v ∧ s(u, v) ∉ E := by
    refine ⟨⟨2 * m - 3, by omega⟩, ⟨2 * m - 2, by omega⟩, by simp [Fin.ext_iff]; omega, ?_⟩
    intro hmem
    have hsub := (Finset.mem_filter.mp hmem).2 ⟨2 * m - 3, by omega⟩ (by simp)
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hsub; omega
  let c := coloringFromEdgeSet E hE_nodiag
  apply le_antiRamsey_of_coloring c
  · rw [coloringFromEdgeSet_usedColors E hE_nodiag hE_extra, hE_card]
  · intro hrain
    obtain ⟨g, hginj⟩ := exists_rainbow_matching hrain
    let inside : Finset (Fin m) := Finset.univ.filter (fun i => s(g (i, 0), g (i, 1)) ∈ E)
    have hinside_le : 2 * inside.card ≤ 2 * m - 3 := by
      let pts : Finset (Fin n) := (inside ×ˢ (Finset.univ : Finset (Fin 2))).image g
      have hpts_sub : pts ⊆ A := by
        intro v hv
        obtain ⟨⟨i, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hv
        have hi := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
        have hsub := (Finset.mem_filter.mp hi).2
        fin_cases b
        · exact hsub _ (by simp)
        · exact hsub _ (by simp)
      have hpts_card : pts.card = 2 * inside.card := by
        rw [Finset.card_image_of_injective _ g.injective, Finset.card_product, Finset.card_fin]
        ring
      calc 2 * inside.card = pts.card := hpts_card.symm
        _ ≤ A.card := Finset.card_le_card hpts_sub
        _ = 2 * m - 3 := hA_card
    let miss : Finset (Fin m) := Finset.univ.filter (fun i => s(g (i, 0), g (i, 1)) ∉ E)
    have hmiss_card : 2 ≤ miss.card := by
      have hdisj : Disjoint inside miss := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : inside ∪ miss = Finset.univ := by
        ext i; simp only [Finset.mem_union, inside, miss, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; exact em _
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_fin] at hsum; omega
    obtain ⟨i1, hi1, i2, hi2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < miss.card)
    have hm1 := (Finset.mem_filter.mp hi1).2
    have hm2 := (Finset.mem_filter.mp hi2).2
    have hcol : c s(g (i1, 0), g (i1, 1)) = c s(g (i2, 0), g (i2, 1)) := by
      dsimp only [c, coloringFromEdgeSet]
      rw [dif_neg hm1, dif_neg hm2]
    exact hne (hginj hcol)

/-- 3. Haas-Young Spanning Lower Bound: C(2m - 3, 2) + 2 <= AR(2m, m K_2) for m >= 3. -/
lemma haas_young_lower_bound {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    let m := 2 * k + t
    (2 * m - 3).choose 2 + 2 ≤ antiRamsey (2 * m) k t Finset.univ := by
  intro m
  have hm3 : 3 ≤ m := by omega
  let n := 2 * m
  let x : Fin n := ⟨2 * m - 3, by omega⟩
  let y : Fin n := ⟨2 * m - 2, by omega⟩
  let z : Fin n := ⟨2 * m - 1, by omega⟩
  let A : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => v.val < 2 * m - 3)
  have hA_card : A.card = 2 * m - 3 := by
    let f : Fin (2 * m - 3) → Fin n := fun i => ⟨i.val, by omega⟩
    have himg : Finset.univ.image f = A := by
      ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, A, Finset.mem_filter]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun hv => ⟨⟨v.val, hv⟩, Fin.ext rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [f] using h)),
        Finset.card_fin]
  let E : Finset (Sym2 (Fin n)) :=
    (⊤ : SimpleGraph (Fin n)).edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ A)
  have hE_card : E.card = (2 * m - 3).choose 2 := by
    rw [← hA_card, ← Finset.card_powersetCard 2 A]
    refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
    · intro e he
      have htop := (Finset.mem_filter.mp he).1
      have hsub := (Finset.mem_filter.mp he).2
      rw [SimpleGraph.mem_edgeFinset] at htop
      rw [Finset.mem_powersetCard]
      induction e using Sym2.ind with
      | _ a b =>
        refine ⟨fun w hw => hsub w (Sym2.mem_toFinset.mp hw),
                Sym2.card_toFinset_of_not_isDiag _ (Sym2.mk_isDiag_iff.not.mpr htop)⟩
    · intro e1 _ e2 _ heq
      ext v; simpa [Sym2.mem_toFinset] using Finset.ext_iff.mp heq v
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      refine ⟨s(a, b), ?_, by ext w; simp [Sym2.mem_toFinset, Sym2.mem_iff]⟩
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨hab, fun v hv => hs.1 (by simpa [Sym2.mem_iff] using hv)⟩
  have hE_le : E.card + 2 ≤ n.choose 2 + 1 := by
    rw [hE_card]
    have hch : ∀ a : ℕ, 2 * a.choose 2 = a * (a - 1) := fun a => by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd]
    have h1 := hch (2 * m - 3)
    have h2 := hch n
    have h1' : 2 * m - 3 - 1 = 2 * m - 4 := by omega
    rw [h1'] at h1
    zify [show 3 ≤ 2 * m by omega, show 4 ≤ 2 * m by omega, show 1 ≤ n by omega] at h1 h2 ⊢
    nlinarith [show (n : ℤ) = 2 * m by omega, show (3 : ℤ) ≤ m by omega]
  let c1 : Fin (n.choose 2 + 1) := ⟨E.card, by omega⟩
  let c2 : Fin (n.choose 2 + 1) := ⟨E.card + 1, by omega⟩
  let isC1 (e : Sym2 (Fin n)) : Prop := e = s(y, z) ∨ (x ∈ e ∧ ∃ a ∈ A, a ∈ e)
  let c : Coloring n := fun e =>
    if he : e ∈ E then
      ⟨(edgeEquiv E ⟨e, he⟩).val, by omega⟩
    else if isC1 e then c1 else c2
  have hc_used : usedColors c = E.card + 2 := by
    rw [← card_colorSet]
    have hcs : colorSet c = Finset.univ.filter (fun a : Fin (n.choose 2 + 1) => a.val < E.card + 2) := by
      ext a
      simp only [colorSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, v, _, rfl⟩
        dsimp only [c]
        split_ifs with he hc1
        · exact Nat.lt_trans (edgeEquiv E ⟨s(u, v), he⟩).isLt (by omega)
        · simp [c1]
        · simp [c2]
      · intro ha
        by_cases hlt : a.val < E.card
        · let e := (edgeEquiv E).symm ⟨a.val, hlt⟩
          have htop := (Finset.mem_filter.mp e.2).1
          rw [SimpleGraph.mem_edgeFinset] at htop
          have hex : ∃ u v : Fin n, s(u, v) = e.1 := by
            induction e.1 using Sym2.ind with | _ u v => exact ⟨u, v, rfl⟩
          obtain ⟨u, v, huv_eq⟩ := hex
          have huv : u ≠ v := by rw [← huv_eq] at htop; exact htop
          refine ⟨u, v, huv, ?_⟩
          dsimp only [c]
          rw [huv_eq, dif_pos e.2]
          apply Fin.ext
          have h1 : edgeEquiv E ⟨e.1, e.2⟩ = ⟨a.val, hlt⟩ := by
            simp [e]
          simpa using congrArg Fin.val h1
        · by_cases ha1 : a.val = E.card
          · refine ⟨y, z, by simp [y, z, Fin.ext_iff]; omega, ?_⟩
            have hnotE : s(y, z) ∉ E := by
              intro hmem
              have hyA := (Finset.mem_filter.mp hmem).2 y (by simp)
              simp only [A, y, Finset.mem_filter, Finset.mem_univ, true_and] at hyA; omega
            dsimp only [c]
            rw [dif_neg hnotE, if_pos (Or.inl rfl)]
            exact Fin.ext ha1.symm
          · have ha2 : a.val = E.card + 1 := by omega
            refine ⟨x, y, by simp [x, y, Fin.ext_iff]; omega, ?_⟩
            have hnotE : s(x, y) ∉ E := by
              intro hmem
              have hxA := (Finset.mem_filter.mp hmem).2 x (by simp)
              simp only [A, x, Finset.mem_filter, Finset.mem_univ, true_and] at hxA; omega
            have hnot1 : ¬ isC1 s(x, y) := by
              rintro (heq | ⟨_, a0, ha0, hmem⟩)
              · rw [Sym2.eq_iff] at heq
                rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                · have := congrArg Fin.val h1; simp [x, y] at this; omega
                · have := congrArg Fin.val h1; simp [x, z] at this; omega
              · rw [Sym2.mem_iff] at hmem
                simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha0
                rcases hmem with rfl | rfl
                · simp [x] at ha0
                · simp [y] at ha0; omega
            dsimp only [c]
            rw [dif_neg hnotE, if_neg hnot1]
            exact Fin.ext ha2.symm
    rw [hcs]
    let f : Fin (E.card + 2) → Fin (n.choose 2 + 1) := fun i => ⟨i.val, by omega⟩
    have hf : Finset.univ.image f =
        Finset.univ.filter (fun a : Fin (n.choose 2 + 1) => a.val < E.card + 2) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun h => ⟨⟨a.val, h⟩, Fin.ext rfl⟩⟩
    rw [← hf, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [f] using h)),
        Finset.card_fin]
  apply le_antiRamsey_of_coloring c
  · rw [hc_used, hE_card]
  · intro hrain
    obtain ⟨g, hginj⟩ := exists_rainbow_matching hrain
    have hg_surj : Function.Surjective g :=
      ((Fintype.bijective_iff_injective_and_card g).mpr ⟨g.injective, by simp [n]; ring⟩).2
    have hnotE_of : ∀ {u v : Fin n}, u ∉ A → s(u, v) ∉ E := by
      intro u v hu hmem
      exact hu ((Finset.mem_filter.mp hmem).2 u (by simp))
    have hx_notA : x ∉ A := by simp [A, x]
    have hy_notA : y ∉ A := by simp [A, y]; omega
    have hz_notA : z ∉ A := by simp [A, z]; omega
    have hxy : x ≠ y := by simp [x, y, Fin.ext_iff]; omega
    have hxz : x ≠ z := by simp [x, z, Fin.ext_iff]; omega
    have hyz : y ≠ z := by simp [y, z, Fin.ext_iff]; omega
    have hcol_yz : c s(y, z) = c1 := by
      dsimp only [c]; rw [dif_neg (hnotE_of hy_notA), if_pos (Or.inl rfl)]
    have hcol_xa : ∀ a ∈ A, c s(x, a) = c1 := by
      intro a ha
      dsimp only [c]; rw [dif_neg (hnotE_of hx_notA), if_pos (Or.inr ⟨by simp, a, ha, by simp⟩)]
    have hcol_xy : c s(x, y) = c2 := by
      dsimp only [c]
      rw [dif_neg (hnotE_of hx_notA), if_neg]
      rintro (heq | ⟨_, a, ha, hmem⟩)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hxy h1; exact hxz h1]
      · rw [Sym2.mem_iff] at hmem
        rcases hmem with rfl | rfl <;> [exact hx_notA ha; exact hy_notA ha]
    have hcol_xz : c s(x, z) = c2 := by
      dsimp only [c]
      rw [dif_neg (hnotE_of hx_notA), if_neg]
      rintro (heq | ⟨_, a, ha, hmem⟩)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hxy h1; exact hxz h1]
      · rw [Sym2.mem_iff] at hmem
        rcases hmem with rfl | rfl <;> [exact hx_notA ha; exact hz_notA ha]
    have hcol_ya : ∀ a ∈ A, c s(y, a) = c2 := by
      intro a ha
      dsimp only [c]
      rw [dif_neg (hnotE_of hy_notA), if_neg]
      rintro (heq | ⟨hxmem, _, _, _⟩)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hz_notA (h2 ▸ ha)
        · exact hyz h1
      · rw [Sym2.mem_iff] at hxmem
        rcases hxmem with h1 | h2
        · exact hxy h1
        · exact hx_notA (h2 ▸ ha)
    have hcol_za : ∀ a ∈ A, c s(z, a) = c2 := by
      intro a ha
      dsimp only [c]
      rw [dif_neg (hnotE_of hz_notA), if_neg]
      rintro (heq | ⟨hxmem, _, _, _⟩)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hyz.symm h1
        · exact hy_notA (h2 ▸ ha)
      · rw [Sym2.mem_iff] at hxmem
        rcases hxmem with h1 | h2
        · exact hxz h1
        · exact hx_notA (h2 ▸ ha)
    obtain ⟨⟨ix, bx⟩, hgx⟩ := hg_surj x
    obtain ⟨⟨iy, by_⟩, hgy⟩ := hg_surj y
    obtain ⟨⟨iz, bz⟩, hgz⟩ := hg_surj z
    let partner (i : Fin m) (b : Fin 2) : Fin n := g (i, if b = 0 then 1 else 0)
    have hedge_eq : ∀ i b, s(g (i, 0), g (i, 1)) = s(g (i, b), partner i b) := by
      intro i b; fin_cases b <;> simp [partner, Sym2.eq_swap]
    have hpart_ne : ∀ i b, partner i b ≠ g (i, b) := by
      intro i b h
      have hp := g.injective h
      fin_cases b <;> simp at hp
    have hmemA_or : ∀ v : Fin n, v ∈ A ∨ v = x ∨ v = y ∨ v = z := by
      intro v
      by_cases hlt : v.val < 2 * m - 3
      · exact Or.inl (by simp [A, hlt])
      · right
        have hv := v.isLt
        rcases (show v.val = 2 * m - 3 ∨ v.val = 2 * m - 2 ∨ v.val = 2 * m - 1 by omega)
          with h1 | h2 | h3
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Or.inl (Fin.ext h2))
        · exact Or.inr (Or.inr (Fin.ext h3))
    by_cases hiyz : iy = iz
    · have hixy : ix ≠ iy := by
        intro heq; subst heq; subst hiyz
        have : bx = by_ ∨ bx = bz ∨ by_ = bz := by
          fin_cases bx <;> fin_cases by_ <;> fin_cases bz <;> simp
        rcases this with h1 | h2 | h3
        · exact hxy (by rw [← hgx, ← hgy, h1])
        · exact hxz (by rw [← hgx, ← hgz, h2])
        · exact hyz (by rw [← hgy, ← hgz, h3])
      have hpy : partner iy by_ = z := by
        have hne : by_ ≠ bz := fun h => hyz (by rw [← hgy, ← hgz, hiyz, h])
        fin_cases by_ <;> fin_cases bz <;> simp_all [partner]
      have hpx_A : partner ix bx ∈ A := by
        rcases hmemA_or (partner ix bx) with hA | hx' | hy' | hz'
        · exact hA
        · exact absurd (hx'.trans hgx.symm) (hpart_ne ix bx)
        · exact absurd (congrArg Prod.fst (g.injective (hy'.trans hgy.symm))) hixy
        · exact absurd (congrArg Prod.fst (g.injective (hz'.trans hgz.symm))) (hiyz ▸ hixy)
      have hc_iy : c s(g (iy, 0), g (iy, 1)) = c1 := by
        rw [hedge_eq iy by_, hgy, hpy, hcol_yz]
      have hc_ix : c s(g (ix, 0), g (ix, 1)) = c1 := by
        rw [hedge_eq ix bx, hgx, hcol_xa _ hpx_A]
      exact hixy (hginj (hc_ix.trans hc_iy.symm))
    · have hc_iy : c s(g (iy, 0), g (iy, 1)) = c2 := by
        rw [hedge_eq iy by_, hgy]
        rcases hmemA_or (partner iy by_) with hA | hx' | hy' | hz'
        · exact hcol_ya _ hA
        · rw [hx', Sym2.eq_swap]; exact hcol_xy
        · exact absurd (hy'.trans hgy.symm) (hpart_ne iy by_)
        · exact absurd (congrArg Prod.fst (g.injective (hz'.trans hgz.symm))) hiyz
      have hc_iz : c s(g (iz, 0), g (iz, 1)) = c2 := by
        rw [hedge_eq iz bz, hgz]
        rcases hmemA_or (partner iz bz) with hA | hx' | hy' | hz'
        · exact hcol_za _ hA
        · rw [hx', Sym2.eq_swap]; exact hcol_xz
        · exact absurd (congrArg Prod.fst (g.injective (hy'.trans hgy.symm))) (Ne.symm hiyz)
        · exact absurd (hz'.trans hgz.symm) (hpart_ne iz bz)
      exact hiyz (hginj (hc_iy.trans hc_iz.symm))

/-- Master lower bound: L n (2k + t) <= AR(n, (2k + t) K_2) for all 1 <= k, 1 <= t, 4k + 2t <= n. -/
theorem L_le_antiRamsey_univ {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hn : 4 * k + 2 * t ≤ n) :
    L n (2 * k + t) ≤ antiRamsey n k t Finset.univ := by
  unfold L
  split_ifs with hsp
  · subst hsp
    apply max_le
    · exact haas_young_lower_bound hk ht
    · have hst := star_lower_bound hk ht hn
      dsimp only at hst
      have hsub : 2 * (2 * k + t) - (2 * k + t) + 2 = 2 * k + t + 2 := by omega
      rwa [hsub] at hst
  · apply max_le
    · exact clique_lower_bound hk ht hn
    · exact star_lower_bound hk ht hn

end OMA.P2512.LowerBounds
end LowerBounds


section CoreTools

open scoped Classical
open OMA.S_arxiv_2512_10676

namespace OMA.P2512

/-! ## Section 1: Induced neighborhoods, degrees, edges, and handshaking -/

noncomputable def nbrsIn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
    Finset (Fin n) :=
  S.filter (fun w => G.Adj v w)

noncomputable def degIn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) : ℕ :=
  (nbrsIn G S v).card

noncomputable def edgesIn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)

noncomputable def edgesBetween {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter (fun e => ∃ a ∈ A, ∃ b ∈ B, e = s(a, b))

lemma mem_nbrsIn {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {v w : Fin n} :
    w ∈ nbrsIn G S v ↔ w ∈ S ∧ G.Adj v w := by
  simp [nbrsIn]

lemma degIn_le_card {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
    degIn G S v ≤ S.card :=
  Finset.card_filter_le _ _

lemma degIn_erase_self {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
    degIn G (S.erase v) v = degIn G S v := by
  unfold degIn nbrsIn
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hw⟩, ha⟩ => ⟨hw, ha⟩, fun ⟨hw, ha⟩ => ⟨⟨fun h => G.loopless.irrefl v (h ▸ ha), hw⟩, ha⟩⟩

lemma degIn_le_card_sub_one {n : ℕ} (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ S) : degIn G S v ≤ S.card - 1 := by
  rw [← degIn_erase_self, ← Finset.card_erase_of_mem hv]
  exact degIn_le_card G (S.erase v) v

lemma degIn_univ {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    degIn G Finset.univ v = G.degree v := by
  unfold degIn nbrsIn
  rw [← G.card_neighborFinset_eq_degree v]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

lemma degIn_mono {n : ℕ} (G : SimpleGraph (Fin n)) {S T : Finset (Fin n)} (hST : S ⊆ T)
    (v : Fin n) : degIn G S v ≤ degIn G T v := by
  unfold degIn nbrsIn
  apply Finset.card_le_card
  intro w hw
  simp only [Finset.mem_filter] at hw ⊢
  exact ⟨hST hw.1, hw.2⟩

lemma degIn_union_disjoint {n : ℕ} (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)}
    (hAB : Disjoint A B) (v : Fin n) :
    degIn G (A ∪ B) v = degIn G A v + degIn G B v := by
  unfold degIn nbrsIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hAB

lemma degIn_empty {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    degIn G ∅ v = 0 := by
  simp [degIn, nbrsIn]

lemma edgesIn_univ {n : ℕ} (G : SimpleGraph (Fin n)) :
    edgesIn G Finset.univ = G.edgeFinset := by
  ext e
  simp [edgesIn]

lemma edgesIn_empty {n : ℕ} (G : SimpleGraph (Fin n)) :
    edgesIn G ∅ = ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [edgesIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ h
    exact h u (by simp)

lemma edgesBetween_comm {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    edgesBetween G A B = edgesBetween G B A := by
  ext e
  simp only [edgesBetween, Finset.mem_filter]
  constructor
  · rintro ⟨he, a, ha, b, hb, rfl⟩
    exact ⟨he, b, hb, a, ha, Sym2.eq_swap⟩
  · rintro ⟨he, b, hb, a, ha, rfl⟩
    exact ⟨he, a, ha, b, hb, Sym2.eq_swap⟩

lemma edgesBetween_empty_left {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) :
    edgesBetween G ∅ B = ∅ := by
  ext e; simp [edgesBetween]

lemma edgesIn_insert {n : ℕ} (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} {v : Fin n}
    (hv : v ∉ S) :
    (edgesIn G (insert v S)).card = (edgesIn G S).card + degIn G S v := by
  let star : Finset (Sym2 (Fin n)) := (nbrsIn G S v).image (fun w => s(v, w))
  have hstar_card : star.card = degIn G S v := by
    rw [Finset.card_image_of_injOn]
    · rfl
    · intro w1 _ w2 _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
  have hdisj : Disjoint (edgesIn G S) star := by
    rw [Finset.disjoint_left]
    intro e he hs
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hs
    have hmem := (Finset.mem_filter.mp he).2 v (by simp)
    exact hv hmem
  have hunion : edgesIn G (insert v S) = edgesIn G S ∪ star := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [edgesIn, star, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
        SimpleGraph.mem_edgeFinset, Finset.mem_insert, mem_nbrsIn]
      constructor
      · rintro ⟨hxy, hall⟩
        have hx := hall x (by simp)
        have hy := hall y (by simp)
        rcases hx with rfl | hxS
        · right
          rcases hy with rfl | hyS
          · exact absurd hxy (G.loopless.irrefl _)
          · exact ⟨y, ⟨hyS, hxy⟩, rfl⟩
        · rcases hy with rfl | hyS
          · right
            exact ⟨x, ⟨hxS, hxy.symm⟩, Sym2.eq_swap⟩
          · left
            refine ⟨hxy, fun u hu => ?_⟩
            rw [Sym2.mem_iff] at hu
            rcases hu with rfl | rfl <;> assumption
      · rintro (⟨hxy, hall⟩ | ⟨w, ⟨hwS, hvw⟩, hEq⟩)
        · refine ⟨hxy, fun u hu => Or.inr (hall u hu)⟩
        · rw [← hEq]
          refine ⟨hvw, fun u hu => ?_⟩
          rw [Sym2.mem_iff] at hu
          rcases hu with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr hwS
  rw [hunion, Finset.card_union_of_disjoint hdisj, hstar_card]

lemma edgesIn_erase {n : ℕ} (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ S) :
    (edgesIn G S).card = (edgesIn G (S.erase v)).card + degIn G S v := by
  have h := edgesIn_insert G (S := S.erase v) (v := v) (Finset.notMem_erase v S)
  rw [Finset.insert_erase hv, degIn_erase_self] at h
  exact h

lemma edgesBetween_insert_left {n : ℕ} (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)}
    {v : Fin n} (hvA : v ∉ A) (hvB : v ∉ B) (hAB : Disjoint A B) :
    (edgesBetween G (insert v A) B).card = (edgesBetween G A B).card + degIn G B v := by
  let star : Finset (Sym2 (Fin n)) := (nbrsIn G B v).image (fun w => s(v, w))
  have hstar_card : star.card = degIn G B v := by
    rw [Finset.card_image_of_injOn]
    · rfl
    · intro w1 _ w2 _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
  have hdisj : Disjoint (edgesBetween G A B) star := by
    rw [Finset.disjoint_left]
    intro e he hs
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a, ha, b, hb, hEq⟩ := (Finset.mem_filter.mp he).2
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨hva, _⟩ | ⟨hvb, _⟩
    · exact hvA (hva ▸ ha)
    · exact hvB (hvb ▸ hb)
  have hunion : edgesBetween G (insert v A) B = edgesBetween G A B ∪ star := by
    ext e
    simp only [edgesBetween, star, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_insert, mem_nbrsIn, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨he, a, ha, b, hb, rfl⟩
      rcases ha with rfl | haA
      · right; exact ⟨b, ⟨hb, he⟩, rfl⟩
      · left; exact ⟨he, a, haA, b, hb, rfl⟩
    · rintro (⟨he, a, haA, b, hb, rfl⟩ | ⟨w, ⟨hwB, hvw⟩, rfl⟩)
      · exact ⟨he, a, Or.inr haA, b, hb, rfl⟩
      · exact ⟨hvw, v, Or.inl rfl, w, hwB, rfl⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hstar_card]

lemma edgesBetween_card_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)}
    (hAB : Disjoint A B) :
    (edgesBetween G A B).card = ∑ v ∈ A, degIn G B v := by
  induction A using Finset.induction_on with
  | empty => simp [edgesBetween_empty_left]
  | insert v A hv ih =>
    have hvB : v ∉ B := Finset.disjoint_left.mp hAB (Finset.mem_insert_self v A)
    have hAB' : Disjoint A B := Finset.disjoint_of_subset_left (Finset.subset_insert v A) hAB
    rw [edgesBetween_insert_left G hv hvB hAB', ih hAB', Finset.sum_insert hv, add_comm]

lemma edgesIn_union_disjoint {n : ℕ} (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)}
    (hAB : Disjoint A B) :
    (edgesIn G (A ∪ B)).card =
      (edgesIn G A).card + (edgesIn G B).card + (edgesBetween G A B).card := by
  induction A using Finset.induction_on with
  | empty => simp [edgesIn_empty, edgesBetween_empty_left]
  | insert v A hv ih =>
    have hvB : v ∉ B := Finset.disjoint_left.mp hAB (Finset.mem_insert_self v A)
    have hAB' : Disjoint A B := Finset.disjoint_of_subset_left (Finset.subset_insert v A) hAB
    have hvAB : v ∉ A ∪ B := by simp [hv, hvB]
    rw [Finset.insert_union, edgesIn_insert G hvAB, ih hAB',
      edgesIn_insert G hv, edgesBetween_insert_left G hv hvB hAB',
      degIn_union_disjoint G hAB' v]
    omega

lemma edgesIn_card_le_choose_two {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (edgesIn G S).card ≤ S.card.choose 2 := by
  induction S using Finset.induction_on with
  | empty => simp [edgesIn_empty]
  | insert v S hv ih =>
    rw [edgesIn_insert G hv, Finset.card_insert_of_notMem hv, Nat.choose_succ_succ, Nat.choose_one_right]
    have hdeg := degIn_le_card G S v
    change (edgesIn G S).card + degIn G S v ≤ S.card + S.card.choose 2
    omega

lemma two_mul_edgesIn_card {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    2 * (edgesIn G S).card = ∑ v ∈ S, degIn G S v := by
  induction S using Finset.induction_on with
  | empty => simp [edgesIn_empty]
  | insert v S hv ih =>
    rw [edgesIn_insert G hv, Finset.sum_insert hv]
    have hdeg_self : degIn G (insert v S) v = degIn G S v := by
      have h1 := degIn_erase_self G (insert v S) v
      rw [Finset.erase_insert hv] at h1
      exact h1.symm
    have hsum_step : ∑ w ∈ S, degIn G (insert v S) w =
        (∑ w ∈ S, degIn G S w) + degIn G S v := by
      have hpoint : ∀ w ∈ S, degIn G (insert v S) w =
          degIn G S w + if G.Adj v w then 1 else 0 := by
        intro w hw
        have hdisj : Disjoint ({v} : Finset (Fin n)) S := Finset.disjoint_singleton_left.mpr hv
        have h1 : insert v S = {v} ∪ S := by ext x; simp
        rw [h1, degIn_union_disjoint G hdisj w, add_comm]
        congr 1
        unfold degIn nbrsIn
        by_cases hadj : G.Adj v w
        · rw [if_pos hadj]
          have hfilt : ({v} : Finset (Fin n)).filter (fun u => G.Adj w u) = {v} := by
            ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hadj.symm⟩⟩
          rw [hfilt, Finset.card_singleton]
        · rw [if_neg hadj]
          have hfilt : ({v} : Finset (Fin n)).filter (fun u => G.Adj w u) = ∅ := by
            ext u; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
              iff_false, not_and]
            rintro rfl h; exact hadj h.symm
          rw [hfilt, Finset.card_empty]
      rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.card_filter]
      rfl
    rw [hdeg_self, hsum_step, ← ih]
    omega

/-! ## Section 2: Core Disintegration -/

lemma exists_core_in {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (U : Finset (Fin n)) :
    ∃ H : Finset (Fin n), H ⊆ U ∧
      (∀ v ∈ H, d + 1 ≤ degIn G H v) ∧
      (∀ S : Finset (Fin n), S ⊆ U \ H →
        (edgesIn G S).card + (edgesBetween G S H).card ≤ d * S.card) := by
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | h k ih =>
    by_cases hall : ∀ v ∈ U, d + 1 ≤ degIn G U v
    · refine ⟨U, Finset.Subset.refl _, hall, fun S hS => ?_⟩
      rw [Finset.sdiff_self, Finset.subset_empty] at hS
      subst hS
      simp [edgesIn_empty, edgesBetween_empty_left]
    · push Not at hall
      obtain ⟨v, hvU, hvdeg⟩ := hall
      have hcard' : (U.erase v).card < k := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hvU
      obtain ⟨H, hHU', hHdeg, hHdis⟩ := ih (U.erase v).card hcard' (U.erase v) rfl
      have hHU : H ⊆ U := hHU'.trans (Finset.erase_subset v U)
      have hvH : v ∉ H := fun h => (Finset.notMem_erase v U) (hHU' h)
      refine ⟨H, hHU, hHdeg, fun S hS => ?_⟩
      by_cases hvS : v ∈ S
      · let S' := S.erase v
        have hS'sub : S' ⊆ U.erase v \ H := by
          intro x hx
          have hx1 := Finset.mem_erase.mp hx
          have hx2 := Finset.mem_sdiff.mp (hS hx1.2)
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hx1.1, hx2.1⟩, hx2.2⟩
        have hrec := hHdis S' hS'sub
        have hdisjS'H : Disjoint S' H := by
          rw [Finset.disjoint_left]
          intro x hxS' hxH
          exact (Finset.mem_sdiff.mp (hS'sub hxS')).2 hxH
        have hvS' : v ∉ S' := Finset.notMem_erase v S
        have hS_eq : insert v S' = S := Finset.insert_erase hvS
        have he1 : (edgesIn G S).card = (edgesIn G S').card + degIn G S' v := by
          rw [← hS_eq]; exact edgesIn_insert G hvS'
        have he2 : (edgesBetween G S H).card = (edgesBetween G S' H).card + degIn G H v := by
          rw [← hS_eq]; exact edgesBetween_insert_left G hvS' hvH hdisjS'H
        have hsubU : S' ∪ H ⊆ U := by
          intro x hx
          rcases Finset.mem_union.mp hx with h1 | h2
          · exact (Finset.mem_sdiff.mp (hS (Finset.mem_of_mem_erase h1))).1
          · exact hHU h2
        have hdeg_sum : degIn G S' v + degIn G H v ≤ d := by
          rw [← degIn_union_disjoint G hdisjS'H v]
          exact le_trans (degIn_mono G hsubU v) (by omega)
        have hScard : S.card = S'.card + 1 := by
          rw [← hS_eq, Finset.card_insert_of_notMem hvS']
        rw [he1, he2, hScard, Nat.mul_succ]
        omega
      · have hSsub : S ⊆ U.erase v \ H := by
          intro x hx
          have hx2 := Finset.mem_sdiff.mp (hS hx)
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hvS (h ▸ hx), hx2.1⟩, hx2.2⟩
        exact hHdis S hSsub

theorem exists_core {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :
    ∃ H : Finset (Fin n),
      (∀ v ∈ H, d + 1 ≤ degIn G H v) ∧
      (∀ S : Finset (Fin n), Disjoint S H →
        (edgesIn G S).card + (edgesBetween G S H).card ≤ d * S.card) ∧
      G.edgeFinset.card ≤ (edgesIn G H).card + d * (n - H.card) := by
  obtain ⟨H, _, hHdeg, hHdis⟩ := exists_core_in G d Finset.univ
  have hdis' : ∀ S : Finset (Fin n), Disjoint S H →
      (edgesIn G S).card + (edgesBetween G S H).card ≤ d * S.card := by
    intro S hSH
    apply hHdis S
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hSH hx⟩
  refine ⟨H, hHdeg, hdis', ?_⟩
  have huniv : Hᶜ ∪ H = Finset.univ := by ext x; simp; tauto
  have hdisj : Disjoint Hᶜ H := disjoint_compl_left
  have hsplit := edgesIn_union_disjoint G hdisj
  rw [huniv, edgesIn_univ] at hsplit
  have hbound := hdis' Hᶜ hdisj
  have hcard : Hᶜ.card = n - H.card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [hcard] at hbound
  omega

/-! ## Section 3: Paths, Cycles, Connectedness, and Disjoint Path Packing -/

def IsPath {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) {L : ℕ}
    (p : Fin L ↪ Fin n) : Prop :=
  (∀ i, p i ∈ S) ∧ ∀ i : ℕ, (hi : i + 1 < L) → G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)

def IsCycle {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) {L : ℕ}
    (p : Fin L ↪ Fin n) : Prop :=
  ∃ hL : 3 ≤ L, IsPath G S p ∧ G.Adj (p ⟨L - 1, by omega⟩) (p ⟨0, by omega⟩)

def IsConnectedOn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ A : Finset (Fin n), A ⊆ S → A.Nonempty → (S \ A).Nonempty →
    ∃ a ∈ A, ∃ b ∈ S \ A, G.Adj a b

@[simp] lemma emb_mk_apply {α β : Type*} (f : α → β) (hf : Function.Injective f) (x : α) :
    (⟨f, hf⟩ : α ↪ β) x = f x := rfl

lemma IsPath.reverse {n L : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {p : Fin L ↪ Fin n} (hp : IsPath G S p) :
    IsPath G S (⟨fun i : Fin L => p ⟨L - 1 - i.1, by omega⟩, by
      intro a b h
      have h' := congrArg Fin.val (p.injective h)
      dsimp at h'
      exact Fin.ext (by omega)⟩) := by
  refine ⟨fun i => hp.1 _, fun i hi => ?_⟩
  have h1 := hp.2 (L - 2 - i) (by omega)
  have heq1 : (⟨L - 1 - i, by omega⟩ : Fin L) = ⟨L - 2 - i + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have heq2 : (⟨L - 1 - (i + 1), by omega⟩ : Fin L) = ⟨L - 2 - i, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  change G.Adj (p ⟨L - 1 - i, by omega⟩) (p ⟨L - 1 - (i + 1), by omega⟩)
  rw [heq1, heq2]; exact h1.symm

lemma IsPath.take {n L M : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {p : Fin L ↪ Fin n} (hp : IsPath G S p) (hML : M ≤ L) :
    IsPath G S (⟨fun i : Fin M => p ⟨i.1, by omega⟩, by
      intro a b h
      have h' := congrArg Fin.val (p.injective h)
      exact Fin.ext (by simpa using h')⟩) :=
  ⟨fun i => hp.1 _, fun i hi => hp.2 i (by omega)⟩

def rotEmbed {n L : ℕ} (hL : 0 < L) (p : Fin L ↪ Fin n) (r : ℕ) : Fin L ↪ Fin n :=
  ⟨fun i => p ⟨(i.1 + r) % L, Nat.mod_lt _ hL⟩, by
    intro a b h
    have h' := congrArg Fin.val (p.injective h)
    dsimp at h'
    have h3 : ∀ x : ℕ, (x + r + (L - r % L)) % L = x % L := by
      intro x
      have hr : L * (r / L) + r % L = r := Nat.div_add_mod r L
      have hsub : r % L ≤ L := le_of_lt (Nat.mod_lt r hL)
      have hsum : x + r + (L - r % L) = x + (r / L + 1) * L := by
        zify [hsub] at hr ⊢; linarith
      rw [hsum, Nat.add_mul_mod_self_right]
    have h2 : ((a.1 + r) + (L - r % L)) % L = ((b.1 + r) + (L - r % L)) % L := by
      rw [Nat.add_mod, h', ← Nat.add_mod]
    rw [h3, h3, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h2
    exact Fin.ext h2⟩

@[simp] lemma rotEmbed_apply {n L : ℕ} (hL : 0 < L) (p : Fin L ↪ Fin n) (r : ℕ) (i : Fin L) :
    rotEmbed hL p r i = p ⟨(i.1 + r) % L, Nat.mod_lt _ hL⟩ := rfl

lemma IsCycle.adj_mod {n L : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {p : Fin L ↪ Fin n} (hc : IsCycle G S p) (i : ℕ) (hi : i < L) :
    G.Adj (p ⟨i, hi⟩) (p ⟨(i + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
  by_cases hlast : i + 1 < L
  · have hmod : (i + 1) % L = i + 1 := Nat.mod_eq_of_lt hlast
    simpa [hmod] using hc.2.1.2 i hlast
  · have hi_eq : i = L - 1 := by omega
    have hmod : (i + 1) % L = 0 := by
      have : i + 1 = L := by omega
      rw [this, Nat.mod_self]
    have h1 : (⟨i, hi⟩ : Fin L) = ⟨L - 1, by have := hc.1; omega⟩ := Fin.ext hi_eq
    have h2 : (⟨(i + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by have := hc.1; omega⟩ :=
      Fin.ext hmod
    rw [h1, h2]
    exact hc.2.2

lemma IsCycle.rotate {n L : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {p : Fin L ↪ Fin n} (hc : IsCycle G S p) (r : ℕ) :
    IsCycle G S (rotEmbed (by have := hc.1; omega) p r) := by
  have hL : 0 < L := by have := hc.1; omega
  refine ⟨hc.1, ⟨fun i => hc.2.1.1 _, fun i hi => ?_⟩, ?_⟩
  · have hstep : ((i + 1) + r) % L = ((i + r) % L + 1) % L := by
      rw [Nat.add_mod ((i + r) % L) 1, Nat.mod_mod, ← Nat.add_mod, Nat.add_right_comm]
    have h1 := hc.adj_mod ((i + r) % L) (Nat.mod_lt _ hL)
    simp only [rotEmbed_apply, hstep]; exact h1
  · have hstep : (0 + r) % L = ((L - 1 + r) % L + 1) % L := by
      rw [Nat.add_mod ((L - 1 + r) % L) 1, Nat.mod_mod, ← Nat.add_mod]
      have hsum : L - 1 + r + 1 = r + L := by have := hc.1; omega
      rw [hsum, Nat.add_mod_right, Nat.zero_add]
    have h1 := hc.adj_mod ((L - 1 + r) % L) (Nat.mod_lt _ hL)
    simp only [rotEmbed_apply, hstep]; exact h1

lemma exists_connected_component {n : ℕ} (G : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    ∃ A : Finset (Fin n), A ⊆ S ∧ A.Nonempty ∧ IsConnectedOn G A ∧
      ∀ a ∈ A, ∀ b ∈ S \ A, ¬ G.Adj a b := by
  have hex : ∃ k : ℕ, ∃ A : Finset (Fin n), A.card = k ∧ A ⊆ S ∧ A.Nonempty ∧
      ∀ a ∈ A, ∀ b ∈ S \ A, ¬ G.Adj a b :=
    ⟨S.card, S, rfl, Finset.Subset.refl _, hS, fun _ _ _ hb => by simp at hb⟩
  set m := Nat.find hex
  obtain ⟨A, hAcard, hAS, hAne, hAclosed⟩ := Nat.find_spec hex
  refine ⟨A, hAS, hAne, ?_, hAclosed⟩
  intro B hBA hBne hABne
  by_contra hno
  push Not at hno
  have hBcard : B.card < m := by
    dsimp only [m]; rw [← hAcard]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hBA, fun hEq => ?_⟩
    subst hEq
    simp at hABne
  refine Nat.find_min hex hBcard ⟨B, rfl, hBA.trans hAS, hBne, fun a ha b hb => ?_⟩
  have hbS := (Finset.mem_sdiff.mp hb).1
  have hbB := (Finset.mem_sdiff.mp hb).2
  by_cases hbA : b ∈ A
  · exact hno a ha b (Finset.mem_sdiff.mpr ⟨hbA, hbB⟩)
  · exact hAclosed a (hBA ha) b (Finset.mem_sdiff.mpr ⟨hbS, hbA⟩)

lemma hasRainbow_of_isPath {n k t L : ℕ} (c : Coloring n) (hL : 4 * k + 2 * t ≤ L)
    (p : Fin L ↪ Fin n) (hp : IsPath (repGraph c) Finset.univ p) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  have hp' := hp.take hL
  exact hasRainbow_of_path c _ hp'.2

lemma hasRainbow_of_two_disjoint_paths {n k t a b : ℕ} (c : Coloring n)
    (hk : k ≤ a / 4 + b / 4) (hm : 2 * k + t ≤ a / 2 + b / 2)
    (pa : Fin a ↪ Fin n) (hpa : IsPath (repGraph c) Finset.univ pa)
    (pb : Fin b ↪ Fin n) (hpb : IsPath (repGraph c) Finset.univ pb)
    (hdisj : ∀ i j, pa i ≠ pb j) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  let k1 := min k (a / 4)
  let k2 := k - k1
  let t1 := min t ((a - 4 * k1) / 2)
  let t2 := t - t1
  have hk1_le : 4 * k1 ≤ a := by omega
  have hk2_le : 4 * k2 ≤ b := by omega
  have ht1_le : 4 * k1 + 2 * t1 ≤ a := by omega
  have ht2_le : 4 * k2 + 2 * t2 ≤ b := by
    have : (a - 4 * k1) / 2 + (b - 4 * k2) / 2 = a / 2 + b / 2 - 2 * k := by omega
    omega
  let fFun : ForestVertex k t → Fin n
    | .inl (i, j) =>
      if hi : i.1 < k1 then pa ⟨4 * i.1 + j.1, by omega⟩
      else pb ⟨4 * (i.1 - k1) + j.1, by omega⟩
    | .inr (i, j) =>
      if hi : i.1 < t1 then pa ⟨4 * k1 + 2 * i.1 + j.1, by omega⟩
      else pb ⟨4 * k2 + 2 * (i.1 - t1) + j.1, by omega⟩
  have hf_inj : Function.Injective fFun := by
    intro x y hxy
    cases x with
    | inl p1 =>
      cases y with
      | inl p2 =>
        rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
        dsimp [fFun] at hxy
        split_ifs at hxy with h1 h2 h2
        · have h := congrArg Fin.val (pa.injective hxy); simp at h
          rw [show i1 = i2 from Fin.ext (by omega), show j1 = j2 from Fin.ext (by omega)]
        · exact absurd hxy (hdisj _ _)
        · exact absurd hxy.symm (hdisj _ _)
        · have h := congrArg Fin.val (pb.injective hxy); simp at h
          rw [show i1 = i2 from Fin.ext (by omega), show j1 = j2 from Fin.ext (by omega)]
      | inr p2 =>
        rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
        dsimp [fFun] at hxy
        split_ifs at hxy with h1 h2 h2
        · have h := congrArg Fin.val (pa.injective hxy); simp at h; omega
        · exact absurd hxy (hdisj _ _)
        · exact absurd hxy.symm (hdisj _ _)
        · have h := congrArg Fin.val (pb.injective hxy); simp at h; omega
    | inr p1 =>
      cases y with
      | inl p2 =>
        rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
        dsimp [fFun] at hxy
        split_ifs at hxy with h1 h2 h2
        · have h := congrArg Fin.val (pa.injective hxy); simp at h; omega
        · exact absurd hxy (hdisj _ _)
        · exact absurd hxy.symm (hdisj _ _)
        · have h := congrArg Fin.val (pb.injective hxy); simp at h; omega
      | inr p2 =>
        rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
        dsimp [fFun] at hxy
        split_ifs at hxy with h1 h2 h2
        · have h := congrArg Fin.val (pa.injective hxy); simp at h
          rw [show i1 = i2 from Fin.ext (by omega), show j1 = j2 from Fin.ext (by omega)]
        · exact absurd hxy (hdisj _ _)
        · exact absurd hxy.symm (hdisj _ _)
        · have h := congrArg Fin.val (pb.injective hxy); simp at h
          rw [show i1 = i2 from Fin.ext (by omega), show j1 = j2 from Fin.ext (by omega)]
  apply hasRainbow_of_repGraph_embed c ⟨fFun, hf_inj⟩
  intro e
  cases e with
  | inl q =>
    rcases q with ⟨i, j⟩
    dsimp [endpoints, fFun]
    split_ifs with hi
    · simpa [Nat.add_assoc] using hpa.2 (4 * i.1 + j.1) (by omega)
    · simpa [Nat.add_assoc] using hpb.2 (4 * (i.1 - k1) + j.1) (by omega)
  | inr i =>
    dsimp [endpoints, fFun]
    split_ifs with hi
    · simpa [Nat.add_assoc] using hpa.2 (4 * k1 + 2 * i.1) (by omega)
    · simpa [Nat.add_assoc] using hpb.2 (4 * k2 + 2 * (i.1 - t1)) (by omega)

lemma hasRainbow_of_three_disjoint_paths {n k t a b c_len : ℕ} (col : Coloring n)
    (hk : k ≤ a / 4 + b / 4 + c_len / 4) (hm : 2 * k + t ≤ a / 2 + b / 2 + c_len / 2)
    (pa : Fin a ↪ Fin n) (hpa : IsPath (repGraph col) Finset.univ pa)
    (pb : Fin b ↪ Fin n) (hpb : IsPath (repGraph col) Finset.univ pb)
    (pc : Fin c_len ↪ Fin n) (hpc : IsPath (repGraph col) Finset.univ pc)
    (hab : ∀ i j, pa i ≠ pb j) (hac : ∀ i j, pa i ≠ pc j) (hbc : ∀ i j, pb i ≠ pc j) :
    HasRainbow (k := k) (t := t) col (∅ : Finset (Fin k)) := by
  let k1 := min k (a / 4)
  let k2 := min (k - k1) (b / 4)
  let k3 := k - k1 - k2
  let t1 := min t ((a - 4 * k1) / 2)
  let t2 := min (t - t1) ((b - 4 * k2) / 2)
  let t3 := t - t1 - t2
  have hk1_le : 4 * k1 ≤ a := by omega
  have hk2_le : 4 * k2 ≤ b := by omega
  have hk3_le : 4 * k3 ≤ c_len := by omega
  have ht1_le : 4 * k1 + 2 * t1 ≤ a := by omega
  have ht2_le : 4 * k2 + 2 * t2 ≤ b := by omega
  have ht3_le : 4 * k3 + 2 * t3 ≤ c_len := by
    have : (a - 4 * k1) / 2 + (b - 4 * k2) / 2 + (c_len - 4 * k3) / 2 =
        a / 2 + b / 2 + c_len / 2 - 2 * k := by omega
    omega
  let fFun : ForestVertex k t → Fin n
    | .inl (i, j) =>
      if h1 : i.1 < k1 then pa ⟨4 * i.1 + j.1, by omega⟩
      else if h2 : i.1 < k1 + k2 then pb ⟨4 * (i.1 - k1) + j.1, by omega⟩
      else pc ⟨4 * (i.1 - k1 - k2) + j.1, by omega⟩
    | .inr (i, j) =>
      if h1 : i.1 < t1 then pa ⟨4 * k1 + 2 * i.1 + j.1, by omega⟩
      else if h2 : i.1 < t1 + t2 then pb ⟨4 * k2 + 2 * (i.1 - t1) + j.1, by omega⟩
      else pc ⟨4 * k3 + 2 * (i.1 - t1 - t2) + j.1, by omega⟩
  have hf_inj : Function.Injective fFun := by
    intro x y hxy
    cases x with
    | inl p1 =>
      cases y with
      | inl p2 =>
        rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
        dsimp [fFun] at hxy
        split_ifs at hxy with a1 b1 b2 a2 b3 b4 a3 b5 b6
        · have h := congrArg Fin.val (pa.injective hxy); simp at h
          rw [show i1 = i2 from Fin.ext (by omega), show j1 = j2 from Fin.ext (by omega)]
        · exact absurd hxy (hab _ _)
        · exact absurd hxy (hac _ _)
        · exact absurd hxy.symm (hab _ _)
        · have h := congrArg Fin.val (pb.injective hxy); simp at h
          rw [show i1 = i2 from Fin.ext (by omega), show j1 = j2 from Fin.ext (by omega)]
        · exact absurd hxy (hbc _ _)
        · exact absurd hxy.symm (hac _ _)
        · exact absurd hxy.symm (hbc _ _)
        · have h := congrArg Fin.val (pc.injective hxy); simp at h
          rw [show i1 = i2 from Fin.ext (by omega), show j1 = j2 from Fin.ext (by omega)]
      | inr p2 =>
        rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
        dsimp [fFun] at hxy
        split_ifs at hxy
        · have h := congrArg Fin.val (pa.injective hxy); simp at h; omega
        · exact absurd hxy (hab _ _)
        · exact absurd hxy (hac _ _)
        · exact absurd hxy.symm (hab _ _)
        · have h := congrArg Fin.val (pb.injective hxy); simp at h; omega
        · exact absurd hxy (hbc _ _)
        · exact absurd hxy.symm (hac _ _)
        · exact absurd hxy.symm (hbc _ _)
        · have h := congrArg Fin.val (pc.injective hxy); simp at h; omega
    | inr p1 =>
      cases y with
      | inl p2 =>
        rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
        dsimp [fFun] at hxy
        split_ifs at hxy
        · have h := congrArg Fin.val (pa.injective hxy); simp at h; omega
        · exact absurd hxy (hab _ _)
        · exact absurd hxy (hac _ _)
        · exact absurd hxy.symm (hab _ _)
        · have h := congrArg Fin.val (pb.injective hxy); simp at h; omega
        · exact absurd hxy (hbc _ _)
        · exact absurd hxy.symm (hac _ _)
        · exact absurd hxy.symm (hbc _ _)
        · have h := congrArg Fin.val (pc.injective hxy); simp at h; omega
      | inr p2 =>
        rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
        dsimp [fFun] at hxy
        split_ifs at hxy
        · have h := congrArg Fin.val (pa.injective hxy); simp at h
          rw [show i1 = i2 from Fin.ext (by omega), show j1 = j2 from Fin.ext (by omega)]
        · exact absurd hxy (hab _ _)
        · exact absurd hxy (hac _ _)
        · exact absurd hxy.symm (hab _ _)
        · have h := congrArg Fin.val (pb.injective hxy); simp at h
          rw [show i1 = i2 from Fin.ext (by omega), show j1 = j2 from Fin.ext (by omega)]
        · exact absurd hxy (hbc _ _)
        · exact absurd hxy.symm (hac _ _)
        · exact absurd hxy.symm (hbc _ _)
        · have h := congrArg Fin.val (pc.injective hxy); simp at h
          rw [show i1 = i2 from Fin.ext (by omega), show j1 = j2 from Fin.ext (by omega)]
  apply hasRainbow_of_repGraph_embed col ⟨fFun, hf_inj⟩
  intro e
  cases e with
  | inl q =>
    rcases q with ⟨i, j⟩
    dsimp [endpoints, fFun]
    split_ifs with h1 h2
    · simpa [Nat.add_assoc] using hpa.2 (4 * i.1 + j.1) (by omega)
    · simpa [Nat.add_assoc] using hpb.2 (4 * (i.1 - k1) + j.1) (by omega)
    · simpa [Nat.add_assoc] using hpc.2 (4 * (i.1 - k1 - k2) + j.1) (by omega)
  | inr i =>
    dsimp [endpoints, fFun]
    split_ifs with h1 h2
    · simpa [Nat.add_assoc] using hpa.2 (4 * k1 + 2 * i.1) (by omega)
    · simpa [Nat.add_assoc] using hpb.2 (4 * k2 + 2 * (i.1 - t1)) (by omega)
    · simpa [Nat.add_assoc] using hpc.2 (4 * k3 + 2 * (i.1 - t1 - t2)) (by omega)

/-! ## Section 4: Longest Path and Dirac Longest-Path Lemma -/

lemma path_length_le_card {n L : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {p : Fin L ↪ Fin n} (hp : IsPath G S p) : L ≤ S.card := by
  have hsub : Finset.univ.image p ⊆ S := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hp.1 i
  calc L = (Finset.univ : Finset (Fin L)).card := by simp
    _ = (Finset.univ.image p).card := (Finset.card_image_of_injective _ p.injective).symm
    _ ≤ S.card := Finset.card_le_card hsub

lemma exists_longest_path {n : ℕ} (G : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    ∃ L : ℕ, ∃ p : Fin L ↪ Fin n, 1 ≤ L ∧ IsPath G S p ∧
      ∀ L' : ℕ, L < L' → ¬ ∃ q : Fin L' ↪ Fin n, IsPath G S q := by
  obtain ⟨v0, hv0⟩ := hS
  let P : ℕ → Prop := fun L => ∃ p : Fin L ↪ Fin n, IsPath G S p
  have hex1 : P 1 :=
    ⟨⟨fun _ => v0, fun a b _ => Subsingleton.elim a b⟩, fun _ => hv0, fun _ hi => by omega⟩
  have hbdd : ∀ L, P L → L ≤ S.card := fun _ ⟨_, hp⟩ => path_length_le_card hp
  have hex_k : ∃ k : ℕ, P (S.card - k) := ⟨S.card - 1, by
    have : S.card - (S.card - 1) = 1 := by
      have := Finset.card_pos.mpr ⟨v0, hv0⟩; omega
    rw [this]; exact hex1⟩
  set k0 := Nat.find hex_k
  have hk0P : P (S.card - k0) := Nat.find_spec hex_k
  have hk0_le : k0 ≤ S.card - 1 := Nat.find_min' hex_k (by
    have : S.card - (S.card - 1) = 1 := by
      have := Finset.card_pos.mpr ⟨v0, hv0⟩; omega
    rw [this]; exact hex1)
  obtain ⟨p, hp⟩ := hk0P
  refine ⟨S.card - k0, p, ?_, hp, fun L' hgt ⟨q, hq⟩ => ?_⟩
  · have := Finset.card_pos.mpr ⟨v0, hv0⟩; omega
  · have hL'le : L' ≤ S.card := path_length_le_card hq
    have hlt : S.card - L' < k0 := by omega
    have hEq : S.card - (S.card - L') = L' := by omega
    have hP : P (S.card - (S.card - L')) := by rw [hEq]; exact ⟨q, hq⟩
    exact Nat.find_min hex_k hlt hP

lemma longest_path_end_nbrs {n L : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {p : Fin L ↪ Fin n} (hL : 1 ≤ L) (hp : IsPath G S p)
    (hmax : ∀ L', L < L' → ¬ ∃ q : Fin L' ↪ Fin n, IsPath G S q) :
    (∀ w ∈ S, G.Adj (p ⟨0, by omega⟩) w → ∃ i : Fin L, p i = w) ∧
    (∀ w ∈ S, G.Adj (p ⟨L - 1, by omega⟩) w → ∃ i : Fin L, p i = w) := by
  constructor
  · intro w hw hadj
    by_contra hnot
    push Not at hnot
    let q : Fin (L + 1) ↪ Fin n :=
      ⟨fun i => if h0 : i.1 = 0 then w else p ⟨i.1 - 1, by omega⟩, by
        intro a b hab
        dsimp only at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (by omega)
        · exact absurd hab.symm (hnot _)
        · exact absurd hab (hnot _)
        · have h := congrArg Fin.val (p.injective hab); dsimp at h; exact Fin.ext (by omega)⟩
    refine hmax (L + 1) (by omega) ⟨q, fun i => ?_, fun i hi => ?_⟩
    · change (if h0 : i.1 = 0 then w else p ⟨i.1 - 1, by omega⟩) ∈ S; split_ifs; exact hw; exact hp.1 _
    · change G.Adj (if h0 : i = 0 then w else p ⟨i - 1, by omega⟩) (if h0 : i + 1 = 0 then w else p ⟨i + 1 - 1, by omega⟩)
      by_cases hi0 : i = 0
      · subst hi0; simp [hadj.symm]
      · simp only [hi0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        have h1 := hp.2 (i - 1) (by omega)
        have heq2 : (⟨i + 1 - 1, by omega⟩ : Fin L) = ⟨i - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq2]; exact h1
  · intro w hw hadj
    by_contra hnot
    push Not at hnot
    let q : Fin (L + 1) ↪ Fin n :=
      ⟨fun i => if hlt : i.1 < L then p ⟨i.1, hlt⟩ else w, by
        intro a b hab
        dsimp only at hab
        split_ifs at hab with ha hb hb
        · have h := congrArg Fin.val (p.injective hab); dsimp at h; exact Fin.ext h
        · exact absurd hab (hnot _)
        · exact absurd hab.symm (hnot _)
        · exact Fin.ext (by omega)⟩
    refine hmax (L + 1) (by omega) ⟨q, fun i => ?_, fun i hi => ?_⟩
    · change (if hlt : i.1 < L then p ⟨i.1, hlt⟩ else w) ∈ S; split_ifs; exact hp.1 _; exact hw
    · change G.Adj (if hlt : i < L then p ⟨i, hlt⟩ else w) (if hlt : i + 1 < L then p ⟨i + 1, hlt⟩ else w)
      by_cases hlt : i + 1 < L
      · have hlt' : i < L := by omega
        simp only [dif_pos hlt', dif_pos hlt]
        exact hp.2 i hlt
      · have hlt' : i < L := by omega
        have hieq : i = L - 1 := by omega
        simp only [dif_pos hlt', dif_neg hlt]
        have hfin : (⟨i, hlt'⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext hieq
        rw [hfin]
        exact hadj

lemma crossover_cycle {n L : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {p : Fin L ↪ Fin n} (hL : 3 ≤ L) (hp : IsPath G S p)
    (i : ℕ) (hi : i + 1 < L)
    (hA : G.Adj (p ⟨0, by omega⟩) (p ⟨i + 1, hi⟩))
    (hB : G.Adj (p ⟨L - 1, by omega⟩) (p ⟨i, by omega⟩)) :
    ∃ q : Fin L ↪ Fin n, IsCycle G S q ∧ Finset.univ.image q = Finset.univ.image p := by
  let σ : Fin L → Fin L := fun j =>
    if hj : j.1 ≤ i then j else ⟨L + i - j.1, by omega⟩
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    dsimp [σ] at hab
    split_ifs at hab with ha hb hb
    · exact hab
    · have := congrArg Fin.val hab; (try dsimp at this); omega
    · have := congrArg Fin.val hab; (try dsimp at this); omega
    · have := congrArg Fin.val hab; (try dsimp at this); exact Fin.ext (by omega)
  let q : Fin L ↪ Fin n := ⟨fun j => p (σ j), p.injective.comp hσ_inj⟩
  refine ⟨q, ⟨hL, ⟨fun j => hp.1 _, fun j hj => ?_⟩, ?_⟩, ?_⟩
  · simp only [q, σ, emb_mk_apply]
    by_cases hlt : j < i
    · have h1 : j ≤ i := by omega
      have h2 : j + 1 ≤ i := by omega
      simp only [dif_pos h1, dif_pos h2]
      exact hp.2 j hj
    · by_cases heq : j = i
      · subst heq
        have h1 : j ≤ j := le_refl _
        have h2 : ¬ j + 1 ≤ j := by omega
        simp only [dif_pos h1, dif_neg h2]
        have hfin : (⟨L + j - (j + 1), by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin]
        exact hB.symm
      · have h1 : ¬ j ≤ i := by omega
        have h2 : ¬ j + 1 ≤ i := by omega
        simp only [dif_neg h1, dif_neg h2]
        have hstep := hp.2 (L + i - (j + 1)) (by omega)
        have hf1 : (⟨L + i - j, by omega⟩ : Fin L) = ⟨L + i - (j + 1) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simpa [hf1] using hstep.symm
  · simp only [q, σ, emb_mk_apply]
    have h1 : ¬ L - 1 ≤ i := by omega
    have h2 : 0 ≤ i := Nat.zero_le i
    simp only [dif_neg h1, dif_pos h2]
    have hf1 : (⟨L + i - (L - 1), by omega⟩ : Fin L) = ⟨i + 1, hi⟩ := Fin.ext (by dsimp; omega)
    rw [hf1]
    exact hA.symm
  · ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, q]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨σ j, rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j.1 ≤ i
      · exact ⟨j, by simp [σ, hj]⟩
      · refine ⟨⟨L + i - j.1, by omega⟩, ?_⟩
        have hnot : ¬ L + i - j.1 ≤ i := by omega
        dsimp [σ]
        rw [dif_neg hnot]
        congr 1; exact Fin.ext (by dsimp; omega)

lemma longest_path_no_cycle_deg_sum {n L : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {p : Fin L ↪ Fin n} (hL : 3 ≤ L) (hp : IsPath G S p)
    (hmax : ∀ L', L < L' → ¬ ∃ q : Fin L' ↪ Fin n, IsPath G S q)
    (hnocyc : ¬ ∃ q : Fin L ↪ Fin n, IsCycle G S q ∧ Finset.univ.image q = Finset.univ.image p) :
    degIn G S (p ⟨0, by omega⟩) + degIn G S (p ⟨L - 1, by omega⟩) ≤ L - 1 := by
  have ⟨hend0, hendL⟩ := longest_path_end_nbrs (by omega) hp hmax
  let A : Finset (Fin (L - 1)) :=
    Finset.univ.filter (fun i => G.Adj (p ⟨0, by omega⟩) (p ⟨i.1 + 1, by omega⟩))
  let B : Finset (Fin (L - 1)) :=
    Finset.univ.filter (fun i => G.Adj (p ⟨L - 1, by omega⟩) (p ⟨i.1, by omega⟩))
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have hA := (Finset.mem_filter.mp hiA).2
    have hB := (Finset.mem_filter.mp hiB).2
    exact hnocyc (crossover_cycle hL hp i.1 (by omega) hA hB)
  have hAcard : degIn G S (p ⟨0, by omega⟩) = A.card := by
    unfold degIn
    have himg : A.image (fun i : Fin (L - 1) => p ⟨i.1 + 1, by omega⟩) =
        nbrsIn G S (p ⟨0, by omega⟩) := by
      ext w
      simp only [Finset.mem_image, A, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
      constructor
      · rintro ⟨i, hadj, rfl⟩; exact ⟨hp.1 _, hadj⟩
      · rintro ⟨hwS, hadj⟩
        obtain ⟨j, rfl⟩ := hend0 w hwS hadj
        have hj0 : j.1 ≠ 0 := by
          intro h0
          have hj : j = ⟨0, by omega⟩ := Fin.ext h0
          rw [hj] at hadj; exact G.loopless.irrefl _ hadj
        exact ⟨⟨j.1 - 1, by omega⟩, by simpa [show j.1 - 1 + 1 = j.1 by omega] using hadj,
          by congr 1; exact Fin.ext (by dsimp; omega)⟩
    rw [← himg, Finset.card_image_of_injOn]
    intro a _ b _ h
    have := congrArg Fin.val (p.injective h)
    exact Fin.ext (by (try dsimp at this); omega)
  have hBcard : degIn G S (p ⟨L - 1, by omega⟩) = B.card := by
    unfold degIn
    have himg : B.image (fun i : Fin (L - 1) => p ⟨i.1, by omega⟩) =
        nbrsIn G S (p ⟨L - 1, by omega⟩) := by
      ext w
      simp only [Finset.mem_image, B, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
      constructor
      · rintro ⟨i, hadj, rfl⟩; exact ⟨hp.1 _, hadj⟩
      · rintro ⟨hwS, hadj⟩
        obtain ⟨j, rfl⟩ := hendL w hwS hadj
        have hjL : j.1 ≠ L - 1 := by
          intro h1
          have hj : j = ⟨L - 1, by omega⟩ := Fin.ext h1
          rw [hj] at hadj; exact G.loopless.irrefl _ hadj
        exact ⟨⟨j.1, by omega⟩, hadj, rfl⟩
    rw [← himg, Finset.card_image_of_injOn]
    intro a _ b _ h
    have := congrArg Fin.val (p.injective h)
    exact Fin.ext (by (try dsimp at this); omega)
  rw [hAcard, hBcard, ← Finset.card_union_of_disjoint hdisj]
  calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin (L - 1))).card := Finset.card_le_univ _
    _ = L - 1 := by simp

lemma cycle_extend_if_outside_nbr {n L : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {q : Fin L ↪ Fin n} (hq : IsCycle G S q) {w : Fin n} (hwS : w ∈ S)
    (hw_out : ∀ i, q i ≠ w) {i0 : Fin L} (hadj : G.Adj (q i0) w) :
    ∃ p' : Fin (L + 1) ↪ Fin n, IsPath G S p' := by
  have hL := hq.1
  let r := (i0.1 + 1) % L
  have hrot := hq.rotate r
  set q' : Fin L ↪ Fin n := rotEmbed (by omega) q r
  have hlast : q' ⟨L - 1, by omega⟩ = q i0 := by
    simp only [q', rotEmbed_apply, r]
    congr 1
    apply Fin.ext
    dsimp only
    have h1 : (L - 1 + (i0.1 + 1) % L) % L = (L - 1 + (i0.1 + 1)) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : L - 1 + (i0.1 + 1) = i0.1 + L := by omega
    rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
  have hnot : ∀ i : Fin L, q' i ≠ w := fun i => hw_out _
  let p' : Fin (L + 1) ↪ Fin n :=
    ⟨fun i => if hlt : i.1 < L then q' ⟨i.1, hlt⟩ else w, by
      intro a b hab
      dsimp only at hab
      split_ifs at hab with ha hb hb
      · have h := congrArg Fin.val (q'.injective hab); dsimp at h; exact Fin.ext h
      · exact absurd hab (hnot _)
      · exact absurd hab.symm (hnot _)
      · exact Fin.ext (by omega)⟩
  refine ⟨p', fun i => ?_, fun i hi => ?_⟩
  · change (if hlt : i.1 < L then q' ⟨i.1, hlt⟩ else w) ∈ S; split_ifs; exact hrot.2.1.1 _; exact hwS
  · change G.Adj (if hlt : i < L then q' ⟨i, hlt⟩ else w) (if hlt : i + 1 < L then q' ⟨i + 1, hlt⟩ else w)
    by_cases hlt : i + 1 < L
    · have hlt' : i < L := by omega
      simp only [dif_pos hlt', dif_pos hlt]
      exact hrot.2.1.2 i hlt
    · have hlt' : i < L := by omega
      have hieq : i = L - 1 := by omega
      simp only [dif_pos hlt', dif_neg hlt]
      have hfin : (⟨i, hlt'⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext hieq
      rw [hfin, hlast]
      exact hadj

theorem dirac_longest_path {n d : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hd : 1 ≤ d) (hconn : IsConnectedOn G S) (hdeg : ∀ v ∈ S, d ≤ degIn G S v)
    (hcard : 2 * d + 1 ≤ S.card) :
    ∃ L : ℕ, ∃ p : Fin L ↪ Fin n, 2 * d + 1 ≤ L ∧ IsPath G S p ∧
      ∀ L', L < L' → ¬ ∃ q : Fin L' ↪ Fin n, IsPath G S q := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨L, p, hL1, hp, hmax⟩ := exists_longest_path G hSne
  refine ⟨L, p, ?_, hp, hmax⟩
  by_contra hlt
  push Not at hlt
  have hLltS : L < S.card := by omega
  have hLge3 : 3 ≤ L := by
    by_contra hL2
    push Not at hL2
    have hcases : L = 1 ∨ L = 2 := by omega
    rcases hcases with rfl | rfl
    · have h0 := hdeg (p ⟨0, by omega⟩) (hp.1 _)
      have ⟨hend0, _⟩ := longest_path_end_nbrs (by omega) hp hmax
      have hsub : nbrsIn G S (p ⟨0, by omega⟩) = ∅ := by
        ext w
        simp only [mem_nbrsIn, Finset.notMem_empty, iff_false, not_and]
        intro hw hadj
        obtain ⟨i, hi⟩ := hend0 w hw hadj
        have : i = ⟨0, by omega⟩ := Subsingleton.elim _ _
        rw [this] at hi
        exact G.loopless.irrefl _ (hi ▸ hadj)
      have : degIn G S (p ⟨0, by omega⟩) = 0 := by unfold degIn; rw [hsub, Finset.card_empty]
      omega
    · have hVsub : Finset.univ.image p ⊆ S := by
        intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hp.1 i
      have hVne : (Finset.univ.image p).Nonempty := ⟨p ⟨0, by omega⟩, by simp⟩
      have hdiffne : (S \ Finset.univ.image p).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hle : S.card ≤ (Finset.univ.image p).card :=
          Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        rw [Finset.card_image_of_injective _ p.injective, Finset.card_fin] at hle
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := hconn _ hVsub hVne hdiffne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      have hbS := (Finset.mem_sdiff.mp hb).1
      have hbnot : ∀ j : Fin 2, p j ≠ b := fun j h =>
        (Finset.mem_sdiff.mp hb).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
      have ⟨hend0, hend1⟩ := longest_path_end_nbrs (by omega) hp hmax
      fin_cases i
      · obtain ⟨j, hj⟩ := hend0 b hbS hab
        exact hbnot j hj
      · obtain ⟨j, hj⟩ := hend1 b hbS hab
        exact hbnot j hj
  have hnocyc : ¬ ∃ q : Fin L ↪ Fin n, IsCycle G S q ∧
      Finset.univ.image q = Finset.univ.image p := by
    rintro ⟨q, hq, hVeq⟩
    have hVsub : Finset.univ.image q ⊆ S := by
      intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hq.2.1.1 i
    have hVne : (Finset.univ.image q).Nonempty := ⟨q ⟨0, by omega⟩, by simp⟩
    have hdiffne : (S \ Finset.univ.image q).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hle : S.card ≤ (Finset.univ.image q).card :=
        Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      rw [Finset.card_image_of_injective _ q.injective, Finset.card_fin] at hle
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := hconn _ hVsub hVne hdiffne
    obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp ha
    have hbS := (Finset.mem_sdiff.mp hb).1
    have hbout : ∀ j, q j ≠ b := fun j h =>
      (Finset.mem_sdiff.mp hb).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
    exact hmax (L + 1) (by omega) (cycle_extend_if_outside_nbr hq hbS hbout hab)
  have hsum := longest_path_no_cycle_deg_sum hLge3 hp hmax hnocyc
  have h1 := hdeg (p ⟨0, by omega⟩) (hp.1 _)
  have h2 := hdeg (p ⟨L - 1, by omega⟩) (hp.1 _)
  omega

/-! ## Section 5: Posa-Kronk, Dirac Cycle, and Ore Hamiltonian-Connectedness -/

noncomputable def pathEdges {n L : ℕ} (p : Fin L ↪ Fin n) : Finset (Sym2 (Fin n)) :=
  (Finset.univ : Finset (Fin (L - 1))).image (fun i => s(p ⟨i.1, by omega⟩, p ⟨i.1 + 1, by omega⟩))

noncomputable def cycleEdges {n L : ℕ} (hL : 0 < L) (p : Fin L ↪ Fin n) : Finset (Sym2 (Fin n)) :=
  (Finset.univ : Finset (Fin L)).image (fun i => s(p i, p ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩))

lemma pathEdges_subset_cycleEdges {n L : ℕ} (hL : 2 ≤ L) (p : Fin L ↪ Fin n) :
    pathEdges p ⊆ cycleEdges (by omega) p := by
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  refine Finset.mem_image.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_⟩
  have hmod : (i.1 + 1) % L = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
  simp [hmod]

lemma posa_kronk_flip {n h : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    (hh3 : 3 ≤ h) (F : Finset (Sym2 (Fin n))) (p : Fin h ↪ Fin n) (hpH : ∀ i, p i ∈ H)
    (hFpath : F ⊆ pathEdges p)
    (hpath_G : ∀ i : Fin (h - 1),
      s(p ⟨i.1, by omega⟩, p ⟨i.1 + 1, by omega⟩) ∈ F ∨
      G.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩))
    (k : Fin (h - 1))
    (hkA : G.Adj (p ⟨0, by omega⟩) (p ⟨k.1 + 1, by omega⟩))
    (hkB : G.Adj (p ⟨h - 1, by omega⟩) (p ⟨k.1, by omega⟩))
    (hkR : s(p ⟨k.1, by omega⟩, p ⟨k.1 + 1, by omega⟩) ∉ F) :
    ∃ q : Fin h ↪ Fin n,
      (∀ i, q i ∈ H) ∧
      F ⊆ cycleEdges (by omega) q ∧
      ∀ i : Fin h,
        let e := s(q i, q ⟨(i.1 + 1) % h, Nat.mod_lt _ (by omega)⟩)
        e ∈ F ∨ G.Adj (q i) (q ⟨(i.1 + 1) % h, Nat.mod_lt _ (by omega)⟩) := by
  let σ : Fin h → Fin h := fun j =>
    if hj : j.1 ≤ k.1 then j else ⟨h + k.1 - j.1, by omega⟩
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    dsimp [σ] at hab
    split_ifs at hab with ha hb hb
    · exact hab
    · have := congrArg Fin.val hab; (try dsimp at this); omega
    · have := congrArg Fin.val hab; (try dsimp at this); omega
    · have := congrArg Fin.val hab; (try dsimp at this); exact Fin.ext (by omega)
  let q : Fin h ↪ Fin n := ⟨fun j => p (σ j), p.injective.comp hσ_inj⟩
  have hq_le : ∀ j : Fin h, j.1 ≤ k.1 → q j = p j := fun j hj => by
    change p (if _ : j.1 ≤ k.1 then j else _) = p j; rw [dif_pos hj]
  have hq_gt : ∀ (j : Fin h) (hj : ¬ j.1 ≤ k.1), q j = p ⟨h + k.1 - j.1, by omega⟩ := fun j hj => by
    change p (if _ : j.1 ≤ k.1 then j else _) = _; rw [dif_neg hj]
  refine ⟨q, fun j => hpH _, ?_, ?_⟩
  · intro e he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hFpath he)
    have hjk : j.1 ≠ k.1 := by
      intro hEq; apply hkR
      have hj : j = k := Fin.ext hEq
      rwa [← hj]
    by_cases hlt : j.1 < k.1
    · refine Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, ?_⟩
      have hmod : (j.1 + 1) % h = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : q ⟨j.1, by omega⟩ = p ⟨j.1, by omega⟩ := hq_le _ (by dsimp; omega)
      have h2 : q ⟨(j.1 + 1) % h, Nat.mod_lt _ (by omega)⟩ = p ⟨j.1 + 1, by omega⟩ := by
        rw [hq_le _ (by dsimp; rw [hmod]; omega)]
        congr 1; exact Fin.ext (by dsimp; exact hmod)
      dsimp only; rw [h1, h2]
    · have hgt : k.1 < j.1 := by omega
      refine Finset.mem_image.mpr ⟨⟨h + k.1 - j.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      have hmod : (h + k.1 - j.1 - 1 + 1) % h = h + k.1 - j.1 := by
        have hadd : h + k.1 - j.1 - 1 + 1 = h + k.1 - j.1 := by omega
        rw [hadd, Nat.mod_eq_of_lt (by omega)]
      have h1 : q ⟨h + k.1 - j.1 - 1, by omega⟩ = p ⟨j.1 + 1, by omega⟩ := by
        rw [hq_gt _ (by dsimp; omega)]
        congr 1; exact Fin.ext (by dsimp; omega)
      have h2 : q ⟨(h + k.1 - j.1 - 1 + 1) % h, Nat.mod_lt _ (by omega)⟩ = p ⟨j.1, by omega⟩ := by
        rw [hq_gt _ (by dsimp; rw [hmod]; omega)]
        congr 1; exact Fin.ext (by dsimp; rw [hmod]; omega)
      dsimp only; rw [h1, h2, Sym2.eq_swap]
  · intro j
    by_cases hlt : j.1 < k.1
    · have hmod : (j.1 + 1) % h = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : q j = p ⟨j.1, by omega⟩ := hq_le j (by omega)
      have h2 : q ⟨(j.1 + 1) % h, Nat.mod_lt _ (by omega)⟩ = p ⟨j.1 + 1, by omega⟩ := by
        rw [hq_le _ (by dsimp; rw [hmod]; omega)]
        congr 1; exact Fin.ext (by dsimp; exact hmod)
      dsimp only; rw [h1, h2]; exact hpath_G ⟨j.1, by omega⟩
    · by_cases heq : j.1 = k.1
      · right
        have hmod : (j.1 + 1) % h = k.1 + 1 := by rw [heq]; exact Nat.mod_eq_of_lt (by omega)
        have h1 : q j = p ⟨k.1, by omega⟩ := by
          rw [hq_le j (by omega)]; congr 1; exact Fin.ext heq
        have h2 : q ⟨(j.1 + 1) % h, Nat.mod_lt _ (by omega)⟩ = p ⟨h - 1, by omega⟩ := by
          rw [hq_gt _ (by dsimp; rw [hmod]; omega)]
          congr 1; exact Fin.ext (by dsimp; rw [hmod]; omega)
        rw [h1, h2]; exact hkB.symm
      · by_cases hlast : j.1 = h - 1
        · right
          have hmod : (j.1 + 1) % h = 0 := by
            rw [hlast]
            have hsum : h - 1 + 1 = h := by omega
            rw [hsum, Nat.mod_self]
          have h1 : q j = p ⟨k.1 + 1, by omega⟩ := by
            rw [hq_gt j (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
          have h2 : q ⟨(j.1 + 1) % h, Nat.mod_lt _ (by omega)⟩ = p ⟨0, by omega⟩ := by
            rw [hq_le _ (by dsimp; rw [hmod]; omega)]
            congr 1; exact Fin.ext (by dsimp; exact hmod)
          rw [h1, h2]; exact hkA.symm
        · have hmod : (j.1 + 1) % h = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have h1 : q j = p ⟨h + k.1 - j.1 - 1 + 1, by omega⟩ := by
            rw [hq_gt j (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
          have h2 : q ⟨(j.1 + 1) % h, Nat.mod_lt _ (by omega)⟩ = p ⟨h + k.1 - j.1 - 1, by omega⟩ := by
            rw [hq_gt _ (by dsimp; rw [hmod]; omega)]
            congr 1; exact Fin.ext (by dsimp; rw [hmod]; omega)
          dsimp only; rw [h1, h2, Sym2.eq_swap]
          rcases hpath_G ⟨h + k.1 - j.1 - 1, by omega⟩ with hF | hG
          · exact Or.inl hF
          · exact Or.inr hG.symm

theorem posa_kronk {n d : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    (hH3 : 3 ≤ H.card) (F : Finset (Sym2 (Fin n))) (hFcard : F.card ≤ d)
    (hFlin : ∃ p0 : Fin H.card ↪ Fin n, (∀ i, p0 i ∈ H) ∧ F ⊆ pathEdges p0)
    (hore : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ G.Adj u v → degIn G H u + degIn G H v ≥ H.card + d) :
    ∃ p : Fin H.card ↪ Fin n,
      (∀ i, p i ∈ H) ∧
      F ⊆ cycleEdges (by omega) p ∧
      ∀ i : Fin H.card,
        let e := s(p i, p ⟨(i.1 + 1) % H.card, Nat.mod_lt _ (by omega)⟩)
        e ∈ F ∨ G.Adj (p i) (p ⟨(i.1 + 1) % H.card, Nat.mod_lt _ (by omega)⟩) := by
  set h := H.card with hh_def
  have hh3 : 3 ≤ h := hH3
  induction hmiss : h.choose 2 - (edgesIn G H).card using Nat.strong_induction_on generalizing G with
  | h m ih =>
    by_cases hcomp : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → G.Adj u v
    · obtain ⟨p0, hp0H, hFsub⟩ := hFlin
      refine ⟨p0, hp0H, hFsub.trans (pathEdges_subset_cycleEdges (by omega) p0), fun i => Or.inr ?_⟩
      apply hcomp (p0 i) (hp0H _) (p0 ⟨(i.1 + 1) % h, Nat.mod_lt _ (by omega)⟩) (hp0H _)
      intro heq
      have hv := congrArg Fin.val (p0.injective heq)
      simp only at hv
      by_cases hlt : i.1 + 1 < h
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have : i.1 + 1 = h := by omega
        rw [this, Nat.mod_self] at hv; omega
    · push Not at hcomp
      obtain ⟨u, huH, v, hvH, huv, hnotadj⟩ := hcomp
      let G' : SimpleGraph (Fin n) := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
      have hG'_adj : ∀ x y, G'.Adj x y ↔ G.Adj x y ∨ s(x, y) = s(u, v) := by
        intro x y
        simp only [G', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
        constructor
        · rintro (h | ⟨h, _⟩); exact Or.inl h; exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · right; refine ⟨h, ?_⟩
            intro hxy; subst hxy
            have hdiag : (s(u, v) : Sym2 (Fin n)).IsDiag := by
              rw [← h]; exact Sym2.mk_isDiag_iff.mpr rfl
            exact huv (Sym2.mk_isDiag_iff.mp hdiag)
      have hedge_inc : (edgesIn G' H).card = (edgesIn G H).card + 1 := by
        have hinsert : edgesIn G' H = insert s(u, v) (edgesIn G H) := by
          ext e
          induction e using Sym2.ind with
          | _ x y =>
            simp only [edgesIn, Finset.mem_insert, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
            rw [hG'_adj]
            constructor
            · rintro ⟨h1 | h2, hall⟩
              · exact Or.inr ⟨h1, hall⟩
              · exact Or.inl h2
            · rintro (hEq | ⟨h1, hall⟩)
              · refine ⟨Or.inr hEq, fun w hw => ?_⟩
                rw [hEq, Sym2.mem_iff] at hw
                rcases hw with rfl | rfl <;> assumption
              · exact ⟨Or.inl h1, hall⟩
        have hnotmem : s(u, v) ∉ edgesIn G H := by
          simp [edgesIn, SimpleGraph.mem_edgeFinset, hnotadj]
        rw [hinsert, Finset.card_insert_of_notMem hnotmem]
      have hle_choose : (edgesIn G' H).card ≤ h.choose 2 := edgesIn_card_le_choose_two G' H
      have hmiss' : h.choose 2 - (edgesIn G' H).card < m := by omega
      have hore' : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → ¬ G'.Adj x y →
          degIn G' H x + degIn G' H y ≥ h + d := by
        intro x hx y hy hxy hnot'
        have hnot : ¬ G.Adj x y := fun h => hnot' ((hG'_adj x y).mpr (Or.inl h))
        have hle_deg : ∀ w, degIn G H w ≤ degIn G' H w := by
          intro w; unfold degIn nbrsIn
          apply Finset.card_le_card
          intro z hz
          simp only [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, (hG'_adj w z).mpr (Or.inl hz.2)⟩
        have h1 := hore x hx y hy hxy hnot
        have h2 := hle_deg x
        have h3 := hle_deg y
        omega
      obtain ⟨p1, hp1H, hFsub1, hp1_ok⟩ := ih _ hmiss' hore' rfl
      by_cases huses : ∃ i0 : Fin h,
          s(p1 i0, p1 ⟨(i0.1 + 1) % h, Nat.mod_lt _ (by omega)⟩) = s(u, v) ∧
          s(p1 i0, p1 ⟨(i0.1 + 1) % h, Nat.mod_lt _ (by omega)⟩) ∉ F
      · obtain ⟨i0, hi0_eq, hi0_notF⟩ := huses
        -- Rotate p1 so that the s(u, v) edge is the wraparound edge (h - 1 -> 0)
        let r := (i0.1 + 1) % h
        let rotIdx : Fin h ↪ Fin h :=
          ⟨fun i => ⟨(i.1 + r) % h, Nat.mod_lt _ (by omega)⟩, by
            intro a b hab
            have h' := congrArg Fin.val hab; dsimp at h'
            have hh0 : 0 < h := by omega
            have h3 : ∀ x : ℕ, (x + r + (h - r % h)) % h = x % h := by
              intro x
              have hr : h * (r / h) + r % h = r := Nat.div_add_mod r h
              have hsub : r % h ≤ h := le_of_lt (Nat.mod_lt r hh0)
              have hsum : x + r + (h - r % h) = x + (r / h + 1) * h := by
                zify [hsub] at hr ⊢; linarith
              rw [hsum, Nat.add_mul_mod_self_right]
            have h2 : ((a.1 + r) + (h - r % h)) % h = ((b.1 + r) + (h - r % h)) % h := by
              rw [Nat.add_mod, h', ← Nat.add_mod]
            rw [h3, h3, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h2
            exact Fin.ext h2⟩
        let p : Fin h ↪ Fin n := rotIdx.trans p1
        have hpH : ∀ i, p i ∈ H := fun i => hp1H _
        have hwrap_eq : s(p ⟨h - 1, by omega⟩, p ⟨0, by omega⟩) = s(u, v) := by
          have hlast : rotIdx ⟨h - 1, by omega⟩ = i0 := by
            apply Fin.ext
            change (h - 1 + (i0.1 + 1) % h) % h = i0.1
            have h1 : (h - 1 + (i0.1 + 1) % h) % h = (h - 1 + (i0.1 + 1)) % h := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h2 : h - 1 + (i0.1 + 1) = i0.1 + h := by omega
            rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
          have hfirst : rotIdx ⟨0, by omega⟩ = ⟨(i0.1 + 1) % h, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; simp [rotIdx, r]
          simp only [p, Function.Embedding.trans_apply]
          rw [hlast, hfirst]
          exact hi0_eq
        have hstep_rot : ∀ i : Fin h,
            rotIdx ⟨(i.1 + 1) % h, Nat.mod_lt _ (by omega)⟩ =
            ⟨((rotIdx i).1 + 1) % h, Nat.mod_lt _ (by omega)⟩ := by
          intro i
          apply Fin.ext
          simp only [rotIdx, emb_mk_apply]
          have hh0 : 0 < h := by omega
          calc ((i.1 + 1) % h + r) % h
              = (i.1 + 1 + r) % h := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            _ = (i.1 + r + 1) % h := by ring_nf
            _ = ((i.1 + r) % h + 1) % h := by rw [Nat.add_mod ((i.1 + r) % h) 1, Nat.mod_mod, ← Nat.add_mod]
        have hcyc_eq : cycleEdges (by omega) p = cycleEdges (by omega) p1 := by
          ext e
          simp only [cycleEdges, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩
            refine ⟨rotIdx i, ?_⟩
            simp only [p, Function.Embedding.trans_apply]
            rw [hstep_rot i]
          · rintro ⟨j, rfl⟩
            have hsurj : Function.Surjective rotIdx := Finite.injective_iff_surjective.mp rotIdx.injective
            obtain ⟨i, rfl⟩ := hsurj j
            refine ⟨i, ?_⟩
            simp only [p, Function.Embedding.trans_apply]
            rw [hstep_rot i]
        have hFpath : F ⊆ pathEdges p := by
          intro e he
          have hec : e ∈ cycleEdges (by omega) p := hcyc_eq ▸ hFsub1 he
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hec
          by_cases hlast : i.1 = h - 1
          · exfalso
            have hi1 : i = ⟨h - 1, by omega⟩ := Fin.ext hlast
            have hmod0 : (i.1 + 1) % h = 0 := by
              rw [hlast]; have : h - 1 + 1 = h := by omega
              rw [this, Nat.mod_self]
            have hi2 : (⟨(i.1 + 1) % h, Nat.mod_lt _ (by omega)⟩ : Fin h) =
                ⟨0, by omega⟩ := Fin.ext hmod0
            have he' : s(p ⟨h - 1, by omega⟩, p ⟨0, by omega⟩) ∈ F := by
              convert he using 2
              · exact congrArg p hi1.symm
              · exact congrArg p hi2.symm
            rw [hwrap_eq] at he'
            exact hi0_notF (hi0_eq.symm ▸ he')
          · refine Finset.mem_image.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_⟩
            have hmod : (i.1 + 1) % h = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
            simp [hmod]
        have hpath_G : ∀ i : Fin (h - 1),
            s(p ⟨i.1, by omega⟩, p ⟨i.1 + 1, by omega⟩) ∈ F ∨
            G.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩) := by
          intro i
          let ii : Fin h := ⟨i.1, by omega⟩
          have hmod : (ii.1 + 1) % h = i.1 + 1 := Nat.mod_eq_of_lt (by dsimp [ii]; omega)
          have hok := hp1_ok (rotIdx ii)
          have hnext : p1 ⟨((rotIdx ii).1 + 1) % h, Nat.mod_lt _ (by omega)⟩ =
              p ⟨i.1 + 1, by omega⟩ := by
            have := congrArg p1 (hstep_rot ii)
            simpa [p, ii, hmod] using this.symm
          rw [hnext] at hok
          rcases hok with hF | hG'
          · exact Or.inl hF
          · rcases (hG'_adj _ _).mp hG' with hG | hEq
            · exact Or.inr hG
            · exfalso
              rw [← hwrap_eq, Sym2.eq_iff] at hEq
              rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have h1v := congrArg Fin.val (p.injective h1); dsimp [ii] at h1v; omega
              · have h1v := congrArg Fin.val (p.injective h1); dsimp [ii] at h1v
                have h2v := congrArg Fin.val (p.injective h2); dsimp [ii] at h2v; omega
        -- Now perform the Posa-Kronk crossover!
        have hp_surj : ∀ w ∈ H, ∃ j : Fin h, p j = w := by
          have himg : Finset.univ.image p = H := by
            apply Finset.eq_of_subset_of_card_le
            · intro w hw; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw; exact hpH j
            · rw [Finset.card_image_of_injective _ p.injective, Finset.card_fin]
          intro w hw
          rw [← himg] at hw
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
          exact ⟨j, rfl⟩
        have hdeg_uv : degIn G H (p ⟨0, by omega⟩) + degIn G H (p ⟨h - 1, by omega⟩) ≥ h + d := by
          rw [Sym2.eq_iff] at hwrap_eq
          rcases hwrap_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2, add_comm]; exact hore u huH v hvH huv hnotadj
          · rw [h1, h2]; exact hore u huH v hvH huv hnotadj
        let A : Finset (Fin (h - 1)) :=
          Finset.univ.filter (fun i => G.Adj (p ⟨0, by omega⟩) (p ⟨i.1 + 1, by omega⟩))
        let B : Finset (Fin (h - 1)) :=
          Finset.univ.filter (fun i => G.Adj (p ⟨h - 1, by omega⟩) (p ⟨i.1, by omega⟩))
        let R : Finset (Fin (h - 1)) :=
          Finset.univ.filter (fun i => s(p ⟨i.1, by omega⟩, p ⟨i.1 + 1, by omega⟩) ∈ F)
        have hAcard : degIn G H (p ⟨0, by omega⟩) = A.card := by
          unfold degIn
          have himg : A.image (fun i : Fin (h - 1) => p ⟨i.1 + 1, by omega⟩) =
              nbrsIn G H (p ⟨0, by omega⟩) := by
            ext w
            simp only [Finset.mem_image, A, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
            constructor
            · rintro ⟨i, hadj, rfl⟩; exact ⟨hpH _, hadj⟩
            · rintro ⟨hwH, hadj⟩
              obtain ⟨j, rfl⟩ := hp_surj w hwH
              have hj0 : j.1 ≠ 0 := by
                intro h0
                have hj : j = ⟨0, by omega⟩ := Fin.ext h0
                rw [hj] at hadj; exact G.loopless.irrefl _ hadj
              exact ⟨⟨j.1 - 1, by omega⟩, by simpa [show j.1 - 1 + 1 = j.1 by omega] using hadj,
                by congr 1; exact Fin.ext (by dsimp; omega)⟩
          rw [← himg, Finset.card_image_of_injOn]
          intro a _ b _ heq; exact Fin.ext (by have := congrArg Fin.val (p.injective heq); (try dsimp at this); omega)
        have hBcard : degIn G H (p ⟨h - 1, by omega⟩) = B.card := by
          unfold degIn
          have himg : B.image (fun i : Fin (h - 1) => p ⟨i.1, by omega⟩) =
              nbrsIn G H (p ⟨h - 1, by omega⟩) := by
            ext w
            simp only [Finset.mem_image, B, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
            constructor
            · rintro ⟨i, hadj, rfl⟩; exact ⟨hpH _, hadj⟩
            · rintro ⟨hwH, hadj⟩
              obtain ⟨j, rfl⟩ := hp_surj w hwH
              have hjL : j.1 ≠ h - 1 := by
                intro h1
                have hj : j = ⟨h - 1, by omega⟩ := Fin.ext h1
                rw [hj] at hadj; exact G.loopless.irrefl _ hadj
              exact ⟨⟨j.1, by omega⟩, hadj, rfl⟩
          rw [← himg, Finset.card_image_of_injOn]
          intro a _ b _ heq; exact Fin.ext (by have := congrArg Fin.val (p.injective heq); (try dsimp at this); omega)
        have hRcard : R.card ≤ d := by
          have himg : R.image (fun i : Fin (h - 1) => s(p ⟨i.1, by omega⟩, p ⟨i.1 + 1, by omega⟩)) ⊆ F := by
            intro e he; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
            exact (Finset.mem_filter.mp hi).2
          have hinj : Set.InjOn (fun i : Fin (h - 1) => s(p ⟨i.1, by omega⟩, p ⟨i.1 + 1, by omega⟩)) R := by
            intro a _ b _ heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact Fin.ext (by have := congrArg Fin.val (p.injective h1); (try dsimp at this); omega)
            · have h1v := congrArg Fin.val (p.injective h1); dsimp at h1v
              have h2v := congrArg Fin.val (p.injective h2); dsimp at h2v
              omega
          calc R.card = (R.image (fun i : Fin (h - 1) => s(p ⟨i.1, by omega⟩, p ⟨i.1 + 1, by omega⟩))).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ F.card := Finset.card_le_card himg
            _ ≤ d := hFcard
        have hinter_gt : R.card < (A ∩ B).card := by
          have hiu := Finset.card_union_add_card_inter A B
          have hun : (A ∪ B).card ≤ h - 1 := by
            calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin (h - 1))).card := Finset.card_le_univ _
              _ = h - 1 := by simp
          omega
        have hne : ((A ∩ B) \ R).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          omega
        obtain ⟨k, hk⟩ := hne
        have hkA : G.Adj (p ⟨0, by omega⟩) (p ⟨k.1 + 1, by omega⟩) :=
          (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hk).1).1).2
        have hkB : G.Adj (p ⟨h - 1, by omega⟩) (p ⟨k.1, by omega⟩) :=
          (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hk).1).2).2
        have hkR : s(p ⟨k.1, by omega⟩, p ⟨k.1 + 1, by omega⟩) ∉ F := by
          intro hmem
          exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        exact posa_kronk_flip hh3 F p hpH hFpath hpath_G k hkA hkB hkR
      · push Not at huses
        refine ⟨p1, hp1H, hFsub1, fun i => ?_⟩
        rcases hp1_ok i with hF | hG'
        · exact Or.inl hF
        · rcases (hG'_adj _ _).mp hG' with hG | hEq
          · exact Or.inr hG
          · exact Or.inl (huses i hEq)

theorem dirac_cycle {n : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    (hH3 : 3 ≤ H.card)
    (hore : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ G.Adj u v → degIn G H u + degIn G H v ≥ H.card) :
    ∃ p : Fin H.card ↪ Fin n, IsCycle G H p := by
  let e : Fin H.card ≃ H := (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
  let p0 : Fin H.card ↪ Fin n := ⟨fun i => (e i).1, fun a b h => e.injective (Subtype.ext h)⟩
  obtain ⟨p, hpH, _, hpok⟩ :=
    posa_kronk (d := 0) hH3 ∅ (by simp) ⟨p0, fun i => (e i).2, by simp⟩ (by simpa using hore)
  refine ⟨p, hH3, ⟨hpH, fun i hi => ?_⟩, ?_⟩
  · rcases hpok ⟨i, by omega⟩ with hF | hG
    · simp at hF
    · have hmod : (i + 1) % H.card = i + 1 := Nat.mod_eq_of_lt hi
      simpa [hmod] using hG
  · rcases hpok ⟨H.card - 1, by omega⟩ with hF | hG
    · simp at hF
    · have hmod : (H.card - 1 + 1) % H.card = 0 := by
        have : H.card - 1 + 1 = H.card := by omega
        rw [this, Nat.mod_self]
      simpa [hmod] using hG

theorem ore_hamiltonian_connected {n : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    (hH3 : 3 ≤ H.card)
    (hore : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ G.Adj u v → degIn G H u + degIn G H v ≥ H.card + 1)
    {s t : Fin n} (hs : s ∈ H) (ht : t ∈ H) (hst : s ≠ t) :
    ∃ p : Fin H.card ↪ Fin n, IsPath G H p ∧
      p ⟨0, by omega⟩ = s ∧ p ⟨H.card - 1, by omega⟩ = t := by
  let rest := (H.erase s).erase t
  have hrest_card : rest.card = H.card - 2 := by
    have ht' : t ∈ H.erase s := Finset.mem_erase.mpr ⟨hst.symm, ht⟩
    dsimp only [rest]
    rw [Finset.card_erase_of_mem ht', Finset.card_erase_of_mem hs]
    omega
  let e : Fin (H.card - 2) ≃ rest := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrest_card])).symm
  let p0 : Fin H.card ↪ Fin n :=
    ⟨fun i => if i.1 = 0 then s else if i.1 = 1 then t else (e ⟨i.1 - 2, by omega⟩).1, by
      intro a b hab
      dsimp only at hab
      split_ifs at hab with ha0 hb0 hb1 ha1 hb0' hb1'
      · exact Fin.ext (by omega)
      · exact absurd hab hst
      · have hm := (e ⟨b.1 - 2, by omega⟩).2
        rw [← hab] at hm
        exact absurd (Finset.mem_of_mem_erase hm) (Finset.notMem_erase s H)
      · exact absurd hab.symm hst
      · exact Fin.ext (by omega)
      · have hm := (e ⟨b.1 - 2, by omega⟩).2
        rw [← hab] at hm
        exact absurd hm (Finset.notMem_erase t _)
      · have hm := (e ⟨a.1 - 2, by omega⟩).2
        rw [hab] at hm
        exact absurd (Finset.mem_of_mem_erase hm) (Finset.notMem_erase s H)
      · have hm := (e ⟨a.1 - 2, by omega⟩).2
        rw [hab] at hm
        exact absurd hm (Finset.notMem_erase t _)
      · have h := congrArg Fin.val (e.injective (Subtype.ext hab))
        dsimp at h
        exact Fin.ext (by omega)⟩
  have hp0H : ∀ i, p0 i ∈ H := by
    intro i
    change (if i.1 = 0 then s else if i.1 = 1 then t else (e ⟨i.1 - 2, by omega⟩).1) ∈ H
    split_ifs
    · exact hs
    · exact ht
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (e _).2)
  have hFsub : ({s(s, t)} : Finset (Sym2 (Fin n))) ⊆ pathEdges p0 := by
    rw [Finset.singleton_subset_iff]
    refine Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
    change s((if (0 : ℕ) = 0 then s else if (0 : ℕ) = 1 then t else (e ⟨0 - 2, by omega⟩).1),
             (if (0 + 1 : ℕ) = 0 then s else if (0 + 1 : ℕ) = 1 then t else (e ⟨0 + 1 - 2, by omega⟩).1)) = s(s, t)
    simp
  obtain ⟨p1, hp1H, hFcyc, hp1_ok⟩ :=
    posa_kronk (d := 1) hH3 {s(s, t)} (by simp) ⟨p0, hp0H, hFsub⟩ hore
  have hmem : s(s, t) ∈ cycleEdges (by omega) p1 := hFcyc (Finset.mem_singleton_self _)
  obtain ⟨i0, _, hi0_eq⟩ := Finset.mem_image.mp hmem
  let r := (i0.1 + 1) % H.card
  let rotIdx : Fin H.card ↪ Fin H.card :=
    ⟨fun i => ⟨(i.1 + r) % H.card, Nat.mod_lt _ (by omega)⟩, by
      intro a b hab
      have h' := congrArg Fin.val hab; dsimp at h'
      have hh0 : 0 < H.card := by omega
      have h3 : ∀ x : ℕ, (x + r + (H.card - r % H.card)) % H.card = x % H.card := by
        intro x
        have hr : H.card * (r / H.card) + r % H.card = r := Nat.div_add_mod r H.card
        have hsub : r % H.card ≤ H.card := le_of_lt (Nat.mod_lt r hh0)
        have hsum : x + r + (H.card - r % H.card) = x + (r / H.card + 1) * H.card := by
          zify [hsub] at hr ⊢; linarith
        rw [hsum, Nat.add_mul_mod_self_right]
      have h2 : ((a.1 + r) + (H.card - r % H.card)) % H.card =
          ((b.1 + r) + (H.card - r % H.card)) % H.card := by
        rw [Nat.add_mod, h', ← Nat.add_mod]
      rw [h3, h3, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h2
      exact Fin.ext h2⟩
  let q : Fin H.card ↪ Fin n := rotIdx.trans p1
  have hstep_rot : ∀ i : Fin H.card,
      rotIdx ⟨(i.1 + 1) % H.card, Nat.mod_lt _ (by omega)⟩ =
      ⟨((rotIdx i).1 + 1) % H.card, Nat.mod_lt _ (by omega)⟩ := by
    intro i; apply Fin.ext; simp only [rotIdx, emb_mk_apply]
    calc ((i.1 + 1) % H.card + r) % H.card
        = (i.1 + 1 + r) % H.card := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (i.1 + r + 1) % H.card := by ring_nf
      _ = ((i.1 + r) % H.card + 1) % H.card := by rw [Nat.add_mod ((i.1 + r) % H.card) 1, Nat.mod_mod, ← Nat.add_mod]
  have hwrap : s(q ⟨H.card - 1, by omega⟩, q ⟨0, by omega⟩) = s(s, t) := by
    have hlast : rotIdx ⟨H.card - 1, by omega⟩ = i0 := by
      apply Fin.ext
      change (H.card - 1 + (i0.1 + 1) % H.card) % H.card = i0.1
      have h1 : (H.card - 1 + (i0.1 + 1) % H.card) % H.card =
          (H.card - 1 + (i0.1 + 1)) % H.card := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : H.card - 1 + (i0.1 + 1) = i0.1 + H.card := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
    have hfirst : rotIdx ⟨0, by omega⟩ = ⟨(i0.1 + 1) % H.card, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; simp [rotIdx, r]
    simp only [q, Function.Embedding.trans_apply]; rw [hlast, hfirst]; exact hi0_eq
  have hqpath : IsPath G H q := by
    refine ⟨fun i => hp1H _, fun i hi => ?_⟩
    let ii : Fin H.card := ⟨i, by omega⟩
    have hmod : (ii.1 + 1) % H.card = i + 1 := Nat.mod_eq_of_lt hi
    have hok := hp1_ok (rotIdx ii)
    have hnext : p1 ⟨((rotIdx ii).1 + 1) % H.card, Nat.mod_lt _ (by omega)⟩ =
        q ⟨i + 1, hi⟩ := by
      have := congrArg p1 (hstep_rot ii)
      simpa [q, ii, hmod] using this.symm
    rw [hnext] at hok
    rcases hok with hF | hG
    · exfalso
      rw [Finset.mem_singleton] at hF
      rw [← hwrap, Sym2.eq_iff] at hF
      rcases hF with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1v := congrArg Fin.val (q.injective h1); dsimp [ii] at h1v; omega
      · have h1v := congrArg Fin.val (q.injective h1); dsimp [ii] at h1v
        have h2v := congrArg Fin.val (q.injective h2); dsimp [ii] at h2v; omega
    · exact hG
  rw [Sym2.eq_iff] at hwrap
  rcases hwrap with ⟨hlast, hfirst⟩ | ⟨hlast, hfirst⟩
  · refine ⟨⟨fun i => q ⟨H.card - 1 - i.1, by omega⟩, by
      intro a b hab
      have := congrArg Fin.val (q.injective hab); (try dsimp at this); exact Fin.ext (by omega)⟩,
      hqpath.reverse, ?_, ?_⟩
    · change q ⟨H.card - 1 - 0, by omega⟩ = s
      have hf : (⟨H.card - 1 - 0, by omega⟩ : Fin H.card) = ⟨H.card - 1, by omega⟩ :=
        Fin.ext (by simp)
      rw [hf]; exact hlast
    · change q ⟨H.card - 1 - (H.card - 1), by omega⟩ = t
      have hf : (⟨H.card - 1 - (H.card - 1), by omega⟩ : Fin H.card) = ⟨0, by omega⟩ :=
        Fin.ext (by simp)
      rw [hf]; exact hfirst
  · exact ⟨q, hqpath, hfirst, hlast⟩

/-! ## Section 6: Bondy Cycle Predecessor Lemma and Theorem D -/

theorem bondy_cycle_pred {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hS4 : 4 ≤ S.card) (p : Fin S.card ↪ Fin n) (hp : IsCycle G S p)
    (hno : ¬ ∃ q : Fin (S.card - 1) ↪ Fin n, IsCycle G S q) :
    4 * (edgesIn G S).card ≤ S.card * S.card := by
  let N := S.card
  have hN4 : 4 ≤ N := hS4
  have hpair_any : ∀ (q : Fin N ↪ Fin n), IsCycle G S q →
      degIn G S (q ⟨0, by omega⟩) + degIn G S (q ⟨1, by omega⟩) ≤ N := by
    intro q hq
    have hq_surj : ∀ w ∈ S, ∃ j : Fin N, q j = w := by
      have himg : Finset.univ.image q = S := by
        apply Finset.eq_of_subset_of_card_le
        · intro w hw; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw; exact hq.2.1.1 j
        · rw [Finset.card_image_of_injective _ q.injective, Finset.card_fin]
      intro w hw; rw [← himg] at hw; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw; exact ⟨j, rfl⟩
    let A : Finset (Fin N) := Finset.univ.filter (fun j => G.Adj (q ⟨0, by omega⟩) (q j))
    let B : Finset (Fin N) :=
      Finset.univ.filter (fun j => G.Adj (q ⟨1, by omega⟩) (q ⟨(j.1 + 2) % N, Nat.mod_lt _ (by omega)⟩))
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro j hjA hjB
      have hA := (Finset.mem_filter.mp hjA).2
      have hB := (Finset.mem_filter.mp hjB).2
      by_cases hj0 : j.1 = 0
      · have : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [this] at hA; exact G.loopless.irrefl _ hA
      · by_cases hj1 : j.1 = 1
        · -- G.Adj (q 1) (q 3): skip q 2
          have h13 : G.Adj (q ⟨1, by omega⟩) (q ⟨3, by omega⟩) := by
            have hmod : (j.1 + 2) % N = 3 := by rw [hj1]; exact Nat.mod_eq_of_lt (by omega)
            simpa [hmod] using hB
          let r : Fin (N - 1) ↪ Fin n :=
            ⟨fun i => if i.1 ≤ 1 then q ⟨i.1, by omega⟩ else q ⟨i.1 + 1, by omega⟩, by
              intro a b hab
              dsimp only at hab
              split_ifs at hab with ha hb hb
              · exact Fin.ext (by have := congrArg Fin.val (q.injective hab); (try dsimp at this); omega)
              · have := congrArg Fin.val (q.injective hab); (try dsimp at this); omega
              · have := congrArg Fin.val (q.injective hab); (try dsimp at this); omega
              · exact Fin.ext (by have := congrArg Fin.val (q.injective hab); (try dsimp at this); omega)⟩
          refine hno ⟨r, by omega, ⟨fun i => by change (if i.1 ≤ 1 then q ⟨i.1, by omega⟩ else q ⟨i.1 + 1, by omega⟩) ∈ S; split_ifs <;> exact hq.2.1.1 _, fun i hi => ?_⟩, ?_⟩
          · change G.Adj (if i ≤ 1 then q ⟨i, by omega⟩ else q ⟨i + 1, by omega⟩)
              (if i + 1 ≤ 1 then q ⟨i + 1, by omega⟩ else q ⟨i + 1 + 1, by omega⟩)
            by_cases hi0 : i = 0
            · subst hi0; simp only [show 0 ≤ 1 by omega, ↓reduceIte, show 0 + 1 ≤ 1 by omega]
              exact hq.2.1.2 0 (by omega)
            · by_cases hi1 : i = 1
              · subst hi1; simp only [show 1 ≤ 1 by omega, ↓reduceIte, show ¬ 1 + 1 ≤ 1 by omega]
                exact h13
              · simp only [show ¬ i ≤ 1 by omega, ↓reduceIte, show ¬ i + 1 ≤ 1 by omega]
                exact hq.2.1.2 (i + 1) (by omega)
          · change G.Adj (if N - 1 - 1 ≤ 1 then q ⟨N - 1 - 1, by omega⟩ else q ⟨N - 1 - 1 + 1, by omega⟩)
              (if 0 ≤ 1 then q ⟨0, by omega⟩ else q ⟨0 + 1, by omega⟩)
            simp only [show ¬ N - 1 - 1 ≤ 1 by omega, ↓reduceIte, show 0 ≤ 1 by omega]
            have hf : (⟨N - 1 - 1 + 1, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hf]; exact hq.2.2
        · by_cases hj2 : j.1 = N - 2
          · -- G.Adj (q 0) (q (N - 2)): skip q (N - 1)
            have h0N2 : G.Adj (q ⟨0, by omega⟩) (q ⟨N - 2, by omega⟩) := by
              have : j = ⟨N - 2, by omega⟩ := Fin.ext hj2
              rwa [← this]
            let r : Fin (N - 1) ↪ Fin n :=
              ⟨fun i => q ⟨i.1, by omega⟩, fun a b hab =>
                Fin.ext (by have := congrArg Fin.val (q.injective hab); (try dsimp at this); omega)⟩
            refine hno ⟨r, by omega, ⟨fun i => hq.2.1.1 _, fun i hi => hq.2.1.2 i (by omega)⟩, ?_⟩
            change G.Adj (q ⟨N - 1 - 1, by omega⟩) (q ⟨0, by omega⟩)
            have hf : (⟨N - 1 - 1, by omega⟩ : Fin N) = ⟨N - 2, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hf]; exact h0N2.symm
          · by_cases hj3 : j.1 = N - 1
            · have hmod : (j.1 + 2) % N = 1 := by
                rw [hj3]; have : N - 1 + 2 = 1 + N := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have h11 : G.Adj (q ⟨1, by omega⟩) (q ⟨1, by omega⟩) := by simpa [hmod] using hB
              exact G.loopless.irrefl _ h11
            · -- 2 <= j <= N - 3: cycle q 0 -> q j -> q (j-1) -> ... -> q 1 -> q (j+2) -> ... -> q (N-1) -> q 0
              have hj_lo : 2 ≤ j.1 := by omega
              have hj_hi : j.1 + 2 ≤ N - 1 := by omega
              have hB' : G.Adj (q ⟨1, by omega⟩) (q ⟨j.1 + 2, by omega⟩) := by
                have hmod : (j.1 + 2) % N = j.1 + 2 := Nat.mod_eq_of_lt (by omega)
                simpa [hmod] using hB
              let σ : Fin (N - 1) → Fin N := fun i =>
                if i.1 = 0 then ⟨0, by omega⟩
                else if i.1 ≤ j.1 then ⟨j.1 + 1 - i.1, by omega⟩
                else ⟨i.1 + 1, by omega⟩
              have hσ_inj : Function.Injective σ := by
                intro a b hab
                dsimp [σ] at hab
                split_ifs at hab with ha0 hb0 ha1 hb1 hb2 ha2 hb3 hb4
                · exact Fin.ext (by omega)
                · have := congrArg Fin.val hab; (try dsimp at this); omega
                · have := congrArg Fin.val hab; (try dsimp at this); omega
                · have := congrArg Fin.val hab; (try dsimp at this); omega
                · have := congrArg Fin.val hab; (try dsimp at this); exact Fin.ext (by omega)
                · have := congrArg Fin.val hab; (try dsimp at this); omega
                · have := congrArg Fin.val hab; (try dsimp at this); omega
                · have := congrArg Fin.val hab; (try dsimp at this); omega
                · have := congrArg Fin.val hab; (try dsimp at this); exact Fin.ext (by omega)
              let r : Fin (N - 1) ↪ Fin n := ⟨fun i => q (σ i), q.injective.comp hσ_inj⟩
              refine hno ⟨r, by omega, ⟨fun i => hq.2.1.1 _, fun i hi => ?_⟩, ?_⟩
              · simp only [r, σ, emb_mk_apply]
                by_cases hi0 : i = 0
                · subst hi0
                  simp only [↓reduceIte, show 0 + 1 ≠ 0 by omega, show 0 + 1 ≤ j.1 by omega]
                  have hf : (⟨j.1 + 1 - 1, by omega⟩ : Fin N) = j := Fin.ext (by simp)
                  rw [hf]; exact hA
                · by_cases hlt : i < j.1
                  · simp only [hi0, ↓reduceIte, show i ≤ j.1 by omega,
                      show i + 1 ≠ 0 by omega, show i + 1 ≤ j.1 by omega]
                    have hstep := hq.2.1.2 (j.1 - i) (by omega)
                    have hf1 : (⟨j.1 + 1 - i, by omega⟩ : Fin N) = ⟨j.1 - i + 1, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    have hf2 : (⟨j.1 + 1 - (i + 1), by omega⟩ : Fin N) = ⟨j.1 - i, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rw [hf1, hf2]; exact hstep.symm
                  · by_cases heq : i = j.1
                    · subst heq
                      simp only [show j.1 ≠ 0 by omega, ↓reduceIte, le_refl,
                        show j.1 + 1 ≠ 0 by omega, show ¬ j.1 + 1 ≤ j.1 by omega]
                      have hf1 : (⟨j.1 + 1 - j.1, by omega⟩ : Fin N) = ⟨1, by omega⟩ :=
                        Fin.ext (by dsimp; omega)
                      have hf2 : (⟨j.1 + 1 + 1, by omega⟩ : Fin N) = ⟨j.1 + 2, by omega⟩ :=
                        Fin.ext (by simp)
                      rw [hf1, hf2]; exact hB'
                    · simp only [show i ≠ 0 by omega, ↓reduceIte, show ¬ i ≤ j.1 by omega,
                        show i + 1 ≠ 0 by omega, show ¬ i + 1 ≤ j.1 by omega]
                      exact hq.2.1.2 (i + 1) (by omega)
              · simp only [r, σ, emb_mk_apply]
                simp only [show S.card - 1 - 1 ≠ 0 by omega, ↓reduceIte,
                  show ¬ S.card - 1 - 1 ≤ j.1 by omega]
                have hf : (⟨S.card - 1 - 1 + 1, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hf]; exact hq.2.2
    have hAcard : degIn G S (q ⟨0, by omega⟩) = A.card := by
      unfold degIn
      have himg : A.image q = nbrsIn G S (q ⟨0, by omega⟩) := by
        ext w; simp only [Finset.mem_image, A, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
        exact ⟨fun ⟨j, h, hw⟩ => hw ▸ ⟨hq.2.1.1 j, h⟩, fun ⟨hw, h⟩ => by
          obtain ⟨j, rfl⟩ := hq_surj w hw; exact ⟨j, h, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ q.injective]
    have hBcard : degIn G S (q ⟨1, by omega⟩) = B.card := by
      unfold degIn
      let f : Fin N → Fin n := fun j => q ⟨(j.1 + 2) % N, Nat.mod_lt _ (by omega)⟩
      have hfinj : Function.Injective f := by
        intro a b hab
        have h' := congrArg Fin.val (q.injective hab); dsimp at h'
        have h3 : ∀ x : ℕ, (x + 2 + (N - 2)) % N = x % N := by
          intro x; have : x + 2 + (N - 2) = x + N := by omega
          rw [this, Nat.add_mod_right]
        have h2 : ((a.1 + 2) + (N - 2)) % N = ((b.1 + 2) + (N - 2)) % N := by
          rw [Nat.add_mod, h', ← Nat.add_mod]
        rw [h3, h3, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h2
        exact Fin.ext h2
      have himg : B.image f = nbrsIn G S (q ⟨1, by omega⟩) := by
        ext w; simp only [Finset.mem_image, B, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn, f]
        constructor
        · rintro ⟨j, h, rfl⟩; exact ⟨hq.2.1.1 _, h⟩
        · rintro ⟨hw, h⟩
          obtain ⟨k, rfl⟩ := hq_surj w hw
          refine ⟨⟨(k.1 + N - 2) % N, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
          · have hm : ((k.1 + N - 2) % N + 2) % N = k.1 := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : k.1 + N - 2 + 2 = k.1 + N := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
            simpa [hm] using h
          · have hm : ((k.1 + N - 2) % N + 2) % N = k.1 := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : k.1 + N - 2 + 2 = k.1 + N := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
            congr 1; exact Fin.ext hm
      rw [← himg, Finset.card_image_of_injective _ hfinj]
    rw [hAcard, hBcard, ← Finset.card_union_of_disjoint hdisj]
    calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
      _ = N := by simp
  have hpair : ∀ i : Fin N,
      degIn G S (p i) + degIn G S (p ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩) ≤ N := by
    intro i
    have hrot := hpair_any _ (hp.rotate i.1)
    have h0 : i.1 % S.card = i.1 := Nat.mod_eq_of_lt i.isLt
    have h1 : (1 + i.1) % S.card = (i.1 + 1) % S.card := by rw [Nat.add_comm]
    simp only [rotEmbed_apply, Nat.zero_add, h0, h1] at hrot
    have hi_eta : (⟨i.1, by omega⟩ : Fin S.card) = i := Fin.ext rfl
    simpa [hi_eta] using hrot
  have hp_img : Finset.univ.image p = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw; exact hp.2.1.1 j
    · rw [Finset.card_image_of_injective _ p.injective, Finset.card_fin]
  have hsum_deg : ∑ i : Fin N, degIn G S (p i) = 2 * (edgesIn G S).card := by
    rw [two_mul_edgesIn_card]
    calc ∑ i : Fin N, degIn G S (p i)
        = ∑ v ∈ Finset.univ.image p, degIn G S v :=
          (Finset.sum_image (fun a _ b _ h => p.injective h)).symm
      _ = ∑ v ∈ S, degIn G S v := by rw [hp_img]
  have hsum_shift : ∑ i : Fin N, degIn G S (p ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩) =
      ∑ i : Fin N, degIn G S (p i) := by
    let eShift : Fin N ≃ Fin N :=
      Equiv.ofBijective (fun i : Fin N => ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩)
        (Finite.injective_iff_bijective.mp (by
          intro a b hab
          have h' := congrArg Fin.val hab; dsimp at h'
          have h3 : ∀ x : ℕ, (x + 1 + (N - 1)) % N = x % N := by
            intro x; have : x + 1 + (N - 1) = x + N := by omega
            rw [this, Nat.add_mod_right]
          have h2 : ((a.1 + 1) + (N - 1)) % N = ((b.1 + 1) + (N - 1)) % N := by
            rw [Nat.add_mod, h', ← Nat.add_mod]
          rw [h3, h3, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h2
          exact Fin.ext h2))
    exact Fintype.sum_equiv eShift _ _ (fun _ => rfl)
  calc 4 * (edgesIn G S).card
      = (∑ i : Fin N, degIn G S (p i)) +
        (∑ i : Fin N, degIn G S (p ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩)) := by
          rw [hsum_shift, hsum_deg]; ring
    _ = ∑ i : Fin N, (degIn G S (p i) + degIn G S (p ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩)) := by
          rw [Finset.sum_add_distrib]
    _ ≤ ∑ _i : Fin N, N := Finset.sum_le_sum (fun i _ => hpair i)
    _ = N * N := by simp

theorem theorem_D {n m : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hm : 4 ≤ m) (hcard : S.card = 2 * m - 1)
    (hdeg : ∀ v ∈ S, m - 1 ≤ degIn G S v)
    (hedges : m * (m - 1) < (edgesIn G S).card) :
    ∃ q : Fin (2 * m - 2) ↪ Fin n, IsCycle G S q := by
  by_contra hno
  -- Step 1: S is connected in G
  have hconn : IsConnectedOn G S := by
    intro A hAS hAne hdiffne
    by_contra hno_edge
    push Not at hno_edge
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb⟩ := hdiffne
    have hA_ge : m ≤ A.card := by
      have hsub : nbrsIn G S a ⊆ A.erase a := by
        intro w hw
        have ⟨hwS, hadj⟩ := mem_nbrsIn.mp hw
        refine Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl a (h ▸ hadj), ?_⟩
        by_contra hwA
        exact hno_edge a ha w (Finset.mem_sdiff.mpr ⟨hwS, hwA⟩) hadj
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ha] at this
      have := hdeg a (hAS ha)
      unfold degIn at this
      omega
    have hB_ge : m ≤ (S \ A).card := by
      have hsub : nbrsIn G S b ⊆ (S \ A).erase b := by
        intro w hw
        have ⟨hwS, hadj⟩ := mem_nbrsIn.mp hw
        refine Finset.mem_erase.mpr ⟨fun h => G.loopless.irrefl b (h ▸ hadj), ?_⟩
        refine Finset.mem_sdiff.mpr ⟨hwS, fun hwA => ?_⟩
        exact hno_edge w hwA b hb hadj.symm
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hb] at this
      have := hdeg b (Finset.mem_sdiff.mp hb).1
      unfold degIn at this
      omega
    have hsum := Finset.card_sdiff_add_card_eq_card hAS
    omega
  -- Step 2: Dirac longest path gives spanning path p of length 2m - 1
  obtain ⟨L, p0, hLge, hp0, hmax0⟩ := dirac_longest_path (d := m - 1) (by omega) hconn hdeg (by omega)
  have hLle : L ≤ 2 * m - 1 := hcard ▸ path_length_le_card hp0
  have hLeq : L = 2 * m - 1 := by omega
  subst hLeq
  -- Step 3: No (2m - 1)-cycle exists (else Bondy contradicts hedges)
  have hno_ham : ¬ ∃ q : Fin (2 * m - 1) ↪ Fin n, IsCycle G S q := by
    rintro ⟨q, hq⟩
    have hno' : ¬ ∃ r : Fin (S.card - 1) ↪ Fin n, IsCycle G S r := by
      rwa [hcard]
    let eCast : Fin S.card ≃ Fin (2 * m - 1) := (Fin.castOrderIso hcard).toEquiv
    let q' : Fin S.card ↪ Fin n := eCast.toEmbedding.trans q
    have hq' : IsCycle G S q' := by
      refine ⟨by omega, ⟨fun i => hq.2.1.1 _, fun i hi => ?_⟩, ?_⟩
      · simpa [q', eCast] using hq.2.1.2 i (by omega)
      · simpa [q', eCast, hcard] using hq.2.2
    have hb := bondy_cycle_pred (by omega) q' hq' hno'
    rw [hcard] at hb
    have hsq : (2 * m - 1) * (2 * m - 1) = 4 * (m * (m - 1)) + 1 := by
      zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega]; ring
    rw [hsq] at hb
    omega
  -- Step 4: Analyze endpoint neighborhoods A, B on Fin (2m - 2)
  have hp_surj : ∀ w ∈ S, ∃ j : Fin (2 * m - 1), p0 j = w := by
    have himg : Finset.univ.image p0 = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw; exact hp0.1 j
      · rw [Finset.card_image_of_injective _ p0.injective, Finset.card_fin, hcard]
    intro w hw; rw [← himg] at hw; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw; exact ⟨j, rfl⟩
  let A : Finset (Fin (2 * m - 2)) :=
    Finset.univ.filter (fun i => G.Adj (p0 ⟨0, by omega⟩) (p0 ⟨i.1 + 1, by omega⟩))
  let B : Finset (Fin (2 * m - 2)) :=
    Finset.univ.filter (fun i => G.Adj (p0 ⟨2 * m - 2, by omega⟩) (p0 ⟨i.1, by omega⟩))
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    obtain ⟨q, hq, _⟩ := crossover_cycle (by omega) hp0 i.1 (by omega)
      (Finset.mem_filter.mp hiA).2 (Finset.mem_filter.mp hiB).2
    exact hno_ham ⟨q, hq⟩
  have hAcard : degIn G S (p0 ⟨0, by omega⟩) = A.card := by
    unfold degIn
    have himg : A.image (fun i : Fin (2 * m - 2) => p0 ⟨i.1 + 1, by omega⟩) =
        nbrsIn G S (p0 ⟨0, by omega⟩) := by
      ext w
      simp only [Finset.mem_image, A, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
      constructor
      · rintro ⟨i, h, rfl⟩; exact ⟨hp0.1 _, h⟩
      · rintro ⟨hw, h⟩
        obtain ⟨j, rfl⟩ := hp_surj w hw
        have hj0 : j.1 ≠ 0 := by
          intro h0
          have hj : j = ⟨0, by omega⟩ := Fin.ext h0
          rw [hj] at h; exact G.loopless.irrefl _ h
        exact ⟨⟨j.1 - 1, by omega⟩, by simpa [show j.1 - 1 + 1 = j.1 by omega] using h,
          by congr 1; exact Fin.ext (by dsimp; omega)⟩
    rw [← himg, Finset.card_image_of_injOn]
    intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val (p0.injective h); (try dsimp at this); omega)
  have hBcard : degIn G S (p0 ⟨2 * m - 2, by omega⟩) = B.card := by
    unfold degIn
    have himg : B.image (fun i : Fin (2 * m - 2) => p0 ⟨i.1, by omega⟩) =
        nbrsIn G S (p0 ⟨2 * m - 2, by omega⟩) := by
      ext w
      simp only [Finset.mem_image, B, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
      constructor
      · rintro ⟨i, h, rfl⟩; exact ⟨hp0.1 _, h⟩
      · rintro ⟨hw, h⟩
        obtain ⟨j, rfl⟩ := hp_surj w hw
        have hjL : j.1 ≠ 2 * m - 2 := by
          intro h1
          have hj : j = ⟨2 * m - 2, by omega⟩ := Fin.ext h1
          rw [hj] at h; exact G.loopless.irrefl _ h
        exact ⟨⟨j.1, by omega⟩, h, rfl⟩
    rw [← himg, Finset.card_image_of_injOn]
    intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val (p0.injective h); (try dsimp at this); omega)
  have hAge : m - 1 ≤ A.card := by rw [← hAcard]; exact hdeg _ (hp0.1 _)
  have hBge : m - 1 ≤ B.card := by rw [← hBcard]; exact hdeg _ (hp0.1 _)
  have hunion_le : (A ∪ B).card ≤ 2 * m - 2 := by
    calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin (2 * m - 2))).card := Finset.card_le_univ _
      _ = 2 * m - 2 := by simp
  have hunion_card : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  have hAeq : A.card = m - 1 := by omega
  have hBeq : B.card = m - 1 := by omega
  have hAB_univ : A ∪ B = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp only [Finset.card_fin]; omega
  -- No transition B -> A (else a (2m-2)-cycle skipping p0 (j+1))
  have hno_BA : ∀ j : ℕ, (hj : j + 1 < 2 * m - 2) →
      ⟨j, by omega⟩ ∈ B → ⟨j + 1, hj⟩ ∈ B := by
    intro j hj hjB
    have hnotA : ⟨j + 1, hj⟩ ∉ A := by
      intro hjA
      have hB_adj := (Finset.mem_filter.mp hjB).2
      have hA_adj := (Finset.mem_filter.mp hjA).2
      -- (2m - 2)-cycle: p0 0 -> p0 (j+2) -> ... -> p0 (2m-2) -> p0 j -> p0 (j-1) -> ... -> p0 0
      -- skipping p0 (j+1)!
      let σ : Fin (2 * m - 2) → Fin (2 * m - 1) := fun i =>
        if i.1 ≤ j then ⟨j - i.1, by omega⟩
        else ⟨i.1 + 1, by omega⟩
      have hσ_inj : Function.Injective σ := by
        intro a b hab
        dsimp [σ] at hab
        split_ifs at hab with ha hb hb
        · have := congrArg Fin.val hab; (try dsimp at this); exact Fin.ext (by omega)
        · have := congrArg Fin.val hab; (try dsimp at this); omega
        · have := congrArg Fin.val hab; (try dsimp at this); omega
        · have := congrArg Fin.val hab; (try dsimp at this); exact Fin.ext (by omega)
      let q : Fin (2 * m - 2) ↪ Fin n := ⟨fun i => p0 (σ i), p0.injective.comp hσ_inj⟩
      refine hno ⟨q, by omega, ⟨fun i => hp0.1 _, fun i hi => ?_⟩, ?_⟩
      · simp only [q, σ, emb_mk_apply]
        by_cases hlt : i < j
        · simp only [show i ≤ j by omega, ↓reduceIte, show i + 1 ≤ j by omega]
          have hstep := hp0.2 (j - (i + 1)) (by omega)
          have hf1 : (⟨j - i, by omega⟩ : Fin (2 * m - 1)) = ⟨j - (i + 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hf1]; exact hstep.symm
        · by_cases heq : i = j
          · subst i
            simp only [le_refl, ↓reduceIte, show ¬ j + 1 ≤ j by omega]
            have hf1 : (⟨j - j, by omega⟩ : Fin (2 * m - 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hf1]; exact hA_adj
          · simp only [show ¬ i ≤ j by omega, ↓reduceIte, show ¬ i + 1 ≤ j by omega]
            exact hp0.2 (i + 1) (by omega)
      · simp only [q, σ, emb_mk_apply]
        simp only [show ¬ 2 * m - 2 - 1 ≤ j by omega, ↓reduceIte, Nat.zero_le]
        have hf1 : (⟨2 * m - 2 - 1 + 1, by omega⟩ : Fin (2 * m - 1)) = ⟨2 * m - 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hf1]; simpa using hB_adj
    have hmem : (⟨j + 1, hj⟩ : Fin (2 * m - 2)) ∈ A ∪ B := hAB_univ ▸ Finset.mem_univ _
    exact (Finset.mem_union.mp hmem).resolve_left hnotA
  -- Deduce B is an upper interval: since |B| = m - 1 and B is closed upwards, B = {m-1 .. 2m-3}
  have hB_up : ∀ i j : ℕ, (hi : i < 2 * m - 2) → (hj : j < 2 * m - 2) →
      i ≤ j → ⟨i, hi⟩ ∈ B → ⟨j, hj⟩ ∈ B := by
    intro i j hi hj hij hiB
    induction hij with
    | refl => exact hiB
    | @step k hik ih =>
      exact hno_BA k hj (ih (by omega))
  have hA_char : ∀ i : Fin (2 * m - 2), i ∈ A ↔ i.1 < m - 1 := by
    have hB_ge : ∀ i : Fin (2 * m - 2), i ∈ B → m - 1 ≤ i.1 := by
      intro i hiB
      by_contra hlt
      push Not at hlt
      have hsub : (Finset.univ.filter (fun j : Fin (2 * m - 2) => i.1 ≤ j.1)) ⊆ B := by
        intro j hj
        exact hB_up i.1 j.1 i.isLt j.isLt (Finset.mem_filter.mp hj).2 hiB
      have hcard_ge : 2 * m - 2 - i.1 ≤ B.card := by
        have hlen : (Finset.univ.filter (fun j : Fin (2 * m - 2) => i.1 ≤ j.1)).card =
            2 * m - 2 - i.1 := by
          let f : Fin (2 * m - 2 - i.1) → Fin (2 * m - 2) := fun k => ⟨i.1 + k.1, by omega⟩
          have himg : Finset.univ.image f =
              Finset.univ.filter (fun j : Fin (2 * m - 2) => i.1 ≤ j.1) := by
            ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
            exact ⟨fun ⟨k, hk⟩ => by have := congrArg Fin.val hk; simp at this; omega,
              fun h => ⟨⟨j.1 - i.1, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
          rw [← himg, Finset.card_image_of_injective]
          · simp
          · intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; simp [f] at this; omega)
        rw [← hlen]; exact Finset.card_le_card hsub
      omega
    have hB_char : ∀ i : Fin (2 * m - 2), i ∈ B ↔ m - 1 ≤ i.1 := by
      intro i
      constructor
      · exact hB_ge i
      · intro hge
        have hsub : B ⊆ Finset.univ.filter (fun j : Fin (2 * m - 2) => m - 1 ≤ j.1) := by
          intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_ge j hj⟩
        have hfilt_card : (Finset.univ.filter (fun j : Fin (2 * m - 2) => m - 1 ≤ j.1)).card = m - 1 := by
          let f : Fin (m - 1) → Fin (2 * m - 2) := fun k => ⟨m - 1 + k.1, by omega⟩
          have himg : Finset.univ.image f =
              Finset.univ.filter (fun j : Fin (2 * m - 2) => m - 1 ≤ j.1) := by
            ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
            exact ⟨fun ⟨k, hk⟩ => by have := congrArg Fin.val hk; simp at this; omega,
              fun h => ⟨⟨j.1 - (m - 1), by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
          rw [← himg, Finset.card_image_of_injective]
          · simp
          · intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; simp [f] at this; omega)
        have hEq : B = Finset.univ.filter (fun j : Fin (2 * m - 2) => m - 1 ≤ j.1) :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
    intro i
    have hmem : i ∈ A ∪ B := hAB_univ ▸ Finset.mem_univ i
    constructor
    · intro hiA
      have hiB : i ∉ B := Finset.disjoint_left.mp hdisj hiA
      rw [hB_char] at hiB; omega
    · intro hlt
      have hiB : i ∉ B := by rw [hB_char]; omega
      exact (Finset.mem_union.mp hmem).resolve_right hiB
  have hB_char : ∀ i : Fin (2 * m - 2), i ∈ B ↔ m - 1 ≤ i.1 := by
    intro i
    have hmem : i ∈ A ∪ B := hAB_univ ▸ Finset.mem_univ i
    constructor
    · intro hiB
      have hiA : i ∉ A := Finset.disjoint_right.mp hdisj hiB
      rw [hA_char] at hiA; omega
    · intro hge
      have hiA : i ∉ A := by rw [hA_char]; omega
      exact (Finset.mem_union.mp hmem).resolve_left hiA
  -- Step 5: No cross-edge between {p0 0 .. p0 (m-2)} and {p0 m .. p0 (2m-2)}
  have hno_cross : ∀ a b : Fin (2 * m - 1), a.1 ≤ m - 2 → m ≤ b.1 → ¬ G.Adj (p0 a) (p0 b) := by
    intro a b ha hb hadj
    by_cases ha0 : a.1 = 0
    · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
      rw [ha_eq] at hadj
      have hmemA : (⟨b.1 - 1, by omega⟩ : Fin (2 * m - 2)) ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        have hf : (⟨b.1 - 1 + 1, by omega⟩ : Fin (2 * m - 1)) = b := Fin.ext (by dsimp; omega)
        rw [hf]; exact hadj
      rw [hA_char] at hmemA; simp at hmemA; omega
    · by_cases hbL : b.1 = 2 * m - 2
      · have hb_eq : b = ⟨2 * m - 2, by omega⟩ := Fin.ext hbL
        rw [hb_eq] at hadj
        have hmemB : (⟨a.1, by omega⟩ : Fin (2 * m - 2)) ∈ B := by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hadj.symm
        rw [hB_char] at hmemB; simp at hmemB; omega
      · -- 1 <= a <= m - 2 and m <= b <= 2m - 3: build (2m - 1)-cycle!
        have hA_a : G.Adj (p0 ⟨0, by omega⟩) (p0 ⟨a.1 + 1, by omega⟩) :=
          (Finset.mem_filter.mp ((hA_char ⟨a.1, by omega⟩).mpr (by dsimp; omega))).2
        have hB_b : G.Adj (p0 ⟨2 * m - 2, by omega⟩) (p0 ⟨b.1 - 1, by omega⟩) :=
          (Finset.mem_filter.mp ((hB_char ⟨b.1 - 1, by omega⟩).mpr (by dsimp; omega))).2
        let σ : Fin (2 * m - 1) → Fin (2 * m - 1) := fun i =>
          if h1 : i.1 ≤ a.1 then ⟨a.1 - i.1, by omega⟩
          else if h2 : i.1 < b.1 then i
          else ⟨2 * m - 2 + b.1 - i.1, by omega⟩
        have hσ_inj : Function.Injective σ := by
          intro x y hxy
          dsimp [σ] at hxy
          split_ifs at hxy with hx1 hy1 hx2 hy2 hy3 hx3 hy4 hy5
          · have := congrArg Fin.val hxy; (try dsimp at this); exact Fin.ext (by omega)
          · have := congrArg Fin.val hxy; (try dsimp at this); omega
          · have := congrArg Fin.val hxy; (try dsimp at this); omega
          · have := congrArg Fin.val hxy; (try dsimp at this); omega
          · exact hxy
          · have := congrArg Fin.val hxy; (try dsimp at this); omega
          · have := congrArg Fin.val hxy; (try dsimp at this); omega
          · have := congrArg Fin.val hxy; (try dsimp at this); omega
          · have := congrArg Fin.val hxy; (try dsimp at this); exact Fin.ext (by omega)
        let q : Fin (2 * m - 1) ↪ Fin n := ⟨fun i => p0 (σ i), p0.injective.comp hσ_inj⟩
        refine hno_ham ⟨q, by omega, ⟨fun i => hp0.1 _, fun i hi => ?_⟩, ?_⟩
        · simp only [q, σ, emb_mk_apply]
          by_cases h1 : i < a.1
          · simp only [show i ≤ a.1 by omega, ↓reduceDIte, show i + 1 ≤ a.1 by omega]
            have hstep := hp0.2 (a.1 - (i + 1)) (by omega)
            have hf1 : (⟨a.1 - i, by omega⟩ : Fin (2 * m - 1)) = ⟨a.1 - (i + 1) + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hf1]; exact hstep.symm
          · by_cases h2 : i = a.1
            · subst h2
              simp only [le_refl, ↓reduceDIte, show ¬ a.1 + 1 ≤ a.1 by omega,
                show a.1 + 1 < b.1 by omega]
              have hf1 : (⟨a.1 - a.1, by omega⟩ : Fin (2 * m - 1)) = ⟨0, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hf1]; exact hA_a
            · by_cases h3 : i + 1 < b.1
              · simp only [show ¬ i ≤ a.1 by omega, ↓reduceDIte, show i < b.1 by omega,
                  show ¬ i + 1 ≤ a.1 by omega, h3]
                exact hp0.2 i hi
              · by_cases h4 : i = b.1 - 1
                · simp only [show ¬ i ≤ a.1 by omega, ↓reduceDIte, show i < b.1 by omega,
                    show ¬ i + 1 ≤ a.1 by omega, show ¬ i + 1 < b.1 by omega]
                  have hf1 : (⟨i, by omega⟩ : Fin (2 * m - 1)) = ⟨b.1 - 1, by omega⟩ :=
                    Fin.ext h4
                  have hf2 : (⟨2 * m - 2 + b.1 - (i + 1), by omega⟩ : Fin (2 * m - 1)) =
                      ⟨2 * m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hf1, hf2]; exact hB_b.symm
                · simp only [show ¬ i ≤ a.1 by omega, ↓reduceDIte, show ¬ i < b.1 by omega,
                    show ¬ i + 1 ≤ a.1 by omega, show ¬ i + 1 < b.1 by omega]
                  have hstep := hp0.2 (2 * m - 2 + b.1 - (i + 1)) (by omega)
                  have hf1 : (⟨2 * m - 2 + b.1 - i, by omega⟩ : Fin (2 * m - 1)) =
                      ⟨2 * m - 2 + b.1 - (i + 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hf1]; exact hstep.symm
        · simp only [q, σ, emb_mk_apply]
          simp only [show ¬ 2 * m - 1 - 1 ≤ a.1 by omega, ↓reduceDIte,
            show ¬ 2 * m - 1 - 1 < b.1 by omega, Nat.zero_le]
          have hf1 : (⟨2 * m - 2 + b.1 - (2 * m - 1 - 1), by omega⟩ : Fin (2 * m - 1)) = b :=
            Fin.ext (by dsimp; omega)
          have hf2 : (⟨a.1 - 0, by omega⟩ : Fin (2 * m - 1)) = a := Fin.ext (by simp)
          rw [hf1, hf2]; exact hadj.symm
  -- Step 6: Every edge of S lies in L_clq = {p0 0..m-1} or R_clq = {p0 m-1..2m-2}
  let L_clq : Finset (Fin n) :=
    (Finset.univ.filter (fun i : Fin (2 * m - 1) => i.1 ≤ m - 1)).image p0
  let R_clq : Finset (Fin n) :=
    (Finset.univ.filter (fun i : Fin (2 * m - 1) => m - 1 ≤ i.1)).image p0
  have hL_card : L_clq.card = m := by
    rw [Finset.card_image_of_injective _ p0.injective]
    let f : Fin m → Fin (2 * m - 1) := fun k => ⟨k.1, by omega⟩
    have himg : Finset.univ.image f = Finset.univ.filter (fun i : Fin (2 * m - 1) => i.1 ≤ m - 1) := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
      exact ⟨fun ⟨k, hk⟩ => by have := congrArg Fin.val hk; simp at this; omega,
        fun h => ⟨⟨i.1, by omega⟩, Fin.ext rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective]
    · simp
    · intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; simp [f] at this; omega)
  have hR_card : R_clq.card = m := by
    rw [Finset.card_image_of_injective _ p0.injective]
    let f : Fin m → Fin (2 * m - 1) := fun k => ⟨m - 1 + k.1, by omega⟩
    have himg : Finset.univ.image f = Finset.univ.filter (fun i : Fin (2 * m - 1) => m - 1 ≤ i.1) := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
      exact ⟨fun ⟨k, hk⟩ => by have := congrArg Fin.val hk; simp at this; omega,
        fun h => ⟨⟨i.1 - (m - 1), by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
    rw [← himg, Finset.card_image_of_injective]
    · simp
    · intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; simp [f] at this; omega)
  have hsub_edges : edgesIn G S ⊆ edgesIn G L_clq ∪ edgesIn G R_clq := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have ⟨huv, hall⟩ := Finset.mem_filter.mp he
      rw [SimpleGraph.mem_edgeFinset] at huv
      obtain ⟨a, rfl⟩ := hp_surj u (hall u (by simp))
      obtain ⟨b, rfl⟩ := hp_surj v (hall v (by simp))
      rw [Finset.mem_union]
      by_cases ha : a.1 ≤ m - 1
      · by_cases hb : b.1 ≤ m - 1
        · left
          refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv, fun w hw => ?_⟩
          rw [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
          · exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
        · by_cases ha_eq : a.1 = m - 1
          · right
            refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv, fun w hw => ?_⟩
            rw [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
            · exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
          · exact absurd huv (hno_cross a b (by omega) (by omega))
      · by_cases hb : b.1 ≤ m - 2
        · exact absurd huv.symm (hno_cross b a hb (by omega))
        · right
          refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv, fun w hw => ?_⟩
          rw [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
          · exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
  have hle : (edgesIn G S).card ≤ m * (m - 1) := by
    have h1 := Finset.card_le_card hsub_edges
    have h2 := Finset.card_union_le (edgesIn G L_clq) (edgesIn G R_clq)
    have h3 := edgesIn_card_le_choose_two G L_clq
    have h4 := edgesIn_card_le_choose_two G R_clq
    rw [hL_card] at h3
    rw [hR_card] at h4
    have hch : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
    omega
  omega

/-! ## Section 7: Universal Cycle-Kill Corollary -/

lemma hasRainbow_of_cycle_with_two_outside {n k t M : ℕ} (ht : 1 ≤ t)
    (c : Coloring n) (hM : 4 * k + 2 * (t - 1) ≤ M) (hMn : M + 2 ≤ n)
    (p : Fin M ↪ Fin n) (hp : IsCycle (repGraph c) Finset.univ p) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  set outside := Finset.univ \ Finset.univ.image p
  have hout_card : 2 ≤ outside.card := by
    have himg : Finset.univ.image p ⊆ Finset.univ := Finset.subset_univ _
    have hs := Finset.card_sdiff_add_card_eq_card himg
    rw [Finset.card_image_of_injective _ p.injective, Finset.card_fin, Finset.card_fin] at hs
    show 2 ≤ (Finset.univ \ Finset.univ.image p).card
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < outside.card)
  have hu_out : ∀ i, p i ≠ u := fun i h =>
    (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
  have hv_out : ∀ i, p i ≠ v := fun i h =>
    (Finset.mem_sdiff.mp hv).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
  have hM3 : 3 ≤ M := hp.1
  let r : ℕ :=
    if h : ∃ i0 : Fin M, c s(p i0, p ⟨(i0.1 + 1) % M, Nat.mod_lt _ (by omega)⟩) = c s(u, v) then
      (h.choose.1 + 1) % M
    else 0
  have hrot := hp.rotate r
  set q : Fin M ↪ Fin n := rotEmbed (by omega) p r
  have hq_avoid : ∀ i : ℕ, (hi : i + 1 < M) →
      c s(q ⟨i, by omega⟩, q ⟨i + 1, hi⟩) ≠ c s(u, v) := by
    intro i hi hcol
    have hex : ∃ i0 : Fin M, c s(p i0, p ⟨(i0.1 + 1) % M, Nat.mod_lt _ (by omega)⟩) = c s(u, v) := by
      refine ⟨⟨(i + r) % M, Nat.mod_lt _ (by omega)⟩, ?_⟩
      have hstep : ((i + r) % M + 1) % M = (i + 1 + r) % M := by
        rw [Nat.add_mod ((i + r) % M) 1, Nat.mod_mod, ← Nat.add_mod, Nat.add_right_comm]
      simpa [q, rotEmbed_apply, hstep] using hcol
    have hr_eq : r = (hex.choose.1 + 1) % M := dif_pos hex
    set i0 := hex.choose
    have hi0_col : c s(p i0, p ⟨(i0.1 + 1) % M, Nat.mod_lt _ (by omega)⟩) = c s(u, v) :=
      hex.choose_spec
    have he1 : s(q ⟨i, by omega⟩, q ⟨i + 1, hi⟩) ∈ (repGraph c).edgeSet := hrot.2.1.2 i hi
    have he2 : s(p i0, p ⟨(i0.1 + 1) % M, Nat.mod_lt _ (by omega)⟩) ∈ (repGraph c).edgeSet :=
      hp.adj_mod i0.1 i0.isLt
    have hsym := repGraph_rainbow c he1 he2 (hcol.trans hi0_col.symm)
    have hlast_idx : (M - 1 + r) % M = i0.1 := by
      rw [hr_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : M - 1 + (i0.1 + 1) = i0.1 + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
    have hzero_idx : (0 + r) % M = (i0.1 + 1) % M := by
      rw [hr_eq, Nat.zero_add, Nat.mod_mod]
    have hwrap_eq : s(q ⟨M - 1, by omega⟩, q ⟨0, by omega⟩) =
        s(p i0, p ⟨(i0.1 + 1) % M, Nat.mod_lt _ (by omega)⟩) := by
      simp only [q, rotEmbed_apply]
      congr 1 <;> (congr 1; apply Fin.ext; dsimp only; first | exact hlast_idx | exact hzero_idx)
    rw [← hwrap_eq, Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1v := congrArg Fin.val (q.injective h1); dsimp at h1v; omega
    · have h1v := congrArg Fin.val (q.injective h1); dsimp at h1v
      have h2v := congrArg Fin.val (q.injective h2); dsimp at h2v; omega
  have htake := hrot.2.1.take hM
  let q' : Fin (4 * k + 2 * (t - 1)) ↪ Fin n :=
    ⟨fun i => q ⟨i.1, by omega⟩, fun a b hab =>
      Fin.ext (by have := congrArg Fin.val (q.injective hab); dsimp at this; exact this)⟩
  exact hasRainbow_of_path_plus_edge ht c huv q' htake.2
    (fun x => hu_out _) (fun x => hv_out _)
    (fun i hi => hq_avoid i (by omega))

theorem universal_cycle_kill {n k t M : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hm4 : 4 ≤ 2 * k + t)
    (hn : 2 * (2 * k + t) ≤ n) (c : Coloring n) (hcol : L n (2 * k + t) < usedColors c)
    (hM : 2 * (2 * k + t) - 2 ≤ M) (p : Fin M ↪ Fin n) (hp : IsCycle (repGraph c) Finset.univ p) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  set m := 2 * k + t with hm_def
  by_cases hbig : 2 * m ≤ M
  · exact hasRainbow_of_isPath c (by omega) p hp.2.1
  · by_cases hout2 : M + 2 ≤ n
    · exact hasRainbow_of_cycle_with_two_outside ht c (by omega) hout2 p hp
    · -- Remaining case: M = 2 * m - 1 and n = 2 * m
      have hMeq : M = 2 * m - 1 := by omega
      have hneq : n = 2 * m := by omega
      let Vp : Finset (Fin n) := Finset.univ.image p
      have hVp_card : Vp.card = 2 * m - 1 := by
        rw [Finset.card_image_of_injective _ p.injective, Finset.card_fin, hMeq]
      have hout_card : (Finset.univ \ Vp).card = 1 := by
        have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Vp)
        rw [Finset.card_fin, hVp_card] at hs; omega
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hout_card
      have hu_mem : u ∈ Finset.univ \ Vp := hu_eq ▸ Finset.mem_singleton_self u
      have hu_out : ∀ i, p i ≠ u := fun i h =>
        (Finset.mem_sdiff.mp hu_mem).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
      by_cases hnbr : ∃ i0 : Fin M, (repGraph c).Adj (p i0) u
      · obtain ⟨i0, hi0⟩ := hnbr
        obtain ⟨p', hp'⟩ := cycle_extend_if_outside_nbr hp (Finset.mem_univ u) hu_out hi0
        exact hasRainbow_of_isPath c (by omega) p' hp'
      · push Not at hnbr
        -- u has no neighbors in Vp, so ALL edges of repGraph c lie in Vp!
        have hall_in : (repGraph c).edgeFinset = edgesIn (repGraph c) Vp := by
          ext e
          induction e using Sym2.ind with
          | _ x y =>
            simp only [edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
              iff_self_and]
            intro hxy w hw
            rw [Sym2.mem_iff] at hw
            by_contra hwVp
            have hw_eq : w = u := by
              have hmem : w ∈ Finset.univ \ Vp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwVp⟩
              rw [hu_eq, Finset.mem_singleton] at hmem; exact hmem
            rcases hw with rfl | rfl
            · rw [hw_eq] at hxy
              by_cases hyVp : y ∈ Vp
              · obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hyVp
                exact hnbr i0 hxy.symm
              · have hy_eq : y = u := by
                  have hmem : y ∈ Finset.univ \ Vp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyVp⟩
                  rw [hu_eq, Finset.mem_singleton] at hmem; exact hmem
                rw [hy_eq] at hxy; exact (repGraph c).loopless.irrefl u hxy
            · rw [hw_eq] at hxy
              by_cases hxVp : x ∈ Vp
              · obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hxVp
                exact hnbr i0 hxy
              · have hx_eq : x = u := by
                  have hmem : x ∈ Finset.univ \ Vp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxVp⟩
                  rw [hu_eq, Finset.mem_singleton] at hmem; exact hmem
                rw [hx_eq] at hxy; exact (repGraph c).loopless.irrefl u hxy
        have hedges_gt : m * (m - 1) < (edgesIn (repGraph c) Vp).card := by
          rw [← hall_in, repGraph_edgeFinset_card]
          have hstar := L_star_le n m
          have hch : 2 * (m - 2).choose 2 = (m - 2) * (m - 3) := by
            rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (m - 2)).two_dvd]
            have hsub : m - 2 - 1 = m - 3 := by omega
            rw [hsub]
          have hgt : m * (m - 1) ≤ (m - 2).choose 2 + (m - 2) * (n - m + 2) + 1 := by
            zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 3 ≤ m by omega,
              show m ≤ n by omega] at hch ⊢
            nlinarith
          omega
        -- By Bondy on Vp, repGraph c has a (2*m - 2)-cycle inside Vp!
        have hex_pred : ∃ q : Fin (Vp.card - 1) ↪ Fin n, IsCycle (repGraph c) Vp q := by
          by_contra hno
          have hMeq' : Vp.card = M := by omega
          let eCast : Fin Vp.card ≃ Fin M := (Fin.castOrderIso hMeq').toEquiv
          let p' : Fin Vp.card ↪ Fin n := eCast.toEmbedding.trans p
          have hp'_Vp : IsCycle (repGraph c) Vp p' := by
            refine ⟨by omega, ⟨fun i => Finset.mem_image.mpr ⟨eCast i, Finset.mem_univ _, rfl⟩,
              fun i hi => ?_⟩, ?_⟩
            · simpa [p', eCast] using hp.2.1.2 i (by omega)
            · simpa [p', eCast, hMeq'] using hp.2.2
          have hb := bondy_cycle_pred (by omega) p' hp'_Vp hno
          rw [hVp_card] at hb
          have hsq : (2 * m - 1) * (2 * m - 1) = 4 * (m * (m - 1)) + 1 := by
            zify [show 1 ≤ m by omega, show 1 ≤ 2 * m by omega]; ring
          rw [hsq] at hb
          omega
        obtain ⟨q, hq⟩ := hex_pred
        have hq_univ : IsCycle (repGraph c) Finset.univ q :=
          ⟨hq.1, ⟨fun _ => Finset.mem_univ _, hq.2.1.2⟩, hq.2.2⟩
        exact hasRainbow_of_cycle_with_two_outside ht c (by omega) (by omega) q hq_univ

end OMA.P2512

end CoreTools


section StarRegime

open scoped Classical
open OMA.S_arxiv_2512_10676 OMA.P2512

namespace OMA.P2512.StarRegime

/-! ## Section 1: Small Graph, Component, and Path/Cycle Helpers -/

private lemma isPath_mono {n L : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    {p : Fin L ↪ Fin n} (hp : IsPath G S p) (hST : S ⊆ T) : IsPath G T p :=
  ⟨fun i => hST (hp.1 i), hp.2⟩

private lemma isCycle_mono {n L : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    {p : Fin L ↪ Fin n} (hp : IsCycle G S p) (hST : S ⊆ T) : IsCycle G T p :=
  ⟨hp.1, isPath_mono hp.2.1 hST, hp.2.2⟩

private lemma component_split_deg_left {n : ℕ} (G : SimpleGraph (Fin n)) {S A : Finset (Fin n)}
    (hAS : A ⊆ S) (hno : ∀ a ∈ A, ∀ b ∈ S \ A, ¬ G.Adj a b) {a : Fin n} (ha : a ∈ A) :
    degIn G A a = degIn G S a := by
  unfold degIn
  congr 1
  ext w
  simp only [mem_nbrsIn]
  constructor
  · exact fun ⟨hwA, hadj⟩ => ⟨hAS hwA, hadj⟩
  · intro ⟨hwS, hadj⟩
    refine ⟨?_, hadj⟩
    by_contra hwA
    exact hno a ha w (Finset.mem_sdiff.mpr ⟨hwS, hwA⟩) hadj

private lemma component_split_deg_right {n : ℕ} (G : SimpleGraph (Fin n)) {S A : Finset (Fin n)}
    (hno : ∀ a ∈ A, ∀ b ∈ S \ A, ¬ G.Adj a b) {b : Fin n} (hb : b ∈ S \ A) :
    degIn G (S \ A) b = degIn G S b := by
  unfold degIn
  congr 1
  ext w
  simp only [mem_nbrsIn]
  constructor
  · exact fun ⟨hwB, hadj⟩ => ⟨(Finset.mem_sdiff.mp hwB).1, hadj⟩
  · intro ⟨hwS, hadj⟩
    refine ⟨Finset.mem_sdiff.mpr ⟨hwS, fun hwA => ?_⟩, hadj⟩
    exact hno w hwA b hb hadj.symm

private lemma component_split_edges {n : ℕ} (G : SimpleGraph (Fin n)) {S A : Finset (Fin n)}
    (hAS : A ⊆ S) (hno : ∀ a ∈ A, ∀ b ∈ S \ A, ¬ G.Adj a b) :
    (edgesIn G S).card = (edgesIn G A).card + (edgesIn G (S \ A)).card := by
  have hunion : A ∪ (S \ A) = S := Finset.union_sdiff_of_subset hAS
  have hdisj : Disjoint A (S \ A) := Finset.disjoint_sdiff
  have hsplit := edgesIn_union_disjoint G hdisj
  rw [hunion] at hsplit
  have hbet : edgesBetween G A (S \ A) = ∅ := by
    ext e
    simp only [edgesBetween, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      Finset.notMem_empty, iff_false, not_and]
    rintro he ⟨a, ha, b, hb, rfl⟩
    exact hno a ha b hb he
  rw [hbet, Finset.card_empty, add_zero] at hsplit
  exact hsplit

private lemma mem_edgesIn_iff {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (e : Sym2 (Fin n)) : e ∈ edgesIn G S ↔ e ∈ G.edgeSet ∧ ∀ u ∈ e, u ∈ S := by
  simp [edgesIn, SimpleGraph.mem_edgeFinset]

private lemma card_le_choose_two_sub_missing {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (M : Finset (Sym2 (Fin n)))
    (hMndiag : ∀ e ∈ M, ¬ e.IsDiag ∧ ∀ u ∈ e, u ∈ S)
    (hMdisj : Disjoint M (edgesIn G S)) :
    (edgesIn G S).card + M.card ≤ S.card.choose 2 := by
  let G' : SimpleGraph (Fin n) := G ⊔ SimpleGraph.fromEdgeSet (M : Set (Sym2 (Fin n)))
  have hMsub : M ⊆ edgesIn G' S := by
    intro e he
    obtain ⟨hnd, hall⟩ := hMndiag e he
    rw [mem_edgesIn_iff]
    refine ⟨?_, hall⟩
    induction e using Sym2.ind with
    | _ u v =>
      change G'.Adj u v
      simp only [G', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
      exact Or.inr ⟨he, Sym2.mk_isDiag_iff.not.mp hnd⟩
  have hGsub : edgesIn G S ⊆ edgesIn G' S := by
    intro e he
    rw [mem_edgesIn_iff] at he ⊢
    refine ⟨?_, he.2⟩
    induction e using Sym2.ind with
    | _ u v =>
      change G'.Adj u v
      simp only [G', SimpleGraph.sup_adj]
      exact Or.inl he.1
  have hunion : M ∪ edgesIn G S ⊆ edgesIn G' S :=
    Finset.union_subset hMsub hGsub
  have hcard := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hMdisj] at hcard
  have htop := edgesIn_card_le_choose_two G' S
  omega

private def takeEmb {n L M : ℕ} (p : Fin L ↪ Fin n) (hML : M ≤ L) : Fin M ↪ Fin n :=
  ⟨fun i => p ⟨i.1, by omega⟩, fun a b h =>
    Fin.ext (by have := congrArg Fin.val (p.injective h); dsimp at this; exact this)⟩

private lemma isPath_takeEmb {n L M : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {p : Fin L ↪ Fin n} (hp : IsPath G S p) (hML : M ≤ L) :
    IsPath G S (takeEmb p hML) :=
  ⟨fun i => hp.1 _, fun i hi => hp.2 i (by omega)⟩

private lemma connected_min_deg_path {n d : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    (hd : 2 ≤ d) (hCne : C.Nonempty) (hconn : IsConnectedOn G C)
    (hdeg : ∀ v ∈ C, d ≤ degIn G C v) :
    d + 1 ≤ C.card ∧ ∃ p : Fin (min C.card (2 * d + 1)) ↪ Fin n, IsPath G C p := by
  obtain ⟨v0, hv0⟩ := hCne
  have hCcard : d + 1 ≤ C.card := by
    have h1 := hdeg v0 hv0
    have h2 := degIn_le_card_sub_one G hv0
    omega
  refine ⟨hCcard, ?_⟩
  by_cases hbig : 2 * d + 1 ≤ C.card
  · obtain ⟨L, p, hLge, hp, _⟩ := dirac_longest_path (by omega) hconn hdeg hbig
    exact ⟨_, hp.take (by omega)⟩
  · have hC3 : 3 ≤ C.card := by omega
    have hore : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ G.Adj u v → degIn G C u + degIn G C v ≥ C.card := by
      intro u hu v hv _ _
      have h1 := hdeg u hu
      have h2 := hdeg v hv
      omega
    obtain ⟨p, hp⟩ := dirac_cycle hC3 hore
    exact ⟨_, hp.2.1.take (by omega)⟩

private lemma mkP2 {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (a b : Fin n) (ha : a ∈ S) (hb : b ∈ S) (e1 : G.Adj a b) :
    ∃ p : Fin 2 ↪ Fin n, IsPath G S p ∧ (∀ i, p i = a ∨ p i = b) := by
  have hab : a ≠ b := G.ne_of_adj e1
  let f : Fin 2 → Fin n := fun i => match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
  have hf : Function.Injective f := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [f]
  refine ⟨⟨f, hf⟩, ⟨fun i => ?_, fun i hi => ?_⟩, fun i => ?_⟩
  · fin_cases i <;> simp [f, ha, hb]
  · have : i < 1 := by omega
    interval_cases i
    exact e1
  · fin_cases i <;> simp [f]

private lemma mkP4 {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (a b c d : Fin n) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) :
    ∃ p : Fin 4 ↪ Fin n, IsPath G S p ∧ (∀ i, p i = a ∨ p i = b ∨ p i = c ∨ p i = d) := by
  let f : Fin 4 → Fin n := fun i => match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
    | ⟨3, _⟩ => d
  have hf : Function.Injective f := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [f]
  refine ⟨⟨f, hf⟩, ⟨fun i => ?_, fun i hi => ?_⟩, fun i => ?_⟩
  · fin_cases i <;> simp [f, ha, hb, hc, hd]
  · have : i < 3 := by omega
    interval_cases i
    · exact e1
    · exact e2
    · exact e3
  · fin_cases i <;> simp [f]

private lemma mkP5 {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (v0 v1 v2 v3 v4 : Fin n)
    (h0 : v0 ∈ S) (h1 : v1 ∈ S) (h2 : v2 ∈ S) (h3 : v3 ∈ S) (h4 : v4 ∈ S)
    (d01 : v0 ≠ v1) (d02 : v0 ≠ v2) (d03 : v0 ≠ v3) (d04 : v0 ≠ v4)
    (d12 : v1 ≠ v2) (d13 : v1 ≠ v3) (d14 : v1 ≠ v4)
    (d23 : v2 ≠ v3) (d24 : v2 ≠ v4) (d34 : v3 ≠ v4)
    (e0 : G.Adj v0 v1) (e1 : G.Adj v1 v2) (e2 : G.Adj v2 v3) (e3 : G.Adj v3 v4) :
    ∃ p : Fin 5 ↪ Fin n, IsPath G S p := by
  let f : Fin 5 → Fin n := fun i => match i with
    | ⟨0, _⟩ => v0
    | ⟨1, _⟩ => v1
    | ⟨2, _⟩ => v2
    | ⟨3, _⟩ => v3
    | ⟨4, _⟩ => v4
  have hf : Function.Injective f := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [f]
  refine ⟨⟨f, hf⟩, fun i => ?_, fun i hi => ?_⟩
  · fin_cases i <;> simp [f, h0, h1, h2, h3, h4]
  · have : i < 4 := by omega
    interval_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3

private lemma mkP6 {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (v0 v1 v2 v3 v4 v5 : Fin n)
    (h0 : v0 ∈ S) (h1 : v1 ∈ S) (h2 : v2 ∈ S) (h3 : v3 ∈ S) (h4 : v4 ∈ S) (h5 : v5 ∈ S)
    (d01 : v0 ≠ v1) (d02 : v0 ≠ v2) (d03 : v0 ≠ v3) (d04 : v0 ≠ v4) (d05 : v0 ≠ v5)
    (d12 : v1 ≠ v2) (d13 : v1 ≠ v3) (d14 : v1 ≠ v4) (d15 : v1 ≠ v5)
    (d23 : v2 ≠ v3) (d24 : v2 ≠ v4) (d25 : v2 ≠ v5)
    (d34 : v3 ≠ v4) (d35 : v3 ≠ v5) (d45 : v4 ≠ v5)
    (e0 : G.Adj v0 v1) (e1 : G.Adj v1 v2) (e2 : G.Adj v2 v3) (e3 : G.Adj v3 v4) (e4 : G.Adj v4 v5) :
    ∃ p : Fin 6 ↪ Fin n, IsPath G S p := by
  let f : Fin 6 → Fin n := fun i => match i with
    | ⟨0, _⟩ => v0
    | ⟨1, _⟩ => v1
    | ⟨2, _⟩ => v2
    | ⟨3, _⟩ => v3
    | ⟨4, _⟩ => v4
    | ⟨5, _⟩ => v5
  have hf : Function.Injective f := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [f]
  refine ⟨⟨f, hf⟩, fun i => ?_, fun i hi => ?_⟩
  · fin_cases i <;> simp [f, h0, h1, h2, h3, h4, h5]
  · have : i < 5 := by omega
    interval_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4

private lemma mkC4 {n : ℕ} {G : SimpleGraph (Fin n)}
    (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d a) :
    ∃ q : Fin 4 ↪ Fin n, IsCycle G Finset.univ q := by
  let f : Fin 4 → Fin n := fun i => match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
    | ⟨3, _⟩ => d
  have hf : Function.Injective f := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [f]
  refine ⟨⟨f, hf⟩, by omega, ⟨fun _ => Finset.mem_univ _, fun i hi => ?_⟩, e4⟩
  have : i < 3 := by omega
  interval_cases i
  · exact e1
  · exact e2
  · exact e3

private lemma edges_le_card_of_no_P4 {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hno : ¬ ∃ p : Fin 4 ↪ Fin n, IsPath G S p) :
    (edgesIn G S).card ≤ S.card := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hSne : S.Nonempty
    · obtain ⟨A, hAS, hAne, hAconn, hAno⟩ := exists_connected_component G hSne
      by_cases hBne : (S \ A).Nonempty
      · have hsum := Finset.card_sdiff_add_card_eq_card hAS
        have hApos := Finset.card_pos.mpr hAne
        have hBpos := Finset.card_pos.mpr hBne
        have hnoA : ¬ ∃ p : Fin 4 ↪ Fin n, IsPath G A p :=
          fun ⟨p, hp⟩ => hno ⟨p, isPath_mono hp hAS⟩
        have hnoB : ¬ ∃ p : Fin 4 ↪ Fin n, IsPath G (S \ A) p :=
          fun ⟨p, hp⟩ => hno ⟨p, isPath_mono hp Finset.sdiff_subset⟩
        have h1 := ih A.card (by omega) A hnoA rfl
        have h2 := ih (S \ A).card (by omega) (S \ A) hnoB rfl
        rw [component_split_edges G hAS hAno]
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hBne
        have hAS_eq : A = S := Finset.Subset.antisymm hAS (Finset.sdiff_eq_empty_iff_subset.mp hBne)
        have hSconn : IsConnectedOn G S := hAS_eq ▸ hAconn
        obtain ⟨L, p, hL1, hp, hmax⟩ := exists_longest_path G hSne
        have hLle3 : L ≤ 3 := by
          by_contra hgt
          push Not at hgt
          exact hno ⟨_, hp.take (by omega)⟩
        have hLcases : L = 1 ∨ L = 2 ∨ L = 3 := by omega
        rcases hLcases with rfl | rfl | rfl
        · -- L = 1: no edges in S
          have hemp : edgesIn G S = ∅ := by
            ext e
            induction e using Sym2.ind with
            | _ u v =>
              simp only [edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
                Finset.notMem_empty, iff_false, not_and]
              intro huv hall
              obtain ⟨q, hq, _⟩ := mkP2 u v (hall u (by simp)) (hall v (by simp)) huv
              exact hmax 2 (by omega) ⟨q, hq⟩
          rw [hemp, Finset.card_empty]
          exact Nat.zero_le _
        · -- L = 2: S = {p 0, p 1}
          have hVp_sub : Finset.univ.image p ⊆ S := by
            intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hp.1 i
          have hS_eq : S \ Finset.univ.image p = ∅ := by
            by_contra hne
            have hdiffne : (S \ Finset.univ.image p).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
            have hVne : (Finset.univ.image p).Nonempty := ⟨p 0, by simp⟩
            obtain ⟨a, ha, b, hb, hab⟩ := hSconn _ hVp_sub hVne hdiffne
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
            have hbS := (Finset.mem_sdiff.mp hb).1
            have hbout : ∀ j : Fin 2, p j ≠ b := fun j h =>
              (Finset.mem_sdiff.mp hb).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
            have ⟨hend0, hend1⟩ := longest_path_end_nbrs (by omega) hp hmax
            fin_cases i
            · obtain ⟨j, hj⟩ := hend0 b hbS hab; exact hbout j hj
            · obtain ⟨j, hj⟩ := hend1 b hbS hab; exact hbout j hj
          have hScard_le : S.card ≤ 2 := by
            have hsub := Finset.sdiff_eq_empty_iff_subset.mp hS_eq
            calc S.card ≤ (Finset.univ.image p).card := Finset.card_le_card hsub
              _ = 2 := by rw [Finset.card_image_of_injective _ p.injective, Finset.card_fin]
          have hScard_ge : 2 ≤ S.card := path_length_le_card hp
          have hScard_eq : S.card = 2 := by omega
          have hch := edgesIn_card_le_choose_two G S
          rw [hScard_eq] at hch
          have hch2 : (2 : ℕ).choose 2 = 1 := by decide
          omega
        · -- L = 3: p 0 - p 1 - p 2
          have e01 : G.Adj (p 0) (p 1) := hp.2 0 (by omega)
          have e12 : G.Adj (p 1) (p 2) := hp.2 1 (by omega)
          by_cases e02 : G.Adj (p 0) (p 2)
          · -- Triangle on V(p): must equal S
            have hcyc : IsCycle G S p := ⟨by omega, hp, e02.symm⟩
            have hVp_sub : Finset.univ.image p ⊆ S := by
              intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hp.1 i
            have hS_eq : S \ Finset.univ.image p = ∅ := by
              by_contra hne
              have hdiffne : (S \ Finset.univ.image p).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
              have hVne : (Finset.univ.image p).Nonempty := ⟨p 0, by simp⟩
              obtain ⟨a, ha, b, hb, hab⟩ := hSconn _ hVp_sub hVne hdiffne
              obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp ha
              have hbS := (Finset.mem_sdiff.mp hb).1
              have hbout : ∀ j : Fin 3, p j ≠ b := fun j h =>
                (Finset.mem_sdiff.mp hb).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
              exact hno (cycle_extend_if_outside_nbr hcyc hbS hbout hab)
            have hScard_le : S.card ≤ 3 := by
              have hsub := Finset.sdiff_eq_empty_iff_subset.mp hS_eq
              calc S.card ≤ (Finset.univ.image p).card := Finset.card_le_card hsub
                _ = 3 := by rw [Finset.card_image_of_injective _ p.injective, Finset.card_fin]
            have hScard_ge : 3 ≤ S.card := path_length_le_card hp
            have hScard_eq : S.card = 3 := by omega
            have hch := edgesIn_card_le_choose_two G S
            rw [hScard_eq] at hch
            have hch3 : (3 : ℕ).choose 2 = 3 := by decide
            omega
          · -- Star centered at p 1: no neighbor of p 1 has a neighbor in S.erase (p 1)
            set c0 := p 0
            set c1 := p 1
            set c2 := p 2
            have d01 : c0 ≠ c1 := p.injective.ne (by decide)
            have d02 : c0 ≠ c2 := p.injective.ne (by decide)
            have d12 : c1 ≠ c2 := p.injective.ne (by decide)
            have hno_nbr_edge : ∀ w ∈ nbrsIn G S c1, ∀ z ∈ S.erase c1, ¬ G.Adj w z := by
              intro w hw z hz hadj
              have ⟨hwS, hc1w⟩ := mem_nbrsIn.mp hw
              have ⟨hzc1, hzS⟩ := Finset.mem_erase.mp hz
              have hwc1 : w ≠ c1 := (G.ne_of_adj hc1w).symm
              have hwz : w ≠ z := G.ne_of_adj hadj
              by_cases hw0 : w = c0
              · subst hw0
                have hz2 : z ≠ c2 := fun h => e02 (h ▸ hadj)
                obtain ⟨q, hq, _⟩ := mkP4 z c0 c1 c2 hzS (hp.1 0) (hp.1 1) (hp.1 2)
                  hwz.symm hzc1 hz2 d01 d02 d12 hadj.symm e01 e12
                exact hno ⟨q, hq⟩
              · by_cases hw2 : w = c2
                · subst hw2
                  have hz0 : z ≠ c0 := fun h => e02 (h ▸ hadj.symm)
                  obtain ⟨q, hq, _⟩ := mkP4 c0 c1 c2 z (hp.1 0) (hp.1 1) (hp.1 2) hzS
                    d01 d02 hz0.symm d12 hzc1.symm hwz e01 e12 hadj
                  exact hno ⟨q, hq⟩
                · by_cases hz0 : z = c0
                  · subst hz0
                    obtain ⟨q, hq, _⟩ := mkP4 w c0 c1 c2 hwS (hp.1 0) (hp.1 1) (hp.1 2)
                      hw0 hwc1 hw2 d01 d02 d12 hadj e01 e12
                    exact hno ⟨q, hq⟩
                  · by_cases hz2 : z = c2
                    · subst hz2
                      obtain ⟨q, hq, _⟩ := mkP4 c0 c1 c2 w (hp.1 0) (hp.1 1) (hp.1 2) hwS
                        d01 d02 (Ne.symm hw0) d12 (Ne.symm hwc1) (Ne.symm hw2) e01 e12 hadj.symm
                      exact hno ⟨q, hq⟩
                    · obtain ⟨q, hq, _⟩ := mkP4 c0 c1 w z (hp.1 0) (hp.1 1) hwS hzS
                        d01 (Ne.symm hw0) (Ne.symm hz0) (Ne.symm hwc1) (Ne.symm hzc1) hwz
                        e01 hc1w hadj
                      exact hno ⟨q, hq⟩
            let U := insert c1 (nbrsIn G S c1)
            have hUS : U ⊆ S := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hmem
              · exact hp.1 1
              · exact (mem_nbrsIn.mp hmem).1
            have hSU_empty : S \ U = ∅ := by
              by_contra hne
              have hdiffne : (S \ U).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
              have hUne : U.Nonempty := ⟨c1, Finset.mem_insert_self _ _⟩
              obtain ⟨a, ha, b, hb, hab⟩ := hSconn U hUS hUne hdiffne
              have hbS := (Finset.mem_sdiff.mp hb).1
              have hbU := (Finset.mem_sdiff.mp hb).2
              have hbc1 : b ≠ c1 := fun h => hbU (h ▸ Finset.mem_insert_self _ _)
              rcases Finset.mem_insert.mp ha with rfl | haN
              · exact hbU (Finset.mem_insert_of_mem (mem_nbrsIn.mpr ⟨hbS, hab⟩))
              · exact hno_nbr_edge a haN b (Finset.mem_erase.mpr ⟨hbc1, hbS⟩) hab
            have hS_sub_U : S ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp hSU_empty
            have hemp : edgesIn G (S.erase c1) = ∅ := by
              ext e
              induction e using Sym2.ind with
              | _ u v =>
                simp only [edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
                  Finset.notMem_empty, iff_false, not_and]
                intro huv hall
                have hu := hall u (by simp)
                have hv := hall v (by simp)
                have ⟨huc1, huS⟩ := Finset.mem_erase.mp hu
                have huN : u ∈ nbrsIn G S c1 := by
                  rcases Finset.mem_insert.mp (hS_sub_U huS) with h | h
                  · exact absurd h huc1
                  · exact h
                exact hno_nbr_edge u huN v hv huv
            have her := edgesIn_erase G (hp.1 1)
            rw [hemp, Finset.card_empty, zero_add] at her
            have hdeg := degIn_le_card G S (p 1)
            omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      simp [edgesIn_empty]

/-! ## Section 2: Base Case k = 1, t = 1 -/

private lemma L_three {n : ℕ} (hn : 6 ≤ n) : L n 3 = n := by
  unfold L
  split_ifs with h
  · subst h; decide
  · have h1 : (2 * 3 - 3).choose 2 + 1 = 4 := by decide
    have h2 : (3 - 2).choose 2 = 0 := by decide
    rw [h1, h2]
    omega

private lemma base_case_k1_t1_n6_L4 (c : Coloring 6)
    (hedges : 7 ≤ (repGraph c).edgeFinset.card)
    (hnoC4 : ¬ ∃ q : Fin 4 ↪ Fin 6, IsCycle (repGraph c) Finset.univ q)
    (p : Fin 4 ↪ Fin 6) (hp : IsPath (repGraph c) Finset.univ p)
    (hmax : ∀ L', 4 < L' → ¬ ∃ q : Fin L' ↪ Fin 6, IsPath (repGraph c) Finset.univ q) :
    HasRainbow (k := 1) (t := 1) c (∅ : Finset (Fin 1)) := by
  set G := repGraph c
  let Vp : Finset (Fin 6) := Finset.univ.image p
  have hVp_card : Vp.card = 4 := by
    rw [Finset.card_image_of_injective _ p.injective, Finset.card_fin]
  let out : Finset (Fin 6) := Finset.univ \ Vp
  have hout_card : out.card = 2 := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Vp)
    rw [Finset.card_fin, hVp_card] at hs
    dsimp only [out]
    omega
  obtain ⟨u, v, huv, hout_eq⟩ := Finset.card_eq_two.mp hout_card
  have hu_out : ∀ i : Fin 4, p i ≠ u := fun i h => by
    have hu : u ∈ out := hout_eq ▸ Finset.mem_insert_self u {v}
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
  have hv_out : ∀ i : Fin 4, p i ≠ v := fun i h => by
    have hv : v ∈ out := hout_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
  by_cases hadj_uv : G.Adj u v
  · obtain ⟨q, hq, hqmem⟩ := mkP2 u v (Finset.mem_univ u) (Finset.mem_univ v) hadj_uv
    have hdisj : ∀ i j, p i ≠ q j := by
      intro i j
      rcases hqmem j with h | h <;> rw [h]
      · exact hu_out i
      · exact hv_out i
    exact hasRainbow_of_two_disjoint_paths c (by omega) (by omega) p hp q hq hdisj
  · exfalso
    have ⟨hend0, hend3⟩ := longest_path_end_nbrs (by omega) hp hmax
    have hdeg_le_one : ∀ w : Fin 6, (∀ i, p i ≠ w) → degIn G Vp w ≤ 1 := by
      intro w hw
      have hw0 : ¬ G.Adj w (p 0) := fun h => by
        obtain ⟨i, hi⟩ := hend0 w (Finset.mem_univ w) h.symm; exact hw i hi
      have hw3 : ¬ G.Adj w (p 3) := fun h => by
        obtain ⟨i, hi⟩ := hend3 w (Finset.mem_univ w) h.symm; exact hw i hi
      have hnotboth : ¬ (G.Adj w (p 1) ∧ G.Adj w (p 2)) := by
        rintro ⟨hw1, hw2⟩
        exact hmax 5 (by omega) (mkP5 (p 0) (p 1) w (p 2) (p 3)
          (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
          (Finset.mem_univ _) (Finset.mem_univ _)
          (p.injective.ne (by decide)) (hw 0) (p.injective.ne (by decide)) (p.injective.ne (by decide))
          (hw 1) (p.injective.ne (by decide)) (p.injective.ne (by decide))
          (hw 2).symm (hw 3).symm (p.injective.ne (by decide))
          (hp.2 0 (by omega)) hw1.symm hw2 (hp.2 2 (by omega)))
      have hsub : nbrsIn G Vp w ⊆ {p 1} ∨ nbrsIn G Vp w ⊆ {p 2} := by
        by_cases hw1 : G.Adj w (p 1)
        · left
          intro x hx
          have ⟨hxVp, hwx⟩ := mem_nbrsIn.mp hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxVp
          fin_cases i
          · exact absurd hwx hw0
          · exact Finset.mem_singleton_self _
          · exact absurd ⟨hw1, hwx⟩ hnotboth
          · exact absurd hwx hw3
        · right
          intro x hx
          have ⟨hxVp, hwx⟩ := mem_nbrsIn.mp hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxVp
          fin_cases i
          · exact absurd hwx hw0
          · exact absurd hwx hw1
          · exact Finset.mem_singleton_self _
          · exact absurd hwx hw3
      unfold degIn
      rcases hsub with h | h <;> exact le_trans (Finset.card_le_card h) (by simp)
    have hnot03 : ¬ G.Adj (p 0) (p 3) := fun h =>
      hnoC4 (mkC4 (p 0) (p 1) (p 2) (p 3)
        (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (hp.2 0 (by omega)) (hp.2 1 (by omega)) (hp.2 2 (by omega)) h.symm)
    have hnot_diag : ¬ (G.Adj (p 0) (p 2) ∧ G.Adj (p 1) (p 3)) := by
      rintro ⟨h02, h13⟩
      exact hnoC4 (mkC4 (p 0) (p 1) (p 3) (p 2)
        (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (hp.2 0 (by omega)) h13 (hp.2 2 (by omega)).symm h02.symm)
    have hVp_edges : (edgesIn G Vp).card ≤ 4 := by
      let e1 : Sym2 (Fin 6) := s(p 0, p 3)
      let e2 : Sym2 (Fin 6) :=
        if G.Adj (p 0) (p 2) then s(p 1, p 3) else s(p 0, p 2)
      have he12 : e1 ≠ e2 := by
        dsimp only [e1, e2]
        split_ifs
        · intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (p.injective h1) (by decide)
          · exact absurd (p.injective h1) (by decide)
        · intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact absurd (p.injective h2) (by decide)
          · exact absurd (p.injective h1) (by decide)
      have hMcard : ({e1, e2} : Finset (Sym2 (Fin 6))).card = 2 := Finset.card_pair he12
      have hMndiag : ∀ e ∈ ({e1, e2} : Finset (Sym2 (Fin 6))), ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ Vp := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · refine ⟨Sym2.mk_isDiag_iff.not.mpr (p.injective.ne (by decide)), fun x hx => ?_⟩
          rw [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        · rw [Finset.mem_singleton] at he'; subst he'
          dsimp only [e2]; split_ifs
          · refine ⟨Sym2.mk_isDiag_iff.not.mpr (p.injective.ne (by decide)), fun x hx => ?_⟩
            rw [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
          · refine ⟨Sym2.mk_isDiag_iff.not.mpr (p.injective.ne (by decide)), fun x hx => ?_⟩
            rw [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      have hMdisj : Disjoint ({e1, e2} : Finset (Sym2 (Fin 6))) (edgesIn G Vp) := by
        rw [Finset.disjoint_left]
        intro e he heG
        have heA := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp heG).1
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact hnot03 heA
        · rw [Finset.mem_singleton] at he'; subst he'
          dsimp only [e2] at heA
          by_cases h02 : G.Adj (p 0) (p 2)
          · rw [if_pos h02] at heA; exact hnot_diag ⟨h02, heA⟩
          · rw [if_neg h02] at heA; exact h02 heA
      have hb := card_le_choose_two_sub_missing G Vp {e1, e2} hMndiag hMdisj
      rw [hMcard, hVp_card] at hb
      have hch4 : (4 : ℕ).choose 2 = 6 := by decide
      omega
    have hout_edges : edgesIn G out = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
          Finset.notMem_empty, iff_false, not_and]
        intro hxy hall
        have hx := hall x (by simp)
        have hy := hall y (by simp)
        rw [hout_eq, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact G.loopless.irrefl _ hxy
        · exact hadj_uv hxy
        · exact hadj_uv hxy.symm
        · exact G.loopless.irrefl _ hxy
    have hdisj : Disjoint out Vp := Finset.sdiff_disjoint
    have hunion : out ∪ Vp = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ Vp)
    have hsplit := edgesIn_union_disjoint G hdisj
    rw [hunion, edgesIn_univ, hout_edges, Finset.card_empty, zero_add,
      edgesBetween_card_eq_sum G hdisj, hout_eq, Finset.sum_pair huv] at hsplit
    have hdu := hdeg_le_one u hu_out
    have hdv := hdeg_le_one v hv_out
    omega

private lemma base_case_k1_t1_n6_L5 (c : Coloring 6)
    (hedges : 7 ≤ (repGraph c).edgeFinset.card)
    (hnoC4 : ¬ ∃ q : Fin 4 ↪ Fin 6, IsCycle (repGraph c) Finset.univ q)
    (p : Fin 5 ↪ Fin 6) (hp : IsPath (repGraph c) Finset.univ p)
    (hmax : ∀ L', 5 < L' → ¬ ∃ q : Fin L' ↪ Fin 6, IsPath (repGraph c) Finset.univ q) :
    HasRainbow (k := 1) (t := 1) c (∅ : Finset (Fin 1)) := by
  set G := repGraph c
  let Vp : Finset (Fin 6) := Finset.univ.image p
  have hVp_card : Vp.card = 5 := by
    rw [Finset.card_image_of_injective _ p.injective, Finset.card_fin]
  have hout_card : (Finset.univ \ Vp).card = 1 := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Vp)
    rw [Finset.card_fin, hVp_card] at hs
    omega
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hout_card
  have hw_not_Vp : w ∉ Vp := (Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w)).2
  have hw_out : ∀ i : Fin 5, p i ≠ w := fun i h =>
    hw_not_Vp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
  have huniv_eq : insert w Vp = Finset.univ := by
    have hs := Finset.sdiff_union_of_subset (Finset.subset_univ Vp)
    rw [hw_eq, Finset.singleton_union] at hs
    exact hs
  have htotal : G.edgeFinset.card = (edgesIn G Vp).card + degIn G Vp w := by
    have h := edgesIn_insert G hw_not_Vp
    rw [huniv_eq, edgesIn_univ] at h
    exact h
  by_cases h04 : G.Adj (p 0) (p 4)
  · -- C_5 on Vp
    have hcyc : IsCycle G Finset.univ p := ⟨by omega, hp, h04.symm⟩
    by_cases hwnbr : ∃ i0 : Fin 5, G.Adj (p i0) w
    · obtain ⟨i0, hi0⟩ := hwnbr
      obtain ⟨q, hq⟩ := cycle_extend_if_outside_nbr hcyc (Finset.mem_univ w) hw_out hi0
      exact hasRainbow_of_isPath c (by omega) q hq
    · exfalso
      push Not at hwnbr
      have hdw0 : degIn G Vp w = 0 := by
        unfold degIn
        have hemp : nbrsIn G Vp w = ∅ := by
          ext x
          simp only [mem_nbrsIn, Finset.notMem_empty, iff_false, not_and]
          intro hx hadj
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact hwnbr i hadj.symm
        rw [hemp, Finset.card_empty]
      have hVp_ge : 7 ≤ (edgesIn G Vp).card := by omega
      let eCast : Fin Vp.card ≃ Fin 5 := (Fin.castOrderIso hVp_card).toEquiv
      let p' : Fin Vp.card ↪ Fin 6 := eCast.toEmbedding.trans p
      have hp'_cyc : IsCycle G Vp p' := by
        refine ⟨by omega, ⟨fun i => Finset.mem_image.mpr ⟨eCast i, Finset.mem_univ _, rfl⟩,
          fun i hi => ?_⟩, ?_⟩
        · simpa [p', eCast] using hp.2 i (by omega)
        · have h1 : p' ⟨Vp.card - 1, by omega⟩ = p 4 := by
            simp only [p', Function.Embedding.trans_apply]; congr 1; apply Fin.ext; simp [eCast, hVp_card]
          have h2 : p' ⟨0, by omega⟩ = p 0 := by
            simp only [p', Function.Embedding.trans_apply]; congr 1
          rw [h1, h2]; exact h04.symm
      have hno_pred : ¬ ∃ q : Fin (Vp.card - 1) ↪ Fin 6, IsCycle G Vp q := by
        rintro ⟨q, hq⟩
        have hq4 : Vp.card - 1 = 4 := by omega
        let eC4 : Fin 4 ≃ Fin (Vp.card - 1) := (Fin.castOrderIso hq4.symm).toEquiv
        let q4 : Fin 4 ↪ Fin 6 := eC4.toEmbedding.trans q
        refine hnoC4 ⟨q4, by omega, ⟨fun _ => Finset.mem_univ _, fun i hi => ?_⟩, ?_⟩
        · simpa [q4, eC4] using hq.2.1.2 i (by omega)
        · have h1 : q4 ⟨3, by omega⟩ = q ⟨Vp.card - 1 - 1, by omega⟩ := by
            simp only [q4, Function.Embedding.trans_apply]; congr 1; apply Fin.ext; simp [eC4, hq4]
          have h2 : q4 ⟨0, by omega⟩ = q ⟨0, by omega⟩ := by
            simp only [q4, Function.Embedding.trans_apply]; congr 1
          rw [h1, h2]; exact hq.2.2
      have hb := bondy_cycle_pred (by omega) p' hp'_cyc hno_pred
      rw [hVp_card] at hb
      omega
  · -- Not C_5 on Vp
    have ⟨hend0, hend4⟩ := longest_path_end_nbrs (by omega) hp hmax
    have hw0 : ¬ G.Adj w (p 0) := fun h => by
      obtain ⟨i, hi⟩ := hend0 w (Finset.mem_univ w) h.symm; exact hw_out i hi
    have hw4 : ¬ G.Adj w (p 4) := fun h => by
      obtain ⟨i, hi⟩ := hend4 w (Finset.mem_univ w) h.symm; exact hw_out i hi
    by_cases hw2 : G.Adj w (p 2)
    · -- w - p2 - p1 - p0 (P_4) and p3 - p4 (P_2)
      obtain ⟨pa, hpa, hpamem⟩ := mkP4 w (p 2) (p 1) (p 0)
        (Finset.mem_univ w) (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
        (hw_out 2).symm (hw_out 1).symm (hw_out 0).symm
        (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
        hw2 (hp.2 1 (by omega)).symm (hp.2 0 (by omega)).symm
      obtain ⟨pb, hpb, hpbmem⟩ := mkP2 (p 3) (p 4) (Finset.mem_univ _) (Finset.mem_univ _)
        (hp.2 3 (by omega))
      have hdisj : ∀ i j, pa i ≠ pb j := by
        intro i j
        rcases hpamem i with h | h | h | h <;> rcases hpbmem j with h' | h' <;> rw [h, h']
        · exact (hw_out 3).symm
        · exact (hw_out 4).symm
        · exact p.injective.ne (by decide)
        · exact p.injective.ne (by decide)
        · exact p.injective.ne (by decide)
        · exact p.injective.ne (by decide)
        · exact p.injective.ne (by decide)
        · exact p.injective.ne (by decide)
      exact hasRainbow_of_two_disjoint_paths c (by omega) (by omega) pa hpa pb hpb hdisj
    · -- w does not hit p0, p2, p4
      have hnot_w13 : ¬ (G.Adj w (p 1) ∧ G.Adj w (p 3)) := by
        rintro ⟨hw1, hw3⟩
        exact hnoC4 (mkC4 w (p 1) (p 2) (p 3)
          (hw_out 1).symm (hw_out 2).symm (hw_out 3).symm
          (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
          hw1 (hp.2 1 (by omega)) (hp.2 2 (by omega)) hw3.symm)
      have hdw_le1 : degIn G Vp w ≤ 1 := by
        have hsub : nbrsIn G Vp w ⊆ {p 1} ∨ nbrsIn G Vp w ⊆ {p 3} := by
          by_cases hw1 : G.Adj w (p 1)
          · left
            intro x hx
            have ⟨hxVp, hwx⟩ := mem_nbrsIn.mp hx
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxVp
            fin_cases i
            · exact absurd hwx hw0
            · exact Finset.mem_singleton_self _
            · exact absurd hwx hw2
            · exact absurd ⟨hw1, hwx⟩ hnot_w13
            · exact absurd hwx hw4
          · right
            intro x hx
            have ⟨hxVp, hwx⟩ := mem_nbrsIn.mp hx
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxVp
            fin_cases i
            · exact absurd hwx hw0
            · exact absurd hwx hw1
            · exact absurd hwx hw2
            · exact Finset.mem_singleton_self _
            · exact absurd hwx hw4
        unfold degIn
        rcases hsub with h | h <;> exact le_trans (Finset.card_le_card h) (by simp)
      have hnot03 : ¬ G.Adj (p 0) (p 3) := fun h =>
        hnoC4 (mkC4 (p 0) (p 1) (p 2) (p 3)
          (p.injective.ne (by decide)) (p.injective.ne (by decide))
          (p.injective.ne (by decide)) (p.injective.ne (by decide))
          (p.injective.ne (by decide)) (p.injective.ne (by decide))
          (hp.2 0 (by omega)) (hp.2 1 (by omega)) (hp.2 2 (by omega)) h.symm)
      have hnot14 : ¬ G.Adj (p 1) (p 4) := fun h =>
        hnoC4 (mkC4 (p 1) (p 2) (p 3) (p 4)
          (p.injective.ne (by decide)) (p.injective.ne (by decide))
          (p.injective.ne (by decide)) (p.injective.ne (by decide))
          (p.injective.ne (by decide)) (p.injective.ne (by decide))
          (hp.2 1 (by omega)) (hp.2 2 (by omega)) (hp.2 3 (by omega)) h.symm)
      have hnot_02_13 : ¬ (G.Adj (p 0) (p 2) ∧ G.Adj (p 1) (p 3)) := by
        rintro ⟨h02, h13⟩
        exact hnoC4 (mkC4 (p 0) (p 1) (p 3) (p 2)
          (p.injective.ne (by decide)) (p.injective.ne (by decide))
          (p.injective.ne (by decide)) (p.injective.ne (by decide))
          (p.injective.ne (by decide)) (p.injective.ne (by decide))
          (hp.2 0 (by omega)) h13 (hp.2 2 (by omega)).symm h02.symm)
      have hnot_13_24 : ¬ (G.Adj (p 1) (p 3) ∧ G.Adj (p 2) (p 4)) := by
        rintro ⟨h13, h24⟩
        exact hnoC4 (mkC4 (p 1) (p 2) (p 4) (p 3)
          (p.injective.ne (by decide)) (p.injective.ne (by decide))
          (p.injective.ne (by decide)) (p.injective.ne (by decide))
          (p.injective.ne (by decide)) (p.injective.ne (by decide))
          (hp.2 1 (by omega)) h24 (hp.2 3 (by omega)).symm h13.symm)
      have hfive_missing : ∀ (a b c1 d1 : Fin 5),
          a ≠ b → c1 ≠ d1 →
          s(a, b) ≠ s((0 : Fin 5), (4 : Fin 5)) →
          s(a, b) ≠ s((0 : Fin 5), (3 : Fin 5)) →
          s(a, b) ≠ s((1 : Fin 5), (4 : Fin 5)) →
          s(c1, d1) ≠ s((0 : Fin 5), (4 : Fin 5)) →
          s(c1, d1) ≠ s((0 : Fin 5), (3 : Fin 5)) →
          s(c1, d1) ≠ s((1 : Fin 5), (4 : Fin 5)) →
          s(a, b) ≠ s(c1, d1) →
          ¬ G.Adj (p a) (p b) → ¬ G.Adj (p c1) (p d1) →
          (edgesIn G Vp).card ≤ 5 := by
        intro a b c1 d1 hab hcd h1 h2 h3 h4 h5 h6 h7 hna hnc
        let idxSet : Finset (Sym2 (Fin 5)) :=
          {s((0 : Fin 5), (4 : Fin 5)), s((0 : Fin 5), (3 : Fin 5)),
           s((1 : Fin 5), (4 : Fin 5)), s(a, b), s(c1, d1)}
        have hidx_card : idxSet.card = 5 := by
          have ne04_03 : (s((0 : Fin 5), (4 : Fin 5)) : Sym2 (Fin 5)) ≠ s(0, 3) := by decide
          have ne04_14 : (s((0 : Fin 5), (4 : Fin 5)) : Sym2 (Fin 5)) ≠ s(1, 4) := by decide
          have ne03_14 : (s((0 : Fin 5), (3 : Fin 5)) : Sym2 (Fin 5)) ≠ s(1, 4) := by decide
          dsimp only [idxSet]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_pair h7]
          · simp [h3.symm, h6.symm]
          · simp [ne03_14, h2.symm, h5.symm]
          · simp [ne04_03, ne04_14, h1.symm, h4.symm]
        let M : Finset (Sym2 (Fin 6)) := idxSet.image (Sym2.map p)
        have hM_card : M.card = 5 := by
          rw [Finset.card_image_of_injective _ (Sym2.map.injective p.injective), hidx_card]
        have hMndiag : ∀ e ∈ M, ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ Vp := by
          intro e he
          obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
          have hmemV : ∀ i : Fin 5, p i ∈ Vp := fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          simp only [idxSet, Finset.mem_insert, Finset.mem_singleton] at he0
          rcases he0 with rfl | rfl | rfl | rfl | rfl <;>
            refine ⟨by rw [Sym2.map_mk, Sym2.mk_isDiag_iff]; first | exact p.injective.ne (by decide) | exact p.injective.ne hab | exact p.injective.ne hcd, fun x hx => ?_⟩ <;>
            (rw [Sym2.map_mk, Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> exact hmemV _)
        have hMdisj : Disjoint M (edgesIn G Vp) := by
          rw [Finset.disjoint_left]
          intro e he heG
          obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
          have heA := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp heG).1
          simp only [idxSet, Finset.mem_insert, Finset.mem_singleton] at he0
          rcases he0 with rfl | rfl | rfl | rfl | rfl
          · exact h04 heA
          · exact hnot03 heA
          · exact hnot14 heA
          · exact hna heA
          · exact hnc heA
        have hb := card_le_choose_two_sub_missing G Vp M hMndiag hMdisj
        rw [hM_card, hVp_card] at hb
        have hch5 : (5 : ℕ).choose 2 = 10 := by decide
        omega
      have h02 : G.Adj (p 0) (p 2) := by
        by_contra hno02
        by_cases h13 : G.Adj (p 1) (p 3)
        · have hno24 : ¬ G.Adj (p 2) (p 4) := fun h => hnot_13_24 ⟨h13, h⟩
          have hle5 := hfive_missing 0 2 2 4
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) hno02 hno24
          omega
        · have hle5 := hfive_missing 0 2 1 3
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) hno02 h13
          omega
      have h24 : G.Adj (p 2) (p 4) := by
        by_contra hno24
        have hno13 : ¬ G.Adj (p 1) (p 3) := fun h => hnot_02_13 ⟨h02, h⟩
        have hle5 := hfive_missing 2 4 1 3
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) hno24 hno13
        omega
      have hno13 : ¬ G.Adj (p 1) (p 3) := fun h => hnot_02_13 ⟨h02, h⟩
      have hVp_le6 : (edgesIn G Vp).card ≤ 6 := by
        let idxSet : Finset (Sym2 (Fin 5)) :=
          {s((0 : Fin 5), (4 : Fin 5)), s((0 : Fin 5), (3 : Fin 5)),
           s((1 : Fin 5), (4 : Fin 5)), s((1 : Fin 5), (3 : Fin 5))}
        have hidx_card : idxSet.card = 4 := by decide
        let M : Finset (Sym2 (Fin 6)) := idxSet.image (Sym2.map p)
        have hM_card : M.card = 4 := by
          rw [Finset.card_image_of_injective _ (Sym2.map.injective p.injective), hidx_card]
        have hMndiag : ∀ e ∈ M, ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ Vp := by
          intro e he
          obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
          have hmemV : ∀ i : Fin 5, p i ∈ Vp := fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          simp only [idxSet, Finset.mem_insert, Finset.mem_singleton] at he0
          rcases he0 with rfl | rfl | rfl | rfl <;>
            refine ⟨by rw [Sym2.map_mk, Sym2.mk_isDiag_iff]; exact p.injective.ne (by decide), fun x hx => ?_⟩ <;>
            (rw [Sym2.map_mk, Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> exact hmemV _)
        have hMdisj : Disjoint M (edgesIn G Vp) := by
          rw [Finset.disjoint_left]
          intro e he heG
          obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
          have heA := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp heG).1
          simp only [idxSet, Finset.mem_insert, Finset.mem_singleton] at he0
          rcases he0 with rfl | rfl | rfl | rfl
          · exact h04 heA
          · exact hnot03 heA
          · exact hnot14 heA
          · exact hno13 heA
        have hb := card_le_choose_two_sub_missing G Vp M hMndiag hMdisj
        rw [hM_card, hVp_card] at hb
        have hch5 : (5 : ℕ).choose 2 = 10 := by decide
        omega
      have hdw_pos : 0 < degIn G Vp w := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hdw_pos
      have ⟨hxVp, hwx⟩ := mem_nbrsIn.mp hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxVp
      fin_cases i
      · exact absurd hwx hw0
      · -- G.Adj w (p 1): w - p1 - p0 - p2 - p3 - p4 is P_6!
        obtain ⟨q, hq⟩ := mkP6 w (p 1) (p 0) (p 2) (p 3) (p 4)
          (Finset.mem_univ w) (Finset.mem_univ _) (Finset.mem_univ _)
          (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
          (hw_out 1).symm (hw_out 0).symm (hw_out 2).symm (hw_out 3).symm (hw_out 4).symm
          (p.injective.ne (by decide)) (p.injective.ne (by decide))
          (p.injective.ne (by decide)) (p.injective.ne (by decide))
          (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
          (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
          hwx (hp.2 0 (by omega)).symm h02 (hp.2 2 (by omega)) (hp.2 3 (by omega))
        exact hasRainbow_of_isPath c (by omega) q hq
      · exact absurd hwx hw2
      · -- G.Adj w (p 3): p0 - p1 - p2 - p4 - p3 - w is P_6!
        obtain ⟨q, hq⟩ := mkP6 (p 0) (p 1) (p 2) (p 4) (p 3) w
          (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
          (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ w)
          (p.injective.ne (by decide)) (p.injective.ne (by decide))
          (p.injective.ne (by decide)) (p.injective.ne (by decide)) (hw_out 0)
          (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide)) (hw_out 1)
          (p.injective.ne (by decide)) (p.injective.ne (by decide)) (hw_out 2)
          (p.injective.ne (by decide)) (hw_out 4) (hw_out 3)
          (hp.2 0 (by omega)) (hp.2 1 (by omega)) h24 (hp.2 3 (by omega)).symm hwx.symm
        exact hasRainbow_of_isPath c (by omega) q hq
      · exact absurd hwx hw4

private lemma base_case_k1_t1_n6 (c : Coloring 6) (hcol : L 6 3 < usedColors c) :
    HasRainbow (k := 1) (t := 1) c (∅ : Finset (Fin 1)) := by
  have hL6 : L 6 3 = 6 := L_three (by omega)
  have hedges : 7 ≤ (repGraph c).edgeFinset.card := by
    rw [repGraph_edgeFinset_card]; omega
  by_cases hC4 : ∃ q : Fin 4 ↪ Fin 6, IsCycle (repGraph c) Finset.univ q
  · obtain ⟨q, hq⟩ := hC4
    exact hasRainbow_of_cycle_with_two_outside (by omega) c (by omega) (by omega) q hq
  · obtain ⟨L, p, hL1, hp, hmax⟩ := exists_longest_path (repGraph c) Finset.univ_nonempty
    have hLle6 : L ≤ 6 := by
      have := path_length_le_card hp
      simp at this
      exact this
    by_cases hL6' : L = 6
    · subst hL6'
      exact hasRainbow_of_isPath c (by omega) p hp
    · by_cases hL5 : L = 5
      · subst hL5
        exact base_case_k1_t1_n6_L5 c hedges hC4 p hp hmax
      · by_cases hL4 : L = 4
        · subst hL4
          exact base_case_k1_t1_n6_L4 c hedges hC4 p hp hmax
        · exfalso
          have hnoP4 : ¬ ∃ q : Fin 4 ↪ Fin 6, IsPath (repGraph c) Finset.univ q :=
            hmax 4 (by omega)
          have hle := edges_le_card_of_no_P4 (repGraph c) Finset.univ hnoP4
          rw [edgesIn_univ, Finset.card_fin] at hle
          omega

private lemma base_case_k1_t1_step_conn {n : ℕ} (hn : 6 ≤ n) (c : Coloring (n + 1))
    (hdeg : ∀ v : Fin (n + 1), 2 ≤ degIn (repGraph c) Finset.univ v)
    (hconn : IsConnectedOn (repGraph c) Finset.univ)
    (hnoC4 : ¬ ∃ q : Fin 4 ↪ Fin (n + 1), IsCycle (repGraph c) Finset.univ q) :
    HasRainbow (k := 1) (t := 1) c (∅ : Finset (Fin 1)) := by
  set G := repGraph c
  obtain ⟨L, p, hL5, hp, hmax⟩ :=
    dirac_longest_path (d := 2) (by omega) hconn (fun v _ => hdeg v) (by simp; omega)
  by_cases hL6 : 6 ≤ L
  · exact hasRainbow_of_isPath c (by omega) p hp
  · have hLeq : L = 5 := by omega
    subst hLeq
    let Vp : Finset (Fin (n + 1)) := Finset.univ.image p
    have hVp_card : Vp.card = 5 := by
      rw [Finset.card_image_of_injective _ p.injective, Finset.card_fin]
    have hout_ne : (Finset.univ \ Vp).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      rw [Finset.card_fin, hVp_card] at hle
      omega
    have hno04 : ¬ G.Adj (p 0) (p 4) := by
      intro h04
      have hcyc : IsCycle G Finset.univ p := ⟨by omega, hp, h04.symm⟩
      have hVne : Vp.Nonempty := ⟨p 0, by simp [Vp]⟩
      obtain ⟨a, ha, b, hb, hab⟩ := hconn Vp (Finset.subset_univ Vp) hVne hout_ne
      obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp ha
      have hbout : ∀ j : Fin 5, p j ≠ b := fun j h =>
        (Finset.mem_sdiff.mp hb).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
      exact hmax 6 (by omega) (cycle_extend_if_outside_nbr hcyc (Finset.mem_univ b) hbout hab)
    have hno03 : ¬ G.Adj (p 0) (p 3) := fun h =>
      hnoC4 (mkC4 (p 0) (p 1) (p 2) (p 3)
        (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (hp.2 0 (by omega)) (hp.2 1 (by omega)) (hp.2 2 (by omega)) h.symm)
    have hno14 : ¬ G.Adj (p 1) (p 4) := fun h =>
      hnoC4 (mkC4 (p 1) (p 2) (p 3) (p 4)
        (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (p.injective.ne (by decide)) (p.injective.ne (by decide))
        (hp.2 1 (by omega)) (hp.2 2 (by omega)) (hp.2 3 (by omega)) h.symm)
    have ⟨hend0, hend4⟩ := longest_path_end_nbrs (by omega) hp hmax
    have h02 : G.Adj (p 0) (p 2) := by
      by_contra hno02
      have hsub : nbrsIn G Finset.univ (p 0) ⊆ {p 1} := by
        intro x hx
        have hadj := (mem_nbrsIn.mp hx).2
        obtain ⟨i, rfl⟩ := hend0 x (Finset.mem_univ x) hadj
        fin_cases i
        · exact absurd hadj (G.loopless.irrefl _)
        · exact Finset.mem_singleton_self _
        · exact absurd hadj hno02
        · exact absurd hadj hno03
        · exact absurd hadj hno04
      have hle : degIn G Finset.univ (p 0) ≤ 1 :=
        le_trans (Finset.card_le_card hsub) (by simp)
      have hge := hdeg (p 0)
      omega
    have h24 : G.Adj (p 2) (p 4) := by
      by_contra hno24
      have hsub : nbrsIn G Finset.univ (p 4) ⊆ {p 3} := by
        intro x hx
        have hadj := (mem_nbrsIn.mp hx).2
        obtain ⟨i, rfl⟩ := hend4 x (Finset.mem_univ x) hadj
        fin_cases i
        · exact absurd hadj.symm hno04
        · exact absurd hadj.symm hno14
        · exact absurd hadj.symm hno24
        · exact Finset.mem_singleton_self _
        · exact absurd hadj (G.loopless.irrefl _)
      have hle : degIn G Finset.univ (p 4) ≤ 1 :=
        le_trans (Finset.card_le_card hsub) (by simp)
      have hge := hdeg (p 4)
      omega
    obtain ⟨w, hw⟩ := hout_ne
    have hw_out : ∀ i : Fin 5, p i ≠ w := fun i h =>
      (Finset.mem_sdiff.mp hw).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
    have hdeg_Vp_le1 : degIn G Vp w ≤ 1 := by
      have hsub : nbrsIn G Vp w ⊆ {p 2} := by
        intro x hx
        have ⟨hxVp, hwx⟩ := mem_nbrsIn.mp hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxVp
        fin_cases i
        · obtain ⟨j, hj⟩ := hend0 w (Finset.mem_univ w) hwx.symm
          exact absurd hj (hw_out j)
        · exfalso
          exact hmax 6 (by omega) (mkP6 w (p 1) (p 0) (p 2) (p 3) (p 4)
            (Finset.mem_univ w) (Finset.mem_univ _)
            (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
            (hw_out 1).symm (hw_out 0).symm (hw_out 2).symm (hw_out 3).symm (hw_out 4).symm
            (p.injective.ne (by decide)) (p.injective.ne (by decide))
            (p.injective.ne (by decide)) (p.injective.ne (by decide))
            (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
            (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide))
            hwx (hp.2 0 (by omega)).symm h02 (hp.2 2 (by omega)) (hp.2 3 (by omega)))
        · exact Finset.mem_singleton_self _
        · exfalso
          exact hmax 6 (by omega) (mkP6 (p 0) (p 1) (p 2) (p 4) (p 3) w
            (Finset.mem_univ _) (Finset.mem_univ _)
            (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ w)
            (p.injective.ne (by decide)) (p.injective.ne (by decide))
            (p.injective.ne (by decide)) (p.injective.ne (by decide)) (hw_out 0)
            (p.injective.ne (by decide)) (p.injective.ne (by decide)) (p.injective.ne (by decide)) (hw_out 1)
            (p.injective.ne (by decide)) (p.injective.ne (by decide)) (hw_out 2)
            (p.injective.ne (by decide)) (hw_out 4) (hw_out 3)
            (hp.2 0 (by omega)) (hp.2 1 (by omega)) h24 (hp.2 3 (by omega)).symm hwx.symm)
        · obtain ⟨j, hj⟩ := hend4 w (Finset.mem_univ w) hwx.symm
          exact absurd hj (hw_out j)
      unfold degIn
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hdisj_Vp : Disjoint Vp (Finset.univ \ Vp) := Finset.disjoint_sdiff
    have hunion_Vp : Vp ∪ (Finset.univ \ Vp) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ Vp)
    have hsum_deg := degIn_union_disjoint G hdisj_Vp w
    rw [hunion_Vp] at hsum_deg
    have hdeg_out : 1 ≤ degIn G (Finset.univ \ Vp) w := by
      have := hdeg w; omega
    obtain ⟨w', hw'⟩ := Finset.card_pos.mp (by omega : 0 < degIn G (Finset.univ \ Vp) w)
    have ⟨hw'out, hww'⟩ := mem_nbrsIn.mp hw'
    have hw'_out : ∀ i : Fin 5, p i ≠ w' := fun i h =>
      (Finset.mem_sdiff.mp hw'out).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
    let pa : Fin 4 ↪ Fin (n + 1) :=
      ⟨fun i => p ⟨i.1, by omega⟩, fun a b h =>
        Fin.ext (by have := congrArg Fin.val (p.injective h); dsimp at this; exact this)⟩
    have hpa : IsPath G Finset.univ pa := hp.take (by omega)
    obtain ⟨pb, hpb, hpbmem⟩ := mkP2 w w' (Finset.mem_univ w) (Finset.mem_univ w') hww'
    have hdisj : ∀ i j, pa i ≠ pb j := by
      intro i j
      rcases hpbmem j with h | h <;> rw [h]
      · exact hw_out ⟨i.1, by omega⟩
      · exact hw'_out ⟨i.1, by omega⟩
    exact hasRainbow_of_two_disjoint_paths c (by omega) (by omega) pa hpa pb hpb hdisj

theorem base_case_k1_t1 {n : ℕ} (hn : 6 ≤ n) (c : Coloring n)
    (hcol : L n 3 < usedColors c) :
    HasRainbow (k := 1) (t := 1) c (∅ : Finset (Fin 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn6 : n + 1 = 6
    · have hn5 : n = 5 := by omega
      subst hn5
      exact base_case_k1_t1_n6 c hcol
    · have hn_ge6 : 6 ≤ n := by omega
      have hLn1 : L (n + 1) 3 = n + 1 := L_three (by omega)
      have hLn : L n 3 = n := L_three hn_ge6
      by_cases hpriv : ∃ v : Fin (n + 1), (privateColors c v).card ≤ 1
      · obtain ⟨v, hv⟩ := hpriv
        obtain ⟨c', hc'card, hc'lift⟩ := deleteVertexColoring c v
        exact hc'lift 1 1 (ih hn_ge6 c' (by omega))
      · push Not at hpriv
        set G := repGraph c
        have hdeg : ∀ v : Fin (n + 1), 2 ≤ degIn G Finset.univ v := by
          intro v
          rw [degIn_univ]
          have h1 : (privateColors c v).card ≤ G.degree v :=
            privateColors_card_le_repGraph_degree c v
          have h2 := hpriv v
          omega
        by_cases hC4 : ∃ q : Fin 4 ↪ Fin (n + 1), IsCycle G Finset.univ q
        · obtain ⟨q, hq⟩ := hC4
          exact hasRainbow_of_cycle_with_two_outside (by omega) c (by omega) (by omega) q hq
        · by_cases hconn : IsConnectedOn G Finset.univ
          · exact base_case_k1_t1_step_conn hn_ge6 c hdeg hconn hC4
          · obtain ⟨A, _, hAne, hAconn, hAno⟩ := exists_connected_component G Finset.univ_nonempty
            let B : Finset (Fin (n + 1)) := Finset.univ \ A
            have hBne : B.Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              have hAeq : A = Finset.univ :=
                Finset.Subset.antisymm (Finset.subset_univ A) (Finset.sdiff_eq_empty_iff_subset.mp hemp)
              exact hconn (hAeq ▸ hAconn)
            have hAdeg : ∀ a ∈ A, 2 ≤ degIn G A a := fun a ha => by
              rw [component_split_deg_left G (Finset.subset_univ A) hAno ha]; exact hdeg a
            have hBdeg : ∀ b ∈ B, 2 ≤ degIn G B b := fun b hb => by
              rw [component_split_deg_right G hAno hb]; exact hdeg b
            have hedges : G.edgeFinset.card = (edgesIn G A).card + (edgesIn G B).card := by
              rw [← edgesIn_univ, component_split_edges G (Finset.subset_univ A) hAno]
            have hcard_sum : A.card + B.card = n + 1 := by
              have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
              rw [Finset.card_fin] at hs
              change B.card + A.card = n + 1 at hs
              omega
            have hGcard : n + 2 ≤ G.edgeFinset.card := by
              rw [repGraph_edgeFinset_card]; omega
            have hABdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h =>
              (Finset.mem_sdiff.mp hb).2 (h ▸ ha)
            by_cases hAgt : A.card < (edgesIn G A).card
            · have hexA : ∃ pa : Fin 4 ↪ Fin (n + 1), IsPath G A pa := by
                by_contra hnoP4
                have := edges_le_card_of_no_P4 G A hnoP4
                omega
              obtain ⟨pa, hpa⟩ := hexA
              obtain ⟨b0, hb0⟩ := hBne
              obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (by have := hBdeg b0 hb0; omega : 0 < degIn G B b0)
              have ⟨hb1B, hb01⟩ := mem_nbrsIn.mp hb1
              obtain ⟨pb, hpb, _⟩ := mkP2 b0 b1 hb0 hb1B hb01
              exact hasRainbow_of_two_disjoint_paths c (by omega) (by omega)
                pa (isPath_mono hpa (Finset.subset_univ A))
                pb (isPath_mono hpb (Finset.subset_univ B))
                (fun i j => hABdisj _ (hpa.1 i) _ (hpb.1 j))
            · have hBgt : B.card < (edgesIn G B).card := by omega
              have hexB : ∃ pb : Fin 4 ↪ Fin (n + 1), IsPath G B pb := by
                by_contra hnoP4
                have := edges_le_card_of_no_P4 G B hnoP4
                omega
              obtain ⟨pb, hpb⟩ := hexB
              obtain ⟨a0, ha0⟩ := hAne
              obtain ⟨a1, ha1⟩ := Finset.card_pos.mp (by have := hAdeg a0 ha0; omega : 0 < degIn G A a0)
              have ⟨ha1A, ha01⟩ := mem_nbrsIn.mp ha1
              obtain ⟨pa, hpa, _⟩ := mkP2 a0 a1 ha0 ha1A ha01
              exact hasRainbow_of_two_disjoint_paths c (by omega) (by omega)
                pb (isPath_mono hpb (Finset.subset_univ B))
                pa (isPath_mono hpa (Finset.subset_univ A))
                (fun i j => (hABdisj _ (hpa.1 j) _ (hpb.1 i)).symm)

/-! ## Section 3: Theorem C on High-Minimum-Degree Subgraph H -/

private lemma theorem_C_disconnected {n k t : ℕ} (_hk : 1 ≤ k) (ht : 1 ≤ t) (hm4 : 4 ≤ 2 * k + t)
    (hn : 2 * (2 * k + t) ≤ n) (c : Coloring n) (hcol : L n (2 * k + t) < usedColors c)
    (H : Finset (Fin n)) (hHcard : 2 * (2 * k + t) ≤ H.card)
    (hHdeg : ∀ v ∈ H, 2 * k + t - 1 ≤ degIn (repGraph c) H v)
    (hHbound : (repGraph c).edgeFinset.card ≤
      (edgesIn (repGraph c) H).card + (2 * k + t - 2) * (n - H.card))
    (hdisconn : ¬ IsConnectedOn (repGraph c) H) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  set m := 2 * k + t with hm_def
  set G := repGraph c
  have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A, hAH, hAne, hAconn, hAno⟩ := exists_connected_component G hHne
  let B : Finset (Fin n) := H \ A
  have hBne : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hAeq : A = H := Finset.Subset.antisymm hAH (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    exact hdisconn (hAeq ▸ hAconn)
  have hAdeg : ∀ a ∈ A, m - 1 ≤ degIn G A a := fun a ha => by
    rw [component_split_deg_left G hAH hAno ha]; exact hHdeg a (hAH ha)
  have hBdeg : ∀ b ∈ B, m - 1 ≤ degIn G B b := fun b hb => by
    rw [component_split_deg_right G hAno hb]; exact hHdeg b (Finset.mem_sdiff.mp hb).1
  obtain ⟨hAcard, pa0, hpa0⟩ := connected_min_deg_path (by omega) hAne hAconn hAdeg
  by_cases hBconn : IsConnectedOn G B
  · obtain ⟨hBcard, pb0, hpb0⟩ := connected_min_deg_path (by omega) hBne hBconn hBdeg
    by_cases hAbig : m + 1 ≤ A.card
    · let pa := takeEmb pa0 (by omega : m + 1 ≤ min A.card (2 * (m - 1) + 1))
      let pb := takeEmb pb0 (by omega : m ≤ min B.card (2 * (m - 1) + 1))
      have hpa := isPath_takeEmb hpa0 (by omega : m + 1 ≤ min A.card (2 * (m - 1) + 1))
      have hpb := isPath_takeEmb hpb0 (by omega : m ≤ min B.card (2 * (m - 1) + 1))
      have hdisj : ∀ i j, pa i ≠ pb j := fun i j h =>
        (Finset.mem_sdiff.mp (hpb.1 j)).2 (h ▸ hpa.1 i)
      exact hasRainbow_of_two_disjoint_paths c (by omega) (by omega)
        pa (isPath_mono hpa (Finset.subset_univ A))
        pb (isPath_mono hpb (Finset.subset_univ B)) hdisj
    · by_cases hBbig : m + 1 ≤ B.card
      · let pa := takeEmb pa0 (by omega : m ≤ min A.card (2 * (m - 1) + 1))
        let pb := takeEmb pb0 (by omega : m + 1 ≤ min B.card (2 * (m - 1) + 1))
        have hpa := isPath_takeEmb hpa0 (by omega : m ≤ min A.card (2 * (m - 1) + 1))
        have hpb := isPath_takeEmb hpb0 (by omega : m + 1 ≤ min B.card (2 * (m - 1) + 1))
        have hdisj : ∀ i j, pb i ≠ pa j := fun i j h =>
          (Finset.mem_sdiff.mp (hpb.1 i)).2 (h.symm ▸ hpa.1 j)
        exact hasRainbow_of_two_disjoint_paths c (by omega) (by omega)
          pb (isPath_mono hpb (Finset.subset_univ B))
          pa (isPath_mono hpa (Finset.subset_univ A)) hdisj
      · exfalso
        have hAeq : A.card = m := by omega
        have hBeq : B.card = m := by omega
        have hHeq : H.card = 2 * m := by
          have hs := Finset.card_sdiff_add_card_eq_card hAH
          change B.card + A.card = H.card at hs
          omega
        have hHedges : (edgesIn G H).card ≤ m * (m - 1) := by
          rw [component_split_edges G hAH hAno]
          change (edgesIn G A).card + (edgesIn G B).card ≤ m * (m - 1)
          have h1 := edgesIn_card_le_choose_two G A
          have h2 := edgesIn_card_le_choose_two G B
          rw [hAeq] at h1
          rw [hBeq] at h2
          have hch : 2 * m.choose 2 = m * (m - 1) := by
            rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
          omega
        rw [repGraph_edgeFinset_card, hHeq] at hHbound
        have hstar := L_star_le n m
        have hch2 : 2 * (m - 2).choose 2 = (m - 2) * (m - 3) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (m - 2)).two_dvd]
          have hsub : m - 2 - 1 = m - 3 := by omega
          rw [hsub]
        have hineq : m * (m - 1) + (m - 2) * (n - 2 * m) ≤
            (m - 2).choose 2 + (m - 2) * (n - m + 2) + 1 := by
          have h2 : 2 * (m * (m - 1) + (m - 2) * (n - 2 * m)) ≤
              2 * ((m - 2).choose 2 + (m - 2) * (n - m + 2) + 1) := by
            have hmul : 2 * ((m - 2).choose 2 + (m - 2) * (n - m + 2) + 1) =
                (m - 2) * (m - 3) + 2 * ((m - 2) * (n - m + 2)) + 2 := by
              rw [mul_add, mul_add, hch2]
            rw [hmul]
            zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 3 ≤ m by omega,
              show 2 * m ≤ n by omega, show m ≤ n by omega]
            nlinarith
          omega
        omega
  · -- B is also disconnected: split into B1 and a connected component B2' of B \ B1!
    obtain ⟨B1, hB1B, hB1ne, hB1conn, hB1no⟩ := exists_connected_component G hBne
    let B2 : Finset (Fin n) := B \ B1
    have hB2ne : B2.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hB1eq : B1 = B := Finset.Subset.antisymm hB1B (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      exact hBconn (hB1eq ▸ hB1conn)
    have hB1deg : ∀ v ∈ B1, m - 1 ≤ degIn G B1 v := fun v hv => by
      rw [component_split_deg_left G hB1B hB1no hv]; exact hBdeg v (hB1B hv)
    have hB2deg : ∀ v ∈ B2, m - 1 ≤ degIn G B2 v := fun v hv => by
      rw [component_split_deg_right G hB1no hv]; exact hBdeg v (Finset.mem_sdiff.mp hv).1
    obtain ⟨B2', hB2'sub, hB2'ne, hB2'conn, hB2'no⟩ := exists_connected_component G hB2ne
    have hB2'deg : ∀ v ∈ B2', m - 1 ≤ degIn G B2' v := fun v hv => by
      rw [component_split_deg_left G hB2'sub hB2'no hv]; exact hB2deg v (hB2'sub hv)
    obtain ⟨hB1card, pb0, hpb0⟩ := connected_min_deg_path (by omega) hB1ne hB1conn hB1deg
    obtain ⟨hB2'card, pc0, hpc0⟩ := connected_min_deg_path (by omega) hB2'ne hB2'conn hB2'deg
    let pa := takeEmb pa0 (by omega : m ≤ min A.card (2 * (m - 1) + 1))
    let pb := takeEmb pb0 (by omega : m ≤ min B1.card (2 * (m - 1) + 1))
    let pc := takeEmb pc0 (by omega : m ≤ min B2'.card (2 * (m - 1) + 1))
    have hpa := isPath_takeEmb hpa0 (by omega : m ≤ min A.card (2 * (m - 1) + 1))
    have hpb := isPath_takeEmb hpb0 (by omega : m ≤ min B1.card (2 * (m - 1) + 1))
    have hpc := isPath_takeEmb hpc0 (by omega : m ≤ min B2'.card (2 * (m - 1) + 1))
    have hab : ∀ i j, pa i ≠ pb j := fun i j h =>
      (Finset.mem_sdiff.mp (hB1B (hpb.1 j))).2 (h ▸ hpa.1 i)
    have hac : ∀ i j, pa i ≠ pc j := fun i j h =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hB2'sub (hpc.1 j))).1).2 (h ▸ hpa.1 i)
    have hbc : ∀ i j, pb i ≠ pc j := fun i j h =>
      (Finset.mem_sdiff.mp (hB2'sub (hpc.1 j))).2 (h ▸ hpb.1 i)
    exact hasRainbow_of_three_disjoint_paths c (by omega) (by omega)
      pa (isPath_mono hpa (Finset.subset_univ A))
      pb (isPath_mono hpb (Finset.subset_univ B1))
      pc (isPath_mono hpc (Finset.subset_univ B2'))
      hab hac hbc

private lemma longest_path_endpoint_intervals {n m : ℕ} {G : SimpleGraph (Fin n)}
    {H : Finset (Fin n)} (hm4 : 4 ≤ m) (hHdeg : ∀ v ∈ H, m - 1 ≤ degIn G H v)
    (p : Fin (2 * m - 1) ↪ Fin n) (hp : IsPath G H p)
    (hmax : ∀ L', 2 * m - 1 < L' → ¬ ∃ q : Fin L' ↪ Fin n, IsPath G H q)
    (hno_ham : ¬ ∃ q : Fin (2 * m - 1) ↪ Fin n, IsCycle G H q)
    (hnoC : ¬ ∃ q : Fin (2 * m - 2) ↪ Fin n, IsCycle G H q) :
    (∀ i : ℕ, (hi : i < m - 1) → G.Adj (p ⟨0, by omega⟩) (p ⟨i + 1, by omega⟩)) ∧
    (∀ i : ℕ, (hi1 : m - 1 ≤ i) → (hi2 : i < 2 * m - 2) →
      G.Adj (p ⟨2 * m - 2, by omega⟩) (p ⟨i, by omega⟩)) := by
  have ⟨hend0, hendL⟩ := longest_path_end_nbrs (by omega) hp hmax
  let A : Finset (Fin (2 * m - 2)) :=
    Finset.univ.filter (fun i => G.Adj (p ⟨0, by omega⟩) (p ⟨i.1 + 1, by omega⟩))
  let B : Finset (Fin (2 * m - 2)) :=
    Finset.univ.filter (fun i => G.Adj (p ⟨2 * m - 2, by omega⟩) (p ⟨i.1, by omega⟩))
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    obtain ⟨q, hq, _⟩ := crossover_cycle (by omega) hp i.1 (by omega)
      (Finset.mem_filter.mp hiA).2 (Finset.mem_filter.mp hiB).2
    exact hno_ham ⟨q, hq⟩
  have hAcard : degIn G H (p ⟨0, by omega⟩) = A.card := by
    unfold degIn
    have himg : A.image (fun i : Fin (2 * m - 2) => p ⟨i.1 + 1, by omega⟩) =
        nbrsIn G H (p ⟨0, by omega⟩) := by
      ext w
      simp only [Finset.mem_image, A, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
      constructor
      · rintro ⟨i, h, rfl⟩; exact ⟨hp.1 _, h⟩
      · rintro ⟨hw, h⟩
        obtain ⟨j, rfl⟩ := hend0 w hw h
        have hj0 : j.1 ≠ 0 := by
          intro h0
          have hj : j = ⟨0, by omega⟩ := Fin.ext h0
          rw [hj] at h; exact G.loopless.irrefl _ h
        exact ⟨⟨j.1 - 1, by omega⟩, by simpa [show j.1 - 1 + 1 = j.1 by omega] using h,
          by congr 1; exact Fin.ext (by dsimp; omega)⟩
    rw [← himg, Finset.card_image_of_injOn]
    intro a _ b _ h
    exact Fin.ext (by have := congrArg Fin.val (p.injective h); (try dsimp at this); omega)
  have hBcard : degIn G H (p ⟨2 * m - 2, by omega⟩) = B.card := by
    unfold degIn
    have himg : B.image (fun i : Fin (2 * m - 2) => p ⟨i.1, by omega⟩) =
        nbrsIn G H (p ⟨2 * m - 2, by omega⟩) := by
      ext w
      simp only [Finset.mem_image, B, Finset.mem_filter, Finset.mem_univ, true_and, mem_nbrsIn]
      constructor
      · rintro ⟨i, h, rfl⟩; exact ⟨hp.1 _, h⟩
      · rintro ⟨hw, h⟩
        obtain ⟨j, rfl⟩ := hendL w hw h
        have hjL : j.1 ≠ 2 * m - 2 := by
          intro h1
          have hj : j = ⟨2 * m - 2, by omega⟩ := Fin.ext h1
          rw [hj] at h; exact G.loopless.irrefl _ h
        exact ⟨⟨j.1, by omega⟩, h, rfl⟩
    rw [← himg, Finset.card_image_of_injOn]
    intro a _ b _ h
    exact Fin.ext (by have := congrArg Fin.val (p.injective h); (try dsimp at this); omega)
  have hAge : m - 1 ≤ A.card := by rw [← hAcard]; exact hHdeg _ (hp.1 _)
  have hBge : m - 1 ≤ B.card := by rw [← hBcard]; exact hHdeg _ (hp.1 _)
  have hunion_le : (A ∪ B).card ≤ 2 * m - 2 := by
    calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin (2 * m - 2))).card := Finset.card_le_univ _
      _ = 2 * m - 2 := by simp
  have hunion_card : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  have hBeq : B.card = m - 1 := by omega
  have hAB_univ : A ∪ B = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp only [Finset.card_fin]; omega
  have hno_BA : ∀ j : ℕ, (hj : j + 1 < 2 * m - 2) →
      ⟨j, by omega⟩ ∈ B → ⟨j + 1, hj⟩ ∈ B := by
    intro j hj hjB
    have hnotA : ⟨j + 1, hj⟩ ∉ A := by
      intro hjA
      have hB_adj := (Finset.mem_filter.mp hjB).2
      have hA_adj := (Finset.mem_filter.mp hjA).2
      let σ : Fin (2 * m - 2) → Fin (2 * m - 1) := fun i =>
        if i.1 ≤ j then ⟨j - i.1, by omega⟩
        else ⟨i.1 + 1, by omega⟩
      have hσ_inj : Function.Injective σ := by
        intro a b hab
        dsimp [σ] at hab
        split_ifs at hab with ha hb hb
        · have := congrArg Fin.val hab; (try dsimp at this); exact Fin.ext (by omega)
        · have := congrArg Fin.val hab; (try dsimp at this); omega
        · have := congrArg Fin.val hab; (try dsimp at this); omega
        · have := congrArg Fin.val hab; (try dsimp at this); exact Fin.ext (by omega)
      let q : Fin (2 * m - 2) ↪ Fin n := ⟨fun i => p (σ i), p.injective.comp hσ_inj⟩
      refine hnoC ⟨q, by omega, ⟨fun i => hp.1 _, fun i hi => ?_⟩, ?_⟩
      · simp only [q, σ, emb_mk_apply]
        by_cases hlt : i < j
        · simp only [show i ≤ j by omega, ↓reduceIte, show i + 1 ≤ j by omega]
          have hstep := hp.2 (j - (i + 1)) (by omega)
          have hf1 : (⟨j - i, by omega⟩ : Fin (2 * m - 1)) = ⟨j - (i + 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hf1]; exact hstep.symm
        · by_cases heq : i = j
          · subst i
            simp only [le_refl, ↓reduceIte, show ¬ j + 1 ≤ j by omega]
            have hf1 : (⟨j - j, by omega⟩ : Fin (2 * m - 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hf1]; exact hA_adj
          · simp only [show ¬ i ≤ j by omega, ↓reduceIte, show ¬ i + 1 ≤ j by omega]
            exact hp.2 (i + 1) (by omega)
      · simp only [q, σ, emb_mk_apply]
        simp only [show ¬ 2 * m - 2 - 1 ≤ j by omega, ↓reduceIte, Nat.zero_le]
        have hf1 : (⟨2 * m - 2 - 1 + 1, by omega⟩ : Fin (2 * m - 1)) = ⟨2 * m - 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hf1]; simpa using hB_adj
    have hmem : (⟨j + 1, hj⟩ : Fin (2 * m - 2)) ∈ A ∪ B := hAB_univ ▸ Finset.mem_univ _
    exact (Finset.mem_union.mp hmem).resolve_left hnotA
  have hB_up : ∀ i j : ℕ, (hi : i < 2 * m - 2) → (hj : j < 2 * m - 2) →
      i ≤ j → ⟨i, hi⟩ ∈ B → ⟨j, hj⟩ ∈ B := by
    intro i j hi hj hij hiB
    induction hij with
    | refl => exact hiB
    | @step k hik ih => exact hno_BA k hj (ih (by omega))
  have hB_ge : ∀ i : Fin (2 * m - 2), i ∈ B → m - 1 ≤ i.1 := by
    intro i hiB
    by_contra hlt
    push Not at hlt
    have hsub : (Finset.univ.filter (fun j : Fin (2 * m - 2) => i.1 ≤ j.1)) ⊆ B := fun j hj =>
      hB_up i.1 j.1 i.isLt j.isLt (Finset.mem_filter.mp hj).2 hiB
    have hlen : (Finset.univ.filter (fun j : Fin (2 * m - 2) => i.1 ≤ j.1)).card =
        2 * m - 2 - i.1 := by
      let f : Fin (2 * m - 2 - i.1) → Fin (2 * m - 2) := fun k => ⟨i.1 + k.1, by omega⟩
      have himg : Finset.univ.image f =
          Finset.univ.filter (fun j : Fin (2 * m - 2) => i.1 ≤ j.1) := by
        ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
        exact ⟨fun ⟨k, hk⟩ => by have := congrArg Fin.val hk; simp at this; omega,
          fun h => ⟨⟨j.1 - i.1, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
      rw [← himg, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; simp [f] at this; omega)
    have hcard_ge := Finset.card_le_card hsub
    omega
  have hB_eq_upper : B = Finset.univ.filter (fun j : Fin (2 * m - 2) => m - 1 ≤ j.1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_ge j hj⟩
    · have hfilt_card : (Finset.univ.filter (fun j : Fin (2 * m - 2) => m - 1 ≤ j.1)).card = m - 1 := by
        let f : Fin (m - 1) → Fin (2 * m - 2) := fun k => ⟨m - 1 + k.1, by omega⟩
        have himg : Finset.univ.image f =
            Finset.univ.filter (fun j : Fin (2 * m - 2) => m - 1 ≤ j.1) := by
          ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
          exact ⟨fun ⟨k, hk⟩ => by have := congrArg Fin.val hk; simp at this; omega,
            fun h => ⟨⟨j.1 - (m - 1), by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
        rw [← himg, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; simp [f] at this; omega)
      omega
  constructor
  · intro i hi
    have hnotB : (⟨i, by omega⟩ : Fin (2 * m - 2)) ∉ B := by
      rw [hB_eq_upper, Finset.mem_filter]; dsimp; omega
    have hmem : (⟨i, by omega⟩ : Fin (2 * m - 2)) ∈ A ∪ B := hAB_univ ▸ Finset.mem_univ _
    exact (Finset.mem_filter.mp ((Finset.mem_union.mp hmem).resolve_right hnotB)).2
  · intro i hi1 hi2
    have hmemB : (⟨i, hi2⟩ : Fin (2 * m - 2)) ∈ B := by
      rw [hB_eq_upper]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩
    exact (Finset.mem_filter.mp hmemB).2

private lemma theorem_C_connected {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hm4 : 4 ≤ 2 * k + t)
    (hn : 2 * (2 * k + t) ≤ n) (c : Coloring n) (hcol : L n (2 * k + t) < usedColors c)
    (H : Finset (Fin n)) (hHcard : 2 * (2 * k + t) ≤ H.card)
    (hHdeg : ∀ v ∈ H, 2 * k + t - 1 ≤ degIn (repGraph c) H v)
    (hconn : IsConnectedOn (repGraph c) H) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  set m := 2 * k + t with hm_def
  set G := repGraph c
  obtain ⟨L, p, hLge, hp, hmax⟩ :=
    dirac_longest_path (d := m - 1) (by omega) hconn hHdeg (by omega)
  by_cases hL2m : 2 * m ≤ L
  · exact hasRainbow_of_isPath c (by omega) p (isPath_mono hp (Finset.subset_univ H))
  · have hLeq : L = 2 * m - 1 := by omega
    subst hLeq
    by_cases hC : ∃ q : Fin (2 * m - 2) ↪ Fin n, IsCycle G Finset.univ q
    · obtain ⟨q, hq⟩ := hC
      exact universal_cycle_kill hk ht hm4 hn c hcol (by omega) q hq
    · have hnoC_H : ¬ ∃ q : Fin (2 * m - 2) ↪ Fin n, IsCycle G H q :=
        fun ⟨q, hq⟩ => hC ⟨q, isCycle_mono hq (Finset.subset_univ H)⟩
      have hno_ham : ¬ ∃ q : Fin (2 * m - 1) ↪ Fin n, IsCycle G H q := by
        rintro ⟨q, hq⟩
        let Vq : Finset (Fin n) := Finset.univ.image q
        have hVq_sub : Vq ⊆ H := by
          intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hq.2.1.1 i
        have hVq_ne : Vq.Nonempty := ⟨q ⟨0, by omega⟩, by simp [Vq]⟩
        have hdiff_ne : (H \ Vq).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          rw [Finset.card_image_of_injective _ q.injective, Finset.card_fin] at hle
          omega
        obtain ⟨a, ha, b, hb, hab⟩ := hconn Vq hVq_sub hVq_ne hdiff_ne
        obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp ha
        have hbH := (Finset.mem_sdiff.mp hb).1
        have hbout : ∀ j, q j ≠ b := fun j h =>
          (Finset.mem_sdiff.mp hb).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
        exact hmax (2 * m - 1 + 1) (by omega) (cycle_extend_if_outside_nbr hq hbH hbout hab)
      have ⟨hA_adj, hB_adj⟩ :=
        longest_path_endpoint_intervals hm4 hHdeg p hp hmax hno_ham hnoC_H
      have ⟨hend0, hendL⟩ := longest_path_end_nbrs (by omega) hp hmax
      let Vp : Finset (Fin n) := Finset.univ.image p
      have hVp_sub : Vp ⊆ H := by
        intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hp.1 i
      have hVp_card : Vp.card = 2 * m - 1 := by
        rw [Finset.card_image_of_injective _ p.injective, Finset.card_fin]
      let W : Finset (Fin n) := H \ Vp
      have hWne : W.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        omega
      -- No w in W can be adjacent to p a for a != m - 1
      have hno_out_hit : ∀ w ∈ W, ∀ a : Fin (2 * m - 1), a.1 ≠ m - 1 → ¬ G.Adj w (p a) := by
        intro w hw a ha hadj
        have hwH := (Finset.mem_sdiff.mp hw).1
        have hw_out : ∀ j, p j ≠ w := fun j h =>
          (Finset.mem_sdiff.mp hw).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
        by_cases ha0 : a.1 = 0
        · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
          rw [ha_eq] at hadj
          obtain ⟨j, hj⟩ := hend0 w hwH hadj.symm
          exact hw_out j hj
        · by_cases haL : a.1 = 2 * m - 2
          · have ha_eq : a = ⟨2 * m - 2, by omega⟩ := Fin.ext haL
            rw [ha_eq] at hadj
            obtain ⟨j, hj⟩ := hendL w hwH hadj.symm
            exact hw_out j hj
          · by_cases hal : a.1 < m - 1
            · -- 1 <= a <= m - 2: w - p a - ... - p 0 - p (a+1) - ... - p (2m-2)
              have h0ap1 : G.Adj (p ⟨0, by omega⟩) (p ⟨a.1 + 1, by omega⟩) := hA_adj a.1 hal
              let f : Fin (2 * m) → Fin n := fun i =>
                if h0 : i.1 = 0 then w
                else if h1 : i.1 ≤ a.1 + 1 then p ⟨a.1 + 1 - i.1, by omega⟩
                else p ⟨i.1 - 1, by omega⟩
              have hfinj : Function.Injective f := by
                intro x y hxy
                dsimp only [f] at hxy
                split_ifs at hxy with hx0 hy0 hx1 hy1 hy2 hx2 hy3 hy4
                · exact Fin.ext (by omega)
                · exact absurd hxy.symm (hw_out _)
                · exact absurd hxy.symm (hw_out _)
                · exact absurd hxy (hw_out _)
                · have := congrArg Fin.val (p.injective hxy); (try dsimp at this); exact Fin.ext (by omega)
                · have := congrArg Fin.val (p.injective hxy); (try dsimp at this); omega
                · exact absurd hxy (hw_out _)
                · have := congrArg Fin.val (p.injective hxy); (try dsimp at this); omega
                · have := congrArg Fin.val (p.injective hxy); (try dsimp at this); exact Fin.ext (by omega)
              refine hmax (2 * m) (by omega) ⟨⟨f, hfinj⟩, fun i => ?_, fun i hi => ?_⟩
              · change f i ∈ H; dsimp only [f]; split_ifs
                · exact hwH
                · exact hp.1 _
                · exact hp.1 _
              · change G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)
                dsimp only [f]
                by_cases hi0 : i = 0
                · subst hi0
                  simp only [↓reduceDIte, show 0 + 1 ≠ 0 by omega, show 0 + 1 ≤ a.1 + 1 by omega]
                  have hf1 : (⟨a.1 + 1 - (0 + 1), by omega⟩ : Fin (2 * m - 1)) = a :=
                    Fin.ext (by simp)
                  rw [hf1]; exact hadj
                · by_cases hlt : i < a.1 + 1
                  · simp only [hi0, ↓reduceDIte, show i ≤ a.1 + 1 by omega,
                      show i + 1 ≠ 0 by omega, show i + 1 ≤ a.1 + 1 by omega]
                    have hstep := hp.2 (a.1 + 1 - (i + 1)) (by omega)
                    have hf1 : (⟨a.1 + 1 - i, by omega⟩ : Fin (2 * m - 1)) =
                        ⟨a.1 + 1 - (i + 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [hf1]; exact hstep.symm
                  · by_cases heq : i = a.1 + 1
                    · subst heq
                      simp only [show a.1 + 1 ≠ 0 by omega, ↓reduceDIte, le_refl,
                        show a.1 + 1 + 1 ≠ 0 by omega, show ¬ a.1 + 1 + 1 ≤ a.1 + 1 by omega]
                      have hf1 : (⟨a.1 + 1 - (a.1 + 1), by omega⟩ : Fin (2 * m - 1)) =
                          ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                      have hf2 : (⟨a.1 + 1 + 1 - 1, by omega⟩ : Fin (2 * m - 1)) =
                          ⟨a.1 + 1, by omega⟩ := Fin.ext (by simp)
                      rw [hf1, hf2]; exact h0ap1
                    · simp only [show i ≠ 0 by omega, ↓reduceDIte, show ¬ i ≤ a.1 + 1 by omega,
                        show i + 1 ≠ 0 by omega, show ¬ i + 1 ≤ a.1 + 1 by omega]
                      have hstep := hp.2 (i - 1) (by omega)
                      have hf2 : (⟨i + 1 - 1, by omega⟩ : Fin (2 * m - 1)) =
                          ⟨i - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                      rw [hf2]; exact hstep
            · -- m <= a <= 2m - 3: p 0 - ... - p (a-1) - p (2m-2) - ... - p a - w
              have hLam1 : G.Adj (p ⟨2 * m - 2, by omega⟩) (p ⟨a.1 - 1, by omega⟩) :=
                hB_adj (a.1 - 1) (by omega) (by omega)
              let f : Fin (2 * m) → Fin n := fun i =>
                if h1 : i.1 < a.1 then p ⟨i.1, by omega⟩
                else if h2 : i.1 < 2 * m - 1 then p ⟨2 * m - 2 + a.1 - i.1, by omega⟩
                else w
              have hfinj : Function.Injective f := by
                intro x y hxy
                dsimp only [f] at hxy
                split_ifs at hxy with hx1 hy1 hx2 hy2 hy3 hx3 hy4 hy5
                · have := congrArg Fin.val (p.injective hxy); (try dsimp at this); exact Fin.ext this
                · have := congrArg Fin.val (p.injective hxy); (try dsimp at this); omega
                · exact absurd hxy (hw_out _)
                · have := congrArg Fin.val (p.injective hxy); (try dsimp at this); omega
                · have := congrArg Fin.val (p.injective hxy); (try dsimp at this); exact Fin.ext (by omega)
                · exact absurd hxy (hw_out _)
                · exact absurd hxy.symm (hw_out _)
                · exact absurd hxy.symm (hw_out _)
                · exact Fin.ext (by omega)
              refine hmax (2 * m) (by omega) ⟨⟨f, hfinj⟩, fun i => ?_, fun i hi => ?_⟩
              · change f i ∈ H; dsimp only [f]; split_ifs
                · exact hp.1 _
                · exact hp.1 _
                · exact hwH
              · change G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)
                dsimp only [f]
                by_cases h1 : i + 1 < a.1
                · simp only [show i < a.1 by omega, ↓reduceDIte, h1]
                  exact hp.2 i (by omega)
                · by_cases h2 : i = a.1 - 1
                  · simp only [show i < a.1 by omega, ↓reduceDIte, show ¬ i + 1 < a.1 by omega,
                      show i + 1 < 2 * m - 1 by omega]
                    have hf1 : (⟨i, by omega⟩ : Fin (2 * m - 1)) = ⟨a.1 - 1, by omega⟩ :=
                      Fin.ext h2
                    have hf2 : (⟨2 * m - 2 + a.1 - (i + 1), by omega⟩ : Fin (2 * m - 1)) =
                        ⟨2 * m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [hf1, hf2]; exact hLam1.symm
                  · by_cases h3 : i + 1 < 2 * m - 1
                    · simp only [show ¬ i < a.1 by omega, ↓reduceDIte, show i < 2 * m - 1 by omega,
                        show ¬ i + 1 < a.1 by omega, h3]
                      have hstep := hp.2 (2 * m - 2 + a.1 - (i + 1)) (by omega)
                      have hf1 : (⟨2 * m - 2 + a.1 - i, by omega⟩ : Fin (2 * m - 1)) =
                          ⟨2 * m - 2 + a.1 - (i + 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                      rw [hf1]; exact hstep.symm
                    · simp only [show ¬ i < a.1 by omega, ↓reduceDIte, show i < 2 * m - 1 by omega,
                        show ¬ i + 1 < a.1 by omega, show ¬ i + 1 < 2 * m - 1 by omega]
                      have hf1 : (⟨2 * m - 2 + a.1 - i, by omega⟩ : Fin (2 * m - 1)) = a :=
                        Fin.ext (by dsimp; omega)
                      rw [hf1]; exact hadj.symm
      -- Every w in W has degIn G W w >= m - 2
      have hWdeg : ∀ w ∈ W, m - 2 ≤ degIn G W w := by
        intro w hw
        have hwH := (Finset.mem_sdiff.mp hw).1
        have hVp_deg_le1 : degIn G Vp w ≤ 1 := by
          have hsub : nbrsIn G Vp w ⊆ {p ⟨m - 1, by omega⟩} := by
            intro x hx
            have ⟨hxVp, hwx⟩ := mem_nbrsIn.mp hx
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxVp
            by_cases ham : a.1 = m - 1
            · rw [Finset.mem_singleton]; congr 1; exact Fin.ext ham
            · exact absurd hwx (hno_out_hit w hw a ham)
          unfold degIn
          exact le_trans (Finset.card_le_card hsub) (by simp)
        have hsum := degIn_union_disjoint G (A := Vp) (B := W) Finset.disjoint_sdiff w
        rw [Finset.union_sdiff_of_subset hVp_sub] at hsum
        have hdw := hHdeg w hwH
        omega
      -- Take a connected component C of W: min deg m - 2 >= 2 gives P_{m-1} in C disjoint from p!
      obtain ⟨C, hCW, hCne, hCconn, hCno⟩ := exists_connected_component G hWne
      have hCdeg : ∀ v ∈ C, m - 2 ≤ degIn G C v := fun v hv => by
        rw [component_split_deg_left G hCW hCno hv]; exact hWdeg v (hCW hv)
      obtain ⟨hCcard, q0, hq0⟩ := connected_min_deg_path (by omega) hCne hCconn hCdeg
      let q := takeEmb q0 (by omega : m - 1 ≤ min C.card (2 * (m - 2) + 1))
      have hq := isPath_takeEmb hq0 (by omega : m - 1 ≤ min C.card (2 * (m - 2) + 1))
      have hdisj : ∀ i j, p i ≠ q j := fun i j h =>
        (Finset.mem_sdiff.mp (hCW (hq.1 j))).2 (h ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      exact hasRainbow_of_two_disjoint_paths c (by omega) (by omega)
        p (isPath_mono hp (Finset.subset_univ H))
        q (isPath_mono hq (Finset.subset_univ C)) hdisj

theorem theorem_C_subgraph {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hm4 : 4 ≤ 2 * k + t)
    (hn : 2 * (2 * k + t) ≤ n) (c : Coloring n) (hcol : L n (2 * k + t) < usedColors c)
    (H : Finset (Fin n)) (hHcard : 2 * (2 * k + t) ≤ H.card)
    (hHdeg : ∀ v ∈ H, 2 * k + t - 1 ≤ degIn (repGraph c) H v)
    (hHbound : (repGraph c).edgeFinset.card ≤
      (edgesIn (repGraph c) H).card + (2 * k + t - 2) * (n - H.card)) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  by_cases hconn : IsConnectedOn (repGraph c) H
  · exact theorem_C_connected hk ht hm4 hn c hcol H hHcard hHdeg hconn
  · exact theorem_C_disconnected hk ht hm4 hn c hcol H hHcard hHdeg hHbound hconn

/-! ## Section 4: Star-Regime Reduction Above nMax -/

theorem star_regime_reduction {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hm4 : 4 ≤ 2 * k + t)
    (hbase : ∀ n, 2 * (2 * k + t) ≤ n → n ≤ nMax (2 * k + t) →
      ∀ c : Coloring n, L n (2 * k + t) < usedColors c →
      HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k))) :
    ∀ n, 2 * (2 * k + t) ≤ n → ∀ c : Coloring n, L n (2 * k + t) < usedColors c →
      HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  set m := 2 * k + t with hm_def
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro hn c hcol
    by_cases hle : n + 1 ≤ nMax m
    · exact hbase (n + 1) hn hle c hcol
    · have hgt : nMax m < n + 1 := by omega
      have hn_ge : 2 * m ≤ n := by
        unfold nMax at hgt
        split_ifs at hgt <;> omega
      by_cases hpriv : ∃ v : Fin (n + 1), (privateColors c v).card ≤ m - 2
      · obtain ⟨v, hv⟩ := hpriv
        obtain ⟨c', hc'card, hc'lift⟩ := deleteVertexColoring c v
        have hstep := L_step_above_nMax (n := n + 1) (m := m) (by omega) hgt
        have hsub : n + 1 - 1 = n := by omega
        rw [hsub] at hstep
        exact hc'lift k t (ih hn_ge c' (by omega))
      · push Not at hpriv
        have hHdeg : ∀ v ∈ (Finset.univ : Finset (Fin (n + 1))),
            m - 1 ≤ degIn (repGraph c) Finset.univ v := by
          intro v _
          rw [degIn_univ]
          have h1 := privateColors_card_le_repGraph_degree c v
          have h2 := hpriv v
          omega
        exact theorem_C_subgraph hk ht hm4 hn c hcol Finset.univ
          (by simp; omega) hHdeg (by rw [edgesIn_univ]; omega)

end OMA.P2512.StarRegime
end StarRegime


section CoreHigh

open scoped Classical
open OMA.S_arxiv_2512_10676 OMA.P2512

namespace OMA.P2512.CoreHigh

/-! ## Section 1: Maximal Core Existence and Small-Core Case -/

lemma exists_core_max_in {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (U : Finset (Fin n)) :
    ∃ H : Finset (Fin n), H ⊆ U ∧
      (∀ v ∈ H, d + 1 ≤ degIn G H v) ∧
      (∀ S : Finset (Fin n), S ⊆ U \ H →
        (edgesIn G S).card + (edgesBetween G S H).card ≤ d * S.card) ∧
      (∀ H0 : Finset (Fin n), H0 ⊆ U → (∀ v ∈ H0, d + 1 ≤ degIn G H0 v) → H0 ⊆ H) := by
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | h k ih =>
    by_cases hall : ∀ v ∈ U, d + 1 ≤ degIn G U v
    · refine ⟨U, Finset.Subset.refl _, hall, fun S hS => ?_, fun _ hH0 _ => hH0⟩
      rw [Finset.sdiff_self, Finset.subset_empty] at hS
      subst hS
      simp [edgesIn_empty, edgesBetween_empty_left]
    · push Not at hall
      obtain ⟨v, hvU, hvdeg⟩ := hall
      have hcard' : (U.erase v).card < k := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hvU
      obtain ⟨H, hHU', hHdeg, hHdis, hHmax⟩ := ih (U.erase v).card hcard' (U.erase v) rfl
      have hHU : H ⊆ U := hHU'.trans (Finset.erase_subset v U)
      have hvH : v ∉ H := fun h => (Finset.notMem_erase v U) (hHU' h)
      refine ⟨H, hHU, hHdeg, fun S hS => ?_, fun H0 hH0U hH0deg => ?_⟩
      · by_cases hvS : v ∈ S
        · let S' := S.erase v
          have hS'sub : S' ⊆ U.erase v \ H := by
            intro x hx
            have hx1 := Finset.mem_erase.mp hx
            have hx2 := Finset.mem_sdiff.mp (hS hx1.2)
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hx1.1, hx2.1⟩, hx2.2⟩
          have hrec := hHdis S' hS'sub
          have hdisjS'H : Disjoint S' H := by
            rw [Finset.disjoint_left]
            intro x hxS' hxH
            exact (Finset.mem_sdiff.mp (hS'sub hxS')).2 hxH
          have hvS' : v ∉ S' := Finset.notMem_erase v S
          have hS_eq : insert v S' = S := Finset.insert_erase hvS
          have he1 : (edgesIn G S).card = (edgesIn G S').card + degIn G S' v := by
            rw [← hS_eq]; exact edgesIn_insert G hvS'
          have he2 : (edgesBetween G S H).card = (edgesBetween G S' H).card + degIn G H v := by
            rw [← hS_eq]; exact edgesBetween_insert_left G hvS' hvH hdisjS'H
          have hsubU : S' ∪ H ⊆ U := by
            intro x hx
            rcases Finset.mem_union.mp hx with h1 | h2
            · exact (Finset.mem_sdiff.mp (hS (Finset.mem_of_mem_erase h1))).1
            · exact hHU h2
          have hdeg_sum : degIn G S' v + degIn G H v ≤ d := by
            rw [← degIn_union_disjoint G hdisjS'H v]
            exact le_trans (degIn_mono G hsubU v) (by omega)
          have hScard : S.card = S'.card + 1 := by
            rw [← hS_eq, Finset.card_insert_of_notMem hvS']
          rw [he1, he2, hScard, Nat.mul_succ]
          omega
        · have hSsub : S ⊆ U.erase v \ H := by
            intro x hx
            have hx2 := Finset.mem_sdiff.mp (hS hx)
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hvS (h ▸ hx), hx2.1⟩, hx2.2⟩
          exact hHdis S hSsub
      · apply hHmax H0 _ hH0deg
        intro x hx
        refine Finset.mem_erase.mpr ⟨fun hxv => ?_, hH0U hx⟩
        subst hxv
        have h1 := hH0deg x hx
        have h2 := degIn_mono G hH0U x
        omega

theorem exists_core_max {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :
    ∃ H : Finset (Fin n),
      (∀ v ∈ H, d + 1 ≤ degIn G H v) ∧
      (∀ S : Finset (Fin n), Disjoint S H →
        (edgesIn G S).card + (edgesBetween G S H).card ≤ d * S.card) ∧
      G.edgeFinset.card ≤ (edgesIn G H).card + d * (n - H.card) ∧
      (H = ∅ → ∀ U : Finset (Fin n), U.Nonempty → ∃ v ∈ U, degIn G U v ≤ d) := by
  obtain ⟨H, _, hHdeg, hHdis, hHmax⟩ := exists_core_max_in G d Finset.univ
  have hdis' : ∀ S : Finset (Fin n), Disjoint S H →
      (edgesIn G S).card + (edgesBetween G S H).card ≤ d * S.card := by
    intro S hSH
    apply hHdis S
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hSH hx⟩
  refine ⟨H, hHdeg, hdis', ?_, ?_⟩
  · have huniv : Hᶜ ∪ H = Finset.univ := by ext x; simp; tauto
    have hdisj : Disjoint Hᶜ H := disjoint_compl_left
    have hsplit := edgesIn_union_disjoint G hdisj
    rw [huniv, edgesIn_univ] at hsplit
    have hbound := hdis' Hᶜ hdisj
    have hcard : Hᶜ.card = n - H.card := by rw [Finset.card_compl, Fintype.card_fin]
    rw [hcard] at hbound
    omega
  · intro hHemp U hUne
    by_contra hno
    push Not at hno
    have hsub : U ⊆ H := hHmax U (Finset.subset_univ U) (fun v hv => hno v hv)
    rw [hHemp, Finset.subset_empty] at hsub
    exact hUne.ne_empty hsub

lemma degenerate_edges_le {n d : ℕ} (G : SimpleGraph (Fin n))
    (hdeg : ∀ U : Finset (Fin n), U.Nonempty → ∃ v ∈ U, degIn G U v ≤ d)
    (U : Finset (Fin n)) (hU : d ≤ U.card) :
    (edgesIn G U).card ≤ d.choose 2 + d * (U.card - d) := by
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | h k ih =>
    rw [← hcard]
    by_cases heq : U.card = d
    · have hle := edgesIn_card_le_choose_two G U
      rw [heq] at hle ⊢
      simpa using hle
    · have hgt : d < U.card := by omega
      have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvU, hvdeg⟩ := hdeg U hUne
      have hcard' : (U.erase v).card < k := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hvU
      have hcard_er : (U.erase v).card = U.card - 1 := Finset.card_erase_of_mem hvU
      have hrec := ih (U.erase v).card hcard' (U.erase v) (by omega) rfl
      rw [hcard_er] at hrec
      rw [edgesIn_erase G hvU]
      have hmul : d * (U.card - 1 - d) + d = d * (U.card - d) := by
        have hsub : U.card - 1 - d + 1 = U.card - d := by omega
        calc d * (U.card - 1 - d) + d = d * (U.card - 1 - d + 1) := by ring
          _ = d * (U.card - d) := by rw [hsub]
      omega

lemma case_small_core {n k t : ℕ} (hm4 : 4 ≤ 2 * k + t) (hn : 2 * (2 * k + t) ≤ n)
    (c : Coloring n) (hcol : L n (2 * k + t) < usedColors c)
    (H : Finset (Fin n))
    (hHdeg : ∀ v ∈ H, 2 * k + t - 1 ≤ degIn (repGraph c) H v)
    (hH_max : H = ∅ → ∀ U : Finset (Fin n), U.Nonempty →
      ∃ v ∈ U, degIn (repGraph c) U v ≤ 2 * k + t - 2)
    (hHle : H.card ≤ 2 * k + t - 1) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  set m := 2 * k + t
  by_cases hHne : H.Nonempty
  · obtain ⟨v, hv⟩ := hHne
    have h1 := hHdeg v hv
    have h2 := degIn_le_card_sub_one (repGraph c) hv
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hHne
    have hdeg := hH_max hHne
    have hbound := degenerate_edges_le (repGraph c) hdeg Finset.univ (by simp; omega)
    rw [edgesIn_univ, repGraph_edgeFinset_card, Finset.card_univ, Fintype.card_fin] at hbound
    have hstar := L_star_le n m
    have hsub : n - (m - 2) = n - m + 2 := by omega
    rw [hsub] at hbound
    omega

/-! ## Section 2: High-Core Cycle Cases (2m - 2 and 2m - 1) -/

lemma isCycle_univ_of_subset {n M : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    {p : Fin M ↪ Fin n} (hp : IsCycle G H p) : IsCycle G Finset.univ p :=
  ⟨hp.1, ⟨fun _ => Finset.mem_univ _, hp.2.1.2⟩, hp.2.2⟩

lemma case_2m_sub_2 {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hm4 : 4 ≤ 2 * k + t)
    (hn : 2 * (2 * k + t) ≤ n) (c : Coloring n) (hcol : L n (2 * k + t) < usedColors c)
    (H : Finset (Fin n))
    (hHdeg : ∀ v ∈ H, 2 * k + t - 1 ≤ degIn (repGraph c) H v)
    (hHcard : H.card = 2 * (2 * k + t) - 2) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  set m := 2 * k + t
  have hore : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ (repGraph c).Adj u v →
      degIn (repGraph c) H u + degIn (repGraph c) H v ≥ H.card := by
    intro u hu v hv _ _
    have h1 := hHdeg u hu
    have h2 := hHdeg v hv
    omega
  obtain ⟨p, hp⟩ := dirac_cycle (by omega) hore
  exact universal_cycle_kill hk ht hm4 hn c hcol (by omega) p (isCycle_univ_of_subset hp)

lemma case_2m_sub_1 {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hm4 : 4 ≤ 2 * k + t)
    (hn : 2 * (2 * k + t) ≤ n) (c : Coloring n) (hcol : L n (2 * k + t) < usedColors c)
    (H : Finset (Fin n))
    (hHdeg : ∀ v ∈ H, 2 * k + t - 1 ≤ degIn (repGraph c) H v)
    (hHbound : (repGraph c).edgeFinset.card ≤
      (edgesIn (repGraph c) H).card + (2 * k + t - 2) * (n - H.card))
    (hHcard : H.card = 2 * (2 * k + t) - 1) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  set m := 2 * k + t
  have hstar := L_star_le n m
  have hch : 2 * (m - 2).choose 2 = (m - 2) * (m - 3) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (m - 2)).two_dvd]
    have hsub : m - 2 - 1 = m - 3 := by omega
    rw [hsub]
  have hineq :
      m * (m - 1) + (m - 2) * (n - (2 * m - 1)) ≤
      (m - 2).choose 2 + (m - 2) * (n - m + 2) + 1 := by
    have h2 :
        2 * (m * (m - 1) + (m - 2) * (n - (2 * m - 1))) ≤
        2 * ((m - 2).choose 2 + (m - 2) * (n - m + 2) + 1) := by
      have hzm : (4 : ℤ) ≤ m := by omega
      have hzn : (2 : ℤ) * m ≤ n := by omega
      zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 3 ≤ m by omega,
            show 1 ≤ 2 * m by omega, show 2 * m - 1 ≤ n by omega, show m ≤ n by omega] at hch ⊢
      nlinarith
    omega
  rw [hHcard, repGraph_edgeFinset_card] at hHbound
  have hedges : m * (m - 1) < (edgesIn (repGraph c) H).card := by omega
  obtain ⟨q, hq⟩ := theorem_D hm4 hHcard hHdeg hedges
  exact universal_cycle_kill hk ht hm4 hn c hcol (by omega) q (isCycle_univ_of_subset hq)

/-! ## Section 3: Path Helpers and Generalized Rainbow Embedding Lemmas -/

lemma prepend_path {n L : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    (hL : 1 ≤ L) {p : Fin L ↪ Fin n} (hp : IsPath G H p)
    {z : Fin n} (hz : z ∉ H) (hadj : G.Adj z (p ⟨0, by omega⟩)) :
    ∃ q : Fin (L + 1) ↪ Fin n, IsPath G (insert z H) q ∧
      q ⟨0, by omega⟩ = z ∧ ∀ i : Fin L, q ⟨i.1 + 1, by omega⟩ = p i := by
  have hz_not : ∀ i : Fin L, p i ≠ z := fun i h => hz (h ▸ hp.1 i)
  let q : Fin (L + 1) ↪ Fin n :=
    ⟨fun i => if h0 : i.1 = 0 then z else p ⟨i.1 - 1, by omega⟩, by
      intro a b hab
      dsimp only at hab
      split_ifs at hab with ha hb hb
      · exact Fin.ext (by omega)
      · exact absurd hab.symm (hz_not _)
      · exact absurd hab (hz_not _)
      · have h := congrArg Fin.val (p.injective hab); dsimp at h; exact Fin.ext (by omega)⟩
  refine ⟨q, ⟨fun i => ?_, fun i hi => ?_⟩, rfl, fun i => ?_⟩
  · change (if h0 : i.1 = 0 then z else p ⟨i.1 - 1, by omega⟩) ∈ insert z H
    split_ifs
    · exact Finset.mem_insert_self z H
    · exact Finset.mem_insert_of_mem (hp.1 _)
  · change G.Adj (if h0 : i = 0 then z else p ⟨i - 1, by omega⟩)
      (if h0 : i + 1 = 0 then z else p ⟨i + 1 - 1, by omega⟩)
    by_cases hi0 : i = 0
    · subst hi0; simp [hadj]
    · simp only [dif_neg hi0, show i + 1 ≠ 0 by omega, ↓reduceDIte]
      have h1 := hp.2 (i - 1) (by omega)
      have heq : (⟨i + 1 - 1, by omega⟩ : Fin L) = ⟨i - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact h1
  · change (if h0 : i.1 + 1 = 0 then z else p ⟨i.1 + 1 - 1, by omega⟩) = p i
    simp only [show i.1 + 1 ≠ 0 by omega, ↓reduceDIte]
    rfl

def embed2 {α : Type*} (a b : α) (hab : a ≠ b) : Fin 2 ↪ α :=
  ⟨fun i => if i.1 = 0 then a else b, by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [hab.symm]⟩

def embed3 {α : Type*} (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ α :=
  ⟨fun i => if i.1 = 0 then a else if i.1 = 1 then b else c, by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩

def embed4 {α : Type*} (a b c d : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Fin 4 ↪ α :=
  ⟨fun i => if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = 2 then c else d, by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩

lemma concat_path3_path {n L : ℕ} {G : SimpleGraph (Fin n)} {C H : Finset (Fin n)}
    (hCH : Disjoint C H) (hL : 1 ≤ L)
    {q3 : Fin 3 ↪ Fin n} (hq3 : IsPath G C q3)
    {p : Fin L ↪ Fin n} (hp : IsPath G H p)
    (hlink : G.Adj (q3 ⟨2, by omega⟩) (p ⟨0, by omega⟩)) :
    ∃ r : Fin (L + 3) ↪ Fin n, IsPath G Finset.univ r := by
  have hdisj : ∀ (i : Fin 3) (j : Fin L), q3 i ≠ p j := fun i j h =>
    Finset.disjoint_left.mp hCH (hq3.1 i) (h ▸ hp.1 j)
  let r : Fin (L + 3) ↪ Fin n :=
    ⟨fun i => if hi : i.1 < 3 then q3 ⟨i.1, hi⟩ else p ⟨i.1 - 3, by omega⟩, by
      intro a b hab
      dsimp only at hab
      split_ifs at hab with ha hb hb
      · have h := congrArg Fin.val (q3.injective hab); dsimp at h; exact Fin.ext h
      · exact absurd hab (hdisj _ _)
      · exact absurd hab.symm (hdisj _ _)
      · have h := congrArg Fin.val (p.injective hab); dsimp at h; exact Fin.ext (by omega)⟩
  refine ⟨r, fun _ => Finset.mem_univ _, fun i hi => ?_⟩
  change G.Adj (if h1 : i < 3 then q3 ⟨i, h1⟩ else p ⟨i - 3, by omega⟩)
    (if h2 : i + 1 < 3 then q3 ⟨i + 1, h2⟩ else p ⟨i + 1 - 3, by omega⟩)
  by_cases hlt : i + 1 < 3
  · have hlt' : i < 3 := by omega
    simp only [dif_pos hlt', dif_pos hlt]
    exact hq3.2 i hlt
  · by_cases hi2 : i = 2
    · subst hi2
      simp only [show (2 : ℕ) < 3 by omega, ↓reduceDIte, show ¬ (2 + 1 : ℕ) < 3 by omega]
      exact hlink
    · have h1 : ¬ i < 3 := by omega
      have h2 : ¬ i + 1 < 3 := by omega
      simp only [dif_neg h1, dif_neg h2]
      have hstep := hp.2 (i - 3) (by omega)
      have hf : (⟨i + 1 - 3, by omega⟩ : Fin L) = ⟨i - 3 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hf]; exact hstep

/-- Generalized path-plus-edge rainbow lemma: any vertex-disjoint rainbow path of length
4k + 2(t - 1) plus a disjoint edge (u, v) whose color avoids all path edges yields HasRainbow c ∅. -/
lemma hasRainbow_of_rainbow_path_plus_edge {n k t : ℕ} (ht : 1 ≤ t) (c : Coloring n)
    {u v : Fin n} (huv : u ≠ v)
    (p : Fin (4 * k + 2 * (t - 1)) ↪ Fin n)
    (hp_rainbow : ∀ i j : ℕ, (hi : i + 1 < 4 * k + 2 * (t - 1)) →
      (hj : j + 1 < 4 * k + 2 * (t - 1)) → i ≠ j →
      c s(p ⟨i, by omega⟩, p ⟨i + 1, hi⟩) ≠ c s(p ⟨j, by omega⟩, p ⟨j + 1, hj⟩))
    (hdisj_u : ∀ x, p x ≠ u)
    (hdisj_v : ∀ x, p x ≠ v)
    (hcol_avoid : ∀ i : ℕ, (hi : i + 1 < 4 * k + 2 * (t - 1)) →
      c s(p ⟨i, by omega⟩, p ⟨i + 1, hi⟩) ≠ c s(u, v)) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  let lastT : Fin t := ⟨t - 1, by omega⟩
  let fFun : ForestVertex k t → Fin n
    | .inl (i, j) => p ⟨4 * i.val + j.val, by omega⟩
    | .inr (i, j) =>
      if hi : i.val < t - 1 then p ⟨4 * k + 2 * i.val + j.val, by omega⟩
      else if j = 0 then u else v
  have hf_inj : Function.Injective fFun := by
    intro a b hab
    cases a with
    | inl p1 =>
      cases b with
      | inl p2 =>
        rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
        dsimp [fFun] at hab
        have h := congrArg Fin.val (p.injective hab); simp only at h
        rw [show i1 = i2 from Fin.ext (by omega), show j1 = j2 from Fin.ext (by omega)]
      | inr p2 =>
        rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
        dsimp [fFun] at hab
        split_ifs at hab with h2 hj2
        · have h := congrArg Fin.val (p.injective hab); simp at h; omega
        · exact absurd hab (hdisj_u _)
        · exact absurd hab (hdisj_v _)
    | inr p1 =>
      cases b with
      | inl p2 =>
        rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
        dsimp [fFun] at hab
        split_ifs at hab with h1 hj1
        · have h := congrArg Fin.val (p.injective hab); simp at h; omega
        · exact absurd hab.symm (hdisj_u _)
        · exact absurd hab.symm (hdisj_v _)
      | inr p2 =>
        rcases p1 with ⟨i1, j1⟩; rcases p2 with ⟨i2, j2⟩
        dsimp [fFun] at hab
        by_cases h1 : i1.val < t - 1 <;> by_cases h2 : i2.val < t - 1
        · simp only [dif_pos h1, dif_pos h2] at hab
          have h := congrArg Fin.val (p.injective hab); simp at h
          rw [show i1 = i2 from Fin.ext (by omega), show j1 = j2 from Fin.ext (by omega)]
        · simp only [dif_pos h1, dif_neg h2] at hab
          split_ifs at hab
          · exact absurd hab (hdisj_u _)
          · exact absurd hab (hdisj_v _)
        · simp only [dif_neg h1, dif_pos h2] at hab
          split_ifs at hab
          · exact absurd hab.symm (hdisj_u _)
          · exact absurd hab.symm (hdisj_v _)
        · simp only [dif_neg h1, dif_neg h2] at hab
          have hi : i1 = i2 := Fin.ext (by omega)
          have hj : j1 = j2 := by fin_cases j1 <;> fin_cases j2 <;> simp_all [huv.symm]
          rw [hi, hj]
  let f : ForestVertex k t ↪ Fin n := ⟨fFun, hf_inj⟩
  have hedge_info : ∀ e : ForestEdge k t,
      (e = .inr lastT ∧ s(f (endpoints e).1, f (endpoints e).2) = s(u, v)) ∨
      (∃ i : ℕ, ∃ hi : i + 1 < 4 * k + 2 * (t - 1),
        s(f (endpoints e).1, f (endpoints e).2) = s(p ⟨i, by omega⟩, p ⟨i + 1, hi⟩)) := by
    intro e
    cases e with
    | inl q =>
      rcases q with ⟨i, j⟩
      right
      refine ⟨4 * i.val + j.val, by omega, ?_⟩
      simp [f, fFun, endpoints, Nat.add_assoc]
    | inr i =>
      by_cases hi : i.val < t - 1
      · right
        refine ⟨4 * k + 2 * i.val, by omega, ?_⟩
        simp [f, fFun, endpoints, hi, Nat.add_assoc]
      · left
        have hilast : i = lastT := Fin.ext (by dsimp [lastT]; omega)
        refine ⟨congrArg Sum.inr hilast, ?_⟩
        simp [f, fFun, endpoints, hi]
  refine ⟨f, fun e e' _ _ hne hcol => hne ?_⟩
  dsimp only at hcol
  rcases hedge_info e with ⟨rfl, hs1⟩ | ⟨i1, hi1, hs1⟩
  · rcases hedge_info e' with ⟨rfl, _⟩ | ⟨i2, hi2, hs2⟩
    · rfl
    · exfalso; rw [hs1, hs2] at hcol; exact hcol_avoid i2 hi2 hcol.symm
  · rcases hedge_info e' with ⟨rfl, hs2⟩ | ⟨i2, hi2, hs2⟩
    · exfalso; rw [hs1, hs2] at hcol; exact hcol_avoid i1 hi1 hcol
    · have hi_eq : i1 = i2 := by
        by_contra hne_i
        rw [hs1, hs2] at hcol
        exact hp_rainbow i1 i2 hi1 hi2 hne_i hcol
      subst hi_eq
      have hsame : s(f (endpoints e).1, f (endpoints e).2) =
                   s(f (endpoints e').1, f (endpoints e').2) := by rw [hs1, hs2]
      have hpair : ((endpoints e).1 = (endpoints e').1 ∧ (endpoints e).2 = (endpoints e').2) ∨
                   ((endpoints e).1 = (endpoints e').2 ∧ (endpoints e).2 = (endpoints e').1) := by
        rw [Sym2.eq_iff] at hsame
        rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨f.injective h1, f.injective h2⟩
        · exact Or.inr ⟨f.injective h1, f.injective h2⟩
      cases e with
      | inl q1 =>
        cases e' with
        | inl q2 =>
          rcases q1 with ⟨a1, b1⟩; rcases q2 with ⟨a2, b2⟩
          simp only [endpoints, Sum.inl.injEq, Prod.mk.injEq] at hpair
          rcases hpair with ⟨⟨rfl, hb1⟩, _⟩ | ⟨⟨rfl, hb1⟩, ⟨_, hb2⟩⟩
          · congr 2; exact Fin.ext (by simpa using congrArg Fin.val hb1)
          · exfalso
            have x1 := congrArg Fin.val hb1; have x2 := congrArg Fin.val hb2
            simp at x1 x2; omega
        | inr a2 => rcases q1 with ⟨_, _⟩; simp [endpoints] at hpair
      | inr a1 =>
        cases e' with
        | inl q2 => rcases q2 with ⟨_, _⟩; simp [endpoints] at hpair
        | inr a2 =>
          simp only [endpoints, Sum.inr.injEq, Prod.mk.injEq] at hpair
          rcases hpair with ⟨⟨rfl, _⟩, _⟩ | ⟨⟨rfl, h01⟩, _⟩
          · rfl
          · exact absurd h01 (by decide)

lemma hasRainbow_of_H_path_plus_pair {n k t : ℕ} (ht : 1 ≤ t) (hm4 : 4 ≤ 2 * k + t)
    (c : Coloring n) {H : Finset (Fin n)}
    (q : Fin (2 * (2 * k + t) - 3) ↪ Fin n) (hq : IsPath (repGraph c) H q)
    {z x y : Fin n} (hz : z ∉ H) (hx : x ∉ H) (hy : y ∉ H)
    (hzx : z ≠ x) (hzy : z ≠ y) (hxy : x ≠ y)
    (hcz : ∀ i : ℕ, (hi : i + 1 < 2 * (2 * k + t) - 3) →
      c s(q ⟨i, by omega⟩, q ⟨i + 1, hi⟩) ≠ c s(z, q ⟨0, by omega⟩))
    (hcxy : ∀ i : ℕ, (hi : i + 1 < 2 * (2 * k + t) - 3) →
      c s(q ⟨i, by omega⟩, q ⟨i + 1, hi⟩) ≠ c s(x, y))
    (hne_col : c s(z, q ⟨0, by omega⟩) ≠ c s(x, y)) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  let m := 2 * k + t
  have hlen : 4 * k + 2 * (t - 1) = 2 * m - 2 := by omega
  have hz_not : ∀ i, q i ≠ z := fun i h => hz (h ▸ hq.1 i)
  let p : Fin (4 * k + 2 * (t - 1)) ↪ Fin n :=
    ⟨fun i => if h0 : i.1 = 0 then z else q ⟨i.1 - 1, by omega⟩, by
      intro a b hab
      dsimp only at hab
      split_ifs at hab with ha hb hb
      · exact Fin.ext (by omega)
      · exact absurd hab.symm (hz_not _)
      · exact absurd hab (hz_not _)
      · have h := congrArg Fin.val (q.injective hab); dsimp at h; exact Fin.ext (by omega)⟩
  have hp0 : p ⟨0, by omega⟩ = z := rfl
  have hp_pos : ∀ (i : ℕ) (hi : i < 4 * k + 2 * (t - 1)), 0 < i →
      p ⟨i, hi⟩ = q ⟨i - 1, by omega⟩ := fun i hi hpos => by
    change (if h0 : i = 0 then z else q ⟨i - 1, by omega⟩) = _
    rw [dif_neg (by omega)]
  have hp_step0 : s(p ⟨0, by omega⟩, p ⟨1, by omega⟩) = s(z, q ⟨0, by omega⟩) := by
    rw [hp0, hp_pos 1 (by omega) (by omega)]
  have hp_step_pos : ∀ (i : ℕ) (hi : i + 1 < 4 * k + 2 * (t - 1)), 0 < i →
      s(p ⟨i, by omega⟩, p ⟨i + 1, hi⟩) = s(q ⟨i - 1, by omega⟩, q ⟨i - 1 + 1, by omega⟩) := by
    intro i hi hpos
    rw [hp_pos i (by omega) hpos, hp_pos (i + 1) hi (by omega)]
    congr 2; exact Fin.ext (by dsimp; omega)
  apply hasRainbow_of_rainbow_path_plus_edge ht c hxy p
  · intro i j hi hj hij
    by_cases hi0 : i = 0
    · subst hi0
      have hjpos : 0 < j := by omega
      rw [hp_step0, hp_step_pos j hj hjpos]
      exact (hcz (j - 1) (by omega)).symm
    · by_cases hj0 : j = 0
      · subst hj0
        have hipos : 0 < i := by omega
        rw [hp_step0, hp_step_pos i hi hipos]
        exact hcz (i - 1) (by omega)
      · have hipos : 0 < i := by omega
        have hjpos : 0 < j := by omega
        rw [hp_step_pos i hi hipos, hp_step_pos j hj hjpos]
        intro heq
        have he1 : s(q ⟨i - 1, by omega⟩, q ⟨i - 1 + 1, by omega⟩) ∈ (repGraph c).edgeSet :=
          hq.2 (i - 1) (by omega)
        have he2 : s(q ⟨j - 1, by omega⟩, q ⟨j - 1 + 1, by omega⟩) ∈ (repGraph c).edgeSet :=
          hq.2 (j - 1) (by omega)
        have hsym := repGraph_rainbow c he1 he2 heq
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have hv := congrArg Fin.val (q.injective h1); dsimp at hv; omega
        · have hv1 := congrArg Fin.val (q.injective h1); dsimp at hv1
          have hv2 := congrArg Fin.val (q.injective h2); dsimp at hv2; omega
  · intro a
    change (if h0 : a.1 = 0 then z else q ⟨a.1 - 1, by omega⟩) ≠ x
    split_ifs
    · exact hzx
    · exact fun h => hx (h ▸ hq.1 _)
  · intro a
    change (if h0 : a.1 = 0 then z else q ⟨a.1 - 1, by omega⟩) ≠ y
    split_ifs
    · exact hzy
    · exact fun h => hy (h ▸ hq.1 _)
  · intro i hi
    by_cases hi0 : i = 0
    · subst hi0; rw [hp_step0]; exact hne_col
    · rw [hp_step_pos i hi (by omega)]; exact hcxy (i - 1) (by omega)

lemma hasRainbow_of_H_erase_path_plus_three {n k t : ℕ} (ht : 1 ≤ t) (hm4 : 4 ≤ 2 * k + t)
    (c : Coloring n) {H : Finset (Fin n)} {d : Fin n} (hd : d ∈ H)
    (q : Fin (2 * (2 * k + t) - 4) ↪ Fin n) (hq : IsPath (repGraph c) (H.erase d) q)
    {x y z : Fin n} (hx : x ∉ H) (hy : y ∉ H) (hz : z ∉ H)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcx : ∀ i : ℕ, (hi : i + 1 < 2 * (2 * k + t) - 4) →
      c s(q ⟨i, by omega⟩, q ⟨i + 1, hi⟩) ≠ c s(x, q ⟨0, by omega⟩))
    (hcy : ∀ i : ℕ, (hi : i + 1 < 2 * (2 * k + t) - 4) →
      c s(q ⟨i, by omega⟩, q ⟨i + 1, hi⟩) ≠ c s(q ⟨2 * (2 * k + t) - 5, by omega⟩, y))
    (hcz : ∀ i : ℕ, (hi : i + 1 < 2 * (2 * k + t) - 4) →
      c s(q ⟨i, by omega⟩, q ⟨i + 1, hi⟩) ≠ c s(z, d))
    (hcxy : c s(x, q ⟨0, by omega⟩) ≠ c s(q ⟨2 * (2 * k + t) - 5, by omega⟩, y))
    (hcxz : c s(x, q ⟨0, by omega⟩) ≠ c s(z, d))
    (hcyz : c s(q ⟨2 * (2 * k + t) - 5, by omega⟩, y) ≠ c s(z, d)) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  let m := 2 * k + t
  have hlen : 4 * k + 2 * (t - 1) = 2 * m - 2 := by omega
  have hqH : ∀ i, q i ∈ H := fun i => Finset.mem_of_mem_erase (hq.1 i)
  have hqd : ∀ i, q i ≠ d := fun i => (Finset.mem_erase.mp (hq.1 i)).1
  have hqx : ∀ i, q i ≠ x := fun i h => hx (h ▸ hqH i)
  have hqy : ∀ i, q i ≠ y := fun i h => hy (h ▸ hqH i)
  have hqz : ∀ i, q i ≠ z := fun i h => hz (h ▸ hqH i)
  let p : Fin (4 * k + 2 * (t - 1)) ↪ Fin n :=
    ⟨fun i => if h0 : i.1 = 0 then x else if hlt : i.1 < 2 * m - 3 then q ⟨i.1 - 1, by omega⟩ else y, by
      intro a b hab
      dsimp only at hab
      split_ifs at hab with ha0 hb0 ha1 hb1 hb2 ha2 hb3 hb4
      · exact Fin.ext (by omega)
      · exact absurd hab.symm (hqx _)
      · exact absurd hab hxy
      · exact absurd hab (hqx _)
      · have h := congrArg Fin.val (q.injective hab); dsimp at h; exact Fin.ext (by omega)
      · exact absurd hab (hqy _)
      · exact absurd hab.symm hxy
      · exact absurd hab.symm (hqy _)
      · exact Fin.ext (by omega)⟩
  have hp0 : p ⟨0, by omega⟩ = x := rfl
  have hplast : p ⟨2 * m - 3, by omega⟩ = y := by
    change (if h0 : 2 * m - 3 = 0 then x else if hlt : 2 * m - 3 < 2 * m - 3 then _ else y) = y
    simp only [show 2 * m - 3 ≠ 0 by omega, lt_irrefl, ↓reduceDIte]
  have hpmid : ∀ (i : ℕ) (hi : i < 4 * k + 2 * (t - 1)) (hpos : 0 < i) (hlt : i < 2 * m - 3),
      p ⟨i, hi⟩ = q ⟨i - 1, by omega⟩ := fun i hi hpos hlt => by
    change (if h0 : i = 0 then x else if h1 : i < 2 * m - 3 then q ⟨i - 1, by omega⟩ else y) = _
    rw [dif_neg (by omega), dif_pos hlt]
  have hstep0 : s(p ⟨0, by omega⟩, p ⟨1, by omega⟩) = s(x, q ⟨0, by omega⟩) := by
    rw [hp0, hpmid 1 (by omega) (by omega) (by omega)]
  have hstep_last :
      s(p ⟨2 * m - 4, by omega⟩, p ⟨2 * m - 3, by omega⟩) =
      s(q ⟨2 * m - 5, by omega⟩, y) := by
    rw [hpmid (2 * m - 4) (by omega) (by omega) (by omega), hplast]
    congr 2
  have hstep_mid : ∀ (i : ℕ) (hi : i + 1 < 4 * k + 2 * (t - 1)) (hpos : 0 < i) (hlt : i < 2 * m - 4),
      s(p ⟨i, by omega⟩, p ⟨i + 1, hi⟩) = s(q ⟨i - 1, by omega⟩, q ⟨i - 1 + 1, by omega⟩) := by
    intro i hi hpos hlt
    rw [hpmid i (by omega) hpos (by omega), hpmid (i + 1) hi (by omega) (by omega)]
    congr 2; exact Fin.ext (by dsimp; omega)
  have hzd : z ≠ d := fun h => hz (h ▸ hd)
  apply hasRainbow_of_rainbow_path_plus_edge ht c hzd p
  · intro i j hi hj hij
    by_cases hi0 : i = 0
    · subst hi0
      rw [hstep0]
      by_cases hjL : j = 2 * m - 4
      · subst hjL
        have heq : s(p ⟨2 * m - 4, by omega⟩, p ⟨2 * m - 4 + 1, hj⟩) =
                   s(p ⟨2 * m - 4, by omega⟩, p ⟨2 * m - 3, by omega⟩) := by
          congr 2; exact Fin.ext (by dsimp; omega)
        rw [heq, hstep_last]; exact hcxy
      · rw [hstep_mid j hj (by omega) (by omega)]
        exact (hcx (j - 1) (by omega)).symm
    · by_cases hiL : i = 2 * m - 4
      · subst hiL
        have heq : s(p ⟨2 * m - 4, by omega⟩, p ⟨2 * m - 4 + 1, hi⟩) =
                   s(p ⟨2 * m - 4, by omega⟩, p ⟨2 * m - 3, by omega⟩) := by
          congr 2; exact Fin.ext (by dsimp; omega)
        rw [heq, hstep_last]
        by_cases hj0 : j = 0
        · subst hj0; rw [hstep0]; exact hcxy.symm
        · rw [hstep_mid j hj (by omega) (by omega)]
          exact (hcy (j - 1) (by omega)).symm
      · rw [hstep_mid i hi (by omega) (by omega)]
        by_cases hj0 : j = 0
        · subst hj0; rw [hstep0]; exact hcx (i - 1) (by omega)
        · by_cases hjL : j = 2 * m - 4
          · subst hjL
            have heq : s(p ⟨2 * m - 4, by omega⟩, p ⟨2 * m - 4 + 1, hj⟩) =
                       s(p ⟨2 * m - 4, by omega⟩, p ⟨2 * m - 3, by omega⟩) := by
              congr 2; exact Fin.ext (by dsimp; omega)
            rw [heq, hstep_last]; exact hcy (i - 1) (by omega)
          · rw [hstep_mid j hj (by omega) (by omega)]
            intro hcol
            have he1 : s(q ⟨i - 1, by omega⟩, q ⟨i - 1 + 1, by omega⟩) ∈ (repGraph c).edgeSet :=
              hq.2 (i - 1) (by omega)
            have he2 : s(q ⟨j - 1, by omega⟩, q ⟨j - 1 + 1, by omega⟩) ∈ (repGraph c).edgeSet :=
              hq.2 (j - 1) (by omega)
            have hsym := repGraph_rainbow c he1 he2 hcol
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
            · have hv := congrArg Fin.val (q.injective h1); dsimp at hv; omega
            · have hv1 := congrArg Fin.val (q.injective h1); dsimp at hv1
              have hv2 := congrArg Fin.val (q.injective h2); dsimp at hv2; omega
  · intro a
    change (if h0 : a.1 = 0 then x else if hlt : a.1 < 2 * m - 3 then q ⟨a.1 - 1, by omega⟩ else y) ≠ z
    split_ifs
    · exact hxz
    · exact hqz _
    · exact hyz
  · intro a
    change (if h0 : a.1 = 0 then x else if hlt : a.1 < 2 * m - 3 then q ⟨a.1 - 1, by omega⟩ else y) ≠ d
    split_ifs
    · exact fun h => hx (h ▸ hd)
    · exact hqd _
    · exact fun h => hy (h ▸ hd)
  · intro i hi
    by_cases hi0 : i = 0
    · subst hi0; rw [hstep0]; exact hcxz
    · by_cases hiL : i = 2 * m - 4
      · subst hiL
        have heq : s(p ⟨2 * m - 4, by omega⟩, p ⟨2 * m - 4 + 1, hi⟩) =
                   s(p ⟨2 * m - 4, by omega⟩, p ⟨2 * m - 3, by omega⟩) := by
          congr 2; exact Fin.ext (by dsimp; omega)
        rw [heq, hstep_last]; exact hcyz
      · rw [hstep_mid i hi (by omega) (by omega)]; exact hcz (i - 1) (by omega)

/-! ## Section 4: Case H.card = 2m - 3, Part 1 (Bounding Edges Outside H) -/

lemma ore_H_2m_sub_3 {n m : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    (hm : 2 ≤ m) (hHdeg : ∀ v ∈ H, m - 1 ≤ degIn G H v) (hHcard : H.card = 2 * m - 3) :
    ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ G.Adj u v → degIn G H u + degIn G H v ≥ H.card + 1 := by
  intro u hu v hv _ _
  have h1 := hHdeg u hu
  have h2 := hHdeg v hv
  omega

lemma exists_ham_path_start {n m : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    (hm4 : 4 ≤ m) (hHdeg : ∀ v ∈ H, m - 1 ≤ degIn G H v) (hHcard : H.card = 2 * m - 3)
    {a : Fin n} (ha : a ∈ H) :
    ∃ p : Fin (2 * m - 3) ↪ Fin n, IsPath G H p ∧ p ⟨0, by omega⟩ = a := by
  have hne : (H.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨b, hb⟩ := hne
  have hba : a ≠ b := (Finset.mem_erase.mp hb).1.symm
  have hbH : b ∈ H := Finset.mem_of_mem_erase hb
  obtain ⟨p, hp, hp0, _⟩ := ore_hamiltonian_connected (by omega) (ore_H_2m_sub_3 (by omega) hHdeg hHcard) ha hbH hba
  let eCast : Fin (2 * m - 3) ≃ Fin H.card := (Fin.castOrderIso hHcard.symm).toEquiv
  let p' : Fin (2 * m - 3) ↪ Fin n := eCast.toEmbedding.trans p
  refine ⟨p', ⟨fun i => hp.1 _, fun i hi => ?_⟩, ?_⟩
  · simpa [p', eCast] using hp.2 i (by omega)
  · simpa [p', eCast] using hp0

lemma kill_of_R_deg_ge_two {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hm4 : 4 ≤ 2 * k + t)
    (hn : 2 * (2 * k + t) ≤ n) (c : Coloring n) (hcol : L n (2 * k + t) < usedColors c)
    {H : Finset (Fin n)}
    (hHdeg : ∀ v ∈ H, 2 * k + t - 1 ≤ degIn (repGraph c) H v)
    (hHcard : H.card = 2 * (2 * k + t) - 3)
    {w : Fin n} (hw : w ∉ H) (hwdeg : 2 ≤ degIn (repGraph c) H w) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  set m := 2 * k + t
  set G := repGraph c
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by unfold degIn at hwdeg; omega : 1 < (nbrsIn G H w).card)
  have ⟨haH, hwa⟩ := mem_nbrsIn.mp ha
  have ⟨hbH, hwb⟩ := mem_nbrsIn.mp hb
  obtain ⟨p, hp, hp0, hpL⟩ :=
    ore_hamiltonian_connected (by omega) (ore_H_2m_sub_3 (by omega) hHdeg hHcard) haH hbH hab
  have hwnot : ∀ i, p i ≠ w := fun i h => hw (h ▸ hp.1 i)
  let q : Fin (H.card + 1) ↪ Fin n :=
    ⟨fun i => if hlt : i.1 < H.card then p ⟨i.1, hlt⟩ else w, by
      intro i j hij
      dsimp only at hij
      split_ifs at hij with hi hj hj
      · have h := congrArg Fin.val (p.injective hij); dsimp at h; exact Fin.ext h
      · exact absurd hij (hwnot _)
      · exact absurd hij.symm (hwnot _)
      · exact Fin.ext (by omega)⟩
  have hq : IsCycle G Finset.univ q := by
    refine ⟨by omega, ⟨fun _ => Finset.mem_univ _, fun i hi => ?_⟩, ?_⟩
    · change G.Adj (if h1 : i < H.card then p ⟨i, h1⟩ else w)
        (if h2 : i + 1 < H.card then p ⟨i + 1, h2⟩ else w)
      by_cases hlt : i + 1 < H.card
      · have hlt' : i < H.card := by omega
        simp only [dif_pos hlt', dif_pos hlt]
        exact hp.2 i hlt
      · have hlt' : i < H.card := by omega
        simp only [dif_pos hlt', dif_neg hlt]
        have hf : (⟨i, hlt'⟩ : Fin H.card) = ⟨H.card - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hf, hpL]; exact hwb.symm
    · change G.Adj (if h1 : H.card + 1 - 1 < H.card then p ⟨H.card + 1 - 1, h1⟩ else w)
        (if h2 : 0 < H.card then p ⟨0, h2⟩ else w)
      simp only [show ¬ H.card + 1 - 1 < H.card by omega, show 0 < H.card by omega, ↓reduceDIte]
      rw [hp0]; exact hwa
  exact universal_cycle_kill hk ht hm4 hn c hcol (by omega) q hq

lemma kill_of_K2_component {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hm4 : 4 ≤ 2 * k + t)
    (hn : 2 * (2 * k + t) ≤ n) (c : Coloring n) (hcol : L n (2 * k + t) < usedColors c)
    {H C : Finset (Fin n)}
    (hHdeg : ∀ v ∈ H, 2 * k + t - 1 ≤ degIn (repGraph c) H v)
    (hHcard : H.card = 2 * (2 * k + t) - 3)
    (hCR : C ⊆ Hᶜ)
    (hclosed : ∀ a ∈ C, ∀ b ∈ Hᶜ \ C, ¬ (repGraph c).Adj a b)
    (hdegR : ∀ w ∈ Hᶜ, degIn (repGraph c) H w ≤ 1)
    (hCcard : C.card = 2)
    (hCe : (edgesIn (repGraph c) C).card = 1)
    (hCbet : (edgesBetween (repGraph c) C H).card = 2) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) ∨
      (edgesIn (repGraph c) Hᶜ).card + (edgesBetween (repGraph c) Hᶜ H).card ≤ Hᶜ.card := by
  set m := 2 * k + t
  set G := repGraph c
  set R := Hᶜ
  have hRcard : 3 ≤ R.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hCcard
  have hxR : x ∈ R := hCR (by simp)
  have hyR : y ∈ R := hCR (by simp)
  have hxH : x ∉ H := Finset.mem_compl.mp hxR
  have hyH : y ∉ H := Finset.mem_compl.mp hyR
  have hGxy : G.Adj x y := by
    by_contra hno
    have hemp : edgesIn G ({x, y} : Finset (Fin n)) = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          Finset.notMem_empty, iff_false, not_and]
        intro huv hall
        have hu := Finset.mem_insert.mp (hall u (by simp))
        have hv := Finset.mem_insert.mp (hall v (by simp))
        rcases hu with rfl | hu
        · rcases hv with rfl | hv
          · exact G.loopless.irrefl _ huv
          · rw [Finset.mem_singleton.mp hv] at huv; exact hno huv
        · rw [Finset.mem_singleton.mp hu] at huv
          rcases hv with rfl | hv
          · exact hno huv.symm
          · rw [Finset.mem_singleton.mp hv] at huv; exact G.loopless.irrefl _ huv
    rw [hemp, Finset.card_empty] at hCe; omega
  have hdisjCH : Disjoint ({x, y} : Finset (Fin n)) H :=
    Finset.disjoint_of_subset_left hCR disjoint_compl_left
  have hsum_bet : degIn G H x + degIn G H y = 2 := by
    have hs := edgesBetween_card_eq_sum G hdisjCH
    rw [Finset.sum_pair hxy] at hs
    omega
  have hdx1 : degIn G H x = 1 := by have := hdegR x hxR; have := hdegR y hyR; omega
  have hdy1 : degIn G H y = 1 := by have := hdegR x hxR; have := hdegR y hyR; omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by unfold degIn at hdx1; omega : 0 < (nbrsIn G H x).card)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by unfold degIn at hdy1; omega : 0 < (nbrsIn G H y).card)
  have ⟨haH, hxa⟩ := mem_nbrsIn.mp ha
  have ⟨hbH, hyb⟩ := mem_nbrsIn.mp hb
  by_cases hab : a ≠ b
  · left
    obtain ⟨p, hp, hp0, hpL⟩ :=
      ore_hamiltonian_connected (by omega) (ore_H_2m_sub_3 (by omega) hHdeg hHcard) haH hbH hab
    have hxnot : ∀ i, p i ≠ x := fun i h => hxH (h ▸ hp.1 i)
    have hynot : ∀ i, p i ≠ y := fun i h => hyH (h ▸ hp.1 i)
    let q : Fin (H.card + 2) ↪ Fin n :=
      ⟨fun i => if hlt : i.1 < H.card then p ⟨i.1, hlt⟩ else if i.1 = H.card then y else x, by
        intro i j hij
        dsimp only at hij
        split_ifs at hij with hi hj hi1 hj1 hj2 hi2 hj3 hj4
        · have h := congrArg Fin.val (p.injective hij); dsimp at h; exact Fin.ext h
        · exact absurd hij (hynot _)
        · exact absurd hij (hxnot _)
        · exact absurd hij.symm (hynot _)
        · exact Fin.ext (by omega)
        · exact absurd hij.symm hxy
        · exact absurd hij.symm (hxnot _)
        · exact absurd hij hxy
        · exact Fin.ext (by omega)⟩
    have hq : IsCycle G Finset.univ q := by
      refine ⟨by omega, ⟨fun _ => Finset.mem_univ _, fun i hi => ?_⟩, ?_⟩
      · change G.Adj (if h1 : i < H.card then p ⟨i, h1⟩ else if i = H.card then y else x)
          (if h2 : i + 1 < H.card then p ⟨i + 1, h2⟩ else if i + 1 = H.card then y else x)
        by_cases h1 : i + 1 < H.card
        · have h1' : i < H.card := by omega
          simp only [dif_pos h1', dif_pos h1]; exact hp.2 i h1
        · by_cases h2 : i = H.card - 1
          · have h1' : i < H.card := by omega
            have hEq : i + 1 = H.card := by omega
            rw [dif_pos h1', dif_neg h1, if_pos hEq]
            have hf : (⟨i, h1'⟩ : Fin H.card) = ⟨H.card - 1, by omega⟩ := Fin.ext h2
            rw [hf, hpL]; exact hyb.symm
          · have h1' : ¬ i < H.card := by omega
            have hi_eq : i = H.card := by omega
            have hne1 : i + 1 ≠ H.card := by omega
            rw [dif_neg h1', dif_neg h1, if_pos hi_eq, if_neg hne1]
            exact hGxy.symm
      · change G.Adj (if h1 : H.card + 2 - 1 < H.card then p ⟨H.card + 2 - 1, h1⟩
            else if H.card + 2 - 1 = H.card then y else x)
          (if h2 : 0 < H.card then p ⟨0, h2⟩ else if 0 = H.card then y else x)
        simp only [show ¬ H.card + 2 - 1 < H.card by omega, show H.card + 2 - 1 ≠ H.card by omega,
          show 0 < H.card by omega, ↓reduceDIte, ↓reduceIte]
        rw [hp0]; exact hxa
    exact universal_cycle_kill hk ht hm4 hn c hcol (by omega) q hq
  · push Not at hab
    set D := R \ {x, y}
    by_cases hDe : (edgesIn G D).Nonempty
    · left
      obtain ⟨e, he⟩ := hDe
      induction e using Sym2.ind with
      | _ u v =>
        have ⟨huv, hall⟩ := Finset.mem_filter.mp he
        rw [SimpleGraph.mem_edgeFinset] at huv
        have huD : u ∈ D := hall u (by simp)
        have hvD : v ∈ D := hall v (by simp)
        have huv_ne : u ≠ v := G.ne_of_adj huv
        obtain ⟨pH, hpH, hpH0⟩ := exists_ham_path_start hm4 hHdeg hHcard haH
        obtain ⟨pa, hpa, _, _⟩ := prepend_path (by omega) hpH hxH (by rw [hpH0]; exact hxa)
        let pb : Fin 2 ↪ Fin n :=
          ⟨fun i => if i.1 = 0 then u else v, by
            intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [huv_ne.symm]⟩
        have hpb : IsPath G Finset.univ pb := by
          refine ⟨fun _ => Finset.mem_univ _, fun i hi => ?_⟩
          have hi0 : i = 0 := by omega
          subst hi0; simpa [pb] using huv
        have hpa_u : IsPath G Finset.univ pa := ⟨fun _ => Finset.mem_univ _, hpa.2⟩
        have hdisj : ∀ i j, pa i ≠ pb j := by
          intro i j h
          have hi_mem := hpa.1 i
          have hj_mem : pb j ∈ D := by
            fin_cases j
            · simpa [pb] using huD
            · simpa [pb] using hvD
          rw [← h] at hj_mem
          have h1 := (Finset.mem_sdiff.mp hj_mem).1
          have h2 := (Finset.mem_sdiff.mp hj_mem).2
          rcases Finset.mem_insert.mp hi_mem with rfl | hiH
          · exact h2 (by simp)
          · exact Finset.mem_compl.mp h1 hiH
        exact hasRainbow_of_two_disjoint_paths c (by omega) (by omega) pa hpa_u pb hpb hdisj
    · by_cases hDb : (edgesBetween G D H).Nonempty
      · left
        obtain ⟨e, he⟩ := hDb
        obtain ⟨heG, z, hzD, b0, hb0H, rfl⟩ := Finset.mem_filter.mp he
        rw [SimpleGraph.mem_edgeFinset] at heG
        have hzH : z ∉ H := Finset.mem_compl.mp (Finset.mem_sdiff.mp hzD).1
        obtain ⟨pH, hpH, hpH0⟩ := exists_ham_path_start hm4 hHdeg hHcard hb0H
        obtain ⟨pa, hpa, _, _⟩ := prepend_path (by omega) hpH hzH (by rw [hpH0]; exact heG)
        let pb : Fin 2 ↪ Fin n :=
          ⟨fun i => if i.1 = 0 then x else y, by
            intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [hxy.symm]⟩
        have hpb : IsPath G Finset.univ pb := by
          refine ⟨fun _ => Finset.mem_univ _, fun i hi => ?_⟩
          have hi0 : i = 0 := by omega
          subst hi0; simpa [pb] using hGxy
        have hpa_u : IsPath G Finset.univ pa := ⟨fun _ => Finset.mem_univ _, hpa.2⟩
        have hdisj : ∀ i j, pa i ≠ pb j := by
          intro i j h
          have hi_mem := hpa.1 i
          have hj_mem : pb j ∈ ({x, y} : Finset (Fin n)) := by
            fin_cases j <;> simp [pb]
          rw [← h] at hj_mem
          rcases Finset.mem_insert.mp hi_mem with rfl | hiH
          · exact (Finset.mem_sdiff.mp hzD).2 hj_mem
          · exact Finset.disjoint_left.mp hdisjCH hj_mem hiH
        exact hasRainbow_of_two_disjoint_paths c (by omega) (by omega) pa hpa_u pb hpb hdisj
      · right
        rw [Finset.not_nonempty_iff_eq_empty] at hDe hDb
        have hbetCD : edgesBetween G {x, y} D = ∅ := by
          ext e
          simp only [edgesBetween, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
            Finset.notMem_empty, iff_false, not_and, not_exists]
          rintro heG u hu v hv rfl
          exact hclosed u hu v hv heG
        have hunion : ({x, y} : Finset (Fin n)) ∪ D = R := Finset.union_sdiff_of_subset hCR
        have hdisjCD : Disjoint ({x, y} : Finset (Fin n)) D := Finset.disjoint_sdiff
        have h1 : (edgesIn G R).card = 1 := by
          rw [← hunion, edgesIn_union_disjoint G hdisjCD, hCe, hDe, hbetCD]
          simp
        have h2 : (edgesBetween G R H).card = 2 := by
          have hdisjRH : Disjoint R H := disjoint_compl_left
          rw [edgesBetween_card_eq_sum G hdisjRH, ← hunion,
            Finset.sum_union hdisjCD]
          have hDsum : ∑ v ∈ D, degIn G H v = 0 := by
            rw [← edgesBetween_card_eq_sum G
              (Finset.disjoint_of_subset_left Finset.sdiff_subset hdisjRH), hDb]
            simp
          rw [hDsum, add_zero, ← edgesBetween_card_eq_sum G hdisjCH, hCbet]
        omega

lemma component_L3_star {n k t : ℕ} (hm4 : 4 ≤ 2 * k + t)
    (c : Coloring n) {H C : Finset (Fin n)}
    (hHdeg : ∀ v ∈ H, 2 * k + t - 1 ≤ degIn (repGraph c) H v)
    (hHcard : H.card = 2 * (2 * k + t) - 3)
    (hCR : C ⊆ Hᶜ) (hconn : IsConnectedOn (repGraph c) C)
    (hdegR : ∀ w ∈ Hᶜ, degIn (repGraph c) H w ≤ 1)
    (hno : ¬ HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)))
    (q : Fin 3 ↪ Fin n) (hq : IsPath (repGraph c) C q)
    (hmax : ∀ L' : ℕ, 3 < L' → ¬ ∃ q' : Fin L' ↪ Fin n, IsPath (repGraph c) C q')
    (hK3 : ¬ (repGraph c).Adj (q ⟨0, by omega⟩) (q ⟨2, by omega⟩)) :
    (edgesIn (repGraph c) C).card + (edgesBetween (repGraph c) C H).card ≤ C.card := by
  set G := repGraph c
  have hCH : Disjoint C H := Finset.disjoint_of_subset_left hCR disjoint_compl_left
  set v := q ⟨1, by omega⟩
  have ⟨hend0, hend2⟩ := longest_path_end_nbrs (by omega) hq hmax
  have hnbr0 : ∀ u ∈ C, G.Adj (q ⟨0, by omega⟩) u → u = v := by
    intro u hu hadj
    obtain ⟨j, rfl⟩ := hend0 u hu hadj
    fin_cases j
    · exact absurd hadj (G.loopless.irrefl _)
    · rfl
    · exact absurd hadj hK3
  have hnbr2 : ∀ u ∈ C, G.Adj (q ⟨2, by omega⟩) u → u = v := by
    intro u hu hadj
    obtain ⟨j, rfl⟩ := hend2 u hu hadj
    fin_cases j
    · exact absurd hadj.symm hK3
    · rfl
    · exact absurd hadj (G.loopless.irrefl _)
  have hno_leaf_edge : ∀ w ∈ nbrsIn G C v, ∀ u ∈ C, u ≠ v → ¬ G.Adj w u := by
    intro w hw u hu huv hadj
    have ⟨hwC, hvw⟩ := mem_nbrsIn.mp hw
    have hwv : w ≠ v := G.ne_of_adj hvw.symm
    have hwu : w ≠ u := G.ne_of_adj hadj
    by_cases hw0 : w = q ⟨0, by omega⟩
    · exact huv (hnbr0 u hu (hw0 ▸ hadj))
    · by_cases hw2 : w = q ⟨2, by omega⟩
      · exact huv (hnbr2 u hu (hw2 ▸ hadj))
      · have hu0 : u ≠ q ⟨0, by omega⟩ := fun h => hwv (hnbr0 w hwC (h ▸ hadj.symm))
        have hq0v : q ⟨0, by omega⟩ ≠ v := fun h => by
          have := congrArg Fin.val (q.injective h); simp at this
        let p4 : Fin 4 ↪ Fin n :=
          embed4 (q ⟨0, by omega⟩) v w u hq0v (Ne.symm hw0) (Ne.symm hu0) hwv.symm huv.symm hwu
        have hp4 : IsPath G C p4 := by
          refine ⟨fun i => ?_, fun i hi => ?_⟩
          · fin_cases i
            · exact hq.1 ⟨0, by omega⟩
            · exact hq.1 ⟨1, by omega⟩
            · exact hwC
            · exact hu
          · have hi' : i < 3 := by omega
            interval_cases i
            · exact hq.2 0 (by omega)
            · exact hvw
            · exact hadj
        exact hmax 4 (by omega) ⟨p4, hp4⟩
  have hCeq : C = insert v (nbrsIn G C v) := by
    apply Finset.Subset.antisymm
    · by_contra hsub
      have hdiff : (C \ insert v (nbrsIn G C v)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp; exact hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      have hAsub : insert v (nbrsIn G C v) ⊆ C := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hq.1 ⟨1, by omega⟩
        · exact (mem_nbrsIn.mp hw).1
      obtain ⟨a, ha, b, hb, hab⟩ := hconn _ hAsub (Finset.insert_nonempty _ _) hdiff
      have hbC := (Finset.mem_sdiff.mp hb).1
      have hbnot := (Finset.mem_sdiff.mp hb).2
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hbnot (Finset.mem_insert_of_mem (mem_nbrsIn.mpr ⟨hbC, hab⟩))
      · exact hno_leaf_edge a ha b hbC (fun h => hbnot (by rw [h]; exact Finset.mem_insert_self v _)) hab
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hq.1 ⟨1, by omega⟩
      · exact (mem_nbrsIn.mp hw).1
  have hvC : v ∈ C := hq.1 ⟨1, by omega⟩
  have herase_eq : C.erase v = nbrsIn G C v := by
    ext w
    simp only [Finset.mem_erase, mem_nbrsIn]
    constructor
    · rintro ⟨hwv, hwC⟩
      rw [hCeq] at hwC
      rcases Finset.mem_insert.mp hwC with rfl | hw
      · exact absurd rfl hwv
      · exact mem_nbrsIn.mp hw
    · rintro ⟨hwC, hvw⟩
      exact ⟨G.ne_of_adj hvw.symm, hwC⟩
  have he_erase : edgesIn G (C.erase v) = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, Finset.notMem_empty, iff_false, not_and]
      intro hxy hall
      have hx := hall x (by simp)
      have hy := hall y (by simp)
      rw [herase_eq] at hx
      exact hno_leaf_edge x hx y (Finset.mem_of_mem_erase hy) (Finset.mem_erase.mp hy).1 hxy
  have hC_ge3 : 3 ≤ C.card := by
    have := path_length_le_card hq; omega
  by_cases hleaf_H : ∃ w ∈ C.erase v, ∃ a ∈ H, G.Adj w a
  · exfalso
    apply hno
    obtain ⟨w, hw, a, haH, hwa⟩ := hleaf_H
    have hcard_er : 2 ≤ (C.erase v).card := by rw [Finset.card_erase_of_mem hvC]; omega
    obtain ⟨w', hw'⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hw]; omega : 0 < ((C.erase v).erase w).card)
    have hw'w : w' ≠ w := (Finset.mem_erase.mp hw').1
    have hw'er : w' ∈ C.erase v := Finset.mem_of_mem_erase hw'
    have hw_nbr : w ∈ nbrsIn G C v := herase_eq ▸ hw
    have hw'_nbr : w' ∈ nbrsIn G C v := herase_eq ▸ hw'er
    have hvw : G.Adj v w := (mem_nbrsIn.mp hw_nbr).2
    have hvw' : G.Adj v w' := (mem_nbrsIn.mp hw'_nbr).2
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hw'v : w' ≠ v := (Finset.mem_erase.mp hw'er).1
    let q3 : Fin 3 ↪ Fin n := embed3 w' v w hw'v hw'w hwv.symm
    have hq3 : IsPath G C q3 := by
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · fin_cases i
        · exact (mem_nbrsIn.mp hw'_nbr).1
        · exact hvC
        · exact (mem_nbrsIn.mp hw_nbr).1
      · have hi' : i < 2 := by omega
        interval_cases i
        · exact hvw'.symm
        · exact hvw
    obtain ⟨pH, hpH, hpH0⟩ := exists_ham_path_start hm4 hHdeg hHcard haH
    obtain ⟨pfull, hpfull⟩ := concat_path3_path hCH (by omega) hq3 hpH
      (by change G.Adj w (pH ⟨0, by omega⟩); rw [hpH0]; exact hwa)
    exact hasRainbow_of_isPath c (by omega) pfull hpfull
  · push Not at hleaf_H
    have hCe : (edgesIn G C).card = C.card - 1 := by
      rw [edgesIn_erase G hvC, he_erase, Finset.card_empty, zero_add]
      unfold degIn
      rw [← herase_eq, Finset.card_erase_of_mem hvC]
    have hCbet : (edgesBetween G C H).card ≤ 1 := by
      rw [edgesBetween_card_eq_sum G hCH, ← Finset.insert_erase hvC,
        Finset.sum_insert (Finset.notMem_erase v C)]
      have hsum0 : ∑ w ∈ C.erase v, degIn G H w = 0 := by
        apply Finset.sum_eq_zero
        intro w hw
        unfold degIn
        rw [Finset.card_eq_zero]
        ext a; simp only [mem_nbrsIn, Finset.notMem_empty, iff_false, not_and]
        exact fun haH hwa => hleaf_H w hw a haH hwa
      rw [hsum0, add_zero]
      exact hdegR v (hCR hvC)
    omega

lemma component_bound_of_no_rainbow {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hm4 : 4 ≤ 2 * k + t)
    (c : Coloring n) {H C : Finset (Fin n)}
    (hHdeg : ∀ v ∈ H, 2 * k + t - 1 ≤ degIn (repGraph c) H v)
    (hHcard : H.card = 2 * (2 * k + t) - 3)
    (hCR : C ⊆ Hᶜ) (hCne : C.Nonempty) (hconn : IsConnectedOn (repGraph c) C)
    (hdegR : ∀ w ∈ Hᶜ, degIn (repGraph c) H w ≤ 1)
    (hno : ¬ HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k))) :
    (edgesIn (repGraph c) C).card + (edgesBetween (repGraph c) C H).card ≤ C.card ∨
    (C.card = 2 ∧ (edgesIn (repGraph c) C).card = 1 ∧ (edgesBetween (repGraph c) C H).card = 2) := by
  let _ := hk
  set m := 2 * k + t
  set G := repGraph c
  have hCH : Disjoint C H := Finset.disjoint_of_subset_left hCR disjoint_compl_left
  obtain ⟨L, q, hL1, hq, hmax⟩ := exists_longest_path G hCne
  by_cases hL4 : 4 ≤ L
  · exfalso
    apply hno
    have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a0, ha0⟩ := hHne
    obtain ⟨pH, hpH, _⟩ := exists_ham_path_start hm4 hHdeg hHcard ha0
    have hq4 := hq.take hL4
    set q4 : Fin 4 ↪ Fin n := ⟨fun i => q ⟨i.1, by omega⟩, fun a b hab =>
      Fin.ext (by have := congrArg Fin.val (q.injective hab); dsimp at this; exact this)⟩
    have hpH_u : IsPath G Finset.univ pH := ⟨fun _ => Finset.mem_univ _, hpH.2⟩
    have hq4_u : IsPath G Finset.univ q4 := ⟨fun _ => Finset.mem_univ _, hq4.2⟩
    have hdisj : ∀ i j, pH i ≠ q4 j := fun i j h =>
      Finset.disjoint_left.mp hCH (hq4.1 j) (h ▸ hpH.1 i)
    exact hasRainbow_of_two_disjoint_paths c (by omega) (by omega) pH hpH_u q4 hq4_u hdisj
  · have hcases : L = 1 ∨ L = 2 ∨ L = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · -- L = 1: C is a singleton
      have hCeq : C = {q ⟨0, by omega⟩} := by
        apply Finset.Subset.antisymm
        · by_contra hsub
          have hdiff : (C \ {q ⟨0, by omega⟩}).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            exact hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          obtain ⟨a, ha, b, hb, hab⟩ := hconn {q ⟨0, by omega⟩}
            (Finset.singleton_subset_iff.mpr (hq.1 _)) (Finset.singleton_nonempty _) hdiff
          rw [Finset.mem_singleton] at ha
          subst ha
          have ⟨hend0, _⟩ := longest_path_end_nbrs (by omega) hq hmax
          obtain ⟨j, hj⟩ := hend0 b (Finset.mem_sdiff.mp hb).1 hab
          have hj0 : j = ⟨0, by omega⟩ := Subsingleton.elim _ _
          rw [hj0] at hj
          exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_singleton.mpr hj.symm)
        · exact Finset.singleton_subset_iff.mpr (hq.1 _)
      left
      rw [hCeq]
      have he0 : (edgesIn G {q ⟨0, by omega⟩}).card ≤ 0 := by
        have := edgesIn_card_le_choose_two G {q ⟨0, by omega⟩}
        simpa using this
      have hb1 : (edgesBetween G {q ⟨0, by omega⟩} H).card ≤ 1 := by
        rw [edgesBetween_card_eq_sum G (hCeq ▸ hCH), Finset.sum_singleton]
        exact hdegR _ (hCR (hq.1 _))
      simp only [Finset.card_singleton]
      omega
    · -- L = 2: C = {q 0, q 1}
      have hCeq : C = {q ⟨0, by omega⟩, q ⟨1, by omega⟩} := by
        apply Finset.Subset.antisymm
        · by_contra hsub
          have hdiff : (C \ {q ⟨0, by omega⟩, q ⟨1, by omega⟩}).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            exact hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          have hpair_sub : ({q ⟨0, by omega⟩, q ⟨1, by omega⟩} : Finset (Fin n)) ⊆ C := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hq.1 _
            · rw [Finset.mem_singleton.mp hw]; exact hq.1 _
          obtain ⟨a, ha, b, hb, hab⟩ := hconn _ hpair_sub (by simp) hdiff
          have ⟨hend0, hend1⟩ := longest_path_end_nbrs (by omega) hq hmax
          rcases Finset.mem_insert.mp ha with rfl | ha
          · obtain ⟨j, hj⟩ := hend0 b (Finset.mem_sdiff.mp hb).1 hab
            have hj2 : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
              rcases j with ⟨jv, hjv⟩
              have : jv = 0 ∨ jv = 1 := by omega
              rcases this with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
            rcases hj2 with hj0 | hj1
            · exact (Finset.mem_sdiff.mp hb).2 (by rw [← hj, hj0]; exact Finset.mem_insert_self _ _)
            · exact (Finset.mem_sdiff.mp hb).2 (by rw [← hj, hj1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · rw [Finset.mem_singleton.mp ha] at hab
            obtain ⟨j, hj⟩ := hend1 b (Finset.mem_sdiff.mp hb).1 hab
            have hj2 : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
              rcases j with ⟨jv, hjv⟩
              have : jv = 0 ∨ jv = 1 := by omega
              rcases this with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
            rcases hj2 with hj0 | hj1
            · exact (Finset.mem_sdiff.mp hb).2 (by rw [← hj, hj0]; exact Finset.mem_insert_self _ _)
            · exact (Finset.mem_sdiff.mp hb).2 (by rw [← hj, hj1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
          · exact hq.1 _
          · rw [Finset.mem_singleton.mp hw]; exact hq.1 _
      have h01 : q ⟨0, by omega⟩ ≠ q ⟨1, by omega⟩ := fun h => by
        have := congrArg Fin.val (q.injective h); simp at this
      have hCcard : C.card = 2 := by rw [hCeq, Finset.card_pair h01]
      have hCe_le : (edgesIn G C).card ≤ 1 := by
        have := edgesIn_card_le_choose_two G C
        rw [hCcard] at this; simpa using this
      have hCe_ge : 1 ≤ (edgesIn G C).card := by
        have hmem : s(q ⟨0, by omega⟩, q ⟨1, by omega⟩) ∈ edgesIn G C := by
          refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (hq.2 0 (by omega)), fun u hu => ?_⟩
          rw [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> exact hq.1 _
        exact Finset.card_pos.mpr ⟨_, hmem⟩
      have hCbet_le : (edgesBetween G C H).card ≤ 2 := by
        rw [edgesBetween_card_eq_sum G hCH, hCeq, Finset.sum_pair h01]
        have h1 := hdegR _ (hCR (hq.1 ⟨0, by omega⟩))
        have h2 := hdegR _ (hCR (hq.1 ⟨1, by omega⟩))
        omega
      by_cases hbet2 : (edgesBetween G C H).card = 2
      · exact Or.inr ⟨hCcard, by omega, hbet2⟩
      · left; omega
    · -- L = 3: either K_3 or a star centered at q 1
      by_cases hK3 : G.Adj (q ⟨0, by omega⟩) (q ⟨2, by omega⟩)
      · -- K_3 case: q is a 3-cycle in C
        have hcyc : IsCycle G C q := ⟨le_refl 3, hq, hK3.symm⟩
        have hCeq : C = Finset.univ.image q := by
          apply Finset.Subset.antisymm
          · by_contra hsub
            have hdiff : (C \ Finset.univ.image q).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp; exact hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
            have himg_sub : Finset.univ.image q ⊆ C := by
              intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact hq.1 i
            obtain ⟨a, ha, b, hb, hab⟩ := hconn _ himg_sub ⟨q ⟨0, by omega⟩, by simp⟩ hdiff
            obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp ha
            have hbout : ∀ j, q j ≠ b := fun j h =>
              (Finset.mem_sdiff.mp hb).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
            exact hmax 4 (by omega)
              (cycle_extend_if_outside_nbr hcyc (Finset.mem_sdiff.mp hb).1 hbout hab)
          · intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact hq.1 i
        have hCcard : C.card = 3 := by
          rw [hCeq, Finset.card_image_of_injective _ q.injective, Finset.card_fin]
        by_cases hbet : (edgesBetween G C H).Nonempty
        · exfalso
          apply hno
          obtain ⟨e, he⟩ := hbet
          obtain ⟨heG, w, hwC, a, haH, rfl⟩ := Finset.mem_filter.mp he
          rw [SimpleGraph.mem_edgeFinset] at heG
          rw [hCeq] at hwC
          obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hwC
          let r := (i0.1 + 1) % 3
          have hrot := hcyc.rotate r
          set q' : Fin 3 ↪ Fin n := rotEmbed (by omega) q r
          have hlast : q' ⟨2, by omega⟩ = q i0 := by
            simp only [q', rotEmbed_apply, r]
            congr 1; apply Fin.ext; dsimp only
            fin_cases i0 <;> decide
          obtain ⟨pH, hpH, hpH0⟩ := exists_ham_path_start hm4 hHdeg hHcard haH
          obtain ⟨pfull, hpfull⟩ := concat_path3_path hCH (by omega) hrot.2.1 hpH (by rw [hlast, hpH0]; exact heG)
          exact hasRainbow_of_isPath c (by omega) pfull hpfull
        · left
          rw [Finset.not_nonempty_iff_eq_empty] at hbet
          have hle := edgesIn_card_le_choose_two G C
          rw [hCcard] at hle
          rw [hbet, Finset.card_empty, add_zero, hCcard]
          exact hle
      · -- Star case: ¬ G.Adj (q 0) (q 2)
        exact Or.inl (component_L3_star hm4 c hHdeg hHcard hCR hconn hdegR hno q hq hmax hK3)

lemma edges_out_le_card_or_rainbow {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hm4 : 4 ≤ 2 * k + t)
    (hn : 2 * (2 * k + t) ≤ n) (c : Coloring n) (hcol : L n (2 * k + t) < usedColors c)
    {H : Finset (Fin n)}
    (hHdeg : ∀ v ∈ H, 2 * k + t - 1 ≤ degIn (repGraph c) H v)
    (hHcard : H.card = 2 * (2 * k + t) - 3) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) ∨
      ((∀ w ∈ Hᶜ, degIn (repGraph c) H w ≤ 1) ∧
       (edgesIn (repGraph c) Hᶜ).card + (edgesBetween (repGraph c) Hᶜ H).card ≤ Hᶜ.card) := by
  set G := repGraph c
  set R := Hᶜ
  by_cases hrain : HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k))
  · exact Or.inl hrain
  · by_cases hdeg2 : ∃ w ∈ R, 2 ≤ degIn G H w
    · obtain ⟨w, hwR, hwdeg⟩ := hdeg2
      exact Or.inl (kill_of_R_deg_ge_two hk ht hm4 hn c hcol hHdeg hHcard (Finset.mem_compl.mp hwR) hwdeg)
    · push Not at hdeg2
      have hdegR : ∀ w ∈ R, degIn G H w ≤ 1 := fun w hw => by have := hdeg2 w hw; omega
      by_cases hexK2 : ∃ C : Finset (Fin n), C ⊆ R ∧
          (∀ a ∈ C, ∀ b ∈ R \ C, ¬ G.Adj a b) ∧
          C.card = 2 ∧ (edgesIn G C).card = 1 ∧ (edgesBetween G C H).card = 2
      · obtain ⟨C, hCR, hcl, hC2, hCe1, hCb2⟩ := hexK2
        rcases kill_of_K2_component hk ht hm4 hn c hcol hHdeg hHcard hCR hcl hdegR hC2 hCe1 hCb2 with
          h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨hdegR, h2⟩
      · right
        refine ⟨hdegR, ?_⟩
        have hstep : ∀ S : Finset (Fin n), S ⊆ R → (∀ a ∈ S, ∀ b ∈ R \ S, ¬ G.Adj a b) →
            (edgesIn G S).card + (edgesBetween G S H).card ≤ S.card := by
          intro S
          induction hcard : S.card using Nat.strong_induction_on generalizing S with
          | h sz ih =>
            intro hSR hScl
            by_cases hSne : S.Nonempty
            · obtain ⟨C, hCS, hCne, hCconn, hCclS⟩ := exists_connected_component G hSne
              have hCR : C ⊆ R := hCS.trans hSR
              have hCclR : ∀ a ∈ C, ∀ b ∈ R \ C, ¬ G.Adj a b := by
                intro a ha b hb
                by_cases hbS : b ∈ S
                · exact hCclS a ha b (Finset.mem_sdiff.mpr ⟨hbS, (Finset.mem_sdiff.mp hb).2⟩)
                · exact hScl a (hCS ha) b (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hb).1, hbS⟩)
              have hCbound : (edgesIn G C).card + (edgesBetween G C H).card ≤ C.card := by
                rcases component_bound_of_no_rainbow hk ht hm4 c hHdeg hHcard hCR hCne hCconn hdegR hrain with
                  h1 | ⟨h1, h2, h3⟩
                · exact h1
                · exact absurd ⟨C, hCR, hCclR, h1, h2, h3⟩ hexK2
              set D := S \ C
              have hDR : D ⊆ R := Finset.sdiff_subset.trans hSR
              have hDclR : ∀ a ∈ D, ∀ b ∈ R \ D, ¬ G.Adj a b := by
                intro a ha b hb hadj
                have haS := (Finset.mem_sdiff.mp ha).1
                have haC := (Finset.mem_sdiff.mp ha).2
                have hbR := (Finset.mem_sdiff.mp hb).1
                have hbD := (Finset.mem_sdiff.mp hb).2
                by_cases hbS : b ∈ S
                · have hbC : b ∈ C := by
                    by_contra hnotC
                    exact hbD (Finset.mem_sdiff.mpr ⟨hbS, hnotC⟩)
                  exact hCclS b hbC a ha hadj.symm
                · exact hScl a haS b (Finset.mem_sdiff.mpr ⟨hbR, hbS⟩) hadj
              have hDlt : D.card < sz := by
                have hsum : D.card + C.card = S.card := Finset.card_sdiff_add_card_eq_card hCS
                have hCpos := Finset.card_pos.mpr hCne
                omega
              have hDbound := ih D.card hDlt D rfl hDR hDclR
              have hbetCD : edgesBetween G C D = ∅ := by
                ext e
                simp only [edgesBetween, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
                  Finset.notMem_empty, iff_false, not_and, not_exists]
                rintro heG u hu v hv rfl
                exact hCclS u hu v hv heG
              have hunion : C ∪ D = S := Finset.union_sdiff_of_subset hCS
              have hdisjCD : Disjoint C D := Finset.disjoint_sdiff
              have h1 : (edgesIn G S).card = (edgesIn G C).card + (edgesIn G D).card := by
                rw [← hunion, edgesIn_union_disjoint G hdisjCD, hbetCD, Finset.card_empty, add_zero]
              have h2 : (edgesBetween G S H).card =
                  (edgesBetween G C H).card + (edgesBetween G D H).card := by
                rw [edgesBetween_card_eq_sum G (Finset.disjoint_of_subset_left hSR disjoint_compl_left),
                  ← hunion, Finset.sum_union hdisjCD,
                  ← edgesBetween_card_eq_sum G (Finset.disjoint_of_subset_left hCR disjoint_compl_left),
                  ← edgesBetween_card_eq_sum G (Finset.disjoint_of_subset_left hDR disjoint_compl_left)]
              have h3 : S.card = C.card + D.card := by
                rw [← hunion, Finset.card_union_of_disjoint hdisjCD]
              omega
            · rw [Finset.not_nonempty_iff_eq_empty] at hSne
              subst hSne
              simp [edgesIn_empty, edgesBetween_empty_left]
        exact hstep R (Finset.Subset.refl _) (fun _ _ _ hb => by simp at hb)

/-! ## Section 5: Case H.card = 2m - 3, Part 2 (Ore Resilience for m >= 7) -/

lemma mem_edgesIn_top {n : ℕ} {H : Finset (Fin n)} {x y : Fin n} :
    s(x, y) ∈ edgesIn (⊤ : SimpleGraph (Fin n)) H ↔ x ≠ y ∧ x ∈ H ∧ y ∈ H := by
  simp only [edgesIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    SimpleGraph.top_adj, Sym2.mem_iff]
  constructor
  · rintro ⟨hxy, hall⟩
    exact ⟨hxy, hall x (Or.inl rfl), hall y (Or.inr rfl)⟩
  · rintro ⟨hxy, hx, hy⟩
    exact ⟨hxy, fun u hu => by rcases hu with rfl | rfl <;> assumption⟩

lemma edgesIn_top_card {n : ℕ} (H : Finset (Fin n)) :
    (edgesIn (⊤ : SimpleGraph (Fin n)) H).card = H.card.choose 2 := by
  induction H using Finset.induction_on with
  | empty => simp [edgesIn_empty]
  | insert v S hv ih =>
    rw [edgesIn_insert (⊤ : SimpleGraph (Fin n)) hv, ih, Finset.card_insert_of_notMem hv,
      Nat.choose_succ_succ, Nat.choose_one_right]
    have hdeg : degIn (⊤ : SimpleGraph (Fin n)) S v = S.card := by
      unfold degIn
      have hfilt : nbrsIn (⊤ : SimpleGraph (Fin n)) S v = S := by
        ext w; simp only [mem_nbrsIn, SimpleGraph.top_adj, and_iff_left_iff_imp]
        intro hw hEq; exact hv (hEq ▸ hw)
      rw [hfilt]
    rw [hdeg]
    change S.card.choose 2 + S.card = S.card + S.card.choose 2
    omega

lemma degIn_sum_ge_of_miss {n : ℕ} (G : SimpleGraph (Fin n)) (H : Finset (Fin n))
    {u v : Fin n} (hu : u ∈ H) (hv : v ∈ H) (huv : u ≠ v) :
    2 * (H.card - 1) ≤ degIn G H u + degIn G H v + (H.card.choose 2 - (edgesIn G H).card) + 1 := by
  set nonE : Finset (Sym2 (Fin n)) := edgesIn (⊤ : SimpleGraph (Fin n)) H \ edgesIn G H
  have hsubE : edgesIn G H ⊆ edgesIn (⊤ : SimpleGraph (Fin n)) H := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have ⟨hxy, hall⟩ := Finset.mem_filter.mp he
      rw [SimpleGraph.mem_edgeFinset] at hxy
      exact mem_edgesIn_top.mpr ⟨G.ne_of_adj hxy, hall x (by simp), hall y (by simp)⟩
  have hnonE_card : nonE.card = H.card.choose 2 - (edgesIn G H).card := by
    have hs : nonE.card + (edgesIn G H).card = (edgesIn (⊤ : SimpleGraph (Fin n)) H).card :=
      Finset.card_sdiff_add_card_eq_card hsubE
    rw [edgesIn_top_card] at hs
    omega
  let Nu : Finset (Fin n) := (H.erase u).filter (fun w => ¬ G.Adj u w)
  let Nv : Finset (Fin n) := (H.erase v).filter (fun w => ¬ G.Adj v w)
  have hNu_card : Nu.card + degIn G H u = H.card - 1 := by
    have hdisj : Disjoint Nu (nbrsIn G (H.erase u) u) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_filter.mp h1).2 (mem_nbrsIn.mp h2).2
    have hunion : Nu ∪ nbrsIn G (H.erase u) u = H.erase u := by
      ext w; simp only [Finset.mem_union, Nu, mem_nbrsIn, Finset.mem_filter]
      tauto
    have hs := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem hu] at hs
    have hdu : (nbrsIn G (H.erase u) u).card = degIn G H u := degIn_erase_self G H u
    omega
  have hNv_card : Nv.card + degIn G H v = H.card - 1 := by
    have hdisj : Disjoint Nv (nbrsIn G (H.erase v) v) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_filter.mp h1).2 (mem_nbrsIn.mp h2).2
    have hunion : Nv ∪ nbrsIn G (H.erase v) v = H.erase v := by
      ext w; simp only [Finset.mem_union, Nv, mem_nbrsIn, Finset.mem_filter]
      tauto
    have hs := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem hv] at hs
    have hdv : (nbrsIn G (H.erase v) v).card = degIn G H v := degIn_erase_self G H v
    omega
  let Eu : Finset (Sym2 (Fin n)) := Nu.image (fun w => s(u, w))
  let Ev : Finset (Sym2 (Fin n)) := Nv.image (fun w => s(v, w))
  have hEu_card : Eu.card = Nu.card := by
    apply Finset.card_image_of_injOn
    intro w1 _ w2 _ h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  have hEv_card : Ev.card = Nv.card := by
    apply Finset.card_image_of_injOn
    intro w1 _ w2 _ h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  have hEu_sub : Eu ⊆ nonE := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
    have ⟨hwer, hnot⟩ := Finset.mem_filter.mp hw
    have ⟨hwu, hwH⟩ := Finset.mem_erase.mp hwer
    refine Finset.mem_sdiff.mpr ⟨mem_edgesIn_top.mpr ⟨hwu.symm, hu, hwH⟩, ?_⟩
    simp [edgesIn, SimpleGraph.mem_edgeFinset, hnot]
  have hEv_sub : Ev ⊆ nonE := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
    have ⟨hwer, hnot⟩ := Finset.mem_filter.mp hw
    have ⟨hwv, hwH⟩ := Finset.mem_erase.mp hwer
    refine Finset.mem_sdiff.mpr ⟨mem_edgesIn_top.mpr ⟨hwv.symm, hv, hwH⟩, ?_⟩
    simp [edgesIn, SimpleGraph.mem_edgeFinset, hnot]
  have hinter_sub : Eu ∩ Ev ⊆ {s(u, v)} := by
    intro e he
    obtain ⟨w1, _, h1⟩ := Finset.mem_image.mp (Finset.mem_inter.mp he).1
    obtain ⟨w2, _, h2⟩ := Finset.mem_image.mp (Finset.mem_inter.mp he).2
    rw [Finset.mem_singleton, ← h1]
    have h12 : s(u, w1) = s(v, w2) := h1.trans h2.symm
    rw [Sym2.eq_iff] at h12
    rcases h12 with ⟨heq, _⟩ | ⟨_, rfl⟩
    · exact absurd heq huv
    · rfl
  have hiu := Finset.card_union_add_card_inter Eu Ev
  have hun_le : (Eu ∪ Ev).card ≤ nonE.card := Finset.card_le_card (Finset.union_subset hEu_sub hEv_sub)
  have hint_le : (Eu ∩ Ev).card ≤ 1 := by
    calc (Eu ∩ Ev).card ≤ ({s(u, v)} : Finset (Sym2 (Fin n))).card := Finset.card_le_card hinter_sub
      _ = 1 := Finset.card_singleton _
  omega

lemma miss_le_of_nMax {n m : ℕ} (hm7 : 7 ≤ m) (hn : 2 * m ≤ n) (hn_max : n ≤ nMax m)
    (c : Coloring n) (hcol : L n m < usedColors c) {H : Finset (Fin n)}
    (hHcard : H.card = 2 * m - 3)
    (hout_le : (edgesIn (repGraph c) Hᶜ).card + (edgesBetween (repGraph c) Hᶜ H).card ≤ Hᶜ.card) :
    H.card.choose 2 - (edgesIn (repGraph c) H).card ≤ 2 * m - 9 := by
  have hRcard : Hᶜ.card = n - (2 * m - 3) := by rw [Finset.card_compl, Fintype.card_fin, hHcard]
  have huniv : Hᶜ ∪ H = Finset.univ := by ext x; simp; tauto
  have hsplit := edgesIn_union_disjoint (repGraph c) (disjoint_compl_left : Disjoint Hᶜ H)
  rw [huniv, edgesIn_univ, repGraph_edgeFinset_card] at hsplit
  have hclq := L_clique_le n m
  have hr_bound : Hᶜ.card - 2 ≤ 2 * m - 9 := by
    rw [hRcard]
    unfold nMax at hn_max
    split_ifs at hn_max with h1 h2
    · omega
    · omega
    · omega
  rw [hHcard]
  omega

lemma exists_H_path_avoid_color {n m : ℕ} (hm7 : 7 ≤ m) (c : Coloring n) {H : Finset (Fin n)}
    (hHcard : H.card = 2 * m - 3)
    (hmiss : H.card.choose 2 - (edgesIn (repGraph c) H).card ≤ 2 * m - 9)
    (γ : Fin (n.choose 2 + 1)) {b : Fin n} (hb : b ∈ H) :
    ∃ q : Fin (2 * m - 3) ↪ Fin n, IsPath (repGraph c) H q ∧ q ⟨0, by omega⟩ = b ∧
      ∀ i : ℕ, (hi : i + 1 < 2 * m - 3) → c s(q ⟨i, by omega⟩, q ⟨i + 1, hi⟩) ≠ γ := by
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun u v => (repGraph c).Adj u v ∧ c s(u, v) ≠ γ
      symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun u h => (repGraph c).loopless.irrefl u h.1⟩ }
  have hdeg_drop : ∀ u : Fin n, degIn (repGraph c) H u ≤ degIn G' H u + 1 := by
    intro u
    have hsub : nbrsIn G' H u ⊆ nbrsIn (repGraph c) H u := by
      intro w hw; exact mem_nbrsIn.mpr ⟨(mem_nbrsIn.mp hw).1, (mem_nbrsIn.mp hw).2.1⟩
    have hdiff_le : (nbrsIn (repGraph c) H u \ nbrsIn G' H u).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro w1 hw1 w2 hw2
      have ⟨hw1H, hadj1⟩ := mem_nbrsIn.mp (Finset.mem_sdiff.mp hw1).1
      have ⟨hw2H, hadj2⟩ := mem_nbrsIn.mp (Finset.mem_sdiff.mp hw2).1
      have hc1 : c s(u, w1) = γ := by
        by_contra hne; exact (Finset.mem_sdiff.mp hw1).2 (mem_nbrsIn.mpr ⟨hw1H, hadj1, hne⟩)
      have hc2 : c s(u, w2) = γ := by
        by_contra hne; exact (Finset.mem_sdiff.mp hw2).2 (mem_nbrsIn.mpr ⟨hw2H, hadj2, hne⟩)
      have hsym := repGraph_rainbow c hadj1 hadj2 (hc1.trans hc2.symm)
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    have hs := Finset.card_sdiff_add_card_eq_card hsub
    unfold degIn
    omega
  have hore' : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ G'.Adj u v → degIn G' H u + degIn G' H v ≥ H.card + 1 := by
    intro u hu v hv huv _
    have hsum := degIn_sum_ge_of_miss (repGraph c) H hu hv huv
    have hdu := hdeg_drop u
    have hdv := hdeg_drop v
    omega
  have hne : (H.erase b).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb]; omega)
  obtain ⟨t0, ht0⟩ := hne
  obtain ⟨p, hp, hp0, _⟩ :=
    ore_hamiltonian_connected (by omega) hore' hb (Finset.mem_of_mem_erase ht0) (Finset.mem_erase.mp ht0).1.symm
  let eCast : Fin (2 * m - 3) ≃ Fin H.card := (Fin.castOrderIso hHcard.symm).toEquiv
  let q : Fin (2 * m - 3) ↪ Fin n := eCast.toEmbedding.trans p
  refine ⟨q, ⟨fun i => hp.1 _, fun i hi => ?_⟩, ?_, fun i hi => ?_⟩
  · have h := hp.2 i (by omega)
    simpa [q, eCast, G'] using h.1
  · simpa [q, eCast] using hp0
  · have h := hp.2 i (by omega)
    simpa [q, eCast, G'] using h.2

lemma exists_H_erase_path {n m : ℕ} (hm7 : 7 ≤ m) (G : SimpleGraph (Fin n)) {H : Finset (Fin n)}
    (hHcard : H.card = 2 * m - 3)
    (hmiss : H.card.choose 2 - (edgesIn G H).card ≤ 2 * m - 9)
    {a b d : Fin n} (ha : a ∈ H) (hb : b ∈ H) (hd : d ∈ H)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ q : Fin (2 * m - 4) ↪ Fin n, IsPath G (H.erase d) q ∧
      q ⟨0, by omega⟩ = a ∧ q ⟨2 * m - 5, by omega⟩ = b := by
  set H' := H.erase d
  have hH'card : H'.card = 2 * m - 4 := by rw [Finset.card_erase_of_mem hd]; omega
  have hdeg_drop : ∀ u : Fin n, degIn G H u ≤ degIn G H' u + 1 := by
    intro u
    have hsub : nbrsIn G H' u ⊆ nbrsIn G H u := by
      intro w hw; exact mem_nbrsIn.mpr ⟨Finset.mem_of_mem_erase (mem_nbrsIn.mp hw).1, (mem_nbrsIn.mp hw).2⟩
    have hdiff_sub : nbrsIn G H u \ nbrsIn G H' u ⊆ {d} := by
      intro w hw
      have ⟨hwH, hadj⟩ := mem_nbrsIn.mp (Finset.mem_sdiff.mp hw).1
      rw [Finset.mem_singleton]
      by_contra hwd
      exact (Finset.mem_sdiff.mp hw).2 (mem_nbrsIn.mpr ⟨Finset.mem_erase.mpr ⟨hwd, hwH⟩, hadj⟩)
    have hdiff_le : (nbrsIn G H u \ nbrsIn G H' u).card ≤ 1 :=
      le_trans (Finset.card_le_card hdiff_sub) (by simp)
    have hs := Finset.card_sdiff_add_card_eq_card hsub
    unfold degIn
    omega
  have hore' : ∀ u ∈ H', ∀ v ∈ H', u ≠ v → ¬ G.Adj u v → degIn G H' u + degIn G H' v ≥ H'.card + 1 := by
    intro u hu v hv huv _
    have hsum := degIn_sum_ge_of_miss G H (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hv) huv
    have hdu := hdeg_drop u
    have hdv := hdeg_drop v
    omega
  have ha' : a ∈ H' := Finset.mem_erase.mpr ⟨had, ha⟩
  have hb' : b ∈ H' := Finset.mem_erase.mpr ⟨hbd, hb⟩
  obtain ⟨p, hp, hp0, hpL⟩ := ore_hamiltonian_connected (by omega) hore' ha' hb' hab
  let eCast : Fin (2 * m - 4) ≃ Fin H'.card := (Fin.castOrderIso hH'card.symm).toEquiv
  let q : Fin (2 * m - 4) ↪ Fin n := eCast.toEmbedding.trans p
  refine ⟨q, ⟨fun i => hp.1 _, fun i hi => ?_⟩, ?_, ?_⟩
  · simpa [q, eCast] using hp.2 i (by omega)
  · simpa [q, eCast] using hp0
  · have hf : eCast ⟨2 * m - 5, by omega⟩ = ⟨H'.card - 1, by omega⟩ :=
      Fin.ext (by simp [eCast, hH'card]; omega)
    change p (eCast ⟨2 * m - 5, by omega⟩) = b
    rw [hf]; exact hpL

/-! ## Section 6: Case H.card = 2m - 3, Part 3 (Cross-Edge Kill & Final Assembly) -/

lemma pick_two_distinct {α : Type*} {S : Finset α} (h : 2 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b :=
  Finset.one_lt_card.mp (by omega)

lemma pick_three_distinct {α : Type*} {S : Finset α} (h : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ d ∈ S, a ≠ b ∧ a ≠ d ∧ b ≠ d := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h2 : 2 ≤ (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb, d, hd, hbd⟩ := pick_two_distinct h2
  exact ⟨a, ha, b, Finset.mem_of_mem_erase hb, d, Finset.mem_of_mem_erase hd,
    (Finset.mem_erase.mp hb).1.symm, (Finset.mem_erase.mp hd).1.symm, hbd⟩

lemma mem_three_of_card_three {α : Type*} {S : Finset α} (hS : S.card = 3)
    {x y z : α} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∀ w ∈ S, w = x ∨ w = y ∨ w = z := by
  have hsub : ({x, y, z} : Finset α) ⊆ S := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hx
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hy
      · rw [Finset.mem_singleton.mp hw]; exact hz
  have hcard3 : ({x, y, z} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  have heq : ({x, y, z} : Finset α) = S := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro w hw
  rw [← heq] at hw
  simpa using hw

structure OutEnv (n k t : ℕ) (c : Coloring n) (H : Finset (Fin n)) : Prop where
  hH3 : 3 ≤ H.card
  hR3 : 3 ≤ Hᶜ.card
  hdegR : ∀ w ∈ Hᶜ, degIn (repGraph c) H w ≤ 1
  hEout_ge2 : 2 ≤ (edgesIn (repGraph c) Hᶜ ∪ edgesBetween (repGraph c) Hᶜ H).card
  hEout_ge3 : Hᶜ.card = 3 → 3 ≤ (edgesIn (repGraph c) Hᶜ ∪ edgesBetween (repGraph c) Hᶜ H).card
  hEout_inj : ∀ e1 ∈ edgesIn (repGraph c) Hᶜ ∪ edgesBetween (repGraph c) Hᶜ H,
    ∀ e2 ∈ edgesIn (repGraph c) Hᶜ ∪ edgesBetween (repGraph c) Hᶜ H, e1 ≠ e2 → c e1 ≠ c e2
  kill_pair : ∀ {z x y b : Fin n}, z ∈ Hᶜ → x ∈ Hᶜ → y ∈ Hᶜ → b ∈ H →
    z ≠ x → z ≠ y → x ≠ y → c s(z, b) ≠ c s(x, y) →
    (c s(x, y) ∈ (edgesIn (repGraph c) Hᶜ ∪ edgesBetween (repGraph c) Hᶜ H).image c ∨
     c s(z, b) ∈ (edgesIn (repGraph c) Hᶜ ∪ edgesBetween (repGraph c) Hᶜ H).image c) →
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k))
  kill_three : ∀ {x y z a b d : Fin n},
    x ∈ Hᶜ → y ∈ Hᶜ → z ∈ Hᶜ → x ≠ y → x ≠ z → y ≠ z →
    a ∈ H → b ∈ H → d ∈ H → a ≠ b → a ≠ d → b ≠ d →
    c s(x, a) ∈ (edgesIn (repGraph c) Hᶜ ∪ edgesBetween (repGraph c) Hᶜ H).image c →
    c s(y, b) ∈ (edgesIn (repGraph c) Hᶜ ∪ edgesBetween (repGraph c) Hᶜ H).image c →
    c s(z, d) ∈ (edgesIn (repGraph c) Hᶜ ∪ edgesBetween (repGraph c) Hᶜ H).image c →
    c s(x, a) ≠ c s(y, b) → c s(x, a) ≠ c s(z, d) → c s(y, b) ≠ c s(z, d) →
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k))

lemma kill_shared_R_edges {n k t : ℕ} {c : Coloring n} {H : Finset (Fin n)}
    (env : OutEnv n k t c H) {x y z : Fin n}
    (hx : x ∈ Hᶜ) (hy : y ∈ Hᶜ) (hz : z ∈ Hᶜ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxy_in : s(x, y) ∈ edgesIn (repGraph c) Hᶜ ∪ edgesBetween (repGraph c) Hᶜ H)
    (hxz_in : s(x, z) ∈ edgesIn (repGraph c) Hᶜ ∪ edgesBetween (repGraph c) Hᶜ H)
    (hrest : ∀ w ∈ Hᶜ, w ≠ x → w ≠ y → ∀ b ∈ H, c s(w, b) = c s(x, y)) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  let G := repGraph c
  let R := Hᶜ
  let E_out := edgesIn G R ∪ edgesBetween G R H
  have hR_eq : R.card = Hᶜ.card := rfl
  have hR3 : 3 ≤ R.card := env.hR3
  have hH3 : 3 ≤ H.card := env.hH3
  have hEout3 : R.card = 3 → 3 ≤ E_out.card := env.hEout_ge3
  have hne_edges : s(x, y) ≠ s(x, z) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hyz h2
    · exact hxz h1
  have hαβ : c s(x, y) ≠ c s(x, z) := env.hEout_inj _ hxy_in _ hxz_in hne_edges
  have hα_in : c s(x, y) ∈ E_out.image c := Finset.mem_image_of_mem c hxy_in
  have hβ_in : c s(x, z) ∈ E_out.image c := Finset.mem_image_of_mem c hxz_in
  by_cases hy_diff : ∃ b ∈ H, c s(y, b) ≠ c s(x, z)
  · obtain ⟨b, hb, hneq⟩ := hy_diff
    exact env.kill_pair hy hx hz hb hxy.symm hyz hxz hneq (Or.inl hβ_in)
  · push Not at hy_diff
    by_cases hr4 : 4 ≤ R.card
    · have hne4 : (((R.erase x).erase y).erase z).Nonempty := by
        apply Finset.card_pos.mp
        have hxR : x ∈ R := hx
        have hy' : y ∈ R.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
        have hz' : z ∈ (R.erase x).erase y := Finset.mem_erase.mpr ⟨hyz.symm, Finset.mem_erase.mpr ⟨hxz.symm, hz⟩⟩
        rw [Finset.card_erase_of_mem hz', Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hxR]
        omega
      obtain ⟨w, hw⟩ := hne4
      have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
      have hwy : w ≠ y := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
      have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))).1
      have hwR : w ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
      have hwb : c s(w, b) = c s(x, y) := hrest w hwR hwx hwy b hb
      exact env.kill_pair hwR hx hz hb hwx hwz hxz (by rw [hwb]; exact hαβ) (Or.inl hβ_in)
    · have hr3 : R.card = 3 := by omega
      have hE3 := hEout3 hr3
      have hne3 : ((E_out.erase s(x, y)).erase s(x, z)).Nonempty := by
        apply Finset.card_pos.mp
        have h1 : s(x, y) ∈ E_out := hxy_in
        have h2 : s(x, z) ∈ E_out.erase s(x, y) := Finset.mem_erase.mpr ⟨hne_edges.symm, hxz_in⟩
        rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]; omega
      obtain ⟨e3, he3⟩ := hne3
      have he3_2 : e3 ≠ s(x, z) := (Finset.mem_erase.mp he3).1
      have he3_1 : e3 ≠ s(x, y) := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he3)).1
      have he3_in : e3 ∈ E_out := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he3)
      have hδ_in : c e3 ∈ E_out.image c := Finset.mem_image_of_mem c he3_in
      have hδα : c e3 ≠ c s(x, y) := env.hEout_inj _ he3_in _ hxy_in he3_1
      have hδβ : c e3 ≠ c s(x, z) := env.hEout_inj _ he3_in _ hxz_in he3_2
      rcases Finset.mem_union.mp he3_in with he3R | he3B
      · have he3_eq : e3 = s(y, z) := by
          induction e3 using Sym2.ind with
          | _ u v =>
            have ⟨huvG, hall⟩ := Finset.mem_filter.mp he3R
            rw [SimpleGraph.mem_edgeFinset] at huvG
            have huv_ne : u ≠ v := G.ne_of_adj huvG
            have hu3 := mem_three_of_card_three hr3 hx hy hz hxy hxz hyz u (hall u (by simp))
            have hv3 := mem_three_of_card_three hr3 hx hy hz hxy hxz hyz v (hall v (by simp))
            rcases hu3 with rfl | rfl | rfl <;> rcases hv3 with rfl | rfl | rfl
            · exact absurd rfl huv_ne
            · exact absurd rfl he3_1
            · exact absurd rfl he3_2
            · exact absurd Sym2.eq_swap he3_1
            · exact absurd rfl huv_ne
            · rfl
            · exact absurd Sym2.eq_swap he3_2
            · exact Sym2.eq_swap
            · exact absurd rfl huv_ne
        rw [he3_eq] at hδ_in hδα hδβ
        by_cases hx_diff : ∃ b ∈ H, c s(x, b) ≠ c s(y, z)
        · obtain ⟨b, hb, hneq⟩ := hx_diff
          exact env.kill_pair hx hy hz hb hxy hxz hyz hneq (Or.inl hδ_in)
        · push Not at hx_diff
          obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := pick_three_distinct env.hH3
          exact env.kill_three hx hy hz hxy hxz hyz ha hb hd hab had hbd
            (by rw [hx_diff a ha]; exact hδ_in)
            (by rw [hy_diff b hb]; exact hβ_in)
            (by rw [hrest z hz hxz.symm hyz.symm d hd]; exact hα_in)
            (by rw [hx_diff a ha, hy_diff b hb]; exact hδβ)
            (by rw [hx_diff a ha, hrest z hz hxz.symm hyz.symm d hd]; exact hδα)
            (by rw [hy_diff b hb, hrest z hz hxz.symm hyz.symm d hd]; exact hαβ.symm)
      · obtain ⟨_, w, hwR, b0, hb0H, he3_eq⟩ := Finset.mem_filter.mp he3B
        rw [he3_eq] at hδ_in hδα hδβ
        have hw3 := mem_three_of_card_three hr3 hx hy hz hxy hxz hyz w hwR
        rcases hw3 with hwx | hwy | hwz
        · rw [hwx] at hδ_in hδα hδβ
          have h2er : 2 ≤ (H.erase b0).card := by rw [Finset.card_erase_of_mem hb0H]; have := env.hH3; omega
          obtain ⟨b1, hb1, b2, hb2, hb12⟩ := pick_two_distinct h2er
          have hb1H := Finset.mem_of_mem_erase hb1
          have hb2H := Finset.mem_of_mem_erase hb2
          exact env.kill_three hx hy hz hxy hxz hyz hb0H hb1H hb2H
            (Finset.mem_erase.mp hb1).1.symm (Finset.mem_erase.mp hb2).1.symm hb12
            hδ_in
            (by rw [hy_diff b1 hb1H]; exact hβ_in)
            (by rw [hrest z hz hxz.symm hyz.symm b2 hb2H]; exact hα_in)
            (by rw [hy_diff b1 hb1H]; exact hδβ)
            (by rw [hrest z hz hxz.symm hyz.symm b2 hb2H]; exact hδα)
            (by rw [hy_diff b1 hb1H, hrest z hz hxz.symm hyz.symm b2 hb2H]; exact hαβ.symm)
        · rw [hwy] at hδβ; exact absurd (hy_diff b0 hb0H) hδβ
        · rw [hwz] at hδα; exact absurd (hrest z hz hxz.symm hyz.symm b0 hb0H) hδα

lemma kill_single_R_edge {n k t : ℕ} {c : Coloring n} {H : Finset (Fin n)}
    (env : OutEnv n k t c H) {x y b0 : Fin n}
    (hx : x ∈ Hᶜ) (hy : y ∈ Hᶜ) (hb0 : b0 ∈ H) (hxy : x ≠ y)
    (hxy_in : s(x, y) ∈ edgesIn (repGraph c) Hᶜ ∪ edgesBetween (repGraph c) Hᶜ H)
    (hxb0_in : s(x, b0) ∈ edgesBetween (repGraph c) Hᶜ H)
    (huniqR : ∀ e ∈ edgesIn (repGraph c) Hᶜ, e = s(x, y))
    (hrest : ∀ w ∈ Hᶜ, w ≠ x → w ≠ y → ∀ b ∈ H, c s(w, b) = c s(x, y)) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  let G := repGraph c
  let R := Hᶜ
  let E_out := edgesIn G R ∪ edgesBetween G R H
  have hR3 : 3 ≤ R.card := env.hR3
  have hH3 : 3 ≤ H.card := env.hH3
  have hEout3 : R.card = 3 → 3 ≤ E_out.card := env.hEout_ge3
  have hdegR : ∀ w ∈ R, degIn G H w ≤ 1 := env.hdegR
  have hxR : x ∈ R := hx
  have hxy_E : s(x, y) ∈ E_out := hxy_in
  have hxb0_out : s(x, b0) ∈ E_out := Finset.mem_union_right _ hxb0_in
  have hne12 : s(x, y) ≠ s(x, b0) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Finset.mem_compl.mp hy (h2 ▸ hb0)
    · exact Finset.mem_compl.mp hx (h1 ▸ hb0)
  have hαβ : c s(x, y) ≠ c s(x, b0) := env.hEout_inj _ hxy_in _ hxb0_out hne12
  have hα_in : c s(x, y) ∈ E_out.image c := Finset.mem_image_of_mem c hxy_in
  have hβ_in : c s(x, b0) ∈ E_out.image c := Finset.mem_image_of_mem c hxb0_out
  have hne_z : ((R.erase x).erase y).Nonempty := by
    apply Finset.card_pos.mp
    have hy' : y ∈ R.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hxR]; omega
  obtain ⟨z, hz⟩ := hne_z
  have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
  have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
  have hzR : z ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
  by_cases hyz_diff : c s(y, z) ≠ c s(x, b0)
  · exact env.kill_pair hx hy hzR hb0 hxy hzx.symm hzy.symm hyz_diff.symm (Or.inr hβ_in)
  · push Not at hyz_diff
    by_cases hr4 : 4 ≤ R.card
    · have hne4 : (((R.erase x).erase y).erase z).Nonempty := by
        apply Finset.card_pos.mp
        have hy' : y ∈ R.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
        rw [Finset.card_erase_of_mem hz, Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hxR]
        omega
      obtain ⟨z2, hz2⟩ := hne4
      have hz2z : z2 ≠ z := (Finset.mem_erase.mp hz2).1
      have hz2y : z2 ≠ y := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz2)).1
      have hz2x : z2 ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz2))).1
      have hz2R : z2 ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz2))
      have hzb0 : c s(z, b0) = c s(x, y) := hrest z hzR hzx hzy b0 hb0
      by_cases hcmp : c s(y, z2) ≠ c s(x, y)
      · exact env.kill_pair hzR hy hz2R hb0 hzy hz2z.symm hz2y.symm
          (by rw [hzb0]; exact hcmp.symm) (Or.inr (by rw [hzb0]; exact hα_in))
      · push Not at hcmp
        exact env.kill_pair hx hy hz2R hb0 hxy hz2x.symm hz2y.symm
          (by rw [hcmp]; exact hαβ.symm) (Or.inr hβ_in)
    · have hr3 : R.card = 3 := by omega
      have hE3 := hEout3 hr3
      have hne3 : ((E_out.erase s(x, y)).erase s(x, b0)).Nonempty := by
        apply Finset.card_pos.mp
        have h2 : s(x, b0) ∈ E_out.erase s(x, y) := Finset.mem_erase.mpr ⟨hne12.symm, hxb0_out⟩
        rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem hxy_E]; omega
      obtain ⟨e3, he3⟩ := hne3
      have he3_2 : e3 ≠ s(x, b0) := (Finset.mem_erase.mp he3).1
      have he3_1 : e3 ≠ s(x, y) := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he3)).1
      have he3_in : e3 ∈ E_out := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he3)
      have hδ_in : c e3 ∈ E_out.image c := Finset.mem_image_of_mem c he3_in
      have hδα : c e3 ≠ c s(x, y) := env.hEout_inj _ he3_in _ hxy_in he3_1
      have hδβ : c e3 ≠ c s(x, b0) := env.hEout_inj _ he3_in _ hxb0_out he3_2
      have he3B : e3 ∈ edgesBetween G R H := by
        rcases Finset.mem_union.mp he3_in with h1 | h2
        · exact absurd (huniqR e3 h1) he3_1
        · exact h2
      obtain ⟨he3G, w', hw'R, b1, hb1H, he3_eq⟩ := Finset.mem_filter.mp he3B
      rw [he3_eq] at he3G he3_2 hδ_in hδα hδβ
      rw [SimpleGraph.mem_edgeFinset] at he3G
      have hw'3 := mem_three_of_card_three hr3 hx hy hzR hxy hzx.symm hzy.symm w' hw'R
      rcases hw'3 with hwx | hwy | hwz
      · exfalso
        rw [hwx] at he3G he3_2
        have hxb0G : G.Adj x b0 := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp hxb0_in).1
        have hb10 : b1 ≠ b0 := fun h => he3_2 (by rw [h])
        have hcard2 : 2 ≤ degIn G H x := by
          unfold degIn
          have hsub : ({b0, b1} : Finset (Fin n)) ⊆ nbrsIn G H x := by
            intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu
            · exact mem_nbrsIn.mpr ⟨hb0, hxb0G⟩
            · rw [Finset.mem_singleton.mp hu]; exact mem_nbrsIn.mpr ⟨hb1H, he3G⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair hb10.symm] at hle; exact hle
        have := hdegR x hxR; omega
      · rw [hwy] at hδ_in hδα hδβ
        by_cases hb01 : b0 ≠ b1
        · have hne_b2 : ((H.erase b0).erase b1).Nonempty := by
            apply Finset.card_pos.mp
            have h1 : b1 ∈ H.erase b0 := Finset.mem_erase.mpr ⟨hb01.symm, hb1H⟩
            rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hb0]; have := env.hH3; omega
          obtain ⟨b2, hb2⟩ := hne_b2
          have hb21 : b2 ≠ b1 := (Finset.mem_erase.mp hb2).1
          have hb20 : b2 ≠ b0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb2)).1
          have hb2H : b2 ∈ H := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb2)
          exact env.kill_three hx hy hzR hxy hzx.symm hzy.symm hb0 hb1H hb2H hb01 hb20.symm hb21.symm
            hβ_in hδ_in (by rw [hrest z hzR hzx hzy b2 hb2H]; exact hα_in)
            hδβ.symm (by rw [hrest z hzR hzx hzy b2 hb2H]; exact hαβ.symm)
            (by rw [hrest z hzR hzx hzy b2 hb2H]; exact hδα)
        · push Not at hb01
          rw [← hb01] at hδ_in hδα hδβ
          have h2er : 2 ≤ (H.erase b0).card := by rw [Finset.card_erase_of_mem hb0]; have := env.hH3; omega
          obtain ⟨b', hb', b2, hb2, hb'2⟩ := pick_two_distinct h2er
          have hb'0 : b' ≠ b0 := (Finset.mem_erase.mp hb').1
          have hb20 : b2 ≠ b0 := (Finset.mem_erase.mp hb2).1
          have hb'H : b' ∈ H := Finset.mem_of_mem_erase hb'
          have hb2H : b2 ∈ H := Finset.mem_of_mem_erase hb2
          by_cases hxb' : c s(x, b') ≠ c s(x, b0)
          · exact env.kill_pair hx hy hzR hb'H hxy hzx.symm hzy.symm
              (by rw [hyz_diff]; exact hxb') (Or.inl (by rw [hyz_diff]; exact hβ_in))
          · push Not at hxb'
            exact env.kill_three hx hy hzR hxy hzx.symm hzy.symm hb'H hb0 hb2H hb'0 hb'2 hb20.symm
              (by rw [hxb']; exact hβ_in) hδ_in
              (by rw [hrest z hzR hzx hzy b2 hb2H]; exact hα_in)
              (by rw [hxb']; exact hδβ.symm)
              (by rw [hxb', hrest z hzR hzx hzy b2 hb2H]; exact hαβ.symm)
              (by rw [hrest z hzR hzx hzy b2 hb2H]; exact hδα)
      · rw [hwz] at hδα; exact absurd (hrest z hzR hzx hzy b1 hb1H) hδα

lemma cross_edge_kill_caseA {n k t : ℕ} {c : Coloring n} {H : Finset (Fin n)}
    (env : OutEnv n k t c H) (hA : (edgesIn (repGraph c) Hᶜ).Nonempty) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  let G := repGraph c
  let R := Hᶜ
  let E_out := edgesIn G R ∪ edgesBetween G R H
  have hEout2 : 2 ≤ E_out.card := env.hEout_ge2
  obtain ⟨e1, he1⟩ := hA
  induction e1 using Sym2.ind with
  | _ x y =>
    have ⟨hxyG, hall1⟩ := Finset.mem_filter.mp he1
    rw [SimpleGraph.mem_edgeFinset] at hxyG
    have hx : x ∈ R := hall1 x (by simp)
    have hy : y ∈ R := hall1 y (by simp)
    have hxy : x ≠ y := G.ne_of_adj hxyG
    have hxy_out : s(x, y) ∈ E_out := Finset.mem_union_left _ he1
    have hα_in : c s(x, y) ∈ E_out.image c := Finset.mem_image_of_mem c hxy_out
    have hswap_xy : s(y, x) = s(x, y) := Sym2.eq_swap
    by_cases hrest_fail : ∃ z ∈ R, z ≠ x ∧ z ≠ y ∧ ∃ b ∈ H, c s(z, b) ≠ c s(x, y)
    · obtain ⟨z, hz, hzx, hzy, b, hb, hneq⟩ := hrest_fail
      exact env.kill_pair hz hx hy hb hzx hzy hxy hneq (Or.inl hα_in)
    · push Not at hrest_fail
      have hrest : ∀ z ∈ R, z ≠ x → z ≠ y → ∀ b ∈ H, c s(z, b) = c s(x, y) := hrest_fail
      by_cases hA1 : ∃ e2 ∈ edgesIn G R, e2 ≠ s(x, y)
      · obtain ⟨e2, he2, he2_ne⟩ := hA1
        induction e2 using Sym2.ind with
        | _ u v =>
          have ⟨huvG, hall2⟩ := Finset.mem_filter.mp he2
          rw [SimpleGraph.mem_edgeFinset] at huvG
          have hu : u ∈ R := hall2 u (by simp)
          have hv : v ∈ R := hall2 v (by simp)
          have huv : u ≠ v := G.ne_of_adj huvG
          have huv_out : s(u, v) ∈ E_out := Finset.mem_union_left _ he2
          have hβ_in : c s(u, v) ∈ E_out.image c := Finset.mem_image_of_mem c huv_out
          have hαβ : c s(x, y) ≠ c s(u, v) := env.hEout_inj _ hxy_out _ huv_out he2_ne.symm
          by_cases hux : u = x
          · subst hux
            have hvy : v ≠ y := fun h => he2_ne (by rw [h])
            exact kill_shared_R_edges env hx hy hv hxy huv hvy.symm hxy_out huv_out hrest
          · by_cases huy : u = y
            · subst huy
              have hvx : v ≠ x := fun h => he2_ne (by rw [h, Sym2.eq_swap])
              exact kill_shared_R_edges env hy hx hv hxy.symm huv hvx.symm
                (by rw [hswap_xy]; exact hxy_out) huv_out
                (fun w hw hwy hwx b hb => by rw [hswap_xy]; exact hrest w hw hwx hwy b hb)
            · by_cases hvx : v = x
              · subst hvx
                exact kill_shared_R_edges env hx hy hu hxy huv.symm (Ne.symm huy) hxy_out
                  (by rw [Sym2.eq_swap]; exact huv_out) hrest
              · by_cases hvy : v = y
                · subst hvy
                  exact kill_shared_R_edges env hy hx hu hxy.symm huv.symm (Ne.symm hux)
                    (by rw [hswap_xy]; exact hxy_out) (by rw [Sym2.eq_swap]; exact huv_out)
                    (fun w hw hwy hwx b hb => by rw [hswap_xy]; exact hrest w hw hwx hwy b hb)
                · by_cases hx_diff : ∃ b ∈ H, c s(x, b) ≠ c s(u, v)
                  · obtain ⟨b, hb, hneq⟩ := hx_diff
                    exact env.kill_pair hx hu hv hb (Ne.symm hux) (Ne.symm hvx) huv hneq (Or.inl hβ_in)
                  · push Not at hx_diff
                    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by have := env.hH3; omega : 0 < H.card)
                    have hub : c s(u, b) = c s(x, y) := hrest u hu hux huy b hb
                    have hxb : c s(x, b) = c s(u, v) := hx_diff b hb
                    by_cases hcmp : c s(y, v) ≠ c s(x, y)
                    · exact env.kill_pair hu hy hv hb huy huv (Ne.symm hvy)
                        (by rw [hub]; exact hcmp.symm) (Or.inr (by rw [hub]; exact hα_in))
                    · push Not at hcmp
                      exact env.kill_pair hx hy hv hb hxy (Ne.symm hvx) (Ne.symm hvy)
                        (by rw [hxb, hcmp]; exact hαβ.symm) (Or.inr (by rw [hxb]; exact hβ_in))
      · push Not at hA1
        have hne_e2 : (E_out.erase s(x, y)).Nonempty := by
          apply Finset.card_pos.mp; rw [Finset.card_erase_of_mem hxy_out]; omega
        obtain ⟨e2, he2⟩ := hne_e2
        have he2_ne : e2 ≠ s(x, y) := (Finset.mem_erase.mp he2).1
        have he2_out : e2 ∈ E_out := Finset.mem_of_mem_erase he2
        have he2B : e2 ∈ edgesBetween G R H := by
          rcases Finset.mem_union.mp he2_out with h1 | h2
          · exact absurd (hA1 e2 h1) he2_ne
          · exact h2
        obtain ⟨_, w, hwR, b0, hb0H, he2_eq⟩ := Finset.mem_filter.mp he2B
        rw [he2_eq] at he2_out he2_ne he2B
        have hαβ : c s(w, b0) ≠ c s(x, y) := env.hEout_inj _ he2_out _ hxy_out he2_ne
        by_cases hwx : w = x
        · rw [hwx] at he2B
          exact kill_single_R_edge env hx hy hb0H hxy hxy_out he2B hA1 hrest
        · by_cases hwy : w = y
          · rw [hwy] at he2B
            exact kill_single_R_edge env hy hx hb0H hxy.symm
              (by rw [hswap_xy]; exact hxy_out) he2B
              (fun e he => by rw [hswap_xy]; exact hA1 e he)
              (fun z hz hzy hzx b hb => by rw [hswap_xy]; exact hrest z hz hzx hzy b hb)
          · exact absurd (hrest w hwR hwx hwy b0 hb0H) hαβ

lemma cross_edge_kill_caseB {n k t : ℕ} {c : Coloring n} {H : Finset (Fin n)}
    (env : OutEnv n k t c H) (hB : edgesIn (repGraph c) Hᶜ = ∅) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  let G := repGraph c
  let R := Hᶜ
  let E_out := edgesIn G R ∪ edgesBetween G R H
  have hR3 : 3 ≤ R.card := env.hR3
  have hH3 : 3 ≤ H.card := env.hH3
  have hEout2 : 2 ≤ E_out.card := env.hEout_ge2
  have hEout3 : R.card = 3 → 3 ≤ E_out.card := env.hEout_ge3
  have hdegR : ∀ w ∈ R, degIn G H w ≤ 1 := env.hdegR
  have hEout_eq : E_out = edgesBetween G R H := by simp [E_out, G, R, hB]
  obtain ⟨e1, he1, e2, he2, he12⟩ := pick_two_distinct hEout2
  have he1B : e1 ∈ edgesBetween G R H := hEout_eq ▸ he1
  have he2B : e2 ∈ edgesBetween G R H := hEout_eq ▸ he2
  obtain ⟨he1G, x, hx, a, ha, he1_eq⟩ := Finset.mem_filter.mp he1B
  obtain ⟨he2G, y, hy, b, hb, he2_eq⟩ := Finset.mem_filter.mp he2B
  rw [he1_eq] at he1 he1G he12
  rw [he2_eq] at he2 he2G he12
  rw [SimpleGraph.mem_edgeFinset] at he1G he2G
  have hα_in : c s(x, a) ∈ E_out.image c := Finset.mem_image_of_mem c he1
  have hβ_in : c s(y, b) ∈ E_out.image c := Finset.mem_image_of_mem c he2
  have hαβ : c s(x, a) ≠ c s(y, b) := env.hEout_inj _ he1 _ he2 he12
  have hxy : x ≠ y := by
    intro hEq; subst hEq
    have hab : a ≠ b := fun h => he12 (by rw [h])
    have hcard2 : 2 ≤ degIn G H x := by
      unfold degIn
      have hsub : ({a, b} : Finset (Fin n)) ⊆ nbrsIn G H x := by
        intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu
        · exact mem_nbrsIn.mpr ⟨ha, he1G⟩
        · rw [Finset.mem_singleton.mp hu]; exact mem_nbrsIn.mpr ⟨hb, he2G⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hab] at hle; exact hle
    have := hdegR x hx; omega
  have hne_z : ((R.erase x).erase y).Nonempty := by
    apply Finset.card_pos.mp
    have hy' : y ∈ R.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx]; omega
  obtain ⟨z, hz⟩ := hne_z
  have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
  have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
  have hzR : z ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
  by_cases hyz_diff : c s(y, z) ≠ c s(x, a)
  · exact env.kill_pair hx hy hzR ha hxy hzx.symm hzy.symm hyz_diff.symm (Or.inr hα_in)
  · by_cases hxz_diff : c s(x, z) ≠ c s(y, b)
    · exact env.kill_pair hy hx hzR hb hxy.symm hzy.symm hzx.symm hxz_diff.symm (Or.inr hβ_in)
    · push Not at hyz_diff hxz_diff
      by_cases hr4 : 4 ≤ R.card
      · have hne4 : (((R.erase x).erase y).erase z).Nonempty := by
          apply Finset.card_pos.mp
          have hy' : y ∈ R.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
          rw [Finset.card_erase_of_mem hz, Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx]
          omega
        obtain ⟨w, hw⟩ := hne4
        have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
        have hwy : w ≠ y := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
        have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))).1
        have hwR : w ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
        by_cases hcmp : c s(z, w) ≠ c s(x, a)
        · exact env.kill_pair hx hzR hwR ha hzx.symm hwx.symm hwz.symm hcmp.symm (Or.inr hα_in)
        · push Not at hcmp
          exact env.kill_pair hy hzR hwR hb hzy.symm hwy.symm hwz.symm
            (by rw [hcmp]; exact hαβ.symm) (Or.inr hβ_in)
      · have hr3 : R.card = 3 := by omega
        have hE3 := hEout3 hr3
        have hne3 : ((E_out.erase s(x, a)).erase s(y, b)).Nonempty := by
          apply Finset.card_pos.mp
          have h2 : s(y, b) ∈ E_out.erase s(x, a) := Finset.mem_erase.mpr ⟨he12.symm, he2⟩
          rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem he1]; omega
        obtain ⟨e3, he3⟩ := hne3
        have he3_2 : e3 ≠ s(y, b) := (Finset.mem_erase.mp he3).1
        have he3_1 : e3 ≠ s(x, a) := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he3)).1
        have he3_out : e3 ∈ E_out := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he3)
        have hδ_in : c e3 ∈ E_out.image c := Finset.mem_image_of_mem c he3_out
        have hδα : c e3 ≠ c s(x, a) := env.hEout_inj _ he3_out _ he1 he3_1
        have hδβ : c e3 ≠ c s(y, b) := env.hEout_inj _ he3_out _ he2 he3_2
        have he3B : e3 ∈ edgesBetween G R H := hEout_eq ▸ he3_out
        obtain ⟨he3G, w, hwR, d, hdH, he3_eq⟩ := Finset.mem_filter.mp he3B
        rw [he3_eq] at he3G he3_1 he3_2 hδ_in hδα hδβ
        rw [SimpleGraph.mem_edgeFinset] at he3G
        have hw3 := mem_three_of_card_three hr3 hx hy hzR hxy hzx.symm hzy.symm w hwR
        rcases hw3 with hwx | hwy | hwz
        · exfalso
          rw [hwx] at he3G he3_1
          have hda : d ≠ a := fun h => he3_1 (by rw [h])
          have hcard2 : 2 ≤ degIn G H x := by
            unfold degIn
            have hsub : ({a, d} : Finset (Fin n)) ⊆ nbrsIn G H x := by
              intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu
              · exact mem_nbrsIn.mpr ⟨ha, he1G⟩
              · rw [Finset.mem_singleton.mp hu]; exact mem_nbrsIn.mpr ⟨hdH, he3G⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_pair hda.symm] at hle; exact hle
          have := hdegR x hx; omega
        · exfalso
          rw [hwy] at he3G he3_2
          have hdb : d ≠ b := fun h => he3_2 (by rw [h])
          have hcard2 : 2 ≤ degIn G H y := by
            unfold degIn
            have hsub : ({b, d} : Finset (Fin n)) ⊆ nbrsIn G H y := by
              intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu
              · exact mem_nbrsIn.mpr ⟨hb, he2G⟩
              · rw [Finset.mem_singleton.mp hu]; exact mem_nbrsIn.mpr ⟨hdH, he3G⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_pair hdb.symm] at hle; exact hle
          have := hdegR y hy; omega
        · rw [hwz] at hδ_in hδα hδβ
          have h2er : 2 ≤ (H.erase d).card := by rw [Finset.card_erase_of_mem hdH]; have := env.hH3; omega
          obtain ⟨a', ha', b', hb', ha'b'⟩ := pick_two_distinct h2er
          have ha'd : a' ≠ d := (Finset.mem_erase.mp ha').1
          have hb'd : b' ≠ d := (Finset.mem_erase.mp hb').1
          have ha'H : a' ∈ H := Finset.mem_of_mem_erase ha'
          have hb'H : b' ∈ H := Finset.mem_of_mem_erase hb'
          by_cases hxa' : c s(x, a') ≠ c s(x, a)
          · exact env.kill_pair hx hy hzR ha'H hxy hzx.symm hzy.symm
              (by rw [hyz_diff]; exact hxa') (Or.inl (by rw [hyz_diff]; exact hα_in))
          · by_cases hyb' : c s(y, b') ≠ c s(y, b)
            · exact env.kill_pair hy hx hzR hb'H hxy.symm hzy.symm hzx.symm
                (by rw [hxz_diff]; exact hyb') (Or.inl (by rw [hxz_diff]; exact hβ_in))
            · push Not at hxa' hyb'
              exact env.kill_three hx hy hzR hxy hzx.symm hzy.symm ha'H hb'H hdH ha'b' ha'd hb'd
                (by rw [hxa']; exact hα_in) (by rw [hyb']; exact hβ_in) hδ_in
                (by rw [hxa', hyb']; exact hαβ)
                (by rw [hxa']; exact hδα.symm)
                (by rw [hyb']; exact hδβ.symm)

lemma cross_edge_kill_m_ge_7 {n k t : ℕ} (ht : 1 ≤ t) (hm7 : 7 ≤ 2 * k + t)
    (hn : 2 * (2 * k + t) ≤ n) (hn_max : n ≤ nMax (2 * k + t))
    (c : Coloring n) (hcol : L n (2 * k + t) < usedColors c)
    {H : Finset (Fin n)} (hHcard : H.card = 2 * (2 * k + t) - 3)
    (hdegR : ∀ w ∈ Hᶜ, degIn (repGraph c) H w ≤ 1)
    (hout_le : (edgesIn (repGraph c) Hᶜ).card + (edgesBetween (repGraph c) Hᶜ H).card ≤ Hᶜ.card) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  let m := 2 * k + t
  let G := repGraph c
  let R := Hᶜ
  let E_out := edgesIn G R ∪ edgesBetween G R H
  have hRcard_eq : R.card = n - (2 * m - 3) := by rw [Finset.card_compl, Fintype.card_fin, hHcard]
  have hR3 : 3 ≤ R.card := by omega
  have hmiss : H.card.choose 2 - (edgesIn G H).card ≤ 2 * m - 9 :=
    miss_le_of_nMax hm7 hn hn_max c hcol hHcard hout_le
  have hEout_subG : E_out ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · exact (Finset.mem_filter.mp h1).1
    · exact (Finset.mem_filter.mp h2).1
  have hdisj_HE : Disjoint (edgesIn G H) E_out := by
    rw [Finset.disjoint_left]
    intro e heH heO
    have hallH := (Finset.mem_filter.mp heH).2
    rcases Finset.mem_union.mp heO with h1 | h2
    · induction e using Sym2.ind with
      | _ u v => exact Finset.mem_compl.mp ((Finset.mem_filter.mp h1).2 u (by simp)) (hallH u (by simp))
    · obtain ⟨_, a, haR, _, _, rfl⟩ := Finset.mem_filter.mp h2
      exact Finset.mem_compl.mp haR (hallH a (by simp))
  have hdisj_RB : Disjoint (edgesIn G R) (edgesBetween G R H) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨_, _, _, b, hbH, rfl⟩ := Finset.mem_filter.mp h2
    exact Finset.mem_compl.mp ((Finset.mem_filter.mp h1).2 b (by simp)) hbH
  have hG_split : G.edgeFinset.card = (edgesIn G H).card + E_out.card := by
    have huniv : R ∪ H = Finset.univ := by ext x; simp [R]; tauto
    have hdisjRH : Disjoint R H := disjoint_compl_left
    have hsplit := edgesIn_union_disjoint G hdisjRH
    rw [huniv, edgesIn_univ] at hsplit
    have hcardE : E_out.card = (edgesIn G R).card + (edgesBetween G R H).card :=
      Finset.card_union_of_disjoint hdisj_RB
    omega
  have hEout_ge2 : 2 ≤ E_out.card := by
    have hclq : (2 * (2 * k + t) - 3).choose 2 + 1 ≤ L n (2 * k + t) := L_clique_le n (2 * k + t)
    have hHle := edgesIn_card_le_choose_two G H
    rw [hHcard] at hHle
    have hGcard : G.edgeFinset.card = usedColors c := repGraph_edgeFinset_card c
    omega
  have hEout_ge3 : R.card = 3 → 3 ≤ E_out.card := by
    intro hr3
    have hneq : n = 2 * (2 * k + t) := by omega
    have hsp : (2 * (2 * k + t) - 3).choose 2 + 2 ≤ L (2 * (2 * k + t)) (2 * k + t) :=
      L_clique_spanning_le (2 * k + t)
    have hLn : L n (2 * k + t) = L (2 * (2 * k + t)) (2 * k + t) :=
      congrArg (fun x => L x (2 * k + t)) hneq
    rw [← hLn] at hsp
    have hHle := edgesIn_card_le_choose_two G H
    rw [hHcard] at hHle
    have hGcard : G.edgeFinset.card = usedColors c := repGraph_edgeFinset_card c
    omega
  have hEout_avoid_H : ∀ e ∈ E_out, ∀ u ∈ H, ∀ v ∈ H, G.Adj u v → c s(u, v) ≠ c e := by
    intro e he u hu v hv huv hEq
    have heH : s(u, v) ∈ edgesIn G H := by
      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv, fun w hw => ?_⟩
      rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
    have hsym := repGraph_rainbow c huv (SimpleGraph.mem_edgeFinset.mp (hEout_subG he)) hEq
    exact Finset.disjoint_left.mp hdisj_HE heH (hsym ▸ he)
  have hEout_inj : ∀ e1 ∈ E_out, ∀ e2 ∈ E_out, e1 ≠ e2 → c e1 ≠ c e2 := by
    intro e1 h1 e2 h2 hne hEq
    exact hne (repGraph_rainbow c (SimpleGraph.mem_edgeFinset.mp (hEout_subG h1))
      (SimpleGraph.mem_edgeFinset.mp (hEout_subG h2)) hEq)
  have env : OutEnv n k t c H :=
    { hH3 := by omega
      hR3 := hR3
      hdegR := hdegR
      hEout_ge2 := hEout_ge2
      hEout_ge3 := hEout_ge3
      hEout_inj := hEout_inj
      kill_pair := by
        intro z x y b hz hx hy hb hzx hzy hxy hne hor
        rcases hor with hxy_in | hzb_in
        · obtain ⟨e, he, hce⟩ := Finset.mem_image.mp hxy_in
          obtain ⟨q, hq, hq0, hqav⟩ := exists_H_path_avoid_color hm7 c hHcard hmiss (c s(z, b)) hb
          exact hasRainbow_of_H_path_plus_pair ht (by omega) c q hq
            (Finset.mem_compl.mp hz) (Finset.mem_compl.mp hx) (Finset.mem_compl.mp hy)
            hzx hzy hxy
            (fun i hi => by rw [hq0]; exact hqav i hi)
            (fun i hi => by rw [← hce]; exact hEout_avoid_H e he _ (hq.1 _) _ (hq.1 _) (hq.2 i hi))
            (by rw [hq0]; exact hne)
        · obtain ⟨e, he, hce⟩ := Finset.mem_image.mp hzb_in
          obtain ⟨q, hq, hq0, hqav⟩ := exists_H_path_avoid_color hm7 c hHcard hmiss (c s(x, y)) hb
          exact hasRainbow_of_H_path_plus_pair ht (by omega) c q hq
            (Finset.mem_compl.mp hz) (Finset.mem_compl.mp hx) (Finset.mem_compl.mp hy)
            hzx hzy hxy
            (fun i hi => by rw [hq0, ← hce]; exact hEout_avoid_H e he _ (hq.1 _) _ (hq.1 _) (hq.2 i hi))
            (fun i hi => hqav i hi)
            (by rw [hq0]; exact hne)
      kill_three := by
        intro x y z a b d hx hy hz hxy hxz hyz ha hb hd hab had hbd hca hcb hcd h12 h13 h23
        obtain ⟨ea, hea, hcea⟩ := Finset.mem_image.mp hca
        obtain ⟨eb, heb, hceb⟩ := Finset.mem_image.mp hcb
        obtain ⟨ed, hed, hced⟩ := Finset.mem_image.mp hcd
        obtain ⟨q, hq, hq0, hqL⟩ := exists_H_erase_path hm7 G hHcard hmiss ha hb hd hab had hbd
        have hqH : ∀ i, q i ∈ H := fun i => Finset.mem_of_mem_erase (hq.1 i)
        have hby : s(b, y) = s(y, b) := Sym2.eq_swap
        exact hasRainbow_of_H_erase_path_plus_three ht (by omega) c hd q hq
          (Finset.mem_compl.mp hx) (Finset.mem_compl.mp hy) (Finset.mem_compl.mp hz) hxy hxz hyz
          (fun i hi => by rw [hq0, ← hcea]; exact hEout_avoid_H ea hea _ (hqH _) _ (hqH _) (hq.2 i hi))
          (fun i hi => by
            rw [hqL, hby, ← hceb]
            exact hEout_avoid_H eb heb _ (hqH _) _ (hqH _) (hq.2 i hi))
          (fun i hi => by rw [← hced]; exact hEout_avoid_H ed hed _ (hqH _) _ (hqH _) (hq.2 i hi))
          (by rw [hq0, hqL, hby]; exact h12)
          (by rw [hq0]; exact h13)
          (by rw [hqL, hby]; exact h23) }
  by_cases hA : (edgesIn G R).Nonempty
  · exact cross_edge_kill_caseA env hA
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    exact cross_edge_kill_caseB env hA

lemma case_2m_sub_3 {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hm4 : 4 ≤ 2 * k + t)
    (hn : 2 * (2 * k + t) ≤ n) (hn_max : n ≤ nMax (2 * k + t))
    (c : Coloring n) (hcol : L n (2 * k + t) < usedColors c)
    (H : Finset (Fin n))
    (hHdeg : ∀ v ∈ H, 2 * k + t - 1 ≤ degIn (repGraph c) H v)
    (hHcard : H.card = 2 * (2 * k + t) - 3) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  set m := 2 * k + t
  rcases edges_out_le_card_or_rainbow hk ht hm4 hn c hcol hHdeg hHcard with
    hrain | ⟨hdegR, hout_le⟩
  · exact hrain
  · by_cases hm6 : m ≤ 6
    · exfalso
      have hneq : n = 2 * m := by
        unfold nMax at hn_max
        rw [if_pos hm6] at hn_max
        omega
      have hRcard : Hᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hHcard]; omega
      have huniv : Hᶜ ∪ H = Finset.univ := by ext x; simp; tauto
      have hsplit := edgesIn_union_disjoint (repGraph c) (disjoint_compl_left : Disjoint Hᶜ H)
      rw [huniv, edgesIn_univ, repGraph_edgeFinset_card] at hsplit
      have hHle := edgesIn_card_le_choose_two (repGraph c) H
      rw [hHcard] at hHle
      have hused_le : usedColors c ≤ (2 * m - 3).choose 2 + 3 := by omega
      have hL_ge : (2 * m - 3).choose 2 + 3 ≤ L (2 * m) m := by
        interval_cases m <;> decide
      have hLn : L n m = L (2 * m) m := congrArg (fun x => L x m) hneq
      omega
    · have hm7 : 7 ≤ m := by omega
      exact cross_edge_kill_m_ge_7 ht hm7 hn hn_max c hcol hHcard hdegR hout_le

theorem core_high_kill {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hm4 : 4 ≤ 2 * k + t)
    (hn : 2 * (2 * k + t) ≤ n) (hn_max : n ≤ nMax (2 * k + t))
    (c : Coloring n) (hcol : L n (2 * k + t) < usedColors c)
    (H : Finset (Fin n))
    (hHdeg : ∀ v ∈ H, 2 * k + t - 1 ≤ degIn (repGraph c) H v)
    (hHdis : ∀ S : Finset (Fin n), Disjoint S H →
      (edgesIn (repGraph c) S).card + (edgesBetween (repGraph c) S H).card ≤ (2 * k + t - 2) * S.card)
    (hHbound : (repGraph c).edgeFinset.card ≤
      (edgesIn (repGraph c) H).card + (2 * k + t - 2) * (n - H.card))
    (hH_max : H = ∅ → ∀ U : Finset (Fin n), U.Nonempty →
      ∃ v ∈ U, degIn (repGraph c) U v ≤ 2 * k + t - 2)
    (hcase : H.card ≤ 2 * k + t - 1 ∨
             H.card = 2 * (2 * k + t) - 3 ∨
             H.card = 2 * (2 * k + t) - 2 ∨
             H.card = 2 * (2 * k + t) - 1) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  let _ := hHdis
  rcases hcase with h1 | h2 | h3 | h4
  · exact case_small_core hm4 hn c hcol H hHdeg hH_max h1
  · exact case_2m_sub_3 hk ht hm4 hn hn_max c hcol H hHdeg h2
  · exact case_2m_sub_2 hk ht hm4 hn c hcol H hHdeg h3
  · exact case_2m_sub_1 hk ht hm4 hn c hcol H hHdeg hHbound h4

end OMA.P2512.CoreHigh
end CoreHigh


section CoreExt

open scoped Classical
open OMA.S_arxiv_2512_10676 OMA.P2512

namespace OMA.P2512.CoreExt

/-! ## Section 1: Convexity Inequality and Modified d-Disintegration -/

lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel] at ih ⊢
      linarith

lemma convexity_f2_le {n m : ℕ} (hm : 4 ≤ m) (hn : 2 * m ≤ n) :
    (2 * m - 4).choose 2 + (m - 2) + 2 * (n - 2 * m + 3) ≤ L n m := by
  by_cases hband : 2 * n ≤ 5 * m - 7
  · refine le_trans ?_ (L_clique_le n m)
    have hc1 : 2 * (2 * m - 4).choose 2 = (2 * m - 4) * (2 * m - 5) := two_mul_choose_two (2 * m - 4)
    have hc2 : 2 * (2 * m - 3).choose 2 = (2 * m - 3) * (2 * m - 4) := two_mul_choose_two (2 * m - 3)
    have h2 : (2 * m - 4) * (2 * m - 5) + 2 * (m - 2) + 4 * (n - 2 * m + 3) ≤
        (2 * m - 3) * (2 * m - 4) + 2 := by
      zify [show 4 ≤ 2 * m by omega, show 5 ≤ 2 * m by omega, show 3 ≤ 2 * m by omega,
        show 2 ≤ m by omega, show 2 * m ≤ n by omega, show 7 ≤ 5 * m by omega] at hband ⊢
      nlinarith
    linarith
  · refine le_trans ?_ (L_star_le n m)
    have hband' : 5 * m - 6 ≤ 2 * n := by omega
    have hc1 : 2 * (2 * m - 4).choose 2 = (2 * m - 4) * (2 * m - 5) := two_mul_choose_two (2 * m - 4)
    have hc2 : 2 * (m - 2).choose 2 = (m - 2) * (m - 3) := two_mul_choose_two (m - 2)
    have h2 : (2 * m - 4) * (2 * m - 5) + 2 * (m - 2) + 4 * (n - 2 * m + 3) ≤
        (m - 2) * (m - 3) + 2 * ((m - 2) * (n - m + 2)) + 2 := by
      zify [show 4 ≤ 2 * m by omega, show 5 ≤ 2 * m by omega, show 2 ≤ m by omega,
        show 3 ≤ m by omega, show m ≤ n by omega, show 2 * m ≤ n by omega,
        show 6 ≤ 5 * m by omega] at hband' ⊢
      nlinarith
    linarith

lemma convexity_fm_le {n m : ℕ} (hm : 4 ≤ m) (hn : 2 * m ≤ n) :
    m.choose 2 + (m - 3) * (m - 2) + (m - 2) * (n - 2 * m + 3) ≤ L n m := by
  refine le_trans ?_ (L_star_le n m)
  have hc1 : 2 * m.choose 2 = m * (m - 1) := two_mul_choose_two m
  have hc2 : 2 * (m - 2).choose 2 = (m - 2) * (m - 3) := two_mul_choose_two (m - 2)
  have h2 : m * (m - 1) + 2 * ((m - 3) * (m - 2)) + 2 * ((m - 2) * (n - 2 * m + 3)) ≤
      (m - 2) * (m - 3) + 2 * ((m - 2) * (n - m + 2)) + 2 := by
    zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 3 ≤ m by omega,
      show m ≤ n by omega, show 2 * m ≤ n by omega]
    nlinarith
  linarith

lemma convexity_interp {n m h d : ℕ} (hm5 : 5 ≤ m) (hn : 2 * m ≤ n)
    (hd_lo : 2 ≤ d) (hd_hi : d ≤ m - 2) (hh_eq : h = 2 * m - 2 - d) :
    (m - 4) * (2 * (h.choose 2 + (d - 1) * (m - 2) + d * (n - 2 * m + 3))) ≤
      (m - 2 - d) * (2 * ((2 * m - 4).choose 2 + (m - 2) + 2 * (n - 2 * m + 3))) +
      (d - 2) * (2 * (m.choose 2 + (m - 3) * (m - 2) + (m - 2) * (n - 2 * m + 3))) := by
  have hc0 : 2 * h.choose 2 = h * (h - 1) := two_mul_choose_two h
  have hc1 : 2 * (2 * m - 4).choose 2 = (2 * m - 4) * (2 * m - 5) := two_mul_choose_two (2 * m - 4)
  have hc2 : 2 * m.choose 2 = m * (m - 1) := two_mul_choose_two m
  have h0 : 2 * (h.choose 2 + (d - 1) * (m - 2) + d * (n - 2 * m + 3)) =
      h * (h - 1) + 2 * ((d - 1) * (m - 2)) + 2 * (d * (n - 2 * m + 3)) := by linarith
  have h1 : 2 * ((2 * m - 4).choose 2 + (m - 2) + 2 * (n - 2 * m + 3)) =
      (2 * m - 4) * (2 * m - 5) + 2 * (m - 2) + 4 * (n - 2 * m + 3) := by linarith
  have h2 : 2 * (m.choose 2 + (m - 3) * (m - 2) + (m - 2) * (n - 2 * m + 3)) =
      m * (m - 1) + 2 * ((m - 3) * (m - 2)) + 2 * ((m - 2) * (n - 2 * m + 3)) := by linarith
  rw [h0, h1, h2]
  clear hc0 hc1 hc2 h0 h1 h2
  have hh1 : 1 ≤ h := by omega
  have hh_add : h + d + 2 = 2 * m := by omega
  have hdm : d + 2 ≤ m := by omega
  zify [hh1, show 1 ≤ d by omega, hd_lo, hd_hi, show 1 ≤ m by omega, show 2 ≤ m by omega,
    show 3 ≤ m by omega, show 4 ≤ m by omega, show 4 ≤ 2 * m by omega, show 5 ≤ 2 * m by omega,
    hn] at hh_add hdm ⊢
  have hprod : (0 : ℤ) ≤ ((m : ℤ) - 4) * ((d : ℤ) - 2) * ((m : ℤ) - 2 - (d : ℤ)) := by
    have hA : (0 : ℤ) ≤ (m : ℤ) - 4 := by linarith
    have hB : (0 : ℤ) ≤ (d : ℤ) - 2 := by linarith
    have hC : (0 : ℤ) ≤ (m : ℤ) - 2 - (d : ℤ) := by linarith
    exact mul_nonneg (mul_nonneg hA hB) hC
  have hident : ((m : ℤ) - 2 - d) * ((2 * m - 4) * (2 * m - 5) + 2 * (m - 2) + 4 * (n - 2 * m + 3)) +
      (d - 2) * (m * (m - 1) + 2 * ((m - 3) * (m - 2)) + 2 * ((m - 2) * (n - 2 * m + 3))) -
      (m - 4) * (h * (h - 1) + 2 * ((d - 1) * (m - 2)) + 2 * (d * (n - 2 * m + 3))) =
      (m - 4) * (d - 2) * (m - 2 - d) := by
    have hhsub : (h : ℤ) = 2 * (m : ℤ) - 2 - (d : ℤ) := by linarith
    rw [hhsub]
    ring
  linarith

lemma convexity_bound {n m h s : ℕ} (hm : 4 ≤ m) (hn : 2 * m ≤ n)
    (hh_lo : m ≤ h) (hh_hi : h ≤ 2 * m - 4)
    (hs : s < 2 * m - 2 - h) :
    h.choose 2 + s * (m - 2) + (2 * m - 2 - h) * (n - h - s) ≤ L n m := by
  set d := 2 * m - 2 - h with hd_def
  have hd_lo : 2 ≤ d := by omega
  have hd_hi : d ≤ m - 2 := by omega
  have hh_eq : h = 2 * m - 2 - d := by omega
  have hs_le : s ≤ d - 1 := by omega
  have hstep1 : h.choose 2 + s * (m - 2) + d * (n - h - s) ≤
      h.choose 2 + (d - 1) * (m - 2) + d * (n - 2 * m + 3) := by
    have h1 : n - h - s = (n - 2 * m + 3) + (d - 1 - s) := by omega
    rw [h1, Nat.mul_add]
    have h2 : s * (m - 2) + d * (d - 1 - s) ≤ (d - 1) * (m - 2) := by
      have hmul : d * (d - 1 - s) ≤ (m - 2) * (d - 1 - s) := Nat.mul_le_mul_right _ hd_hi
      have hsum : s * (m - 2) + (m - 2) * (d - 1 - s) = (d - 1) * (m - 2) := by
        rw [Nat.mul_comm (m - 2), ← Nat.add_mul]
        congr 1; omega
      omega
    omega
  refine le_trans hstep1 ?_
  have hf2_le := convexity_f2_le hm hn
  have hfm_le := convexity_fm_le hm hn
  by_cases hm4 : m = 4
  · have hd2 : d = 2 := by omega
    have hh4 : h = 2 * m - 4 := by omega
    rw [hh4, hd2]
    simpa using hf2_le
  · have hm5 : 5 ≤ m := by omega
    have hconv := convexity_interp hm5 hn hd_lo hd_hi hh_eq
    set val := h.choose 2 + (d - 1) * (m - 2) + d * (n - 2 * m + 3)
    have h1 : (m - 2 - d) * (2 * ((2 * m - 4).choose 2 + (m - 2) + 2 * (n - 2 * m + 3))) ≤
        (m - 2 - d) * (2 * L n m) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (d - 2) * (2 * (m.choose 2 + (m - 3) * (m - 2) + (m - 2) * (n - 2 * m + 3))) ≤
        (d - 2) * (2 * L n m) := Nat.mul_le_mul_left _ (by omega)
    have hsum : (m - 2 - d) * (2 * L n m) + (d - 2) * (2 * L n m) = (m - 4) * (2 * L n m) := by
      rw [← Nat.add_mul]; congr 1; omega
    have hbound : (m - 4) * (2 * val) ≤ (m - 4) * (2 * L n m) := by omega
    have h2le : 2 * val ≤ 2 * L n m := Nat.le_of_mul_le_mul_left hbound (by omega)
    omega

lemma edgesBetween_union_disjoint_left {n : ℕ} (G : SimpleGraph (Fin n))
    {A B H : Finset (Fin n)} (hAB : Disjoint A B) (hAH : Disjoint A H) (hBH : Disjoint B H) :
    (edgesBetween G (A ∪ B) H).card =
      (edgesBetween G A H).card + (edgesBetween G B H).card := by
  rw [edgesBetween_card_eq_sum G (Finset.disjoint_union_left.mpr ⟨hAH, hBH⟩),
    Finset.sum_union hAB, edgesBetween_card_eq_sum G hAH, edgesBetween_card_eq_sum G hBH]

lemma edgesBetween_eq_empty_of_no_adj {n : ℕ} (G : SimpleGraph (Fin n))
    {A B : Finset (Fin n)} (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    edgesBetween G A B = ∅ := by
  ext e
  simp only [edgesBetween, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
    Finset.notMem_empty, iff_false]
  rintro ⟨he, a, ha, b, hb, rfl⟩
  exact hno a ha b hb he

lemma modified_d_disintegration {n : ℕ} (G : SimpleGraph (Fin n)) (H : Finset (Fin n)) (d : ℕ)
    (R : Finset (Fin n)) (hRH : Disjoint R H) :
    ∃ S : Finset (Fin n), S ⊆ R ∧
      (edgesIn G R).card + (edgesBetween G R H).card ≤
        (edgesIn G S).card + (edgesBetween G S H).card + d * (R.card - S.card) ∧
      (∀ w ∈ S, d + 1 ≤ degIn G (H ∪ S) w) ∧
      (∀ C ⊆ S, C.Nonempty → (∀ a ∈ C, ∀ b ∈ S \ C, ¬ G.Adj a b) →
        d * C.card < (edgesIn G C).card + (edgesBetween G C H).card) := by
  induction hk : R.card using Nat.strong_induction_on generalizing R with
  | h k ih =>
    by_cases hlow : ∃ w ∈ R, degIn G (H ∪ R) w ≤ d
    · obtain ⟨w, hwR, hwdeg⟩ := hlow
      let R' := R.erase w
      have hR'sub : R' ⊆ R := Finset.erase_subset w R
      have hR'H : Disjoint R' H := Finset.disjoint_of_subset_left hR'sub hRH
      have hR'card : R'.card < k := by
        rw [← hk, Finset.card_erase_of_mem hwR]
        have := Finset.card_pos.mpr ⟨w, hwR⟩; omega
      obtain ⟨S, hSR', hedge, hdegS, hcompS⟩ := ih R'.card hR'card R' hR'H rfl
      have hSR : S ⊆ R := hSR'.trans hR'sub
      have hwH : w ∉ H := Finset.disjoint_left.mp hRH hwR
      have hwR' : w ∉ R' := Finset.notMem_erase w R
      have hins : insert w R' = R := Finset.insert_erase hwR
      have he1 : (edgesIn G R).card = (edgesIn G R').card + degIn G R w := edgesIn_erase G hwR
      have he2 : (edgesBetween G R H).card = (edgesBetween G R' H).card + degIn G H w := by
        have h := edgesBetween_insert_left G hwR' hwH hR'H
        rwa [hins] at h
      have hdeg_split : degIn G H w + degIn G R w = degIn G (H ∪ R) w :=
        (degIn_union_disjoint G hRH.symm w).symm
      have hScard_le : S.card ≤ R'.card := Finset.card_le_card hSR'
      have hRcard_eq : R.card = R'.card + 1 := by
        rw [Finset.card_erase_of_mem hwR]
        have := Finset.card_pos.mpr ⟨w, hwR⟩; omega
      refine ⟨S, hSR, ?_, hdegS, hcompS⟩
      rw [← hk]
      have hmul : d * (R.card - S.card) = d * (R'.card - S.card) + d := by
        have hsub : R.card - S.card = (R'.card - S.card) + 1 := by omega
        rw [hsub, Nat.mul_add, Nat.mul_one]
      omega
    · by_cases hbad : ∃ C ⊆ R, C.Nonempty ∧ (∀ a ∈ C, ∀ b ∈ R \ C, ¬ G.Adj a b) ∧
          (edgesIn G C).card + (edgesBetween G C H).card ≤ d * C.card
      · obtain ⟨C, hCR, hCne, hCiso, hCedge⟩ := hbad
        let R' := R \ C
        have hR'sub : R' ⊆ R := Finset.sdiff_subset
        have hR'H : Disjoint R' H := Finset.disjoint_of_subset_left hR'sub hRH
        have hCH : Disjoint C H := Finset.disjoint_of_subset_left hCR hRH
        have hCR' : Disjoint C R' := disjoint_sdiff_self_right
        have hunion : C ∪ R' = R := Finset.union_sdiff_of_subset hCR
        have hR'card_eq : C.card + R'.card = R.card := by
          rw [← Finset.card_union_of_disjoint hCR', hunion]
        have hR'card : R'.card < k := by
          have := Finset.card_pos.mpr hCne; omega
        obtain ⟨S, hSR', hedge, hdegS, hcompS⟩ := ih R'.card hR'card R' hR'H rfl
        have hSR : S ⊆ R := hSR'.trans hR'sub
        have hScard_le : S.card ≤ R'.card := Finset.card_le_card hSR'
        have he1 : (edgesIn G R).card = (edgesIn G C).card + (edgesIn G R').card := by
          have h := edgesIn_union_disjoint G hCR'
          rw [hunion, edgesBetween_eq_empty_of_no_adj G hCiso, Finset.card_empty, add_zero] at h
          exact h
        have he2 : (edgesBetween G R H).card =
            (edgesBetween G C H).card + (edgesBetween G R' H).card := by
          have h := edgesBetween_union_disjoint_left G hCR' hCH hR'H
          rwa [hunion] at h
        refine ⟨S, hSR, ?_, hdegS, hcompS⟩
        rw [← hk]
        have hmul : d * (R.card - S.card) = d * (R'.card - S.card) + d * C.card := by
          have hsub : R.card - S.card = (R'.card - S.card) + C.card := by omega
          rw [hsub, Nat.mul_add]
        omega
      · push Not at hlow hbad
        refine ⟨R, Finset.Subset.refl R, by simp, fun w hw => by have := hlow w hw; omega,
          fun C hCR hCne hCiso => hbad C hCR hCne hCiso⟩

lemma exists_good_S {n k t : ℕ} (hm4 : 4 ≤ 2 * k + t) (hn : 2 * (2 * k + t) ≤ n)
    (c : Coloring n) (hcol : L n (2 * k + t) < usedColors c)
    (H : Finset (Fin n)) (hHlo : 2 * k + t ≤ H.card) (hHhi : H.card ≤ 2 * (2 * k + t) - 4)
    (hHdis : ∀ S : Finset (Fin n), Disjoint S H →
      (edgesIn (repGraph c) S).card + (edgesBetween (repGraph c) S H).card ≤
        (2 * k + t - 2) * S.card) :
    ∃ S : Finset (Fin n), Disjoint S H ∧
      2 * (2 * k + t) - 2 - H.card ≤ S.card ∧
      (∀ w ∈ S, 2 * (2 * k + t) - 2 - H.card + 1 ≤ degIn (repGraph c) (H ∪ S) w) ∧
      (∀ C ⊆ S, C.Nonempty → (∀ a ∈ C, ∀ b ∈ S \ C, ¬ (repGraph c).Adj a b) →
        (2 * (2 * k + t) - 2 - H.card) * C.card <
          (edgesIn (repGraph c) C).card + (edgesBetween (repGraph c) C H).card) := by
  set m := 2 * k + t
  set d := 2 * m - 2 - H.card
  set G := repGraph c
  let R : Finset (Fin n) := Finset.univ \ H
  have hRH : Disjoint R H := disjoint_sdiff_self_left
  have hunion : R ∪ H = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ H)
  have hRcard : R.card = n - H.card := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
    change R.card + H.card = (Finset.univ : Finset (Fin n)).card at hs
    rw [Finset.card_fin] at hs; omega
  obtain ⟨S, hSR, hedge, hdegS, hcompS⟩ := modified_d_disintegration G H d R hRH
  have hSH : Disjoint S H := Finset.disjoint_of_subset_left hSR hRH
  refine ⟨S, hSH, ?_, hdegS, hcompS⟩
  by_contra hlt
  push Not at hlt
  have htot : usedColors c = (edgesIn G R).card + (edgesIn G H).card + (edgesBetween G R H).card := by
    rw [← repGraph_edgeFinset_card c, ← edgesIn_univ G, ← hunion]
    exact edgesIn_union_disjoint G hRH
  have hHedge : (edgesIn G H).card ≤ H.card.choose 2 := edgesIn_card_le_choose_two G H
  have hSedge : (edgesIn G S).card + (edgesBetween G S H).card ≤ (m - 2) * S.card := hHdis S hSH
  have hconv : H.card.choose 2 + S.card * (m - 2) + d * (n - H.card - S.card) ≤ L n m :=
    convexity_bound hm4 hn hHlo hHhi hlt
  have hcomm : S.card * (m - 2) = (m - 2) * S.card := Nat.mul_comm _ _
  rw [hRcard] at hedge
  omega

/-! ## Section 2: Components, Reversal, Cycle/Path Gluing, and Edge Expansion -/

def revEmbed {n L : ℕ} (p : Fin L ↪ Fin n) : Fin L ↪ Fin n :=
  ⟨fun i : Fin L => p ⟨L - 1 - i.1, by omega⟩, by
    intro a b h
    have h' := congrArg Fin.val (p.injective h)
    dsimp at h'
    exact Fin.ext (by omega)⟩

@[simp] lemma revEmbed_apply {n L : ℕ} (p : Fin L ↪ Fin n) (i : Fin L) :
    revEmbed p i = p ⟨L - 1 - i.1, by omega⟩ := rfl

lemma isPath_revEmbed {n L : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {p : Fin L ↪ Fin n} (hp : IsPath G S p) : IsPath G S (revEmbed p) :=
  hp.reverse

lemma image_revEmbed {n L : ℕ} (p : Fin L ↪ Fin n) :
    Finset.univ.image (revEmbed p) = Finset.univ.image p := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨⟨L - 1 - j.1, by omega⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨⟨L - 1 - j.1, by omega⟩, ?_⟩
    simp only [revEmbed_apply]
    congr 1; exact Fin.ext (by dsimp; omega)

lemma mod_add_mod_step (a b M : ℕ) : ((a + 1) % M + b) % M = ((a + b) % M + 1) % M := by
  rw [Nat.mod_add_mod, Nat.add_mod ((a + b) % M) 1, Nat.mod_mod, ← Nat.add_mod, Nat.add_right_comm]

lemma exists_component_containing {n : ℕ} (G : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    {v0 : Fin n} (hv0 : v0 ∈ S) :
    ∃ C : Finset (Fin n), C ⊆ S ∧ v0 ∈ C ∧ IsConnectedOn G C ∧
      ∀ a ∈ C, ∀ b ∈ S \ C, ¬ G.Adj a b := by
  have hex : ∃ k : ℕ, ∃ A : Finset (Fin n), A.card = k ∧ A ⊆ S ∧ v0 ∈ A ∧
      ∀ a ∈ A, ∀ b ∈ S \ A, ¬ G.Adj a b :=
    ⟨S.card, S, rfl, Finset.Subset.refl _, hv0, fun _ _ _ hb => by simp at hb⟩
  set m := Nat.find hex
  obtain ⟨A, hAcard, hAS, hv0A, hAclosed⟩ := Nat.find_spec hex
  refine ⟨A, hAS, hv0A, ?_, hAclosed⟩
  intro B hBA hBne hABne
  by_contra hno
  push Not at hno
  by_cases hv0B : v0 ∈ B
  · have hBcard : B.card < m := by
      dsimp only [m]; rw [← hAcard]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hBA, fun hEq => ?_⟩
      subst hEq; simp at hABne
    refine Nat.find_min hex hBcard ⟨B, rfl, hBA.trans hAS, hv0B, fun a ha b hb => ?_⟩
    have hbS := (Finset.mem_sdiff.mp hb).1
    have hbB := (Finset.mem_sdiff.mp hb).2
    by_cases hbA : b ∈ A
    · exact hno a ha b (Finset.mem_sdiff.mpr ⟨hbA, hbB⟩)
    · exact hAclosed a (hBA ha) b (Finset.mem_sdiff.mpr ⟨hbS, hbA⟩)
  · have hABcard : (A \ B).card < m := by
      dsimp only [m]; rw [← hAcard]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.sdiff_subset, fun hEq => ?_⟩
      obtain ⟨x, hx⟩ := hBne
      have hxA : x ∈ A := hBA hx
      rw [← hEq] at hxA
      exact (Finset.mem_sdiff.mp hxA).2 hx
    refine Nat.find_min hex hABcard ⟨A \ B, rfl, Finset.sdiff_subset.trans hAS,
      Finset.mem_sdiff.mpr ⟨hv0A, hv0B⟩, fun a ha b hb => ?_⟩
    have haA := (Finset.mem_sdiff.mp ha).1
    have hbS := (Finset.mem_sdiff.mp hb).1
    have hbAB := (Finset.mem_sdiff.mp hb).2
    by_cases hbA : b ∈ A
    · have hbB : b ∈ B := by
        by_contra hnb
        exact hbAB (Finset.mem_sdiff.mpr ⟨hbA, hnb⟩)
      exact fun hadj => hno b hbB a ha hadj.symm
    · exact hAclosed a haA b (Finset.mem_sdiff.mpr ⟨hbS, hbA⟩)

lemma path_subset_closed_component {n L : ℕ} {G : SimpleGraph (Fin n)} {S C : Finset (Fin n)}
    {p : Fin L ↪ Fin n} (hL : 1 ≤ L) (hp : IsPath G S p)
    (hclosed : ∀ a ∈ C, ∀ b ∈ S \ C, ¬ G.Adj a b)
    (h0 : p ⟨0, by omega⟩ ∈ C) :
    ∀ i : Fin L, p i ∈ C := by
  intro ⟨i, hi⟩
  induction i with
  | zero => exact h0
  | succ i ih =>
    have hprev : p ⟨i, by omega⟩ ∈ C := ih (by omega)
    have hadj : G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩) := hp.2 i hi
    have hmemS : p ⟨i + 1, hi⟩ ∈ S := hp.1 ⟨i + 1, hi⟩
    by_contra hnot
    exact hclosed _ hprev _ (Finset.mem_sdiff.mpr ⟨hmemS, hnot⟩) hadj

lemma degIn_closed_component {n : ℕ} (G : SimpleGraph (Fin n)) {S C : Finset (Fin n)}
    (hCS : C ⊆ S) (hclosed : ∀ a ∈ C, ∀ b ∈ S \ C, ¬ G.Adj a b)
    {w : Fin n} (hw : w ∈ C) :
    degIn G C w = degIn G S w := by
  unfold degIn nbrsIn
  congr 1
  ext u
  simp only [Finset.mem_filter]
  constructor
  · exact fun ⟨huC, hadj⟩ => ⟨hCS huC, hadj⟩
  · rintro ⟨huS, hadj⟩
    refine ⟨?_, hadj⟩
    by_contra hnot
    exact hclosed w hw u (Finset.mem_sdiff.mpr ⟨huS, hnot⟩) hadj

lemma cycle_of_H_path {n l : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    (hH3 : 3 ≤ H.card)
    (hore : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ G.Adj u v → degIn G H u + degIn G H v ≥ H.card + 1)
    (hl : 1 ≤ l) (P : Fin l ↪ Fin n) (hP : IsPath G Finset.univ P)
    (hdisj : ∀ i : Fin l, P i ∉ H)
    {a b : Fin n} (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b)
    (hPa : G.Adj a (P ⟨0, by omega⟩)) (hPb : G.Adj b (P ⟨l - 1, by omega⟩)) :
    ∃ q : Fin (H.card + l) ↪ Fin n, IsCycle G Finset.univ q := by
  obtain ⟨pH, hpH, hpH0, hpHlast⟩ := ore_hamiltonian_connected hH3 hore hb ha hab.symm
  let q : Fin (H.card + l) ↪ Fin n :=
    ⟨fun i => if hi : i.1 < H.card then pH ⟨i.1, hi⟩ else P ⟨i.1 - H.card, by omega⟩, by
      intro x y hxy
      dsimp only at hxy
      split_ifs at hxy with hx hy hy
      · have hv := congrArg Fin.val (pH.injective hxy); dsimp at hv; exact Fin.ext hv
      · exact absurd (hxy ▸ hpH.1 ⟨x.1, hx⟩) (hdisj _)
      · exact absurd (hxy.symm ▸ hpH.1 ⟨y.1, hy⟩) (hdisj _)
      · have hv := congrArg Fin.val (P.injective hxy); dsimp at hv; exact Fin.ext (by omega)⟩
  refine ⟨q, by omega, ⟨fun _ => Finset.mem_univ _, fun i hi => ?_⟩, ?_⟩
  · change G.Adj (if h1 : i < H.card then pH ⟨i, h1⟩ else P ⟨i - H.card, by omega⟩)
      (if h2 : i + 1 < H.card then pH ⟨i + 1, h2⟩ else P ⟨i + 1 - H.card, by omega⟩)
    by_cases h1 : i + 1 < H.card
    · rw [dif_pos (by omega), dif_pos h1]
      exact hpH.2 i h1
    · by_cases h2 : i < H.card
      · rw [dif_pos h2, dif_neg h1]
        have hi1 : (⟨i, h2⟩ : Fin H.card) = ⟨H.card - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hi2 : (⟨i + 1 - H.card, by omega⟩ : Fin l) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi1, hi2, hpHlast]
        exact hPa
      · rw [dif_neg h2, dif_neg h1]
        have hstep := hP.2 (i - H.card) (by omega)
        have hi2 : (⟨i + 1 - H.card, by omega⟩ : Fin l) = ⟨i - H.card + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi2]; exact hstep
  · change G.Adj (if h1 : H.card + l - 1 < H.card then pH ⟨H.card + l - 1, h1⟩ else P ⟨H.card + l - 1 - H.card, by omega⟩)
      (if h2 : 0 < H.card then pH ⟨0, h2⟩ else P ⟨0 - H.card, by omega⟩)
    rw [dif_neg (by omega), dif_pos (by omega), hpH0]
    have hi1 : (⟨H.card + l - 1 - H.card, by omega⟩ : Fin l) = ⟨l - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi1]; exact hPb.symm

lemma path_of_H_attach {n l : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Fin n)}
    (hH3 : 3 ≤ H.card)
    (hore : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ G.Adj u v → degIn G H u + degIn G H v ≥ H.card + 1)
    (hl : 1 ≤ l) (P : Fin l ↪ Fin n) (hP : IsPath G Finset.univ P)
    (hdisj : ∀ i : Fin l, P i ∉ H)
    {v0 : Fin n} (hv0 : v0 ∈ H) (hadj : G.Adj v0 (P ⟨0, by omega⟩)) :
    ∃ q : Fin (H.card + l) ↪ Fin n, IsPath G Finset.univ q := by
  have her_ne : (H.erase v0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv0]; omega
  obtain ⟨w0, hw0⟩ := her_ne
  obtain ⟨hw0ne, hw0H⟩ := Finset.mem_erase.mp hw0
  obtain ⟨pH, hpH, _, hpHlast⟩ := ore_hamiltonian_connected hH3 hore hw0H hv0 hw0ne
  let q : Fin (H.card + l) ↪ Fin n :=
    ⟨fun i => if hi : i.1 < H.card then pH ⟨i.1, hi⟩ else P ⟨i.1 - H.card, by omega⟩, by
      intro x y hxy
      dsimp only at hxy
      split_ifs at hxy with hx hy hy
      · have hv := congrArg Fin.val (pH.injective hxy); dsimp at hv; exact Fin.ext hv
      · exact absurd (hxy ▸ hpH.1 ⟨x.1, hx⟩) (hdisj _)
      · exact absurd (hxy.symm ▸ hpH.1 ⟨y.1, hy⟩) (hdisj _)
      · have hv := congrArg Fin.val (P.injective hxy); dsimp at hv; exact Fin.ext (by omega)⟩
  refine ⟨q, fun _ => Finset.mem_univ _, fun i hi => ?_⟩
  change G.Adj (if h1 : i < H.card then pH ⟨i, h1⟩ else P ⟨i - H.card, by omega⟩)
    (if h2 : i + 1 < H.card then pH ⟨i + 1, h2⟩ else P ⟨i + 1 - H.card, by omega⟩)
  by_cases h1 : i + 1 < H.card
  · rw [dif_pos (by omega), dif_pos h1]
    exact hpH.2 i h1
  · by_cases h2 : i < H.card
    · rw [dif_pos h2, dif_neg h1]
      have hi1 : (⟨i, h2⟩ : Fin H.card) = ⟨H.card - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hi2 : (⟨i + 1 - H.card, by omega⟩ : Fin l) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi1, hi2, hpHlast]
      exact hadj
    · rw [dif_neg h2, dif_neg h1]
      have hstep := hP.2 (i - H.card) (by omega)
      have hi2 : (⟨i + 1 - H.card, by omega⟩ : Fin l) = ⟨i - H.card + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi2]; exact hstep

lemma cycleEdges_rotEmbed {n M : ℕ} (hM : 0 < M) (p : Fin M ↪ Fin n) (r : ℕ) :
    cycleEdges hM (rotEmbed hM p r) = cycleEdges hM p := by
  ext e
  simp only [cycleEdges, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨⟨(i.1 + r) % M, Nat.mod_lt _ hM⟩, ?_⟩
    simp only [rotEmbed_apply, mod_add_mod_step]
  · rintro ⟨j, rfl⟩
    let i0 := (j.1 + (M - r % M)) % M
    refine ⟨⟨i0, Nat.mod_lt _ hM⟩, ?_⟩
    have h1 : (i0 + r) % M = j.1 := by
      dsimp only [i0]
      rw [Nat.add_mod ((j.1 + (M - r % M)) % M) r, Nat.mod_mod, ← Nat.add_mod]
      have hr : (j.1 + (M - r % M) + r) % M = (j.1 + (M - r % M) + r % M) % M := by
        rw [Nat.add_mod, Nat.add_mod (j.1 + (M - r % M)) (r % M), Nat.mod_mod]
      have hsub : M - r % M + r % M = M := Nat.sub_add_cancel (le_of_lt (Nat.mod_lt r hM))
      rw [hr, Nat.add_assoc, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    have h2 : ((i0 + 1) % M + r) % M = (j.1 + 1) % M := by
      rw [mod_add_mod_step, h1]
    simp only [rotEmbed_apply, h1, h2]

lemma expand_cycle_one_edge {n M l : ℕ} {G : SimpleGraph (Fin n)}
    (hM : 3 ≤ M) (hl : 1 ≤ l)
    (p : Fin M ↪ Fin n) (F : Finset (Sym2 (Fin n)))
    (hp_ok : ∀ i : Fin M,
      let e := s(p i, p ⟨(i.1 + 1) % M, Nat.mod_lt _ (by omega)⟩)
      e ∈ F ∨ G.Adj (p i) (p ⟨(i.1 + 1) % M, Nat.mod_lt _ (by omega)⟩))
    {a b : Fin n} (he_cyc : s(a, b) ∈ cycleEdges (by omega) p)
    (Q : Fin l ↪ Fin n) (hQ : IsPath G Finset.univ Q)
    (hdisj : ∀ i : Fin M, ∀ j : Fin l, p i ≠ Q j)
    (hQa : G.Adj a (Q ⟨0, by omega⟩)) (hQb : G.Adj b (Q ⟨l - 1, by omega⟩)) :
    ∃ p' : Fin (M + l) ↪ Fin n,
      (Finset.univ.image p' = Finset.univ.image p ∪ Finset.univ.image Q) ∧
      (∀ e ∈ F.erase s(a, b), e ∈ cycleEdges (by omega) p → e ∈ cycleEdges (by omega) p') ∧
      (∀ i : Fin (M + l),
        let e := s(p' i, p' ⟨(i.1 + 1) % (M + l), Nat.mod_lt _ (by omega)⟩)
        e ∈ F.erase s(a, b) ∨ G.Adj (p' i) (p' ⟨(i.1 + 1) % (M + l), Nat.mod_lt _ (by omega)⟩)) := by
  have hMpos : 0 < M := by omega
  obtain ⟨idx, _, hidx⟩ := Finset.mem_image.mp he_cyc
  let q : Fin M ↪ Fin n := rotEmbed hMpos p (idx.1 + 1)
  have hq_img : Finset.univ.image q = Finset.univ.image p := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩
      let i0 := (j.1 + (M - (idx.1 + 1) % M)) % M
      refine ⟨⟨i0, Nat.mod_lt _ hMpos⟩, ?_⟩
      simp only [q, rotEmbed_apply]
      congr 1; apply Fin.ext; dsimp only [i0]
      rw [Nat.add_mod _ (idx.1 + 1), Nat.mod_mod, ← Nat.add_mod]
      have hr : (j.1 + (M - (idx.1 + 1) % M) + (idx.1 + 1)) % M =
          (j.1 + (M - (idx.1 + 1) % M) + (idx.1 + 1) % M) % M := by
        rw [Nat.add_mod, Nat.add_mod (j.1 + (M - (idx.1 + 1) % M)) ((idx.1 + 1) % M), Nat.mod_mod]
      have hsub : M - (idx.1 + 1) % M + (idx.1 + 1) % M = M :=
        Nat.sub_add_cancel (le_of_lt (Nat.mod_lt _ hMpos))
      rw [hr, Nat.add_assoc, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have hq_last : q ⟨M - 1, by omega⟩ = p idx := by
    simp only [q, rotEmbed_apply]
    congr 1; apply Fin.ext; dsimp only
    have hsum : M - 1 + (idx.1 + 1) = idx.1 + M := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt idx.2]
  have hq_zero : q ⟨0, hMpos⟩ = p ⟨(idx.1 + 1) % M, Nat.mod_lt _ hMpos⟩ := by
    simp only [q, rotEmbed_apply]
    congr 1; apply Fin.ext; simp
  have hq_wrap : s(q ⟨M - 1, by omega⟩, q ⟨0, hMpos⟩) = s(a, b) := by
    rw [hq_last, hq_zero]; exact hidx
  have hq_ok : ∀ i : Fin M,
      s(q i, q ⟨(i.1 + 1) % M, Nat.mod_lt _ hMpos⟩) ∈ F ∨
      G.Adj (q i) (q ⟨(i.1 + 1) % M, Nat.mod_lt _ hMpos⟩) := by
    intro i
    have h1 := hp_ok ⟨(i.1 + (idx.1 + 1)) % M, Nat.mod_lt _ hMpos⟩
    simp only [q, rotEmbed_apply, mod_add_mod_step]
    exact h1
  have hq_disj : ∀ i : Fin M, ∀ j : Fin l, q i ≠ Q j := fun i j => hdisj _ j
  have hQorient : ∃ Q' : Fin l ↪ Fin n,
      IsPath G Finset.univ Q' ∧
      Finset.univ.image Q' = Finset.univ.image Q ∧
      (∀ i : Fin M, ∀ j : Fin l, q i ≠ Q' j) ∧
      G.Adj (q ⟨M - 1, by omega⟩) (Q' ⟨0, by omega⟩) ∧
      G.Adj (Q' ⟨l - 1, by omega⟩) (q ⟨0, hMpos⟩) := by
    rw [Sym2.eq_iff] at hq_wrap
    rcases hq_wrap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Q, hQ, rfl, hq_disj, h1 ▸ hQa, h2 ▸ hQb.symm⟩
    · refine ⟨revEmbed Q, isPath_revEmbed hQ, image_revEmbed Q, fun i j => hq_disj i _, ?_, ?_⟩
      · rw [h1]; simp only [revEmbed_apply]
        have : (⟨l - 1 - 0, by omega⟩ : Fin l) = ⟨l - 1, by omega⟩ := Fin.ext rfl
        rw [this]; exact hQb
      · rw [h2]; simp only [revEmbed_apply]
        have : (⟨l - 1 - (l - 1), by omega⟩ : Fin l) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this]; exact hQa.symm
  obtain ⟨Q', hQ', hQ'img, hQ'disj, hQ'start, hQ'end⟩ := hQorient
  let p' : Fin (M + l) ↪ Fin n :=
    ⟨fun i => if hi : i.1 < M then q ⟨i.1, hi⟩ else Q' ⟨i.1 - M, by omega⟩, by
      intro x y hxy
      dsimp only at hxy
      split_ifs at hxy with hx hy hy
      · have hv := congrArg Fin.val (q.injective hxy); dsimp at hv; exact Fin.ext hv
      · exact absurd hxy (hQ'disj _ _)
      · exact absurd hxy.symm (hQ'disj _ _)
      · have hv := congrArg Fin.val (Q'.injective hxy); dsimp at hv; exact Fin.ext (by omega)⟩
  have hpath_ne : ∀ (j : Fin M) (hj : j.1 + 1 < M),
      s(q j, q ⟨j.1 + 1, hj⟩) ≠ s(a, b) := by
    intro j hj hEq
    rw [← hq_wrap, Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have := congrArg Fin.val (q.injective h1); dsimp at this; omega
    · have h1v := congrArg Fin.val (q.injective h1); dsimp at h1v
      have h2v := congrArg Fin.val (q.injective h2); dsimp at h2v
      omega
  refine ⟨p', ?_, ?_, ?_⟩
  · rw [← hq_img, ← hQ'img]
    ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i.1 < M
      · left; refine ⟨⟨i.1, hi⟩, ?_⟩
        change q ⟨i.1, hi⟩ = (if h : i.1 < M then q ⟨i.1, h⟩ else _)
        rw [dif_pos hi]
      · right; refine ⟨⟨i.1 - M, by omega⟩, ?_⟩
        change Q' ⟨i.1 - M, by omega⟩ = (if h : i.1 < M then _ else Q' ⟨i.1 - M, by omega⟩)
        rw [dif_neg hi]
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨⟨i.1, by omega⟩, by change (if hi : i.1 < M then _ else _) = _; rw [dif_pos i.2]⟩
      · refine ⟨⟨M + j.1, by omega⟩, ?_⟩
        change (if hi : M + j.1 < M then _ else Q' ⟨M + j.1 - M, by omega⟩) = Q' j
        rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
  · intro e heF heCyc
    rw [← cycleEdges_rotEmbed hMpos p (idx.1 + 1)] at heCyc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp heCyc
    have hjlt : j.1 + 1 < M := by
      by_contra hge
      have hjlast : j.1 = M - 1 := by omega
      have hmod : (j.1 + 1) % M = 0 := by
        rw [hjlast]
        have hsum : M - 1 + 1 = M := by omega
        rw [hsum, Nat.mod_self]
      have heq1 : q j = q ⟨M - 1, by omega⟩ := congrArg q (Fin.ext hjlast)
      have heq2 : q ⟨(j.1 + 1) % M, Nat.mod_lt _ hMpos⟩ = q ⟨0, hMpos⟩ :=
        congrArg q (Fin.ext (by dsimp; exact hmod))
      rw [heq1, heq2, hq_wrap] at heF
      exact (Finset.mem_erase.mp heF).1 rfl
    refine Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, ?_⟩
    have hmod1 : (j.1 + 1) % M = j.1 + 1 := Nat.mod_eq_of_lt hjlt
    have hmod2 : (j.1 + 1) % (M + l) = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : p' ⟨j.1, by omega⟩ = q j := by
      change (if hi : j.1 < M then q ⟨j.1, hi⟩ else _) = q j; rw [dif_pos j.2]
    have h2 : p' ⟨(j.1 + 1) % (M + l), Nat.mod_lt _ (by omega)⟩ =
        q ⟨(j.1 + 1) % M, Nat.mod_lt _ hMpos⟩ := by
      change (if hi : (j.1 + 1) % (M + l) < M then q ⟨(j.1 + 1) % (M + l), hi⟩ else _) = _
      rw [dif_pos (by rw [hmod2]; omega)]
      congr 1; exact Fin.ext (by dsimp; rw [hmod1, hmod2])
    dsimp only; rw [h1, h2]
  · intro i
    by_cases h1 : i.1 + 1 < M
    · have hmodM : (i.1 + 1) % M = i.1 + 1 := Nat.mod_eq_of_lt h1
      have hmodML : (i.1 + 1) % (M + l) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hp1 : p' i = q ⟨i.1, by omega⟩ := by
        change (if hi : i.1 < M then q ⟨i.1, hi⟩ else _) = _; rw [dif_pos (by omega)]
      have hp2 : p' ⟨(i.1 + 1) % (M + l), Nat.mod_lt _ (by omega)⟩ = q ⟨i.1 + 1, h1⟩ := by
        change (if hi : (i.1 + 1) % (M + l) < M then q ⟨(i.1 + 1) % (M + l), hi⟩ else _) = _
        rw [dif_pos (by rw [hmodML]; omega)]
        congr 1; exact Fin.ext (by dsimp; exact hmodML)
      dsimp only; rw [hp1, hp2]
      have hne := hpath_ne ⟨i.1, by omega⟩ h1
      have hok := hq_ok ⟨i.1, by omega⟩
      have heq_idx : (⟨(i.1 + 1) % M, Nat.mod_lt _ hMpos⟩ : Fin M) = ⟨i.1 + 1, h1⟩ :=
        Fin.ext (by dsimp; exact hmodM)
      rw [heq_idx] at hok
      rcases hok with hF | hG
      · exact Or.inl (Finset.mem_erase.mpr ⟨hne, hF⟩)
      · exact Or.inr hG
    · by_cases h2 : i.1 < M
      · right
        have hiM : i.1 = M - 1 := by omega
        have hmodML : (i.1 + 1) % (M + l) = M := by
          rw [hiM]
          have hsum : M - 1 + 1 = M := by omega
          rw [hsum, Nat.mod_eq_of_lt (by omega)]
        have hp1 : p' i = q ⟨M - 1, by omega⟩ := by
          change (if hi : i.1 < M then q ⟨i.1, hi⟩ else _) = _
          rw [dif_pos h2]; congr 1; exact Fin.ext hiM
        have hp2 : p' ⟨(i.1 + 1) % (M + l), Nat.mod_lt _ (by omega)⟩ = Q' ⟨0, by omega⟩ := by
          change (if hi : (i.1 + 1) % (M + l) < M then _ else Q' ⟨(i.1 + 1) % (M + l) - M, by omega⟩) = _
          rw [dif_neg (by rw [hmodML]; omega)]
          congr 1; exact Fin.ext (by dsimp; rw [hmodML]; omega)
        rw [hp1, hp2]; exact hQ'start
      · by_cases h3 : i.1 + 1 < M + l
        · right
          have hmodML : (i.1 + 1) % (M + l) = i.1 + 1 := Nat.mod_eq_of_lt h3
          have hp1 : p' i = Q' ⟨i.1 - M, by omega⟩ := by
            change (if hi : i.1 < M then _ else Q' ⟨i.1 - M, by omega⟩) = _
            rw [dif_neg h2]
          have hp2 : p' ⟨(i.1 + 1) % (M + l), Nat.mod_lt _ (by omega)⟩ =
              Q' ⟨i.1 - M + 1, by omega⟩ := by
            change (if hi : (i.1 + 1) % (M + l) < M then _ else Q' ⟨(i.1 + 1) % (M + l) - M, by omega⟩) = _
            rw [dif_neg (by rw [hmodML]; omega)]
            congr 1; exact Fin.ext (by dsimp; rw [hmodML]; omega)
          rw [hp1, hp2]; exact hQ'.2 (i.1 - M) (by omega)
        · right
          have hilast : i.1 = M + l - 1 := by omega
          have hmodML : (i.1 + 1) % (M + l) = 0 := by
            rw [hilast]
            have hsum : M + l - 1 + 1 = M + l := by omega
            rw [hsum, Nat.mod_self]
          have hp1 : p' i = Q' ⟨l - 1, by omega⟩ := by
            change (if hi : i.1 < M then _ else Q' ⟨i.1 - M, by omega⟩) = _
            rw [dif_neg h2]; congr 1; exact Fin.ext (by dsimp; omega)
          have hp2 : p' ⟨(i.1 + 1) % (M + l), Nat.mod_lt _ (by omega)⟩ = q ⟨0, hMpos⟩ := by
            change (if hi : (i.1 + 1) % (M + l) < M then q ⟨(i.1 + 1) % (M + l), hi⟩ else _) = _
            rw [dif_pos (by rw [hmodML]; omega)]
            congr 1; exact Fin.ext (by dsimp; exact hmodML)
          rw [hp1, hp2]; exact hQ'end

/-! ## Section 3: Case 1 (Longest Path in S has length l >= d) -/

lemma reroute_hamiltonian_path {n l : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hl : 3 ≤ l) (P : Fin l ↪ Fin n) (hP : IsPath G S P)
    (h0all : ∀ j : Fin l, j.1 ≠ 0 → G.Adj (P ⟨0, by omega⟩) (P j))
    (i : Fin l) (hi_lo : 1 ≤ i.1) (hi_hi : i.1 + 1 < l) :
    ∃ Q : Fin l ↪ Fin n, IsPath G S Q ∧
      Q ⟨0, by omega⟩ = P ⟨l - 1, by omega⟩ ∧ Q ⟨l - 1, by omega⟩ = P i := by
  let k := l - 1 - i.1
  let σ : Fin l → Fin l := fun j =>
    if hj : j.1 < k then ⟨l - 1 - j.1, by omega⟩ else ⟨j.1 - k, by omega⟩
  have hσ_inj : Function.Injective σ := by
    intro x y hxy
    dsimp only [σ] at hxy
    split_ifs at hxy with hx hy hy
    · have hv := congrArg Fin.val hxy; dsimp at hv; exact Fin.ext (by omega)
    · have hv := congrArg Fin.val hxy; dsimp at hv; omega
    · have hv := congrArg Fin.val hxy; dsimp at hv; omega
    · have hv := congrArg Fin.val hxy; dsimp at hv; exact Fin.ext (by omega)
  let Q : Fin l ↪ Fin n := ⟨fun j => P (σ j), P.injective.comp hσ_inj⟩
  refine ⟨Q, ⟨fun j => hP.1 _, fun j hj => ?_⟩, ?_, ?_⟩
  · change G.Adj (P (if h1 : j < k then ⟨l - 1 - j, by omega⟩ else ⟨j - k, by omega⟩))
      (P (if h2 : j + 1 < k then ⟨l - 1 - (j + 1), by omega⟩ else ⟨j + 1 - k, by omega⟩))
    by_cases h1 : j + 1 < k
    · rw [dif_pos (by omega), dif_pos h1]
      have hstep := hP.2 (l - 1 - (j + 1)) (by omega)
      have heq1 : (⟨l - 1 - (j + 1) + 1, by omega⟩ : Fin l) = ⟨l - 1 - j, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq1] at hstep; exact hstep.symm
    · by_cases h2 : j < k
      · rw [dif_pos h2, dif_neg h1]
        have heq1 : (⟨l - 1 - j, by omega⟩ : Fin l) = ⟨i.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have heq2 : (⟨j + 1 - k, by omega⟩ : Fin l) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq1, heq2]
        exact (h0all ⟨i.1 + 1, by omega⟩ (by dsimp; omega)).symm
      · rw [dif_neg h2, dif_neg h1]
        have hstep := hP.2 (j - k) (by omega)
        have heq2 : (⟨j + 1 - k, by omega⟩ : Fin l) = ⟨j - k + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq2]; exact hstep
  · change P (if h1 : 0 < k then ⟨l - 1 - 0, by omega⟩ else ⟨0 - k, by omega⟩) = _
    rw [dif_pos (by omega)]
    rfl
  · change P (if h1 : l - 1 < k then ⟨l - 1 - (l - 1), by omega⟩ else ⟨l - 1 - k, by omega⟩) = P i
    rw [dif_neg (by omega)]
    congr 1; exact Fin.ext (by dsimp; omega)

lemma case1_long_path_kill {n k t l : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hm4 : 4 ≤ 2 * k + t)
    (hn : 2 * (2 * k + t) ≤ n) (c : Coloring n) (hcol : L n (2 * k + t) < usedColors c)
    (H S : Finset (Fin n))
    (hHlo : 2 * k + t ≤ H.card) (hHhi : H.card ≤ 2 * (2 * k + t) - 4)
    (hHdeg : ∀ v ∈ H, 2 * k + t - 1 ≤ degIn (repGraph c) H v)
    (hSH : Disjoint S H)
    (hSdeg : ∀ w ∈ S, 2 * (2 * k + t) - 2 - H.card + 1 ≤ degIn (repGraph c) (H ∪ S) w)
    (hScomp : ∀ C ⊆ S, C.Nonempty → (∀ a ∈ C, ∀ b ∈ S \ C, ¬ (repGraph c).Adj a b) →
      (2 * (2 * k + t) - 2 - H.card) * C.card <
        (edgesIn (repGraph c) C).card + (edgesBetween (repGraph c) C H).card)
    (P : Fin l ↪ Fin n) (hP : IsPath (repGraph c) S P)
    (hPmax : ∀ L', l < L' → ¬ ∃ q : Fin L' ↪ Fin n, IsPath (repGraph c) S q)
    (hl : 2 * (2 * k + t) - 2 - H.card ≤ l) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  set m := 2 * k + t
  set h := H.card
  set d := 2 * m - 2 - h
  set G := repGraph c
  have hd_lo : 2 ≤ d := by omega
  have hH3 : 3 ≤ H.card := by omega
  have hore1 : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ G.Adj u v → degIn G H u + degIn G H v ≥ H.card + 1 := by
    intro u hu v hv _ _
    have h1 := hHdeg u hu; have h2 := hHdeg v hv; omega
  have hPdisj : ∀ i : Fin l, P i ∉ H := fun i => Finset.disjoint_left.mp hSH (hP.1 i)
  have hPuniv : IsPath G Finset.univ P := ⟨fun _ => Finset.mem_univ _, hP.2⟩
  -- Subcase 1a: l >= d + 3
  by_cases h1a : d + 3 ≤ l
  · obtain ⟨pH, hpH⟩ := dirac_cycle hH3 (fun u hu v hv hne hna => by have := hore1 u hu v hv hne hna; omega)
    have hpH_univ : IsPath G Finset.univ pH := ⟨fun _ => Finset.mem_univ _, hpH.2.1.2⟩
    refine hasRainbow_of_two_disjoint_paths c (by omega) (by omega) pH hpH_univ P hPuniv ?_
    intro i j hEq
    exact hPdisj j (hEq ▸ hpH.2.1.1 i)
  · -- Extract connected component C of S containing P 0
    obtain ⟨C, hCS, hP0C, hCconn, hCclosed⟩ := exists_component_containing G (hP.1 ⟨0, by omega⟩)
    have hPC : IsPath G C P := ⟨path_subset_closed_component (by omega) hP hCclosed hP0C, hP.2⟩
    have hCH : Disjoint C H := Finset.disjoint_of_subset_left hCS hSH
    have hCdeg : ∀ w ∈ C, degIn G H w + degIn G C w ≥ d + 1 := by
      intro w hw
      have h1 := hSdeg w (hCS hw)
      rw [degIn_union_disjoint G hSH.symm w, ← degIn_closed_component G hCS hCclosed hw] at h1
      exact h1
    have hCmax : ∀ L', l < L' → ¬ ∃ q : Fin L' ↪ Fin n, IsPath G C q := fun L' hgt ⟨q, hq⟩ =>
      hPmax L' hgt ⟨q, fun i => hCS (hq.1 i), hq.2⟩
    have hCedge : d * C.card < (edgesIn G C).card + (edgesBetween G C H).card :=
      hScomp C hCS ⟨P ⟨0, by omega⟩, hP0C⟩ hCclosed
    have hends := longest_path_end_nbrs (by omega) hPC hCmax
    let VP : Finset (Fin n) := Finset.univ.image P
    have hVPcard : VP.card = l := by
      rw [Finset.card_image_of_injective _ P.injective, Finset.card_fin]
    have hVPsub : VP ⊆ C := by
      intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hPC.1 i
    have hVP0 : P ⟨0, by omega⟩ ∈ VP :=
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    have hVPl : P ⟨l - 1, by omega⟩ ∈ VP :=
      Finset.mem_image.mpr ⟨⟨l - 1, by omega⟩, Finset.mem_univ _, rfl⟩
    have hdeg0_C : nbrsIn G C (P ⟨0, by omega⟩) ⊆ VP.erase (P ⟨0, by omega⟩) := by
      intro w hw
      obtain ⟨hwC, hadj⟩ := mem_nbrsIn.mp hw
      obtain ⟨i, rfl⟩ := hends.1 w hwC hadj
      exact Finset.mem_erase.mpr ⟨fun hEq => G.loopless.irrefl _ (hEq ▸ hadj),
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    have hdegl_C : nbrsIn G C (P ⟨l - 1, by omega⟩) ⊆ VP.erase (P ⟨l - 1, by omega⟩) := by
      intro w hw
      obtain ⟨hwC, hadj⟩ := mem_nbrsIn.mp hw
      obtain ⟨i, rfl⟩ := hends.2 w hwC hadj
      exact Finset.mem_erase.mpr ⟨fun hEq => G.loopless.irrefl _ (hEq ▸ hadj),
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    have hdeg0_Cle : degIn G C (P ⟨0, by omega⟩) ≤ l - 1 := by
      have h1 := Finset.card_le_card hdeg0_C
      rw [Finset.card_erase_of_mem hVP0, hVPcard] at h1
      exact h1
    have hdegl_Cle : degIn G C (P ⟨l - 1, by omega⟩) ≤ l - 1 := by
      have h1 := Finset.card_le_card hdegl_C
      rw [Finset.card_erase_of_mem hVPl, hVPcard] at h1
      exact h1
    -- Subcase 1b: l = d + 2
    by_cases h1b : l = d + 2
    · by_cases hnbr0 : ∃ v ∈ H, G.Adj v (P ⟨0, by omega⟩)
      · obtain ⟨v, hvH, hadj⟩ := hnbr0
        obtain ⟨q, hq⟩ := path_of_H_attach hH3 hore1 (by omega) P hPuniv hPdisj hvH hadj
        exact hasRainbow_of_isPath c (by omega) q hq
      · by_cases hnbrl : ∃ v ∈ H, G.Adj v (P ⟨l - 1, by omega⟩)
        · obtain ⟨v, hvH, hadj⟩ := hnbrl
          have hrev_disj : ∀ i : Fin l, revEmbed P i ∉ H := fun i => hPdisj _
          have hadj' : G.Adj v (revEmbed P ⟨0, by omega⟩) := by
            simp only [revEmbed_apply]
            have : (⟨l - 1 - 0, by omega⟩ : Fin l) = ⟨l - 1, by omega⟩ := Fin.ext rfl
            rw [this]; exact hadj
          obtain ⟨q, hq⟩ := path_of_H_attach hH3 hore1 (by omega) (revEmbed P) (isPath_revEmbed hPuniv) hrev_disj hvH hadj'
          exact hasRainbow_of_isPath c (by omega) q hq
        · push Not at hnbr0 hnbrl
          have hH0 : degIn G H (P ⟨0, by omega⟩) = 0 := by
            rw [degIn, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro v hv; exact hnbr0 v (mem_nbrsIn.mp hv).1 (mem_nbrsIn.mp hv).2.symm
          have hC0 : degIn G C (P ⟨0, by omega⟩) = l - 1 := by
            have := hCdeg (P ⟨0, by omega⟩) hP0C; omega
          have h0eq : nbrsIn G C (P ⟨0, by omega⟩) = VP.erase (P ⟨0, by omega⟩) :=
            Finset.eq_of_subset_of_card_le hdeg0_C (by
              rw [Finset.card_erase_of_mem hVP0, hVPcard]; exact hC0.ge)
          have hadj_wrap : G.Adj (P ⟨l - 1, by omega⟩) (P ⟨0, by omega⟩) := by
            have hmem : P ⟨l - 1, by omega⟩ ∈ VP.erase (P ⟨0, by omega⟩) :=
              Finset.mem_erase.mpr ⟨fun hEq => by
                have := congrArg Fin.val (P.injective hEq); dsimp at this; omega, hVPl⟩
            rw [← h0eq] at hmem
            exact (mem_nbrsIn.mp hmem).2.symm
          have hPcyc : IsCycle G C P := ⟨by omega, hPC, hadj_wrap⟩
          have hCeq : C = VP := by
            by_contra hne
            have hdiffne : (C \ VP).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hVPsub)
            obtain ⟨a, ha, b, hb, hab⟩ := hCconn VP hVPsub ⟨P ⟨0, by omega⟩, hVP0⟩ hdiffne
            obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp ha
            have hbC := (Finset.mem_sdiff.mp hb).1
            have hbout : ∀ j, P j ≠ b := fun j hEq =>
              (Finset.mem_sdiff.mp hb).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hEq⟩)
            exact hCmax (l + 1) (by omega) (cycle_extend_if_outside_nbr hPcyc hbC hbout hab)
          by_cases hany : ∃ i : Fin l, ∃ v ∈ H, G.Adj v (P i)
          · obtain ⟨i, v, hvH, hadj⟩ := hany
            let R := rotEmbed (by omega) P i.1
            have hRcyc : IsCycle G C R := hPcyc.rotate i.1
            have hRuniv : IsPath G Finset.univ R := ⟨fun _ => Finset.mem_univ _, hRcyc.2.1.2⟩
            have hRdisj : ∀ j : Fin l, R j ∉ H := fun j => hPdisj _
            have hR0 : G.Adj v (R ⟨0, by omega⟩) := by
              simp only [R, rotEmbed_apply, Nat.zero_add, Nat.mod_eq_of_lt i.2]
              exact hadj
            obtain ⟨q, hq⟩ := path_of_H_attach hH3 hore1 (by omega) R hRuniv hRdisj hvH hR0
            exact hasRainbow_of_isPath c (by omega) q hq
          · push Not at hany
            have hno_CH : edgesBetween G C H = ∅ := by
              apply edgesBetween_eq_empty_of_no_adj
              intro a ha b hb hadj
              rw [hCeq] at ha
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
              exact hany i b hb hadj.symm
            rw [hno_CH, Finset.card_empty, add_zero] at hCedge
            have hCle : (edgesIn G C).card ≤ C.card.choose 2 := edgesIn_card_le_choose_two G C
            have hCcard : C.card = d + 2 := by rw [hCeq, hVPcard, h1b]
            have h2 : 2 * (d + 2).choose 2 = (d + 2) * (d + 1) := two_mul_choose_two (d + 2)
            rw [hCcard] at hCedge hCle
            nlinarith
    · -- Subcase 1c: l = d + 1
      by_cases h1c : l = d + 1
      · by_cases hpair : ∃ a ∈ H, ∃ b ∈ H, a ≠ b ∧
            G.Adj a (P ⟨0, by omega⟩) ∧ G.Adj b (P ⟨l - 1, by omega⟩)
        · obtain ⟨a, haH, b, hbH, hab, hPa, hPb⟩ := hpair
          obtain ⟨q, hq⟩ := cycle_of_H_path hH3 hore1 (by omega) P hPuniv hPdisj haH hbH hab hPa hPb
          exact universal_cycle_kill hk ht hm4 hn c hcol (by omega) q hq
        · push Not at hpair
          have hH0_pos : 1 ≤ degIn G H (P ⟨0, by omega⟩) := by
            have := hCdeg (P ⟨0, by omega⟩) hP0C; omega
          have hHl_pos : 1 ≤ degIn G H (P ⟨l - 1, by omega⟩) := by
            have := hCdeg (P ⟨l - 1, by omega⟩) (hPC.1 _); omega
          obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hH0_pos)
          obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hHl_pos)
          obtain ⟨hv0H, hv0adj⟩ := mem_nbrsIn.mp hv0
          obtain ⟨hv1H, hv1adj⟩ := mem_nbrsIn.mp hv1
          have hv0eq : v0 = v1 := by
            by_contra hne
            exact hpair v0 hv0H v1 hv1H hne hv0adj.symm hv1adj.symm
          subst hv0eq
          have hAeq : nbrsIn G H (P ⟨0, by omega⟩) = {v0} := by
            ext w; simp only [mem_nbrsIn, Finset.mem_singleton]
            constructor
            · rintro ⟨hwH, hwadj⟩
              by_contra hne
              exact hpair w hwH v0 hv0H hne hwadj.symm hv1adj.symm
            · rintro rfl; exact ⟨hv0H, hv0adj⟩
          have hBeq : nbrsIn G H (P ⟨l - 1, by omega⟩) = {v0} := by
            ext w; simp only [mem_nbrsIn, Finset.mem_singleton]
            constructor
            · rintro ⟨hwH, hwadj⟩
              by_contra hne
              exact hpair v0 hv0H w hwH (Ne.symm hne) hv0adj.symm hwadj.symm
            · rintro rfl; exact ⟨hv0H, hv1adj⟩
          have hH0_one : degIn G H (P ⟨0, by omega⟩) = 1 := by
            rw [degIn, hAeq, Finset.card_singleton]
          have hC0 : degIn G C (P ⟨0, by omega⟩) = l - 1 := by
            have := hCdeg (P ⟨0, by omega⟩) hP0C; omega
          have h0eq : nbrsIn G C (P ⟨0, by omega⟩) = VP.erase (P ⟨0, by omega⟩) :=
            Finset.eq_of_subset_of_card_le hdeg0_C (by
              rw [Finset.card_erase_of_mem hVP0, hVPcard]; exact hC0.ge)
          have h0all : ∀ j : Fin l, j.1 ≠ 0 → G.Adj (P ⟨0, by omega⟩) (P j) := by
            intro j hj
            have hmem : P j ∈ VP.erase (P ⟨0, by omega⟩) :=
              Finset.mem_erase.mpr ⟨fun hEq => hj (congrArg Fin.val (P.injective hEq)),
                Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
            rw [← h0eq] at hmem
            exact (mem_nbrsIn.mp hmem).2
          have hPcyc : IsCycle G C P := ⟨by omega, hPC, (h0all ⟨l - 1, by omega⟩ (by dsimp; omega)).symm⟩
          have hCeq : C = VP := by
            by_contra hne
            have hdiffne : (C \ VP).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hVPsub)
            obtain ⟨a, ha, b, hb, hab⟩ := hCconn VP hVPsub ⟨P ⟨0, by omega⟩, hVP0⟩ hdiffne
            obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp ha
            have hbC := (Finset.mem_sdiff.mp hb).1
            have hbout : ∀ j, P j ≠ b := fun j hEq =>
              (Finset.mem_sdiff.mp hb).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hEq⟩)
            exact hCmax (l + 1) (by omega) (cycle_extend_if_outside_nbr hPcyc hbC hbout hab)
          have hex_other : ∃ w ∈ C, ∃ b ∈ H, b ≠ v0 ∧ G.Adj b w := by
            by_contra hall
            push Not at hall
            have hdeg_le1 : ∀ w ∈ C, degIn G H w ≤ 1 := by
              intro w hw
              have hsub : nbrsIn G H w ⊆ {v0} := by
                intro b hb
                rw [Finset.mem_singleton]
                by_contra hne
                exact hall w hw b (mem_nbrsIn.mp hb).1 hne (mem_nbrsIn.mp hb).2.symm
              exact le_trans (Finset.card_le_card hsub) (by simp)
            have hbet_le : (edgesBetween G C H).card ≤ C.card := by
              rw [edgesBetween_card_eq_sum G hCH]
              calc ∑ w ∈ C, degIn G H w ≤ ∑ _w ∈ C, 1 := Finset.sum_le_sum hdeg_le1
                _ = C.card := by simp
            have hCle : (edgesIn G C).card ≤ C.card.choose 2 := edgesIn_card_le_choose_two G C
            have hCcard : C.card = d + 1 := by rw [hCeq, hVPcard, h1c]
            have h2 : 2 * (d + 1).choose 2 = (d + 1) * d := two_mul_choose_two (d + 1)
            rw [hCcard] at hCedge hCle hbet_le
            nlinarith
          obtain ⟨w, hwC, b, hbH, hbv0, hbw⟩ := hex_other
          rw [hCeq] at hwC
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwC
          have hi0 : i.1 ≠ 0 := by
            intro h0
            have heq : P i = P ⟨0, by omega⟩ := congrArg P (Fin.ext h0)
            have hmem : b ∈ nbrsIn G H (P ⟨0, by omega⟩) :=
              mem_nbrsIn.mpr ⟨hbH, heq ▸ hbw.symm⟩
            rw [hAeq, Finset.mem_singleton] at hmem
            exact hbv0 hmem
          have hilast : i.1 + 1 < l := by
            by_contra hge
            have hl1 : i.1 = l - 1 := by omega
            have heq : P i = P ⟨l - 1, by omega⟩ := congrArg P (Fin.ext hl1)
            have hmem : b ∈ nbrsIn G H (P ⟨l - 1, by omega⟩) :=
              mem_nbrsIn.mpr ⟨hbH, heq ▸ hbw.symm⟩
            rw [hBeq, Finset.mem_singleton] at hmem
            exact hbv0 hmem
          obtain ⟨Q, hQC, hQ0, hQl⟩ := reroute_hamiltonian_path (by omega) P hPC h0all i (by omega) hilast
          have hQuniv : IsPath G Finset.univ Q := ⟨fun _ => Finset.mem_univ _, hQC.2⟩
          have hQdisj : ∀ j : Fin l, Q j ∉ H := fun j => Finset.disjoint_left.mp hCH (hQC.1 j)
          obtain ⟨q, hq⟩ := cycle_of_H_path hH3 hore1 (by omega) Q hQuniv hQdisj hv0H hbH hbv0.symm
            (hQ0 ▸ hv1adj.symm) (hQl ▸ hbw)
          exact universal_cycle_kill hk ht hm4 hn c hcol (by omega) q hq
      · -- Subcase 1d: l = d
        have hld : l = d := by omega
        have hH0 : 2 ≤ degIn G H (P ⟨0, by omega⟩) := by
          have := hCdeg (P ⟨0, by omega⟩) hP0C; omega
        have hHl : 2 ≤ degIn G H (P ⟨l - 1, by omega⟩) := by
          have := hCdeg (P ⟨l - 1, by omega⟩) (hPC.1 _); omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (nbrsIn G H (P ⟨0, by omega⟩)).card from by
          have : 2 ≤ (nbrsIn G H (P ⟨0, by omega⟩)).card := hH0; omega)
        have hBne : ((nbrsIn G H (P ⟨l - 1, by omega⟩)).erase a).Nonempty := by
          rw [← Finset.card_pos]
          have hHl' : 2 ≤ (nbrsIn G H (P ⟨l - 1, by omega⟩)).card := hHl
          by_cases hmem : a ∈ nbrsIn G H (P ⟨l - 1, by omega⟩)
          · rw [Finset.card_erase_of_mem hmem]; omega
          · rw [Finset.erase_eq_of_notMem hmem]; omega
        obtain ⟨b, hb⟩ := hBne
        obtain ⟨hba, hbmem⟩ := Finset.mem_erase.mp hb
        obtain ⟨haH, haadj⟩ := mem_nbrsIn.mp ha
        obtain ⟨hbH, hbadj⟩ := mem_nbrsIn.mp hbmem
        obtain ⟨q, hq⟩ := cycle_of_H_path hH3 hore1 (by omega) P hPuniv hPdisj haH hbH hba.symm
          haadj.symm hbadj.symm
        exact universal_cycle_kill hk ht hm4 hn c hcol (by omega) q hq

/-! ## Section 4: Bridge Expansion and Path-Partition Linear Forest on H -/

structure Bridge (n : ℕ) where
  a : Fin n
  b : Fin n
  len : ℕ
  hlen : 1 ≤ len
  path : Fin len ↪ Fin n

def bridgeEdge {n : ℕ} (br : Bridge n) : Sym2 (Fin n) := s(br.a, br.b)

noncomputable def bridgeVerts {n : ℕ} : List (Bridge n) → Finset (Fin n)
  | [] => ∅
  | br :: rest => Finset.univ.image br.path ∪ bridgeVerts rest

def BridgesDisjoint {n : ℕ} : List (Bridge n) → Prop
  | [] => True
  | br :: rest => Disjoint (Finset.univ.image br.path) (bridgeVerts rest) ∧ BridgesDisjoint rest

lemma bridgeVerts_card {n : ℕ} {bs : List (Bridge n)} (hdisj : BridgesDisjoint bs) :
    (bridgeVerts bs).card = (bs.map Bridge.len).sum := by
  induction bs with
  | nil => simp [bridgeVerts]
  | cons br rest ih =>
    simp only [bridgeVerts, List.map_cons, List.sum_cons]
    rw [Finset.card_union_of_disjoint hdisj.1, Finset.card_image_of_injective _ br.path.injective,
      Finset.card_fin, ih hdisj.2]

lemma degIn_bridgeVerts {n : ℕ} (G : SimpleGraph (Fin n)) {bs : List (Bridge n)}
    (hdisj : BridgesDisjoint bs) (u : Fin n) :
    degIn G (bridgeVerts bs) u =
      (bs.map (fun br => degIn G (Finset.univ.image br.path) u)).sum := by
  induction bs with
  | nil => simp [bridgeVerts, degIn_empty]
  | cons br rest ih =>
    simp only [bridgeVerts, List.map_cons, List.sum_cons]
    rw [degIn_union_disjoint G hdisj.1 u, ih hdisj.2]

lemma bridgeVerts_subset_of_mem {n : ℕ} {bs : List (Bridge n)} {br : Bridge n} (hmem : br ∈ bs) :
    Finset.univ.image br.path ⊆ bridgeVerts bs := by
  induction bs with
  | nil => simp at hmem
  | cons b rest ih =>
    simp only [bridgeVerts]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact Finset.subset_union_left
    · exact (ih hrest).trans Finset.subset_union_right

lemma expand_cycle_by_list {n M : ℕ} {G : SimpleGraph (Fin n)} (hM : 3 ≤ M)
    (bs : List (Bridge n))
    (hnodup : (bs.map bridgeEdge).Nodup)
    (hdisj : BridgesDisjoint bs)
    (hvalid : ∀ br ∈ bs, IsPath G Finset.univ br.path ∧
      G.Adj br.a (br.path ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one br.hlen⟩) ∧
      G.Adj br.b (br.path ⟨br.len - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one br.hlen) Nat.zero_lt_one⟩))
    (p : Fin M ↪ Fin n)
    (hp_disj : Disjoint (Finset.univ.image p) (bridgeVerts bs))
    (hF_sub : (bs.map bridgeEdge).toFinset ⊆ cycleEdges (by omega) p)
    (hp_ok : ∀ i : Fin M,
      let e := s(p i, p ⟨(i.1 + 1) % M, Nat.mod_lt _ (by omega)⟩)
      e ∈ (bs.map bridgeEdge).toFinset ∨
        G.Adj (p i) (p ⟨(i.1 + 1) % M, Nat.mod_lt _ (by omega)⟩)) :
    ∃ M' : ℕ, M' = M + (bs.map Bridge.len).sum ∧ ∃ q : Fin M' ↪ Fin n, IsCycle G Finset.univ q := by
  induction bs generalizing M with
  | nil =>
    refine ⟨M, by simp, p, hM, ⟨fun _ => Finset.mem_univ _, fun i hi => ?_⟩, ?_⟩
    · rcases hp_ok ⟨i, by omega⟩ with hF | hG
      · simp at hF
      · have hmod : (i + 1) % M = i + 1 := Nat.mod_eq_of_lt hi
        simpa [hmod] using hG
    · rcases hp_ok ⟨M - 1, by omega⟩ with hF | hG
      · simp at hF
      · have hmod : (M - 1 + 1) % M = 0 := by
          have hsum : M - 1 + 1 = M := by omega
          rw [hsum, Nat.mod_self]
        simpa [hmod] using hG
  | cons br rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hbr_not, hrest_nodup⟩ := hnodup
    have hbr_val := hvalid br (List.mem_cons_self ..)
    have hrest_val : ∀ b ∈ rest, IsPath G Finset.univ b.path ∧
        G.Adj b.a (b.path ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one b.hlen⟩) ∧
        G.Adj b.b (b.path ⟨b.len - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one b.hlen) Nat.zero_lt_one⟩) :=
      fun b hb => hvalid b (List.mem_cons_of_mem _ hb)
    have he_cyc : s(br.a, br.b) ∈ cycleEdges (by omega) p :=
      hF_sub (List.mem_toFinset.mpr (List.mem_cons_self ..))
    have hp_br_disj : ∀ i : Fin M, ∀ j : Fin br.len, p i ≠ br.path j := by
      intro i j hEq
      have h1 : p i ∈ Finset.univ.image p := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have h2 : p i ∈ bridgeVerts (br :: rest) := by
        simp only [bridgeVerts, Finset.mem_union]
        left; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hEq.symm⟩
      exact Finset.disjoint_left.mp hp_disj h1 h2
    obtain ⟨p', hp'img, hp'cyc, hp'ok⟩ :=
      expand_cycle_one_edge hM br.hlen p ((br :: rest).map bridgeEdge).toFinset hp_ok
        he_cyc br.path hbr_val.1 hp_br_disj hbr_val.2.1 hbr_val.2.2
    have herase : ((br :: rest).map bridgeEdge).toFinset.erase s(br.a, br.b) =
        (rest.map bridgeEdge).toFinset := by
      ext e
      simp only [Finset.mem_erase, List.map_cons, List.mem_toFinset, List.mem_cons]
      constructor
      · rintro ⟨hne, rfl | hmem⟩
        · exact absurd rfl hne
        · exact hmem
      · intro hmem
        refine ⟨fun hEq => ?_, Or.inr hmem⟩
        change s(br.a, br.b) ∉ rest.map bridgeEdge at hbr_not
        exact hbr_not (hEq ▸ hmem)
    rw [herase] at hp'cyc hp'ok
    have hp'_disj : Disjoint (Finset.univ.image p') (bridgeVerts rest) := by
      rw [hp'img]
      exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_right Finset.subset_union_right hp_disj, hdisj.1⟩
    have hrest_sub : (rest.map bridgeEdge).toFinset ⊆ cycleEdges (by omega) p' := by
      intro e he
      refine hp'cyc e he (hF_sub ?_)
      simp only [List.map_cons, List.mem_toFinset, List.mem_cons]
      exact Or.inr (List.mem_toFinset.mp he)
    have hbrlen := br.hlen
    obtain ⟨M', hM'eq, q, hq⟩ := ih (by omega) hrest_nodup hdisj.2 hrest_val p' hp'_disj hrest_sub hp'ok
    refine ⟨M', ?_, q, hq⟩
    simp only [List.map_cons, List.sum_cons]
    omega

def chainEdges {n : ℕ} : List (Fin n) → List (Sym2 (Fin n))
  | [] => []
  | [_] => []
  | x :: y :: rest => s(x, y) :: chainEdges (y :: rest)

lemma chainEdges_length {n : ℕ} (c : List (Fin n)) : (chainEdges c).length = c.length - 1 := by
  match c with
  | [] => simp [chainEdges]
  | [_] => simp [chainEdges]
  | x :: y :: rest =>
    have ih := chainEdges_length (y :: rest)
    simp only [chainEdges, List.length_cons] at ih ⊢
    omega

lemma mem_chainEdges_imp_mem {n : ℕ} {c : List (Fin n)} {x y : Fin n}
    (h : s(x, y) ∈ chainEdges c) : x ∈ c ∧ y ∈ c := by
  match c with
  | [] => simp [chainEdges] at h
  | [_] => simp [chainEdges] at h
  | a :: b :: rest =>
    simp only [chainEdges, List.mem_cons] at h
    rcases h with hEq | htail
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
      · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), List.mem_cons_self ..⟩
    · obtain ⟨hx, hy⟩ := mem_chainEdges_imp_mem htail
      exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩

lemma mem_chainEdges_append {n : ℕ} (c1 c2 : List (Fin n)) (h1 : c1 ≠ []) (h2 : c2 ≠ [])
    (e : Sym2 (Fin n)) :
    e ∈ chainEdges (c1 ++ c2) ↔
      e ∈ chainEdges c1 ∨ e ∈ chainEdges c2 ∨ e = s(c1.getLast h1, c2.head h2) := by
  match c1 with
  | [] => exact absurd rfl h1
  | [a] =>
    match c2 with
    | [] => exact absurd rfl h2
    | b :: rest =>
      simp only [List.singleton_append, chainEdges, List.mem_cons, List.not_mem_nil, false_or,
        List.getLast_singleton, List.head_cons]
      tauto
  | a :: b :: rest =>
    have h1' : b :: rest ≠ [] := List.cons_ne_nil _ _
    have ih := mem_chainEdges_append (b :: rest) c2 h1' h2 e
    have hlast : (a :: b :: rest).getLast h1 = (b :: rest).getLast h1' :=
      List.getLast_cons h1'
    simp only [List.cons_append, chainEdges, List.mem_cons, hlast] at ih ⊢
    tauto

lemma mem_chainEdges_reverse {n : ℕ} (c : List (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ chainEdges c.reverse ↔ e ∈ chainEdges c := by
  match c with
  | [] => simp [chainEdges]
  | [a] => simp [chainEdges]
  | a :: b :: rest =>
    have h1 : (b :: rest).reverse ≠ [] := by simp
    have h2 : ([a] : List (Fin n)) ≠ [] := by simp
    rw [List.reverse_cons, mem_chainEdges_append _ _ h1 h2 e]
    have ih := mem_chainEdges_reverse (b :: rest) e
    have hlast : (b :: rest).reverse.getLast h1 = b := by
      rw [List.getLast_reverse]; rfl
    simp only [chainEdges, List.not_mem_nil, false_or, hlast, List.head_cons, List.mem_cons,
      Sym2.eq_swap (a := b) (b := a)] at ih ⊢
    tauto

lemma chainEdges_subset_append {n : ℕ} (L1 L2 : List (Fin n)) :
    (∀ e ∈ chainEdges L1, e ∈ chainEdges (L1 ++ L2)) ∧
    (∀ e ∈ chainEdges L2, e ∈ chainEdges (L1 ++ L2)) := by
  by_cases h1 : L1 = []
  · subst h1; simp [chainEdges]
  · by_cases h2 : L2 = []
    · subst h2; simp [chainEdges]
    · constructor
      · intro e he; exact (mem_chainEdges_append L1 L2 h1 h2 e).mpr (Or.inl he)
      · intro e he; exact (mem_chainEdges_append L1 L2 h1 h2 e).mpr (Or.inr (Or.inl he))

lemma flatMap_chainEdges_subset_flatten {n : ℕ} (comps : List (List (Fin n))) :
    ∀ e ∈ comps.flatMap chainEdges, e ∈ chainEdges comps.flatten := by
  induction comps with
  | nil => simp
  | cons c rest ih =>
    intro e he
    simp only [List.flatMap_cons, List.mem_append, List.flatten_cons] at he ⊢
    rcases he with hc | hrest
    · exact (chainEdges_subset_append c rest.flatten).1 e hc
    · exact (chainEdges_subset_append c rest.flatten).2 e (ih e hrest)

lemma mem_chainEdges_exists_idx {n : ℕ} {L : List (Fin n)} {e : Sym2 (Fin n)}
    (he : e ∈ chainEdges L) :
    ∃ i : ℕ, ∃ hi : i + 1 < L.length, e = s(L[i]'(by omega), L[i + 1]'hi) := by
  match L with
  | [] => simp [chainEdges] at he
  | [_] => simp [chainEdges] at he
  | a :: b :: rest =>
    simp only [chainEdges, List.mem_cons] at he
    rcases he with rfl | htail
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := mem_chainEdges_exists_idx htail
      exact ⟨i + 1, by simp at hi ⊢; omega, rfl⟩

lemma not_mem_internals_imp_endpoint {n : ℕ} {c : List (Fin n)} (hc : c ≠ [])
    {x : Fin n} (hx : x ∈ c) (hni : x ∉ c.tail.dropLast) :
    x = c.head hc ∨ x = c.getLast hc := by
  match c with
  | [] => exact absurd rfl hc
  | [a] =>
    simp only [List.mem_singleton] at hx
    exact Or.inl hx
  | a :: b :: rest =>
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact Or.inl rfl
    · right
      have htne : b :: rest ≠ [] := List.cons_ne_nil _ _
      have hdecomp : (b :: rest).dropLast ++ [(b :: rest).getLast htne] = b :: rest :=
        List.dropLast_append_getLast htne
      rw [← hdecomp, List.mem_append, List.mem_singleton] at hxt
      rcases hxt with hdl | hlast
      · exact absurd hdl hni
      · rw [List.getLast_cons htne]; exact hlast

lemma sum_internals_le_edges {n : ℕ} (comps : List (List (Fin n)))
    (hne : ∀ c ∈ comps, c ≠ []) :
    let E := (comps.flatMap chainEdges).length
    let I := (comps.flatMap (fun c => c.tail.dropLast)).length
    (E = 0 → I = 0) ∧ (1 ≤ E → I + 1 ≤ E) := by
  induction comps with
  | nil => simp
  | cons c rest ih =>
    have hc : c ≠ [] := hne c (List.mem_cons_self ..)
    have hrest : ∀ r ∈ rest, r ≠ [] := fun r hr => hne r (List.mem_cons_of_mem _ hr)
    obtain ⟨ih0, ih1⟩ := ih hrest
    have hclen : 1 ≤ c.length := List.length_pos_of_ne_nil hc
    have hce : (chainEdges c).length = c.length - 1 := chainEdges_length c
    have hci : (c.tail.dropLast).length = c.length - 2 := by simp; omega
    simp only [List.flatMap_cons, List.length_append, hce, hci]
    constructor
    · intro hE0
      have hre0 : (rest.flatMap chainEdges).length = 0 := by omega
      have hri0 := ih0 hre0
      omega
    · intro hE1
      by_cases hc2 : 2 ≤ c.length
      · have hri_le : (rest.flatMap (fun c => c.tail.dropLast)).length ≤
            (rest.flatMap chainEdges).length := by
          by_cases hre0 : (rest.flatMap chainEdges).length = 0
          · have := ih0 hre0; omega
          · have := ih1 (by omega); omega
        omega
      · have hc1 : c.length = 1 := by omega
        have hre1 : 1 ≤ (rest.flatMap chainEdges).length := by omega
        have := ih1 hre1
        omega

lemma flatten_map_singleton {α : Type*} (L : List α) :
    (L.map (fun x => [x])).flatten = L := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [ih]

structure PathPart {n : ℕ} (H : Finset (Fin n)) where
  comps : List (List (Fin n))
  nonempty : ∀ c ∈ comps, c ≠ []
  nodup : comps.flatten.Nodup
  mem_iff : ∀ x, x ∈ comps.flatten ↔ x ∈ H

noncomputable def initPathPart {n : ℕ} (H : Finset (Fin n)) : PathPart H where
  comps := H.toList.map (fun v => [v])
  nonempty := by
    intro c hc
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
    simp
  nodup := by
    rw [flatten_map_singleton]
    exact H.nodup_toList
  mem_iff := by
    intro x
    rw [flatten_map_singleton]
    exact Finset.mem_toList

noncomputable def PathPart.edges {n : ℕ} {H : Finset (Fin n)} (P : PathPart H) :
    Finset (Sym2 (Fin n)) :=
  (P.comps.flatMap chainEdges).toFinset

def PathPart.numEdges {n : ℕ} {H : Finset (Fin n)} (P : PathPart H) : ℕ :=
  (P.comps.flatMap chainEdges).length

noncomputable def PathPart.internals {n : ℕ} {H : Finset (Fin n)} (P : PathPart H) :
    Finset (Fin n) :=
  (P.comps.flatMap (fun c => c.tail.dropLast)).toFinset

lemma initPathPart_edges {n : ℕ} (H : Finset (Fin n)) : (initPathPart H).edges = ∅ := by
  simp only [PathPart.edges, initPathPart, List.flatMap_map, chainEdges]
  have hnil : (H.toList.flatMap (fun _ => ([] : List (Sym2 (Fin n))))) = [] := by
    induction H.toList with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  rw [hnil]; simp

lemma initPathPart_numEdges {n : ℕ} (H : Finset (Fin n)) : (initPathPart H).numEdges = 0 := by
  simp only [PathPart.numEdges, initPathPart, List.flatMap_map, chainEdges]
  have hnil : (H.toList.flatMap (fun _ => ([] : List (Sym2 (Fin n))))) = [] := by
    induction H.toList with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  rw [hnil]; rfl

lemma PathPart.edges_card_le_numEdges {n : ℕ} {H : Finset (Fin n)} (P : PathPart H) :
    P.edges.card ≤ P.numEdges :=
  List.toFinset_card_le _

lemma PathPart.card_internals_le {n : ℕ} {H : Finset (Fin n)} (P : PathPart H) :
    P.internals.card ≤ if P.numEdges = 0 then 0 else P.numEdges - 1 := by
  have hle : P.internals.card ≤ (P.comps.flatMap (fun c => c.tail.dropLast)).length :=
    List.toFinset_card_le _
  obtain ⟨h0, h1⟩ := sum_internals_le_edges P.comps P.nonempty
  unfold PathPart.numEdges
  by_cases hE0 : (P.comps.flatMap chainEdges).length = 0
  · rw [if_pos hE0]; have := h0 hE0; omega
  · rw [if_neg hE0]; have := h1 (by omega); omega

lemma PathPart.exists_spanning_path {n : ℕ} {H : Finset (Fin n)} (P : PathPart H) :
    ∃ p0 : Fin H.card ↪ Fin n, (∀ i, p0 i ∈ H) ∧ P.edges ⊆ pathEdges p0 := by
  set L := P.comps.flatten
  have hL_toFinset : L.toFinset = H := by
    ext x; rw [List.mem_toFinset]; exact P.mem_iff x
  have hL_len : L.length = H.card := by
    rw [← hL_toFinset, List.toFinset_card_of_nodup P.nodup]
  let p0 : Fin H.card ↪ Fin n :=
    ⟨fun i => L[i.1]'(by omega), by
      intro x y hxy
      have hv := (List.Nodup.getElem_inj_iff P.nodup).mp hxy
      exact Fin.ext hv⟩
  refine ⟨p0, fun i => (P.mem_iff _).mp (List.getElem_mem (l := L) (n := i.1) (by omega)), ?_⟩
  intro e he
  have heL : e ∈ chainEdges L := flatMap_chainEdges_subset_flatten P.comps e (List.mem_toFinset.mp he)
  obtain ⟨i, hi, rfl⟩ := mem_chainEdges_exists_idx heL
  refine Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, rfl⟩

lemma exists_orient_last {n : ℕ} {c : List (Fin n)} (hc : c ≠ []) {a : Fin n}
    (ha : a = c.head hc ∨ a = c.getLast hc) :
    ∃ c' : List (Fin n), List.Perm c' c ∧ ∃ hc' : c' ≠ [], c'.getLast hc' = a ∧
      ∀ e, e ∈ chainEdges c' ↔ e ∈ chainEdges c := by
  rcases ha with rfl | rfl
  · refine ⟨c.reverse, List.reverse_perm c, by simp [hc], ?_, mem_chainEdges_reverse c⟩
    exact List.getLast_reverse _
  · exact ⟨c, List.Perm.refl c, hc, rfl, fun _ => Iff.rfl⟩

lemma exists_orient_head {n : ℕ} {c : List (Fin n)} (hc : c ≠ []) {b : Fin n}
    (hb : b = c.head hc ∨ b = c.getLast hc) :
    ∃ c' : List (Fin n), List.Perm c' c ∧ ∃ hc' : c' ≠ [], c'.head hc' = b ∧
      ∀ e, e ∈ chainEdges c' ↔ e ∈ chainEdges c := by
  rcases hb with rfl | rfl
  · exact ⟨c, List.Perm.refl c, hc, rfl, fun _ => Iff.rfl⟩
  · refine ⟨c.reverse, List.reverse_perm c, by simp [hc], ?_, mem_chainEdges_reverse c⟩
    exact List.head_reverse _

lemma perm_flatten {α : Type*} {L1 L2 : List (List α)} (h : List.Perm L1 L2) :
    List.Perm L1.flatten L2.flatten := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => exact ih.append_left x
  | swap x y L =>
    simp only [List.flatten_cons, ← List.append_assoc]
    exact (List.perm_append_comm).append_right L.flatten
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma perm_flatMap {α β : Type*} (f : α → List β) {L1 L2 : List α} (h : List.Perm L1 L2) :
    List.Perm (L1.flatMap f) (L2.flatMap f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => exact ih.append_left (f x)
  | swap x y L =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact (List.perm_append_comm).append_right (L.flatMap f)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma PathPart.pick_and_merge {n : ℕ} {H : Finset (Fin n)} (P : PathPart H)
    {A1 A2 : Finset (Fin n)} (hA1 : A1 ⊆ H) (hA2 : A2 ⊆ H)
    (hc1 : 1 ≤ (A1 \ P.internals).card) (hc2 : 3 ≤ (A2 \ P.internals).card) :
    ∃ a ∈ A1, ∃ b ∈ A2, ∃ P' : PathPart H,
      s(a, b) ∉ P.edges ∧ P'.edges = insert s(a, b) P.edges ∧ P'.numEdges = P.numEdges + 1 := by
  obtain ⟨a, ha_diff⟩ := Finset.card_pos.mp (by omega : 0 < (A1 \ P.internals).card)
  obtain ⟨haA1, ha_ni⟩ := Finset.mem_sdiff.mp ha_diff
  have haH : a ∈ H := hA1 haA1
  obtain ⟨c1, hc1_mem, ha_c1⟩ := List.mem_flatten.mp ((P.mem_iff a).mpr haH)
  have hc1_ne : c1 ≠ [] := P.nonempty c1 hc1_mem
  have ha_ni_c1 : a ∉ c1.tail.dropLast := by
    intro hmem
    apply ha_ni
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c1, hc1_mem, hmem⟩)
  have ha_end : a = c1.head hc1_ne ∨ a = c1.getLast hc1_ne :=
    not_mem_internals_imp_endpoint hc1_ne ha_c1 ha_ni_c1
  -- Show at most 2 elements of A2 \ P.internals lie in c1
  have hsub_in : ((A2 \ P.internals).filter (fun x => x ∈ c1)) ⊆ {c1.head hc1_ne, c1.getLast hc1_ne} := by
    intro x hx
    obtain ⟨hx_diff, hx_c1⟩ := Finset.mem_filter.mp hx
    have hx_ni : x ∉ c1.tail.dropLast := fun hmem =>
      (Finset.mem_sdiff.mp hx_diff).2 (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c1, hc1_mem, hmem⟩))
    rcases not_mem_internals_imp_endpoint hc1_ne hx_c1 hx_ni with rfl | rfl <;> simp
  have hcard_in : ((A2 \ P.internals).filter (fun x => x ∈ c1)).card ≤ 2 :=
    le_trans (Finset.card_le_card hsub_in) (Finset.card_le_two)
  have hex_b : ∃ b ∈ A2 \ P.internals, b ∉ c1 := by
    by_contra hnone
    push Not at hnone
    have heq : (A2 \ P.internals).filter (fun x => x ∈ c1) = A2 \ P.internals :=
      Finset.filter_true_of_mem hnone
    rw [heq] at hcard_in; omega
  obtain ⟨b, hb_diff, hb_not_c1⟩ := hex_b
  obtain ⟨hbA2, hb_ni⟩ := Finset.mem_sdiff.mp hb_diff
  have hbH : b ∈ H := hA2 hbA2
  -- Decompose P.comps around c1 and c2
  obtain ⟨pre1, suf1, hcomp1⟩ := List.append_of_mem hc1_mem
  let rest1 := pre1 ++ suf1
  have hperm1 : List.Perm P.comps (c1 :: rest1) := by
    rw [hcomp1]; exact List.perm_middle
  have hflat1 : List.Perm P.comps.flatten (c1 ++ rest1.flatten) := by
    simpa [List.flatten_cons] using perm_flatten hperm1
  have hb_in_rest1_flat : b ∈ rest1.flatten := by
    have hmem : b ∈ c1 ++ rest1.flatten := hflat1.subset ((P.mem_iff b).mpr hbH)
    rcases List.mem_append.mp hmem with hbc1 | hbrest
    · exact absurd hbc1 hb_not_c1
    · exact hbrest
  obtain ⟨c2, hc2_mem1, hb_c2⟩ := List.mem_flatten.mp hb_in_rest1_flat
  have hc2_mem : c2 ∈ P.comps := hperm1.symm.subset (List.mem_cons_of_mem _ hc2_mem1)
  have hc2_ne : c2 ≠ [] := P.nonempty c2 hc2_mem
  have hb_ni_c2 : b ∉ c2.tail.dropLast := fun hmem =>
    hb_ni (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c2, hc2_mem, hmem⟩))
  have hb_end : b = c2.head hc2_ne ∨ b = c2.getLast hc2_ne :=
    not_mem_internals_imp_endpoint hc2_ne hb_c2 hb_ni_c2
  obtain ⟨pre2, suf2, hcomp2⟩ := List.append_of_mem hc2_mem1
  let rest2 := pre2 ++ suf2
  have hperm2 : List.Perm rest1 (c2 :: rest2) := by
    rw [hcomp2]; exact List.perm_middle
  have hperm12 : List.Perm P.comps (c1 :: c2 :: rest2) :=
    hperm1.trans (List.Perm.cons c1 hperm2)
  -- Orient c1 to end at a, c2 to start at b
  obtain ⟨c1', hc1'perm, hc1'ne, hc1'last, hc1'edges⟩ := exists_orient_last hc1_ne ha_end
  obtain ⟨c2', hc2'perm, hc2'ne, hc2'head, hc2'edges⟩ := exists_orient_head hc2_ne hb_end
  let comps' : List (List (Fin n)) := (c1' ++ c2') :: rest2
  have hflat_perm : List.Perm comps'.flatten P.comps.flatten := by
    have h1 : List.Perm (c1' ++ c2' ++ rest2.flatten) (c1 ++ c2 ++ rest2.flatten) :=
      (hc1'perm.append hc2'perm).append_right rest2.flatten
    have h2 : List.Perm (c1 ++ c2 ++ rest2.flatten) P.comps.flatten := by
      have := perm_flatten hperm12.symm
      simpa [List.flatten_cons, List.append_assoc] using this
    simpa [comps', List.flatten_cons, List.append_assoc] using h1.trans h2
  let P' : PathPart H :=
    { comps := comps'
      nonempty := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hrest
        · simp [hc1'ne]
        · exact P.nonempty c (hperm12.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest)))
      nodup := hflat_perm.nodup_iff.mpr P.nodup
      mem_iff := fun x => hflat_perm.mem_iff.trans (P.mem_iff x) }
  -- Prove s(a, b) not in P.edges
  have hab_not : s(a, b) ∉ P.edges := by
    intro hmem
    obtain ⟨c, hc_mem, hab_c⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hmem)
    obtain ⟨hac, hbc⟩ := mem_chainEdges_imp_mem hab_c
    have hc_in : c = c1 ∨ c ∈ rest1 := List.mem_cons.mp (hperm1.subset hc_mem)
    rcases hc_in with rfl | hc_rest1
    · exact hb_not_c1 hbc
    · have hnd : (c1 ++ rest1.flatten).Nodup := hflat1.nodup_iff.mp P.nodup
      have ha_rest1 : a ∈ rest1.flatten := List.mem_flatten.mpr ⟨c, hc_rest1, hac⟩
      exact (List.nodup_append.mp hnd).2.2 a ha_c1 a ha_rest1 rfl
  -- Prove P'.edges = insert s(a, b) P.edges
  have hP'edges : P'.edges = insert s(a, b) P.edges := by
    have hpf := perm_flatMap chainEdges hperm12
    ext e
    simp only [PathPart.edges, P', comps', List.mem_toFinset, Finset.mem_insert]
    rw [hpf.mem_iff]
    simp only [List.flatMap_cons, List.mem_append, mem_chainEdges_append c1' c2' hc1'ne hc2'ne e,
      hc1'edges, hc2'edges, hc1'last, hc2'head]
    constructor
    · rintro ((h1 | h2 | hEq) | h3)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inl hEq
      · exact Or.inr (Or.inr (Or.inr h3))
    · rintro (hEq | h1 | h2 | h3)
      · exact Or.inl (Or.inr (Or.inr hEq))
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (Or.inl h2))
      · exact Or.inr h3
  -- Prove P'.numEdges = P.numEdges + 1
  have hP'num : P'.numEdges = P.numEdges + 1 := by
    have hpf := perm_flatMap chainEdges hperm12
    have hlen_eq : P.numEdges = (chainEdges c1).length + (chainEdges c2).length +
        (rest2.flatMap chainEdges).length := by
      unfold PathPart.numEdges
      rw [hpf.length_eq]
      simp only [List.flatMap_cons, List.length_append, Nat.add_assoc]
    have hlen' : P'.numEdges = (chainEdges (c1' ++ c2')).length + (rest2.flatMap chainEdges).length := by
      unfold PathPart.numEdges
      simp only [P', comps', List.flatMap_cons, List.length_append]
    rw [hlen', hlen_eq, chainEdges_length, chainEdges_length, chainEdges_length,
      List.length_append, hc1'perm.length_eq, hc2'perm.length_eq]
    have h1pos : 1 ≤ c1.length := List.length_pos_of_ne_nil hc1_ne
    have h2pos : 1 ≤ c2.length := List.length_pos_of_ne_nil hc2_ne
    omega
  exact ⟨a, haA1, b, hbA2, P', hab_not, hP'edges, hP'num⟩

/-! ## Section 5: Case 2 (All Paths in S Have Length <= d - 1, Greedy Extraction) -/

lemma nbrs_on_earlier_longest_path {n l1 l2 : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    (_hl1 : 1 ≤ l1) (hl2 : 1 ≤ l2)
    (P : Fin l1 ↪ Fin n) (hP : IsPath G U P)
    (hPmax : ∀ L', l1 < L' → ¬ ∃ q : Fin L' ↪ Fin n, IsPath G U q)
    (Q : Fin l2 ↪ Fin n) (hQ : IsPath G (U \ Finset.univ.image P) Q) :
    degIn G (Finset.univ.image P) (Q ⟨0, by omega⟩) ≤
      if l1 ≤ 2 * l2 then 0 else (l1 - 2 * l2 + 1) / 2 := by
  set u := Q ⟨0, by omega⟩
  set VP := Finset.univ.image P
  have hQU : ∀ j : Fin l2, Q j ∈ U := fun j => (Finset.mem_sdiff.mp (hQ.1 j)).1
  have hPQ_disj : ∀ i : Fin l1, ∀ j : Fin l2, P i ≠ Q j := fun i j hEq =>
    (Finset.mem_sdiff.mp (hQ.1 j)).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hEq⟩)
  -- Fact 1: no neighbor within distance < l2 of P 0
  have hfar_lo : ∀ i : Fin l1, G.Adj u (P i) → l2 ≤ i.1 := by
    intro i hadj
    by_contra hlt
    push Not at hlt
    let R : Fin (l2 + (l1 - i.1)) ↪ Fin n :=
      ⟨fun j => if hj : j.1 < l2 then revEmbed Q ⟨j.1, hj⟩ else P ⟨i.1 + (j.1 - l2), by omega⟩, by
        intro x y hxy
        dsimp only at hxy
        split_ifs at hxy with hx hy hy
        · have hv := congrArg Fin.val ((revEmbed Q).injective hxy); dsimp at hv; exact Fin.ext hv
        · exact absurd hxy.symm (hPQ_disj _ _)
        · exact absurd hxy (hPQ_disj _ _)
        · have hv := congrArg Fin.val (P.injective hxy); dsimp at hv; exact Fin.ext (by omega)⟩
    refine hPmax (l2 + (l1 - i.1)) (by omega) ⟨R, fun j => ?_, fun j hj => ?_⟩
    · change (if h1 : j.1 < l2 then revEmbed Q ⟨j.1, h1⟩ else P ⟨i.1 + (j.1 - l2), by omega⟩) ∈ U
      split_ifs
      · exact hQU _
      · exact hP.1 _
    · change G.Adj (if h1 : j < l2 then revEmbed Q ⟨j, h1⟩ else P ⟨i.1 + (j - l2), by omega⟩)
        (if h2 : j + 1 < l2 then revEmbed Q ⟨j + 1, h2⟩ else P ⟨i.1 + (j + 1 - l2), by omega⟩)
      by_cases h1 : j + 1 < l2
      · rw [dif_pos (by omega), dif_pos h1]
        exact (isPath_revEmbed hQ).2 j h1
      · by_cases h2 : j < l2
        · rw [dif_pos h2, dif_neg h1]
          simp only [revEmbed_apply]
          have heq1 : (⟨l2 - 1 - j, by omega⟩ : Fin l2) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          have heq2 : (⟨i.1 + (j + 1 - l2), by omega⟩ : Fin l1) = i := Fin.ext (by dsimp; omega)
          rw [heq1, heq2]; exact hadj
        · rw [dif_neg h2, dif_neg h1]
          have hstep := hP.2 (i.1 + (j - l2)) (by omega)
          have heq2 : (⟨i.1 + (j + 1 - l2), by omega⟩ : Fin l1) = ⟨i.1 + (j - l2) + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq2]; exact hstep
  -- Fact 2: no neighbor within distance < l2 of P (l1 - 1)
  have hfar_hi : ∀ i : Fin l1, G.Adj u (P i) → i.1 + l2 < l1 := by
    intro i hadj
    by_contra hge
    push Not at hge
    let R : Fin ((i.1 + 1) + l2) ↪ Fin n :=
      ⟨fun j => if hj : j.1 < i.1 + 1 then P ⟨j.1, by omega⟩ else Q ⟨j.1 - (i.1 + 1), by omega⟩, by
        intro x y hxy
        dsimp only at hxy
        split_ifs at hxy with hx hy hy
        · have hv := congrArg Fin.val (P.injective hxy); dsimp at hv; exact Fin.ext hv
        · exact absurd hxy (hPQ_disj _ _)
        · exact absurd hxy.symm (hPQ_disj _ _)
        · have hv := congrArg Fin.val (Q.injective hxy); dsimp at hv; exact Fin.ext (by omega)⟩
    refine hPmax ((i.1 + 1) + l2) (by omega) ⟨R, fun j => ?_, fun j hj => ?_⟩
    · change (if h1 : j.1 < i.1 + 1 then P ⟨j.1, by omega⟩ else Q ⟨j.1 - (i.1 + 1), by omega⟩) ∈ U
      split_ifs
      · exact hP.1 _
      · exact hQU _
    · change G.Adj (if h1 : j < i.1 + 1 then P ⟨j, by omega⟩ else Q ⟨j - (i.1 + 1), by omega⟩)
        (if h2 : j + 1 < i.1 + 1 then P ⟨j + 1, by omega⟩ else Q ⟨j + 1 - (i.1 + 1), by omega⟩)
      by_cases h1 : j + 1 < i.1 + 1
      · rw [dif_pos (by omega), dif_pos h1]
        exact hP.2 j (by omega)
      · by_cases h2 : j < i.1 + 1
        · rw [dif_pos h2, dif_neg h1]
          have heq1 : (⟨j, by omega⟩ : Fin l1) = i := Fin.ext (by dsimp; omega)
          have heq2 : (⟨j + 1 - (i.1 + 1), by omega⟩ : Fin l2) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq1, heq2]; exact hadj.symm
        · rw [dif_neg h2, dif_neg h1]
          have hstep := hQ.2 (j - (i.1 + 1)) (by omega)
          have heq2 : (⟨j + 1 - (i.1 + 1), by omega⟩ : Fin l2) = ⟨j - (i.1 + 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq2]; exact hstep
  -- Fact 3: no two consecutive vertices on P are adjacent to u
  have hno_consec : ∀ i : ℕ, (hi : i + 1 < l1) →
      G.Adj u (P ⟨i, by omega⟩) → ¬ G.Adj u (P ⟨i + 1, hi⟩) := by
    intro i hi ha1 ha2
    let R : Fin (l1 + 1) ↪ Fin n :=
      ⟨fun j => if h1 : j.1 ≤ i then P ⟨j.1, by omega⟩
        else if h2 : j.1 = i + 1 then u
        else P ⟨j.1 - 1, by omega⟩, by
        intro x y hxy
        dsimp only at hxy
        split_ifs at hxy with hx1 hy1 hy2 hx2 hy1' hy2'
        · have hv := congrArg Fin.val (P.injective hxy); dsimp at hv; exact Fin.ext hv
        · exact absurd hxy (hPQ_disj _ _)
        · have hv := congrArg Fin.val (P.injective hxy); dsimp at hv; omega
        · exact absurd hxy.symm (hPQ_disj _ _)
        · exact Fin.ext (by omega)
        · exact absurd hxy.symm (hPQ_disj _ _)
        · have hv := congrArg Fin.val (P.injective hxy); dsimp at hv; omega
        · exact absurd hxy (hPQ_disj _ _)
        · have hv := congrArg Fin.val (P.injective hxy); dsimp at hv; exact Fin.ext (by omega)⟩
    refine hPmax (l1 + 1) (by omega) ⟨R, fun j => ?_, fun j hj => ?_⟩
    · change (if h1 : j.1 ≤ i then P ⟨j.1, by omega⟩
        else if h2 : j.1 = i + 1 then u else P ⟨j.1 - 1, by omega⟩) ∈ U
      split_ifs
      · exact hP.1 _
      · exact hQU _
      · exact hP.1 _
    · change G.Adj
        (if h1 : j ≤ i then P ⟨j, by omega⟩ else if h2 : j = i + 1 then u else P ⟨j - 1, by omega⟩)
        (if h1 : j + 1 ≤ i then P ⟨j + 1, by omega⟩ else if h2 : j + 1 = i + 1 then u else P ⟨j + 1 - 1, by omega⟩)
      by_cases hj1 : j + 1 ≤ i
      · rw [dif_pos (by omega), dif_pos hj1]
        exact hP.2 j (by omega)
      · by_cases hj2 : j ≤ i
        · rw [dif_pos hj2, dif_neg hj1, dif_pos (by omega)]
          have heq1 : (⟨j, by omega⟩ : Fin l1) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq1]; exact ha1.symm
        · by_cases hj3 : j = i + 1
          · rw [dif_neg hj2, dif_pos hj3, dif_neg (by omega), dif_neg (by omega)]
            have heq2 : (⟨j + 1 - 1, by omega⟩ : Fin l1) = ⟨i + 1, hi⟩ := Fin.ext (by dsimp; omega)
            rw [heq2]; exact ha2
          · rw [dif_neg hj2, dif_neg hj3, dif_neg (by omega), dif_neg (by omega)]
            have hstep := hP.2 (j - 1) (by omega)
            have heq2 : (⟨j + 1 - 1, by omega⟩ : Fin l1) = ⟨j - 1 + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq2]; exact hstep
  -- Count neighbors via Finset I of indices
  let I : Finset (Fin l1) := Finset.univ.filter (fun i => G.Adj u (P i))
  have hcard_eq : degIn G VP u = I.card := by
    have himg : nbrsIn G VP u = I.image P := by
      ext w
      simp only [mem_nbrsIn, VP, I, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨⟨i, rfl⟩, hadj⟩; exact ⟨i, hadj, rfl⟩
      · rintro ⟨i, hadj, rfl⟩; exact ⟨⟨i, rfl⟩, hadj⟩
    rw [degIn, himg, Finset.card_image_of_injective _ P.injective]
  rw [hcard_eq]
  split_ifs with hsmall
  · have hemp : I = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hadj := (Finset.mem_filter.mp hi).2
      have h1 := hfar_lo i hadj
      have h2 := hfar_hi i hadj
      omega
    rw [hemp, Finset.card_empty]
  · have hinj : Set.InjOn (fun i : Fin l1 => (i.1 - l2) / 2) (I : Set (Fin l1)) := by
      intro i hi j hj hEq
      dsimp only at hEq
      have hai := (Finset.mem_filter.mp hi).2
      have haj := (Finset.mem_filter.mp hj).2
      have h1i := hfar_lo i hai; have h1j := hfar_lo j haj
      by_cases heqv : i.1 = j.1
      · exact Fin.ext heqv
      · by_cases hlt : i.1 < j.1
        · have hj1 : j.1 = i.1 + 1 := by omega
          have heqj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext hj1
          exact absurd (heqj ▸ haj) (hno_consec i.1 (by omega) hai)
        · have hi1 : i.1 = j.1 + 1 := by omega
          have heqi : i = ⟨j.1 + 1, by omega⟩ := Fin.ext hi1
          exact absurd (heqi ▸ hai) (hno_consec j.1 (by omega) haj)
    have hmaps : Set.MapsTo (fun i : Fin l1 => (i.1 - l2) / 2)
        (I : Set (Fin l1)) (Finset.range ((l1 - 2 * l2 + 1) / 2) : Set ℕ) := by
      intro i hi
      have hadj := (Finset.mem_filter.mp hi).2
      have h1 := hfar_lo i hadj
      have h2 := hfar_hi i hadj
      simp only [Finset.mem_coe, Finset.mem_range]
      omega
    calc I.card ≤ (Finset.range ((l1 - 2 * l2 + 1) / 2)).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ = (l1 - 2 * l2 + 1) / 2 := Finset.card_range _

lemma sum_nbr_bound_le {l : ℕ} (hl : 1 ≤ l) (lens : List ℕ) (hge : ∀ x ∈ lens, l ≤ x) :
    (lens.map (fun x => if x ≤ 2 * l then 0 else (x - 2 * l + 1) / 2)).sum + lens.length ≤
      lens.sum := by
  induction lens with
  | nil => simp
  | cons x rest ih =>
    have hx : l ≤ x := hge x (List.mem_cons_self ..)
    have ih' := ih (fun y hy => hge y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hterm : (if x ≤ 2 * l then 0 else (x - 2 * l + 1) / 2) + 1 ≤ x := by
      split_ifs <;> omega
    omega

lemma case2_degH_arith {d l : ℕ} (hl : 1 ≤ l) (lens : List ℕ)
    (hge : ∀ x ∈ lens, l ≤ x) (hsum : lens.sum < d) (h0 : lens = [] → l ≤ d - 1)
    (a : ℕ) (ha : a ≤ (lens.map (fun x => if x ≤ 2 * l then 0 else (x - 2 * l + 1) / 2)).sum) :
    l - 1 + a + (if lens.length = 0 then 3 else lens.length + 2) ≤ d + 1 := by
  cases lens with
  | nil =>
    have hld := h0 rfl
    simp only [List.map_nil, List.sum_nil, List.length_nil, ↓reduceIte] at ha ⊢
    omega
  | cons x rest =>
    have hx : l ≤ x := hge x (List.mem_cons_self ..)
    have hrest := sum_nbr_bound_le hl rest (fun y hy => hge y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte] at ha hsum ⊢
    have hfirst : (if x ≤ 2 * l then 0 else (x - 2 * l + 1) / 2) + l ≤ x := by
      split_ifs <;> omega
    omega

lemma list_map_sum_le {α : Type*} (L : List α) (f g : α → ℕ) (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

lemma length_le_sum_of_pos {n : ℕ} (bs : List (Bridge n)) :
    bs.length ≤ (bs.map Bridge.len).sum := by
  induction bs with
  | nil => simp
  | cons br rest ih =>
    have h1 := br.hlen
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

lemma case2_greedy_extract {n d : ℕ} {G : SimpleGraph (Fin n)} {H S : Finset (Fin n)}
    (_hd : 2 ≤ d) (hSH : Disjoint S H) (hScard : d ≤ S.card)
    (hSdeg : ∀ w ∈ S, d + 1 ≤ degIn G (H ∪ S) w)
    (hcase2 : ∀ L', d - 1 < L' → ¬ ∃ q : Fin L' ↪ Fin n, IsPath G S q)
    (bs : List (Bridge n)) (P : PathPart H)
    (hVerts_sub : bridgeVerts bs ⊆ S)
    (hBdisj : BridgesDisjoint bs)
    (hBnodup : (bs.map bridgeEdge).Nodup)
    (hPedges : P.edges = (bs.map bridgeEdge).toFinset)
    (hPnum : P.numEdges = bs.length)
    (hBlen_le : bs.length ≤ d)
    (hBvalid : ∀ br ∈ bs, IsPath G S br.path ∧
      G.Adj br.a (br.path ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one br.hlen⟩) ∧
      G.Adj br.b (br.path ⟨br.len - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one br.hlen) Nat.zero_lt_one⟩))
    (hBmax : ∀ br ∈ bs, ∀ L', br.len < L' →
      ¬ ∃ q : Fin L' ↪ Fin n, IsPath G ((S \ bridgeVerts bs) ∪ Finset.univ.image br.path) q) :
    ∃ bs' : List (Bridge n), ∃ P' : PathPart H,
      bridgeVerts bs' ⊆ S ∧
      BridgesDisjoint bs' ∧
      (bs'.map bridgeEdge).Nodup ∧
      P'.edges = (bs'.map bridgeEdge).toFinset ∧
      P'.numEdges = bs'.length ∧
      bs'.length ≤ d ∧
      d ≤ (bs'.map Bridge.len).sum ∧
      ∀ br ∈ bs', IsPath G Finset.univ br.path ∧
        G.Adj br.a (br.path ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one br.hlen⟩) ∧
        G.Adj br.b (br.path ⟨br.len - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one br.hlen) Nat.zero_lt_one⟩) := by
  induction hk : d - (bs.map Bridge.len).sum using Nat.strong_induction_on generalizing bs P with
  | h rem ih =>
    by_cases hdone : d ≤ (bs.map Bridge.len).sum
    · exact ⟨bs, P, hVerts_sub, hBdisj, hBnodup, hPedges, hPnum, hBlen_le, hdone,
        fun br hbr => let hv := hBvalid br hbr
          ⟨⟨fun _ => Finset.mem_univ _, hv.1.2⟩, hv.2⟩⟩
    · have hsum_lt : (bs.map Bridge.len).sum < d := by omega
      have hblen_lt : bs.length < d := by
        have := length_le_sum_of_pos bs; omega
      let U : Finset (Fin n) := S \ bridgeVerts bs
      have hUsub : U ⊆ S := Finset.sdiff_subset
      have hUdisj : Disjoint U (bridgeVerts bs) := disjoint_sdiff_self_left
      have hUunion : U ∪ bridgeVerts bs = S := Finset.sdiff_union_of_subset hVerts_sub
      have hUcard : U.card + (bs.map Bridge.len).sum = S.card := by
        rw [← bridgeVerts_card hBdisj, ← Finset.card_union_of_disjoint hUdisj, hUunion]
      have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨l, Q, hl1, hQU, hQmax⟩ := exists_longest_path G hUne
      have hl_le_prev : ∀ br ∈ bs, l ≤ br.len := by
        intro br hbr
        by_contra hgt
        push Not at hgt
        exact hBmax br hbr l hgt ⟨Q, fun i => Finset.mem_union_left _ (hQU.1 i), hQU.2⟩
      have hl_if_nil : bs.map Bridge.len = [] → l ≤ d - 1 := by
        intro hnil
        have hbs_nil : bs = [] := List.map_eq_nil_iff.mp hnil
        by_contra hgt
        push Not at hgt
        exact hcase2 l (by omega) ⟨Q, fun i => hUsub (hQU.1 i), hQU.2⟩
      -- Bound H-degrees at both endpoints of Q
      have hend_degH : ∀ (u : Fin n) (Qu : Fin l ↪ Fin n),
          IsPath G U Qu → (∀ L', l < L' → ¬ ∃ q : Fin L' ↪ Fin n, IsPath G U q) →
          Qu ⟨0, by omega⟩ = u →
          3 ≤ ((nbrsIn G H u) \ P.internals).card := by
        intro u Qu hQu hQumax hu0
        have huU : u ∈ U := hu0 ▸ hQu.1 ⟨0, by omega⟩
        have huS : u ∈ S := hUsub huU
        have hdegU : degIn G U u ≤ l - 1 := by
          have hends := longest_path_end_nbrs hl1 hQu hQumax
          let VQ : Finset (Fin n) := Finset.univ.image Qu
          have hsub : nbrsIn G U u ⊆ VQ.erase u := by
            intro w hw
            obtain ⟨hwU, hadj⟩ := mem_nbrsIn.mp hw
            obtain ⟨i, rfl⟩ := hends.1 w hwU (hu0.symm ▸ hadj)
            exact Finset.mem_erase.mpr ⟨fun hEq => G.loopless.irrefl _ (hEq ▸ hadj),
              Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
          have huVQ : u ∈ VQ := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hu0⟩
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem huVQ, Finset.card_image_of_injective _ Qu.injective,
            Finset.card_fin] at h1
          exact h1
        have hdeg_prev : degIn G (bridgeVerts bs) u ≤
            ((bs.map Bridge.len).map (fun x => if x ≤ 2 * l then 0 else (x - 2 * l + 1) / 2)).sum := by
          rw [degIn_bridgeVerts G hBdisj u, List.map_map]
          refine list_map_sum_le bs _ _ (fun br hbr => ?_)
          have hbrv := hBvalid br hbr
          have hbr_in : IsPath G (U ∪ Finset.univ.image br.path) br.path :=
            ⟨fun i => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩),
              hbrv.1.2⟩
          have hQu_diff : IsPath G ((U ∪ Finset.univ.image br.path) \ Finset.univ.image br.path) Qu := by
            refine ⟨fun i => Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hQu.1 i), ?_⟩, hQu.2⟩
            intro hmem
            exact Finset.disjoint_left.mp hUdisj (hQu.1 i) (bridgeVerts_subset_of_mem hbr hmem)
          have hbnd := nbrs_on_earlier_longest_path br.hlen hl1 br.path hbr_in (hBmax br hbr) Qu hQu_diff
          rwa [hu0] at hbnd
        have hdeg_tot : d + 1 ≤ degIn G H u + degIn G U u + degIn G (bridgeVerts bs) u := by
          have h1 := hSdeg u huS
          rw [degIn_union_disjoint G hSH.symm u, ← hUunion, degIn_union_disjoint G hUdisj u] at h1
          omega
        have harith := case2_degH_arith hl1 (bs.map Bridge.len)
          (fun x hx => by obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hx; exact hl_le_prev br hbr)
          hsum_lt hl_if_nil (degIn G (bridgeVerts bs) u) hdeg_prev
        rw [List.length_map] at harith
        have hdegH : (if bs.length = 0 then 3 else bs.length + 2) ≤ degIn G H u := by omega
        have hint : P.internals.card ≤ if bs.length = 0 then 0 else bs.length - 1 := by
          have := P.card_internals_le; rwa [hPnum] at this
        have hsdiff : (nbrsIn G H u).card - P.internals.card ≤ ((nbrsIn G H u) \ P.internals).card :=
          Finset.le_card_sdiff P.internals (nbrsIn G H u)
        have hdegH' : (if bs.length = 0 then 3 else bs.length + 2) ≤ (nbrsIn G H u).card := hdegH
        split_ifs at hdegH' hint <;> omega
      have hcard0 : 3 ≤ ((nbrsIn G H (Q ⟨0, by omega⟩)) \ P.internals).card :=
        hend_degH (Q ⟨0, by omega⟩) Q hQU hQmax rfl
      have hcardl : 3 ≤ ((nbrsIn G H (Q ⟨l - 1, by omega⟩)) \ P.internals).card := by
        refine hend_degH (Q ⟨l - 1, by omega⟩) (revEmbed Q) (isPath_revEmbed hQU) hQmax ?_
        rfl
      have hA1sub : nbrsIn G H (Q ⟨0, by omega⟩) ⊆ H := fun v hv => (mem_nbrsIn.mp hv).1
      have hA2sub : nbrsIn G H (Q ⟨l - 1, by omega⟩) ⊆ H := fun v hv => (mem_nbrsIn.mp hv).1
      obtain ⟨a, haA1, b, hbA2, P', hab_not, hP'edges, hP'num⟩ :=
        P.pick_and_merge hA1sub hA2sub (by omega) hcardl
      let br_new : Bridge n := ⟨a, b, l, hl1, Q⟩
      let bs_new : List (Bridge n) := br_new :: bs
      have hQsubU : Finset.univ.image Q ⊆ U := by
        intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hQU.1 i
      have hnew_verts_sub : bridgeVerts bs_new ⊆ S := by
        simp only [bs_new, bridgeVerts, br_new]
        exact Finset.union_subset (hQsubU.trans hUsub) hVerts_sub
      have hnew_disj : BridgesDisjoint bs_new :=
        ⟨Finset.disjoint_of_subset_left hQsubU hUdisj, hBdisj⟩
      have hnew_nodup : (bs_new.map bridgeEdge).Nodup := by
        simp only [bs_new, List.map_cons, List.nodup_cons, bridgeEdge, br_new]
        refine ⟨?_, hBnodup⟩
        intro hmem
        exact hab_not (hPedges.symm ▸ List.mem_toFinset.mpr hmem)
      have hnew_Pedges : P'.edges = (bs_new.map bridgeEdge).toFinset := by
        rw [hP'edges, hPedges]
        ext e; simp [bs_new, bridgeEdge, br_new]
      have hnew_Pnum : P'.numEdges = bs_new.length := by
        simp only [bs_new, List.length_cons]; omega
      have hnew_valid : ∀ br ∈ bs_new, IsPath G S br.path ∧
          G.Adj br.a (br.path ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one br.hlen⟩) ∧
          G.Adj br.b (br.path ⟨br.len - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one br.hlen) Nat.zero_lt_one⟩) := by
        intro br hbr
        rcases List.mem_cons.mp hbr with rfl | hrest
        · exact ⟨⟨fun i => hUsub (hQU.1 i), hQU.2⟩,
            (mem_nbrsIn.mp haA1).2.symm, (mem_nbrsIn.mp hbA2).2.symm⟩
        · exact hBvalid br hrest
      have hnew_max : ∀ br ∈ bs_new, ∀ L', br.len < L' →
          ¬ ∃ q : Fin L' ↪ Fin n,
            IsPath G ((S \ bridgeVerts bs_new) ∪ Finset.univ.image br.path) q := by
        intro br hbr L' hgt ⟨q, hq⟩
        have hsdiff_sub : S \ bridgeVerts bs_new ⊆ U := by
          intro v hv
          obtain ⟨hvS, hvnot⟩ := Finset.mem_sdiff.mp hv
          refine Finset.mem_sdiff.mpr ⟨hvS, fun hmem => hvnot ?_⟩
          simp only [bs_new, bridgeVerts, Finset.mem_union]
          exact Or.inr hmem
        rcases List.mem_cons.mp hbr with rfl | hrest
        · refine hQmax L' hgt ⟨q, fun i => ?_, hq.2⟩
          rcases Finset.mem_union.mp (hq.1 i) with h1 | h2
          · exact hsdiff_sub h1
          · exact hQsubU h2
        · refine hBmax br hrest L' hgt ⟨q, fun i => ?_, hq.2⟩
          rcases Finset.mem_union.mp (hq.1 i) with h1 | h2
          · exact Finset.mem_union_left _ (hsdiff_sub h1)
          · exact Finset.mem_union_right _ h2
      have hrem_lt : d - (bs_new.map Bridge.len).sum < rem := by
        simp only [bs_new, br_new, List.map_cons, List.sum_cons]
        omega
      exact ih (d - (bs_new.map Bridge.len).sum) hrem_lt bs_new P'
        hnew_verts_sub hnew_disj hnew_nodup hnew_Pedges hnew_Pnum (by simp [bs_new]; omega)
        hnew_valid hnew_max rfl

lemma case2_short_paths_kill {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hm4 : 4 ≤ 2 * k + t)
    (hn : 2 * (2 * k + t) ≤ n) (c : Coloring n) (hcol : L n (2 * k + t) < usedColors c)
    (H S : Finset (Fin n))
    (hHlo : 2 * k + t ≤ H.card) (hHhi : H.card ≤ 2 * (2 * k + t) - 4)
    (hHdeg : ∀ v ∈ H, 2 * k + t - 1 ≤ degIn (repGraph c) H v)
    (hSH : Disjoint S H)
    (hScard : 2 * (2 * k + t) - 2 - H.card ≤ S.card)
    (hSdeg : ∀ w ∈ S, 2 * (2 * k + t) - 2 - H.card + 1 ≤ degIn (repGraph c) (H ∪ S) w)
    (hcase2 : ∀ L', 2 * (2 * k + t) - 2 - H.card - 1 < L' →
      ¬ ∃ q : Fin L' ↪ Fin n, IsPath (repGraph c) S q) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  set m := 2 * k + t
  set d := 2 * m - 2 - H.card
  set G := repGraph c
  have hd : 2 ≤ d := by omega
  have hH3 : 3 ≤ H.card := by omega
  obtain ⟨bs, P, hVerts_sub, hBdisj, hBnodup, hPedges, hPnum, hBlen_le, hsum_ge, hBvalid⟩ :=
    case2_greedy_extract (G := G) (H := H) (S := S) (d := d) hd hSH hScard hSdeg hcase2
      [] (initPathPart H)
      (by simp [bridgeVerts]) trivial List.nodup_nil
      (by simp [initPathPart_edges]) (by simp [initPathPart_numEdges])
      (by simp) (by simp) (by simp)
  have hFcard : P.edges.card ≤ d := le_trans P.edges_card_le_numEdges (by omega)
  have hored : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ G.Adj u v → degIn G H u + degIn G H v ≥ H.card + d := by
    intro u hu v hv _ _
    have h1 := hHdeg u hu; have h2 := hHdeg v hv; omega
  obtain ⟨pH, hpH_mem, hpH_F, hpH_ok⟩ := posa_kronk hH3 P.edges hFcard P.exists_spanning_path hored
  rw [hPedges] at hpH_F hpH_ok
  have hpH_disj : Disjoint (Finset.univ.image pH) (bridgeVerts bs) := by
    refine Finset.disjoint_of_subset_left ?_ (Finset.disjoint_of_subset_right hVerts_sub hSH.symm)
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact hpH_mem i
  obtain ⟨M', hM'eq, q, hq⟩ :=
    expand_cycle_by_list hH3 bs hBnodup hBdisj hBvalid pH hpH_disj hpH_F hpH_ok
  exact universal_cycle_kill hk ht hm4 hn c hcol (by omega) q hq

/-! ## Section 6: Final Assembly -/

theorem core_ext_kill {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hm4 : 4 ≤ 2 * k + t)
    (hn : 2 * (2 * k + t) ≤ n) (hn_max : n ≤ nMax (2 * k + t))
    (c : Coloring n) (hcol : L n (2 * k + t) < usedColors c)
    (H : Finset (Fin n))
    (hHlo : 2 * k + t ≤ H.card) (hHhi : H.card ≤ 2 * (2 * k + t) - 4)
    (hHdeg : ∀ v ∈ H, 2 * k + t - 1 ≤ degIn (repGraph c) H v)
    (hHdis : ∀ S : Finset (Fin n), Disjoint S H →
      (edgesIn (repGraph c) S).card + (edgesBetween (repGraph c) S H).card ≤ (2 * k + t - 2) * S.card)
    (hHbound : (repGraph c).edgeFinset.card ≤
      (edgesIn (repGraph c) H).card + (2 * k + t - 2) * (n - H.card)) :
    HasRainbow (k := k) (t := t) c (∅ : Finset (Fin k)) := by
  have _ := hn_max
  have _ := hHbound
  obtain ⟨S, hSH, hScard, hSdeg, hScomp⟩ := exists_good_S hm4 hn c hcol H hHlo hHhi hHdis
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨l, P, _, hP, hPmax⟩ := exists_longest_path (repGraph c) hSne
  by_cases hcase : 2 * (2 * k + t) - 2 - H.card ≤ l
  · exact case1_long_path_kill hk ht hm4 hn c hcol H S hHlo hHhi hHdeg hSH hSdeg hScomp P hP hPmax hcase
  · exact case2_short_paths_kill hk ht hm4 hn c hcol H S hHlo hHhi hHdeg hSH hScard hSdeg
      (fun L' hgt => hPmax L' (by omega))

end OMA.P2512.CoreExt
end CoreExt


theorem OMA.solution : type_of% @OMA.S_arxiv_2512_10676.main := by
  intro n k t hk ht hn
  apply OMA.P2512.neutrality_of_bound (B := OMA.P2512.L n (2 * k + t))
  · exact OMA.P2512.LowerBounds.L_le_antiRamsey_univ hk ht hn
  · by_cases hm3 : 2 * k + t = 3
    · have hk1 : k = 1 := by omega
      have ht1 : t = 1 := by omega
      subst hk1; subst ht1
      intro c hcol
      exact OMA.P2512.StarRegime.base_case_k1_t1 (by omega) c hcol
    · have hm4 : 4 ≤ 2 * k + t := by omega
      apply OMA.P2512.StarRegime.star_regime_reduction hk ht hm4
      · intro n' hn' hn'_max c hcol
        obtain ⟨H, hHdeg, hHdis, hHbound, hHmax⟩ :=
          OMA.P2512.CoreHigh.exists_core_max (OMA.P2512.repGraph c) (2 * k + t - 2)
        have hHdeg' : ∀ v ∈ H, 2 * k + t - 1 ≤ OMA.P2512.degIn (OMA.P2512.repGraph c) H v := by
          intro v hv; have := hHdeg v hv; omega
        by_cases hbig : 2 * (2 * k + t) ≤ H.card
        · exact OMA.P2512.StarRegime.theorem_C_subgraph hk ht hm4 hn' c hcol H hbig hHdeg' hHbound
        · by_cases hmid : 2 * k + t ≤ H.card ∧ H.card ≤ 2 * (2 * k + t) - 4
          · exact OMA.P2512.CoreExt.core_ext_kill hk ht hm4 hn' hn'_max c hcol H hmid.1 hmid.2 hHdeg' hHdis hHbound
          · exact OMA.P2512.CoreHigh.core_high_kill hk ht hm4 hn' hn'_max c hcol H hHdeg' hHdis hHbound hHmax (by omega)
      · omega
