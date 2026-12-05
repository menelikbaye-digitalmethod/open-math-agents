import OMAStatements.S_arxiv_2402_01006

open scoped BigOperators

namespace OMA.P_arxiv_2402_01006

open OMA.S_arxiv_2402_01006

section Construction

/-- Target extremal number for `t`-matchings: `(t - 1) * (n - t + 1) + (t - 1).choose 2 + (t - 1)`. -/
def targetM (t n : ℕ) : ℕ :=
  (t - 1) * (n - t + 1) + (t - 1).choose 2 + (t - 1)

/-- Extremal graph `K_{t-1} + E_{n-t+1}` plus a `(t-1)`-star centered at `t - 1`
with leaves `t, ..., 2t - 2`. -/
def extGraph (t n : ℕ) : SimpleGraph (Fin n) where
  Adj x y :=
    x ≠ y ∧
      (x.val < t - 1 ∨ y.val < t - 1 ∨
        (x.val = t - 1 ∧ t ≤ y.val ∧ y.val < 2 * t - 1) ∨
        (y.val = t - 1 ∧ t ≤ x.val ∧ x.val < 2 * t - 1))
  symm := ⟨fun _ _ h => by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h4))⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance extGraph_decidableRel (t n : ℕ) : DecidableRel (extGraph t n).Adj := by
  intro x y
  unfold extGraph
  infer_instance

private lemma extGraph_card_edges (t n : ℕ) (ht : 3 ≤ t) (hn : 2 * t - 1 ≤ n) :
    (extGraph t n).edgeSet.ncard = targetM t n := by
  classical
  have hncard : (extGraph t n).edgeSet.ncard = (extGraph t n).edgeFinset.card := by
    rw [← Set.ncard_coe_finset (extGraph t n).edgeFinset]
    congr 1
    exact (SimpleGraph.coe_edgeFinset (extGraph t n)).symm
  rw [hncard]
  let E1 : Finset (Sym2 (Fin n)) :=
    (extGraph t n).edgeFinset.filter fun e => ∀ x ∈ e, x.val < t - 1
  let E2 : Finset (Sym2 (Fin n)) :=
    (extGraph t n).edgeFinset.filter fun e =>
      (∃ x ∈ e, x.val < t - 1) ∧ (∃ y ∈ e, t - 1 ≤ y.val)
  let E3 : Finset (Sym2 (Fin n)) :=
    (extGraph t n).edgeFinset.filter fun e => ∀ x ∈ e, t - 1 ≤ x.val
  have hpart : (extGraph t n).edgeFinset = E1 ∪ E2 ∪ E3 := by
    ext e
    simp only [E1, E2, E3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      by_cases h1 : ∀ x ∈ e, x.val < t - 1
      · exact Or.inl (Or.inl ⟨he, h1⟩)
      · by_cases h3 : ∀ x ∈ e, t - 1 ≤ x.val
        · exact Or.inr ⟨he, h3⟩
        · push Not at h1 h3
          obtain ⟨y, hy, hyge⟩ := h1
          obtain ⟨x, hx, hxlt⟩ := h3
          exact Or.inl (Or.inr ⟨he, ⟨x, hx, hxlt⟩, ⟨y, hy, hyge⟩⟩)
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
  have hdisj12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨_, h1⟩ := Finset.mem_filter.mp he1
    obtain ⟨_, _, y, hy, hyge⟩ := Finset.mem_filter.mp he2
    exact absurd (h1 y hy) (not_lt.mpr hyge)
  have hdisj123 : Disjoint (E1 ∪ E2) E3 := by
    rw [Finset.disjoint_left]
    intro e he12 he3
    obtain ⟨_, h3⟩ := Finset.mem_filter.mp he3
    rcases Finset.mem_union.mp he12 with he1 | he2
    · obtain ⟨_, h1⟩ := Finset.mem_filter.mp he1
      induction e using Sym2.ind with
      | _ a b => exact absurd (h1 a (Sym2.mem_mk_left a b)) (not_lt.mpr (h3 a (Sym2.mem_mk_left a b)))
    · obtain ⟨_, ⟨x, hx, hxlt⟩, _⟩ := Finset.mem_filter.mp he2
      exact absurd hxlt (not_lt.mpr (h3 x hx))
  have hcardE1 : E1.card = (t - 1).choose 2 := by
    let U : Finset (Fin n) := Finset.univ.filter fun x : Fin n => x.val < t - 1
    have hUcard : U.card = t - 1 := by
      let f : Fin (t - 1) → Fin n := fun i => ⟨i.val, by omega⟩
      have hUeq : U = Finset.univ.image f := by
        ext x
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        constructor
        · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      have hf_inj : Function.Injective f := fun a b h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
      rw [hUeq, Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_fin]
    have hbij : E1.card = (U.powersetCard 2).card := by
      refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
      · intro e he
        obtain ⟨heG, h1⟩ := Finset.mem_filter.mp he
        rw [SimpleGraph.mem_edgeFinset] at heG
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := (extGraph t n).ne_of_adj heG
          rw [Finset.mem_powersetCard]
          refine ⟨?_, ?_⟩
          · intro z hz
            simp only [Sym2.mem_toFinset] at hz
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, h1 z hz⟩
          · simp [Sym2.toFinset_mk_eq, Finset.card_pair hab]
      · intro e₁ he₁ e₂ he₂ hfeq
        have h1 := (Finset.mem_filter.mp he₁).1
        rw [SimpleGraph.mem_edgeFinset] at h1
        induction e₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction e₂ using Sym2.ind with
          | _ a₂ b₂ =>
            have hab1 : a₁ ≠ b₁ := (extGraph t n).ne_of_adj h1
            simp only [Sym2.toFinset_mk_eq] at hfeq
            have ha1 : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := hfeq ▸ Finset.mem_insert_self a₁ _
            have hb1 : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) :=
              hfeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 hb1
            rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
            · exact absurd rfl hab1
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hab1
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨hsub, hcard2⟩ := hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard2
        have ha : a.val < t - 1 := (Finset.mem_filter.mp (hsub (by simp))).2
        have hb : b.val < t - 1 := (Finset.mem_filter.mp (hsub (by simp))).2
        refine ⟨s(a, b), ?_, by simp [Sym2.toFinset_mk_eq]⟩
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        refine ⟨⟨hab, Or.inl ha⟩, ?_⟩
        intro x hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    rw [hbij, Finset.card_powersetCard, hUcard]
  have hcardE2 : E2.card = (t - 1) * (n - t + 1) := by
    let P : Finset (Fin (t - 1) × Fin (n - (t - 1))) := Finset.univ
    have hbij : E2.card = P.card := by
      symm
      refine Finset.card_bij
        (fun p _ => s(⟨p.1.val, by omega⟩, ⟨(t - 1) + p.2.val, by omega⟩)) ?_ ?_ ?_
      · intro p _
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        refine ⟨⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inl p.1.isLt⟩,
          ⟨⟨p.1.val, by omega⟩, Sym2.mem_mk_left _ _, p.1.isLt⟩,
          ⟨⟨(t - 1) + p.2.val, by omega⟩, Sym2.mem_mk_right _ _, by dsimp; omega⟩⟩
      · intro p₁ _ p₂ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have hv1 := congrArg Fin.val h1; dsimp at hv1
          have hv2 := congrArg Fin.val h2; dsimp at hv2
          exact Prod.ext (Fin.ext hv1) (Fin.ext (by omega))
        · have hv1 := congrArg Fin.val h1; dsimp at hv1
          omega
      · intro e he
        obtain ⟨_, ⟨x, hx, hxlt⟩, ⟨y, hy, hyge⟩⟩ := Finset.mem_filter.mp he
        have hxy : x ≠ y := fun h => by subst h; omega
        have he_eq : e = s(x, y) := by
          induction e using Sym2.ind with
          | _ a b =>
            rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hy with rfl | rfl
            · exact absurd rfl hxy
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hxy
        refine ⟨(⟨x.val, hxlt⟩, ⟨y.val - (t - 1), by omega⟩), Finset.mem_univ _, ?_⟩
        rw [he_eq]
        congr 1 <;> exact Fin.ext (by dsimp; omega)
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    congr 1
    omega
  have hcardE3 : E3.card = t - 1 := by
    have hbij : E3.card = (Finset.univ : Finset (Fin (t - 1))).card := by
      symm
      refine Finset.card_bij
        (fun i _ => s(⟨t - 1, by omega⟩, ⟨t + i.val, by omega⟩)) ?_ ?_ ?_
      · intro i _
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        refine ⟨⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
          Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))⟩, ?_⟩
        intro z hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> dsimp <;> omega
      · intro i₁ _ i₂ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · have := congrArg Fin.val h2; dsimp at this; exact Fin.ext (by omega)
        · have := congrArg Fin.val h1; dsimp at this; omega
      · intro e he
        obtain ⟨heG, hge⟩ := Finset.mem_filter.mp he
        rw [SimpleGraph.mem_edgeFinset] at heG
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet] at heG
          have ha := hge a (Sym2.mem_mk_left a b)
          have hb := hge b (Sym2.mem_mk_right a b)
          rcases heG.2 with h1 | h2 | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · omega
          · omega
          · refine ⟨⟨b.val - t, by omega⟩, Finset.mem_univ _, ?_⟩
            congr 1 <;> exact Fin.ext (by dsimp; omega)
          · refine ⟨⟨a.val - t, by omega⟩, Finset.mem_univ _, ?_⟩
            rw [Sym2.eq_swap]
            congr 1 <;> exact Fin.ext (by dsimp; omega)
    rw [hbij, Finset.card_fin]
  rw [hpart, Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12,
    hcardE1, hcardE2, hcardE3, targetM]
  omega

private lemma extGraph_attainable (t n : ℕ) (ht : 3 ≤ t) (hn : 2 * t - 1 ≤ n) :
    targetM t n ∈ attainable t n := by
  classical
  let G := extGraph t n
  let eA : G.edgeSet := ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩),
    (SimpleGraph.mem_edgeSet (G := G)).mpr
      ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inl (by dsimp; omega)⟩⟩
  let eB : G.edgeSet := ⟨s(⟨0, by omega⟩, ⟨2, by omega⟩),
    (SimpleGraph.mem_edgeSet (G := G)).mpr
      ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inl (by dsimp; omega)⟩⟩
  have heAB : eA ≠ eB := by
    intro h
    have hv := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hv with ⟨_, h2⟩ | ⟨h1, _⟩
    · have := congrArg Fin.val h2; dsimp at this; omega
    · have := congrArg Fin.val h1; dsimp at this; omega
  let starEdge (i : ℕ) (hi : i < t - 1) : G.edgeSet :=
    ⟨s(⟨t - 1, by omega⟩, ⟨t + i, by omega⟩),
      (SimpleGraph.mem_edgeSet (G := G)).mpr
        ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
          Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))⟩⟩
  let f : G.edgeSet → G.edgeSet := fun e =>
    if h : ∃ (x y : Fin n), e.val = s(x, y) ∧ x.val < t - 1 ∧ t - 1 ≤ y.val then
      starEdge (Classical.choose h).val (Classical.choose_spec (Classical.choose_spec h)).2.1
    else if e = eA then eB else eA
  have hf_ne : ∀ e, f e ≠ e := by
    intro e
    dsimp only [f]
    split_ifs with h hA
    · intro heq
      set x := Classical.choose h
      have hspec := Classical.choose_spec h
      set y := Classical.choose hspec
      have hxy := Classical.choose_spec hspec
      have hval : (starEdge x.val hxy.2.1).val = s(x, y) := by
        rw [heq, hxy.1]
      rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨_, h2⟩
      · have := congrArg Fin.val h1; dsimp at this; omega
      · have := congrArg Fin.val h2; dsimp at this; omega
    · subst hA; exact heAB.symm
    · exact fun heq => hA heq.symm
  have hf_cross : ∀ (e : G.edgeSet) (x y : Fin n),
      e.val = s(x, y) → (hx : x.val < t - 1) → t - 1 ≤ y.val →
      (f e).val = s(⟨t - 1, by omega⟩, ⟨t + x.val, by omega⟩) := by
    intro e x y hxy hxlt hyge
    have hex : ∃ (a b : Fin n), e.val = s(a, b) ∧ a.val < t - 1 ∧ t - 1 ≤ b.val :=
      ⟨x, y, hxy, hxlt, hyge⟩
    dsimp only [f]
    rw [dif_pos hex]
    set a := Classical.choose hex
    have hspec := Classical.choose_spec hex
    set b := Classical.choose hspec
    have hab := Classical.choose_spec hspec
    have heq : s(a, b) = s(x, y) := hab.1.symm.trans hxy
    have hax : a.val = x.val := by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact congrArg Fin.val h1
      · have := congrArg Fin.val h1; omega
    change (s(⟨t - 1, by omega⟩, ⟨t + a.val, by omega⟩) : Sym2 (Fin n)) =
      s(⟨t - 1, by omega⟩, ⟨t + x.val, by omega⟩)
    congr 1
    exact Fin.ext (by dsimp; omega)
  refine ⟨G, f, extGraph_card_edges t n ht hn, hf_ne, ?_⟩
  intro v hv
  let cover : Finset (Fin n) := Finset.univ.filter fun z : Fin n => z.val < t
  have hcover_card : cover.card = t := by
    let g : Fin t → Fin n := fun i => ⟨i.val, by omega⟩
    have hceq : cover = Finset.univ.image g := by
      ext z
      simp only [cover, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
      constructor
      · intro hz; exact ⟨⟨z.val, hz⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩; exact i.isLt
    have hg_inj : Function.Injective g := fun a b h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
    rw [hceq, Finset.card_image_of_injective Finset.univ hg_inj, Finset.card_fin]
  have hhit : ∀ i : Fin t, v (i, false) ∈ cover ∨ v (i, true) ∈ cover := by
    intro i
    have hadj : G.Adj (v (i, false)) (v (i, true)) := hv i
    simp only [cover, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hadj.2 with h1 | h2 | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  let pick : Fin t → Fin n := fun i =>
    if v (i, false) ∈ cover then v (i, false) else v (i, true)
  have hpick_mem : ∀ i : Fin t, pick i ∈ cover := by
    intro i; dsimp only [pick]; split_ifs with h
    · exact h
    · exact (hhit i).resolve_left h
  have hpick_inj : Function.Injective pick := by
    intro i j hij
    dsimp only [pick] at hij
    split_ifs at hij <;> exact congrArg Prod.fst (v.injective hij)
  have hpick_surj : ∀ z ∈ cover, ∃ i : Fin t, pick i = z := by
    have himg : Finset.univ.image pick = cover := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        exact hpick_mem i
      · rw [Finset.card_image_of_injective Finset.univ hpick_inj, Finset.card_fin, hcover_card]
    intro z hz
    rw [← himg] at hz
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
    exact ⟨i, hi⟩
  have hnot_both : ∀ i : Fin t, ¬ (v (i, false) ∈ cover ∧ v (i, true) ∈ cover) := by
    intro i ⟨hf, ht_mem⟩
    obtain ⟨j, hj⟩ := hpick_surj (v (i, true)) ht_mem
    have hji : j ≠ i := by
      intro h; subst h
      dsimp only [pick] at hj
      rw [if_pos hf] at hj
      have := v.injective hj
      simp at this
    dsimp only [pick] at hj
    split_ifs at hj <;> exact hji (congrArg Prod.fst (v.injective hj))
  let c : Fin n := ⟨t - 1, by omega⟩
  have hc_mem : c ∈ cover := Finset.mem_filter.mpr ⟨Finset.mem_univ c, by dsimp [c]; omega⟩
  obtain ⟨j, hj⟩ := hpick_surj c hc_mem
  have hc_in_j : c ∈ matchingEdge t n v j := by
    dsimp only [pick] at hj
    unfold matchingEdge
    split_ifs at hj
    · rw [← hj]; exact Sym2.mem_mk_left _ _
    · rw [← hj]; exact Sym2.mem_mk_right _ _
  have hj_star : ∃ (r : ℕ) (hr : r < t - 1),
      matchingEdge t n v j = s(c, ⟨t + r, by omega⟩) := by
    have hadj : G.Adj (v (j, false)) (v (j, true)) := hv j
    have hnb := hnot_both j
    unfold matchingEdge at hc_in_j ⊢
    rcases Sym2.mem_iff.mp hc_in_j with hcf | hct
    · have hnotc : v (j, true) ∉ cover := fun h => hnb ⟨hcf ▸ hc_mem, h⟩
      have hw_ge : t ≤ (v (j, true)).val := by
        simp only [cover, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotc
        exact hnotc
      rcases hadj.2 with h1 | h2 | ⟨_, h2, h3⟩ | ⟨h1, _, _⟩
      · rw [← hcf] at h1; dsimp [c] at h1; omega
      · omega
      · refine ⟨(v (j, true)).val - t, by omega, ?_⟩
        rw [← hcf]; congr 1; exact Fin.ext (by dsimp; omega)
      · omega
    · have hnotc : v (j, false) ∉ cover := fun h => hnb ⟨h, hct ▸ hc_mem⟩
      have hw_ge : t ≤ (v (j, false)).val := by
        simp only [cover, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotc
        exact hnotc
      rcases hadj.2 with h1 | h2 | ⟨h1, _, _⟩ | ⟨_, h2, h3⟩
      · omega
      · rw [← hct] at h2; dsimp [c] at h2; omega
      · omega
      · refine ⟨(v (j, false)).val - t, by omega, ?_⟩
        rw [Sym2.eq_swap, ← hct]; congr 1; exact Fin.ext (by dsimp; omega)
  obtain ⟨r, hr, hj_eq⟩ := hj_star
  let ur : Fin n := ⟨r, by omega⟩
  have hur_mem : ur ∈ cover := Finset.mem_filter.mpr ⟨Finset.mem_univ ur, by dsimp [ur]; omega⟩
  obtain ⟨i, hi⟩ := hpick_surj ur hur_mem
  have hur_in_i : ur ∈ matchingEdge t n v i := by
    dsimp only [pick] at hi
    unfold matchingEdge
    split_ifs at hi
    · rw [← hi]; exact Sym2.mem_mk_left _ _
    · rw [← hi]; exact Sym2.mem_mk_right _ _
  have hi_cross : ∃ y : Fin n, matchingEdge t n v i = s(ur, y) ∧ t - 1 ≤ y.val := by
    have hnb := hnot_both i
    unfold matchingEdge at hur_in_i ⊢
    rcases Sym2.mem_iff.mp hur_in_i with huf | hut
    · have hnotc : v (i, true) ∉ cover := fun h => hnb ⟨huf ▸ hur_mem, h⟩
      have hy_ge : t ≤ (v (i, true)).val := by
        simp only [cover, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotc
        exact hnotc
      exact ⟨v (i, true), by rw [huf], by omega⟩
    · have hnotc : v (i, false) ∉ cover := fun h => hnb ⟨h, hut ▸ hur_mem⟩
      have hy_ge : t ≤ (v (i, false)).val := by
        simp only [cover, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotc
        exact hnotc
      exact ⟨v (i, false), by rw [Sym2.eq_swap, hut], by omega⟩
  obtain ⟨y, hi_eq, hy_ge⟩ := hi_cross
  let ei : G.edgeSet := ⟨matchingEdge t n v i, hv i⟩
  refine ⟨ei, i, j, rfl, ?_⟩
  rw [hf_cross ei ur y hi_eq hr hy_ge, hj_eq]

end Construction

section UpperBound

variable {n : ℕ}

/-- Two edges in `Sym2 (Fin n)` are vertex-disjoint. -/
private def EdgeDisj (e₁ e₂ : Sym2 (Fin n)) : Prop :=
  ∀ x : Fin n, x ∈ e₁ → x ∉ e₂

private instance (e₁ e₂ : Sym2 (Fin n)) : Decidable (EdgeDisj e₁ e₂) := by
  unfold EdgeDisj; infer_instance

private lemma edgeDisj_symm {e₁ e₂ : Sym2 (Fin n)} (h : EdgeDisj e₁ e₂) : EdgeDisj e₂ e₁ :=
  fun x hx2 hx1 => h x hx1 hx2

/-- Convert an ordered tuple of `t` pairwise-disjoint edges of `H` into a `Fin t × Bool ↪ Fin n`. -/
private lemma ordered_to_embedding {H : SimpleGraph (Fin n)} {t : ℕ}
    (seq : Fin t → H.edgeSet) (hdisj : ∀ i j : Fin t, i ≠ j → EdgeDisj (seq i).val (seq j).val) :
    ∃ v : Fin t × Bool ↪ Fin n, ∀ i : Fin t, matchingEdge t n v i = (seq i).val := by
  classical
  have hex : ∀ i : Fin t, ∃ p : Fin n × Fin n, (seq i).val = s(p.1, p.2) ∧ p.1 ≠ p.2 := by
    intro i
    have he := (seq i).2
    induction hval : (seq i).val using Sym2.ind with
    | _ a b =>
      rw [hval] at he
      exact ⟨(a, b), rfl, H.ne_of_adj he⟩
  let fn : Fin t × Bool → Fin n := fun ⟨i, b⟩ =>
    if b then (Classical.choose (hex i)).2 else (Classical.choose (hex i)).1
  have hmem : ∀ (i : Fin t) (b : Bool), fn (i, b) ∈ (seq i).val := by
    intro i b
    have hsp := (Classical.choose_spec (hex i)).1
    rw [hsp]
    cases b <;> simp [fn]
  have hinj : Function.Injective fn := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    by_cases hi : i₁ = i₂
    · subst hi
      have hne := (Classical.choose_spec (hex i₁)).2
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd h hne
      · exact absurd h.symm hne
      · rfl
    · exfalso
      exact hdisj i₁ i₂ hi (fn (i₁, b₁)) (hmem i₁ b₁) (h ▸ hmem i₂ b₂)
  refine ⟨⟨fn, hinj⟩, fun i => ?_⟩
  unfold matchingEdge
  dsimp only [fn]
  exact (Classical.choose_spec (hex i)).1.symm

/-- A partial bad edge map on `H` (from restricting a bad edge map on a supergraph `G ≥ H`). -/
private def PartialBadMap (t n : ℕ) (H : SimpleGraph (Fin n))
    (g : H.edgeSet → Option H.edgeSet) : Prop :=
  (∀ e, g e ≠ some e) ∧
    ∀ (seq : Fin t → H.edgeSet),
      (∀ i j, i ≠ j → EdgeDisj (seq i).val (seq j).val) →
      ∃ i j : Fin t, g (seq i) = some (seq j)

/-- Reduction from `G` with `m > targetM t n` edges to a subgraph `H` with `targetM t n + 1` edges
and a `PartialBadMap`. -/
private lemma reduce_to_exact_edges {t n : ℕ} {G : SimpleGraph (Fin n)}
    {f : G.edgeSet → G.edgeSet} (hbad : BadEdgeMap t n G f)
    (hm : targetM t n + 1 ≤ G.edgeSet.ncard) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj) (g : H.edgeSet → Option H.edgeSet),
      H.edgeFinset.card = targetM t n + 1 ∧ PartialBadMap t n H g := by
  classical
  have hGcard : targetM t n + 1 ≤ G.edgeFinset.card := by
    have hnc : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← Set.ncard_coe_finset G.edgeFinset, SimpleGraph.coe_edgeFinset]
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hGcard
  let H : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))
  let hDec : DecidableRel H.Adj := Classical.decRel H.Adj
  have hH_edges : ∀ e : Sym2 (Fin n), e ∈ H.edgeSet ↔ e ∈ S := by
    intro e
    simp only [H, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    constructor
    · exact fun h => h.1
    · intro heS
      refine ⟨heS, ?_⟩
      have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (hSsub heS)
      intro hdiag
      exact G.not_isDiag_of_mem_edgeSet heG hdiag
  have hH_sub_G : ∀ e : Sym2 (Fin n), e ∈ H.edgeSet → e ∈ G.edgeSet := fun e he =>
    SimpleGraph.mem_edgeFinset.mp (hSsub ((hH_edges e).mp he))
  let liftE : H.edgeSet → G.edgeSet := fun e => ⟨e.val, hH_sub_G e.val e.2⟩
  let g : H.edgeSet → Option H.edgeSet := fun e =>
    if h : (f (liftE e)).val ∈ H.edgeSet then some ⟨(f (liftE e)).val, h⟩ else none
  refine ⟨H, hDec, g, ?_, ?_, ?_⟩
  · rw [← hScard]
    congr 1
    ext e
    simp only [SimpleGraph.mem_edgeFinset]
    exact hH_edges e
  · intro e heq
    dsimp only [g] at heq
    split_ifs at heq with h
    have hval : (f (liftE e)).val = e.val := congrArg Subtype.val (Option.some.inj heq)
    exact hbad.1 (liftE e) (Subtype.ext hval)
  · intro seq hdisj
    obtain ⟨v, hv_eq⟩ := ordered_to_embedding seq hdisj
    have hvG : ∀ i : Fin t, matchingEdge t n v i ∈ G.edgeSet := fun i =>
      hH_sub_G _ (hv_eq i ▸ (seq i).2)
    obtain ⟨e, i, j, hei, hfej⟩ := hbad.2 v hvG
    have hlift_i : liftE (seq i) = e := Subtype.ext (hv_eq i ▸ hei.symm)
    have hval_j : (f (liftE (seq i))).val = (seq j).val := by
      rw [hlift_i, hfej, hv_eq j]
    have hmem_j : (f (liftE (seq i))).val ∈ H.edgeSet := hval_j ▸ (seq j).2
    refine ⟨i, j, ?_⟩
    dsimp only [g]
    rw [dif_pos hmem_j]
    exact congrArg some (Subtype.ext hval_j)

/-- Bad ordered `t`-matchings count bound: at most `t^2 * |E(H)|^{t-1}` tuples `(e_0, ..., e_{t-1})`
satisfy `∃ i j, g (e i) = some (e j)` when `∀ e, g e ≠ some e`. -/
private lemma card_bad_tuples_le {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (t : ℕ) (g : H.edgeSet → Option H.edgeSet) (hg : ∀ e, g e ≠ some e) :
    (Finset.univ.filter (fun seq : Fin t → H.edgeSet =>
      ∃ i j : Fin t, g (seq i) = some (seq j))).card ≤
      t * t * (H.edgeFinset.card) ^ (t - 1) := by
  classical
  have hcardE : Fintype.card H.edgeSet = H.edgeFinset.card :=
    (Set.toFinset_card H.edgeSet).symm
  let BadPair (p : Fin t × Fin t) : Finset (Fin t → H.edgeSet) :=
    Finset.univ.filter fun seq => g (seq p.1) = some (seq p.2)
  have hsub :
      (Finset.univ.filter (fun seq : Fin t → H.edgeSet =>
        ∃ i j : Fin t, g (seq i) = some (seq j))) ⊆
        Finset.univ.biUnion BadPair := by
    intro seq hseq
    obtain ⟨i, j, hij⟩ := (Finset.mem_filter.mp hseq).2
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  have hpair_le : ∀ p : Fin t × Fin t, (BadPair p).card ≤ (Fintype.card H.edgeSet) ^ (t - 1) := by
    intro p
    by_cases hp12 : p.1 = p.2
    · have hempty : BadPair p = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro seq hseq
        have h := (Finset.mem_filter.mp hseq).2
        rw [hp12] at h
        exact hg (seq p.2) h
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · let proj : (Fin t → H.edgeSet) → ({k : Fin t // k ≠ p.2} → H.edgeSet) :=
        fun seq k => seq k.1
      have hinj : Set.InjOn proj (BadPair p : Set (Fin t → H.edgeSet)) := by
        intro s₁ hs₁ s₂ hs₂ hpeq
        have h1 := (Finset.mem_filter.mp hs₁).2
        have h2 := (Finset.mem_filter.mp hs₂).2
        funext k
        by_cases hk : k = p.2
        · subst hk
          have hp1eq : s₁ p.1 = s₂ p.1 := congrFun hpeq ⟨p.1, hp12⟩
          have : some (s₁ p.2) = some (s₂ p.2) := h1.symm.trans (hp1eq ▸ h2)
          exact Option.some.inj this
        · exact congrFun hpeq ⟨k, hk⟩
      calc
        (BadPair p).card = ((BadPair p).image proj).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card ({k : Fin t // k ≠ p.2} → H.edgeSet) := Finset.card_le_univ _
        _ = (Fintype.card H.edgeSet) ^ (Fintype.card {k : Fin t // k ≠ p.2}) := Fintype.card_fun
        _ = (Fintype.card H.edgeSet) ^ (t - 1) := by
          congr 1
          have hcard : Fintype.card {k : Fin t // k ≠ p.2} = (Finset.univ.erase p.2).card := by
            rw [Fintype.card_subtype]
            congr 1; ext x; simp
          rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ p.2), Finset.card_fin]
  calc
    (Finset.univ.filter (fun seq : Fin t → H.edgeSet =>
        ∃ i j : Fin t, g (seq i) = some (seq j))).card
      ≤ (Finset.univ.biUnion BadPair).card := Finset.card_le_card hsub
    _ ≤ ∑ p : Fin t × Fin t, (BadPair p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p : Fin t × Fin t, (Fintype.card H.edgeSet) ^ (t - 1) :=
        Finset.sum_le_sum fun p _ => hpair_le p
    _ = (Fintype.card (Fin t × Fin t)) * (Fintype.card H.edgeSet) ^ (t - 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = t * t * (H.edgeFinset.card) ^ (t - 1) := by
        rw [Fintype.card_prod, Fintype.card_fin, hcardE]

/-- If there are strictly more ordered `t`-matchings than `t^2 * |E(H)|^{t-1}`, then `PartialBadMap`
is impossible. -/
private lemma not_partialBadMap_of_many_matchings {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {t : ℕ} {g : H.edgeSet → Option H.edgeSet} (hbad : PartialBadMap t n H g)
    (hmany :
      t * t * (H.edgeFinset.card) ^ (t - 1) <
        (Finset.univ.filter (fun seq : Fin t → H.edgeSet =>
          ∀ i j : Fin t, i ≠ j → EdgeDisj (seq i).val (seq j).val)).card) :
    False := by
  classical
  have hsub :
      Finset.univ.filter (fun seq : Fin t → H.edgeSet =>
        ∀ i j : Fin t, i ≠ j → EdgeDisj (seq i).val (seq j).val) ⊆
      Finset.univ.filter (fun seq : Fin t → H.edgeSet =>
        ∃ i j : Fin t, g (seq i) = some (seq j)) := by
    intro seq hseq
    rw [Finset.mem_filter] at hseq ⊢
    exact ⟨Finset.mem_univ _, hbad.2 seq hseq.2⟩
  have hle := Finset.card_le_card hsub
  have hbad_le := card_bad_tuples_le (H := H) t g hbad.1
  omega

/-- Partition of a finset by a predicate `p` and `¬ p`. -/
private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  classical
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (s.filter p) (s.filter fun x => ¬ p x) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Helper for rewriting `Fin a` to `Fin b` in ordered-matching counts. -/
private lemma card_matchings_congr {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {a b : ℕ} (hab : a = b) :
    (Finset.univ.filter (fun seq : Fin a → H.edgeSet =>
      ∀ i j : Fin a, i ≠ j → EdgeDisj (seq i).val (seq j).val)).card =
    (Finset.univ.filter (fun seq : Fin b → H.edgeSet =>
      ∀ i j : Fin b, i ≠ j → EdgeDisj (seq i).val (seq j).val)).card := by
  subst hab; rfl

/-- Number of edges of `H` incident to a given vertex `x` equals `H.degree x`. -/
private lemma card_edges_incident_eq_degree (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (x : Fin n) :
    (H.edgeFinset.filter fun e => x ∈ e).card = H.degree x := by
  have hbij : (H.edgeFinset.filter fun e => x ∈ e).card = (H.neighborFinset x).card := by
    symm
    refine Finset.card_bij (fun y _ => s(x, y)) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hy, Sym2.mem_mk_left x y⟩
    · intro y₁ _ y₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    · intro e he
      obtain ⟨heH, hxe⟩ := Finset.mem_filter.mp he
      rw [SimpleGraph.mem_edgeFinset] at heH
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact ⟨b, (SimpleGraph.mem_neighborFinset H x b).mpr heH, rfl⟩
        · exact ⟨a, (SimpleGraph.mem_neighborFinset H x a).mpr heH.symm, Sym2.eq_swap⟩
  rw [hbij, SimpleGraph.card_neighborFinset_eq_degree]

/-- Number of edges of `H` hitting a vertex set `S` is at most `∑ x ∈ S, H.degree x`. -/
private lemma card_edges_hitting_le_sum_deg (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (S : Finset (Fin n)) :
    (H.edgeFinset.filter fun e => ∃ x ∈ S, x ∈ e).card ≤ ∑ x ∈ S, H.degree x := by
  have hsub :
      (H.edgeFinset.filter fun e => ∃ x ∈ S, x ∈ e) ⊆
        S.biUnion (fun x => H.edgeFinset.filter fun e => x ∈ e) := by
    intro e he
    obtain ⟨heH, x, hxS, hxe⟩ := Finset.mem_filter.mp he
    exact Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_filter.mpr ⟨heH, hxe⟩⟩
  calc
    (H.edgeFinset.filter fun e => ∃ x ∈ S, x ∈ e).card
      ≤ (S.biUnion (fun x => H.edgeFinset.filter fun e => x ∈ e)).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ S, (H.edgeFinset.filter fun e => x ∈ e).card := Finset.card_biUnion_le
    _ = ∑ x ∈ S, H.degree x := Finset.sum_congr rfl fun x _ => card_edges_incident_eq_degree H x

/-- Edges touching a set `T` is at most `T.card.choose 2 + T.card * (n - T.card)`. -/
private lemma card_edges_touching_le_general (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (T : Finset (Fin n)) :
    (H.edgeFinset.filter fun e => ∃ x ∈ T, x ∈ e).card ≤
      T.card.choose 2 + T.card * (n - T.card) := by
  let E_in := H.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ T
  let E_cr := H.edgeFinset.filter fun e => (∃ x ∈ T, x ∈ e) ∧ (∃ y, y ∉ T ∧ y ∈ e)
  have hsub : (H.edgeFinset.filter fun e => ∃ x ∈ T, x ∈ e) ⊆ E_in ∪ E_cr := by
    intro e he
    obtain ⟨heH, x, hxT, hxe⟩ := Finset.mem_filter.mp he
    by_cases hall : ∀ z ∈ e, z ∈ T
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heH, hall⟩)
    · push Not at hall
      obtain ⟨y, hye, hyT⟩ := hall
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heH, ⟨x, hxT, hxe⟩, ⟨y, hyT, hye⟩⟩)
  have hE_in : E_in.card ≤ T.card.choose 2 := by
    rw [← Finset.card_powersetCard]
    have hinj : Set.InjOn (fun e : Sym2 (Fin n) => e.toFinset) (E_in : Set (Sym2 (Fin n))) := by
      intro e₁ he₁ e₂ he₂ hfeq
      have h1 := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he₁).1
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have hab1 : a₁ ≠ b₁ := H.ne_of_adj h1
          simp only [Sym2.toFinset_mk_eq] at hfeq
          have ha1 : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := hfeq ▸ Finset.mem_insert_self a₁ _
          have hb1 : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) :=
            hfeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 hb1
          rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
          · exact absurd rfl hab1
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hab1
    rw [← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card ?_
    intro s hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨heH, hall⟩ := Finset.mem_filter.mp he
    rw [SimpleGraph.mem_edgeFinset] at heH
    induction e using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_powersetCard]
      refine ⟨fun z hz => hall z (Sym2.mem_toFinset.mp hz), ?_⟩
      simp [Sym2.toFinset_mk_eq, Finset.card_pair (H.ne_of_adj heH)]
  have hE_cr : E_cr.card ≤ T.card * (n - T.card) := by
    have hsub_img : E_cr ⊆ (T ×ˢ (Finset.univ \ T)).image (fun p => s(p.1, p.2)) := by
      intro e he
      obtain ⟨_, ⟨x, hxT, hxe⟩, ⟨y, hyT, hye⟩⟩ := Finset.mem_filter.mp he
      have hxy : x ≠ y := fun h => hyT (h ▸ hxT)
      have heq : s(x, y) = e := by
        induction e using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hxe with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hye with rfl | rfl
          · exact absurd rfl hxy
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hxy
      exact Finset.mem_image.mpr ⟨(x, y),
        Finset.mem_product.mpr ⟨hxT, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyT⟩⟩, heq⟩
    calc
      E_cr.card ≤ ((T ×ˢ (Finset.univ \ T)).image (fun p => s(p.1, p.2))).card :=
        Finset.card_le_card hsub_img
      _ ≤ (T ×ˢ (Finset.univ \ T)).card := Finset.card_image_le
      _ = T.card * (Finset.univ \ T).card := Finset.card_product _ _
      _ = T.card * (n - T.card) := by
        congr 1
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
  calc
    (H.edgeFinset.filter fun e => ∃ x ∈ T, x ∈ e).card
      ≤ (E_in ∪ E_cr).card := Finset.card_le_card hsub
    _ ≤ E_in.card + E_cr.card := Finset.card_union_le _ _
    _ ≤ T.card.choose 2 + T.card * (n - T.card) := Nat.add_le_add hE_in hE_cr

/-- Tighter bound when one designated vertex `ustar ∈ T` has degree `H.degree ustar`. -/
private lemma card_edges_touching_le_with_min (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (T : Finset (Fin n)) {ustar : Fin n} (hustar : ustar ∈ T) :
    (H.edgeFinset.filter fun e => ∃ x ∈ T, x ∈ e).card ≤
      T.card.choose 2 + (T.card - 1) * (n - T.card) + H.degree ustar := by
  let E_in := H.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ T
  let E_cr1 := H.edgeFinset.filter fun e =>
    (∃ x ∈ T.erase ustar, x ∈ e) ∧ (∃ y, y ∉ T ∧ y ∈ e)
  let E_cr2 := H.edgeFinset.filter fun e => ustar ∈ e
  have hsub : (H.edgeFinset.filter fun e => ∃ x ∈ T, x ∈ e) ⊆ E_in ∪ E_cr1 ∪ E_cr2 := by
    intro e he
    obtain ⟨heH, x, hxT, hxe⟩ := Finset.mem_filter.mp he
    by_cases hu : ustar ∈ e
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heH, hu⟩)
    · by_cases hall : ∀ z ∈ e, z ∈ T
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heH, hall⟩))
      · push Not at hall
        obtain ⟨y, hye, hyT⟩ := hall
        have hxu : x ≠ ustar := fun h => hu (h ▸ hxe)
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨heH, ⟨x, Finset.mem_erase.mpr ⟨hxu, hxT⟩, hxe⟩, ⟨y, hyT, hye⟩⟩))
  have hE_in : E_in.card ≤ T.card.choose 2 := by
    rw [← Finset.card_powersetCard]
    have hinj : Set.InjOn (fun e : Sym2 (Fin n) => e.toFinset) (E_in : Set (Sym2 (Fin n))) := by
      intro e₁ he₁ e₂ he₂ hfeq
      have h1 := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he₁).1
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have hab1 : a₁ ≠ b₁ := H.ne_of_adj h1
          simp only [Sym2.toFinset_mk_eq] at hfeq
          have ha1 : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := hfeq ▸ Finset.mem_insert_self a₁ _
          have hb1 : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) :=
            hfeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 hb1
          rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
          · exact absurd rfl hab1
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hab1
    rw [← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card ?_
    intro s hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨heH, hall⟩ := Finset.mem_filter.mp he
    rw [SimpleGraph.mem_edgeFinset] at heH
    induction e using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_powersetCard]
      refine ⟨fun z hz => hall z (Sym2.mem_toFinset.mp hz), ?_⟩
      simp [Sym2.toFinset_mk_eq, Finset.card_pair (H.ne_of_adj heH)]
  have hE_cr1 : E_cr1.card ≤ (T.card - 1) * (n - T.card) := by
    have hsub_img : E_cr1 ⊆ ((T.erase ustar) ×ˢ (Finset.univ \ T)).image (fun p => s(p.1, p.2)) := by
      intro e he
      obtain ⟨_, ⟨x, hxTe, hxe⟩, ⟨y, hyT, hye⟩⟩ := Finset.mem_filter.mp he
      have hxT : x ∈ T := (Finset.mem_erase.mp hxTe).2
      have hxy : x ≠ y := fun h => hyT (h ▸ hxT)
      have heq : s(x, y) = e := by
        induction e using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hxe with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hye with rfl | rfl
          · exact absurd rfl hxy
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hxy
      exact Finset.mem_image.mpr ⟨(x, y),
        Finset.mem_product.mpr ⟨hxTe, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyT⟩⟩, heq⟩
    calc
      E_cr1.card ≤ (((T.erase ustar) ×ˢ (Finset.univ \ T)).image (fun p => s(p.1, p.2))).card :=
        Finset.card_le_card hsub_img
      _ ≤ ((T.erase ustar) ×ˢ (Finset.univ \ T)).card := Finset.card_image_le
      _ = (T.erase ustar).card * (Finset.univ \ T).card := Finset.card_product _ _
      _ = (T.card - 1) * (n - T.card) := by
        rw [Finset.card_erase_of_mem hustar, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
  have hE_cr2 : E_cr2.card = H.degree ustar := card_edges_incident_eq_degree H ustar
  calc
    (H.edgeFinset.filter fun e => ∃ x ∈ T, x ∈ e).card
      ≤ (E_in ∪ E_cr1 ∪ E_cr2).card := Finset.card_le_card hsub
    _ ≤ (E_in ∪ E_cr1).card + E_cr2.card := Finset.card_union_le _ _
    _ ≤ E_in.card + E_cr1.card + E_cr2.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ T.card.choose 2 + (T.card - 1) * (n - T.card) + H.degree ustar := by omega

/-- Existence of a descending degree ordering `u : Fin n ≃ Fin n`. -/
private lemma exists_deg_sorted (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    ∃ u : Fin n ≃ Fin n, ∀ i j : Fin n, i ≤ j → H.degree (u j) ≤ H.degree (u i) := by
  let key : Fin n → ℕᵒᵈ := fun x => OrderDual.toDual (H.degree x)
  let σ : Equiv.Perm (Fin n) := Tuple.sort key
  refine ⟨σ, fun i j hij => ?_⟩
  exact Tuple.monotone_sort key hij

/-- Generic sequential extension counting lemma using `Finset.biUnion`. -/
private lemma count_extend_by_high_deg (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {k j B : ℕ}
    (U : Finset (Fin n)) (u : Fin j → Fin n) (hu_inj : Function.Injective u)
    (hu_mem : ∀ i : Fin j, u i ∈ U)
    (hdeg : ∀ i : Fin j, B + U.card + 2 * k + j ≤ H.degree (u i))
    (S : Finset (Fin k → H.edgeSet))
    (hS_disj : ∀ s ∈ S, ∀ a b : Fin k, a ≠ b → EdgeDisj (s a).val (s b).val)
    (hS_avoid : ∀ s ∈ S, ∀ a : Fin k, ∀ x ∈ U, x ∉ (s a).val) :
    S.card * B ^ j ≤
      (Finset.univ.filter (fun seq : Fin (k + j) → H.edgeSet =>
        ∀ a b : Fin (k + j), a ≠ b → EdgeDisj (seq a).val (seq b).val)).card := by
  classical
  have hind : ∀ (r : ℕ) (hr : r ≤ j),
      S.card * B ^ r ≤
        (Finset.univ.filter (fun seq : Fin (k + r) → H.edgeSet =>
          (∃ s ∈ S, ∀ a : Fin k, seq ⟨a.val, by omega⟩ = s a) ∧
          (∀ i : Fin r, ∃ w : Fin n, w ∉ U ∧
            (seq ⟨k + i.val, by omega⟩).val = s(u ⟨i.val, by omega⟩, w)) ∧
          (∀ a b : Fin (k + r), a ≠ b → EdgeDisj (seq a).val (seq b).val))).card := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [pow_zero, mul_one, Nat.add_zero]
      refine Finset.card_le_card ?_
      intro s hs
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨s, hs, fun _ => rfl⟩, fun i => Fin.elim0 i, hS_disj s hs⟩
    | succ r ih =>
      intro hr
      let Prev : Finset (Fin (k + r) → H.edgeSet) :=
        Finset.univ.filter (fun seq : Fin (k + r) → H.edgeSet =>
          (∃ s ∈ S, ∀ a : Fin k, seq ⟨a.val, by omega⟩ = s a) ∧
          (∀ i : Fin r, ∃ w : Fin n, w ∉ U ∧
            (seq ⟨k + i.val, by omega⟩).val = s(u ⟨i.val, by omega⟩, w)) ∧
          (∀ a b : Fin (k + r), a ≠ b → EdgeDisj (seq a).val (seq b).val))
      let Next : Finset (Fin (k + (r + 1)) → H.edgeSet) :=
        Finset.univ.filter (fun seq : Fin (k + (r + 1)) → H.edgeSet =>
          (∃ s ∈ S, ∀ a : Fin k, seq ⟨a.val, by omega⟩ = s a) ∧
          (∀ i : Fin (r + 1), ∃ w : Fin n, w ∉ U ∧
            (seq ⟨k + i.val, by omega⟩).val = s(u ⟨i.val, by omega⟩, w)) ∧
          (∀ a b : Fin (k + (r + 1)), a ≠ b → EdgeDisj (seq a).val (seq b).val))
      have hprev_card : S.card * B ^ r ≤ Prev.card := ih (by omega)
      let ur : Fin n := u ⟨r, by omega⟩
      let usedVerts (seq : Fin (k + r) → H.edgeSet) : Finset (Fin n) :=
        U ∪ (Finset.univ : Finset (Fin (k + r))).biUnion (fun a => (seq a).val.toFinset)
      have hused_card : ∀ seq ∈ Prev, (usedVerts seq).card ≤ U.card + 2 * k + r := by
        intro seq hseq
        obtain ⟨⟨s, _, hseq_s⟩, hseq_u, _⟩ := (Finset.mem_filter.mp hseq).2
        let W1 : Finset (Fin n) :=
          (Finset.univ : Finset (Fin k)).biUnion (fun a => (s a).val.toFinset)
        let W2 : Finset (Fin n) :=
          (Finset.univ : Finset (Fin r)).image (fun i => Classical.choose (hseq_u i))
        have hsub : usedVerts seq ⊆ U ∪ (W1 ∪ W2) := by
          intro x hx
          rcases Finset.mem_union.mp hx with hxU | hxbi
          · exact Finset.mem_union_left _ hxU
          · obtain ⟨a, _, hxa⟩ := Finset.mem_biUnion.mp hxbi
            by_cases ha : a.val < k
            · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
              refine Finset.mem_biUnion.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, ?_⟩
              have haeq : a = ⟨a.val, by omega⟩ := Fin.ext rfl
              rw [haeq, hseq_s ⟨a.val, ha⟩] at hxa
              exact hxa
            · let idx : Fin r := ⟨a.val - k, by omega⟩
              have haeq : a = ⟨k + idx.val, by omega⟩ := Fin.ext (by dsimp [idx]; omega)
              rw [haeq] at hxa
              have hsp := Classical.choose_spec (hseq_u idx)
              rw [hsp.2, Sym2.mem_toFinset] at hxa
              rcases Sym2.mem_iff.mp hxa with rfl | rfl
              · exact Finset.mem_union_left _ (hu_mem ⟨idx.val, by omega⟩)
              · exact Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩))
        have hW1 : W1.card ≤ 2 * k := by
          calc
            W1.card ≤ ∑ a : Fin k, (s a).val.toFinset.card := Finset.card_biUnion_le
            _ ≤ ∑ _a : Fin k, 2 := Finset.sum_le_sum fun a _ => by
                induction (s a).val using Sym2.ind with
                | _ x y => simp only [Sym2.toFinset_mk_eq]; exact Finset.card_le_two
            _ = 2 * k := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]
        have hW2 : W2.card ≤ r := Finset.card_image_le.trans (by rw [Finset.card_fin])
        calc
          (usedVerts seq).card ≤ (U ∪ (W1 ∪ W2)).card := Finset.card_le_card hsub
          _ ≤ U.card + (W1 ∪ W2).card := Finset.card_union_le _ _
          _ ≤ U.card + (W1.card + W2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ ≤ U.card + (2 * k + r) := Nat.add_le_add_left (Nat.add_le_add hW1 hW2) _
          _ = U.card + 2 * k + r := by omega
      let validNbrs (seq : Fin (k + r) → H.edgeSet) : Finset (Fin n) :=
        H.neighborFinset ur \ usedVerts seq
      have hvalid_card : ∀ seq ∈ Prev, B ≤ (validNbrs seq).card := by
        intro seq hseq
        have h1 := hused_card seq hseq
        have h2 : B + U.card + 2 * k + j ≤ H.degree ur := hdeg ⟨r, by omega⟩
        have h3 : (H.neighborFinset ur).card - (usedVerts seq).card ≤ (validNbrs seq).card :=
          Finset.le_card_sdiff (usedVerts seq) (H.neighborFinset ur)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h3
        omega
      let extFn (seq : Fin (k + r) → H.edgeSet) (w : {x : Fin n // x ∈ validNbrs seq}) :
          Fin (k + (r + 1)) → H.edgeSet := fun a =>
        if ha : a.val < k + r then seq ⟨a.val, ha⟩
        else ⟨s(ur, w.1), (SimpleGraph.mem_neighborFinset H ur w.1).mp (Finset.mem_sdiff.mp w.2).1⟩
      let fib (seq : Fin (k + r) → H.edgeSet) : Finset (Fin (k + (r + 1)) → H.edgeSet) :=
        (validNbrs seq).attach.image (extFn seq)
      have hfib_card : ∀ seq, (fib seq).card = (validNbrs seq).card := by
        intro seq
        rw [Finset.card_image_of_injective (validNbrs seq).attach]
        · exact Finset.card_attach
        · intro w₁ w₂ heq
          have hlast := congrFun heq ⟨k + r, by omega⟩
          simp only [extFn, lt_irrefl, ↓reduceDIte] at hlast
          have hval : s(ur, w₁.1) = s(ur, w₂.1) := congrArg Subtype.val hlast
          rcases Sym2.eq_iff.mp hval with ⟨_, h⟩ | ⟨h1, h2⟩
          · exact Subtype.ext h
          · exact Subtype.ext (h2.trans h1)
      have hfib_disj : Set.PairwiseDisjoint (Prev : Set _) fib := by
        intro s₁ _ s₂ _ hne
        show Disjoint (fib s₁) (fib s₂)
        rw [Finset.disjoint_left]
        intro seq h1 h2
        obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨w₂, _, heq⟩ := Finset.mem_image.mp h2
        apply hne
        funext a
        have := congrFun heq ⟨a.val, by omega⟩
        simp only [extFn, a.isLt, ↓reduceDIte] at this
        exact this.symm
      have hfib_sub : Prev.biUnion fib ⊆ Next := by
        intro seq hseq
        obtain ⟨prev, hprev, hmem⟩ := Finset.mem_biUnion.mp hseq
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hmem
        obtain ⟨⟨s, hs, hprev_s⟩, hprev_u, hprev_disj⟩ := (Finset.mem_filter.mp hprev).2
        have hw_not_used : w.1 ∉ usedVerts prev := (Finset.mem_sdiff.mp w.2).2
        have hw_not_U : w.1 ∉ U := fun h => hw_not_used (Finset.mem_union_left _ h)
        have hur_not_prev : ∀ a : Fin (k + r), ur ∉ (prev a).val := by
          intro a hur_mem
          by_cases ha : a.val < k
          · have haeq : a = ⟨a.val, by omega⟩ := Fin.ext rfl
            rw [haeq, hprev_s ⟨a.val, ha⟩] at hur_mem
            exact hS_avoid s hs ⟨a.val, ha⟩ ur (hu_mem ⟨r, by omega⟩) hur_mem
          · let idx : Fin r := ⟨a.val - k, by omega⟩
            have haeq : a = ⟨k + idx.val, by omega⟩ := Fin.ext (by dsimp [idx]; omega)
            rw [haeq] at hur_mem
            obtain ⟨wi, hwiU, hwi_eq⟩ := hprev_u idx
            rw [hwi_eq] at hur_mem
            rcases Sym2.mem_iff.mp hur_mem with h1 | h2
            · have := congrArg Fin.val (hu_inj h1); dsimp at this; omega
            · exact hwiU (h2 ▸ hu_mem ⟨r, by omega⟩)
        have hw_not_prev : ∀ a : Fin (k + r), w.1 ∉ (prev a).val := by
          intro a hwa
          exact hw_not_used (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Sym2.mem_toFinset.mpr hwa⟩))
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ⟨s, hs, fun a => ?_⟩, ?_, ?_⟩
        · simp only [extFn, show a.val < k + r by omega, ↓reduceDIte]
          exact hprev_s a
        · intro i
          by_cases hi : i.val < r
          · simp only [extFn, show k + i.val < k + r by omega, ↓reduceDIte]
            exact hprev_u ⟨i.val, hi⟩
          · have hir : i.val = r := by omega
            refine ⟨w.1, hw_not_U, ?_⟩
            have hnotlt : ¬ (k + i.val < k + r) := by omega
            dsimp only [extFn]
            rw [dif_neg hnotlt]
            simp only [ur, hir]
        · intro a b hab
          by_cases ha : a.val < k + r <;> by_cases hb : b.val < k + r
          · simp only [extFn, ha, hb, ↓reduceDIte]
            exact hprev_disj ⟨a.val, ha⟩ ⟨b.val, hb⟩
              (fun h => hab (Fin.ext (by have := congrArg Fin.val h; exact this)))
          · simp only [extFn, ha, hb, ↓reduceDIte]
            intro x hxa hxb
            rcases Sym2.mem_iff.mp hxb with rfl | rfl
            · exact hur_not_prev ⟨a.val, ha⟩ hxa
            · exact hw_not_prev ⟨a.val, ha⟩ hxa
          · simp only [extFn, ha, hb, ↓reduceDIte]
            intro x hxa hxb
            rcases Sym2.mem_iff.mp hxa with rfl | rfl
            · exact hur_not_prev ⟨b.val, hb⟩ hxb
            · exact hw_not_prev ⟨b.val, hb⟩ hxb
          · exfalso; exact hab (Fin.ext (by omega))
      calc
        S.card * B ^ (r + 1) = (S.card * B ^ r) * B := by ring
        _ ≤ Prev.card * B := Nat.mul_le_mul_right B hprev_card
        _ = ∑ _seq ∈ Prev, B := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ seq ∈ Prev, (validNbrs seq).card := Finset.sum_le_sum hvalid_card
        _ = ∑ seq ∈ Prev, (fib seq).card := Finset.sum_congr rfl fun seq _ => (hfib_card seq).symm
        _ = (Prev.biUnion fib).card := (Finset.card_biUnion hfib_disj).symm
        _ ≤ Next.card := Finset.card_le_card hfib_sub
  refine (hind j le_rfl).trans (Finset.card_le_card ?_)
  intro seq hseq
  rw [Finset.mem_filter] at hseq ⊢
  exact ⟨Finset.mem_univ _, hseq.2.2.2⟩

/-- Greedy low-degree matching count (Case 3):
If every vertex outside `U` has degree `≤ Δ` in `H`, and at least `B + 2 * (k - 1) * Δ` edges of `H`
avoid `U`, then there are at least `B ^ k` ordered `k`-matchings in `H` avoiding `U`. -/
private lemma count_greedy_low_deg (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    {k B Δ : ℕ} (U : Finset (Fin n))
    (hΔ : ∀ x, x ∉ U → H.degree x ≤ Δ)
    (hE : B + 2 * (k - 1) * Δ ≤ (H.edgeFinset.filter fun e => ∀ x ∈ U, x ∉ e).card) :
    B ^ k ≤
      (Finset.univ.filter (fun seq : Fin k → H.edgeSet =>
        (∀ a : Fin k, ∀ x ∈ U, x ∉ (seq a).val) ∧
        (∀ a b : Fin k, a ≠ b → EdgeDisj (seq a).val (seq b).val))).card := by
  let E_out : Finset (Sym2 (Fin n)) := H.edgeFinset.filter fun e => ∀ x ∈ U, x ∉ e
  have hind : ∀ (r : ℕ) (hr : r ≤ k),
      B ^ r ≤
        (Finset.univ.filter (fun seq : Fin r → H.edgeSet =>
          (∀ a : Fin r, ∀ x ∈ U, x ∉ (seq a).val) ∧
          (∀ a b : Fin r, a ≠ b → EdgeDisj (seq a).val (seq b).val))).card := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [pow_zero]
      exact Finset.card_pos.mpr ⟨Fin.elim0, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩⟩
    | succ r ih =>
      intro hr
      let Prev : Finset (Fin r → H.edgeSet) :=
        Finset.univ.filter (fun seq : Fin r → H.edgeSet =>
          (∀ a : Fin r, ∀ x ∈ U, x ∉ (seq a).val) ∧
          (∀ a b : Fin r, a ≠ b → EdgeDisj (seq a).val (seq b).val))
      let Next : Finset (Fin (r + 1) → H.edgeSet) :=
        Finset.univ.filter (fun seq : Fin (r + 1) → H.edgeSet =>
          (∀ a : Fin (r + 1), ∀ x ∈ U, x ∉ (seq a).val) ∧
          (∀ a b : Fin (r + 1), a ≠ b → EdgeDisj (seq a).val (seq b).val))
      have hprev_card : B ^ r ≤ Prev.card := ih (by omega)
      let usedVerts (seq : Fin r → H.edgeSet) : Finset (Fin n) :=
        (Finset.univ : Finset (Fin r)).biUnion (fun a => (seq a).val.toFinset)
      let validEdges (seq : Fin r → H.edgeSet) : Finset (Sym2 (Fin n)) :=
        E_out.filter fun e => ∀ a : Fin r, EdgeDisj e (seq a).val
      have hvalid_card : ∀ seq ∈ Prev, B ≤ (validEdges seq).card := by
        intro seq hseq
        obtain ⟨havoid, _⟩ := (Finset.mem_filter.mp hseq).2
        have hused_card : (usedVerts seq).card ≤ 2 * r := by
          calc
            (usedVerts seq).card ≤ ∑ a : Fin r, (seq a).val.toFinset.card := Finset.card_biUnion_le
            _ ≤ ∑ _a : Fin r, 2 := Finset.sum_le_sum fun a _ => by
                induction (seq a).val using Sym2.ind with
                | _ x y => simp only [Sym2.toFinset_mk_eq]; exact Finset.card_le_two
            _ = 2 * r := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]
        have hused_out : ∀ x ∈ usedVerts seq, x ∉ U := by
          intro x hx hxU
          obtain ⟨a, _, hxa⟩ := Finset.mem_biUnion.mp hx
          exact havoid a x hxU (Sym2.mem_toFinset.mp hxa)
        have hhit_le : (E_out \ validEdges seq).card ≤ 2 * r * Δ := by
          have hsub : E_out \ validEdges seq ⊆
              H.edgeFinset.filter fun e => ∃ x ∈ usedVerts seq, x ∈ e := by
            intro e he
            obtain ⟨heOut, hnotv⟩ := Finset.mem_sdiff.mp he
            have heH : e ∈ H.edgeFinset := (Finset.mem_filter.mp heOut).1
            rw [Finset.mem_filter] at hnotv
            push Not at hnotv
            obtain ⟨a, ha⟩ := hnotv heOut
            unfold EdgeDisj at ha
            push Not at ha
            obtain ⟨x, hxe, hxa⟩ := ha
            exact Finset.mem_filter.mpr ⟨heH, x,
              Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Sym2.mem_toFinset.mpr hxa⟩, hxe⟩
          calc
            (E_out \ validEdges seq).card
              ≤ (H.edgeFinset.filter fun e => ∃ x ∈ usedVerts seq, x ∈ e).card :=
                Finset.card_le_card hsub
            _ ≤ ∑ x ∈ usedVerts seq, H.degree x := card_edges_hitting_le_sum_deg H _
            _ ≤ ∑ _x ∈ usedVerts seq, Δ := Finset.sum_le_sum fun x hx => hΔ x (hused_out x hx)
            _ = (usedVerts seq).card * Δ := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (2 * r) * Δ := Nat.mul_le_mul_right Δ hused_card
        have hvsub : validEdges seq ⊆ E_out := Finset.filter_subset _ _
        have hsplit := Finset.card_sdiff_add_card_eq_card hvsub
        have hrk : 2 * r * Δ ≤ 2 * (k - 1) * Δ :=
          Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left 2 (by omega))
        have hE' : B + 2 * (k - 1) * Δ ≤ E_out.card := hE
        omega
      let extFn (seq : Fin r → H.edgeSet) (e : {e : Sym2 (Fin n) // e ∈ validEdges seq}) :
          Fin (r + 1) → H.edgeSet := fun a =>
        if ha : a.val < r then seq ⟨a.val, ha⟩
        else ⟨e.1, SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp e.2).1).1⟩
      let fib (seq : Fin r → H.edgeSet) : Finset (Fin (r + 1) → H.edgeSet) :=
        (validEdges seq).attach.image (extFn seq)
      have hfib_card : ∀ seq, (fib seq).card = (validEdges seq).card := by
        intro seq
        rw [Finset.card_image_of_injective (validEdges seq).attach]
        · exact Finset.card_attach
        · intro e₁ e₂ heq
          have hlast := congrFun heq ⟨r, by omega⟩
          simp only [extFn, lt_irrefl, ↓reduceDIte] at hlast
          have hval : e₁.1 = e₂.1 := congrArg (Subtype.val : H.edgeSet → Sym2 (Fin n)) hlast
          exact Subtype.ext hval
      have hfib_disj : Set.PairwiseDisjoint (Prev : Set _) fib := by
        intro s₁ _ s₂ _ hne
        show Disjoint (fib s₁) (fib s₂)
        rw [Finset.disjoint_left]
        intro seq h1 h2
        obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp h2
        apply hne
        funext a
        have := congrFun heq ⟨a.val, by omega⟩
        simp only [extFn, a.isLt, ↓reduceDIte] at this
        exact this.symm
      have hfib_sub : Prev.biUnion fib ⊆ Next := by
        intro seq hseq
        obtain ⟨prev, hprev, hmem⟩ := Finset.mem_biUnion.mp hseq
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hmem
        obtain ⟨havoid, hdisj⟩ := (Finset.mem_filter.mp hprev).2
        have he_out : ∀ x ∈ U, x ∉ e.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp e.2).1).2
        have he_disj : ∀ a : Fin r, EdgeDisj e.1 (prev a).val := (Finset.mem_filter.mp e.2).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro a x hxU
          by_cases ha : a.val < r
          · simp only [extFn, ha, ↓reduceDIte]; exact havoid ⟨a.val, ha⟩ x hxU
          · simp only [extFn, ha, ↓reduceDIte]; exact he_out x hxU
        · intro a b hab
          by_cases ha : a.val < r <;> by_cases hb : b.val < r
          · simp only [extFn, ha, hb, ↓reduceDIte]
            exact hdisj ⟨a.val, ha⟩ ⟨b.val, hb⟩
              (fun h => hab (Fin.ext (by have := congrArg Fin.val h; exact this)))
          · simp only [extFn, ha, hb, ↓reduceDIte]
            exact edgeDisj_symm (he_disj ⟨a.val, ha⟩)
          · simp only [extFn, ha, hb, ↓reduceDIte]
            exact he_disj ⟨b.val, hb⟩
          · exfalso; exact hab (Fin.ext (by omega))
      calc
        B ^ (r + 1) = B ^ r * B := by ring
        _ ≤ Prev.card * B := Nat.mul_le_mul_right B hprev_card
        _ = ∑ _seq ∈ Prev, B := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ seq ∈ Prev, (validEdges seq).card := Finset.sum_le_sum hvalid_card
        _ = ∑ seq ∈ Prev, (fib seq).card := Finset.sum_congr rfl fun seq _ => (hfib_card seq).symm
        _ = (Prev.biUnion fib).card := (Finset.card_biUnion hfib_disj).symm
        _ ≤ Next.card := Finset.card_le_card hfib_sub
  exact hind k le_rfl

/-- Unified heavy-target pigeonhole lemma for Case 2:
Among `> k` candidate targets `B`, there is one targeted by at most `|S i| / 2` elements of each
`S i` (`i : Fin k`). -/
private lemma exists_non_heavy {α β : Type*} [DecidableEq α] [DecidableEq β]
    {k : ℕ} (B : Finset α) (S : Fin k → Finset β) (g : β → Option α)
    (hB : k < B.card) :
    ∃ b ∈ B, ∀ i : Fin k, ((S i).filter fun e => g e = some b).card ≤ (S i).card / 2 := by
  let Bad (i : Fin k) : Finset α :=
    B.filter fun b => (S i).card / 2 < ((S i).filter fun e => g e = some b).card
  have hBad_le : ∀ i : Fin k, (Bad i).card ≤ 1 := by
    intro i
    by_contra hgt
    have h2 : 1 < (Bad i).card := by omega
    obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp h2
    have h1 := (Finset.mem_filter.mp hb₁).2
    have h2' := (Finset.mem_filter.mp hb₂).2
    let F₁ := (S i).filter fun e => g e = some b₁
    let F₂ := (S i).filter fun e => g e = some b₂
    have hdisj : Disjoint F₁ F₂ := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      have g1 := (Finset.mem_filter.mp he1).2
      have g2 := (Finset.mem_filter.mp he2).2
      exact hne (Option.some.inj (g1.symm.trans g2))
    have hsub : F₁ ∪ F₂ ⊆ S i := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hle
    have h1' : (S i).card / 2 < F₁.card := h1
    have h2'' : (S i).card / 2 < F₂.card := h2'
    omega
  have hunion : (Finset.univ.biUnion Bad).card ≤ k := by
    calc
      (Finset.univ.biUnion Bad).card ≤ ∑ i : Fin k, (Bad i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => hBad_le i
      _ = k := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
  have hdiff : (B \ Finset.univ.biUnion Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : B ⊆ Finset.univ.biUnion Bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨b, hb⟩ := hdiff
  obtain ⟨hbB, hbnot⟩ := Finset.mem_sdiff.mp hb
  refine ⟨b, hbB, fun i => ?_⟩
  by_contra hgt
  push Not at hgt
  exact hbnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hbB, hgt⟩⟩)

/-- Exact `ℕ` inductive selection for Case 2:
From `m` stars `E i` centered at distinct vertices `u i` with all other endpoints outside `range u`
and each `|E i| ≥ 2 ^ m * (m + 8) - 4`, greedily select `m` pairwise-disjoint, pairwise-`g`-free
edges! -/
private lemma case2_pick {H : SimpleGraph (Fin n)} (g : H.edgeSet → Option H.edgeSet)
    (hg : ∀ e, g e ≠ some e) :
    ∀ (m : ℕ) (u : Fin m → Fin n) (_hu_inj : Function.Injective u)
      (E : Fin m → Finset H.edgeSet),
      (∀ (i : Fin m) (e : H.edgeSet), e ∈ E i →
        ∃ x : Fin n, (∀ j : Fin m, x ≠ u j) ∧ e.val = s(u i, x)) →
      (∀ i : Fin m, 2 ^ m * (m + 8) - 4 ≤ (E i).card) →
      ∃ seq : Fin m → H.edgeSet,
        (∀ i : Fin m, seq i ∈ E i) ∧
        (∀ i j : Fin m, i ≠ j → EdgeDisj (seq i).val (seq j).val) ∧
        (∀ i j : Fin m, g (seq i) ≠ some (seq j)) := by
  classical
  intro m
  induction m with
  | zero =>
    intro _ _ _ _ _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro u hu_inj E hE_form hE_card
    have hB : m < (E 0).card := by
      have h0 := hE_card 0
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      have hpow1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
      have hmul : 2 * (m + 9) ≤ 2 ^ (m + 1) * (m + 1 + 8) := by
        rw [hpow1]
        have h1 : 2 * 1 ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 hpow
        exact Nat.mul_le_mul h1 (by omega)
      omega
    obtain ⟨e₀, he₀_mem, he₀_nh⟩ := exists_non_heavy (E 0) (fun i : Fin m => E i.succ) g hB
    obtain ⟨x₀, hx₀_out, he₀_eq⟩ := hE_form 0 e₀ he₀_mem
    let E' : Fin m → Finset H.edgeSet := fun i =>
      (E i.succ).filter fun e => EdgeDisj e₀.val e.val ∧ g e ≠ some e₀ ∧ g e₀ ≠ some e
    have hE'_card : ∀ i : Fin m, 2 ^ m * (m + 8) - 4 ≤ (E' i).card := by
      intro i
      let BadDisj := (E i.succ).filter fun e => ¬ EdgeDisj e₀.val e.val
      let BadIn := (E i.succ).filter fun e => g e = some e₀
      let BadOut := (E i.succ).filter fun e => g e₀ = some e
      have hBadDisj : BadDisj.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        have haE := (Finset.mem_filter.mp ha).1
        have haD := (Finset.mem_filter.mp ha).2
        have hbE := (Finset.mem_filter.mp hb).1
        have hbD := (Finset.mem_filter.mp hb).2
        obtain ⟨xa, hxa_out, ha_eq⟩ := hE_form i.succ a haE
        obtain ⟨xb, hxb_out, hb_eq⟩ := hE_form i.succ b hbE
        have hxa_eq : xa = x₀ := by
          unfold EdgeDisj at haD; push Not at haD
          obtain ⟨z, hz0, hza⟩ := haD
          rw [he₀_eq] at hz0; rw [ha_eq] at hza
          rcases Sym2.mem_iff.mp hz0 with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hza with h1 | h2
          · exact absurd (hu_inj h1) (Fin.succ_ne_zero i).symm
          · exact absurd h2.symm (hxa_out 0)
          · exact absurd h1 (hx₀_out i.succ)
          · exact h2.symm
        have hxb_eq : xb = x₀ := by
          unfold EdgeDisj at hbD; push Not at hbD
          obtain ⟨z, hz0, hzb⟩ := hbD
          rw [he₀_eq] at hz0; rw [hb_eq] at hzb
          rcases Sym2.mem_iff.mp hz0 with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hzb with h1 | h2
          · exact absurd (hu_inj h1) (Fin.succ_ne_zero i).symm
          · exact absurd h2.symm (hxb_out 0)
          · exact absurd h1 (hx₀_out i.succ)
          · exact h2.symm
        apply Subtype.ext
        rw [ha_eq, hb_eq, hxa_eq, hxb_eq]
      have hBadIn : BadIn.card ≤ (E i.succ).card / 2 := he₀_nh i
      have hBadOut : BadOut.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        have h1 := (Finset.mem_filter.mp ha).2
        have h2 := (Finset.mem_filter.mp hb).2
        exact Option.some.inj (h1.symm.trans h2)
      have hsub : E i.succ \ E' i ⊆ BadDisj ∪ BadIn ∪ BadOut := by
        intro e he
        obtain ⟨heE, hnot⟩ := Finset.mem_sdiff.mp he
        simp only [E', Finset.mem_filter, not_and] at hnot
        have hfail := hnot heE
        by_cases h1 : EdgeDisj e₀.val e.val
        · by_cases h2 : g e = some e₀
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heE, h2⟩))
          · have h3 : g e₀ = some e := by
              by_contra hc; exact hfail h1 h2 hc
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heE, h3⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heE, h1⟩))
      have hsdiff_le : (E i.succ \ E' i).card ≤ (E i.succ).card / 2 + 2 := by
        calc
          (E i.succ \ E' i).card ≤ (BadDisj ∪ BadIn ∪ BadOut).card := Finset.card_le_card hsub
          _ ≤ (BadDisj ∪ BadIn).card + BadOut.card := Finset.card_union_le _ _
          _ ≤ BadDisj.card + BadIn.card + BadOut.card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ 1 + (E i.succ).card / 2 + 1 := by omega
          _ = (E i.succ).card / 2 + 2 := by omega
      have hE'sub : E' i ⊆ E i.succ := Finset.filter_subset _ _
      have hsplit := Finset.card_sdiff_add_card_eq_card hE'sub
      have hEi := hE_card i.succ
      have hstep : 2 * (2 ^ m * (m + 8) - 4) + 4 ≤ 2 ^ (m + 1) * (m + 1 + 8) - 4 := by
        have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
        have hpow1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
        have hge : 8 ≤ 2 ^ m * (m + 8) := by
          calc
            8 = 1 * 8 := (one_mul 8).symm
            _ ≤ 2 ^ m * (m + 8) := Nat.mul_le_mul hpow (by omega)
        have hbig : 2 * (2 ^ m * (m + 8)) ≤ 2 ^ (m + 1) * (m + 1 + 8) := by
          rw [hpow1]
          have h1 : 2 * (2 ^ m * (m + 8)) = (2 * 2 ^ m) * (m + 8) := by ring
          rw [h1]
          exact Nat.mul_le_mul_left (2 * 2 ^ m) (by omega)
        omega
      omega
    obtain ⟨seq', hseq'_mem, hseq'_disj, hseq'_g⟩ :=
      ih (fun i => u i.succ) (fun a b h => Fin.succ_injective _ (hu_inj h)) E'
        (fun i e he => by
          obtain ⟨x, hx, heq⟩ := hE_form i.succ e (Finset.mem_filter.mp he).1
          exact ⟨x, fun j => hx j.succ, heq⟩)
        hE'_card
    refine ⟨Fin.cons e₀ seq', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.cons_zero]; exact he₀_mem
      · intro j; simp only [Fin.cons_succ]; exact (Finset.mem_filter.mp (hseq'_mem j)).1
    · intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · intro hij; exact absurd rfl hij
        · intro b _; simp only [Fin.cons_zero, Fin.cons_succ]
          exact (Finset.mem_filter.mp (hseq'_mem b)).2.1
      · intro a
        refine Fin.cases ?_ ?_ j
        · intro _; simp only [Fin.cons_zero, Fin.cons_succ]
          exact edgeDisj_symm (Finset.mem_filter.mp (hseq'_mem a)).2.1
        · intro b hij; simp only [Fin.cons_succ]
          exact hseq'_disj a b (fun h => hij (congrArg Fin.succ h))
    · intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · simp only [Fin.cons_zero]; exact hg e₀
        · intro b; simp only [Fin.cons_zero, Fin.cons_succ]
          exact (Finset.mem_filter.mp (hseq'_mem b)).2.2.2
      · intro a
        refine Fin.cases ?_ ?_ j
        · simp only [Fin.cons_zero, Fin.cons_succ]
          exact (Finset.mem_filter.mp (hseq'_mem a)).2.2.1
        · intro b; simp only [Fin.cons_succ]; exact hseq'_g a b

/-- Main upper bound: for `t ≥ 3` and `n ≥ n₀(t)`, no graph with `m ≥ targetM t n + 1` edges
has a `BadEdgeMap`. -/
private lemma upper_bound_aux (t : ℕ) (ht : 3 ≤ t) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ m ∈ attainable t n, m ≤ targetM t n := by
  let D : ℕ := 9 ^ t * t ^ (t + 1)
  let n₀ : ℕ := 100 * D + 2 ^ (t + 2) * (t + 8) + 100
  refine ⟨n₀, fun n hn m hm => ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨G, f, hcardG, hbadG⟩ := hm
  obtain ⟨H, hDecH, g, hcardH, hbadH⟩ := reduce_to_exact_edges hbadG (by omega)
  let : DecidableRel H.Adj := hDecH
  have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have ht2_le_D : t * t ≤ D := by
    have h1 : t * t ≤ t ^ (t + 1) := by
      have : t ^ 2 ≤ t ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa [sq] using this
    have h2 : 1 ≤ 9 ^ t := Nat.one_le_pow t 9 (by omega)
    calc
      t * t = 1 * (t * t) := (one_mul _).symm
      _ ≤ 9 ^ t * t ^ (t + 1) := Nat.mul_le_mul h2 h1
  have hn_ge_t : t ≤ n := by
    have : t ≤ t * t := Nat.le_mul_self t
    omega
  have hE_le_tn : H.edgeFinset.card ≤ t * n := by
    rw [hcardH, targetM]
    have hch : (t - 1).choose 2 ≤ (t - 1) * (t - 1) := by
      have h := Nat.choose_two_right (t - 1)
      have h1 : (t - 1) * (t - 1 - 1) / 2 ≤ (t - 1) * (t - 1) := by
        have := Nat.div_le_self ((t - 1) * (t - 1 - 1)) 2
        have := Nat.mul_le_mul_left (t - 1) (Nat.sub_le (t - 1) 1)
        omega
      omega
    have hmul : (t - 1) * (n - t + 1) + (t - 1) * (t - 1) = (t - 1) * n := by
      have hsub : n - t + 1 + (t - 1) = n := by omega
      calc
        (t - 1) * (n - t + 1) + (t - 1) * (t - 1)
          = (t - 1) * (n - t + 1 + (t - 1)) := (Nat.mul_add _ _ _).symm
        _ = (t - 1) * n := by rw [hsub]
    have htn : (t - 1) * n + n = t * n := by
      calc
        (t - 1) * n + n = (t - 1) * n + 1 * n := by rw [one_mul]
        _ = (t - 1 + 1) * n := (Nat.add_mul _ _ _).symm
        _ = t * n := by congr 1; omega
    omega
  set B : ℕ := n / 8
  have hB_ge_D : D + 1 ≤ B := by omega
  have hn_le_9B : n ≤ 9 * B := by omega
  have hbad_bound : t * t * H.edgeFinset.card ^ (t - 1) ≤ D * B ^ (t - 1) := by
    have h1 : H.edgeFinset.card ^ (t - 1) ≤ (t * n) ^ (t - 1) :=
      Nat.pow_le_pow_left hE_le_tn (t - 1)
    have h2 : (t * n) ^ (t - 1) = t ^ (t - 1) * n ^ (t - 1) := Nat.mul_pow t n (t - 1)
    have h3 : n ^ (t - 1) ≤ (9 * B) ^ (t - 1) := Nat.pow_le_pow_left hn_le_9B (t - 1)
    have h4 : (9 * B) ^ (t - 1) = 9 ^ (t - 1) * B ^ (t - 1) := Nat.mul_pow 9 B (t - 1)
    have h9 : 9 ^ (t - 1) ≤ 9 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    have htpow : t * t * t ^ (t - 1) = t ^ (t + 1) := by
      have : t - 1 + 2 = t + 1 := by omega
      calc
        t * t * t ^ (t - 1) = t ^ (t - 1) * t ^ 2 := by ring
        _ = t ^ (t - 1 + 2) := (pow_add t (t - 1) 2).symm
        _ = t ^ (t + 1) := by rw [this]
    calc
      t * t * H.edgeFinset.card ^ (t - 1)
        ≤ t * t * (t * n) ^ (t - 1) := Nat.mul_le_mul_left _ h1
      _ = t * t * (t ^ (t - 1) * n ^ (t - 1)) := by rw [h2]
      _ = (t * t * t ^ (t - 1)) * n ^ (t - 1) := by ring
      _ = t ^ (t + 1) * n ^ (t - 1) := by rw [htpow]
      _ ≤ t ^ (t + 1) * (9 * B) ^ (t - 1) := Nat.mul_le_mul_left _ h3
      _ = (9 ^ (t - 1) * t ^ (t + 1)) * B ^ (t - 1) := by rw [h4]; ring
      _ ≤ (9 ^ t * t ^ (t + 1)) * B ^ (t - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h9)
      _ = D * B ^ (t - 1) := rfl
  obtain ⟨u, hu_desc⟩ := exists_deg_sorted H
  have hB_pos : 0 < B ^ (t - 1) := Nat.pow_pos (by omega)
  by_cases hcase3 : H.degree (u ⟨t - 2, by omega⟩) ≤ n / 4
  · -- CASE 3: `d_{t-2} ≤ n / 4`
    classical
    have hex_j : ∃ j : ℕ, ∃ hj : j < n, H.degree (u ⟨j, hj⟩) ≤ n / 4 :=
      ⟨t - 2, by omega, hcase3⟩
    let j : ℕ := Nat.find hex_j
    have hj_spec : ∃ hj : j < n, H.degree (u ⟨j, hj⟩) ≤ n / 4 := Nat.find_spec hex_j
    have hj_le : j ≤ t - 2 := Nat.find_min' hex_j ⟨by omega, hcase3⟩
    have hj_deg : H.degree (u ⟨j, by omega⟩) ≤ n / 4 := hj_spec.2
    have hhi_deg : ∀ i : Fin j, n / 4 < H.degree (u ⟨i.val, by omega⟩) := by
      intro i
      by_contra hle
      push Not at hle
      exact Nat.find_min hex_j i.isLt ⟨by omega, hle⟩
    let k : ℕ := t - j
    have hk_ge2 : 2 ≤ k := by omega
    have hkj : k + j = t := by omega
    let uPrefix : Fin j → Fin n := fun i => u ⟨i.val, by omega⟩
    have huPrefix_inj : Function.Injective uPrefix := fun a b h =>
      Fin.ext (by have := congrArg Fin.val (u.injective h); exact this)
    let U : Finset (Fin n) := Finset.univ.image uPrefix
    have hU_card : U.card = j := by
      rw [Finset.card_image_of_injective Finset.univ huPrefix_inj, Finset.card_fin]
    have hΔ : ∀ x : Fin n, x ∉ U → H.degree x ≤ n / 4 := by
      intro x hxU
      let idx : Fin n := u.symm x
      have hx_eq : u idx = x := u.apply_symm_apply x
      have hidx_ge : j ≤ idx.val := by
        by_contra hlt
        push Not at hlt
        apply hxU
        exact Finset.mem_image.mpr ⟨⟨idx.val, hlt⟩, Finset.mem_univ _, hx_eq⟩
      rw [← hx_eq]
      exact (hu_desc ⟨j, by omega⟩ idx hidx_ge).trans hj_deg
    have hE_out : B + 2 * (k - 1) * (n / 4) ≤
        (H.edgeFinset.filter fun e => ∀ x ∈ U, x ∉ e).card := by
      have htouch : (H.edgeFinset.filter fun e => ∃ x ∈ U, x ∈ e).card ≤ j * n := by
        calc
          (H.edgeFinset.filter fun e => ∃ x ∈ U, x ∈ e).card
            ≤ ∑ x ∈ U, H.degree x := card_edges_hitting_le_sum_deg H U
          _ ≤ ∑ _x ∈ U, n := Finset.sum_le_sum fun x _ => le_of_lt (by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              have hsub : H.neighborFinset x ⊆ Finset.univ.erase x := by
                intro y hy
                rw [SimpleGraph.mem_neighborFinset] at hy
                exact Finset.mem_erase.mpr ⟨(H.ne_of_adj hy).symm, Finset.mem_univ y⟩
              have hlt := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin] at hlt
              omega)
          _ = j * n := by rw [Finset.sum_const, hU_card, smul_eq_mul]
      have hpart : (H.edgeFinset.filter fun e => ∀ x ∈ U, x ∉ e).card +
          (H.edgeFinset.filter fun e => ∃ x ∈ U, x ∈ e).card = H.edgeFinset.card := by
        have hcomp : H.edgeFinset.filter (fun e => ∃ x ∈ U, x ∈ e) =
            H.edgeFinset.filter (fun e => ¬ ∀ x ∈ U, x ∉ e) := by
          ext e; simp
        rw [hcomp]
        exact card_filter_add_not H.edgeFinset (fun e => ∀ x ∈ U, x ∉ e)
      have hH_lb : (k - 1) * n + j * n ≤ H.edgeFinset.card + t * t := by
        rw [hcardH, targetM]
        have hkjn : (k - 1) * n + j * n = (t - 1) * n := by
          rw [← Nat.add_mul]; congr 1; omega
        have hmul : (t - 1) * (n - t + 1) + (t - 1) * (t - 1) = (t - 1) * n := by
          have : n - t + 1 + (t - 1) = n := by omega
          rw [← Nat.mul_add, this]
        have hsq : (t - 1) * (t - 1) ≤ t * t := Nat.mul_le_mul (by omega) (by omega)
        omega
      have h2kn : 2 * (k - 1) * (n / 4) ≤ (k - 1) * (n / 2) := by
        calc
          2 * (k - 1) * (n / 4) = (k - 1) * (2 * (n / 4)) := by ring
          _ ≤ (k - 1) * (n / 2) := Nat.mul_le_mul_left (k - 1) (by omega)
      have hkn_half : (k - 1) * (n / 2) + (k - 1) * (n / 2) ≤ (k - 1) * n := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left (k - 1) (by omega)
      have hhalf_ge : n / 2 ≤ (k - 1) * (n / 2) := by
        calc
          n / 2 = 1 * (n / 2) := (one_mul _).symm
          _ ≤ (k - 1) * (n / 2) := Nat.mul_le_mul_right _ (by omega)
      omega
    let S : Finset (Fin k → H.edgeSet) :=
      Finset.univ.filter fun seq : Fin k → H.edgeSet =>
        (∀ a : Fin k, ∀ x ∈ U, x ∉ (seq a).val) ∧
        (∀ a b : Fin k, a ≠ b → EdgeDisj (seq a).val (seq b).val)
    have hS_card : B ^ k ≤ S.card := count_greedy_low_deg H U hΔ hE_out
    have hhi_ext : ∀ i : Fin j, B + U.card + 2 * k + j ≤ H.degree (uPrefix i) := by
      intro i
      dsimp only [uPrefix]
      have hi := hhi_deg i
      have ht_le_D : t ≤ D := le_trans (Nat.le_mul_self t) ht2_le_D
      omega
    have hext := count_extend_by_high_deg H U uPrefix huPrefix_inj
      (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      hhi_ext S
      (fun s hs => (Finset.mem_filter.mp hs).2.2)
      (fun s hs => (Finset.mem_filter.mp hs).2.1)
    rw [card_matchings_congr (H := H) hkj] at hext
    have hpow_eq : B ^ k * B ^ j = B ^ t := by rw [← pow_add, hkj]
    have hBt_gt : D * B ^ (t - 1) < B ^ t := by
      have hbt : B ^ t = B * B ^ (t - 1) := by
        calc
          B ^ t = B ^ (1 + (t - 1)) := by congr 1; omega
          _ = B ^ 1 * B ^ (t - 1) := pow_add B 1 (t - 1)
          _ = B * B ^ (t - 1) := by rw [pow_one]
      rw [hbt]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hB_pos
    have hmany : t * t * H.edgeFinset.card ^ (t - 1) <
        (Finset.univ.filter (fun seq : Fin t → H.edgeSet =>
          ∀ a b : Fin t, a ≠ b → EdgeDisj (seq a).val (seq b).val)).card := by
      calc
        t * t * H.edgeFinset.card ^ (t - 1) ≤ D * B ^ (t - 1) := hbad_bound
        _ < B ^ t := hBt_gt
        _ = B ^ k * B ^ j := hpow_eq.symm
        _ ≤ S.card * B ^ j := Nat.mul_le_mul_right _ hS_card
        _ ≤ _ := hext
    exact not_partialBadMap_of_many_matchings hbadH hmany
  · push Not at hcase3
    let uTop : Fin (t - 1) → Fin n := fun i => u ⟨i.val, by omega⟩
    have huTop_inj : Function.Injective uTop := fun a b h =>
      Fin.ext (by have := congrArg Fin.val (u.injective h); exact this)
    let T : Finset (Fin n) := Finset.univ.image uTop
    have hT_card : T.card = t - 1 := by
      rw [Finset.card_image_of_injective Finset.univ huTop_inj, Finset.card_fin]
    have hT_deg : ∀ i : Fin (t - 1), n / 4 < H.degree (uTop i) := by
      intro i
      exact lt_of_lt_of_le hcase3 (hu_desc ⟨i.val, by omega⟩ ⟨t - 2, by omega⟩ (by
        show i.val ≤ t - 2; omega))
    let E_out : Finset (Sym2 (Fin n)) := H.edgeFinset.filter fun e => ∀ x ∈ T, x ∉ e
    have hpartT : E_out.card + (H.edgeFinset.filter fun e => ∃ x ∈ T, x ∈ e).card =
        H.edgeFinset.card := by
      have hcomp : H.edgeFinset.filter (fun e => ∃ x ∈ T, x ∈ e) =
          H.edgeFinset.filter (fun e => ¬ ∀ x ∈ T, x ∉ e) := by
        ext e; simp
      rw [hcomp]
      exact card_filter_add_not H.edgeFinset (fun e => ∀ x ∈ T, x ∉ e)
    by_cases hcase1 : H.degree (u ⟨t - 2, by omega⟩) ≤ n - D
    · -- CASE 1: `n / 4 < d_{t-2} ≤ n - D`
      have hustar : u ⟨t - 2, by omega⟩ ∈ T :=
        Finset.mem_image.mpr ⟨⟨t - 2, by omega⟩, Finset.mem_univ _, rfl⟩
      have htouch := card_edges_touching_le_with_min H T hustar
      rw [hT_card] at htouch
      have hE_out_ge : D + 1 ≤ E_out.card := by
        have h1 : (t - 1 - 1) * (n - (t - 1)) + (n - D) + D =
            (t - 1) * (n - t + 1) + (t - 1) := by
          have hn1 : n - (t - 1) = n - t + 1 := by omega
          rw [hn1]
          have h2 : (t - 1 - 1) * (n - t + 1) + (n - t + 1) = (t - 1) * (n - t + 1) := by
            calc
              (t - 1 - 1) * (n - t + 1) + (n - t + 1)
                = (t - 1 - 1) * (n - t + 1) + 1 * (n - t + 1) := by rw [one_mul]
              _ = (t - 1 - 1 + 1) * (n - t + 1) := (Nat.add_mul _ _ _).symm
              _ = (t - 1) * (n - t + 1) := by congr 1; omega
          omega
        rw [hcardH, targetM] at hpartT
        omega
      let S : Finset (Fin 1 → H.edgeSet) :=
        Finset.univ.filter fun seq : Fin 1 → H.edgeSet => ∀ x ∈ T, x ∉ (seq 0).val
      have hS_card : S.card = E_out.card := by
        refine Finset.card_bij (fun seq _ => (seq 0).val) ?_ ?_ ?_
        · intro seq hseq
          exact Finset.mem_filter.mpr
            ⟨SimpleGraph.mem_edgeFinset.mpr (seq 0).2, (Finset.mem_filter.mp hseq).2⟩
        · intro s₁ _ s₂ _ heq
          funext a
          have ha : a = 0 := Fin.ext (by omega)
          rw [ha]
          exact Subtype.ext heq
        · intro e he
          obtain ⟨heH, hav⟩ := Finset.mem_filter.mp he
          exact ⟨fun _ => ⟨e, SimpleGraph.mem_edgeFinset.mp heH⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav⟩, rfl⟩
      have hdeg_ext : ∀ i : Fin (t - 1),
          B + T.card + 2 * 1 + (t - 1) ≤ H.degree (uTop i) := by
        intro i
        have hi := hT_deg i
        have ht_le_D : t ≤ D := le_trans (Nat.le_mul_self t) ht2_le_D
        omega
      have hext := count_extend_by_high_deg H T uTop huTop_inj
        (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        hdeg_ext S
        (fun _ _ a b hab => absurd (Fin.ext (by omega)) hab)
        (fun s hs a => by
          have ha : a = 0 := Fin.ext (by omega)
          rw [ha]; exact (Finset.mem_filter.mp hs).2)
      rw [card_matchings_congr (H := H) (show 1 + (t - 1) = t by omega)] at hext
      have hmany : t * t * H.edgeFinset.card ^ (t - 1) <
          (Finset.univ.filter (fun seq : Fin t → H.edgeSet =>
            ∀ a b : Fin t, a ≠ b → EdgeDisj (seq a).val (seq b).val)).card := by
        calc
          t * t * H.edgeFinset.card ^ (t - 1) ≤ D * B ^ (t - 1) := hbad_bound
          _ < (D + 1) * B ^ (t - 1) := Nat.mul_lt_mul_of_pos_right (by omega) hB_pos
          _ ≤ E_out.card * B ^ (t - 1) := Nat.mul_le_mul_right _ hE_out_ge
          _ = S.card * B ^ (t - 1) := by rw [hS_card]
          _ ≤ _ := hext
      exact not_partialBadMap_of_many_matchings hbadH hmany
    · -- CASE 2: `n - D < d_{t-2}`
      classical
      push Not at hcase1
      have hT_big : ∀ i : Fin (t - 1), n - D < H.degree (uTop i) := by
        intro i
        exact lt_of_lt_of_le hcase1 (hu_desc ⟨i.val, by omega⟩ ⟨t - 2, by omega⟩ (by
          show i.val ≤ t - 2; omega))
      have htouch := card_edges_touching_le_general H T
      rw [hT_card] at htouch
      have hE_out_t : t ≤ E_out.card := by
        have hn1 : n - (t - 1) = n - t + 1 := by omega
        rw [hn1] at htouch
        rw [hcardH, targetM] at hpartT
        omega
      obtain ⟨Spec, hSpec_sub, hSpec_card⟩ := Finset.exists_subset_card_eq hE_out_t
      let liftSpec : {e : Sym2 (Fin n) // e ∈ Spec} → H.edgeSet := fun e =>
        ⟨e.1, SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp (hSpec_sub e.2)).1⟩
      let SpecE : Finset H.edgeSet := Spec.attach.image liftSpec
      have hSpecE_card : SpecE.card = t := by
        have hlift_inj : Function.Injective liftSpec := fun a b h =>
          Subtype.ext (congrArg (Subtype.val : H.edgeSet → Sym2 (Fin n)) h)
        rw [Finset.card_image_of_injective Spec.attach hlift_inj, Finset.card_attach, hSpec_card]
      let Vspec : Finset (Fin n) := Spec.biUnion (fun e => e.toFinset)
      have hVspec_card : Vspec.card ≤ 2 * t := by
        calc
          Vspec.card ≤ ∑ e ∈ Spec, e.toFinset.card := Finset.card_biUnion_le
          _ ≤ ∑ _e ∈ Spec, 2 := Finset.sum_le_sum fun e _ => by
              induction e using Sym2.ind with
              | _ x y => simp only [Sym2.toFinset_mk_eq]; exact Finset.card_le_two
          _ = 2 * t := by rw [Finset.sum_const, hSpec_card, smul_eq_mul, mul_comm]
      let Forb : Finset (Fin n) := T ∪ Vspec
      have hForb_card : Forb.card ≤ 3 * t := by
        calc
          Forb.card ≤ T.card + Vspec.card := Finset.card_union_le _ _
          _ ≤ (t - 1) + 2 * t := Nat.add_le_add (le_of_eq hT_card) hVspec_card
          _ ≤ 3 * t := by omega
      let E0 (i : Fin (t - 1)) : Finset H.edgeSet :=
        (H.neighborFinset (uTop i) \ Forb).attach.image fun x =>
          ⟨s(uTop i, x.1), (SimpleGraph.mem_edgeSet (G := H)).mpr
            ((SimpleGraph.mem_neighborFinset H (uTop i) x.1).mp
              (Finset.mem_sdiff.mp x.2).1)⟩
      have hE0_card : ∀ i : Fin (t - 1), n - D - 3 * t ≤ (E0 i).card := by
        intro i
        let mkE : {y // y ∈ H.neighborFinset (uTop i) \ Forb} → H.edgeSet := fun x =>
          ⟨s(uTop i, x.1), (SimpleGraph.mem_edgeSet (G := H)).mpr
            ((SimpleGraph.mem_neighborFinset H (uTop i) x.1).mp
              (Finset.mem_sdiff.mp x.2).1)⟩
        have hinj : Function.Injective mkE := by
          intro x₁ x₂ heq
          have hval : s(uTop i, x₁.1) = s(uTop i, x₂.1) := congrArg Subtype.val heq
          rcases Sym2.eq_iff.mp hval with ⟨_, h⟩ | ⟨h1, h2⟩
          · exact Subtype.ext h
          · exact Subtype.ext (h2.trans h1)
        change ((H.neighborFinset (uTop i) \ Forb).attach.image mkE).card ≥ _
        rw [Finset.card_image_of_injective (H.neighborFinset (uTop i) \ Forb).attach hinj,
          Finset.card_attach]
        have hsdiff := Finset.le_card_sdiff Forb (H.neighborFinset (uTop i))
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hsdiff
        have hbig := hT_big i
        omega
      have hSpec_gt : t - 1 < SpecE.card := by omega
      obtain ⟨a₀, ha₀_mem, ha₀_nh⟩ := exists_non_heavy SpecE E0 g hSpec_gt
      have ha₀_spec : a₀.val ∈ Spec := by
        obtain ⟨e, _, heq⟩ := Finset.mem_image.mp ha₀_mem
        rw [← congrArg Subtype.val heq]
        exact e.2
      let E1 (i : Fin (t - 1)) : Finset H.edgeSet :=
        (E0 i).filter fun e => g e ≠ some a₀ ∧ g a₀ ≠ some e
      have hE1_card : ∀ i : Fin (t - 1), 2 ^ (t - 1) * (t - 1 + 8) - 4 ≤ (E1 i).card := by
        intro i
        let BadIn := (E0 i).filter fun e => g e = some a₀
        let BadOut := (E0 i).filter fun e => g a₀ = some e
        have hBadIn : BadIn.card ≤ (E0 i).card / 2 := ha₀_nh i
        have hBadOut : BadOut.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          exact Option.some.inj ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
        have hsub : E0 i \ E1 i ⊆ BadIn ∪ BadOut := by
          intro e he
          obtain ⟨he0, hnot⟩ := Finset.mem_sdiff.mp he
          simp only [E1, Finset.mem_filter, not_and] at hnot
          by_cases h1 : g e = some a₀
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he0, h1⟩)
          · have h2 : g a₀ = some e := by by_contra hc; exact hnot he0 h1 hc
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he0, h2⟩)
        have hsdiff_le : (E0 i \ E1 i).card ≤ (E0 i).card / 2 + 1 := by
          calc
            (E0 i \ E1 i).card ≤ (BadIn ∪ BadOut).card := Finset.card_le_card hsub
            _ ≤ BadIn.card + BadOut.card := Finset.card_union_le _ _
            _ ≤ (E0 i).card / 2 + 1 := by omega
        have hsplit : (E0 i \ E1 i).card + (E1 i).card = (E0 i).card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (E0 i))
        have he0 := hE0_card i
        have hpow_le : 2 * (2 ^ (t - 1) * (t - 1 + 8)) ≤ 2 ^ (t + 2) * (t + 8) := by
          have h1 : 2 * 2 ^ (t - 1) ≤ 2 ^ (t + 2) := by
            rw [← pow_succ']
            exact Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 2 * (2 ^ (t - 1) * (t - 1 + 8)) = (2 * 2 ^ (t - 1)) * (t - 1 + 8) := by ring
          rw [h2]
          exact Nat.mul_le_mul h1 (by omega)
        have ht_le_D : t ≤ D := le_trans (Nat.le_mul_self t) ht2_le_D
        omega
      have hE1_form : ∀ (i : Fin (t - 1)) (e : H.edgeSet), e ∈ E1 i →
          ∃ x : Fin n, (∀ j : Fin (t - 1), x ≠ uTop j) ∧ e.val = s(uTop i, x) := by
        intro i e he
        have he0 := (Finset.mem_filter.mp he).1
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he0
        have hxForb : x.1 ∉ Forb := (Finset.mem_sdiff.mp x.2).2
        refine ⟨x.1, fun j hxj => hxForb (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hxj.symm⟩)), rfl⟩
      obtain ⟨seq, hseq_mem, hseq_disj, hseq_g⟩ :=
        case2_pick g hbadH.1 (t - 1) uTop huTop_inj E1 hE1_form hE1_card
      have ha₀_disj : ∀ i : Fin (t - 1), EdgeDisj a₀.val (seq i).val := by
        intro i x hxa hxs
        have he0 := (Finset.mem_filter.mp (hseq_mem i)).1
        obtain ⟨y, _, hyeq⟩ := Finset.mem_image.mp he0
        have hyForb : y.1 ∉ Forb := (Finset.mem_sdiff.mp y.2).2
        rw [← hyeq] at hxs
        rcases Sym2.mem_iff.mp hxs with rfl | rfl
        · have huT : uTop i ∈ T := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          exact (Finset.mem_filter.mp (hSpec_sub ha₀_spec)).2 _ huT hxa
        · exact hyForb (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨a₀.val, ha₀_spec, Sym2.mem_toFinset.mpr hxa⟩))
      let fullSeq : Fin t → H.edgeSet := fun idx =>
        if h0 : idx.val = 0 then a₀ else seq ⟨idx.val - 1, by omega⟩
      have hfull_disj : ∀ i j : Fin t, i ≠ j → EdgeDisj (fullSeq i).val (fullSeq j).val := by
        intro i j hij
        by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
        · exfalso; exact hij (Fin.ext (by omega))
        · simp only [fullSeq, hi, hj, ↓reduceDIte]
          exact ha₀_disj ⟨j.val - 1, by omega⟩
        · simp only [fullSeq, hi, hj, ↓reduceDIte]
          exact edgeDisj_symm (ha₀_disj ⟨i.val - 1, by omega⟩)
        · simp only [fullSeq, hi, hj, ↓reduceDIte]
          exact hseq_disj ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
            (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
      obtain ⟨i, j, hij⟩ := hbadH.2 fullSeq hfull_disj
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · simp only [fullSeq, hi, hj, ↓reduceDIte] at hij
        exact hbadH.1 a₀ hij
      · simp only [fullSeq, hi, hj, ↓reduceDIte] at hij
        exact (Finset.mem_filter.mp (hseq_mem ⟨j.val - 1, by omega⟩)).2.2 hij
      · simp only [fullSeq, hi, hj, ↓reduceDIte] at hij
        exact (Finset.mem_filter.mp (hseq_mem ⟨i.val - 1, by omega⟩)).2.1 hij
      · simp only [fullSeq, hi, hj, ↓reduceDIte] at hij
        exact hseq_g ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ hij

end UpperBound

end OMA.P_arxiv_2402_01006

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_01006.main := by
  intro t ht
  obtain ⟨n₀, hn₀⟩ := OMA.P_arxiv_2402_01006.upper_bound_aux t ht
  refine ⟨max n₀ (2 * t - 1), fun n hn => ?_⟩
  refine ⟨OMA.P_arxiv_2402_01006.extGraph_attainable t n ht (le_trans (le_max_right _ _) hn), ?_⟩
  intro m hm
  exact hn₀ n (le_trans (le_max_left _ _) hn) m hm
