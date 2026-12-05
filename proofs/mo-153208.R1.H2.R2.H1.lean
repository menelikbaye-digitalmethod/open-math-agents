import OMAReductions.R_mo_153208_R1_H2_R2
import Mathlib

namespace OMA.P_mo_153208_R1_H2_R2_H1

open OMA.S_mo_153208 OMA.R_mo_153208_R1_H2_R2 SimpleGraph Finset

private lemma iso_of_sub_eq_ncard {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hsub : Sub G H) (hcard : G.edgeSet.ncard = H.edgeSet.ncard) : Nonempty (G ≃g H) := by
  classical
  obtain ⟨f, hf⟩ := hsub
  let e : Fin n ≃ Fin n := Equiv.ofBijective f hf.bijective_of_finite
  have hmap_sub : G.edgeSet.image (Sym2.map e) ⊆ H.edgeSet := by
    rintro _ ⟨x, hx, rfl⟩
    induction x using Sym2.ind with
    | _ u v => exact f.map_rel' hx
  have hinj_map : Function.Injective (Sym2.map e) := Sym2.map.injective e.injective
  have hncard_eq : (G.edgeSet.image (Sym2.map e)).ncard = H.edgeSet.ncard := by
    rw [Set.ncard_image_of_injective _ hinj_map, hcard]
  have heq_set : G.edgeSet.image (Sym2.map e) = H.edgeSet :=
    Set.eq_of_subset_of_ncard_le hmap_sub hncard_eq.ge (Set.toFinite _)
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro u v
  constructor
  · intro huv
    have hmem : s(e u, e v) ∈ G.edgeSet.image (Sym2.map e) := heq_set.symm ▸ huv
    rcases hmem with ⟨x, hx, hx_eq⟩
    have hx_uv : x = s(u, v) := hinj_map hx_eq
    have hmemG : s(u, v) ∈ G.edgeSet := hx_uv ▸ hx
    exact hmemG
  · intro huv
    exact f.map_rel' huv

private lemma edgeSet_ncard_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    G.edgeSet.ncard = H.edgeSet.ncard := by
  have heq : H.edgeSet = G.edgeSet.image (Sym2.map e) := by
    ext x
    induction x using Sym2.ind with
    | _ u v =>
      constructor
      · intro h
        refine ⟨s(e.symm u, e.symm v), ?_, by simp⟩
        exact e.map_rel_iff.mp (by simpa using h)
      · rintro ⟨y, hy, hy_eq⟩
        induction y using Sym2.ind with
        | _ a b =>
          have h1 : s(e a, e b) = s(u, v) := hy_eq
          have h2 : s(e a, e b) ∈ H.edgeSet := e.map_rel_iff.mpr hy
          exact h1 ▸ h2
  rw [heq, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

private lemma extensions_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) (size : ℕ) :
    (∃ family : Fin size → SimpleGraph (Fin n),
      Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
      ∀ index, (family index).edgeSet.ncard = G.edgeSet.ncard + 1 ∧ Sub G (family index)) ↔
    (∃ family : Fin size → SimpleGraph (Fin n),
      Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
      ∀ index, (family index).edgeSet.ncard = H.edgeSet.ncard + 1 ∧ Sub H (family index)) := by
  have hc := edgeSet_ncard_iso e
  constructor
  · rintro ⟨fam, hpw, hall⟩
    refine ⟨fam, hpw, fun i => ?_⟩
    obtain ⟨h1, h2⟩ := hall i
    exact ⟨h1.trans (by rw [hc]), (subIso e (SimpleGraph.Iso.refl)).mp h2⟩
  · rintro ⟨fam, hpw, hall⟩
    refine ⟨fam, hpw, fun i => ?_⟩
    obtain ⟨h1, h2⟩ := hall i
    exact ⟨h1.trans (by rw [hc]), (subIso e.symm (SimpleGraph.Iso.refl)).mp h2⟩

private lemma exists_perm_extending {n k : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin k, σ ⟨i.val, by
      have := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_fin] at this
      omega⟩ = f i := by
  classical
  have hkn : k ≤ n := by
    have := Fintype.card_le_of_injective f hf
    simpa using this
  let s : Finset (Fin n) := Finset.univ.image (fun i : Fin k => (⟨i.val, by omega⟩ : Fin n))
  let t : Finset (Fin n) := Finset.univ.image f
  have hcard_s : s.card = k := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
  have hcard_t : t.card = k := by
    rw [Finset.card_image_of_injective _ hf]; simp
  let e_st : {x // x ∈ s} ≃ {y // y ∈ t} :=
    { toFun := fun x =>
        ⟨f ⟨x.1.val, by
          have hx := x.2
          rw [Finset.mem_image] at hx
          rcases hx with ⟨i, _, hi⟩
          have : x.1.val = i.val := congrArg Fin.val hi.symm
          omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      invFun := fun y =>
        ⟨⟨(Classical.choose (Finset.mem_image.mp y.2)).val, by omega⟩,
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      left_inv := fun x => by
        apply Subtype.ext; apply Fin.ext
        have hx := x.2
        rw [Finset.mem_image] at hx
        rcases hx with ⟨i, _, hi⟩
        have hspec := (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem f (Finset.mem_univ
            (⟨x.1.val, by have : x.1.val = i.val := congrArg Fin.val hi.symm; omega⟩ : Fin k))))).2
        simpa using congrArg Fin.val (hf hspec)
      right_inv := fun y => by
        apply Subtype.ext
        exact (Classical.choose_spec (Finset.mem_image.mp y.2)).2 }
  have hcard_compl : Fintype.card {x : Fin n // x ∉ s} = Fintype.card {y : Fin n // y ∉ t} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_coe, hcard_s, hcard_t]
  let e_c : {x : Fin n // x ∉ s} ≃ {y : Fin n // y ∉ t} := Fintype.equivOfCardEq hcard_compl
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun x => if hx : x ∈ s then (e_st ⟨x, hx⟩).1 else (e_c ⟨x, hx⟩).1
      invFun := fun y => if hy : y ∈ t then (e_st.symm ⟨y, hy⟩).1 else (e_c.symm ⟨y, hy⟩).1
      left_inv := fun x => by
        dsimp only
        by_cases hx : x ∈ s
        · rw [dif_pos hx, dif_pos (e_st ⟨x, hx⟩).2]
          exact congrArg Subtype.val (e_st.symm_apply_apply ⟨x, hx⟩)
        · rw [dif_neg hx, dif_neg (e_c ⟨x, hx⟩).2]
          exact congrArg Subtype.val (e_c.symm_apply_apply ⟨x, hx⟩)
      right_inv := fun y => by
        dsimp only
        by_cases hy : y ∈ t
        · rw [dif_pos hy, dif_pos (e_st.symm ⟨y, hy⟩).2]
          exact congrArg Subtype.val (e_st.apply_symm_apply ⟨y, hy⟩)
        · rw [dif_neg hy, dif_neg (e_c.symm ⟨y, hy⟩).2]
          exact congrArg Subtype.val (e_c.apply_symm_apply ⟨y, hy⟩) }
  refine ⟨σ, fun i => ?_⟩
  have hmem : (⟨i.val, by omega⟩ : Fin n) ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  change (if hx : (⟨i.val, by omega⟩ : Fin n) ∈ s then (e_st ⟨_, hx⟩).1 else _) = f i
  rw [dif_pos hmem]
  rfl

private def invTuple {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℕ × ℕ × ℕ × ℕ × Bool × Bool :=
  let deg := fun v : Fin n => (Finset.univ.filter (G.Adj v)).card
  (
    (Finset.univ.filter (fun v => deg v = 1)).card,
    (Finset.univ.filter (fun v => deg v = 2)).card,
    (Finset.univ.filter (fun v => deg v = 3)).card,
    (Finset.univ.filter (fun v => deg v = 4)).card,
    decide (∃ a b c : Fin n, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c),
    decide (∃ a b : Fin n, G.Adj a b ∧ deg a = 2 ∧ deg b = 2)
  )

private lemma invTuple_iso {n : ℕ} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) :
    invTuple G = invTuple H := by
  have hdeg : ∀ v : Fin n,
      (Finset.univ.filter (G.Adj v)).card = (Finset.univ.filter (H.Adj (e v))).card := by
    intro v
    refine Finset.card_nbij (fun w => e w) ?_ ?_ ?_
    · intro w hw; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact e.map_rel_iff.mpr hw
    · intro w1 _ w2 _ h; exact e.injective h
    · intro w hw; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨e.symm w, by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact e.map_rel_iff.mp (by simpa using hw), by simp⟩
  have hcnt : ∀ d : ℕ,
      (Finset.univ.filter (fun v => (Finset.univ.filter (G.Adj v)).card = d)).card =
      (Finset.univ.filter (fun v => (Finset.univ.filter (H.Adj v)).card = d)).card := by
    intro d
    refine Finset.card_nbij (fun v => e v) ?_ ?_ ?_
    · intro v hv; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [← hdeg v]; exact hv
    · intro v1 _ v2 _ h; exact e.injective h
    · intro v hv; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨e.symm v, by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hdeg]; simpa using hv, by simp⟩
  have htri : (∃ a b c : Fin n, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) ↔
      (∃ a b c : Fin n, H.Adj a b ∧ H.Adj b c ∧ H.Adj a c) := by
    constructor
    · rintro ⟨a, b, c, h1, h2, h3⟩
      exact ⟨e a, e b, e c, e.map_rel_iff.mpr h1, e.map_rel_iff.mpr h2, e.map_rel_iff.mpr h3⟩
    · rintro ⟨a, b, c, h1, h2, h3⟩
      exact ⟨e.symm a, e.symm b, e.symm c, e.map_rel_iff.mp (by simpa using h1),
        e.map_rel_iff.mp (by simpa using h2), e.map_rel_iff.mp (by simpa using h3)⟩
  have hadj2 : (∃ a b : Fin n, G.Adj a b ∧
        (Finset.univ.filter (G.Adj a)).card = 2 ∧ (Finset.univ.filter (G.Adj b)).card = 2) ↔
      (∃ a b : Fin n, H.Adj a b ∧
        (Finset.univ.filter (H.Adj a)).card = 2 ∧ (Finset.univ.filter (H.Adj b)).card = 2) := by
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      exact ⟨e a, e b, e.map_rel_iff.mpr hab, by rw [← hdeg a]; exact ha, by rw [← hdeg b]; exact hb⟩
    · rintro ⟨a, b, hab, ha, hb⟩
      exact ⟨e.symm a, e.symm b, e.map_rel_iff.mp (by simpa using hab),
        by rw [hdeg]; simpa using ha, by rw [hdeg]; simpa using hb⟩
  unfold invTuple
  simp only [hcnt 1, hcnt 2, hcnt 3, hcnt 4, decide_eq_decide.mpr htri, decide_eq_decide.mpr hadj2]

-- Lift a graph from Fin m to Fin n (m <= n) by adding isolated vertices
private def liftG {m n : ℕ} (hmn : m ≤ n) (G : SimpleGraph (Fin m)) : SimpleGraph (Fin n) where
  Adj x y := ∃ (hx : x.val < m) (hy : y.val < m), G.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩
  symm := ⟨fun _ _ ⟨hx, hy, h⟩ => ⟨hy, hx, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hx, _, h⟩ => G.loopless.irrefl ⟨_, hx⟩ h⟩

private instance instDecidableRelLiftG {m n : ℕ} (hmn : m ≤ n) (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] : DecidableRel (liftG hmn G).Adj :=
  fun x y =>
    if hx : x.val < m then
      if hy : y.val < m then
        if h : G.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ then isTrue ⟨hx, hy, h⟩
        else isFalse (fun ⟨_, _, h'⟩ => h h')
      else isFalse (fun ⟨_, hy', _⟩ => hy hy')
    else isFalse (fun ⟨hx', _, _⟩ => hx hx')

private lemma liftG_edgeSet_ncard {m n : ℕ} (hmn : m ≤ n) (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] :
    (liftG hmn G).edgeSet.ncard = G.edgeFinset.card := by
  let emb : Fin m → Fin n := fun i => ⟨i.val, by omega⟩
  have hemb : Function.Injective emb := fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
  have heq : (liftG hmn G).edgeSet = G.edgeSet.image (Sym2.map emb) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · rintro ⟨hx, hy, h⟩
        exact ⟨s(⟨x.val, hx⟩, ⟨y.val, hy⟩), h, rfl⟩
      · rintro ⟨e', he', heq'⟩
        induction e' using Sym2.ind with
        | _ a b =>
          have h1 : s(emb a, emb b) = s(x, y) := heq'
          rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨a.isLt, b.isLt, he'⟩
          · exact ⟨b.isLt, a.isLt, he'.symm⟩
  rw [heq, Set.ncard_image_of_injective _ (Sym2.map.injective hemb),
    ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]

private lemma liftG_sub {m n : ℕ} (hmn : m ≤ n) {G H : SimpleGraph (Fin m)} (h : G ≤ H) :
    Sub (liftG hmn G) (liftG hmn H) :=
  ⟨{ toFun := id, map_rel' := fun ⟨hx, hy, hadj⟩ => ⟨hx, hy, h hadj⟩ }, Function.injective_id⟩

private lemma liftG_invTuple {m n : ℕ} (hmn : m ≤ n) (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] :
    invTuple (liftG hmn G) = invTuple G := by
  let emb : Fin m → Fin n := fun i => ⟨i.val, by omega⟩
  have hemb : Function.Injective emb := fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
  have hdeg_in : ∀ i : Fin m,
      (Finset.univ.filter ((liftG hmn G).Adj (emb i))).card =
        (Finset.univ.filter (G.Adj i)).card := by
    intro i
    symm
    refine Finset.card_nbij emb ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨i.isLt, j.isLt, hj⟩
    · intro a _ b _ h; exact hemb h
    · intro y hy; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rcases hy with ⟨_, hy_lt, hadj⟩
      exact ⟨⟨y.val, hy_lt⟩, by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact hadj, rfl⟩
  have hdeg_out : ∀ x : Fin n, ¬ x.val < m →
      (Finset.univ.filter ((liftG hmn G).Adj x)).card = 0 := by
    intro x hx
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ ⟨hx', _, _⟩; exact hx hx'
  have hcnt : ∀ d : ℕ, 1 ≤ d →
      (Finset.univ.filter (fun v => (Finset.univ.filter ((liftG hmn G).Adj v)).card = d)).card =
      (Finset.univ.filter (fun v => (Finset.univ.filter (G.Adj v)).card = d)).card := by
    intro d hd
    symm
    refine Finset.card_nbij emb ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [hdeg_in i]; exact hi
    · intro a _ b _ h; exact hemb h
    · intro x hx; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hx_lt : x.val < m := by
        by_contra hnot
        have := hdeg_out x hnot; omega
      exact ⟨⟨x.val, hx_lt⟩, by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have := hdeg_in ⟨x.val, hx_lt⟩
        change (Finset.univ.filter ((liftG hmn G).Adj x)).card = _ at this
        omega, rfl⟩
  have htri : (∃ a b c : Fin n, (liftG hmn G).Adj a b ∧ (liftG hmn G).Adj b c ∧ (liftG hmn G).Adj a c) ↔
      (∃ a b c : Fin m, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) := by
    constructor
    · rintro ⟨a, b, c, ⟨ha, hb, h1⟩, ⟨_, hc, h2⟩, ⟨_, _, h3⟩⟩
      exact ⟨⟨a.val, ha⟩, ⟨b.val, hb⟩, ⟨c.val, hc⟩, h1, h2, h3⟩
    · rintro ⟨a, b, c, h1, h2, h3⟩
      exact ⟨emb a, emb b, emb c, ⟨a.isLt, b.isLt, h1⟩, ⟨b.isLt, c.isLt, h2⟩, ⟨a.isLt, c.isLt, h3⟩⟩
  have hadj2 : (∃ a b : Fin n, (liftG hmn G).Adj a b ∧
        (Finset.univ.filter ((liftG hmn G).Adj a)).card = 2 ∧
        (Finset.univ.filter ((liftG hmn G).Adj b)).card = 2) ↔
      (∃ a b : Fin m, G.Adj a b ∧
        (Finset.univ.filter (G.Adj a)).card = 2 ∧
        (Finset.univ.filter (G.Adj b)).card = 2) := by
    constructor
    · rintro ⟨a, b, ⟨ha, hb, hab⟩, hda, hdb⟩
      refine ⟨⟨a.val, ha⟩, ⟨b.val, hb⟩, hab, ?_, ?_⟩
      · rw [← hdeg_in ⟨a.val, ha⟩]; exact hda
      · rw [← hdeg_in ⟨b.val, hb⟩]; exact hdb
    · rintro ⟨a, b, hab, hda, hdb⟩
      refine ⟨emb a, emb b, ⟨a.isLt, b.isLt, hab⟩, ?_, ?_⟩
      · rw [hdeg_in a]; exact hda
      · rw [hdeg_in b]; exact hdb
  unfold invTuple
  simp only [hcnt 1 (by omega), hcnt 2 (by omega), hcnt 3 (by omega), hcnt 4 (by omega),
    decide_eq_decide.mpr htri, decide_eq_decide.mpr hadj2]

-- Concrete small graphs on Fin 5 and Fin 6
private def gFrom {m : ℕ} (es : List (Fin m × Fin m)) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ es.any (fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u))
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
    rcases h with ⟨p, hp, h1 | h2⟩
    · exact ⟨p, hp, Or.inr h1⟩
    · exact ⟨p, hp, Or.inl h2⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

private instance instDecidableRelGFrom {m : ℕ} (es : List (Fin m × Fin m)) :
    DecidableRel (gFrom es).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ _))

-- Base graphs on Fin 5
private abbrev bK2 : SimpleGraph (Fin 5) := gFrom [(0, 1)]
private abbrev bP3 : SimpleGraph (Fin 5) := gFrom [(0, 1), (1, 2)]
private abbrev b2K2 : SimpleGraph (Fin 5) := gFrom [(0, 1), (2, 3)]
private abbrev bK3 : SimpleGraph (Fin 5) := gFrom [(0, 1), (1, 2), (0, 2)]
private abbrev bK13 : SimpleGraph (Fin 5) := gFrom [(0, 1), (1, 2), (1, 3)]
private abbrev bP4 : SimpleGraph (Fin 5) := gFrom [(0, 1), (1, 2), (2, 3)]
private abbrev bP3K2 : SimpleGraph (Fin 5) := gFrom [(0, 1), (1, 2), (3, 4)]

-- Extensions on Fin 5
private abbrev eK14_5 : SimpleGraph (Fin 5) := gFrom [(0, 1), (1, 2), (1, 3), (1, 4)]
private abbrev ePaw_5 : SimpleGraph (Fin 5) := gFrom [(0, 1), (1, 2), (1, 3), (0, 2)]
private abbrev eFork_5 : SimpleGraph (Fin 5) := gFrom [(0, 1), (1, 2), (1, 3), (0, 4)]
private abbrev eK3K2_5 : SimpleGraph (Fin 5) := gFrom [(0, 1), (1, 2), (0, 2), (3, 4)]
private abbrev eC4_5 : SimpleGraph (Fin 5) := gFrom [(0, 1), (1, 2), (2, 3), (0, 3)]
private abbrev ePawP4_5 : SimpleGraph (Fin 5) := gFrom [(0, 1), (1, 2), (2, 3), (0, 2)]
private abbrev eP5_5 : SimpleGraph (Fin 5) := gFrom [(0, 1), (1, 2), (2, 3), (3, 4)]
private abbrev eForkP4_5 : SimpleGraph (Fin 5) := gFrom [(0, 1), (1, 2), (2, 3), (1, 4)]

-- Base and extensions on Fin 6
private abbrev b3K2_6 : SimpleGraph (Fin 6) := gFrom [(0, 1), (2, 3), (4, 5)]
private abbrev bP3K2_6 : SimpleGraph (Fin 6) := gFrom [(0, 1), (1, 2), (3, 4)]
private abbrev eK3K2_6 : SimpleGraph (Fin 6) := gFrom [(0, 1), (1, 2), (3, 4), (0, 2)]
private abbrev eP5_6 : SimpleGraph (Fin 6) := gFrom [(0, 1), (1, 2), (3, 4), (0, 3)]
private abbrev eFork_6 : SimpleGraph (Fin 6) := gFrom [(0, 1), (1, 2), (3, 4), (1, 3)]
private abbrev eK13K2_6 : SimpleGraph (Fin 6) := gFrom [(0, 1), (1, 2), (3, 4), (1, 5)]
private abbrev eP4K2_6 : SimpleGraph (Fin 6) := gFrom [(0, 1), (1, 2), (3, 4), (0, 5)]
private abbrev eP3P3_6 : SimpleGraph (Fin 6) := gFrom [(0, 1), (1, 2), (3, 4), (3, 5)]

private lemma liftG_extensions_of_lists {m n k : ℕ} (hmn : m ≤ n)
    (base : List (Fin m × Fin m))
    (fam : Fin k → List (Fin m × Fin m))
    (hcard : ∀ i, (gFrom (fam i)).edgeFinset.card = (gFrom base).edgeFinset.card + 1)
    (hle : ∀ i, gFrom base ≤ gFrom (fam i))
    (hinv : ∀ i j : Fin k, i ≠ j → invTuple (gFrom (fam i)) ≠ invTuple (gFrom (fam j))) :
    ∃ family : Fin k → SimpleGraph (Fin n),
      Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
      ∀ i, (family i).edgeSet.ncard = (liftG hmn (gFrom base)).edgeSet.ncard + 1 ∧
        Sub (liftG hmn (gFrom base)) (family i) := by
  refine ⟨fun i => liftG hmn (gFrom (fam i)), ?_, ?_⟩
  · intro i j hij hsub
    have hc : (liftG hmn (gFrom (fam i))).edgeSet.ncard = (liftG hmn (gFrom (fam j))).edgeSet.ncard := by
      rw [liftG_edgeSet_ncard, liftG_edgeSet_ncard, hcard i, hcard j]
    obtain ⟨e⟩ := iso_of_sub_eq_ncard hsub hc
    have heq := invTuple_iso e
    rw [liftG_invTuple, liftG_invTuple] at heq
    exact hinv i j hij heq
  · intro i
    exact ⟨by rw [liftG_edgeSet_ncard, liftG_edgeSet_ncard, hcard i], liftG_sub hmn (hle i)⟩

private lemma ext_P3_4 {n : ℕ} (hn : 5 ≤ n) :
    ∃ family : Fin 4 → SimpleGraph (Fin n),
      Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
      ∀ i, (family i).edgeSet.ncard = (liftG hn bP3).edgeSet.ncard + 1 ∧
        Sub (liftG hn bP3) (family i) :=
  liftG_extensions_of_lists hn [(0, 1), (1, 2)]
    ![[(0, 1), (1, 2), (0, 2)], [(0, 1), (1, 2), (1, 3)],
      [(0, 1), (1, 2), (2, 3)], [(0, 1), (1, 2), (3, 4)]]
    (by decide) (by intro i u v; revert i u v; decide) (by decide)

private lemma ext_K13_3 {n : ℕ} (hn : 5 ≤ n) :
    ∃ family : Fin 3 → SimpleGraph (Fin n),
      Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
      ∀ i, (family i).edgeSet.ncard = (liftG hn bK13).edgeSet.ncard + 1 ∧
        Sub (liftG hn bK13) (family i) :=
  liftG_extensions_of_lists hn [(0, 1), (1, 2), (1, 3)]
    ![[(0, 1), (1, 2), (1, 3), (1, 4)], [(0, 1), (1, 2), (1, 3), (0, 2)],
      [(0, 1), (1, 2), (1, 3), (0, 4)]]
    (by decide) (by intro i u v; revert i u v; decide) (by decide)

private lemma ext_P4_4 {n : ℕ} (hn : 5 ≤ n) :
    ∃ family : Fin 4 → SimpleGraph (Fin n),
      Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
      ∀ i, (family i).edgeSet.ncard = (liftG hn bP4).edgeSet.ncard + 1 ∧
        Sub (liftG hn bP4) (family i) :=
  liftG_extensions_of_lists hn [(0, 1), (1, 2), (2, 3)]
    ![[(0, 1), (1, 2), (2, 3), (0, 3)], [(0, 1), (1, 2), (2, 3), (0, 2)],
      [(0, 1), (1, 2), (2, 3), (3, 4)], [(0, 1), (1, 2), (2, 3), (1, 4)]]
    (by decide) (by intro i u v; revert i u v; decide) (by decide)

private lemma ext_P3K2_6 {n : ℕ} (hn6 : 6 ≤ n) :
    ∃ family : Fin 6 → SimpleGraph (Fin n),
      Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
      ∀ i, (family i).edgeSet.ncard = (liftG hn6 bP3K2_6).edgeSet.ncard + 1 ∧
        Sub (liftG hn6 bP3K2_6) (family i) :=
  liftG_extensions_of_lists hn6 [(0, 1), (1, 2), (3, 4)]
    ![[(0, 1), (1, 2), (3, 4), (0, 2)], [(0, 1), (1, 2), (3, 4), (0, 3)],
      [(0, 1), (1, 2), (3, 4), (1, 3)], [(0, 1), (1, 2), (3, 4), (1, 5)],
      [(0, 1), (1, 2), (3, 4), (0, 5)], [(0, 1), (1, 2), (3, 4), (3, 5)]]
    (by decide) (by intro i u v; revert i u v; decide) (by decide)

private lemma gFrom_adj_mem {m : ℕ} (es : List (Fin m × Fin m)) {u v : Fin m}
    (h : (gFrom es).Adj u v) :
    ∃ p ∈ es, (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u) := by
  have h2 := h.2
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
  exact h2

private lemma iso_liftG_of_emb {r m n : ℕ} (hrm : r ≤ m) (hmn : m ≤ n)
    (base : SimpleGraph (Fin m)) [DecidableRel base.Adj]
    (G : SimpleGraph (Fin n))
    (hcard : base.edgeFinset.card = G.edgeSet.ncard)
    (v : Fin r → Fin n) (hv : Function.Injective v)
    (hadj : ∀ a b : Fin m, base.Adj a b →
      ∃ (ha : a.val < r) (hb : b.val < r), G.Adj (v ⟨a.val, ha⟩) (v ⟨b.val, hb⟩)) :
    Nonempty (liftG hmn base ≃g G) := by
  obtain ⟨σ, hσ⟩ := exists_perm_extending v hv
  have hsub : Sub (liftG hmn base) G := by
    refine ⟨{ toFun := σ, map_rel' := ?_ }, σ.injective⟩
    rintro x y ⟨hx, hy, h⟩
    obtain ⟨ha, hb, hab⟩ := hadj ⟨x.val, hx⟩ ⟨y.val, hy⟩ h
    have hx' : σ x = v ⟨x.val, ha⟩ := hσ ⟨x.val, ha⟩
    have hy' : σ y = v ⟨y.val, hb⟩ := hσ ⟨y.val, hb⟩
    rw [hx', hy']
    exact hab
  exact iso_of_sub_eq_ncard hsub (by rw [liftG_edgeSet_ncard, hcard])

private lemma liftG_bP3K2_iso {n : ℕ} (hn5 : 5 ≤ n) (hn6 : 6 ≤ n) :
    Nonempty (liftG hn5 bP3K2 ≃g liftG hn6 bP3K2_6) := by
  refine ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := ?_ }⟩
  intro x y
  change (liftG hn6 bP3K2_6).Adj x y ↔ (liftG hn5 bP3K2).Adj x y
  constructor
  · rintro ⟨hx, hy, h⟩
    have hlt : x.val < 5 ∧ y.val < 5 := by
      rcases gFrom_adj_mem _ h with ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
        rcases hp with rfl | rfl | rfl <;>
        (have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega)
    refine ⟨hlt.1, hlt.2, ?_⟩
    have hiff : ∀ a b : Fin 5, bP3K2_6.Adj ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ → bP3K2.Adj a b := by decide
    exact hiff ⟨x.val, hlt.1⟩ ⟨y.val, hlt.2⟩ h
  · rintro ⟨hx, hy, h⟩
    refine ⟨by omega, by omega, ?_⟩
    have hiff : ∀ a b : Fin 5, bP3K2.Adj a b → bP3K2_6.Adj ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ := by decide
    exact hiff ⟨x.val, hx⟩ ⟨y.val, hy⟩ h

-- Helper to show a list-defined Fin r -> Fin n map is injective
private lemma inj_vec2 {α : Type*} {a b : α} (hab : a ≠ b) :
    Function.Injective ![a, b] := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all

private lemma inj_vec3 {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all

private lemma inj_vec4 {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective ![a, b, c, d] := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all

private lemma inj_vec5 {α : Type*} {a b c d e : α}
    (h01 : a ≠ b) (h02 : a ≠ c) (h03 : a ≠ d) (h04 : a ≠ e)
    (h12 : b ≠ c) (h13 : b ≠ d) (h14 : b ≠ e)
    (h23 : c ≠ d) (h24 : c ≠ e) (h34 : d ≠ e) :
    Function.Injective ![a, b, c, d, e] := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all

private lemma inj_vec6 {α : Type*} {a b c d e f : α}
    (h01 : a ≠ b) (h02 : a ≠ c) (h03 : a ≠ d) (h04 : a ≠ e) (h05 : a ≠ f)
    (h12 : b ≠ c) (h13 : b ≠ d) (h14 : b ≠ e) (h15 : b ≠ f)
    (h23 : c ≠ d) (h24 : c ≠ e) (h25 : c ≠ f)
    (h34 : d ≠ e) (h35 : d ≠ f) (h45 : e ≠ f) :
    Function.Injective ![a, b, c, d, e, f] := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all

-- Convenience constructors for isomorphisms to our canonical base/extension graphs
private lemma iso_bK2 {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hc : G.edgeSet.ncard = 1) {a b : Fin n} (hab : G.Adj a b) :
    Nonempty (liftG hn bK2 ≃g G) := by
  refine iso_liftG_of_emb (by omega) hn bK2 G (by rw [hc]; decide) ![a, b]
    (inj_vec2 hab.ne) ?_
  intro u v huv
  rcases gFrom_adj_mem _ huv with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;> rcases hp with rfl
  · exact ⟨by decide, by decide, by simpa using hab⟩
  · exact ⟨by decide, by decide, by simpa using hab.symm⟩

private lemma iso_bP3 {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hc : G.edgeSet.ncard = 2) {a b c : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c) :
    Nonempty (liftG hn bP3 ≃g G) := by
  refine iso_liftG_of_emb (by omega) hn bP3 G (by rw [hc]; decide) ![a, b, c]
    (inj_vec3 hab.ne hac hbc.ne) ?_
  intro u v huv
  rcases gFrom_adj_mem _ huv with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl
  · exact ⟨by decide, by decide, by simpa using hab⟩
  · exact ⟨by decide, by decide, by simpa using hbc⟩
  · exact ⟨by decide, by decide, by simpa using hab.symm⟩
  · exact ⟨by decide, by decide, by simpa using hbc.symm⟩

private lemma iso_b2K2 {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hc : G.edgeSet.ncard = 2) {a b c d : Fin n}
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Nonempty (liftG hn b2K2 ≃g G) := by
  refine iso_liftG_of_emb (by omega) hn b2K2 G (by rw [hc]; decide) ![a, b, c, d]
    (inj_vec4 hab.ne hac had hbc hbd hcd.ne) ?_
  intro u v huv
  rcases gFrom_adj_mem _ huv with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl
  · exact ⟨by decide, by decide, by simpa using hab⟩
  · exact ⟨by decide, by decide, by simpa using hcd⟩
  · exact ⟨by decide, by decide, by simpa using hab.symm⟩
  · exact ⟨by decide, by decide, by simpa using hcd.symm⟩

private lemma iso_bK3 {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hc : G.edgeSet.ncard = 3) {a b c : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    Nonempty (liftG hn bK3 ≃g G) := by
  refine iso_liftG_of_emb (by omega) hn bK3 G (by rw [hc]; decide) ![a, b, c]
    (inj_vec3 hab.ne hac.ne hbc.ne) ?_
  intro u v huv
  rcases gFrom_adj_mem _ huv with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl
  · exact ⟨by decide, by decide, by simpa using hab⟩
  · exact ⟨by decide, by decide, by simpa using hbc⟩
  · exact ⟨by decide, by decide, by simpa using hac⟩
  · exact ⟨by decide, by decide, by simpa using hab.symm⟩
  · exact ⟨by decide, by decide, by simpa using hbc.symm⟩
  · exact ⟨by decide, by decide, by simpa using hac.symm⟩

private lemma iso_bK13 {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hc : G.edgeSet.ncard = 3) {a b c d : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hbd : G.Adj b d)
    (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) :
    Nonempty (liftG hn bK13 ≃g G) := by
  refine iso_liftG_of_emb (by omega) hn bK13 G (by rw [hc]; decide) ![a, b, c, d]
    (inj_vec4 hab.ne hac had hbc.ne hbd.ne hcd) ?_
  intro u v huv
  rcases gFrom_adj_mem _ huv with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl
  · exact ⟨by decide, by decide, by simpa using hab⟩
  · exact ⟨by decide, by decide, by simpa using hbc⟩
  · exact ⟨by decide, by decide, by simpa using hbd⟩
  · exact ⟨by decide, by decide, by simpa using hab.symm⟩
  · exact ⟨by decide, by decide, by simpa using hbc.symm⟩
  · exact ⟨by decide, by decide, by simpa using hbd.symm⟩

private lemma iso_bP4 {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hc : G.edgeSet.ncard = 3) {a b c d : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    Nonempty (liftG hn bP4 ≃g G) := by
  refine iso_liftG_of_emb (by omega) hn bP4 G (by rw [hc]; decide) ![a, b, c, d]
    (inj_vec4 hab.ne hac had hbc.ne hbd hcd.ne) ?_
  intro u v huv
  rcases gFrom_adj_mem _ huv with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl
  · exact ⟨by decide, by decide, by simpa using hab⟩
  · exact ⟨by decide, by decide, by simpa using hbc⟩
  · exact ⟨by decide, by decide, by simpa using hcd⟩
  · exact ⟨by decide, by decide, by simpa using hab.symm⟩
  · exact ⟨by decide, by decide, by simpa using hbc.symm⟩
  · exact ⟨by decide, by decide, by simpa using hcd.symm⟩

private lemma iso_bP3K2 {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hc : G.edgeSet.ncard = 3) {a b c d e : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hde : G.Adj d e)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) :
    Nonempty (liftG hn bP3K2 ≃g G) := by
  refine iso_liftG_of_emb (by omega) hn bP3K2 G (by rw [hc]; decide) ![a, b, c, d, e]
    (inj_vec5 hab.ne hac had hae hbc.ne hbd hbe hcd hce hde.ne) ?_
  intro u v huv
  rcases gFrom_adj_mem _ huv with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl
  · exact ⟨by decide, by decide, by simpa using hab⟩
  · exact ⟨by decide, by decide, by simpa using hbc⟩
  · exact ⟨by decide, by decide, by simpa using hde⟩
  · exact ⟨by decide, by decide, by simpa using hab.symm⟩
  · exact ⟨by decide, by decide, by simpa using hbc.symm⟩
  · exact ⟨by decide, by decide, by simpa using hde.symm⟩

private lemma iso_b3K2_6 {n : ℕ} (hn6 : 6 ≤ n) {G : SimpleGraph (Fin n)}
    (hc : G.edgeSet.ncard = 3) {a b c d e f : Fin n}
    (hab : G.Adj a b) (hcd : G.Adj c d) (hef : G.Adj e f)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) :
    Nonempty (liftG hn6 b3K2_6 ≃g G) := by
  refine iso_liftG_of_emb (by omega) hn6 b3K2_6 G (by rw [hc]; decide) ![a, b, c, d, e, f]
    (inj_vec6 hab.ne hac had hae haf hbc hbd hbe hbf hcd.ne hce hcf hde hdf hef.ne) ?_
  intro u v huv
  rcases gFrom_adj_mem _ huv with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl
  · exact ⟨by decide, by decide, by simpa using hab⟩
  · exact ⟨by decide, by decide, by simpa using hcd⟩
  · exact ⟨by decide, by decide, by simpa using hef⟩
  · exact ⟨by decide, by decide, by simpa using hab.symm⟩
  · exact ⟨by decide, by decide, by simpa using hcd.symm⟩
  · exact ⟨by decide, by decide, by simpa using hef.symm⟩

-- 4-edge template isomorphism constructors (for extension upper bounds)
private lemma iso_ePaw_5 {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hc : G.edgeSet.ncard = 4) {a b c d : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hbd : G.Adj b d) (hac : G.Adj a c)
    (had : a ≠ d) (hcd : c ≠ d) :
    Nonempty (liftG hn ePaw_5 ≃g G) := by
  refine iso_liftG_of_emb (by omega) hn ePaw_5 G (by rw [hc]; decide) ![a, b, c, d]
    (inj_vec4 hab.ne hac.ne had hbc.ne hbd.ne hcd) ?_
  intro u v huv
  rcases gFrom_adj_mem _ huv with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, by simpa using hab⟩
  · exact ⟨by decide, by decide, by simpa using hbc⟩
  · exact ⟨by decide, by decide, by simpa using hbd⟩
  · exact ⟨by decide, by decide, by simpa using hac⟩
  · exact ⟨by decide, by decide, by simpa using hab.symm⟩
  · exact ⟨by decide, by decide, by simpa using hbc.symm⟩
  · exact ⟨by decide, by decide, by simpa using hbd.symm⟩
  · exact ⟨by decide, by decide, by simpa using hac.symm⟩

private lemma iso_eK3K2_5 {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hc : G.edgeSet.ncard = 4) {a b c d e : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) (hde : G.Adj d e)
    (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) :
    Nonempty (liftG hn eK3K2_5 ≃g G) := by
  refine iso_liftG_of_emb (by omega) hn eK3K2_5 G (by rw [hc]; decide) ![a, b, c, d, e]
    (inj_vec5 hab.ne hac.ne had hae hbc.ne hbd hbe hcd hce hde.ne) ?_
  intro u v huv
  rcases gFrom_adj_mem _ huv with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, by simpa using hab⟩
  · exact ⟨by decide, by decide, by simpa using hbc⟩
  · exact ⟨by decide, by decide, by simpa using hac⟩
  · exact ⟨by decide, by decide, by simpa using hde⟩
  · exact ⟨by decide, by decide, by simpa using hab.symm⟩
  · exact ⟨by decide, by decide, by simpa using hbc.symm⟩
  · exact ⟨by decide, by decide, by simpa using hac.symm⟩
  · exact ⟨by decide, by decide, by simpa using hde.symm⟩

private lemma iso_eC4_5 {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hc : G.edgeSet.ncard = 4) {a b c d : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (had : G.Adj a d)
    (hac : a ≠ c) (hbd : b ≠ d) :
    Nonempty (liftG hn eC4_5 ≃g G) := by
  refine iso_liftG_of_emb (by omega) hn eC4_5 G (by rw [hc]; decide) ![a, b, c, d]
    (inj_vec4 hab.ne hac had.ne hbc.ne hbd hcd.ne) ?_
  intro u v huv
  rcases gFrom_adj_mem _ huv with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, by simpa using hab⟩
  · exact ⟨by decide, by decide, by simpa using hbc⟩
  · exact ⟨by decide, by decide, by simpa using hcd⟩
  · exact ⟨by decide, by decide, by simpa using had⟩
  · exact ⟨by decide, by decide, by simpa using hab.symm⟩
  · exact ⟨by decide, by decide, by simpa using hbc.symm⟩
  · exact ⟨by decide, by decide, by simpa using hcd.symm⟩
  · exact ⟨by decide, by decide, by simpa using had.symm⟩

private lemma iso_eP5_5 {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hc : G.edgeSet.ncard = 4) {a b c d e : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) :
    Nonempty (liftG hn eP5_5 ≃g G) := by
  refine iso_liftG_of_emb (by omega) hn eP5_5 G (by rw [hc]; decide) ![a, b, c, d, e]
    (inj_vec5 hab.ne hac had hae hbc.ne hbd hbe hcd.ne hce hde.ne) ?_
  intro u v huv
  rcases gFrom_adj_mem _ huv with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, by simpa using hab⟩
  · exact ⟨by decide, by decide, by simpa using hbc⟩
  · exact ⟨by decide, by decide, by simpa using hcd⟩
  · exact ⟨by decide, by decide, by simpa using hde⟩
  · exact ⟨by decide, by decide, by simpa using hab.symm⟩
  · exact ⟨by decide, by decide, by simpa using hbc.symm⟩
  · exact ⟨by decide, by decide, by simpa using hcd.symm⟩
  · exact ⟨by decide, by decide, by simpa using hde.symm⟩

private lemma iso_eForkP4_5 {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hc : G.edgeSet.ncard = 4) {a b c d e : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hbe : G.Adj b e)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    Nonempty (liftG hn eForkP4_5 ≃g G) := by
  refine iso_liftG_of_emb (by omega) hn eForkP4_5 G (by rw [hc]; decide) ![a, b, c, d, e]
    (inj_vec5 hab.ne hac had hae hbc.ne hbd hbe.ne hcd.ne hce hde) ?_
  intro u v huv
  rcases gFrom_adj_mem _ huv with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, by simpa using hab⟩
  · exact ⟨by decide, by decide, by simpa using hbc⟩
  · exact ⟨by decide, by decide, by simpa using hcd⟩
  · exact ⟨by decide, by decide, by simpa using hbe⟩
  · exact ⟨by decide, by decide, by simpa using hab.symm⟩
  · exact ⟨by decide, by decide, by simpa using hbc.symm⟩
  · exact ⟨by decide, by decide, by simpa using hcd.symm⟩
  · exact ⟨by decide, by decide, by simpa using hbe.symm⟩

private lemma iso_eP4K2_6 {n : ℕ} (hn6 : 6 ≤ n) {G : SimpleGraph (Fin n)}
    (hc : G.edgeSet.ncard = 4) {a b c d e f : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (haf : G.Adj a f) (hde : G.Adj d e)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hdf : d ≠ f) (hef : e ≠ f) :
    Nonempty (liftG hn6 eP4K2_6 ≃g G) := by
  refine iso_liftG_of_emb (by omega) hn6 eP4K2_6 G (by rw [hc]; decide) ![a, b, c, d, e, f]
    (inj_vec6 hab.ne hac had hae haf.ne hbc.ne hbd hbe hbf hcd hce hcf hde.ne hdf hef) ?_
  intro u v huv
  rcases gFrom_adj_mem _ huv with ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, by simpa using hab⟩
  · exact ⟨by decide, by decide, by simpa using hbc⟩
  · exact ⟨by decide, by decide, by simpa using hde⟩
  · exact ⟨by decide, by decide, by simpa using haf⟩
  · exact ⟨by decide, by decide, by simpa using hab.symm⟩
  · exact ⟨by decide, by decide, by simpa using hbc.symm⟩
  · exact ⟨by decide, by decide, by simpa using hde.symm⟩
  · exact ⟨by decide, by decide, by simpa using haf.symm⟩

-- Pigeonhole upper bound on extensions
private lemma not_extensions_of_cover {n k : ℕ} (base : SimpleGraph (Fin n))
    (T : Fin k → SimpleGraph (Fin n))
    (hcover : ∀ H : SimpleGraph (Fin n),
      H.edgeSet.ncard = base.edgeSet.ncard + 1 → Sub base H →
      ∃ t : Fin k, Nonempty (T t ≃g H)) :
    ¬ ∃ family : Fin (k + 1) → SimpleGraph (Fin n),
        Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
        ∀ i, (family i).edgeSet.ncard = base.edgeSet.ncard + 1 ∧ Sub base (family i) := by
  rintro ⟨family, hpw, hall⟩
  choose f hf using fun i => hcover (family i) (hall i).1 (hall i).2
  have hlt : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  obtain ⟨ei⟩ := hf i
  obtain ⟨ej⟩ := hf j
  rw [hfeq] at ei
  have eij : family i ≃g family j := ei.symm.trans ej
  exact hpw hij ⟨eij.toHom, eij.injective⟩

-- Extract the single new edge when Sub base H and H.edgeSet.ncard = base.edgeSet.ncard + 1
private lemma exists_pullback_extra_edge {n : ℕ} {base H : SimpleGraph (Fin n)}
    (hcard : H.edgeSet.ncard = base.edgeSet.ncard + 1) (hsub : Sub base H) :
    ∃ (H' : SimpleGraph (Fin n)), Nonempty (H' ≃g H) ∧ base ≤ H' ∧
      H'.edgeSet.ncard = base.edgeSet.ncard + 1 ∧
      ∃ u v : Fin n, H'.Adj u v ∧ ¬ base.Adj u v := by
  classical
  obtain ⟨f, hf⟩ := hsub
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f hf.bijective_of_finite
  let H' : SimpleGraph (Fin n) :=
    { Adj := fun u v => H.Adj (e u) (e v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => H.loopless.irrefl _ h⟩ }
  have hiso : H' ≃g H := { toEquiv := e, map_rel_iff' := fun {_ _} => Iff.rfl }
  have hle : base ≤ H' := fun _ _ h => f.map_rel' h
  have hc' : H'.edgeSet.ncard = base.edgeSet.ncard + 1 := (edgeSet_ncard_iso hiso).trans hcard
  have hne : (H'.edgeSet \ base.edgeSet).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hemp
    have hle_c := Set.ncard_le_ncard hemp (Set.toFinite _)
    omega
  obtain ⟨x, hx⟩ := hne
  induction x using Sym2.ind with
  | _ u v =>
    exact ⟨H', ⟨hiso⟩, hle, hc', u, v, hx.1, hx.2⟩

private lemma liftG_adj_mk {m n : ℕ} (hmn : m ≤ n) (G : SimpleGraph (Fin m))
    (a b : Fin m) (h : G.Adj a b) :
    (liftG hmn G).Adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ :=
  ⟨a.isLt, b.isLt, h⟩

private lemma not_ext_2K2_4 {n : ℕ} (hn : 5 ≤ n) :
    ¬ ∃ family : Fin 4 → SimpleGraph (Fin n),
        Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
        ∀ i, (family i).edgeSet.ncard = (liftG hn b2K2).edgeSet.ncard + 1 ∧
          Sub (liftG hn b2K2) (family i) := by
  let T : Fin 3 → SimpleGraph (Fin n) :=
    ![liftG hn bP4, liftG hn bP3K2, if h6 : 6 ≤ n then liftG h6 b3K2_6 else liftG hn bP4]
  refine not_extensions_of_cover (liftG hn b2K2) T ?_
  intro H hcard hsub
  obtain ⟨H', ⟨hiso⟩, hle, hc', u, v, huv, hnot⟩ := exists_pullback_extra_edge hcard hsub
  have hc3 : H'.edgeSet.ncard = 3 := by
    rw [hc', liftG_edgeSet_ncard]; decide
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let v3 : Fin n := ⟨3, by omega⟩
  have h01 : H'.Adj v0 v1 := hle (liftG_adj_mk hn b2K2 0 1 (by decide))
  have h23 : H'.Adj v2 v3 := hle (liftG_adj_mk hn b2K2 2 3 (by decide))
  have hnot01 : ¬ (u = v0 ∧ v = v1) := fun ⟨h1, h2⟩ => hnot (h1 ▸ h2 ▸ liftG_adj_mk hn b2K2 0 1 (by decide))
  have hnot10 : ¬ (u = v1 ∧ v = v0) := fun ⟨h1, h2⟩ => hnot (h1 ▸ h2 ▸ liftG_adj_mk hn b2K2 1 0 (by decide))
  have hnot23 : ¬ (u = v2 ∧ v = v3) := fun ⟨h1, h2⟩ => hnot (h1 ▸ h2 ▸ liftG_adj_mk hn b2K2 2 3 (by decide))
  have hnot32 : ¬ (u = v3 ∧ v = v2) := fun ⟨h1, h2⟩ => hnot (h1 ▸ h2 ▸ liftG_adj_mk hn b2K2 3 2 (by decide))
  have hne_uv : u ≠ v := huv.ne
  have handle_one_in : ∀ (a b : Fin n), H'.Adj a b → a.val < 4 → ¬ b.val < 4 →
      ∃ t : Fin 3, Nonempty (T t ≃g H') := by
    intro a b hab ha hb
    have hba0 : b ≠ v0 := fun h => hb (by rw [h]; dsimp [v0]; omega)
    have hba1 : b ≠ v1 := fun h => hb (by rw [h]; dsimp [v1]; omega)
    have hba2 : b ≠ v2 := fun h => hb (by rw [h]; dsimp [v2]; omega)
    have hba3 : b ≠ v3 := fun h => hb (by rw [h]; dsimp [v3]; omega)
    have hcases : a = v0 ∨ a = v1 ∨ a = v2 ∨ a = v3 := by
      have : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
      rcases this with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨1, iso_bP3K2 hn hc3 hab.symm h01 h23 hba1 hba2 hba3 (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega)⟩
    · exact ⟨1, iso_bP3K2 hn hc3 h01 hab.symm.symm h23 hba0.symm (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) hba2 hba3⟩
    · exact ⟨1, iso_bP3K2 hn hc3 hab.symm h23 h01 hba3 hba0 hba1 (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega)⟩
    · exact ⟨1, iso_bP3K2 hn hc3 h23 hab h01 hba2.symm (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) hba0 hba1⟩
  have hres : ∃ t : Fin 3, Nonempty (T t ≃g H') := by
    by_cases hu : u.val < 4 <;> by_cases hv : v.val < 4
    · have hu_c : u = v0 ∨ u = v1 ∨ u = v2 ∨ u = v3 := by
        have : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 := by omega
        rcases this with h | h | h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Or.inl (Fin.ext h));
          exact Or.inr (Or.inr (Or.inl (Fin.ext h))); exact Or.inr (Or.inr (Or.inr (Fin.ext h)))]
      have hv_c : v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3 := by
        have : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 := by omega
        rcases this with h | h | h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Or.inl (Fin.ext h));
          exact Or.inr (Or.inr (Or.inl (Fin.ext h))); exact Or.inr (Or.inr (Or.inr (Fin.ext h)))]
      rcases hu_c with rfl | rfl | rfl | rfl <;> rcases hv_c with rfl | rfl | rfl | rfl
      · exact absurd rfl hne_uv
      · exact absurd ⟨rfl, rfl⟩ hnot01
      · exact ⟨0, iso_bP4 hn hc3 h01.symm huv h23 (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega)⟩
      · exact ⟨0, iso_bP4 hn hc3 h01.symm huv h23.symm (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega)⟩
      · exact absurd ⟨rfl, rfl⟩ hnot10
      · exact absurd rfl hne_uv
      · exact ⟨0, iso_bP4 hn hc3 h01 huv h23 (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega)⟩
      · exact ⟨0, iso_bP4 hn hc3 h01 huv h23.symm (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega)⟩
      · exact ⟨0, iso_bP4 hn hc3 h23.symm huv h01 (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega)⟩
      · exact ⟨0, iso_bP4 hn hc3 h23.symm huv h01.symm (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega)⟩
      · exact absurd rfl hne_uv
      · exact absurd ⟨rfl, rfl⟩ hnot23
      · exact ⟨0, iso_bP4 hn hc3 h23 huv h01 (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega)⟩
      · exact ⟨0, iso_bP4 hn hc3 h23 huv h01.symm (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega)⟩
      · exact absurd ⟨rfl, rfl⟩ hnot32
      · exact absurd rfl hne_uv
    · exact handle_one_in u v huv hu hv
    · exact handle_one_in v u huv.symm hv hu
    · have hn6 : 6 ≤ n := by
        have : u.val ≠ v.val := fun h => hne_uv (Fin.ext h)
        omega
      refine ⟨2, ?_⟩
      change Nonempty ((if h6 : 6 ≤ n then liftG h6 b3K2_6 else liftG hn bP4) ≃g H')
      rw [dif_pos hn6]
      have hu0 : v0 ≠ u := fun h => hu (by rw [← h]; dsimp [v0, v1, v2, v3]; omega)
      have hu1 : v1 ≠ u := fun h => hu (by rw [← h]; dsimp [v0, v1, v2, v3]; omega)
      have hu2 : v2 ≠ u := fun h => hu (by rw [← h]; dsimp [v0, v1, v2, v3]; omega)
      have hu3 : v3 ≠ u := fun h => hu (by rw [← h]; dsimp [v0, v1, v2, v3]; omega)
      have hv0 : v0 ≠ v := fun h => hv (by rw [← h]; dsimp [v0, v1, v2, v3]; omega)
      have hv1 : v1 ≠ v := fun h => hv (by rw [← h]; dsimp [v0, v1, v2, v3]; omega)
      have hv2 : v2 ≠ v := fun h => hv (by rw [← h]; dsimp [v0, v1, v2, v3]; omega)
      have hv3 : v3 ≠ v := fun h => hv (by rw [← h]; dsimp [v0, v1, v2, v3]; omega)
      exact iso_b3K2_6 hn6 hc3 h01 h23 huv (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) hu0 hv0 (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) hu1 hv1 hu2 hv2 hu3 hv3
  obtain ⟨t, ⟨e⟩⟩ := hres
  exact ⟨t, ⟨e.trans hiso⟩⟩

private lemma not_ext_K3_3 {n : ℕ} (hn : 5 ≤ n) :
    ¬ ∃ family : Fin 3 → SimpleGraph (Fin n),
        Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
        ∀ i, (family i).edgeSet.ncard = (liftG hn bK3).edgeSet.ncard + 1 ∧
          Sub (liftG hn bK3) (family i) := by
  let T : Fin 2 → SimpleGraph (Fin n) := ![liftG hn ePaw_5, liftG hn eK3K2_5]
  refine not_extensions_of_cover (liftG hn bK3) T ?_
  intro H hcard hsub
  obtain ⟨H', ⟨hiso⟩, hle, hc', u, v, huv, hnot⟩ := exists_pullback_extra_edge hcard hsub
  have hc4 : H'.edgeSet.ncard = 4 := by
    rw [hc', liftG_edgeSet_ncard]; decide
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  have h01 : H'.Adj v0 v1 := hle (liftG_adj_mk hn bK3 0 1 (by decide))
  have h12 : H'.Adj v1 v2 := hle (liftG_adj_mk hn bK3 1 2 (by decide))
  have h02 : H'.Adj v0 v2 := hle (liftG_adj_mk hn bK3 0 2 (by decide))
  have handle_one_in : ∀ (a b : Fin n), H'.Adj a b → a.val < 3 → ¬ b.val < 3 →
      ∃ t : Fin 2, Nonempty (T t ≃g H') := by
    intro a b hab ha hb
    have hb0 : v0 ≠ b := fun h => hb (by rw [← h]; dsimp [v0]; omega)
    have hb1 : v1 ≠ b := fun h => hb (by rw [← h]; dsimp [v1]; omega)
    have hb2 : v2 ≠ b := fun h => hb (by rw [← h]; dsimp [v2]; omega)
    have ha_c : a = v0 ∨ a = v1 ∨ a = v2 := by
      have : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
      rcases this with h | h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Or.inl (Fin.ext h));
        exact Or.inr (Or.inr (Fin.ext h))]
    rcases ha_c with rfl | rfl | rfl
    · exact ⟨0, iso_ePaw_5 hn hc4 h01.symm h02 hab h12 hb1 hb2⟩
    · exact ⟨0, iso_ePaw_5 hn hc4 h01 h12 hab h02 hb0 hb2⟩
    · exact ⟨0, iso_ePaw_5 hn hc4 h02 h12.symm hab h01 hb0 hb1⟩
  have hres : ∃ t : Fin 2, Nonempty (T t ≃g H') := by
    by_cases hu : u.val < 3 <;> by_cases hv : v.val < 3
    · exfalso
      apply hnot
      have hu_c : u = v0 ∨ u = v1 ∨ u = v2 := by
        have : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 := by omega
        rcases this with h | h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Or.inl (Fin.ext h));
          exact Or.inr (Or.inr (Fin.ext h))]
      have hv_c : v = v0 ∨ v = v1 ∨ v = v2 := by
        have : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
        rcases this with h | h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Or.inl (Fin.ext h));
          exact Or.inr (Or.inr (Fin.ext h))]
      rcases hu_c with rfl | rfl | rfl <;> rcases hv_c with rfl | rfl | rfl
      · exact absurd rfl huv.ne
      · exact liftG_adj_mk hn bK3 0 1 (by decide)
      · exact liftG_adj_mk hn bK3 0 2 (by decide)
      · exact liftG_adj_mk hn bK3 1 0 (by decide)
      · exact absurd rfl huv.ne
      · exact liftG_adj_mk hn bK3 1 2 (by decide)
      · exact liftG_adj_mk hn bK3 2 0 (by decide)
      · exact liftG_adj_mk hn bK3 2 1 (by decide)
      · exact absurd rfl huv.ne
    · exact handle_one_in u v huv hu hv
    · exact handle_one_in v u huv.symm hv hu
    · have hu0 : v0 ≠ u := fun h => hu (by rw [← h]; dsimp [v0]; omega)
      have hu1 : v1 ≠ u := fun h => hu (by rw [← h]; dsimp [v1]; omega)
      have hu2 : v2 ≠ u := fun h => hu (by rw [← h]; dsimp [v2]; omega)
      have hv0 : v0 ≠ v := fun h => hv (by rw [← h]; dsimp [v0]; omega)
      have hv1 : v1 ≠ v := fun h => hv (by rw [← h]; dsimp [v1]; omega)
      have hv2 : v2 ≠ v := fun h => hv (by rw [← h]; dsimp [v2]; omega)
      exact ⟨1, iso_eK3K2_5 hn hc4 h01 h12 h02 huv hu0 hv0 hu1 hv1 hu2 hv2⟩
  obtain ⟨t, ⟨e⟩⟩ := hres
  exact ⟨t, ⟨e.trans hiso⟩⟩

private lemma not_ext_P3K2_4_five :
    ¬ ∃ family : Fin 4 → SimpleGraph (Fin 5),
        Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
        ∀ i, (family i).edgeSet.ncard = (liftG (le_refl 5) bP3K2).edgeSet.ncard + 1 ∧
          Sub (liftG (le_refl 5) bP3K2) (family i) := by
  let T : Fin 3 → SimpleGraph (Fin 5) :=
    ![liftG (le_refl 5) eK3K2_5, liftG (le_refl 5) eP5_5, liftG (le_refl 5) eForkP4_5]
  refine not_extensions_of_cover (liftG (le_refl 5) bP3K2) T ?_
  intro H hcard hsub
  obtain ⟨H', ⟨hiso⟩, hle, hc', u, v, huv, hnot⟩ := exists_pullback_extra_edge hcard hsub
  have hc4 : H'.edgeSet.ncard = 4 := by
    rw [hc', liftG_edgeSet_ncard]; decide
  have h01 : H'.Adj 0 1 := hle ⟨by decide, by decide, by decide⟩
  have h12 : H'.Adj 1 2 := hle ⟨by decide, by decide, by decide⟩
  have h34 : H'.Adj 3 4 := hle ⟨by decide, by decide, by decide⟩
  have hres : ∃ t : Fin 3, Nonempty (T t ≃g H') := by
    have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by fin_cases u <;> simp
    have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by fin_cases v <;> simp
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl huv.ne
    all_goals try exact absurd ⟨by decide, by decide, by decide⟩ hnot
    · exact ⟨0, iso_eK3K2_5 (le_refl 5) hc4 h01 h12 huv h34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨1, iso_eP5_5 (le_refl 5) hc4 h12.symm h01.symm huv h34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨1, iso_eP5_5 (le_refl 5) hc4 h12.symm h01.symm huv h34.symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨2, iso_eForkP4_5 (le_refl 5) hc4 h01 huv h34 h12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨2, iso_eForkP4_5 (le_refl 5) hc4 h01 huv h34.symm h12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨0, iso_eK3K2_5 (le_refl 5) hc4 h01 h12 huv.symm h34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨1, iso_eP5_5 (le_refl 5) hc4 h01 h12 huv h34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨1, iso_eP5_5 (le_refl 5) hc4 h01 h12 huv h34.symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨1, iso_eP5_5 (le_refl 5) hc4 h12.symm h01.symm huv.symm h34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨2, iso_eForkP4_5 (le_refl 5) hc4 h01 huv.symm h34 h12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨1, iso_eP5_5 (le_refl 5) hc4 h01 h12 huv.symm h34 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨1, iso_eP5_5 (le_refl 5) hc4 h12.symm h01.symm huv.symm h34.symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨2, iso_eForkP4_5 (le_refl 5) hc4 h01 huv.symm h34.symm h12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨1, iso_eP5_5 (le_refl 5) hc4 h01 h12 huv.symm h34.symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  obtain ⟨t, ⟨e⟩⟩ := hres
  exact ⟨t, ⟨e.trans hiso⟩⟩

private lemma not_ext_P4_6 {n : ℕ} (hn6 : 6 ≤ n) :
    ¬ ∃ family : Fin 6 → SimpleGraph (Fin n),
        Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
        ∀ i, (family i).edgeSet.ncard = (liftG (by omega : 5 ≤ n) bP4).edgeSet.ncard + 1 ∧
          Sub (liftG (by omega : 5 ≤ n) bP4) (family i) := by
  have hn : 5 ≤ n := by omega
  let T : Fin 5 → SimpleGraph (Fin n) :=
    ![liftG hn eC4_5, liftG hn ePaw_5, liftG hn eP5_5, liftG hn eForkP4_5, liftG hn6 eP4K2_6]
  refine not_extensions_of_cover (liftG hn bP4) T ?_
  intro H hcard hsub
  obtain ⟨H', ⟨hiso⟩, hle, hc', u, v, huv, hnot⟩ := exists_pullback_extra_edge hcard hsub
  have hc4 : H'.edgeSet.ncard = 4 := by
    rw [hc', liftG_edgeSet_ncard]; decide
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let v3 : Fin n := ⟨3, by omega⟩
  have h01 : H'.Adj v0 v1 := hle (liftG_adj_mk hn bP4 0 1 (by decide))
  have h12 : H'.Adj v1 v2 := hle (liftG_adj_mk hn bP4 1 2 (by decide))
  have h23 : H'.Adj v2 v3 := hle (liftG_adj_mk hn bP4 2 3 (by decide))
  have hnot01 : ¬ (u = v0 ∧ v = v1) := fun ⟨h1, h2⟩ => hnot (h1 ▸ h2 ▸ liftG_adj_mk hn bP4 0 1 (by decide))
  have hnot10 : ¬ (u = v1 ∧ v = v0) := fun ⟨h1, h2⟩ => hnot (h1 ▸ h2 ▸ liftG_adj_mk hn bP4 1 0 (by decide))
  have hnot12 : ¬ (u = v1 ∧ v = v2) := fun ⟨h1, h2⟩ => hnot (h1 ▸ h2 ▸ liftG_adj_mk hn bP4 1 2 (by decide))
  have hnot21 : ¬ (u = v2 ∧ v = v1) := fun ⟨h1, h2⟩ => hnot (h1 ▸ h2 ▸ liftG_adj_mk hn bP4 2 1 (by decide))
  have hnot23 : ¬ (u = v2 ∧ v = v3) := fun ⟨h1, h2⟩ => hnot (h1 ▸ h2 ▸ liftG_adj_mk hn bP4 2 3 (by decide))
  have hnot32 : ¬ (u = v3 ∧ v = v2) := fun ⟨h1, h2⟩ => hnot (h1 ▸ h2 ▸ liftG_adj_mk hn bP4 3 2 (by decide))
  have hne_uv : u ≠ v := huv.ne
  have handle_one_in : ∀ (a b : Fin n), H'.Adj a b → a.val < 4 → ¬ b.val < 4 →
      ∃ t : Fin 5, Nonempty (T t ≃g H') := by
    intro a b hab ha hb
    have hb0 : v0 ≠ b := fun h => hb (by rw [← h]; dsimp [v0]; omega)
    have hb1 : v1 ≠ b := fun h => hb (by rw [← h]; dsimp [v1]; omega)
    have hb2 : v2 ≠ b := fun h => hb (by rw [← h]; dsimp [v2]; omega)
    have hb3 : v3 ≠ b := fun h => hb (by rw [← h]; dsimp [v3]; omega)
    have ha_c : a = v0 ∨ a = v1 ∨ a = v2 ∨ a = v3 := by
      have : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
      rcases this with h | h | h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Or.inl (Fin.ext h));
        exact Or.inr (Or.inr (Or.inl (Fin.ext h))); exact Or.inr (Or.inr (Or.inr (Fin.ext h)))]
    rcases ha_c with rfl | rfl | rfl | rfl
    · exact ⟨2, iso_eP5_5 hn hc4 hab.symm h01 h12 h23 hb1.symm hb2.symm hb3.symm (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega)⟩
    · exact ⟨3, iso_eForkP4_5 hn hc4 h01 h12 h23 hab (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) hb0 (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) hb2 hb3⟩
    · exact ⟨3, iso_eForkP4_5 hn hc4 h23.symm h12.symm h01.symm hab (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) hb3 (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) hb1 hb0⟩
    · exact ⟨2, iso_eP5_5 hn hc4 h01 h12 h23 hab (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) hb0 (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) hb1 hb2⟩
  have hres : ∃ t : Fin 5, Nonempty (T t ≃g H') := by
    by_cases hu : u.val < 4 <;> by_cases hv : v.val < 4
    · have hu_c : u = v0 ∨ u = v1 ∨ u = v2 ∨ u = v3 := by
        have : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 := by omega
        rcases this with h | h | h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Or.inl (Fin.ext h));
          exact Or.inr (Or.inr (Or.inl (Fin.ext h))); exact Or.inr (Or.inr (Or.inr (Fin.ext h)))]
      have hv_c : v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3 := by
        have : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 := by omega
        rcases this with h | h | h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Or.inl (Fin.ext h));
          exact Or.inr (Or.inr (Or.inl (Fin.ext h))); exact Or.inr (Or.inr (Or.inr (Fin.ext h)))]
      rcases hu_c with rfl | rfl | rfl | rfl <;> rcases hv_c with rfl | rfl | rfl | rfl
      · exact absurd rfl hne_uv
      · exact absurd ⟨rfl, rfl⟩ hnot01
      · exact ⟨1, iso_ePaw_5 hn hc4 huv h12.symm h23 h01 (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega)⟩
      · exact ⟨0, iso_eC4_5 hn hc4 h01 h12 h23 huv (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega)⟩
      · exact absurd ⟨rfl, rfl⟩ hnot10
      · exact absurd rfl hne_uv
      · exact absurd ⟨rfl, rfl⟩ hnot12
      · exact ⟨1, iso_ePaw_5 hn hc4 h12.symm huv h01.symm h23 (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega)⟩
      · exact ⟨1, iso_ePaw_5 hn hc4 huv.symm h12.symm h23 h01 (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega)⟩
      · exact absurd ⟨rfl, rfl⟩ hnot21
      · exact absurd rfl hne_uv
      · exact absurd ⟨rfl, rfl⟩ hnot23
      · exact ⟨0, iso_eC4_5 hn hc4 h01 h12 h23 huv.symm (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega)⟩
      · exact ⟨1, iso_ePaw_5 hn hc4 h12.symm huv.symm h01.symm h23 (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega) (by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega)⟩
      · exact absurd ⟨rfl, rfl⟩ hnot32
      · exact absurd rfl hne_uv
    · exact handle_one_in u v huv hu hv
    · exact handle_one_in v u huv.symm hv hu
    · have hu0 : v0 ≠ u := fun h => hu (by rw [← h]; dsimp [v0, v1, v2, v3]; omega)
      have hu1 : v1 ≠ u := fun h => hu (by rw [← h]; dsimp [v0, v1, v2, v3]; omega)
      have hu2 : v2 ≠ u := fun h => hu (by rw [← h]; dsimp [v0, v1, v2, v3]; omega)
      have hu3 : v3 ≠ u := fun h => hu (by rw [← h]; dsimp [v0, v1, v2, v3]; omega)
      have hv0 : v0 ≠ v := fun h => hv (by rw [← h]; dsimp [v0, v1, v2, v3]; omega)
      have hv1 : v1 ≠ v := fun h => hv (by rw [← h]; dsimp [v0, v1, v2, v3]; omega)
      have hv2 : v2 ≠ v := fun h => hv (by rw [← h]; dsimp [v0, v1, v2, v3]; omega)
      have hv3 : v3 ≠ v := fun h => hv (by rw [← h]; dsimp [v0, v1, v2, v3]; omega)
      have hne13 : v1 ≠ v3 := fun h => by have := congrArg Fin.val h; dsimp [v1, v3] at this; omega
      have hne20 : v2 ≠ v0 := fun h => by have := congrArg Fin.val h; dsimp [v2, v0] at this; omega
      have hne30 : v3 ≠ v0 := fun h => by have := congrArg Fin.val h; dsimp [v3, v0] at this; omega
      exact ⟨4, iso_eP4K2_6 hn6 hc4 h12 h23 h01.symm huv hne13 hu1 hv1 hu2 hv2 hne20 hu3 hv3 hne30 hu0.symm hv0.symm⟩
  obtain ⟨t, ⟨e⟩⟩ := hres
  exact ⟨t, ⟨e.trans hiso⟩⟩

-- 2-edge probe separation lemmas
private lemma not_sub_P3_3K2 {n : ℕ} (hn5 : 5 ≤ n) (hn6 : 6 ≤ n) :
    ¬ Sub (liftG hn5 bP3) (liftG hn6 b3K2_6) := by
  rintro ⟨f, hf⟩
  have h01 : (liftG hn6 b3K2_6).Adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) :=
    f.map_rel' (liftG_adj_mk hn5 bP3 0 1 (by decide))
  have h12 : (liftG hn6 b3K2_6).Adj (f ⟨1, by omega⟩) (f ⟨2, by omega⟩) :=
    f.map_rel' (liftG_adj_mk hn5 bP3 1 2 (by decide))
  rcases h01 with ⟨h0, h1, hadj01⟩
  rcases h12 with ⟨_, h2, hadj12⟩
  have hne : (⟨(f ⟨0, by omega⟩).val, h0⟩ : Fin 6) ≠ ⟨(f ⟨2, by omega⟩).val, h2⟩ := by
    intro h
    have hval : f ⟨0, by omega⟩ = f ⟨2, by omega⟩ := Fin.ext (by simpa using congrArg Fin.val h)
    have h02 := congrArg Fin.val (hf hval)
    dsimp at h02
    omega
  have huniq : ∀ x y z : Fin 6, b3K2_6.Adj y x → b3K2_6.Adj y z → x = z := by decide
  exact hne (huniq _ _ _ hadj01.symm hadj12)

private lemma not_sub_2K2_K3 {n : ℕ} (hn : 5 ≤ n) :
    ¬ Sub (liftG hn b2K2) (liftG hn bK3) := by
  rintro ⟨f, hf⟩
  have h01 : (liftG hn bK3).Adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) :=
    f.map_rel' (liftG_adj_mk hn b2K2 0 1 (by decide))
  have h23 : (liftG hn bK3).Adj (f ⟨2, by omega⟩) (f ⟨3, by omega⟩) :=
    f.map_rel' (liftG_adj_mk hn b2K2 2 3 (by decide))
  rcases h01 with ⟨h0, h1, hadj01⟩
  rcases h23 with ⟨h2, h3, hadj23⟩
  have hlt : ∀ x y : Fin 5, bK3.Adj x y → x.val < 3 ∧ y.val < 3 := by decide
  have c0 : (f ⟨0, by omega⟩).val < 3 := (hlt _ _ hadj01).1
  have c1 : (f ⟨1, by omega⟩).val < 3 := (hlt _ _ hadj01).2
  have c2 : (f ⟨2, by omega⟩).val < 3 := (hlt _ _ hadj23).1
  have c3 : (f ⟨3, by omega⟩).val < 3 := (hlt _ _ hadj23).2
  have h01_ne : (f ⟨0, by omega⟩).val ≠ (f ⟨1, by omega⟩).val := fun h => by
    have h' := congrArg Fin.val (hf (Fin.ext h)); dsimp at h'; omega
  have h02_ne : (f ⟨0, by omega⟩).val ≠ (f ⟨2, by omega⟩).val := fun h => by
    have h' := congrArg Fin.val (hf (Fin.ext h)); dsimp at h'; omega
  have h03_ne : (f ⟨0, by omega⟩).val ≠ (f ⟨3, by omega⟩).val := fun h => by
    have h' := congrArg Fin.val (hf (Fin.ext h)); dsimp at h'; omega
  have h12_ne : (f ⟨1, by omega⟩).val ≠ (f ⟨2, by omega⟩).val := fun h => by
    have h' := congrArg Fin.val (hf (Fin.ext h)); dsimp at h'; omega
  have h13_ne : (f ⟨1, by omega⟩).val ≠ (f ⟨3, by omega⟩).val := fun h => by
    have h' := congrArg Fin.val (hf (Fin.ext h)); dsimp at h'; omega
  have h23_ne : (f ⟨2, by omega⟩).val ≠ (f ⟨3, by omega⟩).val := fun h => by
    have h' := congrArg Fin.val (hf (Fin.ext h)); dsimp at h'; omega
  omega

private lemma not_sub_2K2_K13 {n : ℕ} (hn : 5 ≤ n) :
    ¬ Sub (liftG hn b2K2) (liftG hn bK13) := by
  rintro ⟨f, hf⟩
  have h01 : (liftG hn bK13).Adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) :=
    f.map_rel' (liftG_adj_mk hn b2K2 0 1 (by decide))
  have h23 : (liftG hn bK13).Adj (f ⟨2, by omega⟩) (f ⟨3, by omega⟩) :=
    f.map_rel' (liftG_adj_mk hn b2K2 2 3 (by decide))
  rcases h01 with ⟨h0, h1, hadj01⟩
  rcases h23 with ⟨h2, h3, hadj23⟩
  have hctr : ∀ x y : Fin 5, bK13.Adj x y → x.val = 1 ∨ y.val = 1 := by decide
  have c01 := hctr _ _ hadj01
  have c23 := hctr _ _ hadj23
  rcases c01 with h | h <;> rcases c23 with h' | h'
  · have h'' := congrArg Fin.val (hf (Fin.ext (h.trans h'.symm))); dsimp at h''; omega
  · have h'' := congrArg Fin.val (hf (Fin.ext (h.trans h'.symm))); dsimp at h''; omega
  · have h'' := congrArg Fin.val (hf (Fin.ext (h.trans h'.symm))); dsimp at h''; omega
  · have h'' := congrArg Fin.val (hf (Fin.ext (h.trans h'.symm))); dsimp at h''; omega

-- Classification of graphs with 0, 1, 2, 3 edges
private lemma classify_0 {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hG : G.edgeSet.ncard = 0) (hH : H.edgeSet.ncard = 0) : Nonempty (G ≃g H) := by
  have hGe : G.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hG
  have hHe : H.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hH
  refine ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := ?_ }⟩
  intro u v
  constructor
  · intro h; exact absurd (show s(u, v) ∈ H.edgeSet from h) (by rw [hHe]; simp)
  · intro h; exact absurd (show s(u, v) ∈ G.edgeSet from h) (by rw [hGe]; simp)

private lemma classify_1 {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G.edgeSet.ncard = 1) : Nonempty (liftG hn bK2 ≃g G) := by
  have hne : G.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ a b => exact iso_bK2 hn hG he

private lemma exists_two_edges {n : ℕ} {G : SimpleGraph (Fin n)} (hG : 2 ≤ G.edgeSet.ncard) :
    ∃ a b c d : Fin n, G.Adj a b ∧ G.Adj c d ∧ s(a, b) ≠ s(c, d) := by
  have hne1 : G.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨e1, he1⟩ := hne1
  have hne2 : (G.edgeSet \ {e1}).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [Set.ncard_diff (Set.singleton_subset_iff.mpr he1) (Set.toFinite _), Set.ncard_singleton]
    omega
  obtain ⟨e2, he2, hne⟩ := hne2
  induction e1 using Sym2.ind with
  | _ a b =>
    induction e2 using Sym2.ind with
    | _ c d =>
      exact ⟨a, b, c, d, he1, he2, Ne.symm hne⟩

private lemma exists_three_edges {n : ℕ} {G : SimpleGraph (Fin n)} (hG : 3 ≤ G.edgeSet.ncard) :
    ∃ a1 b1 a2 b2 a3 b3 : Fin n,
      G.Adj a1 b1 ∧ G.Adj a2 b2 ∧ G.Adj a3 b3 ∧
      s(a1, b1) ≠ s(a2, b2) ∧ s(a1, b1) ≠ s(a3, b3) ∧ s(a2, b2) ≠ s(a3, b3) := by
  obtain ⟨a1, b1, a2, b2, h1, h2, h12⟩ := exists_two_edges (by omega : 2 ≤ G.edgeSet.ncard)
  have hne3 : (G.edgeSet \ {s(a1, b1), s(a2, b2)}).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    have hsub : ({s(a1, b1), s(a2, b2)} : Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
      rintro x (rfl | rfl) <;> assumption
    rw [Set.ncard_diff hsub (Set.toFinite _), Set.ncard_pair h12]
    omega
  obtain ⟨e3, he3, hnot⟩ := hne3
  induction e3 using Sym2.ind with
  | _ a3 b3 =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    exact ⟨a1, b1, a2, b2, a3, b3, h1, h2, he3, h12, Ne.symm hnot.1, Ne.symm hnot.2⟩

private lemma classify_2 {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G.edgeSet.ncard = 2) :
    Nonempty (liftG hn bP3 ≃g G) ∨ Nonempty (liftG hn b2K2 ≃g G) := by
  obtain ⟨a, b, c, d, hab, hcd, hne⟩ := exists_two_edges (G := G) (by omega)
  by_cases hac : a = c
  · subst hac
    have hbd : b ≠ d := fun h => hne (by rw [h])
    exact Or.inl (iso_bP3 hn hG hab.symm hcd hbd)
  · by_cases had : a = d
    · subst had
      have hbc : b ≠ c := fun h => hne (by rw [h, Sym2.eq_swap])
      exact Or.inl (iso_bP3 hn hG hab.symm hcd.symm hbc)
    · by_cases hbc : b = c
      · subst hbc
        have had' : a ≠ d := had
        exact Or.inl (iso_bP3 hn hG hab hcd had')
      · by_cases hbd : b = d
        · subst hbd
          exact Or.inl (iso_bP3 hn hG hab hcd.symm hac)
        · exact Or.inr (iso_b2K2 hn hG hab hcd hac had hbc hbd)

private lemma classify_3 {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G.edgeSet.ncard = 3) :
    Nonempty (liftG hn bK3 ≃g G) ∨
    Nonempty (liftG hn bK13 ≃g G) ∨
    Nonempty (liftG hn bP4 ≃g G) ∨
    Nonempty (liftG hn bP3K2 ≃g G) ∨
    ∃ hn6 : 6 ≤ n, Nonempty (liftG hn6 b3K2_6 ≃g G) := by
  obtain ⟨a1, b1, a2, b2, a3, b3, h1, h2, h3, h12, h13, h23⟩ := exists_three_edges (G := G) (by omega)
  -- Helper when we have a P3 (x-y-z) and a third distinct edge (u, v)
  have from_P3 : ∀ x y z u v : Fin n,
      G.Adj x y → G.Adj y z → G.Adj u v → x ≠ z →
      s(x, y) ≠ s(u, v) → s(y, z) ≠ s(u, v) →
      Nonempty (liftG hn bK3 ≃g G) ∨ Nonempty (liftG hn bK13 ≃g G) ∨
      Nonempty (liftG hn bP4 ≃g G) ∨ Nonempty (liftG hn bP3K2 ≃g G) := by
    intro x y z u v hxy hyz huv hxz hne1 hne2
    have hxy_ne : x ≠ y := hxy.ne
    have hyz_ne : y ≠ z := hyz.ne
    have huv_ne : u ≠ v := huv.ne
    have one_in : ∀ p q : Fin n, G.Adj p q →
        (p = x ∨ p = y ∨ p = z) → q ≠ x → q ≠ y → q ≠ z →
        Nonempty (liftG hn bK13 ≃g G) ∨ Nonempty (liftG hn bP4 ≃g G) := by
      intro p q hpq hp hqx hqy hqz
      rcases hp with rfl | rfl | rfl
      · exact Or.inr (iso_bP4 hn hG hpq.symm hxy hyz hqy hqz hxz)
      · exact Or.inl (iso_bK13 hn hG hxy hyz hpq hxz hqx.symm hqz.symm)
      · exact Or.inr (iso_bP4 hn hG hxy hyz hpq hxz hqx.symm hqy.symm)
    by_cases hux : u = x
    · subst u
      by_cases hvy : v = y
      · subst v; exact absurd rfl hne1
      · by_cases hvz : v = z
        · subst v; exact Or.inl (iso_bK3 hn hG hxy hyz huv)
        · rcases one_in x v huv (Or.inl rfl) huv_ne.symm hvy hvz with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
    · by_cases huy : u = y
      · subst u
        by_cases hvx : v = x
        · subst v; exact absurd Sym2.eq_swap hne1
        · by_cases hvz : v = z
          · subst v; exact absurd rfl hne2
          · rcases one_in y v huv (Or.inr (Or.inl rfl)) hvx huv_ne.symm hvz with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
      · by_cases huz : u = z
        · subst u
          by_cases hvx : v = x
          · subst v; exact Or.inl (iso_bK3 hn hG hxy hyz huv.symm)
          · by_cases hvy : v = y
            · subst v; exact absurd Sym2.eq_swap hne2
            · rcases one_in z v huv (Or.inr (Or.inr rfl)) hvx hvy huv_ne.symm with h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
        · by_cases hvx : v = x
          · subst v
            rcases one_in x u huv.symm (Or.inl rfl) hux huy huz with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · by_cases hvy : v = y
            · subst v
              rcases one_in y u huv.symm (Or.inr (Or.inl rfl)) hux huy huz with h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
            · by_cases hvz : v = z
              · subst v
                rcases one_in z u huv.symm (Or.inr (Or.inr rfl)) hux huy huz with h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (iso_bP3K2 hn hG hxy hyz huv hxz (Ne.symm hux) (Ne.symm hvx) (Ne.symm huy) (Ne.symm hvy) (Ne.symm huz) (Ne.symm hvz))))
  by_cases ha1a2 : a1 = a2
  · subst ha1a2
    have hb1b2 : b1 ≠ b2 := fun h => h12 (by rw [h])
    rcases from_P3 b1 a1 b2 a3 b3 h1.symm h2 h3 hb1b2 (by rw [Sym2.eq_swap]; exact h13) h23 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · by_cases ha1b2 : a1 = b2
    · subst ha1b2
      have hb1a2 : b1 ≠ a2 := fun h => h12 (by rw [h, Sym2.eq_swap])
      rcases from_P3 b1 a1 a2 a3 b3 h1.symm h2.symm h3 hb1a2 (by rw [Sym2.eq_swap]; exact h13) (by rw [Sym2.eq_swap]; exact h23) with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · by_cases hb1a2 : b1 = a2
      · subst hb1a2
        rcases from_P3 a1 b1 b2 a3 b3 h1 h2 h3 ha1b2 h13 h23 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · by_cases hb1b2 : b1 = b2
        · subst hb1b2
          rcases from_P3 a1 b1 a2 a3 b3 h1 h2.symm h3 ha1a2 h13 (by rw [Sym2.eq_swap]; exact h23) with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · -- Edges 1 and 2 are disjoint: a1, b1, a2, b2 all distinct
          -- Now check if edge 3 shares a vertex with edge 1 or edge 2
          by_cases ha3a1 : a3 = a1
          · subst ha3a1
            have hb3b1 : b3 ≠ b1 := fun h => h13 (by rw [h])
            rcases from_P3 b3 a3 b1 a2 b2 h3.symm h1 h2 hb3b1 (by rw [Sym2.eq_swap]; exact h23.symm) h12 with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · by_cases ha3b1 : a3 = b1
            · subst ha3b1
              have hb3a1 : b3 ≠ a1 := fun h => h13 (by rw [h, Sym2.eq_swap])
              rcases from_P3 b3 a3 a1 a2 b2 h3.symm h1.symm h2 hb3a1 (by rw [Sym2.eq_swap]; exact h23.symm) (by rw [Sym2.eq_swap]; exact h12) with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · by_cases hb3a1 : b3 = a1
              · subst hb3a1
                rcases from_P3 a3 b3 b1 a2 b2 h3 h1 h2 ha3b1 h23.symm h12 with h | h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · by_cases hb3b1 : b3 = b1
                · subst hb3b1
                  rcases from_P3 a3 b3 a1 a2 b2 h3 h1.symm h2 ha3a1 h23.symm (by rw [Sym2.eq_swap]; exact h12) with h | h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                · by_cases ha3a2 : a3 = a2
                  · subst ha3a2
                    have hb3b2 : b3 ≠ b2 := fun h => h23 (by rw [h])
                    rcases from_P3 b3 a3 b2 a1 b1 h3.symm h2 h1 hb3b2 (by rw [Sym2.eq_swap]; exact h13.symm) h12.symm with h | h | h | h
                    · exact Or.inl h
                    · exact Or.inr (Or.inl h)
                    · exact Or.inr (Or.inr (Or.inl h))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                  · by_cases ha3b2 : a3 = b2
                    · subst ha3b2
                      have hb3a2 : b3 ≠ a2 := fun h => h23 (by rw [h, Sym2.eq_swap])
                      rcases from_P3 b3 a3 a2 a1 b1 h3.symm h2.symm h1 hb3a2 (by rw [Sym2.eq_swap]; exact h13.symm) (by rw [Sym2.eq_swap]; exact h12.symm) with h | h | h | h
                      · exact Or.inl h
                      · exact Or.inr (Or.inl h)
                      · exact Or.inr (Or.inr (Or.inl h))
                      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                    · by_cases hb3a2 : b3 = a2
                      · subst hb3a2
                        rcases from_P3 a3 b3 b2 a1 b1 h3 h2 h1 ha3b2 h13.symm h12.symm with h | h | h | h
                        · exact Or.inl h
                        · exact Or.inr (Or.inl h)
                        · exact Or.inr (Or.inr (Or.inl h))
                        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                      · by_cases hb3b2 : b3 = b2
                        · subst hb3b2
                          rcases from_P3 a3 b3 a2 a1 b1 h3 h2.symm h1 ha3a2 h13.symm (by rw [Sym2.eq_swap]; exact h12.symm) with h | h | h | h
                          · exact Or.inl h
                          · exact Or.inr (Or.inl h)
                          · exact Or.inr (Or.inr (Or.inl h))
                          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                        · -- All 6 vertices are distinct -> 6 ≤ n and 3K2
                          have hinj : Function.Injective ![a1, b1, a2, b2, a3, b3] :=
                            inj_vec6 h1.ne ha1a2 ha1b2 (Ne.symm ha3a1) (Ne.symm hb3a1)
                              hb1a2 hb1b2 (Ne.symm ha3b1) (Ne.symm hb3b1) h2.ne
                              (Ne.symm ha3a2) (Ne.symm hb3a2) (Ne.symm ha3b2) (Ne.symm hb3b2) h3.ne
                          have hn6 : 6 ≤ n := by
                            have := Fintype.card_le_of_injective _ hinj
                            simpa using this
                          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hn6,
                            iso_b3K2_6 hn6 hG h1 h2 h3 ha1a2 ha1b2 (Ne.symm ha3a1) (Ne.symm hb3a1)
                              hb1a2 hb1b2 (Ne.symm ha3b1) (Ne.symm hb3b1)
                              (Ne.symm ha3a2) (Ne.symm hb3a2) (Ne.symm ha3b2) (Ne.symm hb3b2)⟩)))

theorem H1_proved : OMA.R_mo_153208_R1_H2_R2.H1 := by
  intro n hn G H
  dsimp only
  intro hcard hle hprobe hext
  have hcases : G.edgeSet.ncard = 0 ∨ G.edgeSet.ncard = 1 ∨ G.edgeSet.ncard = 2 ∨ G.edgeSet.ncard = 3 := by omega
  rcases hcases with hc0 | hc1 | hc2 | hc3
  · exact classify_0 hc0 (hcard.symm.trans hc0)
  · obtain ⟨eG⟩ := classify_1 hn hc1
    obtain ⟨eH⟩ := classify_1 hn (hcard.symm.trans hc1)
    exact ⟨eG.symm.trans eH⟩
  · -- 2 edges: bP3 vs b2K2 separated by extensions at size 4
    have hsep : ∀ {A B : SimpleGraph (Fin n)},
        Nonempty (liftG hn bP3 ≃g A) → Nonempty (liftG hn b2K2 ≃g B) →
        (∀ size : ℕ, (∃ family : Fin size → SimpleGraph (Fin n),
            Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
            ∀ index, (family index).edgeSet.ncard = A.edgeSet.ncard + 1 ∧ Sub A (family index)) ↔
          (∃ family : Fin size → SimpleGraph (Fin n),
            Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
            ∀ index, (family index).edgeSet.ncard = B.edgeSet.ncard + 1 ∧ Sub B (family index))) →
        False := by
      intro A B ⟨eA⟩ ⟨eB⟩ hE
      have h4A := (extensions_iso eA 4).mp (ext_P3_4 hn)
      have h4B := (hE 4).mp h4A
      exact not_ext_2K2_4 hn ((extensions_iso eB 4).mpr h4B)
    rcases classify_2 hn hc2 with hG | hG <;> rcases classify_2 hn (hcard.symm.trans hc2) with hH | hH
    all_goals obtain ⟨eG⟩ := hG; obtain ⟨eH⟩ := hH
    · exact ⟨eG.symm.trans eH⟩
    · exact absurd (hsep ⟨eG⟩ ⟨eH⟩ hext) id
    · exact absurd (hsep ⟨eH⟩ ⟨eG⟩ (fun s => (hext s).symm)) id
    · exact ⟨eG.symm.trans eH⟩
  · -- 3 edges: 5 isomorphism classes
    have hcH3 : H.edgeSet.ncard = 3 := hcard.symm.trans hc3
    have hP3_lt : (liftG hn bP3).edgeSet.ncard < G.edgeSet.ncard := by
      rw [hc3, liftG_edgeSet_ncard]; decide
    have h2K2_lt : (liftG hn b2K2).edgeSet.ncard < G.edgeSet.ncard := by
      rw [hc3, liftG_edgeSet_ncard]; decide
    have hSubP3 : Sub (liftG hn bP3) G ↔ Sub (liftG hn bP3) H := hprobe _ hP3_lt
    have hSub2K2 : Sub (liftG hn b2K2) G ↔ Sub (liftG hn b2K2) H := hprobe _ h2K2_lt
    -- Membership of probes in each canonical 3-edge graph
    have hP3_K3 : Sub (liftG hn bP3) (liftG hn bK3) := liftG_sub hn (by intro u v; revert u v; decide)
    have hP3_K13 : Sub (liftG hn bP3) (liftG hn bK13) := liftG_sub hn (by intro u v; revert u v; decide)
    have hP3_P4 : Sub (liftG hn bP3) (liftG hn bP4) := liftG_sub hn (by intro u v; revert u v; decide)
    have hP3_P3K2 : Sub (liftG hn bP3) (liftG hn bP3K2) := liftG_sub hn (by intro u v; revert u v; decide)
    have h2K2_P4 : Sub (liftG hn b2K2) (liftG hn bP4) := liftG_sub hn (by intro u v; revert u v; decide)
    have h2K2_P3K2 : Sub (liftG hn b2K2) (liftG hn bP3K2) := by
      have hsub5 : Sub b2K2 bP3K2 := by
        let σ : Equiv.Perm (Fin 5) := Equiv.swap 2 4
        refine ⟨{ toFun := σ, map_rel' := ?_ }, σ.injective⟩
        intro u v; revert u v; decide
      obtain ⟨f, hf⟩ := hsub5
      let e5 : Equiv.Perm (Fin 5) := Equiv.ofBijective f hf.bijective_of_finite
      refine ⟨{ toFun := fun x => if hx : x.val < 5 then ⟨(e5 ⟨x.val, hx⟩).val, by omega⟩ else x
                map_rel' := ?_ }, ?_⟩
      · rintro x y ⟨hx, hy, hadj⟩
        simp only [dif_pos hx, dif_pos hy]
        exact ⟨(e5 ⟨x.val, hx⟩).isLt, (e5 ⟨y.val, hy⟩).isLt, f.map_rel' hadj⟩
      · intro x y hxy
        change (if hx : x.val < 5 then (⟨(e5 ⟨x.val, hx⟩).val, by omega⟩ : Fin n) else x) =
          (if hy : y.val < 5 then (⟨(e5 ⟨y.val, hy⟩).val, by omega⟩ : Fin n) else y) at hxy
        by_cases hx : x.val < 5 <;> by_cases hy : y.val < 5
        · simp only [dif_pos hx, dif_pos hy] at hxy
          have hval : (e5 ⟨x.val, hx⟩).val = (e5 ⟨y.val, hy⟩).val := congrArg (Fin.val : Fin n → ℕ) hxy
          have heq := e5.injective (Fin.ext hval)
          exact Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) heq)
        · simp only [dif_pos hx, dif_neg hy] at hxy
          have hval : (e5 ⟨x.val, hx⟩).val = y.val := congrArg Fin.val hxy
          have := (e5 ⟨x.val, hx⟩).isLt
          omega
        · simp only [dif_neg hx, dif_pos hy] at hxy
          have hval : x.val = (e5 ⟨y.val, hy⟩).val := congrArg Fin.val hxy
          have := (e5 ⟨y.val, hy⟩).isLt
          omega
        · simp only [dif_neg hx, dif_neg hy] at hxy
          exact hxy
    -- Separation helpers for the 3-edge pairs
    have hsep_K3_K13 : ∀ {A B : SimpleGraph (Fin n)},
        Nonempty (liftG hn bK3 ≃g A) → Nonempty (liftG hn bK13 ≃g B) →
        (∀ size : ℕ, (∃ family : Fin size → SimpleGraph (Fin n),
            Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
            ∀ index, (family index).edgeSet.ncard = A.edgeSet.ncard + 1 ∧ Sub A (family index)) ↔
          (∃ family : Fin size → SimpleGraph (Fin n),
            Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
            ∀ index, (family index).edgeSet.ncard = B.edgeSet.ncard + 1 ∧ Sub B (family index))) →
        False := by
      intro A B ⟨eA⟩ ⟨eB⟩ hE
      have h3B := (extensions_iso eB 3).mp (ext_K13_3 hn)
      have h3A := (hE 3).mpr h3B
      exact not_ext_K3_3 hn ((extensions_iso eA 3).mpr h3A)
    have hsep_P4_P3K2 : ∀ {A B : SimpleGraph (Fin n)},
        Nonempty (liftG hn bP4 ≃g A) → Nonempty (liftG hn bP3K2 ≃g B) →
        (∀ size : ℕ, (∃ family : Fin size → SimpleGraph (Fin n),
            Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
            ∀ index, (family index).edgeSet.ncard = A.edgeSet.ncard + 1 ∧ Sub A (family index)) ↔
          (∃ family : Fin size → SimpleGraph (Fin n),
            Pairwise (fun left right => ¬ Sub (family left) (family right)) ∧
            ∀ index, (family index).edgeSet.ncard = B.edgeSet.ncard + 1 ∧ Sub B (family index))) →
        False := by
      intro A B ⟨eA⟩ ⟨eB⟩ hE
      by_cases hn6 : 6 ≤ n
      · obtain ⟨e56⟩ := liftG_bP3K2_iso hn hn6
        have h6B := (extensions_iso (e56.symm.trans eB) 6).mp (ext_P3K2_6 hn6)
        have h6A := (hE 6).mpr h6B
        exact not_ext_P4_6 hn6 ((extensions_iso eA 6).mpr h6A)
      · have hn5 : n = 5 := by omega
        subst hn5
        have h4A := (extensions_iso eA 4).mp (ext_P4_4 (le_refl 5))
        have h4B := (hE 4).mp h4A
        exact not_ext_P3K2_4_five ((extensions_iso eB 4).mpr h4B)
    -- Classify G and H into the 5 classes
    rcases classify_3 hn hc3 with hG | hG | hG | hG | ⟨hn6G, hG⟩ <;>
      rcases classify_3 hn hcH3 with hH | hH | hH | hH | ⟨hn6H, hH⟩
    all_goals obtain ⟨eG⟩ := hG; obtain ⟨eH⟩ := hH
    -- Diagonal cases: same class -> iso!
    · exact ⟨eG.symm.trans eH⟩
    · exact absurd (hsep_K3_K13 ⟨eG⟩ ⟨eH⟩ hext) id
    · exact absurd ((subIso (.refl) eG).mpr ((hSub2K2).mpr ((subIso (.refl) eH).mp h2K2_P4))) (not_sub_2K2_K3 hn)
    · exact absurd ((subIso (.refl) eG).mpr ((hSub2K2).mpr ((subIso (.refl) eH).mp h2K2_P3K2))) (not_sub_2K2_K3 hn)
    · exact absurd ((subIso (.refl) eH).mpr ((hSubP3).mp ((subIso (.refl) eG).mp hP3_K3))) (not_sub_P3_3K2 hn hn6H)
    · exact absurd (hsep_K3_K13 ⟨eH⟩ ⟨eG⟩ (fun s => (hext s).symm)) id
    · exact ⟨eG.symm.trans eH⟩
    · exact absurd ((subIso (.refl) eG).mpr ((hSub2K2).mpr ((subIso (.refl) eH).mp h2K2_P4))) (not_sub_2K2_K13 hn)
    · exact absurd ((subIso (.refl) eG).mpr ((hSub2K2).mpr ((subIso (.refl) eH).mp h2K2_P3K2))) (not_sub_2K2_K13 hn)
    · exact absurd ((subIso (.refl) eH).mpr ((hSubP3).mp ((subIso (.refl) eG).mp hP3_K13))) (not_sub_P3_3K2 hn hn6H)
    · exact absurd ((subIso (.refl) eH).mpr ((hSub2K2).mp ((subIso (.refl) eG).mp h2K2_P4))) (not_sub_2K2_K3 hn)
    · exact absurd ((subIso (.refl) eH).mpr ((hSub2K2).mp ((subIso (.refl) eG).mp h2K2_P4))) (not_sub_2K2_K13 hn)
    · exact ⟨eG.symm.trans eH⟩
    · exact absurd (hsep_P4_P3K2 ⟨eG⟩ ⟨eH⟩ hext) id
    · exact absurd ((subIso (.refl) eH).mpr ((hSubP3).mp ((subIso (.refl) eG).mp hP3_P4))) (not_sub_P3_3K2 hn hn6H)
    · exact absurd ((subIso (.refl) eH).mpr ((hSub2K2).mp ((subIso (.refl) eG).mp h2K2_P3K2))) (not_sub_2K2_K3 hn)
    · exact absurd ((subIso (.refl) eH).mpr ((hSub2K2).mp ((subIso (.refl) eG).mp h2K2_P3K2))) (not_sub_2K2_K13 hn)
    · exact absurd (hsep_P4_P3K2 ⟨eH⟩ ⟨eG⟩ (fun s => (hext s).symm)) id
    · exact ⟨eG.symm.trans eH⟩
    · exact absurd ((subIso (.refl) eH).mpr ((hSubP3).mp ((subIso (.refl) eG).mp hP3_P3K2))) (not_sub_P3_3K2 hn hn6H)
    · exact absurd ((subIso (.refl) eG).mpr ((hSubP3).mpr ((subIso (.refl) eH).mp hP3_K3))) (not_sub_P3_3K2 hn hn6G)
    · exact absurd ((subIso (.refl) eG).mpr ((hSubP3).mpr ((subIso (.refl) eH).mp hP3_K13))) (not_sub_P3_3K2 hn hn6G)
    · exact absurd ((subIso (.refl) eG).mpr ((hSubP3).mpr ((subIso (.refl) eH).mp hP3_P4))) (not_sub_P3_3K2 hn hn6G)
    · exact absurd ((subIso (.refl) eG).mpr ((hSubP3).mpr ((subIso (.refl) eH).mp hP3_P3K2))) (not_sub_P3_3K2 hn hn6G)
    · exact ⟨eG.symm.trans eH⟩

end OMA.P_mo_153208_R1_H2_R2_H1

theorem OMA.solution : OMA.R_mo_153208_R1_H2_R2.H1 := OMA.P_mo_153208_R1_H2_R2_H1.H1_proved
