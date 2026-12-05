import OMAStatements.S_arxiv_2305_02973

namespace M7Disproof

open OMA.S_arxiv_2305_02973

/-- The 21 edges of K_7 as ordered pairs (a, b) with a < b. -/
def edgeVerts (i : Fin 21) : Fin 7 × Fin 7 :=
  match i.val with
  | 0  => (0, 1) | 1  => (0, 2) | 2  => (0, 3) | 3  => (0, 4)
  | 4  => (0, 5) | 5  => (0, 6) | 6  => (1, 2) | 7  => (1, 3)
  | 8  => (1, 4) | 9  => (1, 5) | 10 => (1, 6) | 11 => (2, 3)
  | 12 => (2, 4) | 13 => (2, 5) | 14 => (2, 6) | 15 => (3, 4)
  | 16 => (3, 5) | 17 => (3, 6) | 18 => (4, 5) | 19 => (4, 6)
  | _  => (5, 6)

def edgeSet (i : Fin 21) : Finset (Fin 7) :=
  {(edgeVerts i).1, (edgeVerts i).2}

def edgeDisj (i j : Fin 21) : Bool :=
  let p := edgeVerts i
  let q := edgeVerts j
  (p.1 != q.1) && (p.1 != q.2) && (p.2 != q.1) && (p.2 != q.2)

private lemma edgeVerts_lt : ∀ i : Fin 21, (edgeVerts i).1 < (edgeVerts i).2 := by
  decide

private lemma edgeVerts_inj : ∀ i j : Fin 21, edgeVerts i = edgeVerts j → i = j := by
  decide

private lemma edgeVerts_surj :
    ∀ a b : Fin 7, a < b → ∃ i : Fin 21, edgeVerts i = (a, b) := by
  decide

private lemma edgeSet_card (i : Fin 21) : (edgeSet i).card = 2 := by
  exact Finset.card_pair (ne_of_lt (edgeVerts_lt i))

private lemma pair_eq_of_lt {α : Type*} [LinearOrder α] {a b c d : α}
    (hab : a < b) (hcd : c < d) (h : ({a, b} : Finset α) = {c, d}) :
    a = c ∧ b = d := by
  have ha : a = c ∨ a = d := by
    have : a ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_self a {b}
    simpa using this
  have hb : b = c ∨ b = d := by
    have : b ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simpa using this
  have hc : c = a ∨ c = b := by
    have : c ∈ ({a, b} : Finset α) := h.symm ▸ Finset.mem_insert_self c {d}
    simpa using this
  have hd : d = a ∨ d = b := by
    have : d ∈ ({a, b} : Finset α) := h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
    simpa using this
  constructor
  · rcases ha with rfl | rfl
    · rfl
    · rcases hc with hca | hcb
      · exact absurd (hca ▸ hcd) (lt_irrefl _)
      · exact absurd (lt_trans hab (hcb ▸ hcd)) (lt_irrefl _)
  · rcases hb with rfl | rfl
    · rcases hd with hda | hdb
      · exact absurd (lt_trans hab (hda ▸ hcd)) (lt_irrefl _)
      · exact absurd (hdb ▸ hcd) (lt_irrefl _)
    · rfl

private lemma edgeSet_injective : Function.Injective edgeSet := by
  intro i j hij
  have hlt := pair_eq_of_lt (edgeVerts_lt i) (edgeVerts_lt j) hij
  exact edgeVerts_inj i j (Prod.ext hlt.1 hlt.2)

private lemma edgeSet_disjoint_iff (i j : Fin 21) :
    Disjoint (edgeSet i) (edgeSet j) ↔ edgeDisj i j = true := by
  rw [Finset.disjoint_left]
  simp only [edgeSet, edgeDisj, Finset.mem_insert, Finset.mem_singleton, Bool.and_eq_true,
    bne_iff_ne]
  constructor
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro heq; exact h (Or.inl rfl) (Or.inl heq)
    · intro heq; exact h (Or.inl rfl) (Or.inr heq)
    · intro heq; exact h (Or.inr rfl) (Or.inl heq)
    · intro heq; exact h (Or.inr rfl) (Or.inr heq)
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ x (rfl | rfl) (hx | hx)
    · exact h1 hx
    · exact h2 hx
    · exact h3 hx
    · exact h4 hx

private lemma edgeSet_surj (e : Finset (Fin 7)) (he : e.card = 2) :
    ∃ i : Fin 21, edgeSet i = e := by
  rcases Finset.card_eq_two.mp he with ⟨x, y, hxy, rfl⟩
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · rcases edgeVerts_surj x y hlt with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    simp [edgeSet, hi]
  · rcases edgeVerts_surj y x hgt with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    simp [edgeSet, hi, Finset.pair_comm]

/-- Canonical representation of nonempty simplices of M_7. -/
inductive SId where
  | v (a : Fin 21)
  | e (a b : Fin 21)
  | t (a b c : Fin 21)
  deriving DecidableEq

def SId.valid : SId → Bool
  | .v _ => true
  | .e a b => Nat.blt a.val b.val && edgeDisj a b
  | .t a b c =>
      Nat.blt a.val b.val && Nat.blt b.val c.val &&
      edgeDisj a b && edgeDisj a c && edgeDisj b c

def SId.dim : SId → ℕ
  | .v _ => 0
  | .e _ _ => 1
  | .t _ _ _ => 2

def SId.dec : SId → Simplex
  | .v a => {edgeSet a}
  | .e a b => {edgeSet a, edgeSet b}
  | .t a b c => {edgeSet a, edgeSet b, edgeSet c}

private lemma SId.dec_card {x : SId} (hx : x.valid = true) :
    x.dec.card = x.dim + 1 := by
  cases x with
  | v a =>
    simp [SId.dec, SId.dim]
  | e a b =>
    simp only [SId.valid, Bool.and_eq_true, Nat.blt_eq] at hx
    have hne : edgeSet a ≠ edgeSet b := fun h =>
      Nat.ne_of_lt hx.1 (congrArg Fin.val (edgeSet_injective h))
    simp [SId.dec, SId.dim, Finset.card_pair hne]
  | t a b c =>
    simp only [SId.valid, Bool.and_eq_true, Nat.blt_eq] at hx
    have hab : edgeSet a ≠ edgeSet b := fun h =>
      Nat.ne_of_lt hx.1.1.1.1 (congrArg Fin.val (edgeSet_injective h))
    have hac : edgeSet a ≠ edgeSet c := fun h =>
      Nat.ne_of_lt (lt_trans hx.1.1.1.1 hx.1.1.1.2) (congrArg Fin.val (edgeSet_injective h))
    have hbc : edgeSet b ≠ edgeSet c := fun h =>
      Nat.ne_of_lt hx.1.1.1.2 (congrArg Fin.val (edgeSet_injective h))
    simp only [SId.dec, SId.dim]
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]

private lemma SId.dec_nonempty {x : SId} (hx : x.valid = true) : x.dec.Nonempty := by
  rw [← Finset.card_pos, SId.dec_card hx]
  omega

private lemma SId.dec_isSimplex {x : SId} (hx : x.valid = true) : IsSimplex x.dec := by
  cases x with
  | v a =>
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [SId.dec, Finset.mem_singleton] at he
      rw [he]
      exact edgeSet_card a
    · intro u hu v hv huv
      simp only [SId.dec, Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
      exact absurd (hu.trans hv.symm) huv
  | e a b =>
    simp only [SId.valid, Bool.and_eq_true, Nat.blt_eq] at hx
    have hdisj : Disjoint (edgeSet a) (edgeSet b) := (edgeSet_disjoint_iff a b).mpr hx.2
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [SId.dec, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> exact edgeSet_card _
    · intro u hu v hv huv
      simp only [SId.dec, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl huv
  | t a b c =>
    simp only [SId.valid, Bool.and_eq_true, Nat.blt_eq] at hx
    have hab : Disjoint (edgeSet a) (edgeSet b) := (edgeSet_disjoint_iff a b).mpr hx.1.1.2
    have hac : Disjoint (edgeSet a) (edgeSet c) := (edgeSet_disjoint_iff a c).mpr hx.1.2
    have hbc : Disjoint (edgeSet b) (edgeSet c) := (edgeSet_disjoint_iff b c).mpr hx.2
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [SId.dec, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> exact edgeSet_card _
    · intro u hu v hv huv
      simp only [SId.dec, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact hab
      · exact hac
      · exact hab.symm
      · exact absurd rfl huv
      · exact hbc
      · exact hac.symm
      · exact hbc.symm
      · exact absurd rfl huv

private lemma triple_eq_of_lt {a b c d e f : Fin 21}
    (hab : a.val < b.val) (hbc : b.val < c.val)
    (hde : d.val < e.val) (hef : e.val < f.val)
    (h : ({edgeSet a, edgeSet b, edgeSet c} : Simplex) = {edgeSet d, edgeSet e, edgeSet f}) :
    a = d ∧ b = e ∧ c = f := by
  have mem_lr : ∀ u : Fin 21, (u = a ∨ u = b ∨ u = c) ↔ (u = d ∨ u = e ∨ u = f) := by
    intro u
    have hu : edgeSet u ∈ ({edgeSet a, edgeSet b, edgeSet c} : Simplex) ↔
        edgeSet u ∈ ({edgeSet d, edgeSet e, edgeSet f} : Simplex) := by rw [h]
    simp only [Finset.mem_insert, Finset.mem_singleton, edgeSet_injective.eq_iff] at hu
    exact hu
  have ha := (mem_lr a).mp (Or.inl rfl)
  have hb := (mem_lr b).mp (Or.inr (Or.inl rfl))
  have hc := (mem_lr c).mp (Or.inr (Or.inr rfl))
  have hd := (mem_lr d).mpr (Or.inl rfl)
  have he := (mem_lr e).mpr (Or.inr (Or.inl rfl))
  have hf := (mem_lr f).mpr (Or.inr (Or.inr rfl))
  have h1 : a.val = d.val := by
    rcases ha with rfl | rfl | rfl <;> rcases hd with hda | hdb | hdc <;>
      simp only [Fin.ext_iff] at * <;> omega
  have h3 : c.val = f.val := by
    rcases hc with rfl | rfl | rfl <;> rcases hf with hfa | hfb | hfc <;>
      simp only [Fin.ext_iff] at * <;> omega
  have h2 : b.val = e.val := by
    rcases hb with rfl | rfl | rfl <;> rcases he with hea | heb | hec <;>
      simp only [Fin.ext_iff] at * <;> omega
  exact ⟨Fin.ext h1, Fin.ext h2, Fin.ext h3⟩

private lemma SId.dec_inj {x y : SId} (hx : x.valid = true) (hy : y.valid = true)
    (h : x.dec = y.dec) : x = y := by
  have hdim : x.dim = y.dim := by
    have hc := congrArg Finset.card h
    rw [SId.dec_card hx, SId.dec_card hy] at hc
    omega
  cases x with
  | v a =>
    cases y with
    | v a' =>
      simp only [SId.dec, Finset.singleton_inj] at h
      exact congrArg SId.v (edgeSet_injective h)
    | e _ _ => simp [SId.dim] at hdim
    | t _ _ _ => simp [SId.dim] at hdim
  | e a b =>
    cases y with
    | v _ => simp [SId.dim] at hdim
    | e a' b' =>
      simp only [SId.valid, Bool.and_eq_true, Nat.blt_eq] at hx hy
      simp only [SId.dec] at h
      have hmem : ∀ u : Fin 21, (u = a ∨ u = b) ↔ (u = a' ∨ u = b') := by
        intro u
        have hu : edgeSet u ∈ ({edgeSet a, edgeSet b} : Simplex) ↔
            edgeSet u ∈ ({edgeSet a', edgeSet b'} : Simplex) := by rw [h]
        simp only [Finset.mem_insert, Finset.mem_singleton, edgeSet_injective.eq_iff] at hu
        exact hu
      have hset : ({a, b} : Finset (Fin 21)) = {a', b'} := by
        ext u; simpa using hmem u
      have hp := pair_eq_of_lt (Fin.lt_def.mpr hx.1) (Fin.lt_def.mpr hy.1) hset
      rw [hp.1, hp.2]
    | t _ _ _ => simp [SId.dim] at hdim
  | t a b c =>
    cases y with
    | v _ => simp [SId.dim] at hdim
    | e _ _ => simp [SId.dim] at hdim
    | t a' b' c' =>
      simp only [SId.valid, Bool.and_eq_true, Nat.blt_eq] at hx hy
      have ht := triple_eq_of_lt hx.1.1.1.1 hx.1.1.1.2 hy.1.1.1.1 hy.1.1.1.2 h
      rw [ht.1, ht.2.1, ht.2.2]

private lemma isSimplex_card_le_three {σ : Simplex} (hσ : IsSimplex σ) : σ.card ≤ 3 := by
  have h1 : (σ.biUnion id).card = ∑ e ∈ σ, e.card := Finset.card_biUnion hσ.2
  have h2 : ∑ e ∈ σ, e.card = σ.card * 2 := by
    calc ∑ e ∈ σ, e.card = ∑ _e ∈ σ, 2 := Finset.sum_congr rfl fun e he => hσ.1 e he
      _ = σ.card * 2 := by simp
  have h3 : (σ.biUnion id).card ≤ 7 := by
    calc (σ.biUnion id).card ≤ (Finset.univ : Finset (Fin 7)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 7 := by simp
  omega

private lemma sort3_edges {a b c : Fin 21} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x y z : Fin 21, x.val < y.val ∧ y.val < z.val ∧
      ({edgeSet x, edgeSet y, edgeSet z} : Simplex) = {edgeSet a, edgeSet b, edgeSet c} := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
  rcases lt_or_gt_of_ne hac with h2 | h2 <;>
  rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact ⟨a, b, c, h1, h3, rfl⟩
  · exact ⟨a, c, b, h2, h3, by ext; simp; tauto⟩
  · exact absurd (lt_trans h1 h3) (not_lt.mpr (le_of_lt h2))
  · exact ⟨c, a, b, h2, h1, by ext; simp; tauto⟩
  · exact ⟨b, a, c, h1, h2, by ext; simp; tauto⟩
  · exact absurd (lt_trans h1 h2) (lt_asymm h3)
  · exact ⟨b, c, a, h3, h2, by ext; simp; tauto⟩
  · exact ⟨c, b, a, h3, h1, by ext; simp; tauto⟩

private lemma SId.dec_surj {σ : Simplex} (hσ : IsSimplex σ) (hne : σ.Nonempty) :
    ∃ x : SId, x.valid = true ∧ x.dec = σ := by
  have hle := isSimplex_card_le_three hσ
  have hpos := Finset.card_pos.mpr hne
  have hcases : σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · rcases Finset.card_eq_one.mp h1 with ⟨e1, rfl⟩
    rcases edgeSet_surj e1 (hσ.1 e1 (Finset.mem_singleton_self e1)) with ⟨a, ha⟩
    exact ⟨.v a, rfl, by simp [SId.dec, ha]⟩
  · rcases Finset.card_eq_two.mp h2 with ⟨e1, e2, he12, rfl⟩
    rcases edgeSet_surj e1 (hσ.1 e1 (by simp)) with ⟨a, rfl⟩
    rcases edgeSet_surj e2 (hσ.1 e2 (by simp)) with ⟨b, rfl⟩
    have hab : a ≠ b := fun h => he12 (congrArg edgeSet h)
    have hdisj : Disjoint (edgeSet a) (edgeSet b) :=
      hσ.2 (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
           (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) he12
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨.e a b, ?_, rfl⟩
      simp [SId.valid, Nat.blt_eq, Fin.lt_def.mp hlt, (edgeSet_disjoint_iff a b).mp hdisj]
    · refine ⟨.e b a, ?_, by simp [SId.dec, Finset.pair_comm]⟩
      simp [SId.valid, Nat.blt_eq, Fin.lt_def.mp hgt, (edgeSet_disjoint_iff b a).mp hdisj.symm]
  · rcases Finset.card_eq_three.mp h3 with ⟨e1, e2, e3, he12, he13, he23, rfl⟩
    rcases edgeSet_surj e1 (hσ.1 e1 (by simp)) with ⟨a, rfl⟩
    rcases edgeSet_surj e2 (hσ.1 e2 (by simp)) with ⟨b, rfl⟩
    rcases edgeSet_surj e3 (hσ.1 e3 (by simp)) with ⟨c, rfl⟩
    have hab : a ≠ b := fun h => he12 (congrArg edgeSet h)
    have hac : a ≠ c := fun h => he13 (congrArg edgeSet h)
    have hbc : b ≠ c := fun h => he23 (congrArg edgeSet h)
    rcases sort3_edges hab hac hbc with ⟨x, y, z, hxy, hyz, heq⟩
    have hσ' : IsSimplex ({edgeSet x, edgeSet y, edgeSet z} : Simplex) := heq.symm ▸ hσ
    have hne_xy : edgeSet x ≠ edgeSet y := fun h =>
      Nat.ne_of_lt hxy (congrArg Fin.val (edgeSet_injective h))
    have hne_xz : edgeSet x ≠ edgeSet z := fun h =>
      Nat.ne_of_lt (lt_trans hxy hyz) (congrArg Fin.val (edgeSet_injective h))
    have hne_yz : edgeSet y ≠ edgeSet z := fun h =>
      Nat.ne_of_lt hyz (congrArg Fin.val (edgeSet_injective h))
    have hx_mem : edgeSet x ∈ (({edgeSet x, edgeSet y, edgeSet z} : Simplex) : Set _) :=
      Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    have hy_mem : edgeSet y ∈ (({edgeSet x, edgeSet y, edgeSet z} : Simplex) : Set _) :=
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hz_mem : edgeSet z ∈ (({edgeSet x, edgeSet y, edgeSet z} : Simplex) : Set _) :=
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have dxy : edgeDisj x y = true :=
      (edgeSet_disjoint_iff x y).mp (hσ'.2 hx_mem hy_mem hne_xy)
    have dxz : edgeDisj x z = true :=
      (edgeSet_disjoint_iff x z).mp (hσ'.2 hx_mem hz_mem hne_xz)
    have dyz : edgeDisj y z = true :=
      (edgeSet_disjoint_iff y z).mp (hσ'.2 hy_mem hz_mem hne_yz)
    refine ⟨.t x y z, ?_, heq⟩
    simp [SId.valid, Nat.blt_eq, hxy, hyz, dxy, dxz, dyz]

/-- Explicit enumeration of valid simplices by dimension. -/
def allV : List SId :=
  (List.finRange 21).map SId.v

def allE : List SId :=
  (List.finRange 21).flatMap fun a =>
    (List.finRange 21).flatMap fun b =>
      if Nat.blt a.val b.val && edgeDisj a b then [SId.e a b] else []

def allT : List SId :=
  allE.flatMap fun s =>
    match s with
    | .e a b =>
        (List.finRange 21).flatMap fun c =>
          if Nat.blt b.val c.val && edgeDisj a c && edgeDisj b c then [SId.t a b c] else []
    | _ => []

def allDim : ℕ → List SId
  | 0 => allV
  | 1 => allE
  | 2 => allT
  | _ => []

def allSimp : List SId := allV ++ allE ++ allT

private lemma mem_allV (x : SId) : x ∈ allV ↔ x.valid = true ∧ x.dim = 0 := by
  cases x with
  | v a => simp [allV, SId.valid, SId.dim]
  | e _ _ => simp [allV, SId.dim]
  | t _ _ _ => simp [allV, SId.dim]

private lemma mem_allE (x : SId) : x ∈ allE ↔ x.valid = true ∧ x.dim = 1 := by
  cases x with
  | v _ =>
    simp only [allE, List.mem_flatMap, List.mem_finRange, true_and, SId.dim]
    constructor
    · rintro ⟨a, b, h⟩; split_ifs at h <;> simp at h
    · intro h; omega
  | e a b =>
    simp only [allE, List.mem_flatMap, List.mem_finRange, true_and, SId.valid, SId.dim, and_true]
    constructor
    · rintro ⟨a', b', h⟩
      split_ifs at h with hc
      · simp only [List.mem_singleton, SId.e.injEq] at h
        rw [h.1, h.2]
        exact hc
      · simp at h
    · intro h
      refine ⟨a, b, ?_⟩
      simp [h]
  | t _ _ _ =>
    simp only [allE, List.mem_flatMap, List.mem_finRange, true_and, SId.dim]
    constructor
    · rintro ⟨a, b, h⟩; split_ifs at h <;> simp at h
    · intro h; omega

private lemma mem_allT (x : SId) : x ∈ allT ↔ x.valid = true ∧ x.dim = 2 := by
  cases x with
  | v _ =>
    simp only [allT, List.mem_flatMap, SId.dim]
    constructor
    · rintro ⟨s, _, hs⟩
      cases s with
      | v _ => simp at hs
      | e a b =>
        simp only [List.mem_flatMap, List.mem_finRange, true_and] at hs
        rcases hs with ⟨c, hc⟩; split_ifs at hc <;> simp at hc
      | t _ _ _ => simp at hs
    · intro h; omega
  | e _ _ =>
    simp only [allT, List.mem_flatMap, SId.dim]
    constructor
    · rintro ⟨s, _, hs⟩
      cases s with
      | v _ => simp at hs
      | e a b =>
        simp only [List.mem_flatMap, List.mem_finRange, true_and] at hs
        rcases hs with ⟨c, hc⟩; split_ifs at hc <;> simp at hc
      | t _ _ _ => simp at hs
    · intro h; omega
  | t a b c =>
    simp only [allT, List.mem_flatMap, SId.valid, SId.dim, and_true]
    constructor
    · rintro ⟨s, hsE, hs⟩
      cases s with
      | v _ => simp at hs
      | e a' b' =>
        have hv : (SId.e a' b').valid = true := ((mem_allE (.e a' b')).mp hsE).1
        simp only [List.mem_flatMap, List.mem_finRange, true_and] at hs
        rcases hs with ⟨c', hc'⟩
        split_ifs at hc' with hcond
        · simp only [List.mem_singleton, SId.t.injEq] at hc'
          rw [hc'.1, hc'.2.1, hc'.2.2]
          simp only [SId.valid, Bool.and_eq_true] at hv hcond ⊢
          exact ⟨⟨⟨⟨hv.1, hcond.1.1⟩, hv.2⟩, hcond.1.2⟩, hcond.2⟩
        · simp at hc'
      | t _ _ _ => simp at hs
    · intro h
      simp only [Bool.and_eq_true] at h
      refine ⟨.e a b, (mem_allE (.e a b)).mpr ⟨by simp [SId.valid, h.1.1.1.1, h.1.1.2], rfl⟩, ?_⟩
      simp only [List.mem_flatMap, List.mem_finRange, true_and]
      refine ⟨c, ?_⟩
      simp [h.1.1.1.2, h.1.2, h.2]

private lemma mem_allSimp (x : SId) : x ∈ allSimp ↔ x.valid = true := by
  simp only [allSimp, List.mem_append, mem_allV, mem_allE, mem_allT]
  cases x <;> simp [SId.dim]

private lemma allV_nodup : allV.Nodup :=
  (List.nodup_finRange 21).map fun _ _ h => by cases h; rfl

private lemma allE_nodup : allE.Nodup := by
  rw [allE, List.nodup_flatMap]
  constructor
  · intro a _
    rw [List.nodup_flatMap]
    constructor
    · intro b _
      split_ifs <;> simp
    · exact (List.nodup_finRange 21).imp fun {b1 b2} hne x hx1 hx2 => by
        dsimp only at hx1 hx2
        split_ifs at hx1 <;> simp at hx1
        split_ifs at hx2 <;> simp at hx2
        exact hne (SId.e.inj (hx1.symm.trans hx2)).2
  · exact (List.nodup_finRange 21).imp fun {a1 a2} hne x hx1 hx2 => by
      simp only [List.mem_flatMap, List.mem_finRange, true_and] at hx1 hx2
      rcases hx1 with ⟨b1, hb1⟩
      rcases hx2 with ⟨b2, hb2⟩
      split_ifs at hb1 <;> simp at hb1
      split_ifs at hb2 <;> simp at hb2
      rw [hb1] at hb2
      cases hb2
      exact hne rfl

private lemma allT_nodup : allT.Nodup := by
  rw [allT, List.nodup_flatMap]
  constructor
  · intro s _
    cases s with
    | v _ => simp
    | e a b =>
      rw [List.nodup_flatMap]
      constructor
      · intro c _
        split_ifs <;> simp
      · exact (List.nodup_finRange 21).imp fun {c1 c2} hne x hx1 hx2 => by
          dsimp only at hx1 hx2
          split_ifs at hx1 <;> simp at hx1
          split_ifs at hx2 <;> simp at hx2
          exact hne (SId.t.inj (hx1.symm.trans hx2)).2.2
    | t _ _ _ => simp
  · exact allE_nodup.imp fun {s1 s2} hne x hx1 hx2 => by
      cases s1 with
      | v _ => simp at hx1
      | t _ _ _ => simp at hx1
      | e a1 b1 =>
        cases s2 with
        | v _ => simp at hx2
        | t _ _ _ => simp at hx2
        | e a2 b2 =>
          simp only [List.mem_flatMap, List.mem_finRange, true_and] at hx1 hx2
          rcases hx1 with ⟨c1, hc1⟩
          rcases hx2 with ⟨c2, hc2⟩
          split_ifs at hc1 <;> simp at hc1
          split_ifs at hc2 <;> simp at hc2
          rw [hc1] at hc2
          cases hc2
          exact hne rfl

private lemma allSimp_nodup : allSimp.Nodup := by
  rw [allSimp, List.nodup_append]
  refine ⟨?_, allT_nodup, ?_⟩
  · rw [List.nodup_append]
    refine ⟨allV_nodup, allE_nodup, ?_⟩
    intro x hxV y hyE hxy
    subst hxy
    have h0 := ((mem_allV x).mp hxV).2
    have h1 := ((mem_allE x).mp hyE).2
    omega
  · intro x hxVE y hyT hxy
    subst hxy
    have h2 := ((mem_allT x).mp hyT).2
    rcases List.mem_append.mp hxVE with hxV | hxE
    · have h0 := ((mem_allV x).mp hxV).2; omega
    · have h1 := ((mem_allE x).mp hxE).2; omega

private lemma allV_length : allV.length = 21 := by
  simp [allV]

private lemma allE_length : allE.length = 105 := by
  decide +kernel

private lemma allT_length : allT.length = 105 := by
  decide +kernel

private lemma allSimp_length : allSimp.length = 231 := by
  simp [allSimp, allV_length, allE_length, allT_length]

/-- Combinatorial validity, faces, endpoints, and topological ordering of a matching list. -/
def isValidPair : SId × SId → Bool
  | (.v a, .e x y) =>
      (SId.e x y).valid && ((a == x) || (a == y))
  | (.e a b, .t x y z) =>
      (SId.e a b).valid && (SId.t x y z).valid &&
      (((a == x) && (b == y)) || ((a == x) && (b == z)) || ((a == y) && (b == z)))
  | _ => false

def otherFaces : SId × SId → List SId
  | (.v a, .e x y) => if a == x then [.v y] else [.v x]
  | (.e a b, .t x y z) =>
      [SId.e x y, SId.e x z, SId.e y z].filter (· != SId.e a b)
  | _ => []

def isAcyclicOrder : List (SId × SId) → Bool
  | [] => true
  | p :: rest =>
      (otherFaces p).all (fun f => rest.all (fun q => q.1 != f)) &&
      isAcyclicOrder rest

def endpoints (L : List (SId × SId)) : List SId :=
  L.flatMap fun p => [p.1, p.2]

def isNodupBool : List SId → Bool
  | [] => true
  | x :: xs => xs.all (· != x) && isNodupBool xs

def toVF (L : List (SId × SId)) : Finset (Simplex × Simplex) :=
  (L.map fun p => (p.1.dec, p.2.dec)).toFinset

private lemma nodup_of_isNodupBool {l : List SId} (h : isNodupBool l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [isNodupBool, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 x hx rfl, ih h.2⟩

private lemma valid_of_isValidPair {p : SId × SId} (hp : isValidPair p = true) :
    p.1.valid = true ∧ p.2.valid = true ∧
    p.1.dec ⊂ p.2.dec ∧ p.2.dec.card = p.1.dec.card + 1 := by
  rcases p with ⟨s1, s2⟩
  cases s1 with
  | v a =>
    cases s2 with
    | v _ => simp [isValidPair] at hp
    | t _ _ _ => simp [isValidPair] at hp
    | e x y =>
      simp only [isValidPair, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
      have hv1 : (SId.v a).valid = true := rfl
      have hv2 : (SId.e x y).valid = true := hp.1
      have hsub : (SId.v a).dec ⊆ (SId.e x y).dec := by
        intro u hu
        simp only [SId.dec, Finset.mem_singleton] at hu
        rw [hu]
        rcases hp.2 with rfl | rfl <;> simp [SId.dec]
      have hcard : (SId.e x y).dec.card = (SId.v a).dec.card + 1 := by
        rw [SId.dec_card hv1, SId.dec_card hv2]; rfl
      have hssub : (SId.v a).dec ⊂ (SId.e x y).dec :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by
          have := congrArg Finset.card heq; omega⟩
      exact ⟨hv1, hv2, hssub, hcard⟩
  | e a b =>
    cases s2 with
    | v _ => simp [isValidPair] at hp
    | e _ _ => simp [isValidPair] at hp
    | t x y z =>
      simp only [isValidPair, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
      have hv1 : (SId.e a b).valid = true := hp.1.1
      have hv2 : (SId.t x y z).valid = true := hp.1.2
      have hsub : (SId.e a b).dec ⊆ (SId.t x y z).dec := by
        intro u hu
        simp only [SId.dec, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hp.2 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;>
          rcases hu with rfl | rfl <;> simp [SId.dec]
      have hcard : (SId.t x y z).dec.card = (SId.e a b).dec.card + 1 := by
        rw [SId.dec_card hv1, SId.dec_card hv2]; rfl
      have hssub : (SId.e a b).dec ⊂ (SId.t x y z).dec :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by
          have := congrArg Finset.card heq; omega⟩
      exact ⟨hv1, hv2, hssub, hcard⟩
  | t _ _ _ => simp [isValidPair] at hp

private lemma mem_otherFaces_of_step {p : SId × SId} {q : SId}
    (hp : isValidPair p = true) (hq : q.valid = true)
    (hsub : q.dec ⊆ p.2.dec) (hcard : q.dec.card = p.1.dec.card)
    (hne : q.dec ≠ p.1.dec) : q ∈ otherFaces p := by
  have hv := valid_of_isValidPair hp
  have hdim : q.dim = p.1.dim := by
    rw [SId.dec_card hq, SId.dec_card hv.1] at hcard; omega
  rcases p with ⟨s1, s2⟩
  cases s1 with
  | v a =>
    cases s2 with
    | v _ => simp [isValidPair] at hp
    | t _ _ _ => simp [isValidPair] at hp
    | e x y =>
      cases q with
      | e _ _ => simp [SId.dim] at hdim
      | t _ _ _ => simp [SId.dim] at hdim
      | v c =>
        simp only [isValidPair, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
        have hc : c = x ∨ c = y := by
          have := hsub (Finset.mem_singleton_self (edgeSet c))
          simp only [SId.dec, Finset.mem_insert, Finset.mem_singleton,
            edgeSet_injective.eq_iff] at this
          exact this
        have hca : c ≠ a := fun h => hne (by simp [SId.dec, h])
        simp only [otherFaces]
        split_ifs with hax
        · simp only [beq_iff_eq] at hax
          subst hax
          rcases hc with rfl | rfl
          · exact absurd rfl hca
          · simp
        · simp only [beq_iff_eq] at hax
          rcases hp.2 with rfl | rfl
          · exact absurd rfl hax
          · rcases hc with rfl | rfl
            · simp
            · exact absurd rfl hca
  | e a b =>
    cases s2 with
    | v _ => simp [isValidPair] at hp
    | e _ _ => simp [isValidPair] at hp
    | t x y z =>
      cases q with
      | v _ => simp [SId.dim] at hdim
      | t _ _ _ => simp [SId.dim] at hdim
      | e c d =>
        simp only [isValidPair, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
        have hxyz := hp.1.2
        simp only [SId.valid, Bool.and_eq_true, Nat.blt_eq] at hxyz hq
        have hc : c = x ∨ c = y ∨ c = z := by
          have := hsub (Finset.mem_insert_self (edgeSet c) {edgeSet d})
          simp only [SId.dec, Finset.mem_insert, Finset.mem_singleton,
            edgeSet_injective.eq_iff] at this
          exact this
        have hd : d = x ∨ d = y ∨ d = z := by
          have := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self (edgeSet d)))
          simp only [SId.dec, Finset.mem_insert, Finset.mem_singleton,
            edgeSet_injective.eq_iff] at this
          exact this
        have hcd_mem : SId.e c d ∈ [SId.e x y, SId.e x z, SId.e y z] := by
          rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl
          · omega
          · simp
          · simp
          · omega
          · omega
          · simp
          · omega
          · omega
          · omega
        have hqne : SId.e c d ≠ SId.e a b := fun h => hne (by rw [h])
        simp only [otherFaces, List.mem_filter, bne_iff_ne]
        exact ⟨hcd_mem, hqne⟩
  | t _ _ _ => simp [isValidPair] at hp

private lemma acyclic_lt {L : List (SId × SId)} (h : isAcyclicOrder L = true)
    {i j : Fin L.length} (hf : (L[j]).1 ∈ otherFaces (L[i])) (hne : (L[j]).1 ≠ (L[i]).1) :
    j.val < i.val := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons p rest ih =>
    simp only [isAcyclicOrder, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hne
      | succ j' =>
        have hf' : (rest[j']).1 ∈ otherFaces p := hf
        exact absurd rfl (h.1 _ hf' (rest[j']) (List.getElem_mem _))
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact Nat.zero_lt_succ _
      | succ j' =>
        have hf' : (rest[j']).1 ∈ otherFaces (rest[i']) := hf
        have hne' : (rest[j']).1 ≠ (rest[i']).1 := hne
        have hlt := ih h.2 hf' hne'
        exact Nat.succ_lt_succ hlt

private lemma endpoints_valid {L : List (SId × SId)} (hval : L.all isValidPair = true) :
    ∀ x ∈ endpoints L, x.valid = true := by
  simp only [List.all_eq_true] at hval
  intro x hx
  simp only [endpoints, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨p, hp, rfl | rfl⟩
  · exact (valid_of_isValidPair (hval p hp)).1
  · exact (valid_of_isValidPair (hval p hp)).2.1

private lemma pair_eq_of_shared_endpoint {L : List (SId × SId)} (hnod : (endpoints L).Nodup)
    {i j : Fin L.length}
    (h : (L[i]).1 = (L[j]).1 ∨ (L[i]).1 = (L[j]).2 ∨
         (L[i]).2 = (L[j]).1 ∨ (L[i]).2 = (L[j]).2) : i = j := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons p rest ih =>
    have hcons : endpoints (p :: rest) = p.1 :: p.2 :: endpoints rest := rfl
    rw [hcons, List.nodup_cons, List.nodup_cons] at hnod
    rcases hnod with ⟨hp1, hp2, hrest⟩
    have mem_ep : ∀ (k : Fin rest.length), (rest[k]).1 ∈ endpoints rest ∧ (rest[k]).2 ∈ endpoints rest := by
      intro k
      simp only [endpoints, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨⟨rest[k], List.getElem_mem _, Or.inl rfl⟩, ⟨rest[k], List.getElem_mem _, Or.inr rfl⟩⟩
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        have hj := mem_ep j'
        rcases h with heq | heq | heq | heq
        · exact absurd (List.mem_cons_of_mem p.2 (heq ▸ hj.1)) hp1
        · exact absurd (List.mem_cons_of_mem p.2 (heq ▸ hj.2)) hp1
        · exact absurd (heq ▸ hj.1) hp2
        · exact absurd (heq ▸ hj.2) hp2
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        have hi := mem_ep i'
        rcases h with heq | heq | heq | heq
        · exact absurd (List.mem_cons_of_mem p.2 (heq ▸ hi.1)) hp1
        · exact absurd (heq ▸ hi.1) hp2
        · exact absurd (List.mem_cons_of_mem p.2 (heq ▸ hi.2)) hp1
        · exact absurd (heq ▸ hi.2) hp2
      | succ j' =>
        exact congrArg Fin.succ (ih hrest h)

private lemma isDiscreteVectorField_toVF {L : List (SId × SId)}
    (hval : L.all isValidPair = true) (hnod : (endpoints L).Nodup) :
    IsDiscreteVectorField (toVF L) := by
  have hall := List.all_eq_true.mp hval
  constructor
  · intro p hp
    simp only [toVF, List.mem_toFinset, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hv := valid_of_isValidPair (hall q hq)
    exact ⟨SId.dec_isSimplex hv.1, SId.dec_isSimplex hv.2.1, hv.2.2.1, hv.2.2.2⟩
  · intro σ
    rw [Finset.card_le_one]
    intro p1 hp1 p2 hp2
    simp only [Finset.mem_filter, toVF, List.mem_toFinset, List.mem_map] at hp1 hp2
    rcases hp1 with ⟨⟨q1, hq1, rfl⟩, hσ1⟩
    rcases hp2 with ⟨⟨q2, hq2, rfl⟩, hσ2⟩
    rcases List.getElem_of_mem hq1 with ⟨i, hi, rfl⟩
    rcases List.getElem_of_mem hq2 with ⟨j, hj, rfl⟩
    have hv1 := valid_of_isValidPair (hall (L[i]) (List.getElem_mem hi))
    have hv2 := valid_of_isValidPair (hall (L[j]) (List.getElem_mem hj))
    have hshared : (L[i]).1 = (L[j]).1 ∨ (L[i]).1 = (L[j]).2 ∨
                   (L[i]).2 = (L[j]).1 ∨ (L[i]).2 = (L[j]).2 := by
      rcases hσ1 with h1 | h1 <;> rcases hσ2 with h2 | h2
      · exact Or.inl (SId.dec_inj hv1.1 hv2.1 (h1.trans h2.symm))
      · exact Or.inr (Or.inl (SId.dec_inj hv1.1 hv2.2.1 (h1.trans h2.symm)))
      · exact Or.inr (Or.inr (Or.inl (SId.dec_inj hv1.2.1 hv2.1 (h1.trans h2.symm))))
      · exact Or.inr (Or.inr (Or.inr (SId.dec_inj hv1.2.1 hv2.2.1 (h1.trans h2.symm))))
    have hij : (⟨i, hi⟩ : Fin L.length) = ⟨j, hj⟩ :=
      pair_eq_of_shared_endpoint hnod hshared
    have hEq : i = j := congrArg Fin.val hij
    subst hEq
    rfl

private lemma not_hasClosedPath_toVF {L : List (SId × SId)}
    (hval : L.all isValidPair = true) (hacyc : isAcyclicOrder L = true) :
    ¬ HasClosedPath (toVF L) := by
  have hall := List.all_eq_true.mp hval
  rintro ⟨k, α, β, hstep, hclosed⟩
  have hmem : ∀ m ≤ k, ∃ i : Fin L.length, α m = (L[i]).1.dec ∧ β m = (L[i]).2.dec := by
    intro m hm
    have hVF := (hstep m hm).1
    simp only [toVF, List.mem_toFinset, List.mem_map] at hVF
    rcases hVF with ⟨q, hq, hqeq⟩
    rcases List.getElem_of_mem hq with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, (Prod.mk.inj hqeq).1.symm, (Prod.mk.inj hqeq).2.symm⟩
  choose idx hidx using fun (m : Fin (k + 1)) => hmem m.val (Nat.lt_succ_iff.mp m.isLt)
  let f : ℕ → Fin L.length := fun m =>
    if hm : m ≤ k then idx ⟨m, Nat.lt_succ_of_le hm⟩ else idx ⟨0, Nat.zero_lt_succ k⟩
  have hf_eq : ∀ m ≤ k + 1, α m = (L[f m]).1.dec := by
    intro m hm
    by_cases hmk : m ≤ k
    · simp only [f, dif_pos hmk]
      exact (hidx ⟨m, Nat.lt_succ_of_le hmk⟩).1
    · have hm1 : m = k + 1 := by omega
      subst hm1
      simp only [f, dif_neg (by omega : ¬ k + 1 ≤ k)]
      rw [hclosed]
      exact (hidx ⟨0, Nat.zero_lt_succ k⟩).1
  have hdec : ∀ m ≤ k, (f (m + 1)).val < (f m).val := by
    intro m hm
    have hsm := hstep m hm
    have hfm : α m = (L[f m]).1.dec ∧ β m = (L[f m]).2.dec := by
      simp only [f, dif_pos hm]
      exact hidx ⟨m, Nat.lt_succ_of_le hm⟩
    have hfm1 : α (m + 1) = (L[f (m + 1)]).1.dec := hf_eq (m + 1) (by omega)
    have hp := hall (L[f m]) (List.getElem_mem _)
    have hq := (valid_of_isValidPair (hall (L[f (m + 1)]) (List.getElem_mem _))).1
    have hsub : (L[f (m + 1)]).1.dec ⊆ (L[f m]).2.dec := by
      rw [← hfm1, ← hfm.2]; exact hsm.2.1
    have hcard : (L[f (m + 1)]).1.dec.card = (L[f m]).1.dec.card := by
      rw [← hfm1, ← hfm.1]; exact hsm.2.2.1
    have hne_dec : (L[f (m + 1)]).1.dec ≠ (L[f m]).1.dec := by
      rw [← hfm1, ← hfm.1]; exact hsm.2.2.2
    have hof : (L[f (m + 1)]).1 ∈ otherFaces (L[f m]) :=
      mem_otherFaces_of_step hp hq hsub hcard hne_dec
    have hne : (L[f (m + 1)]).1 ≠ (L[f m]).1 := fun heq => hne_dec (congrArg SId.dec heq)
    exact acyclic_lt hacyc hof hne
  have hchain : ∀ m ≤ k + 1, (f m).val + m ≤ (f 0).val := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_le : m ≤ k := by omega
      have h1 := ih (by omega)
      have h2 := hdec m hm_le
      omega
  have hbot := hchain (k + 1) le_rfl
  have htop : f (k + 1) = f 0 := by
    simp only [f, dif_neg (by omega : ¬ k + 1 ≤ k), dif_pos (Nat.zero_le k)]
  rw [htop] at hbot
  omega

private lemma isGradient_toVF {L : List (SId × SId)}
    (hval : L.all isValidPair = true) (hnod : (endpoints L).Nodup)
    (hacyc : isAcyclicOrder L = true) : IsGradient (toVF L) :=
  ⟨isDiscreteVectorField_toVF hval hnod, not_hasClosedPath_toVF hval hacyc⟩

private lemma isCritical_toVF_iff {L : List (SId × SId)} (hval : L.all isValidPair = true)
    (σ : Simplex) :
    IsCritical (toVF L) σ ↔ σ.Nonempty ∧ ∀ x ∈ endpoints L, x.dec ≠ σ := by
  have hall := List.all_eq_true.mp hval
  have hno_empty : (∅, σ) ∉ toVF L := by
    simp only [toVF, List.mem_toFinset, List.mem_map, not_exists, not_and]
    intro q hq heq
    have hv := (valid_of_isValidPair (hall q hq)).1
    have hne := SId.dec_nonempty hv
    have h1 : q.1.dec = ∅ := (Prod.mk.inj heq).1
    rw [h1] at hne
    exact Finset.not_nonempty_empty hne
  simp only [IsCritical, hno_empty, and_false, or_false]
  refine and_congr_right fun _ => ?_
  simp only [toVF, List.mem_toFinset, List.mem_map, endpoints, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro h x ⟨q, hq, rfl | rfl⟩
    · exact (h (q.1.dec, q.2.dec) ⟨q, hq, rfl⟩).1
    · exact (h (q.1.dec, q.2.dec) ⟨q, hq, rfl⟩).2
  · rintro h p ⟨q, hq, rfl⟩
    exact ⟨h q.1 ⟨q, hq, Or.inl rfl⟩, h q.2 ⟨q, hq, Or.inr rfl⟩⟩

private lemma numCrit_toVF {L : List (SId × SId)}
    (hval : L.all isValidPair = true) (hnod : (endpoints L).Nodup) :
    numCrit (toVF L) = 231 - (endpoints L).length := by
  let C : Finset SId := allSimp.toFinset \ (endpoints L).toFinset
  have hset : {σ : Simplex | IsSimplex σ ∧ IsCritical (toVF L) σ} =
      (C.image SId.dec : Set Simplex) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, C, Finset.mem_sdiff,
      List.mem_toFinset, mem_allSimp, isCritical_toVF_iff hval]
    constructor
    · rintro ⟨hσ, hne, hfree⟩
      rcases SId.dec_surj hσ hne with ⟨x, hxv, rfl⟩
      exact ⟨x, ⟨hxv, fun hx => hfree x hx rfl⟩, rfl⟩
    · rintro ⟨x, ⟨hxv, hnot⟩, rfl⟩
      refine ⟨SId.dec_isSimplex hxv, SId.dec_nonempty hxv, fun y hy heq => ?_⟩
      have hyv := endpoints_valid hval y hy
      exact hnot (SId.dec_inj hyv hxv heq ▸ hy)
  have hinj : Set.InjOn SId.dec (C : Set SId) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, C, Finset.mem_sdiff, List.mem_toFinset, mem_allSimp] at hx hy
    exact SId.dec_inj hx.1 hy.1 hxy
  have hsub : (endpoints L).toFinset ⊆ allSimp.toFinset := by
    intro x hx
    simp only [List.mem_toFinset, mem_allSimp] at hx ⊢
    exact endpoints_valid hval x hx
  have hcard_all : allSimp.toFinset.card = 231 := by
    rw [List.toFinset_card_of_nodup allSimp_nodup, allSimp_length]
  have hcard_ep : (endpoints L).toFinset.card = (endpoints L).length :=
    List.toFinset_card_of_nodup hnod
  have hcard_C : C.card + (endpoints L).toFinset.card = allSimp.toFinset.card :=
    Finset.card_sdiff_add_card_eq_card hsub
  rw [numCrit, hset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]
  omega

private lemma numCritDim_toVF {L : List (SId × SId)}
    (hval : L.all isValidPair = true) (hnod : (endpoints L).Nodup)
    (d : ℕ) (hd : d ≤ 2) :
    numCritDim (toVF L) d =
      (allDim d).length - ((endpoints L).filter (fun x => x.dim == d)).length := by
  have hallD_mem : ∀ x : SId, x ∈ allDim d ↔ x.valid = true ∧ x.dim = d := by
    match d, hd with
    | 0, _ => exact mem_allV
    | 1, _ => exact mem_allE
    | 2, _ => exact mem_allT
  have hallD_nodup : (allDim d).Nodup := by
    match d, hd with
    | 0, _ => exact allV_nodup
    | 1, _ => exact allE_nodup
    | 2, _ => exact allT_nodup
  let U : List SId := (endpoints L).filter (fun x => x.dim == d)
  let C : Finset SId := (allDim d).toFinset \ U.toFinset
  have hset : {σ : Simplex | IsSimplex σ ∧ σ.card = d + 1 ∧ IsCritical (toVF L) σ} =
      (C.image SId.dec : Set Simplex) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, C, U, Finset.mem_sdiff,
      List.mem_toFinset, List.mem_filter, beq_iff_eq, hallD_mem, isCritical_toVF_iff hval]
    constructor
    · rintro ⟨hσ, hcard, hne, hfree⟩
      rcases SId.dec_surj hσ hne with ⟨x, hxv, rfl⟩
      have hxd : x.dim = d := by rw [SId.dec_card hxv] at hcard; omega
      exact ⟨x, ⟨⟨hxv, hxd⟩, fun h => hfree x h.1 rfl⟩, rfl⟩
    · rintro ⟨x, ⟨⟨hxv, hxd⟩, hnot⟩, rfl⟩
      refine ⟨SId.dec_isSimplex hxv, by rw [SId.dec_card hxv, hxd], SId.dec_nonempty hxv, ?_⟩
      intro y hy heq
      have hyv := endpoints_valid hval y hy
      have hyx : y = x := SId.dec_inj hyv hxv heq
      exact hnot ⟨hyx ▸ hy, hxd⟩
  have hinj : Set.InjOn SId.dec (C : Set SId) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, C, Finset.mem_sdiff, List.mem_toFinset, hallD_mem] at hx hy
    exact SId.dec_inj hx.1.1 hy.1.1 hxy
  have hsub : U.toFinset ⊆ (allDim d).toFinset := by
    intro x hx
    simp only [U, List.mem_toFinset, List.mem_filter, beq_iff_eq, hallD_mem] at hx ⊢
    exact ⟨endpoints_valid hval x hx.1, hx.2⟩
  have hU_nodup : U.Nodup := hnod.filter _
  have hcard_D : (allDim d).toFinset.card = (allDim d).length :=
    List.toFinset_card_of_nodup hallD_nodup
  have hcard_U : U.toFinset.card = U.length :=
    List.toFinset_card_of_nodup hU_nodup
  have hcard_C : C.card + U.toFinset.card = (allDim d).toFinset.card :=
    Finset.card_sdiff_add_card_eq_card hsub
  rw [hcard_D, hcard_U] at hcard_C
  dsimp only [U] at hcard_C
  rw [numCritDim, hset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]
  omega

/-- Concrete 104-pair gradient vector field W on M_7 with 23 critical simplices (1, 1, 21),
    ordered topologically with a (1, 2)-pair first so W.tail has 25 critical simplices (1, 2, 22). -/
def wList : List (SId × SId) := [
  (.e 16 19, .t 0 16 19), (.e 17 18, .t 0 17 18), (.e 12 17, .t 0 12 17), (.e 13 17, .t 0 13 17),
  (.e 3 10, .t 3 10 11), (.e 3 9, .t 3 9 11), (.e 11 18, .t 0 11 18), (.e 14 18, .t 0 14 18),
  (.e 4 10, .t 4 10 11), (.e 13 15, .t 0 13 15), (.e 13 19, .t 0 13 19), (.e 4 8, .t 4 8 11),
  (.e 2 9, .t 2 9 12), (.e 5 8, .t 5 8 11), (.e 5 9, .t 5 9 11), (.e 11 19, .t 0 11 19),
  (.e 12 16, .t 0 12 16), (.e 12 20, .t 0 12 20), (.e 14 15, .t 0 14 15), (.e 15 20, .t 0 15 20),
  (.v 11, .e 0 11), (.v 12, .e 0 12), (.v 13, .e 0 13), (.v 14, .e 0 14),
  (.v 15, .e 0 15), (.v 16, .e 0 16), (.v 17, .e 0 17), (.v 18, .e 0 18),
  (.v 19, .e 0 19), (.v 20, .e 0 20), (.e 9 17, .t 9 12 17), (.e 5 18, .t 5 11 18),
  (.e 5 12, .t 5 9 12), (.e 4 19, .t 4 11 19), (.e 9 19, .t 9 11 19), (.e 7 20, .t 7 12 20),
  (.e 2 20, .t 2 12 20), (.e 1 20, .t 1 15 20), (.e 6 20, .t 6 15 20), (.v 3, .e 3 11),
  (.v 4, .e 4 11), (.v 5, .e 5 11), (.v 8, .e 8 11), (.v 9, .e 9 11),
  (.v 10, .e 10 11), (.v 2, .e 2 12), (.v 7, .e 7 12), (.v 1, .e 1 15),
  (.v 6, .e 6 15), (.e 5 7, .t 5 7 12), (.e 5 16, .t 5 12 16), (.e 2 19, .t 2 9 19),
  (.e 1 7, .t 1 7 20), (.e 2 6, .t 2 6 20), (.e 8 16, .t 5 8 16), (.e 2 13, .t 2 13 19),
  (.e 6 19, .t 2 6 19), (.e 6 16, .t 6 16 19), (.e 4 6, .t 4 6 19), (.e 4 15, .t 4 6 15),
  (.e 10 15, .t 4 10 15), (.e 4 14, .t 4 14 15), (.e 1 10, .t 1 10 15), (.e 10 13, .t 10 13 15),
  (.e 8 14, .t 4 8 14), (.e 3 13, .t 3 10 13), (.e 2 10, .t 2 10 13), (.e 14 16, .t 8 14 16),
  (.e 3 17, .t 3 13 17), (.e 10 12, .t 2 10 12), (.e 10 16, .t 10 12 16), (.e 4 12, .t 4 10 12),
  (.e 1 16, .t 1 10 16), (.e 4 17, .t 4 12 17), (.e 4 7, .t 4 7 12), (.e 6 17, .t 4 6 17),
  (.e 8 17, .t 4 8 17), (.e 7 14, .t 4 7 14), (.e 7 19, .t 4 7 19), (.e 7 13, .t 7 13 19),
  (.e 1 19, .t 1 7 19), (.e 5 13, .t 5 7 13), (.e 1 9, .t 1 9 19), (.e 5 15, .t 5 13 15),
  (.e 8 13, .t 5 8 13), (.e 9 15, .t 1 9 15), (.e 5 6, .t 5 6 15), (.e 2 8, .t 2 8 13),
  (.e 9 14, .t 9 14 15), (.e 8 20, .t 2 8 20), (.e 3 14, .t 3 9 14), (.e 2 14, .t 2 9 14),
  (.e 11 20, .t 8 11 20), (.e 1 8, .t 1 8 20), (.e 3 16, .t 3 14 16), (.e 3 7, .t 3 7 14),
  (.e 2 18, .t 2 14 18), (.e 1 17, .t 1 8 17), (.e 3 6, .t 3 6 16), (.e 3 20, .t 3 7 20),
  (.e 6 18, .t 2 6 18), (.e 10 18, .t 2 10 18), (.e 1 18, .t 1 10 18), (.e 7 18, .t 1 7 18)
]

def vList : List (SId × SId) := wList.tail

private lemma all_tail {α : Type*} {p : α → Bool} {L : List α}
    (h : L.all p = true) : L.tail.all p = true := by
  cases L with
  | nil => rfl
  | cons _ _ =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact h.2

private lemma endpoints_nodup_tail {L : List (SId × SId)}
    (h : (endpoints L).Nodup) : (endpoints L.tail).Nodup := by
  cases L with
  | nil => exact List.nodup_nil
  | cons x xs =>
    have hc : endpoints (x :: xs) = x.1 :: x.2 :: endpoints xs := rfl
    rw [hc, List.nodup_cons, List.nodup_cons] at h
    exact h.2.2

private lemma acyclic_tail {L : List (SId × SId)}
    (h : isAcyclicOrder L = true) : isAcyclicOrder L.tail = true := by
  cases L with
  | nil => rfl
  | cons _ _ =>
    simp only [isAcyclicOrder, Bool.and_eq_true] at h
    exact h.2

private lemma wList_valid : wList.all isValidPair = true := by decide +kernel
private lemma wList_nodup_bool : isNodupBool (endpoints wList) = true := by decide +kernel
private lemma wList_acyclic : isAcyclicOrder wList = true := by decide +kernel

private lemma wList_nodup : (endpoints wList).Nodup :=
  nodup_of_isNodupBool wList_nodup_bool

private lemma vList_valid : vList.all isValidPair = true := all_tail wList_valid
private lemma vList_nodup : (endpoints vList).Nodup := endpoints_nodup_tail wList_nodup
private lemma vList_acyclic : isAcyclicOrder vList = true := acyclic_tail wList_acyclic

private lemma wList_ep_len : (endpoints wList).length = 208 := by decide +kernel
private lemma vList_ep_len : (endpoints vList).length = 206 := by decide +kernel
private lemma vList_ep_d0 : ((endpoints vList).filter (fun x => x.dim == 0)).length = 20 := by decide +kernel
private lemma vList_ep_d1 : ((endpoints vList).filter (fun x => x.dim == 1)).length = 103 := by decide +kernel
private lemma vList_ep_d2 : ((endpoints vList).filter (fun x => x.dim == 2)).length = 83 := by decide +kernel

theorem not_main :
    ¬ (∀ V : Finset (Simplex × Simplex), IsGradient V →
        numCritDim V 2 = 22 → numCritDim V 1 = 2 → numCritDim V 0 = 1 → IsOptimal V) := by
  intro hConj
  have hGradW : IsGradient (toVF wList) :=
    isGradient_toVF wList_valid wList_nodup wList_acyclic
  have hGradV : IsGradient (toVF vList) :=
    isGradient_toVF vList_valid vList_nodup vList_acyclic
  have hV2 : numCritDim (toVF vList) 2 = 22 := by
    rw [numCritDim_toVF vList_valid vList_nodup 2 (by omega), allDim, allT_length, vList_ep_d2]
  have hV1 : numCritDim (toVF vList) 1 = 2 := by
    rw [numCritDim_toVF vList_valid vList_nodup 1 (by omega), allDim, allE_length, vList_ep_d1]
  have hV0 : numCritDim (toVF vList) 0 = 1 := by
    rw [numCritDim_toVF vList_valid vList_nodup 0 (by omega), allDim, allV_length, vList_ep_d0]
  have hOptV : IsOptimal (toVF vList) := hConj (toVF vList) hGradV hV2 hV1 hV0
  have hle : numCrit (toVF vList) ≤ numCrit (toVF wList) := hOptV.2 (toVF wList) hGradW
  rw [numCrit_toVF vList_valid vList_nodup, vList_ep_len,
      numCrit_toVF wList_valid wList_nodup, wList_ep_len] at hle
  omega

end M7Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2305_02973.main) :=
  M7Disproof.not_main
