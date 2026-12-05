import OMAStatements.S_arxiv_2302_00031

namespace GnGadget

open scoped Classical

abbrev GConfig (n : ℕ) : Type := (Fin n → Bool) × (Fin (n - 1) → Bool)

def gadgetGraph {n : ℕ} (c : GConfig n) : SimpleGraph (Option (Fin n)) where
  Adj x y := match x, y with
    | none, some i => c.1 i = true
    | some i, none => c.1 i = true
    | some i, some j => ∃ k : Fin (n - 1), c.2 k = true ∧
        ((i.val = k.val ∧ j.val = k.val + 1) ∨ (j.val = k.val ∧ i.val = k.val + 1))
    | none, none => False
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp at h ⊢
    · exact h
    · exact h
    · obtain ⟨k, hk, h1 | h2⟩ := h <;> exact ⟨k, hk, by tauto⟩⟩
  loopless := ⟨fun x h => by
    cases x <;> simp at h
    obtain ⟨k, _, h1, h2⟩ := h; omega⟩

noncomputable def classifyG {n : ℕ} (hn : 1 ≤ n) (c : GConfig n) : Fin 5 :=
  let ab := (gadgetGraph c).Reachable none (some ⟨0, hn⟩)
  let ac := (gadgetGraph c).Reachable none (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
  let bc := (gadgetGraph c).Reachable (some ⟨0, hn⟩) (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
  if ab ∧ ac then 0 else if ab then 1 else if ac then 2 else if bc then 3 else 4

noncomputable def pState (n : ℕ) (hn : 1 ≤ n) (s : Fin 5) : ℝ :=
  ((Finset.univ.filter fun cfg : GConfig n => classifyG hn cfg = s).card : ℝ) /
    (2 : ℝ) ^ (2 * n - 1)

lemma card_gConfig (n : ℕ) (hn : 1 ≤ n) : Fintype.card (GConfig n) = 2 ^ (2 * n - 1) := by
  simp only [GConfig, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← pow_add]
  congr 1
  omega

theorem pState_nonneg {n : ℕ} (hn : 1 ≤ n) (s : Fin 5) : 0 ≤ pState n hn s := by
  unfold pState
  positivity

theorem pState_sum {n : ℕ} (hn : 1 ≤ n) : ∑ s : Fin 5, pState n hn s = 1 := by
  unfold pState
  rw [← Finset.sum_div]
  have hsum :
      (∑ s : Fin 5, ((Finset.univ.filter fun cfg : GConfig n =>
        classifyG hn cfg = s).card : ℝ)) = (2 : ℝ) ^ (2 * n - 1) := by
    have hnat :
        ∑ s : Fin 5, (Finset.univ.filter fun cfg : GConfig n => classifyG hn cfg = s).card =
          2 ^ (2 * n - 1) := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := classifyG hn)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
        Finset.card_univ, card_gConfig n hn]
    exact_mod_cast hnat
  rw [hsum, div_self (by positivity)]

/-! ### Reversal involution -/

def revConfig {n : ℕ} (c : GConfig n) : GConfig n :=
  (c.1 ∘ Fin.rev, c.2 ∘ Fin.rev)

lemma revConfig_revConfig {n : ℕ} (c : GConfig n) : revConfig (revConfig c) = c := by
  ext i <;> simp [revConfig]

def revEquiv (n : ℕ) : GConfig n ≃ GConfig n where
  toFun := revConfig
  invFun := revConfig
  left_inv := revConfig_revConfig
  right_inv := revConfig_revConfig

lemma gadgetGraph_adj_rev_imp {n : ℕ} (c : GConfig n) {x y : Option (Fin n)}
    (h : (gadgetGraph c).Adj x y) :
    (gadgetGraph (revConfig c)).Adj (x.map Fin.rev) (y.map Fin.rev) := by
  cases x with
  | none =>
    cases y with
    | none => exact h
    | some j => simpa [gadgetGraph, revConfig] using h
  | some i =>
    cases y with
    | none => simpa [gadgetGraph, revConfig] using h
    | some j =>
      obtain ⟨k, hk, ⟨hi, hj⟩ | ⟨hj, hi⟩⟩ := h
      · refine ⟨Fin.rev k, by simpa [revConfig] using hk, Or.inr ?_⟩
        simp only [Fin.val_rev]
        have hklt : k.val < n - 1 := k.isLt
        have hilt : i.val < n := i.isLt
        have hjlt : j.val < n := j.isLt
        omega
      · refine ⟨Fin.rev k, by simpa [revConfig] using hk, Or.inl ?_⟩
        simp only [Fin.val_rev]
        have hklt : k.val < n - 1 := k.isLt
        have hilt : i.val < n := i.isLt
        have hjlt : j.val < n := j.isLt
        omega

lemma gadgetGraph_adj_rev {n : ℕ} (c : GConfig n) (x y : Option (Fin n)) :
    (gadgetGraph (revConfig c)).Adj (x.map Fin.rev) (y.map Fin.rev) ↔ (gadgetGraph c).Adj x y := by
  constructor
  · intro h
    have h' := gadgetGraph_adj_rev_imp (revConfig c) h
    have hcomp : Fin.rev ∘ Fin.rev = (id : Fin n → Fin n) := funext Fin.rev_rev
    simpa [revConfig_revConfig, Option.map_map, hcomp] using h'
  · exact gadgetGraph_adj_rev_imp c

def revHom {n : ℕ} (c : GConfig n) : gadgetGraph c →g gadgetGraph (revConfig c) where
  toFun := Option.map Fin.rev
  map_rel' := gadgetGraph_adj_rev_imp c

lemma gadgetGraph_reachable_rev {n : ℕ} (c : GConfig n) (x y : Option (Fin n)) :
    (gadgetGraph (revConfig c)).Reachable (x.map Fin.rev) (y.map Fin.rev) ↔
      (gadgetGraph c).Reachable x y := by
  constructor
  · intro h
    have h' := h.map (revHom (revConfig c))
    have hcomp : Fin.rev ∘ Fin.rev = (id : Fin n → Fin n) := funext Fin.rev_rev
    simpa [revHom, revConfig_revConfig, Option.map_map, hcomp] using h'
  · intro h
    exact h.map (revHom c)

lemma fin_rev_zero {n : ℕ} (hn : 1 ≤ n) :
    Fin.rev ⟨0, hn⟩ = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  ext
  simp [Fin.val_rev]

lemma fin_rev_last {n : ℕ} (hn : 1 ≤ n) :
    Fin.rev ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = ⟨0, hn⟩ := by
  ext
  simp [Fin.val_rev]
  omega

lemma reachable_rev_zero {n : ℕ} (hn : 1 ≤ n) (c : GConfig n) :
    (gadgetGraph (revConfig c)).Reachable none (some ⟨0, hn⟩) ↔
      (gadgetGraph c).Reachable none (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
  have h := gadgetGraph_reachable_rev c none (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
  simpa [Option.map, fin_rev_last hn] using h

lemma reachable_rev_last {n : ℕ} (hn : 1 ≤ n) (c : GConfig n) :
    (gadgetGraph (revConfig c)).Reachable none (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ↔
      (gadgetGraph c).Reachable none (some ⟨0, hn⟩) := by
  have h := gadgetGraph_reachable_rev c none (some ⟨0, hn⟩)
  simpa [Option.map, fin_rev_zero hn] using h

lemma classifyG_eq_zero {n : ℕ} (hn : 1 ≤ n) (c : GConfig n) :
    classifyG hn c = 0 ↔
      (gadgetGraph c).Reachable none (some ⟨0, hn⟩) ∧
      (gadgetGraph c).Reachable none (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
  unfold classifyG
  by_cases h1 : (gadgetGraph c).Reachable none (some ⟨0, hn⟩) <;>
    by_cases h2 : (gadgetGraph c).Reachable none (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) <;>
    by_cases h3 : (gadgetGraph c).Reachable (some ⟨0, hn⟩)
      (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) <;>
    simp [h1, h2, h3]

lemma classifyG_eq_one {n : ℕ} (hn : 1 ≤ n) (c : GConfig n) :
    classifyG hn c = 1 ↔
      (gadgetGraph c).Reachable none (some ⟨0, hn⟩) ∧
      ¬ (gadgetGraph c).Reachable none (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
  unfold classifyG
  by_cases h1 : (gadgetGraph c).Reachable none (some ⟨0, hn⟩) <;>
    by_cases h2 : (gadgetGraph c).Reachable none (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) <;>
    by_cases h3 : (gadgetGraph c).Reachable (some ⟨0, hn⟩)
      (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) <;>
    simp [h1, h2, h3]

lemma classifyG_eq_two {n : ℕ} (hn : 1 ≤ n) (c : GConfig n) :
    classifyG hn c = 2 ↔
      ¬ (gadgetGraph c).Reachable none (some ⟨0, hn⟩) ∧
      (gadgetGraph c).Reachable none (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
  unfold classifyG
  by_cases h1 : (gadgetGraph c).Reachable none (some ⟨0, hn⟩) <;>
    by_cases h2 : (gadgetGraph c).Reachable none (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) <;>
    by_cases h3 : (gadgetGraph c).Reachable (some ⟨0, hn⟩)
      (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) <;>
    simp [h1, h2, h3]

lemma classifyG_eq_three {n : ℕ} (hn : 1 ≤ n) (c : GConfig n) :
    classifyG hn c = 3 ↔
      ¬ (gadgetGraph c).Reachable none (some ⟨0, hn⟩) ∧
      ¬ (gadgetGraph c).Reachable none (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ∧
      (gadgetGraph c).Reachable (some ⟨0, hn⟩)
        (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
  unfold classifyG
  by_cases h1 : (gadgetGraph c).Reachable none (some ⟨0, hn⟩) <;>
    by_cases h2 : (gadgetGraph c).Reachable none (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) <;>
    by_cases h3 : (gadgetGraph c).Reachable (some ⟨0, hn⟩)
      (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) <;>
    simp [h1, h2, h3]

lemma classifyG_rev_one {n : ℕ} (hn : 1 ≤ n) (c : GConfig n) :
    classifyG hn (revConfig c) = 1 ↔ classifyG hn c = 2 := by
  rw [classifyG_eq_one, classifyG_eq_two, reachable_rev_zero hn, reachable_rev_last hn, and_comm]

lemma classifyG_eq_one_iff_rev_eq_two {n : ℕ} (hn : 1 ≤ n) (c : GConfig n) :
    classifyG hn c = 1 ↔ classifyG hn (revConfig c) = 2 := by
  have h := classifyG_rev_one hn (revConfig c)
  rwa [revConfig_revConfig] at h

theorem pState_1_eq_2 {n : ℕ} (hn : 1 ≤ n) : pState n hn 1 = pState n hn 2 := by
  unfold pState
  have hcard :
      (Finset.univ.filter fun cfg : GConfig n => classifyG hn cfg = 1).card =
        (Finset.univ.filter fun cfg : GConfig n => classifyG hn cfg = 2).card := by
    refine Finset.card_equiv (revEquiv n) ?_
    intro cfg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact classifyG_eq_one_iff_rev_eq_two hn cfg
  rw [hcard]

/-! ### Right contraction (`initCfg` / `snocCfg`) -/

def initCfg {m : ℕ} (c : GConfig (m + 2)) : GConfig (m + 1) :=
  (Fin.init c.1, Fin.init c.2)

def snocCfg {m : ℕ} (b1 b2 : Bool) (c : GConfig (m + 1)) : GConfig (m + 2) :=
  (Fin.snoc (α := fun _ => Bool) c.1 b1, Fin.snoc (α := fun _ => Bool) c.2 b2)

lemma initCfg_snocCfg {m : ℕ} (b1 b2 : Bool) (c : GConfig (m + 1)) :
    initCfg (snocCfg b1 b2 c) = c := by
  ext i <;> simp [initCfg, snocCfg, Fin.init_snoc]

lemma snocCfg_initCfg {m : ℕ} {b1 b2 : Bool} (c : GConfig (m + 2))
    (h1 : c.1 (Fin.last (m + 1)) = b1) (h2 : c.2 (Fin.last m) = b2) :
    snocCfg b1 b2 (initCfg c) = c := by
  rw [← h1, ← h2]
  ext i <;> simp [initCfg, snocCfg, Fin.snoc_init_self]

def embRight {m : ℕ} : Option (Fin (m + 1)) → Option (Fin (m + 2)) :=
  Option.map Fin.castSucc

lemma embRight_adj {m : ℕ} (c : GConfig (m + 2)) {x y : Option (Fin (m + 1))}
    (h : (gadgetGraph (initCfg c)).Adj x y) :
    (gadgetGraph c).Adj (embRight x) (embRight y) := by
  cases x with
  | none =>
    cases y with
    | none => exact h
    | some j => simpa [gadgetGraph, embRight, initCfg, Fin.init] using h
  | some i =>
    cases y with
    | none => simpa [gadgetGraph, embRight, initCfg, Fin.init] using h
    | some j =>
      obtain ⟨k, hk, hxy⟩ := h
      refine ⟨k.castSucc, by simpa [initCfg, Fin.init] using hk, ?_⟩
      simpa [embRight] using hxy

def embRightHom {m : ℕ} (c : GConfig (m + 2)) :
    gadgetGraph (initCfg c) →g gadgetGraph c where
  toFun := embRight
  map_rel' := embRight_adj c

lemma embRight_reachable {m : ℕ} (c : GConfig (m + 2)) {x y : Option (Fin (m + 1))}
    (h : (gadgetGraph (initCfg c)).Reachable x y) :
    (gadgetGraph c).Reachable (embRight x) (embRight y) :=
  h.map (embRightHom c)

def projRight {m : ℕ} : Option (Fin (m + 2)) → Option (Fin (m + 1))
  | none => none
  | some i => some (if h : i.val < m + 1 then ⟨i.val, h⟩ else Fin.last m)

lemma projRight_adj {m : ℕ} (c : GConfig (m + 2))
    (hc1 : c.1 (Fin.last (m + 1)) = false) {x y : Option (Fin (m + 2))}
    (h : (gadgetGraph c).Adj x y) :
    projRight x = projRight y ∨
      (gadgetGraph (initCfg c)).Adj (projRight x) (projRight y) := by
  cases x with
  | none =>
    cases y with
    | none => exact absurd h id
    | some j =>
      right
      have hjne : j ≠ Fin.last (m + 1) := by
        intro hj
        subst hj
        simp [gadgetGraph] at h
        rw [h] at hc1
        cases hc1
      have hjlt : j.val < m + 1 := Fin.val_lt_last hjne
      have hcast : (⟨j.val, hjlt⟩ : Fin (m + 1)).castSucc = j := by
        ext; rfl
      simp only [projRight, dif_pos hjlt, gadgetGraph, initCfg, Fin.init, hcast]
      exact h
  | some i =>
    cases y with
    | none =>
      right
      have hine : i ≠ Fin.last (m + 1) := by
        intro hi
        subst hi
        simp [gadgetGraph] at h
        rw [h] at hc1
        cases hc1
      have hilt : i.val < m + 1 := Fin.val_lt_last hine
      have hcast : (⟨i.val, hilt⟩ : Fin (m + 1)).castSucc = i := by
        ext; rfl
      simp only [projRight, dif_pos hilt, gadgetGraph, initCfg, Fin.init, hcast]
      exact h
    | some j =>
      obtain ⟨k, hk, ⟨hi, hj⟩ | ⟨hj, hi⟩⟩ := h
      · by_cases hkm : k.val < m
        · right
          have hilt : i.val < m + 1 := by omega
          have hjlt : j.val < m + 1 := by omega
          simp only [projRight, dif_pos hilt, dif_pos hjlt, gadgetGraph, initCfg, Fin.init]
          refine ⟨⟨k.val, hkm⟩, ?_, Or.inl ⟨hi, hj⟩⟩
          simpa [Fin.castSucc] using hk
        · left
          have hkeq : k.val = m := by have := k.isLt; omega
          have hi' : i.val < m + 1 := by omega
          have hj' : ¬ j.val < m + 1 := by omega
          simp only [projRight, dif_pos hi', dif_neg hj']
          congr 1
          ext
          simp only [Fin.last]
          omega
      · by_cases hkm : k.val < m
        · right
          have hilt : i.val < m + 1 := by omega
          have hjlt : j.val < m + 1 := by omega
          simp only [projRight, dif_pos hilt, dif_pos hjlt, gadgetGraph, initCfg, Fin.init]
          refine ⟨⟨k.val, hkm⟩, ?_, Or.inr ⟨hj, hi⟩⟩
          simpa [Fin.castSucc] using hk
        · left
          have hkeq : k.val = m := by have := k.isLt; omega
          have hj' : j.val < m + 1 := by omega
          have hi' : ¬ i.val < m + 1 := by omega
          simp only [projRight, dif_neg hi', dif_pos hj']
          congr 1
          ext
          simp only [Fin.last]
          omega

lemma projRight_reachable {m : ℕ} (c : GConfig (m + 2))
    (hc1 : c.1 (Fin.last (m + 1)) = false) {x y : Option (Fin (m + 2))}
    (h : (gadgetGraph c).Reachable x y) :
    (gadgetGraph (initCfg c)).Reachable (projRight x) (projRight y) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v z huv _ ih =>
    rcases projRight_adj c hc1 huv with heq | hadj
    · rw [heq]
      exact ih
    · exact hadj.reachable.trans ih

lemma right_not_reachable {m : ℕ} (c : GConfig (m + 2))
    (hc1 : c.1 (Fin.last (m + 1)) = false) (hc2 : c.2 (Fin.last m) = false) :
    ¬ (gadgetGraph c).Reachable none (some (Fin.last (m + 1))) := by
  intro h
  obtain ⟨w⟩ := h.symm
  cases w with
  | cons hadj _ =>
    rename_i y _
    cases y with
    | none =>
      simp [gadgetGraph] at hadj
      rw [hadj] at hc1
      cases hc1
    | some j =>
      obtain ⟨k, hk, ⟨h1, _⟩ | ⟨_, h2⟩⟩ := hadj
      · have hklt : k.val < m + 1 := k.isLt
        simp only [Fin.last] at h1
        omega
      · have hkm : k = Fin.last m := by
          ext
          simp only [Fin.last] at h2 ⊢
          omega
        rw [hkm, hc2] at hk
        cases hk

lemma right_reachable_zero_iff {m : ℕ} (c : GConfig (m + 2))
    (hc1 : c.1 (Fin.last (m + 1)) = false) :
    (gadgetGraph c).Reachable none (some ⟨0, Nat.succ_pos (m + 1)⟩) ↔
      (gadgetGraph (initCfg c)).Reachable none (some ⟨0, Nat.succ_pos m⟩) := by
  constructor
  · intro h
    have hp := projRight_reachable c hc1 h
    simpa [projRight] using hp
  · intro h
    have he := embRight_reachable c h
    simpa [embRight] using he

lemma right_reachable_last_iff {m : ℕ} (c : GConfig (m + 2))
    (hc1 : c.1 (Fin.last (m + 1)) = false) (hc2 : c.2 (Fin.last m) = true) :
    (gadgetGraph c).Reachable none (some (Fin.last (m + 1))) ↔
      (gadgetGraph (initCfg c)).Reachable none (some (Fin.last m)) := by
  constructor
  · intro h
    have hp := projRight_reachable c hc1 h
    simpa [projRight, Fin.last] using hp
  · intro h
    have he : (gadgetGraph c).Reachable none (some ⟨m, by omega⟩) := by
      simpa [embRight, Fin.last] using embRight_reachable c h
    have hadj : (gadgetGraph c).Adj (some ⟨m, by omega⟩) (some (Fin.last (m + 1))) := by
      refine ⟨Fin.last m, hc2, Or.inl ⟨rfl, rfl⟩⟩
    exact he.trans hadj.reachable

/-! ### Exact counting of `cardAb` -/

noncomputable def cardAb (m : ℕ) : ℕ :=
  (Finset.univ.filter fun c : GConfig (m + 1) =>
    (gadgetGraph c).Reachable none (some (Fin.last m))).card

lemma reachable_zero_iff_one (c : GConfig 1) :
    (gadgetGraph c).Reachable none (some (Fin.last 0)) ↔ c.1 0 = true := by
  constructor
  · intro h
    obtain ⟨w⟩ := h
    cases w with
    | cons hadj _ =>
      rename_i y _
      cases y with
      | none => exact False.elim hadj
      | some j =>
        fin_cases j
        exact hadj
  · intro h
    exact SimpleGraph.Adj.reachable (by simpa [gadgetGraph] using h)

lemma cardAb_zero : cardAb 0 = 1 := by
  unfold cardAb
  refine Finset.card_eq_one.mpr ⟨(fun _ => true, Fin.elim0), ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [reachable_zero_iff_one]
  constructor
  · intro h
    ext i
    · fin_cases i; exact h
    · exact Fin.elim0 i
  · intro h
    subst h
    rfl

lemma cardAb_succ (m : ℕ) : cardAb (m + 1) = 4 ^ (m + 1) + cardAb m := by
  unfold cardAb
  set S : Finset (GConfig (m + 2)) :=
    Finset.univ.filter fun c : GConfig (m + 2) =>
      (gadgetGraph c).Reachable none (some (Fin.last (m + 1)))
  set S_T : Finset (GConfig (m + 2)) :=
    S.filter fun c => c.1 (Fin.last (m + 1)) = true
  set S_F : Finset (GConfig (m + 2)) :=
    S.filter fun c => c.1 (Fin.last (m + 1)) = false
  have hsplit : S.card = S_T.card + S_F.card := by
    rw [← Finset.card_filter_add_card_filter_not (p := fun c => c.1 (Fin.last (m + 1)) = true)
      (s := S)]
    congr 2
    ext c
    simp [S_F]
  have hT : S_T.card = 4 ^ (m + 1) := by
    have hcard : S_T.card = Fintype.card ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) := by
      refine Finset.card_bij (fun c _ => (Fin.init c.1, c.2)) ?_ ?_ ?_
      · intro c _; exact Finset.mem_univ _
      · intro c1 hc1 c2 hc2 heq
        simp only [S_T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
        rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
        have hs := congrArg (fun (f : Fin (m + 1) → Bool) =>
          Fin.snoc (α := fun _ => Bool) f true) h1
        have hs1 : Fin.snoc (α := fun _ => Bool) (Fin.init c1.1) true = c1.1 := by
          rw [← hc1.2, Fin.snoc_init_self]
        have hs2 : Fin.snoc (α := fun _ => Bool) (Fin.init c2.1) true = c2.1 := by
          rw [← hc2.2, Fin.snoc_init_self]
        rw [hs1, hs2] at hs
        exact Prod.ext hs h2
      · intro ⟨s, p⟩ _
        refine ⟨(Fin.snoc (α := fun _ => Bool) s true, p), ?_, ?_⟩
        · simp only [S_T, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_last]
          exact ⟨SimpleGraph.Adj.reachable (by simp [gadgetGraph, Fin.snoc_last]), trivial⟩
        · ext i <;> simp [Fin.init_snoc]
    rw [hcard]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_add]
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, ← pow_mul]
    congr 1
    omega
  have hF : S_F.card = (Finset.univ.filter fun c : GConfig (m + 1) =>
      (gadgetGraph c).Reachable none (some (Fin.last m))).card := by
    refine Finset.card_bij (fun c _ => initCfg c) ?_ ?_ ?_
    · intro c hc
      simp only [S_F, S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rcases hc with ⟨hreach, hc1⟩
      by_cases hc2 : c.2 (Fin.last m) = true
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (right_reachable_last_iff c hc1 hc2).mp hreach
      · have hc2f : c.2 (Fin.last m) = false := Bool.eq_false_iff.mpr hc2
        exact absurd hreach (right_not_reachable c hc1 hc2f)
    · intro c1 hc1 c2 hc2 heq
      simp only [S_F, S, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
      have h21 : c1.2 (Fin.last m) = true := by
        by_contra h
        exact right_not_reachable c1 hc1.2 (Bool.eq_false_iff.mpr h) hc1.1
      have h22 : c2.2 (Fin.last m) = true := by
        by_contra h
        exact right_not_reachable c2 hc2.2 (Bool.eq_false_iff.mpr h) hc2.1
      rw [← snocCfg_initCfg c1 hc1.2 h21, ← snocCfg_initCfg c2 hc2.2 h22, heq]
    · intro c' hc'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      refine ⟨snocCfg false true c', ?_, initCfg_snocCfg false true c'⟩
      simp only [S_F, S, Finset.mem_filter, Finset.mem_univ, true_and, snocCfg, Fin.snoc_last]
      refine ⟨?_, trivial⟩
      exact (right_reachable_last_iff (snocCfg false true c')
        (by simp [snocCfg]) (by simp [snocCfg])).mpr (by simpa [initCfg_snocCfg] using hc')
  rw [hsplit, hT, hF]

lemma cardAb_formula (m : ℕ) : 3 * cardAb m = 4 ^ (m + 1) - 1 := by
  induction m with
  | zero => simp [cardAb_zero]
  | succ m ih =>
    rw [cardAb_succ, mul_add, ih]
    have hpow : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hpow2 : 4 ^ (m + 2) = 4 * 4 ^ (m + 1) := by ring
    omega

/-! ### Exact counting of `cardAbc` -/

noncomputable def cardAbc (m : ℕ) : ℕ :=
  (Finset.univ.filter fun c : GConfig (m + 1) =>
    (gadgetGraph c).Reachable none (some ⟨0, Nat.succ_pos m⟩) ∧
    (gadgetGraph c).Reachable none (some (Fin.last m))).card

lemma cardAbc_zero : cardAbc 0 = 1 := by
  have heq : cardAbc 0 = cardAb 0 := by
    unfold cardAbc cardAb
    congr 2
    ext c
    simp [Fin.last]
  rw [heq, cardAb_zero]

def g2Equiv : Bool × Bool × Bool ≃ GConfig 2 where
  toFun t := (fun i => if i.val = 0 then t.1 else t.2.1, fun _ => t.2.2)
  invFun c := (c.1 ⟨0, by decide⟩, c.1 ⟨1, by decide⟩, c.2 ⟨0, by decide⟩)
  left_inv t := by rcases t with ⟨b0, b1, e⟩; rfl
  right_inv c := by
    ext i
    · fin_cases i <;> rfl
    · fin_cases i; rfl

lemma g2_reach_iff (b0 b1 e : Bool) :
    ((gadgetGraph (g2Equiv (b0, b1, e))).Reachable none (some ⟨0, by decide⟩) ∧
     (gadgetGraph (g2Equiv (b0, b1, e))).Reachable none (some (Fin.last 1))) ↔
    ((b0 && b1) || (e && (b0 || b1))) = true := by
  rcases b0 <;> rcases b1 <;> rcases e
  · -- F, F, F
    refine ⟨?_, fun h => absurd h (by decide)⟩
    rintro ⟨⟨w⟩, _⟩
    cases w with
    | cons hadj _ =>
      rename_i y _
      cases y with
      | none => exact False.elim hadj
      | some j => fin_cases j <;> simp [gadgetGraph, g2Equiv] at hadj
  · -- F, F, T
    refine ⟨?_, fun h => absurd h (by decide)⟩
    rintro ⟨⟨w⟩, _⟩
    cases w with
    | cons hadj _ =>
      rename_i y _
      cases y with
      | none => exact False.elim hadj
      | some j => fin_cases j <;> simp [gadgetGraph, g2Equiv] at hadj
  · -- F, T, F
    refine ⟨?_, fun h => absurd h (by decide)⟩
    rintro ⟨h, _⟩
    obtain ⟨w⟩ := h.symm
    cases w with
    | cons hadj _ =>
      rename_i y _
      cases y with
      | none => simp [gadgetGraph, g2Equiv] at hadj
      | some j =>
        obtain ⟨_, hk, _⟩ := hadj
        simp [g2Equiv] at hk
  · -- F, T, T
    refine ⟨fun _ => by decide, fun _ => ?_⟩
    have h01 : (gadgetGraph (g2Equiv (false, true, true))).Adj
        (some ⟨0, by decide⟩) (some (Fin.last 1)) :=
      ⟨⟨0, by decide⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩
    have hn1 : (gadgetGraph (g2Equiv (false, true, true))).Adj
        none (some (Fin.last 1)) := rfl
    exact ⟨hn1.reachable.trans h01.symm.reachable, hn1.reachable⟩
  · -- T, F, F
    refine ⟨?_, fun h => absurd h (by decide)⟩
    rintro ⟨_, h⟩
    obtain ⟨w⟩ := h.symm
    cases w with
    | cons hadj _ =>
      rename_i y _
      cases y with
      | none => simp [gadgetGraph, g2Equiv] at hadj
      | some j =>
        obtain ⟨_, hk, _⟩ := hadj
        simp [g2Equiv] at hk
  · -- T, F, T
    refine ⟨fun _ => by decide, fun _ => ?_⟩
    have h01 : (gadgetGraph (g2Equiv (true, false, true))).Adj
        (some ⟨0, by decide⟩) (some (Fin.last 1)) :=
      ⟨⟨0, by decide⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩
    have hn0 : (gadgetGraph (g2Equiv (true, false, true))).Adj
        none (some ⟨0, by decide⟩) := rfl
    exact ⟨hn0.reachable, hn0.reachable.trans h01.reachable⟩
  · -- T, T, F
    refine ⟨fun _ => by decide, fun _ => ?_⟩
    have hn0 : (gadgetGraph (g2Equiv (true, true, false))).Adj
        none (some ⟨0, by decide⟩) := rfl
    have hn1 : (gadgetGraph (g2Equiv (true, true, false))).Adj
        none (some (Fin.last 1)) := rfl
    exact ⟨hn0.reachable, hn1.reachable⟩
  · -- T, T, T
    refine ⟨fun _ => by decide, fun _ => ?_⟩
    have hn0 : (gadgetGraph (g2Equiv (true, true, true))).Adj
        none (some ⟨0, by decide⟩) := rfl
    have hn1 : (gadgetGraph (g2Equiv (true, true, true))).Adj
        none (some (Fin.last 1)) := rfl
    exact ⟨hn0.reachable, hn1.reachable⟩

lemma cardAbc_one : cardAbc 1 = 4 := by
  unfold cardAbc
  have heq :
      (Finset.univ.filter fun c : GConfig 2 =>
        (gadgetGraph c).Reachable none (some ⟨0, by decide⟩) ∧
        (gadgetGraph c).Reachable none (some (Fin.last 1))).card =
      (Finset.univ.filter fun t : Bool × Bool × Bool =>
        ((t.1 && t.2.1) || (t.2.2 && (t.1 || t.2.1))) = true).card := by
    refine (Finset.card_equiv g2Equiv ?_).symm
    intro t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (g2_reach_iff t.1 t.2.1 t.2.2).symm
  rw [heq]
  decide

lemma rev_last_eq_zero {m : ℕ} (c : GConfig (m + 2)) :
    (revConfig c).1 (Fin.last (m + 1)) = c.1 ⟨0, Nat.succ_pos (m + 1)⟩ := by
  have h : Fin.rev (Fin.last (m + 1)) = ⟨0, Nat.succ_pos (m + 1)⟩ := by
    ext
    simp [Fin.val_rev, Fin.last]
  simp only [revConfig, Function.comp_apply, h]

lemma rev_zero_eq_last {m : ℕ} (c : GConfig (m + 2)) :
    (revConfig c).1 ⟨0, Nat.succ_pos (m + 1)⟩ = c.1 (Fin.last (m + 1)) := by
  have h : Fin.rev ⟨0, Nat.succ_pos (m + 1)⟩ = Fin.last (m + 1) := by
    ext
    simp [Fin.last]
  simp only [revConfig, Function.comp_apply, h]

lemma reachable_both_rev {m : ℕ} (c : GConfig (m + 1)) :
    ((gadgetGraph (revConfig c)).Reachable none (some ⟨0, Nat.succ_pos m⟩) ∧
     (gadgetGraph (revConfig c)).Reachable none (some (Fin.last m))) ↔
    ((gadgetGraph c).Reachable none (some ⟨0, Nat.succ_pos m⟩) ∧
     (gadgetGraph c).Reachable none (some (Fin.last m))) := by
  have h1 := reachable_rev_zero (Nat.succ_pos m) c
  have h2 := reachable_rev_last (Nat.succ_pos m) c
  change ((gadgetGraph (revConfig c)).Reachable none (some ⟨0, Nat.succ_pos m⟩)) ↔
      (gadgetGraph c).Reachable none (some (Fin.last m)) at h1
  change ((gadgetGraph (revConfig c)).Reachable none (some (Fin.last m))) ↔
      (gadgetGraph c).Reachable none (some ⟨0, Nat.succ_pos m⟩) at h2
  rw [h1, h2, and_comm]

lemma cardAbc_rec (m : ℕ) :
    cardAbc (m + 2) + cardAbc m = 2 ^ (2 * m + 3) + 2 * cardAbc (m + 1) := by
  let E : GConfig (m + 3) → Prop := fun c =>
    (gadgetGraph c).Reachable none (some ⟨0, Nat.succ_pos (m + 2)⟩) ∧
    (gadgetGraph c).Reachable none (some (Fin.last (m + 2)))
  set S : Finset (GConfig (m + 3)) := Finset.univ.filter E
  set S_TT : Finset (GConfig (m + 3)) :=
    Finset.univ.filter fun c => c.1 ⟨0, Nat.succ_pos (m + 2)⟩ = true ∧
      c.1 (Fin.last (m + 2)) = true
  set S_F0 : Finset (GConfig (m + 3)) :=
    Finset.univ.filter fun c => E c ∧ c.1 ⟨0, Nat.succ_pos (m + 2)⟩ = false
  set S_Fm : Finset (GConfig (m + 3)) :=
    Finset.univ.filter fun c => E c ∧ c.1 (Fin.last (m + 2)) = false
  have hS_union : S = S_TT ∪ (S_F0 ∪ S_Fm) := by
    ext c
    simp only [S, S_TT, S_F0, S_Fm, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hE
      by_cases h0 : c.1 ⟨0, Nat.succ_pos (m + 2)⟩ = true
      · by_cases hm : c.1 (Fin.last (m + 2)) = true
        · exact Or.inl ⟨h0, hm⟩
        · exact Or.inr (Or.inr ⟨hE, Bool.eq_false_iff.mpr hm⟩)
      · exact Or.inr (Or.inl ⟨hE, Bool.eq_false_iff.mpr h0⟩)
    · rintro (⟨h0, hm⟩ | ⟨hE, _⟩ | ⟨hE, _⟩)
      · exact ⟨SimpleGraph.Adj.reachable h0, SimpleGraph.Adj.reachable hm⟩
      · exact hE
      · exact hE
  have hS_disj : Disjoint S_TT (S_F0 ∪ S_Fm) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [S_TT, S_F0, S_Fm, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hc1 hc2
    rcases hc2 with ⟨_, h0⟩ | ⟨_, hm⟩
    · rw [hc1.1] at h0; cases h0
    · rw [hc1.2] at hm; cases hm
  have hIE : S.card + (S_F0 ∩ S_Fm).card = S_TT.card + S_F0.card + S_Fm.card := by
    have hU := Finset.card_union_add_card_inter S_F0 S_Fm
    rw [hS_union, Finset.card_union_of_disjoint hS_disj]
    omega
  have hTT : S_TT.card = 2 ^ (2 * m + 3) := by
    have hcard : S_TT.card = Fintype.card ((Fin (m + 1) → Bool) × (Fin (m + 2) → Bool)) := by
      refine Finset.card_bij (fun c _ => (Fin.tail (Fin.init c.1), c.2)) ?_ ?_ ?_
      · intro c _; exact Finset.mem_univ _
      · intro c1 hc1 c2 hc2 heq
        simp only [S_TT, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
        rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
        dsimp only at h1 h2
        have h1' : Fin.init c1.1 = Fin.init c2.1 := by
          have hz1 : (Fin.init c1.1) 0 = true := hc1.1
          have hz2 : (Fin.init c2.1) 0 = true := hc2.1
          rw [← Fin.cons_self_tail (Fin.init c1.1), ← Fin.cons_self_tail (Fin.init c2.1),
            h1, hz1, hz2]
        have hs := congrArg (fun (f : Fin (m + 2) → Bool) =>
          Fin.snoc (α := fun _ => Bool) f true) h1'
        have hs1 : Fin.snoc (α := fun _ => Bool) (Fin.init c1.1) true = c1.1 := by
          rw [← hc1.2, Fin.snoc_init_self]
        have hs2 : Fin.snoc (α := fun _ => Bool) (Fin.init c2.1) true = c2.1 := by
          rw [← hc2.2, Fin.snoc_init_self]
        rw [hs1, hs2] at hs
        exact Prod.ext hs h2
      · intro ⟨s, p⟩ _
        refine ⟨(Fin.snoc (α := fun _ => Bool)
          (Fin.cons (α := fun _ => Bool) true s) true, p), ?_, ?_⟩
        · simp only [S_TT, Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_last]
          refine ⟨?_, trivial⟩
          change (Fin.snoc (α := fun _ => Bool)
            (Fin.cons (α := fun _ => Bool) true s) true)
            (Fin.castSucc (0 : Fin (m + 2))) = true
          rw [Fin.snoc_castSucc]
          rfl
        · ext i
          · simp [Fin.init_snoc, Fin.tail_cons]
          · rfl
    rw [hcard]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_add]
    congr 1
    omega
  have hFm : S_Fm.card = cardAbc (m + 1) := by
    unfold cardAbc
    refine Finset.card_bij (fun c _ => initCfg c) ?_ ?_ ?_
    · intro c hc
      simp only [S_Fm, Finset.mem_filter, Finset.mem_univ, true_and, E] at hc
      rcases hc with ⟨⟨h0, hm⟩, hc1⟩
      by_cases hc2 : c.2 (Fin.last (m + 1)) = true
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(right_reachable_zero_iff c hc1).mp h0,
          (right_reachable_last_iff c hc1 hc2).mp hm⟩
      · exact absurd hm (right_not_reachable c hc1 (Bool.eq_false_iff.mpr hc2))
    · intro c1 hc1 c2 hc2 heq
      simp only [S_Fm, Finset.mem_filter, Finset.mem_univ, true_and, E] at hc1 hc2
      have h21 : c1.2 (Fin.last (m + 1)) = true := by
        by_contra h
        exact right_not_reachable c1 hc1.2 (Bool.eq_false_iff.mpr h) hc1.1.2
      have h22 : c2.2 (Fin.last (m + 1)) = true := by
        by_contra h
        exact right_not_reachable c2 hc2.2 (Bool.eq_false_iff.mpr h) hc2.1.2
      rw [← snocCfg_initCfg c1 hc1.2 h21, ← snocCfg_initCfg c2 hc2.2 h22, heq]
    · intro c' hc'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      refine ⟨snocCfg false true c', ?_, initCfg_snocCfg false true c'⟩
      simp only [S_Fm, Finset.mem_filter, Finset.mem_univ, true_and, E, snocCfg, Fin.snoc_last]
      refine ⟨⟨?_, ?_⟩, trivial⟩
      · exact (right_reachable_zero_iff (snocCfg false true c') (by simp [snocCfg])).mpr
          (by simpa [initCfg_snocCfg] using hc'.1)
      · exact (right_reachable_last_iff (snocCfg false true c') (by simp [snocCfg])
          (by simp [snocCfg])).mpr (by simpa [initCfg_snocCfg] using hc'.2)
  have hF0 : S_F0.card = S_Fm.card := by
    refine Finset.card_equiv (revEquiv (m + 3)) ?_
    intro c
    simp only [S_F0, S_Fm, Finset.mem_filter, Finset.mem_univ, true_and, revEquiv,
      Equiv.coe_fn_mk, E]
    rw [reachable_both_rev c, rev_last_eq_zero c]
  have hFF : (S_F0 ∩ S_Fm).card = cardAbc m := by
    unfold cardAbc
    refine Finset.card_bij (fun c _ => initCfg (revConfig (initCfg c))) ?_ ?_ ?_
    · intro c hc
      simp only [S_F0, S_Fm, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        E] at hc
      rcases hc with ⟨⟨⟨h0, hm⟩, hc0⟩, ⟨_, hcm⟩⟩
      have hcm2 : c.2 (Fin.last (m + 1)) = true := by
        by_contra h
        exact right_not_reachable c hcm (Bool.eq_false_iff.mpr h) hm
      have hinit :
          (gadgetGraph (initCfg c)).Reachable none (some ⟨0, Nat.succ_pos (m + 1)⟩) ∧
          (gadgetGraph (initCfg c)).Reachable none (some (Fin.last (m + 1))) :=
        ⟨(right_reachable_zero_iff c hcm).mp h0, (right_reachable_last_iff c hcm hcm2).mp hm⟩
      let d := revConfig (initCfg c)
      have hd_reach :
          (gadgetGraph d).Reachable none (some ⟨0, Nat.succ_pos (m + 1)⟩) ∧
          (gadgetGraph d).Reachable none (some (Fin.last (m + 1))) :=
        (reachable_both_rev (initCfg c)).mpr hinit
      have hd1 : d.1 (Fin.last (m + 1)) = false := by
        dsimp [d]
        rw [rev_last_eq_zero]
        exact hc0
      have hd2 : d.2 (Fin.last m) = true := by
        by_contra h
        exact right_not_reachable d hd1 (Bool.eq_false_iff.mpr h) hd_reach.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(right_reachable_zero_iff d hd1).mp hd_reach.1,
        (right_reachable_last_iff d hd1 hd2).mp hd_reach.2⟩
    · intro c1 hc1 c2 hc2 heq
      simp only [S_F0, S_Fm, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        E] at hc1 hc2
      rcases hc1 with ⟨⟨⟨h1a, hm1⟩, hc10⟩, ⟨_, hc1m⟩⟩
      rcases hc2 with ⟨⟨⟨h2a, hm2⟩, hc20⟩, ⟨_, hc2m⟩⟩
      have hc1m2 : c1.2 (Fin.last (m + 1)) = true := by
        by_contra h
        exact right_not_reachable c1 hc1m (Bool.eq_false_iff.mpr h) hm1
      have hc2m2 : c2.2 (Fin.last (m + 1)) = true := by
        by_contra h
        exact right_not_reachable c2 hc2m (Bool.eq_false_iff.mpr h) hm2
      have h10 : (gadgetGraph (initCfg c1)).Reachable none (some ⟨0, Nat.succ_pos (m + 1)⟩) ∧
          (gadgetGraph (initCfg c1)).Reachable none (some (Fin.last (m + 1))) :=
        ⟨(right_reachable_zero_iff c1 hc1m).mp h1a,
          (right_reachable_last_iff c1 hc1m hc1m2).mp hm1⟩
      have h20 : (gadgetGraph (initCfg c2)).Reachable none (some ⟨0, Nat.succ_pos (m + 1)⟩) ∧
          (gadgetGraph (initCfg c2)).Reachable none (some (Fin.last (m + 1))) :=
        ⟨(right_reachable_zero_iff c2 hc2m).mp h2a,
          (right_reachable_last_iff c2 hc2m hc2m2).mp hm2⟩
      let d1 := revConfig (initCfg c1)
      let d2 := revConfig (initCfg c2)
      have hd1_1 : d1.1 (Fin.last (m + 1)) = false := by
        dsimp [d1]; rw [rev_last_eq_zero]; exact hc10
      have hd2_1 : d2.1 (Fin.last (m + 1)) = false := by
        dsimp [d2]; rw [rev_last_eq_zero]; exact hc20
      have hd1_2 : d1.2 (Fin.last m) = true := by
        by_contra h
        exact right_not_reachable d1 hd1_1 (Bool.eq_false_iff.mpr h)
          ((reachable_both_rev (initCfg c1)).mpr h10).2
      have hd2_2 : d2.2 (Fin.last m) = true := by
        by_contra h
        exact right_not_reachable d2 hd2_1 (Bool.eq_false_iff.mpr h)
          ((reachable_both_rev (initCfg c2)).mpr h20).2
      have heqd : d1 = d2 := by
        rw [← snocCfg_initCfg d1 hd1_1 hd1_2, ← snocCfg_initCfg d2 hd2_1 hd2_2, heq]
      have heqinit : initCfg c1 = initCfg c2 := by
        have := congrArg revConfig heqd
        simpa [d1, d2, revConfig_revConfig] using this
      rw [← snocCfg_initCfg c1 hc1m hc1m2, ← snocCfg_initCfg c2 hc2m hc2m2, heqinit]
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      let d := snocCfg false true e
      let c := snocCfg false true (revConfig d)
      refine ⟨c, ?_, ?_⟩
      · have hd_reach :
            (gadgetGraph d).Reachable none (some ⟨0, Nat.succ_pos (m + 1)⟩) ∧
            (gadgetGraph d).Reachable none (some (Fin.last (m + 1))) :=
          ⟨(right_reachable_zero_iff d (by simp [d, snocCfg])).mpr
              (by simpa [d, initCfg_snocCfg] using he.1),
            (right_reachable_last_iff d (by simp [d, snocCfg]) (by simp [d, snocCfg])).mpr
              (by simpa [d, initCfg_snocCfg] using he.2)⟩
        have hrev_reach :
            (gadgetGraph (revConfig d)).Reachable none (some ⟨0, Nat.succ_pos (m + 1)⟩) ∧
            (gadgetGraph (revConfig d)).Reachable none (some (Fin.last (m + 1))) :=
          (reachable_both_rev d).mpr hd_reach
        have hc_reach : E c :=
          ⟨(right_reachable_zero_iff c (by simp [c, snocCfg])).mpr
              (by simpa [c, initCfg_snocCfg] using hrev_reach.1),
            (right_reachable_last_iff c (by simp [c, snocCfg]) (by simp [c, snocCfg])).mpr
              (by simpa [c, initCfg_snocCfg] using hrev_reach.2)⟩
        have hc0 : c.1 ⟨0, Nat.succ_pos (m + 2)⟩ = false := by
          change (Fin.snoc (α := fun _ => Bool) (revConfig d).1 false)
            (Fin.castSucc (0 : Fin (m + 2))) = false
          rw [Fin.snoc_castSucc]
          change (revConfig d).1 ⟨0, Nat.succ_pos (m + 1)⟩ = false
          rw [rev_zero_eq_last]
          simp [d, snocCfg]
        have hcm : c.1 (Fin.last (m + 2)) = false := by
          simp [c, snocCfg]
        simp only [S_F0, S_Fm, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hc_reach, hc0⟩, ⟨hc_reach, hcm⟩⟩
      · simp [c, initCfg_snocCfg, revConfig_revConfig, d]
  have hS_eq : S.card = cardAbc (m + 2) := rfl
  rw [← hS_eq, ← hFF, hIE, hTT, hF0, hFm]
  ring

lemma cardAbc_formula (m : ℕ) :
    9 * cardAbc m = 2 * (4 ^ (m + 1) - 1) + 3 * (m + 1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [cardAbc_zero]
    | 1 => simp [cardAbc_one]
    | m + 2 =>
      have ihm := ih m (by omega)
      have ihm1 := ih (m + 1) (by omega)
      have hrec := cardAbc_rec m
      have h1 : 9 * cardAbc (m + 2) + 9 * cardAbc m =
          9 * 2 ^ (2 * m + 3) + 2 * (9 * cardAbc (m + 1)) := by
        omega
      rw [ihm, ihm1] at h1
      have hpow : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hp1 : 4 ^ (m + 2) = 4 * 4 ^ (m + 1) := by ring
      have hp2 : 4 ^ (m + 2 + 1) = 16 * 4 ^ (m + 1) := by ring
      have hp2b : 2 ^ (2 * m + 3) = 2 * 4 ^ (m + 1) := by
        have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
        rw [h4, ← pow_mul]
        have hmul : 2 * (m + 1) = 2 * m + 2 := by ring
        rw [hmul, ← pow_succ']
      rw [hp1, hp2b] at h1
      rw [hp2]
      omega

/-! ### Exact counting of state 3 -/

lemma walk_no_none_cross {m : ℕ} (c : GConfig (m + 1)) {x y : Option (Fin (m + 1))}
    (w : (gadgetGraph c).Walk x y) (hnone : ∀ z ∈ w.support, z ≠ none)
    {i j : Fin (m + 1)} (hx : x = some i) (hy : y = some j)
    (k : Fin m) (hik : i.val ≤ k.val) (hkj : k.val < j.val) :
    c.2 k = true := by
  induction w generalizing i with
  | nil =>
    subst hx
    have : i = j := Option.some.inj hy
    subst this
    omega
  | @cons u v z huv w' ih =>
    subst hx
    have hv : v ∈ (SimpleGraph.Walk.cons huv w').support :=
      List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support w')
    have hvne : v ≠ none := hnone v hv
    cases v with
    | none => exact absurd rfl hvne
    | some i' =>
      by_cases hi'k : i'.val ≤ k.val
      · refine ih (fun q hq => hnone q (List.mem_cons_of_mem _ hq))
          rfl hy hi'k
      · obtain ⟨k', hk', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := huv
        · have hk'eq : k' = k := by ext; omega
          rwa [← hk'eq]
        · omega

lemma unique_state_three {m : ℕ} (hn : 1 ≤ m + 1) (c : GConfig (m + 1)) :
    classifyG hn c = 3 ↔ c = (fun _ => false, fun _ => true) := by
  rw [classifyG_eq_three]
  constructor
  · rintro ⟨hna, hnb, hbc⟩
    obtain ⟨w⟩ := hbc
    have hnone : ∀ z ∈ w.support, z ≠ none := by
      intro z hz hzn
      subst hzn
      exact hna (SimpleGraph.Reachable.symm ⟨w.takeUntil none hz⟩)
    have hc2 : ∀ k : Fin m, c.2 k = true := by
      intro k
      exact walk_no_none_cross c w hnone rfl rfl k (Nat.zero_le _) k.isLt
    have hall : ∀ i : Fin (m + 1),
        (gadgetGraph c).Reachable (some ⟨0, hn⟩) (some i) := by
      intro i
      rcases i with ⟨iv, hiv⟩
      induction iv with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ iv ih =>
        have hprev := ih (Nat.lt_of_succ_lt hiv)
        have hadj : (gadgetGraph c).Adj (some ⟨iv, Nat.lt_of_succ_lt hiv⟩) (some ⟨iv + 1, hiv⟩) :=
          ⟨⟨iv, Nat.lt_of_succ_lt_succ hiv⟩, hc2 ⟨iv, Nat.lt_of_succ_lt_succ hiv⟩, Or.inl ⟨rfl, rfl⟩⟩
        exact hprev.trans hadj.reachable
    have hc1 : ∀ i : Fin (m + 1), c.1 i = false := by
      intro i
      by_contra hi
      have hit : c.1 i = true := Bool.eq_true_of_not_eq_false hi
      have hadj : (gadgetGraph c).Adj none (some i) := hit
      exact hna (hadj.reachable.trans (hall i).symm)
    ext i
    · exact hc1 i
    · exact hc2 i
  · intro hc
    subst hc
    have hnone : ∀ x : Option (Fin (m + 1)),
        ¬ (gadgetGraph (fun _ => false, fun _ => true)).Reachable none x ∨ x = none := by
      intro x
      by_cases hx : x = none
      · exact Or.inr hx
      · left
        intro ⟨w⟩
        cases w with
        | nil => exact hx rfl
        | cons hadj _ =>
          rename_i y _
          cases y with
          | none => exact hadj
          | some _ => cases hadj
    have hna : ¬ (gadgetGraph (fun _ => false, fun _ => true)).Reachable
        none (some ⟨0, hn⟩) := by
      rcases hnone (some ⟨0, hn⟩) with h | h
      · exact h
      · cases h
    have hnb : ¬ (gadgetGraph (fun _ => false, fun _ => true)).Reachable
        none (some ⟨m + 1 - 1, Nat.sub_lt hn zero_lt_one⟩) := by
      rcases hnone (some ⟨m + 1 - 1, Nat.sub_lt hn zero_lt_one⟩) with h | h
      · exact h
      · cases h
    have hall : ∀ iv (hiv : iv < m + 1),
        (gadgetGraph (fun _ => false, fun _ => true)).Reachable
          (some ⟨0, hn⟩) (some ⟨iv, hiv⟩) := by
      intro iv
      induction iv with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ iv ih =>
        intro hiv
        have hprev := ih (Nat.lt_of_succ_lt hiv)
        have hadj : (gadgetGraph (fun _ => false, fun _ => true)).Adj
            (some ⟨iv, Nat.lt_of_succ_lt hiv⟩) (some ⟨iv + 1, hiv⟩) :=
          ⟨⟨iv, Nat.lt_of_succ_lt_succ hiv⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩
        exact hprev.trans hadj.reachable
    exact ⟨hna, hnb, hall (m + 1 - 1) (Nat.sub_lt hn zero_lt_one)⟩

lemma card_state_three {m : ℕ} (hn : 1 ≤ m + 1) :
    (Finset.univ.filter fun cfg : GConfig (m + 1) => classifyG hn cfg = 3).card = 1 := by
  refine Finset.card_eq_one.mpr ⟨(fun _ => false, fun _ => true), ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact unique_state_three hn c

theorem pState_pos_3 : 0 < pState 1204 (by norm_num) 3 := by
  unfold pState
  rw [card_state_three (m := 1203)]
  positivity

/-! ### Exact state counts & `pState_robust_1204` -/

lemma card_state_zero {m : ℕ} (hn : 1 ≤ m + 1) :
    (Finset.univ.filter fun cfg : GConfig (m + 1) => classifyG hn cfg = 0).card = cardAbc m := by
  unfold cardAbc
  congr 2
  ext c
  exact classifyG_eq_zero hn c

lemma card_state_zero_add_one {m : ℕ} (hn : 1 ≤ m + 1) :
    (Finset.univ.filter fun cfg : GConfig (m + 1) => classifyG hn cfg = 0).card +
    (Finset.univ.filter fun cfg : GConfig (m + 1) => classifyG hn cfg = 1).card = cardAb m := by
  have hdisj : Disjoint
      (Finset.univ.filter fun cfg : GConfig (m + 1) => classifyG hn cfg = 0)
      (Finset.univ.filter fun cfg : GConfig (m + 1) => classifyG hn cfg = 1) := by
    rw [Finset.disjoint_filter]
    intro _ _ h0 h1
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  unfold cardAb
  refine Finset.card_equiv (revEquiv (m + 1)) ?_
  intro c
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, revEquiv,
    Equiv.coe_fn_mk]
  have hlast : (⟨m + 1 - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin (m + 1)) = Fin.last m := rfl
  have hrev := reachable_rev_last hn c
  rw [hlast] at hrev
  rw [classifyG_eq_zero hn, classifyG_eq_one hn, hrev]
  tauto

lemma card_state_one_eq_two {m : ℕ} (hn : 1 ≤ m + 1) :
    (Finset.univ.filter fun cfg : GConfig (m + 1) => classifyG hn cfg = 1).card =
    (Finset.univ.filter fun cfg : GConfig (m + 1) => classifyG hn cfg = 2).card := by
  refine Finset.card_equiv (revEquiv (m + 1)) ?_
  intro c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact classifyG_eq_one_iff_rev_eq_two hn c

lemma card_states_total {m : ℕ} (hn : 1 ≤ m + 1) :
    (Finset.univ.filter fun cfg : GConfig (m + 1) => classifyG hn cfg = 0).card +
    (Finset.univ.filter fun cfg : GConfig (m + 1) => classifyG hn cfg = 1).card +
    (Finset.univ.filter fun cfg : GConfig (m + 1) => classifyG hn cfg = 2).card +
    (Finset.univ.filter fun cfg : GConfig (m + 1) => classifyG hn cfg = 3).card +
    (Finset.univ.filter fun cfg : GConfig (m + 1) => classifyG hn cfg = 4).card =
    2 ^ (2 * (m + 1) - 1) := by
  have hsum :
      ∑ s : Fin 5, (Finset.univ.filter fun cfg : GConfig (m + 1) => classifyG hn cfg = s).card =
        2 ^ (2 * (m + 1) - 1) := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := classifyG hn)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
      Finset.card_univ, card_gConfig (m + 1) hn]
  rw [Fin.sum_univ_five] at hsum
  omega

theorem pState_robust_1204 :
    400 * pState 1204 (by norm_num) 3 ≤
      pState 1204 (by norm_num) 0 * pState 1204 (by norm_num) 4 -
        (pState 1204 (by norm_num) 1) ^ 2 := by
  have hn : 1 ≤ 1204 := by norm_num
  set c0 : ℕ := (Finset.univ.filter fun cfg : GConfig 1204 => classifyG hn cfg = 0).card
  set c1 : ℕ := (Finset.univ.filter fun cfg : GConfig 1204 => classifyG hn cfg = 1).card
  set c2 : ℕ := (Finset.univ.filter fun cfg : GConfig 1204 => classifyG hn cfg = 2).card
  set c3 : ℕ := (Finset.univ.filter fun cfg : GConfig 1204 => classifyG hn cfg = 3).card
  set c4 : ℕ := (Finset.univ.filter fun cfg : GConfig 1204 => classifyG hn cfg = 4).card
  have hc0 : 9 * c0 = 2 * (4 ^ 1204 - 1) + 3 * 1204 := by
    have h0 := card_state_zero (m := 1203) hn
    have hf := cardAbc_formula 1203
    change c0 = cardAbc 1203 at h0
    omega
  have hc01 : 3 * (c0 + c1) = 4 ^ 1204 - 1 := by
    have h01 := card_state_zero_add_one (m := 1203) hn
    have hf := cardAb_formula 1203
    change c0 + c1 = cardAb 1203 at h01
    omega
  have hc12 : c1 = c2 := card_state_one_eq_two (m := 1203) hn
  have hc3 : c3 = 1 := card_state_three (m := 1203) hn
  have htot : c0 + c1 + c2 + c3 + c4 = 2 ^ 2407 := by
    have h := card_states_total (m := 1203) hn
    rwa [show 2 * (1203 + 1) - 1 = 2407 by norm_num] at h
  have hp : 4 ^ 1204 = 2 * 2 ^ 2407 := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, ← pow_mul]
    have hpow : 2 * 1204 = 2407 + 1 := by norm_num
    rw [hpow, pow_succ']
  have hN_ge : 512 ≤ 2 ^ 2407 := by
    have hpow_ge : ∀ k : ℕ, 9 ≤ k → 512 ≤ 2 ^ k := fun k hk =>
      le_trans (by norm_num : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by norm_num) hk)
    exact hpow_ge 2407 (by norm_num)
  have hpow4 : 1 ≤ 4 ^ 1204 := by
    have hone : ∀ k : ℕ, 1 ≤ 4 ^ k := fun k => Nat.one_le_pow k 4 (by norm_num)
    exact hone 1204
  have h9c0_nat : 9 * c0 = 4 * 2 ^ 2407 + 3610 := by omega
  have h9c1_nat : 9 * c1 + 3613 = 2 * 2 ^ 2407 := by omega
  have h9c4_nat : 9 * c4 = 2 ^ 2407 + 3607 := by omega
  have hM_cast : ((2 ^ 2407 : ℕ) : ℝ) = (2 : ℝ) ^ 2407 := by
    rw [Nat.cast_pow]
    norm_num
  unfold pState
  rw [show (2 : ℝ) ^ (2 * 1204 - 1) = (2 : ℝ) ^ 2407 by
    rw [show 2 * 1204 - 1 = 2407 by norm_num], ← hM_cast]
  generalize (2 : ℕ) ^ 2407 = M at h9c0_nat h9c1_nat h9c4_nat hN_ge ⊢
  have h9c0 : 9 * (c0 : ℝ) = 4 * (M : ℝ) + 3610 := by exact_mod_cast h9c0_nat
  have h9c1 : 9 * (c1 : ℝ) = 2 * (M : ℝ) - 3613 := by
    have hr : 9 * (c1 : ℝ) + 3613 = 2 * (M : ℝ) := by exact_mod_cast h9c1_nat
    linarith
  have h9c4 : 9 * (c4 : ℝ) = (M : ℝ) + 3607 := by exact_mod_cast h9c4_nat
  have hc3r : (c3 : ℝ) = 1 := by exact_mod_cast hc3
  have hNr : (512 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hN_ge
  have hNpos : (0 : ℝ) < (M : ℝ) := by linarith
  generalize (M : ℝ) = N at h9c0 h9c1 h9c4 hNr hNpos ⊢
  change 400 * ((c3 : ℝ) / N) ≤ ((c0 : ℝ) / N) * ((c4 : ℝ) / N) - ((c1 : ℝ) / N) ^ 2
  set D : ℝ := (c0 : ℝ) * (c4 : ℝ) - (c1 : ℝ) ^ 2 - 400 * (c3 : ℝ) * N
  have h81 :
      81 * D =
        (9 * (c0 : ℝ)) * (9 * (c4 : ℝ)) - (9 * (c1 : ℝ)) ^ 2 - 32400 * (c3 : ℝ) * N := by
    dsimp [D]
    ring
  rw [h9c0, h9c4, h9c1, hc3r] at h81
  have hlin : (90 : ℝ) * N - 32499 =
      (4 * N + 3610) * (N + 3607) - (2 * N - 3613) ^ 2 - 32400 * 1 * N := by
    ring
  have h81pos : 0 ≤ 81 * D := by linarith
  have hineq : 0 ≤ D := (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < 81)).mp h81pos
  have hdiff :
      ((c0 : ℝ) / N) * ((c4 : ℝ) / N) - ((c1 : ℝ) / N) ^ 2 - 400 * ((c3 : ℝ) / N) =
        D / N ^ 2 := by
    dsimp [D]
    field_simp [hNpos.ne']
  rw [← sub_nonneg, hdiff]
  exact div_nonneg hineq (sq_nonneg N)

end GnGadget

namespace WzRobust

abbrev HyperIdx := Fin 6
abbrev HVert := Fin 10
abbrev WZState := Fin 5

def hyperTriple : HyperIdx → HVert × HVert × HVert
  | 0 => (1, 0, 2)
  | 1 => (8, 2, 5)
  | 2 => (6, 5, 4)
  | 3 => (1, 4, 3)
  | 4 => (6, 3, 7)
  | 5 => (8, 7, 9)

def isTransversal (v : HVert) : Bool :=
  v == 1 || v == 6 || v == 8

def stateEdge (st : WZState) (abc : HVert × HVert × HVert) (x y : HVert) : Bool :=
  let (a, b, c) := abc
  if x == y then false
  else match st.val with
    | 0 => (x == a || x == b || x == c) && (y == a || y == b || y == c)
    | 1 => (x == a && y == b) || (x == b && y == a)
    | 2 => (x == a && y == c) || (x == c && y == a)
    | 3 => (x == b && y == c) || (x == c && y == b)
    | _ => false

def wzAdjBool (ψ : HyperIdx → Bool → WZState) (p q : HVert × Bool) : Bool :=
  (p.1 == q.1 && isTransversal p.1 && p.2 != q.2) ||
    (p.2 == q.2 && ([0, 1, 2, 3, 4, 5] : List HyperIdx).any fun e =>
      stateEdge (ψ e p.2) (hyperTriple e) p.1 q.1)

lemma stateEdge_symm (st : WZState) (abc : HVert × HVert × HVert) (x y : HVert) :
    stateEdge st abc x y = stateEdge st abc y x := by
  fin_cases st <;> simp [stateEdge] <;> grind

lemma stateEdge_self (st : WZState) (abc : HVert × HVert × HVert) (x : HVert) :
    stateEdge st abc x x = false := by
  simp [stateEdge]

def wzGraph (ψ : HyperIdx → Bool → WZState) : SimpleGraph (HVert × Bool) where
  Adj p q := wzAdjBool ψ p q = true
  symm := ⟨fun p q h => by
    simp only [wzAdjBool, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, List.any_eq_true,
      beq_iff_eq] at h ⊢
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨hb, e, he, hed⟩
    · left
      exact ⟨⟨h1.symm, h1 ▸ h2⟩, h3.symm⟩
    · right
      refine ⟨hb.symm, e, he, ?_⟩
      rw [← hb, stateEdge_symm]
      exact hed⟩
  loopless := ⟨fun p h => by
    simp only [wzAdjBool, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, List.any_eq_true,
      beq_iff_eq] at h
    rcases h with ⟨_, hne⟩ | ⟨_, _, _, hed⟩
    · exact hne rfl
    · rw [stateEdge_self] at hed
      cases hed⟩

def allHVerts : List (HVert × Bool) :=
  (List.finRange 10).flatMap fun v => [(v, false), (v, true)]

lemma mem_allHVerts (z : HVert × Bool) : z ∈ allHVerts := by
  rcases z with ⟨v, b⟩
  simp only [allHVerts, List.mem_flatMap, List.mem_finRange, List.mem_cons, List.not_mem_nil,
    or_false, true_and]
  exact ⟨v, by cases b <;> simp⟩

def reachStep (adj : HVert × Bool → HVert × Bool → Bool) :
    ℕ → List (HVert × Bool) → List (HVert × Bool)
  | 0, acc => acc
  | k + 1, acc =>
      let added := allHVerts.filter fun w => !acc.elem w && acc.any fun y => adj y w
      if added == [] then acc else reachStep adj k (acc ++ added)

def wzReachBool (ψ : HyperIdx → Bool → WZState) (z : HVert × Bool) : Bool :=
  (reachStep (wzAdjBool ψ) 20 [(0, false)]).elem z

lemma reachStep_sound (ψ : HyperIdx → Bool → WZState) :
    ∀ (k : ℕ) (acc : List (HVert × Bool)),
      (∀ y ∈ acc, (wzGraph ψ).Reachable (0, false) y) →
      ∀ z ∈ reachStep (wzAdjBool ψ) k acc, (wzGraph ψ).Reachable (0, false) z := by
  intro k
  induction k with
  | zero =>
      intro acc hacc z hz
      exact hacc z hz
  | succ k ih =>
      intro acc hacc z hz
      simp only [reachStep] at hz
      split_ifs at hz with hemp
      · exact hacc z hz
      · refine ih _ (fun w hw => ?_) z hz
        simp only [List.mem_append, List.mem_filter, Bool.and_eq_true, List.any_eq_true] at hw
        rcases hw with hw1 | ⟨_, _, y, hy, hadj⟩
        · exact hacc w hw1
        · exact (hacc y hy).trans (SimpleGraph.Adj.reachable hadj)

lemma reachStep_mono (adj : HVert × Bool → HVert × Bool → Bool) :
    ∀ (k : ℕ) (acc : List (HVert × Bool)) {z : HVert × Bool},
      z ∈ acc → z ∈ reachStep adj k acc := by
  intro k
  induction k with
  | zero =>
      intro acc z hz
      exact hz
  | succ k ih =>
      intro acc z hz
      simp only [reachStep]
      split_ifs
      · exact hz
      · exact ih _ (List.mem_append_left _ hz)

lemma walk_mem_of_closed {V : Type*} {G : SimpleGraph V} {s : List V}
    (hclosed : ∀ a ∈ s, ∀ b, G.Adj a b → b ∈ s) :
    ∀ {u z : V} (_ : G.Walk u z), u ∈ s → z ∈ s
  | _, _, .nil, hu => hu
  | _, _, .cons hab p', hu => walk_mem_of_closed hclosed p' (hclosed _ hu _ hab)

lemma reachStep_of_walk (ψ : HyperIdx → Bool → WZState) :
    ∀ (k : ℕ) (acc : List (HVert × Bool)) {u z : HVert × Bool} (p : (wzGraph ψ).Walk u z),
      u ∈ acc → p.length ≤ k → z ∈ reachStep (wzAdjBool ψ) k acc := by
  intro k
  induction k with
  | zero =>
      intro acc u z p hu hlen
      cases p with
      | nil => exact hu
      | cons _ p' => simp at hlen
  | succ k ih =>
      intro acc u z p hu hlen
      simp only [reachStep]
      split_ifs with hemp
      · refine walk_mem_of_closed (fun a ha b hab => ?_) p hu
        by_contra hb
        have hmem : b ∈ allHVerts.filter fun w => !acc.elem w && acc.any fun y => wzAdjBool ψ y w := by
          simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem,
            decide_eq_false_iff_not, List.any_eq_true]
          exact ⟨mem_allHVerts b, hb, a, ha, hab⟩
        rw [beq_iff_eq] at hemp
        rw [hemp] at hmem
        cases hmem
      · cases p with
        | nil => exact reachStep_mono (wzAdjBool ψ) k _ (List.mem_append_left _ hu)
        | @cons _ b _ hab p' =>
            refine ih (acc ++ _) p' ?_ (by simp at hlen; omega)
            by_cases hb : b ∈ acc
            · exact List.mem_append_left _ hb
            · refine List.mem_append_right _ ?_
              simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem,
                decide_eq_false_iff_not, List.any_eq_true]
              exact ⟨mem_allHVerts b, hb, u, hu, hab⟩

lemma wzReachBool_iff (ψ : HyperIdx → Bool → WZState) (z : HVert × Bool) :
    wzReachBool ψ z = true ↔ (wzGraph ψ).Reachable (0, false) z := by
  rw [wzReachBool, List.elem_eq_mem, decide_eq_true_eq]
  constructor
  · exact reachStep_sound ψ 20 [(0, false)] (fun y hy => by
      simp only [List.mem_singleton] at hy
      subst hy
      exact SimpleGraph.Reachable.refl _) z
  · intro hr
    obtain ⟨w⟩ := hr
    let p := w.toPath
    have hlen : p.val.length < Fintype.card (HVert × Bool) := p.2.length_lt
    have hcard : Fintype.card (HVert × Bool) = 20 := by decide
    have hle : p.val.length ≤ 20 := by omega
    exact reachStep_of_walk ψ 20 [(0, false)] p.val (by simp) hle

def hollomMaskState (m : Fin 64) (e : HyperIdx) (l : Bool) : WZState :=
  if m.val.testBit e.val == l then 0 else 4

def hollomMaskReach (m : Fin 64) (l : Bool) : Bool :=
  wzReachBool (hollomMaskState m) (9, l)

lemma hollom_count_false :
    ((List.finRange 64).filter fun m => hollomMaskReach m false).length = 12 := by
  decide

lemma hollom_count_true :
    ((List.finRange 64).filter fun m => hollomMaskReach m true).length = 13 := by
  decide

def pairState (i : Fin 27) : WZState × WZState :=
  match i.val with
  | 0 => (0, 2) | 1 => (2, 0)
  | 2 => (4, 1) | 3 => (1, 4)
  | 4 => (0, 0) | 5 => (4, 4)
  | 6 => (1, 1) | 7 => (2, 2)
  | 8 => (0, 1) | 9 => (1, 0)
  | 10 => (4, 2) | 11 => (2, 4)
  | 12 => (0, 4) | 13 => (4, 0)
  | 14 => (1, 2) | 15 => (2, 1)
  | 16 => (0, 4) | 17 => (4, 0)
  | 18 => (3, 0) | 19 => (3, 1) | 20 => (3, 2) | 21 => (3, 3) | 22 => (3, 4)
  | 23 => (0, 3) | 24 => (1, 3) | 25 => (2, 3) | _ => (4, 3)

noncomputable def pairWeight (p : WZState → ℝ) (i : Fin 27) : ℝ :=
  match i.val with
  | 12 | 13 => (p 1) ^ 2
  | 16 | 17 => p 0 * p 4 - (p 1) ^ 2
  | _ => p (pairState i).1 * p (pairState i).2

def swapLayer (i : Fin 27) : Fin 27 :=
  match i.val with
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
  | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7
  | 8 => 9 | 9 => 8 | 10 => 11 | 11 => 10
  | 12 => 13 | 13 => 12 | 14 => 15 | 15 => 14
  | 16 => 17 | 17 => 16
  | 18 => 23 | 19 => 24 | 20 => 25 | 21 => 21 | 22 => 26
  | 23 => 18 | 24 => 19 | 25 => 20 | _ => 22

def swapE0 (i : Fin 27) : Fin 27 :=
  match i.val with
  | 8 => 9 | 9 => 8 | 10 => 11 | 11 => 10
  | 12 => 14 | 14 => 12 | 13 => 15 | 15 => 13
  | _ => i

lemma swapLayer_invol : ∀ i : Fin 27, swapLayer (swapLayer i) = i := by decide
lemma swapE0_invol : ∀ i : Fin 27, swapE0 (swapE0 i) = i := by decide
lemma swapLayer_low : ∀ i : Fin 27, (swapLayer i).val < 16 ↔ i.val < 16 := by decide
lemma swapE0_low : ∀ i : Fin 27, (swapE0 i).val < 16 ↔ i.val < 16 := by decide
lemma swapLayer_pairState :
    ∀ i : Fin 27, pairState (swapLayer i) = ((pairState i).2, (pairState i).1) := by
  decide

abbrev Config27 := HyperIdx → Fin 27

def firstLow (c : Config27) : Option HyperIdx :=
  if (c 0).val < 16 then some 0
  else if (c 1).val < 16 then some 1
  else if (c 2).val < 16 then some 2
  else if (c 3).val < 16 then some 3
  else if (c 4).val < 16 then some 4
  else if (c 5).val < 16 then some 5
  else none

def toState (c : Config27) (e : HyperIdx) (l : Bool) : WZState :=
  if l then (pairState (c e)).2 else (pairState (c e)).1

def embedTriple (e : HyperIdx) (x : Fin 3) : HVert :=
  match x.val with
  | 0 => (hyperTriple e).1
  | 1 => (hyperTriple e).2.1
  | _ => (hyperTriple e).2.2

def posRight (v : HVert) : ℕ :=
  match v.val with
  | 0 => 0 | 2 => 1 | 5 => 2 | 4 => 3 | 3 => 4 | 7 => 5 | 9 => 6 | _ => 0

def cutVert (e0 : HyperIdx) (v : HVert) : Bool :=
  !isTransversal v && decide (e0.val + 1 ≤ posRight v)

def flipMap (e0 : HyperIdx) (z : HVert × Bool) : HVert × Bool :=
  (z.1, z.2 != cutVert e0 z.1)

def localAdj (i : Fin 27) (p q : Fin 3 × Bool) : Bool :=
  (p.1 == 0 && q.1 == 0 && p.2 != q.2) ||
    (p.2 == q.2 && stateEdge (if p.2 then (pairState i).2 else (pairState i).1)
      (0, 1, 2) ⟨p.1.val, by omega⟩ ⟨q.1.val, by omega⟩)

def allLocalVerts : List (Fin 3 × Bool) :=
  [(0, false), (0, true), (1, false), (1, true), (2, false), (2, true)]

def localStep (adj : Fin 3 × Bool → Fin 3 × Bool → Bool) :
    ℕ → List (Fin 3 × Bool) → List (Fin 3 × Bool)
  | 0, acc => acc
  | k + 1, acc =>
      let added := allLocalVerts.filter fun w => !acc.elem w && acc.any fun y => adj y w
      if added == [] then acc else localStep adj k (acc ++ added)

def localReach (i : Fin 27) (u v : Fin 3 × Bool) : Bool :=
  (localStep (localAdj i) 6 [u]).elem v

def localFlip (u : Fin 3 × Bool) : Fin 3 × Bool :=
  (u.1, if u.1 == 2 then !u.2 else u.2)

lemma localStep_edge_reach :
    ∀ (i : Fin 27) (u v : Fin 3 × Bool), i.val < 16 → localAdj i u v = true →
      localReach (swapE0 i) (localFlip u) (localFlip v) = true := by
  decide

lemma embedTriple_transversal : ∀ e : HyperIdx, isTransversal (embedTriple e 0) = true := by
  decide

lemma cutVert_lt : ∀ (e0 h : HyperIdx), h.val < e0.val →
    cutVert e0 (embedTriple h 0) = false ∧
    cutVert e0 (embedTriple h 1) = false ∧
    cutVert e0 (embedTriple h 2) = false := by
  decide

lemma cutVert_eq : ∀ e0 : HyperIdx,
    cutVert e0 (embedTriple e0 0) = false ∧
    cutVert e0 (embedTriple e0 1) = false ∧
    cutVert e0 (embedTriple e0 2) = true := by
  decide

lemma cutVert_gt : ∀ (e0 h : HyperIdx), e0.val < h.val →
    cutVert e0 (embedTriple h 0) = false ∧
    cutVert e0 (embedTriple h 1) = true ∧
    cutVert e0 (embedTriple h 2) = true := by
  decide

lemma cutVert_zero_nine : ∀ e0 : HyperIdx, cutVert e0 0 = false ∧ cutVert e0 9 = true := by
  decide

lemma cutVert_transversal : ∀ (e0 : HyperIdx) (v : HVert),
    isTransversal v = true → cutVert e0 v = false := by
  decide

lemma stateEdge_embed : ∀ (st : WZState) (e : HyperIdx) (x y : Fin 3),
    stateEdge st (hyperTriple e) (embedTriple e x) (embedTriple e y) =
      stateEdge st (0, 1, 2) ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ := by
  decide

lemma stateEdge_mem_embed : ∀ (st : WZState) (e : HyperIdx) (u v : HVert),
    stateEdge st (hyperTriple e) u v = true →
      (embedTriple e 0 = u ∨ embedTriple e 1 = u ∨ embedTriple e 2 = u) ∧
      (embedTriple e 0 = v ∨ embedTriple e 1 = v ∨ embedTriple e 2 = v) := by
  decide

def foldBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * foldBits bs

def bool6ToFin64 (b : HyperIdx → Bool) : Fin 64 :=
  ⟨foldBits [b 0, b 1, b 2, b 3, b 4, b 5], by
    have h0 : (if b 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h1 : (if b 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h2 : (if b 2 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h3 : (if b 3 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h4 : (if b 4 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h5 : (if b 5 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    simp only [foldBits]; omega⟩

lemma testBit_zero_fold (b : Bool) (n : ℕ) :
    ((if b then 1 else 0) + 2 * n).testBit 0 = b := by
  cases b <;> simp [Nat.testBit_zero]

lemma testBit_zero_single (b : Bool) :
    (if b then (1 : ℕ) else 0).testBit 0 = b := by
  cases b <;> decide

lemma testBit_succ_fold (b : Bool) (n k : ℕ) :
    ((if b then 1 else 0) + 2 * n).testBit (k + 1) = n.testBit k := by
  cases b
  · simp [Nat.testBit_succ]
  · simp only [↓reduceIte, Nat.testBit_succ]
    simpa [Nat.shiftRight_succ] using congrFun (congrArg Nat.testBit (by omega : (1 + 2 * n) / 2 = n)) k

lemma testBit_bool6ToFin64 (b : HyperIdx → Bool) (e : HyperIdx) :
    (bool6ToFin64 b).val.testBit e.val = b e := by
  fin_cases e
  · simp only [bool6ToFin64, foldBits, testBit_zero_fold]; rfl
  · simp only [bool6ToFin64, foldBits, testBit_succ_fold, testBit_zero_fold]; rfl
  · simp only [bool6ToFin64, foldBits, testBit_succ_fold, testBit_zero_fold]; rfl
  · simp only [bool6ToFin64, foldBits, testBit_succ_fold, testBit_zero_fold]; rfl
  · simp only [bool6ToFin64, foldBits, testBit_succ_fold, testBit_zero_fold]; rfl
  · simp only [bool6ToFin64, foldBits, testBit_succ_fold, Nat.mul_zero,
      Nat.add_zero, testBit_zero_single]; rfl

lemma bool6ToFin64_left_inv :
    ∀ m : Fin 64, bool6ToFin64 (fun e => m.val.testBit e.val) = m := by
  decide

lemma cutVert_embed (e : HyperIdx) (w : Fin 3) :
    cutVert e (embedTriple e w) = (w == 2) := by
  decide +revert

def filterPairList (s : WZState × WZState) : List (Fin 27) :=
  (List.finRange 27).filter fun i => pairState i == s

lemma filterPairList_eq (a b : WZState) :
    filterPairList (a, b) =
      match a.val, b.val with
      | 0, 2 => [0] | 2, 0 => [1]
      | 4, 1 => [2] | 1, 4 => [3]
      | 0, 0 => [4] | 4, 4 => [5]
      | 1, 1 => [6] | 2, 2 => [7]
      | 0, 1 => [8] | 1, 0 => [9]
      | 4, 2 => [10] | 2, 4 => [11]
      | 0, 4 => [12, 16] | 4, 0 => [13, 17]
      | 1, 2 => [14] | 2, 1 => [15]
      | 3, 0 => [18] | 3, 1 => [19] | 3, 2 => [20] | 3, 3 => [21] | 3, 4 => [22]
      | 0, 3 => [23] | 1, 3 => [24] | 2, 3 => [25] | _, _ => [26] := by
  decide +revert

def hiSet : Finset (Fin 27) := Finset.univ.filter fun i : Fin 27 => 16 ≤ i.val
def coreSet : Finset (Fin 27) := Finset.univ.filter fun i : Fin 27 => i = 16 ∨ i = 17

lemma coreSet_eq : coreSet = {16, 17} := by decide
lemma hiList_toFinset :
    hiSet = ([16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26] : List (Fin 27)).toFinset := by
  decide

section ClassicalSection
open scoped Classical

lemma mem_list_hyper6 (e : HyperIdx) : e ∈ ([0, 1, 2, 3, 4, 5] : List HyperIdx) := by
  fin_cases e <;> simp

lemma hyperIdx_cases (e : HyperIdx) :
    e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by
  decide +revert

lemma fin3_cases (w : Fin 3) : w = 0 ∨ w = 1 ∨ w = 2 := by
  decide +revert

lemma firstLow_eq_some_iff (c : Config27) (e0 : HyperIdx) :
    firstLow c = some e0 ↔ (c e0).val < 16 ∧ ∀ e : HyperIdx, e.val < e0.val → 16 ≤ (c e).val := by
  constructor
  · intro h
    unfold firstLow at h
    split_ifs at h with h0 h1 h2 h3 h4 h5
    · cases h; exact ⟨h0, fun e he => by omega⟩
    · cases h; refine ⟨h1, fun e he => ?_⟩
      rcases hyperIdx_cases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (norm_num at he; try omega)
    · cases h; refine ⟨h2, fun e he => ?_⟩
      rcases hyperIdx_cases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (norm_num at he; try omega)
    · cases h; refine ⟨h3, fun e he => ?_⟩
      rcases hyperIdx_cases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (norm_num at he; try omega)
    · cases h; refine ⟨h4, fun e he => ?_⟩
      rcases hyperIdx_cases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (norm_num at he; try omega)
    · cases h; refine ⟨h5, fun e he => ?_⟩
      rcases hyperIdx_cases e with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (norm_num at he; try omega)
  · rintro ⟨hlt, hmin⟩
    rcases hyperIdx_cases e0 with rfl | rfl | rfl | rfl | rfl | rfl
    · unfold firstLow; rw [if_pos hlt]
    · have ha0 : ¬ (c 0).val < 16 := by have := hmin 0 (by decide); omega
      unfold firstLow; rw [if_neg ha0, if_pos hlt]
    · have ha0 : ¬ (c 0).val < 16 := by have := hmin 0 (by decide); omega
      have ha1 : ¬ (c 1).val < 16 := by have := hmin 1 (by decide); omega
      unfold firstLow; rw [if_neg ha0, if_neg ha1, if_pos hlt]
    · have ha0 : ¬ (c 0).val < 16 := by have := hmin 0 (by decide); omega
      have ha1 : ¬ (c 1).val < 16 := by have := hmin 1 (by decide); omega
      have ha2 : ¬ (c 2).val < 16 := by have := hmin 2 (by decide); omega
      unfold firstLow; rw [if_neg ha0, if_neg ha1, if_neg ha2, if_pos hlt]
    · have ha0 : ¬ (c 0).val < 16 := by have := hmin 0 (by decide); omega
      have ha1 : ¬ (c 1).val < 16 := by have := hmin 1 (by decide); omega
      have ha2 : ¬ (c 2).val < 16 := by have := hmin 2 (by decide); omega
      have ha3 : ¬ (c 3).val < 16 := by have := hmin 3 (by decide); omega
      unfold firstLow; rw [if_neg ha0, if_neg ha1, if_neg ha2, if_neg ha3, if_pos hlt]
    · have ha0 : ¬ (c 0).val < 16 := by have := hmin 0 (by decide); omega
      have ha1 : ¬ (c 1).val < 16 := by have := hmin 1 (by decide); omega
      have ha2 : ¬ (c 2).val < 16 := by have := hmin 2 (by decide); omega
      have ha3 : ¬ (c 3).val < 16 := by have := hmin 3 (by decide); omega
      have ha4 : ¬ (c 4).val < 16 := by have := hmin 4 (by decide); omega
      unfold firstLow; rw [if_neg ha0, if_neg ha1, if_neg ha2, if_neg ha3, if_neg ha4, if_pos hlt]

lemma firstLow_eq_none_iff (c : Config27) :
    firstLow c = none ↔ ∀ e : HyperIdx, 16 ≤ (c e).val := by
  unfold firstLow
  split_ifs with h0 h1 h2 h3 h4 h5 <;> simp
  · exact ⟨0, h0⟩
  · exact ⟨1, h1⟩
  · exact ⟨2, h2⟩
  · exact ⟨3, h3⟩
  · exact ⟨4, h4⟩
  · exact ⟨5, h5⟩
  · intro e
    rcases hyperIdx_cases e with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

def invCfg (c : Config27) : Config27 :=
  match firstLow c with
  | none => c
  | some e0 => fun e =>
      if e = e0 then swapE0 (c e)
      else if e0.val < e.val then swapLayer (c e)
      else c e

lemma invCfg_apply_some (c : Config27) (e0 e : HyperIdx) (h : firstLow c = some e0) :
    invCfg c e = if e = e0 then swapE0 (c e) else if e0.val < e.val then swapLayer (c e) else c e := by
  simp [invCfg, h]

lemma firstLow_invCfg (c : Config27) : firstLow (invCfg c) = firstLow c := by
  cases h : firstLow c with
  | none => simp [invCfg, h]
  | some e0 =>
      rw [firstLow_eq_some_iff]
      have h0 := (firstLow_eq_some_iff c e0).mp h
      refine ⟨?_, fun e he => ?_⟩
      · simp [invCfg_apply_some c e0 e0 h, swapE0_low, h0.1]
      · have hne : e ≠ e0 := fun heq => by subst heq; omega
        have hnlt : ¬ e0.val < e.val := by omega
        simp [invCfg_apply_some c e0 e h, hne, hnlt, h0.2 e he]

lemma invCfg_invol (c : Config27) : invCfg (invCfg c) = c := by
  cases h : firstLow c with
  | none => simp [invCfg, h]
  | some e0 =>
      ext e
      have hinv : firstLow (invCfg c) = some e0 := by rw [firstLow_invCfg, h]
      rw [invCfg_apply_some (invCfg c) e0 e hinv, invCfg_apply_some c e0 e h]
      split_ifs with he1 he2
      · simp [swapE0_invol]
      · simp [swapLayer_invol]
      · rfl

lemma pairWeight_nonneg {p : WZState → ℝ} (hnn : ∀ s, 0 ≤ p s)
    (hΔ : 0 ≤ p 0 * p 4 - (p 1) ^ 2) (i : Fin 27) : 0 ≤ pairWeight p i := by
  fin_cases i <;> simp only [pairWeight]
  all_goals first | exact hΔ | exact sq_nonneg _ | exact mul_nonneg (hnn _) (hnn _)

lemma pairWeight_swapLayer {p : WZState → ℝ} (h12 : p 1 = p 2) (i : Fin 27) :
    pairWeight p (swapLayer i) = pairWeight p i := by
  fin_cases i <;> simp [swapLayer, pairWeight, pairState, h12] <;> ring

lemma pairWeight_swapE0 {p : WZState → ℝ} (h12 : p 1 = p 2) (i : Fin 27) :
    pairWeight p (swapE0 i) = pairWeight p i := by
  fin_cases i <;> simp [swapE0, pairWeight, pairState, h12] <;> ring

lemma prod_pairWeight_invCfg {p : WZState → ℝ} (h12 : p 1 = p 2) (c : Config27) :
    ∏ e : HyperIdx, pairWeight p (invCfg c e) = ∏ e : HyperIdx, pairWeight p (c e) := by
  cases h : firstLow c with
  | none => simp [invCfg, h]
  | some e0 =>
      refine Finset.prod_congr rfl fun e _ => ?_
      simp only [invCfg, h]
      split_ifs
      · exact pairWeight_swapE0 h12 _
      · exact pairWeight_swapLayer h12 _
      · rfl

lemma localStep_sound (ψ : HyperIdx → Bool → WZState) (e0 : HyperIdx) (j : Fin 27)
    (hj0 : ψ e0 false = (pairState j).1) (hj1 : ψ e0 true = (pairState j).2)
    (s : Fin 3 × Bool) :
    ∀ (k : ℕ) (acc : List (Fin 3 × Bool)),
      (∀ y ∈ acc, (wzGraph ψ).Reachable (embedTriple e0 s.1, s.2) (embedTriple e0 y.1, y.2)) →
      ∀ t ∈ localStep (localAdj j) k acc,
        (wzGraph ψ).Reachable (embedTriple e0 s.1, s.2) (embedTriple e0 t.1, t.2) := by
  intro k
  induction k with
  | zero =>
      intro acc hacc t ht
      exact hacc t ht
  | succ k ih =>
      intro acc hacc t ht
      simp only [localStep] at ht
      split_ifs at ht
      · exact hacc t ht
      · refine ih _ (fun w hw => ?_) t ht
        simp only [List.mem_append, List.mem_filter, Bool.and_eq_true, List.any_eq_true] at hw
        rcases hw with hw1 | ⟨_, _, y, hy, hadj⟩
        · exact hacc w hw1
        · refine (hacc y hy).trans (SimpleGraph.Adj.reachable ?_)
          change wzAdjBool ψ (embedTriple e0 y.1, y.2) (embedTriple e0 w.1, w.2) = true
          simp only [localAdj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hadj
          simp only [wzAdjBool, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, List.any_eq_true,
            beq_iff_eq]
          rcases hadj with ⟨⟨hy1, hw1⟩, hne⟩ | ⟨hl, hed⟩
          · left
            rw [hy1, hw1]
            exact ⟨⟨rfl, embedTriple_transversal e0⟩, hne⟩
          · right
            refine ⟨hl, e0, mem_list_hyper6 e0, ?_⟩
            rw [stateEdge_embed]
            cases hyl : y.2 <;> simp only [hyl, Bool.false_eq_true, ↓reduceIte] at hj0 hj1 hed ⊢
            · rw [hj0]; exact hed
            · rw [hj1]; exact hed

lemma stateEdge_exists_embed (st : WZState) (e : HyperIdx) (u v : HVert)
    (h : stateEdge st (hyperTriple e) u v = true) :
    ∃ a b : Fin 3, embedTriple e a = u ∧ embedTriple e b = v ∧
      stateEdge st (0, 1, 2) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = true := by
  have hne_uv : u ≠ v := fun huv => by
    subst huv
    rw [stateEdge_self] at h
    cases h
  obtain ⟨ha, hb⟩ := stateEdge_mem_embed st e u v h
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  · exact absurd (ha.symm.trans hb) hne_uv
  · exact ⟨0, 1, ha, hb, by rw [← stateEdge_embed, ha, hb]; exact h⟩
  · exact ⟨0, 2, ha, hb, by rw [← stateEdge_embed, ha, hb]; exact h⟩
  · exact ⟨1, 0, ha, hb, by rw [← stateEdge_embed, ha, hb]; exact h⟩
  · exact absurd (ha.symm.trans hb) hne_uv
  · exact ⟨1, 2, ha, hb, by rw [← stateEdge_embed, ha, hb]; exact h⟩
  · exact ⟨2, 0, ha, hb, by rw [← stateEdge_embed, ha, hb]; exact h⟩
  · exact ⟨2, 1, ha, hb, by rw [← stateEdge_embed, ha, hb]; exact h⟩
  · exact absurd (ha.symm.trans hb) hne_uv

lemma bne_false_eq (b : Bool) : (b != false) = b := by cases b <;> rfl
lemma bne_true_eq (b : Bool) : (b != true) = !b := by cases b <;> rfl

lemma wzGraph_invCfg_reachable (c : Config27) (e0 : HyperIdx) (hfirst : firstLow c = some e0)
    {u v : HVert × Bool} (hr : (wzGraph (toState c)).Reachable u v) :
    (wzGraph (toState (invCfg c))).Reachable (flipMap e0 u) (flipMap e0 v) := by
  have hlow : (c e0).val < 16 := ((firstLow_eq_some_iff c e0).mp hfirst).1
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      clear ih
      change wzAdjBool (toState c) x y = true at hxy
      simp only [wzAdjBool, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, List.any_eq_true,
        beq_iff_eq] at hxy
      rcases hxy with ⟨⟨hxy1, htr⟩, hxy2⟩ | ⟨hl, e, _, hedge⟩
      · have hc := cutVert_transversal e0 x.1 htr
        have hc2 : cutVert e0 y.1 = false := hxy1 ▸ hc
        refine SimpleGraph.Adj.reachable ?_
        change wzAdjBool (toState (invCfg c)) (flipMap e0 x) (flipMap e0 y) = true
        simp only [wzAdjBool, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, List.any_eq_true,
          beq_iff_eq, flipMap]
        left
        refine ⟨⟨hxy1, htr⟩, ?_⟩
        rw [hc, hc2]
        simpa [bne_false_eq] using hxy2
      · obtain ⟨a, b, ha, hb, _⟩ := stateEdge_exists_embed _ e x.1 y.1 hedge
        rcases lt_trichotomy e.val e0.val with hlt | heq | hgt
        · have hca : cutVert e0 (embedTriple e a) = false := by
            obtain ⟨h0, h1, h2⟩ := cutVert_lt e0 e hlt
            fin_cases a <;> assumption
          have hcb : cutVert e0 (embedTriple e b) = false := by
            obtain ⟨h0, h1, h2⟩ := cutVert_lt e0 e hlt
            fin_cases b <;> assumption
          have hne : e ≠ e0 := fun heq2 => by subst heq2; omega
          have hnlt : ¬ e0.val < e.val := by omega
          refine SimpleGraph.Adj.reachable ?_
          change wzAdjBool (toState (invCfg c)) (flipMap e0 x) (flipMap e0 y) = true
          simp only [flipMap, ← ha, ← hb, hca, hcb, bne_false_eq]
          simp only [wzAdjBool, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, List.any_eq_true,
            beq_iff_eq]
          right
          refine ⟨hl, e, mem_list_hyper6 e, ?_⟩
          have hst : toState (invCfg c) e x.2 = toState c e x.2 := by
            simp [invCfg, hfirst, hne, hnlt, toState]
          rw [hst, ha, hb]
          exact hedge
        · have hee0 : e = e0 := Fin.ext heq
          subst hee0
          have hadj : localAdj (c e) (a, x.2) (b, x.2) = true := by
            simp only [localAdj, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne]
            right
            refine ⟨by simp, ?_⟩
            rw [← ha, ← hb, stateEdge_embed] at hedge
            cases hxl : x.2 <;> simp [hxl, toState] at hedge ⊢ <;> exact hedge
          have hloc : localReach (swapE0 (c e)) (localFlip (a, x.2)) (localFlip (b, x.2)) = true :=
            localStep_edge_reach (c e) (a, x.2) (b, x.2) hlow hadj
          rw [localReach, List.elem_eq_mem, decide_eq_true_eq] at hloc
          have hj0 : toState (invCfg c) e false = (pairState (swapE0 (c e))).1 := by
            simp [toState, invCfg, hfirst]
          have hj1 : toState (invCfg c) e true = (pairState (swapE0 (c e))).2 := by
            simp [toState, invCfg, hfirst]
          have hreach := localStep_sound (toState (invCfg c)) e (swapE0 (c e)) hj0 hj1
            (localFlip (a, x.2)) 6 [localFlip (a, x.2)]
            (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact SimpleGraph.Reachable.refl _)
            (localFlip (b, x.2)) hloc
          have hfx : flipMap e x = (embedTriple e (localFlip (a, x.2)).1, (localFlip (a, x.2)).2) := by
            simp only [flipMap, localFlip, ← ha, cutVert_embed]
            rcases fin3_cases a with rfl | rfl | rfl <;> simp
          have hfy : flipMap e y = (embedTriple e (localFlip (b, x.2)).1, (localFlip (b, x.2)).2) := by
            simp only [flipMap, localFlip, ← hb, ← hl, cutVert_embed]
            rcases fin3_cases b with rfl | rfl | rfl <;> simp
          rw [hfx, hfy]
          exact hreach
        · have hne : e ≠ e0 := fun heq2 => by subst heq2; omega
          have hst : ∀ l : Bool, toState (invCfg c) e l = toState c e (!l) := fun l => by
            cases l <;> simp [toState, invCfg, hfirst, hne, hgt, swapLayer_pairState]
          have hedge' : stateEdge (toState (invCfg c) e (!x.2)) (hyperTriple e) x.1 y.1 = true := by
            rw [hst (!x.2), Bool.not_not]; exact hedge
          have hstep : (wzGraph (toState (invCfg c))).Reachable (x.1, !x.2) (y.1, !x.2) :=
            SimpleGraph.Adj.reachable (by
              change wzAdjBool (toState (invCfg c)) (x.1, !x.2) (y.1, !x.2) = true
              simp only [wzAdjBool, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
                List.any_eq_true]
              right; exact ⟨beq_self_eq_true _, e, mem_list_hyper6 e, hedge'⟩)
          have hvert : ∀ t : HVert, isTransversal t = true → ∀ l : Bool,
              (wzGraph (toState (invCfg c))).Reachable (t, l) (t, !l) := fun t ht l =>
            SimpleGraph.Adj.reachable (by
              change wzAdjBool (toState (invCfg c)) (t, l) (t, !l) = true
              simp only [wzAdjBool, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
                List.any_eq_true]
              left; exact ⟨⟨beq_self_eq_true t, ht⟩, by cases l <;> decide⟩)
          obtain ⟨hc0, hc1, hc2⟩ := cutVert_gt e0 e hgt
          have htr0 : isTransversal (embedTriple e 0) = true := embedTriple_transversal e
          have hreach_flip : ∀ (w : Fin 3) (l : Bool),
              (wzGraph (toState (invCfg c))).Reachable (flipMap e0 (embedTriple e w, l)) (embedTriple e w, !l) := by
            intro w l
            fin_cases w
            · change (wzGraph (toState (invCfg c))).Reachable
                (embedTriple e 0, l != cutVert e0 (embedTriple e 0)) (embedTriple e 0, !l)
              rw [hc0, bne_false_eq]
              exact hvert _ htr0 l
            · change (wzGraph (toState (invCfg c))).Reachable
                (embedTriple e 1, l != cutVert e0 (embedTriple e 1)) (embedTriple e 1, !l)
              rw [hc1, bne_true_eq]
            · change (wzGraph (toState (invCfg c))).Reachable
                (embedTriple e 2, l != cutVert e0 (embedTriple e 2)) (embedTriple e 2, !l)
              rw [hc2, bne_true_eq]
          have hx_r : (wzGraph (toState (invCfg c))).Reachable (flipMap e0 x) (x.1, !x.2) := by
            simpa [ha] using hreach_flip a x.2
          have hy_r : (wzGraph (toState (invCfg c))).Reachable (flipMap e0 y) (y.1, !x.2) := by
            simpa [hb, hl] using hreach_flip b y.2
          exact (hx_r.trans hstep).trans hy_r.symm

noncomputable def cfgDiff (c : Config27) : ℝ :=
  (if (wzGraph (toState c)).Reachable (0, false) (9, false) then (1 : ℝ) else 0) -
  (if (wzGraph (toState c)).Reachable (0, false) (9, true) then (1 : ℝ) else 0)

lemma cfgDiff_invCfg (c : Config27) (e0 : HyperIdx) (hfirst : firstLow c = some e0) :
    cfgDiff (invCfg c) = - cfgDiff c := by
  have hiff : ∀ l : Bool,
      (wzGraph (toState (invCfg c))).Reachable (0, false) (9, !l) ↔
      (wzGraph (toState c)).Reachable (0, false) (9, l) := by
    intro l
    obtain ⟨hc0, hc9⟩ := cutVert_zero_nine e0
    have hf0 : flipMap e0 (0, false) = (0, false) := by simp [flipMap, hc0]
    have hf9 : flipMap e0 (9, l) = (9, !l) := by simp [flipMap, hc9]
    constructor
    · intro hr
      have hinv := wzGraph_invCfg_reachable (invCfg c) e0 (by rw [firstLow_invCfg, hfirst]) hr
      rw [invCfg_invol, hf0, show flipMap e0 (9, !l) = (9, l) by simp [flipMap, hc9]] at hinv
      exact hinv
    · intro hr
      have hfwd := wzGraph_invCfg_reachable c e0 hfirst hr
      rwa [hf0, hf9] at hfwd
  have hfalse := hiff false
  have htrue := hiff true
  simp only [Bool.not_false, Bool.not_true] at hfalse htrue
  simp only [cfgDiff, hfalse, htrue]
  ring

lemma sum_low_zero (p : WZState → ℝ) (h12 : p 1 = p 2) :
    ∑ c ∈ Finset.univ.filter (fun c : Config27 => (firstLow c).isSome = true),
      (∏ e : HyperIdx, pairWeight p (c e)) * cfgDiff c = 0 := by
  set S := Finset.univ.filter (fun c : Config27 => (firstLow c).isSome = true)
  have hneg : ∑ c ∈ S, (∏ e : HyperIdx, pairWeight p (c e)) * cfgDiff c =
      - ∑ c ∈ S, (∏ e : HyperIdx, pairWeight p (c e)) * cfgDiff c := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun c _ => invCfg c) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rwa [firstLow_invCfg]
    · intro a _ b _ hab
      have := congrArg invCfg hab
      rwa [invCfg_invol, invCfg_invol] at this
    · intro b hb
      refine ⟨invCfg b, ?_, invCfg_invol b⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rwa [firstLow_invCfg]
    · intro c hc
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.mp hc
      rw [prod_pairWeight_invCfg h12, cfgDiff_invCfg c e0 he0]
      ring
  linarith

def coreCfg (m : Fin 64) (e : HyperIdx) : Fin 27 :=
  if m.val.testBit e.val then 17 else 16

lemma toState_coreCfg (m : Fin 64) : toState (coreCfg m) = hollomMaskState m := by
  ext e l
  simp only [toState, coreCfg, hollomMaskState]
  cases hb : m.val.testBit e.val <;> cases l <;> rfl

lemma card_filter_fin64 (f : Fin 64 → Bool) :
    ((Finset.univ : Finset (Fin 64)).filter fun m => f m = true).card =
      ((List.finRange 64).filter f).length := by
  have hnodup : ((List.finRange 64).filter f).Nodup := (List.nodup_finRange 64).filter f
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext m
  simp

lemma sum_core_eq (p : WZState → ℝ) :
    ∑ c ∈ Finset.univ.filter (fun c : Config27 => ∀ e : HyperIdx, c e = 16 ∨ c e = 17),
      (∏ e : HyperIdx, pairWeight p (c e)) * cfgDiff c =
      - (p 0 * p 4 - (p 1) ^ 2) ^ 6 := by
  set S_core := Finset.univ.filter (fun c : Config27 => ∀ e : HyperIdx, c e = 16 ∨ c e = 17)
  have heq : ∑ c ∈ S_core, (∏ e : HyperIdx, pairWeight p (c e)) * cfgDiff c =
      ∑ m : Fin 64, (∏ e : HyperIdx, pairWeight p (coreCfg m e)) * cfgDiff (coreCfg m) := by
    refine Finset.sum_bij (fun c _ => bool6ToFin64 fun e => c e == 17) ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro a ha b hb hab
      simp only [S_core, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      ext e
      have htb := congrArg (fun m : Fin 64 => m.val.testBit e.val) hab
      simp only [testBit_bool6ToFin64] at htb
      rcases ha e with ha16 | ha17 <;> rcases hb e with hb16 | hb17
      · rw [ha16, hb16]
      · rw [ha16, hb17] at htb; simp at htb
      · rw [ha17, hb16] at htb; simp at htb
      · rw [ha17, hb17]
    · intro m _
      refine ⟨coreCfg m, ?_, ?_⟩
      · simp only [S_core, Finset.mem_filter, Finset.mem_univ, true_and]
        intro e
        by_cases h : m.val.testBit e.val = true <;> simp [coreCfg, h]
      · convert bool6ToFin64_left_inv m using 2
        ext e
        simp only [coreCfg]
        cases m.val.testBit e.val <;> decide
    · intro c hc
      simp only [S_core, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hce : coreCfg (bool6ToFin64 fun e => c e == 17) = c := by
        ext e
        simp only [coreCfg, testBit_bool6ToFin64]
        rcases hc e with h16 | h17
        · rw [h16]; decide
        · rw [h17]; decide
      rw [hce]
  rw [heq]
  have hw : ∀ m : Fin 64, ∏ e : HyperIdx, pairWeight p (coreCfg m e) = (p 0 * p 4 - (p 1) ^ 2) ^ 6 := by
    intro m
    calc ∏ e : HyperIdx, pairWeight p (coreCfg m e)
        = ∏ _e : HyperIdx, (p 0 * p 4 - (p 1) ^ 2) := by
            refine Finset.prod_congr rfl fun e _ => ?_
            simp only [coreCfg]
            split_ifs <;> simp [pairWeight]
      _ = (p 0 * p 4 - (p 1) ^ 2) ^ 6 := by simp
  simp_rw [hw, ← Finset.mul_sum]
  have hdiff : ∑ m : Fin 64, cfgDiff (coreCfg m) = -1 := by
    have hsplit : ∑ m : Fin 64, cfgDiff (coreCfg m) =
        (∑ m : Fin 64, if (wzGraph (toState (coreCfg m))).Reachable (0, false) (9, false) then (1 : ℝ) else 0) -
        (∑ m : Fin 64, if (wzGraph (toState (coreCfg m))).Reachable (0, false) (9, true) then (1 : ℝ) else 0) := by
      simp only [cfgDiff, Finset.sum_sub_distrib]
    rw [hsplit]
    have hcnt : ∀ l : Bool,
        (∑ m : Fin 64, if (wzGraph (toState (coreCfg m))).Reachable (0, false) (9, l) then (1 : ℝ) else 0) =
        (((List.finRange 64).filter fun m => hollomMaskReach m l).length : ℝ) := by
      intro l
      have h1 : ∀ m : Fin 64,
          (if (wzGraph (toState (coreCfg m))).Reachable (0, false) (9, l) then (1 : ℝ) else 0) =
          (if hollomMaskReach m l = true then (1 : ℝ) else 0) := by
        intro m
        have := wzReachBool_iff (hollomMaskState m) (9, l)
        rw [toState_coreCfg]
        simp only [hollomMaskReach] at this ⊢
        simp [this]
      simp_rw [h1, Finset.sum_boole, ← card_filter_fin64]
    rw [hcnt false, hcnt true, hollom_count_false, hollom_count_true]
    norm_num
  rw [hdiff]
  ring

lemma sum_list_toFinset_nodup {α : Type*} [DecidableEq α] (f : α → ℝ) :
    ∀ (l : List α), l.Nodup → ∑ i ∈ l.toFinset, f i = (l.map f).sum
  | [], _ => by simp
  | x :: xs, h => by
      rw [List.nodup_cons] at h
      have hx : x ∉ xs.toFinset := by simpa using h.1
      simp only [List.toFinset_cons, Finset.sum_insert hx, List.map_cons, List.sum_cons]
      rw [sum_list_toFinset_nodup f xs h.2]

lemma sum_pairWeight_filter_eq (p : WZState → ℝ) (s : WZState × WZState) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin 27 => pairState i = s), pairWeight p i = p s.1 * p s.2 := by
  have hfeq : Finset.univ.filter (fun i : Fin 27 => pairState i = s) =
      (filterPairList s).toFinset := by
    ext i
    simp [filterPairList]
  rw [hfeq, sum_list_toFinset_nodup (pairWeight p) (filterPairList s)
    ((List.nodup_finRange 27).filter _)]
  rcases s with ⟨a, b⟩
  rw [filterPairList_eq a b]
  fin_cases a <;> fin_cases b <;> (simp [pairWeight, pairState]; try ring)

lemma prod_sum_piFinset (s : HyperIdx → Finset (Fin 27)) (w : HyperIdx → Fin 27 → ℝ) :
    ∑ c ∈ Fintype.piFinset s, ∏ e : HyperIdx, w e (c e) =
      ∏ e : HyperIdx, ∑ i ∈ s e, w e i := by
  have h1 : ∑ c ∈ Fintype.piFinset s, ∏ e : HyperIdx, w e (c e) =
      ∑ c : Config27, ∏ e : HyperIdx, (if c e ∈ s e then w e (c e) else 0) := by
    have hfilt : Fintype.piFinset s =
        Finset.univ.filter (fun c : Config27 => c ∈ Fintype.piFinset s) := by
      ext c; simp
    have h_eq : ∑ c ∈ Fintype.piFinset s, ∏ e : HyperIdx, w e (c e) =
        ∑ c ∈ Finset.univ.filter (fun c : Config27 => c ∈ Fintype.piFinset s),
          ∏ e : HyperIdx, (if c e ∈ s e then w e (c e) else 0) := by
      rw [← hfilt]
      refine Finset.sum_congr rfl fun c hc => Finset.prod_congr rfl fun e _ => ?_
      rw [Fintype.mem_piFinset] at hc
      simp [hc e]
    rw [h_eq, Finset.sum_filter_of_ne]
    intro c _ hc
    by_contra hmem
    simp only [Fintype.mem_piFinset, not_forall] at hmem
    obtain ⟨e, he⟩ := hmem
    exact hc (Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he]))
  rw [h1, ← Fintype.prod_sum (fun e i => if i ∈ s e then w e i else 0)]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [show (∑ j : Fin 27, if j ∈ s e then w e j else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 27 => j ∈ s e), w e j from
    (Finset.sum_filter _ _).symm]
  congr 1
  ext i
  simp

lemma sum_config27_eq (p : WZState → ℝ) (f : (HyperIdx → Bool → WZState) → ℝ) :
    ∑ c : Config27, (∏ e : HyperIdx, pairWeight p (c e)) * f (toState c) =
      ∑ ψ : HyperIdx → Bool → WZState, (∏ e : HyperIdx, p (ψ e false) * p (ψ e true)) * f ψ := by
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset Config27) toState
    (fun c => (∏ e : HyperIdx, pairWeight p (c e)) * f (toState c))
  rw [← hfib]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  have hconst : ∑ c ∈ Finset.univ.filter (fun c : Config27 => toState c = ψ),
      (∏ e : HyperIdx, pairWeight p (c e)) * f (toState c) =
      (∑ c ∈ Finset.univ.filter (fun c : Config27 => toState c = ψ),
        ∏ e : HyperIdx, pairWeight p (c e)) * f ψ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c hc => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [hc]
  rw [hconst]
  congr 1
  have hpi : Finset.univ.filter (fun c : Config27 => toState c = ψ) =
      Fintype.piFinset (fun e : HyperIdx =>
        Finset.univ.filter fun i : Fin 27 => pairState i = (ψ e false, ψ e true)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hc e
      have h0 := congrFun (congrFun hc e) false
      have h1 := congrFun (congrFun hc e) true
      simp only [toState] at h0 h1
      exact Prod.ext h0 h1
    · intro hc
      ext e l
      have hce := hc e
      cases l <;> simp [toState, hce]
  rw [hpi, prod_sum_piFinset]
  refine Finset.prod_congr rfl fun e _ => ?_
  exact sum_pairWeight_filter_eq p (ψ e false, ψ e true)

theorem wz_robust (p : WZState → ℝ) (hnn : ∀ s, 0 ≤ p s) (hsum : ∑ s : WZState, p s = 1)
    (h12 : p 1 = p 2) (hpos3 : 0 < p 3) (hrob : 400 * p 3 ≤ p 0 * p 4 - (p 1) ^ 2) :
    ∑ ψ : HyperIdx → Bool → WZState,
      (∏ e : HyperIdx, p (ψ e false) * p (ψ e true)) *
        ((if (wzGraph ψ).Reachable (0, false) (9, false) then (1 : ℝ) else 0) -
         (if (wzGraph ψ).Reachable (0, false) (9, true) then (1 : ℝ) else 0)) < 0 := by
  let Δ : ℝ := p 0 * p 4 - (p 1) ^ 2
  have hΔpos : 0 < Δ := by linarith
  have hΔnn : 0 ≤ Δ := le_of_lt hΔpos
  have hpw_nn : ∀ i : Fin 27, 0 ≤ pairWeight p i := fun i => pairWeight_nonneg hnn hΔnn i
  rw [← sum_config27_eq p (fun ψ =>
    (if (wzGraph ψ).Reachable (0, false) (9, false) then (1 : ℝ) else 0) -
    (if (wzGraph ψ).Reachable (0, false) (9, true) then (1 : ℝ) else 0))]
  change ∑ c : Config27, (∏ e : HyperIdx, pairWeight p (c e)) * cfgDiff c < 0
  set S_low := Finset.univ.filter (fun c : Config27 => (firstLow c).isSome = true)
  set S_hi := Finset.univ.filter (fun c : Config27 => ∀ e : HyperIdx, 16 ≤ (c e).val)
  set S_core := Finset.univ.filter (fun c : Config27 => ∀ e : HyperIdx, c e = 16 ∨ c e = 17)
  have hpart1 : Finset.univ = S_low ∪ S_hi := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_union, S_low, S_hi, Finset.mem_filter, true_and, true_iff]
    cases h : firstLow c with
    | none => right; exact (firstLow_eq_none_iff c).mp h
    | some _ => left; simp
  have hdisj1 : Disjoint S_low S_hi := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [S_low, S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hnone : firstLow c = none := (firstLow_eq_none_iff c).mpr h2
    simp [hnone] at h1
  have hcore_sub : S_core ⊆ S_hi := by
    intro c hc
    simp only [S_core, S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    intro e
    rcases hc e with h | h <;> simp [h]
  have hsum_all : ∑ c : Config27, (∏ e : HyperIdx, pairWeight p (c e)) * cfgDiff c =
      (∑ c ∈ S_low, (∏ e : HyperIdx, pairWeight p (c e)) * cfgDiff c) +
      (∑ c ∈ S_core, (∏ e : HyperIdx, pairWeight p (c e)) * cfgDiff c) +
      (∑ c ∈ S_hi \ S_core, (∏ e : HyperIdx, pairWeight p (c e)) * cfgDiff c) := by
    calc ∑ c : Config27, (∏ e : HyperIdx, pairWeight p (c e)) * cfgDiff c
        = ∑ c ∈ S_low ∪ S_hi, (∏ e : HyperIdx, pairWeight p (c e)) * cfgDiff c := by
            rw [← hpart1]
      _ = (∑ c ∈ S_low, (∏ e : HyperIdx, pairWeight p (c e)) * cfgDiff c) +
          (∑ c ∈ S_hi, (∏ e : HyperIdx, pairWeight p (c e)) * cfgDiff c) :=
            Finset.sum_union hdisj1
      _ = (∑ c ∈ S_low, (∏ e : HyperIdx, pairWeight p (c e)) * cfgDiff c) +
          ((∑ c ∈ S_hi \ S_core, (∏ e : HyperIdx, pairWeight p (c e)) * cfgDiff c) +
           (∑ c ∈ S_core, (∏ e : HyperIdx, pairWeight p (c e)) * cfgDiff c)) := by
            rw [Finset.sum_sdiff hcore_sub]
      _ = _ := by ring
  have hbad_le : ∑ c ∈ S_hi \ S_core, (∏ e : HyperIdx, pairWeight p (c e)) * cfgDiff c ≤
      (∑ c ∈ S_hi, ∏ e : HyperIdx, pairWeight p (c e)) -
      (∑ c ∈ S_core, ∏ e : HyperIdx, pairWeight p (c e)) := by
    calc ∑ c ∈ S_hi \ S_core, (∏ e : HyperIdx, pairWeight p (c e)) * cfgDiff c
        ≤ ∑ c ∈ S_hi \ S_core, ∏ e : HyperIdx, pairWeight p (c e) := by
            refine Finset.sum_le_sum fun c _ => ?_
            have hw : 0 ≤ ∏ e : HyperIdx, pairWeight p (c e) :=
              Finset.prod_nonneg fun e _ => hpw_nn (c e)
            have hd : cfgDiff c ≤ 1 := by
              simp only [cfgDiff]
              split_ifs <;> norm_num
            nlinarith
      _ = (∑ c ∈ S_hi, ∏ e : HyperIdx, pairWeight p (c e)) -
          (∑ c ∈ S_core, ∏ e : HyperIdx, pairWeight p (c e)) := by
            have hs := Finset.sum_sdiff hcore_sub (f := fun c : Config27 => ∏ e : HyperIdx, pairWeight p (c e))
            linarith
  have hhi_eq : ∑ c ∈ S_hi, ∏ e : HyperIdx, pairWeight p (c e) =
      (∑ i ∈ hiSet, pairWeight p i) ^ 6 := by
    have hpi : S_hi = Fintype.piFinset (fun _ : HyperIdx => hiSet) := by
      ext c
      simp [S_hi, hiSet, Fintype.mem_piFinset]
    rw [hpi, prod_sum_piFinset]
    simp
  have hcore_eq2 : ∑ c ∈ S_core, ∏ e : HyperIdx, pairWeight p (c e) = 64 * Δ ^ 6 := by
    have hpi : S_core = Fintype.piFinset (fun _ : HyperIdx => coreSet) := by
      ext c
      simp [S_core, coreSet, Fintype.mem_piFinset]
    have hcsum : ∑ i ∈ coreSet, pairWeight p i = 2 * Δ := by
      rw [coreSet_eq, Finset.sum_pair (by decide)]
      have hw16 : pairWeight p 16 = Δ := rfl
      have hw17 : pairWeight p 17 = Δ := rfl
      rw [hw16, hw17]
      ring
    rw [hpi, prod_sum_piFinset, Finset.prod_const, Finset.card_fin, hcsum]
    ring
  have hhi_sum : ∑ i ∈ hiSet, pairWeight p i = 2 * Δ + 2 * p 3 - (p 3) ^ 2 := by
    rw [hiList_toFinset, sum_list_toFinset_nodup (pairWeight p) _ (by decide)]
    have h5 : p 0 + p 1 + p 2 + p 3 + p 4 = 1 := by
      simpa [Fin.sum_univ_five] using hsum
    have hw16 : pairWeight p 16 = Δ := rfl
    have hw17 : pairWeight p 17 = Δ := rfl
    have hw18 : pairWeight p 18 = p 3 * p 0 := rfl
    have hw19 : pairWeight p 19 = p 3 * p 1 := rfl
    have hw20 : pairWeight p 20 = p 3 * p 2 := rfl
    have hw21 : pairWeight p 21 = p 3 * p 3 := rfl
    have hw22 : pairWeight p 22 = p 3 * p 4 := rfl
    have hw23 : pairWeight p 23 = p 0 * p 3 := rfl
    have hw24 : pairWeight p 24 = p 1 * p 3 := rfl
    have hw25 : pairWeight p 25 = p 2 * p 3 := rfl
    have hw26 : pairWeight p 26 = p 4 * p 3 := rfl
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hw16, hw17, hw18, hw19, hw20, hw21, hw22, hw23, hw24, hw25, hw26]
    nlinarith [h5]
  have hhi_nn : 0 ≤ ∑ i ∈ hiSet, pairWeight p i :=
    Finset.sum_nonneg fun i _ => hpw_nn i
  have hhi_ub : ∑ i ∈ hiSet, pairWeight p i ≤ (401 / 200 : ℝ) * Δ := by
    rw [hhi_sum]
    have hsq : 0 ≤ (p 3) ^ 2 := sq_nonneg _
    linarith
  have hhi_pow : (∑ i ∈ hiSet, pairWeight p i) ^ 6 ≤ (401 / 400 : ℝ) ^ 6 * 64 * Δ ^ 6 := by
    calc (∑ i ∈ hiSet, pairWeight p i) ^ 6
        ≤ ((401 / 200 : ℝ) * Δ) ^ 6 := pow_le_pow_left₀ hhi_nn hhi_ub 6
      _ = (401 / 400 : ℝ) ^ 6 * 64 * Δ ^ 6 := by ring
  have hconst_neg : (401 / 400 : ℝ) ^ 6 * 64 - 65 < 0 := by norm_num
  have hΔ6_pos : 0 < Δ ^ 6 := pow_pos hΔpos 6
  have hlow0 := sum_low_zero p h12
  have hcore0 := sum_core_eq p
  change ∑ c ∈ S_core, (∏ e : HyperIdx, pairWeight p (c e)) * cfgDiff c = - Δ ^ 6 at hcore0
  rw [hsum_all, hlow0, hcore0]
  nlinarith [hbad_le, hhi_eq, hcore_eq2, hhi_pow, mul_neg_of_neg_of_pos hconst_neg hΔ6_pos]

end ClassicalSection

end WzRobust

namespace Gluing

open GnGadget WzRobust OMA.S_arxiv_2302_00031

abbrev HV : Type := Fin 10 ⊕ (Fin 6 × Fin 1202)

def mapV (e : Fin 6) : Option (Fin 1204) → HV
  | none => Sum.inl (embedTriple e 0)
  | some i =>
      if h0 : i.val = 0 then Sum.inl (embedTriple e 1)
      else if h1 : i.val = 1203 then Sum.inl (embedTriple e 2)
      else Sum.inr (e, ⟨i.val - 1, by omega⟩)

def fullG : GConfig 1204 := (fun _ => true, fun _ => true)

def isT (v : HV) : Bool :=
  match v with
  | Sum.inl w => isTransversal w
  | Sum.inr _ => false

def cfgEdge (cfg : GConfig 1204) : Option (Fin 1204) → Option (Fin 1204) → Bool
  | none, some i => cfg.1 i
  | some i, none => cfg.1 i
  | some i, some j =>
      if h : i.val + 1 = j.val then cfg.2 ⟨i.val, by omega⟩
      else if h2 : j.val + 1 = i.val then cfg.2 ⟨j.val, by omega⟩
      else false
  | none, none => false

lemma embedTriple_inj :
    ∀ (e : Fin 6) (x y : Fin 3), embedTriple e x = embedTriple e y → x = y := by
  decide

lemma hyperTriple_edge_unique :
    ∀ (e e' : Fin 6) (a b : Fin 3), a ≠ b →
      (∃ a', embedTriple e' a' = embedTriple e a) →
      (∃ b', embedTriple e' b' = embedTriple e b) →
      e = e' := by
  decide

lemma cfgEdge_symm (cfg : GConfig 1204) (x y : Option (Fin 1204)) :
    cfgEdge cfg x y = cfgEdge cfg y x := by
  cases x <;> cases y <;> simp only [cfgEdge]
  split_ifs with h1 h2 h3 <;> try rfl
  all_goals omega

section GluingClassical
open scoped Classical

lemma mapV_inj (e : Fin 6) : Function.Injective (mapV e) := by
  intro x y h
  cases x with
  | none =>
      cases y with
      | none => rfl
      | some j =>
          simp only [mapV] at h
          split_ifs at h
          · exact absurd (Fin.ext_iff.mp (embedTriple_inj e 0 1 (Sum.inl.inj h))) (by decide)
          · exact absurd (Fin.ext_iff.mp (embedTriple_inj e 0 2 (Sum.inl.inj h))) (by decide)
  | some i =>
      cases y with
      | none =>
          simp only [mapV] at h
          split_ifs at h
          · exact absurd (Fin.ext_iff.mp (embedTriple_inj e 1 0 (Sum.inl.inj h))) (by decide)
          · exact absurd (Fin.ext_iff.mp (embedTriple_inj e 2 0 (Sum.inl.inj h))) (by decide)
      | some j =>
          simp only [mapV] at h
          by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1203 <;>
            by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1203 <;>
            simp only [hi0, hi1, hj0, hj1, ↓reduceDIte] at h
          all_goals first
            | exact congrArg some (Fin.ext (by omega))
            | (exfalso; exact absurd (Fin.ext_iff.mp (embedTriple_inj e _ _ (Sum.inl.inj h))) (by decide))
            | (cases h)
            | (have hsub := Prod.ext_iff.mp (Sum.inr.inj h);
               have hval := Fin.ext_iff.mp hsub.2;
               dsimp at hval;
               exact congrArg some (Fin.ext (by omega)))

lemma mapV_term_or_inr (e : Fin 6) (x : Option (Fin 1204)) :
    (∃ a : Fin 3, mapV e x = Sum.inl (embedTriple e a)) ∨
    (∃ k : Fin 1202, mapV e x = Sum.inr (e, k)) := by
  cases x with
  | none => left; exact ⟨0, rfl⟩
  | some i =>
      simp only [mapV]
      split_ifs with h0 h1
      · left; exact ⟨1, rfl⟩
      · left; exact ⟨2, rfl⟩
      · right; exact ⟨⟨i.val - 1, by omega⟩, rfl⟩

lemma gadgetAdj_iff_full_and_cfg (cfg : GConfig 1204) (x y : Option (Fin 1204)) :
    (gadgetGraph cfg).Adj x y ↔
      (gadgetGraph fullG).Adj x y ∧ cfgEdge cfg x y = true := by
  cases x with
  | none =>
      cases y with
      | none => simp [gadgetGraph, fullG, cfgEdge]
      | some j => simp [gadgetGraph, fullG, cfgEdge]
  | some i =>
      cases y with
      | none => simp [gadgetGraph, fullG, cfgEdge]
      | some j =>
          simp only [gadgetGraph, fullG, cfgEdge]
          constructor
          · rintro ⟨k, hk, ⟨hi, hj⟩ | ⟨hj, hi⟩⟩
            · refine ⟨⟨k, trivial, Or.inl ⟨hi, hj⟩⟩, ?_⟩
              rw [dif_pos (by omega)]
              have hki : (⟨i.val, by omega⟩ : Fin 1203) = k := Fin.ext hi
              rw [hki]
              exact hk
            · refine ⟨⟨k, trivial, Or.inr ⟨hj, hi⟩⟩, ?_⟩
              rw [dif_neg (by omega), dif_pos (by omega)]
              have hkj : (⟨j.val, by omega⟩ : Fin 1203) = k := Fin.ext hj
              rw [hkj]
              exact hk
          · rintro ⟨⟨k, _, ⟨hi, hj⟩ | ⟨hj, hi⟩⟩, hc⟩
            · refine ⟨k, ?_, Or.inl ⟨hi, hj⟩⟩
              rw [dif_pos (by omega)] at hc
              have hki : (⟨i.val, by omega⟩ : Fin 1203) = k := Fin.ext hi
              rwa [← hki]
            · refine ⟨k, ?_, Or.inr ⟨hj, hi⟩⟩
              rw [dif_neg (by omega), dif_pos (by omega)] at hc
              have hkj : (⟨j.val, by omega⟩ : Fin 1203) = k := Fin.ext hj
              rwa [← hkj]

def HGraph : SimpleGraph HV where
  Adj u v := ∃ (e : Fin 6) (x y : Option (Fin 1204)),
    (gadgetGraph fullG).Adj x y ∧ mapV e x = u ∧ mapV e y = v
  symm := ⟨fun _ _ ⟨e, x, y, h, hx, hy⟩ => ⟨e, y, x, h.symm, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨e, _x, _y, h, hx, hy⟩ => h.ne (mapV_inj e (hx.trans hy.symm))⟩

lemma sym2_mapV_unique {e e' : Fin 6} {x y x' y' : Option (Fin 1204)}
    (hadj : (gadgetGraph fullG).Adj x y) (_hadj' : (gadgetGraph fullG).Adj x' y')
    (hsym : s(mapV e x, mapV e y) = s(mapV e' x', mapV e' y')) :
    e = e' ∧ ((x = x' ∧ y = y') ∨ (x = y' ∧ y = x')) := by
  have hee' : e = e' := by
    have hmem_x : mapV e x = mapV e' x' ∨ mapV e x = mapV e' y' := by
      have := Sym2.eq_iff.mp hsym
      rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
      · left; exact h1
      · right; exact h1
    have hmem_y : mapV e y = mapV e' x' ∨ mapV e y = mapV e' y' := by
      have := Sym2.eq_iff.mp hsym
      rcases this with ⟨_, h2⟩ | ⟨_, h2⟩
      · right; exact h2
      · left; exact h2
    rcases mapV_term_or_inr e x with ⟨a, ha⟩ | ⟨k, hk⟩
    · rcases mapV_term_or_inr e y with ⟨b, hb⟩ | ⟨k, hk⟩
      · have hab : a ≠ b := fun heq => by
          subst heq
          exact hadj.ne (mapV_inj e (ha.trans hb.symm))
        have hxa : ∃ a', embedTriple e' a' = embedTriple e a := by
          rcases hmem_x with hx | hx
          · rw [ha] at hx
            rcases mapV_term_or_inr e' x' with ⟨a', ha'⟩ | ⟨_, hbad⟩
            · exact ⟨a', Sum.inl.inj (hx.trans ha').symm⟩
            · rw [hbad] at hx; cases hx
          · rw [ha] at hx
            rcases mapV_term_or_inr e' y' with ⟨a', ha'⟩ | ⟨_, hbad⟩
            · exact ⟨a', Sum.inl.inj (hx.trans ha').symm⟩
            · rw [hbad] at hx; cases hx
        have hyb : ∃ b', embedTriple e' b' = embedTriple e b := by
          rcases hmem_y with hy | hy
          · rw [hb] at hy
            rcases mapV_term_or_inr e' x' with ⟨b', hb'⟩ | ⟨_, hbad⟩
            · exact ⟨b', Sum.inl.inj (hy.trans hb').symm⟩
            · rw [hbad] at hy; cases hy
          · rw [hb] at hy
            rcases mapV_term_or_inr e' y' with ⟨b', hb'⟩ | ⟨_, hbad⟩
            · exact ⟨b', Sum.inl.inj (hy.trans hb').symm⟩
            · rw [hbad] at hy; cases hy
        exact hyperTriple_edge_unique e e' a b hab hxa hyb
      · rw [hk] at hmem_y
        rcases hmem_y with hy | hy
        · rcases mapV_term_or_inr e' x' with ⟨_, hbad⟩ | ⟨_, hinr⟩
          · rw [hbad] at hy; cases hy
          · rw [hinr] at hy; exact (Prod.ext_iff.mp (Sum.inr.inj hy)).1
        · rcases mapV_term_or_inr e' y' with ⟨_, hbad⟩ | ⟨_, hinr⟩
          · rw [hbad] at hy; cases hy
          · rw [hinr] at hy; exact (Prod.ext_iff.mp (Sum.inr.inj hy)).1
    · rw [hk] at hmem_x
      rcases hmem_x with hx | hx
      · rcases mapV_term_or_inr e' x' with ⟨_, hbad⟩ | ⟨_, hinr⟩
        · rw [hbad] at hx; cases hx
        · rw [hinr] at hx; exact (Prod.ext_iff.mp (Sum.inr.inj hx)).1
      · rcases mapV_term_or_inr e' y' with ⟨_, hbad⟩ | ⟨_, hinr⟩
        · rw [hbad] at hx; cases hx
        · rw [hinr] at hx; exact (Prod.ext_iff.mp (Sum.inr.inj hx)).1
  refine ⟨hee', ?_⟩
  subst hee'
  rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨mapV_inj e h1, mapV_inj e h2⟩
  · right; exact ⟨mapV_inj e h1, mapV_inj e h2⟩

noncomputable def HProb (edge : Sym2 (HV × Bool)) : ℝ :=
  if ∃ v : HV, edge = s((v, false), (v, true)) then
    if ∃ v : HV, isT v = true ∧ edge = s((v, false), (v, true)) then 1 else 0
  else 1 / 2

lemma HProb_symm : IsSymmetricProb HGraph HProb := by
  refine ⟨fun edge _ => ?_, fun u v _ => ?_⟩
  · unfold HProb
    split_ifs <;> norm_num
  · have hf : ¬ ∃ w : HV, s((u, false), (v, false)) = s((w, false), (w, true)) := by
      rintro ⟨w, hw⟩
      rcases Sym2.eq_iff.mp hw with ⟨_, h2⟩ | ⟨h1, _⟩
      · simp at h2
      · simp at h1
    have ht : ¬ ∃ w : HV, s((u, true), (v, true)) = s((w, false), (w, true)) := by
      rintro ⟨w, hw⟩
      rcases Sym2.eq_iff.mp hw with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp at h1
      · simp at h2
    rw [HProb, if_neg hf, HProb, if_neg ht]

lemma sym2_vert_eq_iff (v w : HV) :
    s((v, false), (v, true)) = s((w, false), (w, true)) ↔ v = w := by
  constructor
  · intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (Prod.ext_iff.mp h1).1
    · simp at h1
  · intro h; subst h; rfl

lemma horiz_ne_vert (u v w : HV) (l : Bool) :
    s((u, l), (v, l)) ≠ s((w, false), (w, true)) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := (Prod.ext_iff.mp h1).2
    have := (Prod.ext_iff.mp h2).2
    cases l <;> contradiction
  · have := (Prod.ext_iff.mp h1).2
    have := (Prod.ext_iff.mp h2).2
    cases l <;> contradiction

abbrev Omega : Type := Fin 6 → Bool → GConfig 1204

lemma mem_bunkbed_vert_set (v : HV) :
    s((v, false), (v, true)) ∈ (bunkbed HGraph).edgeSet := by
  change (bunkbed HGraph).Adj (v, false) (v, true)
  simp [bunkbed]

lemma mem_bunkbed_horiz_set {e : Fin 6} {x y : Option (Fin 1204)}
    (h : (gadgetGraph fullG).Adj x y) (l : Bool) :
    s((mapV e x, l), (mapV e y, l)) ∈ (bunkbed HGraph).edgeSet := by
  change (bunkbed HGraph).Adj (mapV e x, l) (mapV e y, l)
  left
  exact ⟨rfl, ⟨e, x, y, h, rfl, rfl⟩⟩

lemma edgeSet_cases {ed : Sym2 (HV × Bool)} (hmem : ed ∈ (bunkbed HGraph).edgeSet) :
    (∃ v : HV, ed = s((v, false), (v, true))) ∨
    (∃ (e : Fin 6) (l : Bool) (x y : Option (Fin 1204)),
      (gadgetGraph fullG).Adj x y ∧ ed = s((mapV e x, l), (mapV e y, l))) := by
  induction ed using Sym2.ind with
  | _ p q =>
      change (bunkbed HGraph).Adj p q at hmem
      rcases hmem with ⟨hl, ⟨e, x, y, hadj, hx, hy⟩⟩ | ⟨hpq, hne⟩
      · right
        refine ⟨e, p.2, x, y, hadj, ?_⟩
        congr 1
        · exact Prod.ext hx.symm rfl
        · exact Prod.ext hy.symm hl.symm
      · left
        refine ⟨p.1, ?_⟩
        cases hp : p.2 <;> cases hq : q.2
        · exfalso; exact hne (hp.trans hq.symm)
        · congr 1
          · exact Prod.ext rfl hp
          · exact Prod.ext hpq.symm hq
        · rw [Sym2.eq_swap]
          congr 1
          · exact Prod.ext hpq.symm hq
          · exact Prod.ext rfl hp
        · exfalso; exact hne (hp.trans hq.symm)

noncomputable def mkSym2 (σ : Omega) (ed : Sym2 (HV × Bool)) : Bool :=
  if h : ∃ v : HV, ed = s((v, false), (v, true)) then isT h.choose
  else if hh : ∃ (e : Fin 6) (l : Bool) (x y : Option (Fin 1204)),
      (gadgetGraph fullG).Adj x y ∧ ed = s((mapV e x, l), (mapV e y, l)) then
    cfgEdge (σ hh.choose hh.choose_spec.choose)
      hh.choose_spec.choose_spec.choose hh.choose_spec.choose_spec.choose_spec.choose
  else false

lemma mkSym2_vert (σ : Omega) (v : HV) :
    mkSym2 σ s((v, false), (v, true)) = isT v := by
  have hex : ∃ w : HV, s((v, false), (v, true)) = s((w, false), (w, true)) := ⟨v, rfl⟩
  simp only [mkSym2, dif_pos hex]
  congr 1
  exact ((sym2_vert_eq_iff v hex.choose).mp hex.choose_spec).symm

lemma mkSym2_horiz (σ : Omega) {e : Fin 6} {x y : Option (Fin 1204)}
    (hadj : (gadgetGraph fullG).Adj x y) (l : Bool) :
    mkSym2 σ s((mapV e x, l), (mapV e y, l)) = cfgEdge (σ e l) x y := by
  have hnv : ¬ ∃ v : HV, s((mapV e x, l), (mapV e y, l)) = s((v, false), (v, true)) := by
    rintro ⟨v, hv⟩
    exact horiz_ne_vert (mapV e x) (mapV e y) v l hv
  have hex : ∃ (e' : Fin 6) (l' : Bool) (x' y' : Option (Fin 1204)),
      (gadgetGraph fullG).Adj x' y' ∧
      s((mapV e x, l), (mapV e y, l)) = s((mapV e' x', l'), (mapV e' y', l')) :=
    ⟨e, l, x, y, hadj, rfl⟩
  simp only [mkSym2, dif_neg hnv, dif_pos hex]
  set e' := hex.choose
  set l' := hex.choose_spec.choose
  set x' := hex.choose_spec.choose_spec.choose
  set y' := hex.choose_spec.choose_spec.choose_spec.choose
  have hadj' : (gadgetGraph fullG).Adj x' y' := hex.choose_spec.choose_spec.choose_spec.choose_spec.1
  have heq : s((mapV e x, l), (mapV e y, l)) = s((mapV e' x', l'), (mapV e' y', l')) :=
    hex.choose_spec.choose_spec.choose_spec.choose_spec.2
  have hl : l = l' := by
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (Prod.ext_iff.mp h1).2
  have hsymV : s(mapV e x, mapV e y) = s(mapV e' x', mapV e' y') := by
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hx1 := congrArg Prod.fst h1; have hx2 := congrArg Prod.fst h2
      dsimp at hx1 hx2; rw [hx1, hx2]
    · have hx1 := congrArg Prod.fst h1; have hx2 := congrArg Prod.fst h2
      dsimp at hx1 hx2; rw [Sym2.eq_swap, hx1, hx2]
  obtain ⟨hee', hxy⟩ := sym2_mapV_unique hadj hadj' hsymV
  have hσ : σ hex.choose hex.choose_spec.choose = σ e l := congrArg₂ σ hee'.symm hl.symm
  change cfgEdge (σ hex.choose hex.choose_spec.choose) x' y' = cfgEdge (σ e l) x y
  rw [hσ]
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · congr 1
    · exact hx.symm
    · exact hy.symm
  · rw [cfgEdge_symm (σ e l) x' y']
    congr 1
    · exact hx.symm
    · exact hy.symm

def extractSym2 (ω : Sym2 (HV × Bool) → Bool) : Omega := fun e l =>
  (fun i => ω s((mapV e none, l), (mapV e (some i), l)),
   fun k => ω s((mapV e (some ⟨k.val, by omega⟩), l),
                (mapV e (some ⟨k.val + 1, by omega⟩), l)))

lemma fullG_star_adj (i : Fin 1204) : (gadgetGraph fullG).Adj none (some i) := by
  simp [gadgetGraph, fullG]

lemma fullG_path_adj (k : Fin 1203) :
    (gadgetGraph fullG).Adj (some ⟨k.val, by omega⟩) (some ⟨k.val + 1, by omega⟩) := by
  exact ⟨k, rfl, Or.inl ⟨rfl, rfl⟩⟩

lemma extractSym2_mkSym2 (σ : Omega) : extractSym2 (mkSym2 σ) = σ := by
  ext e l
  · simp only [extractSym2]
    rw [mkSym2_horiz σ (fullG_star_adj _) l]
    simp [cfgEdge]
  · simp only [extractSym2]
    rw [mkSym2_horiz σ (fullG_path_adj _) l]
    simp [cfgEdge]

lemma mkSym2_extractSym2 (ω : Sym2 (HV × Bool) → Bool)
    (hvert : ∀ v : HV, ω s((v, false), (v, true)) = isT v)
    (ed : Sym2 (HV × Bool)) (hmem : ed ∈ (bunkbed HGraph).edgeSet) :
    mkSym2 (extractSym2 ω) ed = ω ed := by
  rcases edgeSet_cases hmem with ⟨v, hv⟩ | ⟨e, l, x, y, hadj, hed⟩
  · rw [hv, mkSym2_vert, hvert v]
  · rw [hed, mkSym2_horiz (extractSym2 ω) hadj l]
    cases x with
    | none =>
      cases y with
      | none => simp only [gadgetGraph, fullG] at hadj
      | some j => simp [extractSym2, cfgEdge]
    | some i =>
      cases y with
      | none =>
        simp only [extractSym2, cfgEdge]
        rw [Sym2.eq_swap]
      | some j =>
        simp only [gadgetGraph, fullG] at hadj
        obtain ⟨k, _, ⟨hi, hj⟩ | ⟨hj, hi⟩⟩ := hadj
        · simp only [extractSym2, cfgEdge]
          rw [dif_pos (by omega)]
          rw [show (⟨(⟨i.val, by omega⟩ : Fin 1203).val, by omega⟩ : Fin 1204) = i from Fin.ext rfl,
            show (⟨(⟨i.val, by omega⟩ : Fin 1203).val + 1, by omega⟩ : Fin 1204) = j from Fin.ext (by dsimp; omega)]
        · simp only [extractSym2, cfgEdge]
          rw [dif_neg (by omega), dif_pos (by omega)]
          rw [show (⟨(⟨j.val, by omega⟩ : Fin 1203).val, by omega⟩ : Fin 1204) = j from Fin.ext rfl,
            show (⟨(⟨j.val, by omega⟩ : Fin 1203).val + 1, by omega⟩ : Fin 1204) = i from Fin.ext (by dsimp; omega),
            Sym2.eq_swap]

lemma extractSym2_congr (ω1 ω2 : Sym2 (HV × Bool) → Bool)
    (heq : ∀ ed ∈ (bunkbed HGraph).edgeSet, ω1 ed = ω2 ed) :
    extractSym2 ω1 = extractSym2 ω2 := by
  ext e l
  · exact heq _ (mem_bunkbed_horiz_set (fullG_star_adj _) l)
  · exact heq _ (mem_bunkbed_horiz_set (fullG_path_adj _) l)

lemma openSubgraph_mkSym2_adj (σ : Omega) (u v : HV × Bool) :
    (openSubgraph HGraph (mkSym2 σ)).Adj u v ↔
    (u.1 = v.1 ∧ isT u.1 = true ∧ u.2 ≠ v.2) ∨
    (u.2 = v.2 ∧ ∃ (e : Fin 6) (x y : Option (Fin 1204)),
      (gadgetGraph (σ e u.2)).Adj x y ∧ mapV e x = u.1 ∧ mapV e y = v.1) := by
  simp only [openSubgraph]
  constructor
  · rintro ⟨hadj, hω⟩
    rcases hadj with ⟨hl, ⟨e, x, y, hfull, hx, hy⟩⟩ | ⟨huv1, huv2⟩
    · have hed : s(u, v) = s((mapV e x, u.2), (mapV e y, u.2)) := by
        congr 1
        · exact Prod.ext hx.symm rfl
        · exact Prod.ext hy.symm hl.symm
      rw [hed, mkSym2_horiz σ hfull u.2] at hω
      right
      refine ⟨hl, e, x, y, (gadgetAdj_iff_full_and_cfg (σ e u.2) x y).mpr ⟨hfull, hω⟩, hx, hy⟩
    · left
      refine ⟨huv1, ?_, huv2⟩
      have hed : s(u, v) = s((u.1, false), (u.1, true)) := by
        cases hu : u.2 <;> cases hv : v.2
        · exfalso; exact huv2 (hu.trans hv.symm)
        · congr 1; exact Prod.ext rfl hu; exact Prod.ext huv1.symm hv
        · rw [Sym2.eq_swap]; congr 1; exact Prod.ext huv1.symm hv; exact Prod.ext rfl hu
        · exfalso; exact huv2 (hu.trans hv.symm)
      rw [hed, mkSym2_vert] at hω
      exact hω
  · rintro (⟨huv1, htu, huv2⟩ | ⟨hl, e, x, y, hadj, hx, hy⟩)
    · refine ⟨Or.inr ⟨huv1, huv2⟩, ?_⟩
      have hed : s(u, v) = s((u.1, false), (u.1, true)) := by
        cases hu : u.2 <;> cases hv : v.2
        · exfalso; exact huv2 (hu.trans hv.symm)
        · congr 1; exact Prod.ext rfl hu; exact Prod.ext huv1.symm hv
        · rw [Sym2.eq_swap]; congr 1; exact Prod.ext huv1.symm hv; exact Prod.ext rfl hu
        · exfalso; exact huv2 (hu.trans hv.symm)
      rw [hed, mkSym2_vert, htu]
    · obtain ⟨hfull, hcfg⟩ := (gadgetAdj_iff_full_and_cfg (σ e u.2) x y).mp hadj
      refine ⟨Or.inl ⟨hl, ⟨e, x, y, hfull, hx, hy⟩⟩, ?_⟩
      have hed : s(u, v) = s((mapV e x, u.2), (mapV e y, u.2)) := by
        congr 1
        · exact Prod.ext hx.symm rfl
        · exact Prod.ext hy.symm hl.symm
      rw [hed, mkSym2_horiz σ hfull u.2, hcfg]

def termOpt (x : Fin 3) : Option (Fin 1204) :=
  match x.val with
  | 0 => none
  | 1 => some ⟨0, by norm_num⟩
  | _ => some ⟨1203, by norm_num⟩

lemma mapV_termOpt (e : Fin 6) (x : Fin 3) :
    mapV e (termOpt x) = Sum.inl (embedTriple e x) := by
  fin_cases x <;> simp [termOpt, mapV]

lemma classifyG_stateEdge_iff (cfg : GConfig 1204) (e : Fin 6) (a b : Fin 3) (hab : a ≠ b) :
    stateEdge (classifyG (by norm_num) cfg) (hyperTriple e)
      (embedTriple e a) (embedTriple e b) = true →
    (gadgetGraph cfg).Reachable (termOpt a) (termOpt b) := by
  intro hst
  dsimp only [classifyG] at hst
  rw [stateEdge_embed] at hst
  split_ifs at hst with h1 h2 h3 h4
  all_goals
    fin_cases a <;> fin_cases b <;> simp [stateEdge, termOpt] at hst ⊢
  all_goals first
    | exact h1.1
    | exact h1.2
    | exact h1.1.symm
    | exact h1.1.symm.trans h1.2
    | exact h1.2.symm
    | exact h1.2.symm.trans h1.1
    | exact h2
    | exact h2.symm
    | exact h3
    | exact h3.symm
    | exact h4
    | exact h4.symm

lemma reach_termOpt_implies_wz (cfg : GConfig 1204) (e : Fin 6) (a b : Fin 3)
    (hr : (gadgetGraph cfg).Reachable (termOpt a) (termOpt b)) :
    a = b ∨ stateEdge (classifyG (by norm_num) cfg) (hyperTriple e)
      (embedTriple e a) (embedTriple e b) = true := by
  by_cases hab : a = b
  · left; exact hab
  · right
    rw [stateEdge_embed]
    dsimp only [classifyG]
    have hlast : (⟨1204 - 1, Nat.sub_lt (by norm_num) zero_lt_one⟩ : Fin 1204) =
        ⟨1203, by norm_num⟩ := rfl
    simp only [hlast]
    split_ifs with h1 h2 h3 h4
    · fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · simp [stateEdge]
      · simp [stateEdge]
      · simp [stateEdge]
      · exact absurd rfl hab
      · simp [stateEdge]
      · simp [stateEdge]
      · simp [stateEdge]
      · exact absurd rfl hab
    · have hnac : ¬ (gadgetGraph cfg).Reachable none (some ⟨1203, by norm_num⟩) := fun hac => h1 ⟨h2, hac⟩
      fin_cases a <;> fin_cases b <;> simp only [termOpt] at hr ⊢
      · exact absurd rfl hab
      · simp [stateEdge]
      · exact absurd hr hnac
      · simp [stateEdge]
      · exact absurd rfl hab
      · exact absurd (SimpleGraph.Reachable.trans h2 hr) hnac
      · exact absurd hr.symm hnac
      · exact absurd (SimpleGraph.Reachable.trans h2 hr.symm) hnac
      · exact absurd rfl hab
    · fin_cases a <;> fin_cases b <;> simp only [termOpt] at hr ⊢
      · exact absurd rfl hab
      · exact absurd hr h2
      · simp [stateEdge]
      · exact absurd hr.symm h2
      · exact absurd rfl hab
      · exact absurd (SimpleGraph.Reachable.trans h3 hr.symm) h2
      · simp [stateEdge]
      · exact absurd (SimpleGraph.Reachable.trans h3 hr) h2
      · exact absurd rfl hab
    · fin_cases a <;> fin_cases b <;> simp only [termOpt] at hr ⊢
      · exact absurd rfl hab
      · exact absurd hr h2
      · exact absurd hr h3
      · exact absurd hr.symm h2
      · exact absurd rfl hab
      · simp [stateEdge]
      · exact absurd hr.symm h3
      · simp [stateEdge]
      · exact absurd rfl hab
    · fin_cases a <;> fin_cases b <;> simp only [termOpt] at hr ⊢
      · exact absurd rfl hab
      · exact absurd hr h2
      · exact absurd hr h3
      · exact absurd hr.symm h2
      · exact absurd rfl hab
      · exact absurd hr h4
      · exact absurd hr.symm h3
      · exact absurd hr.symm h4
      · exact absurd rfl hab

noncomputable def projTerm (cfg : GConfig 1204) (z : Option (Fin 1204)) : Fin 3 :=
  if h : ∃ a : Fin 3, (gadgetGraph cfg).Reachable (termOpt a) z then h.choose else 0

lemma reach_projTerm (cfg : GConfig 1204) (z : Option (Fin 1204))
    (hz : ∃ a : Fin 3, (gadgetGraph cfg).Reachable (termOpt a) z) :
    (gadgetGraph cfg).Reachable (termOpt (projTerm cfg z)) z := by
  simp only [projTerm, dif_pos hz]
  exact hz.choose_spec

lemma projTerm_termOpt (cfg : GConfig 1204) (a : Fin 3) :
    (gadgetGraph cfg).Reachable (termOpt (projTerm cfg (termOpt a))) (termOpt a) :=
  reach_projTerm cfg (termOpt a) ⟨a, SimpleGraph.Reachable.refl _⟩

def goodV (σ : Omega) : HV × Bool → Prop
  | (Sum.inl _, _) => True
  | (Sum.inr (e, k), l) =>
      ∃ a : Fin 3, (gadgetGraph (σ e l)).Reachable (termOpt a) (some ⟨k.val + 1, by omega⟩)

noncomputable def projV (σ : Omega) : HV × Bool → HVert × Bool
  | (Sum.inl v, l) => (v, l)
  | (Sum.inr (e, k), l) => (embedTriple e (projTerm (σ e l) (some ⟨k.val + 1, by omega⟩)), l)

lemma mapV_proj (σ : Omega) (e : Fin 6) (x : Option (Fin 1204)) (l : Bool)
    (hx : ∃ a : Fin 3, (gadgetGraph (σ e l)).Reachable (termOpt a) x) :
    ∃ a : Fin 3, (gadgetGraph (σ e l)).Reachable (termOpt a) x ∧
      projV σ (mapV e x, l) = (embedTriple e a, l) := by
  cases x with
  | none =>
      refine ⟨0, SimpleGraph.Reachable.refl _, ?_⟩
      simp [mapV, projV]
  | some i =>
      simp only [mapV]
      split_ifs with h0 h1
      · have hi : i = ⟨0, by norm_num⟩ := Fin.ext h0
        refine ⟨1, ?_, ?_⟩
        · rw [hi]; exact SimpleGraph.Reachable.refl _
        · simp [projV]
      · have hi : i = ⟨1203, by norm_num⟩ := Fin.ext h1
        refine ⟨2, ?_, ?_⟩
        · rw [hi]; exact SimpleGraph.Reachable.refl _
        · simp [projV]
      · set k : Fin 1202 := ⟨i.val - 1, by omega⟩
        have hi : (⟨k.val + 1, by omega⟩ : Fin 1204) = i := Fin.ext (by dsimp [k]; omega)
        refine ⟨projTerm (σ e l) (some i), reach_projTerm (σ e l) (some i) hx, ?_⟩
        simp only [projV]
        congr 3
        exact congrArg some hi

lemma goodV_mapV (σ : Omega) (e : Fin 6) (x : Option (Fin 1204)) (l : Bool)
    (hx : ∃ a : Fin 3, (gadgetGraph (σ e l)).Reachable (termOpt a) x) :
    goodV σ (mapV e x, l) := by
  cases x with
  | none => simp [mapV, goodV]
  | some i =>
      simp only [mapV]
      split_ifs with h0 h1
      · simp [goodV]
      · simp [goodV]
      · set k : Fin 1202 := ⟨i.val - 1, by omega⟩
        have hi : (⟨k.val + 1, by omega⟩ : Fin 1204) = i := Fin.ext (by dsimp [k]; omega)
        simp only [goodV]
        rw [hi]
        exact hx

lemma reach_openSubgraph_iff (σ : Omega) (l : Bool) :
    (openSubgraph HGraph (mkSym2 σ)).Reachable (Sum.inl 0, false) (Sum.inl 9, l) ↔
    (wzGraph (fun e l' => classifyG (by norm_num) (σ e l'))).Reachable (0, false) (9, l) := by
  set G_open := openSubgraph HGraph (mkSym2 σ)
  set ψ : Fin 6 → Bool → Fin 5 := fun e l' => classifyG (by norm_num) (σ e l')
  constructor
  · intro hr
    obtain ⟨w⟩ := hr
    have hinv : ∀ {u v : HV × Bool}, G_open.Walk u v → goodV σ u →
        goodV σ v ∧ (wzGraph ψ).Reachable (projV σ u) (projV σ v) := by
      intro u v p
      induction p with
      | nil => intro hu; exact ⟨hu, SimpleGraph.Reachable.refl _⟩
      | @cons u v z huv _ ih =>
          intro hu
          rw [openSubgraph_mkSym2_adj] at huv
          rcases huv with ⟨huv1, htu, huv2⟩ | ⟨hl, e, x, y, hadj, hx, hy⟩
          · have hv_inl : ∃ w0 : HV, v.1 = w0 := ⟨v.1, rfl⟩
            have hu_inl : ∃ t : HVert, u.1 = Sum.inl t ∧ isTransversal t = true := by
              cases hu1 : u.1 with
              | inl t => refine ⟨t, rfl, ?_⟩; simpa [isT, hu1] using htu
              | inr p => simp [isT, hu1] at htu
            obtain ⟨t, ht1, httr⟩ := hu_inl
            have hv_t : v.1 = Sum.inl t := huv1.symm.trans ht1
            have hgv : goodV σ v := by
              rcases v with ⟨v1, v2⟩; dsimp at hv_t; subst hv_t; exact trivial
            obtain ⟨hgz, hrz⟩ := ih hgv
            refine ⟨hgz, SimpleGraph.Reachable.trans ?_ hrz⟩
            refine SimpleGraph.Adj.reachable ?_
            change wzAdjBool ψ (projV σ u) (projV σ v) = true
            have hp_u : projV σ u = (t, u.2) := by
              rcases u with ⟨u1, u2⟩; dsimp at ht1; simp [projV, ht1]
            have hp_v : projV σ v = (t, v.2) := by
              rcases v with ⟨v1, v2⟩; dsimp at hv_t; simp [projV, hv_t]
            rw [hp_u, hp_v]
            simp only [wzAdjBool, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne]
            left
            exact ⟨⟨beq_self_eq_true t, httr⟩, huv2⟩
          · have hx_term : ∃ a : Fin 3, (gadgetGraph (σ e u.2)).Reachable (termOpt a) x := by
              cases x with
              | none => exact ⟨0, SimpleGraph.Reachable.refl _⟩
              | some i =>
                  simp only [mapV] at hx
                  split_ifs at hx with h0 h1
                  · exact ⟨1, by rw [show i = ⟨0, by norm_num⟩ from Fin.ext h0]; exact SimpleGraph.Reachable.refl _⟩
                  · exact ⟨2, by rw [show i = ⟨1203, by norm_num⟩ from Fin.ext h1]; exact SimpleGraph.Reachable.refl _⟩
                  · rcases u with ⟨u1, u2⟩
                    dsimp at hx hu
                    rw [← hx] at hu
                    simp only [goodV] at hu
                    have hi : i = ⟨(⟨i.val - 1, by omega⟩ : Fin 1202).val + 1, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rwa [hi]
            have hy_term : ∃ b : Fin 3, (gadgetGraph (σ e v.2)).Reachable (termOpt b) y := by
              obtain ⟨a, ha⟩ := hx_term
              rw [← hl]
              exact ⟨a, ha.trans (SimpleGraph.Adj.reachable hadj)⟩
            have hgv : goodV σ v := by
              have hv_eq : v = (mapV e y, u.2) := Prod.ext hy.symm hl.symm
              rw [hv_eq]
              exact goodV_mapV σ e y u.2 (hl ▸ hy_term)
            obtain ⟨hgz, hrz⟩ := ih hgv
            refine ⟨hgz, SimpleGraph.Reachable.trans ?_ hrz⟩
            obtain ⟨a, ha, hpu⟩ := mapV_proj σ e x u.2 hx_term
            obtain ⟨b, hb, hpv⟩ := mapV_proj σ e y u.2 (hl ▸ hy_term)
            have hpu' : projV σ u = (embedTriple e a, u.2) := by
              rw [show u = (mapV e x, u.2) from Prod.ext hx.symm rfl]; exact hpu
            have hpv' : projV σ v = (embedTriple e b, u.2) := by
              rw [show v = (mapV e y, u.2) from Prod.ext hy.symm hl.symm]; exact hpv
            rw [hpu', hpv']
            have hgr : (gadgetGraph (σ e u.2)).Reachable (termOpt a) (termOpt b) :=
              ha.trans ((SimpleGraph.Adj.reachable hadj).trans hb.symm)
            rcases reach_termOpt_implies_wz (σ e u.2) e a b hgr with rfl | hedge
            · exact SimpleGraph.Reachable.refl _
            · refine SimpleGraph.Adj.reachable ?_
              change wzAdjBool ψ (embedTriple e a, u.2) (embedTriple e b, u.2) = true
              simp only [wzAdjBool, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
              right
              exact ⟨beq_self_eq_true u.2, e, mem_list_hyper6 e, hedge⟩
    exact (hinv w trivial).2
  · intro hr
    obtain ⟨w⟩ := hr
    have hlift : ∀ {a b : HVert × Bool}, (wzGraph ψ).Walk a b →
        G_open.Reachable (Sum.inl a.1, a.2) (Sum.inl b.1, b.2) := by
      intro a b p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
          refine SimpleGraph.Reachable.trans ?_ ih
          clear ih
          change wzAdjBool ψ a b = true at hab
          simp only [wzAdjBool, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, List.any_eq_true,
            beq_iff_eq] at hab
          rcases hab with ⟨⟨h1, htr⟩, h2⟩ | ⟨hl, e, _, hedge⟩
          · refine SimpleGraph.Adj.reachable ?_
            rw [openSubgraph_mkSym2_adj]
            left
            exact ⟨congrArg Sum.inl h1, htr, h2⟩
          · obtain ⟨ta, tb, ha, hb, _⟩ := stateEdge_exists_embed _ e a.1 b.1 hedge
            have hne : ta ≠ tb := fun heq => by
              subst heq
              rw [← ha, ← hb, stateEdge_self] at hedge
              cases hedge
            have hst : stateEdge (classifyG (by norm_num) (σ e a.2)) (hyperTriple e)
                (embedTriple e ta) (embedTriple e tb) = true := by
              rw [ha, hb]; exact hedge
            have hr_g : (gadgetGraph (σ e a.2)).Reachable (termOpt ta) (termOpt tb) :=
              classifyG_stateEdge_iff (σ e a.2) e ta tb hne hst
            have hr_open : ∀ {x y : Option (Fin 1204)},
                (gadgetGraph (σ e a.2)).Reachable x y →
                G_open.Reachable (mapV e x, a.2) (mapV e y, a.2) := by
              intro x y hx
              obtain ⟨pw⟩ := hx
              induction pw with
              | nil => exact SimpleGraph.Reachable.refl _
              | @cons x0 y0 z0 h0 _ ih0 =>
                  refine SimpleGraph.Reachable.trans ?_ ih0
                  refine SimpleGraph.Adj.reachable ?_
                  rw [openSubgraph_mkSym2_adj]
                  right
                  exact ⟨rfl, e, x0, y0, h0, rfl, rfl⟩
            have hr0 := hr_open hr_g
            rw [mapV_termOpt, mapV_termOpt, ha, hb] at hr0
            simpa [hl] using hr0
    exact hlift w

lemma omega_sum_eq_gen (n : ℕ) (hn : 1 ≤ n) (g : (Fin 6 → Bool → Fin 5) → ℝ) :
    (∑ σ : Fin 6 → Bool → GConfig n, g (fun e l' => classifyG hn (σ e l'))) =
    ((2 : ℝ) ^ (2 * n - 1)) ^ 12 * ∑ ψ : Fin 6 → Bool → Fin 5,
      (∏ e : Fin 6, pState n hn (ψ e false) * pState n hn (ψ e true)) * g ψ := by
  let cls : (Fin 6 → Bool → GConfig n) → (Fin 6 → Bool → Fin 5) :=
    fun σ e l' => classifyG hn (σ e l')
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin 6 → Bool → GConfig n)) cls
    (fun σ => g (cls σ))
  rw [← hfib]
  have hconst : ∀ ψ : Fin 6 → Bool → Fin 5,
      ∑ σ ∈ Finset.univ.filter (fun σ => cls σ = ψ), g (cls σ) =
      ((Finset.univ.filter (fun σ => cls σ = ψ)).card : ℝ) * g ψ := by
    intro ψ
    rw [Finset.sum_congr rfl (fun σ hσ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rw [hσ])]
    simp [Finset.sum_const, nsmul_eq_mul]
  simp_rw [hconst]
  have hprod_bool : ∀ f : Bool → ℕ, (∏ b : Bool, f b) = f false * f true := by
    intro f; rw [Fintype.prod_bool, mul_comm]
  have hcard : ∀ ψ : Fin 6 → Bool → Fin 5,
      ((Finset.univ.filter (fun σ : Fin 6 → Bool → GConfig n => cls σ = ψ)).card : ℝ) =
      ((2 : ℝ) ^ (2 * n - 1)) ^ 12 * ∏ e : Fin 6,
        pState n hn (ψ e false) * pState n hn (ψ e true) := by
    intro ψ
    have hpi_eq : Finset.univ.filter (fun σ : Fin 6 → Bool → GConfig n => cls σ = ψ) =
        Fintype.piFinset (fun e : Fin 6 =>
          Fintype.piFinset (fun l' : Bool =>
            Finset.univ.filter fun cfg : GConfig n => classifyG hn cfg = ψ e l')) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, cls]
      constructor
      · intro h e l'; exact congrFun (congrFun h e) l'
      · intro h; funext e l'; exact h e l'
    rw [hpi_eq, Fintype.card_piFinset]
    simp_rw [Fintype.card_piFinset, hprod_bool]
    push_cast
    have hprod_p : ∀ e : Fin 6,
        (((Finset.univ.filter fun cfg : GConfig n =>
          classifyG hn cfg = ψ e false).card : ℝ) *
         ((Finset.univ.filter fun cfg : GConfig n =>
          classifyG hn cfg = ψ e true).card : ℝ)) =
        ((2 : ℝ) ^ (2 * n - 1)) ^ 2 *
          (pState n hn (ψ e false) * pState n hn (ψ e true)) := by
      intro e
      simp only [pState]
      have hpos : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := by positivity
      field_simp
    simp_rw [hprod_p, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    ring
  simp_rw [hcard, mul_assoc]
  rw [← Finset.mul_sum]

lemma omega_sum_diff_abs (n : ℕ) (hn : 1 ≤ n)
    (hwz : (∑ ψ : Fin 6 → Bool → Fin 5,
      (∏ e : Fin 6, pState n hn (ψ e false) * pState n hn (ψ e true)) *
        ((if (wzGraph ψ).Reachable (0, false) (9, false) then (1 : ℝ) else 0) -
         (if (wzGraph ψ).Reachable (0, false) (9, true) then (1 : ℝ) else 0))) < 0) :
    (∑ σ : Fin 6 → Bool → GConfig n,
      if (wzGraph (fun e l' => classifyG hn (σ e l'))).Reachable (0, false) (9, false)
      then (1 : ℝ) else 0) -
    (∑ σ : Fin 6 → Bool → GConfig n,
      if (wzGraph (fun e l' => classifyG hn (σ e l'))).Reachable (0, false) (9, true)
      then (1 : ℝ) else 0) < 0 := by
  let g : (Fin 6 → Bool → Fin 5) → ℝ := fun ψ =>
    (if (wzGraph ψ).Reachable (0, false) (9, false) then (1 : ℝ) else 0) -
    (if (wzGraph ψ).Reachable (0, false) (9, true) then (1 : ℝ) else 0)
  have hdiff :
      (∑ σ : Fin 6 → Bool → GConfig n,
        if (wzGraph (fun e l' => classifyG hn (σ e l'))).Reachable (0, false) (9, false)
        then (1 : ℝ) else 0) -
      (∑ σ : Fin 6 → Bool → GConfig n,
        if (wzGraph (fun e l' => classifyG hn (σ e l'))).Reachable (0, false) (9, true)
        then (1 : ℝ) else 0) =
      ∑ σ : Fin 6 → Bool → GConfig n, g (fun e l' => classifyG hn (σ e l')) := by
    rw [← Finset.sum_sub_distrib]
  rw [hdiff, omega_sum_eq_gen n hn g]
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ (2 * n - 1)) ^ 12 := by positivity
  exact mul_neg_of_pos_of_neg hpos hwz

theorem connectProb_sub_neg_of_equiv
    {V : Type} [Fintype V] (G : SimpleGraph V) (isT_fn : V → Bool)
    (p : Sym2 (V × Bool) → ℝ)
    (n : ℕ) (hn : 1 ≤ n)
    (mkEdge : (Fin 6 → Bool → GConfig n) → Sym2 (V × Bool) → Bool)
    (extΩ : (Sym2 (V × Bool) → Bool) → (Fin 6 → Bool → GConfig n))
    (s0 : V × Bool) (s1 : Bool → V × Bool)
    (hp_vert : ∀ v : V, p s((v, false), (v, true)) = if isT_fn v then 1 else 0)
    (hp_horiz : ∀ e ∈ (bunkbed G).edgeSet,
      (¬ ∃ v : V, e = s((v, false), (v, true))) → p e = 1 / 2)
    (hmk_vert : ∀ σ v, mkEdge σ s((v, false), (v, true)) = isT_fn v)
    (hext_mk : ∀ σ, extΩ (mkEdge σ) = σ)
    (hmk_ext : ∀ ω' : Sym2 (V × Bool) → Bool,
      (∀ v, ω' s((v, false), (v, true)) = isT_fn v) →
      ∀ e ∈ (bunkbed G).edgeSet, mkEdge (extΩ ω') e = ω' e)
    (hmk_ext_eq : ∀ ω1 ω2 : Sym2 (V × Bool) → Bool,
      (∀ e ∈ (bunkbed G).edgeSet, ω1 e = ω2 e) → extΩ ω1 = extΩ ω2)
    (hreach : ∀ σ l, (openSubgraph G (mkEdge σ)).Reachable s0 (s1 l) ↔
      (wzGraph (fun e l' => classifyG hn (σ e l'))).Reachable (0, false) (9, l))
    (hwz : (∑ ψ : Fin 6 → Bool → Fin 5,
      (∏ e : Fin 6, pState n hn (ψ e false) * pState n hn (ψ e true)) *
        ((if (wzGraph ψ).Reachable (0, false) (9, false) then (1 : ℝ) else 0) -
         (if (wzGraph ψ).Reachable (0, false) (9, true) then (1 : ℝ) else 0))) < 0) :
    connectProb G p s0 (s1 false) - connectProb G p s0 (s1 true) < 0 := by
  let Ω := Fin 6 → Bool → GConfig n
  have hneg : (∑ σ : Ω,
      if (wzGraph (fun e l' => classifyG hn (σ e l'))).Reachable (0, false) (9, false)
      then (1 : ℝ) else 0) -
    (∑ σ : Ω,
      if (wzGraph (fun e l' => classifyG hn (σ e l'))).Reachable (0, false) (9, true)
      then (1 : ℝ) else 0) < 0 := omega_sum_diff_abs n hn hwz
  suffices hW : ∃ W : ℝ, 0 < W ∧ ∀ l : Bool,
      connectProb G p s0 (s1 l) = W * ∑ σ : Ω,
        if (wzGraph (fun e l' => classifyG hn (σ e l'))).Reachable (0, false) (9, l)
        then (1 : ℝ) else 0 by
    obtain ⟨W, hW_pos, hcp⟩ := hW
    rw [hcp false, hcp true, ← mul_sub]
    exact mul_neg_of_pos_of_neg hW_pos hneg
  let goodOmega (ω : (bunkbed G).edgeFinset → Bool) : Prop :=
    ∀ (v : V) (h : s((v, false), (v, true)) ∈ (bunkbed G).edgeFinset),
      ω ⟨s((v, false), (v, true)), h⟩ = isT_fn v
  let toMap (ω : (bunkbed G).edgeFinset → Bool) : Sym2 (V × Bool) → Bool :=
    fun e => if h : e ∈ (bunkbed G).edgeFinset then ω ⟨e, h⟩ else false
  let mkOmega (σ : Ω) : (bunkbed G).edgeFinset → Bool := fun e => mkEdge σ e.1
  have hmem_vert : ∀ v : V, s((v, false), (v, true)) ∈ (bunkbed G).edgeFinset := by
    intro v
    rw [SimpleGraph.mem_edgeFinset]
    change (bunkbed G).Adj (v, false) (v, true)
    simp [bunkbed]
  let equiv : {ω : (bunkbed G).edgeFinset → Bool // goodOmega ω} ≃ Ω :=
    { toFun := fun ⟨ω, _⟩ => extΩ (toMap ω)
      invFun := fun σ => ⟨mkOmega σ, fun v _ => hmk_vert σ v⟩
      left_inv := fun ⟨ω, hgood⟩ => by
        ext e
        have he_set : e.1 ∈ (bunkbed G).edgeSet := SimpleGraph.mem_edgeFinset.mp e.2
        have h_toMap_vert : ∀ v : V, toMap ω s((v, false), (v, true)) = isT_fn v := by
          intro v
          simp only [toMap, dif_pos (hmem_vert v)]
          exact hgood v (hmem_vert v)
        change mkEdge (extΩ (toMap ω)) e.1 = ω e
        rw [hmk_ext (toMap ω) h_toMap_vert e.1 he_set]
        simp only [toMap, dif_pos e.2]
      right_inv := fun σ => by
        have h_eq : ∀ e ∈ (bunkbed G).edgeSet, toMap (mkOmega σ) e = mkEdge σ e := by
          intro e he
          have hfin : e ∈ (bunkbed G).edgeFinset := SimpleGraph.mem_edgeFinset.mpr he
          simp only [toMap, dif_pos hfin, mkOmega]
        dsimp
        rw [hmk_ext_eq (toMap (mkOmega σ)) (mkEdge σ) h_eq, hext_mk σ] }
  let W : ℝ := ∏ _e ∈ Finset.univ.filter (fun e : (bunkbed G).edgeFinset =>
    ¬ ∃ v : V, e.1 = s((v, false), (v, true))), (1 / 2 : ℝ)
  have hmain_eq : ∀ s t : V × Bool,
      connectProb G p s t = W * ∑ σ : Ω,
        if (openSubgraph G (mkEdge σ)).Reachable s t then (1 : ℝ) else 0 := by
    intro s t
    have hwt_zero : ∀ ω : (bunkbed G).edgeFinset → Bool, ¬ goodOmega ω →
        ∏ e : (bunkbed G).edgeFinset, (if ω e then p e.1 else 1 - p e.1) = 0 := by
      intro ω hbad
      unfold goodOmega at hbad
      push Not at hbad
      obtain ⟨v, hv_mem, hv_ne⟩ := hbad
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨s((v, false), (v, true)), hv_mem⟩) ?_
      rw [hp_vert v]
      cases htv : isT_fn v <;> cases hωv : ω ⟨s((v, false), (v, true)), hv_mem⟩ <;> simp_all
    have hwt_W : ∀ ω : (bunkbed G).edgeFinset → Bool, goodOmega ω →
        ∏ e : (bunkbed G).edgeFinset, (if ω e then p e.1 else 1 - p e.1) = W := by
      intro ω hgood
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (bunkbed G).edgeFinset)
        (fun e => ∃ v : V, e.1 = s((v, false), (v, true)))
        (fun e => if ω e then p e.1 else 1 - p e.1)]
      have hV : ∏ e ∈ Finset.univ.filter (fun e : (bunkbed G).edgeFinset =>
          ∃ v : V, e.1 = s((v, false), (v, true))),
          (if ω e then p e.1 else 1 - p e.1) = 1 := by
        refine Finset.prod_eq_one fun e he => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        obtain ⟨v, hv⟩ := he
        have heq : e = ⟨s((v, false), (v, true)), hv ▸ e.2⟩ := Subtype.ext hv
        have hgoodv := hgood v (hv ▸ e.2)
        rw [heq] at *
        dsimp at *
        rw [hgoodv, hp_vert v]
        cases isT_fn v <;> simp
      have hH : ∏ e ∈ Finset.univ.filter (fun e : (bunkbed G).edgeFinset =>
          ¬ ∃ v : V, e.1 = s((v, false), (v, true))),
          (if ω e then p e.1 else 1 - p e.1) = W := by
        refine Finset.prod_congr rfl fun e he => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        have hp := hp_horiz e.1 (SimpleGraph.mem_edgeFinset.mp e.2) he
        rw [hp]
        split_ifs <;> norm_num
      rw [hV, hH, one_mul]
    have hadj_eq : ∀ σ : Ω, openSubgraph G (toMap (mkOmega σ)) = openSubgraph G (mkEdge σ) := by
      intro σ
      refine SimpleGraph.ext (funext fun x => funext fun y => propext ?_)
      change ((bunkbed G).Adj x y ∧ toMap (mkOmega σ) s(x, y) = true) ↔
        ((bunkbed G).Adj x y ∧ mkEdge σ s(x, y) = true)
      exact and_congr_right fun hxy => by
        have hfin : s(x, y) ∈ (bunkbed G).edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
        simp only [toMap, dif_pos hfin, mkOmega]
    change (∑ ω : (bunkbed G).edgeFinset → Bool,
        if (openSubgraph G (toMap ω)).Reachable s t
        then ∏ e : (bunkbed G).edgeFinset, if ω e then p e.1 else 1 - p e.1
        else 0) = _
    let Gset := Finset.univ.filter goodOmega
    have hsplit : (∑ ω : (bunkbed G).edgeFinset → Bool,
        if (openSubgraph G (toMap ω)).Reachable s t
        then ∏ e : (bunkbed G).edgeFinset, if ω e then p e.1 else 1 - p e.1
        else 0) =
        ∑ ω ∈ Gset,
          if (openSubgraph G (toMap ω)).Reachable s t
          then ∏ e : (bunkbed G).edgeFinset, if ω e then p e.1 else 1 - p e.1
          else 0 := by
      symm
      refine Finset.sum_filter_of_ne fun ω _ hne => ?_
      by_contra hbad
      apply hne
      split_ifs
      · exact hwt_zero ω hbad
      · rfl
    rw [hsplit]
    have hsum_good : (∑ ω ∈ Gset,
        if (openSubgraph G (toMap ω)).Reachable s t
        then ∏ e : (bunkbed G).edgeFinset, if ω e then p e.1 else 1 - p e.1
        else 0) =
        ∑ q : {ω : (bunkbed G).edgeFinset → Bool // goodOmega ω},
          if (openSubgraph G (toMap q.1)).Reachable s t
          then ∏ e : (bunkbed G).edgeFinset, if q.1 e then p e.1 else 1 - p e.1
          else 0 := by
      refine Finset.sum_bij (fun ω hω => ⟨ω, (Finset.mem_filter.mp hω).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun q _ => ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hsum_good]
    rw [← Fintype.sum_equiv equiv.symm
      (fun σ => if (openSubgraph G (toMap (equiv.symm σ).1)).Reachable s t
        then ∏ e : (bunkbed G).edgeFinset, if (equiv.symm σ).1 e then p e.1 else 1 - p e.1 else 0)
      _ (fun _ => rfl)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hmk_eq : (equiv.symm σ).1 = mkOmega σ := rfl
    rw [hmk_eq, hwt_W (mkOmega σ) (fun v _ => hmk_vert σ v), hadj_eq σ]
    split_ifs <;> ring
  refine ⟨W, Finset.prod_pos fun _ _ => by norm_num, fun l => ?_⟩
  rw [hmain_eq s0 (s1 l)]
  refine congrArg (W * ·) (Finset.sum_congr rfl fun σ _ => ?_)
  have hr := hreach σ l
  split_ifs <;> simp_all

theorem connectProb_diff_neg :
    connectProb HGraph HProb (Sum.inl 0, false) (Sum.inl 9, false) -
    connectProb HGraph HProb (Sum.inl 0, false) (Sum.inl 9, true) < 0 := by
  have hp_vert : ∀ v : HV, HProb s((v, false), (v, true)) = if isT v then 1 else 0 := by
    intro v
    have hv1 : ∃ w : HV, s((v, false), (v, true)) = s((w, false), (w, true)) := ⟨v, rfl⟩
    have hT_iff : (∃ w : HV, isT w = true ∧ s((v, false), (v, true)) = s((w, false), (w, true))) ↔
        isT v = true := by
      constructor
      · rintro ⟨w, hw, heq⟩; rwa [(sym2_vert_eq_iff v w).mp heq]
      · intro hv; exact ⟨v, hv, rfl⟩
    simp only [HProb, if_pos hv1, hT_iff]
  have hp_horiz : ∀ e ∈ (bunkbed HGraph).edgeSet,
      (¬ ∃ v : HV, e = s((v, false), (v, true))) → HProb e = 1 / 2 := by
    intro e _ hnv
    simp only [HProb, if_neg hnv]
  have hwz := wz_robust (pState 1204 (by norm_num))
    (fun s => pState_nonneg (by norm_num) s)
    (pState_sum (by norm_num))
    (pState_1_eq_2 (by norm_num))
    pState_pos_3
    pState_robust_1204
  exact connectProb_sub_neg_of_equiv HGraph isT HProb 1204 (by norm_num) mkSym2 extractSym2
    (Sum.inl 0, false) (fun l => (Sum.inl 9, l))
    hp_vert hp_horiz mkSym2_vert extractSym2_mkSym2
    mkSym2_extractSym2 extractSym2_congr reach_openSubgraph_iff hwz

end GluingClassical

end Gluing

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_00031.main) := by
  intro hmain
  have h := hmain Gluing.HV Gluing.HGraph Gluing.HProb Gluing.HProb_symm (Sum.inl 0) (Sum.inl 9)
  have hdiff := Gluing.connectProb_diff_neg
  linarith

