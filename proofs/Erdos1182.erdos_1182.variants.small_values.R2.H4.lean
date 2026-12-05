import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2

/-!
Proof of `Erdos1182.erdos_1182.variants.small_values.R2.H4`:
Common edge bounds for the explicit triangle-free host families at `n = 11` (`8` hosts on `Fin 21`,
bound `≤ 41`) and `n = 12` (`10` hosts on `Fin 23`, bound `≤ 49`).
-/

namespace R2H4Core

open SimpleGraph Finset

def triGraph (n mask : ℕ) : SimpleGraph (Fin n) :=
  { Adj := fun i j => i ≠ j ∧ mask.testBit ((max i j).val.choose 2 + (min i j).val) = true
    symm := ⟨fun i j e => ⟨e.1.symm, by simpa only [min_comm j i, max_comm j i] using e.2⟩⟩
    loopless := ⟨fun i e => e.1 rfl⟩ }

instance (n mask : ℕ) : DecidableRel (triGraph n mask).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

def Blk (m Pm h hm : ℕ) : Prop :=
  ∀ e : Fin m ↪ Fin h, ¬ (∀ i j : Fin m, (triGraph m Pm).Adj i j → ¬ (triGraph h hm).Adj (e i) (e j))

private def pow2Fast (k : ℕ) : ℕ :=
  if k.ble 32 then
    if k.ble 16 then
      if k.ble 8 then
        if k.ble 4 then (if k.ble 2 then (if k.ble 0 then 1 else if k.ble 1 then 2 else 4) else if k.ble 3 then 8 else 16)
        else (if k.ble 6 then (if k.ble 5 then 32 else 64) else if k.ble 7 then 128 else 256)
      else
        if k.ble 12 then (if k.ble 10 then (if k.ble 9 then 512 else 1024) else if k.ble 11 then 2048 else 4096)
        else (if k.ble 14 then (if k.ble 13 then 8192 else 16384) else if k.ble 15 then 32768 else 65536)
    else
      if k.ble 24 then
        if k.ble 20 then (if k.ble 18 then (if k.ble 17 then 131072 else 262144) else if k.ble 19 then 524288 else 1048576)
        else (if k.ble 22 then (if k.ble 21 then 2097152 else 4194304) else if k.ble 23 then 8388608 else 16777216)
      else
        if k.ble 28 then (if k.ble 26 then (if k.ble 25 then 33554432 else 67108864) else if k.ble 27 then 134217728 else 268435456)
        else (if k.ble 30 then (if k.ble 29 then 536870912 else 1073741824) else if k.ble 31 then 2147483648 else 4294967296)
  else
    if k.ble 48 then
      if k.ble 40 then
        if k.ble 36 then (if k.ble 34 then (if k.ble 33 then 8589934592 else 17179869184) else if k.ble 35 then 34359738368 else 68719476736)
        else (if k.ble 38 then (if k.ble 37 then 137438953472 else 274877906944) else if k.ble 39 then 549755813888 else 1099511627776)
      else
        if k.ble 44 then (if k.ble 42 then (if k.ble 41 then 2199023255552 else 4398046511104) else if k.ble 43 then 8796093022208 else 17592186044416)
        else (if k.ble 46 then (if k.ble 45 then 35184372088832 else 70368744177664) else if k.ble 47 then 140737488355328 else 281474976710656)
    else
      if k.ble 56 then
        if k.ble 52 then (if k.ble 50 then (if k.ble 49 then 562949953421312 else 1125899906842624) else if k.ble 51 then 2251799813685248 else 4503599627370496)
        else (if k.ble 54 then (if k.ble 53 then 9007199254740992 else 18014398509481984) else if k.ble 55 then 36028797018963968 else 72057594037927936)
      else
        if k.ble 60 then (if k.ble 58 then (if k.ble 57 then 144115188075855872 else 288230376151711744) else if k.ble 59 then 576460752303423488 else 1152921504606846976)
        else if k.ble 63 then (if k.ble 61 then 2305843009213693952 else if k.ble 62 then 4611686018427387904 else 9223372036854775808)
        else if k.ble 64 then 18446744073709551616 else 36893488147419103232

private lemma pow2Fast_eq : ∀ k : Fin 66, pow2Fast k.val = 2 ^ k.val := by decide +kernel

private def bitAt (mask b : ℕ) : Bool := ((mask / pow2Fast b) % 2).beq 1

private lemma bitAt_eq_testBit (mask : ℕ) {b : ℕ} (hb : b < 66) : bitAt mask b = mask.testBit b := by
  unfold bitAt; rw [pow2Fast_eq ⟨b, hb⟩, Nat.testBit_eq_decide_div_mod_eq]
  cases h : mask / 2 ^ b % 2 with
  | zero => decide
  | succ m =>
    have hlt : mask / 2 ^ b % 2 < 2 := Nat.mod_lt _ (by omega)
    have hm : m = 0 := by omega
    subst hm; decide

private def triBitFast (i j : ℕ) : ℕ :=
  if i.ble j then (j * (j - 1)) / 2 + i else (i * (i - 1)) / 2 + j

private lemma fin_val_max {n : ℕ} (i j : Fin n) : (max i j).val = max i.val j.val := by
  rcases le_total i j with h | h
  · rw [max_eq_right h, max_eq_right (Fin.le_def.mp h)]
  · rw [max_eq_left h, max_eq_left (Fin.le_def.mp h)]

private lemma fin_val_min {n : ℕ} (i j : Fin n) : (min i j).val = min i.val j.val := by
  rcases le_total i j with h | h
  · rw [min_eq_left h, min_eq_left (Fin.le_def.mp h)]
  · rw [min_eq_right h, min_eq_right (Fin.le_def.mp h)]

lemma nat_beq_false {a b : ℕ} : a.beq b = false ↔ a ≠ b := by
  simp [← Bool.not_eq_true, Nat.beq_eq]

lemma nat_ble_false {a b : ℕ} : a.ble b = false ↔ b < a := by
  simp [← Bool.not_eq_true, Nat.ble_eq]

lemma if_ble_false {α : Type} {k m : ℕ} {a b : α} (h : m < k) : (if k.ble m then a else b) = b := by
  rw [nat_ble_false.mpr h]; rfl

private lemma triBitFast_eq {n : ℕ} (hn : n ≤ 12) :
    ∀ i j : Fin n, triBitFast i.val j.val = (max i j).val.choose 2 + (min i j).val := by
  intro i j
  have h12 : ∀ a b : Fin 12, triBitFast a.val b.val = (max a.val b.val).choose 2 + min a.val b.val := by decide
  simpa [fin_val_max, fin_val_min] using h12 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩

private lemma triBit_lt_66 {n : ℕ} (hn : n ≤ 12) (i j : Fin n) (hij : i ≠ j) :
    (max i j).val.choose 2 + (min i j).val < 66 := by
  have h12 : ∀ a b : Fin 12, a ≠ b → (max a.val b.val).choose 2 + min a.val b.val < 66 := by decide
  simpa [fin_val_max, fin_val_min] using h12 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩
    (fun he => hij (Fin.ext (by simpa [Fin.ext_iff] using he)))

def hasEdge (mask i j : ℕ) : Bool := !(i.beq j) && bitAt mask (triBitFast i j)

lemma hasEdge_iff {n : ℕ} (hn : n ≤ 12) (mask : ℕ) (i j : Fin n) :
    hasEdge mask i.val j.val = true ↔ (triGraph n mask).Adj i j := by
  unfold hasEdge triGraph
  simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_false]
  constructor
  · rintro ⟨hne, hb⟩
    have hij : i ≠ j := fun h => hne (congrArg Fin.val h)
    rw [triBitFast_eq hn i j, bitAt_eq_testBit mask (triBit_lt_66 hn i j hij)] at hb; exact ⟨hij, hb⟩
  · rintro ⟨hij, hb⟩
    refine ⟨fun h => hij (Fin.ext h), ?_⟩
    rw [triBitFast_eq hn i j, bitAt_eq_testBit mask (triBit_lt_66 hn i j hij)]; exact hb

def A (p : ℕ → Bool) : List ℕ → Bool
  | [] => false
  | x :: xs => p x || A p xs

lemma anyF {p : ℕ → Bool} {L : List ℕ} {x : ℕ} (hx : x ∈ L) (h : A p L = false) : p x = false := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    simp only [A, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih hmem h.2

lemma andR {a b : Bool} (h : (a && b) = false) (ha : a = true) : b = false := by
  rw [ha, Bool.true_and] at h; exact h

lemma tP {m ad : ℕ} {tL : List ℕ} {c : Fin m → ℕ}
    (ht : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j)
    (i j : ℕ) {hi : i < m} {hj : j < m} {q : Bool}
    (h : ((c ⟨i,hi⟩).ble (c ⟨j,hj⟩) && q) = false)
    (h1 : ad ≤ i := by decide) (h2 : i < j := by decide) (h3 : tL.getD i 0 = tL.getD j 0 := by decide) : q = false :=
  andR h (Nat.ble_eq.mpr (ht ⟨i,hi⟩ ⟨j,hj⟩ h1 h2 h3))

lemma compl_ncard_add (n : ℕ) (D : SimpleGraph (Fin n)) :
    D.edgeSet.ncard + Dᶜ.edgeSet.ncard = n.choose 2 := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  change D.edgeFinset.card + Dᶜ.edgeFinset.card = n.choose 2
  have hdisj : Disjoint D.edgeFinset Dᶜ.edgeFinset := by
    rw [Finset.disjoint_left]; intro e he1 he2; rw [SimpleGraph.mem_edgeFinset] at he1 he2
    induction e using Sym2.ind with | _ u v => exact he2.2 he1
  have hunion : D.edgeFinset ∪ Dᶜ.edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    ext e; simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ u v =>
      change (D.Adj u v ∨ (u ≠ v ∧ ¬ D.Adj u v)) ↔ u ≠ v
      exact ⟨fun h => h.elim (fun ha => ha.ne) (fun ha => ha.1),
        fun hne => by by_cases h : D.Adj u v; exact Or.inl h; exact Or.inr ⟨hne, h⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

def ValidCol (nc : ℕ) (capOf : ℕ → ℕ) (isNB : ℕ → ℕ → Bool)
    (m : ℕ) (Pmask : ℕ) (c : Fin m → ℕ) : Prop :=
  (∀ i : Fin m, c i < nc) ∧
  (∀ i j : Fin m, (triGraph m Pmask).Adj i j → isNB (c i) (c j) = false) ∧
  (∀ x : ℕ, x < nc → (Finset.univ.filter (fun i : Fin m => c i = x)).card ≤ capOf x)

lemma embed_to_validCol {h nc m : ℕ} {C : SimpleGraph (Fin h)}
    {col : Fin h → ℕ} {capOf : ℕ → ℕ} {isNB : ℕ → ℕ → Bool} {Pmask : ℕ}
    (h_lt : ∀ v : Fin h, col v < nc)
    (h_cap : ∀ x : ℕ, x < nc → (Finset.univ.filter (fun v : Fin h => col v = x)).card ≤ capOf x)
    (h_adj : ∀ u v : Fin h, u ≠ v → ¬ C.Adj u v → isNB (col u) (col v) = false)
    (e : Fin m ↪ Fin h)
    (he : ∀ i j : Fin m, (triGraph m Pmask).Adj i j → ¬ C.Adj (e i) (e j)) :
    ValidCol nc capOf isNB m Pmask (fun i => col (e i)) := by
  refine ⟨fun i => h_lt (e i), fun i j hij => h_adj (e i) (e j) (fun eq => hij.ne (e.injective eq)) (he i j hij), ?_⟩
  intro x hx
  have hsub : (Finset.univ.filter (fun i : Fin m => col (e i) = x)).image e ⊆
      Finset.univ.filter (fun v : Fin h => col v = x) := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  calc (Finset.univ.filter (fun i : Fin m => col (e i) = x)).card
      = ((Finset.univ.filter (fun i : Fin m => col (e i) = x)).image e).card :=
          (Finset.card_image_of_injective _ e.injective).symm
    _ ≤ (Finset.univ.filter (fun v : Fin h => col v = x)).card := Finset.card_le_card hsub
    _ ≤ capOf x := h_cap x hx

lemma aut_validCol {nc m : ℕ} {capOf : ℕ → ℕ} {isNB : ℕ → ℕ → Bool}
    {Pmask : ℕ} {σ : List ℕ} {c : Fin m → ℕ}
    (hσ : (∀ x : Fin nc, σ.getD x.val 0 < nc) ∧
          (∀ x y : Fin nc, σ.getD x.val 0 = σ.getD y.val 0 → x = y) ∧
          (∀ x : Fin nc, capOf (σ.getD x.val 0) = capOf x.val) ∧
          (∀ x y : Fin nc, isNB x.val y.val = false → isNB (σ.getD x.val 0) (σ.getD y.val 0) = false))
    (hc : ValidCol nc capOf isNB m Pmask c) :
    ValidCol nc capOf isNB m Pmask (fun i => σ.getD (c i) 0) := by
  refine ⟨fun i => hσ.1 ⟨c i, hc.1 i⟩, fun i j hij => hσ.2.2.2 ⟨c i, hc.1 i⟩ ⟨c j, hc.1 j⟩ (hc.2.1 i j hij), ?_⟩
  intro y hy
  by_cases hex : ∃ x : Fin nc, σ.getD x.val 0 = y
  · rcases hex with ⟨x, rfl⟩
    have hfilt : Finset.univ.filter (fun i : Fin m => σ.getD (c i) 0 = σ.getD x.val 0) =
        Finset.univ.filter (fun i : Fin m => c i = x.val) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => congrArg Fin.val (hσ.2.1 ⟨c i, hc.1 i⟩ x h), fun h => congrArg (fun z => σ.getD z 0) h⟩
    rw [hfilt, hσ.2.2.1 x]; exact hc.2.2 x.val x.isLt
  · have hemp : Finset.univ.filter (fun i : Fin m => σ.getD (c i) 0 = y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _ h; exact hex ⟨⟨c i, hc.1 i⟩, h⟩
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

lemma cap2_of_vc {nc m : ℕ} {capOf : ℕ → ℕ} {isNB : ℕ → ℕ → Bool}
    {Pmask : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc capOf isNB m Pmask c)
    {i j : Fin m} (hij : i ≠ j) : c i ≠ c j ∨ 2 ≤ capOf (c i) := by
  by_cases hEq : c i = c j
  · right
    have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ.filter (fun k : Fin m => c k = c i) := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · rw [Finset.mem_singleton.mp hk2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hij] at hcard; have hcap := hc.2.2 (c i) (hc.1 i); omega
  · exact Or.inl hEq

lemma ne_of_cap1 {nc m : ℕ} {capOf : ℕ → ℕ} {isNB : ℕ → ℕ → Bool}
    {Pmask : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc capOf isNB m Pmask c)
    (h1 : ∀ x : Fin nc, capOf x.val = 1) {j k : Fin m} (hjk : j ≠ k) :
    (c j).beq (c k) = false := by
  apply nat_beq_false.mpr; intro heq
  rcases cap2_of_vc hc hjk with hne | hge
  · exact hne heq
  · have hcj : capOf (c j) = 1 := h1 ⟨c j, hc.1 j⟩; omega

def cntList {m : ℕ} (c : Fin m → ℕ) (v : ℕ) : List (Fin m) → ℕ
  | [] => 0
  | j :: js => (if (c j).beq v then 1 else 0) + cntList c v js

lemma cntList_lt {nc m : ℕ} {capOf : ℕ → ℕ} {isNB : ℕ → ℕ → Bool}
    {Pmask : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc capOf isNB m Pmask c)
    (k : Fin m) (js : List (Fin m)) (hnd : js.Nodup) (hk : k ∉ js) :
    cntList c (c k) js < capOf (c k) := by
  have h1 : cntList c (c k) js = (js.toFinset.filter (fun j => c j = c k)).card := by
    induction js with
    | nil => simp [cntList]
    | cons a as ih =>
      obtain ⟨ha, has⟩ := List.nodup_cons.mp hnd
      have hkas : k ∉ as := fun hm => hk (List.mem_cons_of_mem _ hm)
      rw [cntList, ih has hkas, List.toFinset_cons, Finset.filter_insert]
      have han : a ∉ as.toFinset := by simpa using ha
      by_cases hEq : c a = c k
      · rw [hEq, Nat.beq_refl, if_pos rfl, if_pos rfl, Finset.card_insert_of_notMem]
        · omega
        · intro hm; exact han (Finset.mem_filter.mp hm).1
      · rw [nat_beq_false.mpr hEq, if_neg Bool.false_ne_true, if_neg hEq, zero_add]
  rw [h1]
  have hsub : insert k (js.toFinset.filter (fun j => c j = c k)) ⊆ Finset.univ.filter (fun j : Fin m => c j = c k) := by
    intro j hj; rcases Finset.mem_insert.mp hj with rfl | hm
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩
  have hk' : k ∉ js.toFinset.filter (fun j => c j = c k) := fun hm => hk (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  have hcard := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hk'] at hcard
  have hcap := hc.2.2 (c k) (hc.1 k); omega

lemma capOr_true {b : Bool} {s cap : ℕ} (h : s < cap) : (b || s.blt cap) = true := by
  rw [Nat.blt_eq.mpr h, Bool.or_true]

abbrev AutsValid (nc : ℕ) (cap : ℕ → ℕ) (nb : ℕ → ℕ → Bool) (auts : List (List ℕ)) : Prop :=
  ∀ σ ∈ auts,
    (∀ x : Fin nc, σ.getD x.val 0 < nc) ∧ (∀ x y : Fin nc, σ.getD x.val 0 = σ.getD y.val 0 → x = y) ∧
    (∀ x : Fin nc, cap (σ.getD x.val 0) = cap x.val) ∧
    (∀ x y : Fin nc, nb x.val y.val = false → nb (σ.getD x.val 0) (σ.getD y.val 0) = false)

def memB (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => y.beq x || memB x ys

private lemma memB_spec {x : ℕ} {L : List ℕ} (h : memB x L = true) : x ∈ L := by
  induction L with
  | nil => cases h
  | cons y ys ih =>
    simp only [memB, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with rfl | h2
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h2)

def allL {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allL p xs

private lemma allL_spec {α : Type} {p : α → Bool} {L : List α} (h : allL p L = true) {x : α} (hx : x ∈ L) : p x = true := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    simp only [allL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | h2
    · exact h.1
    · exact ih h.2 h2

def anyL {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => p x || anyL p xs

private lemma anyL_spec {α : Type} {p : α → Bool} {L : List α} (h : anyL p L = true) : ∃ x ∈ L, p x = true := by
  induction L with
  | nil => cases h
  | cons y ys ih =>
    simp only [anyL, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ⟨y, List.mem_cons_self, h1⟩
    · obtain ⟨x, hx, hp⟩ := ih h2; exact ⟨x, List.mem_cons_of_mem _ hx, hp⟩

lemma sort_twins_validCol {nc m ad : ℕ} {capOf : ℕ → ℕ} {isNB : ℕ → ℕ → Bool}
    {Pmask : ℕ} {tag : ℕ → ℕ}
    (htwin : ∀ i j : Fin m, ad ≤ i.val → ad ≤ j.val → tag i.val = tag j.val →
      ∀ k : Fin m, k ≠ i → k ≠ j → ((triGraph m Pmask).Adj i k ↔ (triGraph m Pmask).Adj j k))
    {c : Fin m → ℕ} (hc : ValidCol nc capOf isNB m Pmask c) :
    ∃ c' : Fin m → ℕ,
      ValidCol nc capOf isNB m Pmask c' ∧
      (∀ i : Fin m, i.val < ad → c' i = c i) ∧
      (∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tag i.val = tag j.val → c' i ≤ c' j) := by
  classical
  let score (f : Fin m → ℕ) : ℕ := ∑ k : Fin m, k.val * f k
  have hbound : ∀ f : Fin m → ℕ, (∀ i, f i < nc) → score f ≤ m * m * nc := by
    intro f hf
    calc ∑ k : Fin m, k.val * f k
        ≤ ∑ _k : Fin m, m * nc := Finset.sum_le_sum (fun k _ => Nat.mul_le_mul (le_of_lt k.isLt) (le_of_lt (hf k)))
      _ = m * (m * nc) := by simp [Finset.sum_const]
      _ = m * m * nc := by ring
  have hswap_score : ∀ (f : Fin m → ℕ) (i j : Fin m), i.val < j.val → f j < f i →
      score f < score (fun k => f (Equiv.swap i j k)) := by
    intro f i j hij hlt
    have hne : i ≠ j := fun he => Nat.ne_of_lt hij (congrArg Fin.val he)
    have hsum_eq : ∀ g : Fin m → ℕ,
        score g = i.val * g i + j.val * g j + ∑ k ∈ (Finset.univ.erase j).erase i, k.val * g k := by
      intro g
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      rw [show score g = ∑ k ∈ Finset.univ, k.val * g k from rfl,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ hi_mem]; ring
    rw [hsum_eq f, hsum_eq (fun k => f (Equiv.swap i j k))]
    have hrest : ∑ k ∈ (Finset.univ.erase j).erase i, k.val * f (Equiv.swap i j k) =
        ∑ k ∈ (Finset.univ.erase j).erase i, k.val * f k := by
      apply Finset.sum_congr rfl; intro k hk
      simp [Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hk).1 (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
    rw [hrest, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have h1 : i.val * f i + j.val * f j < i.val * f j + j.val * f i := by nlinarith
    omega
  suffices h : ∀ fuel : ℕ, ∀ f : Fin m → ℕ,
      ValidCol nc capOf isNB m Pmask f → (∀ i : Fin m, i.val < ad → f i = c i) → m * m * nc - score f ≤ fuel →
      ∃ c' : Fin m → ℕ, ValidCol nc capOf isNB m Pmask c' ∧ (∀ i : Fin m, i.val < ad → c' i = c i) ∧
        (∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tag i.val = tag j.val → c' i ≤ c' j) by
    exact h (m * m * nc) c hc (fun _ _ => rfl) (Nat.sub_le _ _)
  intro fuel; induction fuel with
  | zero =>
    intro f hf hfix hle
    by_cases hok : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tag i.val = tag j.val → f i ≤ f j
    · exact ⟨f, hf, hfix, hok⟩
    · exfalso; push Not at hok; rcases hok with ⟨i, j, _, hij, _, hlt⟩
      have := hswap_score f i j hij hlt; have := hbound (fun k => f (Equiv.swap i j k)) (fun k => hf.1 _); omega
  | succ fuel ih =>
    intro f hf hfix hle
    by_cases hok : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tag i.val = tag j.val → f i ≤ f j
    · exact ⟨f, hf, hfix, hok⟩
    · push Not at hok; rcases hok with ⟨i, j, hi, hij, htag, hlt⟩
      let sw := Equiv.swap i j; let f' : Fin m → ℕ := fun k => f (sw k)
      have hf'_valid : ValidCol nc capOf isNB m Pmask f' := by
        refine ⟨fun k => hf.1 (sw k), ?_, ?_⟩
        · intro a b hab
          have hab' : (triGraph m Pmask).Adj (sw a) (sw b) := by
            by_cases ha : a = i
            · subst a; by_cases hb : b = j
              · subst b; simpa [sw] using hab.symm
              · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.ne.symm hb]
                exact (htwin i j hi (by omega) htag b hab.ne.symm hb).mp hab
            · by_cases ha' : a = j
              · subst a; by_cases hb : b = i
                · subst b; simpa [sw] using hab.symm
                · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb hab.ne.symm]
                  exact (htwin i j hi (by omega) htag b hb hab.ne.symm).mpr hab
              · by_cases hb : b = i
                · subst b; rw [Equiv.swap_apply_of_ne_of_ne ha ha', Equiv.swap_apply_left]
                  exact ((htwin i j hi (by omega) htag a ha ha').mp hab.symm).symm
                · by_cases hb' : b = j
                  · subst b; rw [Equiv.swap_apply_of_ne_of_ne ha ha', Equiv.swap_apply_right]
                    exact ((htwin i j hi (by omega) htag a ha ha').mpr hab.symm).symm
                  · rwa [Equiv.swap_apply_of_ne_of_ne ha ha', Equiv.swap_apply_of_ne_of_ne hb hb']
          exact hf.2.1 (sw a) (sw b) hab'
        · intro x hx
          have hcard : (Finset.univ.filter (fun k : Fin m => f (sw k) = x)).card =
              (Finset.univ.filter (fun k : Fin m => f k = x)).card := by
            rw [← Finset.card_image_of_injective _ sw.injective]; congr 1; ext k
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha, fun hk => ⟨sw.symm k, by simpa using hk, by simp⟩⟩
          rw [hcard]; exact hf.2.2 x hx
      have hf'_fix : ∀ k : Fin m, k.val < ad → f' k = c k := fun k hk => by
        have hki : k ≠ i := fun he => by have := congrArg Fin.val he; omega
        have hkj : k ≠ j := fun he => by have := congrArg Fin.val he; omega
        simpa [f', sw, Equiv.swap_apply_of_ne_of_ne hki hkj] using hfix k hk
      have hs1 : score f < score f' := hswap_score f i j hij hlt
      have hs2 := hbound f' hf'_valid.1
      exact ih f' hf'_valid hf'_fix (by omega)

lemma red1S {h nc m Pm hmask : ℕ} {col cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool}
    {auts : List (List ℕ)} {r0 : List ℕ} (tL : List ℕ)
    (hlt : ∀ v : Fin h, col v.val < nc)
    (hcap : ∀ x : Fin nc, (Finset.univ.filter (fun v : Fin h => col v.val = x.val)).card ≤ cap x.val)
    (hadj : ∀ u v : Fin h, u ≠ v → ¬ (triGraph h hmask).Adj u v → nb (col u.val) (col v.val) = false)
    (ha : AutsValid nc cap nb auts) (hr0 : ∀ v0 : Fin nc, ∃ σ ∈ auts, σ.getD v0.val 0 ∈ r0)
    (e : Fin m ↪ Fin h) (he : ∀ i j : Fin m, (triGraph m Pm).Adj i j → ¬ (triGraph h hmask).Adj (e i) (e j))
    (hm : 0 < m := by decide)
    (htw : ∀ i j : Fin m, 1 ≤ i.val → 1 ≤ j.val → tL.getD i.val 0 = tL.getD j.val 0 →
      ∀ k : Fin m, k ≠ i → k ≠ j → ((triGraph m Pm).Adj i k ↔ (triGraph m Pm).Adj j k) := by decide) :
    ∃ c : Fin m → ℕ, ValidCol nc cap nb m Pm c ∧ c ⟨0, hm⟩ ∈ r0 ∧
      (∀ i j : Fin m, 1 ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) := by
  have h0 := embed_to_validCol hlt (fun x hx => hcap ⟨x, hx⟩) hadj e he
  obtain ⟨σ, hσm, hσr⟩ := hr0 ⟨col (e ⟨0, hm⟩).val, h0.1 _⟩
  obtain ⟨c, hv, hx, ht⟩ := sort_twins_validCol (ad := 1) (tag := fun i => tL.getD i 0) htw (aut_validCol (ha σ hσm) h0)
  exact ⟨c, hv, by rw [hx ⟨0, hm⟩ (by simp)]; exact hσr, ht⟩

lemma red2JS {h nc m Pm hmask : ℕ} {col cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool}
    {auts : List (List ℕ)} {r0 : List ℕ} {r1J : ℕ → List ℕ} (tL : List ℕ)
    (hlt : ∀ v : Fin h, col v.val < nc)
    (hcap : ∀ x : Fin nc, (Finset.univ.filter (fun v : Fin h => col v.val = x.val)).card ≤ cap x.val)
    (hadj : ∀ u v : Fin h, u ≠ v → ¬ (triGraph h hmask).Adj u v → nb (col u.val) (col v.val) = false)
    (ha : AutsValid nc cap nb auts) (hr0 : ∀ v0 : Fin nc, ∃ σ ∈ auts, σ.getD v0.val 0 ∈ r0)
    (hr1 : ∀ v0 : Fin nc, v0.val ∈ r0 → ∀ v1 : Fin nc, nb v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ cap v0.val) →
      ∃ σ ∈ auts, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ r1J v0.val)
    (e : Fin m ↪ Fin h) (he : ∀ i j : Fin m, (triGraph m Pm).Adj i j → ¬ (triGraph h hmask).Adj (e i) (e j))
    (hm : 1 < m := by decide) (h01 : (triGraph m Pm).Adj ⟨0, by omega⟩ ⟨1, hm⟩ := by decide)
    (htw : ∀ i j : Fin m, 2 ≤ i.val → 2 ≤ j.val → tL.getD i.val 0 = tL.getD j.val 0 →
      ∀ k : Fin m, k ≠ i → k ≠ j → ((triGraph m Pm).Adj i k ↔ (triGraph m Pm).Adj j k) := by decide) :
    ∃ c : Fin m → ℕ, ValidCol nc cap nb m Pm c ∧ c ⟨0, by omega⟩ ∈ r0 ∧ c ⟨1, hm⟩ ∈ r1J (c ⟨0, by omega⟩) ∧
      (∀ i j : Fin m, 2 ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) := by
  have h0 := embed_to_validCol hlt (fun x hx => hcap ⟨x, hx⟩) hadj e he
  obtain ⟨σ0, hσ0, hm0⟩ := hr0 ⟨col (e ⟨0, by omega⟩).val, h0.1 _⟩
  let c1 : Fin m → ℕ := fun i => σ0.getD (col (e i).val) 0
  have h1 : ValidCol nc cap nb m Pm c1 := aut_validCol (ha σ0 hσ0) h0
  obtain ⟨σ1, hσ1, hf0, hm1⟩ := hr1 ⟨c1 ⟨0, by omega⟩, h1.1 _⟩ hm0 ⟨c1 ⟨1, hm⟩, h1.1 _⟩ (h1.2.1 _ _ h01) (cap2_of_vc h1 (by simp [Fin.ext_iff]))
  obtain ⟨c, hv, hx, ht⟩ := sort_twins_validCol (ad := 2) (tag := fun i => tL.getD i 0) htw (aut_validCol (ha σ1 hσ1) h1)
  have eq0 : c ⟨0, by omega⟩ = c1 ⟨0, by omega⟩ := by rw [hx ⟨0, by omega⟩ (by simp)]; exact hf0
  have eq1 : c ⟨1, hm⟩ = σ1.getD (c1 ⟨1, hm⟩) 0 := hx ⟨1, hm⟩ (by simp)
  exact ⟨c, hv, eq0 ▸ hm0, eq0 ▸ eq1 ▸ hm1, ht⟩

lemma red3J_JJS {h nc m Pm hmask : ℕ} {col cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool}
    {auts : List (List ℕ)} {r0 : List ℕ} {r1J : ℕ → List ℕ} {r2JJ : ℕ → ℕ → List ℕ} (tL : List ℕ)
    (hlt : ∀ v : Fin h, col v.val < nc)
    (hcap : ∀ x : Fin nc, (Finset.univ.filter (fun v : Fin h => col v.val = x.val)).card ≤ cap x.val)
    (hadj : ∀ u v : Fin h, u ≠ v → ¬ (triGraph h hmask).Adj u v → nb (col u.val) (col v.val) = false)
    (ha : AutsValid nc cap nb auts) (hr0 : ∀ v0 : Fin nc, ∃ σ ∈ auts, σ.getD v0.val 0 ∈ r0)
    (hr1 : ∀ v0 : Fin nc, v0.val ∈ r0 → ∀ v1 : Fin nc, nb v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ cap v0.val) →
      ∃ σ ∈ auts, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ r1J v0.val)
    (hr2 : ∀ v0 v1 v2 : Fin nc, v0.val ∈ r0 → v1.val ∈ r1J v0.val →
      nb v0.val v2.val = false → (v0.val ≠ v2.val ∨ 2 ≤ cap v0.val) →
      nb v1.val v2.val = false → (v1.val ≠ v2.val ∨ 2 ≤ cap v1.val) →
      ∃ σ ∈ auts, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 = v1.val ∧ σ.getD v2.val 0 ∈ r2JJ v0.val v1.val)
    (e : Fin m ↪ Fin h) (he : ∀ i j : Fin m, (triGraph m Pm).Adj i j → ¬ (triGraph h hmask).Adj (e i) (e j))
    (hm : 2 < m := by decide) (h01 : (triGraph m Pm).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by decide)
    (h02 : (triGraph m Pm).Adj ⟨0, by omega⟩ ⟨2, hm⟩ := by decide) (h12 : (triGraph m Pm).Adj ⟨1, by omega⟩ ⟨2, hm⟩ := by decide)
    (htw : ∀ i j : Fin m, 3 ≤ i.val → 3 ≤ j.val → tL.getD i.val 0 = tL.getD j.val 0 →
      ∀ k : Fin m, k ≠ i → k ≠ j → ((triGraph m Pm).Adj i k ↔ (triGraph m Pm).Adj j k) := by decide) :
    ∃ c : Fin m → ℕ, ValidCol nc cap nb m Pm c ∧ c ⟨0, by omega⟩ ∈ r0 ∧ c ⟨1, by omega⟩ ∈ r1J (c ⟨0, by omega⟩) ∧
      c ⟨2, hm⟩ ∈ r2JJ (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) ∧
      (∀ i j : Fin m, 3 ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) := by
  have h0 := embed_to_validCol hlt (fun x hx => hcap ⟨x, hx⟩) hadj e he
  obtain ⟨σ0, hσ0, hm0⟩ := hr0 ⟨col (e ⟨0, by omega⟩).val, h0.1 _⟩
  let c1 : Fin m → ℕ := fun i => σ0.getD (col (e i).val) 0
  have h1 : ValidCol nc cap nb m Pm c1 := aut_validCol (ha σ0 hσ0) h0
  obtain ⟨σ1, hσ1, hf0, hm1⟩ := hr1 ⟨c1 ⟨0, by omega⟩, h1.1 _⟩ hm0 ⟨c1 ⟨1, by omega⟩, h1.1 _⟩ (h1.2.1 _ _ h01) (cap2_of_vc h1 (by simp [Fin.ext_iff]))
  let c2 : Fin m → ℕ := fun i => σ1.getD (c1 i) 0
  have h2 : ValidCol nc cap nb m Pm c2 := aut_validCol (ha σ1 hσ1) h1
  have eq0a : c2 ⟨0, by omega⟩ = c1 ⟨0, by omega⟩ := hf0
  have hm0' : c2 ⟨0, by omega⟩ ∈ r0 := eq0a ▸ hm0
  have hm1' : c2 ⟨1, by omega⟩ ∈ r1J (c2 ⟨0, by omega⟩) := eq0a ▸ hm1
  obtain ⟨σ2, hσ2, g0, g1, hm2⟩ := hr2 ⟨c2 ⟨0, by omega⟩, h2.1 _⟩ ⟨c2 ⟨1, by omega⟩, h2.1 _⟩ ⟨c2 ⟨2, hm⟩, h2.1 _⟩
    hm0' hm1' (h2.2.1 _ _ h02) (cap2_of_vc h2 (by simp [Fin.ext_iff])) (h2.2.1 _ _ h12) (cap2_of_vc h2 (by simp [Fin.ext_iff]))
  obtain ⟨c, hv, hx, ht⟩ := sort_twins_validCol (ad := 3) (tag := fun i => tL.getD i 0) htw (aut_validCol (ha σ2 hσ2) h2)
  have eq0 : c ⟨0, by omega⟩ = c2 ⟨0, by omega⟩ := by rw [hx ⟨0, by omega⟩ (by simp)]; exact g0
  have eq1 : c ⟨1, by omega⟩ = c2 ⟨1, by omega⟩ := by rw [hx ⟨1, by omega⟩ (by simp)]; exact g1
  have eq2 : c ⟨2, hm⟩ = σ2.getD (c2 ⟨2, hm⟩) 0 := hx ⟨2, hm⟩ (by simp)
  exact ⟨c, hv, eq0 ▸ hm0', eq0 ▸ eq1 ▸ hm1', eq0 ▸ eq1 ▸ eq2 ▸ hm2, ht⟩

lemma red3J_J0S {h nc m Pm hmask : ℕ} {col cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool}
    {auts : List (List ℕ)} {r0 : List ℕ} {r1J : ℕ → List ℕ} {r2J0 : ℕ → ℕ → List ℕ} (tL : List ℕ)
    (hlt : ∀ v : Fin h, col v.val < nc)
    (hcap : ∀ x : Fin nc, (Finset.univ.filter (fun v : Fin h => col v.val = x.val)).card ≤ cap x.val)
    (hadj : ∀ u v : Fin h, u ≠ v → ¬ (triGraph h hmask).Adj u v → nb (col u.val) (col v.val) = false)
    (ha : AutsValid nc cap nb auts) (hr0 : ∀ v0 : Fin nc, ∃ σ ∈ auts, σ.getD v0.val 0 ∈ r0)
    (hr1 : ∀ v0 : Fin nc, v0.val ∈ r0 → ∀ v1 : Fin nc, nb v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ cap v0.val) →
      ∃ σ ∈ auts, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ r1J v0.val)
    (hr2 : ∀ v0 v1 v2 : Fin nc, v0.val ∈ r0 → v1.val ∈ r1J v0.val →
      nb v0.val v2.val = false → (v0.val ≠ v2.val ∨ 2 ≤ cap v0.val) →
      ∃ σ ∈ auts, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 = v1.val ∧ σ.getD v2.val 0 ∈ r2J0 v0.val v1.val)
    (e : Fin m ↪ Fin h) (he : ∀ i j : Fin m, (triGraph m Pm).Adj i j → ¬ (triGraph h hmask).Adj (e i) (e j))
    (hm : 2 < m := by decide) (h01 : (triGraph m Pm).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by decide) (h02 : (triGraph m Pm).Adj ⟨0, by omega⟩ ⟨2, hm⟩ := by decide)
    (htw : ∀ i j : Fin m, 3 ≤ i.val → 3 ≤ j.val → tL.getD i.val 0 = tL.getD j.val 0 →
      ∀ k : Fin m, k ≠ i → k ≠ j → ((triGraph m Pm).Adj i k ↔ (triGraph m Pm).Adj j k) := by decide) :
    ∃ c : Fin m → ℕ, ValidCol nc cap nb m Pm c ∧ c ⟨0, by omega⟩ ∈ r0 ∧ c ⟨1, by omega⟩ ∈ r1J (c ⟨0, by omega⟩) ∧
      c ⟨2, hm⟩ ∈ r2J0 (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) ∧
      (∀ i j : Fin m, 3 ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) := by
  have h0 := embed_to_validCol hlt (fun x hx => hcap ⟨x, hx⟩) hadj e he
  obtain ⟨σ0, hσ0, hm0⟩ := hr0 ⟨col (e ⟨0, by omega⟩).val, h0.1 _⟩
  let c1 : Fin m → ℕ := fun i => σ0.getD (col (e i).val) 0
  have h1 : ValidCol nc cap nb m Pm c1 := aut_validCol (ha σ0 hσ0) h0
  obtain ⟨σ1, hσ1, hf0, hm1⟩ := hr1 ⟨c1 ⟨0, by omega⟩, h1.1 _⟩ hm0 ⟨c1 ⟨1, by omega⟩, h1.1 _⟩ (h1.2.1 _ _ h01) (cap2_of_vc h1 (by simp [Fin.ext_iff]))
  let c2 : Fin m → ℕ := fun i => σ1.getD (c1 i) 0
  have h2 : ValidCol nc cap nb m Pm c2 := aut_validCol (ha σ1 hσ1) h1
  have eq0a : c2 ⟨0, by omega⟩ = c1 ⟨0, by omega⟩ := hf0
  have hm0' : c2 ⟨0, by omega⟩ ∈ r0 := eq0a ▸ hm0
  have hm1' : c2 ⟨1, by omega⟩ ∈ r1J (c2 ⟨0, by omega⟩) := eq0a ▸ hm1
  obtain ⟨σ2, hσ2, g0, g1, hm2⟩ := hr2 ⟨c2 ⟨0, by omega⟩, h2.1 _⟩ ⟨c2 ⟨1, by omega⟩, h2.1 _⟩ ⟨c2 ⟨2, hm⟩, h2.1 _⟩
    hm0' hm1' (h2.2.1 _ _ h02) (cap2_of_vc h2 (by simp [Fin.ext_iff]))
  obtain ⟨c, hv, hx, ht⟩ := sort_twins_validCol (ad := 3) (tag := fun i => tL.getD i 0) htw (aut_validCol (ha σ2 hσ2) h2)
  have eq0 : c ⟨0, by omega⟩ = c2 ⟨0, by omega⟩ := by rw [hx ⟨0, by omega⟩ (by simp)]; exact g0
  have eq1 : c ⟨1, by omega⟩ = c2 ⟨1, by omega⟩ := by rw [hx ⟨1, by omega⟩ (by simp)]; exact g1
  have eq2 : c ⟨2, hm⟩ = σ2.getD (c2 ⟨2, hm⟩) 0 := hx ⟨2, hm⟩ (by simp)
  exact ⟨c, hv, eq0 ▸ hm0', eq0 ▸ eq1 ▸ hm1', eq0 ▸ eq1 ▸ eq2 ▸ hm2, ht⟩

def c1 (cap : ℕ → ℕ) (v0 v : ℕ) : Bool := (!(v0.beq v))||(((if v0.beq v then 1 else 0)+0)).blt (cap v)
lemma c1P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 1 < m} {q : Bool} (h : (c1 cap (c ⟨0,by omega⟩) (c ⟨1,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨1,hm⟩ [⟨0,by omega⟩] (by simp) (by simp [Fin.ext_iff])))
def c2 (cap : ℕ → ℕ) (v0 v1 v : ℕ) : Bool := (!(v0.beq v)&&!(v1.beq v))||(((if v0.beq v then 1 else 0)+((if v1.beq v then 1 else 0)+0))).blt (cap v)
lemma c2P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 2 < m} {q : Bool} (h : (c2 cap (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨2,hm⟩ [⟨0,by omega⟩,⟨1,by omega⟩] (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
def c3 (cap : ℕ → ℕ) (v0 v1 v2 v : ℕ) : Bool := (!(v0.beq v)&&!(v1.beq v)&&!(v2.beq v))||(((if v0.beq v then 1 else 0)+((if v1.beq v then 1 else 0)+((if v2.beq v then 1 else 0)+0)))).blt (cap v)
lemma c3P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 3 < m} {q : Bool} (h : (c3 cap (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨3,hm⟩ [⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩] (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
def c4 (cap : ℕ → ℕ) (v0 v1 v2 v3 v : ℕ) : Bool := (!(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v))||(((if v0.beq v then 1 else 0)+((if v1.beq v then 1 else 0)+((if v2.beq v then 1 else 0)+((if v3.beq v then 1 else 0)+0))))).blt (cap v)
lemma c4P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 4 < m} {q : Bool} (h : (c4 cap (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨4,hm⟩ [⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩] (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
def c5 (cap : ℕ → ℕ) (v0 v1 v2 v3 v4 v : ℕ) : Bool := (!(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v))||(((if v0.beq v then 1 else 0)+((if v1.beq v then 1 else 0)+((if v2.beq v then 1 else 0)+((if v3.beq v then 1 else 0)+((if v4.beq v then 1 else 0)+0)))))).blt (cap v)
lemma c5P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 5 < m} {q : Bool} (h : (c5 cap (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨5,hm⟩ [⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩] (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
def c6 (cap : ℕ → ℕ) (v0 v1 v2 v3 v4 v5 v : ℕ) : Bool := (!(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v))||(((if v0.beq v then 1 else 0)+((if v1.beq v then 1 else 0)+((if v2.beq v then 1 else 0)+((if v3.beq v then 1 else 0)+((if v4.beq v then 1 else 0)+((if v5.beq v then 1 else 0)+0))))))).blt (cap v)
lemma c6P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 6 < m} {q : Bool} (h : (c6 cap (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨6,hm⟩ [⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩,⟨5,by omega⟩] (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
def c7 (cap : ℕ → ℕ) (v0 v1 v2 v3 v4 v5 v6 v : ℕ) : Bool := (!(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)&&!(v6.beq v))||(((if v0.beq v then 1 else 0)+((if v1.beq v then 1 else 0)+((if v2.beq v then 1 else 0)+((if v3.beq v then 1 else 0)+((if v4.beq v then 1 else 0)+((if v5.beq v then 1 else 0)+((if v6.beq v then 1 else 0)+0)))))))).blt (cap v)
lemma c7P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 7 < m} {q : Bool} (h : (c7 cap (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,by omega⟩) (c ⟨7,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨7,hm⟩ [⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩,⟨5,by omega⟩,⟨6,by omega⟩] (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
def c8 (cap : ℕ → ℕ) (v0 v1 v2 v3 v4 v5 v6 v7 v : ℕ) : Bool := (!(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)&&!(v6.beq v)&&!(v7.beq v))||(((if v0.beq v then 1 else 0)+((if v1.beq v then 1 else 0)+((if v2.beq v then 1 else 0)+((if v3.beq v then 1 else 0)+((if v4.beq v then 1 else 0)+((if v5.beq v then 1 else 0)+((if v6.beq v then 1 else 0)+((if v7.beq v then 1 else 0)+0))))))))).blt (cap v)
lemma c8P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 8 < m} {q : Bool} (h : (c8 cap (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,by omega⟩) (c ⟨7,by omega⟩) (c ⟨8,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨8,hm⟩ [⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩,⟨5,by omega⟩,⟨6,by omega⟩,⟨7,by omega⟩] (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
def c9 (cap : ℕ → ℕ) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v : ℕ) : Bool := (!(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)&&!(v6.beq v)&&!(v7.beq v)&&!(v8.beq v))||(((if v0.beq v then 1 else 0)+((if v1.beq v then 1 else 0)+((if v2.beq v then 1 else 0)+((if v3.beq v then 1 else 0)+((if v4.beq v then 1 else 0)+((if v5.beq v then 1 else 0)+((if v6.beq v then 1 else 0)+((if v7.beq v then 1 else 0)+((if v8.beq v then 1 else 0)+0)))))))))).blt (cap v)
lemma c9P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 9 < m} {q : Bool} (h : (c9 cap (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,by omega⟩) (c ⟨7,by omega⟩) (c ⟨8,by omega⟩) (c ⟨9,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨9,hm⟩ [⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩,⟨5,by omega⟩,⟨6,by omega⟩,⟨7,by omega⟩,⟨8,by omega⟩] (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
def c10 (cap : ℕ → ℕ) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v : ℕ) : Bool := (!(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)&&!(v6.beq v)&&!(v7.beq v)&&!(v8.beq v)&&!(v9.beq v))||(((if v0.beq v then 1 else 0)+((if v1.beq v then 1 else 0)+((if v2.beq v then 1 else 0)+((if v3.beq v then 1 else 0)+((if v4.beq v then 1 else 0)+((if v5.beq v then 1 else 0)+((if v6.beq v then 1 else 0)+((if v7.beq v then 1 else 0)+((if v8.beq v then 1 else 0)+((if v9.beq v then 1 else 0)+0))))))))))).blt (cap v)
lemma c10P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 10 < m} {q : Bool} (h : (c10 cap (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,by omega⟩) (c ⟨7,by omega⟩) (c ⟨8,by omega⟩) (c ⟨9,by omega⟩) (c ⟨10,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨10,hm⟩ [⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩,⟨5,by omega⟩,⟨6,by omega⟩,⟨7,by omega⟩,⟨8,by omega⟩,⟨9,by omega⟩] (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
def c11 (cap : ℕ → ℕ) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v : ℕ) : Bool := (!(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)&&!(v6.beq v)&&!(v7.beq v)&&!(v8.beq v)&&!(v9.beq v)&&!(v10.beq v))||(((if v0.beq v then 1 else 0)+((if v1.beq v then 1 else 0)+((if v2.beq v then 1 else 0)+((if v3.beq v then 1 else 0)+((if v4.beq v then 1 else 0)+((if v5.beq v then 1 else 0)+((if v6.beq v then 1 else 0)+((if v7.beq v then 1 else 0)+((if v8.beq v then 1 else 0)+((if v9.beq v then 1 else 0)+((if v10.beq v then 1 else 0)+0)))))))))))).blt (cap v)
lemma c11P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) {hm : 11 < m} {q : Bool} (h : (c11 cap (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,by omega⟩) (c ⟨7,by omega⟩) (c ⟨8,by omega⟩) (c ⟨9,by omega⟩) (c ⟨10,by omega⟩) (c ⟨11,hm⟩) && q) = false) : q = false := andR h (capOr_true (cntList_lt hc ⟨11,hm⟩ [⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,⟨3,by omega⟩,⟨4,by omega⟩,⟨5,by omega⟩,⟨6,by omega⟩,⟨7,by omega⟩,⟨8,by omega⟩,⟨9,by omega⟩,⟨10,by omega⟩] (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
def e1 (v0 v : ℕ) : Bool := !(v0.beq v)
lemma e1P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 1 < m} {q : Bool} (h : (e1 (c ⟨0,by omega⟩) (c ⟨1,hm⟩) && q) = false) : q = false := andR h (by unfold e1; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨1,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def e2 (v0 v1 v : ℕ) : Bool := !(v0.beq v)&&!(v1.beq v)
lemma e2P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 2 < m} {q : Bool} (h : (e2 (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,hm⟩) && q) = false) : q = false := andR h (by unfold e2; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨2,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨1,by omega⟩) (k:=⟨2,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def e3 (v0 v1 v2 v : ℕ) : Bool := !(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)
lemma e3P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 3 < m} {q : Bool} (h : (e3 (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,hm⟩) && q) = false) : q = false := andR h (by unfold e3; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨3,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨1,by omega⟩) (k:=⟨3,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨2,by omega⟩) (k:=⟨3,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def e4 (v0 v1 v2 v3 v : ℕ) : Bool := !(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)
lemma e4P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 4 < m} {q : Bool} (h : (e4 (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,hm⟩) && q) = false) : q = false := andR h (by unfold e4; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨4,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨1,by omega⟩) (k:=⟨4,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨2,by omega⟩) (k:=⟨4,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨3,by omega⟩) (k:=⟨4,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def e5 (v0 v1 v2 v3 v4 v : ℕ) : Bool := !(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)
lemma e5P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 5 < m} {q : Bool} (h : (e5 (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,hm⟩) && q) = false) : q = false := andR h (by unfold e5; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨5,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨1,by omega⟩) (k:=⟨5,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨2,by omega⟩) (k:=⟨5,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨3,by omega⟩) (k:=⟨5,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨4,by omega⟩) (k:=⟨5,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def e6 (v0 v1 v2 v3 v4 v5 v : ℕ) : Bool := !(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)
lemma e6P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 6 < m} {q : Bool} (h : (e6 (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,hm⟩) && q) = false) : q = false := andR h (by unfold e6; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨6,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨1,by omega⟩) (k:=⟨6,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨2,by omega⟩) (k:=⟨6,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨3,by omega⟩) (k:=⟨6,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨4,by omega⟩) (k:=⟨6,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨5,by omega⟩) (k:=⟨6,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def e7 (v0 v1 v2 v3 v4 v5 v6 v : ℕ) : Bool := !(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)&&!(v6.beq v)
lemma e7P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 7 < m} {q : Bool} (h : (e7 (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,by omega⟩) (c ⟨7,hm⟩) && q) = false) : q = false := andR h (by unfold e7; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨7,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨1,by omega⟩) (k:=⟨7,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨2,by omega⟩) (k:=⟨7,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨3,by omega⟩) (k:=⟨7,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨4,by omega⟩) (k:=⟨7,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨5,by omega⟩) (k:=⟨7,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨6,by omega⟩) (k:=⟨7,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def e8 (v0 v1 v2 v3 v4 v5 v6 v7 v : ℕ) : Bool := !(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)&&!(v6.beq v)&&!(v7.beq v)
lemma e8P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 8 < m} {q : Bool} (h : (e8 (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,by omega⟩) (c ⟨7,by omega⟩) (c ⟨8,hm⟩) && q) = false) : q = false := andR h (by unfold e8; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨8,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨1,by omega⟩) (k:=⟨8,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨2,by omega⟩) (k:=⟨8,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨3,by omega⟩) (k:=⟨8,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨4,by omega⟩) (k:=⟨8,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨5,by omega⟩) (k:=⟨8,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨6,by omega⟩) (k:=⟨8,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨7,by omega⟩) (k:=⟨8,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def e9 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v : ℕ) : Bool := !(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)&&!(v6.beq v)&&!(v7.beq v)&&!(v8.beq v)
lemma e9P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 9 < m} {q : Bool} (h : (e9 (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,by omega⟩) (c ⟨7,by omega⟩) (c ⟨8,by omega⟩) (c ⟨9,hm⟩) && q) = false) : q = false := andR h (by unfold e9; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨9,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨1,by omega⟩) (k:=⟨9,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨2,by omega⟩) (k:=⟨9,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨3,by omega⟩) (k:=⟨9,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨4,by omega⟩) (k:=⟨9,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨5,by omega⟩) (k:=⟨9,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨6,by omega⟩) (k:=⟨9,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨7,by omega⟩) (k:=⟨9,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨8,by omega⟩) (k:=⟨9,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def e10 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v : ℕ) : Bool := !(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)&&!(v6.beq v)&&!(v7.beq v)&&!(v8.beq v)&&!(v9.beq v)
lemma e10P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 10 < m} {q : Bool} (h : (e10 (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,by omega⟩) (c ⟨7,by omega⟩) (c ⟨8,by omega⟩) (c ⟨9,by omega⟩) (c ⟨10,hm⟩) && q) = false) : q = false := andR h (by unfold e10; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨10,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨1,by omega⟩) (k:=⟨10,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨2,by omega⟩) (k:=⟨10,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨3,by omega⟩) (k:=⟨10,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨4,by omega⟩) (k:=⟨10,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨5,by omega⟩) (k:=⟨10,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨6,by omega⟩) (k:=⟨10,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨7,by omega⟩) (k:=⟨10,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨8,by omega⟩) (k:=⟨10,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨9,by omega⟩) (k:=⟨10,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def e11 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v : ℕ) : Bool := !(v0.beq v)&&!(v1.beq v)&&!(v2.beq v)&&!(v3.beq v)&&!(v4.beq v)&&!(v5.beq v)&&!(v6.beq v)&&!(v7.beq v)&&!(v8.beq v)&&!(v9.beq v)&&!(v10.beq v)
lemma e11P {nc m : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {Pm : ℕ} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (h1 : ∀ x : Fin nc, cap x.val = 1) {hm : 11 < m} {q : Bool} (h : (e11 (c ⟨0,by omega⟩) (c ⟨1,by omega⟩) (c ⟨2,by omega⟩) (c ⟨3,by omega⟩) (c ⟨4,by omega⟩) (c ⟨5,by omega⟩) (c ⟨6,by omega⟩) (c ⟨7,by omega⟩) (c ⟨8,by omega⟩) (c ⟨9,by omega⟩) (c ⟨10,by omega⟩) (c ⟨11,hm⟩) && q) = false) : q = false := andR h (by unfold e11; rw [ne_of_cap1 hc h1 (j:=⟨0,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨1,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨2,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨3,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨4,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨5,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨6,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨7,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨8,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨9,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rw [ne_of_cap1 hc h1 (j:=⟨10,by omega⟩) (k:=⟨11,hm⟩) (by simp [Fin.ext_iff])]; rfl)
def b1 (nb : ℕ → ℕ → Bool) (u0 v : ℕ) : Bool := !(nb u0 v)
lemma B1 {nc m Pm : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (i0 k : ℕ) {h0 : i0 < m} {hk : k < m} {q : Bool} (h : (b1 nb (c ⟨i0,h0⟩) (c ⟨k,hk⟩) && q) = false) (hm : m ≤ 12 := by decide) (a0 : hasEdge Pm i0 k = true := by decide) : q = false := andR h (by simp [b1,hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i0,h0⟩ ⟨k,hk⟩).mp a0)])
def b2 (nb : ℕ → ℕ → Bool) (u0 u1 v : ℕ) : Bool := !(nb u0 v)&&!(nb u1 v)
lemma B2 {nc m Pm : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (i0 i1 k : ℕ) {h0 : i0 < m} {h1 : i1 < m} {hk : k < m} {q : Bool} (h : (b2 nb (c ⟨i0,h0⟩) (c ⟨i1,h1⟩) (c ⟨k,hk⟩) && q) = false) (hm : m ≤ 12 := by decide) (a0 : hasEdge Pm i0 k = true := by decide) (a1 : hasEdge Pm i1 k = true := by decide) : q = false := andR h (by simp [b2,hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i0,h0⟩ ⟨k,hk⟩).mp a0),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i1,h1⟩ ⟨k,hk⟩).mp a1)])
def b3 (nb : ℕ → ℕ → Bool) (u0 u1 u2 v : ℕ) : Bool := !(nb u0 v)&&!(nb u1 v)&&!(nb u2 v)
lemma B3 {nc m Pm : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (i0 i1 i2 k : ℕ) {h0 : i0 < m} {h1 : i1 < m} {h2 : i2 < m} {hk : k < m} {q : Bool} (h : (b3 nb (c ⟨i0,h0⟩) (c ⟨i1,h1⟩) (c ⟨i2,h2⟩) (c ⟨k,hk⟩) && q) = false) (hm : m ≤ 12 := by decide) (a0 : hasEdge Pm i0 k = true := by decide) (a1 : hasEdge Pm i1 k = true := by decide) (a2 : hasEdge Pm i2 k = true := by decide) : q = false := andR h (by simp [b3,hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i0,h0⟩ ⟨k,hk⟩).mp a0),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i1,h1⟩ ⟨k,hk⟩).mp a1),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i2,h2⟩ ⟨k,hk⟩).mp a2)])
def b4 (nb : ℕ → ℕ → Bool) (u0 u1 u2 u3 v : ℕ) : Bool := !(nb u0 v)&&!(nb u1 v)&&!(nb u2 v)&&!(nb u3 v)
lemma B4 {nc m Pm : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (i0 i1 i2 i3 k : ℕ) {h0 : i0 < m} {h1 : i1 < m} {h2 : i2 < m} {h3 : i3 < m} {hk : k < m} {q : Bool} (h : (b4 nb (c ⟨i0,h0⟩) (c ⟨i1,h1⟩) (c ⟨i2,h2⟩) (c ⟨i3,h3⟩) (c ⟨k,hk⟩) && q) = false) (hm : m ≤ 12 := by decide) (a0 : hasEdge Pm i0 k = true := by decide) (a1 : hasEdge Pm i1 k = true := by decide) (a2 : hasEdge Pm i2 k = true := by decide) (a3 : hasEdge Pm i3 k = true := by decide) : q = false := andR h (by simp [b4,hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i0,h0⟩ ⟨k,hk⟩).mp a0),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i1,h1⟩ ⟨k,hk⟩).mp a1),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i2,h2⟩ ⟨k,hk⟩).mp a2),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i3,h3⟩ ⟨k,hk⟩).mp a3)])
def b5 (nb : ℕ → ℕ → Bool) (u0 u1 u2 u3 u4 v : ℕ) : Bool := !(nb u0 v)&&!(nb u1 v)&&!(nb u2 v)&&!(nb u3 v)&&!(nb u4 v)
lemma B5 {nc m Pm : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (i0 i1 i2 i3 i4 k : ℕ) {h0 : i0 < m} {h1 : i1 < m} {h2 : i2 < m} {h3 : i3 < m} {h4 : i4 < m} {hk : k < m} {q : Bool} (h : (b5 nb (c ⟨i0,h0⟩) (c ⟨i1,h1⟩) (c ⟨i2,h2⟩) (c ⟨i3,h3⟩) (c ⟨i4,h4⟩) (c ⟨k,hk⟩) && q) = false) (hm : m ≤ 12 := by decide) (a0 : hasEdge Pm i0 k = true := by decide) (a1 : hasEdge Pm i1 k = true := by decide) (a2 : hasEdge Pm i2 k = true := by decide) (a3 : hasEdge Pm i3 k = true := by decide) (a4 : hasEdge Pm i4 k = true := by decide) : q = false := andR h (by simp [b5,hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i0,h0⟩ ⟨k,hk⟩).mp a0),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i1,h1⟩ ⟨k,hk⟩).mp a1),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i2,h2⟩ ⟨k,hk⟩).mp a2),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i3,h3⟩ ⟨k,hk⟩).mp a3),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i4,h4⟩ ⟨k,hk⟩).mp a4)])
def b6 (nb : ℕ → ℕ → Bool) (u0 u1 u2 u3 u4 u5 v : ℕ) : Bool := !(nb u0 v)&&!(nb u1 v)&&!(nb u2 v)&&!(nb u3 v)&&!(nb u4 v)&&!(nb u5 v)
lemma B6 {nc m Pm : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (i0 i1 i2 i3 i4 i5 k : ℕ) {h0 : i0 < m} {h1 : i1 < m} {h2 : i2 < m} {h3 : i3 < m} {h4 : i4 < m} {h5 : i5 < m} {hk : k < m} {q : Bool} (h : (b6 nb (c ⟨i0,h0⟩) (c ⟨i1,h1⟩) (c ⟨i2,h2⟩) (c ⟨i3,h3⟩) (c ⟨i4,h4⟩) (c ⟨i5,h5⟩) (c ⟨k,hk⟩) && q) = false) (hm : m ≤ 12 := by decide) (a0 : hasEdge Pm i0 k = true := by decide) (a1 : hasEdge Pm i1 k = true := by decide) (a2 : hasEdge Pm i2 k = true := by decide) (a3 : hasEdge Pm i3 k = true := by decide) (a4 : hasEdge Pm i4 k = true := by decide) (a5 : hasEdge Pm i5 k = true := by decide) : q = false := andR h (by simp [b6,hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i0,h0⟩ ⟨k,hk⟩).mp a0),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i1,h1⟩ ⟨k,hk⟩).mp a1),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i2,h2⟩ ⟨k,hk⟩).mp a2),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i3,h3⟩ ⟨k,hk⟩).mp a3),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i4,h4⟩ ⟨k,hk⟩).mp a4),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i5,h5⟩ ⟨k,hk⟩).mp a5)])
def b7 (nb : ℕ → ℕ → Bool) (u0 u1 u2 u3 u4 u5 u6 v : ℕ) : Bool := !(nb u0 v)&&!(nb u1 v)&&!(nb u2 v)&&!(nb u3 v)&&!(nb u4 v)&&!(nb u5 v)&&!(nb u6 v)
lemma B7 {nc m Pm : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (i0 i1 i2 i3 i4 i5 i6 k : ℕ) {h0 : i0 < m} {h1 : i1 < m} {h2 : i2 < m} {h3 : i3 < m} {h4 : i4 < m} {h5 : i5 < m} {h6 : i6 < m} {hk : k < m} {q : Bool} (h : (b7 nb (c ⟨i0,h0⟩) (c ⟨i1,h1⟩) (c ⟨i2,h2⟩) (c ⟨i3,h3⟩) (c ⟨i4,h4⟩) (c ⟨i5,h5⟩) (c ⟨i6,h6⟩) (c ⟨k,hk⟩) && q) = false) (hm : m ≤ 12 := by decide) (a0 : hasEdge Pm i0 k = true := by decide) (a1 : hasEdge Pm i1 k = true := by decide) (a2 : hasEdge Pm i2 k = true := by decide) (a3 : hasEdge Pm i3 k = true := by decide) (a4 : hasEdge Pm i4 k = true := by decide) (a5 : hasEdge Pm i5 k = true := by decide) (a6 : hasEdge Pm i6 k = true := by decide) : q = false := andR h (by simp [b7,hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i0,h0⟩ ⟨k,hk⟩).mp a0),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i1,h1⟩ ⟨k,hk⟩).mp a1),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i2,h2⟩ ⟨k,hk⟩).mp a2),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i3,h3⟩ ⟨k,hk⟩).mp a3),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i4,h4⟩ ⟨k,hk⟩).mp a4),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i5,h5⟩ ⟨k,hk⟩).mp a5),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i6,h6⟩ ⟨k,hk⟩).mp a6)])
def b8 (nb : ℕ → ℕ → Bool) (u0 u1 u2 u3 u4 u5 u6 u7 v : ℕ) : Bool := !(nb u0 v)&&!(nb u1 v)&&!(nb u2 v)&&!(nb u3 v)&&!(nb u4 v)&&!(nb u5 v)&&!(nb u6 v)&&!(nb u7 v)
lemma B8 {nc m Pm : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (i0 i1 i2 i3 i4 i5 i6 i7 k : ℕ) {h0 : i0 < m} {h1 : i1 < m} {h2 : i2 < m} {h3 : i3 < m} {h4 : i4 < m} {h5 : i5 < m} {h6 : i6 < m} {h7 : i7 < m} {hk : k < m} {q : Bool} (h : (b8 nb (c ⟨i0,h0⟩) (c ⟨i1,h1⟩) (c ⟨i2,h2⟩) (c ⟨i3,h3⟩) (c ⟨i4,h4⟩) (c ⟨i5,h5⟩) (c ⟨i6,h6⟩) (c ⟨i7,h7⟩) (c ⟨k,hk⟩) && q) = false) (hm : m ≤ 12 := by decide) (a0 : hasEdge Pm i0 k = true := by decide) (a1 : hasEdge Pm i1 k = true := by decide) (a2 : hasEdge Pm i2 k = true := by decide) (a3 : hasEdge Pm i3 k = true := by decide) (a4 : hasEdge Pm i4 k = true := by decide) (a5 : hasEdge Pm i5 k = true := by decide) (a6 : hasEdge Pm i6 k = true := by decide) (a7 : hasEdge Pm i7 k = true := by decide) : q = false := andR h (by simp [b8,hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i0,h0⟩ ⟨k,hk⟩).mp a0),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i1,h1⟩ ⟨k,hk⟩).mp a1),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i2,h2⟩ ⟨k,hk⟩).mp a2),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i3,h3⟩ ⟨k,hk⟩).mp a3),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i4,h4⟩ ⟨k,hk⟩).mp a4),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i5,h5⟩ ⟨k,hk⟩).mp a5),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i6,h6⟩ ⟨k,hk⟩).mp a6),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i7,h7⟩ ⟨k,hk⟩).mp a7)])
def b9 (nb : ℕ → ℕ → Bool) (u0 u1 u2 u3 u4 u5 u6 u7 u8 v : ℕ) : Bool := !(nb u0 v)&&!(nb u1 v)&&!(nb u2 v)&&!(nb u3 v)&&!(nb u4 v)&&!(nb u5 v)&&!(nb u6 v)&&!(nb u7 v)&&!(nb u8 v)
lemma B9 {nc m Pm : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (i0 i1 i2 i3 i4 i5 i6 i7 i8 k : ℕ) {h0 : i0 < m} {h1 : i1 < m} {h2 : i2 < m} {h3 : i3 < m} {h4 : i4 < m} {h5 : i5 < m} {h6 : i6 < m} {h7 : i7 < m} {h8 : i8 < m} {hk : k < m} {q : Bool} (h : (b9 nb (c ⟨i0,h0⟩) (c ⟨i1,h1⟩) (c ⟨i2,h2⟩) (c ⟨i3,h3⟩) (c ⟨i4,h4⟩) (c ⟨i5,h5⟩) (c ⟨i6,h6⟩) (c ⟨i7,h7⟩) (c ⟨i8,h8⟩) (c ⟨k,hk⟩) && q) = false) (hm : m ≤ 12 := by decide) (a0 : hasEdge Pm i0 k = true := by decide) (a1 : hasEdge Pm i1 k = true := by decide) (a2 : hasEdge Pm i2 k = true := by decide) (a3 : hasEdge Pm i3 k = true := by decide) (a4 : hasEdge Pm i4 k = true := by decide) (a5 : hasEdge Pm i5 k = true := by decide) (a6 : hasEdge Pm i6 k = true := by decide) (a7 : hasEdge Pm i7 k = true := by decide) (a8 : hasEdge Pm i8 k = true := by decide) : q = false := andR h (by simp [b9,hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i0,h0⟩ ⟨k,hk⟩).mp a0),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i1,h1⟩ ⟨k,hk⟩).mp a1),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i2,h2⟩ ⟨k,hk⟩).mp a2),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i3,h3⟩ ⟨k,hk⟩).mp a3),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i4,h4⟩ ⟨k,hk⟩).mp a4),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i5,h5⟩ ⟨k,hk⟩).mp a5),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i6,h6⟩ ⟨k,hk⟩).mp a6),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i7,h7⟩ ⟨k,hk⟩).mp a7),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i8,h8⟩ ⟨k,hk⟩).mp a8)])
def b10 (nb : ℕ → ℕ → Bool) (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 v : ℕ) : Bool := !(nb u0 v)&&!(nb u1 v)&&!(nb u2 v)&&!(nb u3 v)&&!(nb u4 v)&&!(nb u5 v)&&!(nb u6 v)&&!(nb u7 v)&&!(nb u8 v)&&!(nb u9 v)
lemma B10 {nc m Pm : ℕ} {cap : ℕ → ℕ} {nb : ℕ → ℕ → Bool} {c : Fin m → ℕ} (hc : ValidCol nc cap nb m Pm c) (i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 k : ℕ) {h0 : i0 < m} {h1 : i1 < m} {h2 : i2 < m} {h3 : i3 < m} {h4 : i4 < m} {h5 : i5 < m} {h6 : i6 < m} {h7 : i7 < m} {h8 : i8 < m} {h9 : i9 < m} {hk : k < m} {q : Bool} (h : (b10 nb (c ⟨i0,h0⟩) (c ⟨i1,h1⟩) (c ⟨i2,h2⟩) (c ⟨i3,h3⟩) (c ⟨i4,h4⟩) (c ⟨i5,h5⟩) (c ⟨i6,h6⟩) (c ⟨i7,h7⟩) (c ⟨i8,h8⟩) (c ⟨i9,h9⟩) (c ⟨k,hk⟩) && q) = false) (hm : m ≤ 12 := by decide) (a0 : hasEdge Pm i0 k = true := by decide) (a1 : hasEdge Pm i1 k = true := by decide) (a2 : hasEdge Pm i2 k = true := by decide) (a3 : hasEdge Pm i3 k = true := by decide) (a4 : hasEdge Pm i4 k = true := by decide) (a5 : hasEdge Pm i5 k = true := by decide) (a6 : hasEdge Pm i6 k = true := by decide) (a7 : hasEdge Pm i7 k = true := by decide) (a8 : hasEdge Pm i8 k = true := by decide) (a9 : hasEdge Pm i9 k = true := by decide) : q = false := andR h (by simp [b10,hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i0,h0⟩ ⟨k,hk⟩).mp a0),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i1,h1⟩ ⟨k,hk⟩).mp a1),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i2,h2⟩ ⟨k,hk⟩).mp a2),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i3,h3⟩ ⟨k,hk⟩).mp a3),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i4,h4⟩ ⟨k,hk⟩).mp a4),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i5,h5⟩ ⟨k,hk⟩).mp a5),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i6,h6⟩ ⟨k,hk⟩).mp a6),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i7,h7⟩ ⟨k,hk⟩).mp a7),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i8,h8⟩ ⟨k,hk⟩).mp a8),hc.2.1 _ _ ((hasEdge_iff hm Pm ⟨i9,h9⟩ ⟨k,hk⟩).mp a9)])

/-- Lehmer-code (mixed-radix factorial) decoding of an injection `Fin m ↪ Fin n`! -/
def popAt : List ℕ → ℕ → ℕ × List ℕ
  | [], _ => (0, [])
  | x :: xs, 0 => (x, xs)
  | x :: xs, k + 1 => let p := popAt xs k; (p.1, x :: p.2)

private lemma popAt_spec {L : List ℕ} {idx : ℕ} (hidx : idx < L.length) :
    (popAt L idx).1 ∈ L ∧
    (popAt L idx).2.length = L.length - 1 ∧
    (∀ y ∈ (popAt L idx).2, y ∈ L) ∧
    (L.Nodup → (popAt L idx).1 ∉ (popAt L idx).2 ∧ (popAt L idx).2.Nodup) := by
  induction L generalizing idx with
  | nil => simp at hidx
  | cons x xs ih =>
    cases idx with
    | zero =>
      refine ⟨List.mem_cons_self, by simp [popAt], fun y hy => List.mem_cons_of_mem x hy, fun hnd => ?_⟩
      exact List.nodup_cons.mp hnd
    | succ k =>
      have hk : k < xs.length := Nat.lt_of_succ_lt_succ hidx
      obtain ⟨hm, hlen, hsub, hnd'⟩ := ih hk
      refine ⟨List.mem_cons_of_mem x hm, by simp [popAt, hlen]; omega, fun y hy => ?_, fun hnd => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (hsub y hy')
      · obtain ⟨hxnot, hxsnd⟩ := List.nodup_cons.mp hnd
        obtain ⟨hpnot, hpnd⟩ := hnd' hxsnd
        refine ⟨fun hm2 => ?_, List.nodup_cons.mpr ⟨fun hx2 => hxnot (hsub x hx2), hpnd⟩⟩
        rcases List.mem_cons.mp hm2 with heq | hm3
        · exact hxnot (heq ▸ hm)
        · exact hpnot hm3

def decodeInjAux : ℕ → ℕ → List ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | m + 1, len, pool, code =>
    let p := popAt pool (code % len)
    p.1 :: decodeInjAux m (len - 1) p.2 (code / len)

def decodeInj (n m code : ℕ) : List ℕ := decodeInjAux m n (List.range n) code

private lemma decodeInjAux_spec {n : ℕ} : ∀ (m len : ℕ) (pool : List ℕ) (code : ℕ),
    len = pool.length → m ≤ len → pool.Nodup → (∀ y ∈ pool, y < n) →
    let res := decodeInjAux m len pool code
    res.length = m ∧ res.Nodup ∧ (∀ y ∈ res, y < n) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _; simp [decodeInjAux]
  | succ m ih =>
    intro len pool code hlen hm hnd hlt
    have hpos : 0 < len := by omega
    have hmod : code % len < pool.length := by rw [← hlen]; exact Nat.mod_lt _ hpos
    obtain ⟨hmem, hplen, hpsub, hpnd⟩ := popAt_spec hmod
    obtain ⟨hnot, hnd2⟩ := hpnd hnd
    have hrec := ih (len - 1) (popAt pool (code % len)).2 (code / len) (by omega) (by omega) hnd2 (fun y hy => hlt y (hpsub y hy))
    have hsub_rec : ∀ (k l : ℕ) (pl : List ℕ) (cd : ℕ), l = pl.length → k ≤ l → ∀ y ∈ decodeInjAux k l pl cd, y ∈ pl := by
      intro k; induction k with
      | zero => intro _ _ _ _ _ _ hy; simp [decodeInjAux] at hy
      | succ k ihk =>
        intro l pl cd hl hk y hy
        have hm' : cd % l < pl.length := by rw [← hl]; exact Nat.mod_lt _ (by omega)
        obtain ⟨hm1, hl1, hs1, _⟩ := popAt_spec hm'
        rcases List.mem_cons.mp hy with rfl | hy2
        · exact hm1
        · exact hs1 y (ihk (l - 1) (popAt pl (cd % l)).2 (cd / l) (by omega) (by omega) y hy2)
    refine ⟨by simp [decodeInjAux, hrec.1], List.nodup_cons.mpr ⟨fun hm2 => hnot (hsub_rec m (len - 1) _ (code / len) (by omega) (by omega) _ hm2), hrec.2.1⟩, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy2
    · exact hlt _ hmem
    · exact hrec.2.2 y hy2

private lemma decodeInj_emb {n m : ℕ} (hm : m ≤ n) (code : ℕ) :
    (decodeInj n m code).length = m ∧
    ∃ g : Fin m ↪ Fin n, ∀ i : Fin m, (g i).val = (decodeInj n m code).getD i.val 0 := by
  have hsp := decodeInjAux_spec m n (List.range n) code (by simp) hm List.nodup_range (fun y hy => List.mem_range.mp hy)
  let L := decodeInj n m code
  have hlen : L.length = m := hsp.1
  have hlt : ∀ i : Fin m, L.getD i.val 0 < n := fun i => by
    have hi : i.val < L.length := hlen.symm ▸ i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    exact hsp.2.2 _ (List.getElem_mem hi)
  refine ⟨hlen, ⟨fun i => ⟨L.getD i.val 0, hlt i⟩, fun a b hab => ?_⟩, fun _ => rfl⟩
  have ha : a.val < L.length := hlen.symm ▸ a.isLt
  have hb : b.val < L.length := hlen.symm ▸ b.isLt
  have hv : L[a.val]'ha = L[b.val]'hb := by
    have h1 : L.getD a.val 0 = L.getD b.val 0 := congrArg Fin.val hab
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at h1
    exact h1
  exact Fin.ext ((List.Nodup.getElem_inj_iff hsp.2.1).mp hv)

def fallFact : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, m + 1 => n * fallFact (n - 1) m

def forallLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && forallLt k p

lemma forallLt_eq_true {n : ℕ} {p : ℕ → Bool} (h : forallLt n p = true) {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [forallLt, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

def checkW2 (nc : ℕ) (p : ℕ → ℕ) (n : ℕ → ℕ → Bool) (r : List ℕ) (u : ℕ → List ℕ) (w : ℕ → ℕ → List ℕ) (x : List (List ℕ)) : Bool :=
  allL (fun v0 => allL (fun v1 => forallLt nc (fun v2 =>
    if !(n v0 v2) && (!(v0.beq v2) || (1).blt (p v0)) && !(n v1 v2) && (!(v1.beq v2) || (1).blt (p v1)) then
      anyL (fun σ => (σ.getD v0 0).beq v0 && (σ.getD v1 0).beq v1 && memB (σ.getD v2 0) (w v0 v1)) x
    else true)) (u v0)) r

abbrev W2Spec (nc : ℕ) (p : ℕ → ℕ) (n : ℕ → ℕ → Bool) (r : List ℕ) (u : ℕ → List ℕ) (w : ℕ → ℕ → List ℕ) (x : List (List ℕ)) : Prop :=
  ∀ v0 v1 v2 : Fin nc, v0.val ∈ r → v1.val ∈ u v0.val →
    n v0.val v2.val = false → (v0.val ≠ v2.val ∨ 2 ≤ p v0.val) →
    n v1.val v2.val = false → (v1.val ≠ v2.val ∨ 2 ≤ p v1.val) →
    ∃ σ ∈ x, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 = v1.val ∧ σ.getD v2.val 0 ∈ w v0.val v1.val

lemma w2c_of_check {nc : ℕ} {p : ℕ → ℕ} {n : ℕ → ℕ → Bool} {r : List ℕ} {u : ℕ → List ℕ} {w : ℕ → ℕ → List ℕ} {x : List (List ℕ)}
    (h : checkW2 nc p n r u w x = true) : W2Spec nc p n r u w x := by
  intro v0 v1 v2 h0 h1 hn0 hc0 hn1 hc1
  have ht := forallLt_eq_true (allL_spec (allL_spec h h0) h1) v2.isLt
  have hcond : (!(n v0.val v2.val) && (!(v0.val.beq v2.val) || (1).blt (p v0.val)) &&
      !(n v1.val v2.val) && (!(v1.val.beq v2.val) || (1).blt (p v1.val))) = true := by
    simp only [hn0, hn1, Bool.not_false, Bool.true_and, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', nat_beq_false, Nat.blt_eq]
    exact ⟨hc0.imp id (by omega), hc1.imp id (by omega)⟩
  rw [if_pos hcond] at ht
  obtain ⟨σ, hσ, hs⟩ := anyL_spec ht
  simp only [Bool.and_eq_true, Nat.beq_eq] at hs
  exact ⟨σ, hσ, hs.1.1, hs.1.2, memB_spec hs.2⟩

def checkZ2 (nc : ℕ) (p : ℕ → ℕ) (n : ℕ → ℕ → Bool) (r : List ℕ) (u : ℕ → List ℕ) (z : ℕ → ℕ → List ℕ) (x : List (List ℕ)) : Bool :=
  allL (fun v0 => allL (fun v1 => forallLt nc (fun v2 =>
    if !(n v0 v2) && (!(v0.beq v2) || (1).blt (p v0)) then
      anyL (fun σ => (σ.getD v0 0).beq v0 && (σ.getD v1 0).beq v1 && memB (σ.getD v2 0) (z v0 v1)) x
    else true)) (u v0)) r

abbrev Z2Spec (nc : ℕ) (p : ℕ → ℕ) (n : ℕ → ℕ → Bool) (r : List ℕ) (u : ℕ → List ℕ) (z : ℕ → ℕ → List ℕ) (x : List (List ℕ)) : Prop :=
  ∀ v0 v1 v2 : Fin nc, v0.val ∈ r → v1.val ∈ u v0.val →
    n v0.val v2.val = false → (v0.val ≠ v2.val ∨ 2 ≤ p v0.val) →
    ∃ σ ∈ x, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 = v1.val ∧ σ.getD v2.val 0 ∈ z v0.val v1.val

lemma z2c_of_check {nc : ℕ} {p : ℕ → ℕ} {n : ℕ → ℕ → Bool} {r : List ℕ} {u : ℕ → List ℕ} {z : ℕ → ℕ → List ℕ} {x : List (List ℕ)}
    (h : checkZ2 nc p n r u z x = true) : Z2Spec nc p n r u z x := by
  intro v0 v1 v2 h0 h1 hn0 hc0
  have ht := forallLt_eq_true (allL_spec (allL_spec h h0) h1) v2.isLt
  have hcond : (!(n v0.val v2.val) && (!(v0.val.beq v2.val) || (1).blt (p v0.val))) = true := by
    simp only [hn0, Bool.not_false, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', nat_beq_false, Nat.blt_eq]
    exact hc0.imp id (by omega)
  rw [if_pos hcond] at ht
  obtain ⟨σ, hσ, hs⟩ := anyL_spec ht
  simp only [Bool.and_eq_true, Nat.beq_eq] at hs
  exact ⟨σ, hσ, hs.1.1, hs.1.2, memB_spec hs.2⟩

private lemma bitAt_tri_eq_hasEdge {mask u v : ℕ} (huv : u < v) :
    bitAt mask ((v * (v - 1)) / 2 + u) = hasEdge mask u v := by
  unfold hasEdge triBitFast
  rw [nat_beq_false.mpr (Nat.ne_of_lt huv), Bool.not_false, Bool.true_and, Nat.ble_eq.mpr (le_of_lt huv), if_pos rfl]

def checkBlueEmbedL (n m obsMask nodeMask : ℕ) (gL : List ℕ) : Bool :=
  m.ble n &&
  forallLt m (fun v =>
    let gv := gL.getD v 0; let vbase := (v * (v - 1)) / 2
    forallLt v (fun u =>
      if bitAt obsMask (vbase + u) then !(hasEdge nodeMask (gL.getD u 0) gv) else true))

def checkBlueEmbed (n m obsMask nodeMask gCode : ℕ) : Bool :=
  checkBlueEmbedL n m obsMask nodeMask (decodeInj n m gCode)

lemma checkBlueEmbed_spec {n m obsMask nodeMask gCode : ℕ} (hn : n ≤ 12) (hm : m ≤ 12)
    (h : checkBlueEmbed n m obsMask nodeMask gCode = true) :
    (decodeInj n m gCode).length = m ∧
    ∃ g : Fin m ↪ Fin n, (∀ i : Fin m, (g i).val = (decodeInj n m gCode).getD i.val 0) ∧
      (∀ u v : Fin m, (triGraph m obsMask).Adj u v → ¬ (triGraph n nodeMask).Adj (g u) (g v)) := by
  simp only [checkBlueEmbed, checkBlueEmbedL, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hlen, g, hgval⟩ := decodeInj_emb h.1 gCode
  refine ⟨hlen, g, hgval, fun u v huv hadj => ?_⟩
  have hstep : ∀ p q : Fin m, p.val < q.val → (triGraph m obsMask).Adj p q → (triGraph n nodeMask).Adj (g p) (g q) → False := by
    intro p q hpq hpqa hga
    have h1 := forallLt_eq_true (forallLt_eq_true h.2 q.isLt) hpq
    rw [bitAt_tri_eq_hasEdge hpq, (hasEdge_iff hm obsMask p q).mpr hpqa, if_pos rfl] at h1
    have he2 := (hasEdge_iff hn nodeMask (g p) (g q)).mpr hga
    rw [hgval p, hgval q] at he2; rw [he2] at h1; exact Bool.noConfusion h1
  rcases Nat.lt_or_gt_of_ne (fun he => huv.ne (Fin.ext he)) with hltuv | hltvu
  · exact hstep u v hltuv huv hadj
  · exact hstep v u hltvu huv.symm hadj.symm

private def checkPermAdds (n childMask parentMask gu gv pCode : ℕ) : Bool :=
  let pL := decodeInj n n pCode
  forallLt n (fun b =>
    let pb := pL.getD b 0; let bbase := (b * (b - 1)) / 2
    forallLt b (fun a =>
      if bitAt childMask (bbase + a) then
        let pa := pL.getD a 0
        hasEdge parentMask pa pb || (pa.beq gu && pb.beq gv) || (pa.beq gv && pb.beq gu)
      else true))

private lemma checkPermAdds_spec {n childMask parentMask gu gv pCode : ℕ} (hn : n ≤ 12)
    (h : checkPermAdds n childMask parentMask gu gv pCode = true)
    {R : SimpleGraph (Fin n)} (π : Fin n ↪ Fin n)
    (hpar : ∀ a b : Fin n, (triGraph n parentMask).Adj a b → R.Adj (π a) (π b))
    (hgu : gu < n) (hgv : gv < n) (hadd : R.Adj (π ⟨gu, hgu⟩) (π ⟨gv, hgv⟩)) :
    ∃ π' : Fin n ↪ Fin n, ∀ a b : Fin n, (triGraph n childMask).Adj a b → R.Adj (π' a) (π' b) := by
  obtain ⟨_, p, hpval⟩ := decodeInj_emb (le_refl n) pCode
  refine ⟨p.trans π, fun a b hab => ?_⟩
  have hstep : ∀ x y : Fin n, x.val < y.val → (triGraph n childMask).Adj x y → R.Adj (π (p x)) (π (p y)) := by
    intro x y hxy hxy_adj
    have h1 := forallLt_eq_true (forallLt_eq_true h y.isLt) hxy
    dsimp only at h1
    rw [bitAt_tri_eq_hasEdge hxy, (hasEdge_iff hn childMask x y).mpr hxy_adj, if_pos rfl] at h1
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h1
    rcases h1 with (hpar_e | ⟨hpx, hpy⟩) | ⟨hpx, hpy⟩
    · rw [← hpval x, ← hpval y] at hpar_e
      exact hpar (p x) (p y) ((hasEdge_iff hn parentMask (p x) (p y)).mp hpar_e)
    · rw [show p x = ⟨gu, hgu⟩ from Fin.ext (by rw [hpval x]; exact hpx),
          show p y = ⟨gv, hgv⟩ from Fin.ext (by rw [hpval y]; exact hpy)]; exact hadd
    · rw [show p x = ⟨gv, hgv⟩ from Fin.ext (by rw [hpval x]; exact hpx),
          show p y = ⟨gu, hgu⟩ from Fin.ext (by rw [hpval y]; exact hpy)]; exact hadd.symm
  rcases Nat.lt_or_gt_of_ne (fun he => hab.ne (Fin.ext he)) with hltab | hltba
  · exact hstep a b hltab hab
  · exact (hstep b a hltba hab.symm).symm

def checkTransV (n nnodes stride nodeMask : ℕ) (nodeMasks : ℕ → ℕ)
    (id obsMask u gu : ℕ) (gL : List ℕ) : ℕ → ℕ → Option ℕ
  | 0, tp => some tp
  | v + 1, tp =>
    match checkTransV n nnodes stride nodeMask nodeMasks id obsMask u gu gL v tp with
    | none => none
    | some tp' =>
      if u.blt v && bitAt obsMask ((v * (v - 1)) / 2 + u) then
        let entry := tp' % stride; let cid := entry % 1024; let pCode := entry / 1024
        if id.blt cid && cid.blt nnodes &&
            checkPermAdds n (nodeMasks cid) nodeMask gu (gL.getD v 0) pCode then
          some (tp' / stride)
        else none
      else some tp'

def checkTransU (n m nnodes stride nodeMask : ℕ) (nodeMasks : ℕ → ℕ)
    (id obsMask : ℕ) (gL : List ℕ) : ℕ → ℕ → Option ℕ
  | 0, tp => some tp
  | u + 1, tp =>
    match checkTransU n m nnodes stride nodeMask nodeMasks id obsMask gL u tp with
    | none => none
    | some tp' => checkTransV n nnodes stride nodeMask nodeMasks id obsMask u (gL.getD u 0) gL m tp'

private lemma checkTransV_spec {n m nnodes stride nodeMask : ℕ} {nodeMasks : ℕ → ℕ}
    {id obsMask : ℕ} {gL : List ℕ} (hn : n ≤ 12) (hm : m ≤ 12)
    {u v : Fin m} (huv : u.val < v.val) (hglt : ∀ i : Fin m, gL.getD i.val 0 < n)
    (hR : (triGraph m obsMask).Adj u v)
    {R : SimpleGraph (Fin n)} (π : Fin n ↪ Fin n)
    (hpar : ∀ a b : Fin n, (triGraph n nodeMask).Adj a b → R.Adj (π a) (π b))
    (hadd : R.Adj (π ⟨gL.getD u.val 0, hglt u⟩) (π ⟨gL.getD v.val 0, hglt v⟩))
    (k tp : ℕ) (hvk : v.val < k)
    (hres : (checkTransV n nnodes stride nodeMask nodeMasks id obsMask u.val (gL.getD u.val 0) gL k tp).isSome = true) :
    ∃ cid : ℕ, id < cid ∧ cid < nnodes ∧ ∃ π' : Fin n ↪ Fin n,
      ∀ a b : Fin n, (triGraph n (nodeMasks cid)).Adj a b → R.Adj (π' a) (π' b) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [checkTransV] at hres
    cases hrec : checkTransV n nnodes stride nodeMask nodeMasks id obsMask u.val (gL.getD u.val 0) gL k tp with
    | none => rw [hrec] at hres; exact Bool.noConfusion hres
    | some tp' =>
      rw [hrec] at hres; dsimp only at hres
      rcases Nat.lt_succ_iff_lt_or_eq.mp hvk with hlt | heq
      · exact ih hlt (by rw [hrec]; rfl)
      · subst heq
        have hcond : (u.val.blt v.val && bitAt obsMask ((v.val * (v.val - 1)) / 2 + u.val)) = true := by
          rw [Nat.blt_eq.mpr huv, bitAt_tri_eq_hasEdge huv, (hasEdge_iff hm obsMask u v).mpr hR]; rfl
        rw [if_pos hcond] at hres
        split at hres
        · rename_i hchk; simp only [Bool.and_eq_true, Nat.blt_eq] at hchk
          obtain ⟨π', hπ'⟩ := checkPermAdds_spec hn hchk.2 π hpar (hglt u) (hglt v) hadd
          exact ⟨(tp' % stride) % 1024, hchk.1.1, hchk.1.2, π', hπ'⟩
        · exact Bool.noConfusion hres

lemma checkTransU_spec {n m nnodes stride nodeMask : ℕ} {nodeMasks : ℕ → ℕ}
    {id obsMask : ℕ} {gL : List ℕ} (hn : n ≤ 12) (hm : m ≤ 12)
    {u v : Fin m} (huv : u.val < v.val) (hglt : ∀ i : Fin m, gL.getD i.val 0 < n)
    (hR : (triGraph m obsMask).Adj u v)
    {R : SimpleGraph (Fin n)} (π : Fin n ↪ Fin n)
    (hpar : ∀ a b : Fin n, (triGraph n nodeMask).Adj a b → R.Adj (π a) (π b))
    (hadd : R.Adj (π ⟨gL.getD u.val 0, hglt u⟩) (π ⟨gL.getD v.val 0, hglt v⟩))
    (k tp : ℕ) (huk : u.val < k)
    (hres : (checkTransU n m nnodes stride nodeMask nodeMasks id obsMask gL k tp).isSome = true) :
    ∃ cid : ℕ, id < cid ∧ cid < nnodes ∧ ∃ π' : Fin n ↪ Fin n,
      ∀ a b : Fin n, (triGraph n (nodeMasks cid)).Adj a b → R.Adj (π' a) (π' b) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [checkTransU] at hres
    cases hrec : checkTransU n m nnodes stride nodeMask nodeMasks id obsMask gL k tp with
    | none => rw [hrec] at hres; exact Bool.noConfusion hres
    | some tp' =>
      rw [hrec] at hres; dsimp only at hres
      rcases Nat.lt_succ_iff_lt_or_eq.mp huk with hlt | heq
      · exact ih hlt (by rw [hrec]; rfl)
      · subst heq
        exact checkTransV_spec hn hm huv hglt hR π hpar hadd m tp' v.isLt hres

private def countPairs (n mask : ℕ) : ℕ :=
  let rec goU : ℕ → ℕ
    | 0 => 0
    | u' + 1 =>
      let rec goV : ℕ → ℕ
        | 0 => 0
        | v' + 1 => (if hasEdge mask v' u' then 1 else 0) + goV v'
      goV u' + goU u'
  goU n

private lemma countPairs_eq_ncard {n : ℕ} (hn : n ≤ 12) (mask : ℕ) :
    countPairs n mask = (triGraph n mask).edgeSet.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card']; change countPairs n mask = (triGraph n mask).edgeFinset.card
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1.val < p.2.val ∧ (triGraph n mask).Adj p.1 p.2)
  have hbij : P.card = (triGraph n mask).edgeFinset.card := by
    apply Finset.card_bij (fun p _ => s(p.1, p.2))
    · intro p hp; exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2.1; have h2 := (Finset.mem_filter.mp hp₂).2.1
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · exfalso; rw [ha, hb] at h1; omega
    · intro e he; rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he
        rcases Nat.lt_or_gt_of_ne (fun h => he.ne (Fin.ext h)) with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, he⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, he.symm⟩, Sym2.eq_swap⟩
  rw [← hbij]
  have hgo : ∀ k (hk : k ≤ n), countPairs.goU mask k =
      (Finset.univ.filter (fun p : Fin n × Fin n => p.2.val < k ∧ p.1.val < p.2.val ∧ (triGraph n mask).Adj p.1 p.2)).card := by
    intro k; induction k with
    | zero => intro _; simp [countPairs.goU]
    | succ k ih =>
      intro hk; rw [countPairs.goU, ih (by omega)]
      have hgoV : ∀ r (hr : r ≤ k), countPairs.goU.goV mask k r =
          (Finset.univ.filter (fun p : Fin n × Fin n => p.2.val = k ∧ p.1.val < r ∧ (triGraph n mask).Adj p.1 p.2)).card := by
        intro r; induction r with
        | zero => intro _; simp [countPairs.goU.goV]
        | succ r ihr =>
          intro hr; rw [countPairs.goU.goV, ihr (by omega)]
          let pt : Fin n × Fin n := (⟨r, by omega⟩, ⟨k, by omega⟩)
          have hsplit : Finset.univ.filter (fun p : Fin n × Fin n => p.2.val = k ∧ p.1.val < r + 1 ∧ (triGraph n mask).Adj p.1 p.2) =
              (if (triGraph n mask).Adj pt.1 pt.2 then {pt} else ∅) ∪
              Finset.univ.filter (fun p : Fin n × Fin n => p.2.val = k ∧ p.1.val < r ∧ (triGraph n mask).Adj p.1 p.2) := by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            constructor
            · rintro ⟨hp2, hp1, hadj⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hp1 with hlt | heq
              · exact Or.inr ⟨hp2, hlt, hadj⟩
              · left; have hpeq : p = pt := Prod.ext (Fin.ext heq) (Fin.ext hp2); subst hpeq; simp [hadj]
            · rintro (hl | ⟨hp2, hp1, hadj⟩)
              · split_ifs at hl with ha
                · rw [Finset.mem_singleton.mp hl]; exact ⟨rfl, Nat.lt_succ_self _, ha⟩
                · simp at hl
              · exact ⟨hp2, Nat.lt_succ_of_lt hp1, hadj⟩
          rw [hsplit]
          by_cases hadj : (triGraph n mask).Adj pt.1 pt.2
          · rw [if_pos ((hasEdge_iff hn mask pt.1 pt.2).mpr hadj), if_pos hadj,
              Finset.singleton_union, Finset.card_insert_of_notMem (by simp [pt])]; omega
          · have he : hasEdge mask r k = false := by
              cases h : hasEdge mask r k with
              | false => rfl
              | true => exact False.elim (hadj ((hasEdge_iff hn mask pt.1 pt.2).mp h))
            rw [if_neg (by rw [he]; exact Bool.false_ne_true), if_neg hadj, Finset.empty_union, zero_add]
      rw [hgoV k (le_refl k)]
      have hdisj : Disjoint
          (Finset.univ.filter (fun p : Fin n × Fin n => p.2.val = k ∧ p.1.val < k ∧ (triGraph n mask).Adj p.1 p.2))
          (Finset.univ.filter (fun p : Fin n × Fin n => p.2.val < k ∧ p.1.val < p.2.val ∧ (triGraph n mask).Adj p.1 p.2)) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have h1 := (Finset.mem_filter.mp hp1).2.1; have h2 := (Finset.mem_filter.mp hp2).2.1; omega
      rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.elim (fun ⟨rfl, h1, ha⟩ => ⟨Nat.lt_succ_self _, h1, ha⟩) (fun ⟨h2, h1, ha⟩ => ⟨Nat.lt_succ_of_lt h2, h1, ha⟩),
        fun ⟨h2, h1, ha⟩ => (Nat.lt_succ_iff_lt_or_eq.mp h2).elim (fun hlt => Or.inr ⟨hlt, h1, ha⟩) (fun heq => Or.inl ⟨heq, heq ▸ h1, ha⟩)⟩
  rw [countPairs, hgo n (le_refl n)]; congr 1; ext p; simp [P]

private def findIdxAux : ℕ → ℕ → List ℕ → Option ℕ
  | _, _, [] => none
  | i, x, y :: ys => if y.beq x then some i else findIdxAux (i + 1) x ys

private lemma findIdxAux_none {x : ℕ} : ∀ (i : ℕ) (L : List ℕ), findIdxAux i x L = none → x ∉ L := by
  intro i L; induction L generalizing i with
  | nil => intro _ hm; cases hm
  | cons y ys ih =>
    simp only [findIdxAux]; split
    · intro h; cases h
    · intro h hm; rename_i hne
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact hne (Nat.beq_refl _)
      · exact ih (i + 1) h hm'

private lemma findIdxAux_some {x : ℕ} : ∀ (i k : ℕ) (L : List ℕ), findIdxAux i x L = some k →
    i ≤ k ∧ k - i < L.length ∧ L.getD (k - i) 0 = x := by
  intro i k L; induction L generalizing i with
  | nil => intro h; cases h
  | cons y ys ih =>
    simp only [findIdxAux]; split
    · intro h; rename_i heq; injection h with hk; subst hk
      exact ⟨le_refl _, by simp, by simpa using Nat.beq_eq.mp heq⟩
    · intro h; obtain ⟨h1, h2, h3⟩ := ih (i + 1) h
      have hpos : k - i = (k - (i + 1)) + 1 := by omega
      exact ⟨by omega, by simp; omega, by rw [hpos]; exact h3⟩

private def avoidsFast (obsMask : ℕ) (gL : List ℕ) (x y : ℕ) : Bool :=
  match findIdxAux 0 x gL with
  | none => true
  | some px =>
    match findIdxAux 0 y gL with
    | none => true
    | some py => !(hasEdge obsMask px py)

private lemma avoidsFast_spec {n m obsMask : ℕ} (hm : m ≤ 12) {gL : List ℕ} (hlen : gL.length = m)
    {g : Fin m ↪ Fin n} (hgval : ∀ i : Fin m, (g i).val = gL.getD i.val 0)
    {x y : Fin n} (hav : avoidsFast obsMask gL x.val y.val = true)
    {p q : Fin m} (hpq : (triGraph m obsMask).Adj p q) : s(g p, g q) ≠ s(x, y) := by
  intro hseq
  have hmem : ∀ z : Fin n, (∃ i : Fin m, g i = z) → z.val ∈ gL := by
    rintro z ⟨i, rfl⟩
    have hi : i.val < gL.length := hlen.symm ▸ i.isLt
    rw [hgval i, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hx_mem : x.val ∈ gL := by
    rcases Sym2.eq_iff.mp hseq with ⟨hp, _⟩ | ⟨_, hq⟩
    · exact hmem x ⟨p, hp⟩
    · exact hmem x ⟨q, hq⟩
  have hy_mem : y.val ∈ gL := by
    rcases Sym2.eq_iff.mp hseq with ⟨_, hq⟩ | ⟨hp, _⟩
    · exact hmem y ⟨q, hq⟩
    · exact hmem y ⟨p, hp⟩
  unfold avoidsFast at hav
  cases hfx : findIdxAux 0 x.val gL with
  | none => exact findIdxAux_none 0 gL hfx hx_mem
  | some px =>
    rw [hfx] at hav
    cases hfy : findIdxAux 0 y.val gL with
    | none => exact findIdxAux_none 0 gL hfy hy_mem
    | some py =>
      rw [hfy] at hav
      obtain ⟨_, hpx_lt, hpx_val⟩ := findIdxAux_some 0 px gL hfx
      obtain ⟨_, hpy_lt, hpy_val⟩ := findIdxAux_some 0 py gL hfy
      have hpxm : px < m := by omega
      have hpym : py < m := by omega
      have hgx : g ⟨px, hpxm⟩ = x := Fin.ext (by rw [hgval ⟨px, hpxm⟩]; simpa using hpx_val)
      have hgy : g ⟨py, hpym⟩ = y := Fin.ext (by rw [hgval ⟨py, hpym⟩]; simpa using hpy_val)
      have hadj : (triGraph m obsMask).Adj ⟨px, hpxm⟩ ⟨py, hpym⟩ := by
        rcases Sym2.eq_iff.mp hseq with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · have ep : p = ⟨px, hpxm⟩ := g.injective (hp.trans hgx.symm)
          have eq : q = ⟨py, hpym⟩ := g.injective (hq.trans hgy.symm)
          rwa [← ep, ← eq]
        · have ep : p = ⟨py, hpym⟩ := g.injective (hp.trans hgy.symm)
          have eq : q = ⟨px, hpxm⟩ := g.injective (hq.trans hgx.symm)
          exact (ep ▸ eq ▸ hpq).symm
      dsimp only at hav
      rw [(hasEdge_iff hm obsMask ⟨px, hpxm⟩ ⟨py, hpym⟩).mpr hadj] at hav
      exact Bool.noConfusion hav

private def nonEdgesU (mask u : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, acc => acc
  | v + 1, acc => nonEdgesU mask u v (if hasEdge mask v u then acc else (v, u) :: acc)

private def allNonEdges (mask : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | u + 1 => nonEdgesU mask u u (allNonEdges mask u)

private lemma mem_nonEdgesU {mask u : ℕ} : ∀ k acc x y,
    (x, y) ∈ nonEdgesU mask u k acc ↔ (x, y) ∈ acc ∨ (y = u ∧ x < k ∧ hasEdge mask x u = false) := by
  intro k; induction k with
  | zero => intro acc x y; simp [nonEdgesU]
  | succ k ih =>
    intro acc x y; rw [nonEdgesU, ih]
    by_cases he : hasEdge mask k u = true
    · rw [if_pos he]; constructor
      · rintro (h | ⟨rfl, hlt, hf⟩)
        · exact Or.inl h
        · exact Or.inr ⟨rfl, Nat.lt_succ_of_lt hlt, hf⟩
      · rintro (h | ⟨rfl, hlt, hf⟩)
        · exact Or.inl h
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
          · exact Or.inr ⟨rfl, h1, hf⟩
          · rw [he] at hf; exact Bool.noConfusion hf
    · have hef : hasEdge mask k u = false := by cases h : hasEdge mask k u; rfl; exact False.elim (he h)
      rw [if_neg he]; simp only [List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ((⟨rfl, rfl⟩ | h) | ⟨rfl, hlt, hf⟩)
        · exact Or.inr ⟨rfl, Nat.lt_succ_self _, hef⟩
        · exact Or.inl h
        · exact Or.inr ⟨rfl, Nat.lt_succ_of_lt hlt, hf⟩
      · rintro (h | ⟨rfl, hlt, hf⟩)
        · exact Or.inl (Or.inr h)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
          · exact Or.inr ⟨rfl, h1, hf⟩
          · exact Or.inl (Or.inl ⟨rfl, rfl⟩)

private lemma mem_allNonEdges {mask : ℕ} : ∀ n x y,
    x < y → y < n → hasEdge mask x y = false → (x, y) ∈ allNonEdges mask n := by
  intro n; induction n with
  | zero => intro _ _ _ hy _; omega
  | succ n ih =>
    intro x y hxy hy hf; rw [allNonEdges, mem_nonEdgesU]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | rfl
    · exact Or.inl (ih x y hxy hlt hf)
    · exact Or.inr ⟨rfl, hxy, hf⟩

private def filterUncov (obsMask : ℕ) (gL : List ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | p :: ps => if avoidsFast obsMask gL p.1 p.2 then filterUncov obsMask gL ps else p :: filterUncov obsMask gL ps

private lemma mem_filterUncov {obsMask : ℕ} {gL : List ℕ} {p : ℕ × ℕ} {L : List (ℕ × ℕ)}
    (hp : p ∈ L) (hnot : avoidsFast obsMask gL p.1 p.2 = false) : p ∈ filterUncov obsMask gL L := by
  induction L with
  | nil => cases hp
  | cons q qs ih =>
    simp only [filterUncov]
    rcases List.mem_cons.mp hp with rfl | hq
    · rw [hnot]; exact List.mem_cons_self
    · split
      · exact ih hq
      · exact List.mem_cons_of_mem _ (ih hq)

private def checkS1Loop (n nodeMask : ℕ) (obsM obsMask : ℕ → ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, uncov => uncov.isEmpty
  | cnt + 1, ep, uncov =>
    let oj := ep % 64; let rest := ep / 64; let m := obsM oj; let step := fallFact n m
    let gL := decodeInj n m (rest % step)
    checkBlueEmbedL n m (obsMask oj) nodeMask gL &&
    checkS1Loop n nodeMask obsM obsMask cnt (rest / step) (filterUncov (obsMask oj) gL uncov)

def checkSlack1 (n targetRed nodeMask cnt ep : ℕ) (obsM obsMask : ℕ → ℕ) : Bool :=
  (countPairs n nodeMask).beq (targetRed - 1) &&
  checkS1Loop n nodeMask obsM obsMask cnt ep (allNonEdges nodeMask n)

lemma slack1_blocked {n targetRed nodeMask cnt ep : ℕ}
    {obsM obsMask : ℕ → ℕ} (hn : n ≤ 12) (hm : ∀ oj, obsM oj ≤ 12)
    (htr : 1 ≤ targetRed ∧ targetRed ≤ n.choose 2)
    (hchk : checkSlack1 n targetRed nodeMask cnt ep obsM obsMask = true)
    {R : SimpleGraph (Fin n)} (hRcard : R.edgeSet.ncard ≤ targetRed)
    (hobs : ∀ oj (g : Fin (obsM oj) ↪ Fin n),
      ∃ u v : Fin (obsM oj), (triGraph (obsM oj) (obsMask oj)).Adj u v ∧ R.Adj (g u) (g v))
    (π : Fin n ↪ Fin n)
    (hsub : ∀ a b : Fin n, (triGraph n nodeMask).Adj a b → R.Adj (π a) (π b)) : False := by
  classical
  simp only [checkSlack1, Bool.and_eq_true, Nat.beq_eq] at hchk
  rcases hchk with ⟨hcnt, hloop⟩
  have hget : ∀ c epack uncov, checkS1Loop n nodeMask obsM obsMask c epack uncov = true →
      ∀ x y : Fin n, (x.val, y.val) ∈ uncov →
      ∃ a b : Fin n, ¬ (triGraph n nodeMask).Adj a b ∧ R.Adj (π a) (π b) ∧ s(a, b) ≠ s(x, y) := by
    intro c; induction c with
    | zero =>
      intro _ uncov hl x y hmem; simp only [checkS1Loop] at hl
      cases uncov with
      | nil => cases hmem
      | cons _ _ => exact Bool.noConfusion hl
    | succ c ih =>
      intro epack uncov hl x y hmem
      simp only [checkS1Loop, Bool.and_eq_true] at hl
      let oj := epack % 64; let rest := epack / 64; let m := obsM oj; let gCode := rest % fallFact n m
      cases hav : avoidsFast (obsMask oj) (decodeInj n m gCode) x.val y.val with
      | true =>
        obtain ⟨hlen, g, hgval, hgblue⟩ := checkBlueEmbed_spec hn (hm oj) hl.1
        obtain ⟨u, v, huv, hRuv⟩ := hobs oj (g.trans π)
        exact ⟨g u, g v, hgblue u v huv, hRuv, avoidsFast_spec (hm oj) hlen hgval hav huv⟩
      | false =>
        exact ih (rest / fallFact n m) (filterUncov (obsMask oj) (decodeInj n m gCode) uncov) hl.2 x y
          (mem_filterUncov hmem hav)
  let imgE : Finset (Sym2 (Fin n)) := (triGraph n nodeMask).edgeFinset.image (Sym2.map π)
  have himg_sub : imgE ⊆ R.edgeFinset := by
    intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    rw [SimpleGraph.mem_edgeFinset] at he' ⊢; induction e' using Sym2.ind with | _ a b => exact hsub a b he'
  have himg_card : imgE.card = targetRed - 1 := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective π.injective)]
    have hnc := countPairs_eq_ncard hn nodeMask; rw [Set.ncard_eq_toFinset_card'] at hnc
    change (triGraph n nodeMask).edgeFinset.card = targetRed - 1
    change countPairs n nodeMask = (triGraph n nodeMask).edgeFinset.card at hnc; omega
  have hRfin : R.edgeFinset.card ≤ targetRed := by rwa [Set.ncard_eq_toFinset_card'] at hRcard
  have h_exists_nonedge : ∃ x y : Fin n, x.val < y.val ∧ ¬ (triGraph n nodeMask).Adj x y := by
    by_contra hall; push Not at hall
    have hfull : (triGraph n nodeMask).edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
      ext e; simp only [SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
        exact ⟨fun h => h.ne, fun hne => (Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))).elim
          (fun hlt => hall a b hlt) (fun hgt => (hall b a hgt).symm)⟩
    have hcard_eq : (triGraph n nodeMask).edgeFinset.card = n.choose 2 := by
      rw [hfull, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have hnc := countPairs_eq_ncard hn nodeMask; rw [Set.ncard_eq_toFinset_card'] at hnc
    change countPairs n nodeMask = (triGraph n nodeMask).edgeFinset.card at hnc; omega
  have hmem_non : ∀ x y : Fin n, x.val < y.val → ¬ (triGraph n nodeMask).Adj x y → (x.val, y.val) ∈ allNonEdges nodeMask n := by
    intro x y hxy hnot
    have he : hasEdge nodeMask x.val y.val = false := by
      cases h : hasEdge nodeMask x.val y.val with
      | false => rfl | true => exact False.elim (hnot ((hasEdge_iff hn nodeMask x y).mp h))
    exact mem_allNonEdges n x.val y.val hxy y.isLt he
  rcases h_exists_nonedge with ⟨x0, y0, hxy0, hnot0⟩
  obtain ⟨a1, b1, hnot1, hR1, _⟩ := hget cnt ep (allNonEdges nodeMask n) hloop x0 y0 (hmem_non x0 y0 hxy0 hnot0)
  have hne1 : a1 ≠ b1 := fun h => by subst h; exact R.loopless.irrefl _ hR1
  have hex1 : ∃ u1 v1 : Fin n, u1.val < v1.val ∧ ¬ (triGraph n nodeMask).Adj u1 v1 ∧ R.Adj (π u1) (π v1) :=
    (Nat.lt_or_gt_of_ne (fun h => hne1 (Fin.ext h))).elim
      (fun hlt => ⟨a1, b1, hlt, hnot1, hR1⟩) (fun hgt => ⟨b1, a1, hgt, fun h => hnot1 h.symm, hR1.symm⟩)
  rcases hex1 with ⟨u1, v1, huv1, hnotu1, hRu1⟩
  obtain ⟨a2, b2, hnot2, hR2, hdiff⟩ := hget cnt ep (allNonEdges nodeMask n) hloop u1 v1 (hmem_non u1 v1 huv1 hnotu1)
  let e1 : Sym2 (Fin n) := s(π u1, π v1); let e2 : Sym2 (Fin n) := s(π a2, π b2)
  have he1_not : e1 ∉ imgE := by
    intro hm; rcases Finset.mem_image.mp hm with ⟨e', he', heq⟩
    have heq' : s(u1, v1) = e' := Sym2.map.injective π.injective heq.symm
    rw [← heq', SimpleGraph.mem_edgeFinset] at he'; exact hnotu1 he'
  have he2_not : e2 ∉ imgE := by
    intro hm; rcases Finset.mem_image.mp hm with ⟨e', he', heq⟩
    have heq' : s(a2, b2) = e' := Sym2.map.injective π.injective heq.symm
    rw [← heq', SimpleGraph.mem_edgeFinset] at he'; exact hnot2 he'
  have he12_ne : e2 ≠ e1 := fun heq => hdiff (Sym2.map.injective π.injective heq)
  have hsub2 : insert e2 (insert e1 imgE) ⊆ R.edgeFinset := by
    intro e he; rcases Finset.mem_insert.mp he with rfl | he'
    · exact SimpleGraph.mem_edgeFinset.mpr hR2
    · rcases Finset.mem_insert.mp he' with rfl | he''
      · exact SimpleGraph.mem_edgeFinset.mpr hRu1
      · exact himg_sub he''
  have hcard2 := Finset.card_le_card hsub2
  rw [Finset.card_insert_of_notMem (by simp [he12_ne, he2_not]),
    Finset.card_insert_of_notMem he1_not, himg_card] at hcard2; omega

def checkListFrom {α : Type} (p : ℕ → α → Bool) : ℕ → List α → Bool
  | _, [] => true
  | i, x :: xs => p i x && checkListFrom p (i + 1) xs

lemma checkListFrom_spec {α : Type} {p : ℕ → α → Bool} {L : List α} {base : ℕ}
    (h : checkListFrom p base L = true) {k : ℕ} (hk : k < L.length) :
    p (base + k) (L[k]'hk) = true := by
  induction L generalizing base k with
  | nil => simp at hk
  | cons x xs ih =>
    simp only [checkListFrom, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have hrec := ih h.2 (base := base + 1) (Nat.lt_of_succ_lt_succ hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hrec

lemma checkChunk_spec {p : ℕ → ℕ → Bool} {L : List ℕ} {base : ℕ}
    (h : checkListFrom p base L = true) {id : ℕ} (hlo : base ≤ id) (hhi : id < base + L.length) :
    ∃ rec : ℕ, p id rec = true := by
  have hk : id - base < L.length := by omega
  have h1 := checkListFrom_spec h hk
  rw [show base + (id - base) = id by omega] at h1
  exact ⟨L[id - base]'hk, h1⟩

def classNext (c : Fin 5) : Fin 5 := c + 1
def classAdj (c d : Fin 5) : Prop := classNext c = d ∨ classNext d = c
instance (c d : Fin 5) : Decidable (classAdj c d) := inferInstanceAs (Decidable (_ ∨ _))
def seedSizes (a b c d e : ℕ) : Fin 5 → ℕ := ![a, b, c, d, e]
abbrev Slots (k : Fin 5 → ℕ) := (i : Fin 5) × Fin (k i)
abbrev EdgeSlots (k : Fin 5 → ℕ) := (i : Fin 5) × Fin (k i) × Fin (k (classNext i))

lemma slot_edge_bound {n : ℕ} {R : SimpleGraph (Fin n)} (k : Fin 5 → ℕ) (u : Slots k ↪ Fin n)
    (adj : ∀ x y : Slots k, classAdj x.1 y.1 → R.Adj (u x) (u y)) : ∑ i, k i * k (classNext i) ≤ R.edgeSet.ncard := by
  classical
  let g : EdgeSlots k → R.edgeSet := fun ⟨i, a, b⟩ => ⟨s(u ⟨i, a⟩, u ⟨classNext i, b⟩), adj _ _ (Or.inl rfl)⟩
  have inj : Function.Injective g := by
    rintro ⟨i, a, b⟩ ⟨j, c, d⟩ he
    replace he := congrArg Subtype.val he
    change s(u ⟨i, a⟩, u ⟨classNext i, b⟩) = s(u ⟨j, c⟩, u ⟨classNext j, d⟩) at he
    rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ea := u.injective ha; have eb := u.injective hb
      have ij : i = j := congrArg Sigma.fst ea; subst j
      simp only [Slots, Sigma.mk.inj_iff, heq_eq_eq, true_and] at ea eb; subst c; subst d; rfl
    · have h₁ : i = classNext j := congrArg Sigma.fst (u.injective ha)
      have h₂ : classNext i = j := congrArg Sigma.fst (u.injective hb)
      have cyc : ∀ z : Fin 5, classNext (classNext z) ≠ z := by decide
      exact False.elim (cyc i (h₂ ▸ h₁.symm))
  have bound := Fintype.card_le_of_injective _ inj
  rw [Set.fintypeCard_eq_ncard] at bound
  simpa [EdgeSlots, Fintype.card_sigma, Fintype.card_prod] using bound

end R2H4Core

namespace R2H4N11
open SimpleGraph Finset R2H4Core
private def m1 : ℕ := 0x1300c9300ca601898064c034c02980260130130260984c4c9a512
private def q1 (i : ℕ) : ℕ := i
private def p1 (_ : ℕ) : ℕ := 1
private def n1 (i j : ℕ) : Bool := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then (j==2||j==5||j==6||j==15||j==16||j==19) else (j==3||j==6||j==7||j==16||j==17||j==20)) else (j==0||j==4||j==7||j==8||j==17||j==18)) else (if i.ble 4 then (if i.ble 3 then (j==1||j==5||j==8||j==9||j==18||j==19) else (j==2||j==6||j==9||j==10||j==19||j==20)) else (j==0||j==3||j==7||j==10||j==11||j==20))) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then (j==0||j==1||j==4||j==8||j==11||j==12) else (j==1||j==2||j==5||j==9||j==12||j==13)) else (j==2||j==3||j==6||j==10||j==13||j==14)) else (if i.ble 9 then (j==3||j==4||j==7||j==11||j==14||j==15) else (j==4||j==5||j==8||j==12||j==15||j==16)))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then (j==5||j==6||j==9||j==13||j==16||j==17) else (j==6||j==7||j==10||j==14||j==17||j==18)) else (j==7||j==8||j==11||j==15||j==18||j==19)) else (if i.ble 14 then (j==8||j==9||j==12||j==16||j==19||j==20) else (j==0||j==9||j==10||j==13||j==17||j==20))) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then (j==0||j==1||j==10||j==11||j==14||j==18) else (j==1||j==2||j==11||j==12||j==15||j==19)) else (j==2||j==3||j==12||j==13||j==16||j==20)) else (if i.ble 19 then (j==0||j==3||j==4||j==13||j==14||j==17) else (j==1||j==4||j==5||j==14||j==15||j==18)))))
private def l1 (i : ℕ) : List ℕ := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then [1,3,4,7,8,9,10,11,12,13,14,17,18,20] else [0,2,4,5,8,9,10,11,12,13,14,15,18,19]) else [1,3,5,6,9,10,11,12,13,14,15,16,19,20]) else (if i.ble 4 then (if i.ble 3 then [0,2,4,6,7,10,11,12,13,14,15,16,17,20] else [0,1,3,5,7,8,11,12,13,14,15,16,17,18]) else [1,2,4,6,8,9,12,13,14,15,16,17,18,19])) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then [2,3,5,7,9,10,13,14,15,16,17,18,19,20] else [0,3,4,6,8,10,11,14,15,16,17,18,19,20]) else [0,1,4,5,7,9,11,12,15,16,17,18,19,20]) else (if i.ble 9 then [0,1,2,5,6,8,10,12,13,16,17,18,19,20] else [0,1,2,3,6,7,9,11,13,14,17,18,19,20]))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then [0,1,2,3,4,7,8,10,12,14,15,18,19,20] else [0,1,2,3,4,5,8,9,11,13,15,16,19,20]) else [0,1,2,3,4,5,6,9,10,12,14,16,17,20]) else (if i.ble 14 then [0,1,2,3,4,5,6,7,10,11,13,15,17,18] else [1,2,3,4,5,6,7,8,11,12,14,16,18,19])) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then [2,3,4,5,6,7,8,9,12,13,15,17,19,20] else [0,3,4,5,6,7,8,9,10,13,14,16,18,20]) else [0,1,4,5,6,7,8,9,10,11,14,15,17,19]) else (if i.ble 19 then [1,2,5,6,7,8,9,10,11,12,15,16,18,20] else [0,2,3,6,7,8,9,10,11,12,13,16,17,19]))))
private def g1 (i : ℕ) : List ℕ := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then [1,3,4,7,8,9,10,11,12,13,14,17,18,20] else [2,4,5,8,9,10,11,12,13,14,15,18,19]) else [3,5,6,9,10,11,12,13,14,15,16,19,20]) else (if i.ble 4 then (if i.ble 3 then [4,6,7,10,11,12,13,14,15,16,17,20] else [5,7,8,11,12,13,14,15,16,17,18]) else [6,8,9,12,13,14,15,16,17,18,19])) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then [7,9,10,13,14,15,16,17,18,19,20] else [8,10,11,14,15,16,17,18,19,20]) else [9,11,12,15,16,17,18,19,20]) else (if i.ble 9 then [10,12,13,16,17,18,19,20] else [11,13,14,17,18,19,20]))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then [12,14,15,18,19,20] else [13,15,16,19,20]) else [14,16,17,20]) else (if i.ble 14 then [15,17,18] else [16,18,19])) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then [17,19,20] else [18,20]) else [19]) else (if i.ble 19 then [20] else []))))
private def a1 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
private def r1 : List ℕ := [0]
private def u1 (i : ℕ) : List ℕ := (if i.beq 0 then [1,3,4,7,9] else [])
private def w1 (i j : ℕ) : List ℕ := let fb := (l1 i).filter (fun w => !(n1 j w) && (!(j.beq w) || (1).blt (p1 j))); (if i.beq 0 then (if j.ble 3 then (if j.ble 0 then (if j.beq 0 then [1,3,4,7,9] else fb) else (if j.beq 3 then [4,7,10,12,13] else fb)) else (if j.ble 6 then (if j.beq 6 then [3,7,9,10,13,18] else fb) else (if j.ble 7 then (if j.beq 7 then [3,4,8,11,14] else fb) else (if j.beq 9 then [1,10,12,13,18] else fb)))) else fb)
private def x1 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],[0,8,16,3,11,19,6,14,1,9,17,4,12,20,7,15,2,10,18,5,13],[0,13,5,18,10,2,15,7,20,12,4,17,9,1,14,6,19,11,3,16,8],[0,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,0],[1,9,17,4,12,20,7,15,2,10,18,5,13,0,8,16,3,11,19,6,14],[1,14,6,19,11,3,16,8,0,13,5,18,10,2,15,7,20,12,4,17,9],[2,1,0,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,0,1],[2,10,18,5,13,0,8,16,3,11,19,6,14,1,9,17,4,12,20,7,15],[2,15,7,20,12,4,17,9,1,14,6,19,11,3,16,8,0,13,5,18,10],[3,2,1,0,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,0,1,2],[4,3,2,1,0,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5],[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,0,1,2,3],[4,12,20,7,15,2,10,18,5,13,0,8,16,3,11,19,6,14,1,9,17],[4,17,9,1,14,6,19,11,3,16,8,0,13,5,18,10,2,15,7,20,12],[6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,12,11,10,9,8,7],[6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,0,1,2,3,4,5],[7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,12,11,10,9,8],[7,8,9,10,11,12,13,14,15,16,17,18,19,20,0,1,2,3,4,5,6],[9,1,14,6,19,11,3,16,8,0,13,5,18,10,2,15,7,20,12,4,17],[9,10,11,12,13,14,15,16,17,18,19,20,0,1,2,3,4,5,6,7,8]]
private lemma lt1 : ∀ v : Fin 21, q1 v.val < 21 := by decide +kernel
private lemma cc1 : ∀ x : Fin 21, (Finset.univ.filter (fun v : Fin 21 => q1 v.val = x.val)).card ≤ p1 x.val := by decide +kernel
private lemma ca1 : ∀ u v : Fin 21, u ≠ v → ¬ (triGraph 21 m1).Adj u v → n1 (q1 u.val) (q1 v.val) = false := by decide +kernel
private lemma lm1 : ∀ x y : Fin 21, n1 x.val y.val = false → (x.val ≠ y.val ∨ 2 ≤ p1 x.val) → y.val ∈ l1 x.val := by decide +kernel
private lemma gm1 : ∀ x y : Fin 21, n1 x.val y.val = false → x.val ≤ y.val → (x.val ≠ y.val ∨ 2 ≤ p1 x.val) → y.val ∈ g1 x.val := by decide +kernel
private lemma am1 : ∀ x : Fin 21, x.val ∈ a1 := by decide +kernel
private lemma ao1 : AutsValid 21 p1 n1 x1 := by decide +kernel
private lemma r0c1 : ∀ v0 : Fin 21, ∃ σ ∈ x1, σ.getD v0.val 0 ∈ r1 := by decide +kernel
private lemma c1_1 : ∀ x : Fin 21, p1 x.val = 1 := by decide +kernel
private lemma u1c1 : ∀ v0 : Fin 21, v0.val ∈ r1 → ∀ v1 : Fin 21, n1 v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ p1 v0.val) → ∃ σ ∈ x1, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ u1 v0.val := by decide +kernel
private lemma w2c1 : W2Spec 21 p1 n1 r1 u1 w1 x1 := w2c_of_check (by decide +kernel)
private lemma sL1 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 21 p1 n1 m Pm c) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (l1 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (lm1 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (cap2_of_vc hv ha'.ne)) h
private lemma sH1 {m Pm ad : ℕ} {tL : List ℕ} {c : Fin m → ℕ} (hv : ValidCol 21 p1 n1 m Pm c) (ht : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (g1 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) (h1 : ad ≤ s := by decide) (h2 : s < k := by decide) (h3 : tL.getD s 0 = tL.getD k 0 := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (gm1 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (ht ⟨s,hs⟩ ⟨k,hk⟩ h1 h2 h3) (cap2_of_vc hv ha'.ne)) h
private lemma sA1 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 21 p1 n1 m Pm c) (k : ℕ) {p : ℕ → Bool} (h : A p a1 = false) (hk : k < m := by decide) : p (c ⟨k,hk⟩) = false :=
  anyF (am1 ⟨c ⟨k,hk⟩,hv.1 _⟩) h
private def m2 : ℕ := 0x14618714a110c3142298116d102a2148904630c2494281d0a4873
private def q2 (i : ℕ) : ℕ := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then 0 else 1) else 2) else (if i.ble 4 then (if i.ble 3 then 3 else 4) else 5)) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then 6 else 7) else 8) else (if i.ble 9 then 9 else 10))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then 11 else 12) else 13) else (if i.ble 14 then 14 else 15)) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then 0 else 1) else 11) else (if i.ble 19 then 9 else 4))))
private def p2 (i : ℕ) : ℕ := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then 2 else 2) else (if i.ble 2 then 1 else 1)) else (if i.ble 5 then (if i.ble 4 then 2 else 1) else (if i.ble 6 then 1 else 1))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then 1 else 2) else (if i.ble 10 then 1 else 2)) else (if i.ble 13 then (if i.ble 12 then 1 else 1) else (if i.ble 14 then 1 else 1))))
private def n2 (i j : ℕ) : Bool := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then (j==1||j==2||j==4||j==8||j==15) else (j==0||j==3||j==5||j==9||j==14)) else (if i.ble 2 then (j==0||j==3||j==6||j==10||j==13) else (j==1||j==2||j==7||j==11||j==12))) else (if i.ble 5 then (if i.ble 4 then (j==0||j==5||j==6||j==11||j==12) else (j==1||j==4||j==7||j==10||j==13)) else (if i.ble 6 then (j==2||j==4||j==7||j==9||j==14) else (j==3||j==5||j==6||j==8||j==15)))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then (j==0||j==7||j==9||j==10||j==12) else (j==1||j==6||j==8||j==11||j==13)) else (if i.ble 10 then (j==2||j==5||j==8||j==11||j==14) else (j==3||j==4||j==9||j==10||j==15))) else (if i.ble 13 then (if i.ble 12 then (j==3||j==4||j==8||j==13||j==14) else (j==2||j==5||j==9||j==12||j==15)) else (if i.ble 14 then (j==1||j==6||j==10||j==12||j==15) else (j==0||j==7||j==11||j==13||j==14)))))
private def l2 (i : ℕ) : List ℕ := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then [0,3,5,6,7,9,10,11,12,13,14] else [1,2,4,6,7,8,10,11,12,13,15]) else (if i.ble 2 then [1,4,5,7,8,9,11,12,14,15] else [0,4,5,6,8,9,10,13,14,15])) else (if i.ble 5 then (if i.ble 4 then [1,2,3,4,7,8,9,10,13,14,15] else [0,2,3,6,8,9,11,12,14,15]) else (if i.ble 6 then [0,1,3,5,8,10,11,12,13,15] else [0,1,2,4,9,10,11,12,13,14]))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then [1,2,3,4,5,6,11,13,14,15] else [0,2,3,4,5,7,9,10,12,14,15]) else (if i.ble 10 then [0,1,3,4,6,7,9,12,13,15] else [0,1,2,5,6,7,8,11,12,13,14])) else (if i.ble 13 then (if i.ble 12 then [0,1,2,5,6,7,9,10,11,15] else [0,1,3,4,6,7,8,10,11,14]) else (if i.ble 14 then [0,2,3,4,5,7,8,9,11,13] else [1,2,3,4,5,6,8,9,10,12]))))
private def g2 (i : ℕ) : List ℕ := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then [0,3,5,6,7,9,10,11,12,13,14] else [1,2,4,6,7,8,10,11,12,13,15]) else (if i.ble 2 then [4,5,7,8,9,11,12,14,15] else [4,5,6,8,9,10,13,14,15])) else (if i.ble 5 then (if i.ble 4 then [4,7,8,9,10,13,14,15] else [6,8,9,11,12,14,15]) else (if i.ble 6 then [8,10,11,12,13,15] else [9,10,11,12,13,14]))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then [11,13,14,15] else [9,10,12,14,15]) else (if i.ble 10 then [12,13,15] else [11,12,13,14])) else (if i.ble 13 then (if i.ble 12 then [15] else [14]) else (if i.ble 14 then [] else []))))
private def a2 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
private def r2 : List ℕ := [0,2,3,7]
private def u2 (i : ℕ) : List ℕ := (if i.ble 2 then (if i.ble 0 then (if i.beq 0 then [0,3,5,7,9,10,12] else []) else (if i.beq 2 then [1,5,7,8,9,12] else [])) else (if i.ble 3 then (if i.beq 3 then [0,5,6,9,10,13] else []) else (if i.beq 7 then [0,2] else [])))
private def w2 (i j : ℕ) : List ℕ := let fb := (l2 i).filter (fun w => !(n2 j w) && (!(j.beq w) || (1).blt (p2 j))); (if i.ble 2 then (if i.ble 0 then (if i.beq 0 then (if j.ble 2 then (if j.ble 0 then (if j.beq 0 then [0,3,5,7,9,10,12] else fb) else (if j.beq 2 then [5,7,9,12] else fb)) else (if j.ble 5 then (if j.beq 5 then [0,3,9,12] else fb) else (if j.beq 7 then [0,9,10,12] else fb))) else fb) else (if i.beq 2 then (if j.ble 2 then (if j.ble 0 then (if j.beq 0 then [5,7,9,12] else fb) else (if j.beq 2 then [1,5,7,8,9,12] else fb)) else (if j.ble 5 then (if j.beq 5 then [8,9,12] else fb) else (if j.beq 7 then [1,9,12] else fb))) else fb)) else (if i.ble 3 then (if i.beq 3 then (if j.ble 7 then (if j.ble 3 then (if j.beq 3 then [0,5,6,9,10,13] else fb) else (if j.beq 7 then [0,9,10,13] else fb)) else (if j.ble 9 then (if j.beq 9 then [0,5,9,10] else fb) else (if j.beq 13 then [0,6,10] else fb))) else fb) else (if i.beq 7 then (if j.ble 2 then (if j.ble 0 then (if j.beq 0 then [0,9,10,12] else fb) else (if j.beq 2 then [1,9,12] else fb)) else (if j.ble 3 then (if j.beq 3 then [0,9,10,13] else fb) else (if j.beq 7 then [0,2] else fb))) else fb)))
private def x2 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[0,4,2,6,1,5,3,7,15,11,13,9,14,10,12,8],[1,0,14,15,9,8,6,7,5,4,10,11,13,12,2,3],[1,9,14,6,0,8,15,7,3,11,12,4,2,10,13,5],[4,11,12,3,0,15,8,7,6,9,14,1,2,13,10,5],[9,1,13,5,11,3,15,7,8,0,12,4,10,2,14,6],[9,11,13,15,1,3,5,7,6,4,2,0,14,12,10,8]]
private lemma lt2 : ∀ v : Fin 21, q2 v.val < 16 := by decide +kernel
private lemma cc2 : ∀ x : Fin 16, (Finset.univ.filter (fun v : Fin 21 => q2 v.val = x.val)).card ≤ p2 x.val := by decide +kernel
private lemma ca2 : ∀ u v : Fin 21, u ≠ v → ¬ (triGraph 21 m2).Adj u v → n2 (q2 u.val) (q2 v.val) = false := by decide +kernel
private lemma lm2 : ∀ x y : Fin 16, n2 x.val y.val = false → (x.val ≠ y.val ∨ 2 ≤ p2 x.val) → y.val ∈ l2 x.val := by decide +kernel
private lemma gm2 : ∀ x y : Fin 16, n2 x.val y.val = false → x.val ≤ y.val → (x.val ≠ y.val ∨ 2 ≤ p2 x.val) → y.val ∈ g2 x.val := by decide +kernel
private lemma am2 : ∀ x : Fin 16, x.val ∈ a2 := by decide +kernel
private lemma ao2 : AutsValid 16 p2 n2 x2 := by decide +kernel
private lemma r0c2 : ∀ v0 : Fin 16, ∃ σ ∈ x2, σ.getD v0.val 0 ∈ r2 := by decide +kernel
private lemma u1c2 : ∀ v0 : Fin 16, v0.val ∈ r2 → ∀ v1 : Fin 16, n2 v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ p2 v0.val) → ∃ σ ∈ x2, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ u2 v0.val := by decide +kernel
private lemma w2c2 : W2Spec 16 p2 n2 r2 u2 w2 x2 := w2c_of_check (by decide +kernel)
private lemma sL2 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 16 p2 n2 m Pm c) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (l2 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (lm2 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (cap2_of_vc hv ha'.ne)) h
private lemma sH2 {m Pm ad : ℕ} {tL : List ℕ} {c : Fin m → ℕ} (hv : ValidCol 16 p2 n2 m Pm c) (ht : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (g2 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) (h1 : ad ≤ s := by decide) (h2 : s < k := by decide) (h3 : tL.getD s 0 = tL.getD k 0 := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (gm2 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (ht ⟨s,hs⟩ ⟨k,hk⟩ h1 h2 h3) (cap2_of_vc hv ha'.ne)) h
private lemma sA2 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 16 p2 n2 m Pm c) (k : ℕ) {p : ℕ → Bool} (h : A p a2 = false) (hk : k < m := by decide) : p (c ⟨k,hk⟩) = false :=
  anyF (am2 ⟨c ⟨k,hk⟩,hv.1 _⟩) h
private def m3 : ℕ := 0x8c114a884942464b2022a4a428261306320822e4a4ad013060e4
private def q3 (i : ℕ) : ℕ := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then 0 else 1) else 2) else (if i.ble 4 then (if i.ble 3 then 3 else 4) else 5)) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then 6 else 7) else 8) else (if i.ble 9 then 9 else 10))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then 11 else 12) else 13) else (if i.ble 14 then 14 else 1)) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then 3 else 6) else 4) else (if i.ble 19 then 7 else 11))))
private def p3 (i : ℕ) : ℕ := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then 1 else 2) else (if i.ble 2 then 1 else 2)) else (if i.ble 5 then (if i.ble 4 then 2 else 1) else (if i.ble 6 then 2 else 2))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then 1 else 1) else (if i.ble 10 then 1 else 2)) else (if i.ble 13 then (if i.ble 12 then 1 else 1) else 1)))
private def n3 (i j : ℕ) : Bool := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then (j==4||j==7||j==10||j==11) else (j==2||j==4||j==9||j==12||j==14)) else (if i.ble 2 then (j==1||j==3||j==10||j==11) else (j==2||j==5||j==7||j==9||j==13))) else (if i.ble 5 then (if i.ble 4 then (j==0||j==1||j==5||j==8||j==13) else (j==3||j==4||j==6||j==10)) else (if i.ble 6 then (j==5||j==8||j==9||j==11||j==14) else (j==0||j==3||j==8||j==12||j==14)))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then (j==4||j==6||j==7||j==10) else (j==1||j==3||j==6||j==10)) else (if i.ble 10 then (j==0||j==2||j==5||j==8||j==9||j==12||j==13||j==14) else (j==0||j==2||j==6||j==12||j==13))) else (if i.ble 13 then (if i.ble 12 then (j==1||j==7||j==10||j==11) else (j==3||j==4||j==10||j==11)) else (j==1||j==6||j==7||j==10))))
private def l3 (i : ℕ) : List ℕ := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then [1,2,3,5,6,8,9,12,13,14] else [0,1,3,5,6,7,8,10,11,13]) else (if i.ble 2 then [0,4,5,6,7,8,9,12,13,14] else [0,1,3,4,6,8,10,11,12,14])) else (if i.ble 5 then (if i.ble 4 then [2,3,4,6,7,9,10,11,12,14] else [0,1,2,7,8,9,11,12,13,14]) else (if i.ble 6 then [0,1,2,3,4,6,7,10,12,13] else [1,2,4,5,6,7,9,10,11,13]))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then [0,1,2,3,5,9,11,12,13,14] else [0,2,4,5,7,8,11,12,13,14]) else (if i.ble 10 then [1,3,4,6,7,11] else [1,3,4,5,7,8,9,10,11,14])) else (if i.ble 13 then (if i.ble 12 then [0,2,3,4,5,6,8,9,13,14] else [0,1,2,5,6,7,8,9,12,14]) else [0,2,3,4,5,8,9,11,12,13])))
private def g3 (i : ℕ) : List ℕ := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then [1,2,3,5,6,8,9,12,13,14] else [1,3,5,6,7,8,10,11,13]) else (if i.ble 2 then [4,5,6,7,8,9,12,13,14] else [3,4,6,8,10,11,12,14])) else (if i.ble 5 then (if i.ble 4 then [4,6,7,9,10,11,12,14] else [7,8,9,11,12,13,14]) else (if i.ble 6 then [6,7,10,12,13] else [7,9,10,11,13]))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then [9,11,12,13,14] else [11,12,13,14]) else (if i.ble 10 then [11] else [11,14])) else (if i.ble 13 then (if i.ble 12 then [13,14] else [14]) else [])))
private def a3 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
private def r3 : List ℕ := [0,1,10]
private def u3 (i : ℕ) : List ℕ := (if i.ble 0 then (if i.beq 0 then [1,2,8,9] else []) else (if i.ble 1 then (if i.beq 1 then [0,1,3,10] else []) else (if i.beq 10 then [1] else [])))
private def w3 (i j : ℕ) : List ℕ := let fb := (l3 i).filter (fun w => !(n3 j w) && (!(j.beq w) || (1).blt (p3 j))); (if i.ble 0 then (if i.beq 0 then (if j.ble 2 then (if j.ble 0 then (if j.beq 0 then [1,2,8,9] else fb) else (if j.ble 1 then (if j.beq 1 then [1,3,5,8] else fb) else (if j.beq 2 then [5,6,8,9,12] else fb))) else (if j.ble 8 then (if j.ble 4 then (if j.beq 4 then [2,3,9,12] else fb) else (if j.beq 8 then [1,2,5,9,12] else fb)) else (if j.ble 9 then (if j.beq 9 then [2,8] else fb) else (if j.beq 10 then [1] else fb)))) else fb) else (if i.ble 1 then (if i.beq 1 then (if j.ble 2 then (if j.ble 0 then (if j.beq 0 then [1,3,5,8] else fb) else (if j.ble 1 then (if j.beq 1 then [0,1,3,10] else fb) else (if j.beq 2 then [0,6,8,13] else fb))) else (if j.ble 3 then (if j.beq 3 then [0,1,3,6,10] else fb) else (if j.ble 4 then (if j.beq 4 then [3,10] else fb) else (if j.beq 10 then [1,3] else fb)))) else fb) else (if i.beq 10 then (if j.ble 0 then (if j.beq 0 then [1] else fb) else (if j.ble 1 then (if j.beq 1 then [1,3] else fb) else (if j.beq 10 then [1] else fb))) else fb)))
private def x3 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],[8,1,9,3,4,13,11,7,0,2,10,6,14,5,12],[0,1,14,6,4,5,3,11,13,9,10,7,12,8,2],[13,1,9,6,4,8,7,11,0,14,10,3,2,5,12],[13,1,12,7,4,8,6,3,5,14,10,11,2,0,9],[5,1,14,7,4,0,11,3,13,12,10,6,9,8,2],[5,1,2,11,4,0,7,6,8,12,10,3,9,13,14],[0,3,2,1,7,14,6,4,8,9,10,11,13,12,5],[12,3,13,4,7,8,6,1,14,5,10,11,2,0,9],[0,3,5,6,7,14,1,11,12,9,10,4,13,8,2],[12,3,9,6,7,8,4,11,0,5,10,1,2,14,13],[12,4,13,3,1,9,6,7,14,5,10,11,0,2,8],[14,4,5,3,1,2,11,7,12,13,10,6,8,9,0],[2,4,0,7,1,14,6,3,9,8,10,11,13,12,5],[9,4,8,7,1,12,11,3,2,0,10,6,5,14,13],[0,6,14,1,11,2,3,4,13,9,10,7,8,12,5]]
private lemma lt3 : ∀ v : Fin 21, q3 v.val < 15 := by decide +kernel
private lemma cc3 : ∀ x : Fin 15, (Finset.univ.filter (fun v : Fin 21 => q3 v.val = x.val)).card ≤ p3 x.val := by decide +kernel
private lemma ca3 : ∀ u v : Fin 21, u ≠ v → ¬ (triGraph 21 m3).Adj u v → n3 (q3 u.val) (q3 v.val) = false := by decide +kernel
private lemma lm3 : ∀ x y : Fin 15, n3 x.val y.val = false → (x.val ≠ y.val ∨ 2 ≤ p3 x.val) → y.val ∈ l3 x.val := by decide +kernel
private lemma gm3 : ∀ x y : Fin 15, n3 x.val y.val = false → x.val ≤ y.val → (x.val ≠ y.val ∨ 2 ≤ p3 x.val) → y.val ∈ g3 x.val := by decide +kernel
private lemma am3 : ∀ x : Fin 15, x.val ∈ a3 := by decide +kernel
private lemma ao3 : AutsValid 15 p3 n3 x3 := by decide +kernel
private lemma r0c3 : ∀ v0 : Fin 15, ∃ σ ∈ x3, σ.getD v0.val 0 ∈ r3 := by decide +kernel
private lemma u1c3 : ∀ v0 : Fin 15, v0.val ∈ r3 → ∀ v1 : Fin 15, n3 v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ p3 v0.val) → ∃ σ ∈ x3, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ u3 v0.val := by decide +kernel
private lemma w2c3 : W2Spec 15 p3 n3 r3 u3 w3 x3 := w2c_of_check (by decide +kernel)
private lemma sL3 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 15 p3 n3 m Pm c) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (l3 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (lm3 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (cap2_of_vc hv ha'.ne)) h
private lemma sH3 {m Pm ad : ℕ} {tL : List ℕ} {c : Fin m → ℕ} (hv : ValidCol 15 p3 n3 m Pm c) (ht : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (g3 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) (h1 : ad ≤ s := by decide) (h2 : s < k := by decide) (h3 : tL.getD s 0 = tL.getD k 0 := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (gm3 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (ht ⟨s,hs⟩ ⟨k,hk⟩ h1 h2 h3) (cap2_of_vc hv ha'.ne)) h
private lemma sA3 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 15 p3 n3 m Pm c) (k : ℕ) {p : ℕ → Bool} (h : A p a3 = false) (hk : k < m := by decide) : p (c ⟨k,hk⟩) = false :=
  anyF (am3 ⟨c ⟨k,hk⟩,hv.1 _⟩) h
private def m4 : ℕ := 0x2a0350a80582183162129c0f8001d0086405013a94461515060a0
private def q4 (i : ℕ) : ℕ := i
private def p4 (_ : ℕ) : ℕ := 1
private def n4 (i j : ℕ) : Bool := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then (j==8||j==11||j==13||j==17||j==18||j==19) else (j==4||j==7||j==9||j==10||j==11||j==19)) else (j==3||j==8||j==9||j==11||j==12||j==20)) else (if i.ble 4 then (if i.ble 3 then (j==2||j==5||j==7||j==10||j==13||j==19) else (j==1||j==5||j==8||j==12||j==13||j==20)) else (j==3||j==4||j==6||j==11||j==14||j==17))) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then (j==5||j==9||j==10||j==16||j==18||j==20) else (j==1||j==3||j==14||j==16||j==18||j==20)) else (j==0||j==2||j==4||j==10||j==14||j==16)) else (if i.ble 9 then (j==1||j==2||j==6||j==13||j==14||j==17) else (j==1||j==3||j==6||j==8||j==15||j==17)))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then (j==0||j==1||j==2||j==5||j==15||j==16) else (j==2||j==4||j==15||j==17||j==18||j==19)) else (j==0||j==3||j==4||j==9||j==15||j==16)) else (if i.ble 14 then (j==5||j==7||j==8||j==9||j==15||j==19) else (j==10||j==11||j==12||j==13||j==14||j==20))) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then (j==6||j==7||j==8||j==11||j==13||j==17||j==19) else (j==0||j==5||j==9||j==10||j==12||j==16||j==20)) else (j==0||j==6||j==7||j==12)) else (if i.ble 19 then (j==0||j==1||j==3||j==12||j==14||j==16||j==20) else (j==2||j==4||j==6||j==7||j==15||j==17||j==19)))))
private def l4 (i : ℕ) : List ℕ := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then [1,2,3,4,5,6,7,9,10,12,14,15,16,20] else [0,2,3,5,6,8,12,13,14,15,16,17,18,20]) else [0,1,4,5,6,7,10,13,14,15,16,17,18,19]) else (if i.ble 4 then (if i.ble 3 then [0,1,4,6,8,9,11,12,14,15,16,17,18,20] else [0,2,3,6,7,9,10,11,14,15,16,17,18,19]) else [0,1,2,7,8,9,10,12,13,15,16,18,19,20])) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then [0,1,2,3,4,7,8,11,12,13,14,15,17,19] else [0,2,4,5,6,8,9,10,11,12,13,15,17,19]) else [1,3,5,6,7,9,11,12,13,15,17,18,19,20]) else (if i.ble 9 then [0,3,4,5,7,8,10,11,12,15,16,18,19,20] else [0,2,4,5,7,9,11,12,13,14,16,18,19,20]))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then [3,4,6,7,8,9,10,12,13,14,17,18,19,20] else [0,1,3,5,6,7,8,9,10,11,13,14,16,20]) else [1,2,5,6,7,8,10,11,12,14,17,18,19,20]) else (if i.ble 14 then [0,1,2,3,4,6,10,11,12,13,16,17,18,20] else [0,1,2,3,4,5,6,7,8,9,16,17,18,19])) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then [0,1,2,3,4,5,9,10,12,14,15,18,20] else [1,2,3,4,6,7,8,11,13,14,15,18,19]) else [1,2,3,4,5,8,9,10,11,13,14,15,16,17,19,20]) else (if i.ble 19 then [2,4,5,6,7,8,9,10,11,13,15,17,18] else [0,1,3,5,8,9,10,11,12,13,14,16,18]))))
private def g4 (i : ℕ) : List ℕ := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then [1,2,3,4,5,6,7,9,10,12,14,15,16,20] else [2,3,5,6,8,12,13,14,15,16,17,18,20]) else [4,5,6,7,10,13,14,15,16,17,18,19]) else (if i.ble 4 then (if i.ble 3 then [4,6,8,9,11,12,14,15,16,17,18,20] else [6,7,9,10,11,14,15,16,17,18,19]) else [7,8,9,10,12,13,15,16,18,19,20])) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then [7,8,11,12,13,14,15,17,19] else [8,9,10,11,12,13,15,17,19]) else [9,11,12,13,15,17,18,19,20]) else (if i.ble 9 then [10,11,12,15,16,18,19,20] else [11,12,13,14,16,18,19,20]))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then [12,13,14,17,18,19,20] else [13,14,16,20]) else [14,17,18,19,20]) else (if i.ble 14 then [16,17,18,20] else [16,17,18,19])) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then [18,20] else [18,19]) else [19,20]) else (if i.ble 19 then [] else []))))
private def a4 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
private def r4 : List ℕ := [0,1,16,18]
private def u4 (i : ℕ) : List ℕ := (if i.ble 1 then (if i.ble 0 then (if i.beq 0 then [1,2,6,12,16,20] else []) else (if i.beq 1 then [0,2,3,5,6,16,17,18] else [])) else (if i.ble 16 then (if i.beq 16 then [0,1,2,12,18,20] else []) else (if i.beq 18 then [1,16] else [])))
private def w4 (i j : ℕ) : List ℕ := let fb := (l4 i).filter (fun w => !(n4 j w) && (!(j.beq w) || (1).blt (p4 j))); (if i.ble 1 then (if i.ble 0 then (if i.beq 0 then (if j.ble 8 then (if j.ble 1 then (if j.ble 0 then (if j.beq 0 then [1,2,6,12,16,20] else fb) else (if j.beq 1 then [2,3,5,6,12,16,20] else fb)) else (if j.ble 2 then (if j.beq 2 then [1,4,6,16] else fb) else (if j.ble 6 then (if j.beq 6 then [1,2,7,12] else fb) else (if j.beq 8 then [1,6,12,15,20] else fb)))) else (if j.ble 16 then (if j.ble 12 then (if j.beq 12 then [1,6,16,20] else fb) else (if j.beq 16 then [1,2,12,20] else fb)) else (if j.ble 17 then (if j.beq 17 then [1,2,6,7] else fb) else (if j.ble 18 then (if j.beq 18 then [1,2,16,20] else fb) else (if j.beq 20 then [1,12,16] else fb))))) else fb) else (if i.beq 1 then (if j.ble 6 then (if j.ble 3 then (if j.ble 0 then (if j.beq 0 then [2,3,5,6,12,16,20] else fb) else (if j.ble 1 then (if j.beq 1 then [0,2,3,5,6,16,17,18] else fb) else (if j.beq 3 then [0,6,8,14,16,17,18] else fb))) else (if j.ble 4 then (if j.beq 4 then [0,2,3,6,16,17,18] else fb) else (if j.ble 5 then (if j.beq 5 then [0,2,16,18] else fb) else (if j.beq 6 then [0,2,3,17] else fb)))) else (if j.ble 16 then (if j.ble 7 then (if j.beq 7 then [0,2,5,6,17] else fb) else (if j.ble 9 then (if j.beq 9 then [0,3,5,8,16,18] else fb) else (if j.beq 16 then [0,2,3,5,12,18,20] else fb))) else (if j.ble 17 then (if j.beq 17 then [2,3,6,18] else fb) else (if j.ble 18 then (if j.beq 18 then [2,3,5,16,17] else fb) else (if j.beq 19 then [2,5,6,17,18] else fb))))) else fb)) else (if i.ble 16 then (if i.beq 16 then (if j.ble 8 then (if j.ble 1 then (if j.ble 0 then (if j.beq 0 then [1,2,12,20] else fb) else (if j.beq 1 then [0,2,3,5,12,18,20] else fb)) else (if j.ble 2 then (if j.beq 2 then [0,1,4,18] else fb) else (if j.ble 6 then (if j.beq 6 then [0,1,2,12] else fb) else (if j.beq 8 then [1,12,15,18,20] else fb)))) else (if j.ble 16 then (if j.ble 12 then (if j.beq 12 then [0,1,20] else fb) else (if j.beq 16 then [0,1,2,12,18,20] else fb)) else (if j.ble 17 then (if j.beq 17 then [1,2,18] else fb) else (if j.ble 18 then (if j.beq 18 then [1,2,20] else fb) else (if j.beq 20 then [0,1,12,18] else fb))))) else fb) else (if i.beq 18 then (if j.ble 1 then (if j.ble 0 then (if j.beq 0 then [1,2,16,20] else fb) else (if j.beq 1 then [2,3,5,16,17] else fb)) else (if j.ble 16 then (if j.beq 16 then [1,2,20] else fb) else (if j.beq 18 then [1,16] else fb))) else fb)))
private def x4 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],[0,1,15,14,4,5,6,7,13,10,9,11,12,8,3,2,16,17,18,19,20],[0,3,4,1,2,9,6,7,8,5,10,13,12,11,14,15,16,17,18,19,20],[0,3,15,14,2,9,6,7,11,10,5,13,12,8,1,4,16,17,18,19,20],[0,5,2,9,4,1,7,6,8,3,14,11,12,13,10,15,16,19,18,17,20],[0,9,4,5,2,3,7,6,8,1,14,13,12,11,10,15,16,19,18,17,20],[0,9,15,10,2,3,7,6,11,14,1,13,12,8,5,4,16,19,18,17,20],[0,10,4,5,15,14,7,6,13,1,3,8,12,11,9,2,16,19,18,17,20],[0,10,2,9,15,14,7,6,11,3,1,8,12,13,5,4,16,19,18,17,20],[0,14,2,3,15,10,6,7,11,9,5,8,12,13,1,4,16,17,18,19,20],[6,2,1,4,3,13,0,12,10,11,8,9,7,5,15,14,17,16,18,20,19],[6,2,14,15,3,13,0,12,5,8,11,9,7,10,4,1,17,16,18,20,19],[6,4,3,2,1,11,0,12,10,13,8,5,7,9,15,14,17,16,18,20,19],[6,8,1,11,14,15,12,0,9,4,2,10,7,5,13,3,17,20,18,16,19],[7,2,5,4,9,13,0,12,14,11,8,3,6,1,15,10,19,16,18,20,17],[7,2,10,15,9,13,0,12,1,8,11,3,6,14,4,5,19,16,18,20,17],[7,4,9,2,5,11,0,12,14,13,8,1,6,3,15,10,19,16,18,20,17],[12,1,13,3,11,5,6,7,15,9,10,4,0,2,14,8,20,17,18,19,16],[12,1,8,14,11,5,6,7,2,10,9,4,0,15,3,13,20,17,18,19,16]]
private lemma lt4 : ∀ v : Fin 21, q4 v.val < 21 := by decide +kernel
private lemma cc4 : ∀ x : Fin 21, (Finset.univ.filter (fun v : Fin 21 => q4 v.val = x.val)).card ≤ p4 x.val := by decide +kernel
private lemma ca4 : ∀ u v : Fin 21, u ≠ v → ¬ (triGraph 21 m4).Adj u v → n4 (q4 u.val) (q4 v.val) = false := by decide +kernel
private lemma lm4 : ∀ x y : Fin 21, n4 x.val y.val = false → (x.val ≠ y.val ∨ 2 ≤ p4 x.val) → y.val ∈ l4 x.val := by decide +kernel
private lemma gm4 : ∀ x y : Fin 21, n4 x.val y.val = false → x.val ≤ y.val → (x.val ≠ y.val ∨ 2 ≤ p4 x.val) → y.val ∈ g4 x.val := by decide +kernel
private lemma am4 : ∀ x : Fin 21, x.val ∈ a4 := by decide +kernel
private lemma ao4 : AutsValid 21 p4 n4 x4 := by decide +kernel
private lemma r0c4 : ∀ v0 : Fin 21, ∃ σ ∈ x4, σ.getD v0.val 0 ∈ r4 := by decide +kernel
private lemma c1_4 : ∀ x : Fin 21, p4 x.val = 1 := by decide +kernel
private lemma u1c4 : ∀ v0 : Fin 21, v0.val ∈ r4 → ∀ v1 : Fin 21, n4 v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ p4 v0.val) → ∃ σ ∈ x4, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ u4 v0.val := by decide +kernel
private lemma w2c4 : W2Spec 21 p4 n4 r4 u4 w4 x4 := w2c_of_check (by decide +kernel)
private lemma sL4 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 21 p4 n4 m Pm c) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (l4 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (lm4 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (cap2_of_vc hv ha'.ne)) h
private lemma sH4 {m Pm ad : ℕ} {tL : List ℕ} {c : Fin m → ℕ} (hv : ValidCol 21 p4 n4 m Pm c) (ht : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (g4 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) (h1 : ad ≤ s := by decide) (h2 : s < k := by decide) (h3 : tL.getD s 0 = tL.getD k 0 := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (gm4 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (ht ⟨s,hs⟩ ⟨k,hk⟩ h1 h2 h3) (cap2_of_vc hv ha'.ne)) h
private lemma sA4 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 21 p4 n4 m Pm c) (k : ℕ) {p : ℕ → Bool} (h : A p a4 = false) (hk : k < m := by decide) : p (c ⟨k,hk⟩) = false :=
  anyF (am4 ⟨c ⟨k,hk⟩,hv.1 _⟩) h
private def m5 : ℕ := 0x320c9a068340d092240b020b03304c45222a22864d0684810665
private def q5 (i : ℕ) : ℕ := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then 0 else 1) else 2) else (if i.ble 4 then (if i.ble 3 then 3 else 4) else 5)) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then 6 else 7) else 8) else (if i.ble 9 then 9 else 0))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then 1 else 2) else 3) else (if i.ble 14 then 4 else 5)) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then 6 else 7) else 8) else (if i.ble 19 then 9 else 0))))
private def p5 (i : ℕ) : ℕ := (if i.ble 4 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then 3 else 2) else 2) else (if i.ble 3 then 2 else 2)) else (if i.ble 7 then (if i.ble 6 then (if i.ble 5 then 2 else 2) else 2) else (if i.ble 8 then 2 else 2)))
private def n5 (i j : ℕ) : Bool := (if i.ble 4 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then (j==1||j==4||j==5) else (j==0||j==2||j==6)) else (j==1||j==3||j==7)) else (if i.ble 3 then (j==2||j==4||j==8) else (j==0||j==3||j==9))) else (if i.ble 7 then (if i.ble 6 then (if i.ble 5 then (j==0||j==7||j==8) else (j==1||j==8||j==9)) else (j==2||j==5||j==9)) else (if i.ble 8 then (j==3||j==5||j==6) else (j==4||j==6||j==7))))
private def l5 (i : ℕ) : List ℕ := (if i.ble 4 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then [0,2,3,6,7,8,9] else [1,3,4,5,7,8,9]) else [0,2,4,5,6,8,9]) else (if i.ble 3 then [0,1,3,5,6,7,9] else [1,2,4,5,6,7,8])) else (if i.ble 7 then (if i.ble 6 then (if i.ble 5 then [1,2,3,4,5,6,9] else [0,2,3,4,5,6,7]) else [0,1,3,4,6,7,8]) else (if i.ble 8 then [0,1,2,4,7,8,9] else [0,1,2,3,5,8,9])))
private def g5 (i : ℕ) : List ℕ := (if i.ble 4 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then [0,2,3,6,7,8,9] else [1,3,4,5,7,8,9]) else [2,4,5,6,8,9]) else (if i.ble 3 then [3,5,6,7,9] else [4,5,6,7,8])) else (if i.ble 7 then (if i.ble 6 then (if i.ble 5 then [5,6,9] else [6,7]) else [7,8]) else (if i.ble 8 then [8,9] else [9])))
private def a5 : List ℕ := [0,1,2,3,4,5,6,7,8,9]
private def r5 : List ℕ := [0,1,2]
private def u5 (i : ℕ) : List ℕ := (if i.ble 0 then (if i.beq 0 then [0,2] else []) else (if i.ble 1 then (if i.beq 1 then [1,3,4] else []) else (if i.beq 2 then [0,2,4,6,8] else [])))
private def w5 (i j : ℕ) : List ℕ := let fb := (l5 i).filter (fun w => !(n5 j w) && (!(j.beq w) || (1).blt (p5 j))); (if i.ble 0 then (if i.beq 0 then (if j.ble 0 then (if j.beq 0 then [0,2] else fb) else (if j.ble 1 then (if j.beq 1 then [3] else fb) else (if j.beq 2 then [0,2,6,8] else fb))) else fb) else (if i.ble 1 then (if i.beq 1 then (if j.ble 1 then (if j.ble 0 then (if j.beq 0 then [3] else fb) else (if j.beq 1 then [1,3,4] else fb)) else (if j.ble 2 then (if j.beq 2 then [4,8] else fb) else (if j.beq 4 then [1,4,5,7] else fb))) else fb) else (if i.beq 2 then (if j.ble 1 then (if j.ble 0 then (if j.beq 0 then [0,2,6,8] else fb) else (if j.beq 1 then [4,8] else fb)) else (if j.ble 2 then (if j.beq 2 then [0,2,4,6,8] else fb) else (if j.beq 6 then [0,2,4,6] else fb))) else fb)))
private def x5 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9],[0,1,2,7,5,4,6,3,9,8],[0,4,3,2,1,5,9,8,7,6],[0,4,3,8,5,1,9,2,6,7],[0,1,6,8,5,4,2,9,3,7],[0,1,6,9,4,5,2,8,7,3],[0,5,8,3,4,1,7,6,2,9],[0,5,8,6,1,4,7,3,9,2]]
private lemma lt5 : ∀ v : Fin 21, q5 v.val < 10 := by decide +kernel
private lemma cc5 : ∀ x : Fin 10, (Finset.univ.filter (fun v : Fin 21 => q5 v.val = x.val)).card ≤ p5 x.val := by decide +kernel
private lemma ca5 : ∀ u v : Fin 21, u ≠ v → ¬ (triGraph 21 m5).Adj u v → n5 (q5 u.val) (q5 v.val) = false := by decide +kernel
private lemma lm5 : ∀ x y : Fin 10, n5 x.val y.val = false → (x.val ≠ y.val ∨ 2 ≤ p5 x.val) → y.val ∈ l5 x.val := by decide +kernel
private lemma gm5 : ∀ x y : Fin 10, n5 x.val y.val = false → x.val ≤ y.val → (x.val ≠ y.val ∨ 2 ≤ p5 x.val) → y.val ∈ g5 x.val := by decide +kernel
private lemma am5 : ∀ x : Fin 10, x.val ∈ a5 := by decide +kernel
private lemma ao5 : AutsValid 10 p5 n5 x5 := by decide +kernel
private lemma r0c5 : ∀ v0 : Fin 10, ∃ σ ∈ x5, σ.getD v0.val 0 ∈ r5 := by decide +kernel
private lemma u1c5 : ∀ v0 : Fin 10, v0.val ∈ r5 → ∀ v1 : Fin 10, n5 v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ p5 v0.val) → ∃ σ ∈ x5, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ u5 v0.val := by decide +kernel
private lemma w2c5 : W2Spec 10 p5 n5 r5 u5 w5 x5 := w2c_of_check (by decide +kernel)
private lemma sL5 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 10 p5 n5 m Pm c) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (l5 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (lm5 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (cap2_of_vc hv ha'.ne)) h
private lemma sH5 {m Pm ad : ℕ} {tL : List ℕ} {c : Fin m → ℕ} (hv : ValidCol 10 p5 n5 m Pm c) (ht : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (g5 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) (h1 : ad ≤ s := by decide) (h2 : s < k := by decide) (h3 : tL.getD s 0 = tL.getD k 0 := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (gm5 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (ht ⟨s,hs⟩ ⟨k,hk⟩ h1 h2 h3) (cap2_of_vc hv ha'.ne)) h
private lemma sA5 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 10 p5 n5 m Pm c) (k : ℕ) {p : ℕ → Bool} (h : A p a5 = false) (hk : k < m := by decide) : p (c ⟨k,hk⟩) = false :=
  anyF (am5 ⟨c ⟨k,hk⟩,hv.1 _⟩) h
private def m6 : ℕ := 0x9848e6152078149c905b20421622c0a5011422e4a4ad017060e4
private def q6 (i : ℕ) : ℕ := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then 0 else 1) else 2) else (if i.ble 4 then (if i.ble 3 then 3 else 4) else 5)) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then 6 else 7) else 8) else (if i.ble 9 then 9 else 10))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then 11 else 11) else 1) else (if i.ble 14 then 5 else 7)) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then 6 else 0) else 2) else (if i.ble 19 then 3 else 4))))
private def p6 (i : ℕ) : ℕ := (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then 2 else 2) else 2) else (if i.ble 4 then (if i.ble 3 then 2 else 2) else 2)) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then 2 else 2) else 1) else (if i.ble 10 then (if i.ble 9 then 1 else 1) else 2)))
private def n6 (i j : ℕ) : Bool := (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then (j==4||j==7||j==10||j==11) else (j==2||j==4||j==7||j==9)) else (j==1||j==3||j==10||j==11)) else (if i.ble 4 then (if i.ble 3 then (j==2||j==5||j==7||j==9) else (j==0||j==1||j==5||j==8)) else (j==3||j==4||j==6||j==10))) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then (j==5||j==8||j==9||j==11) else (j==0||j==1||j==3||j==8)) else (j==4||j==6||j==7||j==10)) else (if i.ble 10 then (if i.ble 9 then (j==1||j==3||j==6||j==10) else (j==0||j==2||j==5||j==8||j==9)) else (j==0||j==2||j==6))))
private def l6 (i : ℕ) : List ℕ := (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then [0,1,2,3,5,6,8,9] else [0,1,3,5,6,8,10,11]) else [0,2,4,5,6,7,8,9]) else (if i.ble 4 then (if i.ble 3 then [0,1,3,4,6,8,10,11] else [2,3,4,6,7,9,10,11]) else [0,1,2,5,7,8,9,11])) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then [0,1,2,3,4,6,7,10] else [2,4,5,6,7,9,10,11]) else [0,1,2,3,5,9,11]) else (if i.ble 10 then (if i.ble 9 then [0,2,4,5,7,8,11] else [1,3,4,6,7,11]) else [1,3,4,5,7,8,9,10,11])))
private def g6 (i : ℕ) : List ℕ := (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then [0,1,2,3,5,6,8,9] else [1,3,5,6,8,10,11]) else [2,4,5,6,7,8,9]) else (if i.ble 4 then (if i.ble 3 then [3,4,6,8,10,11] else [4,6,7,9,10,11]) else [5,7,8,9,11])) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then [6,7,10] else [7,9,10,11]) else [9,11]) else (if i.ble 10 then (if i.ble 9 then [11] else [11]) else [11])))
private def a6 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11]
private def r6 : List ℕ := [0,1,3,5,6,8,10,11]
private def u6 (i : ℕ) : List ℕ := (if i.ble 5 then (if i.ble 1 then (if i.ble 0 then (if i.beq 0 then [0,1,2,3,5,6,8,9] else []) else (if i.beq 1 then [0,1,3,5,6,8,10,11] else [])) else (if i.ble 3 then (if i.beq 3 then [0,1,3,4,6,8,10,11] else []) else (if i.beq 5 then [0,1,5,8,11] else []))) else (if i.ble 8 then (if i.ble 6 then (if i.beq 6 then [0,1,3,6,10] else []) else (if i.beq 8 then [0,1,2,3,5,9,11] else [])) else (if i.ble 10 then (if i.beq 10 then [1,3,6,11] else []) else (if i.beq 11 then [1,3,5,8,10,11] else []))))
private def w6 (i j : ℕ) : List ℕ := let fb := (l6 i).filter (fun w => !(n6 j w) && (!(j.beq w) || (1).blt (p6 j))); (if i.ble 6 then (if i.ble 5 then (if i.beq 5 then (if j.ble 6 then (if j.ble 5 then (if j.beq 5 then [0,1,5,8,11] else fb) else (if j.beq 6 then [0,1] else fb)) else (if j.ble 10 then (if j.beq 10 then [1,11] else fb) else (if j.beq 11 then [1,5,8,11] else fb))) else fb) else (if i.beq 6 then (if j.ble 6 then (if j.ble 5 then (if j.beq 5 then [0,1] else fb) else (if j.beq 6 then [0,1,3,6,10] else fb)) else (if j.ble 10 then (if j.beq 10 then [1,3,6] else fb) else (if j.beq 11 then [1,3,10] else fb))) else fb)) else (if i.ble 10 then (if i.beq 10 then (if j.ble 6 then (if j.ble 5 then (if j.beq 5 then [1,11] else fb) else (if j.beq 6 then [1,3,6] else fb)) else (if j.ble 10 then (if j.beq 10 then [1,3,6,11] else fb) else (if j.beq 11 then [1,3,11] else fb))) else fb) else (if i.beq 11 then (if j.ble 6 then (if j.ble 5 then (if j.beq 5 then [1,5,8,11] else fb) else (if j.beq 6 then [1,3,10] else fb)) else (if j.ble 10 then (if j.beq 10 then [1,3,11] else fb) else (if j.beq 11 then [1,3,5,8,10,11] else fb))) else fb)))
private def x6 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11],[2,7,0,4,3,5,6,1,9,8,10,11]]
private lemma lt6 : ∀ v : Fin 21, q6 v.val < 12 := by decide +kernel
private lemma cc6 : ∀ x : Fin 12, (Finset.univ.filter (fun v : Fin 21 => q6 v.val = x.val)).card ≤ p6 x.val := by decide +kernel
private lemma ca6 : ∀ u v : Fin 21, u ≠ v → ¬ (triGraph 21 m6).Adj u v → n6 (q6 u.val) (q6 v.val) = false := by decide +kernel
private lemma lm6 : ∀ x y : Fin 12, n6 x.val y.val = false → (x.val ≠ y.val ∨ 2 ≤ p6 x.val) → y.val ∈ l6 x.val := by decide +kernel
private lemma gm6 : ∀ x y : Fin 12, n6 x.val y.val = false → x.val ≤ y.val → (x.val ≠ y.val ∨ 2 ≤ p6 x.val) → y.val ∈ g6 x.val := by decide +kernel
private lemma am6 : ∀ x : Fin 12, x.val ∈ a6 := by decide +kernel
private lemma ao6 : AutsValid 12 p6 n6 x6 := by decide +kernel
private lemma r0c6 : ∀ v0 : Fin 12, ∃ σ ∈ x6, σ.getD v0.val 0 ∈ r6 := by decide +kernel
private lemma u1c6 : ∀ v0 : Fin 12, v0.val ∈ r6 → ∀ v1 : Fin 12, n6 v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ p6 v0.val) → ∃ σ ∈ x6, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ u6 v0.val := by decide +kernel
private lemma w2c6 : W2Spec 12 p6 n6 r6 u6 w6 x6 := w2c_of_check (by decide +kernel)
private lemma sL6 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 12 p6 n6 m Pm c) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (l6 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (lm6 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (cap2_of_vc hv ha'.ne)) h
private lemma sH6 {m Pm ad : ℕ} {tL : List ℕ} {c : Fin m → ℕ} (hv : ValidCol 12 p6 n6 m Pm c) (ht : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (g6 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) (h1 : ad ≤ s := by decide) (h2 : s < k := by decide) (h3 : tL.getD s 0 = tL.getD k 0 := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (gm6 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (ht ⟨s,hs⟩ ⟨k,hk⟩ h1 h2 h3) (cap2_of_vc hv ha'.ne)) h
private lemma sA6 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 12 p6 n6 m Pm c) (k : ℕ) {p : ℕ → Bool} (h : A p a6 = false) (hk : k < m := by decide) : p (c ⟨k,hk⟩) = false :=
  anyF (am6 ⟨c ⟨k,hk⟩,hv.1 _⟩) h
private def m7 : ℕ := 0xb1f00c9911c54838254c9410328059521341a10461915172e0a4
private def q7 (i : ℕ) : ℕ := (if i.ble 10 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then 0 else 1) else 2) else (if i.ble 4 then (if i.ble 3 then 3 else 4) else 5)) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then 6 else 7) else 8) else (if i.ble 9 then 9 else 10))) else (if i.ble 15 then (if i.ble 13 then (if i.ble 12 then (if i.ble 11 then 11 else 12) else 13) else (if i.ble 14 then 7 else 9)) else (if i.ble 18 then (if i.ble 17 then (if i.ble 16 then 1 else 6) else 3) else (if i.ble 19 then 4 else 0))))
private def p7 (i : ℕ) : ℕ := (if i.ble 6 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then 2 else 2) else (if i.ble 2 then 1 else 2)) else (if i.ble 5 then (if i.ble 4 then 2 else 1) else 2)) else (if i.ble 10 then (if i.ble 8 then (if i.ble 7 then 2 else 1) else (if i.ble 9 then 2 else 1)) else (if i.ble 12 then (if i.ble 11 then 1 else 1) else 1)))
private def n7 (i j : ℕ) : Bool := (if i.ble 6 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then (j==6||j==7||j==8||j==9||j==10) else (j==2||j==4||j==7||j==10||j==11)) else (if i.ble 2 then (j==1||j==3||j==6||j==8) else (j==2||j==5||j==7||j==9||j==13))) else (if i.ble 5 then (if i.ble 4 then (j==1||j==5||j==8||j==9||j==12) else (j==3||j==4||j==6||j==10)) else (j==0||j==2||j==5||j==11||j==12||j==13))) else (if i.ble 10 then (if i.ble 8 then (if i.ble 7 then (j==0||j==1||j==3||j==12) else (j==0||j==2||j==4||j==11||j==13)) else (if i.ble 9 then (j==0||j==3||j==4||j==11) else (j==0||j==1||j==5||j==12||j==13))) else (if i.ble 12 then (if i.ble 11 then (j==1||j==6||j==8||j==9) else (j==4||j==6||j==7||j==10)) else (j==3||j==6||j==8||j==10))))
private def l7 (i : ℕ) : List ℕ := (if i.ble 6 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then [0,1,2,3,4,5,11,12,13] else [0,1,3,5,6,8,9,12,13]) else (if i.ble 2 then [0,4,5,7,9,10,11,12,13] else [0,1,3,4,6,8,10,11,12])) else (if i.ble 5 then (if i.ble 4 then [0,2,3,4,6,7,10,11,13] else [0,1,2,7,8,9,11,12,13]) else [1,3,4,6,7,8,9,10])) else (if i.ble 10 then (if i.ble 8 then (if i.ble 7 then [2,4,5,6,7,8,9,10,11,13] else [1,3,5,6,7,9,10,12]) else (if i.ble 9 then [1,2,5,6,7,8,9,10,12,13] else [2,3,4,6,7,8,9,11])) else (if i.ble 12 then (if i.ble 11 then [0,2,3,4,5,7,10,12,13] else [0,1,2,3,5,8,9,11,13]) else [0,1,2,4,5,7,9,11,12])))
private def g7 (i : ℕ) : List ℕ := (if i.ble 6 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then [0,1,2,3,4,5,11,12,13] else [1,3,5,6,8,9,12,13]) else (if i.ble 2 then [4,5,7,9,10,11,12,13] else [3,4,6,8,10,11,12])) else (if i.ble 5 then (if i.ble 4 then [4,6,7,10,11,13] else [7,8,9,11,12,13]) else [6,7,8,9,10])) else (if i.ble 10 then (if i.ble 8 then (if i.ble 7 then [7,8,9,10,11,13] else [9,10,12]) else (if i.ble 9 then [9,10,12,13] else [11])) else (if i.ble 12 then (if i.ble 11 then [12,13] else [13]) else [])))
private def a7 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
private def r7 : List ℕ := [0,1,2,3,6,7,8,11,13]
private def u7 (i : ℕ) : List ℕ := (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then (if i.beq 0 then [0,1,2,3,11,13] else []) else (if i.beq 1 then [0,1,3,5,6,8,9,12,13] else [])) else (if i.ble 2 then (if i.beq 2 then [0,4,5,7,9,10,11,12,13] else []) else (if i.beq 3 then [0,1,3,6,8,11] else []))) else (if i.ble 7 then (if i.ble 6 then (if i.beq 6 then [1,3,6,7,8] else []) else (if i.beq 7 then [2,4,5,6,7,8,9,10,11,13] else [])) else (if i.ble 8 then (if i.beq 8 then [1,3,5,6,7,9,10,12] else []) else (if i.ble 11 then (if i.beq 11 then [0,2,3,4,5,7,10,12,13] else []) else (if i.beq 13 then [0,1,2,7,11] else [])))))
private def w7 (i j : ℕ) : List ℕ := let fb := (l7 i).filter (fun w => !(n7 j w) && (!(j.beq w) || (1).blt (p7 j))); (if i.ble 3 then (if i.ble 0 then (if i.beq 0 then (if j.ble 3 then (if j.ble 0 then (if j.beq 0 then [0,1,2,3,11,13] else fb) else (if j.beq 3 then [0,1,3,11] else fb)) else (if j.ble 6 then (if j.beq 6 then [1,3] else fb) else (if j.beq 13 then [0,1,2,11] else fb))) else fb) else (if i.beq 3 then (if j.ble 3 then (if j.ble 0 then (if j.beq 0 then [0,1,3,11] else fb) else (if j.beq 3 then [0,1,3,6,8,11] else fb)) else (if j.ble 6 then (if j.beq 6 then [1,3,6,8] else fb) else (if j.beq 13 then [0,1,11] else fb))) else fb)) else (if i.ble 6 then (if i.beq 6 then (if j.ble 3 then (if j.ble 0 then (if j.beq 0 then [1,3] else fb) else (if j.beq 3 then [1,3,6,8] else fb)) else (if j.ble 6 then (if j.beq 6 then [1,3,6,7,8] else fb) else (if j.beq 13 then [1,7] else fb))) else fb) else (if i.beq 13 then (if j.ble 3 then (if j.ble 0 then (if j.beq 0 then [0,1,2,11] else fb) else (if j.beq 3 then [0,1,11] else fb)) else (if j.ble 6 then (if j.beq 6 then [1,7] else fb) else (if j.beq 13 then [0,1,2,7,11] else fb))) else fb)))
private def x7 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13],[0,4,5,3,1,2,6,9,10,7,8,12,11,13]]
private lemma lt7 : ∀ v : Fin 21, q7 v.val < 14 := by decide +kernel
private lemma cc7 : ∀ x : Fin 14, (Finset.univ.filter (fun v : Fin 21 => q7 v.val = x.val)).card ≤ p7 x.val := by decide +kernel
private lemma ca7 : ∀ u v : Fin 21, u ≠ v → ¬ (triGraph 21 m7).Adj u v → n7 (q7 u.val) (q7 v.val) = false := by decide +kernel
private lemma lm7 : ∀ x y : Fin 14, n7 x.val y.val = false → (x.val ≠ y.val ∨ 2 ≤ p7 x.val) → y.val ∈ l7 x.val := by decide +kernel
private lemma gm7 : ∀ x y : Fin 14, n7 x.val y.val = false → x.val ≤ y.val → (x.val ≠ y.val ∨ 2 ≤ p7 x.val) → y.val ∈ g7 x.val := by decide +kernel
private lemma am7 : ∀ x : Fin 14, x.val ∈ a7 := by decide +kernel
private lemma ao7 : AutsValid 14 p7 n7 x7 := by decide +kernel
private lemma r0c7 : ∀ v0 : Fin 14, ∃ σ ∈ x7, σ.getD v0.val 0 ∈ r7 := by decide +kernel
private lemma u1c7 : ∀ v0 : Fin 14, v0.val ∈ r7 → ∀ v1 : Fin 14, n7 v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ p7 v0.val) → ∃ σ ∈ x7, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ u7 v0.val := by decide +kernel
private lemma w2c7 : W2Spec 14 p7 n7 r7 u7 w7 x7 := w2c_of_check (by decide +kernel)
private lemma sL7 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 14 p7 n7 m Pm c) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (l7 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (lm7 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (cap2_of_vc hv ha'.ne)) h
private lemma sH7 {m Pm ad : ℕ} {tL : List ℕ} {c : Fin m → ℕ} (hv : ValidCol 14 p7 n7 m Pm c) (ht : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (g7 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) (h1 : ad ≤ s := by decide) (h2 : s < k := by decide) (h3 : tL.getD s 0 = tL.getD k 0 := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (gm7 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (ht ⟨s,hs⟩ ⟨k,hk⟩ h1 h2 h3) (cap2_of_vc hv ha'.ne)) h
private lemma sA7 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 14 p7 n7 m Pm c) (k : ℕ) {p : ℕ → Bool} (h : A p a7 = false) (hk : k < m := by decide) : p (c ⟨k,hk⟩) = false :=
  anyF (am7 ⟨c ⟨k,hk⟩,hv.1 _⟩) h
private theorem o0_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 a c&&(e2 a b c&&(A (fun d=>b.ble d&&(b2 n1 a b d&&(e3 a b c d&&(A (fun e=>b.ble e&&(c.ble e&&(b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b.ble f&&(c.ble f&&(d.ble f&&(b4 n1 a b c d f&&(e5 a b c d e f&&(A (fun g=>b.ble g&&(c.ble g&&(d.ble g&&(e.ble g&&(b5 n1 a b c d e g&&(e6 a b c d e f g&&true)))))) (g1 f))))))) (g1 e)))))) (g1 d))))) (g1 c)))) (g1 b))) (l1 a)) (r1) = false := by decide +kernel
private lemma o0_b : Blk 7 0x1fffff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [0,0,0,0,0,0,0] lt1 cc1 ca1 ao1 r0c1 e he
  exact Bool.noConfusion (e6P hv c1_1 (B5 hv 0 1 2 3 4 6 (tP ht 4 6 (tP ht 3 6 (tP ht 2 6 (tP ht 1 6 (sH1 hv ht 5 6 (e5P hv c1_1 (B4 hv 0 1 2 3 5 (tP ht 3 5 (tP ht 2 5 (tP ht 1 5 (sH1 hv ht 4 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (tP ht 2 4 (tP ht 1 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 0 1 3 (tP ht 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 0 2 (sH1 hv ht 1 2 (e1P hv c1_1 (sL1 hv 0 1 (anyF m0 (o0_c)))))))))))))))))))))))))))))
private theorem o1_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 b c&&(e2 a b c&&(A (fun d=>b2 n1 a b d&&(e3 a b c d&&(A (fun e=>c.ble e&&(b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>c.ble f&&(d.ble f&&(b4 n1 a b c d f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b5 n1 c d e f g h&&(e7 a b c d e f g h&&(A (fun i=>b3 n1 b g h i&&(e8 a b c d e f g h i&&(A (fun j=>i.ble j&&(b3 n1 b g h j&&(e9 a b c d e f g h i j&&true))) (l1 a)))) (l1 a)))) (l1 a)))) (l1 b)))))) (g1 e))))) (g1 d)))) (g1 c)))) (l1 a))) (u1 a)) (r1) = false := by decide +kernel
private lemma o1_b : Blk 10 0xc3c3fbf7fff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [2,3,1,1,1,1,2,3,0,0] lt1 cc1 ca1 ao1 r0c1 u1c1 e he
  exact Bool.noConfusion (e9P hv c1_1 (B3 hv 1 6 7 9 (tP ht 8 9 (sL1 hv 0 9 (e8P hv c1_1 (B3 hv 1 6 7 8 (sL1 hv 0 8 (e7P hv c1_1 (B5 hv 2 3 4 5 6 7 (sL1 hv 0 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 1 6 (e5P hv c1_1 (B4 hv 0 1 2 3 5 (tP ht 3 5 (tP ht 2 5 (sH1 hv ht 4 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (tP ht 2 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 0 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 1 2 (sL1 hv 0 2 (e1P hv c1_1 (anyF m1 (anyF m0 (o1_c))))))))))))))))))))))))))))))))
private theorem o2_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 a c&&(e2 a b c&&(A (fun d=>b.ble d&&(b2 n1 a b d&&(e3 a b c d&&(A (fun e=>b.ble e&&(c.ble e&&(b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b3 n1 c d e f&&(e5 a b c d e f&&(A (fun g=>f.ble g&&(b3 n1 c d e g&&(e6 a b c d e f g&&(A (fun h=>f.ble h&&(g.ble h&&(b3 n1 c d e h&&(e7 a b c d e f g h&&(A (fun i=>f.ble i&&(g.ble i&&(h.ble i&&(b3 n1 c d e i&&(e8 a b c d e f g h i&&true))))) (l1 b)))))) (l1 b))))) (l1 b)))) (l1 b)))))) (g1 d))))) (g1 c)))) (g1 b))) (l1 a)) (r1) = false := by decide +kernel
private lemma o2_b : Blk 9 0x1e3cf7bff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [0,1,1,1,1,0,0,0,0] lt1 cc1 ca1 ao1 r0c1 e he
  exact Bool.noConfusion (e8P hv c1_1 (B3 hv 2 3 4 8 (tP ht 7 8 (tP ht 6 8 (tP ht 5 8 (sL1 hv 1 8 (e7P hv c1_1 (B3 hv 2 3 4 7 (tP ht 6 7 (tP ht 5 7 (sL1 hv 1 7 (e6P hv c1_1 (B3 hv 2 3 4 6 (tP ht 5 6 (sL1 hv 1 6 (e5P hv c1_1 (B3 hv 2 3 4 5 (sL1 hv 1 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (tP ht 2 4 (tP ht 1 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 0 1 3 (tP ht 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 0 2 (sH1 hv ht 1 2 (e1P hv c1_1 (sL1 hv 0 1 (anyF m0 (o2_c))))))))))))))))))))))))))))))))))
private theorem o3_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 b c&&(e2 a b c&&(A (fun d=>b2 n1 a b d&&(e3 a b c d&&(A (fun e=>c.ble e&&(b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>c.ble f&&(d.ble f&&(b4 n1 a b c d f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b3 n1 d e f h&&(e7 a b c d e f g h&&(A (fun i=>b2 n1 g h i&&(e8 a b c d e f g h i&&(A (fun j=>i.ble j&&(b2 n1 g h j&&(e9 a b c d e f g h i j&&(A (fun k=>i.ble k&&(j.ble k&&(b2 n1 g h k&&(e10 a b c d e f g h i j k&&true)))) (l1 b))))) (l1 b)))) (l1 b)))) (l1 c)))) (l1 a)))))) (g1 e))))) (g1 d)))) (g1 c)))) (l1 a))) (u1 a)) (r1) = false := by decide +kernel
private lemma o3_b : Blk 11 0x184c2c279effff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [1,3,2,2,2,2,3,4,0,0,0] lt1 cc1 ca1 ao1 r0c1 u1c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B2 hv 6 7 10 (tP ht 9 10 (tP ht 8 10 (sL1 hv 1 10 (e9P hv c1_1 (B2 hv 6 7 9 (tP ht 8 9 (sL1 hv 1 9 (e8P hv c1_1 (B2 hv 6 7 8 (sL1 hv 1 8 (e7P hv c1_1 (B3 hv 3 4 5 7 (sL1 hv 2 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 0 6 (e5P hv c1_1 (B4 hv 0 1 2 3 5 (tP ht 3 5 (tP ht 2 5 (sH1 hv ht 4 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (tP ht 2 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 0 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 1 2 (sL1 hv 0 2 (e1P hv c1_1 (anyF m1 (anyF m0 (o3_c)))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o4_c : A (fun a=>A (fun b=>c1 p3 a b&&(A (fun c=>c2 p3 a b c&&(A (fun d=>b2 n3 b c d&&(c3 p3 a b c d&&(A (fun e=>b3 n3 b c d e&&(c4 p3 a b c d e&&(A (fun f=>d.ble f&&(b3 n3 b c e f&&(c5 p3 a b c d e f&&(A (fun g=>e.ble g&&(b4 n3 b c d f g&&(c6 p3 a b c d e f g&&(A (fun h=>b5 n3 c d e f g h&&(c7 p3 a b c d e f g h&&(A (fun i=>b4 n3 b d f h i&&(c8 p3 a b c d e f g h i&&true)) (l3 a)))) (l3 b))))) (l3 a))))) (l3 a)))) (l3 a)))) (l3 a))) (w3 a b))) (u3 a)) (r3) = false := by decide +kernel
private lemma o4_b : Blk 9 0xabfd7dfff 21 m3 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [2,5,3,4,1,4,1,2,0] lt3 cc3 ca3 ao3 r0c3 u1c3 w2c3 e he
  exact Bool.noConfusion (c8P hv (B4 hv 1 3 5 7 8 (sL3 hv 0 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL3 hv 1 7 (c6P hv (B4 hv 1 2 3 5 6 (tP ht 4 6 (sL3 hv 0 6 (c5P hv (B3 hv 1 2 4 5 (tP ht 3 5 (sL3 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL3 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL3 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o4_c))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o5_c : A (fun a=>A (fun b=>c1 p5 a b&&(A (fun c=>c2 p5 a b c&&(A (fun d=>b2 n5 b c d&&(c3 p5 a b c d&&(A (fun e=>b3 n5 b c d e&&(c4 p5 a b c d e&&(A (fun f=>b4 n5 a b c d f&&(c5 p5 a b c d e f&&(A (fun g=>b4 n5 c d e f g&&(c6 p5 a b c d e f g&&(A (fun h=>b4 n5 b e f g h&&(c7 p5 a b c d e f g h&&(A (fun i=>b4 n5 c d g h i&&(c8 p5 a b c d e f g h i&&(A (fun j=>b4 n5 c d h i j&&(c9 p5 a b c d e f g h i j&&(A (fun k=>b4 n5 c g h i k&&(c10 p5 a b c d e f g h i j k&&true)) (l5 b)))) (l5 b)))) (l5 b)))) (l5 a)))) (l5 b)))) (g5 e)))) (l5 a)))) (l5 a))) (w5 a b))) (u5 a)) (r5) = false := by decide +kernel
private lemma o5_b : Blk 11 0x38d8ecee7f7fff 21 m5 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [3,9,7,8,4,4,5,6,2,0,1] lt5 cc5 ca5 ao5 r0c5 u1c5 w2c5 e he
  exact Bool.noConfusion (c10P hv (B4 hv 2 6 7 8 10 (sL5 hv 1 10 (c9P hv (B4 hv 2 3 7 8 9 (sL5 hv 1 9 (c8P hv (B4 hv 2 3 6 7 8 (sL5 hv 1 8 (c7P hv (B4 hv 1 4 5 6 7 (sL5 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL5 hv 1 6 (c5P hv (B4 hv 0 1 2 3 5 (sH5 hv ht 4 5 (c4P hv (B3 hv 1 2 3 4 (sL5 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL5 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o5_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o6_c : A (fun a=>A (fun b=>c1 p5 a b&&(A (fun c=>c2 p5 a b c&&(A (fun d=>b2 n5 b c d&&(c3 p5 a b c d&&(A (fun e=>b3 n5 b c d e&&(c4 p5 a b c d e&&(A (fun f=>d.ble f&&(b3 n5 b c e f&&(c5 p5 a b c d e f&&(A (fun g=>e.ble g&&(b4 n5 b c d f g&&(c6 p5 a b c d e f g&&(A (fun h=>b5 n5 c d e f g h&&(c7 p5 a b c d e f g h&&(A (fun i=>b4 n5 c d f h i&&(c8 p5 a b c d e f g h i&&(A (fun j=>b5 n5 b c d f h j&&(c9 p5 a b c d e f g h i j&&(A (fun k=>b5 n5 c d f i j k&&(c10 p5 a b c d e f g h i j k&&true)) (l5 b)))) (g5 i)))) (l5 b)))) (l5 b))))) (l5 a))))) (l5 a)))) (l5 a)))) (l5 a))) (w5 a b))) (u5 a)) (r5) = false := by decide +kernel
private lemma o6_b : Blk 11 0x65daeaefd7dfff 21 m5 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [1,6,6,5,0,5,0,4,3,3,2] lt5 cc5 ca5 ao5 r0c5 u1c5 w2c5 e he
  exact Bool.noConfusion (c10P hv (B5 hv 2 3 5 8 9 10 (sL5 hv 1 10 (c9P hv (B5 hv 1 2 3 5 7 9 (sH5 hv ht 8 9 (c8P hv (B4 hv 2 3 5 7 8 (sL5 hv 1 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL5 hv 1 7 (c6P hv (B4 hv 1 2 3 5 6 (tP ht 4 6 (sL5 hv 0 6 (c5P hv (B3 hv 1 2 4 5 (tP ht 3 5 (sL5 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL5 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL5 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o6_c))))))))))))))))))))))))))))))))
private theorem o7_c : A (fun a=>A (fun b=>c1 p3 a b&&(A (fun c=>c2 p3 a b c&&(A (fun d=>b2 n3 b c d&&(c3 p3 a b c d&&(A (fun e=>b3 n3 a b c e&&(c4 p3 a b c d e&&(A (fun f=>d.ble f&&(b4 n3 a b c d f&&(c5 p3 a b c d e f&&(A (fun g=>b4 n3 b d e f g&&(c6 p3 a b c d e f g&&(A (fun h=>b4 n3 d e f g h&&(c7 p3 a b c d e f g h&&(A (fun i=>b3 n3 c g h i&&(c8 p3 a b c d e f g h i&&(A (fun j=>i.ble j&&(b3 n3 c g h j&&(c9 p3 a b c d e f g h i j&&(A (fun k=>i.ble k&&(j.ble k&&(b3 n3 c g h k&&(c10 p3 a b c d e f g h i j k&&true)))) (l3 b))))) (l3 b)))) (l3 b)))) (l3 c)))) (l3 a))))) (g3 e)))) (g3 d)))) (l3 a))) (w3 a b))) (u3 a)) (r3) = false := by decide +kernel
private lemma o7_b : Blk 11 0x18cc6c6f9dffff 21 m3 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [3,4,5,1,1,1,5,2,0,0,0] lt3 cc3 ca3 ao3 r0c3 u1c3 w2c3 e he
  exact Bool.noConfusion (c10P hv (B3 hv 2 6 7 10 (tP ht 9 10 (tP ht 8 10 (sL3 hv 1 10 (c9P hv (B3 hv 2 6 7 9 (tP ht 8 9 (sL3 hv 1 9 (c8P hv (B3 hv 2 6 7 8 (sL3 hv 1 8 (c7P hv (B4 hv 3 4 5 6 7 (sL3 hv 2 7 (c6P hv (B4 hv 1 3 4 5 6 (sL3 hv 0 6 (c5P hv (B4 hv 0 1 2 3 5 (tP ht 3 5 (sH3 hv ht 4 5 (c4P hv (B3 hv 0 1 2 4 (sH3 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL3 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o7_c))))))))))))))))))))))))))))))))))
private theorem o8_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 a c&&(e2 a b c&&(A (fun d=>b.ble d&&(b2 n1 a b d&&(e3 a b c d&&(A (fun e=>b.ble e&&(c.ble e&&(b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b.ble f&&(c.ble f&&(d.ble f&&(b4 n1 a b c d f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>g.ble h&&(b4 n1 c d e f h&&(e7 a b c d e f g h&&true))) (l1 b)))) (l1 b))))))) (g1 e)))))) (g1 d))))) (g1 c)))) (g1 b))) (l1 a)) (r1) = false := by decide +kernel
private lemma o8_b : Blk 8 0x7df7fff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [0,1,1,1,1,1,0,0] lt1 cc1 ca1 ao1 r0c1 e he
  exact Bool.noConfusion (e7P hv c1_1 (B4 hv 2 3 4 5 7 (tP ht 6 7 (sL1 hv 1 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 1 6 (e5P hv c1_1 (B4 hv 0 1 2 3 5 (tP ht 3 5 (tP ht 2 5 (tP ht 1 5 (sH1 hv ht 4 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (tP ht 2 4 (tP ht 1 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 0 1 3 (tP ht 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 0 2 (sH1 hv ht 1 2 (e1P hv c1_1 (sL1 hv 0 1 (anyF m0 (o8_c)))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o9_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n4 a c&&(e2 a b c&&(A (fun d=>b.ble d&&(b2 n4 a b d&&(e3 a b c d&&(A (fun e=>b3 n4 b c d e&&(e4 a b c d e&&(A (fun f=>b4 n4 a b c d f&&(e5 a b c d e f&&(A (fun g=>b4 n4 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b4 n4 b c d g h&&(e7 a b c d e f g h&&(A (fun i=>h.ble i&&(b4 n4 b c d g i&&(e8 a b c d e f g h i&&true))) (l4 a)))) (l4 a)))) (l4 b)))) (g4 e)))) (l4 a))))) (g4 c)))) (g4 b))) (l4 a)) (r4) = false := by decide +kernel
private lemma o9_b : Blk 9 0x4f9ff7fff 21 m4 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [2,3,3,3,1,1,2,0,0] lt4 cc4 ca4 ao4 r0c4 e he
  exact Bool.noConfusion (e8P hv c1_4 (B4 hv 1 2 3 6 8 (tP ht 7 8 (sL4 hv 0 8 (e7P hv c1_4 (B4 hv 1 2 3 6 7 (sL4 hv 0 7 (e6P hv c1_4 (B4 hv 2 3 4 5 6 (sL4 hv 1 6 (e5P hv c1_4 (B4 hv 0 1 2 3 5 (sH4 hv ht 4 5 (e4P hv c1_4 (B3 hv 1 2 3 4 (sL4 hv 0 4 (e3P hv c1_4 (B2 hv 0 1 3 (tP ht 1 3 (sH4 hv ht 2 3 (e2P hv c1_4 (B1 hv 0 2 (sH4 hv ht 1 2 (e1P hv c1_4 (sL4 hv 0 1 (anyF m0 (o9_c)))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o10_c : A (fun a=>A (fun b=>c1 p3 a b&&(A (fun c=>c2 p3 a b c&&(A (fun d=>b2 n3 b c d&&(c3 p3 a b c d&&(A (fun e=>b3 n3 b c d e&&(c4 p3 a b c d e&&(A (fun f=>b4 n3 b c d e f&&(c5 p3 a b c d e f&&(A (fun g=>b4 n3 c d e f g&&(c6 p3 a b c d e f g&&(A (fun h=>b5 n3 b c e f g h&&(c7 p3 a b c d e f g h&&(A (fun i=>b3 n3 c d e i&&(c8 p3 a b c d e f g h i&&(A (fun j=>b4 n3 b d e i j&&(c9 p3 a b c d e f g h i j&&(A (fun k=>b5 n3 b c d i j k&&(c10 p3 a b c d e f g h i j k&&true)) (l3 a)))) (l3 a)))) (l3 a)))) (l3 a)))) (l3 b)))) (l3 a)))) (l3 a)))) (l3 a))) (w3 a b))) (u3 a)) (r3) = false := by decide +kernel
private lemma o10_b : Blk 11 0x61f1b1deff7fff 21 m3 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [8,6,7,9,10,5,3,4,0,1,2] lt3 cc3 ca3 ao3 r0c3 u1c3 w2c3 e he
  exact Bool.noConfusion (c10P hv (B5 hv 1 2 3 8 9 10 (sL3 hv 0 10 (c9P hv (B4 hv 1 3 4 8 9 (sL3 hv 0 9 (c8P hv (B3 hv 2 3 4 8 (sL3 hv 0 8 (c7P hv (B5 hv 1 2 4 5 6 7 (sL3 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL3 hv 1 6 (c5P hv (B4 hv 1 2 3 4 5 (sL3 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL3 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL3 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o10_c))))))))))))))))))))))))))))))
private theorem o11_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 a c&&(e2 a b c&&(A (fun d=>b.ble d&&(b2 n1 a b d&&(e3 a b c d&&(A (fun e=>b3 n1 b c d e&&(e4 a b c d e&&(A (fun f=>e.ble f&&(b3 n1 b c d f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>g.ble h&&(b4 n1 c d e f h&&(e7 a b c d e f g h&&(A (fun i=>b3 n1 b c d i&&(e8 a b c d e f g h i&&(A (fun j=>i.ble j&&(b3 n1 b c d j&&(e9 a b c d e f g h i j&&true))) (l1 a)))) (l1 a))))) (l1 b)))) (l1 b))))) (l1 a)))) (l1 a))))) (g1 c)))) (g1 b))) (l1 a)) (r1) = false := by decide +kernel
private lemma o11_b : Blk 10 0xf0f7df3fff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [1,4,4,4,3,3,2,2,0,0] lt1 cc1 ca1 ao1 r0c1 e he
  exact Bool.noConfusion (e9P hv c1_1 (B3 hv 1 2 3 9 (tP ht 8 9 (sL1 hv 0 9 (e8P hv c1_1 (B3 hv 1 2 3 8 (sL1 hv 0 8 (e7P hv c1_1 (B4 hv 2 3 4 5 7 (tP ht 6 7 (sL1 hv 1 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 1 6 (e5P hv c1_1 (B3 hv 1 2 3 5 (tP ht 4 5 (sL1 hv 0 5 (e4P hv c1_1 (B3 hv 1 2 3 4 (sL1 hv 0 4 (e3P hv c1_1 (B2 hv 0 1 3 (tP ht 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 0 2 (sH1 hv ht 1 2 (e1P hv c1_1 (sL1 hv 0 1 (anyF m0 (o11_c))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o12_c : A (fun a=>A (fun b=>c1 p3 a b&&(A (fun c=>c2 p3 a b c&&(A (fun d=>b2 n3 b c d&&(c3 p3 a b c d&&(A (fun e=>d.ble e&&(b2 n3 b c e&&(c4 p3 a b c d e&&(A (fun f=>b3 n3 c d e f&&(c5 p3 a b c d e f&&(A (fun g=>b4 n3 b d e f g&&(c6 p3 a b c d e f g&&(A (fun h=>b5 n3 c d e f g h&&(c7 p3 a b c d e f g h&&(A (fun i=>b3 n3 b c g i&&(c8 p3 a b c d e f g h i&&(A (fun j=>b3 n3 b c f j&&(c9 p3 a b c d e f g h i j&&(A (fun k=>b3 n3 c f g k&&(c10 p3 a b c d e f g h i j k&&true)) (l3 b)))) (l3 a)))) (l3 a)))) (l3 a)))) (l3 a)))) (l3 b))))) (l3 a)))) (l3 a))) (w3 a b))) (u3 a)) (r3) = false := by decide +kernel
private lemma o12_b : Blk 11 0xcc2747fbdf9ff 21 m3 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [8,7,9,4,4,5,6,3,0,1,2] lt3 cc3 ca3 ao3 r0c3 u1c3 w2c3 e he
  exact Bool.noConfusion (c10P hv (B3 hv 2 5 6 10 (sL3 hv 1 10 (c9P hv (B3 hv 1 2 5 9 (sL3 hv 0 9 (c8P hv (B3 hv 1 2 6 8 (sL3 hv 0 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL3 hv 0 7 (c6P hv (B4 hv 1 3 4 5 6 (sL3 hv 0 6 (c5P hv (B3 hv 2 3 4 5 (sL3 hv 1 5 (c4P hv (B2 hv 1 2 4 (tP ht 3 4 (sL3 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL3 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o12_c)))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o13_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>c2 p2 a b c&&(A (fun d=>b2 n2 b c d&&(c3 p2 a b c d&&(A (fun e=>b3 n2 b c d e&&(c4 p2 a b c d e&&(A (fun f=>e.ble f&&(b3 n2 b c d f&&(c5 p2 a b c d e f&&(A (fun g=>d.ble g&&(b4 n2 b c e f g&&(c6 p2 a b c d e f g&&(A (fun h=>b5 n2 c d e f g h&&(c7 p2 a b c d e f g h&&(A (fun i=>b2 n2 b h i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b3 n2 a b h j&&(c9 p2 a b c d e f g h i j&&(A (fun k=>b2 n2 b h k&&(c10 p2 a b c d e f g h i j k&&true)) (l2 a)))) (g2 i)))) (l2 a)))) (l2 b))))) (l2 a))))) (l2 a)))) (l2 a)))) (l2 a))) (w2 a b))) (u2 a)) (r2) = false := by decide +kernel
private lemma o13_b : Blk 11 0x1078383fdbbfff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [4,6,5,2,3,3,2,4,0,0,1] lt2 cc2 ca2 ao2 r0c2 u1c2 w2c2 e he
  exact Bool.noConfusion (c10P hv (B2 hv 1 7 10 (sL2 hv 0 10 (c9P hv (B3 hv 0 1 7 9 (sH2 hv ht 8 9 (c8P hv (B2 hv 1 7 8 (sL2 hv 0 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL2 hv 1 7 (c6P hv (B4 hv 1 2 4 5 6 (tP ht 3 6 (sL2 hv 0 6 (c5P hv (B3 hv 1 2 3 5 (tP ht 4 5 (sL2 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL2 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL2 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o13_c))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o14_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>c2 p2 a b c&&(A (fun d=>b2 n2 b c d&&(c3 p2 a b c d&&(A (fun e=>b3 n2 a b c e&&(c4 p2 a b c d e&&(A (fun f=>b4 n2 b c d e f&&(c5 p2 a b c d e f&&(A (fun g=>b4 n2 c d e f g&&(c6 p2 a b c d e f g&&(A (fun h=>b4 n2 c d e g h&&(c7 p2 a b c d e f g h&&(A (fun i=>b4 n2 b c g h i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b5 n2 a b c g h j&&(c9 p2 a b c d e f g h i j&&(A (fun k=>b5 n2 b c g i j k&&(c10 p2 a b c d e f g h i j k&&true)) (l2 a)))) (g2 i)))) (l2 a)))) (l2 b)))) (l2 b)))) (l2 a)))) (g2 d)))) (l2 a))) (w2 a b))) (u2 a)) (r2) = false := by decide +kernel
private lemma o14_b : Blk 11 0x68fc7c7bdf7fff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [5,7,7,1,1,0,6,4,3,3,2] lt2 cc2 ca2 ao2 r0c2 u1c2 w2c2 e he
  exact Bool.noConfusion (c10P hv (B5 hv 1 2 6 8 9 10 (sL2 hv 0 10 (c9P hv (B5 hv 0 1 2 6 7 9 (sH2 hv ht 8 9 (c8P hv (B4 hv 1 2 6 7 8 (sL2 hv 0 8 (c7P hv (B4 hv 2 3 4 6 7 (sL2 hv 1 7 (c6P hv (B4 hv 2 3 4 5 6 (sL2 hv 1 6 (c5P hv (B4 hv 1 2 3 4 5 (sL2 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH2 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL2 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o14_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o15_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>c2 p2 a b c&&(A (fun d=>b2 n2 b c d&&(c3 p2 a b c d&&(A (fun e=>b3 n2 a b c e&&(c4 p2 a b c d e&&(A (fun f=>b4 n2 b c d e f&&(c5 p2 a b c d e f&&(A (fun g=>b4 n2 c d e f g&&(c6 p2 a b c d e f g&&(A (fun h=>b4 n2 b d e g h&&(c7 p2 a b c d e f g h&&(A (fun i=>b4 n2 b c g h i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b5 n2 a b c g h j&&(c9 p2 a b c d e f g h i j&&(A (fun k=>b5 n2 b c g i j k&&(c10 p2 a b c d e f g h i j k&&true)) (l2 a)))) (g2 i)))) (l2 a)))) (l2 a)))) (l2 b)))) (l2 a)))) (g2 d)))) (l2 a))) (w2 a b))) (u2 a)) (r2) = false := by decide +kernel
private lemma o15_b : Blk 11 0x68fc7c7b7f7fff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [5,7,6,1,1,0,5,4,3,3,2] lt2 cc2 ca2 ao2 r0c2 u1c2 w2c2 e he
  exact Bool.noConfusion (c10P hv (B5 hv 1 2 6 8 9 10 (sL2 hv 0 10 (c9P hv (B5 hv 0 1 2 6 7 9 (sH2 hv ht 8 9 (c8P hv (B4 hv 1 2 6 7 8 (sL2 hv 0 8 (c7P hv (B4 hv 1 3 4 6 7 (sL2 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL2 hv 1 6 (c5P hv (B4 hv 1 2 3 4 5 (sL2 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH2 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL2 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o15_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o16_c : A (fun a=>A (fun b=>c1 p5 a b&&(A (fun c=>c2 p5 a b c&&(A (fun d=>b2 n5 b c d&&(c3 p5 a b c d&&(A (fun e=>b3 n5 a b c e&&(c4 p5 a b c d e&&(A (fun f=>b3 n5 c d e f&&(c5 p5 a b c d e f&&(A (fun g=>b4 n5 b d e f g&&(c6 p5 a b c d e f g&&(A (fun h=>b5 n5 c d e f g h&&(c7 p5 a b c d e f g h&&(A (fun i=>b4 n5 c f g h i&&(c8 p5 a b c d e f g h i&&(A (fun j=>b5 n5 b c f g h j&&(c9 p5 a b c d e f g h i j&&(A (fun k=>b5 n5 c f g i j k&&(c10 p5 a b c d e f g h i j k&&true)) (l5 b)))) (g5 i)))) (l5 b)))) (l5 b)))) (l5 a)))) (l5 a)))) (g5 d)))) (l5 a))) (w5 a b))) (u5 a)) (r5) = false := by decide +kernel
private lemma o16_b : Blk 11 0x6cde6e6fddf7ff 21 m5 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [0,5,6,1,1,5,6,4,3,3,2] lt5 cc5 ca5 ao5 r0c5 u1c5 w2c5 e he
  exact Bool.noConfusion (c10P hv (B5 hv 2 5 6 8 9 10 (sL5 hv 1 10 (c9P hv (B5 hv 1 2 5 6 7 9 (sH5 hv ht 8 9 (c8P hv (B4 hv 2 5 6 7 8 (sL5 hv 1 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL5 hv 1 7 (c6P hv (B4 hv 1 3 4 5 6 (sL5 hv 0 6 (c5P hv (B3 hv 2 3 4 5 (sL5 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH5 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL5 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o16_c))))))))))))))))))))))))))))))
private theorem o17_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>e2 a b c&&(A (fun d=>b2 n1 b c d&&(e3 a b c d&&(A (fun e=>b3 n1 b c d e&&(e4 a b c d e&&(A (fun f=>b4 n1 a b c d f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b3 n1 b c d h&&(e7 a b c d e f g h&&(A (fun i=>b4 n1 a b c d i&&(e8 a b c d e f g h i&&(A (fun j=>b5 n1 c e f h i j&&(e9 a b c d e f g h i j&&(A (fun k=>b4 n1 b c h i k&&(e10 a b c d e f g h i j k&&true)) (l1 a)))) (l1 b)))) (g1 h)))) (l1 a)))) (l1 b)))) (g1 e)))) (l1 a)))) (l1 a))) (w1 a b))) (u1 a)) (r1) = false := by decide +kernel
private lemma o17_b : Blk 11 0x30fb68f1ff7fff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [4,7,7,5,1,1,0,3,3,6,2] lt1 cc1 ca1 ao1 r0c1 u1c1 w2c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B4 hv 1 2 7 8 10 (sL1 hv 0 10 (e9P hv c1_1 (B5 hv 2 4 5 7 8 9 (sL1 hv 1 9 (e8P hv c1_1 (B4 hv 0 1 2 3 8 (sH1 hv ht 7 8 (e7P hv c1_1 (B3 hv 1 2 3 7 (sL1 hv 0 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 1 6 (e5P hv c1_1 (B4 hv 0 1 2 3 5 (sH1 hv ht 4 5 (e4P hv c1_1 (B3 hv 1 2 3 4 (sL1 hv 0 4 (e3P hv c1_1 (B2 hv 1 2 3 (sL1 hv 0 3 (e2P hv c1_1 (anyF m2 (e1P hv c1_1 (anyF m1 (anyF m0 (o17_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o18_c : A (fun a=>A (fun b=>c1 p5 a b&&(A (fun c=>c2 p5 a b c&&(A (fun d=>b2 n5 b c d&&(c3 p5 a b c d&&(A (fun e=>b3 n5 a b c e&&(c4 p5 a b c d e&&(A (fun f=>b4 n5 b c d e f&&(c5 p5 a b c d e f&&(A (fun g=>b4 n5 c d e f g&&(c6 p5 a b c d e f g&&(A (fun h=>b4 n5 b d e g h&&(c7 p5 a b c d e f g h&&(A (fun i=>b4 n5 b c g h i&&(c8 p5 a b c d e f g h i&&(A (fun j=>b5 n5 a b c g h j&&(c9 p5 a b c d e f g h i j&&(A (fun k=>b5 n5 b c h i j k&&(c10 p5 a b c d e f g h i j k&&true)) (l5 a)))) (g5 i)))) (l5 a)))) (l5 a)))) (l5 a)))) (l5 a)))) (g5 d)))) (l5 a))) (w5 a b))) (u5 a)) (r5) = false := by decide +kernel
private lemma o18_b : Blk 11 0x70fc7c7b7effff 21 m5 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [8,6,7,1,1,0,5,4,3,3,2] lt5 cc5 ca5 ao5 r0c5 u1c5 w2c5 e he
  exact Bool.noConfusion (c10P hv (B5 hv 1 2 7 8 9 10 (sL5 hv 0 10 (c9P hv (B5 hv 0 1 2 6 7 9 (sH5 hv ht 8 9 (c8P hv (B4 hv 1 2 6 7 8 (sL5 hv 0 8 (c7P hv (B4 hv 1 3 4 6 7 (sL5 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL5 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL5 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH5 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL5 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o18_c))))))))))))))))))))))))))))))
private theorem o19_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>e2 a b c&&(A (fun d=>b2 n1 b c d&&(e3 a b c d&&(A (fun e=>b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b4 n1 b c d e f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b4 n1 c d e g h&&(e7 a b c d e f g h&&(A (fun i=>b3 n1 c g h i&&(e8 a b c d e f g h i&&(A (fun j=>b4 n1 b g h i j&&(e9 a b c d e f g h i j&&(A (fun k=>j.ble k&&(b4 n1 b g h i k&&(e10 a b c d e f g h i j k&&true))) (l1 a)))) (l1 a)))) (l1 a)))) (l1 a)))) (l1 b)))) (l1 a)))) (g1 d)))) (l1 a))) (w1 a b))) (u1 a)) (r1) = false := by decide +kernel
private lemma o19_b : Blk 11 0x387c3c5bbf7fff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [5,4,7,3,3,2,5,6,0,1,1] lt1 cc1 ca1 ao1 r0c1 u1c1 w2c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B4 hv 1 6 7 8 10 (tP ht 9 10 (sL1 hv 0 10 (e9P hv c1_1 (B4 hv 1 6 7 8 9 (sL1 hv 0 9 (e8P hv c1_1 (B3 hv 2 6 7 8 (sL1 hv 0 8 (e7P hv c1_1 (B4 hv 2 3 4 6 7 (sL1 hv 0 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 1 6 (e5P hv c1_1 (B4 hv 1 2 3 4 5 (sL1 hv 0 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 1 2 3 (sL1 hv 0 3 (e2P hv c1_1 (anyF m2 (e1P hv c1_1 (anyF m1 (anyF m0 (o19_c)))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o20_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 b c&&(e2 a b c&&(A (fun d=>b2 n1 a b d&&(e3 a b c d&&(A (fun e=>c.ble e&&(b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b3 n1 c d e f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b3 n1 d e g h&&(e7 a b c d e f g h&&(A (fun i=>b3 n1 b f h i&&(e8 a b c d e f g h i&&(A (fun j=>b4 n1 b f h i j&&(e9 a b c d e f g h i j&&(A (fun k=>j.ble k&&(b4 n1 b f h i k&&(e10 a b c d e f g h i j k&&true))) (l1 a)))) (l1 a)))) (l1 a)))) (l1 c)))) (l1 a)))) (l1 b))))) (g1 d)))) (g1 c)))) (l1 a))) (u1 a)) (r1) = false := by decide +kernel
private lemma o20_b : Blk 11 0x347a3a3b9efbff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [5,6,3,3,3,5,2,4,0,1,1] lt1 cc1 ca1 ao1 r0c1 u1c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B4 hv 1 5 7 8 10 (tP ht 9 10 (sL1 hv 0 10 (e9P hv c1_1 (B4 hv 1 5 7 8 9 (sL1 hv 0 9 (e8P hv c1_1 (B3 hv 1 5 7 8 (sL1 hv 0 8 (e7P hv c1_1 (B3 hv 3 4 6 7 (sL1 hv 2 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 0 6 (e5P hv c1_1 (B3 hv 2 3 4 5 (sL1 hv 1 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (tP ht 2 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 0 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 1 2 (sL1 hv 0 2 (e1P hv c1_1 (anyF m1 (anyF m0 (o20_c)))))))))))))))))))))))))))))))))
private theorem o21_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>c2 p2 a b c&&(A (fun d=>b2 n2 b c d&&(c3 p2 a b c d&&(A (fun e=>b3 n2 a b c e&&(c4 p2 a b c d e&&(A (fun f=>d.ble f&&(b4 n2 a b c d f&&(c5 p2 a b c d e f&&(A (fun g=>b4 n2 c d e f g&&(c6 p2 a b c d e f g&&(A (fun h=>b3 n2 b c g h&&(c7 p2 a b c d e f g h&&(A (fun i=>b4 n2 b c g h i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b4 n2 d e f i j&&(c9 p2 a b c d e f g h i j&&(A (fun k=>b3 n2 b g h k&&(c10 p2 a b c d e f g h i j k&&true)) (l2 a)))) (l2 b)))) (l2 a)))) (l2 a)))) (l2 b))))) (g2 e)))) (g2 d)))) (l2 a))) (w2 a b))) (u2 a)) (r2) = false := by decide +kernel
private lemma o21_b : Blk 11 0x1873ac78ff7fff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [5,7,6,3,3,3,5,0,2,4,1] lt2 cc2 ca2 ao2 r0c2 u1c2 w2c2 e he
  exact Bool.noConfusion (c10P hv (B3 hv 1 6 7 10 (sL2 hv 0 10 (c9P hv (B4 hv 3 4 5 8 9 (sL2 hv 1 9 (c8P hv (B4 hv 1 2 6 7 8 (sL2 hv 0 8 (c7P hv (B3 hv 1 2 6 7 (sL2 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL2 hv 1 6 (c5P hv (B4 hv 0 1 2 3 5 (tP ht 3 5 (sH2 hv ht 4 5 (c4P hv (B3 hv 0 1 2 4 (sH2 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL2 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o21_c)))))))))))))))))))))))))))))))
private theorem o22_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 b c&&(e2 a b c&&(A (fun d=>b2 n1 a b d&&(e3 a b c d&&(A (fun e=>c.ble e&&(b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b3 n1 c d e f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>g.ble h&&(b4 n1 c d e f h&&(e7 a b c d e f g h&&(A (fun i=>b4 n1 b f g h i&&(e8 a b c d e f g h i&&(A (fun j=>i.ble j&&(b4 n1 b f g h j&&(e9 a b c d e f g h i j&&true))) (l1 a)))) (l1 a))))) (l1 b)))) (l1 b)))) (l1 a))))) (g1 d)))) (g1 c)))) (l1 a))) (u1 a)) (r1) = false := by decide +kernel
private lemma o22_b : Blk 10 0xe3e37df77ff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [2,3,1,1,1,3,2,2,0,0] lt1 cc1 ca1 ao1 r0c1 u1c1 e he
  exact Bool.noConfusion (e9P hv c1_1 (B4 hv 1 5 6 7 9 (tP ht 8 9 (sL1 hv 0 9 (e8P hv c1_1 (B4 hv 1 5 6 7 8 (sL1 hv 0 8 (e7P hv c1_1 (B4 hv 2 3 4 5 7 (tP ht 6 7 (sL1 hv 1 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 1 6 (e5P hv c1_1 (B3 hv 2 3 4 5 (sL1 hv 0 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (tP ht 2 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 0 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 1 2 (sL1 hv 0 2 (e1P hv c1_1 (anyF m1 (anyF m0 (o22_c)))))))))))))))))))))))))))))))
private theorem o23_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 a c&&(e2 a b c&&(A (fun d=>b.ble d&&(b2 n1 a b d&&(e3 a b c d&&(A (fun e=>b.ble e&&(c.ble e&&(b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b3 n1 c d e f&&(e5 a b c d e f&&(A (fun g=>f.ble g&&(b3 n1 c d e g&&(e6 a b c d e f g&&(A (fun h=>f.ble h&&(g.ble h&&(b3 n1 c d e h&&(e7 a b c d e f g h&&(A (fun i=>b3 n1 f g h i&&(e8 a b c d e f g h i&&(A (fun j=>i.ble j&&(b3 n1 f g h j&&(e9 a b c d e f g h i j&&(A (fun k=>i.ble k&&(j.ble k&&(b3 n1 f g h k&&(e10 a b c d e f g h i j k&&true)))) (l1 a))))) (l1 a)))) (l1 a)))))) (l1 b))))) (l1 b)))) (l1 b)))))) (g1 d))))) (g1 c)))) (g1 b))) (l1 a)) (r1) = false := by decide +kernel
private lemma o23_b : Blk 11 0x1c2e1e13cf7bff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [2,0,0,0,0,2,2,2,1,1,1] lt1 cc1 ca1 ao1 r0c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B3 hv 5 6 7 10 (tP ht 9 10 (tP ht 8 10 (sL1 hv 0 10 (e9P hv c1_1 (B3 hv 5 6 7 9 (tP ht 8 9 (sL1 hv 0 9 (e8P hv c1_1 (B3 hv 5 6 7 8 (sL1 hv 0 8 (e7P hv c1_1 (B3 hv 2 3 4 7 (tP ht 6 7 (tP ht 5 7 (sL1 hv 1 7 (e6P hv c1_1 (B3 hv 2 3 4 6 (tP ht 5 6 (sL1 hv 1 6 (e5P hv c1_1 (B3 hv 2 3 4 5 (sL1 hv 1 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (tP ht 2 4 (tP ht 1 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 0 1 3 (tP ht 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 0 2 (sH1 hv ht 1 2 (e1P hv c1_1 (sL1 hv 0 1 (anyF m0 (o23_c))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o24_c : A (fun a=>A (fun b=>c1 p3 a b&&(A (fun c=>c2 p3 a b c&&(A (fun d=>b2 n3 b c d&&(c3 p3 a b c d&&(A (fun e=>b3 n3 b c d e&&(c4 p3 a b c d e&&(A (fun f=>d.ble f&&(b3 n3 b c e f&&(c5 p3 a b c d e f&&(A (fun g=>e.ble g&&(b4 n3 b c d f g&&(c6 p3 a b c d e f g&&(A (fun h=>b4 n3 d e f g h&&(c7 p3 a b c d e f g h&&(A (fun i=>b5 n3 d e f g h i&&(c8 p3 a b c d e f g h i&&true)) (l3 b)))) (l3 c))))) (l3 a))))) (l3 a)))) (l3 a)))) (l3 a))) (w3 a b))) (u3 a)) (r3) = false := by decide +kernel
private lemma o24_b : Blk 9 0xfaf97dfff 21 m3 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [4,1,2,3,6,3,6,0,5] lt3 cc3 ca3 ao3 r0c3 u1c3 w2c3 e he
  exact Bool.noConfusion (c8P hv (B5 hv 3 4 5 6 7 8 (sL3 hv 1 8 (c7P hv (B4 hv 3 4 5 6 7 (sL3 hv 2 7 (c6P hv (B4 hv 1 2 3 5 6 (tP ht 4 6 (sL3 hv 0 6 (c5P hv (B3 hv 1 2 4 5 (tP ht 3 5 (sL3 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL3 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL3 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o24_c))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o25_c : A (fun a=>A (fun b=>c1 p3 a b&&(A (fun c=>c2 p3 a b c&&(A (fun d=>b2 n3 b c d&&(c3 p3 a b c d&&(A (fun e=>d.ble e&&(b2 n3 b c e&&(c4 p3 a b c d e&&(A (fun f=>b3 n3 c d e f&&(c5 p3 a b c d e f&&(A (fun g=>b4 n3 c d e f g&&(c6 p3 a b c d e f g&&(A (fun h=>b3 n3 c f g h&&(c7 p3 a b c d e f g h&&(A (fun i=>b4 n3 b f g h i&&(c8 p3 a b c d e f g h i&&(A (fun j=>b5 n3 a b f g h j&&(c9 p3 a b c d e f g h i j&&(A (fun k=>b3 n3 b f h k&&(c10 p3 a b c d e f g h i j k&&true)) (l3 a)))) (g3 i)))) (l3 a)))) (l3 b)))) (l3 b)))) (l3 a))))) (l3 a)))) (l3 a))) (w3 a b))) (u3 a)) (r3) = false := by decide +kernel
private lemma o25_b : Blk 11 0x147e3e3cdf75ff 21 m3 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [5,7,3,2,2,7,4,6,0,0,1] lt3 cc3 ca3 ao3 r0c3 u1c3 w2c3 e he
  exact Bool.noConfusion (c10P hv (B3 hv 1 5 7 10 (sL3 hv 0 10 (c9P hv (B5 hv 0 1 5 6 7 9 (sH3 hv ht 8 9 (c8P hv (B4 hv 1 5 6 7 8 (sL3 hv 0 8 (c7P hv (B3 hv 2 5 6 7 (sL3 hv 1 7 (c6P hv (B4 hv 2 3 4 5 6 (sL3 hv 1 6 (c5P hv (B3 hv 2 3 4 5 (sL3 hv 0 5 (c4P hv (B2 hv 1 2 4 (tP ht 3 4 (sL3 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL3 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o25_c)))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o26_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>c2 p2 a b c&&(A (fun d=>b2 n2 b c d&&(c3 p2 a b c d&&(A (fun e=>b3 n2 b c d e&&(c4 p2 a b c d e&&(A (fun f=>e.ble f&&(b3 n2 b c d f&&(c5 p2 a b c d e f&&(A (fun g=>b4 n2 c d e f g&&(c6 p2 a b c d e f g&&(A (fun h=>b4 n2 c d e f h&&(c7 p2 a b c d e f g h&&(A (fun i=>b4 n2 c d g h i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b4 n2 c g h i j&&(c9 p2 a b c d e f g h i j&&(A (fun k=>b1 n2 g k&&(c10 p2 a b c d e f g h i j k&&true)) (l2 b)))) (l2 b)))) (l2 a)))) (l2 b)))) (l2 b))))) (l2 a)))) (l2 a)))) (l2 a))) (w2 a b))) (u2 a)) (r2) = false := by decide +kernel
private lemma o26_b : Blk 11 0x85c6cd7df3fff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [3,6,9,4,2,2,8,7,5,1,0] lt2 cc2 ca2 ao2 r0c2 u1c2 w2c2 e he
  exact Bool.noConfusion (c10P hv (B1 hv 6 10 (sL2 hv 1 10 (c9P hv (B4 hv 2 6 7 8 9 (sL2 hv 1 9 (c8P hv (B4 hv 2 3 6 7 8 (sL2 hv 0 8 (c7P hv (B4 hv 2 3 4 5 7 (sL2 hv 1 7 (c6P hv (B4 hv 2 3 4 5 6 (sL2 hv 1 6 (c5P hv (B3 hv 1 2 3 5 (tP ht 4 5 (sL2 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL2 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL2 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o26_c)))))))))))))))))))))))))))))))
private theorem o27_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>b1 n2 b c&&(c2 p2 a b c&&(A (fun d=>b2 n2 a b d&&(c3 p2 a b c d&&(A (fun e=>c.ble e&&(b3 n2 a b c e&&(c4 p2 a b c d e&&(A (fun f=>b4 n2 b c d e f&&(c5 p2 a b c d e f&&(A (fun g=>f.ble g&&(b4 n2 b c d e g&&(c6 p2 a b c d e f g&&(A (fun h=>b5 n2 c d e f g h&&(c7 p2 a b c d e f g h&&(A (fun i=>b2 n2 b h i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b3 n2 d e i j&&(c9 p2 a b c d e f g h i j&&(A (fun k=>b1 n2 b k&&(c10 p2 a b c d e f g h i j k&&true)) (l2 a)))) (l2 c)))) (l2 a)))) (l2 b))))) (l2 a)))) (l2 a))))) (g2 d)))) (g2 c)))) (l2 a))) (u2 a)) (r2) = false := by decide +kernel
private lemma o27_b : Blk 11 0x71c83fcfffff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [6,7,3,3,3,2,2,5,1,4,0] lt2 cc2 ca2 ao2 r0c2 u1c2 e he
  exact Bool.noConfusion (c10P hv (B1 hv 1 10 (sL2 hv 0 10 (c9P hv (B3 hv 3 4 8 9 (sL2 hv 2 9 (c8P hv (B2 hv 1 7 8 (sL2 hv 0 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL2 hv 1 7 (c6P hv (B4 hv 1 2 3 4 6 (tP ht 5 6 (sL2 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL2 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (tP ht 2 4 (sH2 hv ht 3 4 (c3P hv (B2 hv 0 1 3 (sH2 hv ht 2 3 (c2P hv (B1 hv 1 2 (sL2 hv 0 2 (c1P hv (anyF m1 (anyF m0 (o27_c)))))))))))))))))))))))))))))))))
private theorem o28_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 b c&&(e2 a b c&&(A (fun d=>b2 n1 a b d&&(e3 a b c d&&(A (fun e=>c.ble e&&(b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b4 n1 b c d e f&&(e5 a b c d e f&&(A (fun g=>f.ble g&&(b4 n1 b c d e g&&(e6 a b c d e f g&&(A (fun h=>b4 n1 d e f g h&&(e7 a b c d e f g h&&(A (fun i=>b3 n1 f g h i&&(e8 a b c d e f g h i&&(A (fun j=>i.ble j&&(b3 n1 f g h j&&(e9 a b c d e f g h i j&&(A (fun k=>b3 n1 c d e k&&(e10 a b c d e f g h i j k&&true)) (l1 b))))) (l1 b)))) (l1 b)))) (l1 c))))) (l1 a)))) (l1 a))))) (g1 d)))) (g1 c)))) (l1 a))) (u1 a)) (r1) = false := by decide +kernel
private lemma o28_b : Blk 11 0x3ce2e2f8fffff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [2,6,3,3,3,4,4,5,0,0,1] lt1 cc1 ca1 ao1 r0c1 u1c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B3 hv 2 3 4 10 (sL1 hv 1 10 (e9P hv c1_1 (B3 hv 5 6 7 9 (tP ht 8 9 (sL1 hv 1 9 (e8P hv c1_1 (B3 hv 5 6 7 8 (sL1 hv 1 8 (e7P hv c1_1 (B4 hv 3 4 5 6 7 (sL1 hv 2 7 (e6P hv c1_1 (B4 hv 1 2 3 4 6 (tP ht 5 6 (sL1 hv 0 6 (e5P hv c1_1 (B4 hv 1 2 3 4 5 (sL1 hv 0 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (tP ht 2 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 0 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 1 2 (sL1 hv 0 2 (e1P hv c1_1 (anyF m1 (anyF m0 (o28_c))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o29_c : A (fun a=>A (fun b=>c1 p3 a b&&(A (fun c=>c2 p3 a b c&&(A (fun d=>b2 n3 b c d&&(c3 p3 a b c d&&(A (fun e=>b3 n3 b c d e&&(c4 p3 a b c d e&&(A (fun f=>b4 n3 b c d e f&&(c5 p3 a b c d e f&&(A (fun g=>b4 n3 c d e f g&&(c6 p3 a b c d e f g&&(A (fun h=>b4 n3 c d e g h&&(c7 p3 a b c d e f g h&&(A (fun i=>b5 n3 b d e f h i&&(c8 p3 a b c d e f g h i&&(A (fun j=>b4 n3 c d f h j&&(c9 p3 a b c d e f g h i j&&(A (fun k=>b1 n3 c k&&(c10 p3 a b c d e f g h i j k&&true)) (l3 b)))) (l3 b)))) (l3 a)))) (l3 b)))) (l3 a)))) (l3 a)))) (l3 a)))) (l3 a))) (w3 a b))) (u3 a)) (r3) = false := by decide +kernel
private lemma o29_b : Blk 11 0xcaebbbdeffff 21 m3 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [4,8,9,10,5,7,2,6,3,1,0] lt3 cc3 ca3 ao3 r0c3 u1c3 w2c3 e he
  exact Bool.noConfusion (c10P hv (B1 hv 2 10 (sL3 hv 1 10 (c9P hv (B4 hv 2 3 5 7 9 (sL3 hv 1 9 (c8P hv (B5 hv 1 3 4 5 7 8 (sL3 hv 0 8 (c7P hv (B4 hv 2 3 4 6 7 (sL3 hv 1 7 (c6P hv (B4 hv 2 3 4 5 6 (sL3 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL3 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL3 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL3 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o29_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o30_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 b c&&(e2 a b c&&(A (fun d=>b2 n1 a b d&&(e3 a b c d&&(A (fun e=>c.ble e&&(b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b3 n1 c d e f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b3 n1 d e g h&&(e7 a b c d e f g h&&(A (fun i=>b3 n1 b f h i&&(e8 a b c d e f g h i&&(A (fun j=>i.ble j&&(b3 n1 b f h j&&(e9 a b c d e f g h i j&&(A (fun k=>i.ble k&&(j.ble k&&(b3 n1 b f h k&&(e10 a b c d e f g h i j k&&true)))) (l1 a))))) (l1 a)))) (l1 a)))) (l1 c)))) (l1 a)))) (l1 b))))) (g1 d)))) (g1 c)))) (l1 a))) (u1 a)) (r1) = false := by decide +kernel
private lemma o30_b : Blk 11 0x146a3a3b9efbff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [4,5,2,2,2,4,1,3,0,0,0] lt1 cc1 ca1 ao1 r0c1 u1c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B3 hv 1 5 7 10 (tP ht 9 10 (tP ht 8 10 (sL1 hv 0 10 (e9P hv c1_1 (B3 hv 1 5 7 9 (tP ht 8 9 (sL1 hv 0 9 (e8P hv c1_1 (B3 hv 1 5 7 8 (sL1 hv 0 8 (e7P hv c1_1 (B3 hv 3 4 6 7 (sL1 hv 2 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 0 6 (e5P hv c1_1 (B3 hv 2 3 4 5 (sL1 hv 1 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (tP ht 2 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 0 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 1 2 (sL1 hv 0 2 (e1P hv c1_1 (anyF m1 (anyF m0 (o30_c)))))))))))))))))))))))))))))))))))
private theorem o31_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 b c&&(e2 a b c&&(A (fun d=>b2 n1 a b d&&(e3 a b c d&&(A (fun e=>b3 n1 b c d e&&(e4 a b c d e&&(A (fun f=>e.ble f&&(b3 n1 b c d f&&(e5 a b c d e f&&(A (fun g=>e.ble g&&(f.ble g&&(b3 n1 b c d g&&(e6 a b c d e f g&&(A (fun h=>b4 n1 d e f g h&&(e7 a b c d e f g h&&(A (fun i=>b5 n1 b e f g h i&&(e8 a b c d e f g h i&&(A (fun j=>b3 n1 c d h j&&(e9 a b c d e f g h i j&&(A (fun k=>b4 n1 b c d h k&&(e10 a b c d e f g h i j k&&true)) (g1 j)))) (l1 b)))) (l1 a)))) (l1 c)))))) (l1 a))))) (l1 a)))) (l1 a)))) (g1 c)))) (l1 a))) (u1 a)) (r1) = false := by decide +kernel
private lemma o31_b : Blk 11 0x51c8ef3f87bfff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [2,5,6,6,1,1,1,4,3,0,0] lt1 cc1 ca1 ao1 r0c1 u1c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B4 hv 1 2 3 7 10 (sH1 hv ht 9 10 (e9P hv c1_1 (B3 hv 2 3 7 9 (sL1 hv 1 9 (e8P hv c1_1 (B5 hv 1 4 5 6 7 8 (sL1 hv 0 8 (e7P hv c1_1 (B4 hv 3 4 5 6 7 (sL1 hv 2 7 (e6P hv c1_1 (B3 hv 1 2 3 6 (tP ht 5 6 (tP ht 4 6 (sL1 hv 0 6 (e5P hv c1_1 (B3 hv 1 2 3 5 (tP ht 4 5 (sL1 hv 0 5 (e4P hv c1_1 (B3 hv 1 2 3 4 (sL1 hv 0 4 (e3P hv c1_1 (B2 hv 0 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 1 2 (sL1 hv 0 2 (e1P hv c1_1 (anyF m1 (anyF m0 (o31_c))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o32_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>b1 n2 a c&&(c2 p2 a b c&&(A (fun d=>b.ble d&&(b2 n2 a b d&&(c3 p2 a b c d&&(A (fun e=>b3 n2 b c d e&&(c4 p2 a b c d e&&(A (fun f=>b4 n2 b c d e f&&(c5 p2 a b c d e f&&(A (fun g=>f.ble g&&(b4 n2 b c d e g&&(c6 p2 a b c d e f g&&(A (fun h=>b3 n2 b c d h&&(c7 p2 a b c d e f g h&&(A (fun i=>b3 n2 f g h i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b3 n2 c d i j&&(c9 p2 a b c d e f g h i j&&true)) (l2 b)))) (l2 e)))) (l2 a))))) (l2 a)))) (l2 a)))) (l2 a))))) (g2 c)))) (g2 b))) (l2 a)) (r2) = false := by decide +kernel
private lemma o32_b : Blk 10 0x10ef01efffff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [4,6,6,6,2,3,3,1,5,0] lt2 cc2 ca2 ao2 r0c2 e he
  exact Bool.noConfusion (c9P hv (B3 hv 2 3 8 9 (sL2 hv 1 9 (c8P hv (B3 hv 5 6 7 8 (sL2 hv 4 8 (c7P hv (B3 hv 1 2 3 7 (sL2 hv 0 7 (c6P hv (B4 hv 1 2 3 4 6 (tP ht 5 6 (sL2 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL2 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL2 hv 0 4 (c3P hv (B2 hv 0 1 3 (tP ht 1 3 (sH2 hv ht 2 3 (c2P hv (B1 hv 0 2 (sH2 hv ht 1 2 (c1P hv (sL2 hv 0 1 (anyF m0 (o32_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o33_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>e2 a b c&&(A (fun d=>b2 n1 b c d&&(e3 a b c d&&(A (fun e=>b3 n1 b c d e&&(e4 a b c d e&&(A (fun f=>b4 n1 b c d e f&&(e5 a b c d e f&&(A (fun g=>e.ble g&&(b4 n1 b c d f g&&(e6 a b c d e f g&&(A (fun h=>b4 n1 d e f g h&&(e7 a b c d e f g h&&(A (fun i=>b5 n1 b c e g h i&&(e8 a b c d e f g h i&&(A (fun j=>b4 n1 c d h i j&&(e9 a b c d e f g h i j&&(A (fun k=>b5 n1 b c d h i k&&(e10 a b c d e f g h i j k&&true)) (g1 j)))) (l1 b)))) (l1 a)))) (l1 b))))) (l1 a)))) (l1 a)))) (l1 a)))) (l1 a))) (w1 a b))) (u1 a)) (r1) = false := by decide +kernel
private lemma o33_b : Blk 11 0x71d8ed7f57ffff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [2,8,5,7,1,3,1,4,6,0,0] lt1 cc1 ca1 ao1 r0c1 u1c1 w2c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B5 hv 1 2 3 7 8 10 (sH1 hv ht 9 10 (e9P hv c1_1 (B4 hv 2 3 7 8 9 (sL1 hv 1 9 (e8P hv c1_1 (B5 hv 1 2 4 6 7 8 (sL1 hv 0 8 (e7P hv c1_1 (B4 hv 3 4 5 6 7 (sL1 hv 1 7 (e6P hv c1_1 (B4 hv 1 2 3 5 6 (tP ht 4 6 (sL1 hv 0 6 (e5P hv c1_1 (B4 hv 1 2 3 4 5 (sL1 hv 0 5 (e4P hv c1_1 (B3 hv 1 2 3 4 (sL1 hv 0 4 (e3P hv c1_1 (B2 hv 1 2 3 (sL1 hv 0 3 (e2P hv c1_1 (anyF m2 (e1P hv c1_1 (anyF m1 (anyF m0 (o33_c)))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o34_c : A (fun a=>A (fun b=>c1 p3 a b&&(A (fun c=>c2 p3 a b c&&(A (fun d=>b2 n3 b c d&&(c3 p3 a b c d&&(A (fun e=>d.ble e&&(b2 n3 b c e&&(c4 p3 a b c d e&&(A (fun f=>b3 n3 c d e f&&(c5 p3 a b c d e f&&(A (fun g=>b4 n3 c d e f g&&(c6 p3 a b c d e f g&&(A (fun h=>b5 n3 b d e f g h&&(c7 p3 a b c d e f g h&&(A (fun i=>b4 n3 b d e f i&&(c8 p3 a b c d e f g h i&&(A (fun j=>b2 n3 c g j&&(c9 p3 a b c d e f g h i j&&(A (fun k=>b1 n3 c k&&(c10 p3 a b c d e f g h i j k&&true)) (l3 b)))) (l3 b)))) (l3 a)))) (l3 a)))) (l3 a)))) (l3 b))))) (l3 a)))) (l3 a))) (w3 a b))) (u3 a)) (r3) = false := by decide +kernel
private lemma o34_b : Blk 11 0xc463bf7ef9ff 21 m3 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [2,7,8,4,4,2,6,3,5,1,0] lt3 cc3 ca3 ao3 r0c3 u1c3 w2c3 e he
  exact Bool.noConfusion (c10P hv (B1 hv 2 10 (sL3 hv 1 10 (c9P hv (B2 hv 2 6 9 (sL3 hv 1 9 (c8P hv (B4 hv 1 3 4 5 8 (sL3 hv 0 8 (c7P hv (B5 hv 1 3 4 5 6 7 (sL3 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL3 hv 0 6 (c5P hv (B3 hv 2 3 4 5 (sL3 hv 1 5 (c4P hv (B2 hv 1 2 4 (tP ht 3 4 (sL3 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL3 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o34_c)))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o35_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>e2 a b c&&(A (fun d=>b2 n4 b c d&&(e3 a b c d&&(A (fun e=>b3 n4 a b c e&&(e4 a b c d e&&(A (fun f=>b4 n4 b c d e f&&(e5 a b c d e f&&(A (fun g=>b4 n4 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b5 n4 b c d e g h&&(e7 a b c d e f g h&&(A (fun i=>b3 n4 b c f i&&(e8 a b c d e f g h i&&(A (fun j=>b4 n4 a b c f j&&(e9 a b c d e f g h i j&&(A (fun k=>b4 n4 d e i j k&&(e10 a b c d e f g h i j k&&true)) (l4 b)))) (g4 i)))) (l4 a)))) (l4 a)))) (l4 a)))) (l4 a)))) (g4 d)))) (l4 a))) (w4 a b))) (u4 a)) (r4) = false := by decide +kernel
private lemma o35_b : Blk 11 0x6352727bfeffff 21 m4 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [7,6,7,3,3,5,1,2,0,0,4] lt4 cc4 ca4 ao4 r0c4 u1c4 w2c4 e he
  exact Bool.noConfusion (e10P hv c1_4 (B4 hv 3 4 8 9 10 (sL4 hv 1 10 (e9P hv c1_4 (B4 hv 0 1 2 5 9 (sH4 hv ht 8 9 (e8P hv c1_4 (B3 hv 1 2 5 8 (sL4 hv 0 8 (e7P hv c1_4 (B5 hv 1 2 3 4 6 7 (sL4 hv 0 7 (e6P hv c1_4 (B4 hv 2 3 4 5 6 (sL4 hv 0 6 (e5P hv c1_4 (B4 hv 1 2 3 4 5 (sL4 hv 0 5 (e4P hv c1_4 (B3 hv 0 1 2 4 (sH4 hv ht 3 4 (e3P hv c1_4 (B2 hv 1 2 3 (sL4 hv 0 3 (e2P hv c1_4 (anyF m2 (e1P hv c1_4 (anyF m1 (anyF m0 (o35_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o36_c : A (fun a=>A (fun b=>c1 p6 a b&&(A (fun c=>c2 p6 a b c&&(A (fun d=>b2 n6 b c d&&(c3 p6 a b c d&&(A (fun e=>b3 n6 a b c e&&(c4 p6 a b c d e&&(A (fun f=>b4 n6 b c d e f&&(c5 p6 a b c d e f&&(A (fun g=>b4 n6 b d e f g&&(c6 p6 a b c d e f g&&(A (fun h=>b4 n6 c d e g h&&(c7 p6 a b c d e f g h&&(A (fun i=>b5 n6 b c d e h i&&(c8 p6 a b c d e f g h i&&(A (fun j=>b4 n6 c f g h j&&(c9 p6 a b c d e f g h i j&&(A (fun k=>b5 n6 b c f g h k&&(c10 p6 a b c d e f g h i j k&&true)) (g6 j)))) (l6 b)))) (l6 a)))) (l6 b)))) (l6 a)))) (l6 a)))) (g6 d)))) (l6 a))) (w6 a b))) (u6 a)) (r6) = false := by decide +kernel
private lemma o36_b : Blk 11 0x5cce69fbddffff 21 m6 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [2,8,7,3,3,4,6,5,1,0,0] lt6 cc6 ca6 ao6 r0c6 u1c6 w2c6 e he
  exact Bool.noConfusion (c10P hv (B5 hv 1 2 5 6 7 10 (sH6 hv ht 9 10 (c9P hv (B4 hv 2 5 6 7 9 (sL6 hv 1 9 (c8P hv (B5 hv 1 2 3 4 7 8 (sL6 hv 0 8 (c7P hv (B4 hv 2 3 4 6 7 (sL6 hv 1 7 (c6P hv (B4 hv 1 3 4 5 6 (sL6 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL6 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH6 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL6 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o36_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o37_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>c2 p2 a b c&&(A (fun d=>b2 n2 b c d&&(c3 p2 a b c d&&(A (fun e=>b3 n2 b c d e&&(c4 p2 a b c d e&&(A (fun f=>b4 n2 b c d e f&&(c5 p2 a b c d e f&&(A (fun g=>d.ble g&&(b4 n2 b c e f g&&(c6 p2 a b c d e f g&&(A (fun h=>f.ble h&&(b5 n2 b c d e g h&&(c7 p2 a b c d e f g h&&(A (fun i=>b3 n2 b d g i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b2 n2 c i j&&(c9 p2 a b c d e f g h i j&&true)) (l2 a)))) (l2 a))))) (l2 a))))) (l2 a)))) (l2 a)))) (l2 a)))) (l2 a))) (w2 a b))) (u2 a)) (r2) = false := by decide +kernel
private lemma o37_b : Blk 10 0x1054bbfbffff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [7,4,6,2,3,1,2,1,5,0] lt2 cc2 ca2 ao2 r0c2 u1c2 w2c2 e he
  exact Bool.noConfusion (c9P hv (B2 hv 2 8 9 (sL2 hv 0 9 (c8P hv (B3 hv 1 3 6 8 (sL2 hv 0 8 (c7P hv (B5 hv 1 2 3 4 6 7 (tP ht 5 7 (sL2 hv 0 7 (c6P hv (B4 hv 1 2 4 5 6 (tP ht 3 6 (sL2 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL2 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL2 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL2 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o37_c)))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o38_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>b1 n2 b c&&(c2 p2 a b c&&(A (fun d=>b2 n2 a b d&&(c3 p2 a b c d&&(A (fun e=>b3 n2 b c d e&&(c4 p2 a b c d e&&(A (fun f=>b4 n2 a b c d f&&(c5 p2 a b c d e f&&(A (fun g=>b4 n2 c d e f g&&(c6 p2 a b c d e f g&&(A (fun h=>b4 n2 b c d g h&&(c7 p2 a b c d e f g h&&(A (fun i=>b4 n2 c d g h i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b4 n2 b e f i j&&(c9 p2 a b c d e f g h i j&&(A (fun k=>b5 n2 a b e f i k&&(c10 p2 a b c d e f g h i j k&&true)) (g2 j)))) (l2 a)))) (l2 b)))) (l2 a)))) (l2 b)))) (g2 e)))) (l2 a)))) (g2 c)))) (l2 a))) (u2 a)) (r2) = false := by decide +kernel
private lemma o38_b : Blk 11 0x66733ce9ff7fff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [6,7,3,3,4,4,2,1,5,0,0] lt2 cc2 ca2 ao2 r0c2 u1c2 e he
  exact Bool.noConfusion (c10P hv (B5 hv 0 1 4 5 8 10 (sH2 hv ht 9 10 (c9P hv (B4 hv 1 4 5 8 9 (sL2 hv 0 9 (c8P hv (B4 hv 2 3 6 7 8 (sL2 hv 1 8 (c7P hv (B4 hv 1 2 3 6 7 (sL2 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL2 hv 1 6 (c5P hv (B4 hv 0 1 2 3 5 (sH2 hv ht 4 5 (c4P hv (B3 hv 1 2 3 4 (sL2 hv 0 4 (c3P hv (B2 hv 0 1 3 (sH2 hv ht 2 3 (c2P hv (B1 hv 1 2 (sL2 hv 0 2 (c1P hv (anyF m1 (anyF m0 (o38_c)))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o39_c : A (fun a=>A (fun b=>c1 p7 a b&&(A (fun c=>c2 p7 a b c&&(A (fun d=>b2 n7 b c d&&(c3 p7 a b c d&&(A (fun e=>b3 n7 a b c e&&(c4 p7 a b c d e&&(A (fun f=>b4 n7 b c d e f&&(c5 p7 a b c d e f&&(A (fun g=>b4 n7 c d e f g&&(c6 p7 a b c d e f g&&(A (fun h=>b4 n7 b d e g h&&(c7 p7 a b c d e f g h&&(A (fun i=>b5 n7 c d e f h i&&(c8 p7 a b c d e f g h i&&(A (fun j=>b4 n7 b c g h j&&(c9 p7 a b c d e f g h i j&&(A (fun k=>b5 n7 a b c g h k&&(c10 p7 a b c d e f g h i j k&&true)) (g7 j)))) (l7 a)))) (l7 a)))) (l7 a)))) (l7 b)))) (l7 a)))) (g7 d)))) (l7 a))) (w7 a b))) (u7 a)) (r7) = false := by decide +kernel
private lemma o39_b : Blk 11 0x58ec7bdb7f7fff 21 m7 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [5,6,8,3,3,2,4,7,1,0,0] lt7 cc7 ca7 ao7 r0c7 u1c7 w2c7 e he
  exact Bool.noConfusion (c10P hv (B5 hv 0 1 2 6 7 10 (sH7 hv ht 9 10 (c9P hv (B4 hv 1 2 6 7 9 (sL7 hv 0 9 (c8P hv (B5 hv 2 3 4 5 7 8 (sL7 hv 0 8 (c7P hv (B4 hv 1 3 4 6 7 (sL7 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL7 hv 1 6 (c5P hv (B4 hv 1 2 3 4 5 (sL7 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH7 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL7 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o39_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o40_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>c2 p2 a b c&&(A (fun d=>b2 n2 b c d&&(c3 p2 a b c d&&(A (fun e=>b3 n2 a b c e&&(c4 p2 a b c d e&&(A (fun f=>b4 n2 b c d e f&&(c5 p2 a b c d e f&&(A (fun g=>b4 n2 c d e f g&&(c6 p2 a b c d e f g&&(A (fun h=>b5 n2 c d e f g h&&(c7 p2 a b c d e f g h&&(A (fun i=>b4 n2 b c d e i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b3 n2 b c i j&&(c9 p2 a b c d e f g h i j&&(A (fun k=>b1 n2 b k&&(c10 p2 a b c d e f g h i j k&&true)) (l2 a)))) (l2 a)))) (l2 a)))) (l2 a)))) (l2 b)))) (l2 a)))) (g2 d)))) (l2 a))) (w2 a b))) (u2 a)) (r2) = false := by decide +kernel
private lemma o40_b : Blk 11 0x7071ffbf7fff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [7,8,9,4,4,3,2,6,5,1,0] lt2 cc2 ca2 ao2 r0c2 u1c2 w2c2 e he
  exact Bool.noConfusion (c10P hv (B1 hv 1 10 (sL2 hv 0 10 (c9P hv (B3 hv 1 2 8 9 (sL2 hv 0 9 (c8P hv (B4 hv 1 2 3 4 8 (sL2 hv 0 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL2 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL2 hv 1 6 (c5P hv (B4 hv 1 2 3 4 5 (sL2 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH2 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL2 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o40_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o41_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>e2 a b c&&(A (fun d=>b2 n4 b c d&&(e3 a b c d&&(A (fun e=>b3 n4 a b c e&&(e4 a b c d e&&(A (fun f=>b4 n4 b c d e f&&(e5 a b c d e f&&(A (fun g=>f.ble g&&(b4 n4 b c d e g&&(e6 a b c d e f g&&(A (fun h=>b5 n4 b d e f g h&&(e7 a b c d e f g h&&(A (fun i=>b2 n4 b c i&&(e8 a b c d e f g h i&&(A (fun j=>b3 n4 a b c j&&(e9 a b c d e f g h i j&&(A (fun k=>i.ble k&&(b4 n4 a b c i k&&(e10 a b c d e f g h i j k&&true))) (g4 j)))) (g4 i)))) (l4 a)))) (l4 a))))) (l4 a)))) (l4 a)))) (g4 d)))) (l4 a))) (w4 a b))) (u4 a)) (r4) = false := by decide +kernel
private lemma o41_b : Blk 11 0x60f0707f6fffff 21 m4 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [5,5,4,1,1,2,2,3,0,0,0] lt4 cc4 ca4 ao4 r0c4 u1c4 w2c4 e he
  exact Bool.noConfusion (e10P hv c1_4 (B4 hv 0 1 2 8 10 (tP ht 8 10 (sH4 hv ht 9 10 (e9P hv c1_4 (B3 hv 0 1 2 9 (sH4 hv ht 8 9 (e8P hv c1_4 (B2 hv 1 2 8 (sL4 hv 0 8 (e7P hv c1_4 (B5 hv 1 3 4 5 6 7 (sL4 hv 0 7 (e6P hv c1_4 (B4 hv 1 2 3 4 6 (tP ht 5 6 (sL4 hv 0 6 (e5P hv c1_4 (B4 hv 1 2 3 4 5 (sL4 hv 0 5 (e4P hv c1_4 (B3 hv 0 1 2 4 (sH4 hv ht 3 4 (e3P hv c1_4 (B2 hv 1 2 3 (sL4 hv 0 3 (e2P hv c1_4 (anyF m2 (e1P hv c1_4 (anyF m1 (anyF m0 (o41_c))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o42_c : A (fun a=>A (fun b=>c1 p3 a b&&(A (fun c=>c2 p3 a b c&&(A (fun d=>b2 n3 b c d&&(c3 p3 a b c d&&(A (fun e=>b3 n3 b c d e&&(c4 p3 a b c d e&&(A (fun f=>e.ble f&&(b3 n3 b c d f&&(c5 p3 a b c d e f&&(A (fun g=>b4 n3 c d e f g&&(c6 p3 a b c d e f g&&(A (fun h=>b4 n3 b d e f h&&(c7 p3 a b c d e f g h&&(A (fun i=>b4 n3 b c e f i&&(c8 p3 a b c d e f g h i&&(A (fun j=>b2 n3 h i j&&(c9 p3 a b c d e f g h i j&&true)) (l3 g)))) (l3 a)))) (l3 a)))) (l3 b))))) (l3 a)))) (l3 a)))) (l3 a))) (w3 a b))) (u3 a)) (r3) = false := by decide +kernel
private lemma o42_b : Blk 10 0x1c03777f3fff 21 m3 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [1,8,2,3,4,4,5,6,7,0] lt3 cc3 ca3 ao3 r0c3 u1c3 w2c3 e he
  exact Bool.noConfusion (c9P hv (B2 hv 7 8 9 (sL3 hv 6 9 (c8P hv (B4 hv 1 2 4 5 8 (sL3 hv 0 8 (c7P hv (B4 hv 1 3 4 5 7 (sL3 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL3 hv 1 6 (c5P hv (B3 hv 1 2 3 5 (tP ht 4 5 (sL3 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL3 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL3 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o42_c))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o43_c : A (fun a=>A (fun b=>c1 p2 a b&&(A (fun c=>c2 p2 a b c&&(A (fun d=>b2 n2 b c d&&(c3 p2 a b c d&&(A (fun e=>b3 n2 b c d e&&(c4 p2 a b c d e&&(A (fun f=>b4 n2 b c d e f&&(c5 p2 a b c d e f&&(A (fun g=>f.ble g&&(b4 n2 b c d e g&&(c6 p2 a b c d e f g&&(A (fun h=>b4 n2 c d f g h&&(c7 p2 a b c d e f g h&&(A (fun i=>b4 n2 b c e h i&&(c8 p2 a b c d e f g h i&&(A (fun j=>b2 n2 b h j&&(c9 p2 a b c d e f g h i j&&true)) (l2 a)))) (l2 a)))) (l2 b))))) (l2 a)))) (l2 a)))) (l2 a)))) (l2 a))) (w2 a b))) (u2 a)) (r2) = false := by decide +kernel
private lemma o43_b : Blk 10 0x8397dcfffff 21 m2 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [7,8,4,2,3,1,1,6,5,0] lt2 cc2 ca2 ao2 r0c2 u1c2 w2c2 e he
  exact Bool.noConfusion (c9P hv (B2 hv 1 7 9 (sL2 hv 0 9 (c8P hv (B4 hv 1 2 4 7 8 (sL2 hv 0 8 (c7P hv (B4 hv 2 3 5 6 7 (sL2 hv 1 7 (c6P hv (B4 hv 1 2 3 4 6 (tP ht 5 6 (sL2 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL2 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL2 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL2 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o43_c))))))))))))))))))))))))))))
private theorem o44_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>e2 a b c&&(A (fun d=>b2 n1 b c d&&(e3 a b c d&&(A (fun e=>b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b4 n1 b c d e f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b3 n1 c d e h&&(e7 a b c d e f g h&&(A (fun i=>b4 n1 e f g h i&&(e8 a b c d e f g h i&&(A (fun j=>b4 n1 b c h i j&&(e9 a b c d e f g h i j&&(A (fun k=>j.ble k&&(b4 n1 b c h i k&&(e10 a b c d e f g h i j k&&true))) (l1 a)))) (l1 a)))) (l1 d)))) (l1 b)))) (l1 b)))) (l1 a)))) (g1 d)))) (l1 a))) (w1 a b))) (u1 a)) (r1) = false := by decide +kernel
private lemma o44_b : Blk 11 0x30f87f83df7fff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [4,7,7,3,3,2,1,5,6,0,0] lt1 cc1 ca1 ao1 r0c1 u1c1 w2c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B4 hv 1 2 7 8 10 (tP ht 9 10 (sL1 hv 0 10 (e9P hv c1_1 (B4 hv 1 2 7 8 9 (sL1 hv 0 9 (e8P hv c1_1 (B4 hv 4 5 6 7 8 (sL1 hv 3 8 (e7P hv c1_1 (B3 hv 2 3 4 7 (sL1 hv 1 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 1 6 (e5P hv c1_1 (B4 hv 1 2 3 4 5 (sL1 hv 0 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 1 2 3 (sL1 hv 0 3 (e2P hv c1_1 (anyF m2 (e1P hv c1_1 (anyF m1 (anyF m0 (o44_c)))))))))))))))))))))))))))))))
private theorem o45_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>e2 a b c&&(A (fun d=>b2 n1 b c d&&(e3 a b c d&&(A (fun e=>b3 n1 a b c e&&(e4 a b c d e&&(A (fun f=>b4 n1 b c d e f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b4 n1 b d e g h&&(e7 a b c d e f g h&&(A (fun i=>b4 n1 c f g h i&&(e8 a b c d e f g h i&&(A (fun j=>b4 n1 b c h i j&&(e9 a b c d e f g h i j&&(A (fun k=>b5 n1 a b c h i k&&(e10 a b c d e f g h i j k&&true)) (g1 j)))) (l1 a)))) (l1 a)))) (l1 a)))) (l1 b)))) (l1 a)))) (g1 d)))) (l1 a))) (w1 a b))) (u1 a)) (r1) = false := by decide +kernel
private lemma o45_b : Blk 11 0x70f87e5b7f7fff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [7,5,8,1,1,2,3,6,4,0,0] lt1 cc1 ca1 ao1 r0c1 u1c1 w2c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B5 hv 0 1 2 7 8 10 (sH1 hv ht 9 10 (e9P hv c1_1 (B4 hv 1 2 7 8 9 (sL1 hv 0 9 (e8P hv c1_1 (B4 hv 2 5 6 7 8 (sL1 hv 0 8 (e7P hv c1_1 (B4 hv 1 3 4 6 7 (sL1 hv 0 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 1 6 (e5P hv c1_1 (B4 hv 1 2 3 4 5 (sL1 hv 0 5 (e4P hv c1_1 (B3 hv 0 1 2 4 (sH1 hv ht 3 4 (e3P hv c1_1 (B2 hv 1 2 3 (sL1 hv 0 3 (e2P hv c1_1 (anyF m2 (e1P hv c1_1 (anyF m1 (anyF m0 (o45_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o46_c : A (fun a=>A (fun b=>c1 p3 a b&&(A (fun c=>c2 p3 a b c&&(A (fun d=>b2 n3 b c d&&(c3 p3 a b c d&&(A (fun e=>b3 n3 b c d e&&(c4 p3 a b c d e&&(A (fun f=>d.ble f&&(b3 n3 b c e f&&(c5 p3 a b c d e f&&(A (fun g=>e.ble g&&(b4 n3 b c d f g&&(c6 p3 a b c d e f g&&(A (fun h=>b5 n3 c d e f g h&&(c7 p3 a b c d e f g h&&(A (fun i=>b4 n3 b c d f i&&(c8 p3 a b c d e f g h i&&(A (fun j=>b1 n3 h j&&(c9 p3 a b c d e f g h i j&&true)) (l3 a)))) (l3 a)))) (l3 b))))) (l3 a))))) (l3 a)))) (l3 a)))) (l3 a))) (w3 a b))) (u3 a)) (r3) = false := by decide +kernel
private lemma o46_b : Blk 10 0x812ffd7dfff 21 m3 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [6,3,3,2,1,2,1,5,4,0] lt3 cc3 ca3 ao3 r0c3 u1c3 w2c3 e he
  exact Bool.noConfusion (c9P hv (B1 hv 7 9 (sL3 hv 0 9 (c8P hv (B4 hv 1 2 3 5 8 (sL3 hv 0 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL3 hv 1 7 (c6P hv (B4 hv 1 2 3 5 6 (tP ht 4 6 (sL3 hv 0 6 (c5P hv (B3 hv 1 2 4 5 (tP ht 3 5 (sL3 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL3 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL3 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o46_c)))))))))))))))))))))))))))))
private theorem o47_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 b c&&(e2 a b c&&(A (fun d=>b2 n1 a b d&&(e3 a b c d&&(A (fun e=>b3 n1 b c d e&&(e4 a b c d e&&(A (fun f=>b4 n1 b c d e f&&(e5 a b c d e f&&(A (fun g=>f.ble g&&(b4 n1 b c d e g&&(e6 a b c d e f g&&(A (fun h=>b3 n1 c d e h&&(e7 a b c d e f g h&&(A (fun i=>b3 n1 f g h i&&(e8 a b c d e f g h i&&(A (fun j=>b4 n1 b f g h j&&(e9 a b c d e f g h i j&&(A (fun k=>b5 n1 b c d i j k&&(e10 a b c d e f g h i j k&&true)) (l1 a)))) (g1 i)))) (l1 b)))) (l1 b))))) (l1 a)))) (l1 a)))) (l1 a)))) (g1 c)))) (l1 a))) (u1 a)) (r1) = false := by decide +kernel
private lemma o47_b : Blk 11 0x61fe2e23cfffff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [1,7,3,3,2,5,5,4,0,0,6] lt1 cc1 ca1 ao1 r0c1 u1c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B5 hv 1 2 3 8 9 10 (sL1 hv 0 10 (e9P hv c1_1 (B4 hv 1 5 6 7 9 (sH1 hv ht 8 9 (e8P hv c1_1 (B3 hv 5 6 7 8 (sL1 hv 1 8 (e7P hv c1_1 (B3 hv 2 3 4 7 (sL1 hv 1 7 (e6P hv c1_1 (B4 hv 1 2 3 4 6 (tP ht 5 6 (sL1 hv 0 6 (e5P hv c1_1 (B4 hv 1 2 3 4 5 (sL1 hv 0 5 (e4P hv c1_1 (B3 hv 1 2 3 4 (sL1 hv 0 4 (e3P hv c1_1 (B2 hv 0 1 3 (sH1 hv ht 2 3 (e2P hv c1_1 (B1 hv 1 2 (sL1 hv 0 2 (e1P hv c1_1 (anyF m1 (anyF m0 (o47_c))))))))))))))))))))))))))))))))
private theorem o48_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n1 b c&&(e2 a b c&&(A (fun d=>b2 n1 b c d&&(e3 a b c d&&(A (fun e=>b3 n1 a b d e&&(e4 a b c d e&&(A (fun f=>c.ble f&&(b4 n1 a b c d f&&(e5 a b c d e f&&(A (fun g=>b4 n1 c d e f g&&(e6 a b c d e f g&&(A (fun h=>b4 n1 c e f g h&&(e7 a b c d e f g h&&(A (fun i=>b4 n1 b d g h i&&(e8 a b c d e f g h i&&(A (fun j=>b2 n1 g h j&&(e9 a b c d e f g h i j&&(A (fun k=>b3 n1 b g h k&&(e10 a b c d e f g h i j k&&true)) (g1 j)))) (l1 b)))) (l1 a)))) (l1 b)))) (l1 a))))) (g1 e)))) (g1 c)))) (l1 a)))) (l1 a))) (u1 a)) (r1) = false := by decide +kernel
private lemma o48_b : Blk 11 0x584c2cbedeffff 21 m1 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [2,3,1,2,1,1,3,5,4,0,0] lt1 cc1 ca1 ao1 r0c1 u1c1 e he
  exact Bool.noConfusion (e10P hv c1_1 (B3 hv 1 6 7 10 (sH1 hv ht 9 10 (e9P hv c1_1 (B2 hv 6 7 9 (sL1 hv 1 9 (e8P hv c1_1 (B4 hv 1 3 6 7 8 (sL1 hv 0 8 (e7P hv c1_1 (B4 hv 2 4 5 6 7 (sL1 hv 1 7 (e6P hv c1_1 (B4 hv 2 3 4 5 6 (sL1 hv 0 6 (e5P hv c1_1 (B4 hv 0 1 2 3 5 (tP ht 2 5 (sH1 hv ht 4 5 (e4P hv c1_1 (B3 hv 0 1 3 4 (sH1 hv ht 2 4 (e3P hv c1_1 (B2 hv 1 2 3 (sL1 hv 0 3 (e2P hv c1_1 (B1 hv 1 2 (sL1 hv 0 2 (e1P hv c1_1 (anyF m1 (anyF m0 (o48_c))))))))))))))))))))))))))))))))
private def obsM (i : ℕ) : ℕ := (if i.ble 24 then (if i.ble 12 then (if i.ble 6 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then 7 else 10) else (if i.ble 2 then 9 else 11)) else (if i.ble 5 then (if i.ble 4 then 9 else 11) else 11)) else (if i.ble 9 then (if i.ble 8 then (if i.ble 7 then 11 else 8) else 9) else (if i.ble 11 then (if i.ble 10 then 11 else 10) else 11))) else (if i.ble 18 then (if i.ble 15 then (if i.ble 14 then (if i.ble 13 then 11 else 11) else 11) else (if i.ble 17 then (if i.ble 16 then 11 else 11) else 11)) else (if i.ble 21 then (if i.ble 20 then (if i.ble 19 then 11 else 11) else 11) else (if i.ble 23 then (if i.ble 22 then 10 else 11) else 9)))) else (if i.ble 36 then (if i.ble 30 then (if i.ble 27 then (if i.ble 26 then (if i.ble 25 then 11 else 11) else 11) else (if i.ble 29 then (if i.ble 28 then 11 else 11) else 11)) else (if i.ble 33 then (if i.ble 32 then (if i.ble 31 then 11 else 10) else 11) else (if i.ble 35 then (if i.ble 34 then 11 else 11) else 11))) else (if i.ble 42 then (if i.ble 39 then (if i.ble 38 then (if i.ble 37 then 10 else 11) else 11) else (if i.ble 41 then (if i.ble 40 then 11 else 11) else 10)) else (if i.ble 45 then (if i.ble 44 then (if i.ble 43 then 10 else 11) else 11) else (if i.ble 47 then (if i.ble 46 then 10 else 11) else 11)))))
private def obsMask (i : ℕ) : ℕ := (if i.ble 24 then (if i.ble 12 then (if i.ble 6 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then 0x1fffff else 0xc3c3fbf7fff) else (if i.ble 2 then 0x1e3cf7bff else 0x184c2c279effff)) else (if i.ble 5 then (if i.ble 4 then 0xabfd7dfff else 0x38d8ecee7f7fff) else 0x65daeaefd7dfff)) else (if i.ble 9 then (if i.ble 8 then (if i.ble 7 then 0x18cc6c6f9dffff else 0x7df7fff) else 0x4f9ff7fff) else (if i.ble 11 then (if i.ble 10 then 0x61f1b1deff7fff else 0xf0f7df3fff) else 0xcc2747fbdf9ff))) else (if i.ble 18 then (if i.ble 15 then (if i.ble 14 then (if i.ble 13 then 0x1078383fdbbfff else 0x68fc7c7bdf7fff) else 0x68fc7c7b7f7fff) else (if i.ble 17 then (if i.ble 16 then 0x6cde6e6fddf7ff else 0x30fb68f1ff7fff) else 0x70fc7c7b7effff)) else (if i.ble 21 then (if i.ble 20 then (if i.ble 19 then 0x387c3c5bbf7fff else 0x347a3a3b9efbff) else 0x1873ac78ff7fff) else (if i.ble 23 then (if i.ble 22 then 0xe3e37df77ff else 0x1c2e1e13cf7bff) else 0xfaf97dfff)))) else (if i.ble 36 then (if i.ble 30 then (if i.ble 27 then (if i.ble 26 then (if i.ble 25 then 0x147e3e3cdf75ff else 0x85c6cd7df3fff) else 0x71c83fcfffff) else (if i.ble 29 then (if i.ble 28 then 0x3ce2e2f8fffff else 0xcaebbbdeffff) else 0x146a3a3b9efbff)) else (if i.ble 33 then (if i.ble 32 then (if i.ble 31 then 0x51c8ef3f87bfff else 0x10ef01efffff) else 0x71d8ed7f57ffff) else (if i.ble 35 then (if i.ble 34 then 0xc463bf7ef9ff else 0x6352727bfeffff) else 0x5cce69fbddffff))) else (if i.ble 42 then (if i.ble 39 then (if i.ble 38 then (if i.ble 37 then 0x1054bbfbffff else 0x66733ce9ff7fff) else 0x58ec7bdb7f7fff) else (if i.ble 41 then (if i.ble 40 then 0x7071ffbf7fff else 0x60f0707f6fffff) else 0x1c03777f3fff)) else (if i.ble 45 then (if i.ble 44 then (if i.ble 43 then 0x8397dcfffff else 0x30f87f83df7fff) else 0x70f87e5b7f7fff) else (if i.ble 47 then (if i.ble 46 then 0x812ffd7dfff else 0x61fe2e23cfffff) else 0x584c2cbedeffff)))))
private lemma obs_clamp (k : ℕ) (hk : 49 ≤ k) : obsM k = 11 ∧ obsMask k = 0x584c2cbedeffff := by
  constructor
  · unfold obsM; rw [if_ble_false (by omega),if_ble_false (by omega),if_ble_false (by omega),if_ble_false (by omega),if_ble_false (by omega)]
  · unfold obsMask; rw [if_ble_false (by omega),if_ble_false (by omega),if_ble_false (by omega),if_ble_false (by omega),if_ble_false (by omega)]

private lemma obsM_le_12 (oj : ℕ) : obsM oj ≤ 12 := by
  by_cases h : oj < 49
  · exact (by decide : ∀ k : Fin 49, obsM k.val ≤ 12) ⟨oj, h⟩
  · have := (obs_clamp oj (Nat.le_of_not_lt h)).1; omega
private def hostMasks : List ℕ := [0x3c03c78079e01ef00ff00f1e007803c03c00781e0f0f01e7bfc0,0x1300c9300ca601898064c034c02980260130130260984c4c9a512,0x14618714a110c3142298116d102a2148904630c2494281d0a4873,0x8c114a884942464b2022a4a428261306320822e4a4ad013060e4,0x2a0350a80582183162129c0f8001d0086405013a94461515060a0,0x320c9a068340d092240b020b03304c45222a22864d0684810665,0x9848e6152078149c905b20421622c0a5011422e4a4ad017060e4,0xb1f00c9911c54838254c9410328059521341a10461915172e0a4]
private def hostC (a : Fin 8) : SimpleGraph (Fin 21) := triGraph 21 (hostMasks[a.val]'(by simp [hostMasks]))
private lemma obs_hits_R (f : Fin 8 → Fin 11 ↪ Fin 21) (R : SimpleGraph (Fin 11))
    (hblue : ∀ a : Fin 8, ∀ i j : Fin 11, i ≠ j → ¬ R.Adj i j → ¬ (hostC a).Adj (f a i) (f a j))
    (oj : ℕ) (g : Fin (obsM oj) ↪ Fin 11) :
    ∃ u v : Fin (obsM oj), (triGraph (obsM oj) (obsMask oj)).Adj u v ∧ R.Adj (g u) (g v) := by
  have hmain : ∀ k : Fin 49, ∀ g' : Fin (obsM k.val) ↪ Fin 11,
      ∃ u v : Fin (obsM k.val), (triGraph (obsM k.val) (obsMask k.val)).Adj u v ∧ R.Adj (g' u) (g' v) := by
    intro k g'; by_contra hno; push Not at hno
    let B (a : Fin 8) := fun u v huv => hblue a (g' u) (g' v) (fun he => huv.ne (g'.injective he)) (hno u v huv)
    let Q (a : ℕ) (ha : a < 8 := by decide) := g'.trans (f ⟨a, ha⟩)
    let R' (a : ℕ) (ha : a < 8 := by decide) := B ⟨a, ha⟩
    fin_cases k
    · exact o0_b (Q 1) (R' 1)
    · exact o1_b (Q 1) (R' 1)
    · exact o2_b (Q 1) (R' 1)
    · exact o3_b (Q 1) (R' 1)
    · exact o4_b (Q 3) (R' 3)
    · exact o5_b (Q 5) (R' 5)
    · exact o6_b (Q 5) (R' 5)
    · exact o7_b (Q 3) (R' 3)
    · exact o8_b (Q 1) (R' 1)
    · exact o9_b (Q 4) (R' 4)
    · exact o10_b (Q 3) (R' 3)
    · exact o11_b (Q 1) (R' 1)
    · exact o12_b (Q 3) (R' 3)
    · exact o13_b (Q 2) (R' 2)
    · exact o14_b (Q 2) (R' 2)
    · exact o15_b (Q 2) (R' 2)
    · exact o16_b (Q 5) (R' 5)
    · exact o17_b (Q 1) (R' 1)
    · exact o18_b (Q 5) (R' 5)
    · exact o19_b (Q 1) (R' 1)
    · exact o20_b (Q 1) (R' 1)
    · exact o21_b (Q 2) (R' 2)
    · exact o22_b (Q 1) (R' 1)
    · exact o23_b (Q 1) (R' 1)
    · exact o24_b (Q 3) (R' 3)
    · exact o25_b (Q 3) (R' 3)
    · exact o26_b (Q 2) (R' 2)
    · exact o27_b (Q 2) (R' 2)
    · exact o28_b (Q 1) (R' 1)
    · exact o29_b (Q 3) (R' 3)
    · exact o30_b (Q 1) (R' 1)
    · exact o31_b (Q 1) (R' 1)
    · exact o32_b (Q 2) (R' 2)
    · exact o33_b (Q 1) (R' 1)
    · exact o34_b (Q 3) (R' 3)
    · exact o35_b (Q 4) (R' 4)
    · exact o36_b (Q 6) (R' 6)
    · exact o37_b (Q 2) (R' 2)
    · exact o38_b (Q 2) (R' 2)
    · exact o39_b (Q 7) (R' 7)
    · exact o40_b (Q 2) (R' 2)
    · exact o41_b (Q 4) (R' 4)
    · exact o42_b (Q 3) (R' 3)
    · exact o43_b (Q 2) (R' 2)
    · exact o44_b (Q 1) (R' 1)
    · exact o45_b (Q 1) (R' 1)
    · exact o46_b (Q 3) (R' 3)
    · exact o47_b (Q 1) (R' 1)
    · exact o48_b (Q 1) (R' 1)
  by_cases hlt : oj < 49
  · exact hmain ⟨oj, hlt⟩ g
  · obtain ⟨hm_eq, hmk_eq⟩ := obs_clamp oj (Nat.le_of_not_lt hlt)
    have hm_eq' : obsM oj = obsM 48 := hm_eq
    have hmk_eq' : obsMask oj = obsMask 48 := hmk_eq
    let ce : Fin (obsM 48) ≃ Fin (obsM oj) := (Fin.castOrderIso hm_eq'.symm).toEquiv
    obtain ⟨u, v, huv, hRuv⟩ := hmain ⟨48, by decide⟩ (ce.toEmbedding.trans g)
    exact ⟨ce u, ce v, by simpa [triGraph, ce, hmk_eq'] using huv, hRuv⟩
private def nodeMaskChunks : List (List ℕ) := [[0xcde,0x1df8,0xcdf,0x8cde,0x8000cde,0x40202041043c0,0x1df9,0x9df8,0x8001df8,0xcff,0x20cdf,0x8000cdf,0x8cfe,0x28cde,0x808cde,0x8008cde,0x800008cde,0x8000cfe,0x8020cde,0x48000cde,0x408000cde,0x100008000cde,0x40202041043c1,0x402020410c3c0,0x402020c1043c0,0x1dfb,0x9df9,0x21df9,0x8001df9,0x209df8,0x409df8,0x800009df8],[0x8009df8,0x408001df8,0x100008001df8,0xdff,0x20cff,0x4cff,0x80cff,0x8000cff,0x820cdf,0x1020cdf,0x800020cdf,0x8020cdf,0x408000cdf,0x100008000cdf,0x8dfe,0x28cfe,0x808cfe,0xccfe,0x88cfe,0x2008cfe,0x8008cfe,0x800008cfe,0x828cde,0x1028cde,0x800028cde,0x40808cde,0x80808cde,0x400808cde,0x100000808cde,0x8028cde,0x408008cde,0x100008008cde],[0x800808cde,0x808008cde,0x80800008cde,0x8000dfe,0x8020cfe,0x48000cfe,0x8004cfe,0x8080cfe,0x108000cfe,0x408000cfe,0x100008000cfe,0x8820cde,0x48020cde,0x9020cde,0x88020cde,0x808020cde,0x100008020cde,0x4048000cde,0x8048000cde,0x40048000cde,0x40000048000cde,0x408020cde,0x40408000cde,0x40000408000cde,0x100408000cde,0x40202041043c3,0x402020410c3c1,0x40202041043e1,0x40202041243c1,0x402020c1043c1,0x402020430c3c0,0x402020450c3c0],[0x4020a0410c3c0,0x402020c10c3c0,0x402060c1043c0,0x412020c1043c0,0x1dff,0x11dfb,0x8001dfb,0x19df9,0x409df9,0x29df9,0x809df9,0x8009df9,0x800009df9,0x21ff9,0x61df9,0x1021df9,0x8021df9,0x800021df9,0x8001ff9,0x8041df9,0x88001df9,0x408001df9,0x100008001df9,0x209dfc,0x219df8,0x20209df8,0x8209df8,0x400209df8,0x100000209df8,0x409ff8,0x449df8,0x80409df8],[0x8409df8,0x400409df8,0x100000409df8,0x800049df8,0x801009df8,0x8800009df8,0x808009df8,0x40800009df8,0x80800009df8,0x40000800009df8,0xc08001df8,0x80408001df8,0x40000408001df8,0x20dff,0x100dff,0x8000dff,0x820cff,0x24cff,0x2020cff,0x800020cff,0x4dff,0x8004cff,0x80dff,0x2080cff,0x4080cff,0x800080cff,0x8020cff,0x8080cff,0x408000cff,0x100008000cff,0x40820cdf,0x80820cdf],[0x100000820cdf,0x1020cff,0x101020cdf,0x100001020cdf,0x800820cdf,0x801020cdf,0x80800020cdf,0x40000800020cdf,0x8820cdf,0x9020cdf,0x808020cdf,0x100008020cdf,0x408020cdf,0x40408000cdf,0x40000408000cdf,0x100408000cdf,0x28dfe,0x808dfe,0x108dfe,0x4008dfe,0x8008dfe,0x800008dfe,0x828cfe,0x2ccfe,0x2028cfe,0x800028cfe,0x40808cfe,0x80ccfe,0x888cfe,0x100808cfe,0x400808cfe,0x100000808cfe],[0xcdfe,0x800ccfe,0x80000ccfe,0x88dfe,0x2088cfe,0x4088cfe,0x800088cfe,0x2008dfe,0x102008cfe,0x202008cfe,0x402008cfe,0x100002008cfe,0x8028cfe,0x8088cfe,0x408008cfe,0x100008008cfe,0x800808cfe,0x802008cfe,0x808008cfe,0x80800008cfe,0x40000800008cfe,0x40828cde,0x80828cde,0x100000828cde,0x1028cfe,0x81028cde,0x101028cde,0x100001028cde,0x800828cde,0x801028cde,0x80800028cde,0x40000800028cde],[0x4040808cde,0x8040808cde,0x40040808cde,0x40000040808cde,0x80808cfe,0x10080808cde,0x40080808cde,0x40000080808cde,0x400828cde,0x400848cde,0x40400808cde,0x40000400808cde,0x100040808cde,0x100080808cde,0x100400808cde,0x20100000808cde,0x8828cde,0x9028cde,0x808028cde,0x100008028cde,0x408028cde,0x40408008cde,0x40000408008cde,0x100048008cde,0x100408008cde,0x20100008008cde,0x840808cde,0x880808cde,0xc00808cde,0x100800808cde,0xc08008cde,0x100808008cde],[0x80800808cde,0x80808008cde,0x10080800008cde,0x8000ffe,0x8002dfe,0x8040dfe,0x88000dfe,0x8100dfe,0x208000dfe,0x408000dfe,0x100008000dfe,0x8020dfe,0x8820cfe,0x48020cfe,0x8024cfe,0xa020cfe,0x108020cfe,0x808020cfe,0x100008020cfe,0x48040cfe,0xc8000cfe,0x8048000cfe,0x48004cfe,0x48080cfe,0x148000cfe,0x10048000cfe,0x40048000cfe,0x40000048000cfe,0x408004cfe,0x100008004cfe,0xa080cfe,0x108080cfe],[0xc080cfe,0x208080cfe,0x808080cfe,0x100008080cfe,0x40108000cfe,0x308000cfe,0x40000108000cfe,0x20108000cfe,0xc08000cfe,0x80408000cfe,0x40000408000cfe,0x48820cde,0x88820cde,0x100008820cde,0x4048020cde,0x49020cde,0x8048020cde,0x80048020cde,0x40000048020cde,0x9020cfe,0x109020cde,0x100009020cde,0x8088020cde,0x10088020cde,0x80088020cde,0x40000088020cde,0x808820cde,0x809020cde,0x80808020cde,0x40000808020cde,0x100048020cde,0x100088020cde],[0x100808020cde,0x20100008020cde,0x4048000ede,0x40c8000cde,0x1004048000cde,0x8004048000cde,0x8008048000cde,0x2008048000cde,0x18048000cde,0xc0048000cde,0x10040048000cde,0x408020cfe,0x4408020cde,0x408020ede,0x8408020cde,0xc08020cde,0x80408020cde,0x40408000cfe,0x40c08000cde,0x40000c08000cde,0x40080408000cde,0x8100408000cde]]
private def nodeMask (i : ℕ) : ℕ := (nodeMaskChunks.getD (i / 32) []).getD (i % 32) 0
private def checkIntItem (id rec : ℕ) : Bool :=
  let oj := rec % 64; let rest := rec / 64; let m := obsM oj; let step := fallFact 11 m
  let gp := rest % step; let tp := rest / step; let om := obsMask oj; let gL := decodeInj 11 m gp
  checkBlueEmbedL 11 m om (nodeMask id) gL &&
  (checkTransU 11 m 342 0x984540000 (nodeMask id) nodeMask id om gL m tp).isSome

private def checkS1Item (id rec : ℕ) : Bool :=
  checkSlack1 11 13 (nodeMask id) (rec % 64) (rec / 64) obsM obsMask
private def iC0 : List ℕ := [0x123d0bbcae0d30b8bda61198f513fb88953ed80e0b8b00f79933dbe76c733c76d2632b7c6be2f3ff78f685fa9a25097a40bbaf24e60ee7a8d65daeca4952beadb5f1485e9fdae663ca5b6282520cebd802fbe8f6fdaee3cd2cbb1d7732bf9c00,0xc28b27e0d78ca0794beeb82c59a5e5efff57300274da7aa77390f987d4cbff92e7092495653e788c1298aba0be87118968438be9e3d5284eecd67b03c98d447bd52d20e13f155cdc0b19dfc3db16f7b00e7bfdd6ff4d3ddafade36e6a9c5e80,0x614593f601daf741b9d23ddbde6b84845dbea0b3b78ea5465de629a0b7833202d7420e765e64b06aee077d5b5dd7e12f1d5a00dc068b38b3abc84536e6b6d2ddc02521d53539022ac5e28a87e804ffabdd1b9a5cd0d7b129a1f95659c219400,0xccf385a3c59be18f661de6d9d52f4ac845a0b73d71f05d964851b070b865ca6d31b585039b4d384c85d21f48855e6f8f839b78a92418c18fbcad61e748851b66eff9773ba04d778ae8adcc6704b5ed38f203acda86dab2dccf2a3c00,0x10e6ddf8ba09d68034f44028a8ba38cee9cc781dc639c7172831a4eb5ef48d456dc4c7f054bec5e062acd34489949a1f7c669b1f4f1a6ba89364c9c1003f8c43966ccdb41db831060098f5ae3626854bad9c0aa7d1167e3f8d05e5000,0x61459400634d1f22e97581eb8d15a3d7238512b4fb45ed6d71200ff834996b858e68bdba8bc825f4e846cc659acd221482eb1bb98019b95c077835f212b227c4275fa81436f03d97134710782f1e991c8201a5c7a3f2d9a1fb70094ce9a4000,0x123d0bbde0ae0df0432536fd3a7661bfc5a838ce137b2575f701d7c16beeebfac64a4c7615ef9ef29c7d17a0bf791d4e525aad7a8ff359bbe0154ce4ecaa93d8d8f025ca5229098849ca1858b9cb61b76c93c5195ae10c1f43aaff5e64aca6c0,0x32a992626f90ef7a655bc8d85fb571af22e5c5260a017250b5f6ee69aa72c41cc352c3a62849a785417183e8419ae2af66eac97f8d7ddaeda74284745c40a46675b36f9ddae5122387c3281a29fd7ab7dcea431db34b9641fef1a7de6b046e00,0x510f509cb6b843c91caa282a6c877c884738550f8f254b6996681568cc564bfccdfe9124c1196c3c982718ef0d2db028a187784c61b9559845cd5359d7cea4cf5129bb56e30ce769a90aef3e81703f1098c366f5ff435593af4b3b8337b3e680,0xc28b27f9988926f4bd87bcef48ecd10f3d2e54d86e3d6cdb0631f929d640f9fb86e5fff86c9a0819d027936fdb27e2f874766efebe84d3d704cdca0d410a5872931dbab5dcc22d8533c95efdaa03888501c183549c085853bd5bfc4029b11c0,0x1954c9328a15f2eb1ef716a7d09e6d87197813c4017e32c3c229c8b134367dfbba8456638b798e6a61f24f01a926985b19e2e16efabd494dabf814060c54506a53ecf83658d4ad42406fcd7af891e10812fe097a7f8f927becb39e9668f23400,0x2410ebcc3261c8d6794a14b19eb878466983d20476fbb2ffe3ebb4e3d9e00d1d9e5c4f43f90b6ef5dd4590f0548793219f85fb9d8cb432b38cc325f7c131e4e0afe04ffa706f611546fafdd0bd9586f4cd715c443d96ebc0d9bf32000,0x1954c933169fada4917c07cb1b16314055f2e8283ce4c0f05a9b1a58b86eef7697dbe7e48b85e9fbda8cbdd8fbf1166f002c11c22458dbce502b824545306735609478831009e8307f86a28d72c5e73394093d2da55c592d9fd92bce686579c0,0x1954c9333cf3c94b822bec77a3c27e7ca06036deb0ca480d78e1f0f05e93f9b35e207ef52eab9ccd8c00cea1e8e435a79014a715c287ea7d2592f9332f58981743b1695267257dea123417c389b87c865ceb2b45e61b4b1050b70aa0cebc9c00,0x300b34705d98c04c64003e9060df43c555ec3ff4916fee5f30f7e9eaa9438ee2c2d6882e3bbfa361214d658fcf90b2b3f3b4a71ccd1b3ae304fa846bf87df84bcb94423ff724c88f2e227eb296c2e1a4958e73e879fa01473350d1800,0x3270762acca3be972c8ad33086971a91172802d61dc3c0382ee334cdefa3d5bd5b68fd991b4f1dd82e63acee917ac0bdd41d822dea84089c61b5570c97314a2030540316538bf71df51603d349fc6dfd1ac9f2d9edb443bbcce6df800,0x34c4aef5631a98bd62bfebf4b9c708bd74356f807abcea807849ea5d8cfefb40d502ab78e30efab49f6e47f12ee01334e854b9c11b847f212bfe726ee4aee70e334b34e36a47f327699f0bc36f28319153fe9e4c82a2d458f34900c00,0x510f509eb5c45f25a5d3667c3580d18eed3d4ba4f1b5883c32bf670c5c9412c498351d5978a6b6eaa60a7189e76c8fdc8c06051e18a743ff5d3ea9d03db40af30e5bfceaa68f85772fef7b9a144d5582ac5d0274d90fb5a518f6fa10cf24c9c0,0x4003954b41e20a3ef2480938960f6b7a0100c1db379ac652d34ec000448f1415dcbdc7d87c76fb8c7451ea1cd4ced37995658504953ce7695f2dce50920b8c783e61cf49b41f358c379f21fc315f6f0a98086a787c9d4d8e333f93400,0x4379660337956d1445ace2767983ca5f483962bd3c525473aee6e1716b18b2acc2d407533b67c3092f10969faa3cfa994d31260c138d3a56b36cf3ed3871203d47ec93e3caebf43894bba408fb706be0eb0260d7518bde2b59bc4ac00,0x45dea7bda6a06b5f0e3746f073cd7ad3dfe5ba4ebcdc455991d463eca4c7814d43c46de54d78e8cb43c9305a3450c18a605d7eb71dc4dbe21582f00c5d686603800f317bd4ac0fdaab94d26f004a8e32ce2a4e178546209ff35258c00,0x34b05acf80d93b3bd08da6993cfee86e03779aa345ebb23b24e7a732c62775cdebae37b9733dbe4537695062d261c0f776eba35f92d897db23f60b78d3076a63459a9676d69f898e91de16bba87710fdd4c7e3f1402f98a1a34b13d19b47a000,0xc28b2824b72842c38368ff090ac330d20bffefd98c028ea0372963c92b45057c36c204056d9fdb28cd8a1bdf53526de2f76ef796d9bef12e6b7077d5249cba829cf808fbeaff2975e65cbfa149d81fbb71c7616aa033d35266d7f259936a4c0,0x1954c9353bffe4a80b552ac96cbbd30f2fef5add1380f58d3836421a19660f5f091ea7ccf7f743a6e3744d385a655a4e6c44d9e29b44436fc30bd4f423ad950afda2fa2bf4e3b3559ea72a8d9ad202fb79b9baf3ff689805159d9c77ff8bd800,0x4f2f8ae80127aa18930beb102b5429b7964b2d321c12eb1f820555301df736a78ab1b7a4ce260c7ca4d42afdb6d6750bb934ab42d1095d4fd37608c036450f53af17815d724dd6b0711effeff401420c656eec9cd0258b9ef328cc400,0x123d0bc1921e0d5b7417ea47bb10723f4597cdc8d69f95fb983cf5a195019e7c4ba84777e24158b59f5c036107e707176346051c745ce437b36501295b731624bb80d6af0909d47690102621115efcb6a177d5b5eef3e8a561f0e00260850f00,0x32a9926647550a8c86fe60cf68fbcef588e28638ce23e76622ebcbc51343568c8bbd3739d80a3274615172ad49578bf88c61d7aacfa46d71e585e32cc75d92aaddee2f6df9ecb747decdc0cb1e21f0edcfce53ba475e6867d24a73c087bd4700,0x1954c9361531d6af5f39e545c88c30ca4efa5a0850bd1c2c451e0ff94e8bb98b187adc3c1c0fbb4d038420ad0bb7c5941aabbeb3a9e1405ef32abd00ec60e793ae529be7e5a65cf1218f19927e33403cfdb4555f40766e940b329695981b4200,0x510f50a0e7eb4a0b6fe72b095f5fe24970a927afaaedcb23deb90a1b9db3bd2bcb8f510a97d2c0ef0ca81def33a5dc5c432c4f59138643c4644da1ec64b96f861339bce0a69324f5bbb2d920d5a885d23066cf6d28336c3695bfc7b199571200,0x510f50a1349381595146f46270b8c8e11bda37db14d78101a2c3b40522910034eec41423d8046ae961537d094b13c893f47966bd6388f9e93126a77188060cf1b0ded9bd577c8624c2a21b5ab89c9be4a53bfc9691d1ebb83d3c9a9ff9113700,0x67f23b86ce8f05ef5065e3e63b186249fb9223552cac82227f1d01f681e36fe5177c9ff480435153508918ba67f5f68f8469f8b4c979b05c16e8f3bb195edaeeeb28052ea5619a3fa8432a2b02eafefd9898c32f2f9c333bbfd9ec200,0x6dcb99e0e157a43d71eb21e01696fe3a8cce0f9de9640f45da57d1fb8ffe2c6772c0ce6fda16271f23c31945e67cfb9564d1a4e61147d9a8b1df80bc870d96962fffea9d1964e53831fa30e53d8401ac2f78164565e89959c9e3fc600,0x32a99267a04a036afd2d6ae0370a81f39f5547ad0588079188e0bcce64bf0ce328190e9c5df56f3c7b9d73250029379336a6efa8fd04bd4646ec30d766baa80dd09c3cd7f5808f450b7c578120270358567ddd0c12ef0fead507c370ccee2600,0x703960133c981ef3ef05f4e362908559f7b5667aa7ec352d2edbc269bee7b0738a20702123f453eb726c77a2610f5a32fa5ca2cd6b675913eb9b6410478c57f3cb93a99aa3030962be4b5c70707af5d34e91016994f3125a8cc605600,0x15cb38d3d7bf3e869993640f8e1c89731867b0232b94ed9df0028ebf8a0225a21da584f8f1fa3bffc5dc58af4242306928aa8f43ca19d4691e93b7b4d1197b0435038c9276de4f5db8e882440d46748a47e97f18d0d70803fbe749506314e128b78af793267399dab7f0ca849fbff99de94979ddb26a2a3786b30bfdacb93ca397483a90a9a862cf4a3bdfc6c4cb58428031e6b58b4257fb8c1,0x123d0bc39df0dc9a4d7bca285c433632e2f67dbb8ed9d453787cd935feca3fa861a8752264c1a76a5161e6dcdd0152530c6d22fa9494de3350e42bbf55e06b9df4bcf076f163865349dabf946e2de66f8f0b11c52cdbd5b9b65a68e160851780,0x32a99268399a7206bfecfd9259bbb50f378dc370db0a22b37b5a8507dde23a0a24434a45ad2695a86582d66a58103f26bb2955d5a82a0564a710a0da0cb73d23c1ecd6b49134cc6d167a8086d74f56be8de18fc9856385a20d62d0e264a5f140,0x123d0bc3ea9913e82edb93816d9bcfc0af10d5eb90d5dd730ff0582c7ea92b895ea23d60cf44d2271a438b4666578cce348ee39627dacdce77ba3b4b375d452d79fc43abcbf048a43219503158ceed5bd8f364937fd96d6ef1fe902c110f94c0,0x32a992688642a954a14cc6eb6b144e9d03a81ba0dd062bd312ce03fdd24b3fa3f50e950df6e1f2fc43edc3c4cf553169b3cd3d4c35a0d8ee8c199e8d5fd6d0e0436c763fba6675c82e7542ff6c1cefd547cd794714b60381aed35ab4fdbfe940,0x510f50a2da30b185a8d5c7cc501fc8631f5464e7b7d406713727c026951d10a7543ab5db5d1ce035feeafaf5f7fc5bfa10d9feb872d78ca3ae2c9c72a4cc5c7563845d91be393200815631b9ec8addc74714c862ddf25fab3f70e487315569c0,0x510f50a30084cd2c9985ac78d8cc159f69c1b39e2bb98d8e556e99f5eb9a31545f4e5bc987e2e39a87afe4b069bff948ae33a16f3bd6ab0a65517aabed09b30c138518b18ed48e8c938f2306640031e33df3a6b69d610b353703c35997ac8c00,0x510f50a326d8e8d38a359125617863c67cef4791856e19c618cf9ec7bad1207a236f9c2e77dbd5eea57abd7c14e224aba7054416871ab68dbfc1f42535a6362fae3a8e105e24db2bf464ddea58a9bf963c6e38224a616499d4d5d6fec3884400,0x85c02b2937c593294755f937f934f8e76cc8dcbbcf173e14a03cd5175ba77a97a59f29baa60acb8020cf0192624f641ed8b945c65965a4fa287be2d2bca9ccae6ed40d0eb1f131b3c947970d26f3fb32bc311945f23bee0d0caad7800,0x88adb4626a2f811b600e5e3bba9a55e2b4d4bc537a5fe1e110df837ae920bb74f7295564941a4d813e8a822eb9de70b7cdc5035d96ea96eb1c973adaf1bb418d666119a0c5855c71a757e7b6849ac4060d1fb067a4c1e2591959c0400,0x8b5719dc3adf39d7c5eee4c2bed1538d9e365c686321e848eced1b9e6e5968d42ae84ef39de0a1467361ec9e2646dc274a7179eed8cdedcd375ce74f71fa3792986456f86bed18e3c93a0a04462f12f85da40b740e9f0393663bfb400,0x34b05ad3d8605d25147a8e24b878c592b3b5afdc3dfd950f1f732675eb4af263699460daf82f2e2a79defc7568c13cca6018df8c7f67b16853698227136924a39dc7e9cc6b1af42b271ceeaafb60f7cad0889cb52b19384238d94308c9e1c800,0x32a99269ebfe561567b6728b115c7088117861d63b9e5666803e547c270637133c46e6313d460fc2980ac306a58c9e0b21a9aa0ba8494952dcfe13248022417a5a6df517a87604456469051b5014cabdf77e3aefb1f2791352be40d7489d4f80,0x32a9926a1f19259ea8a0f8c672422c3beedf474b92465c7b8fe0a92107bb6545bbc693d0fa654efeb317e7b16880096f871da047317c54c8396b3f14dd1d9f268f01c2dbcc7fc6ea0b5e9d12c73a77780f40a27199cca6db0ed5a8a662b59940]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem iOk0 : checkListFrom checkIntItem 0 iC0 = true := by decide +kernel
private def iC1 : List ℕ := [0x510f50a48c949594509f3cc507c083dbf93f034d18683a243c0b92d31a0f0a67dd3bde1a95a4784bf33a7793dd667135f283a6f4ee9df510418b90fe96ef46319344d405207d1cea72c8c60591f21f520b887881189d70b34b373278c90cd9c0,0x32a9926a921578937ab0a6cc0c471290a106cb9395406a2af30de7923c13e0d00b0ec2b8796241b0f5f3a740a470b3ae9340d24c3a26483488dd27733f6382c88ca973283d796fa3e30e488f7d0ad2a7398309f3816c7457b2b40567683934c0,0x32a9926ac530481cbb9b2d076d2cce447e6db108ebe8704002b03c36915328bb5e5ff2e215b9b384268a14dc5552d6dadb38a2ed9b9d446b32ad59edf8500f0c00619cfff065f5abf18853f71f399720a85d1ea716490a69f6c5bc4b9b41c140,0x510f50a525e50430135ecf772a71b6f79173b3ad1c604c636af290bf8e56fbe2ab00f12149e3005c9ab074b528da687c4e01cb7be58bee2e2d86472a4926925ad6cf004fcf61043e33e38b08eb824de2d537334f71d4af03e909461e14a1a9c0,0x510f50a558ffd3b9544955b28b5772ab6eda9922730852787a94e3286d79a6ec83acb1a410b344dbc0209d435e16d5611a7a93c31011d353e8c595bf73004762a8faf459eabd50a01a94730a597a45f96111482dacbf26c79800cfeffc1581c0,0xa9af0515b96a798b0777812b1a9b135dc96fe84b9cb3642d40fa43a569dcec0bebd4c78980025d2802a6719d5bf9bfb0611d7452596e3c2e6b04e1e03b246b8e1d2f3238eefea0f7bc5d8d11e2d4737ca68ad213d7453d9c26265fdc0,0x510f50a5bf3572cbd61e62294d22ea888e0886ab933fe12fec66a5c97fc04e3818eab205ad9540b263c447c9d11f7f4bf008b12600cd0278e326b61813f6af5e2e08f105ee2959e5b783ce8ad450352c684e1925699cc644ed9b3894c8c4dc00,0x510f50a5f25042551708e864ae08a79c988fd3fc429e6eecf3b03fc464470f58b1e03e7504a40f7b4db4bbfc23ee675e27f49050082ebf6ab14a12c34070ba2c57e8e694690373cd8925573c72447568d848aa91169d1fa98b6d4c3a607c4c00,0xb277a0c15092c89d3c1efd755aef01ae189be20e3cc548246ad43405448e84bc0e6bad53708e6b6820ad968d19ca2af7340707e9f7682e4a9701d22e821aeb67fc3a4ad108e1ed2ae3cc97430f666cc1f7eb0c1e4da56560bfbc5c800,0xb5a94db9e4a17100f22e31dc5c35b31175d8d0544b4106e47516e01de473d80f8cd3c9028474a702fc098edac8da565d65a27944db5ae1a0c5224dd6f10098e1e449dd6a7e760dd809c46eefc360c6706ce149422293f5fde62164400,0xb8dafab278b01964a83c8dad9cde27e680ceb92fdd7ed2ba41f48bea15ba6d0a737080789bcd6978401dfee5be3121189ed2765b82a8d37e8f8993936f107f36608b46e312ee2bf07fb2a8bb3513be9cee01be0fe15fa7d568c8f7400,0xbc0ca7ab0cbec1c85e4a8906810587dfe6830bf34bc1d6509eadc87c3e5e3541095bf382c3f7a352a4602d206c145b8a23bbe93c37109b7709f3f3daafeb0dca00d78e5fe8dfe80bbf9ae7a44532d0d565a75e0c164e38727fb772400,0xbf1c42c3efba9ca7052dab182715f1e9c616ca11fdd64611695661e9c6e39542b9e10a1aea50d9b8fe9e5fcde573568f205619e454f30a070cdc7e892696c25d2f8f05bcce0968c5943ac455dbd01a6d0b6af3a62b3cc90fa61993800,0xc22bdddcd337581e2d10f31a654713a5ac4cd09c61ad629895554479e98ed7343bbe8e06c4fce62bd9ab306e735799339ccf98ea1e0f8b617b1fab8cc1bbd662126b0ed2c6e343885fda7c4a31972c41baad8c4f7b5a210a992d6f400,0xc4d54356a3e710da92f18ce3e143bf4f6fa9dbaa65a2e592267278d182ae34ecb96a129ed8c195a3de08464d6a7ac1f0eb32d71def79a1ee04ced508e2aba80181662ff733244d6c86e9bf8307c959610b31e75be5374244e60faa400,0xc718733161f4bc6461d1366d967a5cbea9956b66a6ca35acc54816616533c03ad4bba78fdfa03207fd0ff571eafa118236b672e8fc7452911586db229eee8a32c74b2780fa70040d08353233d89e5dc4739b6f6bfa25d2e20c71cb800,0xca17055a6c8768a6a15ed131a8daa8714663590c0ad5cf6a8358914d62c57bc9546aa48ab8a62abaa420c833fb024c9311963be8a035a39aa3980f5f99d3ef8629c5b826034f4576810a5eea3c05a081d2a93a19cf14637f32c301800,0xcbafdbd6b679421466e5e0a8692a1837e49189731dd2116989667a59eeecc71e7970ebda539d006826d7fa8dfe0c6346142757ff2580952082b3442ab3474b6e284931e39769153ce8e5b831b92908f6b07d75eaf8f184b97f8e08800,0xce1da209118de225381b38576f0712ab8b19bd56f8c3b8a5d38aa4782d9cd47c65019b4ce1d78e5d513a313be7047709cdfe236257206aef4b1d5f2578333a3f4f644064348b0a0fe241ccdc3f3122d182d9660eede01556a60477400,0x510f50a84acb48e1d1cc919e60940348708851a53136ac2f212f45dbccfba89d0b3fa7b0a844411ad7c847abfffda827473e3bf49a325056ec15ae071a0764f05d16e037c9b66f6d6db2fd2e2c43c3527fc69dd7fd3e5d67373579aff14eca00,0x510f50a8b100e7f453a19e15225f7ab02b561c8fde86b8594073ef2502f01ebade10857a01baf22a236bd9f273d3e0efe5e35707ddecaff07a79ea99ffcee6601d50d7d41485ef31464f3a44b230529662bd2ec10e97570abf06a670c4118140,0xe217834aa700adc74d81a619eedbde1b11011627df2e4fa557756c9fff8dc91e6c9f8c7b857e5b2871f7783aa3ee825014dd567775f78efcc72f7d2a840ec3f65d0e973e5e63ff5b15314221841ebbfc6868b884cb7b5153c64977200,0x243774279a442aff7b86489f46a40a0af8f3ccc5c72db494fa3e9dfba5169aea24b4112385eddb68596d72359b0b246ea8d6ccb8c870a15ebf3f54c5c32e6b4182fea3d133adf9017d7704082ed9dbb5405f9fd60d4ced96be0e2e577eb2c1bf2645e87a812fd94e46242823585da67b2d152664f87c2,0x510f50a98a32d9fba78658917e2fd86c984b6bc28ed0d232c2e5d6dee1c72a1bd3fb14b4b966c882c77474b9118a070489d3d8967bae725d132009e985e4e3033f755e9d1979ac58801700d083422e24e4d4c35ca9945c104517614bc0403140,0x3650e1a4f542bebe96f366468f25076abf49878a06d3cc5ccd24b416df84f4570f8e14a19ce00fc0009906ea4a401c679cfccb85166729e62865b95e2ef6abf717f2c4a0b3a8d6e482672911c010acd9a5424886a6681dc9db5363b4ed933f2cbb5031446d741341c59f8272ff85fa9576db05ce807c2,0xee63906e14db1a56863d1c476d268bd3a5a4357ea684f656650c4b3a05265aa037e16f027a3e60648847d610fa2801e2457c798e1753c875e9d6fe45d994e45ef2c479f571c26c7a0fc6eceed1f15a1e17c21943ae2e912cbf7611140,0x5e67be7b59ac27c6de041719fc26c74dee70abe90c8db2764f67ce7cc74920539e32fb5c9690eb59543ecf80ccdd78dd00c6e061fe1c5e16678169e0f7f769aeff865d9c9ae48bc1f7ff6ac14f7ebe78b30a2d1793db7eebcd6abd50cb5b04586dd93ffe03268d61394c03761300d61cf0bc67d42cae1459f0eb7b8b76156cb89ed24f1a4444787628e8b8d12135b50b1b0c681d68520578a41,0x510f50aa09f5e0d2c9d0a825f06e2e23a62ccc065a5c63f4bc88c196a890d87b983c3d844eed4feef8667c5e82f3a38d6782052d0d2eae44a700c66e3f21460cb5bed3438368a80cf2a78f9d81c4605c58910d7961e903fd6fe485432a67ac00,0xf4be65e750c2eeb23dc9c58e6180b64e4cd037d65bd58839985fcc071a900871be042e69335ab3633361cf139318b9fccee847c6db118851f1d1b4900629435ddb077802ae9ea870cbbd93ad50763e9f0d4b4f774becd8f1590b82800,0x510f50aa702b7fe54ba5b49cb239a6eb8e1afecc6062f7c6d374b035e256e1878482fa1d4253908b12ed5e2b864f990143635f945a4248c91a920c90ec7f0f35afa3042b3257bbe7433ef7c88eb81e714b7960457642a83b5c9fa2bb41d83400,0xfa55549a53dc9560bc62e62c1089fde4d7d600faeacef0b2b34ec8b3a8f1fc3d23c9e75e56db51372a321c60f45e46393875e4ec1a1ea0fcfccdd547a367c6f0d52dc4328d84ad3d6eaf25be6c320dae54d744450ab88b77477097800,0xfd870192e7eb3dc47270e184f4b15dde3d8a53be47c9d2c32be6dca1c11e3af659abfd595a385fc23f251b6a320a524b496ff7d5efcbf0c3d57807e0ba42e8be6d9e6d21ac4f5987de5e1e83df2df64590a407a3bfa71b65f2a190800,0x100969cabcae718a3195403969ac1c7e81d1e11dd0b266409dab09eb35a1b24756a3a7100a55ec177e8072027ad324ead6995fe77792633afe22912ff2fc38a6de3876d3fbb3134da6da092ebb9c8d254c582f9db5495ac031903b1c00,0x3ac4b41943b0248e23d3eb7b57dfc6bdbb4058e99856aeb877af0b8fe78b4e36fcad94b33347246b264ef719191ec5ce0ea7085a1925afc6adbf4cdec22160e036cf414a7cd0668f7574ac96a26920cd28c1fc9149bc155da63642a4c1049200,0x9281c52b7f4fc5db9e4017ad3d0455792307bcbaa35dc0aaf06e9da331aee8bd792aa4fa3219af729760704fa9ea30440faef8eb62d50586beeccd07ed9897d0e0e54b2d07b266aa8bc32e1ce2c2f1c785a0acec1ec96c57ddeb7f28410a1148bc69b2dc63fdac2a6b2163e5286da6e1d30fc301cc148a0694f785746f0257a7ae8e414993d0cff2237a72c8aed80e3ce26eeeb883,0x1e65be4a975e43e6e89df756d5c55033f4446e828e01d0abf8af3f2bdd3a7cc2bb7e6c0cb7d68dad4bc7659cc5f0b8a3efa2eda20b67ccf74b6036c083229b6549890d839d159458058338895c1a94825821c8e9323e0347c0a30ec4c3330000,0x1882511d8cec367197c46165bf7a644c31d6ba364bce97a9bbccbdeaefe8829c98a3298d0107a4c0b0a7884b100579f21fdbd6a5228dee7faba446ec28ef771c2ced020d72411fe0271c16ef674547f36a9733c0d8dd3cf5168d44fb4cef1dcef768d2c670c29531c5c269aaf6dd054cf2204e54fb5c263c09c8e1f61e939c8ef592ffeded6acb91d5dc977e537e2e4da7b2b07efed49f54d581,0x510f51a74ab2965e1caff047a8a8af2ccbdf5122292340387434c973e6e96cf607ec26f3d3a5ce7f7a4d682de79cd8686ac44750088e8a7963f3148a935ce59db6bb4a040fd5830ada18e1ed35c1c90d50e740f3696a343db3df00a589abc00,0x1954c9414fd5f097e2c1e3d1d30493de2ba25ed182cdfe5b22a637443f7e717a568459f015f4596da3c85d02f0f4de28b2577a8496b81f9a7bc69e49e07826582c4bd99430e589fe55473e42d9cdcd1138e82ebf5aa53cfbb4b42af8beac0c00,0x510f51aa7c5f8ef22b5853fdb75b0f685d744ba10c4ad3595fff9b912795447c3f360f57a0202241f7b09fe71a976ca9032fe8043cc3d2c91c6d986986156b9ee4740773768c5653e4cdbb349ebd9599334949925c69844af33abeb273b8400,0x510f51aa7c5f8ef2454cab97b06aacff525de2b6f272f14ddfd8f525c6596d8ad52f872f81af9c54384a37bc5fa34419876024bd51334e4eeb1dfb45c8c992d1acc08c4e80d115c7023a36e9071fd0e9fd9b76cfc7b1d23ee3f028186568c00]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem iOk1 : checkListFrom checkIntItem 48 iC1 = true := by decide +kernel
private def sC0 : List ℕ := [0x3a5b5763d6a30e91291ab2810b7b8f0d46d7cb4006,0x3a5b5763d6a30e913dae3c0e3ffcc7c67aae4b4006,0xd9108a121dcadd76116aadc9256ca565c7445648cbc006,0xf189542e3840aebbf1ebaf51305ce6a54be4558b72006,0xea5aadee2617f1a1a43948d524ea711d3b0c714314006,0x6e5fd5b57cd6997985447e36c007fecb4005,0x12651f3f677db7e3881d449470f9422078a1274ef94006,0x54de3eff489d7f416b98300cd526076a465edeb512d8402c24007,0x69152d98134ce111695461fbd0370ef94005,0x408a8e974d8bdf93dd9c3d9e32f3d2f372005,0x4f1b458eee78ecefaa70ff8d2f9fa03e0b4e8cc1754b106,0x8171e83649b18a659dccfcd6d45e70a6a0005,0x8171e83649b18a659dccfcd7b430902ea0005,0x59e6f3abaf57e8173b5c61e6a0e5228615cf2c2f9fd6bcac248007,0x8171e83649b18a659dccfcd7b430902ea0005,0xb18ad28795163fd7bd7f8700e3db986f759c7ea0006,0x8171e83649b18a659dccfcd7b430902ea0005,0xb18ad28795163fd7bd7f8700e3db986f759c7ea0006,0x1d984fdd3c48d188090bb352e25f68f41229ef84815e02952a48007,0x3b90835319fae8174906d91b4cdca6e19bfc1188b574618238dde4df86b2a087349bffce577b30ad063d5e7d512b2d4934ee17983f33b4b5800f,0x6959c62da25990f8e226416222e7f6d4c47d1282ea0006,0x1b1a58f918ff3a7340f5eee9fc9ef3c6f80f7bf98019a6936a85dcb719610902ea0009,0x258d12da62df5faf4b096e765bbe0e5bc8d4ebcdf06e65070933fcc6a0008,0x59e6f3abaf57e8173b5c61e6a0e5228615d0784815e02952a48007,0x3b9083516ad73522c2dcee04968cf1235626f4ca4847f041128afe74bfe260a947946eecde20507db22d54659ca8529ec5545e660fd4f935800f,0xe40b137b849395b83e150ad33db52aafdfdc53f8c2ea209edf0087,0x9084396761ef8bcfc9a33f39e31a6be5185f0ebe7e6006,0xd912339aa0d9d6bacfb4ab90f55e9f8a2b0cdefaa7d2e470e90d947edfea591fef2550b0cff08a,0x21390fee075bfab85540638ad3c901a963c198d45e4d7a92b21b437e15e02952e26009,0xe1058afbac2a7ce9f8fb74759289b52dbb237a3b9ce36a3a6ecee52ac235dbc70d2c5439ac710a,0xb18ad28795163fd7bd7f8700e3db978fe9475ea0006,0xb18ad28795163fd7bd7f8700e3db986fbb66e6a0006,0xd91c904ef424e940e63cb1e6e9b06f94e3986cbbb46ea0007,0x212b9fc3208b3710eabae5e23b4c70d08efaf0d1e248006,0x8c96ae016d1b0ac99d77720a3d25b2427244c21a19293a567c01d1dc358008,0xbd5a569fb924503ee8311011ed56c658e82e4981139ab6c72d53b628e8008,0x15021cdd2109863117399e5065b00a9c2ed2991940ecc3912f07e347ea0008,0xded2bea720ab01efd985b8c3e14690f44f6514b9ce0e9287737ba6aea0008,0x7d5e605a5ecd5310c80b2174ce6b6f70f48e993d1bf31567486c4465d60ade83d20e751124ec126a000b,0xe015ebdee3994d51dcde2eb02ede9654e998f270082a0e6a4891630a28008,0x8cc7e1c1b0c78bb6d46ddc02cd6a0d330d6d0bf1feee62d9f45674f5ef630120d4d80c77fd9ab7a184fcc958b5800c,0x3864234df6beb38785d492b9b13f96e30a4d11a7858fe9767f8f9df31751c1bbaa07b97510c2f74085dcc4fc57ce8b638800d,0x35856ffb6433bf27efdb842e27f79bc33fa5f2ec9087080a86917942a2398979531b4162444d575c073e98e120ec953a509f457ba14241a3c418c6a1282ee91810ef19bda68a25e6b875b31eb1d254,0x1c70948a0973de904ab236097190a9a0a0c826f75994dd9d4860c6d3452d0b5865d31a673dfd94493dba216f86800c,0x71e1469147bc268ed68ab775ebda1dfd3a4cb22375b506d0af11854973262d8f38654d65db9d78d9e222308b9966912452feb7fb238bb4c6b9d24f,0x5ad3432637f043a3ce07da967166028f81c62f0f9e4eb9991f602c243e42243302a61288046e7adcb2800b,0xe3a61e42783031cc96964b0e15f48d75e35aa1ffea805b7f60dbc6da34ecccb0ed1cd5fead8483cd9e9fb06b15f600dc85cb5c5a7e217fe7d3a03691d8a9a9c3010841fe59112,0x5a0675e833bcf6399eaec6fc75621844444085f5eeb743092bc7d3afa3c7cfdd30c03c6cb686078620800b,0x16382909e5e9983bc3b86f21eca80d5efd7780e0edfd4d4df9e16690edc0f77f4ef288d3e22f7b44d29ac3c1c02e03f803cb987ff18cbfcf9aa710f,0x11e7e6b75534c51d8f92eef493d29da4c26a0f69afcb5421c09ed9099b4b208,0x10cec75f5222175fd2dd5abd65a6d9fb48eb2b85672010cc5aa30cead8e9fa38bc945b466e2ab89712494166b854b52f4d4cd7d39323561b4def0cf,0xe40f65b8b59f51ace8447b32e230c4fc01b0e822ae15bc82a934c0fe8f0ae3ef4ebfe8005da258a,0x46917b5b3019624e130b0902ea0004,0x9d00ad5d59234fbcd5e1254e260666b66005,0x34ed2f9473ce7d89c62fa29e2868004,0x953e61eb7538b3169c6ef72e4c00f6be0005,0x6959c62da25990f8e226416222e7f6e8e50058a2e94006,0x5eb285233c481b096567c82d0233f9052ce9a7a52d5748a2a48007,0x63de0a07dc8f6c247accee06ec49d1cdd486c8d978006,0x233f28371a6d70c064a5c84ac47530ccbe005,0xa5aab0ce73a039b23a13408d099850fa08592e186dfb086,0x6c38687ba418e167be26cbca8e128b42f3affe2e9e006,0x1b0e1a1ee9063859ef89b2eb3aa447e4bb215976bde006,0x8b7198c1c5aa4eaa66a381795e0ab36fa7619f3dede09eb4571b5133425862b9c7b089,0x62ca8dfcba9f45d8684c4f2cadfceb474da3135e9049222922a0107,0x14fcc39c5b4ca45d48719dbb80eebe2ac45005,0x41df11bcd90d542cfb64354299b6466458d6f32403debe2ac45007,0x1aaa92ab2de1e1905494913aa8714b000f348381ffa5006,0xc15263410e8c0caf2a1ca851f50d11a3caf13cc602f4251c9f57107,0x2622cf557425336166fa438c40702f6be0005,0x7d328f885ce7d3f61cf13a5b52daf70eb3255673b05014b6a0007,0x2ef2f27f6e5994684231ab16b7fe6df664f497403fd3c3828e8007,0x6422dcf107a8ff28c8192690f4a57c93841610725f035144bb2a8c6a0008,0x20c9abec410c072159afeeaa06b10117684892036bbb4a8ad01fd5a0df61f3aa7d998d16fdf6044ff610b,0xcfafbe1c38d2a0ce5768a553c71dabcb65c44b003b936ce1b40b107,0x109671f3b454de8c23876170ddd486c8f410005,0x1396036709e7c6716f61a93da6382c3cbc7020656c2a4a1774af24cf410008,0x2946feed8b5282543bcb3c2eb68d0b979febec8627ee4393137199fbdf0008,0x76d54dfb22abb27b28d0f2663a7bcc649147e2a0378ee327045de95741dc108,0x1bfbaf7b229488f1684adb156485cef2410005]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem sOk0 : checkListFrom checkS1Item 89 sC0 = true := by decide +kernel
private def sC1 : List ℕ := [0x11a6fba71135ab84044b61d92e3a144cb3a330d902bdb5d32410007,0x4e2a1fcbf79a17495834e2539f00004,0x37d648252f2ffada29cce3d43c18e629185d49d6c3bfff436519fc4830008,0x1f575bfb87077d8832348778beaa4760b74341b10006,0x56488b70d9cefffc4f290933e84ccc1b10005,0x1274354f6be56bb84f835ba140e2f5ecba3b1b5bec90006,0x214a1189b881749766267b8c1cd7abb8fa4c3e360f0006,0x46917b5b3019624e130b0902ea0004,0xb18ad28795163fd7bd7f8700e3db986f759c7ea0006,0x155d52b686a78d0190f33a673841fba8edb2065379d0b7a3205869e2e26008,0x1f90d75c5cfcc0d3da1e6d2e44d3b4e6f234144f10e815d9f88007,0x538241fb31b350b1ce0290c1162d602d2a48005,0x211d494f5d4a641752d91e1922cf5fe5ad6b845c518006,0xb18ad28795163fd7bd7f8700e3db9311b42f2ea0006,0x9c36e2caf0c327911c8986c255c7d2afa5f058a2e94006,0x5eb285233c481b096567c82d0233f901957e3aff1f5058a2a48007,0x2ac93d39807431bbd6f339ca58351cd68f2703299e733dd03ee721475e84852cf8009,0xb18a81bb30ffc96ce6983a6624239311b42f2ea0006,0x1c7f52eb92aad1753955c627d70816b07d131f51d836f0ee650bd97e94008,0x47a97a6808f5c85ccc2cee983a58acfa345ef13a6a762042e26007,0x155c814003783db541fb61129a10bad2937194b1173d9972f06255f0b58008,0x29e49ad95e7bcd760c296d855628a4239d1250775f741d2d1920f6a0b58008,0xe141b7ca3e6ca6ab522962a348625610b1d67f8e314084bb56d3d2830848388ba8009,0x8d5d0440b166925c5f77fc0644b12c030285289cde006,0x116e71d40ab270a4f9975347288fe19e951ff899cf8b3f1992f3c27d39c3a7c26dfb089,0x21804725a86384ef0382f5c4adc5a60245a27af653762c712bd3542d1a9ea8b22ab109,0x13bc6c57b05029e47560e3df59505bf183ceffe2e9e006,0x83563782ddd7008c519aaadbfed653cf81835d5281c51732e9e007,0x3a6e51fa0a24a3f7bcbe5bb6111d287bdc57d694223578495b5d7a41317b088,0x7505aa746f7376a78309a8d990bc918b89da953a3b18405b76be65199b0474d1bcb47f5f17b3debe037d590ca010c,0x7e435c2efb0aceb731dfb59158454c07089a89f5007b97fcde007,0x40a4f84b88d9df2ea48f257e1f710c4dca46ac232290ac72e9e007,0x14ac2c11313c495d993018039345bc95ffe58f84fcf94fd670177b4cc1be7786c0e25d5754d10a,0x14ac2b3f3f5e1d20f9ffcae5b3bb6c2bcf7208b18b7d0bed5e5fe471796b3d939a20195754210a,0x11116882924623a0cb80672387243dced758e97ac4e4617118e8a3af06b50b91e64bcca570d35547398e0db0bf32a05426210d,0x7e435eb3ecdb37e79f13b3e58da24731361c43fe422217fc65007,0x41ab01c6713617d4fdabcf6e1942812958b5146d661656a2e25007,0x40a4dbb771c585e55b83dee4fd69dddf5c85cda219207d22e25007,0xe5fa6cf284243f1936b7da3b37a9aacc4830cc74208dab7fbe400fc9f57108,0x1bed5bd19d27fa056430e2e7cda8a9300383654329e9b5993390f57887008,0x168612938f0d5e40a8f7487c5bb9dba092d1428a92315c142945ad9518ebe33787009,0xd07e6bd458bc57c32ca93f484343a081301ceccda4f0beed38dfef4d6e1cf2e3d62be3d851df6c41cf93a78700c,0x12a4675ca8df53f6538da085d3e37b3f8a6bae1c95d93b579a0b71a98eacf32735c6a80a4ac33d69a0062df8700c,0xe101d3b2cec58935c11fd05054de74c7551851802c56cd80e44273057c995ce561b9f8844510a,0x2d5df80aa5a78323f67b68932ad6f9fa6b42f2ea0006,0x38e223a6e421ad7a1fe20b2df40430e8d98ebe5414f90d61e246638b73098933f9aa87722643ed619600eea000c,0x2a083b4a235ccc88d5f1c7d23e942b78e13cda9bd7fd84f28760151d0347cf0468009,0x32116e7883d47f94640c93487a52be49c20b22f711f860266a58a2ea0008,0x1589d9b55ce9b148758d4b7f9bad38704b6e8f26d22a58a2ea0007,0x625d03c4c32415640d0fcbfe07dc9c1db132e1fd9c25860f43f6555936e6b38c91ad24ae33898d70f610b,0x98bb20ed846013ea6c1602915fb8959980457a234f75f11ba2d6ea957e38c23b27ae2006ce32b932f5be5ad22f2e65fe0b10d,0x15b1e3fb2f35c67e450545c3e406b14b9495d0ee10541757430007,0x93d3ebaf039efdba7ea943b647ceca78616af1e74d79cc880421efed7536ef9ae3e8afb3000a,0x1278766e2365ec13a0c61d342d9b023cd5a7a821b227489225db34d608177cb87cd762db3000a,0x14657e44f9a4ddf04af35a5ecaa355fac1b0c085a29059d0fe455ae984e0e8c1651b40a864dc10a,0x564a3dcc5f7e807958766a16cab6c72ea0005,0xafb74b671019f01568ef01c056e7e4b1c4ab9ac0cfc66fb2f94e6f96e1eba7e7dcdfe96e0f405ea000b,0x1391f850c8690f5ea55bbbe155c7a5e6aa9519ca91b111feb2d0d6932c8008,0x1e7b177463f90249db527cb56e85bd8f443621effc13ba2b2b2e998ae08b711928009,0x119078c16c233bf11618d6828b281d31653ee4c8e20b5cfb02748f6e863c16e89868eea000a,0x52cd8e121a77e8c0aeb67eb699b3004ee30ffe38fd1d2b825597d83bbe0494bf1a9ceabfd02d2d4ed1ab80c5504778f86051e0efc152f43efb088bbe8a818f895e6dda6112,0x18ab26d9a2bf1e130a3584c448a2c0d04668e724e0137e2e8572b3970392cfd54b561b5e06d434bf51fae8e87ce44c3eb6a60d103f757d5ab10f,0x62db159ec0437f7a38ab1d93a14791d37962c818605f3fb7756db512b0b5f5b9e00d48914c181d908cb10b,0x1f4ca4d40697b4e3e1ba47844813ebf447f68387ff28d37430007,0x155e5f63ea7c1f20098ec647c50f2812373accc61d6f3d3dcf0616a25f0008,0x12db1f1bf1bb8762197339e1d44ea37274d41869d17010aa53b8f6a25f0008,0xa64529e5e15fb54473ab0f11407646cdb6bcac24c4c1aea63e08fecc86c51dec3c53c85c0fe10a,0x38fc9e9bb8523b2cafad299a22a301b171927cec750563a9a2c515b650008,0x3e150a2bcd37778e165297aff3ccddd7fe39310ab5f9a24ebc75808c2cc821bd50009,0xcf36d8a141828a1c5daf6f6d4e246dfd01fc1d5ad50cc1318f822dd940d586b9be09eac1ecb4287ab50a655000c,0x6857cf5ad090ce1ecb76ab5eacc938e4314b6eb60a47a610620d4ad6e3d0e50fd6ffbd55000a,0xc6c1f2a0ddcab9be2a7906f9f4bf4da72897b72d6009a25f0007,0x37d64a649cc79a2911939299a85e219a632fd368aac6a9c5df70701dd0008,0x1becf3ac3565692bcc902a33ec88779064b73604aed33daa364bb9d540008,0x11a3f98073a75cdeb1d86dd9ca923f2ab38a84e8e99659f0c282c04830008,0x1f575bfb87077d8832348778beaa4760b74341b10006,0x56488b70d9cefffc4f290933e84ccc1b10005,0x5630ff2a59d49e2a9151db7f930dd743244701a2ed3a323ec90007,0x3783b42b79b286ae4cdc717a65d8bcd5f30a2d20131052c6ab2ec101d0008,0x1bc76692fb063845924f7c8e43ba58163f188e8e76d2c8fd99c10ca1d0008]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem sOk1 : checkListFrom checkS1Item 169 sC1 = true := by decide +kernel
private def sC2 : List ℕ := [0x6857ce48574ad4c1943d87ed6e4154975d7e50af643b9ec86ed4ba1fab2f5f88100be599000a,0x2d4986dc834928ee196f6f288377a8888e72ea01d0006,0xb11d36dc1a4d0b3e34fac45f21a51859c1b525a3bbeabb2b732d2c6e77b13650009,0xb11ae375187223195ae1bc40b06b0f5cb4c02768dd8b02b0261e095f06753650009,0x23fa04862c0d3232976e14a121c11f4e033d1435dc0006,0xea4135b252f67e5a48380fe6dcb96d0e118a36550006,0xd5c69124bedc522188e35e644b1d8e1588d78a14860006,0xf300297f5087c081cee7973e088aec5dd4cb160006,0x69620b9e87818e04b643d2d95e0efca60005,0x29b666edcbdf2c4e5b20718828be2d15e0efca60006,0x115a5d2237361eed3da6bda5ec2502dcdb24c5f2f630ba6192bc207,0x1103cbe3db214d70c78cf7fca5fc4f00f882811dac5964f92df0087,0x16a8834fad7d7f06f4247aef106b2a6f95724f4d499de1f2c46007,0x50dd23929bc0115371c71902530afec347737f846dc8d31d07e530b6669108,0x5eb4110b44fcf01b2fcdba4b89ebae13c88072f880bf55b2c46007,0x653a3697b3bc34a6aad4d4ce8e33a0f01ddeeec57b69a88de1feae1096a2f8dad3f109,0x5de785b73fc5d8a329dea2cb9213c95437cb6a5a15e02952e26007,0x4f9b62a0b6b98ae6461e84addca60f19d2e2fa4ab8f3fa8e4752071f58a89ddab70c95b6226d8c0ee06adad550d10c,0xfbd92b4a1d57713355418d5f15e02952a48005,0x63de0c2602aedaa7d634db962e03030195d1952868006,0x63de0c2602aedaa7d634db962e03030195d1952868006,0x1007a06190da928f656db2d1c0a5bb114fc9ab0fc173090eb7eeb9286dfb088,0x1bae78cd1052c3676aec59aa01ba1f8788bcb115b228006,0xfa2d4798569944541be617ded34ec3d10f9304e57eab4b49d36afabdb14930c63e04294b4c3fa3429e57da528e10c,0x431930cedc84fff92c7f59daa636ad3e8bacd48eec7562f8ec60139dc98ddebeab045a56662bc9e70040fe622fe4181b2800d,0x38543f8cdc67dfe23f941d6cf4d53a101d59a140f072d488ed1f848c4762588abd5bd4ca4c799c45a232a0804f5ffaf0425bc7841a110e,0xbe1c3a4f192094e201f9daced638d015c66729b9939e229a6bf63fe17bbaba0660e3ab6b2d14552c4600b,0x2e0103d279b449a661db1782a90e1aff3269ec4e4261c51eeb67207,0xa367adbda539cb76de5e4ac8e9f2dffafc63c0cc92c6d17757a905fd24b9a0c1db379ea3640bf02882b8308aed7c8d8490cf2449afd10e,0x4c167174c4570b1e52b2cf13c6dae87c17ba4c0a9724be89f171d3a2a655592cf31109,0x7dcbdfa1cc5bfb800b166b26c90db4e9366dd2b884293f5b2b778b7bbed654e8e8ffe1c351667242c4600b,0x6ea34f63627db54187a0780db22e8bf4c57a6cd5ebe69b9ffae19a7d2daf4f61feb1602618a91c3db0079bf65fb10c,0x4e49cd89bd7042296b1ad78fce824aebabf9cfd4166406c7a9dddf0480840cd5198ebf5ed06286d45b859346ec701e8543862dc82410e,0xb5e61345ed45cfe80fe7f0f0ba9e489cf5332f4c0b7f969041cf2a51c5038bb0606dadc155f9fe554ce0e2eaa41ab79ba60a7506c63fe43ea600f,0x234f786e04e9a96b25a302015ff4015eb830957cd13211f0d4549be22f86a8054ae4cea3db3e428e5f094a4c3ac6645dc1fac85b42ced84717010f,0x14ac3eedebd2679af5421cd39381cf7d6439e71c7a35cea42b82a6e8a3073f01eaf091e1ffb08a,0x60870825915f1164c63a8dfde6415bee353b1d31ea247f1437ba8e631426abd2e91e6ec10117d2ae5710b,0x4ce71dea434bf41e8adb2d9e09f981771175427fce41e86ea5e5d90067a208,0x4c95e241a122379b350d36a7e8cb239e538ae580d1670db844d18a605e8108,0x3abeea7f54f745f5a4ea1ec99cc9bbf955598a62a96d0beaa78356033a2d108,0x5ea987848441825ee33c805da945d1c2b59dce69e6d414e4dbe890d947ffe398c32f659a9ff2d65567e10b,0x456dbff4b1d48c530fbf4595596f11f4e4daa431f7076bc7903fed7b9b4c85dfef8f056057e1d84c61ac4b517aff5195a7c10d,0x13db853671966e629791aad8be8247bbcf71a60f1c1073413854177951170797c647d73c2f7bdb34c641d219c5a194440f92e252130e10e,0x33c0def95a14afd6cd5994f177d4ddf8f546cd1700957f47fd56d68cdd14dd575e8a397b88a8d2fdf8377fb9e516face58136052936b05761e10f,0x165609b49b347a48692dcc9bd93668e69f827711ee0ebd6f769e483e9b2b8c542cc04de2b24049de745c10b,0x8ba28c98b1f32869c235503422dd84301c4d840bf55aa6881b1476a942d0e4a6883afff94b62db056bd967f13288feae3210d,0xa53ea02061fc8fc424be03516b3cb422f2b73b96e541e4dc80076ce4a988dc8fc25d904e64910a,0x21d4eccdbfa6d52e08b7be1a5b35b2f0d7593a4ffdd093022443bcc12c90afb90a4052be64b5be68d776ea4263a2c74c4020d,0x281c740f811ecf709e5989b4b2c7b068dc5319459c353c63ed28443466d0686f0ce36e936cf66c5812a34984b469f525c6269ddbdaa110e,0x8fa24dae1a5f3665032f5a743873333f5cd15ac3f4bfaab05b63e308c832c382c98684936a30d21af6501947a6ff4f32f2057d0fa54886da2110f,0x63de0c2602aedaa7d634db962e03030195d1952868006,0x23593fa41d0ba87cc5b289d1c274b553276cd443df0eabaa6986127528dcb8ef5609907a4a4045863020b,0x1f0a9204bbc49432680ad2986e39d498eaebd6541a314198bf71a17aab751c655c0209,0x18f783097e1ebd647ac65aadad961588195d1952868006,0x11e1af6d99847fc63027e01f6a491cae79323e6fc85fb69a0458c7bc9345ccf840ca5c5ae39932d286800b,0xfb7095a0e016bb04c06bb0f7f7756822c6d9e6ca210822f138ac6461ebd97d1296d8a743873af31a3c24353284ba431e1c0cff5a276d077a836c628d4110,0xbde9b627e4fd8e2918b364d972dcf4f4c842505886c0a23805afa14d7e28bcf14ed900027a53c77902d96ac45d2c6ce0a499f2c0e134fc24800f,0x459bd452894347415004ee4595fe975023a809b84eae3e07ea7014fb2054149780263834ae7fd0ea8fef7007996ffeb7602d4f24e4a3bafe4c79d6fe6d8f234f6f111,0x10675a8466e2e78c83080b9306a15a41383313f5732ac2b3c625007,0x1a54d4755b4108c2915524c613bae52631f17322af279574ce89f272dd9dbf31ff3b1f10fded4a7d8a20f7f4ef1a14993bc19e435a2bd5ca83010f,0x17bf80aac0189535cb6cc3003e4fb47b1a0c9ae1dad3656762e3925f3b8609988dc00752444615ae5ead39ce3be0ccbe6a6eb52f6e9af668d9baab8ecc4ff225fc9ab4b05814b85b6c3113,0x327e02ff99e215989ce078670768f5dfefefbbb981d7d6774a299f0c8fc45928de4afacdb12a28f8d9343229c05132d2c4500d,0xaedcd41c08d4a15af2ab8e313b74e581a9d1f862e53d83514d6f29abf4c1b513b9fb612a08d4703af8ba34f1b5cd2e52b70e27e99450cc395a32642287e8e8f78d292e3f7112,0x7d1412fcefd2b398b2f4d7373be0f1188cd031d23391d31b53423237d7928b14aceeef03893a96af375c641ecf0a9486b742e9c97bfac319eda44da2efa8ffa185a7b0b4da57efe712e2f327c114,0x45da6a7c2a14b380a79f5780d6ebf2f87688a9806f0cfaf8a1712019d921c50840af4b1dc49430d51c30af82805caf4ba6eaa7c25dcae806a650859b12ddcb51b24111,0x1589f3d8b037946c8ee2b3a5c2a3a1d42518b50461211cfbdf0007,0x6ac3266bc8900be5ff44b5eb34e71923e6569a722fcf500aee377733f6b116742f55707bdf000a,0x37338664bfe1a365d33778c68adab953104c42163c046cbeb559b1b7bdf0008,0x11f45e091f6160d825a40585d8a13d53a81c00b6d9b4f468e7ea29515c277a8a327336c08ecff45ec0c0510b,0x9e13721fd840ec82fbc69a3f639dff38d200cf28dea5165a59ea0adc26661e3a979e6b3b5972324c1eb0be960be070ed06aed20c000e,0xe003040d6c823034f0d01eac5da421f82c541fccc06c4f26606f9ea8a502df58943f7c8dc2f1439cd97fb78dff4ea7e8cf9ac911fa690b79ae897b69f3daf9f8e666e9daa8cf2bb6c2ba76dc0014,0x272ea42f7512af379311a44005a3d1314e5b571167da869166d652aa80bade21e971e42e1408405c9736a9d14b83c88b78da123fe000e,0x1294a0e1c24b631b55d02de40e7b07efae101252296f1972568159b78f9df79ff703d649656d2450efa3c74cb3aa93be8770c16788000e,0x310ea11338087a3765df3db9467d31b671171d1e172b8d59fb4b107,0x1cb59f4ea69be6743eac5d2085d0140ab60ec0aca266bc68e98dbea51e49ae687a81d73967155d905b31a8239e5510c,0x4b112b4199a8960fde4b60ddbbb034160922e847d7b00cd4344124adbd260bb9f079534db1e0d44a701caa869e7ad5e8ae810d,0x10105484c2d6f8085a358b8166714e2200a9f60613b224e8f9c1abf0b2a2158adadb081de8ce814eb1251d9e90fbe1e2e2600d,0xcfc1a1897087830c3acb3ac48d7c0cff7598844411797c6517ec919fa221ad3f144c2c03b51237122517ec52b4c17c9647a158e2fd175e93c910f,0x1aebe1f8f198c6613422106d23791c60cc86e63cdc0c5c4dd3f1211b34c0b7816986c3ed782286725932125414858199f8ab42b1da68e7777610f,0x60b1ced3f2355c6a565f5b26abedbb2b5c39919f7ff22212f31a765efda62263230ed2c9242d40fc4b88a705306fc5ac69d5d5bb2e8ed899ab14f0c12b7e5f7287586605d1b591864113]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem sOk2 : checkListFrom checkS1Item 249 sC2 = true := by decide +kernel
private def sC3 : List ℕ := [0x57f78ba0b9211fc8ecb77941116f9b42d93346e0d72cf03f6272ed661953e69a6f13a83fab54d686c420b,0x44a8f40d655f925552fb76fd8edd4b1e5b3eb5dba8601967b1152c543e0fdd14cc4c42a8b44ac3db4227226cc6bf979b4e5610d,0x1b9e6842bc6fb6d9489a908fa904be93a75d24b9dff054fccf348381ffa5008,0x13cf2a834686abe2729286b2a84a3d8e7986aba009d6f834f6e319c1e5d11e1eff88a4d7b6c5235df6ead58f911189e7cc7f59d2e7000e,0x15f4fd54a2bea28248e05eb9ec569bf97e66aacb04cb43a2e1a007,0x1df762f998026b09d6db475d8cbee423221d14cd297554317576acc0541739babc53f2c2e7000a,0x35a50639a815f1e107866d742c4ed0e260c1819d880006,0x14d349b4a5fa049175869409f47a712e8641ca099628fde6d7d9dc18db9d5565f900ee36e4eeb16301845f4b69c0b4545000d,0x385360f37abbf19347dbfc7c75b45bceabbd94e08c2a9c1c19207d22e25008,0x1d6428a43523a4ed46227e9264cb31178c3e5417f860eeae7e0007,0x34cada44540230ff9932b97eb2be2d7b2e8ec6d679e54206,0xb077f7332534e01ddb07b67aa37a8dd8fc4284b865e2dc1186f0007,0xfaef1165a8d590b5fc6d92c99f404969d4272220a39dd4b42162dcc086999dfe1d7f7ef20077e6d6f000b]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem sOk3 : checkListFrom checkS1Item 329 sC3 = true := by decide +kernel
private lemma any_int_ok (id : ℕ) (hlo : 0 ≤ id) (hhi : id < 89) : ∃ rec, checkIntItem id rec = true := by
  by_cases h0 : id < 48
  · exact checkChunk_spec iOk0 (by omega) (by rw [show iC0.length = 48 by decide]; omega)
  exact checkChunk_spec iOk1 (by omega) (by rw [show iC1.length = 41 by decide]; omega)
private lemma any_s1_ok (id : ℕ) (hlo : 89 ≤ id) (hhi : id < 342) : ∃ rec, checkS1Item id rec = true := by
  by_cases h0 : id < 169
  · exact checkChunk_spec sOk0 (by omega) (by rw [show sC0.length = 80 by decide]; omega)
  by_cases h1 : id < 249
  · exact checkChunk_spec sOk1 (by omega) (by rw [show sC1.length = 80 by decide]; omega)
  by_cases h2 : id < 329
  · exact checkChunk_spec sOk2 (by omega) (by rw [show sC2.length = 80 by decide]; omega)
  exact checkChunk_spec sOk3 (by omega) (by rw [show sC3.length = 13 by decide]; omega)
private lemma node_blocked (f : Fin 8 → Fin 11 ↪ Fin 21)
    (R : SimpleGraph (Fin 11)) (hRcard : R.edgeSet.ncard ≤ 13)
    (hblue : ∀ a : Fin 8, ∀ i j : Fin 11, i ≠ j → ¬ R.Adj i j → ¬ (hostC a).Adj (f a i) (f a j)) :
    ∀ id : ℕ, id < 342 → ∀ π : Fin 11 ↪ Fin 11,
      ¬ (∀ a b : Fin 11, (triGraph 11 (nodeMask id)).Adj a b → R.Adj (π a) (π b)) := by
  have hobs := obs_hits_R f R hblue
  suffices h : ∀ dist : ℕ, ∀ id : ℕ, id < 342 → 342 - id ≤ dist → ∀ π : Fin 11 ↪ Fin 11,
      ¬ (∀ a b : Fin 11, (triGraph 11 (nodeMask id)).Adj a b → R.Adj (π a) (π b)) by
    intro id hid π; exact h 342 id hid (Nat.sub_le _ _) π
  intro dist; induction dist with
  | zero => intro id hid hle; omega
  | succ dist ih =>
    intro id hid hle π hsub
    by_cases hint : id < 89
    · obtain ⟨rec_, hchk⟩ := any_int_ok id (Nat.zero_le _) hint
      simp only [checkIntItem, Bool.and_eq_true] at hchk
      let oj := rec_ % 64; let rest := rec_ / 64
      let step := fallFact 11 (obsM oj); let gp := rest % step; let tp := rest / step
      obtain ⟨_, g, hgval, _⟩ := checkBlueEmbed_spec (by omega : 11 ≤ 12) (obsM_le_12 oj) hchk.1
      obtain ⟨u, v, huv, hRuv⟩ := hobs oj (g.trans π)
      have hglt : ∀ i : Fin (obsM oj), (decodeInj 11 (obsM oj) gp).getD i.val 0 < 11 := fun i => by rw [← hgval i]; exact (g i).isLt
      have hstep : ∀ p q : Fin (obsM oj), p.val < q.val → (triGraph (obsM oj) (obsMask oj)).Adj p q → R.Adj (π (g p)) (π (g q)) → False := by
        intro p q hpq hpqa hRpq
        have hadd : R.Adj (π ⟨(decodeInj 11 (obsM oj) gp).getD p.val 0, hglt p⟩) (π ⟨(decodeInj 11 (obsM oj) gp).getD q.val 0, hglt q⟩) := by
          rw [show (⟨(decodeInj 11 (obsM oj) gp).getD p.val 0, hglt p⟩ : Fin 11) = g p from Fin.ext (hgval p).symm,
              show (⟨(decodeInj 11 (obsM oj) gp).getD q.val 0, hglt q⟩ : Fin 11) = g q from Fin.ext (hgval q).symm]; exact hRpq
        obtain ⟨cid, hcid_gt, hcid_lt, π', hπ'⟩ := checkTransU_spec (by omega : 11 ≤ 12) (obsM_le_12 oj)
          hpq hglt hpqa π hsub hadd (obsM oj) tp p.isLt hchk.2
        exact ih cid hcid_lt (by omega) π' hπ'
      rcases Nat.lt_or_gt_of_ne (fun he => huv.ne (Fin.ext he)) with hlt | hgt
      · exact hstep u v hlt huv hRuv
      · exact hstep v u hgt huv.symm hRuv.symm
    · obtain ⟨rec_, hchk⟩ := any_s1_ok id (by omega) hid
      exact slack1_blocked (by omega : 11 ≤ 12) obsM_le_12
        (by decide : 1 ≤ 13 ∧ 13 ≤ Nat.choose 11 2) hchk hRcard hobs π hsub
private def firstClass (i : Fin 21) : Fin 5 :=
  if i.val < 4 then 0 else if i.val < 8 then 1 else if i.val < 12 then 2 else if i.val < 16 then 3 else 4

private lemma first_adj : ∀ x y : Fin 21, classAdj (firstClass x) (firstClass y) ↔ (triGraph 21 0x3c03c78079e01ef00ff00f1e007803c03c00781e0f0f01e7bfc0).Adj x y := by decide +kernel
private lemma host_sizes : ∀ i : Fin 5, Fintype.card {v : Fin 21 // firstClass v = i} = seedSizes 4 4 4 4 5 i := by decide

set_option maxRecDepth 90000 in set_option maxHeartbeats 4000000 in
private theorem first_host (R : SimpleGraph (Fin 11)) (hred : R.edgeSet.ncard ≤ 13)
    (f : Fin 11 ↪ Fin 21)
    (hcopy : ∀ i j, (triGraph 21 0x3c03c78079e01ef00ff00f1e007803c03c00781e0f0f01e7bfc0).Adj (f i) (f j) → R.Adj i j) :
    ∃ m ∈ [0xcde,0x1df8,0x40202041043c0],
      ∃ e : Fin 11 ↪ Fin 11, ∀ i j, (triGraph 11 m).Adj i j → R.Adj (e i) (e j) := by
  let color : Fin 11 → Fin 5 := fun i => firstClass (f i)
  let k : Fin 5 → ℕ := fun i => Fintype.card {v // color v = i}
  let slots : Slots k ≃ Fin 11 := (Equiv.sigmaCongrRight (fun i => (Fintype.equivFin {v // color v = i}).symm)).trans (Equiv.sigmaFiberEquiv color)
  have colors (x : Slots k) : color (slots x) = x.1 := ((Fintype.equivFin {v // color v = x.1}).symm x.2).property
  have adj (x y : Slots k) (h : classAdj x.1 y.1) : R.Adj (slots x) (slots y) := by
    apply hcopy; apply (first_adj _ _).mp; change classAdj (color (slots x)) (color (slots y)); rwa [colors, colors]
  have cap : ∀ i, k i ≤ seedSizes 4 4 4 4 5 i := by
    intro i
    let mapColor : {v // color v = i} ↪ {v // firstClass v = i} := ⟨fun v => ⟨f v, v.property⟩, fun x y h => Subtype.ext (f.injective (congrArg Subtype.val h))⟩
    rw [← host_sizes]; exact Fintype.card_le_of_injective _ mapColor.injective
  have total : ∑ i, k i = 11 := by simpa [Slots, Fintype.card_sigma] using Fintype.card_congr slots
  have bound : ∑ i, k i * k (classNext i) ≤ 13 := le_trans (slot_edge_bound k slots.toEmbedding adj) hred
  let seedMasks : List ℕ := [0xcde,0x1df8,0x40202041043c0]
  let HasSeed (k' : Fin 5 → ℕ) : Prop := ∃ m ∈ seedMasks, ∃ e : Fin 11 ↪ Slots k', ∀ i j, (triGraph 11 m).Adj i j → classAdj (e i).1 (e j).1
  let sparseProfiles : List (Fin 5 → ℕ) := [seedSizes 0 1 4 1 5,seedSizes 0 2 4 0 5,seedSizes 0 3 2 1 5,seedSizes 0 3 3 0 5,seedSizes 0 3 4 0 4,seedSizes 0 4 0 2 5,seedSizes 0 4 0 3 4,seedSizes 0 4 0 4 3,seedSizes 0 4 1 1 5,seedSizes 0 4 2 0 5,seedSizes 0 4 3 0 4,seedSizes 1 1 4 0 5,seedSizes 1 2 3 0 5,seedSizes 1 4 1 0 5,seedSizes 2 0 4 0 5,seedSizes 3 0 4 0 4,seedSizes 3 4 0 4 0,seedSizes 4 0 3 4 0,seedSizes 4 0 4 0 3,seedSizes 4 0 4 3 0,seedSizes 4 3 0 4 0]
  have count_cases : ∀ (a : Fin 5) (b : Fin 5) (c : Fin 5) (d : Fin 5) (e : Fin 6),
      a.val + b.val + c.val + d.val + e.val = 11 → a.val * b.val + b.val * c.val + c.val * d.val + d.val * e.val + e.val * a.val ≤ 13 →
      seedSizes a.val b.val c.val d.val e.val ∈ sparseProfiles := by intro a b; fin_cases a <;> fin_cases b <;> decide
  let S {k' : Fin 5 → ℕ} (p : Fin 5) (i : ℕ) (hi : i < k' p := by decide) : Slots k' := ⟨p,⟨i,hi⟩⟩
  have p_0 : HasSeed (seedSizes 0 1 4 1 5) := ⟨0xcde,by decide,⟨![S 1 0,S 3 0,S 2 0,S 2 1,S 2 2,S 2 3,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_1 : HasSeed (seedSizes 0 2 4 0 5) := ⟨0xcde,by decide,⟨![S 1 0,S 1 1,S 2 0,S 2 1,S 2 2,S 2 3,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_2 : HasSeed (seedSizes 0 3 2 1 5) := ⟨0xcde,by decide,⟨![S 2 0,S 2 1,S 1 0,S 1 1,S 1 2,S 3 0,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_3 : HasSeed (seedSizes 0 3 3 0 5) := ⟨0x1df8,by decide,⟨![S 1 0,S 1 1,S 1 2,S 2 0,S 2 1,S 2 2,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_4 : HasSeed (seedSizes 0 3 4 0 4) := ⟨0xcde,by decide,⟨![S 1 0,S 1 1,S 2 0,S 2 1,S 2 2,S 2 3,S 1 2,S 4 0,S 4 1,S 4 2,S 4 3],by decide⟩,by decide⟩
  have p_5 : HasSeed (seedSizes 0 4 0 2 5) := ⟨0xcde,by decide,⟨![S 3 0,S 3 1,S 4 0,S 4 1,S 4 2,S 4 3,S 1 0,S 1 1,S 1 2,S 1 3,S 4 4],by decide⟩,by decide⟩
  have p_6 : HasSeed (seedSizes 0 4 0 3 4) := ⟨0xcde,by decide,⟨![S 3 0,S 3 1,S 4 0,S 4 1,S 4 2,S 4 3,S 1 0,S 1 1,S 1 2,S 1 3,S 3 2],by decide⟩,by decide⟩
  have p_7 : HasSeed (seedSizes 0 4 0 4 3) := ⟨0xcde,by decide,⟨![S 4 0,S 4 1,S 3 0,S 3 1,S 3 2,S 3 3,S 1 0,S 1 1,S 1 2,S 1 3,S 4 2],by decide⟩,by decide⟩
  have p_8 : HasSeed (seedSizes 0 4 1 1 5) := ⟨0x40202041043c0,by decide,⟨![S 1 0,S 1 1,S 1 2,S 1 3,S 2 0,S 3 0,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_9 : HasSeed (seedSizes 0 4 2 0 5) := ⟨0xcde,by decide,⟨![S 2 0,S 2 1,S 1 0,S 1 1,S 1 2,S 1 3,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_10 : HasSeed (seedSizes 0 4 3 0 4) := ⟨0xcde,by decide,⟨![S 2 0,S 2 1,S 1 0,S 1 1,S 1 2,S 1 3,S 2 2,S 4 0,S 4 1,S 4 2,S 4 3],by decide⟩,by decide⟩
  have p_11 : HasSeed (seedSizes 1 1 4 0 5) := ⟨0x40202041043c0,by decide,⟨![S 2 0,S 2 1,S 2 2,S 2 3,S 1 0,S 0 0,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_12 : HasSeed (seedSizes 1 2 3 0 5) := ⟨0xcde,by decide,⟨![S 1 0,S 1 1,S 0 0,S 2 0,S 2 1,S 2 2,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_13 : HasSeed (seedSizes 1 4 1 0 5) := ⟨0xcde,by decide,⟨![S 0 0,S 2 0,S 1 0,S 1 1,S 1 2,S 1 3,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_14 : HasSeed (seedSizes 2 0 4 0 5) := ⟨0xcde,by decide,⟨![S 0 0,S 0 1,S 4 0,S 4 1,S 4 2,S 4 3,S 2 0,S 2 1,S 2 2,S 2 3,S 4 4],by decide⟩,by decide⟩
  have p_15 : HasSeed (seedSizes 3 0 4 0 4) := ⟨0xcde,by decide,⟨![S 0 0,S 0 1,S 4 0,S 4 1,S 4 2,S 4 3,S 0 2,S 2 0,S 2 1,S 2 2,S 2 3],by decide⟩,by decide⟩
  have p_16 : HasSeed (seedSizes 3 4 0 4 0) := ⟨0xcde,by decide,⟨![S 0 0,S 0 1,S 1 0,S 1 1,S 1 2,S 1 3,S 0 2,S 3 0,S 3 1,S 3 2,S 3 3],by decide⟩,by decide⟩
  have p_17 : HasSeed (seedSizes 4 0 3 4 0) := ⟨0xcde,by decide,⟨![S 2 0,S 2 1,S 3 0,S 3 1,S 3 2,S 3 3,S 0 0,S 0 1,S 0 2,S 0 3,S 2 2],by decide⟩,by decide⟩
  have p_18 : HasSeed (seedSizes 4 0 4 0 3) := ⟨0xcde,by decide,⟨![S 4 0,S 4 1,S 0 0,S 0 1,S 0 2,S 0 3,S 2 0,S 2 1,S 2 2,S 2 3,S 4 2],by decide⟩,by decide⟩
  have p_19 : HasSeed (seedSizes 4 0 4 3 0) := ⟨0xcde,by decide,⟨![S 3 0,S 3 1,S 2 0,S 2 1,S 2 2,S 2 3,S 0 0,S 0 1,S 0 2,S 0 3,S 3 2],by decide⟩,by decide⟩
  have p_20 : HasSeed (seedSizes 4 3 0 4 0) := ⟨0xcde,by decide,⟨![S 1 0,S 1 1,S 0 0,S 0 1,S 0 2,S 0 3,S 1 2,S 3 0,S 3 1,S 3 2,S 3 3],by decide⟩,by decide⟩
  have hs : HasSeed k := by
    let a : Fin 5 := ⟨k 0, Nat.lt_succ_of_le (cap 0)⟩; let b : Fin 5 := ⟨k 1, Nat.lt_succ_of_le (cap 1)⟩
    let c : Fin 5 := ⟨k 2, Nat.lt_succ_of_le (cap 2)⟩; let d : Fin 5 := ⟨k 3, Nat.lt_succ_of_le (cap 3)⟩
    let e : Fin 6 := ⟨k 4, Nat.lt_succ_of_le (cap 4)⟩
    have ks : seedSizes a.val b.val c.val d.val e.val = k := by funext i; fin_cases i <;> rfl
    have hm := ks ▸ count_cases a b c d e (by simpa [a,b,c,d,e,Fin.sum_univ_succ,add_assoc] using total) (by simpa [a,b,c,d,e,Fin.sum_univ_succ,classNext,add_assoc] using bound)
    simp only [sparseProfiles, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · rw [h]; exact p_0
    · rw [h]; exact p_1
    · rw [h]; exact p_2
    · rw [h]; exact p_3
    · rw [h]; exact p_4
    · rw [h]; exact p_5
    · rw [h]; exact p_6
    · rw [h]; exact p_7
    · rw [h]; exact p_8
    · rw [h]; exact p_9
    · rw [h]; exact p_10
    · rw [h]; exact p_11
    · rw [h]; exact p_12
    · rw [h]; exact p_13
    · rw [h]; exact p_14
    · rw [h]; exact p_15
    · rw [h]; exact p_16
    · rw [h]; exact p_17
    · rw [h]; exact p_18
    · rw [h]; exact p_19
    · rw [h]; exact p_20
  obtain ⟨m, hm, p, hp⟩ := hs; exact ⟨m, hm, p.trans slots.toEmbedding, fun i j hij => adj _ _ (hp i j hij)⟩
theorem bound_11 :
    ∀ f : Fin hostMasks.length → Fin 11 ↪ Fin 21,
      let D := ⨅ a, (triGraph 21 (hostMasks[a.val]))ᶜ.comap (f a)
      D.Connected → D.edgeSet.ncard ≤ 41 := by
  intro f D _hconn; by_contra hgt; push Not at hgt
  have hRcard : Dᶜ.edgeSet.ncard ≤ 13 := by
    have hsum := compl_ncard_add 11 D
    have hch : Nat.choose 11 2 = 55 := by decide
    omega
  have hblue : ∀ a : Fin 8, ∀ i j : Fin 11, i ≠ j → ¬ Dᶜ.Adj i j → ¬ (hostC a).Adj (f a i) (f a j) := by
    intro a i j hne hnot
    have hD : D.Adj i j := by by_contra hnd; exact hnot ⟨hne, hnd⟩
    exact ((SimpleGraph.iInf_adj.mp hD).1 a).2
  have hcopy0 : ∀ i j : Fin 11, (triGraph 21 0x3c03c78079e01ef00ff00f1e007803c03c00781e0f0f01e7bfc0).Adj (f ⟨0, by decide⟩ i) (f ⟨0, by decide⟩ j) → Dᶜ.Adj i j :=
    fun i j hadj => ⟨fun he => hadj.ne (congrArg (f ⟨0, by decide⟩) he), fun hD => ((SimpleGraph.iInf_adj.mp hD).1 ⟨0, by decide⟩).2 hadj⟩
  obtain ⟨m, hm, e, he⟩ := first_host Dᶜ hRcard (f ⟨0, by decide⟩) hcopy0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact node_blocked f Dᶜ hRcard hblue 0 (by decide) e (by simpa [nodeMask, nodeMaskChunks] using he)
  · exact node_blocked f Dᶜ hRcard hblue 1 (by decide) e (by simpa [nodeMask, nodeMaskChunks] using he)
  · exact node_blocked f Dᶜ hRcard hblue 5 (by decide) e (by simpa [nodeMask, nodeMaskChunks] using he)

end R2H4N11
namespace R2H4N12
open SimpleGraph Finset R2H4Core
private def m5 : ℕ := 0x6c30c4d0a51091253440c310c81681861d102a2148904630c2494281d0a4873
private def q5 (i : ℕ) : ℕ := (if i.ble 11 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then 0 else 1) else 2) else (if i.ble 4 then (if i.ble 3 then 3 else 4) else 5)) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then 6 else 7) else 8) else (if i.ble 10 then (if i.ble 9 then 9 else 10) else 11))) else (if i.ble 17 then (if i.ble 14 then (if i.ble 13 then (if i.ble 12 then 12 else 13) else 14) else (if i.ble 16 then (if i.ble 15 then 15 else 4) else 7)) else (if i.ble 20 then (if i.ble 19 then (if i.ble 18 then 3 else 15) else 2) else (if i.ble 21 then 6 else 11))))
private def p5 (i : ℕ) : ℕ := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then 1 else 1) else (if i.ble 2 then 2 else 2)) else (if i.ble 5 then (if i.ble 4 then 2 else 1) else (if i.ble 6 then 2 else 2))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then 1 else 1) else (if i.ble 10 then 1 else 2)) else (if i.ble 13 then (if i.ble 12 then 1 else 1) else (if i.ble 14 then 1 else 2))))
private def n5 (i j : ℕ) : Bool := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then (j==1||j==2||j==4||j==8||j==15) else (j==0||j==3||j==5||j==9||j==14)) else (if i.ble 2 then (j==0||j==3||j==6||j==10||j==13) else (j==1||j==2||j==7||j==11||j==12))) else (if i.ble 5 then (if i.ble 4 then (j==0||j==5||j==6||j==11||j==12) else (j==1||j==4||j==7||j==10||j==13)) else (if i.ble 6 then (j==2||j==4||j==7||j==9||j==14) else (j==3||j==5||j==6||j==8||j==15)))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then (j==0||j==7||j==9||j==10||j==12) else (j==1||j==6||j==8||j==11||j==13)) else (if i.ble 10 then (j==2||j==5||j==8||j==11||j==14) else (j==3||j==4||j==9||j==10||j==15))) else (if i.ble 13 then (if i.ble 12 then (j==3||j==4||j==8||j==13||j==14) else (j==2||j==5||j==9||j==12||j==15)) else (if i.ble 14 then (j==1||j==6||j==10||j==12||j==15) else (j==0||j==7||j==11||j==13||j==14)))))
private def l5 (i : ℕ) : List ℕ := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then [3,5,6,7,9,10,11,12,13,14] else [2,4,6,7,8,10,11,12,13,15]) else (if i.ble 2 then [1,2,4,5,7,8,9,11,12,14,15] else [0,3,4,5,6,8,9,10,13,14,15])) else (if i.ble 5 then (if i.ble 4 then [1,2,3,4,7,8,9,10,13,14,15] else [0,2,3,6,8,9,11,12,14,15]) else (if i.ble 6 then [0,1,3,5,6,8,10,11,12,13,15] else [0,1,2,4,7,9,10,11,12,13,14]))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then [1,2,3,4,5,6,11,13,14,15] else [0,2,3,4,5,7,10,12,14,15]) else (if i.ble 10 then [0,1,3,4,6,7,9,12,13,15] else [0,1,2,5,6,7,8,11,12,13,14])) else (if i.ble 13 then (if i.ble 12 then [0,1,2,5,6,7,9,10,11,15] else [0,1,3,4,6,7,8,10,11,14]) else (if i.ble 14 then [0,2,3,4,5,7,8,9,11,13] else [1,2,3,4,5,6,8,9,10,12,15]))))
private def g5 (i : ℕ) : List ℕ := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then [3,5,6,7,9,10,11,12,13,14] else [2,4,6,7,8,10,11,12,13,15]) else (if i.ble 2 then [2,4,5,7,8,9,11,12,14,15] else [3,4,5,6,8,9,10,13,14,15])) else (if i.ble 5 then (if i.ble 4 then [4,7,8,9,10,13,14,15] else [6,8,9,11,12,14,15]) else (if i.ble 6 then [6,8,10,11,12,13,15] else [7,9,10,11,12,13,14]))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then [11,13,14,15] else [10,12,14,15]) else (if i.ble 10 then [12,13,15] else [11,12,13,14])) else (if i.ble 13 then (if i.ble 12 then [15] else [14]) else (if i.ble 14 then [] else [15]))))
private def a5 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
private def r5 : List ℕ := [0,1,2,3,4,5,6,9,10,13]
private def u5 (i : ℕ) : List ℕ := (if i.ble 4 then (if i.ble 1 then (if i.ble 0 then (if i.beq 0 then [3,5,6,9,10,13] else []) else (if i.beq 1 then [2,4,6,7,8,10,11,12,13,15] else [])) else (if i.ble 2 then (if i.beq 2 then [1,2,4,5,7,8,9,11,12,14,15] else []) else (if i.ble 3 then (if i.beq 3 then [0,3,4,5,6,8,9,10,13,14,15] else []) else (if i.beq 4 then [1,2,3,4,9,10,13] else [])))) else (if i.ble 6 then (if i.ble 5 then (if i.beq 5 then [0,2,3,6,8,9,11,12,14,15] else []) else (if i.beq 6 then [0,1,3,5,6,8,10,11,12,13,15] else [])) else (if i.ble 9 then (if i.beq 9 then [0,2,3,4,5,10] else []) else (if i.ble 10 then (if i.beq 10 then [0,1,3,4,6,7,9,12,13,15] else []) else (if i.beq 13 then [0,1,3,4,6,10] else [])))))
private def w5 (i j : ℕ) : List ℕ := let fb := (l5 i).filter (fun w => !(n5 j w) && (!(j.beq w) || (1).blt (p5 j))); (if i.ble 4 then (if i.ble 0 then (if i.beq 0 then (if j.ble 4 then (if j.ble 0 then (if j.beq 0 then [3,5,6,9,10,13] else fb) else (if j.beq 4 then [3,9,10,13] else fb)) else (if j.ble 9 then (if j.beq 9 then [3,5,10] else fb) else (if j.beq 13 then [3,6,10] else fb))) else fb) else (if i.beq 4 then (if j.ble 4 then (if j.ble 0 then (if j.beq 0 then [3,9,10,13] else fb) else (if j.beq 4 then [1,2,3,4,9,10,13] else fb)) else (if j.ble 9 then (if j.beq 9 then [2,3,4,10] else fb) else (if j.beq 13 then [1,3,4,10] else fb))) else fb)) else (if i.ble 9 then (if i.beq 9 then (if j.ble 4 then (if j.ble 0 then (if j.beq 0 then [3,5,10] else fb) else (if j.beq 4 then [2,3,4,10] else fb)) else (if j.ble 9 then (if j.beq 9 then [0,2,3,4,5,10] else fb) else (if j.beq 13 then [0,3,4,10] else fb))) else fb) else (if i.beq 13 then (if j.ble 4 then (if j.ble 0 then (if j.beq 0 then [3,6,10] else fb) else (if j.beq 4 then [1,3,4,10] else fb)) else (if j.ble 9 then (if j.beq 9 then [0,3,4,10] else fb) else (if j.beq 13 then [0,1,3,4,6,10] else fb))) else fb)))
private def x5 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[0,8,15,7,4,12,11,3,1,9,14,6,5,13,10,2]]
private lemma lt5 : ∀ v : Fin 23, q5 v.val < 16 := by decide +kernel
private lemma cc5 : ∀ x : Fin 16, (Finset.univ.filter (fun v : Fin 23 => q5 v.val = x.val)).card ≤ p5 x.val := by decide +kernel
private lemma ca5 : ∀ u v : Fin 23, u ≠ v → ¬ (triGraph 23 m5).Adj u v → n5 (q5 u.val) (q5 v.val) = false := by decide +kernel
private lemma lm5 : ∀ x y : Fin 16, n5 x.val y.val = false → (x.val ≠ y.val ∨ 2 ≤ p5 x.val) → y.val ∈ l5 x.val := by decide +kernel
private lemma gm5 : ∀ x y : Fin 16, n5 x.val y.val = false → x.val ≤ y.val → (x.val ≠ y.val ∨ 2 ≤ p5 x.val) → y.val ∈ g5 x.val := by decide +kernel
private lemma am5 : ∀ x : Fin 16, x.val ∈ a5 := by decide +kernel
private lemma ao5 : AutsValid 16 p5 n5 x5 := by decide +kernel
private lemma r0c5 : ∀ v0 : Fin 16, ∃ σ ∈ x5, σ.getD v0.val 0 ∈ r5 := by decide +kernel
private lemma u1c5 : ∀ v0 : Fin 16, v0.val ∈ r5 → ∀ v1 : Fin 16, n5 v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ p5 v0.val) → ∃ σ ∈ x5, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ u5 v0.val := by decide +kernel
private lemma w2c5 : W2Spec 16 p5 n5 r5 u5 w5 x5 := w2c_of_check (by decide +kernel)
private lemma sL5 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 16 p5 n5 m Pm c) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (l5 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (lm5 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (cap2_of_vc hv ha'.ne)) h
private lemma sH5 {m Pm ad : ℕ} {tL : List ℕ} {c : Fin m → ℕ} (hv : ValidCol 16 p5 n5 m Pm c) (ht : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (g5 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) (h1 : ad ≤ s := by decide) (h2 : s < k := by decide) (h3 : tL.getD s 0 = tL.getD k 0 := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (gm5 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (ht ⟨s,hs⟩ ⟨k,hk⟩ h1 h2 h3) (cap2_of_vc hv ha'.ne)) h
private lemma sA5 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 16 p5 n5 m Pm c) (k : ℕ) {p : ℕ → Bool} (h : A p a5 = false) (hk : k < m := by decide) : p (c ⟨k,hk⟩) = false :=
  anyF (am5 ⟨c ⟨k,hk⟩,hv.1 _⟩) h
private def m7 : ℕ := 0xa1106c0984e4408060650a165e02a01953428300c30140455959a04a01a8204
private def q7 (i : ℕ) : ℕ := i
private def p7 (_ : ℕ) : ℕ := 1
private def n7 (i j : ℕ) : Bool := (if i.ble 11 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then (j==6||j==11||j==12||j==14||j==16||j==21||j==22) else (j==2||j==8||j==11||j==17||j==18||j==19||j==21)) else (j==1||j==6||j==10||j==15||j==16||j==22)) else (if i.ble 4 then (if i.ble 3 then (j==4||j==8||j==10||j==11||j==17||j==19||j==22) else (j==3||j==6||j==15||j==16||j==18||j==21)) else (j==6||j==9||j==10||j==11||j==17||j==18||j==20))) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then (j==0||j==2||j==4||j==5||j==8||j==13||j==19) else (j==9||j==10||j==11||j==13||j==16||j==18||j==19)) else (j==1||j==3||j==6||j==9||j==12||j==16)) else (if i.ble 10 then (if i.ble 9 then (j==5||j==7||j==8||j==14||j==15||j==21||j==22) else (j==2||j==3||j==5||j==7||j==12||j==14||j==21)) else (j==0||j==1||j==3||j==5||j==7||j==15)))) else (if i.ble 17 then (if i.ble 14 then (if i.ble 13 then (if i.ble 12 then (j==0||j==8||j==10||j==13||j==15||j==18||j==20) else (j==6||j==7||j==12||j==17||j==21||j==22)) else (j==0||j==9||j==10||j==17||j==18||j==19)) else (if i.ble 16 then (if i.ble 15 then (j==2||j==4||j==9||j==11||j==12||j==17||j==19) else (j==0||j==2||j==4||j==7||j==8||j==17||j==20)) else (j==1||j==3||j==5||j==13||j==14||j==15||j==16))) else (if i.ble 20 then (if i.ble 19 then (if i.ble 18 then (j==1||j==4||j==5||j==7||j==12||j==14||j==22) else (j==1||j==3||j==6||j==7||j==14||j==15||j==20)) else (j==5||j==12||j==16||j==19||j==21||j==22)) else (if i.ble 21 then (j==0||j==1||j==4||j==9||j==10||j==13||j==20) else (j==0||j==2||j==3||j==9||j==13||j==18||j==20)))))
private def l7 (i : ℕ) : List ℕ := (if i.ble 11 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then [1,2,3,4,5,7,8,9,10,13,15,17,18,19,20] else [0,3,4,5,6,7,9,10,12,13,14,15,16,20,22]) else [0,3,4,5,7,8,9,11,12,13,14,17,18,19,20,21]) else (if i.ble 4 then (if i.ble 3 then [0,1,2,5,6,7,9,12,13,14,15,16,18,20,21] else [0,1,2,5,7,8,9,10,11,12,13,14,17,19,20,22]) else [0,1,2,3,4,7,8,12,13,14,15,16,19,21,22])) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then [1,3,7,9,10,11,12,14,15,16,17,18,20,21,22] else [0,1,2,3,4,5,6,8,12,14,15,17,20,21,22]) else [0,2,4,5,7,10,11,13,14,15,17,18,19,20,21,22]) else (if i.ble 10 then (if i.ble 9 then [0,1,2,3,4,6,10,11,12,13,16,17,18,19,20] else [0,1,4,6,8,9,11,13,15,16,17,18,19,20,22]) else [2,4,6,8,9,10,12,13,14,16,17,18,19,20,21,22]))) else (if i.ble 17 then (if i.ble 14 then (if i.ble 13 then (if i.ble 12 then [1,2,3,4,5,6,7,9,11,14,16,17,19,21,22] else [0,1,2,3,4,5,8,9,10,11,14,15,16,18,19,20]) else [1,2,3,4,5,6,7,8,11,12,13,15,16,20,21,22]) else (if i.ble 16 then (if i.ble 15 then [0,1,3,5,6,7,8,10,13,14,16,18,20,21,22] else [1,3,5,6,9,10,11,12,13,14,15,18,19,21,22]) else [0,2,4,6,7,8,9,10,11,12,18,19,20,21,22])) else (if i.ble 20 then (if i.ble 19 then (if i.ble 18 then [0,2,3,6,8,9,10,11,13,15,16,17,19,20,21] else [0,2,4,5,8,9,10,11,12,13,16,17,18,21,22]) else [0,1,2,3,4,6,7,8,9,10,11,13,14,15,17,18]) else (if i.ble 21 then [2,3,5,6,7,8,11,12,14,15,16,17,18,19,22] else [1,4,5,6,7,8,10,11,12,14,15,16,17,19,21]))))
private def g7 (i : ℕ) : List ℕ := (if i.ble 11 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then [1,2,3,4,5,7,8,9,10,13,15,17,18,19,20] else [3,4,5,6,7,9,10,12,13,14,15,16,20,22]) else [3,4,5,7,8,9,11,12,13,14,17,18,19,20,21]) else (if i.ble 4 then (if i.ble 3 then [5,6,7,9,12,13,14,15,16,18,20,21] else [5,7,8,9,10,11,12,13,14,17,19,20,22]) else [7,8,12,13,14,15,16,19,21,22])) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then [7,9,10,11,12,14,15,16,17,18,20,21,22] else [8,12,14,15,17,20,21,22]) else [10,11,13,14,15,17,18,19,20,21,22]) else (if i.ble 10 then (if i.ble 9 then [10,11,12,13,16,17,18,19,20] else [11,13,15,16,17,18,19,20,22]) else [12,13,14,16,17,18,19,20,21,22]))) else (if i.ble 17 then (if i.ble 14 then (if i.ble 13 then (if i.ble 12 then [14,16,17,19,21,22] else [14,15,16,18,19,20]) else [15,16,20,21,22]) else (if i.ble 16 then (if i.ble 15 then [16,18,20,21,22] else [18,19,21,22]) else [18,19,20,21,22])) else (if i.ble 20 then (if i.ble 19 then (if i.ble 18 then [19,20,21] else [21,22]) else []) else (if i.ble 21 then [22] else []))))
private def a7 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
private def r7 : List ℕ := [0,1,2,5,6,9,11,12,13,14,17]
private def u7 (i : ℕ) : List ℕ := (if i.ble 6 then (if i.ble 1 then (if i.ble 0 then (if i.beq 0 then [1,2,5,9,13,17] else []) else (if i.beq 1 then [0,3,4,5,6,9,12,13,14] else [])) else (if i.ble 2 then (if i.beq 2 then [0,3,4,5,9,11,12,13,14,17] else []) else (if i.ble 5 then (if i.beq 5 then [0,1,2,7,12,13,14,16,19] else []) else (if i.beq 6 then [1,7,9,11,12,14,16,17,20] else [])))) else (if i.ble 12 then (if i.ble 9 then (if i.beq 9 then [0,1,2,6,10,11,12,13,17] else []) else (if i.ble 11 then (if i.beq 11 then [2,6,9,12,13,14,17] else []) else (if i.beq 12 then [1,2,5,6,9,11,14,17,21] else []))) else (if i.ble 13 then (if i.beq 13 then [0,1,2,5,9,11,14,16,19,20] else []) else (if i.ble 14 then (if i.beq 14 then [1,2,5,6,11,12,13] else []) else (if i.beq 17 then [0,2,6,7,9,11,12,19,20] else [])))))
private def w7 (i j : ℕ) : List ℕ := let fb := (l7 i).filter (fun w => !(n7 j w) && (!(j.beq w) || (1).blt (p7 j))); (if i.ble 6 then (if i.ble 1 then (if i.ble 0 then (if i.beq 0 then (if j.ble 6 then (if j.ble 1 then (if j.ble 0 then (if j.beq 0 then [1,2,5,9,13,17] else fb) else (if j.beq 1 then [3,4,5,9,13] else fb)) else (if j.ble 2 then (if j.beq 2 then [3,4,5,9,13,17] else fb) else (if j.ble 5 then (if j.beq 5 then [1,2,7,13,19] else fb) else (if j.beq 6 then [1,7,9,17,20] else fb)))) else (if j.ble 12 then (if j.ble 9 then (if j.beq 9 then [1,2,10,13,17] else fb) else (if j.ble 11 then (if j.beq 11 then [2,9,13,17] else fb) else (if j.beq 12 then [1,2,5,9,17] else fb))) else (if j.ble 13 then (if j.beq 13 then [1,2,5,9,19,20] else fb) else (if j.ble 14 then (if j.beq 14 then [1,2,5,13] else fb) else (if j.beq 17 then [2,7,9,19,20] else fb))))) else fb) else (if i.beq 1 then (if j.ble 6 then (if j.ble 2 then (if j.ble 0 then (if j.beq 0 then [3,4,5,9,13] else fb) else (if j.ble 1 then (if j.beq 1 then [0,3,4,5,6,9,12,13,14] else fb) else (if j.beq 2 then [0,3,4,5,9,12,13,14] else fb))) else (if j.ble 4 then (if j.ble 3 then (if j.beq 3 then [0,5,6,9,12,13,14,15] else fb) else (if j.beq 4 then [0,5,9,12,13,14] else fb)) else (if j.ble 5 then (if j.beq 5 then [0,3,4,7,12,13,14,16] else fb) else (if j.beq 6 then [3,7,9,12,14,16,20] else fb)))) else (if j.ble 13 then (if j.ble 11 then (if j.ble 9 then (if j.beq 9 then [0,3,4,6,10,12,13] else fb) else (if j.beq 11 then [4,6,9,12,13,14] else fb)) else (if j.ble 12 then (if j.beq 12 then [3,4,5,6,9,14,22] else fb) else (if j.beq 13 then [0,3,4,5,9,14,16,20] else fb))) else (if j.ble 17 then (if j.ble 14 then (if j.beq 14 then [3,4,5,6,12,13] else fb) else (if j.beq 17 then [0,4,6,7,9,12,20] else fb)) else (if j.ble 18 then (if j.beq 18 then [0,3,6,9,13] else fb) else (if j.beq 21 then [3,5,6,12,14] else fb))))) else fb)) else (if i.ble 2 then (if i.beq 2 then (if j.ble 6 then (if j.ble 2 then (if j.ble 0 then (if j.beq 0 then [3,4,5,9,13,17] else fb) else (if j.ble 1 then (if j.beq 1 then [0,3,4,5,9,12,13,14] else fb) else (if j.beq 2 then [0,3,4,5,9,11,12,13,14,17] else fb))) else (if j.ble 4 then (if j.ble 3 then (if j.beq 3 then [0,5,9,12,13,14] else fb) else (if j.beq 4 then [0,5,8,9,11,12,13,14,17] else fb)) else (if j.ble 5 then (if j.beq 5 then [0,3,4,7,12,13,14,19] else fb) else (if j.beq 6 then [3,7,9,11,12,14,17,20] else fb)))) else (if j.ble 12 then (if j.ble 10 then (if j.ble 9 then (if j.beq 9 then [0,3,4,11,12,13,17,18] else fb) else (if j.beq 10 then [0,4,9,11,13,17] else fb)) else (if j.ble 11 then (if j.beq 11 then [4,9,12,13,14,17] else fb) else (if j.beq 12 then [3,4,5,9,11,14,17,21] else fb))) else (if j.ble 14 then (if j.ble 13 then (if j.beq 13 then [0,3,4,5,9,11,14,19,20] else fb) else (if j.beq 14 then [3,4,5,11,12,13] else fb)) else (if j.ble 17 then (if j.beq 17 then [0,4,7,9,11,12,19,20] else fb) else (if j.beq 22 then [4,5,11,12,14,17] else fb))))) else fb) else (if i.ble 5 then (if i.beq 5 then (if j.ble 9 then (if j.ble 2 then (if j.ble 0 then (if j.beq 0 then [1,2,7,13,19] else fb) else (if j.ble 1 then (if j.beq 1 then [0,3,4,7,12,13,14,16] else fb) else (if j.beq 2 then [0,3,4,7,12,13,14,19] else fb))) else (if j.ble 6 then (if j.ble 5 then (if j.beq 5 then [0,1,2,7,12,13,14,16,19] else fb) else (if j.beq 6 then [1,7,12,14,16] else fb)) else (if j.ble 7 then (if j.beq 7 then [0,1,2,12,14] else fb) else (if j.beq 9 then [0,1,2,12,13,16,19] else fb)))) else (if j.ble 14 then (if j.ble 12 then (if j.ble 11 then (if j.beq 11 then [2,12,13,14,16,19] else fb) else (if j.beq 12 then [1,2,7,14,16,19,21] else fb)) else (if j.ble 13 then (if j.beq 13 then [0,1,2,14,16,19] else fb) else (if j.beq 14 then [1,2,7,12,13,16] else fb))) else (if j.ble 17 then (if j.ble 16 then (if j.beq 16 then [1,12,13,14,19] else fb) else (if j.beq 17 then [0,2,7,12,19] else fb)) else (if j.ble 19 then (if j.beq 19 then [0,2,12,13,16] else fb) else (if j.beq 20 then [0,1,2,7,13,14] else fb))))) else fb) else (if i.beq 6 then (if j.ble 9 then (if j.ble 2 then (if j.ble 0 then (if j.beq 0 then [1,7,9,17,20] else fb) else (if j.ble 1 then (if j.beq 1 then [3,7,9,12,14,16,20] else fb) else (if j.beq 2 then [3,7,9,11,12,14,17,20] else fb))) else (if j.ble 6 then (if j.ble 5 then (if j.beq 5 then [1,7,12,14,16] else fb) else (if j.beq 6 then [1,7,9,11,12,14,16,17,20] else fb)) else (if j.ble 7 then (if j.beq 7 then [1,12,14,17,20] else fb) else (if j.beq 9 then [1,10,11,12,16,17,20] else fb)))) else (if j.ble 14 then (if j.ble 12 then (if j.ble 11 then (if j.beq 11 then [9,12,14,16,17,20] else fb) else (if j.beq 12 then [1,7,9,11,14,16,17,21] else fb)) else (if j.ble 13 then (if j.beq 13 then [1,9,11,14,16,20] else fb) else (if j.beq 14 then [1,7,11,12,16,20] else fb))) else (if j.ble 17 then (if j.ble 16 then (if j.beq 16 then [1,9,11,12,14] else fb) else (if j.beq 17 then [7,9,11,12,20] else fb)) else (if j.ble 19 then (if j.beq 19 then [9,11,12,16,17] else fb) else (if j.beq 20 then [1,7,9,11,14,17] else fb))))) else fb)))) else (if i.ble 12 then (if i.ble 9 then (if i.beq 9 then (if j.ble 9 then (if j.ble 2 then (if j.ble 0 then (if j.beq 0 then [1,2,10,13,17] else fb) else (if j.ble 1 then (if j.beq 1 then [0,3,4,6,10,12,13] else fb) else (if j.beq 2 then [0,3,4,11,12,13,17,18] else fb))) else (if j.ble 6 then (if j.ble 5 then (if j.beq 5 then [0,1,2,12,13,16,19] else fb) else (if j.beq 6 then [1,10,11,12,16,17,20] else fb)) else (if j.ble 8 then (if j.beq 8 then [0,2,10,11,13,17] else fb) else (if j.beq 9 then [0,1,2,6,10,11,12,13,17] else fb)))) else (if j.ble 13 then (if j.ble 11 then (if j.ble 10 then (if j.beq 10 then [0,1,4,6,11,13,17,18] else fb) else (if j.beq 11 then [2,6,10,12,13,17] else fb)) else (if j.ble 12 then (if j.beq 12 then [1,2,6,11,17] else fb) else (if j.beq 13 then [0,1,2,10,11,16,19,20] else fb))) else (if j.ble 15 then (if j.ble 14 then (if j.beq 14 then [1,2,6,11,12,13] else fb) else (if j.beq 15 then [0,1,6,10,13] else fb)) else (if j.ble 17 then (if j.beq 17 then [0,2,6,10,11,12,19,20] else fb) else (if j.beq 21 then [2,3,6,11,12,17,18] else fb))))) else fb) else (if i.ble 11 then (if i.beq 11 then (if j.ble 6 then (if j.ble 1 then (if j.ble 0 then (if j.beq 0 then [2,9,13,17] else fb) else (if j.beq 1 then [4,6,9,12,13,14] else fb)) else (if j.ble 2 then (if j.beq 2 then [4,9,12,13,14,17] else fb) else (if j.ble 5 then (if j.beq 5 then [2,12,13,14,16,19] else fb) else (if j.beq 6 then [9,12,14,16,17,20] else fb)))) else (if j.ble 12 then (if j.ble 9 then (if j.beq 9 then [2,6,10,12,13,17] else fb) else (if j.ble 11 then (if j.beq 11 then [2,6,9,12,13,14,17] else fb) else (if j.beq 12 then [2,6,9,14,17,21] else fb))) else (if j.ble 13 then (if j.beq 13 then [2,9,14,16,19,20] else fb) else (if j.ble 14 then (if j.beq 14 then [2,6,12,13] else fb) else (if j.beq 17 then [2,6,9,12,19,20] else fb))))) else fb) else (if i.beq 12 then (if j.ble 9 then (if j.ble 2 then (if j.ble 0 then (if j.beq 0 then [1,2,5,9,17] else fb) else (if j.ble 1 then (if j.beq 1 then [3,4,5,6,9,14,22] else fb) else (if j.beq 2 then [3,4,5,9,11,14,17,21] else fb))) else (if j.ble 6 then (if j.ble 5 then (if j.beq 5 then [1,2,7,14,16,19,21] else fb) else (if j.beq 6 then [1,7,9,11,14,16,17,21] else fb)) else (if j.ble 8 then (if j.beq 8 then [2,5,11,14,17,21] else fb) else (if j.beq 9 then [1,2,6,11,17] else fb)))) else (if j.ble 13 then (if j.ble 11 then (if j.ble 10 then (if j.beq 10 then [1,4,6,9,11,17,22] else fb) else (if j.beq 11 then [2,6,9,14,17,21] else fb)) else (if j.ble 12 then (if j.beq 12 then [1,2,5,6,9,11,14,17,21] else fb) else (if j.beq 13 then [1,2,5,9,11,14,16,19] else fb))) else (if j.ble 15 then (if j.ble 14 then (if j.beq 14 then [1,2,5,6,11,21] else fb) else (if j.beq 15 then [1,5,6,14,21] else fb)) else (if j.ble 17 then (if j.beq 17 then [2,6,7,9,11,19,21] else fb) else (if j.beq 21 then [2,3,5,6,11,14,17,22] else fb))))) else fb))) else (if i.ble 13 then (if i.beq 13 then (if j.ble 9 then (if j.ble 2 then (if j.ble 0 then (if j.beq 0 then [1,2,5,9,19,20] else fb) else (if j.ble 1 then (if j.beq 1 then [0,3,4,5,9,14,16,20] else fb) else (if j.beq 2 then [0,3,4,5,9,11,14,19,20] else fb))) else (if j.ble 6 then (if j.ble 5 then (if j.beq 5 then [0,1,2,14,16,19] else fb) else (if j.beq 6 then [1,9,11,14,16,20] else fb)) else (if j.ble 7 then (if j.beq 7 then [0,1,2,5,14,20] else fb) else (if j.beq 9 then [0,1,2,10,11,16,19,20] else fb)))) else (if j.ble 14 then (if j.ble 12 then (if j.ble 11 then (if j.beq 11 then [2,9,14,16,19,20] else fb) else (if j.beq 12 then [1,2,5,9,11,14,16,19] else fb)) else (if j.ble 13 then (if j.beq 13 then [0,1,2,5,9,11,14,16,19,20] else fb) else (if j.beq 14 then [1,2,5,11,16,20] else fb))) else (if j.ble 17 then (if j.ble 16 then (if j.beq 16 then [1,5,9,11,14,19] else fb) else (if j.beq 17 then [0,2,9,11,19,20] else fb)) else (if j.ble 19 then (if j.beq 19 then [0,2,5,9,11,16] else fb) else (if j.beq 20 then [0,1,2,9,11,14] else fb))))) else fb) else (if i.ble 14 then (if i.beq 14 then (if j.ble 6 then (if j.ble 1 then (if j.ble 0 then (if j.beq 0 then [1,2,5,13] else fb) else (if j.beq 1 then [3,4,5,6,12,13] else fb)) else (if j.ble 2 then (if j.beq 2 then [3,4,5,11,12,13] else fb) else (if j.ble 5 then (if j.beq 5 then [1,2,7,12,13,16] else fb) else (if j.beq 6 then [1,7,11,12,16,20] else fb)))) else (if j.ble 12 then (if j.ble 9 then (if j.beq 9 then [1,2,6,11,12,13] else fb) else (if j.ble 11 then (if j.beq 11 then [2,6,12,13] else fb) else (if j.beq 12 then [1,2,5,6,11,21] else fb))) else (if j.ble 13 then (if j.beq 13 then [1,2,5,11,16,20] else fb) else (if j.ble 14 then (if j.beq 14 then [1,2,5,6,11,12,13] else fb) else (if j.beq 17 then [2,6,7,11,12,20] else fb))))) else fb) else (if i.beq 17 then (if j.ble 9 then (if j.ble 2 then (if j.ble 0 then (if j.beq 0 then [2,7,9,19,20] else fb) else (if j.ble 1 then (if j.beq 1 then [0,4,6,7,9,12,20] else fb) else (if j.beq 2 then [0,4,7,9,11,12,19,20] else fb))) else (if j.ble 6 then (if j.ble 5 then (if j.beq 5 then [0,2,7,12,19] else fb) else (if j.beq 6 then [7,9,11,12,20] else fb)) else (if j.ble 7 then (if j.beq 7 then [0,2,6,12,20] else fb) else (if j.beq 9 then [0,2,6,10,11,12,19,20] else fb)))) else (if j.ble 14 then (if j.ble 12 then (if j.ble 11 then (if j.beq 11 then [2,6,9,12,19,20] else fb) else (if j.beq 12 then [2,6,7,9,11,19,21] else fb)) else (if j.ble 13 then (if j.beq 13 then [0,2,9,11,19,20] else fb) else (if j.beq 14 then [2,6,7,11,12,20] else fb))) else (if j.ble 17 then (if j.ble 16 then (if j.beq 16 then [6,9,11,12,19] else fb) else (if j.beq 17 then [0,2,6,7,9,11,12,19,20] else fb)) else (if j.ble 19 then (if j.beq 19 then [0,2,9,11,12] else fb) else (if j.beq 20 then [0,2,6,7,9,11] else fb))))) else fb)))))
private def x7 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[0,1,2,3,4,7,16,5,8,9,10,11,12,20,14,15,6,19,18,17,13,21,22],[0,15,2,3,8,5,6,7,4,18,10,11,21,13,14,1,16,17,9,19,20,12,22],[0,3,4,1,2,5,6,7,8,9,18,11,12,13,14,15,16,17,10,19,20,22,21],[0,15,4,1,8,5,6,7,2,10,18,11,22,13,14,3,16,17,9,19,20,12,21],[0,3,8,15,2,5,6,7,4,18,9,11,21,13,14,1,16,17,10,19,20,22,12],[0,1,8,15,4,5,6,7,2,10,9,11,22,13,14,3,16,17,18,19,20,21,12]]
private lemma lt7 : ∀ v : Fin 23, q7 v.val < 23 := by decide +kernel
private lemma cc7 : ∀ x : Fin 23, (Finset.univ.filter (fun v : Fin 23 => q7 v.val = x.val)).card ≤ p7 x.val := by decide +kernel
private lemma ca7 : ∀ u v : Fin 23, u ≠ v → ¬ (triGraph 23 m7).Adj u v → n7 (q7 u.val) (q7 v.val) = false := by decide +kernel
private lemma lm7 : ∀ x y : Fin 23, n7 x.val y.val = false → (x.val ≠ y.val ∨ 2 ≤ p7 x.val) → y.val ∈ l7 x.val := by decide +kernel
private lemma gm7 : ∀ x y : Fin 23, n7 x.val y.val = false → x.val ≤ y.val → (x.val ≠ y.val ∨ 2 ≤ p7 x.val) → y.val ∈ g7 x.val := by decide +kernel
private lemma am7 : ∀ x : Fin 23, x.val ∈ a7 := by decide +kernel
private lemma ao7 : AutsValid 23 p7 n7 x7 := by decide +kernel
private lemma r0c7 : ∀ v0 : Fin 23, ∃ σ ∈ x7, σ.getD v0.val 0 ∈ r7 := by decide +kernel
private lemma c1_7 : ∀ x : Fin 23, p7 x.val = 1 := by decide +kernel
private lemma u1c7 : ∀ v0 : Fin 23, v0.val ∈ r7 → ∀ v1 : Fin 23, n7 v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ p7 v0.val) → ∃ σ ∈ x7, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ u7 v0.val := by decide +kernel
private lemma w2c7 : W2Spec 23 p7 n7 r7 u7 w7 x7 := w2c_of_check (by decide +kernel)
private lemma sL7 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 23 p7 n7 m Pm c) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (l7 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (lm7 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (cap2_of_vc hv ha'.ne)) h
private lemma sH7 {m Pm ad : ℕ} {tL : List ℕ} {c : Fin m → ℕ} (hv : ValidCol 23 p7 n7 m Pm c) (ht : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (g7 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) (h1 : ad ≤ s := by decide) (h2 : s < k := by decide) (h3 : tL.getD s 0 = tL.getD k 0 := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (gm7 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (ht ⟨s,hs⟩ ⟨k,hk⟩ h1 h2 h3) (cap2_of_vc hv ha'.ne)) h
private lemma sA7 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 23 p7 n7 m Pm c) (k : ℕ) {p : ℕ → Bool} (h : A p a7 = false) (hk : k < m := by decide) : p (c ⟨k,hk⟩) = false :=
  anyF (am7 ⟨c ⟨k,hk⟩,hv.1 _⟩) h
private def m8 : ℕ := 0x1852522525259494b494925252252594949293252494a4a64a49525929324a65
private def q8 (i : ℕ) : ℕ := (if i.ble 11 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then 0 else 1) else 2) else (if i.ble 4 then (if i.ble 3 then 3 else 4) else 5)) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then 6 else 7) else 0) else (if i.ble 10 then (if i.ble 9 then 1 else 2) else 3))) else (if i.ble 17 then (if i.ble 14 then (if i.ble 13 then (if i.ble 12 then 4 else 5) else 6) else (if i.ble 16 then (if i.ble 15 then 7 else 3) else 1)) else (if i.ble 20 then (if i.ble 19 then (if i.ble 18 then 4 else 0) else 5) else (if i.ble 21 then 7 else 6))))
private def p8 (i : ℕ) : ℕ := (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then 3 else 3) else (if i.ble 2 then 2 else 3)) else (if i.ble 5 then (if i.ble 4 then 3 else 3) else (if i.ble 6 then 3 else 3)))
private def n8 (i j : ℕ) : Bool := (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then (j==1||j==4||j==7) else (j==0||j==2||j==5)) else (if i.ble 2 then (j==1||j==3||j==6) else (j==2||j==4||j==7))) else (if i.ble 5 then (if i.ble 4 then (j==0||j==3||j==5) else (j==1||j==4||j==6)) else (if i.ble 6 then (j==2||j==5||j==7) else (j==0||j==3||j==6))))
private def l8 (i : ℕ) : List ℕ := (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then [0,2,3,5,6] else [1,3,4,6,7]) else (if i.ble 2 then [0,2,4,5,7] else [0,1,3,5,6])) else (if i.ble 5 then (if i.ble 4 then [1,2,4,6,7] else [0,2,3,5,7]) else (if i.ble 6 then [0,1,3,4,6] else [1,2,4,5,7])))
private def g8 (i : ℕ) : List ℕ := (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then [0,2,3,5,6] else [1,3,4,6,7]) else (if i.ble 2 then [2,4,5,7] else [3,5,6])) else (if i.ble 5 then (if i.ble 4 then [4,6,7] else [5,7]) else (if i.ble 6 then [6] else [7])))
private def a8 : List ℕ := [0,1,2,3,4,5,6,7]
private def r8 : List ℕ := [0,1,2,5,6]
private def u8 (i : ℕ) : List ℕ := (if i.ble 1 then (if i.ble 0 then (if i.beq 0 then [0,2,3,5,6] else []) else (if i.beq 1 then [1,3,4,6,7] else [])) else (if i.ble 2 then (if i.beq 2 then [0,2,5] else []) else (if i.ble 5 then (if i.beq 5 then [0,2,3,5,7] else []) else (if i.beq 6 then [0,1,6] else []))))
private def w8 (i j : ℕ) : List ℕ := let fb := (l8 i).filter (fun w => !(n8 j w) && (!(j.beq w) || (1).blt (p8 j))); (if i.ble 2 then (if i.beq 2 then (if j.ble 2 then (if j.beq 2 then [0,2,5] else fb) else (if j.beq 6 then [0] else fb)) else fb) else (if i.beq 6 then (if j.ble 2 then (if j.beq 2 then [0] else fb) else (if j.beq 6 then [0,1,6] else fb)) else fb))
private def x8 : List (List ℕ) := [[0,1,2,3,4,5,6,7],[4,3,2,1,0,7,6,5]]
private lemma lt8 : ∀ v : Fin 23, q8 v.val < 8 := by decide +kernel
private lemma cc8 : ∀ x : Fin 8, (Finset.univ.filter (fun v : Fin 23 => q8 v.val = x.val)).card ≤ p8 x.val := by decide +kernel
private lemma ca8 : ∀ u v : Fin 23, u ≠ v → ¬ (triGraph 23 m8).Adj u v → n8 (q8 u.val) (q8 v.val) = false := by decide +kernel
private lemma lm8 : ∀ x y : Fin 8, n8 x.val y.val = false → (x.val ≠ y.val ∨ 2 ≤ p8 x.val) → y.val ∈ l8 x.val := by decide +kernel
private lemma gm8 : ∀ x y : Fin 8, n8 x.val y.val = false → x.val ≤ y.val → (x.val ≠ y.val ∨ 2 ≤ p8 x.val) → y.val ∈ g8 x.val := by decide +kernel
private lemma am8 : ∀ x : Fin 8, x.val ∈ a8 := by decide +kernel
private lemma ao8 : AutsValid 8 p8 n8 x8 := by decide +kernel
private lemma r0c8 : ∀ v0 : Fin 8, ∃ σ ∈ x8, σ.getD v0.val 0 ∈ r8 := by decide +kernel
private lemma u1c8 : ∀ v0 : Fin 8, v0.val ∈ r8 → ∀ v1 : Fin 8, n8 v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ p8 v0.val) → ∃ σ ∈ x8, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ u8 v0.val := by decide +kernel
private lemma w2c8 : W2Spec 8 p8 n8 r8 u8 w8 x8 := w2c_of_check (by decide +kernel)
private lemma sL8 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 8 p8 n8 m Pm c) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (l8 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (lm8 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (cap2_of_vc hv ha'.ne)) h
private lemma sH8 {m Pm ad : ℕ} {tL : List ℕ} {c : Fin m → ℕ} (hv : ValidCol 8 p8 n8 m Pm c) (ht : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (g8 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) (h1 : ad ≤ s := by decide) (h2 : s < k := by decide) (h3 : tL.getD s 0 = tL.getD k 0 := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (gm8 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (ht ⟨s,hs⟩ ⟨k,hk⟩ h1 h2 h3) (cap2_of_vc hv ha'.ne)) h
private lemma sA8 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 8 p8 n8 m Pm c) (k : ℕ) {p : ℕ → Bool} (h : A p a8 = false) (hk : k < m := by decide) : p (c ⟨k,hk⟩) = false :=
  anyF (am8 ⟨c ⟨k,hk⟩,hv.1 _⟩) h
private def m9 : ℕ := 0x1ac0b4290a509aa0494a14350d81681681d502a2140904620c2496881d0a4873
private def q9 (i : ℕ) : ℕ := (if i.ble 11 then (if i.ble 5 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then 0 else 1) else 2) else (if i.ble 4 then (if i.ble 3 then 3 else 4) else 5)) else (if i.ble 8 then (if i.ble 7 then (if i.ble 6 then 6 else 7) else 8) else (if i.ble 10 then (if i.ble 9 then 7 else 9) else 10))) else (if i.ble 17 then (if i.ble 14 then (if i.ble 13 then (if i.ble 12 then 11 else 12) else 13) else (if i.ble 16 then (if i.ble 15 then 14 else 8) else 7)) else (if i.ble 20 then (if i.ble 19 then (if i.ble 18 then 3 else 15) else 14) else (if i.ble 21 then 6 else 7))))
private def p9 (i : ℕ) : ℕ := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then 1 else 1) else (if i.ble 2 then 1 else 2)) else (if i.ble 5 then (if i.ble 4 then 1 else 1) else (if i.ble 6 then 2 else 4))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then 2 else 1) else (if i.ble 10 then 1 else 1)) else (if i.ble 13 then (if i.ble 12 then 1 else 1) else (if i.ble 14 then 2 else 1))))
private def n9 (i j : ℕ) : Bool := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then (j==1||j==2||j==4||j==8||j==14) else (j==0||j==3||j==5||j==13||j==15)) else (if i.ble 2 then (j==0||j==3||j==6||j==9||j==12) else (j==1||j==2||j==7||j==10||j==11))) else (if i.ble 5 then (if i.ble 4 then (j==0||j==5||j==6||j==10||j==11) else (j==1||j==4||j==7||j==9||j==12)) else (if i.ble 6 then (j==2||j==4||j==7||j==13||j==15) else (j==3||j==5||j==6||j==8||j==14)))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then (j==0||j==7||j==9||j==11||j==15) else (j==2||j==5||j==8||j==10||j==13)) else (if i.ble 10 then (j==3||j==4||j==9||j==14||j==15) else (j==3||j==4||j==8||j==12||j==13))) else (if i.ble 13 then (if i.ble 12 then (j==2||j==5||j==11||j==14||j==15) else (j==1||j==6||j==9||j==11||j==14)) else (if i.ble 14 then (j==0||j==7||j==10||j==12||j==13) else (j==1||j==6||j==8||j==10||j==12)))))
private def l9 (i : ℕ) : List ℕ := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then [3,5,6,7,9,10,11,12,13,15] else [2,4,6,7,8,9,10,11,12,14]) else (if i.ble 2 then [1,4,5,7,8,10,11,13,14,15] else [0,3,4,5,6,8,9,12,13,14,15])) else (if i.ble 5 then (if i.ble 4 then [1,2,3,7,8,9,12,13,14,15] else [0,2,3,6,8,10,11,13,14,15]) else (if i.ble 6 then [0,1,3,5,6,8,9,10,11,12,14] else [0,1,2,4,7,9,10,11,12,13,15]))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then [1,2,3,4,5,6,8,10,12,13,14] else [0,1,3,4,6,7,11,12,14,15]) else (if i.ble 10 then [0,1,2,5,6,7,8,11,12,13] else [0,1,2,5,6,7,9,10,14,15])) else (if i.ble 13 then (if i.ble 12 then [0,1,3,4,6,7,8,9,10,13] else [0,2,3,4,5,7,8,10,12,15]) else (if i.ble 14 then [1,2,3,4,5,6,8,9,11,14,15] else [0,2,3,4,5,7,9,11,13,14]))))
private def g9 (i : ℕ) : List ℕ := (if i.ble 7 then (if i.ble 3 then (if i.ble 1 then (if i.ble 0 then [3,5,6,7,9,10,11,12,13,15] else [2,4,6,7,8,9,10,11,12,14]) else (if i.ble 2 then [4,5,7,8,10,11,13,14,15] else [3,4,5,6,8,9,12,13,14,15])) else (if i.ble 5 then (if i.ble 4 then [7,8,9,12,13,14,15] else [6,8,10,11,13,14,15]) else (if i.ble 6 then [6,8,9,10,11,12,14] else [7,9,10,11,12,13,15]))) else (if i.ble 11 then (if i.ble 9 then (if i.ble 8 then [8,10,12,13,14] else [11,12,14,15]) else (if i.ble 10 then [11,12,13] else [14,15])) else (if i.ble 13 then (if i.ble 12 then [13] else [15]) else (if i.ble 14 then [14,15] else []))))
private def a9 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
private def r9 : List ℕ := [0,1,3,5,7]
private def u9 (i : ℕ) : List ℕ := (if i.ble 1 then (if i.ble 0 then (if i.beq 0 then [3,5,7,9,10] else []) else (if i.beq 1 then [2,4,6,7] else [])) else (if i.ble 3 then (if i.beq 3 then [0,3,4,5,6] else []) else (if i.ble 5 then (if i.beq 5 then [0,3] else []) else (if i.beq 7 then [0,1,7] else []))))
private def w9 (i j : ℕ) : List ℕ := let fb := (l9 i).filter (fun w => !(n9 j w) && (!(j.beq w) || (1).blt (p9 j))); (if i.ble 1 then (if i.ble 0 then (if i.beq 0 then (if j.ble 3 then (if j.ble 1 then (if j.ble 0 then (if j.beq 0 then [3,5,7,9,10] else fb) else (if j.beq 1 then [6,7,9,10] else fb)) else (if j.ble 2 then (if j.beq 2 then [5,7,10] else fb) else (if j.beq 3 then [3,5,6,9,13] else fb))) else (if j.ble 7 then (if j.ble 5 then (if j.beq 5 then [3,10] else fb) else (if j.beq 7 then [7,9,10] else fb)) else (if j.ble 8 then (if j.beq 8 then [3,5,10,12] else fb) else (if j.beq 9 then [3,7,11,12] else fb)))) else fb) else (if i.beq 1 then (if j.ble 3 then (if j.ble 1 then (if j.ble 0 then (if j.beq 0 then [6,7,9,10] else fb) else (if j.beq 1 then [2,4,6,7] else fb)) else (if j.ble 2 then (if j.beq 2 then [4,7,8,10] else fb) else (if j.beq 3 then [4,6] else fb))) else (if j.ble 5 then (if j.ble 4 then (if j.beq 4 then [2,7,8,9] else fb) else (if j.beq 5 then [2,6] else fb)) else (if j.ble 6 then (if j.beq 6 then [6,8,9,10] else fb) else (if j.beq 7 then [2,4,7] else fb)))) else fb)) else (if i.ble 3 then (if i.beq 3 then (if j.ble 3 then (if j.ble 1 then (if j.ble 0 then (if j.beq 0 then [3,5,6,9,13] else fb) else (if j.beq 1 then [4,6] else fb)) else (if j.ble 2 then (if j.beq 2 then [4,5,8,13] else fb) else (if j.beq 3 then [0,3,4,5,6] else fb))) else (if j.ble 5 then (if j.ble 4 then (if j.beq 4 then [3,8,9,13] else fb) else (if j.beq 5 then [0,3,6] else fb)) else (if j.ble 6 then (if j.beq 6 then [0,3,5,6,8,9] else fb) else (if j.beq 7 then [0,4] else fb)))) else fb) else (if i.ble 5 then (if i.beq 5 then (if j.ble 1 then (if j.ble 0 then (if j.beq 0 then [3,10] else fb) else (if j.beq 1 then [2,6] else fb)) else (if j.ble 3 then (if j.beq 3 then [0,3,6] else fb) else (if j.ble 5 then (if j.beq 5 then [0,3] else fb) else (if j.beq 7 then [0] else fb)))) else fb) else (if i.beq 7 then (if j.ble 1 then (if j.ble 0 then (if j.beq 0 then [7,9,10] else fb) else (if j.beq 1 then [2,4,7] else fb)) else (if j.ble 3 then (if j.beq 3 then [0,4] else fb) else (if j.ble 5 then (if j.beq 5 then [0] else fb) else (if j.beq 7 then [0,1,7] else fb)))) else fb))))
private def x9 : List (List ℕ) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[0,4,2,6,1,5,3,7,8,9,13,15,12,10,14,11],[0,1,2,3,4,5,6,7,14,12,11,10,9,15,8,13],[0,4,2,6,1,5,3,7,14,12,15,13,9,11,8,10],[2,12,0,14,9,5,8,7,3,1,13,10,4,15,6,11],[10,4,15,6,9,5,8,7,3,1,13,2,12,0,14,11],[10,9,15,8,4,5,6,7,3,1,0,11,12,13,14,2],[10,9,15,8,4,5,6,7,14,12,11,0,1,2,3,13],[10,4,15,6,9,5,8,7,14,12,2,13,1,11,3,0],[13,1,11,3,9,5,8,7,6,4,10,2,12,0,14,15],[13,1,11,3,9,5,8,7,14,12,2,10,4,15,6,0]]
private lemma lt9 : ∀ v : Fin 23, q9 v.val < 16 := by decide +kernel
private lemma cc9 : ∀ x : Fin 16, (Finset.univ.filter (fun v : Fin 23 => q9 v.val = x.val)).card ≤ p9 x.val := by decide +kernel
private lemma ca9 : ∀ u v : Fin 23, u ≠ v → ¬ (triGraph 23 m9).Adj u v → n9 (q9 u.val) (q9 v.val) = false := by decide +kernel
private lemma lm9 : ∀ x y : Fin 16, n9 x.val y.val = false → (x.val ≠ y.val ∨ 2 ≤ p9 x.val) → y.val ∈ l9 x.val := by decide +kernel
private lemma gm9 : ∀ x y : Fin 16, n9 x.val y.val = false → x.val ≤ y.val → (x.val ≠ y.val ∨ 2 ≤ p9 x.val) → y.val ∈ g9 x.val := by decide +kernel
private lemma am9 : ∀ x : Fin 16, x.val ∈ a9 := by decide +kernel
private lemma ao9 : AutsValid 16 p9 n9 x9 := by decide +kernel
private lemma r0c9 : ∀ v0 : Fin 16, ∃ σ ∈ x9, σ.getD v0.val 0 ∈ r9 := by decide +kernel
private lemma u1c9 : ∀ v0 : Fin 16, v0.val ∈ r9 → ∀ v1 : Fin 16, n9 v0.val v1.val = false → (v0.val ≠ v1.val ∨ 2 ≤ p9 v0.val) → ∃ σ ∈ x9, σ.getD v0.val 0 = v0.val ∧ σ.getD v1.val 0 ∈ u9 v0.val := by decide +kernel
private lemma w2c9 : W2Spec 16 p9 n9 r9 u9 w9 x9 := w2c_of_check (by decide +kernel)
private lemma sL9 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 16 p9 n9 m Pm c) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (l9 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (lm9 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (cap2_of_vc hv ha'.ne)) h
private lemma sH9 {m Pm ad : ℕ} {tL : List ℕ} {c : Fin m → ℕ} (hv : ValidCol 16 p9 n9 m Pm c) (ht : ∀ i j : Fin m, ad ≤ i.val → i.val < j.val → tL.getD i.val 0 = tL.getD j.val 0 → c i ≤ c j) (s k : ℕ) {hs : s < m} {p : ℕ → Bool} (h : A p (g9 (c ⟨s,hs⟩)) = false) (hk : k < m := by decide) (hm : m ≤ 12 := by decide) (ha : hasEdge Pm s k = true := by decide) (h1 : ad ≤ s := by decide) (h2 : s < k := by decide) (h3 : tL.getD s 0 = tL.getD k 0 := by decide) : p (c ⟨k,hk⟩) = false :=
  have ha' := (hasEdge_iff hm Pm ⟨s,hs⟩ ⟨k,hk⟩).mp ha; anyF (gm9 ⟨c ⟨s,hs⟩,hv.1 _⟩ ⟨c ⟨k,hk⟩,hv.1 _⟩ (hv.2.1 _ _ ha') (ht ⟨s,hs⟩ ⟨k,hk⟩ h1 h2 h3) (cap2_of_vc hv ha'.ne)) h
private lemma sA9 {m Pm : ℕ} {c : Fin m → ℕ} (hv : ValidCol 16 p9 n9 m Pm c) (k : ℕ) {p : ℕ → Bool} (h : A p a9 = false) (hk : k < m := by decide) : p (c ⟨k,hk⟩) = false :=
  anyF (am9 ⟨c ⟨k,hk⟩,hv.1 _⟩) h
private theorem o0_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n7 a c&&(e2 a b c&&(A (fun d=>b.ble d&&(b2 n7 a b d&&(e3 a b c d&&(A (fun e=>b.ble e&&(c.ble e&&(b3 n7 a b c e&&(e4 a b c d e&&(A (fun f=>b.ble f&&(c.ble f&&(d.ble f&&(b4 n7 a b c d f&&(e5 a b c d e f&&(A (fun g=>b.ble g&&(c.ble g&&(d.ble g&&(e.ble g&&(b5 n7 a b c d e g&&(e6 a b c d e f g&&(A (fun h=>b5 n7 c d e f g h&&(e7 a b c d e f g h&&true)) (l7 b)))))))) (g7 f))))))) (g7 e)))))) (g7 d))))) (g7 c)))) (g7 b))) (l7 a)) (r7) = false := by decide +kernel
private lemma o0_b : Blk 8 0xfdfffff 23 m7 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [0,1,1,1,1,1,1,0] lt7 cc7 ca7 ao7 r0c7 e he
  exact Bool.noConfusion (e7P hv c1_7 (B5 hv 2 3 4 5 6 7 (sL7 hv 1 7 (e6P hv c1_7 (B5 hv 0 1 2 3 4 6 (tP ht 4 6 (tP ht 3 6 (tP ht 2 6 (tP ht 1 6 (sH7 hv ht 5 6 (e5P hv c1_7 (B4 hv 0 1 2 3 5 (tP ht 3 5 (tP ht 2 5 (tP ht 1 5 (sH7 hv ht 4 5 (e4P hv c1_7 (B3 hv 0 1 2 4 (tP ht 2 4 (tP ht 1 4 (sH7 hv ht 3 4 (e3P hv c1_7 (B2 hv 0 1 3 (tP ht 1 3 (sH7 hv ht 2 3 (e2P hv c1_7 (B1 hv 0 2 (sH7 hv ht 1 2 (e1P hv c1_7 (sL7 hv 0 1 (anyF m0 (o0_c))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o1_c : A (fun a=>A (fun b=>c1 p8 a b&&(A (fun c=>b1 n8 a c&&(c2 p8 a b c&&(A (fun d=>b2 n8 b c d&&(c3 p8 a b c d&&(A (fun e=>b3 n8 b c d e&&(c4 p8 a b c d e&&(A (fun f=>b4 n8 b c d e f&&(c5 p8 a b c d e f&&(A (fun g=>e.ble g&&(b4 n8 b c d f g&&(c6 p8 a b c d e f g&&(A (fun h=>d.ble h&&(b5 n8 b c e f g h&&(c7 p8 a b c d e f g h&&(A (fun i=>b6 n8 c d e f g h i&&(c8 p8 a b c d e f g h i&&(A (fun j=>b6 n8 b c d e g h j&&(c9 p8 a b c d e f g h i j&&true)) (l8 a)))) (l8 b))))) (l8 a))))) (l8 a)))) (l8 a)))) (l8 a)))) (l8 a)))) (g8 b))) (l8 a)) (r8) = false := by decide +kernel
private lemma o1_b : Blk 10 0xdffeef7ffff 23 m8 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [5,4,4,2,3,6,3,2,0,1] lt8 cc8 ca8 ao8 r0c8 e he
  exact Bool.noConfusion (c9P hv (B6 hv 1 2 3 4 6 7 9 (sL8 hv 0 9 (c8P hv (B6 hv 2 3 4 5 6 7 8 (sL8 hv 1 8 (c7P hv (B5 hv 1 2 4 5 6 7 (tP ht 3 7 (sL8 hv 0 7 (c6P hv (B4 hv 1 2 3 5 6 (tP ht 4 6 (sL8 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL8 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL8 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL8 hv 0 3 (c2P hv (B1 hv 0 2 (sH8 hv ht 1 2 (c1P hv (sL8 hv 0 1 (anyF m0 (o1_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o2_c : A (fun a=>A (fun b=>c1 p5 a b&&(A (fun c=>b1 n5 a c&&(c2 p5 a b c&&(A (fun d=>b.ble d&&(b2 n5 a b d&&(c3 p5 a b c d&&(A (fun e=>b3 n5 b c d e&&(c4 p5 a b c d e&&(A (fun f=>b4 n5 b c d e f&&(c5 p5 a b c d e f&&(A (fun g=>e.ble g&&(b4 n5 b c d f g&&(c6 p5 a b c d e f g&&(A (fun h=>f.ble h&&(b5 n5 b c d e g h&&(c7 p5 a b c d e f g h&&(A (fun i=>b6 n5 c d e f g h i&&(c8 p5 a b c d e f g h i&&true)) (l5 b))))) (l5 a))))) (l5 a)))) (l5 a)))) (l5 a))))) (g5 c)))) (g5 b))) (l5 a)) (r5) = false := by decide +kernel
private lemma o2_b : Blk 9 0xfebf7ffff 23 m5 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [0,2,2,2,1,3,1,3,0] lt5 cc5 ca5 ao5 r0c5 e he
  exact Bool.noConfusion (c8P hv (B6 hv 2 3 4 5 6 7 8 (sL5 hv 1 8 (c7P hv (B5 hv 1 2 3 4 6 7 (tP ht 5 7 (sL5 hv 0 7 (c6P hv (B4 hv 1 2 3 5 6 (tP ht 4 6 (sL5 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL5 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL5 hv 0 4 (c3P hv (B2 hv 0 1 3 (tP ht 1 3 (sH5 hv ht 2 3 (c2P hv (B1 hv 0 2 (sH5 hv ht 1 2 (c1P hv (sL5 hv 0 1 (anyF m0 (o2_c))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o3_c : A (fun a=>A (fun b=>c1 p5 a b&&(A (fun c=>c2 p5 a b c&&(A (fun d=>b2 n5 b c d&&(c3 p5 a b c d&&(A (fun e=>b3 n5 b c d e&&(c4 p5 a b c d e&&(A (fun f=>b4 n5 a b c d f&&(c5 p5 a b c d e f&&(A (fun g=>e.ble g&&(b5 n5 a b c d e g&&(c6 p5 a b c d e f g&&(A (fun h=>b3 n5 e f g h&&(c7 p5 a b c d e f g h&&(A (fun i=>b4 n5 b c d h i&&(c8 p5 a b c d e f g h i&&(A (fun j=>b5 n5 b c d h i j&&(c9 p5 a b c d e f g h i j&&(A (fun k=>b4 n5 c d h j k&&(c10 p5 a b c d e f g h i j k&&(A (fun l=>b5 n5 b c h i k l&&(c11 p5 a b c d e f g h i j k l&&true)) (l5 a)))) (l5 b)))) (l5 a)))) (l5 a)))) (l5 b))))) (g5 f)))) (g5 e)))) (l5 a)))) (l5 a))) (w5 a b))) (u5 a)) (r5) = false := by decide +kernel
private lemma o3_b : Blk 12 0x2c3d1d8f8fe5fffff 23 m5 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [8,9,7,6,0,0,0,5,2,4,1,3] lt5 cc5 ca5 ao5 r0c5 u1c5 w2c5 e he
  exact Bool.noConfusion (c11P hv (B5 hv 1 2 7 8 10 11 (sL5 hv 0 11 (c10P hv (B4 hv 2 3 7 9 10 (sL5 hv 1 10 (c9P hv (B5 hv 1 2 3 7 8 9 (sL5 hv 0 9 (c8P hv (B4 hv 1 2 3 7 8 (sL5 hv 0 8 (c7P hv (B3 hv 4 5 6 7 (sL5 hv 1 7 (c6P hv (B5 hv 0 1 2 3 4 6 (tP ht 4 6 (sH5 hv ht 5 6 (c5P hv (B4 hv 0 1 2 3 5 (sH5 hv ht 4 5 (c4P hv (B3 hv 1 2 3 4 (sL5 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL5 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o3_c))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o4_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>e2 a b c&&(A (fun d=>b2 n7 b c d&&(e3 a b c d&&(A (fun e=>b3 n7 a b c e&&(e4 a b c d e&&(A (fun f=>d.ble f&&(b4 n7 a b c d f&&(e5 a b c d e f&&(A (fun g=>b5 n7 b c d e f g&&(e6 a b c d e f g&&(A (fun h=>b4 n7 b d e f h&&(e7 a b c d e f g h&&(A (fun i=>b5 n7 a b d e f i&&(e8 a b c d e f g h i&&(A (fun j=>b4 n7 b c h i j&&(e9 a b c d e f g h i j&&(A (fun k=>j.ble k&&(b4 n7 b c h i k&&(e10 a b c d e f g h i j k&&(A (fun l=>b2 n7 h i l&&(e11 a b c d e f g h i j k l&&true)) (l7 c))))) (l7 a)))) (l7 a)))) (g7 h)))) (l7 a)))) (l7 a))))) (g7 e)))) (g7 d)))) (l7 a))) (w7 a b))) (u7 a)) (r7) = false := by decide +kernel
private lemma o4_b : Blk 12 0xc230f87bb77fffff 23 m7 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [6,6,4,3,3,3,2,5,5,1,1,0] lt7 cc7 ca7 ao7 r0c7 u1c7 w2c7 e he
  exact Bool.noConfusion (e11P hv c1_7 (B2 hv 7 8 11 (sL7 hv 2 11 (e10P hv c1_7 (B4 hv 1 2 7 8 10 (tP ht 9 10 (sL7 hv 0 10 (e9P hv c1_7 (B4 hv 1 2 7 8 9 (sL7 hv 0 9 (e8P hv c1_7 (B5 hv 0 1 3 4 5 8 (sH7 hv ht 7 8 (e7P hv c1_7 (B4 hv 1 3 4 5 7 (sL7 hv 0 7 (e6P hv c1_7 (B5 hv 1 2 3 4 5 6 (sL7 hv 0 6 (e5P hv c1_7 (B4 hv 0 1 2 3 5 (tP ht 3 5 (sH7 hv ht 4 5 (e4P hv c1_7 (B3 hv 0 1 2 4 (sH7 hv ht 3 4 (e3P hv c1_7 (B2 hv 1 2 3 (sL7 hv 0 3 (e2P hv c1_7 (anyF m2 (e1P hv c1_7 (anyF m1 (anyF m0 (o4_c)))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o5_c : A (fun a=>A (fun b=>c1 p9 a b&&(A (fun c=>c2 p9 a b c&&(A (fun d=>b2 n9 b c d&&(c3 p9 a b c d&&(A (fun e=>b3 n9 a b c e&&(c4 p9 a b c d e&&(A (fun f=>d.ble f&&(b4 n9 a b c d f&&(c5 p9 a b c d e f&&(A (fun g=>b4 n9 b d e f g&&(c6 p9 a b c d e f g&&(A (fun h=>b5 n9 c d e f g h&&(c7 p9 a b c d e f g h&&(A (fun i=>b5 n9 d e f g h i&&(c8 p9 a b c d e f g h i&&(A (fun j=>b4 n9 c g h i j&&(c9 p9 a b c d e f g h i j&&(A (fun k=>b5 n9 b c g h i k&&(c10 p9 a b c d e f g h i j k&&(A (fun l=>b4 n9 c i j k l&&(c11 p9 a b c d e f g h i j k l&&true)) (l9 b)))) (g9 j)))) (l9 b)))) (l9 b)))) (l9 b)))) (l9 a))))) (g9 e)))) (g9 d)))) (l9 a))) (w9 a b))) (u9 a)) (r9) = false := by decide +kernel
private lemma o5_b : Blk 12 0x38378dc6fafddffff 23 m9 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [2,8,4,3,3,3,5,6,7,1,1,0] lt9 cc9 ca9 ao9 r0c9 u1c9 w2c9 e he
  exact Bool.noConfusion (c11P hv (B4 hv 2 8 9 10 11 (sL9 hv 1 11 (c10P hv (B5 hv 1 2 6 7 8 10 (sH9 hv ht 9 10 (c9P hv (B4 hv 2 6 7 8 9 (sL9 hv 1 9 (c8P hv (B5 hv 3 4 5 6 7 8 (sL9 hv 1 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL9 hv 1 7 (c6P hv (B4 hv 1 3 4 5 6 (sL9 hv 0 6 (c5P hv (B4 hv 0 1 2 3 5 (tP ht 3 5 (sH9 hv ht 4 5 (c4P hv (B3 hv 0 1 2 4 (sH9 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL9 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o5_c))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o6_c : A (fun a=>A (fun b=>c1 p9 a b&&(A (fun c=>c2 p9 a b c&&(A (fun d=>b2 n9 b c d&&(c3 p9 a b c d&&(A (fun e=>b3 n9 a b c e&&(c4 p9 a b c d e&&(A (fun f=>d.ble f&&(b4 n9 a b c d f&&(c5 p9 a b c d e f&&(A (fun g=>b4 n9 c d e f g&&(c6 p9 a b c d e f g&&(A (fun h=>b5 n9 b d e f g h&&(c7 p9 a b c d e f g h&&(A (fun i=>b5 n9 d e f g h i&&(c8 p9 a b c d e f g h i&&(A (fun j=>b4 n9 b c g i j&&(c9 p9 a b c d e f g h i j&&(A (fun k=>b5 n9 a b c g i k&&(c10 p9 a b c d e f g h i j k&&(A (fun l=>j.ble l&&(b6 n9 a b c g i j l&&(c11 p9 a b c d e f g h i j k l&&true))) (g9 k)))) (g9 j)))) (l9 a)))) (l9 b)))) (l9 a)))) (l9 b))))) (g9 e)))) (g9 d)))) (l9 a))) (w9 a b))) (u9 a)) (r9) = false := by decide +kernel
private lemma o6_b : Blk 12 0x3a3e8f47faf7f7fff 23 m9 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [4,7,6,2,2,2,5,1,3,0,0,0] lt9 cc9 ca9 ao9 r0c9 u1c9 w2c9 e he
  exact Bool.noConfusion (c11P hv (B6 hv 0 1 2 6 8 9 11 (tP ht 9 11 (sH9 hv ht 10 11 (c10P hv (B5 hv 0 1 2 6 8 10 (sH9 hv ht 9 10 (c9P hv (B4 hv 1 2 6 8 9 (sL9 hv 0 9 (c8P hv (B5 hv 3 4 5 6 7 8 (sL9 hv 1 8 (c7P hv (B5 hv 1 3 4 5 6 7 (sL9 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL9 hv 1 6 (c5P hv (B4 hv 0 1 2 3 5 (tP ht 3 5 (sH9 hv ht 4 5 (c4P hv (B3 hv 0 1 2 4 (sH9 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL9 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o6_c)))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o7_c : A (fun a=>A (fun b=>c1 p9 a b&&(A (fun c=>c2 p9 a b c&&(A (fun d=>b2 n9 b c d&&(c3 p9 a b c d&&(A (fun e=>b3 n9 a b c e&&(c4 p9 a b c d e&&(A (fun f=>d.ble f&&(b4 n9 a b c d f&&(c5 p9 a b c d e f&&(A (fun g=>b4 n9 b d e f g&&(c6 p9 a b c d e f g&&(A (fun h=>b5 n9 c d e f g h&&(c7 p9 a b c d e f g h&&(A (fun i=>b5 n9 d e f g h i&&(c8 p9 a b c d e f g h i&&(A (fun j=>b4 n9 b c g i j&&(c9 p9 a b c d e f g h i j&&(A (fun k=>b5 n9 a b c g i k&&(c10 p9 a b c d e f g h i j k&&(A (fun l=>j.ble l&&(b6 n9 a b c g i j l&&(c11 p9 a b c d e f g h i j k l&&true))) (g9 k)))) (g9 j)))) (l9 a)))) (l9 c)))) (l9 b)))) (l9 a))))) (g9 e)))) (g9 d)))) (l9 a))) (w9 a b))) (u9 a)) (r9) = false := by decide +kernel
private lemma o7_b : Blk 12 0x3a3e8f47fcfddffff 23 m9 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [6,4,5,2,2,2,5,1,3,0,0,0] lt9 cc9 ca9 ao9 r0c9 u1c9 w2c9 e he
  exact Bool.noConfusion (c11P hv (B6 hv 0 1 2 6 8 9 11 (tP ht 9 11 (sH9 hv ht 10 11 (c10P hv (B5 hv 0 1 2 6 8 10 (sH9 hv ht 9 10 (c9P hv (B4 hv 1 2 6 8 9 (sL9 hv 0 9 (c8P hv (B5 hv 3 4 5 6 7 8 (sL9 hv 2 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL9 hv 1 7 (c6P hv (B4 hv 1 3 4 5 6 (sL9 hv 0 6 (c5P hv (B4 hv 0 1 2 3 5 (tP ht 3 5 (sH9 hv ht 4 5 (c4P hv (B3 hv 0 1 2 4 (sH9 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL9 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o7_c)))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o8_c : A (fun a=>A (fun b=>c1 p9 a b&&(A (fun c=>c2 p9 a b c&&(A (fun d=>b2 n9 b c d&&(c3 p9 a b c d&&(A (fun e=>b3 n9 a b c e&&(c4 p9 a b c d e&&(A (fun f=>d.ble f&&(b4 n9 a b c d f&&(c5 p9 a b c d e f&&(A (fun g=>b4 n9 c d e f g&&(c6 p9 a b c d e f g&&(A (fun h=>g.ble h&&(b4 n9 c d e f h&&(c7 p9 a b c d e f g h&&(A (fun i=>b4 n9 b c g h i&&(c8 p9 a b c d e f g h i&&(A (fun j=>b5 n9 b c g h i j&&(c9 p9 a b c d e f g h i j&&(A (fun k=>i.ble k&&(b5 n9 b c g h j k&&(c10 p9 a b c d e f g h i j k&&(A (fun l=>j.ble l&&(b6 n9 b c g h i k l&&(c11 p9 a b c d e f g h i j k l&&true))) (l9 a))))) (l9 a)))) (l9 a)))) (l9 a))))) (l9 b)))) (l9 b))))) (g9 e)))) (g9 d)))) (l9 a))) (w9 a b))) (u9 a)) (r9) = false := by decide +kernel
private lemma o8_b : Blk 12 0x2e3d8fc7c77df7fff 23 m9 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [3,4,4,0,0,0,3,3,1,2,1,2] lt9 cc9 ca9 ao9 r0c9 u1c9 w2c9 e he
  exact Bool.noConfusion (c11P hv (B6 hv 1 2 6 7 8 10 11 (tP ht 9 11 (sL9 hv 0 11 (c10P hv (B5 hv 1 2 6 7 9 10 (tP ht 8 10 (sL9 hv 0 10 (c9P hv (B5 hv 1 2 6 7 8 9 (sL9 hv 0 9 (c8P hv (B4 hv 1 2 6 7 8 (sL9 hv 0 8 (c7P hv (B4 hv 2 3 4 5 7 (tP ht 6 7 (sL9 hv 1 7 (c6P hv (B4 hv 2 3 4 5 6 (sL9 hv 1 6 (c5P hv (B4 hv 0 1 2 3 5 (tP ht 3 5 (sH9 hv ht 4 5 (c4P hv (B3 hv 0 1 2 4 (sH9 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL9 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o8_c)))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o9_c : A (fun a=>A (fun b=>c1 p9 a b&&(A (fun c=>c2 p9 a b c&&(A (fun d=>b2 n9 b c d&&(c3 p9 a b c d&&(A (fun e=>b3 n9 a b c e&&(c4 p9 a b c d e&&(A (fun f=>d.ble f&&(b4 n9 a b c d f&&(c5 p9 a b c d e f&&(A (fun g=>b4 n9 c d e f g&&(c6 p9 a b c d e f g&&(A (fun h=>b5 n9 b d e f g h&&(c7 p9 a b c d e f g h&&(A (fun i=>h.ble i&&(b5 n9 b d e f g i&&(c8 p9 a b c d e f g h i&&(A (fun j=>b4 n9 c g h i j&&(c9 p9 a b c d e f g h i j&&(A (fun k=>b5 n9 b c g h i k&&(c10 p9 a b c d e f g h i j k&&(A (fun l=>j.ble l&&(b6 n9 b c g h i j l&&(c11 p9 a b c d e f g h i j k l&&true))) (g9 k)))) (g9 j)))) (l9 b))))) (l9 a)))) (l9 a)))) (l9 b))))) (g9 e)))) (g9 d)))) (l9 a))) (w9 a b))) (u9 a)) (r9) = false := by decide +kernel
private lemma o9_b : Blk 12 0x3e378dc67bf7f7fff 23 m9 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [1,5,3,2,2,2,4,3,3,0,0,0] lt9 cc9 ca9 ao9 r0c9 u1c9 w2c9 e he
  exact Bool.noConfusion (c11P hv (B6 hv 1 2 6 7 8 9 11 (tP ht 9 11 (sH9 hv ht 10 11 (c10P hv (B5 hv 1 2 6 7 8 10 (sH9 hv ht 9 10 (c9P hv (B4 hv 2 6 7 8 9 (sL9 hv 1 9 (c8P hv (B5 hv 1 3 4 5 6 8 (tP ht 7 8 (sL9 hv 0 8 (c7P hv (B5 hv 1 3 4 5 6 7 (sL9 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL9 hv 1 6 (c5P hv (B4 hv 0 1 2 3 5 (tP ht 3 5 (sH9 hv ht 4 5 (c4P hv (B3 hv 0 1 2 4 (sH9 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL9 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o9_c))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o10_c : A (fun a=>A (fun b=>c1 p9 a b&&(A (fun c=>b1 n9 b c&&(c2 p9 a b c&&(A (fun d=>b2 n9 a b d&&(c3 p9 a b c d&&(A (fun e=>c.ble e&&(b3 n9 a b c e&&(c4 p9 a b c d e&&(A (fun f=>c.ble f&&(d.ble f&&(b4 n9 a b c d f&&(c5 p9 a b c d e f&&(A (fun g=>b4 n9 c d e f g&&(c6 p9 a b c d e f g&&(A (fun h=>b5 n9 c d e f g h&&(c7 p9 a b c d e f g h&&(A (fun i=>h.ble i&&(b5 n9 c d e f g i&&(c8 p9 a b c d e f g h i&&(A (fun j=>b4 n9 b g h i j&&(c9 p9 a b c d e f g h i j&&(A (fun k=>b5 n9 a b g h i k&&(c10 p9 a b c d e f g h i j k&&(A (fun l=>j.ble l&&(b6 n9 a b g h i j l&&(c11 p9 a b c d e f g h i j k l&&true))) (g9 k)))) (g9 j)))) (l9 a))))) (l9 b)))) (l9 b)))) (l9 a)))))) (g9 e))))) (g9 d)))) (g9 c)))) (l9 a))) (u9 a)) (r9) = false := by decide +kernel
private lemma o10_b : Blk 12 0x3e1f87c37efdeffff 23 m9 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [2,3,1,1,1,1,3,2,2,0,0,0] lt9 cc9 ca9 ao9 r0c9 u1c9 e he
  exact Bool.noConfusion (c11P hv (B6 hv 0 1 6 7 8 9 11 (tP ht 9 11 (sH9 hv ht 10 11 (c10P hv (B5 hv 0 1 6 7 8 10 (sH9 hv ht 9 10 (c9P hv (B4 hv 1 6 7 8 9 (sL9 hv 0 9 (c8P hv (B5 hv 2 3 4 5 6 8 (tP ht 7 8 (sL9 hv 1 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL9 hv 1 7 (c6P hv (B4 hv 2 3 4 5 6 (sL9 hv 0 6 (c5P hv (B4 hv 0 1 2 3 5 (tP ht 3 5 (tP ht 2 5 (sH9 hv ht 4 5 (c4P hv (B3 hv 0 1 2 4 (tP ht 2 4 (sH9 hv ht 3 4 (c3P hv (B2 hv 0 1 3 (sH9 hv ht 2 3 (c2P hv (B1 hv 1 2 (sL9 hv 0 2 (c1P hv (anyF m1 (anyF m0 (o10_c)))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o11_c : A (fun a=>A (fun b=>c1 p9 a b&&(A (fun c=>c2 p9 a b c&&(A (fun d=>b2 n9 b c d&&(c3 p9 a b c d&&(A (fun e=>b3 n9 a b c e&&(c4 p9 a b c d e&&(A (fun f=>b4 n9 b c d e f&&(c5 p9 a b c d e f&&(A (fun g=>f.ble g&&(b4 n9 b c d e g&&(c6 p9 a b c d e f g&&(A (fun h=>b5 n9 c d e f g h&&(c7 p9 a b c d e f g h&&(A (fun i=>b5 n9 d e f g h i&&(c8 p9 a b c d e f g h i&&(A (fun j=>b4 n9 b c h i j&&(c9 p9 a b c d e f g h i j&&(A (fun k=>b5 n9 a b c h i k&&(c10 p9 a b c d e f g h i j k&&(A (fun l=>b5 n9 b c i j k l&&(c11 p9 a b c d e f g h i j k l&&true)) (l9 a)))) (g9 j)))) (l9 a)))) (l9 b)))) (l9 b))))) (l9 a)))) (l9 a)))) (g9 d)))) (l9 a))) (w9 a b))) (u9 a)) (r9) = false := by decide +kernel
private lemma o11_b : Blk 12 0x383f0f87fafcfffff 23 m9 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [4,8,6,3,3,2,2,5,7,1,1,0] lt9 cc9 ca9 ao9 r0c9 u1c9 w2c9 e he
  exact Bool.noConfusion (c11P hv (B5 hv 1 2 8 9 10 11 (sL9 hv 0 11 (c10P hv (B5 hv 0 1 2 7 8 10 (sH9 hv ht 9 10 (c9P hv (B4 hv 1 2 7 8 9 (sL9 hv 0 9 (c8P hv (B5 hv 3 4 5 6 7 8 (sL9 hv 1 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL9 hv 1 7 (c6P hv (B4 hv 1 2 3 4 6 (tP ht 5 6 (sL9 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL9 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH9 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL9 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o11_c))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o12_c : A (fun a=>A (fun b=>c1 p9 a b&&(A (fun c=>c2 p9 a b c&&(A (fun d=>b2 n9 b c d&&(c3 p9 a b c d&&(A (fun e=>b3 n9 a b c e&&(c4 p9 a b c d e&&(A (fun f=>d.ble f&&(b4 n9 a b c d f&&(c5 p9 a b c d e f&&(A (fun g=>b4 n9 c d e f g&&(c6 p9 a b c d e f g&&(A (fun h=>b4 n9 d e f g h&&(c7 p9 a b c d e f g h&&(A (fun i=>b5 n9 a d e f g i&&(c8 p9 a b c d e f g h i&&(A (fun j=>b4 n9 c g h i j&&(c9 p9 a b c d e f g h i j&&(A (fun k=>b5 n9 b c g h i k&&(c10 p9 a b c d e f g h i j k&&(A (fun l=>j.ble l&&(b6 n9 b c g h i j l&&(c11 p9 a b c d e f g h i j k l&&true))) (g9 k)))) (g9 j)))) (l9 b)))) (g9 h)))) (l9 a)))) (l9 b))))) (g9 e)))) (g9 d)))) (l9 a))) (w9 a b))) (u9 a)) (r9) = false := by decide +kernel
private lemma o12_b : Blk 12 0x3e378dc6f9f3f7fff 23 m9 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [1,3,3,2,2,2,5,4,4,0,0,0] lt9 cc9 ca9 ao9 r0c9 u1c9 w2c9 e he
  exact Bool.noConfusion (c11P hv (B6 hv 1 2 6 7 8 9 11 (tP ht 9 11 (sH9 hv ht 10 11 (c10P hv (B5 hv 1 2 6 7 8 10 (sH9 hv ht 9 10 (c9P hv (B4 hv 2 6 7 8 9 (sL9 hv 1 9 (c8P hv (B5 hv 0 3 4 5 6 8 (sH9 hv ht 7 8 (c7P hv (B4 hv 3 4 5 6 7 (sL9 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL9 hv 1 6 (c5P hv (B4 hv 0 1 2 3 5 (tP ht 3 5 (sH9 hv ht 4 5 (c4P hv (B3 hv 0 1 2 4 (sH9 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL9 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o12_c)))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o13_c : A (fun a=>A (fun b=>c1 p9 a b&&(A (fun c=>c2 p9 a b c&&(A (fun d=>b2 n9 b c d&&(c3 p9 a b c d&&(A (fun e=>b3 n9 a b c e&&(c4 p9 a b c d e&&(A (fun f=>d.ble f&&(b4 n9 a b c d f&&(c5 p9 a b c d e f&&(A (fun g=>d.ble g&&(e.ble g&&(b5 n9 a b c d e g&&(c6 p9 a b c d e f g&&(A (fun h=>b3 n9 e f g h&&(c7 p9 a b c d e f g h&&(A (fun i=>b4 n9 d e f g i&&(c8 p9 a b c d e f g h i&&(A (fun j=>b4 n9 b c h i j&&(c9 p9 a b c d e f g h i j&&(A (fun k=>j.ble k&&(b4 n9 b c h i k&&(c10 p9 a b c d e f g h i j k&&(A (fun l=>j.ble l&&(k.ble l&&(b4 n9 b c h i l&&(c11 p9 a b c d e f g h i j k l&&true)))) (l9 a))))) (l9 a)))) (l9 a)))) (g9 h)))) (l9 d)))))) (g9 f))))) (g9 e)))) (g9 d)))) (l9 a))) (w9 a b))) (u9 a)) (r9) = false := by decide +kernel
private lemma o13_b : Blk 12 0xc3b0f87f8f1fffff 23 m9 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [2,2,2,1,1,1,1,3,3,0,0,0] lt9 cc9 ca9 ao9 r0c9 u1c9 w2c9 e he
  exact Bool.noConfusion (c11P hv (B4 hv 1 2 7 8 11 (tP ht 10 11 (tP ht 9 11 (sL9 hv 0 11 (c10P hv (B4 hv 1 2 7 8 10 (tP ht 9 10 (sL9 hv 0 10 (c9P hv (B4 hv 1 2 7 8 9 (sL9 hv 0 9 (c8P hv (B4 hv 3 4 5 6 8 (sH9 hv ht 7 8 (c7P hv (B3 hv 4 5 6 7 (sL9 hv 3 7 (c6P hv (B5 hv 0 1 2 3 4 6 (tP ht 4 6 (tP ht 3 6 (sH9 hv ht 5 6 (c5P hv (B4 hv 0 1 2 3 5 (tP ht 3 5 (sH9 hv ht 4 5 (c4P hv (B3 hv 0 1 2 4 (sH9 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL9 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o13_c)))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o14_c : A (fun a=>A (fun b=>c1 p9 a b&&(A (fun c=>b1 n9 b c&&(c2 p9 a b c&&(A (fun d=>b2 n9 a b d&&(c3 p9 a b c d&&(A (fun e=>c.ble e&&(b3 n9 a b c e&&(c4 p9 a b c d e&&(A (fun f=>b3 n9 c d e f&&(c5 p9 a b c d e f&&(A (fun g=>b4 n9 b c d e g&&(c6 p9 a b c d e f g&&(A (fun h=>b3 n9 b f g h&&(c7 p9 a b c d e f g h&&(A (fun i=>h.ble i&&(b3 n9 b f g i&&(c8 p9 a b c d e f g h i&&(A (fun j=>b4 n9 d e h i j&&(c9 p9 a b c d e f g h i j&&(A (fun k=>h.ble k&&(i.ble k&&(b4 n9 b f g j k&&(c10 p9 a b c d e f g h i j k&&(A (fun l=>h.ble l&&(i.ble l&&(k.ble l&&(b4 n9 b f g j l&&(c11 p9 a b c d e f g h i j k l&&true))))) (l9 a)))))) (l9 a)))) (l9 c))))) (l9 a)))) (l9 a)))) (g9 f)))) (l9 b))))) (g9 d)))) (g9 c)))) (l9 a))) (u9 a)) (r9) = false := by decide +kernel
private lemma o14_b : Blk 12 0x131cc79c63c7f7bff 23 m9 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [3,5,0,0,0,4,4,1,1,2,1,1] lt9 cc9 ca9 ao9 r0c9 u1c9 e he
  exact Bool.noConfusion (c11P hv (B4 hv 1 5 6 9 11 (tP ht 10 11 (tP ht 8 11 (tP ht 7 11 (sL9 hv 0 11 (c10P hv (B4 hv 1 5 6 9 10 (tP ht 8 10 (tP ht 7 10 (sL9 hv 0 10 (c9P hv (B4 hv 3 4 7 8 9 (sL9 hv 2 9 (c8P hv (B3 hv 1 5 6 8 (tP ht 7 8 (sL9 hv 0 8 (c7P hv (B3 hv 1 5 6 7 (sL9 hv 0 7 (c6P hv (B4 hv 1 2 3 4 6 (sH9 hv ht 5 6 (c5P hv (B3 hv 2 3 4 5 (sL9 hv 1 5 (c4P hv (B3 hv 0 1 2 4 (tP ht 2 4 (sH9 hv ht 3 4 (c3P hv (B2 hv 0 1 3 (sH9 hv ht 2 3 (c2P hv (B1 hv 1 2 (sL9 hv 0 2 (c1P hv (anyF m1 (anyF m0 (o14_c)))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o15_c : A (fun a=>A (fun b=>e1 a b&&(A (fun c=>b1 n7 a c&&(e2 a b c&&(A (fun d=>b.ble d&&(b2 n7 a b d&&(e3 a b c d&&(A (fun e=>b.ble e&&(c.ble e&&(b3 n7 a b c e&&(e4 a b c d e&&(A (fun f=>b.ble f&&(c.ble f&&(d.ble f&&(b4 n7 a b c d f&&(e5 a b c d e f&&(A (fun g=>b4 n7 c d e f g&&(e6 a b c d e f g&&(A (fun h=>g.ble h&&(b4 n7 c d e f h&&(e7 a b c d e f g h&&(A (fun i=>b2 n7 g h i&&(e8 a b c d e f g h i&&true)) (l7 a))))) (l7 b)))) (l7 b))))))) (g7 e)))))) (g7 d))))) (g7 c)))) (g7 b))) (l7 a)) (r7) = false := by decide +kernel
private lemma o15_b : Blk 9 0xc17df7fff 23 m7 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [2,1,1,1,1,1,2,2,0] lt7 cc7 ca7 ao7 r0c7 e he
  exact Bool.noConfusion (e8P hv c1_7 (B2 hv 6 7 8 (sL7 hv 0 8 (e7P hv c1_7 (B4 hv 2 3 4 5 7 (tP ht 6 7 (sL7 hv 1 7 (e6P hv c1_7 (B4 hv 2 3 4 5 6 (sL7 hv 1 6 (e5P hv c1_7 (B4 hv 0 1 2 3 5 (tP ht 3 5 (tP ht 2 5 (tP ht 1 5 (sH7 hv ht 4 5 (e4P hv c1_7 (B3 hv 0 1 2 4 (tP ht 2 4 (tP ht 1 4 (sH7 hv ht 3 4 (e3P hv c1_7 (B2 hv 0 1 3 (tP ht 1 3 (sH7 hv ht 2 3 (e2P hv c1_7 (B1 hv 0 2 (sH7 hv ht 1 2 (e1P hv c1_7 (sL7 hv 0 1 (anyF m0 (o15_c))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o16_c : A (fun a=>A (fun b=>c1 p5 a b&&(A (fun c=>b1 n5 b c&&(c2 p5 a b c&&(A (fun d=>b2 n5 b c d&&(c3 p5 a b c d&&(A (fun e=>b3 n5 a b c e&&(c4 p5 a b c d e&&(A (fun f=>d.ble f&&(b4 n5 a b c d f&&(c5 p5 a b c d e f&&(A (fun g=>c.ble g&&(b4 n5 b d e f g&&(c6 p5 a b c d e f g&&(A (fun h=>b5 n5 c d e f g h&&(c7 p5 a b c d e f g h&&(A (fun i=>b4 n5 b c g h i&&(c8 p5 a b c d e f g h i&&(A (fun j=>i.ble j&&(b4 n5 b c g h j&&(c9 p5 a b c d e f g h i j&&(A (fun k=>i.ble k&&(j.ble k&&(b4 n5 b c g h k&&(c10 p5 a b c d e f g h i j k&&true)))) (l5 a))))) (l5 a)))) (l5 a)))) (l5 b))))) (l5 a))))) (g5 e)))) (g5 d)))) (l5 a)))) (l5 a))) (u5 a)) (r5) = false := by decide +kernel
private lemma o16_b : Blk 11 0x18ec7c7fddffff 23 m5 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [2,4,3,0,0,0,3,2,1,1,1] lt5 cc5 ca5 ao5 r0c5 u1c5 e he
  exact Bool.noConfusion (c10P hv (B4 hv 1 2 6 7 10 (tP ht 9 10 (tP ht 8 10 (sL5 hv 0 10 (c9P hv (B4 hv 1 2 6 7 9 (tP ht 8 9 (sL5 hv 0 9 (c8P hv (B4 hv 1 2 6 7 8 (sL5 hv 0 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL5 hv 1 7 (c6P hv (B4 hv 1 3 4 5 6 (tP ht 2 6 (sL5 hv 0 6 (c5P hv (B4 hv 0 1 2 3 5 (tP ht 3 5 (sH5 hv ht 4 5 (c4P hv (B3 hv 0 1 2 4 (sH5 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL5 hv 0 3 (c2P hv (B1 hv 1 2 (sL5 hv 0 2 (c1P hv (anyF m1 (anyF m0 (o16_c))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o17_c : A (fun a=>A (fun b=>c1 p9 a b&&(A (fun c=>c2 p9 a b c&&(A (fun d=>b2 n9 b c d&&(c3 p9 a b c d&&(A (fun e=>b3 n9 a b c e&&(c4 p9 a b c d e&&(A (fun f=>d.ble f&&(b4 n9 a b c d f&&(c5 p9 a b c d e f&&(A (fun g=>b4 n9 c d e f g&&(c6 p9 a b c d e f g&&(A (fun h=>b3 n9 d e f h&&(c7 p9 a b c d e f g h&&(A (fun i=>b4 n9 b c g h i&&(c8 p9 a b c d e f g h i&&(A (fun j=>i.ble j&&(b4 n9 b c g h j&&(c9 p9 a b c d e f g h i j&&(A (fun k=>b5 n9 c g h i j k&&(c10 p9 a b c d e f g h i j k&&(A (fun l=>b6 n9 b c h i j k l&&(c11 p9 a b c d e f g h i j k l&&true)) (l9 a)))) (l9 b))))) (l9 a)))) (l9 a)))) (l9 b)))) (l9 b))))) (g9 e)))) (g9 d)))) (l9 a))) (w9 a b))) (u9 a)) (r9) = false := by decide +kernel
private lemma o17_b : Blk 12 0x3c3f8cc7c775f7fff 23 m9 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [5,8,7,0,0,0,6,4,3,3,1,2] lt9 cc9 ca9 ao9 r0c9 u1c9 w2c9 e he
  exact Bool.noConfusion (c11P hv (B6 hv 1 2 7 8 9 10 11 (sL9 hv 0 11 (c10P hv (B5 hv 2 6 7 8 9 10 (sL9 hv 1 10 (c9P hv (B4 hv 1 2 6 7 9 (tP ht 8 9 (sL9 hv 0 9 (c8P hv (B4 hv 1 2 6 7 8 (sL9 hv 0 8 (c7P hv (B3 hv 3 4 5 7 (sL9 hv 1 7 (c6P hv (B4 hv 2 3 4 5 6 (sL9 hv 1 6 (c5P hv (B4 hv 0 1 2 3 5 (tP ht 3 5 (sH9 hv ht 4 5 (c4P hv (B3 hv 0 1 2 4 (sH9 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL9 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o17_c)))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o18_c : A (fun a=>A (fun b=>c1 p9 a b&&(A (fun c=>c2 p9 a b c&&(A (fun d=>b2 n9 b c d&&(c3 p9 a b c d&&(A (fun e=>b3 n9 a b c e&&(c4 p9 a b c d e&&(A (fun f=>d.ble f&&(b4 n9 a b c d f&&(c5 p9 a b c d e f&&(A (fun g=>b4 n9 c d e f g&&(c6 p9 a b c d e f g&&(A (fun h=>b4 n9 d e f g h&&(c7 p9 a b c d e f g h&&(A (fun i=>b4 n9 b c g h i&&(c8 p9 a b c d e f g h i&&(A (fun j=>i.ble j&&(b4 n9 b c g h j&&(c9 p9 a b c d e f g h i j&&(A (fun k=>b5 n9 c g h i j k&&(c10 p9 a b c d e f g h i j k&&(A (fun l=>b6 n9 b g h i j k l&&(c11 p9 a b c d e f g h i j k l&&true)) (l9 a)))) (l9 b))))) (l9 a)))) (l9 a)))) (l9 c)))) (l9 b))))) (g9 e)))) (g9 d)))) (l9 a))) (w9 a b))) (u9 a)) (r9) = false := by decide +kernel
private lemma o18_b : Blk 12 0x3e1f8cc7c7f9f7fff 23 m9 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [5,7,8,0,0,0,6,4,3,3,1,2] lt9 cc9 ca9 ao9 r0c9 u1c9 w2c9 e he
  exact Bool.noConfusion (c11P hv (B6 hv 1 6 7 8 9 10 11 (sL9 hv 0 11 (c10P hv (B5 hv 2 6 7 8 9 10 (sL9 hv 1 10 (c9P hv (B4 hv 1 2 6 7 9 (tP ht 8 9 (sL9 hv 0 9 (c8P hv (B4 hv 1 2 6 7 8 (sL9 hv 0 8 (c7P hv (B4 hv 3 4 5 6 7 (sL9 hv 2 7 (c6P hv (B4 hv 2 3 4 5 6 (sL9 hv 1 6 (c5P hv (B4 hv 0 1 2 3 5 (tP ht 3 5 (sH9 hv ht 4 5 (c4P hv (B3 hv 0 1 2 4 (sH9 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL9 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o18_c)))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o19_c : A (fun a=>A (fun b=>c1 p9 a b&&(A (fun c=>c2 p9 a b c&&(A (fun d=>b2 n9 b c d&&(c3 p9 a b c d&&(A (fun e=>d.ble e&&(b2 n9 b c e&&(c4 p9 a b c d e&&(A (fun f=>b3 n9 c d e f&&(c5 p9 a b c d e f&&(A (fun g=>b4 n9 b c d e g&&(c6 p9 a b c d e f g&&(A (fun h=>d.ble h&&(e.ble h&&(b4 n9 b c f g h&&(c7 p9 a b c d e f g h&&(A (fun i=>d.ble i&&(e.ble i&&(h.ble i&&(b4 n9 b c f g i&&(c8 p9 a b c d e f g h i&&(A (fun j=>b4 n9 d e h i j&&(c9 p9 a b c d e f g h i j&&(A (fun k=>b5 n9 a d e h i k&&(c10 p9 a b c d e f g h i j k&&(A (fun l=>j.ble l&&(b6 n9 a d e h i j l&&(c11 p9 a b c d e f g h i j k l&&true))) (g9 k)))) (g9 j)))) (l9 a))))))) (l9 a)))))) (l9 a)))) (g9 f)))) (l9 b))))) (l9 a)))) (l9 a))) (w9 a b))) (u9 a)) (r9) = false := by decide +kernel
private lemma o19_b : Blk 12 0x3ccf339967cff79ff 23 m9 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [4,2,2,3,3,1,1,3,3,0,0,0] lt9 cc9 ca9 ao9 r0c9 u1c9 w2c9 e he
  exact Bool.noConfusion (c11P hv (B6 hv 0 3 4 7 8 9 11 (tP ht 9 11 (sH9 hv ht 10 11 (c10P hv (B5 hv 0 3 4 7 8 10 (sH9 hv ht 9 10 (c9P hv (B4 hv 3 4 7 8 9 (sL9 hv 0 9 (c8P hv (B4 hv 1 2 5 6 8 (tP ht 7 8 (tP ht 4 8 (tP ht 3 8 (sL9 hv 0 8 (c7P hv (B4 hv 1 2 5 6 7 (tP ht 4 7 (tP ht 3 7 (sL9 hv 0 7 (c6P hv (B4 hv 1 2 3 4 6 (sH9 hv ht 5 6 (c5P hv (B3 hv 2 3 4 5 (sL9 hv 1 5 (c4P hv (B2 hv 1 2 4 (tP ht 3 4 (sL9 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL9 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o19_c))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o20_c : A (fun a=>A (fun b=>c1 p8 a b&&(A (fun c=>b1 n8 b c&&(c2 p8 a b c&&(A (fun d=>b2 n8 b c d&&(c3 p8 a b c d&&(A (fun e=>b3 n8 b c d e&&(c4 p8 a b c d e&&(A (fun f=>d.ble f&&(b3 n8 b c e f&&(c5 p8 a b c d e f&&(A (fun g=>c.ble g&&(b4 n8 b d e f g&&(c6 p8 a b c d e f g&&(A (fun h=>e.ble h&&(b5 n8 b c d f g h&&(c7 p8 a b c d e f g h&&(A (fun i=>b6 n8 c d e f g h i&&(c8 p8 a b c d e f g h i&&(A (fun j=>b6 n8 c d e f g h j&&(c9 p8 a b c d e f g h i j&&true)) (l8 a)))) (l8 b))))) (l8 a))))) (l8 a))))) (l8 a)))) (l8 a)))) (l8 a)))) (l8 a))) (u8 a)) (r8) = false := by decide +kernel
private lemma o20_b : Blk 10 0xfdfedfddfff 23 m8 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [5,1,2,3,4,3,2,4,0,6] lt8 cc8 ca8 ao8 r0c8 u1c8 e he
  exact Bool.noConfusion (c9P hv (B6 hv 2 3 4 5 6 7 9 (sL8 hv 0 9 (c8P hv (B6 hv 2 3 4 5 6 7 8 (sL8 hv 1 8 (c7P hv (B5 hv 1 2 3 5 6 7 (tP ht 4 7 (sL8 hv 0 7 (c6P hv (B4 hv 1 3 4 5 6 (tP ht 2 6 (sL8 hv 0 6 (c5P hv (B3 hv 1 2 4 5 (tP ht 3 5 (sL8 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL8 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL8 hv 0 3 (c2P hv (B1 hv 1 2 (sL8 hv 0 2 (c1P hv (anyF m1 (anyF m0 (o20_c)))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o21_c : A (fun a=>A (fun b=>c1 p8 a b&&(A (fun c=>c2 p8 a b c&&(A (fun d=>b2 n8 b c d&&(c3 p8 a b c d&&(A (fun e=>b3 n8 b c d e&&(c4 p8 a b c d e&&(A (fun f=>e.ble f&&(b3 n8 b c d f&&(c5 p8 a b c d e f&&(A (fun g=>b4 n8 c d e f g&&(c6 p8 a b c d e f g&&(A (fun h=>e.ble h&&(f.ble h&&(b4 n8 b c d g h&&(c7 p8 a b c d e f g h&&(A (fun i=>b5 n8 c e f g h i&&(c8 p8 a b c d e f g h i&&(A (fun j=>b6 n8 b d e f h i j&&(c9 p8 a b c d e f g h i j&&true)) (l8 a)))) (l8 b)))))) (l8 a)))) (l8 b))))) (l8 a)))) (l8 a)))) (l8 a))) (w8 a b))) (u8 a)) (r8) = false := by decide +kernel
private lemma o21_b : Blk 10 0x1bbf69ff3fff 23 m8 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [2,7,3,5,0,0,1,0,4,6] lt8 cc8 ca8 ao8 r0c8 u1c8 w2c8 e he
  exact Bool.noConfusion (c9P hv (B6 hv 1 3 4 5 7 8 9 (sL8 hv 0 9 (c8P hv (B5 hv 2 4 5 6 7 8 (sL8 hv 1 8 (c7P hv (B4 hv 1 2 3 6 7 (tP ht 5 7 (tP ht 4 7 (sL8 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL8 hv 1 6 (c5P hv (B3 hv 1 2 3 5 (tP ht 4 5 (sL8 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL8 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL8 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o21_c))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o22_c : A (fun a=>A (fun b=>c1 p8 a b&&(A (fun c=>c2 p8 a b c&&(A (fun d=>b2 n8 b c d&&(c3 p8 a b c d&&(A (fun e=>b3 n8 b c d e&&(c4 p8 a b c d e&&(A (fun f=>e.ble f&&(b3 n8 b c d f&&(c5 p8 a b c d e f&&(A (fun g=>b4 n8 c d e f g&&(c6 p8 a b c d e f g&&(A (fun h=>b5 n8 c d e f g h&&(c7 p8 a b c d e f g h&&(A (fun i=>b5 n8 c e f g h i&&(c8 p8 a b c d e f g h i&&(A (fun j=>b6 n8 b d e f g i j&&(c9 p8 a b c d e f g h i j&&true)) (l8 a)))) (l8 b)))) (l8 a)))) (l8 b))))) (l8 a)))) (l8 a)))) (l8 a))) (w8 a b))) (u8 a)) (r8) = false := by decide +kernel
private lemma o22_b : Blk 10 0x17bf6fbf3fff 23 m8 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [0,2,3,4,5,5,7,1,6,8] lt8 cc8 ca8 ao8 r0c8 u1c8 w2c8 e he
  exact Bool.noConfusion (c9P hv (B6 hv 1 3 4 5 6 8 9 (sL8 hv 0 9 (c8P hv (B5 hv 2 4 5 6 7 8 (sL8 hv 1 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL8 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL8 hv 1 6 (c5P hv (B3 hv 1 2 3 5 (tP ht 4 5 (sL8 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL8 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL8 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o22_c))))))))))))))))))))))))))))
private theorem o23_c : A (fun a=>A (fun b=>c1 p8 a b&&(A (fun c=>b1 n8 a c&&(c2 p8 a b c&&(A (fun d=>b.ble d&&(b2 n8 a b d&&(c3 p8 a b c d&&(A (fun e=>b.ble e&&(c.ble e&&(b3 n8 a b c e&&(c4 p8 a b c d e&&(A (fun f=>b4 n8 b c d e f&&(c5 p8 a b c d e f&&(A (fun g=>b4 n8 c d e f g&&(c6 p8 a b c d e f g&&(A (fun h=>b5 n8 b c d e g h&&(c7 p8 a b c d e f g h&&(A (fun i=>b5 n8 b c d e h i&&(c8 p8 a b c d e f g h i&&(A (fun j=>b6 n8 c d e f g i j&&(c9 p8 a b c d e f g h i j&&true)) (l8 b)))) (l8 a)))) (l8 a)))) (l8 b)))) (l8 a)))))) (g8 d))))) (g8 c)))) (g8 b))) (l8 a)) (r8) = false := by decide +kernel
private lemma o23_b : Blk 10 0x17e9fbff7fff 23 m8 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [1,3,3,3,3,0,2,4,5,6] lt8 cc8 ca8 ao8 r0c8 e he
  exact Bool.noConfusion (c9P hv (B6 hv 2 3 4 5 6 8 9 (sL8 hv 1 9 (c8P hv (B5 hv 1 2 3 4 7 8 (sL8 hv 0 8 (c7P hv (B5 hv 1 2 3 4 6 7 (sL8 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL8 hv 1 6 (c5P hv (B4 hv 1 2 3 4 5 (sL8 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (tP ht 2 4 (tP ht 1 4 (sH8 hv ht 3 4 (c3P hv (B2 hv 0 1 3 (tP ht 1 3 (sH8 hv ht 2 3 (c2P hv (B1 hv 0 2 (sH8 hv ht 1 2 (c1P hv (sL8 hv 0 1 (anyF m0 (o23_c)))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o24_c : A (fun a=>A (fun b=>c1 p8 a b&&(A (fun c=>b1 n8 b c&&(c2 p8 a b c&&(A (fun d=>b2 n8 b c d&&(c3 p8 a b c d&&(A (fun e=>c.ble e&&(b2 n8 b d e&&(c4 p8 a b c d e&&(A (fun f=>b3 n8 c d e f&&(c5 p8 a b c d e f&&(A (fun g=>c.ble g&&(e.ble g&&(b3 n8 b d f g&&(c6 p8 a b c d e f g&&(A (fun h=>b4 n8 c e f g h&&(c7 p8 a b c d e f g h&&(A (fun i=>b5 n8 c e f g h i&&(c8 p8 a b c d e f g h i&&(A (fun j=>b6 n8 c d e g h i j&&(c9 p8 a b c d e f g h i j&&true)) (l8 b)))) (l8 a)))) (l8 b)))))) (l8 a)))) (l8 a))))) (l8 a)))) (l8 a)))) (l8 a))) (u8 a)) (r8) = false := by decide +kernel
private lemma o24_b : Blk 10 0x1def5ed5f6ff 23 m8 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [4,0,1,3,1,6,1,2,5,7] lt8 cc8 ca8 ao8 r0c8 u1c8 e he
  exact Bool.noConfusion (c9P hv (B6 hv 2 3 4 6 7 8 9 (sL8 hv 1 9 (c8P hv (B5 hv 2 4 5 6 7 8 (sL8 hv 0 8 (c7P hv (B4 hv 2 4 5 6 7 (sL8 hv 1 7 (c6P hv (B3 hv 1 3 5 6 (tP ht 4 6 (tP ht 2 6 (sL8 hv 0 6 (c5P hv (B3 hv 2 3 4 5 (sL8 hv 0 5 (c4P hv (B2 hv 1 3 4 (tP ht 2 4 (sL8 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL8 hv 0 3 (c2P hv (B1 hv 1 2 (sL8 hv 0 2 (c1P hv (anyF m1 (anyF m0 (o24_c)))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o25_c : A (fun a=>A (fun b=>c1 p8 a b&&(A (fun c=>b1 n8 b c&&(c2 p8 a b c&&(A (fun d=>b2 n8 b c d&&(c3 p8 a b c d&&(A (fun e=>d.ble e&&(b2 n8 b c e&&(c4 p8 a b c d e&&(A (fun f=>b.ble f&&(b3 n8 c d e f&&(c5 p8 a b c d e f&&(A (fun g=>b4 n8 c d e f g&&(c6 p8 a b c d e f g&&(A (fun h=>d.ble h&&(e.ble h&&(b4 n8 b c f g h&&(c7 p8 a b c d e f g h&&(A (fun i=>b5 n8 b d e f h i&&(c8 p8 a b c d e f g h i&&(A (fun j=>b6 n8 d e f g h i j&&(c9 p8 a b c d e f g h i j&&true)) (l8 b)))) (l8 a)))))) (l8 a)))) (l8 b))))) (l8 a))))) (l8 a)))) (l8 a)))) (l8 a))) (l8 a)) (r8) = false := by decide +kernel
private lemma o25_b : Blk 10 0x1fabbcff75ff 23 m8 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [3,4,0,1,1,4,2,1,5,6] lt8 cc8 ca8 ao8 r0c8 e he
  exact Bool.noConfusion (c9P hv (B6 hv 3 4 5 6 7 8 9 (sL8 hv 1 9 (c8P hv (B5 hv 1 3 4 5 7 8 (sL8 hv 0 8 (c7P hv (B4 hv 1 2 5 6 7 (tP ht 4 7 (tP ht 3 7 (sL8 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL8 hv 1 6 (c5P hv (B3 hv 2 3 4 5 (tP ht 1 5 (sL8 hv 0 5 (c4P hv (B2 hv 1 2 4 (tP ht 3 4 (sL8 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL8 hv 0 3 (c2P hv (B1 hv 1 2 (sL8 hv 0 2 (c1P hv (sL8 hv 0 1 (anyF m0 (o25_c))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o26_c : A (fun a=>A (fun b=>c1 p9 a b&&(A (fun c=>c2 p9 a b c&&(A (fun d=>b2 n9 b c d&&(c3 p9 a b c d&&(A (fun e=>b3 n9 a b c e&&(c4 p9 a b c d e&&(A (fun f=>b4 n9 b c d e f&&(c5 p9 a b c d e f&&(A (fun g=>f.ble g&&(b4 n9 b c d e g&&(c6 p9 a b c d e f g&&(A (fun h=>b5 n9 c d e f g h&&(c7 p9 a b c d e f g h&&(A (fun i=>b5 n9 b c f g h i&&(c8 p9 a b c d e f g h i&&(A (fun j=>b6 n9 a b c f g h j&&(c9 p9 a b c d e f g h i j&&(A (fun k=>b4 n9 b c d e k&&(c10 p9 a b c d e f g h i j k&&(A (fun l=>b5 n9 a b c d e l&&(c11 p9 a b c d e f g h i j k l&&true)) (g9 k)))) (l9 a)))) (g9 i)))) (l9 a)))) (l9 b))))) (l9 a)))) (l9 a)))) (g9 d)))) (l9 a))) (w9 a b))) (u9 a)) (r9) = false := by decide +kernel
private lemma o26_b : Blk 12 0x20f83fe7e7fcfffff 23 m9 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [6,4,4,5,5,3,3,2,1,1,0,0] lt9 cc9 ca9 ao9 r0c9 u1c9 w2c9 e he
  exact Bool.noConfusion (c11P hv (B5 hv 0 1 2 3 4 11 (sH9 hv ht 10 11 (c10P hv (B4 hv 1 2 3 4 10 (sL9 hv 0 10 (c9P hv (B6 hv 0 1 2 5 6 7 9 (sH9 hv ht 8 9 (c8P hv (B5 hv 1 2 5 6 7 8 (sL9 hv 0 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL9 hv 1 7 (c6P hv (B4 hv 1 2 3 4 6 (tP ht 5 6 (sL9 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL9 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH9 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL9 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o26_c))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o27_c : A (fun a=>A (fun b=>c1 p8 a b&&(A (fun c=>b1 n8 a c&&(c2 p8 a b c&&(A (fun d=>b2 n8 b c d&&(c3 p8 a b c d&&(A (fun e=>b3 n8 a b c e&&(c4 p8 a b c d e&&(A (fun f=>b4 n8 b c d e f&&(c5 p8 a b c d e f&&(A (fun g=>b4 n8 b c d e g&&(c6 p8 a b c d e f g&&(A (fun h=>b4 n8 b c f g h&&(c7 p8 a b c d e f g h&&(A (fun i=>b5 n8 c d e g h i&&(c8 p8 a b c d e f g h i&&(A (fun j=>b5 n8 b c f h i j&&(c9 p8 a b c d e f g h i j&&(A (fun k=>b2 n8 e j k&&(c10 p8 a b c d e f g h i j k&&true)) (l8 d)))) (l8 a)))) (l8 b)))) (l8 a)))) (l8 a)))) (l8 a)))) (g8 d)))) (l8 a)))) (g8 b))) (l8 a)) (r8) = false := by decide +kernel
private lemma o27_b : Blk 11 0x431a7decefffff 23 m8 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [4,5,5,7,7,2,8,1,3,6,0] lt8 cc8 ca8 ao8 r0c8 e he
  exact Bool.noConfusion (c10P hv (B2 hv 4 9 10 (sL8 hv 3 10 (c9P hv (B5 hv 1 2 5 7 8 9 (sL8 hv 0 9 (c8P hv (B5 hv 2 3 4 6 7 8 (sL8 hv 1 8 (c7P hv (B4 hv 1 2 5 6 7 (sL8 hv 0 7 (c6P hv (B4 hv 1 2 3 4 6 (sL8 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL8 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH8 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL8 hv 0 3 (c2P hv (B1 hv 0 2 (sH8 hv ht 1 2 (c1P hv (sL8 hv 0 1 (anyF m0 (o27_c)))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o28_c : A (fun a=>A (fun b=>c1 p9 a b&&(A (fun c=>c2 p9 a b c&&(A (fun d=>b2 n9 b c d&&(c3 p9 a b c d&&(A (fun e=>b3 n9 a b c e&&(c4 p9 a b c d e&&(A (fun f=>b4 n9 b c d e f&&(c5 p9 a b c d e f&&(A (fun g=>b4 n9 c d e f g&&(c6 p9 a b c d e f g&&(A (fun h=>b5 n9 c d e f g h&&(c7 p9 a b c d e f g h&&(A (fun i=>b5 n9 b c f g h i&&(c8 p9 a b c d e f g h i&&(A (fun j=>b6 n9 a b c f g h j&&(c9 p9 a b c d e f g h i j&&(A (fun k=>b3 n9 b d e k&&(c10 p9 a b c d e f g h i j k&&(A (fun l=>b4 n9 a b d e l&&(c11 p9 a b c d e f g h i j k l&&true)) (g9 k)))) (l9 a)))) (g9 i)))) (l9 a)))) (l9 b)))) (l9 a)))) (l9 a)))) (g9 d)))) (l9 a))) (w9 a b))) (u9 a)) (r9) = false := by decide +kernel
private lemma o28_b : Blk 12 0x20d837e7e7fdeffff 23 m9 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [5,7,4,6,6,4,2,3,1,1,0,0] lt9 cc9 ca9 ao9 r0c9 u1c9 w2c9 e he
  exact Bool.noConfusion (c11P hv (B4 hv 0 1 3 4 11 (sH9 hv ht 10 11 (c10P hv (B3 hv 1 3 4 10 (sL9 hv 0 10 (c9P hv (B6 hv 0 1 2 5 6 7 9 (sH9 hv ht 8 9 (c8P hv (B5 hv 1 2 5 6 7 8 (sL9 hv 0 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL9 hv 1 7 (c6P hv (B4 hv 2 3 4 5 6 (sL9 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL9 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH9 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL9 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o28_c)))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o29_c : A (fun a=>A (fun b=>c1 p9 a b&&(A (fun c=>c2 p9 a b c&&(A (fun d=>b2 n9 b c d&&(c3 p9 a b c d&&(A (fun e=>b3 n9 a b c e&&(c4 p9 a b c d e&&(A (fun f=>b4 n9 b c d e f&&(c5 p9 a b c d e f&&(A (fun g=>f.ble g&&(b4 n9 b c d e g&&(c6 p9 a b c d e f g&&(A (fun h=>b5 n9 c d e f g h&&(c7 p9 a b c d e f g h&&(A (fun i=>b5 n9 b c f g h i&&(c8 p9 a b c d e f g h i&&(A (fun j=>b6 n9 a b c f g h j&&(c9 p9 a b c d e f g h i j&&(A (fun k=>b4 n9 b d e h k&&(c10 p9 a b c d e f g h i j k&&(A (fun l=>b5 n9 a b d e h l&&(c11 p9 a b c d e f g h i j k l&&true)) (g9 k)))) (l9 a)))) (g9 i)))) (l9 a)))) (l9 b))))) (l9 a)))) (l9 a)))) (g9 d)))) (l9 a))) (w9 a b))) (u9 a)) (r9) = false := by decide +kernel
private lemma o29_b : Blk 12 0x24d937e7e7fcfffff 23 m9 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [4,6,3,5,5,2,2,4,1,1,0,0] lt9 cc9 ca9 ao9 r0c9 u1c9 w2c9 e he
  exact Bool.noConfusion (c11P hv (B5 hv 0 1 3 4 7 11 (sH9 hv ht 10 11 (c10P hv (B4 hv 1 3 4 7 10 (sL9 hv 0 10 (c9P hv (B6 hv 0 1 2 5 6 7 9 (sH9 hv ht 8 9 (c8P hv (B5 hv 1 2 5 6 7 8 (sL9 hv 0 8 (c7P hv (B5 hv 2 3 4 5 6 7 (sL9 hv 1 7 (c6P hv (B4 hv 1 2 3 4 6 (tP ht 5 6 (sL9 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL9 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH9 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL9 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o29_c))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o30_c : A (fun a=>A (fun b=>c1 p8 a b&&(A (fun c=>b1 n8 a c&&(c2 p8 a b c&&(A (fun d=>b2 n8 b c d&&(c3 p8 a b c d&&(A (fun e=>b3 n8 b c d e&&(c4 p8 a b c d e&&(A (fun f=>b4 n8 b c d e f&&(c5 p8 a b c d e f&&(A (fun g=>e.ble g&&(b4 n8 b c d f g&&(c6 p8 a b c d e f g&&(A (fun h=>d.ble h&&(b5 n8 b c e f g h&&(c7 p8 a b c d e f g h&&(A (fun i=>b5 n8 c d e g h i&&(c8 p8 a b c d e f g h i&&(A (fun j=>b6 n8 c d e g h i j&&(c9 p8 a b c d e f g h i j&&(A (fun k=>b3 n8 b c i k&&(c10 p8 a b c d e f g h i j k&&true)) (l8 a)))) (l8 b)))) (l8 b))))) (l8 a))))) (l8 a)))) (l8 a)))) (l8 a)))) (l8 a)))) (g8 b))) (l8 a)) (r8) = false := by decide +kernel
private lemma o30_b : Blk 11 0x20fdedeef7ffff 23 m8 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [6,5,5,2,4,3,4,2,7,1,0] lt8 cc8 ca8 ao8 r0c8 e he
  exact Bool.noConfusion (c10P hv (B3 hv 1 2 8 10 (sL8 hv 0 10 (c9P hv (B6 hv 2 3 4 6 7 8 9 (sL8 hv 1 9 (c8P hv (B5 hv 2 3 4 6 7 8 (sL8 hv 1 8 (c7P hv (B5 hv 1 2 4 5 6 7 (tP ht 3 7 (sL8 hv 0 7 (c6P hv (B4 hv 1 2 3 5 6 (tP ht 4 6 (sL8 hv 0 6 (c5P hv (B4 hv 1 2 3 4 5 (sL8 hv 0 5 (c4P hv (B3 hv 1 2 3 4 (sL8 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL8 hv 0 3 (c2P hv (B1 hv 0 2 (sH8 hv ht 1 2 (c1P hv (sL8 hv 0 1 (anyF m0 (o30_c)))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o31_c : A (fun a=>A (fun b=>c1 p8 a b&&(A (fun c=>b1 n8 b c&&(c2 p8 a b c&&(A (fun d=>b2 n8 b c d&&(c3 p8 a b c d&&(A (fun e=>b.ble e&&(b2 n8 c d e&&(c4 p8 a b c d e&&(A (fun f=>b3 n8 c d e f&&(c5 p8 a b c d e f&&(A (fun g=>b4 n8 c d e f g&&(c6 p8 a b c d e f g&&(A (fun h=>b4 n8 b e f g h&&(c7 p8 a b c d e f g h&&(A (fun i=>b4 n8 b e f h i&&(c8 p8 a b c d e f g h i&&(A (fun j=>b4 n8 b d e h j&&(c9 p8 a b c d e f g h i j&&(A (fun k=>b3 n8 g i j k&&(c10 p8 a b c d e f g h i j k&&(A (fun l=>b1 n8 i l&&(c11 p8 a b c d e f g h i j k l&&true)) (l8 c)))) (l8 c)))) (l8 a)))) (l8 a)))) (l8 a)))) (l8 b)))) (l8 b))))) (l8 a)))) (l8 a)))) (l8 a))) (l8 a)) (r8) = false := by decide +kernel
private lemma o31_b : Blk 12 0x826889bb3e7f7b7f 23 m8 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [4,6,9,5,6,2,10,3,7,8,1,0] lt8 cc8 ca8 ao8 r0c8 e he
  exact Bool.noConfusion (c11P hv (B1 hv 8 11 (sL8 hv 2 11 (c10P hv (B3 hv 6 8 9 10 (sL8 hv 2 10 (c9P hv (B4 hv 1 3 4 7 9 (sL8 hv 0 9 (c8P hv (B4 hv 1 4 5 7 8 (sL8 hv 0 8 (c7P hv (B4 hv 1 4 5 6 7 (sL8 hv 0 7 (c6P hv (B4 hv 2 3 4 5 6 (sL8 hv 1 6 (c5P hv (B3 hv 2 3 4 5 (sL8 hv 1 5 (c4P hv (B2 hv 2 3 4 (tP ht 1 4 (sL8 hv 0 4 (c3P hv (B2 hv 1 2 3 (sL8 hv 0 3 (c2P hv (B1 hv 1 2 (sL8 hv 0 2 (c1P hv (sL8 hv 0 1 (anyF m0 (o31_c)))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o32_c : A (fun a=>A (fun b=>c1 p8 a b&&(A (fun c=>c2 p8 a b c&&(A (fun d=>b2 n8 b c d&&(c3 p8 a b c d&&(A (fun e=>b3 n8 a b c e&&(c4 p8 a b c d e&&(A (fun f=>b3 n8 c d e f&&(c5 p8 a b c d e f&&(A (fun g=>f.ble g&&(b3 n8 c d e g&&(c6 p8 a b c d e f g&&(A (fun h=>b4 n8 d e f g h&&(c7 p8 a b c d e f g h&&(A (fun i=>b4 n8 b f g h i&&(c8 p8 a b c d e f g h i&&(A (fun j=>b4 n8 b f g i j&&(c9 p8 a b c d e f g h i j&&(A (fun k=>b4 n8 f g h j k&&(c10 p8 a b c d e f g h i j k&&(A (fun l=>b5 n8 c f g h j l&&(c11 p8 a b c d e f g h i j k l&&true)) (g8 k)))) (l8 c)))) (l8 a)))) (l8 a)))) (l8 a))))) (l8 b)))) (l8 b)))) (g8 d)))) (l8 a))) (w8 a b))) (u8 a)) (r8) = false := by decide +kernel
private lemma o32_b : Blk 12 0x3725c963e3f2f7bff 23 m8 := by
  intro e he
  obtain ⟨c,hv,m0,m1,m2,ht⟩ := red3J_JJS [2,1,5,3,3,7,7,6,4,8,0,0] lt8 cc8 ca8 ao8 r0c8 u1c8 w2c8 e he
  exact Bool.noConfusion (c11P hv (B5 hv 2 5 6 7 9 11 (sH8 hv ht 10 11 (c10P hv (B4 hv 5 6 7 9 10 (sL8 hv 2 10 (c9P hv (B4 hv 1 5 6 8 9 (sL8 hv 0 9 (c8P hv (B4 hv 1 5 6 7 8 (sL8 hv 0 8 (c7P hv (B4 hv 3 4 5 6 7 (sL8 hv 0 7 (c6P hv (B3 hv 2 3 4 6 (tP ht 5 6 (sL8 hv 1 6 (c5P hv (B3 hv 2 3 4 5 (sL8 hv 1 5 (c4P hv (B3 hv 0 1 2 4 (sH8 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL8 hv 0 3 (c2P hv (anyF m2 (c1P hv (anyF m1 (anyF m0 (o32_c))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o33_c : A (fun a=>A (fun b=>c1 p8 a b&&(A (fun c=>b1 n8 b c&&(c2 p8 a b c&&(A (fun d=>b2 n8 b c d&&(c3 p8 a b c d&&(A (fun e=>b3 n8 a b c e&&(c4 p8 a b c d e&&(A (fun f=>b.ble f&&(b3 n8 c d e f&&(c5 p8 a b c d e f&&(A (fun g=>c.ble g&&(b4 n8 b d e f g&&(c6 p8 a b c d e f g&&(A (fun h=>b.ble h&&(f.ble h&&(b4 n8 c d e g h&&(c7 p8 a b c d e f g h&&(A (fun i=>b4 n8 c f g h i&&(c8 p8 a b c d e f g h i&&(A (fun j=>b5 n8 c f g h i j&&(c9 p8 a b c d e f g h i j&&(A (fun k=>b4 n8 b f h i k&&(c10 p8 a b c d e f g h i j k&&(A (fun l=>b5 n8 a b f h i l&&(c11 p8 a b c d e f g h i j k l&&true)) (g8 k)))) (l8 a)))) (l8 b)))) (l8 b)))))) (l8 a))))) (l8 a))))) (l8 a)))) (g8 d)))) (l8 a)))) (l8 a))) (l8 a)) (r8) = false := by decide +kernel
private lemma o33_b : Blk 12 0x2d1b47e6e6bbdf7ff 23 m8 := by
  intro e he
  obtain ⟨c,hv,m0,ht⟩ := red1S [6,4,3,1,1,4,3,4,5,2,0,0] lt8 cc8 ca8 ao8 r0c8 e he
  exact Bool.noConfusion (c11P hv (B5 hv 0 1 5 7 8 11 (sH8 hv ht 10 11 (c10P hv (B4 hv 1 5 7 8 10 (sL8 hv 0 10 (c9P hv (B5 hv 2 5 6 7 8 9 (sL8 hv 1 9 (c8P hv (B4 hv 2 5 6 7 8 (sL8 hv 1 8 (c7P hv (B4 hv 2 3 4 6 7 (tP ht 5 7 (tP ht 1 7 (sL8 hv 0 7 (c6P hv (B4 hv 1 3 4 5 6 (tP ht 2 6 (sL8 hv 0 6 (c5P hv (B3 hv 2 3 4 5 (tP ht 1 5 (sL8 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH8 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL8 hv 0 3 (c2P hv (B1 hv 1 2 (sL8 hv 0 2 (c1P hv (sL8 hv 0 1 (anyF m0 (o33_c))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem o34_c : A (fun a=>A (fun b=>c1 p8 a b&&(A (fun c=>b1 n8 b c&&(c2 p8 a b c&&(A (fun d=>b2 n8 b c d&&(c3 p8 a b c d&&(A (fun e=>b3 n8 a b c e&&(c4 p8 a b c d e&&(A (fun f=>c.ble f&&(b3 n8 b d e f&&(c5 p8 a b c d e f&&(A (fun g=>b4 n8 c d e f g&&(c6 p8 a b c d e f g&&(A (fun h=>g.ble h&&(b4 n8 c d e f h&&(c7 p8 a b c d e f g h&&(A (fun i=>b5 n8 b c f g h i&&(c8 p8 a b c d e f g h i&&(A (fun j=>b6 n8 a b c f g h j&&(c9 p8 a b c d e f g h i j&&(A (fun k=>b4 n8 c f g h k&&(c10 p8 a b c d e f g h i j k&&(A (fun l=>b5 n8 b c f g h l&&(c11 p8 a b c d e f g h i j k l&&true)) (g8 k)))) (l8 b)))) (g8 i)))) (l8 a))))) (l8 b)))) (l8 b))))) (l8 a)))) (g8 d)))) (l8 a)))) (l8 a))) (u8 a)) (r8) = false := by decide +kernel
private lemma o34_b : Blk 12 0x2731cde7e77df6fff 23 m8 := by
  intro e he
  obtain ⟨c,hv,m0,m1,ht⟩ := red2JS [1,6,4,2,2,4,5,5,3,3,0,0] lt8 cc8 ca8 ao8 r0c8 u1c8 e he
  exact Bool.noConfusion (c11P hv (B5 hv 1 2 5 6 7 11 (sH8 hv ht 10 11 (c10P hv (B4 hv 2 5 6 7 10 (sL8 hv 1 10 (c9P hv (B6 hv 0 1 2 5 6 7 9 (sH8 hv ht 8 9 (c8P hv (B5 hv 1 2 5 6 7 8 (sL8 hv 0 8 (c7P hv (B4 hv 2 3 4 5 7 (tP ht 6 7 (sL8 hv 1 7 (c6P hv (B4 hv 2 3 4 5 6 (sL8 hv 1 6 (c5P hv (B3 hv 1 3 4 5 (tP ht 2 5 (sL8 hv 0 5 (c4P hv (B3 hv 0 1 2 4 (sH8 hv ht 3 4 (c3P hv (B2 hv 1 2 3 (sL8 hv 0 3 (c2P hv (B1 hv 1 2 (sL8 hv 0 2 (c1P hv (anyF m1 (anyF m0 (o34_c))))))))))))))))))))))))))))))))))))
private def obsM (i : ℕ) : ℕ := (if i.ble 17 then (if i.ble 8 then (if i.ble 4 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then 8 else 10) else 9) else (if i.ble 3 then 12 else 12)) else (if i.ble 6 then (if i.ble 5 then 12 else 12) else (if i.ble 7 then 12 else 12))) else (if i.ble 13 then (if i.ble 11 then (if i.ble 10 then (if i.ble 9 then 12 else 12) else 12) else (if i.ble 12 then 12 else 12)) else (if i.ble 15 then (if i.ble 14 then 12 else 9) else (if i.ble 16 then 11 else 12)))) else (if i.ble 26 then (if i.ble 22 then (if i.ble 20 then (if i.ble 19 then (if i.ble 18 then 12 else 12) else 10) else (if i.ble 21 then 10 else 10)) else (if i.ble 24 then (if i.ble 23 then 10 else 10) else (if i.ble 25 then 10 else 12))) else (if i.ble 30 then (if i.ble 28 then (if i.ble 27 then 11 else 12) else (if i.ble 29 then 12 else 11)) else (if i.ble 32 then (if i.ble 31 then 12 else 12) else (if i.ble 33 then 12 else 12)))))
private def obsMask (i : ℕ) : ℕ := (if i.ble 17 then (if i.ble 8 then (if i.ble 4 then (if i.ble 2 then (if i.ble 1 then (if i.ble 0 then 0xfdfffff else 0xdffeef7ffff) else 0xfebf7ffff) else (if i.ble 3 then 0x2c3d1d8f8fe5fffff else 0xc230f87bb77fffff)) else (if i.ble 6 then (if i.ble 5 then 0x38378dc6fafddffff else 0x3a3e8f47faf7f7fff) else (if i.ble 7 then 0x3a3e8f47fcfddffff else 0x2e3d8fc7c77df7fff))) else (if i.ble 13 then (if i.ble 11 then (if i.ble 10 then (if i.ble 9 then 0x3e378dc67bf7f7fff else 0x3e1f87c37efdeffff) else 0x383f0f87fafcfffff) else (if i.ble 12 then 0x3e378dc6f9f3f7fff else 0xc3b0f87f8f1fffff)) else (if i.ble 15 then (if i.ble 14 then 0x131cc79c63c7f7bff else 0xc17df7fff) else (if i.ble 16 then 0x18ec7c7fddffff else 0x3c3f8cc7c775f7fff)))) else (if i.ble 26 then (if i.ble 22 then (if i.ble 20 then (if i.ble 19 then (if i.ble 18 then 0x3e1f8cc7c7f9f7fff else 0x3ccf339967cff79ff) else 0xfdfedfddfff) else (if i.ble 21 then 0x1bbf69ff3fff else 0x17bf6fbf3fff)) else (if i.ble 24 then (if i.ble 23 then 0x17e9fbff7fff else 0x1def5ed5f6ff) else (if i.ble 25 then 0x1fabbcff75ff else 0x20f83fe7e7fcfffff))) else (if i.ble 30 then (if i.ble 28 then (if i.ble 27 then 0x431a7decefffff else 0x20d837e7e7fdeffff) else (if i.ble 29 then 0x24d937e7e7fcfffff else 0x20fdedeef7ffff)) else (if i.ble 32 then (if i.ble 31 then 0x826889bb3e7f7b7f else 0x3725c963e3f2f7bff) else (if i.ble 33 then 0x2d1b47e6e6bbdf7ff else 0x2731cde7e77df6fff)))))
private lemma obs_clamp (k : ℕ) (hk : 35 ≤ k) : obsM k = 12 ∧ obsMask k = 0x2731cde7e77df6fff := by
  constructor
  · unfold obsM; rw [if_ble_false (by omega),if_ble_false (by omega),if_ble_false (by omega),if_ble_false (by omega),if_ble_false (by omega)]
  · unfold obsMask; rw [if_ble_false (by omega),if_ble_false (by omega),if_ble_false (by omega),if_ble_false (by omega),if_ble_false (by omega)]

private lemma obsM_le_12 (oj : ℕ) : obsM oj ≤ 12 := by
  by_cases h : oj < 35
  · exact (by decide : ∀ k : Fin 35, obsM k.val ≤ 12) ⟨oj, h⟩
  · have := (obs_clamp oj (Nat.le_of_not_lt h)).1; omega
private def hostMasks : List ℕ := [0x1f0078f803cf803df007fc01e1f001f003e00f807c003c0781e0f0f01e7bfc0,0x15402ad500aaa8056a8055500b5402aa01aa015405502a82a855154aaab556ad,0x980192600653003130032600698014c004c00980260130130260984c4c9a512,0x914a1386185108a4308c1022c86188168d102a2148904630c2494281d0a4873,0xa0c30e8a50821862a114d022c16819442d102a2148904630c2494281d0a4873,0x6c30c4d0a51091253440c310c81681861d102a2148904630c2494281d0a4873,0x660a992805aa22340c0808a41024c50724808545904048a115126182d64418,0xa1106c0984e4408060650a165e02a01953428300c30140455959a04a01a8204,0x1852522525259494b494925252252594949293252494a4a64a49525929324a65,0x1ac0b4290a509aa0494a14350d81681681d502a2140904620c2496881d0a4873]
private def hostC (a : Fin 10) : SimpleGraph (Fin 23) := triGraph 23 (hostMasks[a.val]'(by simp [hostMasks]))
private lemma obs_hits_R (f : Fin 10 → Fin 12 ↪ Fin 23) (R : SimpleGraph (Fin 12))
    (hblue : ∀ a : Fin 10, ∀ i j : Fin 12, i ≠ j → ¬ R.Adj i j → ¬ (hostC a).Adj (f a i) (f a j))
    (oj : ℕ) (g : Fin (obsM oj) ↪ Fin 12) :
    ∃ u v : Fin (obsM oj), (triGraph (obsM oj) (obsMask oj)).Adj u v ∧ R.Adj (g u) (g v) := by
  have hmain : ∀ k : Fin 35, ∀ g' : Fin (obsM k.val) ↪ Fin 12,
      ∃ u v : Fin (obsM k.val), (triGraph (obsM k.val) (obsMask k.val)).Adj u v ∧ R.Adj (g' u) (g' v) := by
    intro k g'; by_contra hno; push Not at hno
    let B (a : Fin 10) := fun u v huv => hblue a (g' u) (g' v) (fun he => huv.ne (g'.injective he)) (hno u v huv)
    let Q (a : ℕ) (ha : a < 10 := by decide) := g'.trans (f ⟨a, ha⟩)
    let R' (a : ℕ) (ha : a < 10 := by decide) := B ⟨a, ha⟩
    fin_cases k
    · exact o0_b (Q 7) (R' 7)
    · exact o1_b (Q 8) (R' 8)
    · exact o2_b (Q 5) (R' 5)
    · exact o3_b (Q 5) (R' 5)
    · exact o4_b (Q 7) (R' 7)
    · exact o5_b (Q 9) (R' 9)
    · exact o6_b (Q 9) (R' 9)
    · exact o7_b (Q 9) (R' 9)
    · exact o8_b (Q 9) (R' 9)
    · exact o9_b (Q 9) (R' 9)
    · exact o10_b (Q 9) (R' 9)
    · exact o11_b (Q 9) (R' 9)
    · exact o12_b (Q 9) (R' 9)
    · exact o13_b (Q 9) (R' 9)
    · exact o14_b (Q 9) (R' 9)
    · exact o15_b (Q 7) (R' 7)
    · exact o16_b (Q 5) (R' 5)
    · exact o17_b (Q 9) (R' 9)
    · exact o18_b (Q 9) (R' 9)
    · exact o19_b (Q 9) (R' 9)
    · exact o20_b (Q 8) (R' 8)
    · exact o21_b (Q 8) (R' 8)
    · exact o22_b (Q 8) (R' 8)
    · exact o23_b (Q 8) (R' 8)
    · exact o24_b (Q 8) (R' 8)
    · exact o25_b (Q 8) (R' 8)
    · exact o26_b (Q 9) (R' 9)
    · exact o27_b (Q 8) (R' 8)
    · exact o28_b (Q 9) (R' 9)
    · exact o29_b (Q 9) (R' 9)
    · exact o30_b (Q 8) (R' 8)
    · exact o31_b (Q 8) (R' 8)
    · exact o32_b (Q 8) (R' 8)
    · exact o33_b (Q 8) (R' 8)
    · exact o34_b (Q 8) (R' 8)
  by_cases hlt : oj < 35
  · exact hmain ⟨oj, hlt⟩ g
  · obtain ⟨hm_eq, hmk_eq⟩ := obs_clamp oj (Nat.le_of_not_lt hlt)
    have hm_eq' : obsM oj = obsM 34 := hm_eq
    have hmk_eq' : obsMask oj = obsMask 34 := hmk_eq
    let ce : Fin (obsM 34) ≃ Fin (obsM oj) := (Fin.castOrderIso hm_eq'.symm).toEquiv
    obtain ⟨u, v, huv, hRuv⟩ := hmain ⟨34, by decide⟩ (ce.toEmbedding.trans g)
    exact ⟨ce u, ce v, by simpa [triGraph, ce, hmk_eq'] using huv, hRuv⟩
private def nodeMaskChunks : List (List ℕ) := [[0x18cde,0x2008040408107c00,0x40018cde,0x800018cde,0x18cfe,0x39df8,0x2008040418107c00,0x2008040c08107c00,0x4040018cde,0x8040018cde,0x80040018cde,0x40018cfe,0x40018ede,0x80800018cde,0x800018cfe,0x800818cde,0x18dfe,0x1ccfe,0x200000039df8,0x10000000039df8,0x39df9,0x2008041418107c00,0x2008042418107c00,0x20080c0418107c00,0x2008040418107c01,0x20080c0c08107c00,0x2008040c08107c01,0x804040018cde,0x1004040018cde,0x10004040018cde,0x4040018cfe,0x4040018ede],[0x2008040018cde,0x10008040018cde,0x8040018cfe,0x8040018dde,0x804001ccde,0x10080040018cde,0x80040018cfe,0x80040818cde,0x80040018ede,0x80041018cde,0x40018dfe,0x4001ccfe,0x40018efe,0x4001aede,0x40118ede,0x10080800018cde,0x80800018cfe,0x80800818cde,0x40000800018cfe,0x800018dfe,0x800818cfe,0x80001ccfe,0x802018cfe,0x100800818cde,0x840818cde,0x880818cde,0x19dfe,0x118dfe,0x1cdfe,0x200000039df9,0x200000239df8,0x200000039dfc],[0x200000439df8,0x600000039df8,0x200800039df8,0x10200000039df8,0x10000800039df8,0x10000000039df9,0x10100000039df8,0x39dfb,0x2008241418107c00,0x2008441418107c00,0x2018041418107c00,0x2008041418107c01,0x2008041418107c04,0x2008842418107c00,0x2018042418107c00,0x2008042418107c01,0x2008042418107c02,0x20180c0418107c00,0x20080c0418107c01,0x20080c0418307c00,0x20080c0418107c04,0x2008040418107c03,0x2008040418107c21,0x20180c0c08107c00,0x20080c0c08107c01,0x2048040c08107c01,0x2008040c08307c01,0x80c040018cde,0x884040018cde,0x904040018cde,0x804040018ede,0x804041018cde],[0x1004040018cfe,0x1004040018ede,0x1004041018cde,0x1004040018dde,0x100404001ccde,0x1004042018cde,0x3004040018cde,0x4001004040018cde,0x11004040018cde,0x4010004040018cde,0x10004040018cfe,0x210004040018cde,0x10004040018ede,0xc040018cfe,0x14040018cfe,0x84040018cfe,0x104040018cfe,0x4040018efe,0x404001ccfe,0x404001aede,0x4040118ede,0x2008040018dde,0x200804001ccde,0x2808040018cde,0x2008040118cde,0x2008044018cde,0x6008040018cde,0x4002008040018cde,0x12008040018cde,0x10008040818cde,0x4010008040018cde,0x10008040018cfe],[0x10008040018dde,0x1000804001ccde,0x40008040018cfe,0x8040018dfe,0x804001ccfe,0x18040018cfe,0x804001adde,0x8040019dde,0x8040118dde,0x28040018dde,0x88040018dde,0x804001cdde,0x804009ccde,0x10880040018cde,0x11080040018cde,0x50080040018cde,0x10080040018cfe,0x10080040018ede,0x10010080040018cde,0x80040018dfe,0x8004001ccfe,0x20000080040018cfe,0x80040818ede,0x88040818cde,0x80041018ede,0x80044018ede,0x80040018efe,0x8004001aede,0x80040118ede,0x20000080040018ede,0x88041018cde,0x90041018cde],[0x100040018dfe,0x40018ffe,0x4001adfe,0xc0018dfe,0x40118dfe,0x240018dfe,0x4009ccfe,0x2000040018efe,0x4001cefe,0x40118efe,0x4001eede,0x4009aede,0x10084800018cde,0x10180800018cde,0x10080800018cfe,0x20080800018cfe,0x80800018dfe,0x80840018cfe,0x8080001ccfe,0x80900018cfe,0x180800018cfe,0x84800818cde,0x88800818cde,0x180800818cde,0x80800818cfe,0x880800818cde,0x80800818ede,0x1080800818cde,0x20080800818cde,0x40004800018cfe,0x40010800018cfe,0x10040000800018cfe],[0x40000800018dfe,0x4000080001ccfe,0x804018dfe,0x800019dfe,0x800118dfe,0x80081ccfe,0x900818cfe,0x80801ccfe,0x80001cdfe,0x802018dfe,0x902018cfe,0xa02018cfe,0x40000840818cde,0x40000880818cde,0x880818cfe,0x8000019dfe,0x40000019dfe,0x19ffe,0x59dfe,0x11cdfe,0x208000039df9,0x280000039df9,0x200000039ff9,0x1200000039df9,0x10200000039df9,0x208000239df8,0x280000239df8,0x300000239df8,0x200000239ff8,0x200001239df8,0x10200000239df8,0x208000039dfc],[0x280000039dfc,0x200000039ffc,0x1200000039dfc,0x10200000039dfc,0x208000439df8,0x280000439df8,0x300000439df8,0x200000439ff8,0x200001439df8,0x10200000439df8,0x608000039df8,0x680000039df8,0x600000039ff8,0x1600000039df8,0x10600000039df8,0x1200800039df8,0x10200800039df8,0x40200800039df8,0x200800039ff8,0x200801039df8,0x208800039df8,0x280800039df8,0x10000200800039df8,0x10208000039df8,0x10200000039ff8,0x10200001039df8,0x11000800039df8,0x30000800039df8,0x50000800039df8,0x10000800039ff8,0x10008800039df8,0x10010000800039df8],[0x10008000039df9,0x10080000039df9,0x10100000039df9,0x10000000039ff9,0x10000001039df9,0x10100080039df8,0x10100000039ff8,0x410100000039df8,0x8000039dfb,0x80000039dfb,0x39ffb,0x2008243418107c00,0x20082c1418107c00,0x2008341418107c00,0x2008241418107c04,0x2008241418507c00,0x2008441418107c01,0x2008441418107c04,0x2008441418507c00,0x2008441418107c02,0x2008441418107c20,0x2008441418907c00,0x2008c41418107c00,0x6008441418107c00,0x2018441418107c00,0x6018041418107c00,0x2018041418107c01,0x2098041418107c00,0x2018041418107c04,0x2008043418107c01,0x2008045418107c01,0x20080c1418107c01],[0x2008141418107c01,0x2008041418107c05,0x2008041418107c21,0x2008041418107c14,0x2008041418107e04,0x2008842418107c02,0x2008842418107c20,0x2008a42418107c00,0x2008842418107e00,0x2008842419107c00,0x2018042418307c00,0x6018042418107c00,0x2018042418107c01,0x2018042418107c02,0x2018042418107c20,0x2048042418107c01,0x2008042418107c03,0x2008042418107c21,0x2008046418107c01,0x2008042418107c12,0x2008042418107c0a,0x2008042418107e02,0x20080c2418107c02,0x20182c0418107c00,0x20184c0418107c00,0x20580c0418107c00,0x20180c0418107c01,0x20180c0418107c04,0x120180c0418107c00,0x20080c0418107c03,0x20080c0418107c21,0x220080c0418107c01],[0x20080c0418307c04,0x20080c0418507c04,0x20080c0418107c05,0x20080c0418107e04,0x2008140418107c03,0x2008040418107c07,0x2008040418107c13,0x2008040438107c03,0x2008040418107e03,0x2008040498107c03,0x2008040418107d21,0x20180c1c08107c00,0x20181c0c08107c00,0x20180c0c08107c01,0x20280c0c08107c01,0x20080c0c08107c03,0x20080c0c18107c01,0x20080c0c08107c21,0x20081c0c08107c01,0x2048041c08107c01,0x12048040c08107c01,0x2048040c08107c21,0x180c040018cde,0x280c040018cde,0x1080c040018cde,0x2080c040018cde,0x80c040018ede,0x80c041018cde,0x80c04001ccde,0x80c042018cde,0x400080c040018cde,0x10884040018cde],[0x20884040018cde,0x884040018ede,0x884041018cde,0x400884040018cde,0x4000884040018cde,0x8000884040018cde,0x20904040018cde,0x904040018ede,0x904041018cde,0x9040c0018cde,0x904840018cde,0x4000904040018cde,0x80404001aede,0x804041018ede,0x804040118ede,0x804044018ede,0x4000804040018ede,0x400804041018cde,0x800804041018cde,0x100c040018cfe,0x1014040018cfe,0x1084040018cfe,0x1104040018cfe,0x1004040018efe,0x1004041018cfe,0x100404001ccfe,0x1004042018cfe,0x4001004040018cfe,0x3004040018ede,0x5004040018ede,0x11004040018ede,0x21004040018ede],[0x100404001cede,0x1004042018ede,0x1004140018ede,0x1004040118ede,0x1004044018ede,0x1004240018ede,0x1004840018ede,0x4001004040018ede,0x1104040018ede,0x3004041018cde,0x11004041018cde,0x21004041018cde,0x100404101ccde,0x801004041018cde,0x4001004041018cde,0x100c040018dde,0x1014040018dde,0x1024040018dde,0x1084040018dde,0x1104040018dde,0x1004040018fde,0x100404001adde,0x1004041018dde,0x100404001cdde,0x1004040118dde,0x1004044018dde,0x4001004040018dde,0x100404009ccde,0x100414001ccde,0x10040c001ccde,0x100404801ccde,0x100444001ccde],[0x100484001ccde,0x400100404001ccde,0x110404001ccde,0x1004142018cde,0x1004242018cde,0x1001004042018cde,0x1004046018cde,0x1104042018cde,0x8001004042018cde,0x1004842018cde,0x4001004042018cde,0x300c040018cde,0x3024040018cde,0x3084040018cde,0x3104040018cde,0x3004040118cde,0x4003004040018cde,0x4001004840018cde,0x40010040c0018cde,0x4001004140018cde,0x4001104040018cde,0x1100c040018cde,0x11014040018cde,0x11084040018cde,0x11104040018cde,0x1100404001ccde,0x11004042018cde,0x4011004040018cde,0x8011004040018cde,0x4010004041018cde,0x4010004840018cde,0x4010004040018ede],[0x40100040c0018cde,0x4010104040018cde,0x4030004040018cde,0x1000c040018cfe,0x10014040018cfe,0x10084040018cfe,0x10104040018cfe,0x10004040018efe,0x10004041018cfe,0x1000404001ccfe,0x10004042018cfe,0x4010004040018cfe,0x8010004040018cfe,0x210004041018cde,0x10004840018ede,0x1000404001aede,0x100040c0018ede,0x10004040118ede,0x10004240018ede,0x10104040018ede,0x8010004040018ede,0x2000c040018cfe,0xc040018efe,0xc0c0018cfe,0xc04001ccfe,0xc140018cfe,0x20014040018cfe,0x14040018efe,0x1404001acfe,0x1404001ccfe,0x14140018cfe,0x14040118cfe],[0x14240018cfe,0x20084040018cfe,0x84040018efe,0x84041018cfe,0x8404001ccfe,0x84042018cfe,0x84840018cfe,0x20104040018cfe,0x104040018efe,0x1040c0018cfe,0x10404001ccfe,0x104140018cfe,0x404001aefe,0x4040118efe,0x404001cefe,0x404009ccfe,0x2000404001aede,0x404001eede,0x404009aede,0x414001aede,0x444001aede,0x10404001aede,0x4240118ede,0x4840118ede,0x104040118ede,0x2008040018dfe,0x200804001adde,0x2008040019dde,0x2008040118dde,0x2008044018dde,0x6008040018dde,0x2028040018dde],[0x12008040018dde,0x4002008040018dde,0x2088040018dde,0x42008040018dde,0x200804001ecde,0x200804005ccde,0x200804011ccde,0x600804001ccde,0x200804801ccde,0xa00804001ccde,0x204804001ccde,0x1200804001ccde,0x400200804001ccde,0x208804001ccde,0x4200804001ccde,0x4002008040118cde,0x12008040118cde,0x42008040118cde,0x2002008044018cde,0xa008044018cde,0x20002008044018cde,0x42008044018cde,0x6018040018cde,0x6048040018cde,0x4006008040018cde,0x6088040018cde,0x4012008040018cde,0x4042008040018cde,0x12018040018cde,0x12088040018cde,0x10012008040018cde,0x4010008040018cfe],[0x4010008040018ede,0x401000804001ccde,0x4010018040018cde,0x24010008040018cde,0x4050008040018cde,0x10088040018cfe,0x10008040018dfe,0x1000804001ccfe,0x10018040018cfe,0x10010008040018cfe,0x10008840018dde,0x10008040018fde,0x1000804001adde,0x1000804001cdde,0x10008140018dde,0x10008040118dde,0x10008240018dde,0x8010008040018dde,0x1000804009ccde,0x1004804001ccde,0x1001000804001ccde,0x1008804001ccde,0x1010804001ccde,0x4000c040018cfe,0x40018040018cfe,0x40088040018cfe,0x40008040018dfe,0x4000804001ccfe,0x20008040018dfe,0x8040018ffe,0x804001adfe,0x804001cdfe],[0x8140018dfe,0x8040118dfe,0x8240018dfe,0x804009ccfe,0x1804001ccfe,0x4804001ccfe,0x18040018dfe,0x18040019cfe,0x18040818cfe,0x1c040018cfe,0x38040018cfe,0x2000804001adde,0x804001edde,0x804009adde,0x814001adde,0x844001adde,0x10804001adde,0x1008040019dde,0x8008040019dde,0x10008040019dde,0x20008040019dde,0x8040019fde,0x8040059dde,0x80c0019dde,0x804001ddde,0x8040099dde,0x8140019dde,0x8440019dde,0x804011cdde,0x8240118dde,0x8040118fde,0x8140118dde],[0x8840118dde,0x10028040018dde,0x20028040018dde,0x28040018fde,0x280c0018dde,0x28040098dde,0x28140018dde,0x28440018dde,0x10088040018dde,0x20088040018dde,0x88040018fde,0x880c0018dde,0x8804001cdde,0x88140018dde,0x88040118dde,0x88044018dde,0x88240018dde,0x88840018dde,0x804019ccde,0x2804009ccde,0x8804009ccde,0x10880041018cde,0x11080040818cde,0x11080041018cde,0x11080042018cde,0x4011080040018cde,0x11088040018cde,0x50080040818cde,0x50080041018cde,0x4050080040018cde,0x50080040018cfe,0x250080040018cde],[0x50080040018ede,0x30080040018cfe,0x10080040018efe,0x100800c0018cfe,0x1008004001ccfe,0x10080140018cfe,0x8010080040018cfe,0x10010080040018cfe,0x1008004001aede,0x10080040118ede,0x10010080040018ede,0x10010084040018cde,0x10010088040018cde,0x30010080040018cde,0x10080040018dfe,0x20080040018dfe,0x80040018ffe,0x8004001adfe,0x800c0018dfe,0x80040118dfe,0x80044018dfe,0x80240018dfe,0x80840018dfe,0x8084001ccfe,0x8004001cefe,0x8004005ccfe,0x800c001ccfe,0x8004009ccfe,0x8014001ccfe,0x8044001ccfe,0x2008004001ccfe,0x2000008004001ccfe],[0x20002080040018cfe,0x20020080040018cfe,0x20000080040018efe,0x200000800c0018cfe,0x20000080140018cfe,0xa0040818ede,0x98040818cde,0x20000088040818cde,0x80041818ede,0x80043018ede,0x80045018ede,0x10080041018ede,0x8004101cede,0x90041018ede,0x8004001eede,0x8004009aede,0x2000008004001aede,0x20000080040118ede,0x20080040118ede,0x80840118ede,0x20000080240018ede,0x20000080840018ede,0x88041818cde,0x88043018cde,0x94041018cde,0xb0041018cde,0x20100040018dfe,0x100040018ffe,0x10004001adfe,0x1000c0018dfe,0x100040118dfe,0x100240018dfe],[0x4001affe,0xc0018ffe,0x40118ffe,0x240018ffe,0x4005adfe,0xc001adfe,0x4009adfe,0x14001adfe,0x44001adfe,0xc0118dfe,0x4011adfe,0x240118dfe,0x24001adfe,0x2000004009ccfe,0x4009ecfe,0xc009ccfe,0x4019ccfe,0x24009ccfe,0x4009cefe,0x4001defe,0x4001eefe,0x4005eede,0x4009afde,0x4019aede,0x10884800018cde,0x11084800018cde,0x30084800018cde,0x10084800018cfe,0x10084800018ede,0x8010084800018cde,0x30180800018cde,0x10180800018cfe],[0x10180840018cde,0x8010180800018cde,0x10080800018dfe,0x210080800018cfe,0x1008080001ccfe,0x810080800018cfe,0x8010080800018cfe,0x20080840018cfe,0x20080900018cfe,0x20080800018dfe,0x2008080001ccfe,0x20090800018cfe,0x10020080800018cfe,0x60080800018cfe,0x80800018ffe,0x8080001adfe,0x80880018dfe,0x80800118dfe,0x80a00018dfe,0x180800018dfe,0x80842018cfe,0x18080001ccfe,0x2000008080001ccfe,0x80900818cfe,0x80902018cfe,0x80904018cfe,0x90900018cfe,0xa0900018cfe,0x180800818cfe,0x180802018cfe,0x20000180800018cfe,0x20084800818cde],[0x84880818cde,0x20088800818cde,0x88800818cfe,0x88880818cde,0x88900818cde,0x180840818cde,0x180880818cde,0x880800818cfe,0x8080081ccfe,0x200880800818cde,0x880800818ede,0x400880800818cde,0x1080800818ede,0x4080800818ede,0x80800818efe,0x8080081aede,0x80800918ede,0x801080800818cde,0x20080840818cde,0x20080880818cde,0x8020080800818cde,0x42004800018cfe,0x40010802018cfe,0x40010804018cfe,0x4040010800018cfe,0x40010800018dfe,0x40010800019cfe,0x10040000800018dfe,0x40000800018ffe,0x4000080001adfe,0x40000800118dfe,0x804018ffe],[0x80401adfe,0x804058dfe,0x884018dfe,0xc04018dfe,0x1000800019dfe,0x8000800019dfe,0x10000800019dfe,0x40000800019dfe,0x800019ffe,0x800059dfe,0x801019dfe,0x808019dfe,0x801118dfe,0x800118ffe,0x80011adfe,0xc0081ccfe,0x900818dfe,0x900819cfe,0xb00818cfe,0x806018dfe,0x902818cfe,0x906018cfe,0xa0201ccfe,0xa42018cfe,0xe02018cfe,0x40004880818cde,0x40010880818cde,0x10040000880818cde,0x40000880818cfe,0x980818cfe,0x2008000019dfe,0x8008000019dfe],[0x8040000019dfe,0x1bffe,0x59ffe,0x119ffe,0x13cdfe]]
private def nodeMask (i : ℕ) : ℕ := (nodeMaskChunks.getD (i / 32) []).getD (i % 32) 0
private def checkIntItem (id rec : ℕ) : Bool :=
  let oj := rec % 64; let rest := rec / 64; let m := obsM oj; let step := fallFact 12 m
  let gp := rest % step; let tp := rest / step; let om := obsMask oj; let gL := decodeInj 12 m gp
  checkBlueEmbedL 12 m om (nodeMask id) gL &&
  (checkTransU 12 m 837 0x7233f00000 (nodeMask id) nodeMask id om gL m tp).isSome

private def checkS1Item (id rec : ℕ) : Bool :=
  checkSlack1 12 16 (nodeMask id) (rec % 64) (rec / 64) obsM obsMask
private def iC0 : List ℕ := [0x4ab05a6b00a84b979457c6dceeebeb106dec51b4a12c54d905d6d9f4bc85ee9cace02eb2be10237b18f8eac704fe97b6d9d626a05191cbc9ee2d75ce395355b1c14705c5b5e9851ae36259b16eb21969288eea1c47bbc8a46115cab242bf0c41c16d4cecd6131aa6e1515acc93b13f071dd68ab97cf05a5cab87933976dbaf80c6cacbca09200,0x4ab05a6b3f7109771272d7a5af4c40dc7f7e3abb452fb4f7b8e8718e08dd48228eb9d7fec1f304368e51531e9411c2013cc8a5fc363a9e4d3ed3cb1664d83cd16a0af5a458c3c98c48b90beba5e100878f948a7b441bce58e5e8bcfb13c407577ce0beed2e53fdc8df23bdc71292bf871dc023fde7905a2c98b9b6e76cbaaaf0a7e05ec576200,0x12ac169abe33cd2d67e0cd43e9606c51620bd1ef6600b5c8f65815a2007ec5d31f070d488c2f09ae8187f327531b7d83da5708ff77ac3eb70bc43e882dfa4c576a5429df1cb475124bb4b7597a0f688a3b60c2f2ca473dcd5d0f3a82f57393e7ccb30d9bfd4ecbf4a93a3a3481bd210022c30458dfa7328ff5b6e0bd9428fb5569b90894aa7240,0x12ac169ac11048167664318e44a2acb720254984ad1599ec3ed23e7481be11fb44b1aded141e231bc4944a0e8b932955af16ed0b0c322fdc3f4a25f8fbeb61497ed8b7dd20ec303ac2917708294b60354adfc21fba525b6efa585cd61c404a5247b6186746962275c7a39d8f7fedeee4f3caaac4ac58c22b1d77422c6c0471e45dda4d6cefb240,0xa450c6ebdbddbc39463c52717faca4655f8295b33d8c94b27ebb7ab76fd3457538398d6eb8c2bd673fdfa403011ad80c9639692aebf897b6704d948a9fa3e46bf073961dad399a0404c5c109baca316cfd8c0ee897eff6500611463dedff2196c7815422327e798bd051862d9609e0dafa80f7a0796becac74d7adf8d7bc2dc6a46f9bc05d740,0x39e24612db72720822d11e8cf01c90f9024610b31c29a654228acbf6e89c5916fcdf9e1ef0170b58142debae9ad01fa0615db5453573298bf8ed1bbd9e39b4273475f085ed1ed16416c86dd7eaba2dbae7ba3814cff6314a2944f79c207b96cc5c2acd5494c8ea27cf1360ea1d8a6715c20ad2b4a3f017879454a4e446d81f20ecca11a3202a80,0x12ac169acaf493727d39bcdbfcd6dd850bd0c39f095ddbb58ca5757cce1ea26f8995aa11a63b3cbd17f63b8b0d6b686ff543ceddf02edb4989d404b91fdcc685675e435836364aabd51260c02770e5573bc9758b6adf36dba437770e62707fdfcbf0981c33e9d29ee58f78caffdbf862bb5bbf0555e678b4f6ba22fc6f6ca8d0c98b6a7198e240,0x12ac169accd5ebd4606b81caeeb2031f908ceadaea8cac0e285e1311127213422c8b6ff33bc4aa6d6416ad4ce0bc9c866458b3c9de0ddf514120e0d4a6e5ebda49701f3cd43c881764f645d59143e476ab9e325b36a325df8a48174b9769f08e380cea7760f8c6dd9bd08dd8121f32e7b6ce38e20f05d15392268ba043eb38f0c5a4af49de2240,0x380443d039a0437c17cf73148c64ed01c8f35ba966e5d3d8c5e97caec18769133b1f0ef91384889eb6af0813e4e99bc21dd0cf2cd91514d49d0e5355053a7f1fc9b3fec7c285904e458f8967f0fc85f0b6a4dc22687efa347d4710727d02699944f6cb219cb2bcb3361e6f977042a9677da043d5233477ab87a4171967f48909bab1704a767280,0x380443d03d8cd21464d0bdf52ca9eaecfaf8461b00fb8d16a7fbc03f310c56bb2deeea27160f0280013062fe9b5b250d75352986f2c6c7992b79f8f36ce51ec485ea8f2fdc685dc84fd7ab886ed9ef43076c8519216def2a221b71eb7de608f428a36cdd57e2957464008941d7247086a58a2ddc1eee033d6659a50eeba7f9f0fcfd2996991280,0x380443d0414f80320a35c52beeb1ccac50d17604134f149077f7eb782cd26426152e794109fd4119a312f0380d1d6cc6460d45e4691061a10633f1f9cb1eb5f7f729098c20b316143d6bddaf82ef4cb634d1ba66bcb82af9f3a0c63294dece77a3810716bbf2bf7686329dcbb9559b5728560e1cec8208fbc10ac551d0b4debac33cd7e2bbb280,0x2be1351ee6be29155a0ecbdff81337d0e22fa30c123051c1cc12036336823c06eeb42499f5e2db75821e3644d80c26b354b2eee8ff075f84c0a04729eb70b2e202637171eb111318b03e89ed61d3bfca5a35c4d2d49e70038cf799e98caa315f937094e589d9ac114c7a9ff4799f6e81aaf27851a1268887925e813f2e4c59c06c0984345b8780,0x2be1351ee8b46f0d5697942b2e468075b5dae35019794912d7422dfb75c57d693b75e49bbdabce5d06a353c3be62d83d12df9f026366d66368923949a3f30a56f1d7996be6ff2bed746971086a30284ed3af2dee6a5136abd5514a7412304000517584a71b3730101953b31aad216318bc9cefc550a8efaed6a8288a619cac5937a984807e0680,0x380443d04aea8b9f8cc6f55d1b28a715d44765d43d181236de2e41faab421aa578cf3f3138c62a1ad136bf1e3d7d3f655523b2a3c369334df75cb380a891d2ea74210b5cfaaaa95dbc46d92f8789552e413c2615489d645118d40aa02df8ff6a04ac684ba9f8ebd5ea8ab30b83eb253f768fe7d370a8cfd5b02341811466b685004055c3d0b280,0x380443d04e104675e2e9b554e2febbc4f61f5e388d257a3a85e043b15c7d03231e44f568186c7edd07e09440f7acd813e85049ea280cc192e0b36f16f9bb8ac8127c2d483d8d9e33e741a77adf974587ed598cf8d6b1661afc827f4d07042f746918e62242546b8fb2ab263b8c191a317ea7c95a2564a1c6bf3271de1897e6868a335815708780,0x12ac169aea44056e2d846f3be4eedda44e666b985629379a24d6e0eedaffe56a376843f23f56833243336779a6f0c63131bcae0c5f1a20e3e8bf4cb9ad8408b684a29ab14b58b3642051d5e367a5477df8fe5994734e0835d7a846db5f041b09a7cef5bd2d539f5a6d73402eac6cd33af633df45c7cf39321bdf577ee086740a911ec00f658240,0xfdf1336e4f4d839c0672dcfca5c0b62639feb1da4823c3e342796dc2e85aba6ce203b4997a16c63a6243f45dae62be19d1aa5e1120edf42f517907184784f22639cdeb25cafff4108bf9c436a7fc4f4b5ba884f6c42d36b65221d01c790118ea75db72eed7fe86ea135939b4c58c49f4bb6fc654ed99ead0be863f34e40d49b0f33074664dc80,0xfdf1336e6eb1e31bceff61b008f5407374b2b6cb8924e3528bde6c44bbdfbc3a3d65b6d531b8d2566a8df484d26b5b2cd0d607908e292818e71bba892b464e8ec8f04b6c524ecdd79e77e23cd1047bb638eb66406892db98a9a7d6a3c4d7c2ac003b9faf520ff583c647521bc4c1f87cd5b33d9051e629500430cf99b4a56c03e465b92875b80,0x3bc04855b5acfcb5daf8e23302ebef19234ab2c7522a7fed59ea422ef0f7e1b26285c087ed44c6be2799cf007360f9020b6adbbbfae4202b83584ba716fdef6fc26b06eacbdaa34a640721a1653fb0f4f8baa074c3212c0fb3bb63bc9ff7fca036fd8b4a60b059b86304adfb16672b074753e1f57105fdaf5c47d110ef622bdeb922906f7fe000,0x3ad1473460da7cdefa641646a7dd6e99e274613523ab03eb41d1134126c10edd86c3944567a1e4b0d259628ed52812081ab3a68fb4676ea5f38f039c2684adc9b7d18ffe20f1c653d7947ee2637ac0c84d2ef7f9a4607ac9e3e4e3648779d74f04b03c6ea3c9147d92c6d80029fd4b30e55c39fd6852b137b57c3e28d8ca61da90ca99384a79c0,0x380443d4451300eee204c119640ad49a964db3aa0ce97ba782dfa284ecdce5f99219a224cd563483741c3fc6030fffcff863294657ba6e8ecfcadef3bf458ea0a2cb0ca0039a84448306e450aa58fd24a18fbc5e522f694068deaa9b37d5db4fa469a278dd41952e40c35fc893fb628fee3ce31d9c179041ebfad34292af89f5e102932c5bfc00,0x380443d065c56940f5b4e760030fe882ad6c524a4b4419349c86d389393961455a22a31b517e57cb6a80500818ee493e270ae55fd14f263ca2bf58c9ae57a8e0e3d05846508c7089a3844d1035e3e7c62d809a98c81aaed8b79f4119c4eef783306068bd51329314fc1a58ef8019fabb86d60b1cfdbffc4fcf4456949a7417b4cb4e9babb8e280,0x380443d069b1f538c44ca476d30bf72b97ad86856de24b16e1e19416d0548c7f66aedcf4d43869523b646a62b877764cfc19ba199bb38caf3ec85f1666ab8ab7e47844c53d6bea791d971ec4932cfbaddaf1851010b73a02c3ef30dff1ff27972b00d436a453f17d7bb9e0c48419ebd2052fc8e8a0c1b2c5db96cb9120cee12d159254f7db8280,0x380443d06c7982fae9d95806050d686dbe43f233a0084026d7f92a37ecb73a954e7cf6ab3f0d6d7191c128b42d1ceeeef351c2f8deb5ce780c25620409690c84a660174c948a3084af2afd1df82159e58dab3038e042a6b2326cbe5f61c6d54f862c23d188ea62118b3751cdbc9f28dea9f3497fb1688b37b2ab04cd03346d65d3da0343fe2280,0x2be1351f11e82c650dd00256a07b75fb1041aa73467c8159eab22de480414020afb6047c5c27b802751a96057b75c6249bb700f921654382d461059e4f9ded0d6d2e15846804a7ec97d0b993182326563e8de4f8ef84d10ab8cffd64c740a68efa144d0322f9468be420a37940a5ac1b9d7f2e9723f8ee06a2c4b463a279f301ff06af96579780,0x380443d0722802ed464fd293832ea2706c67904167735ef18e117178da6c3dc8932356eb6557abf7f89d3c7d2a04771071f2de75bca7d73bea28858a6351466c24cc29b1140e7f1286e31ae4258d8f393776caa499eb5a89039040de74170771bac0e3ae41f3f6fec660e7ead59dd3fe87e1f6781b90b4506f3aa04760cf7fb79b4f2ad8f08280,0x380443d074529ad99f572a03c649aedfda30a6771e4d815bd98f54d942e27e952df3257041780d5e512a32a9c6da2f6e96fd6861237c268e9ab9f800215bc49cc34484b183a1c8fbb75589e43d6d7b0d228726acc043550dd1a21caf469b19429c103779b24b8364ebd0ed1ef7ad5bbb056b245a3c597ea2501c8a0ff07942ca2d3a2d2b49f780,0x12ac169b0fa02458c743b06ad1e06ed16a782f8389c3bfa429cdf9f2ffacd83ba82a90849d196084f6cccc176ab5d944f783ca23dfaa73f25aee4a29cba2354e8af6017195461f4602d1652c94c8b104aaca0ace53fb06b4c52c72b6cbd692b5ef1fb7a60585b88f40e8c3b083442a94d7e8af0151430994bb671081cbd629524c80ad46d7da40,0x531764973b3e1429aa93d28dd68bdfbac607a3655cd2c4982035ce039121df3b6b5ba96c5a73babbdfc1bb8b98d6d2acf74cf8b8bf5e63c53413c238e5fb472224a610354dcbcfcd317c47f33601cbdc804f3fce3344a0b012e7d75c27f723d974897c394666a262d2b883a6bfe8da7ef3c5da7f97ae4076950667e8610ec6988fe6b2d768a0c0,0x1a241fa5c9b9c22e8709ecbf9762b3a27cd6a8a184ee3fc12598dcf2eed0d43a580039c0836db5a95ece66353a2b4315e2fea9cbf56fe20d32882964bc9156ed263ee5d7c0fca643ed55a031db67f20ba1dbabdb21091e7853c57c9dd9598c45bc3dc28007df0c83a206c8be040c597fcdf0b6a68bfd395b457659d8e3814c1a76f155a6de21c0,0x1ecf254c7cab387745fed9fb4bd6f17e6943960569c728d2d93f94a3039142a719d7993fef8d528e2e61915b0706d8a5bc4a576d91f62182583b749a8e930e2970cf032d734f0188e413d5d4a225732d8105cd267bce1cb1fdeea0766c671a77598a253743bceaa47772f769728fa6fc32ce19a06c2d1c429fb62ec8e47f1a13efb914a1471a40,0x3804580c2d6558a8239a542f7d2020eaf3ced9b43aeffedf40c2184eabb9565c36057995e52640e250fb397604726c76568a1bc6c8a669d22148106f04a69a8e5562493415820ae5a773223c9f015aa72cf49676441b0d88d928cc5858f6283a7ec252e7630c15b6d9c9562ab8d36c0ebc64365b7f2f6e855e3effceba7d51436358c3c86475c0,0x531764974edccfd987eba57df48cb62b3acafdb454c3a462824cd1f9895e552ec05e5ab8621cd765cc294e9f112277b15b718ab79671e30d8651f489da50b0fa075ebfbea4d399e61071a8d8222ed5b5292005beb7cc6a7a134fe28cb3fc1d301cc042011f54416f568d278cfe2084dcbe097882be34b039d8cd58aae43352842bc571163fc100,0x1a241fa5de53a382b693ab2b41f8b079f12adb08c88bec83cbd49dea4d2f64b5a7ab4e858c671a793f72b8b11a279dedfac7841bd1a866cd395fdc70befee7a6744612cc37fcc61dc7c2ceba17d69ebab9dc55ac07e10e36da8e52191587b7ace8d4ca31e8f6b536cc1cfb058058216435c1b2e04f81e6951d7456e51b11d0aad7f8237754c1c0,0x380443d09cb5105f57fd0459c7f6e4a9935b783e8c3291647488f28f9c0006756794162bf5aec4a234329b340252985be0707cb961d7422f9735ee779a655e9d928ea2f657eb990a6f2da367024d36976f1098f35d8247902b0fc22e657c17c1b41c8ec581fa55b461b85c1d594d5f8e7aecf1552baabfe706eadc89cdd5cacaa11123d548c780,0x1b1320c7402397f201e85d6de0d00ebef91f748b054a7b7d0ff39707bfdb0f9766d8d5b879e1e7bbe0ea9e8bc22ced3e3880d360350848c67a4cbaa6b807042ae6417bcbad1388d2910d959beea5f4d5951619cc7dfc8c567a28d899fb20541f10b703bc680062aaa1dc5b4822e1ef4e8f0d360a8e07782b30088376d2e6def7b4512b4147f5c0,0x3804f9e9ce6a19688b7382c8f1fe0e948c730196690b5a5ff69d84f9d1f5b258db2a1155ef3b30e47c062b1f0ec05868e7b62d60cff32f68e40b42819b0588b99c3ff637ed1ba76e26272031c32823fcf403b940fe674b7b5c949897697c2dae2b3f2f95a5438287b4b520baedb67952b7b1f3772c293fa4b0c711579ec87d54f550db83e89500,0x8f8daa93130a719433a3d91acc07db64b1f11943b6aa61c9ee00dd12d3d778e31de50b770401864ab6dbc01e12a9b58c68148b49bff8a78942ca73cdd63c2d3d8dd3e61e83e9df9f1d311c746a11992e8a8ddff2b60a43a1a9539af26ac2cca6b1b80fda7e256fe90763dbd39ecfc0beb8841650f3335d405eb9db43a083de36f51280,0x3e8d4bba02b0290abec5c6e7f3c25faaf2bf72d34f9ce56b2e4330f3f59010b04e5500485424cd79cf2bef192be54ad5cc6ca691dead54245e8d74a307cbd328b5d129fce0f406d2669cd51585810bfc36ddc1664e81ba9c547c6da416a7a3a4a4a94553db3d7eb87d0b557a44307621587d45c925f61f5764530be6770dc08a7f7cfe0e9376c0,0x2be1351f4bc93d00b8397365a9fc42114a4b014f794ae388759ca28e58e14cfd50ea77730257276590b0e8aa86ecfb39a2b76f7e013cfd471d9f757e92919ff354f66a47878e453464df578d0ec5deb57f0520f827f93e06cc6feb885652ea9eaa9443ff0558abcc5f3d2d2cc1a79b7774d719234ffb5d8db40e1d5f4b810275edea9a64547280,0x3e8d4bba03ab4c06bd0a2b0d8edc26c8bcd69d9bcf8e056576d94b67e995669eac5d7ad606f2faf260868307d01b581eafa7630b4f21abd851750685ad45ec017313ddce6d85af78c400b48e5c969aea9441ec820bcf4d3c1a3bfec0e40b0d73bd61fc15822ccd26a4fcdf71101395c6b9a0f1f5184a9c8a127a83a681162ab527c33ce7d9b5c0,0x2be1351f4cd3064b6992a37640ed9e4737b588eb1473ccf9be8d52494509d08e78454b766b2811889659f5ba5f53ad201039cdeb0b6cc6ba5513f7a5cdddd8473e1700f170c1972b6499beb245bc2dc7d79128fdebafd0ec86e3d39740efad55cb30dbaaf600c75097ea2689f58ca98d97b0c75613d72bbac35e6a49bf8239854c3656f5f3f280,0x12ac169b515a4c4c530f8c313cfde05d61b0bd3b1f7ed9c1972c61f3a60c9434603d23df81f56a532a635cac71df3b638666ebbce768f70328e176bd82d95f35f77f5b1b2cc89dc2d7119528acc83304875dea9ceb5b5d78925bc6742aab1323dea0f66a58a8df7177174c6fcbd3a0af892084bf1f08359bf3710994c3c7f718697e292c40da40,0x255855ad4f2e0add0c01ac62d83ac681f0c26e6a19e730cf8866a37426659b7a2fb61643b826dce1eee3402a69d39f8dbc85aba6aa970d0cb7ef99819cc0d56ceb61db9eae7e59ffda800565ef2bcf2c5c1e55508ef60ce4e48b06a0e3bda8353665e08a778746d0d1fda65eefc2811e471bae7b29deeeb2a5ea33bfd28fe1d36b3e3e8e57d500,0x2be1351f588a0344910c2cea3fb1ad28d6fc3472047f23ee45565e3b6dc7b1d0ee99487ffcbbcf2622aa640d8779075d65351694ec92b8d2c5a21b63a8e52d257e04d74d196f0d0aeb3fd9258cb32d4ba0da9417ed653bfbd684cedf44209fa32fdbd90f3a768d476eecc92005e3675747589544a076720cb0e251481b691ed0878df4e3956780,0x2be1351f598526408f50910fdacb517b40d1d4998e872ce9bfa1862f7c58487fc3ec3238014d1c6ca6a024adb2ee277bee6a43ee01bf592236b3215e376769070d9d6eec775c79f47611f08f69c5bcc1e66b66c0eeeb3bb3285a3f89917ea81da12cb18a81d767102b1e18d7426e7f0c71b4b173a8b85f8805cd6c63bdcf2a06a79c8d7bdaa780,0xe02853ee93ae091187a249df73963f01a59a370107ad55db22cdcfc0776b280e0b068e4acbaba8774d052a55f28aed4dfc4c5a591a70b2de65d840b486eb820abec15bb0010b3b914b27f0200bebe72f157650ab01255958dba2d66e001c672afff213896e15a57d27db1ea38c4985fc3fc5587f22d5cda7e56ee5a6ddbc8538f296f4f49f340,0x12ac169b5e1b132a61021fdb58ed20cd66766334d3fc1b43b1f1f81816fc94853db954e1fbd85aced450f2a92ba24ba06fb3190cf7476cf4f4a99c1945b211af1da1283cf467e4c27eeca81e8495367de9ffbc17f82b326ebb00cfecc801769274b698036909b437c5ff80d11f5f1bc3181fbba51ca411a9f1da7a8426dbd74567a1fb5d62a240]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem iOk0 : checkListFrom checkIntItem 0 iC0 = true := by decide +kernel
private def iC1 : List ℕ := [0x3caf497775e8db93e436a2508757099267a858e9f25f8dcd7aab614eb0b5e6c6900e6a58c3c067e81e78aebc26f82a62ca5a9a1697dcd40ba136db96f9e368992195bc2ecb0b523a1c73f1be84c7566cc179a84ce901fd3acf332787739674279e042abf7135752dc1a073fec07773b09acfc5305f4c480957c9ca8c16d4616b064cbd9c239780,0xb86db196cb00fbc6ed51334927d459257a0092271d331aa213eb29d1efa04a90128d2fe464178a2f0ba4449b826f738ef785d971dd3d5909b2d6e398a66d710491e6355439ebbe841d8853a1315f8dc8af504f9090612fcf7513dc125dc2772eaf4005e5903b055afd8a74416b941080f5e364700b7799cbcbc4b4bf3d815a0a9a4240,0x12ac169b6fae9b3b1d7651e84ea4fa3c8d815a99e9d0f6b15b72388380fc7ab862ad14d786bebd955ef132f6e65c8dddec7374a5790cab059bdb98f0dbd6c1200894d683ab6dca1a902e2d318dc56511196b8a4cd7559b06974f9ef69a1032a36895273b3662af6f6264117b0588fcb9fc63733bf8334d82e71e7ddfbe94cd0b29b40c80669740,0x26472e576b18e206b230eb4f9ab97a0537c10897867aaceac05114f744b1159fd8da570a87e2fde7ce5457a5d5fa52d6b047753321161af5517c59e8364563aab867f55331efe694fd7d67d0f72106ce95799efcd666657dda152230b9895f7cb43b58881ce908dd28c688a8bae15e8cd13b891ad8698006f27c5d2bb1d925c209e4ee614cb5c0,0xfdf13376c8a060550cdcec263ed93ae1ab9a397b9684c7f077a5eaa02d846b7d468ced697d3ecf3a8b4ffeb506fb8f106d5ce1d3d87c5a014f4876676970b7a9e5838f478471782a03164bacd99d646f5c76bcde709f168e02c35e4a85471fe17d90b521a3aa0955f9e7d06e39de6229de220536cd7976b070e14d149e97af5ea04d70bacf780,0x26472e576d0f27feaeb9b39ad0ecbdbc1cdac617aecb12c4ca500490dc102cd211fa6de500c1913aaa1f4ce753b597e46fdf6785a791bc824286c85a497cced8f6f787460798191518681a41b25c0302d87d9a4094d6c5723689561dd3dba9053ca5b1f0a2f681ee6ca602badbcd65d749102a769385cc0ab3076fedb98fa02256a068e24db4c0,0xfdf13376d8529014f1465dc416a228d496f9e5eb7a9e002f3347caca7f554ba6183f05cf098f0121cfc9490c69c4add6a09d1a1a72bda56cae700a020946e79c941a2cd065a6a18340a176fb1e0ec39335e59977d83c34392cb2a0094b90bbb10719c8260cf6c658275c1472aa21eb0b57086911c9dfc29f558ff5b2ca2f41ad51a7d3753d780,0x3d9e4a98c894f3149fe9160419b7736df0ac85262fdba1710fd9d1ac64baf15971f74e5798686f91612d036e85c606771576056f0674270d2920e5aede8cb6efa4b88d96d4db57c6951a0dc8936a321413adb73590748f3837a46b59fa905fbe42f7aa235d27df47b6295abf4f1bd3bcf2790679c052f6ff206c6f6b33ea1ed7f2513cf46b6280,0x380443d0e4ef002a7c694d88bc12aae9d1845aba83d4fd9c7e04911008b7b330e99ab526fd1531d0023e16f6da499d12c4f7213a188429d2892fc30d7dc4e618686ec2c5074451a27e97a5dcbcf76a73a8b7ba9f5efecb5c9f3ec3fee2d81c9b69a26ec0e73f7687e901bdc0eefda82982970b31f8f952d30b24df0d3e411fbdac60c270771280,0x380443d0e5ea23267aadb1ae572c4f3c3b59fae20ddd0697f84fb9041753db3f5476037463192b09fdd53501867b3752437de5185b41dcd25c29a547a370fd4d0899c1d3e1e99ed91ceddb601f9a4c3ab09e6e6cfb41074bd8159137901685d8ad4c0abeb09671966dc4ad8595cffe1a2961896aea3fd4c70559e749f378a3f85212c3b04f5280,0xa450c6f6f4d97ee5abe93bdc11bf8f452de0771f8dbdcba936e08193e70321b6b146fa7a547afe2aef3bae5febacba36f07d49a921607accf5066bad7ef73d14a939651e5536cb987b476ffd8833338c88e06e2008ee435abfcb7b6d0b89c0651ff1a5d02cc648cb7cc2f48d5d2698439cd257df4e3612b378142ea7f65399f2d5fc7c6885a40,0xe0155bf9f6092325d8b04321393a60b2685857d522173cf6c1153d3e11aad14f05fe7f12a663cd7b1efbed68fabf52bb0a1d7534ca07e2ee8ddd323354399e2bd5d8ec014eea95a01eba4c35c496790ba75e03d74921a5392ecfbd007937644a7ad1cdd09b36b6c068424296483bb7aceeeba04f8b3a0e0f84399a2b37b42531ac09708116040,0xfdf1337772034e4be3577b31048af59fcf62220fb2f769c61e5d7e8af68fc653f8f0078a80c86dbf70fd4ac68ed64d7d9d80ff87592a7998aa0ca4515bed1488d7f6b81f7e17edbe3954b20786c351c0c6265ca2675daeb10fd28ae3123a921d53c8fed424c8629ea259bf875adbef1fe4cdeaeefc1ecaa31d8685e501eab47a060c71a9fdc80,0xef012229b53f3382242d27e0633f271f80a840e529d0591bb9a3be29292bf9fc8d136b94a091091d3a555f032af6299e0a3a8955302d6802ee1fd0d5c3addb95c0a7108687b2d10c35ccb5a042785f21049674d42af93a4c5957e7bad4178eed4c1feb61c786995e73cbe55dce4200d1bffb131e86bf7da868ae0df5b094cea0ff7743357a40,0x1ecf254ce5a2d7ca8ca880497508b3aca1b955a5ddfa6ad92e58503e5ba929235ca851386dd89ae98b59dd2b092c46b1253a3377ee330582114ac6ae55ca70aedc2d1ab34d52da38505dd34082948b492520b6cdc87c2f416db894f06976667e9f2e98b54752db59dc41040ab10a8abb835310a52c2f3fa9e171359f6351effe149f26bfe29a40,0xef0122347fc0076f147ac58a7d4eb1abae89f3d38233275cf45b3ac9dee49893f970bef6cc4686ecb89fd4694c96e40d5421b52bb03b00115f83fa5ca01c8f2cd3d7738b587f578b0c2931716220cb7b97aba92bda35c9b167163ec2f0f004176d88c5c325d83275c51697e7e5abebd075f7688900f4f968aea51ab3ad2a3705c52c88b25a40,0x1ecf2550dcf94897825d9349fa09d9cb02fd57b0064c9967cfe55d8cc1b4c6c442e7b5d9e5b6b9a40414d8325f61bd222cbc6818568335e1e03dfa6426a0aeeca08bfdefc487ae08da49b734aaf2dc424792a65fd2e0aa3d1f2c85c13b134dc8db729ecf1e8b60e04b924ebd3b21f4a682090cfa96a97525a1b72cac214e85667964dc055f7a40,0xef01223f4a40db5c04c86334975e3c37dc6ba6c1da95f59e2f12b76a949d372b65ce1258f7fc04bc36ea49cf6e379e7c9e08e1023048981fd0e823e37c8b42c3e707d690294bde09e285ad4281c937d62ac0dd838972591674d495cb0dc879418ef1a0248429cb8d16614a71fd15d6cf2bf3bdf37b2a7528f49c2771a9bf9f6a8ae1ce2f3a40,0xf224e5f854428782922e9b8fec03937d481b38a67868f2a9297d94cb053e525092ceecd2b15fc2c5aa22f6798edcb21e513314599056c9c3cb6d8e164165913bdf4ecda88ee881eb6a45093a9b185186325edfd34c51e7f3a5fefc0cd93a7a569795df7bb4602d8ce5395e9180bf09500123aaa161fd23b8df4b1acede2a915ca02a80,0x46f455e666b449519e69f8de41d67c3617e7b10d3dd81bd0f35887e94ec4f07da8a397bd89bc28d35c3b57c4a22b36ed6137492de9a072fbf9a6138ab4700ee18fdcba179eaead3120985e1be4ab95b8d5637b3e51c2630b08fe1b5dfdd8d2fd433301fc69ace193da4928d392474d8e663984e031759cc091344e07f51a131aca5d43bb2b7a40,0xfa907ceb455ff47facf1795c20f30357fa6847c2ec9367d2d1b7cdf37b69f0497a746041523c259c67e36ca44f83b1730fc71d723674564dc99306bec0b5871896264736a53b53d5c68ed351399c32f2e14db443fe39f7516800cba184f4d224f6cfbee636bfe740c227707c7f7505a56b9de01d22431ac59d47b03742f046a279da80,0x5d5c710682e590cf4b5832cdca0305c074e3a3b7985499c7d47f6d821f13de5a61ef5c679045489bbacc7373d9279e62ed6509e04b52dfb9e9d26bdf4b9850e843bf66248b6da427bc842a26ab7bbbb3ffe6cf7265449e2f5fdd53269644383abe016275291302479eac24269aa35f59c49278028e6c2bd4ff808a40eda2ea7034164c68631a40,0x3e8d4bba6f9a9b944b298a5e79ed8f9f1c15febbdd422a471c81a5e0f709213936229cd57fc88bc1397e52d6fda975448ed5d1b92914eec74d5f8073afb769b2b089d854f5fbb60a9499a5fb7d8f686dde57d724d44924c031daf0be6f37327633320a7d7b3fb971dd61e2d65ec026a278c4d8e3b86a1702bf2cf7925b44459fa7b5fbdae97a00,0x139b17bd0e2b603c95a8c29b7424f4e8f391df27a4d64a539b42371d33ff124fc835064b806d263b3c00b1612ae6d6b8ba482a9e85542b337a66b778831dee268e3ef0b47d681a87736bab1900c6ead38822b5330ad123cd8a5f8332dfd77a403bd797218e975c64ac20a15fea9a082928bf2f8fa182a50c7b27c9900371e2bc2048feba3dfa40,0x12ac169bbc48319796488a457381677a2ab0cb42dd6d76416dc898fbf3fb7509f94bf3b6992bbf6b310b8ac265e4c1f0c24adc799a1d9a70fa4c60b33808212950455905415729da37ce94fc918f6352b3aaad0bebdaa7d728c8d7dab56fb8447b1bbd60e446a4c854a887bbd97f8218288c75eb220034201ef5f2f54520e46f1b3c019e8bca40,0x53176497e7e621687998ac68782cd863790d0b8c2b2a9adff1b817bedd3bc1574651167aef3e75ced3736c2ca6adffa5331f057036a917ef39b8954453b4a2af172089689bc9d8a0b1f9df0dc323e89411d438eba4c43a9b3da92c589583498431c2b9db3ca78e9be67847b21624320244618e5afb7d10c14e3f98cb3e2d431edc42072f1c9040,0x1a241fa67661cee681eea0496c2cc54f89a0937e0b691dcc90aba5b0e06b4bcd253cdf7df5700d81d0f40d9f8b91df0fa5348108ff7066cde439c06ada4cbe4ed3287f94711738c103433ce27db1125fdb0366d82085ea2558d89f5199294345e33540d015650bbec384fd1e806ede083c29698a8920ddd8962946031b1dfca0c34ca9fdd871c0,0x1ecf254d295345b61503b3d5ed77ea27297c31c4bd53488947c055a31a417ce85889fc44de9abbe3a828c09269d94b09cfec4ee408f04375d7ccf676b9ee1c3cec6f22cee007010fe1681bb905769d2d990d9281cf4ca908a4a778a8d35ceb7f70c362d939fdd6dd8b32bb74c8cafe7f8369cd7bcffbec8d58ef5fabc19d969a3c1468f8fb0a40,0x380444003f0f495133de9c2e752b82539ee9d1fc367192d914267508860551366a140399759e380acddeac6463e2ae1b74354fd3f17b99f3efa5c1f8dfdfa9a32d96d33d501cafb2682418fb41d3a857321140ca45975e82b813ba225508fadcb4284402ee23c4cc6a64c4954d43917c4361d9b4dad26f95af4b4df3f0dcabc9afb41801bb5940,0x3bc0212a03b7ae9f5551b08b9805defbf7e1be1d01e2c06da2140051023097ffb09797b6b20d0348e8564eadd7254995037131aac72d31f0d2873ec59bcff79462a0c41f716a3223fdb5569d4560c12563f305481a41f90c401f05953e292cabe5d9cfa2b1046fdcc17300d2752618362fc315798d6f49ca13ca0e63e775b9b8018c56df3b080,0x1a241fa6888e1d2e979dc8e310eefd39e8855d3d733da598fad8b169cecc5ab9b11f494abca15ad104bee513684f9af076ffdb7928cbe5fb35286c351ff892d48fa4c16f0293f0e90c0856411d45121619f713f4a6869c2da6b69432115216f753e5e8436b99154992d0b06ac3f7938410d14fb97f36f3c47717732f82d7e76dd3b874e9e731c0,0x380443d1466bb4aa2c34b1c3984af05b161333a867fbe619e60b7f01d590f6026f34ae2d5784a9a321a5429d077e289257e955e0a9e1092aa28f67073b67dada017e389e8a1c70151699ed6ba2a74ef60bd0ec060900f384bf470a4ec28974a41bca552f72128495c494ede6f1be6da32901ff107f47dad88c37b71d472085e76fcc782cfcb780,0x1b1320c7e8df1940d7dba6b2160a7b0c033891eaae7030902509cf5016b56237173475a9a28cd1d53445e5267b07c7bcdfa95fa0c5266fb0a6c0fa75ec2a3cb506f6508148bcd88b2d1cad0626391941999cf8bbbffa843e5a6d9fad3f10fd62fde0b9e558cde4e2ef8f8204d72fff4e70beeae56fd3353639abd7dfff1a9c6188197cb4ab3940,0x13652e563185b65192cfcc1b5e0bc8ce6bbfeac9e94b0974e12f5d46a794857ef19d745ad268d512869aa62a57ef620648cf3509d707c280ec0e5977ff805aa1e3137ed57b4eadfd4b926e8bdadc1b852e8e7f7414d29b3d6bf27a79a5d4345b1520cd86d19d864453873c97ec7eb014592d96f1666a8d9ef45fb5190fbb92cc51fa280,0x3e8d4bbaa9756461983047e0f2c97e6537f64dbb80a49b6f800c39c4bcbab5cb27c3c373cb863e5e09621d01b57f89ff28de8439a1dace7859a87f99f89d7dc4092c685d1520a04cf7a52648264309e9a0f9103662cf87dc332e31bcc9ec60311cb3b485c52cf0422f04b5021ed73ac764039a55e169b7ac4ae249726570ff81581efa664766c0,0x2be1351ff28e77d0bd8ab6aa9be3c7c9b5e75bf4e85e9b3b782dcf8826273311cb81b6c1bc9fecca9e2379661e0ecab6cc2b1154760fbbe93810db51ee392ee1a6515a1fed9f13d406d903c275e3b15a1cd4eb3e46e0578e56f4b26d3d18039465edd72627a41b4780bb597b16dc628c3b12dafd847894f6142251cbdaf015dfc1b2ecbb4ec280,0x3e8d4bbaaa70875d9674b56800d7db063ca21330b93ad3de95fc73fd93bd96f880cc22f85acdc9daa68242f0be00f9f7ef0bf0270f4c0a11a2dae29d4b865bfbd491dcb8accf453237249be547525c96e4cda00be3893d1346d35c6dbd38d6abead4eac8700f71d8ad9040992409b871fd5af2e3805dcdfe001472437bcffef1e5723576bde5c0,0x12ac169bf23cb5bb36ece60227bc86e231bee666a01b896a5a061c8ec74270641159249fae82d24b131c757c0c91e476a815cfa9ab237d60d0c2410f8ff0ca97cb143d723c9be93fb217ca5dc33d513fc765ee5b45dbe02d5ff01a4d3ac1b1f1bca3d94bc8ef878ef51ecb06869a1fbb01cdf1ed5f601c3f861f2c6a94e51518bfa67a9f8cea40,0x25582d94c2e875fc62b83615556394e97ae4dae7ca0d0c95ecdc4c561241f25ff5db2f12042805512a4b2854de74a92d244f18ab2e35bd910b33dcf9137d02a5b649eae847bbd02299c7d57006284fe2d6ea230700e07202e07c2787197c735416b60bad50e0ae27f5635cfc84fabbd6794c7aab71a936f977eee31a01fdc38f6f39839011cc80,0x12ac169bfa15cd9b4c4c73accd79a4103be779b5d119c188a4b847c14954d74d9582c1e3a0561872929590c431b79d1d82fdd49a85e7120c7572e2ffee25cf57b1bde4aed33ea9f025c439cf94fa5fc4a95b03a9650199f91add6225bb239d1bd03e14de54c9e3e3665d2a7ac6f7cfeff4885f2c8e92005f6eb6075b4cc3d1bb660994a6105240,0x3caf497811e39616d0b0d5abdc4413d4346ad68627259af8fa5eb9046af438aeac494d2aec9f72a1a9c21c1b83979a555245b444dfe6c53144cac2e1af91093799a28be9005527f4183c74f8fb9073d32c826af2c0f2a7e6f546b35f9dea8c03bfd1a586283a29e620f1ad534148ca6ba7a1847d6c9778fb5e23f57b8631845a71720c2b07c780,0x12ac169c01d9f7e61b5a99562c6e963e64557ee8d24c74031318d82e9a6e17b486f0c52203a362e51ef2748594191f033485afe8a4f0fd756085fb2aa3b8bca7d7bc9d73813f767c7f51ce14f0f547289bb325e15f1a0a72823967d66e03d5c4a2668dd8c5a76219ff322e8c69cf1bc22555827c6fff1c7e3632dc1249afe17c2837391c964740,0xfdf1337ffb085ac4cf447619a6e1aeb096e329178bc0200b12fa022fac6f76aaaf29376083004a5e29834f57f0e29b643cebd4c0942ffc5e5866f62ee663a67b7e05bb5a00a7c07a3e2f7b26d8a946ab30fb985f71f8e80e0b07cde3651ed9f307913e8ea9b5dafafd165363c9ab338e42c458171d815f157495a76d68cbedbd7a3d16360e780,0x6f1986803506bddd27d3075add182dd25bedf67fbab21cc1d95e0db2ae8ec6b325d7377984908b5a78d65111d3e3df69619fea1bc19d4a052140f835544a1317a23dd00c85163491704c8da7d6c76462c678086257e7bf909ac65a567eca51b491960a1359a161c3e744f3923ed0eae22ec59d6bde78435159dd42a83fab19b72efd9ffc04da80,0x15e37c969955da466b8920c33130d61aa874d9df32b09592a2a8f5539daa185aa7eac364b2e4963de35b7435ada2c2f2bea6dd6779b4716fa0bca7fe727d38517b9848d0ee3795c999f09fccf41ba7dedb403a854bee860d2717891d88f52dc07b6e441867ac294cf76b1458f800731cad2bd86d35992790dd8a69034ef2faf944a1a80,0x531764983857561feb82f36868c668fe15a6e288d5baa570660352e2b86698c4642a56dc7adaed3687a7d6023d161a124ae92c9c5c163de16204ade2240f93fc2f7df46eca2efb00702c19a2c455229695bc6f3ed3cee93425eee755a96d9588c5cbfa835384c28fc8538e1a06a8afd98b330d89648c0537bac760f7bb606f3e6cb605e06cba80,0x531764983047d48960226a3304c7b4b77684d792bc31604b95cf01bc94ad8cd1a329773d5aace97bf313c2481e4beb8f8413b490a84c2d8a20a7483fa30b034bbbd3e42523ee583af67e68f7088111c1f2e47fbda50477f0657f21239c46ee57796408551a877b46c2a4382ab8802ebf066db89adf8b809c95b56a8c105fc94d9309082f82df80,0x53176498323e1a815cab327e3afaf86e6ba4dcd0497e9061e58d9e30fe33473ff076ecc8d279b8fd50f4ba1e64b065af0759e2aca711f475b0aa0383c202c5b0f083c8d29b98ba8676f7d586a3804cef08ad7ba45fa1d9eed401e5e5f59d23346c750d99b4f3507f5de4fc1db8f7e43576720339c3f49f62c7f30b1f4647eb6462cf5e7b987a80]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem iOk1 : checkListFrom checkIntItem 48 iC1 = true := by decide +kernel
private def iC2 : List ℕ := [0x57c26a3ef0307bdcb2ac45190c2c6db91dcacf19bc650e74cc371b061d58a60838658f6195be4d18d9e0013afdb45c380aff324e600bef420b846e98c65483e0139cc1902bb1ed7e4df931a4f6cad3d865d98fbaf401742377c1cf0932d20d0a505b81cdcfb2c48e5c35be51aae01964fcd3f0d8b15d5bf4b1db8826eeb95dca6735669bf0fa40,0x57c26a3f019811137a4564c3e10e1e05c20d5d4587a67d7484b70dca4754324557a59e01650b93af8c477c74ebf5bb3e6ae56065a6a2c8fd193d056ef45ee76a50f9dc7b6be29f3cff7f2c03813974b2a2c438161bdb6d2703ba3c373fd151515e44b57e168983c56a2bb536cd06f0aad1faecffb6eb4326d9051c5d6b01111fd0ee6f4c1c2280,0x148a1ae4de9e1bebcfc41d9caa4a5656b21f3eb99c021504a1b2333c6ef4bfb8b451636032f71ba6550e3c15c1699381db9af9f1bb4d758355d012fb22f115da35d744d7945444e2fe492f9d2a2d1f642d16ad749ee79e91e14a04bbb1ddd7ba0d53e8686b5806c192b4e55fbac84565d1b5d1b9fc8798ab6c76d640d8904e19cefa7b29de4280,0x57c26a3f0ca372688070034422d9d64cf7ae7a83b92031395b6c198fa0d9311b18d360bb901c6d97b73ba37bbdfdc9c9135ed38ef52325066c125c67dd9692de73b1172e61b0ca0018067e2368415bcdeedd47d3917e7201a2f9768787d1ef9a69e7e38343ada1fc797acdaa0baf3ed5278305b28b90621a668145da25263be6c1e6d6efba7a40,0x522942079d26966ed11f64cc0d82938f431aada23b04825eff3c025a90dfa10349b4c3b50affcfe002719f85a83d3e0d11b194f5f351d2b764ba9829ca0882a2c62224d5099e9a4e0b24dd837510a576617b28968cb9bec08c01c09918df7622263f0be8a5526774f4a4933761e4edfb0b7ceea7138fc4fc6937da350c8d7f9026ac846ff62e00,0x1a1f2ae1f9db9f7cc12143da2ef2d7ae02aaeae9b439b0ebb56a94594115ffa737b7a54ab8a2bc50d853d5abfe9d579bd15a4286b42487d2b6f77b23c525889a6a60a9bd2cd5708563855cf48e000a6a77b9b0d244bc0891710bf01157e2d8eb9b72f728eae8dcb8ed204a66f03cdfe0fefe256b572c53133eb8539d8d91acabc176300,0x57c26a3f272022fc519b9476329faed9301faa61a5b5fed7eed4fc7132a993036d93df2ce90601e87b70cb913ddc8adc7376db2da7acd9f58ed6491a93627a354ad510a112ae7ae1b785bbdd5d2bbc681ca47b1e3f7ded86c6411b0b5d6f9dacac6d725afea556f4d1695bebde8ea930c9fa33cb55dad6d5ca15bb87cb445ad9acd1f14383fa40,0x57c26a3f2bc6f1672fc23714ee5cc07376551bee907a62dbcde3c82d55a4dccbe50176564cc96551a7c9072bf3b3d42a823afa5a7d865fbf9aa1d77a563b5ec6a097a28c6a6229fa7d8b7715febb5f570bd2d652bc7dea8d5208b4c774cb94c47f76a612d5a95f032cb479a067d626518f68ae9fc2c25e36df88833cc1ee69cae18b92a397d9c0,0x1b390ad0cfe9b95b9962f7884704eac6b6b73cbe15074481665a0d31be4f4a64041b27a35e36e1e8288095b680c0fe58e5f30a617c2acc0b79371c4748cbe2e72e80f1965a877c36be718f06a485e3fa1d832b411edf0c584d3aedc8dd998c953ce233011d9b5e79e00de9806b514e134264fbcdb337f527362a4de3cc3d7a63cde3a40,0x4ab05a8668223ddce65f7f37856d8ca69165d10b3011cca59818fd9ecb5a70a6a1ed40c0d7e1e09077148abaea5b08afc3af8800796c42ccc3f1883b6cd89b6254f800fc89f5aaed82ee0f6b193d09fa84bbd119df1b5d4821316a7ebe06675efe420784190fda994c3ea160a89bc650c2f800bcf73968c628fc1ed50dc9471e044028eb919c0,0x1c342dccce2e1d81347c9b2a8bd1f6fc5648fa015c9ced076ecf9bd2e5979bbea44c541e175d9748ed010fc405c8273b5393bc13875e6454fa31c4ff1bc8c52b8a9d815c125bf180c59c9b3cb199b919877f04178ab6a4f7c1c44b604007833247fcc42819b786935972d4a40965c905d2c1bf832e264013dc8cf10c1a1305e66c2fa40,0x25582d36cce378ec5bc6a215dda4e4719e256bd733da0e95849899735fe949798a0969f18aeff0b1e4f55750944771d968589f98f3663f436e7272ef840cbbacb3751e2dc5fe995eec5eeb998655799cfb30b2b7e0d860faf522466e212952078e963e9ac6418b5f81386f032089b4e5628b05217625fcd7527633371f3fbf710a2d275d19da40,0x1a241fa7197f8e5172128c80c9f3fe92bac3b2e7ca77e2a1771819cef0a27dfa60f1ebd6a0e6d4b6d7ac5e9490da472637146041d3355089617cd6ebd98e50a187b28003189cf77872482af9b3995a2d061fa9067d383c07f275d9a906c4927bffb41a6acb181955cdc3d4959ae8526d81c80bc4b6bc2a42c8aebb101485672735349ae6eb0ec0,0x380443d1e94464110c6ca5d647200a4f7d0d7ac4b16f3682fde6135ae0d2737ef2c717d794bbde03f9d0d434ec2ee38469c1be56ed0b5715918e8254f7e2aab180c07649e4779126699184d7636f7eed70dc4855bffb3e5c1b6b2ced325c1eb66708144366d98fe289ae42c792722b36806bdea5bc797203eb8f811076305fc6cfa6ce9bf0fa80,0x380443d1ee2c12fd03b9cec14514a97034fe3c1c0eff42784add13889c415c9850f0b4a6aa5cc919c3b48c42a0a5518febf0314b55296692f38c75858873c004da5e74194a795d453808b062977df8b851f1c613419b005b4bbc44fe20fd27f5e32dc4049e0f59e28bdce2f0a383472586d64ff4ee2fdd993dc468fa58e9fae2922078e8139a80,0x380443d1f50a07e0f78ad6b3d3e853b468b0a579629e95794e0a479b24d8a85a7f5b69cde9869ece004eb39024a5e33cb160aee59e4b0820fd415c4af245f458c2eea6c50d6ba3d9c758e45ad9a7946a7a91e0cafe06f423e35df9de3d029e24ff915675bf32a8fb90eaf1e14a20f0d2e36b26624b304dff3bf950e43ba41dd9cab37b34363a80,0x380443d1faecd9c8ed1ab42b4b2223cc5f7417aea731402c039f140b2d7b35e30d624e488ac1fe2471a2eaf1d2d0879aa83a09cfa663012e61173e5626815e5f132250b717e9fdb8c553e68682914ad54f0ce4cc73a8371715464743aebda08a12b54202bca1846ddce45a69cd0ee5a114eaca40928bbbfce42e38ce1e5dfce34839d18058da80,0x1b1320c891a7291c4750a2638127ed976650f7c46aa7fb68c6f360a7bbaa2b651cc35b911d93cf54c6dd3b74ff7674ef9f17492564fcd37d7126971920652e2159744e28307d59fab6c564c10b911ec9663d8beb5dbb0ddfbdfc4ec97ca15ad3aa1b197487507b133b4c714bcd548c3b3904ea4daa2d6090b4ee5cd2a18935fbec1329cf6eff80,0x1b1320c8939d6f1443d96aaeb75b363c39fc38137eb80d5fbb89b08fd8e27b81f2797bb4d90df2448972d7b014f0bab2595bcd802fd2364396f7079f6bf6b8c9a34a5074cf76cc797175093baceb7410c69fe9799e65197f73bfd181c373b3c284afb8f09c626ec495eeec43c7d548a39d4921c160722478a94905d0ff15162e23467e67b41e80,0x3caf4978b0cfb98db7f83578027e16c255a192027095cfc894e3ae910c7c4b27b0a822db4abd96c888b53c61c7355724757bd15614415ec031b8672b284cb8a4bbf4197b93c379449dd9c906f1dc53144291dbab52e8fdee2e8a3a56df4262e48092987999f49487e573fc5638b2ddecbd669ad998cc9387919d109709c51d188b23bca0a6a280,0x3805ecb728ee2f518bac319285962edbdfcae120f93e1221d0687bff55b7feb7c14e39022ed5ea1f4a6081018680cfe82f86d569319c7580076cba5b069b4c930acffdfb290b01f434433671072cf7015304783ad748edb8780875dc163f90f634b27d40c989278c720ab9a27420eefcaed4573b882fb9a20b856024588f97a83c4931ab056340,0x53176498cd741bbee4200b42b9c501610de4323cadd037d6c76609ad6c34440c446b2cb817f128f3f8fb860e1628b2754f5a4759a1955367b82030461e70c231f2e30213d9b3121d9348e04e95499942fdc3533a414d42e0becce8b3b10c60ffd9df4d62a94d010f816c3c25a3ddeac643c20b929666a18952dc2a5620c6f8c21b86927bddb5c0,0x53176498d83e9c92d11058e063df10eb9a1213ef9c289aa508a0c12a0ce9f9d8dd2c83621355c8936ed8d96b6a1c16376bce33866555ffe4d80df9f58d7de500151326737972b3c6517dfad43bd2811d6b99e2075e5e61b6ba322cced3e39ad8a6739f7764a217b659e5b37582beca8418fb8234ac40bb46fa262b3adf0951dccdd3f1ec0055c0,0x65c37b33374a27bcd03c14c8c60c550eab45d495683f76e034d557b528ba29d26b6c6ac0ccff4405b0f0ff349ca4b35a8222f9cced508565e6346067d2a49f2c235346e9f26d3ba18e0eed0668c7ba0359e801a1533d722cbc5da15043e12ed03e4c3ba19e0f2a3f551f5c8aef8faf8a9743b076b1864d8913fa09e27aa0479c8179d3dd8300c0,0x1978f8b341dea3166f1721cf40a65d768c9a5eb762631e5ef18fbfedb53cc7f6be5ebe0566ff87f74eed5160a7e461692b5803681bf2ec6c0fd111873e6665a986a36ec7fe89fd31f6cb5592c0a6dd578e1c5c366d3952d1b549c41a9fc570d458a4a2d299ad67d13ec049f3066cbee7921a5d4abb14e31686f4d2c9297f9a61abd6322120221a5e2fbb52aaa1de429ae6e7de3f3222a9b990cfc3da4593a2702fe7d4ee640126fcf5398daf46da19fc639d19b62357996193b89f008b83e532bd486bfdb7381,0x239c9d02886fe3fa89d540f28970643901ceffeafa673b012669b353bcf8046067b7749fff491837c5ad40fcb5ecf87f40d6d6292579e012f559ba45dc1f1d7451b381eb0a46c29437c4269e3128f69a9971492bdb779058e6102bf956dae8bbd95cf183ee685d745cb9f4e31eafaf4b612fe6a257d0ff08476a6bf997749dcd2c0d9ea495efc885dbd52833c054c7dd6ce11312ddfc01ddcff2bb79946c3f455d9c0c8b75e3c9cbf67bd5bd2b20b3fa5162d98b95845ae62ed2382e5cfd17e15924e83e67081,0x53176498e4044062bc4136292ceacf1fb8553e886fdeeba75ed42bd6c912ce9d95413e506e947c227dc239b061ce0ac26e9c683089144fe79ab6009f88436428671169347ff01d3520410348ab960b4f7f74d0531765d15e80c8035e2b0f200ce58e7e2700b99a79854e18e7936d1a03d6eee1d1cd0e11f2d6912f61b9beeeac6a0def584fe0c0,0x8a9e02494ffa21234b5b5547c0b8c5bb23898aed83c3460631c684bdbcb800706a484503ddc764a44b5ce6d667a9895e14c54b9b649ce7be0feaec150730bf07aacac32c26006bdb05a71984b051cff997390d8199b875c4a5b4f78d89de4af5b1623888185ebdbb6248ecea202db60ffb2b3a5be36d819f91626af00f2824468a3fb4d2660bca2646b30852cccc4527952450290de14d2a65a67d504046ded3930c181fbea622d85c03a2d8f0f2610d2debdb7a82b21feaa57f302cf4582401bef5aec7d5881,0x213b4118454c9d4aa1de6edf8151eccc838fafbaa3ff0ac9f93018cba887eb2ecb75763d30087baab94a2e9c69f473e1b79e42487b22bc608bc83b99a350446f723c578f5c9c1ccc24368a6211002f06baddf049f06d135b95845d4177affcc3cb52af70f9cea30c588e1a004604b56fcc70d3bebec0cb807be8c7cb1851a9c3cb7c0c0,0x3bc04870ae05571ad002cbfe6ba0958a0b57aa0358866f45f863e9b4137afba3925a2314e1572bacd3e911d894019e529f251b86f8b525965fd68d6f66cd3119786f744ea31085ac9250f3b255624c0f3fecc373fc0b90d20c5570be2ff2e286212c5891d8402ff4f8d2c1de4b2331ec497b42826917087e1539a185242e6a62705bd39f630c0,0x380443d236469e56848d86aa0213f5b838674a1517ab502beff85ea34be3ede026174d4cf4c8ffa9c40c503000ecae7d6140ff157476dcef4df6ac0a4fd3a8e9053283c23f0d49e32483da68a0480d784e23dbd2be140134b45782f372e4a8f37bf4cf8a528276c0e39005469be43a1fdad4dff9e77dc86f88b0334b439b382abd7761c8f470c0,0x1a241fa777a236064bb6cbd8624b985dfe69c85fb7bcc88a4b0766358bb0bb8d368e77af91bf03f16be597ab1fa864039cf7ada74775ca6d6eaf295905d22fdf6e929b8b56a37af92ee033a64b4a1986f756eec852c4954f40a709479dfc5c5fcac96975b5d0abaf33d5653a07919eddf7d14be8d6e67d3e7d7ddfe09e354967bdd76539a666c0,0x1ecf27541dd3ba53a9a7b0a0bb5c9ef606f2125a4989e3bfea322879d276bd6b809888604914feb2015c38d5e288bc8cd9ae250719fee8621356abc72bf35a62f1132374db7b890f7259550353a75ee4ffc9b6239b4e2ced213ae5a8da695002757dc03b41eb1e55d9a371b2caf2258dc77f7419a275a6800901994dc9d72f6b815890719639c0,0x239ba4f73eb978d6f059f419464cadd1ecbee028241025b1ffb92999272566266957c1e06487677c7440a951c4a1f99b9f3a9e8891601ec7db24de03c3bb0a00baa0a7ec218769cec9685f67909553ebc1176e3be55881f6b3eb25ab539cb3e3675e4cf6b69e309fe014dd7377dfd139cef78783bb70af3a367cd1ae9f1f6d0dd7017f501d21d33010e5120a09fa8dad9a7d63cade9b8dd383bb44d84f16fb92cf65ee75445076f8ce618337118752c27b3cbf405fd8cd2c4d77526259e3ece4acf648895f081,0x522863779a34c2d87b6c32a496f5a00ad0f885db3a2e35aa1d5e231522172101e6e65b7d465020a8d69a6772af3ae243f7f33f664d03766cd81f59bb510b18c6c3a42447dade0127c1e6279d69e076449bb0ac3331611264a6f6d7161ceb8ec88dab3d42fe1a13924352c96736cb2958a54d6c0ec3f07857ec5d17388508210e820f78eb86d740,0x380443d24e4f777459e82526a4e5902a6657f5ca2500eb3c243c82649a47a2568d3d853e5cae7b567d3e646f80a517ebfba908fff3c34ffe0ec232137b0303ae8035c81f77f77cd8e8e7cc64e718e73d4eb6543465dbbab1018a5cf98d6b237150444fbc4e2b518e0220d6dab8925299705eab50fdabd2f12257fafe0695c2f14cc3c4767b7a80,0x255855aebc1ce10a8763eeaefa49c8f341ce49849d3761afef1871271b7453720096cc3633f38d11a648963f107f59eed665784328dce0fb7f620b437b11667d0c9fdb08f73bc5a0d7e11e619462ceb8f45026bd4a7c708a30c53fb374d1d1ec01c75500e66f7cfdb34942f10081a4d73780b367bfe7f118f0fd8e5bdb32ac2746d52d3e33f500,0x380443d249e55a0661e6f66f61d48116a53bf60bd7130aa48d5b4d58b0b0b1962b8aa376b0f55d5f1d6750f9f12bfdaf43fcbe2aad61b2cbd558a6cd87c080af1a387036542247ce56a90ed396b27198faec4ba486762da21f73e3f2ef803d9af8e7bb2c98421b026de47d3f6f2c96a04f19a79b76010af5a3a0839c42fb7180645b856247d600,0x3cb00198403522488b25894d77b2e0a056ad0ec1968460ff7b87d90a1bcfcfce842dd4fbaa604c2a4d256d99699153fce6282cb128d479c17716dc21142bd679378b792afb8899178d3adef44cadfcf993c8f1991454ee71dc980258c63048eb551951b5bdfaf066809ed90b5a3721bf1288b61c11f932fff99b405d341f473244a692c526e280,0x380443d265dabf14307fb6b6a169cebe36988f8002a7b11b07d6a8654c93eeb9394f6b86e0303ade350865f8b1c78c13fd9b74c2e5caf3566de6dd8eedf4f2af78f41de04812c56eda4d5c85efdde02c342e660d35d967c6a714a1cc9183b02e770ab5f7a042660187a683d71b69de57dcabaaf1b6befab2b03373e9ccf7fbcb990d02a1f7ba80,0x3cb6687b28d0a95a4c9dcdf08dc638e73c7cc18e865ed91546c3406f7c4e2d94b7656b00979084d5b38efedce137385c44200255666ba61d117c86b3d05eb99a32564046c0d5e02334ad6510045fa12f7ae8c6a03a97002e3a0b48b9fc3727a6d92eae2c4e84701d4b085cb1787ed8d5b1a975b79464e3408bf461f2236e087a4a0028560cfd40,0x380443d27396a8dc183d30c51cd0ca391a7d63a7f48bdf7780b389dd4d84b2812d8e895aa7f140acd6fe5e47b8b1ce06aabb5e2b53abb524c185a21e1792f572579fa945b0d6701cc2584285a364b9cad9b3b157cf0cdf24d751929ec586ca518c48097d4ee7be841e42ee08a5c89c3175dc86b194a84823c4f0cca9ca39e224bde9cca0603a80,0x380443d27a749dc00c1b6a7139f5e5001fbd64684ee520e9c50b032e9b080d7a94266258638d6086380ba39759189878f3bed4187ba55b7c675abc6a04c50e7903449e1d94ab9ccd73c2ffe3069f5209d8be2c67b7838e2775c372bffce570f09bf54ae007ff62602a4cfee91088afc3f4b7e41777d7923b8ffeeb014285d9ee567cceec82da80,0x1b1320c918fb7666beacec3be7166ca7d936ea2619bcc2fcc01de0498be647a3e5b0b9a6e037c4752708ef31278a8f6f043c1bbcd1160d759ce4c25c975ae4d51192256b4f80e26956434c0544602e59c609eb2a003d0576e841731f0104d7bd3b7e7bfa477c30e169019a36033163ae63650204ae4688b0bb49fcec7ad226def08e334d5575c0,0x1b1320c920d48e46b0d00d68bfe380715c2f62f5a6be0681d2b0fefe6f3be5cd62c748e5533367c8a378a11ff8e70c033a29bda3204510d9f071331c9d25717132387d57c48ad76ae5359d2977dd3cb08922af9e24932b528cd4a8773b7884a71b57141bcace7e957dba04e501d509b228b9a4523f6254d2e93346afe36273077213947ddff5c0,0x1de0242c7394ad4612931f8aeeacbd7ce6af02394ce8e932482af29833c0c0d18d2f70d80d3a33c8017c114800158e1a74c0d6b725902df034995d4b1b978e3446929697d592247d7255f789378daa167d7cdf67bd30125a8c6788ba56dd6bbc5b3d6cbb97145bb1497f1fcaca867b451a733ef22e96aa741dd88b2eae512c8b7a15056428c1c0,0x19351e8626a96f7ce28c9ae9d232501bc9a5996e53c66db79859cabdd5c52b3c48086af497168320c3e7e38f585f7da513bdc1946a6fe8377efb403284d18ad3bb38c7046867e1430e305c4861864b6b188f994e85e82cac30b5180cbbcda41d937a42f38e4ea8fd8830c00c44871387b52ac466d8f4770fd25609237ade7d77061eb5986841c0,0x68907ebc9a2cdf13f1b91849420961dfb339c82201ce8f8a7101a9dc10fa3150e7e01527646cd57ce6935d70fc5584d27daf905367b602fa99e13f967c018d0b205e2cd2d334e090605d824c089cdf303bd889a6b8ac3e26a2a43fe019a366099929afca06b3f19bf2b9f3fc0f3b652d948335d94dd1b1dc54ae293e1663f93d9be65151561c0]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem iOk2 : checkListFrom checkIntItem 96 iC2 = true := by decide +kernel
private def iC3 : List ℕ := [0x27ab56adf9ed745ea1bd11aa499bfa9e38ca54ed1bf261cf4045ec4f4b0b9ca7584a6006c39944f71a0a02ce40c0de95155100bbea60c98f199eb6c04bcd346c3b55af6144bf707a143229534ff80072d0e55fabeec8e10bb7410c8bf3bce7347121a39403ae9c1ce0f247429b6e1fa604449ce070f5510cebe238a4a4deb4c8eeaba80,0x255841732fc1c8766b7ecb0dab025793e2bcfdc377a00c954cb498f1db8d483065be70a877c0584a7d1c8b7a9c3498716000228cfc795e5cc8b8ad16d4bdbcfc166c5eca72bc3a83136a0940c415c02cf939acc0d63254116fb4f6b5e8e880a5925debe8434c604a38f26633417ca6e43c342decc89eef5603b0754cb9f2b005bc0a6f1c0849c0,0x280ebf3a3a3c1fdcb1cb7bb70738e9fd0098046927159e34e318adbbda47e64996a163b953477c0a088070f4caf208411315cd139a9f9abff640107c237dd1b9ed216ca57235e2179413b61a9a157a72f126bef63761c3a3e844bd30b098a3733d4f4d9e432fc844b9ee02d70df691f2728d5a7d8089961320d04302bb223c9e3efd240,0x380443d29fbbcf27ca4248063fc444827ce9b3f7326caacad82f27b811bc38dfb41cc3b985e882f885232a448819cbe94b3eace757b53462c802a312c8ce39059d0571bdb9794058d52528502210569fe11334d8e0dca0a748036ff7580de30b2ce4a7b29a43e4475df0a93495ae6f22fed99a7ed0f49f74b7ea63df24de461e114920d826da80,0x3e8d4bbbed307d375c59605ae1d7bd5dc2ab56537d9613ca00fdb0876ee91a996ea2ebab99222b908ba4fadb023c6cc9ca556515981ba15e5de91494e6adf79252c77c76a4b367ee98df97bdb03352cfbdca7eb6ee479f7cb2e65ccc797301b85dcc6f2fe51ac805738b994a37cb870730b0857739be0fcbc521ae05fd153cd1dde6261cd7ddc0,0x380443d2b13a69b5ab2587219e1480feb6668832e4f5ea085d58f81771e02d65001bc136467f17e1e4bdd76b28f29b28b136ebf5ee25966778d3e5ebf7fdef2ea994574456cae9c08a5253b2d3c3b14a2a5ed8f964a1956d9cf60169ab19d075743431919a2f704c3815966ff3aba3fd68a68e0b5377eb3f809f09fca08ac292a58e1dbc8eba80,0x39e25a4ff87807c04beb6ef8462a892734c7db3e1158b3ed207874c043b5d7fb10ebd9b68fe24c35e3d43e597162c745065d68eb52a3a9a7474e9237cd661fd2f7330d002a274095e617c2f6d15be5597432f77a39f52147a84798b1501b4645c404ab5b9c550cdbdccdc0dfa28cd7cd6c6be56f8686fabc59e516d712ac1c4bab99b0466449c0,0x2be135212a68b7fa0d557da10510992d89acc053c9cb8857e4d92daafa7cb1449f0d03b7d734216c129dcf46e9cc432c9d82b45da04e4a1edb3a555d3f6860c22f71b81bf45143b87d35b770ee678ea11a4673c958d101088b70865e75ee1c431a61a221bb215acfdccdea0b7fdebdd6165e8dd98d027d1597bb55131f2dcd1b434dbab0d6f0c0,0x39e2481adff4d159acc188040e07fce87df2dfe72080da7878a9faa1cddc66252d39ad623fdb1bb765636a13f3de874cde7872a83238706045f2fba5e1cd9734dce17433fdd627d4e01fcfe1b4da1311903426b13f80716a413e01b522b00dd12049379f97e8b102cc9b80635c0b5c0825db7d2cff94f47fb493d594032c0d518a5b90878916c0,0x3e8e2a4c198630f06b63e63797ca31f909f845679aaec539acc8d29ea7899b333ab3565620343611382877606df807c3ac412db03fd9e47f85b6ee2cef81499e6a005175cb29fa88192314c8091ac01194d1f3f00007f4c766ac6b11989b1ce08c3c248667ec2418f8fdaba58d7f47f5ecf5a8dcdd359a314195decf9da2cd28fe0595990e89c0,0x3e8d4bbbeb3a373f5fd0980faba48d14fda9cadfe403db457e7716e00f89474eeb4c6397384dff73fe65a8c16ca92195bd120107450726f03342a7a6a917004dbf5dc25cfa30d3a952fdd301655f79434277734ece3a07a3363fc6b2f61d86707d7340fa73a3352bc5c9a73ea1836dd491b00e55bf1fbfe91d4fdc4359036c7b1b5eac64c156c0,0x3e8d4bbbf11d0927556af0f14e3e8e72ed37a25a97bfa75c7349b0079141d8104373fb8d9d02d30c016ad99b15733afd59185e1656a85f6e098935a9038e3a7a7bc812fc444a3d04312b822f3ec304bb4b38b6052ad7c70a36fdcd994707f0e403d83b3676da2408df8e30e50ed304812c87c1efc0f3150e9819c707e193cf276fd1b78ea616c0,0x65bd0b1e59a228c41379618d462125d5979e52c9b7935350bc3e9628e4806cc3d31a48eecdb48b54882a2bff9fcf0942c8fdb7659be25e156de934d7075f71b2c17130a4470b159b4ceed0efc986aea840ce52408bc6965f6bccb294aff4d4db76106cc1d864b76ced713d5e781ce13dd447baf4809d0f9ea190c2a68ccd8ba6236820bc2d41694a87613107cecd6fbea6ac25dd6de90ab26043d314f0cace7e91048d7dc1fdf44e0c2618e4e067845cff0f768ecf261cc76e77510a4df9b0472db2a3bcf681,0x13136708e66a8941b4e88a3cc2e9635bac4b7993ac7f9747eb807681d604f65d63c5206c71bcd3842db910bdecb01c77f3f87ef79f7ee51548c5621fd52d589faed9b317d6f0c8da7afcf3f61415c699018970d5d67b17861e24677e78c920730af083ac16989b1a707bfcb3cd86f195a58015c7ca53757dda7e60316368ff7f9a73e8a5ad6e5fcd08738eaf771679492669d0e99c75ba40d5e83d0875dd3a694581c8556c2b2ad87e34b262e411b8ef4250ed1886e02a86c45f4774c6b4f3fa7894934fbc281,0x25582d37d3a23d908bb8663bd7b95e685501082ea9bd66cd29aca6231fe889c29b2949a1e432503465a220ec16e06abb68e1dbab06018d4c576009538b3e2f0589893047d29f64ae644757d3d32da26cf333e1511c6c49cec42be363be5cfd24b8581387ccde8a344078afe7208d881cf53a6dd5fca0e142e0536d3f2cd5c61de485ed91a490c0,0x2be135212d5a20ee0822cf9996837f3639b9646afd8d1f687b3be8e87d60acf69d5f363424cc78c0f4691dcf4168a6e25e1e46ff4fa90eb21423a9bf13477808674b1bf3a8bb2be65e6eaaef8bb38f0380d11f502ccba8562e71e1f7a7cdd2551c07f440785c1619d110ed8994b48f20b1e8a82f9dd15d10c163b7607747601728d301752af100,0x380443d2c9c0d4517fad30ee9a38aaccd479b95471ef0882dd8ebc58386cddd71cdd55f9be40c77c9754c83906eaa12aafb643c28411977d74322349167439899f2d08f7a9d7d7e09d52d5cf90ffd1e1044e42a892544434c160dbf3546a7614b38e63834870929e87d54a02d53b5ffca311ae59839c76ed871f4bc9079aee67bad48b63209a80,0x2be1352145009d692b871daf8a974c696ee7c4c964bbcc238a7fe21480865d0bc02cfc0c2d9f2e4ca941ab00ced3c75cd6f482114067b6995ac65f48b6823c3a6a771a2359aada473ab278fd6b40aa1ea544e0d7a24a5931e8e29ff87d7cb43842618c6da3ac7ea581756e915dd730a1381e0f1886788144fa7d8d87457956a52345f3b236bf80,0x2be1352145fbc06529cb81d525b0f0bbd8bd64f0eec3d51f04cb0a088f22851a2b084a5993a3278696acd8e7d68ed708f3f0962a9689dfb90c681145f419df6c68b0620c3d97b1c0d094a511dc7d6c5533036b3ac41a5c0c02e78bb62c7ebdb8e50b06d36526db7c9ef358c3341c1d4e245220320aa84338f4b2756e6bac29a973678dfe593e80,0x2be1352146f6e36127b156f39a2d2f69338f8084b86d8e74a7f10ceda4f732535f241c5f26778bcf1717a2f84ad9018b0c2adca6b6ef6264c2d27fb324850928a262a0723204f22552ae1e229cf609d1be4462731be1c2e4dd2f5cbc7e790acc1ff4b306e8b2c38e90cd1dd86cf7deeca6e5215a8cef6f85141ab36457f5e1de5f14eff9de8a80,0x2be1352147f2065d26544a205be43960ac68a54002d3e715f96159f0ac5ad52cf9a4c33407ea5a1549b7a1784f5b8cdd984aec7f62929a8a0fd57792331a2e68d972566929f898736ec5b794c8b25c6387c6ae046abdce0a711b0df04f0aee6ee9e4f3a964eee8666227e4c4b1a6d6d601785653c0ed05e86817743bbc8d125f4e743ae2bfd480,0x2be1352149e84c55227e83646b7a1c60711060e53cf7741b44063a2a14e18d098dca5c390dce319b49e44f9fd31199b9fd7914c728bd9385a09c350232d0a34764da49a8f917c4f3adfd56e512b36adbc6f234a282f163f70c398d0a693e24f8c4b136fbac1e8129443dbf1002585bf8dae01c93b9df3bdfa23f05438d20f168cbfa912e7a0a80,0x2be135214ff4f967183ce0abf494b5b371c37b1018e72e6109b603b2bf9c4ce4623bbe3f6a1b81a7c6f43c7b2838f48e043c6551c9b89649f384ccfe23995788fc5fd434992c9be5c0dff309e9cfe66c9f6383fd18d801bb17d815bb70a785ee445efba678111d294118d238ab43d7d6ac4c10f5e1e46f514dae0d3f42ac70227ae0437b067f80,0x2dbf4b9f7ccb0892a2cd9308d7217315d8d123d3cd1a916c16bd02b2f5df2f6f68067f13e1b18c3233ebca80b390854dc1a8ea5b6e5a0073f9e2df52861af1cfd99d4fc3e651d5a094db5bc352892112dc12bd406f06e9888a007f0d91a33000a591d7f34f07060394db0dff7b167a854f83607996fcf69058261b1efe3fe70140153bd8b36600,0x255855af0c8e15c1f94b4713e7b5624968da22a5fc92cdcb3a58d14a79efbf01f0062b1de167bd017dd182ba13f8e9f664ebb54a9334113a5cef81e6069fdcf1602bfb5fa5052841b59adab68cbfb2f09a841e8d83f4fb87fe9edc332111778d91c87f9b9f8e379c8ad564e374d738f530af761b199c73ed9f5c1ef48ec50aabeb01a7bfa69500,0x255e1ab4aed887b9773bfdebbf5d7d6d2e98e4d949452a9ca202ab677c34e6da58e916ed66bbba65cbc2abbb5b8e729edbb6c15c08d36ab2c0583769a47ef706c3a8386b73793b724b893112a5ecc4942a9d15c336c4849a1a5f227cc40215bf064743a8e78bb9f2758ede7ff3bfb871102feb83bcf9d4bcd0e2782f0c42cec3c1baa2a8763440,0xe011502442a53c59bcb5c14fdbe3fa6e73e8d17d99d8662f712b2bb7ab3e0fc5b4b999d47fdf8c829aa2748c85835cd5a6678d5136a015ae09afa327c1884b8beb759bbcaefac508fe526945256f9d0f7c0457f3cdcfe18363f24aa6e9bd664388cc20feb1b508f639db5cd216006ba6d98851913d445bc6fa8731320fc3dc85d72657f20f4c0,0xe01cf27765e96e6cfbca2e94edf1fe3834fd76c1475a97b5b6b501efb8984973b21724b286611ac559fe499632141874c1fb4b583a0ace9a297ad801d7295a872d4f6238ea306bb745de2d3d6a23a51b439671757834b1be30164ce602c040ae3c83a966c2f4438064e7634f133aa6ec790f7a19e6860a2cfe7ee0c9b3a1dcdab326626a03400,0x2cf328ff8ad1eced77cd9bce9b21dc325b9dff12a9589b4e1a1091279cf9136c09c1ee80e56e72a06f94111d9d4bb479d369f72265f3a29a09a3c4c9ec742c9de8a3912e3ab0bd11019ba9293566ae6feb42890a2220caa5d7747b602678769893ea3a5f1feee3c37d073d8b88890a001305ab0bfaa83228b3eec4606738bbec7d04280,0x2d31f1be8a62fd2afd0508a5a68fcf433526202ff3a203b9e364601b53e699ab48dbcc8841723c1e70342b646df8c2b592506be714b988f7508be7ee2734649d7ced66c8f0c219ac4e44d4d85a9dd23587ccbe76d983c5711db69b88e54888bfc2f89b8a2d382d513e6ae090724ef87ca43373b01a78a20f7531ef876975dce60158280,0x4ab05a984f60b4bd46832d86196293796b28ab0489822200c14cf6075188e0d6c38197df6ca0d765a89601869082fcf28ad614319daf6dcb6c5f1bcd37cb257fe02d6390dafc86ed263edb0a067219aaa2e16ae6a4bd09b4754b79012e7032b8f91a2914b58f177dfbff2458d71cd6ffb028b399da2de6c45765c4a7496496ea3ca7aaf887780,0x139b17bee7d4868350fe1e30f1064eddcfa607bd151822209b4a764d13449476206925573d690085d29546744d5e8533267f5abb0dfb27385f7365c6cfd34d336cd6f6aa4fc2b1d94303d882213e49bdfb65d812eb94e520138e385625256ef4e4c62a3eb49fe92c372ea0c96fce1cd28b569deea1c05358ef206dc464d17794ce6acd43b1a700,0x3caf4979a514c0a8087d9e0bde6f01b7b6267c198b51b43839b78b4cc0454d43cff2a4b6d9a910e4206d0851e2e8f3bbdec7896173165b8e2b1b0b0e47bc470cb1d2fd20a35c187c310c05614dd8084748535267b421ad51fac97a7c18c18f416679e321ead3c3b68bfb2bcbaba0a250537d81a1e0c69ad6598026f89208d14778b74f217eda80,0x2be13521362e5bc9f88b1092cb385028cea06ba098c90fdb54de5716ecf6d2338958dad206cb5151e774fc9335436202d01248c71ddc5697d2b4c8a32eefbe9b5049c2c1523de2d0abdb86ecd31695479684ce32d155e465d12a706a60cc7f7dbbf0e616b6726c059c70e11e7bb197fc0976ee6c43933067d33b22bb0587ece00fd9e4e16e76c0,0xe013f7fca96cc0781287f22ece2c6f44468bb0a2a11ad68495eb93f46c4bfe938b1b6ca0115d1665a81ca49fa1c06c461ec107911c6dfbe77bab2c7a93ea33952913bef50a92ce907a84b6edeb4cfd53b842f4405826394183503660d5303a5398e0ff9d93bf158a0d2f7a6d8a41dc6f03da5e31e378c2aebcd3cd958fbf31db4061fba033f00,0x3caf4979a697ebec85d2ba75e04d71366201f4b30593502a5b017ea7884ae47f6668948bdbac4fac86c841e2845700f8eff0f1b5ef76ff214a357c36f80d4f4f78afd64f4e47dbb65686a83bc37606156ec1a4a751f053e28e4fc6628664dd0cb0f7eed165deaf6ef24fa1c911e2dbe51f7ccd0ce0da247bb5671800fa87e13f46d032063876c0,0x38f344f4438afec0528826a58c67449f09f67c23deb385068d065e08f5f148681a59dc051e1e8d88c8a89757d107bcad39764a780589b4908605dce27f8fef15eedccc864df2107e5005ed28431e9281614ca12072fe45d2d64a7249013fac85bd81b9cc59d0a53985b24288d123b78089d595586b5b47e17e693cd3fe10c35c1a6fe173ab76c0,0x380443d30d3cf05aac0b8ae9aef0deff1a52362c7f83eaf8526106310d9233948c3787019d2bd1486f49cf8bd400f2200f15fd576f8e56020812cebb01eb8b59ae570f64f31032665027e5a52be7068cd77c0da4b39c1a530a70a272a1d06cf13761f5835cc76e404575dafcd0b783454668ebc2dd55a74a92e55e3127ae37fe248a2f2e4f8280,0x380443d30f333680037ff97e57b77f148db2b15c863c10aad40d0971330436f04059250f666d430009837d716bdc164217e65ce4e6d05ce586368d06979d75601e9245e453fc813929452bc705a3a17d85c1dd8ab26399cbb9b6e8d7712fd0094156f2e7cd73fb76467ec02398630c491a96a36a510ec66a12522a51e607d7af26e7e6228f0280,0x38f344f444a36e6bda822aad67662de99043ce94b50d97b11d9068ce426ea63c5599a90f6f32288c2260c24baa557903936eed5a7b3f4a0a049182e53e7c1a8303716fecea55002c0691348896303a81b4e7556ac29abcdfa90890814a33919d0cab97a54fbb5d688849204448124818b3e63fdf455e26625dede5c2954f95b9b594419f3c2280,0x27362f7aed4cf3e5d3ce8c22585d9529381d473059d8333198a4e450e239449722481c26b5294122a1d6569ca953d81f2b20666461471bbc1b862c6002b38fa739d84505abf86ee6cb7d2fad36b2e8541db86515330a946683cef4979408617f068f7c095aa9c9a576c6ece310c96182e8b2ecb6e7f7959a1bcd7ad291731888402858c57bf780,0x424950414b3eb6a890c0d5fbf1658cb71faae6e6cc22f0d1378df7aa77cda707e6294475c853cacc77f93bf0d3a1ea899f34b8a5e171cc98d12201d801ed7c02adface40ea806400ed1897786e2d9652ff141d270f5a6980a50d45573916064aa0837e0f32533cfb4b0769b7f9c01033f8a8ae863b4d4130ea3c866c0e9a800f95a3d92e4f8240,0x273645bc97fd2f9172281f1db384fc73bbadcbd16af3ec0ca02feea511cbde55675f6c3020fc4f669fd76a35e796257f37905fe04a834271814a148c36b4e0245f43e3ec4dc1b97017e4cb6558ec96ff1d4cd55b7c4a935cd7622d0537f092eb4f0bd6e1df1d86c7f04186eeeb448e4592a6c4c63ccc73e215932146b10d4dfd154eefa9e3b680,0x42495247446198b56875ba2400944fdfba972d128f95c3a0fd17c8271edb41cd8ff1a50574eb133a9120af003710a2e0a0d030b265cf5e27a9c2f98e32b0eea94bac14a7611235e670c22fdad194548afab70aebed2a129d946a4ce3224ddd9b9baaa092d7dfd8c74c353e4b35b5eda2d2120d2037c4d6bda6f8b9df30116daf2784edd8b1a240,0x305a6bd5c663796f92926e9ce337226e8675be0810081589cd065be07b336b8915709162fef3c0cc4fe6047ea6d873ecbbb5185702e7080f8f2c5f6eabc64eaf02776fdb38f2bacf1eba767bbb046ca2aef1a0c3cacfe411d8bdcba8a3487c4ad224c1a4b9449521e1facc4b438db9f182727d90356c75f16abf71f8210893a6116a240,0x3d9e4a9a9954f0d846d1c8d2659e5524289ec432c300442d3c5b8e90420ccdd94cd74dc702bd849752ba3c3efc53ad103645b1d5227a4d78e2526b178910a7592063273ef091e1408ffb057f32d25c744db632f7ddfe63c86284a2615144d26678e09566dff9417d7750e33c0db8c5ec41678458d7bea964e42541708aae252f4294ea096496c0,0xef01245efe8f6a68083539f2475b5e9f9d37df34856444b077b9da6bee6b51cb566f0a3e876b95a143875670f5c532ae03f5cfecbf5a1c930154bffc033ca16779200c26fa76c700856bcef78afc8f9d450ddb2023209d8c36fcaf56bd63e64d3bbb7fc4b756f4175ab123ffe61e4ab62b1ada4e3e3b5da9fc1e098c500ade86bf7a9fc996c0,0x1b1320c9968cf465e0de56269332e192fa15c05d8231886931d78ac7d27e6fb526f979b83b4c80b4211b2814cca9e63bcad498f85174e8d034fbce1805492fc03ff0714606a2f3f1415b6ceae0bcec58f40f4d5bbdfa230abe1c7d9ee41b82f0776186b9a162be78d745cfe0b693e26882fcd36998cd79d2ed2871bcb18ac046e56146dbb5b6c0]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem iOk3 : checkListFrom checkIntItem 144 iC3 = true := by decide +kernel
private def iC4 : List ℕ := [0x12ac169dc03525c70687d6316e022d95cb0e8e3174969db3a1e57633cc40fdfc0ac008ac7e1a514e3d6b9afe137bcd142fa85fce55324adfc0ee15dd7c51a98c59f50552c4f42f5dc5634dc51cb85eb15f7a5bddf2490fad1a49e302a45474379e40b3414b1a8be14069f3f1d9389aee0116d18fa87c0a30d1055072ad1ee5787b439c46181a40,0xcb7d5be62582490cba085d23b6ef8988f51b4c437e11422bc3429ae46811207d4b96f5b79d542c182229a8b9d4c9827395f48b65e668e849c6d95614869583bcb35f9c3e80b73cd92fba3f5bc322a6a587a0dfdc25ac46640569b6c50c637153023cdf9a7289921c242192bec2b408399b95f2fbc37c6ffecc2afd280847922abf59ec96606cdc13f2c69dc74583f00712a4aa4b532ebf269698c4a9335ec5d5d875bab9a37d9870dba89153b0be803d181fe6b38566031aedb42637df38224242a98263ee81,0xfdfc952fc03f04c2398dc6920a4ff6fb99fa8ec6fc5548ebf9a926c136077c7140d45cdae6bf425a4259c7be5f932d5f0b01ef4636ad04af5f764adf073ae60f621dec0c7b7f3872edff69eb8adbea02e9553eaac75da4b5c3c170b74f0f4fb96267e38ff2275d886b2c969e78900a9fdfc464274a2984c2e5629ebf38a87d3b7fc421e851a80,0x380443d334d894c6c2de1c2db7637fc3fd590ff787c29d9bd784d5b21b906f80a14a386b4d754102432fc7bf9fecf02083a65fc7ce676a2c3d76e34f3e8c0fd0541f7758bb77a5ee3e106dc7d32ae2e80bf2ffd96227c79167f6072c8f8ce8103eb7f2f585c990dc9ab6c60164004667db3736125415ae3e69d63c183ada5ac0e7a707650b4a80,0x26472e59a122bbfeca56a4122f8566b9c8bad326574d6afff6dc0af15c4e83f9ff2864dae968ca11b4f8afa1bcfec6f64412362e7ce630ae44bfe50839a7471017a6745ffebd7f88e36e35cc6d3583766f9c370882f7306c6137956378c8d5e672ec5e0f615358bbb6877a8ed850cb628e3d23ebaf00cebccae245762c8d0b2373d9b9c97acdc0,0x273657f1b73697741f11bc7ff1b1bf04c898d5ce8ba47c072523decb03d7811775c29463cd1f28c5199ca9f07ff7c676ef70e1204c5816cc11385794951de2a0990fb7fe2a7e3d85e14e0d2f6043b02d5200698c0034a9284d942b06e727c17cc905460a28e5b6333d792fba71245df99d92ca057fd71577ac96699dd30c5a2ea9798b0f1d5f00,0x26472e59a41424f2c522ada6ef96773c0ad1e6a923b87a42413b55a798698b927b7f231d2e30672b91d79da13096fec4c841c2a95929fc3bca6c386081c7decf72241048094195dac9afe791c640dd17463de90150637638dabfff0417ae1a90e5f802a698007c555e782798a2bd08bd658409c7cebbca63bba16548ca1b882dcc67d2fa054a00,0xef1c10f385175a7865ef1fd86bb76c6105a052004b68c00dafdc75a72d39f063fc8a04b8b64686ab2566c809449b7f5d1682a1e24f5b85b454a13bbcbaf99459a70bb0fee2c874ac0987fc5775ecca28e334bed39e6d6c556f06531f6c12100bfa505f3de2621336a6a6ec8ad5c54306c4e519c87d7f70f1c042be18fa2e3062960dab8c67f00,0x2647429550b9d2495f557ab7d675e9d8ead0948be83fbf7404e6c8ac7f0cc0cf8c3fc5209346d2cf26e1bd3605f6915a757ea5a16a17c4bf3e3391ecd6410a9289604269b1d4261985a12a03f48470114fa49cd039d0f1480acdd7b831379930953360b1b70d5a8dfc5be0a1e49486745097f08a5aef4b89206e020ef5f4983e81c76d1e5635c0,0x2647429551b4f5455d98bc00faa87bbeb54b3d16d5040b17a27fdd004b30b545837cc05b9f41bfce5c1ab3c4c8e96a05522c56743140a683c69a22de804855e9184b6b319ec6feeb7e94f464bb4681ff97a20940e03bea9cc730491b1b02b1b42f9ed333874fa42b1ceb94620c81033f9f09ec28c663676cf958feb7de40abed84ffcf6a78d5c0,0x25582d38522ede8bac2f98d5ca99a6c6007c173e0c74802deb5c0237b880d88d31781845bc60abbf6d0780011129d9c81ca4c3668aa89dd885eafccd5854a7dd071d81db2151bc778ea716076640b74710af76d99a461f1d9816bf7f66f7b6b1f2860f32ed307e350d9fd26cc916d3916c530420c62b4fe4e02981e0770191b384b2ceb26e2a00,0x26472e59a8fbd3debc79757f6fa38815c230213058c3cf65efd2b0846acc9d4129d30eb376a5686abfdbbfd1c4e2e816ebdaa8de5e765f238d5247540e056d07f06170e9db196185b611c69d1d7bda54df43616969d62dd51f667a1a9542c2f6a19224f2e5a9aeb61824bb5c6e4177fb3de49348fabefe9f28c49acbe1cee6f6b99da718208a40,0x2cd0365b9ebbbc4232510e1dc571effb885ca2bb6c7563502bd398832d41085020e0acf8a9a0435fd17dc06c98ae79c434944e33783b74d58efee86a94887ded2a8e5855dffec68fbfc19d2c33b1d25a464b40ab53d9a42441a08b548e9fc78a604ea38064005c98f073d7e7fc7e22b6381305d0081ec6e31710c81bd8f5abf86f34dba08a240,0x12ac169ddfae760c34145274cce05d5ba625a7d6a48f897cee9d03606c0ff565212404dfc29b9f3d19725ab7a19a4ade17b9984f188abf4bc87ca5dd9452fa4e221dcfe9ea07ba70d79b1a289ccb911f872d03f5038ab01e886f11f1276c10a4ea275e4b0e41da042fc28c93eef5ade67b84c13bc791d1f36e6de8b464455e31a34c1ba6024240,0x380443d349165e1ac1519237ae9ebf05134ccd91791474c060b321468f500f69d2b231d83f07425ce5a1ed91602d1f41bb1cc62ceb166a662beb9a09db32b217aa99e5380eb5c1d4602342be17117ed63d880dc39c4980af740c38fbb60dbf52f9cf2c0d4d6097541978c28304464bf85fa630579455ce61d1478c4656e6d9b842b653adfd7780,0xef0121871d4ed19958c89975278002e6850874ceb40a6e88212a3f0bc6e140ee25972409335fc82ec41de9b718157add82eae3fe3cc9e59ce49d6f805281b142f5cf81db69b841296706a7016acf2b47555d5db1212cfa1b6e83f195933aab592059fd70c39fb4ec2ee500a4aed8491471d9082332b21c0445ce8b646986bd8684f15424e9a80,0xef0121872d0101593d0edbced91a480d22627729dd22b7300221b02260c0eb804bb507955a3373e1a3eedc07112e6e7ac81dd2b7337f8b9bbb1e22bb43d6ff24705cf1ac7aa34a8e7859709bc0a75ab66a65e1463d3f0555853c0f3776418ee2c10010a986eccccef34c9ee097930b1af881fa718625ff381878e7a1f93db42b9bdda6a287a80,0xfdf1339cb934b60a0a351036d2ef31558528008ce44cbded464bb8b62481e48c879565846b9523e2afc2325d125f35bf506b5473445691d2063b010b88206859667bd17c4f50a91aa423371042a6443fe7b092f39e23f13c2e34bbe2cd9ffc3b65905547a70b9d747d8c290ef3507e3c82d8b736894851fe5cb7d3130d723d99f1eed91ee9f80,0xfdf1339cc8e6e5c9ee7b52908489767c2282030584cd4da4eafe37f70e449323861ce9798007802e153082c0fbff823ae3dda863cc937a2891f15db7dc0eed4b2de8f09763546d03ce211b0dd02e30c6326e3f7b595d54a2f6ae245bb8c0db9f3d6516841a0526022334b65dd8df4e581af1a8243b7401154b324ddb9be7328e2f4d14a77b480,0xe07068baca5f4478f27a8ea82699fae41a47c2bafbb2dd2d6b429c76e627a5a21ac5a102423fcecb729c3e1c01cc2ea05f38c757e4979883d3b02dccc75cc3bd4ec87ccdb764901ae5acde165eda9b3aed1e6247b636c9007ca32b39acf16ae10e2cc06fd064c3059e1e61741bfbdd0f3233865e4fb1fdab43a321f23bc3ec18f4603e0776040]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem iOk4 : checkListFrom checkIntItem 192 iC4 = true := by decide +kernel
private def sC0 : List ℕ := [0x358a668f68d97d61ddb60c5e46331de34bc7ea033f8674014c6a007,0x358a6744c5d77c51ec6e21dca1808483d080fad6d55823d96c6a007,0x2ac996d2450f09de7424baed58284e0bc51b60cd05a0f40d1a7e007,0x3548a33d35a91eecb0dae5a2cbda09fab961edd6bf6174014c69007,0x3548a3f293843d91e98048b3494ab193fe9afea9e6c9ed516c69007,0x358a668f68d97d61ddb60c5e46331de34bc7ea033f8674014c6a007,0x358a6744c5d77c51ec6e21dca1808483d080fad6d55823d96c6a007,0x28707e121e4e7f55cb719fed568a2d01ca1031c2ff8753fc0c6a007,0x2ac996d2450f09de7424baed58284e0bc51b60cd05a0f40d1a7e007,0x2ac8937d495009f7a1630bf694078c213a37db425152b40ce66a007,0x3548a3f293843d91e98048b3494ab193fe9afea9e6c9ed516c69007,0x358a668f68d97d61ddb60c5e46331de34bc7ea033f8674014c6a007,0x358a6744c5d77c51ec6e21dca1808483d080fad6d55823d96c6a007,0x2ac996d2450f09de7424baed58284e0bc51b60cd05a0f40d1a7e007,0x3548a33d35a91eecb0dae5a2cbda09fab961edd6bf6174014c69007,0x3548a3f293843d91e98048b3494ab193fe9afea9e6c9ed516c69007,0x358a668f68d97d61ddb60c5e46331de34bc7ea033f8674014c6a007,0x358a6744c5d77c51ec6e21dca1808483d080fad6d55823d96c6a007,0x28707e121e4e7f55cb719fed568a2d01ca1031c2ff8753fc0c6a007,0x2ac996d2450f09de7424baed58284e0bc51b60cd05a0f40d1a7e007,0x2ac8937d495009f7a1630bf694078c213a37db425152b40ce66a007,0x3548a3f293843d91e98048b3494ab193fe9afea9e6c9ed516c69007,0x358a668f68d97d61ddb60c5e46331de34bc7ea033f8674014c6a007,0x358a6744c5d77c51ec6e21dca1808483d080fad6d55823d96c6a007,0x2ac996d2450f09de7424baed58284e0bc51b60cd05a0f40d1a7e007,0x3548a33d35a91eecb0dae5a2cbda09fab961edd6bf6174014c69007,0x3548a3f293843d91e98048b3494ab193fe9afea9e6c9ed516c69007,0x2c93040e16d425f1fa279467d27ec1eb22527ce75a353f8810bfb21ba50ee4e7aca95b3ba2120fc72cdee50f7870bfc9a1753021a344a700e,0x56e9f84ad851426421a39832c723c89a6940912c94b5aa612272c1abaa1ab063aac30ae4a0d1befdd8f2ea57836c2045fe83c0652022707740e3d5c69c62a686a64866a012,0x2a4cfa5f948d2a21ce4c8eb97a919fac3d5cc95130afa8fc0f3c71c1c3ce2cc3e302e61f0d77fad34e0317d5fcb9749f62fc7935604ee900e,0x2d04360054d321d61d16abd69ce88889d5c9782c6c48f11c444e924f1484b29b210a083af63bb5c9d677bd78596062ff57d86461e202e300e,0x7affb5d396eab5599c1100c5a63db2489f8a72aa33fe3a1b2a613b0d86c32efbcaa843caac1733d2f4279ff1f9eb74ddd47f05c7476c693434cdb8b290d4cb83686a8165847052deb6066a014,0x2ca0dfb77f83270f677070eb68f5b995b2b945b7b9a9b023d768ac5d9326606cf69b5a336560bfa8fe2f77530e87ab7924035db1a4b7e700e,0x1246cc5b5d3ad1e00d66749fd6e6d5cb18bd3e57f78a2fb5152e19e280038e9031e5072c7b834584bded0419d96ff553d6ca3ba48ebcfe3b5dc62a686a64866a011,0x2c93042ac325d1a219281f34692c6824ed88fe7fc11b2988f86f97a67b84b9a271a1cb5a19086c249f32cc328a39d832fcc3d222cd282900e,0x2ce62a068cd64efcd61f4cef435e026d347a8ec0c241d4d719a77fde80298b0ebc5554adf867f659962f99bc7bfb2bb7f930de3485b9e700e,0x2cf629110387d3f907318a4b7cdbe0d17786c2bf8fcb22b18133a3a7c0aa6ddee550fa1d5fd2fca16664684a3101dd8e2649cdc487613b00e,0xae10c658746ad5bc19a95c3e12efc1ddea116ce4a461621e433f6545753dede94c122f869f1b8ddde9b538967842ca4861c4dc1c4d9a7fdd47f05c7476c693434cdb8b290d4cb83686a816583f41c815d066a016,0x24e22aacbef41dff855c06f5ee67b67d00dd89ea2cb096ddfc6ac47aa39a29b66cd6a167e33dc0ec03cdf57004ef0dc5924d27415c46e0bce7f01baf80f95a01b3742fc0fd20933da33234427012,0x114919cf19c1a04c6f2a3815826f84f55d0946e706404c03c33e7b5ff1719bb34cbf9da7b642473ed5036fc86125ed26535a9297422f49d114b170777118a700f,0x16ed71d0aa0573acfa568be33e082eef8c3d208562d6dabeb236a81990e3088607e1bcc33f698af685e08e2df7c0270f946d3ea9b13d1b2a827ffb186d3d7d2f6fbf97385a6e9a01e9679f0e59da1951f6e3c2c3e1aa31499e91aa9e00a9016,0x10bf81e3bcc74be2ffd5b64a637c21422afa80efa29b1c95e5bf437e1b9e82cf939779e9ac07fffb2b261ce250b7411c220d25ec94f94777352ce7249c92babd34ce17daae06523293011,0x87dcf117de043ed72f4c99c539abfba4e6e210bf95068c76549abedc32770e603898deae4b009,0xc2b452a735ef318c54e9c160ac00fb5b538d15401efba00f61938c986f2d87748f1d21441be600e534f1174cb68cdc83196900c,0xb398a81a33593bf3587d33bd0d7809b4d1ea3b030907535c669dff7a00a62c3af15552b7e19fd96658be66f1efecaeded52f524205d76700e,0x4d3a734ff8d218a08ccc4b4f2e4aaf2a68752090bad21c3884d23ea007,0xe3dfb34754bcac7030b065247b880a66b35eaf60b1b10b98a383927be2ac9d4426f2a9ed8c5da2b94b4246800b,0x38b1905fb03462085bb87761459c6ded6f168e907ea222cdedd51161751f550ad7f4bf2859991a128c407763789931082077ebb00d,0x15e2abd1b119a56f0dc7b6cf686b65f49f0f2714dc5a47d6afd61ddce90110fcb5d7f4acd066a00a,0x113efb48505a8b8af02461307e7d69a8a6346e5e8d839855c6cc9b71a6527727d44e23c291867a10a49bbef2cba05062624fd29ea7a281d8c552700e,0x175fb750b17dc14038177a1c74fa4aa846217771b9943a71eaf6c06b58ad4c3cd563088,0x1379584bbd5cb2e87b9093f7f35276722982e947451aeea768491d8f5a833c328c7adbb24951d27379498d0848fc409201b8803292ceb5f22ebf22b992881634e699d37d6a0e2d288a8f72dc5b5fc80ca0cc995437c7ff7f40a23095,0x4f8a5134a1d1650f8a8d96a39a1a2af9d1abde8887017dd32b46a007,0x17382956c0f512db78cdd7c508167caa4a75fe5bf989ea006,0x23fe994236c4f486beec8a274146d823095dc3dc297fe006,0x34a968d300c4fb644a699fdfd992b78b421bb27b73015ffae42a007,0x5890f640a04fe7be5b9e8a13d175c9675b5f6071321aa006,0x5890f61a81ad508d9ba00a0a157e972265eb1e335c1aa006,0x11dad436d51f5ef773feed88589a0968c637648dc8c8e006,0x23fc0af8828360f443f1b5abcc22e8e9bc160c8dbfbaa006,0x35469c388c29cfbacd7a925dfa35c9a8efb5b64ef2dc5ffae429007,0xd53f658a42a793cda6fa2e98359a37a78206064057f1a15b896c9a007,0x354fd962939a40bf3038bfb766f99dea4d58dbcd6d8b082a08ec9a007,0xc56eeb41eee391ebd7d515c92d8a4fecbca365736a9c096ae429007,0xf74b14de9ab5f52755d70a5378a882fde2233966fdaaf6127b2394ad8ce416008,0xfaa7a116d8659ca3ad65c677e7064ab11325ffb06dd34f3e2edd712bb1251a008,0x315bbaa2efd41967df5851e8453ca2d5c671ee74dbb22e475cc1a9007,0xf74b0fcfb4b93970ce969949ae154358c3b26ad22a24cda02a3a142d54c1a7008,0x315bbad07bb8e47ad3f03bc6bf509aecc6b89404658274ed1cc1a9007,0xa94c4b03c1c7fb4a759366a8a0824d260b27234eee3927006,0x2b37f590973d82c0af9616cc6a715954f9693bdd1cc1a9006,0x16320f8b7a84568aabf64aa864d6e693369610d08b21a9006,0x7f89b4edbe5d628e91bfb5f197fa2ff4a261e7affa96b999a1293e23f3134b008,0x2d06eee91155d400473f109987322558eee8eb96ae42a006,0x35885fb8185ad5e19f4891de15bb279664b7b4389840afbca42a007,0x5890f640a04fe7be5b9e8a13d175c9675b5f6071321aa006,0x238359e937bbf268d499f6260e5c7240d4c1aa005,0x2d0005c4ee0131948b88235766fb8968c637648dc8c8e006,0x476b4a4e108b536d6a25ae2a5c6c41f9860d163f96c0a006,0x919a6ed73c067b65b94cd2c8ebc3589259ec9a005]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem sOk0 : checkListFrom checkS1Item 212 sC0 = true := by decide +kernel
private def sC1 : List ℕ := [0x796d189789620c58c5ecf454a8d1789bfadffee7e735e2318b5d47ebf0f4f3008,0x1c8877db6758c6f4f9c8817a5c46aa3769fbc2ef587a3ef236032b7e87b83cc3fda39f354e48e7200a,0x6d03122284f8dd47efc2e9d77c25cdff1e74c758b0f345d873665513d1ac7f66f75d4e45891d0e100a,0x1461b62d020de2cd2b64aa891dc4a030489064a7dbe18a9bc76ba120c9d5d175a41aa3f565494e7200a,0x342d370fe5953735c1ff190a9ca0b6711d8cc822fcd2e4ea1efe1b66c273428487456c09089,0x3436aaca1ceb69160c368b29a0c8c394ec1b2ef5f86d84432858a639b470a53046c53ce5089,0x3fb1635e81c9c35bbf17c1ec785770b47f4f3f2afd445a33d9f6f27007,0x1528f87f81b55382b16ddef57a7cfd613f721956a65cf2b615fd60d9007,0x76de5586e694f0b45857186007fddfa955aa7389761e2215f9ef27007,0x50e50553323f289c2d2eefafdd715a36c1d3927f6ecd61e475b1b0005ff6f27008,0x33ad545b805da9ac6dd5a6b1832934fab9d58aa548a025cc283b2837eefcba71c2fde425089,0xc7dfa8219c4742c0ba9891bed163e3862e576d80ba9f2ec62c42a007,0xb40017ad9ffaab7b1038194d95b0d29e70f3b6c3a42a006,0x1b433d261487db46e620df387c83944cfa880d2e2d9f57043af9d6007,0x5745468a74ed83043061304d52319157189f5aa433a42a006,0xb41f27ca9a4ef0cac27810c8af96a18f77ee414c748c9a006,0xd6217e2afd68b8bfe956e465d23b763dc4e68bf18c28596ae42a007,0x50af65a72f327bcff7f75b483230f7fd86fddfd3341cec62cdf4b8033d536d3008,0x2aade449ff3f3e097903845039c30d6fe04e1fe6a9c600a5b321aa007,0xa3406d10ceb3b2f5f384e42d4949495097348b3366bbaa006,0x152b4848aad61a8a86f9dff686cc92aa8a14c1c95d382ccd92cd06a7007,0x7de4cd664857dea9760c704c05166469ff5428cb8d06a7006,0x81afa469838f55164daa0d9c80f5d75a0d844e0bc13baa006,0x2dc9c7c51e977222d4651ca8aefd8ccc2b871e81658b27ebe7e9f642556eaf1008,0xb05eba501513e22af5e19e81a3425e9fd4e23566ad35029006,0x16243d902813f9ef369364d9312a52edaff0708ff321aa006,0x4fff86d05a701033ebf27aa45b51833c294a88f8edf278ab5a86c5afbe2fd87008,0x1442515a8158df252d31be35c6e650c477976c326ea28ad4f221ec88e65b92a008,0x433cf7a75afc3c49ba837532f2ebdb167849ed832e5b59a342ae68b007,0x43fde035759fd453121e9d4841340b77cfe08f287fb39bc3566e917007,0xf1e8b70aee9f72420c5c1aa0e0f8bbf2b35230c47908feac85668b007,0x126c2ea13c0677c7f1df3f7c2804db22923455a0b7afd5720bdd6f10ef2217bc3b1698c5089,0x2b37f5736882e8159b6537069b3e972265eb1e335c1aa006,0xf02ed3570e906428f710fc5f98bd2377c8c8e005,0x474fa5bef0b8f55ad1fed20d275766747d12a6cfce8a006,0x8fb8e3f4bf68e1fcd11cc9b1faed922400f856cdcaea006,0x6b43cbe4a08db48ca97e0cff38e147cba41b6d9190cb9d880046e2007,0xd71d48dc832370d4ebf764ba1465e4fba1358977c6a29e75f0686a007,0x925449cbd5362a428996f752dd6ceb70b8ac8e005,0x2a5312de92e44f6ea379b238172e8d9fed45128493baa006,0x41e4805bfc3f0a222972e8056b0acf7ba775a8005,0x8c6a40741321b60f37fd134c219bbdbffa1811367baa006,0xa41d49748d8e1ddcdae804bb712b36442593b5c5d011d21847cfd0bb3878a1b291e0268009,0x9d6c1cccd48186d0a156992c2764bd1dc9bbaa005,0xad32bfc29addfd700d1ad12d4572caa36be8d9d5393baa006,0x3712d4f447fd5f33045fe77ea4913d49c00a8fe66fee75d49e604439f4eae6008,0xb3c8cc2baaf834f6956261a882e75d23cad3f25d986d27006,0x428f70e3db00a2a3dc1685fb10fa221fb026408289bb8595ec9ef29007,0x15a261b91eb29ed196989ca62d3414129fe0c088336b19c5f77d2d27007,0x4b805c2e30f6b560add8536cb36ca3cbb67e8c089ad3a43c404260eceb01372dd523fb6089,0x2b8d6f54ed708e8cc8ccc175e4b6108b52acb3e94e6182006,0x96f9c4c3fd01c9cbaa4be4a30215fd5161bfdca4739682de66eba203c0cd8857f278e5b860c328afbbaf8fa1cbbe4dca5fd68200d,0x260ff80dea98d404bd338bba274edf49feb65f8990c3e1dc5033e9e72f5c0086772c168505c067a3538b687c86944750a1cd68200d,0x9e16eac588149ae25a9097ba5a9efbac4b068b60d9193117d4d682007,0x33cf84390d641bbe6034b76fbbbd9dba1b137a3e584a6130caba8a007,0x3385889fd548caa235f5c190c4dd14f22846b28eea5da4d8fe580a007,0xb285340dc857814378dfeee1cab796cdb0ed8b2a7a8bc0b9341472d0ec60ba515945942098dbd56c9b0fb812e576d21e211ff7fb60297800e,0xb2851e8d8818506752bda286a37ee1ebc0127f28bec157ad2ccb6812a79c465c2c2e8e60b69cbce76d0accf93f1474a49dc29d27e623cc00e,0xb51caea1a532a5e65eebe5fc62a95e0d6a04ab71df95918cbee2958716fbd030c4ce09b8f53c9015f5562568f1253d726ef833c1fbb0a700e,0xb3979724761dcd32710f375f0cfbd0bd89361874362182006,0xed2260284c1ee8534fd6831075ea99e6a6b4be8cde35f23009d6982007,0x25d7325c5bff357ca548b1c1e8d4616a4b16c67f967548e42571bdc8be048e9d297539829afacc3feb7092e2efa9a2ff890f1fb00d,0x35694b3fc6639c42af1092bad52748d0e958b0c502664b251c523ea007,0x8f54a1898bcfae262ca6a28eab1a82efb363a4ab6c5407be28ce45a1317128864b2ed30f6d1b2c80b7aae13f054b6dcac6aaa700d,0xa1c1f792e3a1ea6d81046b49e5cb8b25040eb58eed32c651c523ea007,0xee00a845791a98510f2ab20d40cad167fb8aa2ddd4b1eda62efe8a5102fe383c98a109a4cb765769f513b2800b,0xad1decf7868658ddc752f39e44f268659d687f646e50aa006,0x1aeed2cc54f88646df085271e9acb26b010fe7713e6aba4208b8a5f751806e927fbcb669afa94a584b391fc00b,0x1aedc8319cdc8d58c658157bfd07560d5bbab5c1ded9f4463e6a48b00403b4638c6d3d4e9998fbc44b35de800b,0x2779a71490e5d5e79d1f1615ea60a46f72094490372f6ecde650aa007,0x34bbe0ac36bd794822c5a54002270cf7df8069eadd1d82d5edb0aa007,0x8ffb53a7d6a2bafb2b248e112f23eadc097d226a0da34d947bac42e5edc52a8008,0x33c74bfc7028eb292ff952ea1a88f1d1cb408b112d4d79af6ed80a007,0x33c74bfc7028eb2940d9234466806a4eea32ce15481c8611b4d80a007,0xb4110301d3cae910c09f4810c10c2292d3a41b427af54e84fac57fdef8f3771fc8267f93b8908263f250ee36e3ecaabe48385eb620660d00e,0xb411013723c5a4fe681c6c5e7dca2649d527ed211c3860c1620b23bbf9fbdd41e98abb6257e2fd9bb1db4ee0648b1e2ba1d0377445e58900e,0xb55caacb828514e44ead6ac6442a116c1aa41f9554b613cefc4309129a312d6db07bb96a9e6cc47c6616ca0cc1f85a8d239bf201fd57fb00e,0x28ba78eba2925e5718f2ec609a8f7be7ba3e9ab7b0a5cb11b4d80a007,0x2d556f3db389f57c8127f3d98af07f899094e827be1a43da70a0f7bb3e2eca36f61cd2cf4d2001d844cacdb122b5f7925a1404eb3d54cc00e,0xcf3e10e655a07ab13677220a3cc50660c83206869175514b2d80a007]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem sOk1 : checkListFrom checkS1Item 292 sC1 = true := by decide +kernel
private def sC2 : List ℕ := [0x95b2f18ff25d0459996cd0f666d41a30e52e4ec8aa00cc2c038d3eb96a5a3f7ee7c9b7fa12d7ccd9c4b2b256748c9947dfb16400d,0x95b239cf8841251dfef2e6064ee9a814ec187d90d457e020569e5327786e4f09ebfddbe7850873b36fe3c85a0cac706effb16700d,0x33051aa2bc4ffea17e3bba172530f748403ef4de420fb1a14fb168007,0xcb6e340848333ecb92e047d3c3a85314ee97b491aae08ae52a7f35a42ba8a008,0xd5436e9df21296c1b328ed5819527d1437a8ac21c8b5b8632380a007,0x95e2421a6dbbe3eaea485469135b10177a7bee1aa8508c1d4da9783be7e5bf5e18cfcde1a0fecfdebdc9342cca2c31845ff63800d,0x95e23007811861e59bc4d951c17a6539b31c604026aa6d07c71404bba282ac122dabbcd6ddedade38083a99b2ce551affc708c00d,0x6d849d5993877e2252ed3a14d0eee623ee2f9489892b7fff300ce335eaa64714610f2c53ee7c139651ec0f0703b4c531a069e700d,0x92d397e677052cf94a8f5c5d17bc7d4f5fc905519e740ecb817643007,0xcf7337a2bb0f0b58883da575d0ac1bc1673f49ecb1639fda3bdeaa9404cbcac93fc1ccd431de04211dfdedec500b,0xcf73484dff409cf08b126e90707eebd8ea7f4f6a4f375b0664abccb5ce15eb7bc8facdc2677acceea855edec700b,0xf952fe1e40faeef6cd4418c1f5a021388c680d921758b237b44edec8007,0x34d9a3dc887cc702147c9afcb30887acc88d36b192211d525c4f888546e1a2896d22f0e2cb328677502a5cdec300b,0x34d9a43d843815f41378015c6aac223febafa51eaa9226a32576065421bdd59381e0660d8a3bfb8b613b795ec300b,0x49def6d2694cd7c52c00038349343233d192740c171a428e13ef2c9c13ae2062008,0x291068bd0f1b9ac3afaddf4f6510f3e10b169cb8e1e48d5f30beadc396b6b5ffc14517ce35c2ec1747a92a047e882d749eb2ece861900d,0x2e626843b7c42e35f3398eb5b0d97375111aa487a1b04869384fa2c66e7607cd8a43ef64accf0e859500a,0xe35d631fd1fb1bbdd3e8406456b9eac1454fff7b4ff9aa23cd926b8f3651040f4062048be430c7de200a,0xe35e1df3de7e7ccc23f931837af4a359e71e617b982acf8d1f5dfa4225738372239699cf86c61bde200a,0x2c4505277be29184b1f5176f413b8166a7da0007bafc8c4dd75e474058413ec09ecc79d444de7c168700a,0x930c1f4c3ef691e2e8f2e7763842994c770f5a691520e2cdb67562007,0x3ed7149b8dea14d3472c1ef78106d32db1bf7145fc1d3bcc1e756af76cb63c4ef40bc258bc7773266743bc4bc03141708b00c,0x9c425b4968e49113849666b2c79577dab00f96541b36e7c141708b007,0x1060a36685a5b5c3164586f2b4f8708a090abb89e63a8ac8e66503d48007,0xd00739321f5dbaff608013fbfc920f4835fba999430f8904203e3a59ce317f5e5006e0624009,0x2c4508a83e79b97ac74c2e00c1b1a95808d9b68217b3acdaddd82f28d1a958d937e5a5fe1a60a2380400a,0xe40c95f678a1336669cd4097d98fa2d1c18996eed4ab4871d49e48ea227656b2e8e26c192eafd3042ed43168700b,0x33cf843995681eac4d9dc8828f314198033953d88ffd82ba72d80a007,0x69c85de1742a81a9d14308bff1183f3b673287303c06b5ea1384c2d32dacffdc42ae34742d37c848b8f16400b,0x95b2f00e5ea4b983d2cf6c4b33c438583711b0c3b695a6de9ac8d33b358a4debbb597d1ed7af8bcc07c7310bc7ed2afb6b916500d,0x256c8e73e21049477fbcb98193ba6a053b061f643515f80815a794c9dd7c661657279a98381245fe9087c23676a85737850eee700d,0x662d7641d2b256230db387353fda26002816d787e10c25de7bff8126380c1125da8cf5a78bbfc2cdb38ee800b,0xce16235d19492a9a5554b9973473ed776214a2668cf5c12fd4b80a007,0x338588d746524aa66f368a4d75c1475f2a29078da50e339aa2380a007,0x338588d746524aa6962592541e563506cd91ac3470a10c9062380a007,0x95e2421a6dbbe3eaea485469135b10177a7bee1aa8508c1d4da9783be7e5bf5e18cfcde1a0fecfdeb7c79d46dd2c78d58e98b800d,0xb24dc1d2c590f4a90d5bd4a6c851dc0ba70501a3cce401d6fbda4ca6683658e68f04316bd55bac57ae2a2aac9cf1660aed0695f5e1d5b500e,0xb24dae1d355707df3fbc63fde45b2372b4a623c36fd6868e8d4b9e0b22697ecf4088efdd534a52129641f986601bbf8a4ea93eb407508d00e,0x2b0121dd3c4bbae1880a7cf934126ee759495a9d99faf44a8b8c749ea3871deb369ec6978014dca3d5ae1da5947b03c1c3106e76b96c6700e,0x2c08cbc2295f2b725cdf69c6a3d49b0a7b7afa39c7f585046d673698064107c617b73889191bfc5ec300a,0xf148c23b59467ace5ae1bfcf41cf03f621e2b6dffd5fe5dac52cf450831af28f1afae1ef6a72c5ec300a,0xfd3bdfc3392debf8b66340a6b1f7001fd74f8caf048c12ef7c06651d83d577e4bb8b3c378880fa62400a,0xddbb10c135285a3d61e614c5f67b1586590e4df8a4b5b48374429a6a20b92fdd3b241fea2f47dd32b042ff433bbcc0e9b2c5e1c1b3af0c199098464d242ab08f,0x2160d0f6f8c10f2c61e3e9ae9c8973d85137c70058327b9c24ffbc95740b4a94f65b623d9e3454bab1760b2b8c2ce7544b3fc9d9ce86ecf4dfbb963f9edcf476cb75a2090,0x4ef23e0507015a407d31cd76f6a20026b65976b46d7931ef1329c064fe76b4bc36f4f8f9db6520ec2af09220efe88871f7f091aa631274139b960304d75a208f,0xec6454d625acae6f5eed17b1c76d42b1dc8559d5673ee7a809c759f2e8ebad5e55b6b1563023353188635f270e4ce39875935f8981e7a002f3bc5650f203f08f,0x81be0d5f1035fc1ad4656a6d3a1d081ec79b3376c2d9c227efa2b3af117766123c8,0x439b75a7bb0b70dc71569195c658b2062757624c2caad73b1fb4fe8c150c39575a72c5ec3009,0x2494271aee451768eaa9bee1364a48bd6f990d9e87d69f2e57be58f4305f2752ddb92a5b15d71ea6793c1b56dabbe54624280b144b6555c431146442283ff0962d7512090,0xf5b51646dbbeb0b471c49ae8b459c307e1451f5e8c73687472252356caea6581935b9be13b450033c4e93866de5928d656f682fe4da115b8add83bcc7acff08f,0x37bce5669e3ae475e526f5a040df301f6271a712b9abc3954afb56eaf75f9590b008,0x81be0cdb850cceb4d0d5d584aba3b38ec42f526b8d56264035c873b0c38f32823c8,0x1a039a00e9dc0d2bfce9714452cac13f1fa33fec5a3190000cce67c101f2f60a738a7f70bcac0316726f93681ba36345e1d2b08c,0xf1478df71157bcc7fa7627536508ceda2370ade876589aa81dee2512f3b3141d99f1513c24129590b00a,0x2c61f613f07eeb0376d664b9cbc058f6a05be5c43a4868b1c40c6daa8063d48de62223771cb639590b00a,0x15fc3d746f9afd00bb4a9d39423029b9605729cc5330448f3463d9a7fbbea3880ab3c182009,0xc00194e4db8ee61f58a74c947ab5e10c39d79c5393663172b5cf4554674a893f75e9c6d65133da5f65857f42ca34211f0200c,0x13184c7b2df88ea0f25a37ab53f4ecb52aa4d0668c164411fec9b0dec4e2e5bab4c334014c0a1f809e99b65f0200b,0x9efee01ab33f66499beb6cd97f19907f8f2beb2d790ac35239607a15d8ff02008,0x34cc59a9a9d2afbc394bb40b7947d0cf80af0db8439a58b3907b033c9817ad9697cdf79a36892ebf063c2c95b500b,0x4392d6467d47899ff47501f4bf511628e2a742d82de6b17e15d52e59500688bdc41ff09e7009,0xf91b687a752cf7aed3647dc80dee872b5b0c5adece90fab655f80d1612e66a6e1acb54bcfc8e0790b00a,0x100b72213ebe9aee2f167ede65d560fc971112fb4c28fbc75af67f0d321ba7be978ede4f60c33a968700a,0x67d907b7c021826827ff6195fea1ade3a7481a1a6c0e55ea5b86e93e9e74b6089069727441965265db61094bc063a0d904fa08c,0x628bac935dce302db149e628527bde9f3612a90aa559843946e5f7bb164656423c8,0x41e5de8ce6930dfe8ea48924706d4742941afde70f26b32dab0a5f02007,0x13160510db3234e9ce1bdd963fc6cdabe0937988ccebcbe90337c858539418cc96ccfa3df2159aadfa57fe7f0200b,0x18a11a491130affefe8f9018fa011da605a121e6fb893e9bf6d17d9199b65f02008,0x9efee01ab33f66499beb6cd97f19907f8f2beb2d790ac35239607a15d8ff02008,0x42e3a820ecb932bc00d9469c8b41c28229df0abf46bb90382becfb55f0180f3ad585f7fafb74aa42e6e28362c1e411f63800c,0x38b1b7ad6cec7d5268d8a4c3e5676e355be3612acde424a47e86e894b0d49bd632c4fd2bd55bc708c00a,0xe508e37af05deaf05837e1028362cddbcf23c0dc248b507490d6621a8deb5be80b2eeea7823261411ab7189e700b,0x765a93fe8f3c7835608008cd3b9bab789c4c8512228d7cea9c84dd6f15dc36cd85eacd7b1d73227e800a,0x2ab71f268befda839f719475c56c805177c86f7ceaff04cb3d23ea007,0x21801964ad5c34920837bb0905b47068c74855d2a5f03ea006,0x5f3b6ee6e582333b01c8466f0c85e3da47ca266fd16c7e99d14f0daa944f7bdec47762d4091b0c3d1300a,0x8bdef86cc98ec2ef0a416fffe63b0100315186e8e07beffd556aede9b0d8c2fb34e7489c2009,0xd604aa8b3614dcbe531758add5721255ec85b1665fd1e5c7afa142007,0x5963f3bc7957cd4468c40de7e4988c6188673a46575dcb7bfcd04867007,0x169bdd81f4e2cd143c3e27c2a1c26f2d32af5abe8b0ff0dba5dbf3b6cf1f7b0dfd0916b683cb76700a]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem sOk2 : checkListFrom checkS1Item 372 sC2 = true := by decide +kernel
private def sC3 : List ℕ := [0xb398a8406caf019f8a881b613dbd896591c9e985d0ec672caf0f4f43e02a6a546dc2746a9a49bcb0dfc06504ced3ad0c11b35ab066576700e,0x9a909abdcf6b0df68943ca7f5136f10eab6a590bad21c3884d23ea007,0x1fecebf5871ebed3794b760fc09c2e97a3ab1d2b5fef71b54d2df9df9ced8f3af4c4f9a2f7fcee800a,0x972e30a75a9840701f65040fe57b8456521d3582eab814e2a5da59e2179bafea55b6c1b14dd525859607763884f529a83e5ebb00d,0xcdf1346011121f9cd821cf7933b3a984db680aa932b04fc17403ea007,0xb3d8a29f976fd17df64e351fe07306ad9f7e8b5fa854b0d2b4969f4b26f7b6ea964d7dc944afa6b5e5c32755df9ae02afde6ee7067fe3700e,0x337c4d18044487e70fe9d1668727e6e0ef93a923a04bbd302f03ea007,0xaed82db57d8ab00a5efce5de882112122d43c91af4a167006,0x3c01cfeae0182512b550c9f55a1eec53c8b0b3c56355c15a9c73281cec4f3a3d58f041ff6d70abb4b27946800b,0x3548a44d1e909d5714035a44476016e91df0fb950bda3d4acd066a007,0x46f4f88bde6e62e7bfa0af13e94003a9b8ca4d1fc26f599a67d582b8a5e84afe32eed3d13009,0x37c348040d17083a373f569377c0c04fc079a02345d3a087004876e0dfbf8fec7008,0x3e5d8c10ed0ae7d8696dd46f262555857fe1b7c830a64010bdaf9b55fd4640f58bfa81ccd025bbd4700a,0xb3b248317aa5c6b1af606840ca7a3b685aee5629d86546f6b24b99a62bc9c43333bada624fa6d3c5a8a45ab32e97a414f77367366025d6474c4da7ae65a73f623e27befa14f393091,0x2146c95833af92e94659560c01d309d30f1038a3f1f62a59dfa4ecaa5d8307eecf38021c56b4219e4839501b1c3b5f61681f9784b9e76d1f8146e2b8b6423dfe0e4512090,0x8d5ffaa15729893aef9898fce923c00af04d105a42ca538c9de5704715d366963c8,0x510101472c24f3eab53b57fdcff6075d9f3d1437ee51fc07545c996890289468713c4bd9efbb6996f4a8a5e257ad8697ae867a40a4f38f9b1745308e,0x20ddb5f5834ce0e1f0277cec1421f4871ccceef57687768006,0xcf3e10e435906ef980d2ddbf0da44206c2ca3649ee54930caba8a007,0x91a028d87655dbb1378bf5da01742912a2380a005,0x4aee34333df2040e6fb8ef9f44fd35e21d4ae85711132b5ebd9513b88e07d22ea216978009,0x34d227a0ce294b0519348f38536314b5d0999595395c133a3297e4007,0xb51caec7dfcdf36badab2f6f79f4693f9c7784585465c627b5949f94f7e7f29ecfb8fc0825d006be33bd5d04f62e15c0277aa4bc88f76800e,0x2b8d6d8b0b7b6a88442e65147a0304dd7c879d65841a7e006,0x9757086b19eef141cef212798503e508980b468b649b817c45c3e804ba5126e04e5d3d06ab72dcbaaef60a63586aeac81fb47800d,0xcf3e08638571131bcebfe705b3b4b4a9256167816d5f7cf4dda7e007,0xce161973c341d41f07f84d0402bd81129c534797ddcd33e7777fe007,0xb285309ea1a2becaf9e51f2174791dec73d4dd6a84f6f9024cbf51b4964bb9511f845499603f39f27afedb0c12d8309c0fafe1f443c8f500e,0x2ca115f45bbde7c0a1ec0e829723ec201826becd3e502aa398163155a5bc504aa1397bd3f996cefe7eda245893f463a92a22c8749ff7e500e,0xe1d91be14d76b0766a97ef5c52a283a9d66c49c2e5592f051a046d739236385de4c845aaed3957a30fae1e800b,0x975cc9716ffcd5f2943ca88298727c1e5e33481942fb5838844ceae6457f1a05be48ca20ca11041903748b0bf0b19f8f3fb47b00d,0xb3979724e87edea7cf8de599e369b3a125f6402583e66a006,0x25d73203ff7a4f00fce06db96a68fb45efa643252e4b9d81b893b19a2c0928a89a9e4e32827322f776e24598162ee0de6f1717700d,0xd5a52cff198e710abc424b0b679493800e58c8f4644f0a5025a3ea007,0x6b7880cc1ce8a0e2fb34e2ac674469eadd1d82d5ef23ea006,0x9a909b73336daa5b32e5ab00694ee681067cae7db8d87f646e50aa007,0x35cad89020ec4db45c89aafb01ebb91780ee2b2f53f069618fb47c007,0x84bb9f009e91422880f85dc3f6a1c0f2ca9457a182732a006,0x6af45bfe274b405026e90712ae392b886a63ddfdfc58bc8a2e027869c3b4e9860d1be71e8c014c8a5e517800b,0x1a09031442c32fd4fc57a2db1478ee15c706a59701889e420a3e6963c2d1e1fd5f4bb0aa64b6fbd2732a00b,0x2ac05ae5ce14e6396de3989145cc6f40235d32f4e8daf202eba8a007,0x975d9344c29aa206d0c9894a16495420af1f768417fe4b1ce344ed2838abdd04322c229be250ee36e3ecaabea3450842c4060d00d,0xf529bedb45208a9e36c497e2409e9f219240466522c7791147d846492b7fe008,0x338586b71a4a73aefb18a94e57ca8d9ed4b49014a8cdd91bf237fe007,0x3a2855130d132d817e6aaf7cf628646dfa2526a7a83df823fea3b737e8f2417a868cff6536cfffec800a,0x931e96f7d95064ce1616cb9728193441660b9765ff728f84619da3007,0xd65a22e4fdb46b0b64a6fa936bce8f47038ba885be8bb60c2d8795eba78ff0618008,0x4a2fa7cde87fa1eb2e0bc9e64619655db5a63ebac1c4fa2c15f540357fc9c062008,0xf9f50987347bf1e3c6ea9f5d0ec81dd94f5f268b67c4804ab8472733e25a6b5a36a9c1ea75f2f1de200a,0x930c1f4c06c2f10fbe289c5e5d9062565f08e8b32148e30db67562007,0x100b5cafd50547a75e77f6624c59050f56b20e31652275b553e5f7444752c89d407ec94e5095519da300a,0x173dd21fe98ad3546cf8411ee312363e5f1db1736eb324a1f6e5e202a2c6a8205214d09ae25d17e643ef376af7f40d8283ff85d98763a08d,0x903d69b8a73b528f3e8c5782491238a9e3b74fd55668e96c7a814c22a3ff06363c8,0x2ce660ac8525365f5ce92da24a5980288a1845742714ecad5564d49864b3aaa0333eb38bf3c45bd49e61dfecaa20493cb98b1928fdd9e400e,0x33dcd83f8242692e0848af5af79c9a42325c5489828adeafd1ca67ee341efa77125f23909bebeb76cecae7fec400b,0x96f91f16892b7c2e1ee5e4588651f6fafa9b5ef3fdbf169740a0b8c8165d1be611b11a8c6a0db5962feaf21df23162226dd9e400d,0x504ebb3c3db2d8771ad0ab4945e0ced6c17088dc38cf8dada81c1246c87706319cb65e796a0f0e35dcd4818a92e902c7e0da7ec6f6b4906e29ea74645805b08f,0x4ee88f8e837e8a27231558544160318eaae1357992a872ae002aa76529fdb76a7d0b003c88399d9f29440d7f033eaa150a521fc06a755940a28c3ffc7804f08f,0xfe2d454a50405d0668e64d3d4e609923ebaab545802750f6d2c1d797b26b0c8d186dc7074cb08c66300a,0x34d2f8e9f0099305ce5486eafbd3735a9f42fc60b06624d94ce53bd4fa8df3702cb371caa9f4fbd4b04ae6576400b,0x35b4171a67bbe9d1f667f5639a2fd9df81385689df25209603a3e3049f78ec663008,0x901e463f9e5d76fec1662b7a8c4aec9854e4ddcfd108a4f662079e07f7572eba64f24f8590d1610318308a,0x15c4d1b2fb18fcac851f40529b1c68c20af333c9a9da54500b6c2d764007,0xf9335a365dab50fee6de17d546a11779f7fa23dc9a195bd9dc07d764007,0x201a2ce3ce8c1706ac31a25191c712c24d6a1779738ea4e999cf3ab36342a6fc462bf4bc7634c0f7ea00a,0x251b8881533d573f714b824fb507b7869a4221570f52e613bd0fa245c4cc4206a008,0x94020bb7cb2f973d40fca5e226c3b004f96823adb0b56d599e9b9878682e152097e21436e7081cabb40dba4134a8e79ef90f5aa02439828862bf1989267e208f,0x901fa54831647ca2537f78265e1cfbea048f0ec724b0d575a1f277af5bdec9d43c8,0x111baf7cd4705cde145a76e966a5c640e2e096eb27fd1be76c80809e4cc5ee8df5d3e2dfa85f18ab504e3261ee7e729be20e3fd398577a8d7b14e208e,0x931a2fc726dcf2c4d3af067c65ab7062b1602ba99ea44e38f23e3ccd4dfcff775e99695ce6e85f76eb0544675cae3a484bd679aa9c8c3fe9fdbb740e5db1608f,0x3bcb125e1adbcba76a385bb3515efff233504701aaec376864998c09da74c7556008,0x3955a65a1d8b9d111b9399c5c11594be581bad23e40aee7de3d03a2c8d34d3ed250de027161d97c22bf4165bdd09143ad49208c,0x252b224133d18e6290ddaa9f1cac7f6ac72818fded93cf6db947f9cf1737b996842c41ea9f3eaf1b087518059c89f77883d4fab05a96a08d,0x758e6024152c7f2358ae92b2af000728a98f94a313b9d6276fdc915d2e74c7556008,0x176a517b6ebd7fb9feb2aec4fb5f681a43d88d4a699205094dbc63db3cb36214b11cc6ee761bbc755600a,0x68dbdd05449842a8194681d12467ec6e8452c4264cfc18fd09654bf21fa3a870ac37065fb7ccd430a57080685994fe14915d6ee430ec8e15ec128e158c77016de9a8546352bb135bea3212861a5112e06e998de998df401f65894ab681d8e45e8322e53f83b438873ff6d17fa2cb59a,0x10f78474f742e589aa8009e678bdc8319e615862a1a122276eec67ef94c9389446aff81ec269c466cbbdb9ac2cfdd3f8b1de2ff27ef2e8c3161064a08e,0x4788ba297aa0cc0c18b77d7ad4b87f311ce38eb7242585d770020b0fb2d0b37c572c5321e40fe69b7a58ea78adf644224fcfc8208f21a9b834fd097f70473133b606fe090,0x292abca644205845113ada3869f5605d5b7070160b14ba43c2fa6bdebd39a8e4845f165759423d811502ebed0f3e8c9663fa6b6d155088326b49cebd8921ea0140d6fe2f8d40429b5cd42f087584d97d3a8a9c90c45bf35da2293ff90afe3f43b8d0bc6983e663b2ec4cbb29b09d52f2340f1afed160b59c,0x6c2b565fed059bd40a892dd222f02ea1f2f094e034fd4a765113b6bb41009bd28ecc213c8e1dd1eb277526cee3a5e8e92275f23412ea48fda7e226916ff1d0cb9fdfc6090]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem sOk3 : checkListFrom checkS1Item 452 sC3 = true := by decide +kernel
private def sC4 : List ℕ := [0x29cc27ea81c6c69f8d334c8511cbe42e996a77bd541aa35539baa9dc05161cf584ac84e9d7b6cb72a513625c56f017d622fc608c,0x1677362ad2f2688719d0b310fa7012935297b00588086658322d0a55294c274aff72b15a9bc87d3855664b96bcb8ac6f72e6acea3a34f73f56067a08e,0xae644a6d959cd2a4a935ed4fa1c80c80a25288569602580a74f9310e175cad226b03d4b90e1faff0200a,0xab4d252c5c265a30d477c87d02c0a2c97cc8bd9fd5046ac3122bd2e78b32d344ae41acae4d34c45cac270aff0200b,0xc2699815ad5fcc4517bcdaf981c0b7fae63df6004a9ffc7053bc2b00180e2049e8b3af9488d0305c8d06615ee9971d5f725c6986c6eb0a7f58ca5a57033f7701581af8d3796fba091,0x7231f71014ecd5cd26d5fb855eaffacc52dda1d88684ecc5c1c80bbe0d484bd42df8947b3a5b37956aa70aff0200b,0xb7f54de45ba7dc297a5508d27fa08ece6998e6f1981f1be24198004a73d54a4e7b9bb8a7e0c2e5aa102d6898abec1ca4da6e31d095ba08d,0xe558db0486afa4b17d1c144808f95bf035af587cef3539a3ec43ddbc4287d0e693a8bf73087da7e77e32479ca865cf69966e08c,0xae644a6d959cd4122883dceb2ff06836bbcb8593c0060f083006720ba65488b75282520600d977f0200a,0x61b4bd810ae07b2cccab0063d0fb28819e4d3b7c4fabc1a80dce0bb294b97654d87177f02009,0x22f54a09261f24855efcc4b47b1ced1da3566b2bcd777aef2bd240f9e7512d87d496677f02009,0x3d5dc2acac88341b69af78eb2ab5f3dcd3c6ad0368c3c7a7dd0d56c4b007,0x1a8de37a6c100e79461e1b151b5baafd86e5fd8ac0839b4748e69969a87bfbe12bab891ab2009,0x10a642662623ba70620a74aaf7e859767737e15e3f5e93d7b6691b4c506864e4cbe1053c012723a0c7bef03378fc04d073c0787606f6903641b92e08e,0xd46bbc0d8551472f3d7b2e1772b0a60c47a81c89769d458b87de190ec009cee9697afa142009,0x192380b40260b0a5ae3c3e475144e960f7dba2e3e0faba0c473c6,0x8b6e17ed55a9f0b62e094093270bed0d22d3006060ccd6abe6a9bcd78847ec1f637efa142009,0x5672c7e5a98af606843f68b2ad6858ffbcb7c6df16d9ff37a225767007,0x3917f414dfe53e0705f150052f5ff7100fc7ee81f682b4126aabdb040ed99dfa7804ac7f9e2a55188212bb0ded52f524205d76700d,0x2025b8e8f72e9297b37f6b9209e090f9db0cd2e5d2f3acbaed682474e68792cc09fca7237fef269cfb6a3b6b8e8f08b,0x25001cf6e7d7048df9e25328a7e5662a007298f9f60b4b2713a018d0ece1105f3a3edcaee7009,0x9a429bb5352720ebc75991f43d5f9a7a28ed9a6af1ea73ef9fc437ecc53daee7008,0x272ff98240f9e0bb15bea6ec492918c752d9f6510f8f7ca814d9cd254bf69ec4b008,0x142ab8e1ecdeb9767c730cb0cae30078f9d348238d87b3eccd43fdea4180d5647008,0x13ec366f14c6cfd16113df559837b74da5428b40acaf6c91bc450cd2d480073b68b0843d47009,0xe6ec784bd07d41fe7f27c57403e8c499dd5954c2b6c2318a7e2d7fc1207ccd0594249ce8948a5846d556c5f37b6a6494929208c,0x8ae93ababcaaebbaf73e41438d4c5fec106d874bc29651038af1db7bb26857563c8,0x1edb165939441d39ac5d1b1235c5d31bbb3b46e31bdacd512c7e1168c1f7313bbf175f235c4f119e0264daf1c45e51c3bac6b87508b159f1dd2a7708e,0x3b4b3a3360a9bb7ee1619397fe20a227ba2e4806a0c745ba1d3ab10443b60b88b5ae071561d6965444eb4d59b62f08b,0x1ce2f44c4ddeafb6df572b35783c8e91b1a718ee5bab9838bedb613c887f381602a6596b4b895343eef0bc0fc2a308b,0x7c3895ad1a921dac878695f51f8ff4c519abac26521edb11a006d4f261e19a6ed357e66fa8ae1845b5f9e48561253ad141bd014dd9acffab7ae9208e,0x3f4668fa7c15836c8fa873f62fdbed9e5823a55dba302f7a817f2dac520b05fb1a70fd29a044ed79bb3c7c8a4344efbd42bd598a2b7922472d67a08e,0x10fa72f3c4d5ad6b8c5b5c4ad9ac0c1836ce7ed18ff96f8a965ca5063a9878ba35f815f4759ed439f1bcb9646c907fde34a7f0dde0d67a08d,0x12b64eecce3b4e2857171b6df7a4d700f82a52401b0645f117c1f4f9502daadbe2e875dc273347438d11555cb0c2a54d42097d89d6c36b481be656aaa4d67a08f,0xb0e6816cb62a4cf386988510ccfa3a1b860bf982c728282b5332763bad7fbcf3bdb17d4152c3041bbdf934bcbaac91f65dc9c25250e06369e86fb08e,0x1520ec4954ec8af3028710ab912bea0d44f04fbc46b5d23990cd265de0284034763b3a306ac6a00a,0x3f14db2c51b18561c8bd816364a580b7dfc49eb387ad078d9ff680a81629ea008,0x212d2d80bd4f022d0e93fd8d208a8cc2a6283f559ce09ea006,0x1aa42faa483834397b87cd80460b92be3ec02382f27e4ebf4d31f4034763b3a306ac6a009,0x23b3d518d8b8f1f2e63bd73b89feb252c2f8c014efacaf52529ea6a98f134e0f8008,0x6f3e64c6f261bbf87977f9d2419e81dd8eaa23b9449eea9f239b56fd362071cf10c409d56eaf69c4e28776800b,0x157065b20510050aae64207c41a36917575c27356c55cc1641dffb9b264279ccc7f355c8dd06130caba8a00b,0x120598fb950349108c94454763cd67202a0899554035ece9053292024b746280a752e3e091a8a00a,0x9610dae48320796d4978ff176586083e829e36600d1eddea39fcb231475744b824c16d095a5b5361ae136738e2bd1c3dd7cbf800d,0x34d227a0ce8db3e306824ba2db2f1bdf3d28a0bf3b3a1dfb8797e4007,0xb2853078684cf91ec7da377d44339e3bb3f52ee7bd11e532008fa8c3e886d570012fd91e55304973afca8164c49f03fc9f0729f5e348f500e,0x2ca115eacd687655956954998b128c33e82ed32c8c56e5af850a47197a4b175259bc8c637d4a22aa13d31195d27dbdba468f1d223f77e500e,0x33e94c2e2c7bee546c3b06eb1d38b7d7438499fda2242dcf1515ceddd35fde7ff01e05ea5df8e48f087ba8920300b,0x4fd9853ec3d7f6c91c213b0441d4f96707c621a8e0effb4be99787efbf57cbf8008,0xea8e2abb749f817150403a95a6e952802d0f298868a85dda20d54dcb9fe1b1e9688d9c905621be0f800a,0x29fbcbdcebf750f1b0db97f72dab0e618ec22e0b6d4c6a006,0x31f1b8d0233b596c4cc6f3433d75561f213de8007dafba147ee9ea007,0x333a899878b959faa13c635e2862c92221bde8007dae0a401b69ea007,0xc7c6e3408ced65b1331bcd0cf5d5587c84f7a0012af5048084c6a007,0x13caefc58b0cc332561fe84fa23f5d8c310306c27875a0db87fc0f6d846b1394abd7fc768e0a89334a9ea00b,0x11e0a7975cb002e6759371a5a1e575958617472030be6f1de9e7b78347ae7fec8008,0xc9235f8b8360b5f814c7deb90be82bfbf3446ce69bd220811f94b477007,0x32c940a27a6f247f6b4bae9c11695af0c3f44a0632be7121fbda9e645800a2d0174408e2b5a16f8265ad6ca06a00b,0x931d93758f2204a4c6c6e6f55b7c1b94ea56b3f0bc345442cc37ea007,0x39135667a097589a58bfa2f7613a3f22ff34e9471c9e1cc4a411bb5ff33d29c08bd82da90b729a06e00a,0x11030286dcca5ba9636902a324cbc1b39215d5c9efe3a1e9fde482608007,0xce162334023bc3a775ff23a78e1d5881dec93bee625e418ee2d80a007,0xc9c6dac9bc1dbc5da8975de87619e76e8ef1aa87abe597cd309b22fea8edac41c8fb97a2d03376600a,0x6bfc3034f52608d4637b402877af57bec5b8bc20f5e376223c0b992b31f1a37bb38f49d9e5aca207b30d52f524205d76700c,0xada5648a6865024ec7514293674ec293ae165b6d63a189d8cb603528ee9723511d7687768009,0x1251a84ca1ef00b7098130b4d2f41e060190711cf09e3b8670d55cb7bc40fcd8ab380a009,0xce16227d339030f7cf67ede0b9a7288fa7b40f7f526b8570e8580a007,0x3385887d1cd84a0fa0411b72ca9626f5fb44ce3f4bb9294814d80a007,0x6a0a44fd0c389478cd80ea52ec1fd2016dc2e73a180e35d247d672303ee1202f272773c987947be5900bf800b,0x9610d962ef682e9782db9a6c32762665d481985b19b3b89cd2f42d1de908e2a5c6b76a3b7708e07161c826b6e12c7853f08b7400d,0x6a09c3252d153ec2c9e8fed8b2f3c1ac5f579b15264e3312eecf670a7012dad9b97744c1843de07f8cd7e400b,0x961011113082ad590cec1e4fe3e672f1d19e4ce02c324a84615fe71b4096449fe37f906bee9ac544fbbf1f3a93c3b417d217e600d,0x1004cb3b64656511644048347f167d4e75d2d0c82e8c7e9e7eda23b04208cafced8929bc4ece1fc97700a,0x101bf675e0871749030122b2e93c269a3ff45054996e8be798587e758bb0d2ab5de925d22c679231f700a,0xfc6ce06418a08ab4fa4381089ac613a59bcc12eaffc7aae34ab3348968b6f15dccc7d146a0e1ffd9900a,0x81af96f55f14d11bbc944de915aef24719e2cefec829e165d6a3b9b98ae9d0363c8,0x95a3d9bf010486ab3087686e17b0c38b4624650252caa01111f53ea4a4423097084406215a50a0df68eb64ee7dbb39a7c9c4a5bf34ef903eef0a0235242ff08f,0x43039f0b032b9976bea65b704f35cb95453f8c2aa2d19e441859f4704cb46009dfe4295e7009,0x3b3470ea28aa8734f7aa4a2a50a972a73e4085ad0251f351603d161da535654bca06c1285fae6576800a,0x4fd9852dafebd3c1020b27ba170c6ef573da01410127552bdb446658ecee77d6008]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem sOk4 : checkListFrom checkS1Item 532 sC4 = true := by decide +kernel
private def sC5 : List ℕ := [0x600666de2d91c4222a8cdad774db5b88c9888b820456edb18fadf548a13d028e59384f56009,0xec4ec2b3c2b939f237c3e475938c4c2344e3a2d98784467e6aeced2a1672c55850d68e06a4ea9f55600a,0x9ff48c169492b367d2c2d91d96f0ec4183fcaa5c8c880d100ad0ae85130cd6008,0x3b146bd2839da89f434e0367541c0cda738306914076cbdf37de438a2da86c75347b34f9366ec556600a,0x840482dc7670996db220edf647fd41b1729c6d076c8ec9c728dd895628e8cb8837c15d767009,0x571346cbec63f2b211792b313e3cc62a8069cce8f7e54500b6c2d768007,0x597eaf41347344bdaad789c11b86ca1ea6b397fbdc6393d3a1d3d556007,0x10c60e2c837e3a26ab094bb7fbe1bda069ce70605e13073e16196ecd6007,0xec4b1c8f8427c4b4583ce50660d803e5778ed01f7bf184c8156a887ba9c0745142bdeee4a0084755600a,0x9ff48c169492b367d2c2d91d96f0ec4183fcaa5c8c880d100ad0ae85130cd6008,0x22fc0846a09abd7241535be7dde8442ac1b57e4a0ef1ca16ccdbbf460597bfd634926d846096e5f013fabfc77500b,0x127fb49b5748fcf1cba219008aa9b51d303ec3b6c06116441b6aa746bb721c3cd008,0x3ae59f74e12dc298f08ddc38bb1297b1c3b3a9b8f8cf69d494fb4bd12462a605e45677699d288d56500a,0x14b8a7d7c2762c1b8b05edf5fa42f435455e2aea2cdf3c5915bdd567007,0x8b4f7c64ea9ae2175ae39a5aaa4051dd408f2a03dd90740f6335f2c31a3b89343c8,0xeaa515486bb74b99ace18f5c33c09c1e6ea758d1562e28263086a9d592e2cf450f30df1b591f1f55600a,0x58cc52462cd6f0f2828a0ed2c384f11c28fbd0ae434075c6c4b09d4c4c2b1afd40153136ff1701f55600a,0xd4fd9d41b652e0ac74cb28148c02c4af666c597ecb99a6784d23ea007,0x1003cedb54a6f0e64684016a46ed523198b3d14430d2baf8f35997ab8a2af8cf6d4731683009,0x1663bd645afda6ff93cc01e8042613092f20662f7c683a5cf9e94f72705dededf50746cdf17168300a,0x13eff80d98609a5a2abadd65766156628dee42792819674552d97903007,0x49325c92ee8d34fcc6d59847e5f702ffdb69bef6d4731683006,0x83d40c367b8354d4ee2cf0da334a2965e37334d4d3e5b1c14dbda5f02007,0x81edbc52497e9ae367376adbc598e827ad21c388543009006,0x650cae17ac2fa368d90b8266007034df0d45d59b68a943009006,0x23d3057b0d000fc7f57a56e2c51c6bee1bcc0669dba8790c8be03009007,0x81edbc518da1568a3f957fbf606a9147ad123f69a56ee7006,0x80f190a7e9c76b18273022da642a590bad21c38818eee7006,0x4bbe809592ffe06c2b9fe42d164dc791601ad46b4af000cd73c6,0x16a9dc03c055bc73b3559f9b00576744ea15a28c24fe083f79e56ee7007,0x6cc6a0cd3d5982934dbb0c90356a0c7bf3426799669d02be5a0bf2b8986f99ab2008,0x915038e1287c451479d9ade7f7fda3e5a65b95dd92a692f54b49b2007,0x750584324460a02cb77fc48c1c76055fafc09ae254cb560fc8b085949b67cbd08008,0xbfbba0cd9c9f2ad7b1710b87c9bfc8118ec96898f6ab3efe55efc91b1e571119f69e59ab4009,0x1873e07b25f9fd92a2126f9cc26950cb95b22c57171c945a03dd9a3e8007,0xab10f57c150462db07d71495a1ff58936f6efcc53daf56988b1e45a63bd3b2873caa47debc4356c1e900a,0x6b64d50e15eba4c67fe48be1bfa2f2473a7df9958979b85872c3196d488591ab2008,0x36211617e29edae5c66066472d3a108c2ea6d412887683e3f2f28ce6fd872a1714363f477c18cb9ea832c60b8376e5ff3fc0ed9935104938545e5de957925208f,0x1ce8b5a7a30aa1a168f9cc0006ee8dd572512f62cbd3d7836f5d9b17cedf1ac8b98bb3135c37e94df5c73d126d1ed0d71c06a08c,0x1a49922f998f49670e8d23a5388d878bcc65695fd1423e8bebe03007007,0xbfcc0e6f7a33740d326ec807079a0688e498f7ec7fe4ceb7c7b57149ea2ff1d48be83007009,0x40772b8c75d870052f8ad22d416895448370c354d6f5da08d8b665f02007,0x9a909abdcf6b0df68943ca7f5136f10eab6a590bad21c3884d23ea007,0x4731995d7c9b7296ace33720f140280ea3bf06845558b4df44bfbf5123b7015caed3957a30fae1e800a,0x167a249258549f138484114771ed5d729baf9829ee6622c09dd71e411a49d6531ee9a2ff890f1fb00a,0xb410111f00d6104777425f39fc6d710b37ceae3b227847fabf05ab70cce33d856ac911b85b9529daf6363ba9ea406572a80a1d7890f17700e,0x16791341785b5364b1f73a5da702823c4ff8684827fd4f60c8fd80cc7e118ec3fbd1d5841d0bde700a,0xb40ffdb5e347aed60db8bdd971eaa5d7f74a7d35adf0ea1828772087aaa19e371a6f232407c562212c013785c985a6a62d93650aebe3cf00e,0xcdf133802b5925fa52354cdb409197749bf759f964101fa752e3ea007,0xb40785b1eb7cd03726d9e7221a86e4e95be91228637555473b9dd2cc1ee15dc6b6d2a0462e66b467b8574ac000b9e346d12d976bed9de700e,0x27ab4627e781ad18d941ed4bddfb2c1eadd1d82d5ef23ea006,0x137edb6e153304beb3a71a708a2ee77dbd741bab054324f3f60f62f69041ebd08008,0xb2f47bcadbd72718e1a234ef235903063d74c608532cb4364d2d3fac310b9497b008,0x2067eb97a051b53f775486e250b8e4c16afa2fde5fb2d1e5ce9343a2c360cccc506dcfc51f9e60e9184dc406c88828ae92d0d70ecb2f57d26cbf491087dcf3da7c0f96090,0x8d518abca4cb2092a79a43006e1849580c59e591dcb58af20541f88d8bebd0c63c8,0x35c1feefa3df49514444d964dec2c0f9e9d065aa218f0e9c1833066c6f168b07b008,0x101c2a5d5481cd8d70db04ecd4acd00a56c54f8b9e967d4036985f0b676ae33315705602812c0f3afb00a,0x240807dc8d978a10bcd21c8df278be21705d1c266a1887ef043d86e2285df79a47cc282c71b8ebb9a920844e3fd847459bff9b6dd660d30aeb0387dee614e1514b80a8090,0x195d9bdb8a7ac9162950350485e79c7e95e1b70babdbb39570f2eae0af2e8822f0bb7796630d7aad4d57843df6b3c8d097e9808c,0xf22c4e1734561c925c9bf6ed09cf5518941602bb613d426e5238cf8ad953992c87c64ac5f106128c48c9c6e1a19cb64ab335d23bd931fd1f3f0fa9c506e26008f,0x3bb32dbc0fc3526fbb3f9aeb4304358936fbc57041f9557a762014660528fa2bef1f9c62d67009,0x11bd6fc8ee410c5b994e13d9ef767e1509e946242bad4206b715d80dc7272772106b9e0167009,0x181eaf494b980f169a6dd669a7c11474a2e228db7cd786ef742c1943dab28a67d3505906dc74342eeaa5cb3bfd92208b,0x10e70b51c6edabd8b5f1818f33e87db89b798b7746722465ad8c0fde637eae4223c8,0x1a5d24ec36bd10e1232c4184f6fad5f2fd979fc34137519ec4a22d0c6ea6a8a3615df84689a836640c5ed1f082085af73f92408c,0xea7091feac8a1a2da1a02f60f0c4281f396080e135b37ef629c5ba97722fdbbae0c2dca4290e5e98300a,0x9f1efc18a822b83c208767014536139d89a72654cb8a7a3a4b69ea007,0x7acc0dd0733f59d94009188fc625f2b118fe5a738fac2620328ece2457a71e6d912ddb423c358c86a00a,0x1f43bdb744a6242751822c44ff24e33a9cf0e72f45e2be2e0760363d447cdf76dd3879d7a209e7a91f74c978b9749a700c,0x692013607ed910c04b71e06e3f476e60052372668c8ab13b832431d3b7918ca5cfa18c2d3646886b66ac2700b,0xc6d67205a636eba34929121d2b32879547a3bdb49c0374b3610fb235bbde80bc3dada374f66ac2700a,0x1d745bed8589e1981aaf07c0056d2f0c43fa4ff2a8c151c8c21f49a7007,0x45cdf1a49e45df1c5db38d106797c445cc5eea43b3b1c9b2933a4f1a7740fe8e4d0b97226009,0x25d29be20c66d8a5c10cf572a775ac423b3c3aa6005,0x8ae96b90c9b277c4e775f3345f05e32080984931e31757c87ea063ab91ad0a3b3c8,0x2f3009e33de49bde0a8b430e89bbee634cf762ede36df8678d4f9e00a3b2495460596545c7beac71a7e4a158d0f6886446e5ca7918f8a08d,0x42b48c0e78348e6461acf63565d17a5c37bb6d35d88106b6d5515a6438606891f41426f13f7f87cc8d9e816387192b07c0d0d8a0e87240fde3d92208e,0x556572b533690e4ab921e3c8ae0929d3fa10fc2cbcf37ceba8c9651493fc728e39935269e36fa5916b5a3c224ae6fcb19fd91dd1f0eb2518c9e54a6fde52837887e23a7e9dff876779c8bec98fb8243b31e30f03692a1639c3595,0x45a12e609c38d4492a1083abf5639c22f52f98e82676a693abe7239a3df96f074c464587ba007f483787bba2a2c27ee7616b07a8ca0f308d,0x12b22fc07be7ccc5e2dadde4cdcd3200908f8e4e503a75c06da4524b8f0028a53f2e69588455ac16f5324437c67518049c2d449dd13482fdaeea8098b2a0f308f]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem sOk5 : checkListFrom checkS1Item 612 sC5 = true := by decide +kernel
private def sC6 : List ℕ := [0xf24555ff941a3489424a975d2592e05f9338fb89fd6bcd2cecdb275be6191e223134f24bd6bf00ab6bb825239bcdfc8d0039d0eb93350149f3ad2dcd81e9708f,0x198545924b2cb4ec007f3815e57c9a344201d81e6bce3d4a16bc3b91f62abf6fa6ee40ee5ac5f3e5a465bfbc499e69cd61e9708c,0x3532b815ae1e5e071671abe852ea9b3a559dbd426843d94b12ec43007,0x6aeb9fbe907e36f233ac60f0a6ce58a898fe6c4985195dcc1348b74cf7fd3a2e5399571e09d9da3ed2ec4300b,0x6e8a14de0fd54af60ae99395a5e77eb5006995d46d4b5504f433ea9c21c4436ca80348a88fa7370a862db3a8d9ad61950bbb4300d,0x5be4025df25e08050fc3614f7bafa94e14599362abe7a732509731c92da6dbc83611db056991b4300a,0x26a426dcccdb6a96ccb96ac01a53b9a0679ce0725602234eae50aa007,0x27a98be88bcb22276632e4e7b86f6dbc25a44868df391fc006,0xb40f4c075fd9a3997f069850f246d6bd8c94c8c7f0465c9e19213133264d3ba7c39abb1bfd321bddb650aeea62d3f7b972a49304b3917800e,0x337c4cb2b1d5a23f39b9034f6ab2189aef00d764eef7ba182650aa007,0x80896545033dd5adbb1e222018b6017fa0239ded7a260824cb5fca5fe24e66178a4314ec9aced3ca74a4c5000b,0xcdf132cac75688fce6e40d3ce5774fc6916ad7d466d4fb7b7732a007,0x338588d7aafd708733d045ae0a45cb6fb6ad32f4e8bfb6e091a8a007,0x2b868656d1c54edf6f793c7fbad275c5b69c3fe2d91a8a006,0x6af560a7a58197ba4706cde4957ae8bfeab3a5a547f85fcd2c7da5520777364023b4497b05385eb620660d00b,0x35683394d2cde9781f3204742fd4d072e17cdbf2d3df7c527cc2e1007,0xce16235eabf5c21ccf40e6a63ee4cfb5f1b09c7d26620e091a8a007,0x12059829a3251f95aa1f4b806c246c90353e61688b4e703aa60a1535b26f80e10e132de091a8a00a,0x9757c02b7fe93b50bc1e3b3a9eddf02f5c745f5ebfa455a550a6075168ea16447ce730ac38f0a19b0f0c48f27355040e14e88c00d,0x3566257a43e0809cfd41677a55923aff2463dcde610473b7c4e2e0007,0x2d043a7b0ce04c03fa5dd11444d3dd47b9742cbf806c427c70ad543ae27e3399c53b40e7c4a4f7a601e3fda92819356a1035053e9f625e00e,0x1648f21ed9f33a124512a143bff48d4b086796fde3e4de7849425da85aa66ac35b336381ba3775d00a,0xf6623cd706c37fa55325f3cca43358d11c58be5cb3a51b990d2e4c614977a008,0x3243ecfa427d93ee76896153a79f7f8adca3d1a39c5d1f6fe7177a007,0x905f365ad858b33c28d2e1b5562c1f1a3d4d0d55df61d72ab1769b013a72d7e90c973c449a86a824457f5500614e34e7c51d3e0f9fa00e,0x39135d253dd7ba042557e65b5df4a7042b8692263da85aa0358927593442f31d579e8ec9a5ba71ebc00a,0x4bca9b11f9377b57eccc75fb452fe70154f7d9e1974238ba68a185907f94e88c008,0x91513c362d5855e7bbf5efda933930ec6b2925e779da4a034e6f6a007,0x931e92e4e4d0171e2f759ffda8d22f21a3319a0a33be1e57abdd8c007,0x143d0861ca6d581a7110b104b9ade8181d5e59483f7d4b375bff28e1ff01e4061008,0x579a36ce80299ea1e7c4d57d4b3059e34dc5c70f7e5bd8ee1ea60e54e9620c688ececd7dcf7fe00a,0x2b8684b380c8c8e4ef1b5661df5c7b5d733c4059d99a7e006,0x34f30f9f158edf9004d1d33316d9224ef2e9fa308912a769ad9a54007,0x6a0ab9f8b81113fd167b522f95c966dfa3e679794238004b818a428429fe376558e64cb7da7fe799903a5400b,0x960bad58982129d9acb6aeb45ed922ae08dd361d43a0d7293db5d2de74f776018defbb596bd2ce5ee5f43bcf6ffe6fb680ba5300d,0x762700f896c0c46116ddfda7408410a5aa3cdf3bccc9a43dcde83714fa2a23b24e9fa2cdbf180ae2d200a,0x863e967da92ff209cf4077551e02cb0cc70e3a20362187006,0x9ced8ded80454e33934ce12b769633ba61ed6db2151b6d510709eb40b25cc187008,0xa8ad43356d3c1b7c5c575ea182a107ffdac0b2da18ff07006,0x218fa59f6a4d74e5ff0e0cf5393b270ae30ce7b5c21a3ea006,0x5958bd0fc817a7c5e30f0aa6fcd696a3f2c04b69fe4a639c8f1e9b3f007,0xdadac4f7fae537c75fa199d79b93e586a9ff4f4082ed695ccf786e760de88a948008,0xe871bd18347f4d8804ee21b86169b4a5d2e094a005,0x31e16fe1b69f6257112df0a1f1ff952694cd659bf5af09cc8c51f5ddc007,0xaeb9212997ce613a33f7beaf2304806917b3281110a94a006,0xaeb92129971480c3ad3db4e627ad325e63e94fa110a94a006,0xa5bee9fb61791f433362810a7640c54e95d42986f0818383daa03ea007,0x239db45119ba05c256ba7ae65b23ee8e00042dc2bf343baf4c3e6d5ff003ea008,0x2d0cd3cbfad53a5e6227ad0c7f109e580e91b1d441edcfc006,0x14d1cdca29d9af6286c3a6f1c66685e87abcf3752dafca8e02757240007,0xf2b73f8517224c0e2f10205ab2ee50833cdc5f4ded6624d5234c116178e8bc3dc008,0x2140f70c40c34dbecf8c1a34f87b0b53d95e9f0089736d953e975ddb007,0x53067af07fd9db6168ab036dbeee1dc15d50b3daadb9389808fcbddb007,0x273c0f7e02e8acdca167bae24862dfefe0cd4eb2490e8a144bb4b2a2857272028008,0x4866a61f1953b37a95c8844e69d6db65168dc868a714b0b30f372dd6cdbabe0b82410174609c3aaa6fd208a,0xa0da0495096711eb9c894ad80b3155c3ca5d59550a7ba796ed11d02a47d52ece2008,0x11c1023cbab9530926290fc669602a409a63776d591cbc4ad5dbaead3c482ece2008,0xdafd7510c8262111e0ac794122b3ef5f885276c8b979fce29402c7331ecc2ece2008,0x1b9fd1af93eac06698b39c516489381e9de37aec272f9203e21d492007,0x29912c9243abff23a292896e6611242d3c87ef3c44abb1d93a60a4c25727f3d07008,0x5750bb1b1370018a6bb6c2680f01c9143d4fa5d59ed3c2f02fbbde7007,0x1a4118c90e1a4c139bbd20482339ce96935071a05dfa9e5f8957475148e6c882e158e81c85009,0x3e7d42787275d61b97b08f3144ff0ee2b07ab59ddd168784c3c6ad66535a482205f0ecc81b05d9de700a,0x84851b6ffd371da62dc99a1dc39b3fb16c44c5727ed567006,0x3aa69f1704a825fa58d1bdd0bc39fdc78c0b202ce8c2f50a575e66a007,0x38ba4c59910af8eb1cc9e6fdfc909ac51df0a9dbb3c5,0x2b282e56c886d4bbb8b1506df6df100b1184e455677dcbcac01973c1d9c9fff35b39f2b85df6dc30b158a5f134c0662b6e4fe08c,0x86b50da61bd0000da59d6ee1a7639d6f0971cb31e6b25dd7bf3d1aa8007,0x10cc43cb4241a7b779aac997afac027a1415408a24204e092caf90eec3c00b0c4835f609b1b9aa800a,0x15f5461d87f1762ea1c62723df66ae6c8b4efb1c491855477c571d28007,0x25cd29cad2283ca61a0996aa57a78d7d13e16ce2005,0xeb287c132f0f2e741dffd65b9932a90f94290b04fcb0a46f8888f13675634558acfbee8ac60e0ace200a,0x84851b6ffd371d2600fdb300274690ed6c44c9045b3ddc006,0xe2e9e1e9f3fa2f2c2b197a3b33fb1a64085b3ddc005,0x20f32499a29e90ffe8f460c7d6198b3c55681c4bdcec3e9298a1278adb3c7,0x213e3d54f980f87b415e5ee9d807a1ca80c42db4a92d008006,0x34bfa245d5a8474fa1703440283beb16be8c6ad88b6c3df2df83c3007,0x57f15aefc9be0ffcc36bf119a9157c7fda26fc0e8b7ffc440dc83008007,0xad3989c891242df72b224e440aa3e77e306015b73923de006,0x27da3d56959bfdeb01f4f41901a87e3212d7fe067f5c0ed5ef23de007]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem sOk6 : checkListFrom checkS1Item 692 sC6 = true := by decide +kernel
private def sC7 : List ℕ := [0xd7176a83db6790299fb59b0b2252581c1bbe30cc4fc940e0bd3504c687a23c4008,0x1b936522d220aac5f6af71d3c0c99b585ec094a005,0x6541233884ea412e1de8e387690b1702ead81113929ec094a006,0x2ac05bc88b182cb000bdab81bf435419d27669eadd1d82d5ef23ea007,0x9748497ff7ece8be71b1d2ebb2e2f30fc843cfc005,0x9f67f3cacb1a8d1a6ef8abc8e1ef8403bd40d054171e60e665ad42007,0x1d7437c2170e16a07e35710bddf9363646320ee56145d583be2027ff007,0xf358b495f6b90a13a1342f8c22f6932db3b406d73986e872593f7a61b9d365dfcf1d55c3009,0x5bdf2d949a28b63e46e4399f7f993bc72c45b30784a4b58b8f88f8202f23de008,0x9900434f375dd90eccf79dc813e12fc596c37ea354799ac0938e300e8ea6e34cbef9afd009,0xad1de7bde5a6c0dd6ab9c0a1c65323e865073c744fa3de006,0x337c4af7d83cb0ef91a1b1aeaf34728ab2fcb10c978c0dd5ef23de007,0x116a3a4a6bbef66d712b9a4a9c4921785814405c23b722ed5afa9f5ed5f5e75008,0xfea6133ffc4461a24c6d16c6d79e7f511d4a7b73e6a92b708010c719dbb54ca5dfed844009,0x55086f9d67b8ba82066592e8569a2feb133c91376d3ac18fa0b7767b067817f28668c419a406a6188bca00b,0x1aa7fcab5ad89e060697ca610aa15bc33e0de238ea1579e04c29410b5f2e094a008,0x3123333d02fe3249bd276f9be353afd4871363b8ad4666f836dc88007,0x1613f778505d69850fe55eb08c86f9eacb35edcd0667dab76babaa52669e54ec9116ed5ab755982b2700a,0xdf1a6fd82ecc558102358e6b1b64d830f1866ece09c1791bcb228292e0d15a5ca008,0x3191b0741ed068e6bb72abfe1e142ef96ea0267351aaba846ea0a26923f915b464f9e0db4a009,0xa1b0601d5986d4548f16f0449e4a582fa59617d43f292f984428faba746cb1b4a008,0x38aff0642f17b615d26a8e2769b20416c9c3ff0846f1329b5dc1ef0f104495fe7008,0x38fe13ea4c77ccd1af4023ab96188ba12025ee8a8ea120ae9843a8a066e1d74cbf5347443155525fe700a,0xbf07a3eec541dbb042bb496be60ae21cf7e673771f80dc07d7ec93f2ac09d6b773a78a0ae7009,0x27fef5384ab963862bad7e1535689795c1c290b105e248450217d05ea3c7,0x4a7e59bde234a5ab1953f5f45b4b7ecf26c916182c46eedaadcb8a50188de91d580c5bf2f8ae0d1621d708a,0x427565d95257eb6a04bcbe2ca13d4579220fb299a3298f4540a639d29a1ad231458a46ea1d4773537cdd3a06715508b,0x86881a8ccdfc9bca1479d8bdcdc2cb7779a53e00dc4b1cfd9e9492007,0x13805d59cdc883bd9a314d02272a017113076db44e419e4c2ee220812fcde25f008,0x3d2d277f7ff0b1c730a020a78e5694cabf9c32d885ed4a98e823bfc83007,0x50ba62957f0bbd019397dbe04bbfefaffa5e9c3eb41c3a6015a44eefa400f4b5008,0xf943b2ac06e5f7cb0da5f73695e5ead9801b7cd0994c1f23433e15f31da85c569aaddaa84456ffab600a,0xb24c10385b5097c7e89e519f49fb07ac8949f39d68d4fe2042fec86e943b939eb2a56cee88483f1cb37b943de2f6ee0bb726ef6863622700e,0xb24c10ab060bbb25c87040203d0be91e920ac8d9e87ded47d25abd3d3aab27a7f84ee9338394120dc56e5a5a07625acc57aa2101e459a700e,0x4d3a7393fe5313b8a8523a243a4d7ac766e973d7b451fa32f1e23ea007,0x36c67895e0cb2f40cf96d64a73d6006cf5521b042dd9561e9006,0x715ee2620b2a8f6af18bfdec37e99fe4af4cd19f99d02247e379f2c7b669f5b68a22063009,0x38c341056cf09135db80b80a43cd9f6989026044bbd846da2c9790328290820cb92ab1a9148c6355ddb1ee01ec9bbaf68a21ab700d,0x905bd327402ef07f9274bbb07769323a3c1bc2154ae98ab9024b335ac2800ca681267eb9e0808ec4948c94109d4b4e22bbdc89623ea00e,0x337c4d1868f40b282b58a6b7dd9e7f169f4bcac081ef8295fe83ea007,0x287f50c4e145c48cf76bd91d8317340c76b6df10014b843078bfeed2fd876b9fe2e06c1405009,0x751bcbd95d4424bc7a057df8109f791170370d7be81274decb6cf3263c7,0x4807109bbf31783ad2a10e26d8ba7664e150e86dbfdad5567c3abff8f10c728104ee8f75f009,0x1018ad52597f7b667ddc8c6270b5164d3c5ecfa779584c138b17f0759255d8cab0c26a9c8c9ffe17e000a,0xc90ec9e8c5904daab80ad545acf685535184f6d6dc578b36f530aa007,0xc90ec9e8c5904daab80ad545acf685535184f6d6dc578b36f530aa007,0x9fa282bd174955381afd32e3798bee41bda15e1492b98e9724732a007,0x33be103cde05af6868baf4f4e92cdbc0f68b172462f97c73b1e66a007,0x27e990b31776427ffdd7a5b87c89d8b8b24429ca935df8ae071d28007,0x4fee9c1030cc7c7c85d8fd8c9eb479cd9bef56cb39ffe8a312ce8ba9e1b26482c6131d0ddd4f8405c71d2800b,0xb40a143556ec8b0d277593dc29dd685a85d881fba6b1706006,0x957a735d45dea80f740bb9a0384d155ad10c739ca686d0898170e7d344631c4ba5ceb4e283cd4a800a,0x1413bbc5d053000947b9ab6eaef5674b222a40145e44437a1170fad99c54dfa347e621b2f59aa1ce9ca34a800b,0x12f19a83fd90fa746374ecb1c3cd0e0d7f509ebe41e63f0eb3c1b45595ff4e143008,0x50520b64d24bff724e79852ffff5d42ae8a1e1dc1795aa94198fc143007,0x3bb6a5ca21743346f5d396cbed9767a87dab195f97fb4fd450ff4e143007,0x2176e0105b889c6dde9f79257c1d0c9f92400b88f44308a9d006,0x19b9320fdd141b32945c946132da6fae0325aa8005,0x2ce660ac8525365f5ce92da24a5980288a1845742714ecad5564d49864b3aaa0333eb38bf3c45bd49e61dfecaa20493cb98b1928fdd9e400e,0xb3996d31d455a8a14d826a2e0334b5189f0325a1618b9b86e0dd26134aa1b4d2af7a92bd7d026b940b452e6323674b4bfc3ce53643376600e,0xdbcce60af9935fd5ddfe623e14f7cf3556dd28444858275234ab252007,0x750d51cc1cb34dfe5b99e53e73f774588dc1a8a005,0x8b3f24d72302739fbe3d34e3136a6c8d9774b6aa8f3a8a006,0xd5a0e7d55b967e07af7dc25a19314cef1f47c20fc66930c050488d007,0x22cfb4f0be8bb11d08bf22907741924b342ff721934f9fa006]
set_option maxRecDepth 200000 in set_option maxHeartbeats 100000000 in
private theorem sOk7 : checkListFrom checkS1Item 772 sC7 = true := by decide +kernel
private lemma any_int_ok (id : ℕ) (hlo : 0 ≤ id) (hhi : id < 212) : ∃ rec, checkIntItem id rec = true := by
  by_cases h0 : id < 48
  · exact checkChunk_spec iOk0 (by omega) (by rw [show iC0.length = 48 by decide]; omega)
  by_cases h1 : id < 96
  · exact checkChunk_spec iOk1 (by omega) (by rw [show iC1.length = 48 by decide]; omega)
  by_cases h2 : id < 144
  · exact checkChunk_spec iOk2 (by omega) (by rw [show iC2.length = 48 by decide]; omega)
  by_cases h3 : id < 192
  · exact checkChunk_spec iOk3 (by omega) (by rw [show iC3.length = 48 by decide]; omega)
  exact checkChunk_spec iOk4 (by omega) (by rw [show iC4.length = 20 by decide]; omega)
private lemma any_s1_ok (id : ℕ) (hlo : 212 ≤ id) (hhi : id < 837) : ∃ rec, checkS1Item id rec = true := by
  by_cases h0 : id < 292
  · exact checkChunk_spec sOk0 (by omega) (by rw [show sC0.length = 80 by decide]; omega)
  by_cases h1 : id < 372
  · exact checkChunk_spec sOk1 (by omega) (by rw [show sC1.length = 80 by decide]; omega)
  by_cases h2 : id < 452
  · exact checkChunk_spec sOk2 (by omega) (by rw [show sC2.length = 80 by decide]; omega)
  by_cases h3 : id < 532
  · exact checkChunk_spec sOk3 (by omega) (by rw [show sC3.length = 80 by decide]; omega)
  by_cases h4 : id < 612
  · exact checkChunk_spec sOk4 (by omega) (by rw [show sC4.length = 80 by decide]; omega)
  by_cases h5 : id < 692
  · exact checkChunk_spec sOk5 (by omega) (by rw [show sC5.length = 80 by decide]; omega)
  by_cases h6 : id < 772
  · exact checkChunk_spec sOk6 (by omega) (by rw [show sC6.length = 80 by decide]; omega)
  exact checkChunk_spec sOk7 (by omega) (by rw [show sC7.length = 65 by decide]; omega)
private lemma node_blocked (f : Fin 10 → Fin 12 ↪ Fin 23)
    (R : SimpleGraph (Fin 12)) (hRcard : R.edgeSet.ncard ≤ 16)
    (hblue : ∀ a : Fin 10, ∀ i j : Fin 12, i ≠ j → ¬ R.Adj i j → ¬ (hostC a).Adj (f a i) (f a j)) :
    ∀ id : ℕ, id < 837 → ∀ π : Fin 12 ↪ Fin 12,
      ¬ (∀ a b : Fin 12, (triGraph 12 (nodeMask id)).Adj a b → R.Adj (π a) (π b)) := by
  have hobs := obs_hits_R f R hblue
  suffices h : ∀ dist : ℕ, ∀ id : ℕ, id < 837 → 837 - id ≤ dist → ∀ π : Fin 12 ↪ Fin 12,
      ¬ (∀ a b : Fin 12, (triGraph 12 (nodeMask id)).Adj a b → R.Adj (π a) (π b)) by
    intro id hid π; exact h 837 id hid (Nat.sub_le _ _) π
  intro dist; induction dist with
  | zero => intro id hid hle; omega
  | succ dist ih =>
    intro id hid hle π hsub
    by_cases hint : id < 212
    · obtain ⟨rec_, hchk⟩ := any_int_ok id (Nat.zero_le _) hint
      simp only [checkIntItem, Bool.and_eq_true] at hchk
      let oj := rec_ % 64; let rest := rec_ / 64
      let step := fallFact 12 (obsM oj); let gp := rest % step; let tp := rest / step
      obtain ⟨_, g, hgval, _⟩ := checkBlueEmbed_spec (by omega : 12 ≤ 12) (obsM_le_12 oj) hchk.1
      obtain ⟨u, v, huv, hRuv⟩ := hobs oj (g.trans π)
      have hglt : ∀ i : Fin (obsM oj), (decodeInj 12 (obsM oj) gp).getD i.val 0 < 12 := fun i => by rw [← hgval i]; exact (g i).isLt
      have hstep : ∀ p q : Fin (obsM oj), p.val < q.val → (triGraph (obsM oj) (obsMask oj)).Adj p q → R.Adj (π (g p)) (π (g q)) → False := by
        intro p q hpq hpqa hRpq
        have hadd : R.Adj (π ⟨(decodeInj 12 (obsM oj) gp).getD p.val 0, hglt p⟩) (π ⟨(decodeInj 12 (obsM oj) gp).getD q.val 0, hglt q⟩) := by
          rw [show (⟨(decodeInj 12 (obsM oj) gp).getD p.val 0, hglt p⟩ : Fin 12) = g p from Fin.ext (hgval p).symm,
              show (⟨(decodeInj 12 (obsM oj) gp).getD q.val 0, hglt q⟩ : Fin 12) = g q from Fin.ext (hgval q).symm]; exact hRpq
        obtain ⟨cid, hcid_gt, hcid_lt, π', hπ'⟩ := checkTransU_spec (by omega : 12 ≤ 12) (obsM_le_12 oj)
          hpq hglt hpqa π hsub hadd (obsM oj) tp p.isLt hchk.2
        exact ih cid hcid_lt (by omega) π' hπ'
      rcases Nat.lt_or_gt_of_ne (fun he => huv.ne (Fin.ext he)) with hlt | hgt
      · exact hstep u v hlt huv hRuv
      · exact hstep v u hgt huv.symm hRuv.symm
    · obtain ⟨rec_, hchk⟩ := any_s1_ok id (by omega) hid
      exact slack1_blocked (by omega : 12 ≤ 12) obsM_le_12
        (by decide : 1 ≤ 16 ∧ 16 ≤ Nat.choose 12 2) hchk hRcard hobs π hsub
private def firstClass (i : Fin 23) : Fin 5 :=
  if i.val < 4 then 0 else if i.val < 8 then 1 else if i.val < 13 then 2 else if i.val < 18 then 3 else 4

private lemma first_adj : ∀ x y : Fin 23, classAdj (firstClass x) (firstClass y) ↔ (triGraph 23 0x1f0078f803cf803df007fc01e1f001f003e00f807c003c0781e0f0f01e7bfc0).Adj x y := by decide +kernel
private lemma host_sizes : ∀ i : Fin 5, Fintype.card {v : Fin 23 // firstClass v = i} = seedSizes 4 4 5 5 5 i := by decide

set_option maxRecDepth 90000 in set_option maxHeartbeats 4000000 in
private theorem first_host (R : SimpleGraph (Fin 12)) (hred : R.edgeSet.ncard ≤ 16)
    (f : Fin 12 ↪ Fin 23)
    (hcopy : ∀ i j, (triGraph 23 0x1f0078f803cf803df007fc01e1f001f003e00f807c003c0781e0f0f01e7bfc0).Adj (f i) (f j) → R.Adj i j) :
    ∃ m ∈ [0x18cde,0x39df8,0x2008040408107c00],
      ∃ e : Fin 12 ↪ Fin 12, ∀ i j, (triGraph 12 m).Adj i j → R.Adj (e i) (e j) := by
  let color : Fin 12 → Fin 5 := fun i => firstClass (f i)
  let k : Fin 5 → ℕ := fun i => Fintype.card {v // color v = i}
  let slots : Slots k ≃ Fin 12 := (Equiv.sigmaCongrRight (fun i => (Fintype.equivFin {v // color v = i}).symm)).trans (Equiv.sigmaFiberEquiv color)
  have colors (x : Slots k) : color (slots x) = x.1 := ((Fintype.equivFin {v // color v = x.1}).symm x.2).property
  have adj (x y : Slots k) (h : classAdj x.1 y.1) : R.Adj (slots x) (slots y) := by
    apply hcopy; apply (first_adj _ _).mp; change classAdj (color (slots x)) (color (slots y)); rwa [colors, colors]
  have cap : ∀ i, k i ≤ seedSizes 4 4 5 5 5 i := by
    intro i
    let mapColor : {v // color v = i} ↪ {v // firstClass v = i} := ⟨fun v => ⟨f v, v.property⟩, fun x y h => Subtype.ext (f.injective (congrArg Subtype.val h))⟩
    rw [← host_sizes]; exact Fintype.card_le_of_injective _ mapColor.injective
  have total : ∑ i, k i = 12 := by simpa [Slots, Fintype.card_sigma] using Fintype.card_congr slots
  have bound : ∑ i, k i * k (classNext i) ≤ 16 := le_trans (slot_edge_bound k slots.toEmbedding adj) hred
  let seedMasks : List ℕ := [0x18cde,0x39df8,0x2008040408107c00]
  let HasSeed (k' : Fin 5 → ℕ) : Prop := ∃ m ∈ seedMasks, ∃ e : Fin 12 ↪ Slots k', ∀ i j, (triGraph 12 m).Adj i j → classAdj (e i).1 (e j).1
  let sparseProfiles : List (Fin 5 → ℕ) := [seedSizes 0 1 5 1 5,seedSizes 0 2 5 0 5,seedSizes 0 3 4 0 5,seedSizes 0 3 5 0 4,seedSizes 0 4 0 3 5,seedSizes 0 4 0 4 4,seedSizes 0 4 0 5 3,seedSizes 0 4 1 2 5,seedSizes 0 4 2 1 5,seedSizes 0 4 3 0 5,seedSizes 0 4 4 0 4,seedSizes 1 0 5 1 5,seedSizes 1 1 5 0 5,seedSizes 1 2 4 0 5,seedSizes 1 2 5 0 4,seedSizes 1 4 0 5 2,seedSizes 2 0 5 0 5,seedSizes 2 1 4 0 5,seedSizes 2 1 5 0 4,seedSizes 2 4 0 5 1,seedSizes 3 0 4 0 5,seedSizes 3 0 5 0 4,seedSizes 3 4 0 5 0,seedSizes 4 0 3 5 0,seedSizes 4 0 4 0 4,seedSizes 4 0 4 4 0,seedSizes 4 0 5 0 3,seedSizes 4 0 5 1 2,seedSizes 4 0 5 2 1,seedSizes 4 0 5 3 0,seedSizes 4 1 2 5 0,seedSizes 4 2 1 5 0,seedSizes 4 3 0 5 0,seedSizes 4 4 0 4 0]
  have count_cases : ∀ (a : Fin 5) (b : Fin 5) (c : Fin 6) (d : Fin 6) (e : Fin 6),
      a.val + b.val + c.val + d.val + e.val = 12 → a.val * b.val + b.val * c.val + c.val * d.val + d.val * e.val + e.val * a.val ≤ 16 →
      seedSizes a.val b.val c.val d.val e.val ∈ sparseProfiles := by intro a b; fin_cases a <;> fin_cases b <;> decide
  let S {k' : Fin 5 → ℕ} (p : Fin 5) (i : ℕ) (hi : i < k' p := by decide) : Slots k' := ⟨p,⟨i,hi⟩⟩
  have p_0 : HasSeed (seedSizes 0 1 5 1 5) := ⟨0x18cde,by decide,⟨![S 1 0,S 3 0,S 2 0,S 2 1,S 2 2,S 2 3,S 2 4,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_1 : HasSeed (seedSizes 0 2 5 0 5) := ⟨0x18cde,by decide,⟨![S 1 0,S 1 1,S 2 0,S 2 1,S 2 2,S 2 3,S 2 4,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_2 : HasSeed (seedSizes 0 3 4 0 5) := ⟨0x39df8,by decide,⟨![S 1 0,S 1 1,S 1 2,S 2 0,S 2 1,S 2 2,S 2 3,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_3 : HasSeed (seedSizes 0 3 5 0 4) := ⟨0x18cde,by decide,⟨![S 1 0,S 1 1,S 2 0,S 2 1,S 2 2,S 2 3,S 2 4,S 1 2,S 4 0,S 4 1,S 4 2,S 4 3],by decide⟩,by decide⟩
  have p_4 : HasSeed (seedSizes 0 4 0 3 5) := ⟨0x18cde,by decide,⟨![S 3 0,S 3 1,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4,S 1 0,S 1 1,S 1 2,S 1 3,S 3 2],by decide⟩,by decide⟩
  have p_5 : HasSeed (seedSizes 0 4 0 4 4) := ⟨0x39df8,by decide,⟨![S 3 0,S 3 1,S 3 2,S 4 0,S 4 1,S 4 2,S 4 3,S 1 0,S 1 1,S 1 2,S 1 3,S 3 3],by decide⟩,by decide⟩
  have p_6 : HasSeed (seedSizes 0 4 0 5 3) := ⟨0x18cde,by decide,⟨![S 4 0,S 4 1,S 3 0,S 3 1,S 3 2,S 3 3,S 3 4,S 1 0,S 1 1,S 1 2,S 1 3,S 4 2],by decide⟩,by decide⟩
  have p_7 : HasSeed (seedSizes 0 4 1 2 5) := ⟨0x18cde,by decide,⟨![S 3 0,S 3 1,S 2 0,S 4 0,S 4 1,S 4 2,S 4 3,S 1 0,S 1 1,S 1 2,S 1 3,S 4 4],by decide⟩,by decide⟩
  have p_8 : HasSeed (seedSizes 0 4 2 1 5) := ⟨0x18cde,by decide,⟨![S 2 0,S 2 1,S 1 0,S 1 1,S 1 2,S 1 3,S 3 0,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_9 : HasSeed (seedSizes 0 4 3 0 5) := ⟨0x39df8,by decide,⟨![S 2 0,S 2 1,S 2 2,S 1 0,S 1 1,S 1 2,S 1 3,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_10 : HasSeed (seedSizes 0 4 4 0 4) := ⟨0x39df8,by decide,⟨![S 1 0,S 1 1,S 1 2,S 2 0,S 2 1,S 2 2,S 2 3,S 1 3,S 4 0,S 4 1,S 4 2,S 4 3],by decide⟩,by decide⟩
  have p_11 : HasSeed (seedSizes 1 0 5 1 5) := ⟨0x18cde,by decide,⟨![S 0 0,S 3 0,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4,S 2 0,S 2 1,S 2 2,S 2 3,S 2 4],by decide⟩,by decide⟩
  have p_12 : HasSeed (seedSizes 1 1 5 0 5) := ⟨0x2008040408107c00,by decide,⟨![S 4 0,S 4 1,S 4 2,S 4 3,S 4 4,S 0 0,S 1 0,S 2 0,S 2 1,S 2 2,S 2 3,S 2 4],by decide⟩,by decide⟩
  have p_13 : HasSeed (seedSizes 1 2 4 0 5) := ⟨0x18cde,by decide,⟨![S 1 0,S 1 1,S 0 0,S 2 0,S 2 1,S 2 2,S 2 3,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4],by decide⟩,by decide⟩
  have p_14 : HasSeed (seedSizes 1 2 5 0 4) := ⟨0x18cde,by decide,⟨![S 1 0,S 1 1,S 0 0,S 2 0,S 2 1,S 2 2,S 2 3,S 2 4,S 4 0,S 4 1,S 4 2,S 4 3],by decide⟩,by decide⟩
  have p_15 : HasSeed (seedSizes 1 4 0 5 2) := ⟨0x18cde,by decide,⟨![S 4 0,S 4 1,S 0 0,S 3 0,S 3 1,S 3 2,S 3 3,S 1 0,S 1 1,S 1 2,S 1 3,S 3 4],by decide⟩,by decide⟩
  have p_16 : HasSeed (seedSizes 2 0 5 0 5) := ⟨0x18cde,by decide,⟨![S 0 0,S 0 1,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4,S 2 0,S 2 1,S 2 2,S 2 3,S 2 4],by decide⟩,by decide⟩
  have p_17 : HasSeed (seedSizes 2 1 4 0 5) := ⟨0x18cde,by decide,⟨![S 0 0,S 0 1,S 1 0,S 4 0,S 4 1,S 4 2,S 4 3,S 2 0,S 2 1,S 2 2,S 2 3,S 4 4],by decide⟩,by decide⟩
  have p_18 : HasSeed (seedSizes 2 1 5 0 4) := ⟨0x18cde,by decide,⟨![S 0 0,S 0 1,S 1 0,S 4 0,S 4 1,S 4 2,S 4 3,S 2 0,S 2 1,S 2 2,S 2 3,S 2 4],by decide⟩,by decide⟩
  have p_19 : HasSeed (seedSizes 2 4 0 5 1) := ⟨0x18cde,by decide,⟨![S 0 0,S 0 1,S 1 0,S 1 1,S 1 2,S 1 3,S 4 0,S 3 0,S 3 1,S 3 2,S 3 3,S 3 4],by decide⟩,by decide⟩
  have p_20 : HasSeed (seedSizes 3 0 4 0 5) := ⟨0x18cde,by decide,⟨![S 0 0,S 0 1,S 4 0,S 4 1,S 4 2,S 4 3,S 4 4,S 0 2,S 2 0,S 2 1,S 2 2,S 2 3],by decide⟩,by decide⟩
  have p_21 : HasSeed (seedSizes 3 0 5 0 4) := ⟨0x39df8,by decide,⟨![S 0 0,S 0 1,S 0 2,S 4 0,S 4 1,S 4 2,S 4 3,S 2 0,S 2 1,S 2 2,S 2 3,S 2 4],by decide⟩,by decide⟩
  have p_22 : HasSeed (seedSizes 3 4 0 5 0) := ⟨0x39df8,by decide,⟨![S 0 0,S 0 1,S 0 2,S 1 0,S 1 1,S 1 2,S 1 3,S 3 0,S 3 1,S 3 2,S 3 3,S 3 4],by decide⟩,by decide⟩
  have p_23 : HasSeed (seedSizes 4 0 3 5 0) := ⟨0x18cde,by decide,⟨![S 2 0,S 2 1,S 3 0,S 3 1,S 3 2,S 3 3,S 3 4,S 0 0,S 0 1,S 0 2,S 0 3,S 2 2],by decide⟩,by decide⟩
  have p_24 : HasSeed (seedSizes 4 0 4 0 4) := ⟨0x39df8,by decide,⟨![S 0 0,S 0 1,S 0 2,S 4 0,S 4 1,S 4 2,S 4 3,S 0 3,S 2 0,S 2 1,S 2 2,S 2 3],by decide⟩,by decide⟩
  have p_25 : HasSeed (seedSizes 4 0 4 4 0) := ⟨0x39df8,by decide,⟨![S 2 0,S 2 1,S 2 2,S 3 0,S 3 1,S 3 2,S 3 3,S 0 0,S 0 1,S 0 2,S 0 3,S 2 3],by decide⟩,by decide⟩
  have p_26 : HasSeed (seedSizes 4 0 5 0 3) := ⟨0x39df8,by decide,⟨![S 4 0,S 4 1,S 4 2,S 0 0,S 0 1,S 0 2,S 0 3,S 2 0,S 2 1,S 2 2,S 2 3,S 2 4],by decide⟩,by decide⟩
  have p_27 : HasSeed (seedSizes 4 0 5 1 2) := ⟨0x18cde,by decide,⟨![S 4 0,S 4 1,S 0 0,S 0 1,S 0 2,S 0 3,S 3 0,S 2 0,S 2 1,S 2 2,S 2 3,S 2 4],by decide⟩,by decide⟩
  have p_28 : HasSeed (seedSizes 4 0 5 2 1) := ⟨0x18cde,by decide,⟨![S 3 0,S 3 1,S 2 0,S 2 1,S 2 2,S 2 3,S 2 4,S 0 0,S 0 1,S 0 2,S 0 3,S 4 0],by decide⟩,by decide⟩
  have p_29 : HasSeed (seedSizes 4 0 5 3 0) := ⟨0x18cde,by decide,⟨![S 3 0,S 3 1,S 2 0,S 2 1,S 2 2,S 2 3,S 2 4,S 0 0,S 0 1,S 0 2,S 0 3,S 3 2],by decide⟩,by decide⟩
  have p_30 : HasSeed (seedSizes 4 1 2 5 0) := ⟨0x18cde,by decide,⟨![S 2 0,S 2 1,S 1 0,S 3 0,S 3 1,S 3 2,S 3 3,S 0 0,S 0 1,S 0 2,S 0 3,S 3 4],by decide⟩,by decide⟩
  have p_31 : HasSeed (seedSizes 4 2 1 5 0) := ⟨0x18cde,by decide,⟨![S 1 0,S 1 1,S 0 0,S 0 1,S 0 2,S 0 3,S 2 0,S 3 0,S 3 1,S 3 2,S 3 3,S 3 4],by decide⟩,by decide⟩
  have p_32 : HasSeed (seedSizes 4 3 0 5 0) := ⟨0x39df8,by decide,⟨![S 1 0,S 1 1,S 1 2,S 0 0,S 0 1,S 0 2,S 0 3,S 3 0,S 3 1,S 3 2,S 3 3,S 3 4],by decide⟩,by decide⟩
  have p_33 : HasSeed (seedSizes 4 4 0 4 0) := ⟨0x39df8,by decide,⟨![S 0 0,S 0 1,S 0 2,S 1 0,S 1 1,S 1 2,S 1 3,S 0 3,S 3 0,S 3 1,S 3 2,S 3 3],by decide⟩,by decide⟩
  have hs : HasSeed k := by
    let a : Fin 5 := ⟨k 0, Nat.lt_succ_of_le (cap 0)⟩; let b : Fin 5 := ⟨k 1, Nat.lt_succ_of_le (cap 1)⟩
    let c : Fin 6 := ⟨k 2, Nat.lt_succ_of_le (cap 2)⟩; let d : Fin 6 := ⟨k 3, Nat.lt_succ_of_le (cap 3)⟩
    let e : Fin 6 := ⟨k 4, Nat.lt_succ_of_le (cap 4)⟩
    have ks : seedSizes a.val b.val c.val d.val e.val = k := by funext i; fin_cases i <;> rfl
    have hm := ks ▸ count_cases a b c d e (by simpa [a,b,c,d,e,Fin.sum_univ_succ,add_assoc] using total) (by simpa [a,b,c,d,e,Fin.sum_univ_succ,classNext,add_assoc] using bound)
    simp only [sparseProfiles, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · rw [h]; exact p_0
    · rw [h]; exact p_1
    · rw [h]; exact p_2
    · rw [h]; exact p_3
    · rw [h]; exact p_4
    · rw [h]; exact p_5
    · rw [h]; exact p_6
    · rw [h]; exact p_7
    · rw [h]; exact p_8
    · rw [h]; exact p_9
    · rw [h]; exact p_10
    · rw [h]; exact p_11
    · rw [h]; exact p_12
    · rw [h]; exact p_13
    · rw [h]; exact p_14
    · rw [h]; exact p_15
    · rw [h]; exact p_16
    · rw [h]; exact p_17
    · rw [h]; exact p_18
    · rw [h]; exact p_19
    · rw [h]; exact p_20
    · rw [h]; exact p_21
    · rw [h]; exact p_22
    · rw [h]; exact p_23
    · rw [h]; exact p_24
    · rw [h]; exact p_25
    · rw [h]; exact p_26
    · rw [h]; exact p_27
    · rw [h]; exact p_28
    · rw [h]; exact p_29
    · rw [h]; exact p_30
    · rw [h]; exact p_31
    · rw [h]; exact p_32
    · rw [h]; exact p_33
  obtain ⟨m, hm, p, hp⟩ := hs; exact ⟨m, hm, p.trans slots.toEmbedding, fun i j hij => adj _ _ (hp i j hij)⟩
theorem bound_12 :
    ∀ f : Fin hostMasks.length → Fin 12 ↪ Fin 23,
      let D := ⨅ a, (triGraph 23 (hostMasks[a.val]))ᶜ.comap (f a)
      D.Connected → D.edgeSet.ncard ≤ 49 := by
  intro f D _hconn; by_contra hgt; push Not at hgt
  have hRcard : Dᶜ.edgeSet.ncard ≤ 16 := by
    have hsum := compl_ncard_add 12 D
    have hch : Nat.choose 12 2 = 66 := by decide
    omega
  have hblue : ∀ a : Fin 10, ∀ i j : Fin 12, i ≠ j → ¬ Dᶜ.Adj i j → ¬ (hostC a).Adj (f a i) (f a j) := by
    intro a i j hne hnot
    have hD : D.Adj i j := by by_contra hnd; exact hnot ⟨hne, hnd⟩
    exact ((SimpleGraph.iInf_adj.mp hD).1 a).2
  have hcopy0 : ∀ i j : Fin 12, (triGraph 23 0x1f0078f803cf803df007fc01e1f001f003e00f807c003c0781e0f0f01e7bfc0).Adj (f ⟨0, by decide⟩ i) (f ⟨0, by decide⟩ j) → Dᶜ.Adj i j :=
    fun i j hadj => ⟨fun he => hadj.ne (congrArg (f ⟨0, by decide⟩) he), fun hD => ((SimpleGraph.iInf_adj.mp hD).1 ⟨0, by decide⟩).2 hadj⟩
  obtain ⟨m, hm, e, he⟩ := first_host Dᶜ hRcard (f ⟨0, by decide⟩) hcopy0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact node_blocked f Dᶜ hRcard hblue 0 (by decide) e (by simpa [nodeMask, nodeMaskChunks] using he)
  · exact node_blocked f Dᶜ hRcard hblue 5 (by decide) e (by simpa [nodeMask, nodeMaskChunks] using he)
  · exact node_blocked f Dᶜ hRcard hblue 1 (by decide) e (by simpa [nodeMask, nodeMaskChunks] using he)

end R2H4N12

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2.H4 := by
  intro t
  fin_cases t
  · exact R2H4N11.bound_11
  · exact R2H4N12.bound_12
