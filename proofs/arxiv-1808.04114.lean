import OMAStatements.S_arxiv_1808_04114

open scoped BigOperators
open OMA.S_arxiv_1808_04114

namespace OMA.P_arxiv_1808_04114

/-! ### Section 1: Inclusion Hierarchy and Generating Tree Cardinality Lemma -/

private lemma hierarchy (n : ℕ) (e : InvSeq n) :
    (IsCatInvSeq e → IsThreeCrossInvSeq e) ∧
    (IsThreeCrossInvSeq e → IsBaxInvSeq e) ∧
    (IsBaxInvSeq e → IsSemiBaxInvSeq e) ∧
    (IsSemiBaxInvSeq e → IsPCatInvSeq e) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h i j k hij hjk ⟨h1, h2⟩; exact h i j k hij hjk ⟨h1, le_trans h2 h1⟩
  · intro h i j k hij hjk ⟨h1, h2, _⟩; exact h i j k hij hjk ⟨h1, h2⟩
  · intro h i j k hij hjk ⟨h1, h2⟩; exact h i j k hij hjk ⟨h1, le_of_lt h2, lt_of_lt_of_le h2 h1⟩
  · intro h i j k hij hjk ⟨h1, h2⟩; exact h i j k hij hjk ⟨le_of_eq h1.symm, h2⟩

/-- If `F` grows by succession rule `Ω`, then the multiset of labels of all elements of `F (n + 1)`
equals `ruleLevel Ω (n + 1)`, and hence `Nat.card (F (n + 1)) = ruleCount Ω (n + 1)`. -/
private lemma labels_of_grows {L : Type} {F : ℕ → Type} {Ω : SuccessionRule L}
    (lbl : ∀ n, F (n + 1) → L) (par : ∀ n, F (n + 2) → F (n + 1))
    (hroot : ∃! x : F 1, lbl 0 x = Ω.root) (huniq1 : ∀ x y : F 1, x = y)
    (hfib : ∀ (n : ℕ) (x : F (n + 1)),
      ∃ S : Finset (F (n + 2)), (∀ y : F (n + 2), y ∈ S ↔ par n y = x) ∧
        S.val.map (lbl (n + 1)) = Ω.prod (lbl n x)) :
    ∀ n, ∃ (U : Finset (F (n + 1))),
      (∀ x : F (n + 1), x ∈ U) ∧
      U.val.map (lbl n) = ruleLevel Ω (n + 1) := by
  classical
  obtain ⟨x₀, hx0_lbl, _⟩ := hroot
  intro n
  induction n with
  | zero =>
    refine ⟨{x₀}, fun x => Finset.mem_singleton.mpr (huniq1 x x₀), ?_⟩
    simp [ruleLevel, hx0_lbl]
  | succ n ih =>
    obtain ⟨U, hUall, hUmap⟩ := ih
    let fib : F (n + 1) → Finset (F (n + 2)) := fun x => Classical.choose (hfib n x)
    have hfib_mem : ∀ x y, y ∈ fib x ↔ par n y = x := fun x => (Classical.choose_spec (hfib n x)).1
    have hfib_map : ∀ x, (fib x).val.map (lbl (n + 1)) = Ω.prod (lbl n x) :=
      fun x => (Classical.choose_spec (hfib n x)).2
    refine ⟨U.biUnion fib, fun y => Finset.mem_biUnion.mpr ⟨par n y, hUall _, (hfib_mem _ _).mpr rfl⟩, ?_⟩
    have hmap : ∀ (S : Finset (F (n + 1))),
        (S.biUnion fib).val.map (lbl (n + 1)) = (S.val.map (lbl n)).bind Ω.prod := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | @insert a S ha ihS =>
        have hdisj_a : Disjoint (fib a) (S.biUnion fib) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          obtain ⟨b, hbS, hyb⟩ := Finset.mem_biUnion.mp hy2
          have hab : a = b := ((hfib_mem a y).mp hy1).symm.trans ((hfib_mem b y).mp hyb)
          exact ha (hab ▸ hbS)
        have hunion_val : (fib a ∪ S.biUnion fib).val = (fib a).val + (S.biUnion fib).val := by
          rw [← Finset.disjUnion_eq_union (fib a) (S.biUnion fib) hdisj_a]; rfl
        rw [Finset.biUnion_insert, hunion_val, Multiset.map_add,
            hfib_map a, ihS, Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.cons_bind]
    rw [hmap U, hUmap]; rfl

private lemma card_and_labels_of_growsByRule {L : Type} {F : ℕ → Type} {Ω : SuccessionRule L}
    (hgrow : GrowsByRule F Ω) :
    ∃ (lbl : ∀ n, F (n + 1) → L),
      ∀ n, ∃ (U : Finset (F (n + 1))),
        (∀ x : F (n + 1), x ∈ U) ∧
        U.val.map (lbl n) = ruleLevel Ω (n + 1) := by
  obtain ⟨lbl, par, hroot, huniq1, hfib⟩ := hgrow
  exact ⟨lbl, labels_of_grows lbl par hroot huniq1 hfib⟩

private lemma card_eq_ruleCount_of_growsByRule {L : Type} {F : ℕ → Type} {Ω : SuccessionRule L}
    (hgrow : GrowsByRule F Ω) (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (F n) = ruleCount Ω n := by
  classical
  obtain ⟨lbl, hU⟩ := card_and_labels_of_growsByRule hgrow
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨U, hUall, hUmap⟩ := hU m
    rw [@Nat.card_eq_fintype_card (F (m + 1)) ⟨U, hUall⟩]
    change U.card = ruleCount Ω (m + 1)
    rw [ruleCount, ← hUmap, Multiset.card_map]; rfl

/-! ### Section 2: Catalan Inversion Sequences `I(≥, -, ≥)` -/

/-- Proposition 2 (`rem:invseq`): `e ∈ I_n(≥, -, ≥)` iff every weak descent `e i ≥ e (i+1)`
satisfies `e i < e j` for all `j > i + 1`. -/
private lemma isCatInvSeq_iff {n : ℕ} (e : InvSeq n) :
    IsCatInvSeq e ↔
      ∀ (i : Fin n) (hi : i.val + 1 < n), e.val i ≥ e.val ⟨i.val + 1, hi⟩ →
        ∀ j : Fin n, i.val + 1 < j.val → e.val i < e.val j := by
  constructor
  · intro h i hi hwd j hj
    by_contra hle
    exact h i ⟨i.val + 1, hi⟩ j (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; exact hj) ⟨hwd, Nat.le_of_not_lt hle⟩
  · intro h i j k hij hjk ⟨hij_ge, hik_ge⟩
    have hij' : i.val < j.val := hij
    have hjk' : j.val < k.val := hjk
    have hk_lt : k.val < n := k.isLt
    by_cases hji : j.val = i.val + 1
    · have hj_eq : j = ⟨i.val + 1, by omega⟩ := Fin.ext hji
      have hlt := h i (by omega) (hj_eq ▸ hij_ge) k (by omega)
      omega
    · have hex : ∃ (r : ℕ) (_ : i.val ≤ r) (_ : r < j.val), e.val ⟨r, by omega⟩ ≥ e.val ⟨r + 1, by omega⟩ ∧
          e.val ⟨r, by omega⟩ ≥ e.val i := by
        by_contra hno
        have hinc : ∀ m (hm1 : i.val ≤ m) (hm2 : m ≤ j.val), (i.val < m → e.val i < e.val ⟨m, by omega⟩) := by
          intro m hm1 hm2
          induction m with
          | zero => intro hlt; omega
          | succ m ih =>
            intro hlt
            by_cases him : i.val = m
            · subst him
              by_contra hle
              exact hno ⟨i.val, le_rfl, by omega, Nat.le_of_not_lt hle, le_rfl⟩
            · have hm_lt := ih (by omega) (by omega) (by omega)
              by_contra hle
              have hstep : e.val ⟨m, by omega⟩ ≥ e.val ⟨m + 1, by omega⟩ := by omega
              exact hno ⟨m, by omega, by omega, hstep, le_of_lt hm_lt⟩
        have hlt := hinc j.val (le_of_lt hij') le_rfl hij'
        have hj_eta : (⟨j.val, by omega⟩ : Fin n) = j := Fin.eta j _
        rw [hj_eta] at hlt
        omega
      obtain ⟨r, hr1, hr2, hr_wd, hr_ge⟩ := hex
      have hlt := h ⟨r, by omega⟩ (by dsimp only; omega) hr_wd k (by dsimp only; omega)
      omega

/-- Insert `pos` at position `pos` into `e : InvSeq n`, producing an `InvSeq (n + 1)`. -/
private def insCat {n : ℕ} (e : InvSeq n) (pos : Fin (n + 1)) : InvSeq (n + 1) :=
  ⟨fun j =>
    if hlt : j.val < pos.val then e.val ⟨j.val, by omega⟩
    else if heq : j.val = pos.val then pos.val
    else e.val ⟨j.val - 1, by omega⟩,
   fun j => by
    dsimp only
    split_ifs with hlt heq
    · exact e.prop ⟨j.val, by omega⟩
    · omega
    · have := e.prop ⟨j.val - 1, by omega⟩; simp only at this; omega⟩

/-- Rightmost index `i` where `e i = i` (exists for every `e : InvSeq (n + 1)` since `e 0 = 0`). -/
private def rightmostMaxIdx {n : ℕ} (e : InvSeq (n + 1)) : Fin (n + 1) :=
  let S := (Finset.univ : Finset (Fin (n + 1))).filter fun i => e.val i = i.val
  have hS : S.Nonempty := ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Nat.le_zero.mp (e.prop ⟨0, Nat.zero_lt_succ n⟩)⟩⟩
  S.max' hS

private lemma rightmostMaxIdx_spec {n : ℕ} (e : InvSeq (n + 1)) :
    e.val (rightmostMaxIdx e) = (rightmostMaxIdx e).val ∧
    ∀ j : Fin (n + 1), rightmostMaxIdx e < j → e.val j < j.val := by
  let S := (Finset.univ : Finset (Fin (n + 1))).filter fun i => e.val i = i.val
  have hS : S.Nonempty := ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Nat.le_zero.mp (e.prop ⟨0, Nat.zero_lt_succ n⟩)⟩⟩
  have hmem : rightmostMaxIdx e ∈ S := Finset.max'_mem S hS
  refine ⟨(Finset.mem_filter.mp hmem).2, fun j hj => ?_⟩
  have hle := e.prop j
  by_contra hge
  have heq : e.val j = j.val := by omega
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
  have hle_max := Finset.le_max' S j hjS
  exact not_lt_of_ge hle_max hj

/-- Delete entry at `rightmostMaxIdx e` from `e : InvSeq (n + 2)` to get `InvSeq (n + 1)`. -/
private def delRightmost {n : ℕ} (e : InvSeq (n + 2)) : InvSeq (n + 1) :=
  let r := rightmostMaxIdx e
  ⟨fun j => if j.val < r.val then e.val ⟨j.val, by omega⟩ else e.val ⟨j.val + 1, by omega⟩,
   fun j => by
    dsimp only
    split_ifs with hlt
    · exact e.prop ⟨j.val, by omega⟩
    · have hgt : r < ⟨j.val + 1, by omega⟩ := by simp only [Fin.lt_def]; omega
      have hlt_e := (rightmostMaxIdx_spec e).2 ⟨j.val + 1, by omega⟩ hgt
      simp only at hlt_e; omega⟩

private lemma delRightmost_isCat {n : ℕ} {e : InvSeq (n + 2)} (he : IsCatInvSeq e) :
    IsCatInvSeq (delRightmost e) := by
  intro i j k hij hjk ⟨h1, h2⟩
  set r := rightmostMaxIdx e
  let lift : Fin (n + 1) → Fin (n + 2) := fun x =>
    if x.val < r.val then ⟨x.val, by omega⟩ else ⟨x.val + 1, by omega⟩
  have hlift_val : ∀ x, (delRightmost e).val x = e.val (lift x) := fun x => by
    simp only [delRightmost, lift]; split_ifs <;> rfl
  have hlift_lt : ∀ x y : Fin (n + 1), x < y → lift x < lift y := by
    intro x y hxy
    simp only [lift, Fin.lt_def] at hxy ⊢
    split_ifs <;> simp only [] <;> omega
  rw [hlift_val i, hlift_val j] at h1
  rw [hlift_val i, hlift_val k] at h2
  exact he (lift i) (lift j) (lift k) (hlift_lt i j hij) (hlift_lt j k hjk) ⟨h1, h2⟩

private lemma rightmostMaxIdx_insCat {n : ℕ} (e : InvSeq (n + 1)) (pos : Fin (n + 2)) :
    rightmostMaxIdx (insCat e pos) = pos := by
  have ⟨heq, hgt⟩ := rightmostMaxIdx_spec (insCat e pos)
  set r := rightmostMaxIdx (insCat e pos)
  have hpos_eq : (insCat e pos).val pos = pos.val := by simp [insCat]
  have hle_pos : r ≤ pos := by
    by_contra hlt
    have hgt_r : pos < r := lt_of_not_ge hlt
    have : (insCat e pos).val r < r.val := by
      simp only [insCat, Fin.lt_def] at hgt_r ⊢
      rw [dif_neg (by omega), dif_neg (by omega)]
      have := e.prop ⟨r.val - 1, by omega⟩; simp only at this; omega
    omega
  have hge_pos : pos ≤ r := by
    by_contra hlt
    have hlt_p := hgt pos (lt_of_not_ge hlt)
    omega
  exact le_antisymm hle_pos hge_pos

private lemma delRightmost_insCat {n : ℕ} (e : InvSeq (n + 1)) (pos : Fin (n + 2)) :
    delRightmost (insCat e pos) = e := by
  apply Subtype.ext; funext j
  simp only [delRightmost, rightmostMaxIdx_insCat]
  by_cases h1 : j.val < pos.val
  · rw [if_pos h1]; simp only [insCat, dif_pos h1]
  · rw [if_neg h1]; simp only [insCat]
    rw [dif_neg (by omega), dif_neg (by omega)]
    exact congrArg e.val (Fin.ext (by dsimp only; omega))

private lemma insCat_delRightmost {n : ℕ} (e : InvSeq (n + 2)) :
    insCat (delRightmost e) (rightmostMaxIdx e) = e := by
  apply Subtype.ext; funext j
  set r := rightmostMaxIdx e
  simp only [insCat, delRightmost]
  by_cases h1 : j.val < r.val
  · rw [dif_pos h1, if_pos h1]
  · by_cases h2 : j.val = r.val
    · rw [dif_neg h1, dif_pos h2]
      have hjeq : j = r := Fin.ext h2
      rw [hjeq, (rightmostMaxIdx_spec e).1]
    · rw [dif_neg h1, dif_neg h2, if_neg (by omega)]
      exact congrArg e.val (Fin.ext (by dsimp only; omega))

/-- Active positions of `e : CatInvSeq (n + 1)` in `Fin (n + 2)`:
those `pos` for which `insCat e pos` is a Catalan inversion sequence. -/
private lemma isCat_insCat_iff {n : ℕ} {e : InvSeq (n + 1)} (he : IsCatInvSeq e) (pos : Fin (n + 2)) :
    IsCatInvSeq (insCat e pos) ↔ ∀ j : Fin (n + 1), pos.val < j.val → pos.val < e.val j := by
  constructor
  · intro hcat j hj
    have hjlt : j.val < n + 1 := j.isLt
    have hlt : pos < ⟨pos.val + 1, by omega⟩ := by simp only [Fin.lt_def]; omega
    have hlt2 : (⟨pos.val + 1, by omega⟩ : Fin (n + 2)) < ⟨j.val + 1, by omega⟩ := by
      simp only [Fin.lt_def]; omega
    by_contra hle
    have h1 : (insCat e pos).val pos ≥ (insCat e pos).val ⟨pos.val + 1, by omega⟩ := by
      simp only [insCat, show ¬ (pos.val < pos.val) by omega, ↓reduceDIte,
        show ¬ (pos.val + 1 < pos.val) by omega, show ¬ (pos.val + 1 = pos.val) by omega]
      have := e.prop ⟨pos.val, by omega⟩; simp only at this ⊢; exact this
    have h2 : (insCat e pos).val pos ≥ (insCat e pos).val ⟨j.val + 1, by omega⟩ := by
      simp only [insCat, show ¬ (pos.val < pos.val) by omega, ↓reduceDIte,
        show ¬ (j.val + 1 < pos.val) by omega, show ¬ (j.val + 1 = pos.val) by omega]
      have : (⟨j.val + 1 - 1, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by simp)
      rw [this]; omega
    exact hcat pos ⟨pos.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ hlt hlt2 ⟨h1, h2⟩
  · intro hact
    rw [isCatInvSeq_iff]
    intro i hi hwd j hj
    have hjlt : j.val < n + 2 := j.isLt
    by_cases h1 : i.val + 1 < pos.val
    · have hwd_e : e.val ⟨i.val, by omega⟩ ≥ e.val ⟨i.val + 1, by omega⟩ := by
        simp only [insCat, show i.val < pos.val by omega, h1, ↓reduceDIte] at hwd
        exact hwd
      by_cases hj1 : j.val < pos.val
      · simp only [insCat, show i.val < pos.val by omega, hj1, ↓reduceDIte]
        exact (isCatInvSeq_iff e).mp he ⟨i.val, by omega⟩ (by dsimp only; omega) hwd_e ⟨j.val, by omega⟩ (by dsimp only; omega)
      · by_cases hj2 : j.val = pos.val
        · have he_le : e.val ⟨i.val, by omega⟩ ≤ i.val := e.prop ⟨i.val, by omega⟩
          simp only [insCat, show i.val < pos.val by omega, hj2, lt_irrefl, ↓reduceDIte]
          omega
        · simp only [insCat, show i.val < pos.val by omega, hj1, hj2, ↓reduceDIte]
          exact (isCatInvSeq_iff e).mp he ⟨i.val, by omega⟩ (by dsimp only; omega) hwd_e ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
    · by_cases h2 : i.val + 1 = pos.val
      · exfalso
        have he_le : e.val ⟨i.val, by omega⟩ ≤ i.val := e.prop ⟨i.val, by omega⟩
        simp only [insCat, show i.val < pos.val by omega, h2, lt_irrefl, ↓reduceDIte] at hwd
        omega
      · by_cases h3 : i.val = pos.val
        · have hj_gt : pos.val < j.val - 1 := by omega
          simp only [insCat, h3, lt_irrefl, ↓reduceDIte,
            show ¬ (j.val < pos.val) by omega, show ¬ (j.val = pos.val) by omega]
          exact hact ⟨j.val - 1, by omega⟩ hj_gt
        · have hwd_e : e.val ⟨i.val - 1, by omega⟩ ≥ e.val ⟨(⟨i.val - 1, by omega⟩ : Fin (n + 1)).val + 1, by dsimp only; omega⟩ := by
            simp only [insCat, show ¬ (i.val < pos.val) by omega, h3, h1, h2, ↓reduceDIte] at hwd
            have hfin : (⟨i.val + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨(⟨i.val - 1, by omega⟩ : Fin (n + 1)).val + 1, by dsimp only; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rwa [hfin] at hwd
          simp only [insCat, show ¬ (i.val < pos.val) by omega, h3, ↓reduceDIte,
            show ¬ (j.val < pos.val) by omega, show ¬ (j.val = pos.val) by omega]
          exact (isCatInvSeq_iff e).mp he ⟨i.val - 1, by omega⟩ (by dsimp only; omega) hwd_e ⟨j.val - 1, by omega⟩ (by dsimp only; omega)

/-- Proposition 3 (`prop:catalaninvseq`): `CatInvSeq` grows according to `Ω_Cat`. -/
private lemma catInvSeq_grows_ruleCat : GrowsByRule CatInvSeq ruleCat := by
  classical
  let actSet : ∀ n, CatInvSeq (n + 1) → Finset (Fin (n + 2)) := fun n e =>
    Finset.univ.filter fun pos : Fin (n + 2) => IsCatInvSeq (insCat e.val pos)
  let lbl : ∀ n, CatInvSeq (n + 1) → ℕ := fun n e => (actSet n e).card - 1
  let par : ∀ n, CatInvSeq (n + 2) → CatInvSeq (n + 1) := fun _ e =>
    ⟨delRightmost e.val, delRightmost_isCat e.prop⟩
  have huniq1 : ∀ x y : CatInvSeq 1, x = y := fun x y => Subtype.ext (Subtype.ext (funext fun i => by
    have hx := x.val.prop i; have hy := y.val.prop i
    have hi : i.val = 0 := by have := i.isLt; omega
    omega))
  have hroot_ex : ∃ x : CatInvSeq 1, lbl 0 x = ruleCat.root := by
    let e0 : CatInvSeq 1 := ⟨⟨fun _ => 0, fun i => Nat.zero_le _⟩, fun i j k hij hjk => by
      have : i.val < j.val := hij; have : j.val < k.val := hjk; have := k.isLt; omega⟩
    refine ⟨e0, ?_⟩
    have hact0 : actSet 0 e0 = Finset.univ := by
      ext pos; simp only [actSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [isCat_insCat_iff e0.prop]; intro j hj; have := j.isLt; omega
    simp [lbl, hact0, ruleCat]
  refine ⟨lbl, par, ?_, huniq1, ?_⟩
  · obtain ⟨x0, hx0⟩ := hroot_ex
    exact ⟨x0, hx0, fun y _ => huniq1 y x0⟩
  · intro n e
    have hn_mem : (⟨n, by omega⟩ : Fin (n + 2)) ∈ actSet n e := by
      simp only [actSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [isCat_insCat_iff e.prop]; intro j hj; have := j.isLt; simp only at hj; omega
    have hn1_mem : (⟨n + 1, by omega⟩ : Fin (n + 2)) ∈ actSet n e := by
      simp only [actSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [isCat_insCat_iff e.prop]; intro j hj; have := j.isLt; simp only at hj; omega
    have hcard_ge2 : 2 ≤ (actSet n e).card := by
      have hsub : ({⟨n, by omega⟩, ⟨n + 1, by omega⟩} : Finset (Fin (n + 2))) ⊆ actSet n e := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact hn_mem; exact hn1_mem
      have hne : (⟨n, by omega⟩ : Fin (n + 2)) ≠ ⟨n + 1, by omega⟩ := by intro h; simp at h
      calc 2 = ({⟨n, by omega⟩, ⟨n + 1, by omega⟩} : Finset (Fin (n + 2))).card := (Finset.card_pair hne).symm
        _ ≤ (actSet n e).card := Finset.card_le_card hsub
    -- Fiber of `par n` over `e` is `{ ⟨insCat e pos, hpos⟩ | pos ∈ actSet n e }`!
    let S : Finset (CatInvSeq (n + 2)) :=
      (actSet n e).attach.image fun p => ⟨insCat e.val p.val, (Finset.mem_filter.mp (show p.val ∈ Finset.univ.filter _ from p.prop)).2⟩
    refine ⟨S, fun y => ?_, ?_⟩
    · constructor
      · intro hy
        obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hy
        rw [← hp]
        exact Subtype.ext (delRightmost_insCat e.val p.val)
      · intro hpar
        have hy_eq : y.val = insCat e.val (rightmostMaxIdx y.val) := by
          have : delRightmost y.val = e.val := congrArg Subtype.val hpar
          rw [← this]; exact (insCat_delRightmost y.val).symm
        exact Finset.mem_image.mpr ⟨⟨rightmostMaxIdx y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_eq ▸ y.prop⟩⟩,
          Finset.mem_attach _ _, Subtype.ext hy_eq.symm⟩
    · -- Compute `actSet (n + 1) ⟨insCat e pos, _⟩` for each `pos ∈ actSet n e`!
      -- It equals `{q ∈ actSet n e | q < pos} ∪ {n + 1, n + 2}`!
      have hact_child : ∀ (pos : Fin (n + 2)) (hpos : IsCatInvSeq (insCat e.val pos)),
          lbl (n + 1) ⟨insCat e.val pos, hpos⟩ = ((actSet n e).filter fun q => q < pos).card + 1 := by
        intro pos hpos
        have hpos_lt : pos.val < n + 2 := pos.isLt
        have hEq : actSet (n + 1) ⟨insCat e.val pos, hpos⟩ =
            (((actSet n e).filter fun q => q < pos).image fun q => (⟨q.val, by omega⟩ : Fin (n + 3))) ∪
            {⟨n + 1, by omega⟩, ⟨n + 2, by omega⟩} := by
          ext r
          have hr_lt : r.val < n + 3 := r.isLt
          simp only [actSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          rw [isCat_insCat_iff hpos]
          constructor
          · intro hr
            by_cases hrn : r.val ≥ n + 1
            · right
              by_cases hr1 : r.val = n + 1
              · left; exact Fin.ext hr1
              · right; exact Fin.ext (by dsimp only; omega)
            · left
              have hr_lt_pos : r.val < pos.val := by
                by_contra hge
                by_cases hreq : r.val = pos.val
                · have hlt := hr ⟨pos.val + 1, by omega⟩ (by dsimp only; omega)
                  simp only [insCat, show ¬ (pos.val + 1 < pos.val) by omega, ↓reduceDIte,
                    show ¬ (pos.val + 1 = pos.val) by omega] at hlt
                  have hfin : (⟨pos.val + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨pos.val, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hfin] at hlt
                  have hp := e.val.prop ⟨pos.val, by omega⟩
                  dsimp only at hp; omega
                · have hlt := hr ⟨r.val + 1, by omega⟩ (by dsimp only; omega)
                  simp only [insCat, show ¬ (r.val + 1 < pos.val) by omega, ↓reduceDIte,
                    show ¬ (r.val + 1 = pos.val) by omega] at hlt
                  have hfin : (⟨r.val + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨r.val, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hfin] at hlt
                  have hp := e.val.prop ⟨r.val, by omega⟩
                  dsimp only at hp; omega
              refine ⟨⟨r.val, by omega⟩, ⟨?_, by simp [Fin.lt_def, hr_lt_pos]⟩, rfl⟩
              rw [isCat_insCat_iff e.prop]
              intro j hj
              have hj_lt : j.val < n + 1 := j.isLt
              dsimp only at hj
              by_cases hjp : j.val < pos.val
              · have hlt := hr ⟨j.val, by omega⟩ (by dsimp only; omega)
                simp only [insCat, hjp, ↓reduceDIte] at hlt
                exact hlt
              · have hlt := hr ⟨j.val + 1, by omega⟩ (by dsimp only; omega)
                simp only [insCat, show ¬ (j.val + 1 < pos.val) by omega, ↓reduceDIte,
                  show ¬ (j.val + 1 = pos.val) by omega] at hlt
                have hfin : (⟨j.val + 1 - 1, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp only; omega)
                rwa [hfin] at hlt
          · rintro (⟨q, ⟨hq_act, hq_lt⟩, rfl⟩ | rfl | rfl)
            · rw [isCat_insCat_iff e.prop] at hq_act
              intro j hj
              have hj_lt : j.val < n + 2 := j.isLt
              have hq_lt' : q.val < pos.val := hq_lt
              dsimp only at hj ⊢
              simp only [insCat]
              split_ifs with h1 h2
              · exact hq_act ⟨j.val, by omega⟩ (by dsimp only; omega)
              · exact hq_lt'
              · exact hq_act ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
            · intro j hj; have := j.isLt; dsimp only at hj; omega
            · intro j hj; have := j.isLt; dsimp only at hj; omega
        dsimp only [lbl]
        rw [hEq, Finset.card_union_of_disjoint]
        · have hinj_emb : Function.Injective (fun q : Fin (n + 2) => (⟨q.val, by omega⟩ : Fin (n + 3))) :=
            fun a b h => Fin.ext (congrArg (fun x : Fin (n + 3) => x.val) h)
          rw [Finset.card_image_of_injective _ hinj_emb,
              Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
          omega
        · rw [Finset.disjoint_left]
          intro r hr1 hr2
          obtain ⟨q, hq_mem, hqeq⟩ := Finset.mem_image.mp hr1
          have hq_lt : q < pos := (Finset.mem_filter.mp hq_mem).2
          have hqv : q.val = r.val := congrArg Fin.val hqeq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr2
          rcases hr2 with h | h <;> { have := congrArg Fin.val h; dsimp only at this; omega }
      -- Now `S.val.map (lbl (n + 1))` = `(actSet n e).val.map (fun pos => #(< pos in actSet) + 1)`
      -- = `{1, 2, ..., (actSet n e).card}` = `ruleCat.prod (lbl n e)`!
      have hinj_S : ∀ p₁ ∈ (actSet n e).attach, ∀ p₂ ∈ (actSet n e).attach,
          (⟨insCat e.val p₁.val, (Finset.mem_filter.mp (show p₁.val ∈ Finset.univ.filter _ from p₁.prop)).2⟩ : CatInvSeq (n + 2)) =
          ⟨insCat e.val p₂.val, (Finset.mem_filter.mp (show p₂.val ∈ Finset.univ.filter _ from p₂.prop)).2⟩ → p₁ = p₂ := by
        intro p₁ _ p₂ _ heq
        have h1 : insCat e.val p₁.val = insCat e.val p₂.val := congrArg Subtype.val heq
        have h2 := congrArg rightmostMaxIdx h1
        rw [rightmostMaxIdx_insCat, rightmostMaxIdx_insCat] at h2
        exact Subtype.ext h2
      have hS_map : S.val.map (lbl (n + 1)) =
          (actSet n e).val.map (fun pos => ((actSet n e).filter fun q => q < pos).card + 1) := by
        have h1 : S.val = (actSet n e).attach.val.map
            (fun p => (⟨insCat e.val p.val, (Finset.mem_filter.mp (show p.val ∈ Finset.univ.filter _ from p.prop)).2⟩ : CatInvSeq (n + 2))) :=
          Finset.image_val_of_injOn (fun a ha b hb h => hinj_S a ha b hb h)
        rw [h1]
        have hmm : ((actSet n e).attach.val.map
            (fun p => (⟨insCat e.val p.val, (Finset.mem_filter.mp (show p.val ∈ Finset.univ.filter _ from p.prop)).2⟩ : CatInvSeq (n + 2)))).map (lbl (n + 1)) =
            (actSet n e).attach.val.map
              (lbl (n + 1) ∘ fun p => (⟨insCat e.val p.val, (Finset.mem_filter.mp (show p.val ∈ Finset.univ.filter _ from p.prop)).2⟩ : CatInvSeq (n + 2))) :=
          Multiset.map_map _ _ _
        rw [hmm]
        have h2 : (actSet n e).attach.val.map
            (lbl (n + 1) ∘ fun p => (⟨insCat e.val p.val, (Finset.mem_filter.mp (show p.val ∈ Finset.univ.filter _ from p.prop)).2⟩ : CatInvSeq (n + 2))) =
            (actSet n e).attach.val.map (fun p => ((actSet n e).filter fun q => q < p.val).card + 1) := by
          refine Multiset.map_congr rfl fun p _ => hact_child p.val (Finset.mem_filter.mp (show p.val ∈ Finset.univ.filter _ from p.prop)).2
        have h3 : (actSet n e).attach.val.map (fun p => ((actSet n e).filter fun q => q < p.val).card + 1) =
            ((actSet n e).attach.val.map Subtype.val).map (fun pos => ((actSet n e).filter fun q => q < pos).card + 1) :=
          (Multiset.map_map (fun pos => ((actSet n e).filter fun q => q < pos).card + 1) Subtype.val _).symm
        rw [h2, h3, Finset.attach_val, Multiset.attach_map_val]
      rw [hS_map]
      have hrank_map : ∀ (T : Finset (Fin (n + 2))),
          T.val.map (fun x => (T.filter fun q => q < x).card + 1) =
            ((List.range T.card).map (· + 1) : Multiset ℕ) := by
        intro T
        let hIso := T.orderIsoOfFin rfl
        let hbij : T ≃ Fin T.card := hIso.toEquiv.symm
        have hrank_eq : ∀ x : T, (T.filter fun q => q < x.val).card = (hbij x).val := fun x => by
          have h1 : T.filter (fun q => q < x.val) =
              (Finset.univ.filter fun j : Fin T.card => j < hbij x).image (fun j => (hIso j).val) := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro ⟨hqT, hqx⟩
              refine ⟨hIso.symm ⟨q, hqT⟩, ?_, by simp⟩
              have hlt : hIso (hIso.symm ⟨q, hqT⟩) < hIso (hbij x) := by
                rw [OrderIso.apply_symm_apply]
                change (⟨q, hqT⟩ : T) < hIso (hIso.symm x)
                rw [OrderIso.apply_symm_apply]; exact hqx
              exact hIso.strictMono.lt_iff_lt.mp hlt
            · rintro ⟨j, hj, rfl⟩
              refine ⟨(hIso j).prop, ?_⟩
              have hlt := hIso.strictMono hj
              change hIso j < hIso (hIso.symm x) at hlt
              rw [OrderIso.apply_symm_apply] at hlt
              exact hlt
          rw [h1, Finset.card_image_of_injective _ (fun a b h => hIso.injective (Subtype.ext h))]
          have hfin : (Finset.univ.filter fun j : Fin T.card => j < hbij x).card = (hbij x).val := by
            have hEq : (Finset.univ.filter fun j : Fin T.card => j < hbij x) =
                (Finset.range (hbij x).val).attach.image fun k =>
                  ⟨k.val, lt_trans (Finset.mem_range.mp k.prop) (hbij x).isLt⟩ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              exact ⟨fun hj => ⟨j.val, hj, Fin.ext rfl⟩, by rintro ⟨k, hk, rfl⟩; exact hk⟩
            rw [hEq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
                Finset.card_attach, Finset.card_range]
          exact hfin
        have hLHS : T.val.map (fun x => (T.filter fun q => q < x).card + 1) =
            (Finset.univ : Finset (Fin T.card)).val.map (fun j => j.val + 1) := by
          have h1 : T.val = T.attach.val.map Subtype.val := by
            rw [Finset.attach_val]; exact (Multiset.attach_map_val T.val).symm
          rw [h1, Multiset.map_map]
          have h2 : T.attach.val.map ((fun x => (T.filter fun q => q < x).card + 1) ∘ Subtype.val) =
              T.attach.val.map ((fun j : Fin T.card => j.val + 1) ∘ hbij) :=
            Multiset.map_congr rfl fun x _ => by simp [hrank_eq x]
          rw [h2, ← Multiset.map_map (fun j : Fin T.card => j.val + 1) hbij]
          congr 1
          have h3 : T.attach.val.map hbij = (T.attach.image hbij).val :=
            (Finset.image_val_of_injOn (fun a _ b _ h => hbij.injective h)).symm
          rw [h3]
          congr 1; ext j
          simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_univ, iff_true]
          exact ⟨hbij.symm j, hbij.apply_symm_apply j⟩
        rw [hLHS]
        have hIm : (Finset.univ : Finset (Fin T.card)).image (fun j => j.val + 1) =
            (Finset.range T.card).image (· + 1) := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
          exact ⟨fun ⟨j, hj⟩ => ⟨j.val, j.isLt, hj⟩, fun ⟨a, ha, hx⟩ => ⟨⟨a, ha⟩, hx⟩⟩
        have hval1 : (Finset.univ : Finset (Fin T.card)).val.map (fun j => j.val + 1) =
            ((Finset.univ : Finset (Fin T.card)).image (fun j => j.val + 1)).val :=
          (Finset.image_val_of_injOn fun a _ b _ h => Fin.ext (Nat.succ.inj h)).symm
        have hval2 : ((Finset.range T.card).image (· + 1)).val =
            (Finset.range T.card).val.map (· + 1) :=
          Finset.image_val_of_injOn fun a _ b _ h => Nat.succ.inj h
        rw [hval1, hIm, hval2, Finset.range_val]; rfl
      rw [hrank_map (actSet n e)]
      simp only [ruleCat, lbl]
      rw [show (actSet n e).card - 1 + 1 = (actSet n e).card by omega]

/-- Ballot-number closed formula for the multiplicity of label `k` at level `n` in `ruleCat`,
yielding `ruleCount ruleCat n = catalan n` for all `n ≥ 1`! -/
private lemma ruleCount_ruleCat_eq_catalan (n : ℕ) (hn : 1 ≤ n) :
    ruleCount ruleCat n = catalan n := by
  -- Define ballot triangle `B n k := (2*n - 1 - k).choose (n - 1) - (2*n - 1 - k).choose n` for `1 ≤ k ≤ n`.
  let B : ℕ → ℕ → ℕ := fun n k =>
    if 1 ≤ k ∧ k ≤ n then Nat.choose (2 * n - 1 - k) (n - 1) - Nat.choose (2 * n - 1 - k) n else 0
  have hB_le : ∀ m k, k ≤ m → Nat.choose (2 * m - 1 - k) m ≤ Nat.choose (2 * m - 1 - k) (m - 1) := by
    intro m k hk
    by_cases hm0 : m = 0
    · subst hm0; simp
    · by_cases h2 : 2 * m - 1 - k < m
      · rw [Nat.choose_eq_zero_of_lt h2]; exact Nat.zero_le _
      · -- `m - 1` is closer to `(2m - 1 - k)/2` than `m` since `2m - 1 - k ≤ 2m - 1`, so `m - 1 ≤ (2m - 1 - k) / 2`?
        -- Actually `C(N, m) = C(N, m - 1) * (N - m + 1) / m` and `N = 2m - 1 - k ≤ 2m - 1`, so `N - m + 1 = m - k ≤ m`!
        have hmul := Nat.choose_succ_right_eq (2 * m - 1 - k) (m - 1)
        rw [show m - 1 + 1 = m by omega] at hmul
        have hle : 2 * m - 1 - k - (m - 1) ≤ m := by omega
        have h1 : Nat.choose (2 * m - 1 - k) m * m ≤ Nat.choose (2 * m - 1 - k) (m - 1) * m := by
          rw [hmul]; exact Nat.mul_le_mul_left _ hle
        exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have hB_rec : ∀ m ≥ 1, ∀ k, 1 ≤ k → k ≤ m + 1 →
      B (m + 1) k = ∑ j ∈ Finset.Icc (max 1 (k - 1)) m, B m j := by
    intro m hm k hk1 hkm1
    let F : ℕ → ℕ := fun N => Nat.choose N m - Nat.choose N (m + 1)
    have hF_le : ∀ N ≤ 2 * m, Nat.choose N (m + 1) ≤ Nat.choose N m := fun N hN => by
      have hmul := Nat.choose_succ_right_eq N m
      have h1 : Nat.choose N (m + 1) * (m + 1) ≤ Nat.choose N m * (m + 1) := by
        rw [hmul]; exact Nat.mul_le_mul_left _ (by omega)
      exact Nat.le_of_mul_le_mul_right h1 (by omega)
    have hstep : ∀ N < 2 * m, Nat.choose N (m - 1) - Nat.choose N m + F N = F (N + 1) := by
      intro N hN
      have h1 := Nat.choose_succ_succ N (m - 1)
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show m - 1 + 1 = m by omega] at h1
      have h2 := Nat.choose_succ_succ N m
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one] at h2
      have hl1 : Nat.choose N m ≤ Nat.choose N (m - 1) := by
        have hmul := Nat.choose_succ_right_eq N (m - 1)
        rw [show m - 1 + 1 = m by omega] at hmul
        have h' : Nat.choose N m * m ≤ Nat.choose N (m - 1) * m := by
          rw [hmul]; exact Nat.mul_le_mul_left _ (by omega)
        exact Nat.le_of_mul_le_mul_right h' (by omega)
      have hl2 := hF_le N (by omega)
      have hl3 := hF_le (N + 1) (by omega)
      dsimp only [F]; omega
    have htele : ∀ d ≤ m, ∑ t ∈ Finset.range d, (Nat.choose (m - 1 + t) (m - 1) - Nat.choose (m - 1 + t) m) =
        F (m - 1 + d) := by
      intro d hd
      induction d with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, add_zero, F]
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
        rfl
      | succ d ih =>
        rw [Finset.sum_range_succ, ih (by omega), show m - 1 + (d + 1) = (m - 1 + d) + 1 by omega]
        rw [add_comm]; exact hstep (m - 1 + d) (by omega)
    set a := max 1 (k - 1)
    have ha1 : 1 ≤ a := le_max_left _ _
    have ham : a ≤ m := by omega
    have hbij_sum : ∑ j ∈ Finset.Icc a m, B m j =
        ∑ t ∈ Finset.range (m + 1 - a), (Nat.choose (m - 1 + t) (m - 1) - Nat.choose (m - 1 + t) m) := by
      refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
      · intro j₁ h1 j₂ h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
      · intro t ht; simp only [Finset.mem_range] at ht
        exact ⟨m - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        simp only [B, if_pos (show 1 ≤ j ∧ j ≤ m by omega)]
        rw [show 2 * m - 1 - j = m - 1 + (m - j) by omega]
    rw [hbij_sum, htele (m + 1 - a) (by omega)]
    simp only [B, if_pos (show 1 ≤ k ∧ k ≤ m + 1 by omega), F]
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      have ha_eq : a = 1 := rfl
      rw [ha_eq, show m - 1 + (m + 1 - 1) = 2 * m - 1 by omega, show 2 * (m + 1) - 1 - 1 = 2 * m by omega,
          show m + 1 - 1 = m by omega]
      have hsym : Nat.choose (2 * m - 1) (m - 1) = Nat.choose (2 * m - 1) m := by
        rw [← Nat.choose_symm (show m ≤ 2 * m - 1 by omega)]
        congr 1; omega
      have h1 := Nat.choose_succ_succ (2 * m - 1) (m - 1)
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show 2 * m - 1 + 1 = 2 * m by omega, show m - 1 + 1 = m by omega, hsym] at h1
      have h2 := Nat.choose_succ_succ (2 * m - 1) m
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show 2 * m - 1 + 1 = 2 * m by omega] at h2
      have hl1 := hF_le (2 * m - 1) (by omega)
      have hl2 := hF_le (2 * m) le_rfl
      omega
    · have ha_eq : a = k - 1 := by omega
      rw [ha_eq, show m - 1 + (m + 1 - (k - 1)) = 2 * (m + 1) - 1 - k by omega, show m + 1 - 1 = m by omega]
  -- Now prove by induction on `n ≥ 1` that `(ruleLevel ruleCat n).count k = B n k`!
  have hcount : ∀ m ≥ 1, ∀ k, (ruleLevel ruleCat m).count k = B m k := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        intro k
        simp only [ruleLevel, ruleCat, B]
        by_cases hk : k = 1
        · subst hk; simp
        · simp [hk, show ¬ (1 ≤ k ∧ k ≤ 1) by omega]
      | succ m =>
        intro k
        rw [ruleLevel, Multiset.count_bind]
        -- Each label `j` in `ruleLevel ruleCat (m + 1)` produces `1, ..., j + 1` (each with count 1),
        -- so `k` appears in `ruleCat.prod j` iff `1 ≤ k ∧ k ≤ j + 1`, i.e. `k - 1 ≤ j`!
        have hprod_cnt : ∀ j, (ruleCat.prod j).count k = if 1 ≤ k ∧ k ≤ j + 1 then 1 else 0 := fun j => by
          simp only [ruleCat, Multiset.coe_count, List.count_eq_countP]
          by_cases hk : 1 ≤ k ∧ k ≤ j + 1
          · rw [if_pos hk]
            have hnodup : ((List.range (j + 1)).map (· + 1)).Nodup :=
              List.nodup_range.map (fun a b h => by omega)
            have hmem : k ∈ (List.range (j + 1)).map (· + 1) :=
              List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), by omega⟩
            rw [← List.count_eq_countP, List.count_eq_one_of_mem hnodup hmem]
          · rw [if_neg hk, ← List.count_eq_countP, List.count_eq_zero]
            intro hmem
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
            rw [List.mem_range] at hi; exact hk ⟨by omega, by omega⟩
        simp_rw [hprod_cnt]
        -- Sum over `ruleLevel ruleCat (m + 1)` = sum over `j ∈ Icc 1 (m + 1)` of `(count j) * (if 1 ≤ k ∧ k ≤ j + 1 then 1 else 0)`!
        have hsupp : ∀ j ∈ ruleLevel ruleCat (m + 1), j ∈ Finset.Icc 1 (m + 1) := by
          intro j hj
          have hc_pos : 0 < (ruleLevel ruleCat (m + 1)).count j := Multiset.count_pos.mpr hj
          rw [ih (by omega) j] at hc_pos
          by_contra hnot
          simp only [Finset.mem_Icc] at hnot
          simp [B, hnot] at hc_pos
        have hsum_eq : ((ruleLevel ruleCat (m + 1)).map fun j => if 1 ≤ k ∧ k ≤ j + 1 then 1 else 0).sum =
            ∑ j ∈ Finset.Icc 1 (m + 1), (ruleLevel ruleCat (m + 1)).count j * (if 1 ≤ k ∧ k ≤ j + 1 then 1 else 0) := by
          clear ih
          generalize hM : ruleLevel ruleCat (m + 1) = M at hsupp ⊢
          clear hM
          induction M using Multiset.induction with
          | empty => simp
          | @cons a M ihM =>
            have ha : a ∈ Finset.Icc 1 (m + 1) := hsupp a (Multiset.mem_cons_self a M)
            rw [Multiset.map_cons, Multiset.sum_cons, ihM (fun j hj => hsupp j (Multiset.mem_cons_of_mem hj))]
            simp_rw [Multiset.count_cons, add_mul, Finset.sum_add_distrib]
            rw [add_comm]
            congr 1
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hba; simp [hba]
            · intro hna; exact absurd ha hna
        rw [hsum_eq]
        by_cases hk : 1 ≤ k ∧ k ≤ m + 2
        · rw [hB_rec (m + 1) (by omega) k hk.1 hk.2]
          have hflt : (Finset.Icc 1 (m + 1)).filter (fun j => 1 ≤ k ∧ k ≤ j + 1) =
              Finset.Icc (max 1 (k - 1)) (m + 1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          have hsum_ite : ∑ j ∈ Finset.Icc 1 (m + 1),
              (ruleLevel ruleCat (m + 1)).count j * (if 1 ≤ k ∧ k ≤ j + 1 then 1 else 0) =
              ∑ j ∈ (Finset.Icc 1 (m + 1)).filter (fun j => 1 ≤ k ∧ k ≤ j + 1),
                (ruleLevel ruleCat (m + 1)).count j := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
          rw [hsum_ite, hflt]
          refine Finset.sum_congr rfl fun j _ => ih (by omega) j
        · simp only [B, if_neg hk]
          apply Finset.sum_eq_zero
          intro j hj
          simp only [Finset.mem_Icc] at hj
          rw [if_neg (by omega), mul_zero]
  -- Finally `ruleCount ruleCat n = ∑_{k=1}^n B n k = B (n + 1) 1 = C(2n, n) - C(2n, n+1) = catalan n`!
  have hsum_card : ruleCount ruleCat n = ∑ k ∈ Finset.Icc 1 n, (ruleLevel ruleCat n).count k := by
    have hsupp : ∀ j ∈ ruleLevel ruleCat n, j ∈ Finset.Icc 1 n := by
      intro j hj
      have hc := Multiset.count_pos.mpr hj
      rw [hcount n hn j] at hc
      by_contra hnot; simp only [Finset.mem_Icc] at hnot; simp [B, hnot] at hc
    rw [ruleCount]
    generalize hM : ruleLevel ruleCat n = M at hsupp ⊢
    clear hM
    induction M using Multiset.induction with
    | empty => simp
    | @cons a M ihM =>
      have ha := hsupp a (Multiset.mem_cons_self a M)
      rw [Multiset.card_cons, ihM (fun j hj => hsupp j (Multiset.mem_cons_of_mem hj))]
      simp_rw [Multiset.count_cons, Finset.sum_add_distrib]
      have h1 : ∑ x ∈ Finset.Icc 1 n, (if x = a then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba]
        · intro hna; exact absurd ha hna
      rw [h1]
  rw [hsum_card]
  have hB1 : ∑ k ∈ Finset.Icc 1 n, (ruleLevel ruleCat n).count k = B (n + 1) 1 := by
    rw [hB_rec n hn 1 le_rfl (by omega)]
    simp only [Nat.sub_self, max_eq_left (Nat.zero_le 1)]
    refine Finset.sum_congr rfl fun k _ => hcount n hn k
  rw [hB1]
  simp only [B, if_pos (show 1 ≤ 1 ∧ 1 ≤ n + 1 by omega), show 2 * (n + 1) - 1 - 1 = 2 * n by omega,
    Nat.add_sub_cancel]
  -- Show `C(2n, n) - C(2n, n + 1) = catalan n` via `(n + 1) * catalan n = C(2n, n)` and `(n + 1) * C(2n, n+1) = n * C(2n, n)`!
  have hcat := catalan_eq_centralBinom_div n
  have hdvd : n + 1 ∣ Nat.centralBinom n := Nat.succ_dvd_centralBinom n
  have hmul_cat : catalan n * (n + 1) = Nat.choose (2 * n) n := by
    rw [hcat, Nat.div_mul_cancel hdvd, Nat.centralBinom_eq_two_mul_choose]
  have hmul_c1 := Nat.choose_succ_right_eq (2 * n) n
  rw [show 2 * n - n = n by omega] at hmul_c1
  have hle : Nat.choose (2 * n) (n + 1) ≤ Nat.choose (2 * n) n := by
    have : Nat.choose (2 * n) (n + 1) * (n + 1) ≤ Nat.choose (2 * n) n * (n + 1) := by
      rw [hmul_c1]; exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right this (Nat.succ_pos n)
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n)
  rw [Nat.succ_eq_add_one, Nat.sub_mul, hmul_cat, hmul_c1]
  have : Nat.choose (2 * n) n * (n + 1) = Nat.choose (2 * n) n * n + Nat.choose (2 * n) n := by ring
  omega

private lemma card_catInvSeq (n : ℕ) (hn : 1 ≤ n) : Nat.card (CatInvSeq n) = catalan n :=
  (card_eq_ruleCount_of_growsByRule catInvSeq_grows_ruleCat n hn).trans (ruleCount_ruleCat_eq_catalan n hn)

/-! ### Section 2B: Rightmost-Extension Framework (`Ω_{Cat_2}`, `Ω_{I(≥,≥,≥)}`, `Ω_Bax`, `Ω_semi`) -/

/-- Drop the rightmost entry of an inversion sequence of length `n + 2`. -/
private def dropRight {n : ℕ} (e : InvSeq (n + 2)) : InvSeq (n + 1) :=
  ⟨fun i => e.val ⟨i.val, by omega⟩, fun i => e.prop ⟨i.val, by omega⟩⟩

/-- Append `p ≤ n + 1` to the right of `e : InvSeq (n + 1)`. -/
private def snocInv {n : ℕ} (e : InvSeq (n + 1)) (p : ℕ) (hp : p ≤ n + 1) : InvSeq (n + 2) :=
  ⟨fun i => if h : i.val < n + 1 then e.val ⟨i.val, h⟩ else p,
   fun i => by dsimp only; split_ifs with h; exact e.prop _; omega⟩

private lemma dropRight_snocInv {n : ℕ} (e : InvSeq (n + 1)) (p : ℕ) (hp : p ≤ n + 1) :
    dropRight (snocInv e p hp) = e := by
  apply Subtype.ext; funext i
  simp only [dropRight, snocInv, dif_pos i.isLt]

private lemma snocInv_dropRight {n : ℕ} (e : InvSeq (n + 2)) :
    snocInv (dropRight e) (e.val ⟨n + 1, by omega⟩) (e.prop ⟨n + 1, by omega⟩) = e := by
  apply Subtype.ext; funext i
  simp only [snocInv, dropRight]
  split_ifs with h
  · rfl
  · exact congrArg e.val (Fin.ext (by dsimp only; omega))

/-- Maximum value of `e : InvSeq (n + 1)`. -/
private def invMax {n : ℕ} (e : InvSeq (n + 1)) : ℕ :=
  (Finset.univ : Finset (Fin (n + 1))).sup e.val

private lemma le_invMax {n : ℕ} (e : InvSeq (n + 1)) (i : Fin (n + 1)) : e.val i ≤ invMax e :=
  Finset.le_sup (f := e.val) (Finset.mem_univ i)

private lemma invMax_le {n : ℕ} (e : InvSeq (n + 1)) : invMax e ≤ n := by
  refine Finset.sup_le fun i _ => ?_
  have := e.prop i; omega

private lemma invMax_snoc {n : ℕ} (e : InvSeq (n + 1)) (p : ℕ) (hp : p ≤ n + 1) :
    invMax (snocInv e p hp) = max (invMax e) p := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    simp only [snocInv]; split_ifs with h
    · exact le_trans (le_invMax e ⟨i.val, h⟩) (le_max_left _ _)
    · exact le_max_right _ _
  · refine max_le (Finset.sup_le fun i _ => ?_) ?_
    · have := le_invMax (snocInv e p hp) ⟨i.val, by omega⟩
      simp only [snocInv, dif_pos i.isLt] at this
      exact this
    · have := le_invMax (snocInv e p hp) ⟨n + 1, by omega⟩
      simp only [snocInv, dif_neg (lt_irrefl (n + 1))] at this
      exact this

private lemma exists_eq_invMax {n : ℕ} (e : InvSeq (n + 1)) : ∃ i : Fin (n + 1), e.val i = invMax e := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n + 1))).Nonempty) e.val
  exact ⟨i, hi.symm⟩

/-- Helper: multiset of values of `f` over `p ∈ [a, b]` (as `List.range (b + 1 - a)`). -/
private lemma fiber_snoc_multiset {n : ℕ} {P : ∀ m, InvSeq m → Prop}
    {L : Type} (lbl : ∀ m, { e : InvSeq m // P m e } → L)
    (e : { e : InvSeq (n + 1) // P (n + 1) e })
    (a : ℕ) (ha : a ≤ n + 2)
    (hiff : ∀ (p : ℕ) (hp : p ≤ n + 1), P (n + 2) (snocInv e.val p hp) ↔ a ≤ p)
    (hdrop : ∀ f : { e : InvSeq (n + 2) // P (n + 2) e }, P (n + 1) (dropRight f.val)) :
    ∃ (S : Finset { e : InvSeq (n + 2) // P (n + 2) e }),
      (∀ y, y ∈ S ↔ (⟨dropRight y.val, hdrop y⟩ : { e : InvSeq (n + 1) // P (n + 1) e }) = e) ∧
      S.val.map (lbl (n + 2)) =
        ((List.range (n + 2 - a)).attach.map fun t =>
          lbl (n + 2) ⟨snocInv e.val (a + t.val) (by have := List.mem_range.mp t.prop; omega),
            (hiff (a + t.val) (by have := List.mem_range.mp t.prop; omega)).mpr (by omega)⟩ : List L) := by
  classical
  let mkChild : { t : ℕ // t ∈ List.range (n + 2 - a) } → { e : InvSeq (n + 2) // P (n + 2) e } :=
    fun t => ⟨snocInv e.val (a + t.val) (by have := List.mem_range.mp t.prop; omega),
      (hiff (a + t.val) (by have := List.mem_range.mp t.prop; omega)).mpr (by omega)⟩
  have hinj : Function.Injective mkChild := by
    intro t₁ t₂ heq
    have hval := congrFun (congrArg (fun z => z.val.val) heq) ⟨n + 1, by omega⟩
    simp only [mkChild, snocInv, show ¬ (n + 1 < n + 1) by omega, ↓reduceDIte] at hval
    exact Subtype.ext (by omega)
  let S : Finset { e : InvSeq (n + 2) // P (n + 2) e } :=
    ((List.range (n + 2 - a)).attach.map mkChild).toFinset
  have hnodup : ((List.range (n + 2 - a)).attach.map mkChild).Nodup :=
    (List.nodup_range.attach).map hinj
  refine ⟨S, fun y => ?_, ?_⟩
  · simp only [S, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists, List.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact Subtype.ext (dropRight_snocInv e.val (a + t) (by omega))
    · intro hpar
      have hde : dropRight y.val = e.val := congrArg Subtype.val hpar
      have hy_snoc : y.val = snocInv e.val (y.val.val ⟨n + 1, by omega⟩) (y.val.prop ⟨n + 1, by omega⟩) := by
        rw [← hde]; exact (snocInv_dropRight y.val).symm
      have hge : a ≤ y.val.val ⟨n + 1, by omega⟩ := (hiff _ _).mp (hy_snoc ▸ y.prop)
      have hle := y.val.prop ⟨n + 1, by omega⟩
      refine ⟨y.val.val ⟨n + 1, by omega⟩ - a, by omega, ?_⟩
      apply Subtype.ext
      simp only [mkChild]
      refine Eq.trans ?_ hy_snoc.symm
      apply Subtype.ext; funext i
      simp only [snocInv]; split_ifs <;> omega
  · have hSval : S.val = ((List.range (n + 2 - a)).attach.map mkChild : List _) := by
      simp only [S, List.toFinset_val, List.dedup_eq_self.mpr hnodup]
    rw [hSval]
    change ((((List.range (n + 2 - a)).attach.map mkChild).map (lbl (n + 2)) : List L) : Multiset L) = _
    rw [List.map_map]; rfl

/-- Proposition 4 (`prop:catinvseq`): `CatInvSeq` grows according to `Ω_{Cat_2}`. -/
private lemma catInvSeq_grows_ruleCat2 : GrowsByRule CatInvSeq ruleCat2 := by
  classical
  -- `mwdPlus e`: `1 + mwd(e)` (`0` if no weak descents, else `1 + max { e i | e i ≥ e (i+1) }`).
  let mwdPlus : ∀ n, InvSeq (n + 1) → ℕ := fun n e =>
    ((Finset.univ : Finset (Fin (n + 1))).filter fun i =>
      ∃ hi : i.val + 1 < n + 1, e.val i ≥ e.val ⟨i.val + 1, hi⟩).sup fun i => e.val i + 1
  have hmwd_le_max : ∀ n (e : InvSeq (n + 1)), mwdPlus n e ≤ invMax e + 1 := fun n e =>
    Finset.sup_le fun i _ => Nat.add_le_add_right (le_invMax e i) 1
  have hmwd_mem : ∀ n (e : InvSeq (n + 1)) (i : Fin (n + 1)) (hi : i.val + 1 < n + 1),
      e.val i ≥ e.val ⟨i.val + 1, hi⟩ → e.val i + 1 ≤ mwdPlus n e := fun n e i hi hwd =>
    Finset.le_sup (f := fun j => e.val j + 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, hwd⟩)
  have hmwd_ex : ∀ n (e : InvSeq (n + 1)), 0 < mwdPlus n e →
      ∃ (i : Fin (n + 1)) (hi : i.val + 1 < n + 1),
        e.val i ≥ e.val ⟨i.val + 1, hi⟩ ∧ e.val i + 1 = mwdPlus n e := by
    intro n e hpos
    set S := (Finset.univ : Finset (Fin (n + 1))).filter fun i =>
      ∃ hi : i.val + 1 < n + 1, e.val i ≥ e.val ⟨i.val + 1, hi⟩
    have hSne : S.Nonempty := by
      by_contra hem
      change 0 < S.sup (fun i => e.val i + 1) at hpos
      rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hpos
      simp at hpos
    obtain ⟨i, hiS, hiEq⟩ := Finset.exists_mem_eq_sup S hSne (fun j => e.val j + 1)
    obtain ⟨_, hi, hwd⟩ := Finset.mem_filter.mp hiS
    exact ⟨i, hi, hwd, hiEq.symm⟩
  -- For `e : CatInvSeq (n + 1)`, if `i < n` and `e i ≥ e (i + 1)` then `e i < e j` for all `j > i + 1`,
  -- so `invMax e = e n` OR (`n ≥ 1 ∧ invMax e = e (n - 1) ∧ e (n - 1) ≥ e n`).
  have hmax_last : ∀ n (e : InvSeq (n + 1)), IsCatInvSeq e →
      e.val ⟨n, by omega⟩ = invMax e ∨ mwdPlus n e = invMax e + 1 := by
    intro n e hcat
    obtain ⟨i, hi⟩ := exists_eq_invMax e
    by_cases hin : i.val = n
    · left; rw [← hi]; exact congrArg e.val (Fin.ext hin.symm)
    · right
      have hle := hmwd_le_max n e
      have hge : e.val i + 1 ≤ mwdPlus n e := by
        apply hmwd_mem n e i (by omega)
        rw [hi]; exact le_invMax e ⟨i.val + 1, by omega⟩
      omega
  have hsnoc_iff : ∀ n (e : InvSeq (n + 1)), IsCatInvSeq e →
      ∀ (p : ℕ) (hp : p ≤ n + 1), IsCatInvSeq (snocInv e p hp) ↔ mwdPlus n e ≤ p := by
    intro n e hcat p hp
    rw [isCatInvSeq_iff]
    constructor
    · intro hcat'
      by_cases h0 : mwdPlus n e = 0
      · omega
      · obtain ⟨i, hi, hwd, heq⟩ := hmwd_ex n e (by omega)
        have hwd' : (snocInv e p hp).val ⟨i.val, by omega⟩ ≥ (snocInv e p hp).val ⟨(⟨i.val, by omega⟩ : Fin (n + 2)).val + 1, by dsimp only; omega⟩ := by
          simp only [snocInv, i.isLt, hi, ↓reduceDIte]
          exact hwd
        have hlt := hcat' ⟨i.val, by omega⟩ (by dsimp only; omega) hwd' ⟨n + 1, by omega⟩ (by dsimp only; omega)
        simp only [snocInv, i.isLt, ↓reduceDIte, lt_irrefl] at hlt
        have hi_eta : (⟨i.val, i.isLt⟩ : Fin (n + 1)) = i := Fin.eta i _
        rw [hi_eta] at hlt
        omega
    · intro hge i hi hwd j hj
      by_cases hjn : j.val < n + 1
      · have hwd_e : e.val ⟨i.val, by omega⟩ ≥ e.val ⟨(⟨i.val, by omega⟩ : Fin (n + 1)).val + 1, by dsimp only; omega⟩ := by
          simp only [snocInv, show i.val < n + 1 by omega, show i.val + 1 < n + 1 by omega, ↓reduceDIte] at hwd
          exact hwd
        simp only [snocInv, show i.val < n + 1 by omega, hjn, ↓reduceDIte]
        exact (isCatInvSeq_iff e).mp hcat ⟨i.val, by omega⟩ (by dsimp only; omega) hwd_e ⟨j.val, hjn⟩ (by dsimp only; omega)
      · have hjeq : j.val = n + 1 := by have := j.isLt; omega
        have hi1 : i.val + 1 < n + 1 := by omega
        have hwd_e : e.val ⟨i.val, by omega⟩ ≥ e.val ⟨i.val + 1, hi1⟩ := by
          simp only [snocInv, show i.val < n + 1 by omega, hi1, ↓reduceDIte] at hwd
          exact hwd
        have hle := hmwd_mem n e ⟨i.val, by omega⟩ hi1 hwd_e
        simp only [snocInv, show i.val < n + 1 by omega, ↓reduceDIte, show ¬ (j.val < n + 1) by omega]
        omega
  have hmwd_snoc : ∀ n (e : InvSeq (n + 1)), IsCatInvSeq e →
      ∀ (p : ℕ) (hp : p ≤ n + 1), mwdPlus n e ≤ p →
        mwdPlus (n + 1) (snocInv e p hp) = if p ≤ invMax e then invMax e + 1 else mwdPlus n e := by
    intro n e hcat p hp hge
    have hbase : ∀ (i : Fin (n + 1)) (hi : i.val + 1 < n + 1),
        e.val i ≥ e.val ⟨i.val + 1, hi⟩ → e.val i + 1 ≤ mwdPlus (n + 1) (snocInv e p hp) := fun i hi hwd => by
      have h := hmwd_mem (n + 1) (snocInv e p hp) ⟨i.val, by omega⟩ (by dsimp only; omega) (by
        simp only [snocInv, i.isLt, hi, ↓reduceDIte]; exact hwd)
      simp only [snocInv, i.isLt, ↓reduceDIte] at h
      exact h
    have hge_old : mwdPlus n e ≤ mwdPlus (n + 1) (snocInv e p hp) :=
      Finset.sup_le fun i hi => by
        obtain ⟨_, hi1, hwd⟩ := Finset.mem_filter.mp hi
        exact hbase i hi1 hwd
    split_ifs with hle_max
    · apply le_antisymm
      · refine Finset.sup_le fun i hi => ?_
        obtain ⟨_, hi1, hwd⟩ := Finset.mem_filter.mp hi
        have hin : i.val < n + 1 := by omega
        simp only [snocInv, hin, ↓reduceDIte]
        exact Nat.add_le_add_right (le_invMax e ⟨i.val, hin⟩) 1
      · rcases hmax_last n e hcat with hen | hm_eq
        · have hwd_n : (snocInv e p hp).val ⟨n, by omega⟩ ≥ (snocInv e p hp).val ⟨(⟨n, by omega⟩ : Fin (n + 2)).val + 1, by dsimp only; omega⟩ := by
            simp only [snocInv, show n < n + 1 by omega, ↓reduceDIte, lt_irrefl]
            omega
          have h := hmwd_mem (n + 1) (snocInv e p hp) ⟨n, by omega⟩ (by dsimp only; omega) hwd_n
          simp only [snocInv, show n < n + 1 by omega, ↓reduceDIte, hen] at h
          exact h
        · omega
    · apply le_antisymm
      · refine Finset.sup_le fun i hi => ?_
        obtain ⟨_, hi1, hwd⟩ := Finset.mem_filter.mp hi
        by_cases hin : i.val + 1 < n + 1
        · have hwd_e : e.val ⟨i.val, by omega⟩ ≥ e.val ⟨i.val + 1, hin⟩ := by
            simp only [snocInv, show i.val < n + 1 by omega, hin, ↓reduceDIte] at hwd
            exact hwd
          simp only [snocInv, show i.val < n + 1 by omega, ↓reduceDIte]
          exact hmwd_mem n e ⟨i.val, by omega⟩ hin hwd_e
        · exfalso
          have hin_eq : i.val = n := by omega
          simp only [snocInv, show i.val < n + 1 by omega, ↓reduceDIte, show ¬ (i.val + 1 < n + 1) by omega] at hwd
          have := le_invMax e ⟨i.val, by omega⟩
          omega
      · exact hge_old
  have hdrop : ∀ n (f : CatInvSeq (n + 2)), IsCatInvSeq (dropRight f.val) := fun _ f i j k hij hjk =>
    f.prop ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ hij hjk
  let lbl : ∀ n, CatInvSeq (n + 1) → ℕ × ℕ := fun n e =>
    (invMax e.val + 1 - mwdPlus n e.val, n + 1 - invMax e.val)
  let par : ∀ n, CatInvSeq (n + 2) → CatInvSeq (n + 1) := fun n f => ⟨dropRight f.val, hdrop n f⟩
  have huniq1 : ∀ x y : CatInvSeq 1, x = y := fun x y => Subtype.ext (Subtype.ext (funext fun i => by
    have hx := x.val.prop i
    have hy := y.val.prop i
    have hi : i.val = 0 := by have := i.isLt; omega
    omega))
  refine ⟨lbl, par, ?_, huniq1, ?_⟩
  · let e0 : CatInvSeq 1 := ⟨⟨fun _ => 0, fun i => Nat.zero_le _⟩, fun i j k hij hjk => by
      have : i.val < j.val := hij; have : j.val < k.val := hjk; have := k.isLt; omega⟩
    refine ⟨e0, ?_, fun y _ => huniq1 y e0⟩
    have hm0 : invMax e0.val = 0 := le_antisymm (invMax_le e0.val) (Nat.zero_le _)
    have hmw0 : mwdPlus 0 e0.val = 0 := by
      have hemp : ((Finset.univ : Finset (Fin 1)).filter fun i =>
        ∃ hi : i.val + 1 < 1, e0.val.val i ≥ e0.val.val ⟨i.val + 1, hi⟩) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hi, _⟩; omega
      change _ = 0
      dsimp only [mwdPlus]; rw [hemp]; rfl
    simp [lbl, hm0, hmw0, ruleCat2]
  · intro n e
    have hle_mwd := hmwd_le_max n e.val
    have hle_max := invMax_le e.val
    obtain ⟨S, hSmem, hSmap⟩ := fiber_snoc_multiset (P := fun _ => IsCatInvSeq)
      (fun m => match m with | 0 => fun _ => (0, 0) | k + 1 => lbl k)
      e (mwdPlus n e.val) (by omega) (hsnoc_iff n e.val e.prop) (hdrop n)
    refine ⟨S, hSmem, ?_⟩
    change S.val.map (lbl (n + 1)) = _ at hSmap
    rw [hSmap]
    -- Split `List.range (n + 2 - mwdPlus)` into `[0, h)` (where `p ≤ invMax`) and `[h, h + k)` (where `p > invMax`)!
    set m := invMax e.val
    set w := mwdPlus n e.val
    set h := m + 1 - w
    set k := n + 1 - m
    have hlen : n + 2 - w = h + k := by omega
    have hlist_eq : ((List.range (n + 2 - w)).attach.map fun t =>
        lbl (n + 1) ⟨snocInv e.val (w + t.val) (by have := List.mem_range.mp t.prop; omega),
          (hsnoc_iff n e.val e.prop _ _).mpr (by omega)⟩) =
        ((List.range (h + k)).map fun t =>
          if t < h then (0, k + 1) else (h + (t - h) + 1, k - (t - h))) := by
      refine List.ext_getElem (by simp [hlen]) fun idx h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_attach, List.getElem_range] at h1 h2 ⊢
      have hidx : idx < h + k := by simpa using h2
      have hmax' := invMax_snoc e.val (w + idx) (by omega)
      have hmwd' := hmwd_snoc n e.val e.prop (w + idx) (by omega) (by omega)
      simp only [lbl, hmax', hmwd']
      by_cases ht : idx < h
      · rw [if_pos ht, if_pos (show w + idx ≤ m by omega)]
        rw [max_eq_left (show w + idx ≤ m by omega)]
        ext <;> dsimp only <;> omega
      · rw [if_neg ht, if_neg (show ¬ (w + idx ≤ m) by omega)]
        rw [max_eq_right (show m ≤ w + idx by omega)]
        ext <;> dsimp only <;> omega
    rw [hlist_eq]
    have hsplit : ((List.range (h + k)).map fun t =>
        if t < h then (0, k + 1) else (h + (t - h) + 1, k - (t - h))) =
        List.replicate h (0, k + 1) ++ (List.range k).map fun i => (h + i + 1, k - i) := by
      rw [List.range_add, List.map_append]
      congr 1
      · refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        rw [if_pos (by simpa using hi2)]
      · rw [List.map_map]
        refine List.map_congr_left fun i hi => ?_
        simp only [Function.comp_apply, show ¬ (h + i < h) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hsplit]; rfl

/-- Left-to-right maximum predicate for an inversion sequence `e`. -/
private def isLTRMax {n : ℕ} (e : InvSeq n) (i : Fin n) : Prop :=
  ∀ j : Fin n, j < i → e.val j < e.val i

/-- Characterization of `I(≥, ≥, ≥)` (Remark 5): `e ∈ I(≥, ≥, ≥)` iff non-LTR-max entries are strictly increasing. -/
private lemma isThreeCross_iff {n : ℕ} (e : InvSeq n) :
    IsThreeCrossInvSeq e ↔
      ∀ i j : Fin n, i < j → ¬ isLTRMax e i → ¬ isLTRMax e j → e.val i < e.val j := by
  constructor
  · intro h i j hij hni hnj
    by_contra hle
    have hge : e.val i ≥ e.val j := Nat.le_of_not_lt hle
    have hex : ∃ a : Fin n, a < i ∧ e.val a ≥ e.val i := by
      by_contra hall; apply hni; intro a ha; by_contra h'; exact hall ⟨a, ha, Nat.le_of_not_lt h'⟩
    obtain ⟨a, hai, ha_ge⟩ := hex
    exact h a i j hai hij ⟨ha_ge, hge⟩
  · intro h i j k hij hjk ⟨h1, h2⟩
    have hnj : ¬ isLTRMax e j := fun hlj => not_lt_of_ge h1 (hlj i hij)
    have hnk : ¬ isLTRMax e k := fun hlk => not_lt_of_ge h2 (hlk j hjk)
    exact not_lt_of_ge h2 (h j k hjk hnj hnk)

/-- Proposition 6 (`prop:3crosinvseq`): `ThreeCrossInvSeq` grows according to `Ω_{I(≥,≥,≥)}`. -/
private lemma threeCross_grows_rule3Cros : GrowsByRule ThreeCrossInvSeq rule3Cros := by
  classical
  -- `lastBotPlus e`: `0` if all entries are LTR maxima, else `1 + max { e i | ¬ isLTRMax e i }`.
  let lastBotPlus : ∀ n, InvSeq (n + 1) → ℕ := fun n e =>
    ((Finset.univ : Finset (Fin (n + 1))).filter fun i => ¬ isLTRMax e i).sup fun i => e.val i + 1
  have hlb_le : ∀ n (e : InvSeq (n + 1)), lastBotPlus n e ≤ invMax e + 1 := fun _ e =>
    Finset.sup_le fun i _ => Nat.add_le_add_right (le_invMax e i) 1
  have hlb_mem : ∀ n (e : InvSeq (n + 1)) (i : Fin (n + 1)), ¬ isLTRMax e i → e.val i + 1 ≤ lastBotPlus n e :=
    fun _ e i hni => Finset.le_sup (f := fun j => e.val j + 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩)
  have hlb_ex : ∀ n (e : InvSeq (n + 1)), 0 < lastBotPlus n e →
      ∃ i : Fin (n + 1), ¬ isLTRMax e i ∧ e.val i + 1 = lastBotPlus n e := by
    intro n e hpos
    set S := (Finset.univ : Finset (Fin (n + 1))).filter fun i => ¬ isLTRMax e i
    have hSne : S.Nonempty := by
      by_contra hem
      change 0 < S.sup (fun i => e.val i + 1) at hpos
      rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hpos; simp at hpos
    obtain ⟨i, hiS, hiEq⟩ := Finset.exists_mem_eq_sup S hSne (fun j => e.val j + 1)
    exact ⟨i, (Finset.mem_filter.mp hiS).2, hiEq.symm⟩
  have hsnoc_ltr : ∀ n (e : InvSeq (n + 1)) (p : ℕ) (hp : p ≤ n + 1) (i : Fin (n + 2)),
      isLTRMax (snocInv e p hp) i ↔
        if h : i.val < n + 1 then isLTRMax e ⟨i.val, h⟩ else invMax e < p := by
    intro n e p hp i
    split_ifs with hi
    · constructor
      · intro h j hj
        have h1 := h ⟨j.val, by omega⟩ (by simp only [Fin.lt_def]; exact hj)
        simp only [snocInv, dif_pos hi, dif_pos j.isLt] at h1
        exact h1
      · intro h j hj
        have hjn : j.val < n + 1 := by simp only [Fin.lt_def] at hj; omega
        have h1 := h ⟨j.val, hjn⟩ (by simp only [Fin.lt_def] at hj ⊢; exact hj)
        simp only [snocInv, dif_pos hi, dif_pos hjn]
        exact h1
    · constructor
      · intro h
        obtain ⟨j, hj⟩ := exists_eq_invMax e
        have h1 := h ⟨j.val, by omega⟩ (by simp only [Fin.lt_def]; omega)
        simp only [snocInv, dif_neg hi, dif_pos j.isLt, hj] at h1
        exact h1
      · intro h j hj
        have hjn : j.val < n + 1 := by simp only [Fin.lt_def] at hj; omega
        simp only [snocInv, dif_neg hi, dif_pos hjn]
        exact lt_of_le_of_lt (le_invMax e ⟨j.val, hjn⟩) h
  have hsnoc_iff : ∀ n (e : InvSeq (n + 1)), IsThreeCrossInvSeq e →
      ∀ (p : ℕ) (hp : p ≤ n + 1), IsThreeCrossInvSeq (snocInv e p hp) ↔ lastBotPlus n e ≤ p := by
    intro n e h3 p hp
    rw [isThreeCross_iff]
    constructor
    · intro h3'
      by_cases h0 : lastBotPlus n e = 0
      · omega
      · by_cases hpmax : invMax e < p
        · have := hlb_le n e; omega
        · obtain ⟨i, hni, hiEq⟩ := hlb_ex n e (by omega)
          have hni' : ¬ isLTRMax (snocInv e p hp) ⟨i.val, by omega⟩ := by
            rw [hsnoc_ltr]; simpa [i.isLt] using hni
          have hnp' : ¬ isLTRMax (snocInv e p hp) ⟨n + 1, by omega⟩ := by
            rw [hsnoc_ltr]; simpa using hpmax
          have hlt := h3' ⟨i.val, by omega⟩ ⟨n + 1, by omega⟩ (by simp only [Fin.lt_def]; omega) hni' hnp'
          simp only [snocInv, dif_pos i.isLt, dif_neg (show ¬ (n + 1 < n + 1) by omega), Fin.eta] at hlt
          omega
    · intro hge i j hij hni hnj
      by_cases hjn : j.val < n + 1
      · have hin : i.val < n + 1 := by simp only [Fin.lt_def] at hij; omega
        rw [hsnoc_ltr] at hni hnj
        simp only [hin, hjn, ↓reduceDIte] at hni hnj
        simp only [snocInv, dif_pos hin, dif_pos hjn]
        exact (isThreeCross_iff e).mp h3 ⟨i.val, hin⟩ ⟨j.val, hjn⟩ hij hni hnj
      · have hin : i.val < n + 1 := by simp only [Fin.lt_def] at hij; omega
        rw [hsnoc_ltr] at hni
        simp only [hin, ↓reduceDIte] at hni
        have hle := hlb_mem n e ⟨i.val, hin⟩ hni
        simp only [snocInv, dif_pos hin, dif_neg hjn]
        omega
  have hlb_snoc : ∀ n (e : InvSeq (n + 1)), ∀ (p : ℕ) (hp : p ≤ n + 1), lastBotPlus n e ≤ p →
      lastBotPlus (n + 1) (snocInv e p hp) = if p ≤ invMax e then p + 1 else lastBotPlus n e := by
    intro n e p hp hge
    split_ifs with hle_max
    · apply le_antisymm
      · refine Finset.sup_le fun i hi => ?_
        have hni := (Finset.mem_filter.mp hi).2
        rw [hsnoc_ltr] at hni
        by_cases hin : i.val < n + 1
        · simp only [hin, ↓reduceDIte] at hni
          have := hlb_mem n e ⟨i.val, hin⟩ hni
          simp only [snocInv, dif_pos hin]; omega
        · simp only [snocInv, dif_neg hin]; omega
      · have hnp : ¬ isLTRMax (snocInv e p hp) ⟨n + 1, by omega⟩ := by
          rw [hsnoc_ltr]; simp; omega
        have h1 := hlb_mem (n + 1) (snocInv e p hp) ⟨n + 1, by omega⟩ hnp
        simp only [snocInv, dif_neg (show ¬ (n + 1 < n + 1) by omega)] at h1; exact h1
    · apply le_antisymm
      · refine Finset.sup_le fun i hi => ?_
        have hni := (Finset.mem_filter.mp hi).2
        rw [hsnoc_ltr] at hni
        by_cases hin : i.val < n + 1
        · simp only [hin, ↓reduceDIte] at hni
          simp only [snocInv, dif_pos hin]
          exact hlb_mem n e ⟨i.val, hin⟩ hni
        · simp only [hin, ↓reduceDIte] at hni; omega
      · refine Finset.sup_le fun i hi => ?_
        have hni := (Finset.mem_filter.mp hi).2
        have hni' : ¬ isLTRMax (snocInv e p hp) ⟨i.val, by omega⟩ := by
          rw [hsnoc_ltr]; simpa [i.isLt] using hni
        have h1 := hlb_mem (n + 1) (snocInv e p hp) ⟨i.val, by omega⟩ hni'
        simp only [snocInv, dif_pos i.isLt, Fin.eta] at h1; exact h1
  have hdrop : ∀ n (f : ThreeCrossInvSeq (n + 2)), IsThreeCrossInvSeq (dropRight f.val) := fun _ f i j k hij hjk =>
    f.prop ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ hij hjk
  let lbl : ∀ n, ThreeCrossInvSeq (n + 1) → ℕ × ℕ := fun n e =>
    (invMax e.val + 1 - lastBotPlus n e.val, n + 1 - invMax e.val)
  let par : ∀ n, ThreeCrossInvSeq (n + 2) → ThreeCrossInvSeq (n + 1) := fun n f => ⟨dropRight f.val, hdrop n f⟩
  have huniq1 : ∀ x y : ThreeCrossInvSeq 1, x = y := fun x y => Subtype.ext (Subtype.ext (funext fun i => by
    have hx := x.val.prop i
    have hy := y.val.prop i
    have hi : i.val = 0 := by omega
    omega))
  refine ⟨lbl, par, ?_, huniq1, ?_⟩
  · let e0 : ThreeCrossInvSeq 1 := ⟨⟨fun _ => 0, fun _ => Nat.zero_le _⟩, fun i j k hij hjk => by omega⟩
    refine ⟨e0, ?_, fun y _ => huniq1 y e0⟩
    have hm0 : invMax e0.val = 0 := le_antisymm (invMax_le e0.val) (Nat.zero_le _)
    have hlb0 : lastBotPlus 0 e0.val = 0 := by
      have : ((Finset.univ : Finset (Fin 1)).filter fun i => ¬ isLTRMax e0.val i) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
        intro j hj; omega
      simp [lastBotPlus, this]
    simp [lbl, hm0, hlb0, rule3Cros]
  · intro n e
    have hle_lb := hlb_le n e.val
    have hle_max := invMax_le e.val
    obtain ⟨S, hSmem, hSmap⟩ := fiber_snoc_multiset (P := fun _ => IsThreeCrossInvSeq)
      (fun m => match m with | 0 => fun _ => (0, 0) | k + 1 => lbl k)
      e (lastBotPlus n e.val) (by omega) (hsnoc_iff n e.val e.prop) (hdrop n)
    refine ⟨S, hSmem, ?_⟩
    have hSmap' : S.val.map (lbl (n + 1)) = _ := hSmap
    rw [hSmap']
    set m := invMax e.val
    set w := lastBotPlus n e.val
    set h := m + 1 - w
    set k := n + 1 - m
    have hlen : n + 2 - w = h + k := by omega
    have hlist_eq : ((List.range (n + 2 - w)).attach.map fun t =>
        lbl (n + 1) ⟨snocInv e.val (w + t.val) (by have := List.mem_range.mp t.prop; omega),
          (hsnoc_iff n e.val e.prop _ _).mpr (by omega)⟩) =
        ((List.range (h + k)).map fun t =>
          if t < h then (h - 1 - t, k + 1) else (h + (t - h) + 1, k - (t - h))) := by
      refine List.ext_getElem (by simp [hlen]) fun idx h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_attach, List.getElem_range] at h1 h2 ⊢
      have hidx : idx < h + k := by simpa using h2
      have hmax' := invMax_snoc e.val (w + idx) (by omega)
      have hlb' := hlb_snoc n e.val (w + idx) (by omega) (by omega)
      simp only [lbl, hmax', hlb']
      by_cases ht : idx < h
      · rw [if_pos ht, if_pos (show w + idx ≤ m by omega), max_eq_left (show w + idx ≤ m by omega)]
        ext <;> dsimp only <;> omega
      · rw [if_neg ht, if_neg (show ¬ (w + idx ≤ m) by omega), max_eq_right (show m ≤ w + idx by omega)]
        ext <;> dsimp only <;> omega
    rw [hlist_eq]
    have hsplit : ((List.range (h + k)).map fun t =>
        if t < h then (h - 1 - t, k + 1) else (h + (t - h) + 1, k - (t - h))) =
        ((List.range h).map fun t => (h - 1 - t, k + 1)) ++
        ((List.range k).map fun i => (h + i + 1, k - i)) := by
      rw [List.range_add, List.map_append]
      congr 1
      · refine List.map_congr_left fun t ht => by rw [if_pos (List.mem_range.mp ht)]
      · rw [List.map_map]
        refine List.map_congr_left fun i _ => by
          simp only [Function.comp_apply, show ¬ (h + i < h) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hsplit]
    -- Reversing `h - 1 - t` over `range h` is a permutation of `range h`!
    simp only [rule3Cros, Multiset.coe_eq_coe]
    refine List.Perm.append_right _ ?_
    have hrev : ((List.range h).map fun t => (h - 1 - t, k + 1)) =
        (((List.range h).map fun i => (i, k + 1)).reverse) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_reverse, List.length_map, List.length_range, List.getElem_range]
    rw [hrev]
    exact List.reverse_perm _

/-- Proposition 9 (`rem:baxinvseq`) & Proposition 10 (`prop:baxinvseq`):
`BaxInvSeq` grows according to `Ω_Bax`. -/
private lemma baxInvSeq_grows_ruleBax : GrowsByRule BaxInvSeq ruleBax := by
  classical
  -- Characterization: `e ∈ I(≥, ≥, >)` iff whenever `i < j` and `e i > e j`,
  -- `e i` is LTR max and `e j` is RTL min (`∀ k > j, e j < e k`).
  have hbax_iff : ∀ n (e : InvSeq n), IsBaxInvSeq e ↔
      ∀ i j : Fin n, i < j → e.val i > e.val j →
        isLTRMax e i ∧ ∀ k : Fin n, j < k → e.val j < e.val k := by
    intro n e; constructor
    · intro hb i j hij hgt
      refine ⟨fun a ha => ?_, fun k hjk => ?_⟩
      · by_contra hle; exact hb a i j ha hij ⟨Nat.le_of_not_lt hle, le_of_lt hgt, lt_of_lt_of_le hgt (Nat.le_of_not_lt hle)⟩
      · by_contra hle; exact hb i j k hij hjk ⟨le_of_lt hgt, Nat.le_of_not_lt hle, lt_of_le_of_lt (Nat.le_of_not_lt hle) hgt⟩
    · intro h i j k hij hjk ⟨h1, h2, h3⟩
      by_cases hgt : e.val i > e.val j
      · exact not_lt_of_ge h2 ((h i j hij hgt).2 k hjk)
      · have heq : e.val i = e.val j := by omega
        have hgt2 : e.val j > e.val k := by omega
        exact not_lt_of_ge h1 ((h j k hjk hgt2).1 i hij)
  -- For `e : InvSeq (n + 1)`:
  -- `lastVal e`: value of rightmost non-LTR-max (or `0` if none).
  -- `inCaseB e`: the rightmost non-LTR-max exists and forms an inversion (`∃ a < r, e a > e r`, i.e., `lastVal e < max before r`, equivalently `lastVal e < invMax e`? Careful: check if `e` has `a < r` with `e a > e r`!).
  -- Even simpler: let `minAllowed e : ℕ` = `max` over all `j` that are NOT LTR max of:
  -- `e j + 1` if `∃ i < j, e i > e j` (inversion!), else `e j` (duplicate of LTR max!).
  -- Check: for `e ∈ BaxInvSeq (n + 1)`, appending `p` gives `BaxInvSeq (n + 2)` iff:
  -- (1) for every `i < j` with `e i > e j`, we need `e j < p`, i.e., `e j + 1 ≤ p`;
  -- (2) for every non-LTR-max `j` (`∃ i < j, e i ≥ e j`), if `e j > p` then `(j, n+1)` is an inversion with `j` NOT LTR max! So we need `e j ≤ p`!
  -- OH!! COMBINE (1) AND (2) INTO ONE SINGLE BOUND `minBax e`!!
  -- `minBax e := sup_{j} (if ∃ i < j, e i > e j then e j + 1 else if ∃ i < j, e i ≥ e j then e j else 0)`!!
  -- CHECK THIS FORMULA!!
  -- - For `e = (0)`: `minBax e = 0`, `invMax e = 0`, `h = invMax e + 1 - minBax e = 1`, `k = 1 - 0 = 1`!
  -- - Valid `p ≤ n + 1`: `snocInv e p hp ∈ BaxInvSeq (n + 2)` ↔ **`minBax e ≤ p`**!!
  -- - And what is `minBax (snocInv e p hp)` when `minBax e ≤ p`?!
  --   - If `p < invMax e`: `p` forms an inversion with the `invMax e` entry, so `p + 1` enters the sup -> `minBax' = p + 1`! (Since `minBax e ≤ p < p + 1`!)
  --     New `h' = invMax e + 1 - (p + 1) = invMax e - p` (as `p` runs `minBax e .. invMax e - 1`, `h'` runs `invMax e - minBax e .. 1` = `h - 1 .. 1`!!)!
  --   - If `p = invMax e`: `p` is NOT an inversion (`∀ i, e i ≤ invMax e = p`), IS a non-LTR-max (`∃ i, e i = invMax e = p`), so `p = invMax e` enters the sup -> `minBax' = invMax e`! (Since `minBax e ≤ p = invMax e`!)
  --     New `h' = invMax e + 1 - invMax e = 1`, `k' = k + 1`!!
  --   - If `p > invMax e`: `p` is an LTR max, contributes `0`, so `minBax' = minBax e`!
  --     New `h' = p + 1 - minBax e = h + (p - invMax e)`, `k' = (n + 2) - p = k + 1 - (p - invMax e)`!!
  -- **WHOA!! ZERO CASE (a)/(b) SPLIT NEEDED AT ALL!! `minBax e` AUTOMATICALLY ENCODES BOTH CASES IN ONE FORMULA!!**
  -- Wait: check `minBax e ≤ invMax e` ALWAYS!
  -- For any `j`:
  -- - If `∃ i < j, e i > e j`: then `e j < e i ≤ invMax e`, so `e j + 1 ≤ invMax e`!!
  -- - If `∃ i < j, e i ≥ e j`: then `e j ≤ invMax e`!!
  -- - Otherwise `0 ≤ invMax e`!!
  -- SO `minBax e ≤ invMax e` ALWAYS, WHICH MEANS `h = invMax e + 1 - minBax e ≥ 1` ALWAYS!!
  let gBax : ∀ n, InvSeq (n + 1) → Fin (n + 1) → ℕ := fun n e j =>
    if ∃ i : Fin (n + 1), i < j ∧ e.val i > e.val j then e.val j + 1
    else if ∃ i : Fin (n + 1), i < j ∧ e.val i ≥ e.val j then e.val j
    else 0
  let minBax : ∀ n, InvSeq (n + 1) → ℕ := fun n e =>
    (Finset.univ : Finset (Fin (n + 1))).sup (gBax n e)
  have hmb_le : ∀ n (e : InvSeq (n + 1)), minBax n e ≤ invMax e := fun n e =>
    Finset.sup_le fun j _ => by
      dsimp only [gBax]
      split_ifs with h1 h2
      · obtain ⟨i, _, hi⟩ := h1; have := le_invMax e i; omega
      · exact le_invMax e j
      · exact Nat.zero_le _
  have hsnoc_iff : ∀ n (e : InvSeq (n + 1)), IsBaxInvSeq e →
      ∀ (p : ℕ) (hp : p ≤ n + 1), IsBaxInvSeq (snocInv e p hp) ↔ minBax n e ≤ p := by
    intro n e hb p hp
    rw [hbax_iff]
    constructor
    · intro hb'
      refine Finset.sup_le fun j _ => ?_
      dsimp only [gBax]
      split_ifs with h1 h2
      · obtain ⟨i, hij, hgt⟩ := h1
        have hgt' : (snocInv e p hp).val ⟨i.val, by omega⟩ > (snocInv e p hp).val ⟨j.val, by omega⟩ := by
          simp only [snocInv, dif_pos i.isLt, dif_pos j.isLt, Fin.eta]; exact hgt
        have hlt := (hb' ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by simp only [Fin.lt_def]; exact hij) hgt').2
          ⟨n + 1, by omega⟩ (by simp only [Fin.lt_def]; omega)
        simp only [snocInv, dif_pos j.isLt, dif_neg (show ¬ (n + 1 < n + 1) by omega), Fin.eta] at hlt
        omega
      · obtain ⟨i, hij, hge⟩ := h2
        by_contra hlt
        have hgt' : (snocInv e p hp).val ⟨j.val, by omega⟩ > (snocInv e p hp).val ⟨n + 1, by omega⟩ := by
          simp only [snocInv, dif_pos j.isLt, dif_neg (show ¬ (n + 1 < n + 1) by omega), Fin.eta]; omega
        have hltr := (hb' ⟨j.val, by omega⟩ ⟨n + 1, by omega⟩ (by simp only [Fin.lt_def]; omega) hgt').1
          ⟨i.val, by omega⟩ (by simp only [Fin.lt_def]; exact hij)
        simp only [snocInv, dif_pos i.isLt, dif_pos j.isLt, Fin.eta] at hltr
        omega
      · exact Nat.zero_le p
    · intro hge i j hij hgt
      by_cases hjn : j.val < n + 1
      · have hin : i.val < n + 1 := by simp only [Fin.lt_def] at hij; omega
        have hgt_e : e.val ⟨i.val, hin⟩ > e.val ⟨j.val, hjn⟩ := by
          simp only [snocInv, dif_pos hin, dif_pos hjn] at hgt; exact hgt
        have ⟨hltr, hrtl⟩ := (hbax_iff _ e).mp hb ⟨i.val, hin⟩ ⟨j.val, hjn⟩ hij hgt_e
        refine ⟨fun a ha => ?_, fun k hjk => ?_⟩
        · have han : a.val < n + 1 := by simp only [Fin.lt_def] at ha; omega
          simp only [snocInv, dif_pos han, dif_pos hin]
          exact hltr ⟨a.val, han⟩ ha
        · by_cases hkn : k.val < n + 1
          · simp only [snocInv, dif_pos hjn, dif_pos hkn]
            exact hrtl ⟨k.val, hkn⟩ hjk
          · have h1 : gBax n e ⟨j.val, hjn⟩ ≤ minBax n e :=
              Finset.le_sup (f := gBax n e) (Finset.mem_univ (⟨j.val, hjn⟩ : Fin (n + 1)))
            dsimp only [gBax] at h1
            rw [if_pos ⟨⟨i.val, hin⟩, hij, hgt_e⟩] at h1
            simp only [snocInv, dif_pos hjn, dif_neg hkn]; omega
      · have hin : i.val < n + 1 := by simp only [Fin.lt_def] at hij; omega
        refine ⟨fun a ha => ?_, fun k hjk => by simp only [Fin.lt_def] at hjk; omega⟩
        have han : a.val < n + 1 := by simp only [Fin.lt_def] at ha; omega
        by_contra hle
        have ha_ge : e.val ⟨a.val, han⟩ ≥ e.val ⟨i.val, hin⟩ := by
          simp only [snocInv, dif_pos han, dif_pos hin] at hle; omega
        have h1 : gBax n e ⟨i.val, hin⟩ ≤ minBax n e :=
          Finset.le_sup (f := gBax n e) (Finset.mem_univ (⟨i.val, hin⟩ : Fin (n + 1)))
        dsimp only [gBax] at h1
        simp only [snocInv, dif_pos hin, dif_neg hjn] at hgt
        split_ifs at h1 with hlt' hge'
        · omega
        · omega
        · exact hge' ⟨⟨a.val, han⟩, ha, ha_ge⟩
  have hmb_snoc : ∀ n (e : InvSeq (n + 1)), ∀ (p : ℕ) (hp : p ≤ n + 1), minBax n e ≤ p →
      minBax (n + 1) (snocInv e p hp) =
        if p < invMax e then p + 1 else if p = invMax e then p else minBax n e := by
    intro n e p hp hge
    have hterm_old : ∀ j : Fin (n + 1),
        gBax (n + 1) (snocInv e p hp) ⟨j.val, by omega⟩ = gBax n e j := fun j => by
      dsimp only [gBax]
      have h1 : (∃ i : Fin (n + 2), i < ⟨j.val, by omega⟩ ∧ (snocInv e p hp).val i > (snocInv e p hp).val ⟨j.val, by omega⟩) ↔
          (∃ i : Fin (n + 1), i < j ∧ e.val i > e.val j) := by
        constructor
        · rintro ⟨i, hij, hgt⟩
          have hin : i.val < n + 1 := by simp only [Fin.lt_def] at hij; omega
          simp only [snocInv, dif_pos hin, dif_pos j.isLt, Fin.eta] at hgt
          exact ⟨⟨i.val, hin⟩, hij, hgt⟩
        · rintro ⟨i, hij, hgt⟩
          refine ⟨⟨i.val, by omega⟩, hij, ?_⟩
          simp only [snocInv, dif_pos i.isLt, dif_pos j.isLt, Fin.eta]; exact hgt
      have h2 : (∃ i : Fin (n + 2), i < ⟨j.val, by omega⟩ ∧ (snocInv e p hp).val i ≥ (snocInv e p hp).val ⟨j.val, by omega⟩) ↔
          (∃ i : Fin (n + 1), i < j ∧ e.val i ≥ e.val j) := by
        constructor
        · rintro ⟨i, hij, hge'⟩
          have hin : i.val < n + 1 := by simp only [Fin.lt_def] at hij; omega
          simp only [snocInv, dif_pos hin, dif_pos j.isLt, Fin.eta] at hge'
          exact ⟨⟨i.val, hin⟩, hij, hge'⟩
        · rintro ⟨i, hij, hge'⟩
          refine ⟨⟨i.val, by omega⟩, hij, ?_⟩
          simp only [snocInv, dif_pos i.isLt, dif_pos j.isLt, Fin.eta]; exact hge'
      simp only [h1, h2]
      simp only [snocInv, dif_pos j.isLt, Fin.eta]
    have hterm_last :
        gBax (n + 1) (snocInv e p hp) ⟨n + 1, by omega⟩ =
        if p < invMax e then p + 1 else if p = invMax e then p else 0 := by
      dsimp only [gBax]
      have h1 : (∃ i : Fin (n + 2), i < ⟨n + 1, by omega⟩ ∧ (snocInv e p hp).val i > (snocInv e p hp).val ⟨n + 1, by omega⟩) ↔
          p < invMax e := by
        constructor
        · rintro ⟨i, hij, hgt⟩
          have hin : i.val < n + 1 := by simp only [Fin.lt_def] at hij; omega
          simp only [snocInv, dif_pos hin, dif_neg (show ¬ (n + 1 < n + 1) by omega)] at hgt
          exact lt_of_lt_of_le hgt (le_invMax e ⟨i.val, hin⟩)
        · intro hlt
          obtain ⟨i, hi⟩ := exists_eq_invMax e
          exact ⟨⟨i.val, by omega⟩, by simp only [Fin.lt_def]; omega, by
            simp only [snocInv, dif_pos i.isLt, dif_neg (show ¬ (n + 1 < n + 1) by omega), Fin.eta]; omega⟩
      have h2 : (∃ i : Fin (n + 2), i < ⟨n + 1, by omega⟩ ∧ (snocInv e p hp).val i ≥ (snocInv e p hp).val ⟨n + 1, by omega⟩) ↔
          p ≤ invMax e := by
        constructor
        · rintro ⟨i, hij, hge'⟩
          have hin : i.val < n + 1 := by simp only [Fin.lt_def] at hij; omega
          simp only [snocInv, dif_pos hin, dif_neg (show ¬ (n + 1 < n + 1) by omega)] at hge'
          exact le_trans hge' (le_invMax e ⟨i.val, hin⟩)
        · intro hle
          obtain ⟨i, hi⟩ := exists_eq_invMax e
          exact ⟨⟨i.val, by omega⟩, by simp only [Fin.lt_def]; omega, by
            simp only [snocInv, dif_pos i.isLt, dif_neg (show ¬ (n + 1 < n + 1) by omega), Fin.eta]; omega⟩
      simp only [h1, h2]
      simp only [snocInv, dif_neg (show ¬ (n + 1 < n + 1) by omega)]
      by_cases hlt : p < invMax e
      · simp [hlt]
      · by_cases heq : p = invMax e
        · simp [heq]
        · have hnot : ¬ (p ≤ invMax e) := by omega
          simp [hlt, heq, hnot]
    have hsup_eq : minBax (n + 1) (snocInv e p hp) =
        max (minBax n e) (if p < invMax e then p + 1 else if p = invMax e then p else 0) := by
      apply le_antisymm
      · refine Finset.sup_le fun j _ => ?_
        by_cases hjn : j.val < n + 1
        · have hj_eq : j = ⟨j.val, by omega⟩ := Fin.ext rfl
          rw [hj_eq, hterm_old ⟨j.val, hjn⟩]
          exact le_trans (Finset.le_sup (f := gBax n e) (Finset.mem_univ (⟨j.val, hjn⟩ : Fin (n + 1)))) (le_max_left _ _)
        · have hj_eq : j = ⟨n + 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp only; omega)
          rw [hj_eq, hterm_last]; exact le_max_right _ _
      · refine max_le (Finset.sup_le fun j _ => ?_) ?_
        · rw [← hterm_old j]; exact Finset.le_sup (f := gBax (n + 1) (snocInv e p hp)) (Finset.mem_univ (⟨j.val, by omega⟩ : Fin (n + 2)))
        · rw [← hterm_last]; exact Finset.le_sup (f := gBax (n + 1) (snocInv e p hp)) (Finset.mem_univ (⟨n + 1, by omega⟩ : Fin (n + 2)))
    rw [hsup_eq]
    split_ifs <;> omega
  have hdrop : ∀ n (f : BaxInvSeq (n + 2)), IsBaxInvSeq (dropRight f.val) := fun _ f i j k hij hjk =>
    f.prop ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ hij hjk
  let lbl : ∀ n, BaxInvSeq (n + 1) → ℕ × ℕ := fun n e =>
    (invMax e.val + 1 - minBax n e.val, n + 1 - invMax e.val)
  let par : ∀ n, BaxInvSeq (n + 2) → BaxInvSeq (n + 1) := fun n f => ⟨dropRight f.val, hdrop n f⟩
  have huniq1 : ∀ x y : BaxInvSeq 1, x = y := fun x y => Subtype.ext (Subtype.ext (funext fun i => by
    have hx := x.val.prop i
    have hy := y.val.prop i
    have hi : i.val = 0 := by omega
    omega))
  refine ⟨lbl, par, ?_, huniq1, ?_⟩
  · let e0 : BaxInvSeq 1 := ⟨⟨fun _ => 0, fun _ => Nat.zero_le _⟩, fun i j k hij hjk => by omega⟩
    refine ⟨e0, ?_, fun y _ => huniq1 y e0⟩
    have hm0 : invMax e0.val = 0 := le_antisymm (invMax_le e0.val) (Nat.zero_le _)
    have hmb0 : minBax 0 e0.val = 0 := by have := hmb_le 0 e0.val; omega
    simp [lbl, hm0, hmb0, ruleBax]
  · intro n e
    have hle_mb := hmb_le n e.val
    have hle_max := invMax_le e.val
    obtain ⟨S, hSmem, hSmap⟩ := fiber_snoc_multiset (P := fun _ => IsBaxInvSeq)
      (fun m => match m with | 0 => fun _ => (0, 0) | k + 1 => lbl k)
      e (minBax n e.val) (by omega) (hsnoc_iff n e.val e.prop) (hdrop n)
    refine ⟨S, hSmem, ?_⟩
    have hSmap' : S.val.map (lbl (n + 1)) = _ := hSmap
    rw [hSmap']
    set m := invMax e.val
    set w := minBax n e.val
    set h := m + 1 - w
    set k := n + 1 - m
    have hh1 : 1 ≤ h := by omega
    have hlen : n + 2 - w = (h - 1) + 1 + k := by omega
    have hlist_eq : ((List.range (n + 2 - w)).attach.map fun t =>
        lbl (n + 1) ⟨snocInv e.val (w + t.val) (by have := List.mem_range.mp t.prop; omega),
          (hsnoc_iff n e.val e.prop _ _).mpr (by omega)⟩) =
        (((List.range (h - 1)).map fun t => (h - 1 - t, k + 1)) ++ [(1, k + 1)]) ++
          ((List.range k).map fun i => (h + i + 1, k - i)) := by
      refine List.ext_getElem (by simp; omega) fun idx h1 h2 => ?_
      simp only [List.length_map, List.length_attach, List.length_range] at h1
      have hidx : idx < n + 2 - w := h1
      have hmax' := invMax_snoc e.val (w + idx) (by omega)
      have hmb' := hmb_snoc n e.val (w + idx) (by omega) (by omega)
      simp only [List.getElem_map, List.getElem_attach, List.getElem_range, lbl, hmax', hmb']
      by_cases ht1 : idx < h - 1
      · have hlt : w + idx < m := by omega
        rw [if_pos hlt, max_eq_left (le_of_lt hlt)]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_map, List.getElem_range]
        ext <;> dsimp only <;> omega
      · by_cases ht2 : idx = h - 1
        · have heq : w + idx = m := by omega
          rw [if_neg (by omega), if_pos heq, max_eq_left (le_of_eq heq)]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp [show idx - (h - 1) = 0 by omega]
          omega
        · have hgt : m < w + idx := by omega
          rw [if_neg (by omega), if_neg (by omega), max_eq_right (le_of_lt hgt)]
          rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range]
          simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
          ext <;> dsimp only <;> omega
    rw [hlist_eq]
    simp only [ruleBax, Multiset.coe_eq_coe]
    refine List.Perm.append_right _ (List.Perm.append_right _ ?_)
    have hrev : ((List.range (h - 1)).map fun t => (h - 1 - t, k + 1)) =
        (((List.range (h - 1)).map fun i => (i + 1, k + 1)).reverse) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.length_map, List.length_range] at hi1
      simp only [List.getElem_map, List.getElem_reverse, List.length_map, List.length_range, List.getElem_range]
      refine Prod.ext ?_ ?_ <;> omega
    rw [hrev]
    exact List.reverse_perm _

/-- Proposition 12 (`prop:finalinvseq`): `SemiBaxInvSeq` grows according to `Ω_semi`. -/
private lemma semiBax_grows_ruleSemi : GrowsByRule SemiBaxInvSeq ruleSemi := by
  classical
  -- Characterization: `e ∈ I(≥, >, -)` iff whenever `i < j` and `e i > e j`, `e i` is LTR max!
  have hsemi_iff : ∀ n (e : InvSeq n), IsSemiBaxInvSeq e ↔
      ∀ i j : Fin n, i < j → e.val i > e.val j → isLTRMax e i := by
    intro n e; constructor
    · intro hs i j hij hgt a ha
      by_contra hle; exact hs a i j ha hij ⟨Nat.le_of_not_lt hle, hgt⟩
    · intro h i j k hij hjk ⟨h1, h2⟩
      exact not_lt_of_ge h1 (h j k hjk h2 i hij)
  -- `maxNonLTR e`: max of `e j` over non-LTR-max `j` (or `0` if none).
  let maxNonLTR : ∀ n, InvSeq (n + 1) → ℕ := fun n e =>
    ((Finset.univ : Finset (Fin (n + 1))).filter fun j => ¬ isLTRMax e j).sup e.val
  have hmn_le : ∀ n (e : InvSeq (n + 1)), maxNonLTR n e ≤ invMax e := fun _ e =>
    Finset.sup_le fun j _ => le_invMax e j
  have hsnoc_iff : ∀ n (e : InvSeq (n + 1)), IsSemiBaxInvSeq e →
      ∀ (p : ℕ) (hp : p ≤ n + 1), IsSemiBaxInvSeq (snocInv e p hp) ↔ maxNonLTR n e ≤ p := by
    intro n e hs p hp
    rw [hsemi_iff]
    constructor
    · intro hs'
      refine Finset.sup_le fun j hj => ?_
      have hnj := (Finset.mem_filter.mp hj).2
      by_contra hlt
      have hgt : (snocInv e p hp).val ⟨j.val, by omega⟩ > (snocInv e p hp).val ⟨n + 1, by omega⟩ := by
        simp only [snocInv, dif_pos j.isLt, dif_neg (show ¬ (n + 1 < n + 1) by omega), Fin.eta]; omega
      have hltr := hs' ⟨j.val, by omega⟩ ⟨n + 1, by omega⟩ (by simp only [Fin.lt_def]; omega) hgt
      apply hnj; intro a ha
      have h1 := hltr ⟨a.val, by omega⟩ ha
      simp only [snocInv, dif_pos a.isLt, dif_pos j.isLt, Fin.eta] at h1; exact h1
    · intro hge i j hij hgt
      have hin : i.val < n + 1 := by simp only [Fin.lt_def] at hij; omega
      by_cases hjn : j.val < n + 1
      · have hgt_e : e.val ⟨i.val, hin⟩ > e.val ⟨j.val, hjn⟩ := by
          simp only [snocInv, dif_pos hin, dif_pos hjn] at hgt; exact hgt
        have hltr := (hsemi_iff _ e).mp hs ⟨i.val, hin⟩ ⟨j.val, hjn⟩ hij hgt_e
        intro a ha
        have han : a.val < n + 1 := by simp only [Fin.lt_def] at ha; omega
        simp only [snocInv, dif_pos han, dif_pos hin]
        exact hltr ⟨a.val, han⟩ ha
      · intro a ha
        have han : a.val < n + 1 := by simp only [Fin.lt_def] at ha; omega
        by_contra hle
        have hni : ¬ isLTRMax e ⟨i.val, hin⟩ := fun h => by
          have := h ⟨a.val, han⟩ ha
          simp only [snocInv, dif_pos han, dif_pos hin] at hle; omega
        have hle_m : e.val ⟨i.val, hin⟩ ≤ maxNonLTR n e :=
          Finset.le_sup (f := e.val) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni⟩)
        simp only [snocInv, dif_pos hin, dif_neg hjn] at hgt
        omega
  have hmn_snoc : ∀ n (e : InvSeq (n + 1)), ∀ (p : ℕ) (hp : p ≤ n + 1), maxNonLTR n e ≤ p →
      maxNonLTR (n + 1) (snocInv e p hp) = if p ≤ invMax e then p else maxNonLTR n e := by
    intro n e p hp hge
    have hsnoc_ltr : ∀ i : Fin (n + 2),
        isLTRMax (snocInv e p hp) i ↔
          if h : i.val < n + 1 then isLTRMax e ⟨i.val, h⟩ else invMax e < p := fun i => by
      split_ifs with hi
      · constructor
        · intro h j hj
          have h1 := h ⟨j.val, by omega⟩ hj
          simp only [snocInv, dif_pos hi, dif_pos j.isLt, Fin.eta] at h1; exact h1
        · intro h j hj
          have hjn : j.val < n + 1 := by simp only [Fin.lt_def] at hj; omega
          simp only [snocInv, dif_pos hi, dif_pos hjn]
          exact h ⟨j.val, hjn⟩ hj
      · constructor
        · intro h; obtain ⟨j, hj⟩ := exists_eq_invMax e
          have h1 := h ⟨j.val, by omega⟩ (by simp only [Fin.lt_def]; omega)
          simp only [snocInv, dif_neg hi, dif_pos j.isLt, Fin.eta, hj] at h1; exact h1
        · intro h j hj
          have hjn : j.val < n + 1 := by simp only [Fin.lt_def] at hj; omega
          simp only [snocInv, dif_neg hi, dif_pos hjn]
          exact lt_of_le_of_lt (le_invMax e ⟨j.val, hjn⟩) h
    split_ifs with hle_max
    · apply le_antisymm
      · refine Finset.sup_le fun j hj => ?_
        have hnj := (Finset.mem_filter.mp hj).2
        rw [hsnoc_ltr] at hnj
        by_cases hjn : j.val < n + 1
        · simp only [hjn, ↓reduceDIte] at hnj
          have hmem_e : (⟨j.val, hjn⟩ : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => ¬ isLTRMax e i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnj⟩
          have := Finset.le_sup (f := e.val) hmem_e
          simp only [snocInv, dif_pos hjn]; exact le_trans this hge
        · simp only [snocInv, dif_neg hjn]; exact le_rfl
      · have hnp : ¬ isLTRMax (snocInv e p hp) ⟨n + 1, by omega⟩ := by rw [hsnoc_ltr]; simp; omega
        have hmem_s : (⟨n + 1, by omega⟩ : Fin (n + 2)) ∈ (Finset.univ : Finset (Fin (n + 2))).filter (fun i => ¬ isLTRMax (snocInv e p hp) i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnp⟩
        have h1 := Finset.le_sup (f := (snocInv e p hp).val) hmem_s
        simp only [snocInv, dif_neg (show ¬ (n + 1 < n + 1) by omega)] at h1; exact h1
    · apply le_antisymm
      · refine Finset.sup_le fun j hj => ?_
        have hnj := (Finset.mem_filter.mp hj).2
        rw [hsnoc_ltr] at hnj
        by_cases hjn : j.val < n + 1
        · simp only [hjn, ↓reduceDIte] at hnj
          simp only [snocInv, dif_pos hjn]
          have hmem_e : (⟨j.val, hjn⟩ : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => ¬ isLTRMax e i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnj⟩
          exact Finset.le_sup (f := e.val) hmem_e
        · simp only [hjn, ↓reduceDIte] at hnj; omega
      · refine Finset.sup_le fun j hj => ?_
        have hnj := (Finset.mem_filter.mp hj).2
        have hnj' : ¬ isLTRMax (snocInv e p hp) ⟨j.val, by omega⟩ := by
          rw [hsnoc_ltr]; simpa [j.isLt] using hnj
        have hmem_s : (⟨j.val, by omega⟩ : Fin (n + 2)) ∈ (Finset.univ : Finset (Fin (n + 2))).filter (fun i => ¬ isLTRMax (snocInv e p hp) i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnj'⟩
        have h1 := Finset.le_sup (f := (snocInv e p hp).val) hmem_s
        simp only [snocInv, dif_pos j.isLt, Fin.eta] at h1; exact h1
  have hdrop : ∀ n (f : SemiBaxInvSeq (n + 2)), IsSemiBaxInvSeq (dropRight f.val) := fun _ f i j k hij hjk =>
    f.prop ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ hij hjk
  let lbl : ∀ n, SemiBaxInvSeq (n + 1) → ℕ × ℕ := fun n e =>
    (invMax e.val + 1 - maxNonLTR n e.val, n + 1 - invMax e.val)
  let par : ∀ n, SemiBaxInvSeq (n + 2) → SemiBaxInvSeq (n + 1) := fun n f => ⟨dropRight f.val, hdrop n f⟩
  have huniq1 : ∀ x y : SemiBaxInvSeq 1, x = y := fun x y => Subtype.ext (Subtype.ext (funext fun i => by
    have hx := x.val.prop i
    have hy := y.val.prop i
    have hi : i.val = 0 := by omega
    omega))
  refine ⟨lbl, par, ?_, huniq1, ?_⟩
  · let e0 : SemiBaxInvSeq 1 := ⟨⟨fun _ => 0, fun _ => Nat.zero_le _⟩, fun i j k hij hjk => by omega⟩
    refine ⟨e0, ?_, fun y _ => huniq1 y e0⟩
    have hm0 : invMax e0.val = 0 := le_antisymm (invMax_le e0.val) (Nat.zero_le _)
    have hmn0 : maxNonLTR 0 e0.val = 0 := by have := hmn_le 0 e0.val; omega
    simp [lbl, hm0, hmn0, ruleSemi]
  · intro n e
    have hle_mn := hmn_le n e.val
    have hle_max := invMax_le e.val
    obtain ⟨S, hSmem, hSmap⟩ := fiber_snoc_multiset (P := fun _ => IsSemiBaxInvSeq)
      (fun m => match m with | 0 => fun _ => (0, 0) | k + 1 => lbl k)
      e (maxNonLTR n e.val) (by omega) (hsnoc_iff n e.val e.prop) (hdrop n)
    refine ⟨S, hSmem, ?_⟩
    have hSmap' : S.val.map (lbl (n + 1)) = _ := hSmap
    rw [hSmap']
    set m := invMax e.val
    set w := maxNonLTR n e.val
    set h := m + 1 - w
    set k := n + 1 - m
    have hlen : n + 2 - w = h + k := by omega
    have hlist_eq : ((List.range (n + 2 - w)).attach.map fun t =>
        lbl (n + 1) ⟨snocInv e.val (w + t.val) (by have := List.mem_range.mp t.prop; omega),
          (hsnoc_iff n e.val e.prop _ _).mpr (by omega)⟩) =
        ((List.range h).map fun t => (h - t, k + 1)) ++
          ((List.range k).map fun i => (h + i + 1, k - i)) := by
      refine List.ext_getElem (by simp; omega) fun idx h1 h2 => ?_
      simp only [List.length_map, List.length_attach, List.length_range] at h1
      have hidx : idx < n + 2 - w := h1
      have hmax' := invMax_snoc e.val (w + idx) (by omega)
      have hmn' := hmn_snoc n e.val (w + idx) (by omega) (by omega)
      simp only [List.getElem_map, List.getElem_attach, List.getElem_range, lbl, hmax', hmn']
      by_cases ht : idx < h
      · have hle : w + idx ≤ m := by omega
        rw [if_pos hle, max_eq_left hle, List.getElem_append_left (by simp; omega),
            List.getElem_map, List.getElem_range]
        ext <;> dsimp only <;> omega
      · have hgt : m < w + idx := by omega
        rw [if_neg (by omega), max_eq_right (le_of_lt hgt), List.getElem_append_right (by simp; omega),
            List.getElem_map, List.getElem_range]
        simp only [List.length_map, List.length_range]
        ext <;> dsimp only <;> omega
    rw [hlist_eq]
    simp only [ruleSemi, Multiset.coe_eq_coe]
    refine List.Perm.append_right _ ?_
    have hrev : ((List.range h).map fun t => (h - t, k + 1)) =
        (((List.range h).map fun i => (i + 1, k + 1)).reverse) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.length_map, List.length_range] at hi1
      simp only [List.getElem_map, List.getElem_reverse, List.length_map, List.length_range, List.getElem_range]
      refine Prod.ext ?_ ?_ <;> omega
    rw [hrev]
    exact List.reverse_perm _

/-! ### Part 3: Lehmer Code, `CatInvSeq ≃ AV_CatPerm`, `PCatInvSeq`, and `AV_1234` -/

/-- Left inversion table (Lehmer code): `lehmerTable π i = |{j > i : π j < π i}|`. -/
private def lehmerTable {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ π j < π i).card

private lemma lehmerTable_le {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    lehmerTable π i ≤ n - 1 - i.val := by
  unfold lehmerTable
  have hsub : ((Finset.univ : Finset (Fin n)).filter fun j => i < j ∧ π j < π i) ⊆
      ((Finset.univ : Finset (Fin n)).filter fun j => i < j) := fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
  have hcard : ((Finset.univ : Finset (Fin n)).filter fun j => i < j).card = n - 1 - i.val := by
    have heq : (((Finset.univ : Finset (Fin n)).filter fun j => i < j).image Fin.val) =
        Finset.Ico (i.val + 1) n := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨j, hij, rfl⟩; exact ⟨hij, j.isLt⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨m, h2⟩, h1, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Nat.card_Ico]; omega
  exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)

private lemma lehmerTable_lt_of_gt {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) (hgt : π j < π i) : lehmerTable π j < lehmerTable π i := by
  unfold lehmerTable
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun l hl => ?_, fun heq => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    exact ⟨lt_trans hij hl.1, lt_trans hl.2 hgt⟩
  · have hj : j ∈ (Finset.univ : Finset (Fin n)).filter (fun l => i < l ∧ π l < π i) := by
      simp [hij, hgt]
    rw [← heq] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact lt_irrefl j hj.1

private lemma lt_of_lehmerTable_le {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) (hle : lehmerTable π i ≤ lehmerTable π j) : π i < π j := by
  rcases lt_trichotomy (π i) (π j) with hlt | heq | hgt
  · exact hlt
  · exact absurd (π.injective heq) (ne_of_lt hij)
  · exact absurd (lehmerTable_lt_of_gt π hij hgt) (not_lt.mpr hle)

private lemma exists_between_of_inv_and_le {n : ℕ} (π : Equiv.Perm (Fin n)) {i j k : Fin n}
    (hij : i < j) (hjk : j ≤ k) (hji : π j < π i) (_hik : π i < π k)
    (hle : lehmerTable π i ≤ lehmerTable π k) :
    ∃ s : Fin n, k < s ∧ π i < π s ∧ π s < π k := by
  by_contra hno
  push Not at hno
  have hlt : lehmerTable π k < lehmerTable π i := by
    unfold lehmerTable
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun s hs => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      have his : i < s := lt_trans (lt_of_lt_of_le hij hjk) hs.1
      refine ⟨his, ?_⟩
      rcases lt_trichotomy (π s) (π i) with h1 | h2 | h3
      · exact h1
      · exact absurd (π.injective h2) (ne_of_gt his)
      · exact absurd hs.2 (not_lt.mpr (hno s hs.1 h3))
    · have hj : j ∈ (Finset.univ : Finset (Fin n)).filter (fun s => i < s ∧ π s < π i) := by
        simp [hij, hji]
      rw [← heq] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact not_lt.mpr hjk hj.1
  omega

private lemma exists_between_of_lehmerTable_lt {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) (_hij_lt : π i < π j) (hlt : lehmerTable π i < lehmerTable π j) :
    ∃ l : Fin n, j < l ∧ π i < π l ∧ π l < π j := by
  by_contra hno
  push Not at hno
  have hle : lehmerTable π j ≤ lehmerTable π i := by
    unfold lehmerTable
    apply Finset.card_le_card
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    have hil : i < l := lt_trans hij hl.1
    refine ⟨hil, ?_⟩
    rcases lt_trichotomy (π l) (π i) with h1 | h2 | h3
    · exact h1
    · exact absurd (π.injective h2) (ne_of_gt hil)
    · exact absurd hl.2 (not_lt.mpr (hno l hl.1 h3))
  omega

private lemma lehmerTable_injective {n : ℕ} : Function.Injective (@lehmerTable n) := by
  intro π₁ π₂ heq
  have hfun : ∀ m (hm : m < n), π₁ ⟨m, hm⟩ = π₂ ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      let i : Fin n := ⟨m, hm⟩
      let S : Finset (Fin n) := Finset.univ.filter fun v => ∀ j : Fin n, j < i → π₁ j ≠ v
      have hS_eq : ∀ π : Equiv.Perm (Fin n),
          (∀ j : Fin n, j < i → π j = π₁ j) →
          lehmerTable π i = (S.filter fun v => v < π i).card := by
        intro π hagree
        unfold lehmerTable
        refine Finset.card_bij (fun j _ => π j) ?_ (fun _ _ _ _ h => π.injective h) ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_filter, S, Finset.mem_univ, true_and]
          refine ⟨fun a ha hEq => ?_, hj.2⟩
          rw [← hagree a ha] at hEq
          exact ne_of_lt (lt_trans ha hj.1) (π.injective hEq)
        · intro v hv
          simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at hv
          refine ⟨π.symm v, ?_, π.apply_symm_apply v⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, π.apply_symm_apply]
          refine ⟨?_, hv.2⟩
          rcases lt_trichotomy i (π.symm v) with h1 | h2 | h3
          · exact h1
          · have hvi : π i = v := by rw [h2, π.apply_symm_apply]
            rw [hvi] at hv; exact absurd hv.2 (lt_irrefl _)
          · exact absurd (by rw [← hagree _ h3, π.apply_symm_apply]) (hv.1 _ h3)
      have hagree1 : ∀ j : Fin n, j < i → π₁ j = π₁ j := fun _ _ => rfl
      have hagree2 : ∀ j : Fin n, j < i → π₂ j = π₁ j := fun j hj => (ih j.val hj j.isLt).symm
      have hcard : (S.filter fun v => v < π₁ i).card = (S.filter fun v => v < π₂ i).card := by
        rw [← hS_eq π₁ hagree1, ← hS_eq π₂ hagree2]
        exact congrFun heq i
      have hmem1 : π₁ i ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j hj hEq; exact ne_of_lt hj (π₁.injective hEq)
      have hmem2 : π₂ i ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j hj hEq
        rw [← hagree2 j hj] at hEq; exact ne_of_lt hj (π₂.injective hEq)
      rcases lt_trichotomy (π₁ i) (π₂ i) with hlt | hEq | hgt
      · exfalso
        have hlt_c : (S.filter fun v => v < π₁ i).card < (S.filter fun v => v < π₂ i).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun v hv => by simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, lt_trans hv.2 hlt⟩,
            fun h => ?_⟩
          have : π₁ i ∈ S.filter (fun v => v < π₂ i) := Finset.mem_filter.mpr ⟨hmem1, hlt⟩
          rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2
        omega
      · exact hEq
      · exfalso
        have hlt_c : (S.filter fun v => v < π₂ i).card < (S.filter fun v => v < π₁ i).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun v hv => by simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, lt_trans hv.2 hgt⟩,
            fun h => ?_⟩
          have : π₂ i ∈ S.filter (fun v => v < π₁ i) := Finset.mem_filter.mpr ⟨hmem2, hgt⟩
          rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2
        omega
  apply Equiv.ext; intro x
  exact hfun x.val x.isLt

/-- Reversed left inversion table `R ∘ T : Perm (Fin n) → InvSeq n`. -/
private def revLehmer {n : ℕ} (π : Equiv.Perm (Fin n)) : InvSeq n :=
  ⟨fun k => lehmerTable π ⟨n - 1 - k.val, by omega⟩,
   fun k => by
     have h := lehmerTable_le π ⟨n - 1 - k.val, by omega⟩
     dsimp only at h ⊢; omega⟩

private noncomputable def revLehmerEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ InvSeq n := by
  have hinj : Function.Injective (@revLehmer n) := by
    intro π₁ π₂ h
    apply lehmerTable_injective
    funext i
    have hval := congrFun (congrArg Subtype.val h) ⟨n - 1 - i.val, by omega⟩
    dsimp only [revLehmer] at hval
    have hidx : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
    simpa [hidx] using hval
  have hInvEquiv : InvSeq n ≃ (∀ i : Fin n, Fin (i.val + 1)) :=
    { toFun := fun e i => ⟨e.val i, Nat.lt_succ_of_le (e.prop i)⟩
      invFun := fun f => ⟨fun i => (f i).val, fun i => Nat.le_of_lt_succ (f i).isLt⟩
      left_inv := fun e => Subtype.ext (funext fun _ => rfl)
      right_inv := fun f => funext fun _ => Fin.ext rfl }
  haveI : Fintype (InvSeq n) := Fintype.ofEquiv _ hInvEquiv.symm
  have hfact : ∀ m : ℕ, m.factorial = ∏ i : Fin m, (i.val + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Fin.prod_univ_castSucc, Nat.factorial_succ, ih]; simp [Nat.mul_comm]
  have hcard : Fintype.card (Equiv.Perm (Fin n)) = Fintype.card (InvSeq n) := by
    rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_congr hInvEquiv, Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact hfact n
  exact Equiv.ofBijective revLehmer ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)

/-! ### Section 2.3: Bijection `CatInvSeq n ≃ AV_CatPerm n` -/

private theorem isCatInvSeq_revLehmer_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsCatInvSeq (revLehmer π) ↔ Avoids1_23 π ∧ Avoids2_14_3 π := by
  have hcat_iff : IsCatInvSeq (revLehmer π) ↔
      ∀ i j k : Fin n, i < j → j < k → ¬ (lehmerTable π i ≤ lehmerTable π k ∧ lehmerTable π j ≤ lehmerTable π k) := by
    constructor
    · intro h i j k hij hjk ⟨h1, h2⟩
      have ha : (⟨n - 1 - k.val, by omega⟩ : Fin n) < ⟨n - 1 - j.val, by omega⟩ := by
        simp only [Fin.lt_def]; omega
      have hb : (⟨n - 1 - j.val, by omega⟩ : Fin n) < ⟨n - 1 - i.val, by omega⟩ := by
        simp only [Fin.lt_def]; omega
      refine h _ _ _ ha hb ⟨?_, ?_⟩
      · simp only [revLehmer]
        have hi : (⟨n - 1 - (n - 1 - j.val), by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
        have hk : (⟨n - 1 - (n - 1 - k.val), by omega⟩ : Fin n) = k := Fin.ext (by dsimp only; omega)
        rw [hi, hk]; exact h2
      · simp only [revLehmer]
        have hi : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
        have hk : (⟨n - 1 - (n - 1 - k.val), by omega⟩ : Fin n) = k := Fin.ext (by dsimp only; omega)
        rw [hi, hk]; exact h1
    · intro h a b c hab hbc ⟨h1, h2⟩
      exact h ⟨n - 1 - c.val, by omega⟩ ⟨n - 1 - b.val, by omega⟩ ⟨n - 1 - a.val, by omega⟩
        (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega) ⟨h2, h1⟩
  rw [hcat_iff]
  constructor
  · intro hcat
    constructor
    · intro i j hj hij ⟨h1, h2⟩
      let S := (Finset.univ : Finset (Fin n)).filter fun a => a < j ∧ π a < π j
      have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, h1⟩⟩
      let i' := S.max' hSne
      have hi'm := Finset.mem_filter.mp (Finset.max'_mem S hSne)
      have hi'max : ∀ a : Fin n, a < j → π a < π j → a ≤ i' := fun a ha hpa =>
        Finset.le_max' S a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hpa⟩)
      have htj : lehmerTable π j ≤ lehmerTable π ⟨j.val + 1, hj⟩ := by
        unfold lehmerTable; apply Finset.card_le_card; intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        refine ⟨?_, lt_trans hs.2 h2⟩
        have hne : s ≠ ⟨j.val + 1, hj⟩ := fun heq => by
          rw [heq] at hs; exact not_lt.mpr (le_of_lt h2) hs.2
        have h1s : j.val < s.val := hs.1
        have h2s : s.val ≠ j.val + 1 := fun h => hne (Fin.ext h)
        show j.val + 1 < s.val; omega
      have hti' : lehmerTable π i' ≤ lehmerTable π ⟨j.val + 1, hj⟩ := by
        unfold lehmerTable; apply Finset.card_le_card; intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        refine ⟨?_, lt_trans hs.2 (lt_trans hi'm.2.2 h2)⟩
        have hnotlt : ¬ (s < j) := fun hsj => by
          have := hi'max s hsj (lt_trans hs.2 hi'm.2.2)
          exact not_le.mpr hs.1 this
        have hnej : s ≠ j := fun heq => by rw [heq] at hs; exact not_lt.mpr (le_of_lt hi'm.2.2) hs.2
        have hnej1 : s ≠ ⟨j.val + 1, hj⟩ := fun heq => by
          rw [heq] at hs; exact not_lt.mpr (le_of_lt (lt_trans hi'm.2.2 h2)) hs.2
        have : j.val < s.val := by
          have : ¬ (s.val < j.val) := hnotlt
          have : s.val ≠ j.val := fun h => hnej (Fin.ext h)
          omega
        have : s.val ≠ j.val + 1 := fun h => hnej1 (Fin.ext h)
        show j.val + 1 < s.val; omega
      exact hcat i' j ⟨j.val + 1, hj⟩ hi'm.2.1 (by show j.val < j.val + 1; omega) ⟨hti', htj⟩
    · intro i j k hj hij hjk ⟨h1, h2, h3⟩
      -- If π contains 1-23, contradiction already proved; otherwise use 2-14-3
      by_cases h123 : Avoids1_23 π
      · let S := (Finset.univ : Finset (Fin n)).filter fun a => a < j ∧ π j < π a ∧ π a < π k
        have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, h1, h2⟩⟩
        let i' := S.max' hSne
        have hi'm := Finset.mem_filter.mp (Finset.max'_mem S hSne)
        have hi'max : ∀ a : Fin n, a < j → π j < π a → π a < π k → a ≤ i' := fun a ha h1' h2' =>
          Finset.le_max' S a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, h1', h2'⟩)
        have htj : lehmerTable π j ≤ lehmerTable π ⟨j.val + 1, hj⟩ := by
          unfold lehmerTable; apply Finset.card_le_card; intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          have hjj1 : π j < π ⟨j.val + 1, hj⟩ := lt_trans hi'm.2.2.1 (lt_trans hi'm.2.2.2 h3)
          refine ⟨?_, lt_trans hs.2 hjj1⟩
          have hne : s ≠ ⟨j.val + 1, hj⟩ := fun heq => by rw [heq] at hs; exact not_lt.mpr (le_of_lt hjj1) hs.2
          have h1s : j.val < s.val := hs.1
          have h2s : s.val ≠ j.val + 1 := fun h => hne (Fin.ext h)
          show j.val + 1 < s.val; omega
        have hti' : lehmerTable π i' ≤ lehmerTable π ⟨j.val + 1, hj⟩ := by
          unfold lehmerTable
          set A := (Finset.univ : Finset (Fin n)).filter fun s => i' < s ∧ π s < π i'
          set B := (Finset.univ : Finset (Fin n)).filter fun s => (⟨j.val + 1, hj⟩ : Fin n) < s ∧ π s < π ⟨j.val + 1, hj⟩
          have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'm.2.1, hi'm.2.2.1⟩
          have hkB : k ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, h3⟩
          have hsub : A.erase j ⊆ B.erase k := by
            intro s hs
            have hnej := (Finset.mem_erase.mp hs).1
            have hsA := Finset.mem_filter.mp (Finset.mem_erase.mp hs).2
            have hnek : s ≠ k := fun heq => by rw [heq] at hsA; exact not_lt.mpr (le_of_lt hi'm.2.2.2) hsA.2.2
            refine Finset.mem_erase.mpr ⟨hnek, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
              lt_trans hsA.2.2 (lt_trans hi'm.2.2.2 h3)⟩⟩
            have hnotlt : ¬ (s < j) := fun hsj => by
              rcases lt_trichotomy (π s) (π j) with hlt | hEq | hgt
              · exact h123 s j hj hsj ⟨hlt, lt_trans hi'm.2.2.1 (lt_trans hi'm.2.2.2 h3)⟩
              · exact hnej (π.injective hEq)
              · exact not_le.mpr hsA.2.1 (hi'max s hsj hgt (lt_trans hsA.2.2 hi'm.2.2.2))
            have hnej1 : s ≠ ⟨j.val + 1, hj⟩ := fun heq => by
              rw [heq] at hsA; exact not_lt.mpr (le_of_lt (lt_trans hi'm.2.2.2 h3)) hsA.2.2
            have h1s : ¬ (s.val < j.val) := hnotlt
            have h2s : s.val ≠ j.val := fun h => hnej (Fin.ext h)
            have h3s : s.val ≠ j.val + 1 := fun h => hnej1 (Fin.ext h)
            show j.val + 1 < s.val; omega
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hjA, Finset.card_erase_of_mem hkB] at hle
          have hposB : 1 ≤ B.card := Finset.card_pos.mpr ⟨k, hkB⟩
          omega
        exact hcat i' j ⟨j.val + 1, hj⟩ hi'm.2.1 (by show j.val < j.val + 1; omega) ⟨hti', htj⟩
      · -- Already know hcat → Avoids1_23 π; repeat inline or contradict
        exfalso; apply h123
        intro a b hb hab ⟨h1', h2'⟩
        let S := (Finset.univ : Finset (Fin n)).filter fun x => x < b ∧ π x < π b
        have hSne : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, h1'⟩⟩
        let a' := S.max' hSne
        have ha'm := Finset.mem_filter.mp (Finset.max'_mem S hSne)
        have ha'max : ∀ x : Fin n, x < b → π x < π b → x ≤ a' := fun x hx hpx =>
          Finset.le_max' S x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hpx⟩)
        have htb : lehmerTable π b ≤ lehmerTable π ⟨b.val + 1, hb⟩ := by
          unfold lehmerTable; apply Finset.card_le_card; intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          refine ⟨?_, lt_trans hs.2 h2'⟩
          have hne : s ≠ ⟨b.val + 1, hb⟩ := fun heq => by rw [heq] at hs; exact not_lt.mpr (le_of_lt h2') hs.2
          have h1s : b.val < s.val := hs.1
          have h2s : s.val ≠ b.val + 1 := fun h => hne (Fin.ext h)
          show b.val + 1 < s.val; omega
        have hta' : lehmerTable π a' ≤ lehmerTable π ⟨b.val + 1, hb⟩ := by
          unfold lehmerTable; apply Finset.card_le_card; intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          refine ⟨?_, lt_trans hs.2 (lt_trans ha'm.2.2 h2')⟩
          have hnotlt : ¬ (s < b) := fun hsb => not_le.mpr hs.1 (ha'max s hsb (lt_trans hs.2 ha'm.2.2))
          have hneb : s ≠ b := fun heq => by rw [heq] at hs; exact not_lt.mpr (le_of_lt ha'm.2.2) hs.2
          have hneb1 : s ≠ ⟨b.val + 1, hb⟩ := fun heq => by
            rw [heq] at hs; exact not_lt.mpr (le_of_lt (lt_trans ha'm.2.2 h2')) hs.2
          have : ¬ (s.val < b.val) := hnotlt
          have : s.val ≠ b.val := fun h => hneb (Fin.ext h)
          have : s.val ≠ b.val + 1 := fun h => hneb1 (Fin.ext h)
          show b.val + 1 < s.val; omega
        exact hcat a' b ⟨b.val + 1, hb⟩ ha'm.2.1 (by show b.val < b.val + 1; omega) ⟨hta', htb⟩
  · intro ⟨h123, h2143⟩ i j k hij hjk ⟨hik, hjkt⟩
    -- Minimize k while fixing i and j
    let K := (Finset.univ : Finset (Fin n)).filter fun k' => j < k' ∧ lehmerTable π i ≤ lehmerTable π k' ∧ lehmerTable π j ≤ lehmerTable π k'
    have hKne : K.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, hik, hjkt⟩⟩
    let k0 := K.min' hKne
    have hk0m := Finset.mem_filter.mp (Finset.min'_mem K hKne)
    have hk0min : ∀ k' : Fin n, j < k' → lehmerTable π i ≤ lehmerTable π k' → lehmerTable π j ≤ lehmerTable π k' → k0 ≤ k' :=
      fun k' h1 h2 h3 => Finset.min'_le K k' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩)
    have hpi_k0 : π i < π k0 := lt_of_lehmerTable_le π (lt_trans hij hk0m.2.1) hk0m.2.2.1
    have hpj_k0 : π j < π k0 := lt_of_lehmerTable_le π hk0m.2.1 hk0m.2.2.2
    by_cases hstep : j.val + 1 = k0.val
    · have hj1 : j.val + 1 < n := by omega
      have hk0_eq : k0 = ⟨j.val + 1, hj1⟩ := Fin.ext hstep.symm
      rcases lt_trichotomy (π i) (π j) with hlt | hEq | hgt
      · rw [hk0_eq] at hpj_k0; exact h123 i j hj1 hij ⟨hlt, hpj_k0⟩
      · exact absurd (π.injective hEq) (ne_of_lt hij)
      · obtain ⟨s, hks, his, hsk⟩ := exists_between_of_inv_and_le π hij (le_of_lt hk0m.2.1) hgt
          hpi_k0 hk0m.2.2.1
        change k0 < s at hks; change π s < π k0 at hsk
        rw [hk0_eq] at hks hsk
        exact h2143 i j s hj1 hij hks ⟨hgt, his, hsk⟩
    · have hjk' : j.val + 1 < k0.val := by have : j.val < k0.val := hk0m.2.1; omega
      let k' : Fin n := ⟨k0.val - 1, by omega⟩
      have hk'lt : j < k' := by show j.val < k0.val - 1; omega
      have hk'1 : k'.val + 1 < n := by show k0.val - 1 + 1 < n; omega
      have hk0_eq : k0 = ⟨k'.val + 1, hk'1⟩ := Fin.ext (by show k0.val = k0.val - 1 + 1; omega)
      have hnotboth : ¬ (lehmerTable π i ≤ lehmerTable π k' ∧ lehmerTable π j ≤ lehmerTable π k') := by
        intro ⟨h1, h2⟩
        have hle := hk0min k' hk'lt h1 h2
        have : k0.val ≤ k0.val - 1 := hle
        omega
      by_cases htk'j : lehmerTable π k' < lehmerTable π j
      · have htk'k0 : lehmerTable π k' ≤ lehmerTable π k0 := le_trans (le_of_lt htk'j) hk0m.2.2.2
        have hpk'k0 : π k' < π k0 := lt_of_lehmerTable_le π (by show k0.val - 1 < k0.val; omega) htk'k0
        rcases lt_trichotomy (π j) (π k') with hlt | hEq | hgt
        · rw [hk0_eq] at hpk'k0
          exact h123 j k' hk'1 hk'lt ⟨hlt, hpk'k0⟩
        · exact absurd (π.injective hEq) (ne_of_lt hk'lt)
        · obtain ⟨s, hks, hjs, hsk⟩ := exists_between_of_inv_and_le π hk'lt
            (le_of_lt (show k' < k0 by show k0.val - 1 < k0.val; omega)) hgt hpj_k0 hk0m.2.2.2
          rw [hk0_eq] at hks hsk
          exact h2143 j k' s hk'1 hk'lt hks ⟨hgt, hjs, hsk⟩
      · have hjk'_le : lehmerTable π j ≤ lehmerTable π k' := not_lt.mp htk'j
        have htk'i : lehmerTable π k' < lehmerTable π i := by omega
        have htk'k0 : lehmerTable π k' ≤ lehmerTable π k0 := le_trans (le_of_lt htk'i) hk0m.2.2.1
        have hpjk' : π j < π k' := lt_of_lehmerTable_le π hk'lt hjk'_le
        have hpk'k0 : π k' < π k0 := lt_of_lehmerTable_le π (by show k0.val - 1 < k0.val; omega) htk'k0
        rw [hk0_eq] at hpk'k0
        exact h123 j k' hk'1 hk'lt ⟨hpjk', hpk'k0⟩

private theorem catInvSeq_equiv_avCatPerm : ∀ n, Nonempty (CatInvSeq n ≃ AV_CatPerm n) := fun n =>
  ⟨((revLehmerEquiv n).subtypeEquiv fun π => (isCatInvSeq_revLehmer_iff π).symm).symm⟩

/-! ### Section 6: Powered Catalan Inversion Sequences `I(=, >, >)` -/

private def zeroCount {n : ℕ} (e : InvSeq n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun i => e.val i = 0).card

private lemma zeroCount_pos {n : ℕ} (e : InvSeq (n + 1)) : 1 ≤ zeroCount e := by
  unfold zeroCount
  refine Finset.card_pos.mpr ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have h := e.prop ⟨0, Nat.zero_lt_succ n⟩; dsimp only at h; omega

private lemma zeroCount_le {n : ℕ} (e : InvSeq n) : zeroCount e ≤ n := by
  unfold zeroCount
  calc ((Finset.univ : Finset (Fin n)).filter _).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Finset.card_fin n

private def parPCatInv {n : ℕ} (f : InvSeq (n + 2)) : InvSeq (n + 1) :=
  ⟨fun i => if f.val ⟨i.val + 1, by omega⟩ ≤ 1 then 0 else f.val ⟨i.val + 1, by omega⟩ - 1,
   fun i => by
     have hf := f.prop ⟨i.val + 1, by omega⟩; dsimp only at hf ⊢
     split_ifs <;> omega⟩

private lemma parPCatInv_isPCat {n : ℕ} {f : InvSeq (n + 2)} (hf : IsPCatInvSeq f) :
    IsPCatInvSeq (parPCatInv f) := by
  intro i j k hij hjk ⟨heq, hgt⟩
  simp only [parPCatInv] at heq hgt
  split_ifs at heq hgt with hi hj hk
  all_goals try omega
  all_goals
    exact hf ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩
      (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega) ⟨by omega, by omega⟩

private lemma pCatInvSeq_grows_zeroCount :
    let lbl : ∀ n, PCatInvSeq (n + 1) → ℕ := fun _ e => zeroCount e.val
    let par : ∀ n, PCatInvSeq (n + 2) → PCatInvSeq (n + 1) := fun _ f => ⟨parPCatInv f.val, parPCatInv_isPCat f.prop⟩
    (∃! x : PCatInvSeq 1, lbl 0 x = rulePCat.root) ∧
    (∀ x y : PCatInvSeq 1, x = y) ∧
    (∀ (n : ℕ) (x : PCatInvSeq (n + 1)),
      ∃ (S : Finset (PCatInvSeq (n + 2))),
        (∀ y : PCatInvSeq (n + 2), y ∈ S ↔ par n y = x) ∧
        S.val.map (lbl (n + 1)) = rulePCat.prod (lbl n x)) := by
  classical
  let lbl : ∀ n, PCatInvSeq (n + 1) → ℕ := fun _ e => zeroCount e.val
  let par : ∀ n, PCatInvSeq (n + 2) → PCatInvSeq (n + 1) := fun _ f => ⟨parPCatInv f.val, parPCatInv_isPCat f.prop⟩
  have huniq1 : ∀ x y : PCatInvSeq 1, x = y := fun x y => Subtype.ext (Subtype.ext (funext fun i => by
    have hx := x.val.prop i; have hy := y.val.prop i; have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt; omega))
  refine ⟨?_, huniq1, ?_⟩
  · let e0 : PCatInvSeq 1 := ⟨⟨fun _ => 0, fun _ => Nat.zero_le _⟩, fun i j k hij hjk => by omega⟩
    refine ⟨e0, ?_, fun y _ => huniq1 y e0⟩
    simp only [zeroCount, rulePCat]
    have : ((Finset.univ : Finset (Fin 1)).filter fun i => e0.val.val i = 0) = Finset.univ := by
      ext i; simp [e0]
    rw [this, Finset.card_fin]
  · intro n e
    set k := zeroCount e.val
    let Z : Finset (Fin (n + 1)) := Finset.univ.filter fun i => e.val.val i = 0
    have hZcard : Z.card = k := rfl
    let z : Fin k ↪o Fin (n + 1) := Z.orderEmbOfFin hZcard
    have hz_mem : ∀ t : Fin k, e.val.val (z t) = 0 := fun t =>
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Z hZcard t)).2
    have hmem_z : ∀ i : Fin (n + 1), e.val.val i = 0 → ∃ t : Fin k, z t = i := fun i hi => by
      have him : i ∈ (Z : Set (Fin (n + 1))) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [← Finset.range_orderEmbOfFin Z hZcard] at him
      exact Set.mem_range.mp him
    -- Build child for (j, m) with 1 ≤ j ≤ k, m < j, and child for j = k + 1
    let mkChild (P : Fin k → Prop) : InvSeq (n + 2) :=
      ⟨fun r =>
        if hr : r.val = 0 then 0
        else
          let i : Fin (n + 1) := ⟨r.val - 1, by omega⟩
          if h0 : e.val.val i = 0 then
            if P (Classical.choose (hmem_z i h0)) then 0 else 1
          else e.val.val i + 1,
       fun r => by
         dsimp only
         split_ifs with hr h0 hP
         · omega
         · omega
         · omega
         · have := e.val.prop ⟨r.val - 1, by omega⟩; dsimp only at this; omega⟩
    have hmk_zero : ∀ (P : Fin k → Prop), (mkChild P).val ⟨0, by omega⟩ = 0 := by
      intro P; simp [mkChild]
    have hmk_zt : ∀ (P : Fin k → Prop) (t : Fin k),
        (mkChild P).val ⟨(z t).val + 1, by omega⟩ = if P t then 0 else 1 := by
      intro P t
      simp only [mkChild, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel, Fin.eta, hz_mem t]
      have hch : Classical.choose (hmem_z (z t) (hz_mem t)) = t :=
        z.injective (Classical.choose_spec (hmem_z (z t) (hz_mem t)))
      rw [hch]
    have hmk_pos : ∀ (P : Fin k → Prop) (i : Fin (n + 1)),
        e.val.val i ≠ 0 → (mkChild P).val ⟨i.val + 1, by omega⟩ = e.val.val i + 1 := by
      intro P i hi
      simp [mkChild, hi]
    have hmk_par : ∀ (P : Fin k → Prop), parPCatInv (mkChild P) = e.val := by
      intro P
      apply Subtype.ext; funext i
      simp only [parPCatInv]
      by_cases h0 : e.val.val i = 0
      · obtain ⟨t, rfl⟩ := hmem_z i h0
        rw [hmk_zt P t]; split_ifs <;> omega
      · rw [hmk_pos P i h0]; split_ifs <;> omega
    have hmk_zeros : ∀ (P : Fin k → Prop),
        zeroCount (mkChild P) = 1 + ((Finset.univ : Finset (Fin k)).filter P).card := by
      intro P
      unfold zeroCount
      let Z' := (Finset.univ : Finset (Fin (n + 2))).filter fun r => (mkChild P).val r = 0
      have h0mem : (⟨0, by omega⟩ : Fin (n + 2)) ∈ Z' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk_zero P⟩
      have hbij : (Z'.erase ⟨0, by omega⟩).card = ((Finset.univ : Finset (Fin k)).filter P).card := by
        symm
        refine Finset.card_bij (fun t _ => ⟨(z t).val + 1, by omega⟩) ?_ ?_ ?_
        · intro t ht
          have hPt := (Finset.mem_filter.mp ht).2
          refine Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp only at this; omega,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [hmk_zt P t, if_pos hPt]
        · intro t1 _ t2 _ h
          have hv : (z t1).val = (z t2).val := by have := congrArg Fin.val h; dsimp only at this; omega
          exact z.injective (Fin.ext hv)
        · intro r hr
          have hrne := (Finset.mem_erase.mp hr).1
          have hr0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2
          have hrpos : r.val ≠ 0 := fun h => hrne (Fin.ext h)
          let i : Fin (n + 1) := ⟨r.val - 1, by omega⟩
          have hr_eq : r = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
          rw [hr_eq] at hr0
          have hei : e.val.val i = 0 := by
            by_contra hne; rw [hmk_pos P i hne] at hr0; omega
          obtain ⟨t, ht⟩ := hmem_z i hei
          refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have hr0' : (mkChild P).val ⟨(z t).val + 1, by omega⟩ = 0 :=
              (congrArg (mkChild P).val (Fin.ext (by dsimp only; rw [ht]))).trans hr0
            rw [hmk_zt P t] at hr0'; by_contra hnp; rw [if_neg hnp] at hr0'; omega
          · exact Fin.ext (by dsimp only; rw [ht, hr_eq])
      have hcard := Finset.card_erase_add_one h0mem
      change Z'.card = 1 + _
      omega
    have hmk_pcat : ∀ (P : Fin k → Prop),
        (∀ a b c : Fin k, a < b → b < c → ¬ (¬ P a ∧ ¬ P b ∧ P c)) →
        IsPCatInvSeq (mkChild P) := by
      intro P hP a b c hab hbc ⟨heq, hgt⟩
      have hpos_b : (mkChild P).val b > 0 := by omega
      have ha0 : a.val ≠ 0 := fun h => by
        have : (mkChild P).val a = 0 := by rw [show a = ⟨0, by omega⟩ from Fin.ext h]; exact hmk_zero P
        omega
      have hb0 : b.val ≠ 0 := by have : a.val < b.val := hab; omega
      have hc0 : c.val ≠ 0 := by have : b.val < c.val := hbc; omega
      let ia : Fin (n + 1) := ⟨a.val - 1, by omega⟩
      let ib : Fin (n + 1) := ⟨b.val - 1, by omega⟩
      let ic : Fin (n + 1) := ⟨c.val - 1, by omega⟩
      have ha_eq : a = ⟨ia.val + 1, by omega⟩ := Fin.ext (by dsimp [ia]; omega)
      have hb_eq : b = ⟨ib.val + 1, by omega⟩ := Fin.ext (by dsimp [ib]; omega)
      have hc_eq : c = ⟨ic.val + 1, by omega⟩ := Fin.ext (by dsimp [ic]; omega)
      have hiab : ia < ib := by show a.val - 1 < b.val - 1; have : a.val < b.val := hab; omega
      have hibc : ib < ic := by show b.val - 1 < c.val - 1; have : b.val < c.val := hbc; omega
      by_cases hval1 : (mkChild P).val b = 1
      · have hval_a : (mkChild P).val a = 1 := by omega
        have hval_c : (mkChild P).val c = 0 := by omega
        have hea : e.val.val ia = 0 := by
          by_contra hne; rw [ha_eq, hmk_pos P ia hne] at hval_a; omega
        have heb : e.val.val ib = 0 := by
          by_contra hne; rw [hb_eq, hmk_pos P ib hne] at hval1; omega
        have hec : e.val.val ic = 0 := by
          by_contra hne; rw [hc_eq, hmk_pos P ic hne] at hval_c; omega
        obtain ⟨ta, hta⟩ := hmem_z ia hea
        obtain ⟨tb, htb⟩ := hmem_z ib heb
        obtain ⟨tc, htc⟩ := hmem_z ic hec
        have htab : ta < tb := z.lt_iff_lt.mp (by rw [hta, htb]; exact hiab)
        have htbc : tb < tc := z.lt_iff_lt.mp (by rw [htb, htc]; exact hibc)
        have hna : ¬ P ta := fun h => by
          have h1 : (mkChild P).val ⟨(z ta).val + 1, by omega⟩ = 1 :=
            (congrArg (mkChild P).val (Fin.ext (by dsimp only; rw [hta, ha_eq]))).trans hval_a
          rw [hmk_zt P ta, if_pos h] at h1; omega
        have hnb : ¬ P tb := fun h => by
          have h1 : (mkChild P).val ⟨(z tb).val + 1, by omega⟩ = 1 :=
            (congrArg (mkChild P).val (Fin.ext (by dsimp only; rw [htb, hb_eq]))).trans hval1
          rw [hmk_zt P tb, if_pos h] at h1; omega
        have hpc : P tc := by
          by_contra h
          have h1 : (mkChild P).val ⟨(z tc).val + 1, by omega⟩ = 0 :=
            (congrArg (mkChild P).val (Fin.ext (by dsimp only; rw [htc, hc_eq]))).trans hval_c
          rw [hmk_zt P tc, if_neg h] at h1; omega
        exact hP ta tb tc htab htbc ⟨hna, hnb, hpc⟩
      · have hge2 : (mkChild P).val b ≥ 2 := by omega
        have hea : e.val.val ia = (mkChild P).val a - 1 := by
          have := congrFun (congrArg Subtype.val (hmk_par P)) ia
          simp only [parPCatInv, ← ha_eq] at this; rw [if_neg (by omega)] at this; exact this.symm
        have heb : e.val.val ib = (mkChild P).val b - 1 := by
          have := congrFun (congrArg Subtype.val (hmk_par P)) ib
          simp only [parPCatInv, ← hb_eq] at this; rw [if_neg (by omega)] at this; exact this.symm
        have hec : e.val.val ic < (mkChild P).val b - 1 := by
          have := congrFun (congrArg Subtype.val (hmk_par P)) ic
          simp only [parPCatInv, ← hc_eq] at this; split_ifs at this <;> omega
        exact e.prop ia ib ic hiab hibc ⟨by omega, by omega⟩
    -- Build the fiber Finset directly as all f : PCatInvSeq (n + 2) with par n f = e
    let : Fintype (InvSeq (n + 2)) := Fintype.ofEquiv (∀ i : Fin (n + 2), Fin (i.val + 1))
      { toFun := fun f => ⟨fun i => (f i).val, fun i => Nat.le_of_lt_succ (f i).isLt⟩
        invFun := fun f i => ⟨f.val i, Nat.lt_succ_of_le (f.prop i)⟩
        left_inv := fun _ => funext fun _ => Fin.ext rfl
        right_inv := fun _ => Subtype.ext (funext fun _ => rfl) }
    let : Fintype (PCatInvSeq (n + 2)) := Subtype.fintype _
    let S : Finset (PCatInvSeq (n + 2)) := Finset.univ.filter fun f => par n f = e
    refine ⟨S, fun f => by simp [S, par], ?_⟩
    -- Parametrize S by (j, m) with 1 ≤ j ≤ k, m < j, plus top child (k + 1)
    let paramType := (Σ i : Fin k, Fin (i.val + 1)) ⊕ Unit
    let mkParam : paramType → PCatInvSeq (n + 2)
      | Sum.inl ⟨i, m⟩ =>
        ⟨mkChild (fun t => t.val < i.val + 1 ∧ t.val ≠ m.val),
         hmk_pcat (fun t => t.val < i.val + 1 ∧ t.val ≠ m.val) fun a b c hab hbc ⟨hna, hnb, hpc⟩ => by
           have ha_lt : a.val < c.val := lt_trans hab hbc
           have hb_lt : b.val < c.val := hbc
           have hc_lt : c.val < i.val + 1 := hpc.1
           have ha_eq : a.val = m.val := by by_contra hne; exact hna ⟨by omega, hne⟩
           have hb_eq : b.val = m.val := by by_contra hne; exact hnb ⟨by omega, hne⟩
           have : a.val < b.val := hab
           omega⟩
      | Sum.inr () =>
        ⟨mkChild (fun _ => True), hmk_pcat (fun _ => True) fun _ _ _ _ _ ⟨hna, _, _⟩ => hna trivial⟩
    have hmkParam_par : ∀ x : paramType, par n (mkParam x) = e := by
      rintro (⟨i, m⟩ | ⟨⟩)
      · exact Subtype.ext (hmk_par (fun t => t.val < i.val + 1 ∧ t.val ≠ m.val))
      · exact Subtype.ext (hmk_par (fun _ => True))
    have hmkParam_lbl : ∀ x : paramType, lbl (n + 1) (mkParam x) =
        match x with | Sum.inl ⟨i, _⟩ => i.val + 1 | Sum.inr () => k + 1 := by
      rintro (⟨i, m⟩ | ⟨⟩)
      · have h0 := hmk_zeros (fun t : Fin k => t.val < i.val + 1 ∧ t.val ≠ m.val)
        change zeroCount (mkChild (fun t : Fin k => t.val < i.val + 1 ∧ t.val ≠ m.val)) = i.val + 1
        rw [h0]
        have hcard_f : ((Finset.univ : Finset (Fin k)).filter fun t : Fin k => t.val < i.val + 1 ∧ t.val ≠ m.val).card = i.val := by
          let A := (Finset.univ : Finset (Fin k)).filter fun t : Fin k => t.val < i.val + 1
          have hAcard : A.card = i.val + 1 := by
            have himg : A.image Fin.val = Finset.range (i.val + 1) := by
              ext x; simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
              exact ⟨fun ⟨t, ht, htx⟩ => htx ▸ ht, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
            rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
          let mFin : Fin k := ⟨m.val, by omega⟩
          have hmA : mFin ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩
          have hfeq : ((Finset.univ : Finset (Fin k)).filter fun t : Fin k => t.val < i.val + 1 ∧ t.val ≠ m.val) =
              A.erase mFin := by
            ext t; simp [A, mFin, Fin.ext_iff]; tauto
          rw [hfeq, Finset.card_erase_of_mem hmA, hAcard]; omega
        refine Eq.trans (congrArg (1 + ·) ?_) (Nat.add_comm 1 i.val)
        convert hcard_f using 2
        ext t; simp
      · have h0 := hmk_zeros (fun _ : Fin k => True)
        change zeroCount (mkChild (fun _ : Fin k => True)) = k + 1
        rw [h0]
        simp [Nat.add_comm]
    have hmkParam_inj : Function.Injective mkParam := by
      intro x y hxy
      have hlbl : lbl (n + 1) (mkParam x) = lbl (n + 1) (mkParam y) := congrArg (lbl (n + 1)) hxy
      rw [hmkParam_lbl, hmkParam_lbl] at hlbl
      cases x with
      | inr ux =>
        cases y with
        | inr uy => rfl
        | inl p => dsimp only at hlbl; omega
      | inl px =>
        cases y with
        | inr uy => dsimp only at hlbl; omega
        | inl py =>
          rcases px with ⟨ix, mx⟩; rcases py with ⟨iy, my⟩
          dsimp only at hlbl
          have hi : ix = iy := Fin.ext (by omega)
          subst hi
          have hm : mx = my := by
            by_contra hne
            let P1 : Fin k → Prop := fun t => t.val < ix.val + 1 ∧ t.val ≠ mx.val
            let P2 : Fin k → Prop := fun t => t.val < ix.val + 1 ∧ t.val ≠ my.val
            let t0 : Fin k := ⟨mx.val, by omega⟩
            have hval : (mkChild P1).val ⟨(z t0).val + 1, by omega⟩ = (mkChild P2).val ⟨(z t0).val + 1, by omega⟩ :=
              congrFun (congrArg (fun f : PCatInvSeq (n + 2) => f.val.val) hxy) ⟨(z t0).val + 1, by omega⟩
            have h1eq := hmk_zt P1 t0
            have h2eq := hmk_zt P2 t0
            rw [h1eq, h2eq] at hval
            have h1 : ¬ P1 t0 := by simp [P1, t0]
            have h2 : P2 t0 := ⟨mx.isLt, fun h => hne (Fin.ext h)⟩
            rw [if_neg h1, if_pos h2] at hval; omega
          subst hm; rfl
    have hmkParam_surj : ∀ f ∈ S, ∃ x : paramType, mkParam x = f := by
      intro f hf
      have hpar : parPCatInv f.val = e.val := congrArg Subtype.val (Finset.mem_filter.mp hf).2
      have hfz01 : ∀ t : Fin k, f.val.val ⟨(z t).val + 1, by omega⟩ = 0 ∨ f.val.val ⟨(z t).val + 1, by omega⟩ = 1 := by
        intro t
        have := congrFun (congrArg Subtype.val hpar) (z t)
        simp only [parPCatInv, hz_mem t] at this
        split_ifs at this with h1 <;> omega
      have hfpos : ∀ i : Fin (n + 1), e.val.val i ≠ 0 →
          f.val.val ⟨i.val + 1, by omega⟩ = e.val.val i + 1 := by
        intro i hi
        have := congrFun (congrArg Subtype.val hpar) i
        simp only [parPCatInv] at this
        split_ifs at this with h1 <;> omega
      let Ones := (Finset.univ : Finset (Fin k)).filter fun t => f.val.val ⟨(z t).val + 1, by omega⟩ = 1
      by_cases hOne : Ones.Nonempty
      · let m0 := Ones.min' hOne
        have hm0_1 : f.val.val ⟨(z m0).val + 1, by omega⟩ = 1 := (Finset.mem_filter.mp (Finset.min'_mem Ones hOne)).2
        have hm0_min : ∀ t : Fin k, t < m0 → f.val.val ⟨(z t).val + 1, by omega⟩ = 0 := by
          intro t htm
          rcases hfz01 t with h0 | h1
          · exact h0
          · exact absurd (Finset.min'_le Ones t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)) (not_le.mpr htm)
        let Zeros := (Finset.univ : Finset (Fin k)).filter fun t => f.val.val ⟨(z t).val + 1, by omega⟩ = 0
        have hNoGap : ∀ a b : Fin k, m0 < a → a < b →
            f.val.val ⟨(z a).val + 1, by omega⟩ = 1 → f.val.val ⟨(z b).val + 1, by omega⟩ ≠ 0 := by
          intro a b hma hab ha1 hb0
          exact f.prop ⟨(z m0).val + 1, by omega⟩ ⟨(z a).val + 1, by omega⟩ ⟨(z b).val + 1, by omega⟩
            (by show (z m0).val + 1 < (z a).val + 1; exact Nat.add_lt_add_right (z.lt_iff_lt.mpr hma) 1)
            (by show (z a).val + 1 < (z b).val + 1; exact Nat.add_lt_add_right (z.lt_iff_lt.mpr hab) 1)
            ⟨by rw [hm0_1, ha1], by rw [ha1, hb0]; omega⟩
        -- So Zeros = {t : Fin k | t.val < Zeros.card + 1 ∧ t.val ≠ m0.val}
        have hZlt : Zeros.card < k := by
          have hm0_not : m0 ∉ Zeros := by simp [Zeros, hm0_1]
          calc Zeros.card < (Finset.univ : Finset (Fin k)).card :=
                Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h => by rw [h] at hm0_not; exact hm0_not (Finset.mem_univ _))
            _ = k := Finset.card_fin k
        have hm0_lt : m0.val < Zeros.card + 1 := by
          have hsub : ((Finset.univ : Finset (Fin k)).filter fun t => t < m0) ⊆ Zeros :=
            fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0_min t (Finset.mem_filter.mp ht).2⟩
          have hcard_lt : ((Finset.univ : Finset (Fin k)).filter fun t => t < m0).card = m0.val := by
            have himg : (((Finset.univ : Finset (Fin k)).filter fun t => t < m0).image Fin.val) = Finset.range m0.val := by
              ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
              exact ⟨fun ⟨t, ht, htx⟩ => htx ▸ ht, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
            rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
          have := Finset.card_le_card hsub; omega
        have hZ_eq : ∀ t : Fin k, f.val.val ⟨(z t).val + 1, by omega⟩ = 0 ↔ t.val < Zeros.card + 1 ∧ t.val ≠ m0.val := by
          -- Every zero is < Zeros.card + 1 (since all t < Zeros.card + 1 except m0 are zeros!)
          -- Wait: if there is a zero t ≥ Zeros.card + 1, then all u with m0 < u < t are zeros,
          -- and all u < m0 are zeros, giving at least t ≥ Zeros.card + 1 zeros! Contradiction!
          have hle_z : ∀ t : Fin k, f.val.val ⟨(z t).val + 1, by omega⟩ = 0 → t.val < Zeros.card + 1 := by
            intro t ht0
            by_contra hge
            have htgt : m0 < t := by show m0.val < t.val; omega
            have hsub : ((Finset.univ : Finset (Fin k)).filter fun u => u ≤ t ∧ u ≠ m0) ⊆ Zeros := by
              intro u hu
              have ⟨hut, hune⟩ := (Finset.mem_filter.mp hu).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases lt_trichotomy u m0 with hlt | hEq | hgt
              · exact hm0_min u hlt
              · exact absurd hEq hune
              · by_cases hut_eq : u = t
                · rw [hut_eq]; exact ht0
                · rcases hfz01 u with h0 | h1
                  · exact h0
                  · exact absurd ht0 (hNoGap u t hgt (lt_of_le_of_ne hut hut_eq) h1)
            have hcard_u : ((Finset.univ : Finset (Fin k)).filter fun u => u ≤ t ∧ u ≠ m0).card = t.val := by
              let A := (Finset.univ : Finset (Fin k)).filter fun u => u ≤ t
              have hA : A.card = t.val + 1 := by
                have himg : A.image Fin.val = Finset.range (t.val + 1) := by
                  ext x; simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
                  exact ⟨fun ⟨u, hu, hux⟩ => hux ▸ Nat.lt_succ_of_le hu, fun hx => ⟨⟨x, by omega⟩, Nat.le_of_lt_succ hx, rfl⟩⟩
                rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
              have hmA : m0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt htgt⟩
              have hfeq : ((Finset.univ : Finset (Fin k)).filter fun u => u ≤ t ∧ u ≠ m0) = A.erase m0 := by
                ext u; simp [A]; tauto
              rw [hfeq, Finset.card_erase_of_mem hmA, hA]; omega
            have := Finset.card_le_card hsub; omega
          have hsub_all : Zeros ⊆ ((Finset.univ : Finset (Fin k)).filter fun t => t.val < Zeros.card + 1 ∧ t.val ≠ m0.val) := by
            intro t ht
            have ht0 := (Finset.mem_filter.mp ht).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_z t ht0, fun heq => ?_⟩
            have : t = m0 := Fin.ext heq; rw [this] at ht0; omega
          have hcard_rhs : ((Finset.univ : Finset (Fin k)).filter fun t : Fin k => t.val < Zeros.card + 1 ∧ t.val ≠ m0.val).card = Zeros.card := by
            let A := (Finset.univ : Finset (Fin k)).filter fun t : Fin k => t.val < Zeros.card + 1
            have hA : A.card = Zeros.card + 1 := by
              have himg : A.image Fin.val = Finset.range (Zeros.card + 1) := by
                ext x; simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
                exact ⟨fun ⟨u, hu, hux⟩ => hux ▸ hu, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
              rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
            have hmA : m0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0_lt⟩
            have hfeq : ((Finset.univ : Finset (Fin k)).filter fun t : Fin k => t.val < Zeros.card + 1 ∧ t.val ≠ m0.val) = A.erase m0 := by
              ext u; simp [A, Fin.ext_iff]; tauto
            rw [hfeq, Finset.card_erase_of_mem hmA, hA]; omega
          have hEqFin : Zeros = ((Finset.univ : Finset (Fin k)).filter fun t => t.val < Zeros.card + 1 ∧ t.val ≠ m0.val) :=
            Finset.eq_of_subset_of_card_le hsub_all (le_of_eq hcard_rhs)
          intro t
          have := Finset.ext_iff.mp hEqFin t
          simpa [Zeros] using this
        let P : Fin k → Prop := fun t => t.val < Zeros.card + 1 ∧ t.val ≠ m0.val
        have hmk_eq : (mkChild P).val = f.val.val := funext fun r => by
          by_cases hr : r.val = 0
          · have hr0 : r = ⟨0, by omega⟩ := Fin.ext hr
            rw [hr0, hmk_zero P]
            have := f.val.prop ⟨0, by omega⟩; dsimp only at this; omega
          · let i : Fin (n + 1) := ⟨r.val - 1, by omega⟩
            have hr_eq : r = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
            rw [hr_eq]
            by_cases h0 : e.val.val i = 0
            · obtain ⟨t, ht⟩ := hmem_z i h0
              have hrt : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) = ⟨(z t).val + 1, by omega⟩ := Fin.ext (by dsimp only; rw [ht])
              rw [hrt, hmk_zt P t]
              split_ifs with hP
              · exact ((hZ_eq t).mpr hP).symm
              · rcases hfz01 t with h0' | h1'
                · exact absurd ((hZ_eq t).mp h0') hP
                · exact h1'.symm
            · rw [hmk_pos P i h0, hfpos i h0]
        exact ⟨Sum.inl ⟨⟨Zeros.card, hZlt⟩, ⟨m0.val, hm0_lt⟩⟩, Subtype.ext (Subtype.ext hmk_eq)⟩
      · let P : Fin k → Prop := fun _ => True
        have hmk_eq : (mkChild P).val = f.val.val := funext fun r => by
          by_cases hr : r.val = 0
          · have hr0 : r = ⟨0, by omega⟩ := Fin.ext hr
            rw [hr0, hmk_zero P]
            have := f.val.prop ⟨0, by omega⟩; dsimp only at this; omega
          · let i : Fin (n + 1) := ⟨r.val - 1, by omega⟩
            have hr_eq : r = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
            rw [hr_eq]
            by_cases h0 : e.val.val i = 0
            · obtain ⟨t, ht⟩ := hmem_z i h0
              have hrt : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) = ⟨(z t).val + 1, by omega⟩ := Fin.ext (by dsimp only; rw [ht])
              rw [hrt, hmk_zt P t, if_pos trivial]
              rcases hfz01 t with h0' | h1'
              · exact h0'.symm
              · exact absurd ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩⟩ hOne
            · rw [hmk_pos P i h0, hfpos i h0]
        exact ⟨Sum.inr (), Subtype.ext (Subtype.ext hmk_eq)⟩
    have hS_eq : S = (Finset.univ : Finset paramType).image mkParam := by
      ext f
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun hf => hmkParam_surj f hf, fun ⟨x, hx⟩ => hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmkParam_par x⟩⟩
    rw [hS_eq, Finset.image_val_of_injOn (fun x _ y _ h => hmkParam_inj h)]
    rw [Multiset.map_map]
    have hcomp : ((lbl (n + 1)) ∘ mkParam) = fun x => match x with | Sum.inl ⟨i, _⟩ => i.val + 1 | Sum.inr () => k + 1 :=
      funext hmkParam_lbl
    rw [hcomp]
    -- Compute the multiset of labels over paramType
    have hval_param : (Finset.univ : Finset paramType).val.map
        (fun x => match x with | Sum.inl ⟨i, _⟩ => i.val + 1 | Sum.inr () => k + 1) =
        rulePCat.prod k := by
      simp only [rulePCat]
      have hdisj : Disjoint
          ((Finset.univ : Finset (Σ i : Fin k, Fin (i.val + 1))).map ⟨Sum.inl, Sum.inl_injective⟩)
          ({Sum.inr ()} : Finset paramType) := by
        simp [Finset.disjoint_singleton_right]
      have hsum_univ : (Finset.univ : Finset paramType) =
          ((Finset.univ : Finset (Σ i : Fin k, Fin (i.val + 1))).map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
          ({Sum.inr ()} : Finset paramType) hdisj := by
        ext (a | ⟨⟩) <;> simp
      rw [hsum_univ, Finset.disjUnion_val, Multiset.map_add]
      have hrhs : ((((List.range k).flatMap fun i => List.replicate (i + 1) (i + 1)) ++ [k + 1] : List ℕ) : Multiset ℕ) =
          (((List.range k).flatMap fun i => List.replicate (i + 1) (i + 1) : List ℕ) : Multiset ℕ) + {k + 1} := by
        rw [← Multiset.coe_add]; rfl
      rw [hrhs]
      congr 1
      rw [Finset.map_val, Multiset.map_map]
      have hsigma : ((Finset.univ : Finset (Σ i : Fin k, Fin (i.val + 1))).val.map
          (fun p => p.1.val + 1)) =
          (((List.range k).flatMap fun i => List.replicate (i + 1) (i + 1) : List ℕ) : Multiset ℕ) := by
        apply Multiset.ext.mpr; intro x
        rw [Multiset.count_map]
        have hcount_lhs : (Multiset.filter (fun p : Σ i : Fin k, Fin (i.val + 1) => x = p.1.val + 1)
            (Finset.univ : Finset (Σ i : Fin k, Fin (i.val + 1))).val).card =
            if 1 ≤ x ∧ x ≤ k then x else 0 := by
          change ((Finset.univ : Finset (Σ i : Fin k, Fin (i.val + 1))).filter
            fun p => x = p.1.val + 1).card = _
          split_ifs with hx
          · let ix : Fin k := ⟨x - 1, by omega⟩
            have hbij : ((Finset.univ : Finset (Σ i : Fin k, Fin (i.val + 1))).filter
                fun p => x = p.1.val + 1).card = (Finset.univ : Finset (Fin (ix.val + 1))).card := by
              refine Finset.card_bij (fun p hp => by
                have h1 : p.1 = ix := Fin.ext (by have := (Finset.mem_filter.mp hp).2; dsimp [ix]; omega)
                exact h1 ▸ p.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
              · intro p1 hp1 p2 hp2 heq
                have h1 : p1.1 = ix := Fin.ext (by have := (Finset.mem_filter.mp hp1).2; dsimp [ix]; omega)
                have h2 : p2.1 = ix := Fin.ext (by have := (Finset.mem_filter.mp hp2).2; dsimp [ix]; omega)
                rcases p1 with ⟨i1, m1⟩; rcases p2 with ⟨i2, m2⟩
                dsimp only at h1 h2 heq; subst h1; subst h2; simpa using heq
              · intro m _
                refine ⟨⟨ix, m⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [ix]; omega⟩, rfl⟩
            rw [hbij, Finset.card_fin]; dsimp [ix]; omega
          · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro p _ hEq; omega
        rw [hcount_lhs]
        -- Count x in flatMap
        rw [Multiset.coe_count, List.count_flatMap]
        have hsum_eq : ((List.range k).map fun i => (List.replicate (i + 1) (i + 1)).count x).sum =
            if 1 ≤ x ∧ x ≤ k then x else 0 := by
          have hgen : ∀ m, ((List.range m).map fun i => (List.replicate (i + 1) (i + 1)).count x).sum =
              if 1 ≤ x ∧ x ≤ m then x else 0 := by
            intro m; induction m with
            | zero => simp; omega
            | succ r ih =>
              rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton, List.sum_singleton]
              rw [List.count_replicate]
              by_cases hxr : x = r + 1
              · subst hxr; simp
              · have hbeq : ((r + 1) == x) = false := beq_false_of_ne (Ne.symm hxr)
                rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                split_ifs <;> omega
          exact hgen k
        exact hsum_eq.symm
      exact hsigma
    exact hval_param

private lemma ruleLevel_rulePCat_le {n : ℕ} (hn : 1 ≤ n) :
    ∀ x ∈ ruleLevel rulePCat n, 1 ≤ x ∧ x ≤ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro x hx
      simp only [ruleLevel, rulePCat, Multiset.mem_singleton] at hx
      omega
    | succ r =>
      intro x hx
      simp only [ruleLevel, Multiset.mem_bind] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      have hy_b := ih (by omega) y hy
      simp only [rulePCat, Multiset.mem_coe, List.mem_append, List.mem_flatMap,
        List.mem_range, List.mem_replicate, List.mem_singleton] at hxy
      rcases hxy with ⟨i, hi, _, rfl⟩ | rfl <;> omega

private lemma ruleLevel_rulePCat_count (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (ruleLevel rulePCat n).count k = pCatTri n k := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      cases k with
      | zero => simp [ruleLevel, rulePCat, pCatTri]
      | succ j =>
        cases j with
        | zero => simp [ruleLevel, rulePCat, pCatTri]
        | succ t =>
          simp only [ruleLevel, rulePCat, pCatTri, Multiset.count_singleton]
          have hne : t + 2 ≠ 1 := by omega
          rw [if_neg hne]
          simp
    | succ r =>
      cases k with
      | zero =>
        simp only [pCatTri]
        rw [Multiset.count_eq_zero]
        intro h0
        have := ruleLevel_rulePCat_le (n := r + 2) (by omega) 0 h0
        omega
      | succ k =>
        change ((ruleLevel rulePCat (r + 1)).bind rulePCat.prod).count (k + 1) =
          pCatTri (r + 1) k + (k + 1) * ∑ j ∈ Finset.Icc (k + 1) (r + 1), pCatTri (r + 1) j
        have hcount_prod : ∀ y : ℕ, (rulePCat.prod y).count (k + 1) =
            (if y = k then 1 else 0) + (if k + 1 ≤ y then k + 1 else 0) := by
          intro y
          simp only [rulePCat, Multiset.coe_count, List.count_append, List.count_flatMap,
            List.count_singleton]
          have h1 : ((List.range y).map fun i => (List.replicate (i + 1) (i + 1)).count (k + 1)).sum =
              if k + 1 ≤ y then k + 1 else 0 := by
            induction y with
            | zero => simp
            | succ z ihz =>
              rw [List.range_succ, List.map_append, List.sum_append, ihz, List.map_singleton,
                List.sum_singleton, List.count_replicate]
              by_cases hz : k + 1 = z + 1
              · have : z = k := by omega
                subst this; simp
              · have hbeq : ((z + 1) == (k + 1)) = false := beq_false_of_ne (Ne.symm hz)
                rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                split_ifs <;> omega
          have h2 : (if (y + 1 == k + 1) = true then 1 else 0) = if y = k then 1 else 0 := by
            by_cases hy : y = k <;> simp [hy]
          dsimp only [Function.comp_def]
          rw [h1, h2, Nat.add_comm]
        have hbind_count : ∀ (M : Multiset ℕ) (f : ℕ → Multiset ℕ) (x : ℕ),
            (M.bind f).count x = (M.map fun y => (f y).count x).sum := by
          intro M f x
          refine Multiset.induction_on M (by simp) fun a s ihs => by
            simp [Multiset.cons_bind, Multiset.count_add, ihs]
        rw [hbind_count]
        have hmap : ((ruleLevel rulePCat (r + 1)).map fun y => (rulePCat.prod y).count (k + 1)).sum =
            ∑ y ∈ Finset.range (r + 2), (ruleLevel rulePCat (r + 1)).count y * (rulePCat.prod y).count (k + 1) := by
          have hsub : ∀ y ∈ ruleLevel rulePCat (r + 1), y ∈ Finset.range (r + 2) := fun y hy =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le (ruleLevel_rulePCat_le (by omega) y hy).2)
          have hgen : ∀ (M : Multiset ℕ) (g : ℕ → ℕ),
              (∀ y ∈ M, y ∈ Finset.range (r + 2)) →
              (M.map g).sum = ∑ y ∈ Finset.range (r + 2), M.count y * g y := by
            intro M g
            refine Multiset.induction_on M (by intro _; simp) fun a s ihs hM => ?_
            have ha : a ∈ Finset.range (r + 2) := hM a (Multiset.mem_cons_self a s)
            have hs : ∀ y ∈ s, y ∈ Finset.range (r + 2) := fun y hy => hM y (Multiset.mem_cons_of_mem hy)
            rw [Multiset.map_cons, Multiset.sum_cons, ihs hs]
            have hstep : ∑ y ∈ Finset.range (r + 2), (a ::ₘ s).count y * g y =
                (∑ y ∈ Finset.range (r + 2), s.count y * g y) +
                ∑ y ∈ Finset.range (r + 2), (if y = a then g y else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Multiset.count_cons]; split_ifs with hya <;> simp [hya, Nat.add_mul, Nat.add_comm]
            rw [hstep, Finset.sum_ite_eq' _ _ g, if_pos ha, Nat.add_comm]
          exact hgen _ _ hsub
        rw [hmap]
        simp_rw [ih (by omega), hcount_prod, Nat.mul_add]
        rw [Finset.sum_add_distrib]
        congr 1
        · by_cases hkr : k < r + 2
          · rw [Finset.sum_eq_single k]
            · simp
            · intro b _ hbk; simp [hbk]
            · intro hk; exact absurd (Finset.mem_range.mpr hkr) hk
          · have hp0 : pCatTri (r + 1) k = 0 := by
              rw [← ih (by omega) k, Multiset.count_eq_zero]
              intro hk; have := (ruleLevel_rulePCat_le (by omega) k hk).2; omega
            rw [hp0, Finset.sum_eq_zero]
            intro b hb; have := Finset.mem_range.mp hb; simp [show b ≠ k by omega]
        · rw [Finset.mul_sum]
          have hIcc_eq : Finset.Icc (k + 1) (r + 1) = (Finset.range (r + 2)).filter fun y => k + 1 ≤ y := by
            ext y; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
          rw [hIcc_eq, Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> ring

private theorem pCatInvSeq_grows_rulePCat : GrowsByRule PCatInvSeq rulePCat :=
  ⟨fun _ e => zeroCount e.val, fun _ f => ⟨parPCatInv f.val, parPCatInv_isPCat f.prop⟩, pCatInvSeq_grows_zeroCount⟩

private theorem card_pCatInvSeq_zeros (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (_hk : k ≤ n) :
    Nat.card { e : PCatInvSeq n // ((Finset.univ : Finset (Fin n)).filter fun i => e.val.val i = 0).card = k } =
      pCatTri n k := by
  classical
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨U, hUall, hUmap⟩ := labels_of_grows
      (fun _ e => zeroCount e.val)
      (fun _ f => ⟨parPCatInv f.val, parPCatInv_isPCat f.prop⟩)
      pCatInvSeq_grows_zeroCount.1 pCatInvSeq_grows_zeroCount.2.1 pCatInvSeq_grows_zeroCount.2.2 m
    let : Fintype (PCatInvSeq (m + 1)) := ⟨U, hUall⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcount_eq : (U.filter fun e => zeroCount e.val = k).card = (U.val.map fun e => zeroCount e.val).count k := by
      rw [Multiset.count_map]
      change (U.filter fun e => zeroCount e.val = k).card =
        (U.filter fun e => k = zeroCount e.val).card
      congr 1; ext e; simp [eq_comm]
    change (U.filter fun e => zeroCount e.val = k).card = pCatTri (m + 1) k
    rw [hcount_eq, hUmap, ruleLevel_rulePCat_count (m + 1) (by omega) k]

private theorem card_pCatInvSeq (n : ℕ) (hn : 1 ≤ n) : Nat.card (PCatInvSeq n) = pCat n := by
  classical
  rw [card_eq_ruleCount_of_growsByRule pCatInvSeq_grows_rulePCat n hn]
  unfold ruleCount pCat
  have hsum : (ruleLevel rulePCat n).card =
      ∑ k ∈ Finset.range (n + 1), (ruleLevel rulePCat n).count k := by
    have hsub : ∀ x ∈ ruleLevel rulePCat n, x ∈ Finset.range (n + 1) := fun x hx =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (ruleLevel_rulePCat_le hn x hx).2)
    have hgen : ∀ (M : Multiset ℕ), (∀ x ∈ M, x ∈ Finset.range (n + 1)) →
        M.card = ∑ k ∈ Finset.range (n + 1), M.count k := by
      intro M
      refine Multiset.induction_on M (by intro _; simp) fun a s ih hM => ?_
      have ha : a ∈ Finset.range (n + 1) := hM a (Multiset.mem_cons_self a s)
      have hs : ∀ x ∈ s, x ∈ Finset.range (n + 1) := fun x hx => hM x (Multiset.mem_cons_of_mem hx)
      rw [Multiset.card_cons, ih hs]
      have hstep : ∑ k ∈ Finset.range (n + 1), (a ::ₘ s).count k =
          (∑ k ∈ Finset.range (n + 1), s.count k) + ∑ k ∈ Finset.range (n + 1), (if k = a then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Multiset.count_cons]
      rw [hstep, Finset.sum_ite_eq', if_pos ha]
    exact hgen _ hsub
  rw [hsum]
  exact Finset.sum_congr rfl fun k _ => ruleLevel_rulePCat_count n hn k

/-! ### Section 7.2: Generating Tree `Ω_{1-23-4}` for `AV_1234` -/

private def snocPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (a : Fin (n + 2)) : Equiv.Perm (Fin (n + 2)) where
  toFun := Fin.lastCases a (fun i => a.succAbove (π i))
  invFun := Fin.succAboveCases a (Fin.last (n + 1)) (fun y => (π.symm y).castSucc)
  left_inv := fun x => by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i; simp
  right_inv := fun y => by
    refine Fin.succAboveCases a ?_ ?_ y
    · simp
    · intro z; simp

private noncomputable def dropRightPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 2))) : Equiv.Perm (Fin (n + 1)) := by
  let a := σ (Fin.last (n + 1))
  have hne : ∀ i : Fin (n + 1), σ i.castSucc ≠ a := fun i h =>
    Fin.castSucc_ne_last i (σ.injective h)
  have hne_inv : ∀ y : Fin (n + 1), σ.symm (a.succAbove y) ≠ Fin.last (n + 1) := fun y h =>
    Fin.succAbove_ne a y (by rw [← σ.apply_symm_apply (a.succAbove y), h])
  exact
    { toFun := fun i => (Fin.exists_succAbove_eq (hne i)).choose
      invFun := fun y => ⟨(σ.symm (a.succAbove y)).val, by
        have hlt := (σ.symm (a.succAbove y)).isLt
        have hne' : (σ.symm (a.succAbove y)).val ≠ n + 1 := fun h => hne_inv y (Fin.ext h)
        omega⟩
      left_inv := fun i => by
        apply Fin.ext
        have hspec := (Fin.exists_succAbove_eq (hne i)).choose_spec
        dsimp only
        rw [hspec, σ.symm_apply_apply]; rfl
      right_inv := fun y => by
        apply Fin.succAbove_right_injective (p := a)
        have hspec := (Fin.exists_succAbove_eq (hne ⟨(σ.symm (a.succAbove y)).val, by
          have hlt := (σ.symm (a.succAbove y)).isLt
          have hne' : (σ.symm (a.succAbove y)).val ≠ n + 1 := fun h => hne_inv y (Fin.ext h)
          omega⟩)).choose_spec
        rw [hspec]
        have heq : (⟨(σ.symm (a.succAbove y)).val, by
          have hlt := (σ.symm (a.succAbove y)).isLt
          have hne' : (σ.symm (a.succAbove y)).val ≠ n + 1 := fun h => hne_inv y (Fin.ext h)
          omega⟩ : Fin (n + 1)).castSucc = σ.symm (a.succAbove y) := Fin.ext rfl
        rw [heq, σ.apply_symm_apply] }

private lemma snocPerm_last {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (a : Fin (n + 2)) :
    snocPerm π a (Fin.last (n + 1)) = a := by
  simp [snocPerm]

private lemma snocPerm_castSucc {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (a : Fin (n + 2)) (i : Fin (n + 1)) :
    snocPerm π a i.castSucc = a.succAbove (π i) := by
  simp [snocPerm]

private lemma dropRightPerm_snocPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (a : Fin (n + 2)) :
    dropRightPerm (snocPerm π a) = π := by
  apply Equiv.ext; intro i
  have hlast : snocPerm π a (Fin.last (n + 1)) = a := snocPerm_last π a
  have hne : snocPerm π a i.castSucc ≠ snocPerm π a (Fin.last (n + 1)) :=
    fun h => Fin.castSucc_ne_last i ((snocPerm π a).injective h)
  have hspec : (snocPerm π a (Fin.last (n + 1))).succAbove (dropRightPerm (snocPerm π a) i) =
      snocPerm π a i.castSucc := (Fin.exists_succAbove_eq hne).choose_spec
  rw [hlast, snocPerm_castSucc] at hspec
  exact Fin.succAbove_right_injective hspec

private lemma snocPerm_dropRightPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 2))) :
    snocPerm (dropRightPerm σ) (σ (Fin.last (n + 1))) = σ := by
  apply Equiv.ext; intro x
  refine Fin.lastCases ?_ ?_ x
  · simp [snocPerm]
  · intro i
    rw [snocPerm_castSucc]
    exact (Fin.exists_succAbove_eq
      (show σ i.castSucc ≠ σ (Fin.last (n + 1)) from
        fun h => Fin.castSucc_ne_last i (σ.injective h))).choose_spec

private lemma succAbove_lt_self_iff {n : ℕ} (a : Fin (n + 2)) (x : Fin (n + 1)) :
    a.succAbove x < a ↔ x.val < a.val := by
  unfold Fin.succAbove
  by_cases h : x.val < a.val
  · rw [if_pos (show x.castSucc < a from h)]
    exact iff_of_true h h
  · rw [if_neg (show ¬ x.castSucc < a from h)]
    refine iff_of_false ?_ h
    simp only [Fin.lt_def, Fin.val_succ]; omega

private lemma succAbove_val {n : ℕ} (a : Fin (n + 2)) (x : Fin (n + 1)) :
    (a.succAbove x).val = if x.val < a.val then x.val else x.val + 1 := by
  unfold Fin.succAbove
  by_cases h : x.val < a.val
  · rw [if_pos (show x.castSucc < a from h), if_pos h]; rfl
  · rw [if_neg (show ¬ x.castSucc < a from h), if_neg h]; rfl

/-- Minimum top value `(π (j + 1)).val` among all `1-23` occurrences in `π`, or `n + 1` if none. -/
private noncomputable def min123 {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : ℕ := by
  classical
  let S : Finset ℕ := (Finset.univ : Finset (Fin (n + 1))).image fun j =>
    if h : ∃ (i : Fin (n + 1)) (hj : j.val + 1 < n + 1), i < j ∧ π i < π j ∧ π j < π ⟨j.val + 1, hj⟩ then
      (π ⟨j.val + 1, h.choose_spec.choose⟩).val
    else n + 1
  exact S.min' (Finset.Nonempty.image Finset.univ_nonempty _)

private lemma min123_le {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : min123 π ≤ n + 1 := by
  classical
  unfold min123
  let j0 : Fin (n + 1) := Fin.last n
  let f : Fin (n + 1) → ℕ := fun j =>
    if h : ∃ (i : Fin (n + 1)) (hj : j.val + 1 < n + 1), i < j ∧ π i < π j ∧ π j < π ⟨j.val + 1, hj⟩ then
      (π ⟨j.val + 1, h.choose_spec.choose⟩).val
    else n + 1
  have hmem : f j0 ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ j0)
  have hle : (Finset.univ.image f).min' (Finset.Nonempty.image Finset.univ_nonempty _) ≤ f j0 :=
    Finset.min'_le _ _ hmem
  have hnot : ¬ ∃ (i : Fin (n + 1)) (hj : j0.val + 1 < n + 1), i < j0 ∧ π i < π j0 ∧ π j0 < π ⟨j0.val + 1, hj⟩ := by
    rintro ⟨_, hj, _⟩; simp [j0] at hj
  have hfj0 : f j0 = n + 1 := dif_neg hnot
  exact hle.trans (le_of_eq hfj0)

private lemma le_min123_iff {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (m : ℕ) :
    m ≤ min123 π ↔ m ≤ n + 1 ∧
      ∀ (i j : Fin (n + 1)) (hj : j.val + 1 < n + 1), i < j → π i < π j → π j < π ⟨j.val + 1, hj⟩ →
        m ≤ (π ⟨j.val + 1, hj⟩).val := by
  classical
  constructor
  · intro hm
    refine ⟨le_trans hm (min123_le π), fun i j hj hij h1 h2 => ?_⟩
    have hex : ∃ (i : Fin (n + 1)) (hj : j.val + 1 < n + 1), i < j ∧ π i < π j ∧ π j < π ⟨j.val + 1, hj⟩ :=
      ⟨i, hj, hij, h1, h2⟩
    let f : Fin (n + 1) → ℕ := fun j =>
      if h : ∃ (i : Fin (n + 1)) (hj : j.val + 1 < n + 1), i < j ∧ π i < π j ∧ π j < π ⟨j.val + 1, hj⟩ then
        (π ⟨j.val + 1, h.choose_spec.choose⟩).val
      else n + 1
    have hle : min123 π ≤ f j := Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ j))
    have hfj : f j = (π ⟨j.val + 1, hj⟩).val := by
      dsimp only [f]; rw [dif_pos hex]
    exact le_trans hm (hfj ▸ hle)
  · rintro ⟨hm_n, hall⟩
    unfold min123
    rw [Finset.le_min'_iff]
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    split_ifs with h
    · obtain ⟨i, hj, hij, h1, h2⟩ := h
      exact hall i j hj hij h1 h2
    · exact hm_n

private lemma min123_ge_last {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (hπ : Avoids1_23_4 π) :
    (π (Fin.last n)).val ≤ min123 π := by
  rw [le_min123_iff]
  refine ⟨by omega, fun i j hj hij h1 h2 => ?_⟩
  by_cases hlast : j.val + 1 = n
  · have : (⟨j.val + 1, hj⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hlast
    rw [this]
  · have hlt : j.val + 1 < (Fin.last n).val := by simp; omega
    by_contra hgt
    exact hπ i j (Fin.last n) hj hij hlt ⟨h1, h2, by show (π ⟨j.val + 1, hj⟩).val < (π (Fin.last n)).val; omega⟩

private theorem av1234_grows_rule1234 : GrowsByRule AV_1234 rule1234 := by
  classical
  have hdrop : ∀ n (σ : AV_1234 (n + 2)), Avoids1_23_4 (dropRightPerm σ.val) := by
    intro n σ i j k hj hij hjk ⟨h1, h2, h3⟩
    have hsnoc := snocPerm_dropRightPerm σ.val
    set a := σ.val (Fin.last (n + 1))
    have hlt_map : ∀ u v : Fin (n + 1), dropRightPerm σ.val u < dropRightPerm σ.val v →
        σ.val u.castSucc < σ.val v.castSucc := fun u v huv => by
      rw [← hsnoc, snocPerm_castSucc, snocPerm_castSucc]
      exact Fin.succAbove_lt_succAbove_iff.mpr huv
    exact σ.prop i.castSucc j.castSucc k.castSucc (by simp; omega)
      (Fin.castSucc_lt_castSucc_iff.mpr hij) (by simp; exact hjk)
      ⟨hlt_map i j h1, hlt_map j ⟨j.val + 1, hj⟩ h2, hlt_map ⟨j.val + 1, hj⟩ k h3⟩
  have hsnoc_iff : ∀ n (π : Equiv.Perm (Fin (n + 1))), Avoids1_23_4 π →
      ∀ a : Fin (n + 2), Avoids1_23_4 (snocPerm π a) ↔ a.val ≤ min123 π := by
    intro n π hπ a
    rw [le_min123_iff]
    constructor
    · intro hσ
      refine ⟨by omega, fun i j hj hij h1 h2 => ?_⟩
      by_contra hlt
      have h3 : snocPerm π a ⟨j.val + 1, by omega⟩ < snocPerm π a (Fin.last (n + 1)) := by
        have hcast : (⟨j.val + 1, by omega⟩ : Fin (n + 2)) = (⟨j.val + 1, hj⟩ : Fin (n + 1)).castSucc := rfl
        rw [hcast, snocPerm_castSucc, snocPerm_last, succAbove_lt_self_iff]; omega
      exact hσ i.castSucc j.castSucc (Fin.last (n + 1)) (by simp; omega)
        (Fin.castSucc_lt_castSucc_iff.mpr hij) (by simp; omega)
        ⟨by rw [snocPerm_castSucc, snocPerm_castSucc]; exact Fin.succAbove_lt_succAbove_iff.mpr h1,
         by have hcast : (⟨j.castSucc.val + 1, by simp; omega⟩ : Fin (n + 2)) = (⟨j.val + 1, hj⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
            rw [hcast, snocPerm_castSucc, snocPerm_castSucc]; exact Fin.succAbove_lt_succAbove_iff.mpr h2,
         h3⟩
    · rintro ⟨_, hall⟩ i j k hj hij hjk ⟨h1, h2, h3⟩
      have hi_lt : i.val < n + 1 := by have : i.val < j.val := hij; omega
      have hj_lt : j.val < n + 1 := by omega
      have hj1_lt : j.val + 1 < n + 1 := by omega
      let i' : Fin (n + 1) := ⟨i.val, hi_lt⟩
      let j' : Fin (n + 1) := ⟨j.val, hj_lt⟩
      have hi_eq : i = i'.castSucc := Fin.ext rfl
      have hj_eq : j = j'.castSucc := Fin.ext rfl
      have hj1_eq : (⟨j.val + 1, hj⟩ : Fin (n + 2)) = (⟨j'.val + 1, hj1_lt⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
      rw [hi_eq, hj_eq, snocPerm_castSucc, snocPerm_castSucc, Fin.succAbove_lt_succAbove_iff] at h1
      rw [hj1_eq, hj_eq, snocPerm_castSucc, snocPerm_castSucc, Fin.succAbove_lt_succAbove_iff] at h2
      by_cases hk_lt : k.val < n + 1
      · let k' : Fin (n + 1) := ⟨k.val, hk_lt⟩
        have hk_eq : k = k'.castSucc := Fin.ext rfl
        rw [hj1_eq, hk_eq, snocPerm_castSucc, snocPerm_castSucc, Fin.succAbove_lt_succAbove_iff] at h3
        exact hπ i' j' k' hj1_lt hij hjk ⟨h1, h2, h3⟩
      · have hk_eq : k = Fin.last (n + 1) := Fin.ext (by simp; omega)
        rw [hj1_eq, hk_eq, snocPerm_castSucc, snocPerm_last, succAbove_lt_self_iff] at h3
        have hle := hall i' j' hj1_lt hij h1 h2
        omega
  have hmin_snoc : ∀ n (π : Equiv.Perm (Fin (n + 1))), Avoids1_23_4 π →
      ∀ a : Fin (n + 2), a.val ≤ min123 π →
      min123 (snocPerm π a) =
        if (π (Fin.last n)).val = 0 ∨ a.val ≤ (π (Fin.last n)).val then min123 π + 1 else a.val := by
    intro n π hπ a ha
    have hge_last := min123_ge_last π hπ
    apply le_antisymm
    · split_ifs with hcond
      · -- Show `min123 (snocPerm π a) ≤ min123 π + 1`
        by_cases hfull : min123 π = n + 1
        · rw [hfull]; exact min123_le _
        · -- There exists a 1-23 witness attaining `min123 π`
          have hlt : ¬ (min123 π + 1 ≤ min123 π) := by omega
          rw [le_min123_iff] at hlt
          push Not at hlt
          obtain ⟨i, j, hj, hij, h1, h2, hval_lt⟩ := hlt (by have := min123_le π; omega)
          have hval_ge : min123 π ≤ (π ⟨j.val + 1, hj⟩).val := (le_min123_iff π (min123 π)).mp le_rfl |>.2 i j hj hij h1 h2
          have hval_eq : (π ⟨j.val + 1, hj⟩).val = min123 π := by omega
          have hle_snoc := (le_min123_iff (snocPerm π a) (min123 (snocPerm π a))).mp le_rfl |>.2
            i.castSucc j.castSucc (by simp; omega) (Fin.castSucc_lt_castSucc_iff.mpr hij)
            (by rw [snocPerm_castSucc, snocPerm_castSucc]; exact Fin.succAbove_lt_succAbove_iff.mpr h1)
            (by have hc : (⟨j.castSucc.val + 1, by simp; omega⟩ : Fin (n + 2)) = (⟨j.val + 1, hj⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
                rw [hc, snocPerm_castSucc, snocPerm_castSucc]; exact Fin.succAbove_lt_succAbove_iff.mpr h2)
          have hc : (⟨j.castSucc.val + 1, by simp; omega⟩ : Fin (n + 2)) = (⟨j.val + 1, hj⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
          rw [hc, snocPerm_castSucc, succAbove_val, if_neg (by omega), hval_eq] at hle_snoc
          exact hle_snoc
      · push Not at hcond
        obtain ⟨hpos, hlt_a⟩ := hcond
        let i0 : Fin (n + 1) := π.symm ⟨0, Nat.zero_lt_succ n⟩
        have hi0_lt : i0 < Fin.last n := by
          by_contra hge
          have hlastv : (Fin.last n).val = n := Fin.val_last n
          have hEq : i0 = Fin.last n := Fin.ext (by have := i0.isLt; have : ¬ i0.val < (Fin.last n).val := hge; omega)
          have := congrArg (fun x => (π x).val) hEq
          rw [show π i0 = ⟨0, Nat.zero_lt_succ n⟩ from π.apply_symm_apply _] at this
          dsimp only at this; omega
        have h1 : snocPerm π a i0.castSucc < snocPerm π a (Fin.last n).castSucc := by
          rw [snocPerm_castSucc, snocPerm_castSucc, Fin.succAbove_lt_succAbove_iff]
          show (π i0).val < (π (Fin.last n)).val
          rw [show π i0 = ⟨0, Nat.zero_lt_succ n⟩ from π.apply_symm_apply _]
          dsimp only; omega
        have h2 : snocPerm π a (Fin.last n).castSucc < snocPerm π a (Fin.last (n + 1)) := by
          rw [snocPerm_castSucc, snocPerm_last, succAbove_lt_self_iff]; exact hlt_a
        have hle_snoc := (le_min123_iff (snocPerm π a) (min123 (snocPerm π a))).mp le_rfl |>.2
          i0.castSucc (Fin.last n).castSucc (by simp) (Fin.castSucc_lt_castSucc_iff.mpr hi0_lt) h1
          (by convert h2 using 2; exact Fin.ext (by simp))
        have hlast_eq : (⟨(Fin.last n).castSucc.val + 1, by simp⟩ : Fin (n + 2)) = Fin.last (n + 1) := Fin.ext rfl
        rw [hlast_eq, snocPerm_last] at hle_snoc
        exact hle_snoc
    · rw [le_min123_iff]
      refine ⟨by split_ifs <;> (have := min123_le π; omega), fun i j hj hij h1 h2 => ?_⟩
      by_cases hj1 : j.val + 1 < n + 1
      · let i' : Fin (n + 1) := ⟨i.val, by have : i.val < j.val := hij; omega⟩
        let j' : Fin (n + 1) := ⟨j.val, by omega⟩
        have hi_eq : i = i'.castSucc := Fin.ext rfl
        have hj_eq : j = j'.castSucc := Fin.ext rfl
        have hj1_eq : (⟨j.val + 1, hj⟩ : Fin (n + 2)) = (⟨j'.val + 1, hj1⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
        rw [hi_eq, hj_eq, snocPerm_castSucc, snocPerm_castSucc, Fin.succAbove_lt_succAbove_iff] at h1
        rw [hj1_eq, hj_eq, snocPerm_castSucc, snocPerm_castSucc, Fin.succAbove_lt_succAbove_iff] at h2
        have hge := (le_min123_iff π (min123 π)).mp le_rfl |>.2 i' j' hj1 hij h1 h2
        have hnot_lt : ¬ (π ⟨j'.val + 1, hj1⟩).val < a.val := by omega
        rw [hj1_eq, snocPerm_castSucc, succAbove_val, if_neg hnot_lt]
        split_ifs <;> omega
      · have hj_eq : j = (Fin.last n).castSucc := Fin.ext (by simp; omega)
        have hj1_eq : (⟨j.val + 1, hj⟩ : Fin (n + 2)) = Fin.last (n + 1) := Fin.ext (by simp; omega)
        let i' : Fin (n + 1) := ⟨i.val, by have : i.val < j.val := hij; omega⟩
        have hi_eq : i = i'.castSucc := Fin.ext rfl
        rw [hi_eq, hj_eq, snocPerm_castSucc, snocPerm_castSucc, Fin.succAbove_lt_succAbove_iff] at h1
        rw [hj1_eq, hj_eq, snocPerm_castSucc, snocPerm_last, succAbove_lt_self_iff] at h2
        have hpos : (π (Fin.last n)).val ≠ 0 := by
          have : (π i').val < (π (Fin.last n)).val := h1; omega
        rw [hj1_eq, snocPerm_last]
        split_ifs with hcond
        · rcases hcond with h0 | hle
          · exact absurd h0 hpos
          · omega
        · exact le_rfl
  let lbl : ∀ n, AV_1234 (n + 1) → ℕ × ℕ := fun _ π =>
    ((π.val (Fin.last _)).val + 1, min123 π.val - (π.val (Fin.last _)).val)
  let par : ∀ n, AV_1234 (n + 2) → AV_1234 (n + 1) := fun n σ => ⟨dropRightPerm σ.val, hdrop n σ⟩
  have huniq1 : ∀ x y : AV_1234 1, x = y := fun x y => Subtype.ext (Equiv.ext fun i => by
    have := (x.val i).isLt; have := (y.val i).isLt; exact Fin.ext (by omega))
  refine ⟨lbl, par, ?_, huniq1, ?_⟩
  · let π0 : AV_1234 1 := ⟨Equiv.refl _, fun i j _ hj _ => by simp at hj⟩
    refine ⟨π0, ?_, fun y _ => huniq1 y π0⟩
    have hm : min123 π0.val = 1 := le_antisymm (min123_le _)
      ((le_min123_iff π0.val 1).mpr ⟨le_rfl, fun i j hj _ _ _ => by omega⟩)
    simp [lbl, π0, hm, rule1234]
  · intro n π
    have hge_last := min123_ge_last π.val π.prop
    have hle_max := min123_le π.val
    let : Fintype (AV_1234 (n + 2)) := Subtype.fintype _
    let S : Finset (AV_1234 (n + 2)) := Finset.univ.filter fun σ => par n σ = π
    refine ⟨S, fun σ => by simp [S], ?_⟩
    set h := (π.val (Fin.last n)).val + 1
    set k := min123 π.val - (π.val (Fin.last n)).val
    have hhk : h + k = min123 π.val + 1 := by omega
    let mkC (i : Fin (min123 π.val + 1)) : AV_1234 (n + 2) :=
      ⟨snocPerm π.val ⟨i.val, by omega⟩, (hsnoc_iff n π.val π.prop ⟨i.val, by omega⟩).mpr (by dsimp only; omega)⟩
    have hmkC_inj : Function.Injective mkC := by
      intro i1 i2 heq
      have hlast := congrArg (fun σ : AV_1234 (n + 2) => (σ.val (Fin.last (n + 1))).val) heq
      simp only [mkC, snocPerm_last] at hlast
      exact Fin.ext hlast
    have hS_eq : S = (Finset.univ : Finset (Fin (min123 π.val + 1))).image mkC := by
      ext σ
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hpar
        have hpar_v : dropRightPerm σ.val = π.val := congrArg Subtype.val hpar
        have hsnoc_eq : snocPerm π.val (σ.val (Fin.last (n + 1))) = σ.val := by
          rw [← hpar_v]; exact snocPerm_dropRightPerm σ.val
        have hσ' : Avoids1_23_4 (snocPerm π.val (σ.val (Fin.last (n + 1)))) := by
          rw [hsnoc_eq]; exact σ.prop
        have hle_a : (σ.val (Fin.last (n + 1))).val ≤ min123 π.val :=
          (hsnoc_iff n π.val π.prop _).mp hσ'
        exact ⟨⟨(σ.val (Fin.last (n + 1))).val, by omega⟩, Subtype.ext (by simpa [mkC] using hsnoc_eq)⟩
      · rintro ⟨i, rfl⟩
        exact Subtype.ext (dropRightPerm_snocPerm π.val ⟨i.val, by omega⟩)
    rw [hS_eq, Finset.image_val_of_injOn (fun x _ y _ heq => hmkC_inj heq), Multiset.map_map]
    -- Convert Fin (min123 π + 1) to List.range (min123 π + 1)
    have hfin_range : ((Finset.univ : Finset (Fin (min123 π.val + 1))).val.map fun i => lbl (n + 1) (mkC i)) =
        ((List.range (min123 π.val + 1)).attach.map fun t =>
          lbl (n + 1) (mkC ⟨t.val, List.mem_range.mp t.prop⟩) : List (ℕ × ℕ)) := by
      have h1 : (Finset.univ : Finset (Fin (min123 π.val + 1))).val =
          ((List.finRange (min123 π.val + 1) : List (Fin (min123 π.val + 1))) : Multiset _) := rfl
      rw [h1, Multiset.map_coe]
      congr 1
      refine List.ext_getElem (by simp) fun idx h1' h2' => by
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_attach, List.getElem_range, Fin.cast_mk]
    change ((Finset.univ : Finset (Fin (min123 π.val + 1))).val.map fun i => lbl (n + 1) (mkC i)) =
      rule1234.prod (h, k)
    rw [hfin_range]
    simp only [rule1234]
    have hlist_eq : ((List.range (min123 π.val + 1)).attach.map fun t =>
        lbl (n + 1) (mkC ⟨t.val, List.mem_range.mp t.prop⟩)) =
        if h = 1 then
          (List.range (k + 1)).map fun i => (i + 1, k + 1 - i)
        else
          ((List.range h).map fun i => (i + 1, h + k - i)) ++
            (List.range k).map fun i => (h + i + 1, 0) := by
      split_ifs with hh1
      · refine List.ext_getElem (by simp; omega) fun idx hi1 hi2 => ?_
        have hidx : idx < min123 π.val + 1 := by simpa using hi1
        simp only [List.getElem_map, List.getElem_attach, List.getElem_range, lbl, mkC, snocPerm_last]
        rw [hmin_snoc n π.val π.prop ⟨idx, by omega⟩ (by dsimp only; omega), if_pos (Or.inl (by omega))]
        exact Prod.ext rfl (by omega)
      · refine List.ext_getElem (by simp; omega) fun idx hi1 hi2 => ?_
        have hidx : idx < min123 π.val + 1 := by simpa using hi1
        simp only [List.getElem_map, List.getElem_attach, List.getElem_range, lbl, mkC, snocPerm_last]
        rw [hmin_snoc n π.val π.prop ⟨idx, by omega⟩ (by dsimp only; omega)]
        by_cases hlt : idx < h
        · rw [if_pos (Or.inr (by dsimp only; omega)), List.getElem_append_left (by simp; omega),
              List.getElem_map, List.getElem_range]
          exact Prod.ext rfl (by omega)
        · rw [if_neg (by dsimp only; omega), List.getElem_append_right (by simp; omega),
              List.getElem_map, List.getElem_range]
          simp only [List.length_map, List.length_range]
          exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    rw [hlist_eq]
    split_ifs <;> rfl

/-! ### Part 4A: Section 8 — Steady Paths, `Ω_steady`, Prop 19, and `SteadyPath ≃ AV_1342` -/

private lemma pathPos_zero (P : List PathStep) : pathPos P 0 = (0, 0) := rfl

private lemma pathPos_append_left (P Q : List PathStep) {k : ℕ} (hk : k ≤ P.length) :
    pathPos (P ++ Q) k = pathPos P k := by
  simp [pathPos, List.take_append_of_le_length hk]

private lemma pathPos_append_right (P Q : List PathStep) (k : ℕ) :
    pathPos (P ++ Q) (P.length + k) =
      ((pathPos P P.length).1 + (pathPos Q k).1, (pathPos P P.length).2 + (pathPos Q k).2) := by
  simp [pathPos, List.take_append, List.take_of_length_le (Nat.le_add_right P.length k), List.map_append, List.sum_append]

private lemma pathPos_succ (P : List PathStep) {k : ℕ} (hk : k < P.length) :
    pathPos P (k + 1) = ((pathPos P k).1 + stepDx P[k], (pathPos P k).2 + stepDy P[k]) := by
  simp only [pathPos, List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]

private lemma pathPos_add_eq_two_count_U (P : List PathStep) (k : ℕ) :
    (pathPos P k).1 + (pathPos P k).2 = 2 * (((P.take k).count .U : ℕ) : ℤ) := by
  have hgen : ∀ L : List PathStep,
      (L.map stepDx).sum + (L.map stepDy).sum = 2 * ((L.count .U : ℕ) : ℤ) := by
    intro L; induction L with
    | nil => simp
    | cons s L ih =>
      simp only [List.map_cons, List.sum_cons, List.count_cons]
      cases s <;> simp [stepDx, stepDy] <;> omega
  exact hgen (P.take k)

private lemma pathPos_sub_eq_two_diff (P : List PathStep) (k : ℕ) :
    (pathPos P k).1 - (pathPos P k).2 =
      2 * (((P.take k).count .D : ℕ) : ℤ) - 2 * (((P.take k).count .W : ℕ) : ℤ) := by
  have hgen : ∀ L : List PathStep,
      (L.map stepDx).sum - (L.map stepDy).sum =
        2 * ((L.count .D : ℕ) : ℤ) - 2 * ((L.count .W : ℕ) : ℤ) := by
    intro L; induction L with
    | nil => simp
    | cons s L ih =>
      simp only [List.map_cons, List.sum_cons, List.count_cons]
      cases s <;> simp [stepDx, stepDy] <;> omega
  exact hgen (P.take k)

private lemma steadyPath_count_U {n : ℕ} {P : List PathStep} (hP : IsSteadyPath n P) :
    P.count .U = n := by
  have h := pathPos_add_eq_two_count_U P P.length
  rw [hP.1, List.take_length] at h
  dsimp only at h
  omega

/-- Up-step distance encoding of steady paths: `d_r = (x_r - y_r) / 2` for `0 ≤ r < n`. -/
private def IsSteadyUpSeq {n : ℕ} (d : InvSeq n) : Prop :=
  ∀ (r : ℕ) (hr : r + 1 < n), d.val ⟨r + 1, hr⟩ ≤ d.val ⟨r, by omega⟩ →
    ∀ (l : ℕ) (hl : l < n), r + 1 < l → d.val ⟨r + 1, hr⟩ ≤ d.val ⟨l, hl⟩

private abbrev SteadyUpSeq (n : ℕ) : Type := { d : InvSeq n // IsSteadyUpSeq d }

private def dwBlock (a b : ℕ) : List PathStep :=
  if a ≤ b then List.replicate (b - a) .D else List.replicate (a - b) .W

private lemma dwBlock_pos (a b : ℕ) (k : ℕ) (hk : k ≤ (dwBlock a b).length) :
    (pathPos (dwBlock a b) k).1 + (pathPos (dwBlock a b) k).2 = 0 ∧
    (pathPos (dwBlock a b) k).1 - (pathPos (dwBlock a b) k).2 =
      if a ≤ b then 2 * (k : ℤ) else -(2 * (k : ℤ)) := by
  unfold dwBlock at hk ⊢
  split_ifs at hk ⊢ with hab
  · simp only [List.length_replicate] at hk
    have htake : (List.replicate (b - a) PathStep.D).take k = List.replicate k PathStep.D := by
      rw [List.take_replicate, Nat.min_eq_left hk]
    simp only [pathPos, htake, List.map_replicate, List.sum_replicate, nsmul_eq_mul, stepDx, stepDy]
    omega
  · simp only [List.length_replicate] at hk
    have htake : (List.replicate (a - b) PathStep.W).take k = List.replicate k PathStep.W := by
      rw [List.take_replicate, Nat.min_eq_left hk]
    simp only [pathPos, htake, List.map_replicate, List.sum_replicate, nsmul_eq_mul, stepDx, stepDy]
    omega

private lemma dwBlock_full (a b : ℕ) :
    (pathPos (dwBlock a b) (dwBlock a b).length).1 = (b : ℤ) - (a : ℤ) ∧
    (pathPos (dwBlock a b) (dwBlock a b).length).2 = (a : ℤ) - (b : ℤ) := by
  have h := dwBlock_pos a b (dwBlock a b).length le_rfl
  unfold dwBlock at h ⊢
  split_ifs at h ⊢ with hab
  · simp only [List.length_replicate] at h ⊢; omega
  · simp only [List.length_replicate] at h ⊢; omega

private lemma dwBlock_count_U (a b : ℕ) : (dwBlock a b).count .U = 0 := by
  unfold dwBlock; split_ifs <;> simp [List.count_replicate]

private def prefixOfUpSeq {n : ℕ} (d : InvSeq n) : ∀ k, k ≤ n → List PathStep
  | 0, _ => []
  | 1, _ => [.U]
  | k + 2, h => prefixOfUpSeq d (k + 1) (by omega) ++ dwBlock (d.val ⟨k, by omega⟩) (d.val ⟨k + 1, by omega⟩) ++ [.U]

private def pathOfUpSeq {n : ℕ} (hn : 1 ≤ n) (d : InvSeq n) : List PathStep :=
  prefixOfUpSeq d n le_rfl ++ List.replicate (n - d.val ⟨n - 1, by omega⟩) .D

private lemma prefixOfUpSeq_end {n : ℕ} (d : InvSeq n) : ∀ k (hk : 1 ≤ k) (hkn : k ≤ n),
    pathPos (prefixOfUpSeq d k hkn) (prefixOfUpSeq d k hkn).length =
      ((k : ℤ) + (d.val ⟨k - 1, by omega⟩ : ℤ), (k : ℤ) - (d.val ⟨k - 1, by omega⟩ : ℤ)) := by
  intro k; induction k with
  | zero => intro hk; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ hkn
      have hd0 : d.val ⟨0, by omega⟩ = 0 := by have := d.prop ⟨0, by omega⟩; dsimp only at this; omega
      simp [prefixOfUpSeq, pathPos, stepDx, stepDy, hd0]
    | succ r =>
      intro _ hkn
      simp only [prefixOfUpSeq, List.append_assoc]
      have h1 := ih (by omega) (by omega)
      have h2 := dwBlock_full (d.val ⟨r, by omega⟩) (d.val ⟨r + 1, by omega⟩)
      rw [List.length_append, pathPos_append_right, List.length_append, pathPos_append_right, h1]
      dsimp only
      rw [h2.1, h2.2]
      simp only [pathPos, List.take_length, List.map_singleton, List.sum_singleton, stepDx, stepDy]
      ext <;> dsimp only <;> push_cast <;> omega

private lemma prefixOfUpSeq_count_U {n : ℕ} (d : InvSeq n) : ∀ k (hkn : k ≤ n),
    (prefixOfUpSeq d k hkn).count .U = k := by
  intro k; induction k with
  | zero => intro _; simp [prefixOfUpSeq]
  | succ m ih =>
    cases m with
    | zero => intro _; simp [prefixOfUpSeq]
    | succ r =>
      intro hkn
      simp only [prefixOfUpSeq, List.count_append, ih (by omega), dwBlock_count_U, List.count_singleton]
      simp

private lemma prefixOfUpSeq_cone_and_noDW {n : ℕ} (d : InvSeq n) : ∀ k (_hk : 1 ≤ k) (hkn : k ≤ n),
    let P := prefixOfUpSeq d k hkn
    (∀ j ≤ P.length, 0 ≤ (pathPos P j).2 ∧ (pathPos P j).2 ≤ (pathPos P j).1) ∧
    (∀ i (hi : i + 1 < P.length),
      ¬ (P[i] = .W ∧ P[i + 1] = .D) ∧ ¬ (P[i] = .D ∧ P[i + 1] = .W)) ∧
    (P.getLast? = some .U) := by
  intro k; induction k with
  | zero => intro hk; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ hkn
      refine ⟨fun j hj => ?_, fun i hi => by simp [prefixOfUpSeq] at hi, by simp [prefixOfUpSeq]⟩
      simp only [prefixOfUpSeq, List.length_singleton] at hj
      interval_cases j <;> simp [prefixOfUpSeq, pathPos, stepDx, stepDy]
    | succ r =>
      intro _ hkn
      obtain ⟨hcone, hnodw, hlast⟩ := ih (by omega) (by omega)
      set P1 := prefixOfUpSeq d (r + 1) (by omega)
      set a := d.val ⟨r, by omega⟩
      set b := d.val ⟨r + 1, by omega⟩
      set B := dwBlock a b
      have ha : a ≤ r := d.prop ⟨r, by omega⟩
      have hb : b ≤ r + 1 := d.prop ⟨r + 1, by omega⟩
      have hP1end := prefixOfUpSeq_end d (r + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hP1end
      change (∀ j ≤ (P1 ++ B ++ [PathStep.U]).length,
          0 ≤ (pathPos (P1 ++ B ++ [PathStep.U]) j).2 ∧
          (pathPos (P1 ++ B ++ [PathStep.U]) j).2 ≤ (pathPos (P1 ++ B ++ [PathStep.U]) j).1) ∧
        (∀ i (hi : i + 1 < (P1 ++ B ++ [PathStep.U]).length),
          ¬ ((P1 ++ B ++ [PathStep.U])[i] = PathStep.W ∧ (P1 ++ B ++ [PathStep.U])[i + 1] = PathStep.D) ∧
          ¬ ((P1 ++ B ++ [PathStep.U])[i] = PathStep.D ∧ (P1 ++ B ++ [PathStep.U])[i + 1] = PathStep.W)) ∧
        (P1 ++ B ++ [PathStep.U]).getLast? = some PathStep.U
      refine ⟨?_, ?_, by simp⟩
      · intro j hj
        by_cases hj1 : j ≤ P1.length
        · rw [List.append_assoc, pathPos_append_left P1 (B ++ [PathStep.U]) hj1]
          exact hcone j hj1
        · by_cases hj2 : j ≤ (P1 ++ B).length
          · rw [pathPos_append_left (P1 ++ B) [PathStep.U] hj2]
            have hrem : j - P1.length ≤ B.length := by simp at hj2; omega
            rw [show j = P1.length + (j - P1.length) by omega, pathPos_append_right, hP1end]
            have hB : (pathPos B (j - P1.length)).1 + (pathPos B (j - P1.length)).2 = 0 ∧
                (pathPos B (j - P1.length)).1 - (pathPos B (j - P1.length)).2 =
                  if a ≤ b then 2 * ((j - P1.length : ℕ) : ℤ) else -(2 * ((j - P1.length : ℕ) : ℤ)) :=
              dwBlock_pos a b (j - P1.length) hrem
            have hblen : B.length = if a ≤ b then b - a else a - b := by unfold B dwBlock; split_ifs <;> simp
            dsimp only
            split_ifs at hB hblen with hab <;> omega
          · have hjeq : j = (P1 ++ B ++ [PathStep.U]).length := by simp at hj hj2 ⊢; omega
            rw [hjeq]
            have hend := prefixOfUpSeq_end d (r + 2) (by omega) hkn
            have hidx : (⟨r + 2 - 1, by omega⟩ : Fin n) = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hidx] at hend
            change 0 ≤ (pathPos (prefixOfUpSeq d (r + 2) hkn) (prefixOfUpSeq d (r + 2) hkn).length).2 ∧
              (pathPos (prefixOfUpSeq d (r + 2) hkn) (prefixOfUpSeq d (r + 2) hkn).length).2 ≤
              (pathPos (prefixOfUpSeq d (r + 2) hkn) (prefixOfUpSeq d (r + 2) hkn).length).1
            rw [hend]; dsimp only; omega
      · intro i hi
        have hP1ne : P1 ≠ [] := by intro h; rw [h] at hlast; simp at hlast
        have hP1last : P1[P1.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hP1ne) Nat.zero_lt_one) = PathStep.U := by
          rw [List.getLast?_eq_getElem?] at hlast
          simpa [List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hP1ne) Nat.zero_lt_one)] using hlast
        by_cases hi1 : i + 1 < P1.length
        · have h1 : (P1 ++ B ++ [PathStep.U])[i]'(by omega) = P1[i]'(by omega) := by
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
          have h2 : (P1 ++ B ++ [PathStep.U])[i + 1]'hi = P1[i + 1]'hi1 := by
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi1]
          rw [h1, h2]; exact hnodw i hi1
        · by_cases hi2 : i + 1 = P1.length
          · have hPi : (P1 ++ B ++ [PathStep.U])[i]'(by omega) = PathStep.U := by
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
              convert hP1last using 2; omega
            rw [hPi]; simp
          · by_cases hi3 : i + 1 < (P1 ++ B).length
            · have hi_ge : P1.length ≤ i := by omega
              rw [List.getElem_append_left (by omega), List.getElem_append_left hi3,
                  List.getElem_append_right hi_ge, List.getElem_append_right (by omega)]
              unfold B dwBlock
              split_ifs <;> simp
            · have hPi1 : (P1 ++ B ++ [PathStep.U])[i + 1]'hi = PathStep.U := by
                rw [List.getElem_append_right (by omega)]
                have hlen : i + 1 - (P1 ++ B).length = 0 := by simp at hi hi3 ⊢; omega
                simp only [hlen, List.getElem_singleton]
              rw [hPi1]; simp

/-- For a prefix `prefixOfUpSeq d k`, `x - y` at step `j` (after `U_m` for `m < k`) is bounded below by `2 * min_{l ≥ m} d_l`. -/
private lemma pathOfUpSeq_isSteady {n : ℕ} (hn : 1 ≤ n) (d : SteadyUpSeq n) :
    IsSteadyPath n (pathOfUpSeq hn d.val) := by
  unfold pathOfUpSeq
  set P1 := prefixOfUpSeq d.val n le_rfl
  set Dtail := List.replicate (n - d.val.val ⟨n - 1, by omega⟩) PathStep.D
  have hP1end : pathPos P1 P1.length = ((n : ℤ) + (d.val.val ⟨n - 1, by omega⟩ : ℤ), (n : ℤ) - (d.val.val ⟨n - 1, by omega⟩ : ℤ)) :=
    prefixOfUpSeq_end d.val n hn le_rfl
  obtain ⟨hcone1, hnodw1, hlast1⟩ := prefixOfUpSeq_cone_and_noDW d.val n hn le_rfl
  change ∀ j ≤ P1.length, 0 ≤ (pathPos P1 j).2 ∧ (pathPos P1 j).2 ≤ (pathPos P1 j).1 at hcone1
  change ∀ i (hi : i + 1 < P1.length), ¬ (P1[i] = .W ∧ P1[i + 1] = .D) ∧ ¬ (P1[i] = .D ∧ P1[i + 1] = .W) at hnodw1
  change P1.getLast? = some .U at hlast1
  have hdlast : d.val.val ⟨n - 1, by omega⟩ ≤ n - 1 := d.val.prop ⟨n - 1, by omega⟩
  have hDpos : ∀ j ≤ Dtail.length, pathPos Dtail j = ((j : ℤ), -(j : ℤ)) := by
    intro j hj
    simp only [Dtail, List.length_replicate] at hj
    have htake : Dtail.take j = List.replicate j PathStep.D := by
      simp [Dtail, List.take_replicate, Nat.min_eq_left hj]
    simp only [pathPos, htake, List.map_replicate, List.sum_replicate, nsmul_eq_mul, stepDx, stepDy]
    ext <;> dsimp only <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Endpoint `(2n, 0)`
    rw [List.length_append, pathPos_append_right, hP1end, hDpos Dtail.length le_rfl]
    simp only [Dtail, List.length_replicate]
    ext <;> dsimp only <;> omega
  · -- Cone `0 ≤ y ≤ x`
    intro k hk
    by_cases hk1 : k ≤ P1.length
    · rw [pathPos_append_left P1 Dtail hk1]; exact hcone1 k hk1
    · have hrem : k - P1.length ≤ Dtail.length := by rw [List.length_append] at hk; omega
      rw [show k = P1.length + (k - P1.length) by omega, pathPos_append_right, hP1end, hDpos _ hrem]
      simp only [Dtail, List.length_replicate] at hrem
      dsimp only; omega
  · -- No `WD` or `DW`
    intro i hi
    have hP1ne : P1 ≠ [] := by intro h; rw [h] at hlast1; simp at hlast1
    have hP1last : P1[P1.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hP1ne) Nat.zero_lt_one) = .U := by
      rw [List.getLast?_eq_getElem?] at hlast1
      simpa [List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_of_ne_nil hP1ne) Nat.zero_lt_one)] using hlast1
    by_cases hi1 : i + 1 < P1.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
      exact hnodw1 i hi1
    · by_cases hi2 : i + 1 = P1.length
      · have hPi : (P1 ++ Dtail)[i] = .U := by
          rw [List.getElem_append_left (by omega)]
          convert hP1last using 2; omega
        simp [hPi]
      · have hi_ge : P1.length ≤ i := by omega
        have hPi : (P1 ++ Dtail)[i] = .D := by
          rw [List.getElem_append_right hi_ge]; simp [Dtail]
        have hPi1 : (P1 ++ Dtail)[i + 1] = .D := by
          rw [List.getElem_append_right (by omega)]; simp [Dtail]
        simp [hPi, hPi1]
  · -- `(S1)` and `(S2)`: whenever `P[i] ∈ {U, W}` and `P[i+1] = U`, every `k ≥ i + 1` has `x_k - y_k ≥ x_{i+1} - y_{i+1}`!
    -- Prove generally for `prefixOfUpSeq d.val m hm` by induction on `m`!
    have hlow : ∀ (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (t : ℕ) (ht : t < m),
        (∀ l (hl : l < m), l ≥ t → d.val.val ⟨t, by omega⟩ ≤ d.val.val ⟨l, by omega⟩) →
        ∀ j ≤ (prefixOfUpSeq d.val m hmn).length,
          ((prefixOfUpSeq d.val m hmn).take j).count PathStep.U ≥ t + 1 →
          2 * (d.val.val ⟨t, by omega⟩ : ℤ) ≤
            (pathPos (prefixOfUpSeq d.val m hmn) j).1 - (pathPos (prefixOfUpSeq d.val m hmn) j).2 := by
      intro m; induction m with
      | zero => intro hm; omega
      | succ r ih =>
        intro _ hmn t ht hge j hj hcnt
        cases r with
        | zero =>
          have ht0 : t = 0 := by omega
          subst ht0
          have hd0 : d.val.val ⟨0, by omega⟩ = 0 := by have := d.val.prop ⟨0, by omega⟩; dsimp only at this; omega
          rw [hd0]; simp only [Nat.cast_zero, mul_zero]
          have hc := (prefixOfUpSeq_cone_and_noDW d.val 1 (by omega) hmn).1 j hj
          change 0 ≤ (pathPos (prefixOfUpSeq d.val (0 + 1) hmn) j).2 ∧
            (pathPos (prefixOfUpSeq d.val (0 + 1) hmn) j).2 ≤ (pathPos (prefixOfUpSeq d.val (0 + 1) hmn) j).1 at hc
          omega
        | succ q =>
          set Q := prefixOfUpSeq d.val (q + 1) (by omega)
          set B := dwBlock (d.val.val ⟨q, by omega⟩) (d.val.val ⟨q + 1, by omega⟩)
          have hdef : prefixOfUpSeq d.val (q + 1 + 1) hmn = Q ++ B ++ [PathStep.U] := rfl
          rw [hdef] at hj hcnt ⊢
          by_cases hj1 : j ≤ Q.length
          · rw [List.append_assoc, pathPos_append_left Q (B ++ [PathStep.U]) hj1]
            have hcnt' : (Q.take j).count PathStep.U ≥ t + 1 := by
              have : (Q ++ B ++ [PathStep.U]).take j = Q.take j := by
                rw [List.append_assoc, List.take_append_of_le_length hj1]
              rwa [this] at hcnt
            have htq : t < q + 1 := by
              have hle := (List.take_sublist j Q).count_le PathStep.U
              have hQc : Q.count PathStep.U = q + 1 := prefixOfUpSeq_count_U d.val (q + 1) (by omega)
              omega
            exact ih (by omega) (by omega) t htq (fun l hl hlt => hge l (by omega) hlt) j hj1 hcnt'
          · by_cases hj2 : j ≤ (Q ++ B).length
            · have hQcnt : Q.count PathStep.U = q + 1 := prefixOfUpSeq_count_U d.val (q + 1) (by omega)
              have hrem : j - Q.length ≤ B.length := by simp at hj2; omega
              have htake : (Q ++ B ++ [PathStep.U]).take j = Q ++ B.take (j - Q.length) := by
                rw [List.take_append_of_le_length hj2, List.take_append, List.take_of_length_le (by omega)]
              have hBcnt : (B.take (j - Q.length)).count PathStep.U = 0 := by
                have hle := (List.take_sublist (j - Q.length) B).count_le PathStep.U
                rw [dwBlock_count_U] at hle; omega
              rw [htake, List.count_append, hQcnt, hBcnt, add_zero] at hcnt
              -- Thus `t ≤ q`, so both `d_q` and `d_{q+1}` are `≥ d_t`!
              have hdq : d.val.val ⟨t, by omega⟩ ≤ d.val.val ⟨q, by omega⟩ := hge q (by omega) (by omega)
              have hdq1 : d.val.val ⟨t, by omega⟩ ≤ d.val.val ⟨q + 1, by omega⟩ := hge (q + 1) (by omega) (by omega)
              have hQend : pathPos Q Q.length = ((q + 1 : ℤ) + (d.val.val ⟨q, by omega⟩ : ℤ), (q + 1 : ℤ) - (d.val.val ⟨q, by omega⟩ : ℤ)) := by
                simpa [Q] using prefixOfUpSeq_end d.val (q + 1) (by omega) (by omega)
              rw [pathPos_append_left (Q ++ B) [PathStep.U] hj2, show j = Q.length + (j - Q.length) by omega,
                  pathPos_append_right, hQend]
              have hBpos : (pathPos B (j - Q.length)).1 + (pathPos B (j - Q.length)).2 = 0 ∧
                  (pathPos B (j - Q.length)).1 - (pathPos B (j - Q.length)).2 =
                    if d.val.val ⟨q, by omega⟩ ≤ d.val.val ⟨q + 1, by omega⟩ then
                      2 * ((j - Q.length : ℕ) : ℤ)
                    else -(2 * ((j - Q.length : ℕ) : ℤ)) :=
                dwBlock_pos (d.val.val ⟨q, by omega⟩) (d.val.val ⟨q + 1, by omega⟩) (j - Q.length) hrem
              have hblen : B.length = if d.val.val ⟨q, by omega⟩ ≤ d.val.val ⟨q + 1, by omega⟩ then
                  d.val.val ⟨q + 1, by omega⟩ - d.val.val ⟨q, by omega⟩
                else d.val.val ⟨q, by omega⟩ - d.val.val ⟨q + 1, by omega⟩ := by
                unfold B dwBlock; split_ifs <;> simp
              dsimp only
              split_ifs at hBpos hblen <;> omega
            · have hjeq : j = (Q ++ B ++ [PathStep.U]).length := by simp at hj hj2 ⊢; omega
              rw [hjeq, ← hdef]
              have hend := prefixOfUpSeq_end d.val (q + 2) (by omega) hmn
              have hidx : (⟨q + 2 - 1, by omega⟩ : Fin n) = ⟨q + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hidx] at hend
              rw [hend]; dsimp only
              have hge1 := hge (q + 1) (by omega) (by omega)
              omega
    -- Also characterize every `i` with `P[i] ∈ {U, W}` and `P[i+1] = U` in `prefixOfUpSeq d.val m hmn`:
    have hUW : ∀ (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (i : ℕ) (hi : i + 1 < (prefixOfUpSeq d.val m hmn).length),
        ((prefixOfUpSeq d.val m hmn)[i] = .U ∨ (prefixOfUpSeq d.val m hmn)[i] = .W) →
        (prefixOfUpSeq d.val m hmn)[i + 1] = .U →
        ∃ (r : ℕ) (hr : r + 1 < m),
          ((prefixOfUpSeq d.val m hmn).take (i + 1)).count .U = r + 1 ∧
          d.val.val ⟨r + 1, by omega⟩ ≤ d.val.val ⟨r, by omega⟩ ∧
          (pathPos (prefixOfUpSeq d.val m hmn) (i + 1)).1 - (pathPos (prefixOfUpSeq d.val m hmn) (i + 1)).2 =
            2 * (d.val.val ⟨r + 1, by omega⟩ : ℤ) := by
      intro m; induction m with
      | zero => intro hm; omega
      | succ r ih =>
        intro _ hmn i hi hPi hPi1
        cases r with
        | zero => simp [prefixOfUpSeq] at hi
        | succ q =>
          set Q := prefixOfUpSeq d.val (q + 1) (by omega)
          set B := dwBlock (d.val.val ⟨q, by omega⟩) (d.val.val ⟨q + 1, by omega⟩)
          change i + 1 < (Q ++ B ++ [PathStep.U]).length at hi
          change (Q ++ B ++ [PathStep.U])[i] = PathStep.U ∨ (Q ++ B ++ [PathStep.U])[i] = PathStep.W at hPi
          change (Q ++ B ++ [PathStep.U])[i + 1] = PathStep.U at hPi1
          change ∃ (r : ℕ) (hr : r + 1 < q + 1 + 1),
            ((Q ++ B ++ [PathStep.U]).take (i + 1)).count PathStep.U = r + 1 ∧
            d.val.val ⟨r + 1, by omega⟩ ≤ d.val.val ⟨r, by omega⟩ ∧
            (pathPos (Q ++ B ++ [PathStep.U]) (i + 1)).1 - (pathPos (Q ++ B ++ [PathStep.U]) (i + 1)).2 =
              2 * (d.val.val ⟨r + 1, by omega⟩ : ℤ)
          by_cases hi1 : i + 1 < Q.length
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)] at hPi
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi1] at hPi1
            obtain ⟨t, ht, hcnt, hle, hdiff⟩ := ih (by omega) (by omega) i hi1 hPi hPi1
            refine ⟨t, by omega, ?_, hle, ?_⟩
            · rw [List.append_assoc, List.take_append_of_le_length (by omega)]; exact hcnt
            · rw [List.append_assoc, pathPos_append_left Q (B ++ [PathStep.U]) (by omega)]; exact hdiff
          · -- Since `P[i+1] = U` and `B` has NO `U`s, `i + 1` MUST be the final `.U` at index `(Q ++ B).length`!
            have hi_end : i + 1 = (Q ++ B).length := by
              by_contra hne
              have hlt : i + 1 < (Q ++ B).length := by
                simp only [List.length_append, List.length_singleton] at hi hne ⊢; omega
              have hBget : (Q ++ B ++ [PathStep.U])[i + 1]'hi = B[i + 1 - Q.length]'(by simp at hlt; omega) := by
                rw [List.getElem_append_left hlt, List.getElem_append_right (by omega)]
              rw [hBget] at hPi1
              unfold B dwBlock at hPi1; split_ifs at hPi1 <;> simp at hPi1
            -- Show `d (q + 1) ≤ d q` (if `d q < d (q + 1)`, then `B` ends in `.D`, contradicting `hPi`!)
            have hdle : d.val.val ⟨q + 1, by omega⟩ ≤ d.val.val ⟨q, by omega⟩ := by
              by_contra hgt
              have hBeq : B = List.replicate (d.val.val ⟨q + 1, by omega⟩ - d.val.val ⟨q, by omega⟩) PathStep.D := by
                unfold B dwBlock; exact if_pos (by omega)
              have hBlen : 0 < B.length := by rw [hBeq, List.length_replicate]; omega
              have hPiD : (Q ++ B ++ [PathStep.U])[i]'(by omega) = PathStep.D := by
                rw [List.getElem_append_left (by omega), List.getElem_append_right (by simp at hi_end; omega)]
                have hltB : i - Q.length < d.val.val ⟨q + 1, by omega⟩ - d.val.val ⟨q, by omega⟩ := by
                  have hbl : B.length = d.val.val ⟨q + 1, by omega⟩ - d.val.val ⟨q, by omega⟩ := by rw [hBeq, List.length_replicate]
                  simp at hi_end; omega
                have h := congrArg (fun l => l[i - Q.length]?) hBeq
                rw [List.getElem?_eq_getElem (by simp at hi_end; omega), List.getElem?_replicate, if_pos hltB] at h
                exact Option.some.inj h
              rw [hPiD] at hPi; rcases hPi with h | h <;> cases h
            refine ⟨q, by omega, ?_, hdle, ?_⟩
            · rw [hi_end, List.take_append_of_le_length le_rfl, List.take_length,
                  List.count_append, prefixOfUpSeq_count_U d.val (q + 1) (by omega), dwBlock_count_U, add_zero]
            · have hQend : pathPos Q Q.length = ((q + 1 : ℤ) + (d.val.val ⟨q, by omega⟩ : ℤ), (q + 1 : ℤ) - (d.val.val ⟨q, by omega⟩ : ℤ)) := by
                simpa [Q] using prefixOfUpSeq_end d.val (q + 1) (by omega) (by omega)
              rw [hi_end, pathPos_append_left (Q ++ B) [PathStep.U] le_rfl,
                  List.length_append, pathPos_append_right, hQend]
              have hBf := dwBlock_full (d.val.val ⟨q, by omega⟩) (d.val.val ⟨q + 1, by omega⟩)
              change (pathPos B B.length).1 = _ ∧ (pathPos B B.length).2 = _ at hBf
              dsimp only; omega
    -- Now prove (S1)/(S2) on `P1 ++ Dtail`!
    intro i hi hPi hPi1 k hik hkle
    have hi1_lt : i + 1 < P1.length := by
      by_contra hge
      have hPi1D : (P1 ++ Dtail)[i + 1] = .D := by
        rw [List.getElem_append_right (by omega)]; simp [Dtail]
      rw [hPi1D] at hPi1; cases hPi1
    have hPi' : P1[i]'(by omega) = .U ∨ P1[i]'(by omega) = .W := by
      rwa [List.getElem_append_left (by omega)] at hPi
    have hPi1' : P1[i + 1]'hi1_lt = .U := by
      rwa [List.getElem_append_left hi1_lt] at hPi1
    obtain ⟨r, hr, hcnt_i, hdle, hdiff_i⟩ := hUW n hn le_rfl i hi1_lt hPi' hPi1'
    have hge_all : ∀ l (hl : l < n), l ≥ r + 1 → d.val.val ⟨r + 1, hr⟩ ≤ d.val.val ⟨l, hl⟩ := by
      intro l hl hlr
      by_cases heq : l = r + 1
      · subst heq; exact le_rfl
      · exact d.prop r hr hdle l hl (by omega)
    rw [pathPos_append_left P1 Dtail (by omega), hdiff_i]
    by_cases hkeq : k = i + 1
    · subst hkeq; rw [pathPos_append_left P1 Dtail (by omega), hdiff_i]
    · by_cases hk1 : k ≤ P1.length
      · rw [pathPos_append_left P1 Dtail hk1]
        have hcnt_k : (P1.take k).count .U ≥ r + 1 + 1 := by
          have hsub : (P1.take (i + 2)).Sublist (P1.take k) := List.take_sublist_take_left (by omega)
          have htake2 : P1.take (i + 2) = P1.take (i + 1) ++ [P1[i + 1]'hi1_lt] :=
            List.take_succ_eq_append_getElem hi1_lt
          have hcnt2 : (P1.take (i + 2)).count .U = r + 2 := by
            rw [htake2, List.count_append, hcnt_i, hPi1', List.count_singleton]; simp
          have hle := hsub.count_le PathStep.U
          omega
        exact hlow n hn le_rfl (r + 1) hr hge_all k hk1 hcnt_k
      · have hrem : k - P1.length ≤ Dtail.length := by simp at hkle; omega
        rw [show k = P1.length + (k - P1.length) by omega, pathPos_append_right, hP1end, hDpos _ hrem]
        have hlast_ge := hge_all (n - 1) (by omega) (by omega)
        dsimp only; omega

/-- Helper: a list of `PathStep` with no `U`, no `DW`, and no `WD` is all `D`s or all `W`s. -/
private lemma list_noU_noDW_eq_replicate (L : List PathStep)
    (hnoU : ∀ i (hi : i < L.length), L[i] ≠ .U)
    (hnoDW : ∀ i (hi : i + 1 < L.length),
      ¬ (L[i] = .W ∧ L[i + 1] = .D) ∧ ¬ (L[i] = .D ∧ L[i + 1] = .W)) :
    L = List.replicate L.length .D ∨ L = List.replicate L.length .W := by
  induction L with
  | nil => left; rfl
  | cons s L ih =>
    have hs : s = .D ∨ s = .W := by
      cases hs' : s with
      | U => exact absurd hs' (hnoU 0 (by simp))
      | D => left; rfl
      | W => right; rfl
    have hih := ih (fun i hi => by have h := hnoU (i + 1) (by simp; omega); simpa only [List.getElem_cons_succ] using h)
      (fun i hi => by have h := hnoDW (i + 1) (by simp; omega); simpa only [List.getElem_cons_succ] using h)
    cases L with
    | nil =>
      rcases hs with rfl | rfl
      · left; rfl
      · right; rfl
    | cons t L' =>
      have hadj := hnoDW 0 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hadj
      rcases hs with rfl | rfl
      · left
        rcases hih with hD | hW
        · rw [List.length_cons, List.replicate_succ]; exact congrArg (PathStep.D :: ·) hD
        · have ht : t = .W := by
            have := congrArg (fun l => l[0]?) hW
            simp at this; exact this
          exact absurd ⟨rfl, ht⟩ hadj.2
      · right
        rcases hih with hD | hW
        · have ht : t = .D := by
            have := congrArg (fun l => l[0]?) hD
            simp at this; exact this
          exact absurd ⟨rfl, ht⟩ hadj.1
        · rw [List.length_cons, List.replicate_succ]; exact congrArg (PathStep.W :: ·) hW

private lemma count_eq_card_filter_fin (L : List PathStep) (s : PathStep) :
    L.count s = ((Finset.univ : Finset (Fin L.length)).filter fun i => L[i.val] = s).card := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.count_cons, ih]
    let S := (Finset.univ : Finset (Fin (a :: L).length)).filter fun i => (a :: L)[i.val] = s
    have hbij : (S.filter fun i => i.val ≠ 0).card =
        ((Finset.univ : Finset (Fin L.length)).filter fun i => L[i.val] = s).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val - 1, by
        have hne := (Finset.mem_filter.mp hi).2; have := i.isLt; simp at this; omega⟩) ?_ ?_ ?_
      · intro i hi
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have hne := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases i with ⟨_ | m, hm⟩
        · exact absurd rfl hne
        · exact h1
      · intro i1 hi1 i2 hi2 h
        have hne1 := (Finset.mem_filter.mp hi1).2
        have hne2 := (Finset.mem_filter.mp hi2).2
        have hv : i1.val - 1 = i2.val - 1 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro j hj
        refine ⟨⟨j.val + 1, by simp⟩, ?_, Fin.ext (by simp)⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, by simp⟩
    have hsplit : S.card = (S.filter fun i => i.val ≠ 0).card + (S.filter fun i => i.val = 0).card := by
      have hdisj : Disjoint (S.filter fun i => i.val ≠ 0) (S.filter fun i => i.val = 0) :=
        Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have h0 : (S.filter fun i => i.val = 0).card = if a == s then 1 else 0 := by
      by_cases has : a = s
      · subst has
        have : (S.filter fun i => i.val = 0) = {⟨0, by simp⟩} := by
          ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          constructor
          · rintro ⟨_, h0⟩; exact h0
          · intro h0; exact ⟨by simp [h0], h0⟩
        rw [this, Finset.card_singleton]; simp
      · have : (S.filter fun i => i.val = 0) = ∅ := by
          ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hget, h0⟩; simp [h0] at hget; exact has hget
        rw [this, Finset.card_empty, beq_false_of_ne has]; simp
    change _ = S.card
    rw [hsplit, hbij, h0]

private noncomputable def upSeqOfPath {n : ℕ} (_hn : 1 ≤ n) (P : SteadyPath n) : SteadyUpSeq n := by
  classical
  let Uset : Finset (Fin P.val.length) := Finset.univ.filter fun i => P.val[i.val] = .U
  have hUcard : Uset.card = n := by
    rw [← count_eq_card_filter_fin P.val .U]; exact steadyPath_count_U P.prop
  let uPos : Fin n ↪o Fin P.val.length := Uset.orderEmbOfFin hUcard
  have huPos_U : ∀ r : Fin n, P.val[(uPos r).val] = .U := fun r =>
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Uset hUcard r)).2
  have huPos_cnt : ∀ r : Fin n, (P.val.take (uPos r).val).count .U = r.val := fun r => by
    rw [count_eq_card_filter_fin]
    have hlen : (P.val.take (uPos r).val).length = (uPos r).val := List.length_take_of_le (le_of_lt (uPos r).isLt)
    have hmem_range : ∀ x : Fin P.val.length, x ∈ Uset → x ∈ Set.range uPos := fun x hx => by
      have hx' : x ∈ (Uset : Set (Fin P.val.length)) := hx
      rwa [← Finset.range_orderEmbOfFin Uset hUcard] at hx'
    rw [← Finset.card_range r.val]
    refine Finset.card_bij (fun (i : Fin (P.val.take (uPos r).val).length) hi =>
      ((Set.mem_range.mp (hmem_range ⟨i.val, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h1 := (Finset.mem_filter.mp hi).2; rwa [List.getElem_take] at h1⟩))).choose).val) ?_ ?_ ?_
    · intro i hi
      have hidx_mem : (⟨i.val, by omega⟩ : Fin P.val.length) ∈ Uset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h1 := (Finset.mem_filter.mp hi).2; rwa [List.getElem_take] at h1⟩
      have hspec := (Set.mem_range.mp (hmem_range _ hidx_mem)).choose_spec
      have hlt : (Set.mem_range.mp (hmem_range _ hidx_mem)).choose < r := by
        rw [← uPos.lt_iff_lt, hspec]; show i.val < (uPos r).val; omega
      exact Finset.mem_range.mpr hlt
    · intro i1 hi1 i2 hi2 heq
      have hm1 : (⟨i1.val, by omega⟩ : Fin P.val.length) ∈ Uset :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi1).2; rwa [List.getElem_take] at this⟩
      have hm2 : (⟨i2.val, by omega⟩ : Fin P.val.length) ∈ Uset :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi2).2; rwa [List.getElem_take] at this⟩
      have h1 := (Set.mem_range.mp (hmem_range _ hm1)).choose_spec
      have h2 := (Set.mem_range.mp (hmem_range _ hm2)).choose_spec
      have hcheq : (Set.mem_range.mp (hmem_range _ hm1)).choose =
          (Set.mem_range.mp (hmem_range _ hm2)).choose := Fin.ext heq
      have : (⟨i1.val, by omega⟩ : Fin P.val.length) = ⟨i2.val, by omega⟩ := by
        rw [← h1, ← h2, hcheq]
      exact Fin.ext (congrArg (Fin.val (n := P.val.length)) this)
    · intro t ht
      have htr : t < r.val := Finset.mem_range.mp ht
      let tf : Fin n := ⟨t, by omega⟩
      have hlt : (uPos tf).val < (uPos r).val := uPos.lt_iff_lt.mpr htr
      refine ⟨⟨(uPos tf).val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [List.getElem_take]; exact huPos_U tf
      · have hspec := (Set.mem_range.mp (hmem_range (uPos tf)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huPos_U tf⟩))).choose_spec
        have hch : (Set.mem_range.mp (hmem_range (uPos tf)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huPos_U tf⟩))).choose = tf :=
          uPos.injective hspec
        exact congrArg Fin.val hch
  have hdiff_even : ∀ k ≤ P.val.length, ∃ m : ℕ, (pathPos P.val k).1 - (pathPos P.val k).2 = 2 * (m : ℤ) := by
    intro k hk
    have hcone := P.prop.2.1 k hk
    have hsub := pathPos_sub_eq_two_diff P.val k
    refine ⟨((pathPos P.val k).1 - (pathPos P.val k).2).toNat / 2, ?_⟩
    omega
  let dFun : Fin n → ℕ := fun r => ((pathPos P.val (uPos r).val).1 - (pathPos P.val (uPos r).val).2).toNat / 2
  have hd_two : ∀ r : Fin n, 2 * (dFun r : ℤ) = (pathPos P.val (uPos r).val).1 - (pathPos P.val (uPos r).val).2 := by
    intro r
    obtain ⟨m, hm⟩ := hdiff_even (uPos r).val (le_of_lt (uPos r).isLt)
    dsimp only [dFun]; omega
  have hd_le : ∀ r : Fin n, dFun r ≤ r.val := by
    intro r
    have hadd := pathPos_add_eq_two_count_U P.val (uPos r).val
    rw [huPos_cnt r] at hadd
    have hcone := P.prop.2.1 (uPos r).val (le_of_lt (uPos r).isLt)
    have h2 := hd_two r
    omega
  refine ⟨⟨dFun, hd_le⟩, ?_⟩
  intro r hr hle l hl hrl
  -- Consider the factor strictly between `uPos r` and `uPos (r + 1)`
  let i1 := (uPos ⟨r, by omega⟩).val
  let i2 := (uPos ⟨r + 1, hr⟩).val
  have hi12 : i1 < i2 := uPos.lt_iff_lt.mpr (by show r < r + 1; omega)
  have hpos_i2 : 0 < i2 := by omega
  have hprev_ne_D : P.val[i2 - 1]'(by omega) ≠ .D := by
    intro hD
    let F := (P.val.drop (i1 + 1)).take (i2 - (i1 + 1))
    have hFlen : F.length = i2 - (i1 + 1) := by
      simp only [F, List.length_take, List.length_drop]; omega
    have hFget : ∀ t (ht : t < F.length), F[t] = P.val[i1 + 1 + t]'(by omega) := fun t ht => by
      simp [F, List.getElem_take, List.getElem_drop]
    have hnoU : ∀ t (ht : t < F.length), F[t] ≠ .U := by
      intro t ht hU
      rw [hFget t ht] at hU
      have hmem : (⟨i1 + 1 + t, by omega⟩ : Fin P.val.length) ∈ (Uset : Set (Fin P.val.length)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩
      rw [← Finset.range_orderEmbOfFin Uset hUcard] at hmem
      obtain ⟨q, hq⟩ := Set.mem_range.mp hmem
      have h1 : (⟨r, by omega⟩ : Fin n) < q := uPos.lt_iff_lt.mp (by rw [hq]; show i1 < i1 + 1 + t; omega)
      have h2 : q < ⟨r + 1, hr⟩ := uPos.lt_iff_lt.mp (by rw [hq]; show i1 + 1 + t < i2; omega)
      have : r < q.val := h1; have : q.val < r + 1 := h2; omega
    have hi2_lt : i2 < P.val.length := (uPos ⟨r + 1, hr⟩).isLt
    have hFsum : i1 + 1 + F.length = i2 := by omega
    have hnoDW : ∀ t (ht : t + 1 < F.length),
        ¬ (F[t] = .W ∧ F[t + 1] = .D) ∧ ¬ (F[t] = .D ∧ F[t + 1] = .W) := fun t ht => by
      rw [hFget t (by omega), hFget (t + 1) ht]
      have hltP : i1 + 1 + t + 1 < P.val.length := by omega
      have heq : i1 + 1 + (t + 1) = i1 + 1 + t + 1 := by omega
      simp only [heq]
      exact P.prop.2.2.1 (i1 + 1 + t) hltP
    have hFpos : F.length > 0 := by
      by_contra h0
      have heq : i2 - 1 = i1 := by omega
      have hU := huPos_U ⟨r, by omega⟩
      have : P.val[i2 - 1]'(by omega) = .U := by convert hU using 2
      rw [this] at hD; cases hD
    rcases list_noU_noDW_eq_replicate F hnoU hnoDW with hFD | hFW
    · -- `F` is all `D`s, so `d (r + 1) = d r + F.length > d r`, contradicting `hle`!
      have htake_eq : P.val.take i2 = P.val.take i1 ++ [.U] ++ F := by
        have h1 : P.val.take (i1 + 1) = P.val.take i1 ++ [.U] := by
          rw [List.take_succ_eq_append_getElem (uPos ⟨r, by omega⟩).isLt]; simp [i1, huPos_U]
        rw [← h1]
        refine List.ext_getElem (by simp; omega) fun idx h1' h2' => ?_
        by_cases hlt : idx < i1 + 1
        · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_take]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_take]
          have hidx' : idx - (P.val.take (i1 + 1)).length < F.length := by simp at h1' ⊢; omega
          rw [hFget _ hidx']
          congr 1; simp; omega
      have hpos2 : pathPos P.val i2 =
          ((pathPos P.val i1).1 + 1 + (F.length : ℤ), (pathPos P.val i1).2 + 1 - (F.length : ℤ)) := by
        have hp : pathPos (P.val.take i2) (P.val.take i2).length = pathPos P.val i2 := by
          simp only [pathPos, List.length_take, Nat.min_eq_left (le_of_lt hi2_lt), List.take_take, Nat.min_self]
        rw [← hp, htake_eq, List.length_append, pathPos_append_right, List.length_append, pathPos_append_right]
        have hFval : pathPos F F.length = ((F.length : ℤ), -(F.length : ℤ)) := by
          conv_lhs => rw [hFD]
          simp [pathPos, stepDx, stepDy]
        rw [hFval]
        simp only [pathPos, List.take_length, List.map_singleton, List.sum_singleton, stepDx, stepDy]
        exact Prod.ext (by omega) (by omega)
      have h2r := hd_two ⟨r, by omega⟩
      have h2r1 := hd_two ⟨r + 1, hr⟩
      change 2 * (dFun ⟨r + 1, hr⟩ : ℤ) = (pathPos P.val i2).1 - (pathPos P.val i2).2 at h2r1
      change 2 * (dFun ⟨r, by omega⟩ : ℤ) = (pathPos P.val i1).1 - (pathPos P.val i1).2 at h2r
      dsimp only at hle
      rw [hpos2] at h2r1; dsimp only at h2r1; omega
    · have hlastW : F[F.length - 1]'(by omega) = .W := by
        have h := congrArg (fun l => l[F.length - 1]?) hFW
        simp only [List.getElem?_eq_getElem (show F.length - 1 < F.length by omega),
          List.getElem?_replicate, show F.length - 1 < F.length by omega, ↓reduceIte, Option.some.injEq] at h
        exact h
      rw [hFget (F.length - 1) (by omega)] at hlastW
      have : P.val[i2 - 1]'(by omega) = .W := by convert hlastW using 2; omega
      rw [this] at hD; cases hD
  have hprev_UW : P.val[i2 - 1]'(by omega) = .U ∨ P.val[i2 - 1]'(by omega) = .W := by
    cases h : P.val[i2 - 1]'(by omega) with
    | U => left; rfl
    | W => right; rfl
    | D => exact absurd h hprev_ne_D
  have hS := P.prop.2.2.2 (i2 - 1) (by omega) hprev_UW
    (by convert huPos_U ⟨r + 1, hr⟩ using 2; omega)
    (uPos ⟨l, hl⟩).val (by have : i2 < (uPos ⟨l, hl⟩).val := uPos.lt_iff_lt.mpr hrl; omega)
    (le_of_lt (uPos ⟨l, hl⟩).isLt)
  have h2r1 := hd_two ⟨r + 1, hr⟩
  have h2l := hd_two ⟨l, hl⟩
  change 2 * (dFun ⟨r + 1, hr⟩ : ℤ) = (pathPos P.val i2).1 - (pathPos P.val i2).2 at h2r1
  have heq_idx : i2 - 1 + 1 = i2 := by omega
  rw [heq_idx] at hS
  change (pathPos P.val i2).1 - (pathPos P.val i2).2 ≤ _ at hS
  dsimp only
  omega

private noncomputable def steadyPathEquivUpSeq {n : ℕ} (hn : 1 ≤ n) : SteadyPath n ≃ SteadyUpSeq n where
  toFun := upSeqOfPath hn
  invFun := fun d => ⟨pathOfUpSeq hn d.val, pathOfUpSeq_isSteady hn d⟩
  left_inv := fun P => by
    classical
    apply Subtype.ext
    set d := upSeqOfPath hn P
    let Uset : Finset (Fin P.val.length) := Finset.univ.filter fun i => P.val[i.val] = .U
    have hUcard : Uset.card = n := by
      rw [← count_eq_card_filter_fin P.val .U]; exact steadyPath_count_U P.prop
    let uPos : Fin n ↪o Fin P.val.length := Uset.orderEmbOfFin hUcard
    have huPos_U : ∀ r : Fin n, P.val[(uPos r).val] = .U := fun r =>
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Uset hUcard r)).2
    have hd_two : ∀ r : Fin n, 2 * (d.val.val r : ℤ) =
        (pathPos P.val (uPos r).val).1 - (pathPos P.val (uPos r).val).2 := by
      intro r
      have hcone := P.prop.2.1 (uPos r).val (le_of_lt (uPos r).isLt)
      have hsub := pathPos_sub_eq_two_diff P.val (uPos r).val
      change 2 * ((((pathPos P.val (uPos r).val).1 - (pathPos P.val (uPos r).val).2).toNat / 2 : ℕ) : ℤ) = _
      omega
    have hu0 : (uPos ⟨0, by omega⟩).val = 0 := by
      by_contra hne
      have hpos : 0 < P.val.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (uPos ⟨0, by omega⟩).isLt
      have hcone1 := P.prop.2.1 1 hpos
      rw [pathPos_succ P.val hpos, pathPos_zero] at hcone1
      cases h0 : P.val[0] with
      | U =>
        have hmem : (⟨0, hpos⟩ : Fin P.val.length) ∈ (Uset : Set (Fin P.val.length)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        rw [← Finset.range_orderEmbOfFin Uset hUcard] at hmem
        obtain ⟨q, hq⟩ := Set.mem_range.mp hmem
        have hle := uPos.monotone (show (⟨0, by omega⟩ : Fin n) ≤ q from Nat.zero_le q.val)
        have : (uPos ⟨0, by omega⟩).val ≤ (uPos q).val := hle
        rw [hq] at this; dsimp only at this; omega
      | D => simp [h0, stepDx, stepDy] at hcone1
      | W => simp [h0, stepDx, stepDy] at hcone1
    have hptake : ∀ k ≤ P.val.length, pathPos (P.val.take k) (P.val.take k).length = pathPos P.val k := by
      intro k hk
      simp only [pathPos, List.length_take, Nat.min_eq_left hk, List.take_take, Nat.min_self]
    have hpref : ∀ k (hk : 1 ≤ k) (hkn : k ≤ n),
        prefixOfUpSeq d.val k hkn = P.val.take ((uPos ⟨k - 1, by omega⟩).val + 1) := by
      intro k; induction k with
      | zero => intro hk; omega
      | succ m ih =>
        cases m with
        | zero =>
          intro _ _
          have hpos : 0 < P.val.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (uPos ⟨0, by omega⟩).isLt
          simp only [prefixOfUpSeq, Nat.sub_self, hu0, zero_add]
          rw [List.take_succ_eq_append_getElem hpos, List.take_zero, List.nil_append]
          have := huPos_U ⟨0, by omega⟩; simp only [hu0] at this; rw [this]
        | succ r =>
          intro _ hkn
          have hih := ih (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at hih
          let i1 := (uPos ⟨r, by omega⟩).val
          let i2 := (uPos ⟨r + 1, by omega⟩).val
          have hi12 : i1 < i2 := uPos.lt_iff_lt.mpr (by show r < r + 1; omega)
          have hi2_lt : i2 < P.val.length := (uPos ⟨r + 1, by omega⟩).isLt
          let F := (P.val.drop (i1 + 1)).take (i2 - (i1 + 1))
          have hFlen : F.length = i2 - (i1 + 1) := by simp only [F, List.length_take, List.length_drop]; omega
          have hFget : ∀ t (ht : t < F.length), F[t] = P.val[i1 + 1 + t]'(by omega) := fun t ht => by
            simp [F, List.getElem_take, List.getElem_drop]
          have hnoU : ∀ t (ht : t < F.length), F[t] ≠ .U := by
            intro t ht hU; rw [hFget t ht] at hU
            have hmem : (⟨i1 + 1 + t, by omega⟩ : Fin P.val.length) ∈ (Uset : Set (Fin P.val.length)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩
            rw [← Finset.range_orderEmbOfFin Uset hUcard] at hmem
            obtain ⟨q, hq⟩ := Set.mem_range.mp hmem
            have h1 : (⟨r, by omega⟩ : Fin n) < q := uPos.lt_iff_lt.mp (by rw [hq]; show i1 < i1 + 1 + t; omega)
            have h2 : q < ⟨r + 1, by omega⟩ := uPos.lt_iff_lt.mp (by rw [hq]; show i1 + 1 + t < i2; omega)
            have : r < q.val := h1; have : q.val < r + 1 := h2; omega
          have hFsum : i1 + 1 + F.length = i2 := by omega
          have hnoDW : ∀ t (ht : t + 1 < F.length),
              ¬ (F[t] = .W ∧ F[t + 1] = .D) ∧ ¬ (F[t] = .D ∧ F[t + 1] = .W) := fun t ht => by
            rw [hFget t (by omega), hFget (t + 1) ht]
            have hltP : i1 + 1 + t + 1 < P.val.length := by omega
            have heq : i1 + 1 + (t + 1) = i1 + 1 + t + 1 := by omega
            simp only [heq]
            exact P.prop.2.2.1 (i1 + 1 + t) hltP
          have htake_split : P.val.take (i2 + 1) = P.val.take (i1 + 1) ++ F ++ [.U] := by
            refine List.ext_getElem (by simp; omega) fun idx h1' h2' => ?_
            by_cases hlt1 : idx < i1 + 1
            · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                  List.getElem_take, List.getElem_take]
            · by_cases hlt2 : idx < i2
              · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
                    List.getElem_take, hFget _ (by simp; omega)]
                congr 1; simp; omega
              · have hidx : idx = i2 := by simp at h1'; omega
                subst hidx
                rw [List.getElem_take, List.getElem_append_right (by simp; omega)]
                simp [i2, huPos_U]
          have hF_eq : F = dwBlock (d.val.val ⟨r, by omega⟩) (d.val.val ⟨r + 1, by omega⟩) := by
            have hpos_i2 : pathPos P.val i2 =
                ((pathPos P.val (i1 + 1)).1 + (pathPos F F.length).1,
                 (pathPos P.val (i1 + 1)).2 + (pathPos F F.length).2) := by
              have htake2 : P.val.take i2 = P.val.take (i1 + 1) ++ F := by
                have hlen2 : (P.val.take (i1 + 1) ++ F).length = i2 := by simp; omega
                have := congrArg (List.take i2) htake_split
                rw [List.take_take, Nat.min_eq_left (by omega),
                    List.take_append_of_le_length (by omega)] at this
                conv_rhs at this => rw [← hlen2, List.take_length]
                exact this
              rw [← hptake i2 (le_of_lt hi2_lt), htake2, List.length_append, pathPos_append_right,
                  hptake (i1 + 1) (by omega)]
            have hpos_i1 : pathPos P.val (i1 + 1) = ((pathPos P.val i1).1 + 1, (pathPos P.val i1).2 + 1) := by
              rw [pathPos_succ P.val (uPos ⟨r, by omega⟩).isLt]; simp [i1, huPos_U, stepDx, stepDy]
            have h2r := hd_two ⟨r, by omega⟩
            have h2r1 := hd_two ⟨r + 1, by omega⟩
            rcases list_noU_noDW_eq_replicate F hnoU hnoDW with hFD | hFW
            · have hFp : pathPos F F.length = ((F.length : ℤ), -(F.length : ℤ)) := by
                conv_lhs => rw [hFD]; simp [pathPos, stepDx, stepDy]
              rw [hpos_i1, hFp] at hpos_i2
              have hlen_eq : F.length = d.val.val ⟨r + 1, by omega⟩ - d.val.val ⟨r, by omega⟩ ∧
                  d.val.val ⟨r, by omega⟩ ≤ d.val.val ⟨r + 1, by omega⟩ := by
                change 2 * (d.val.val ⟨r + 1, by omega⟩ : ℤ) = (pathPos P.val i2).1 - (pathPos P.val i2).2 at h2r1
                change 2 * (d.val.val ⟨r, by omega⟩ : ℤ) = (pathPos P.val i1).1 - (pathPos P.val i1).2 at h2r
                rw [hpos_i2] at h2r1; dsimp only at h2r1; omega
              rw [hFD, dwBlock, if_pos hlen_eq.2, hlen_eq.1]
            · have hFp : pathPos F F.length = (-(F.length : ℤ), (F.length : ℤ)) := by
                conv_lhs => rw [hFW]; simp [pathPos, stepDx, stepDy]
              rw [hpos_i1, hFp] at hpos_i2
              by_cases hF0 : F.length = 0
              · have hd_eq : d.val.val ⟨r, by omega⟩ = d.val.val ⟨r + 1, by omega⟩ := by
                  change 2 * (d.val.val ⟨r + 1, by omega⟩ : ℤ) = (pathPos P.val i2).1 - (pathPos P.val i2).2 at h2r1
                  change 2 * (d.val.val ⟨r, by omega⟩ : ℤ) = (pathPos P.val i1).1 - (pathPos P.val i1).2 at h2r
                  rw [hpos_i2, hF0] at h2r1; dsimp only at h2r1; omega
                rw [hFW, hF0, dwBlock, if_pos (le_of_eq hd_eq), hd_eq, Nat.sub_self]; rfl
              · have hlen_eq : F.length = d.val.val ⟨r, by omega⟩ - d.val.val ⟨r + 1, by omega⟩ ∧
                    ¬ (d.val.val ⟨r, by omega⟩ ≤ d.val.val ⟨r + 1, by omega⟩) := by
                  change 2 * (d.val.val ⟨r + 1, by omega⟩ : ℤ) = (pathPos P.val i2).1 - (pathPos P.val i2).2 at h2r1
                  change 2 * (d.val.val ⟨r, by omega⟩ : ℤ) = (pathPos P.val i1).1 - (pathPos P.val i1).2 at h2r
                  rw [hpos_i2] at h2r1; dsimp only at h2r1; omega
                rw [hFW, dwBlock, if_neg hlen_eq.2, hlen_eq.1]
          simp only [prefixOfUpSeq]
          change prefixOfUpSeq d.val (r + 1) (by omega) ++ dwBlock _ _ ++ [.U] = P.val.take (i2 + 1)
          rw [hih, ← hF_eq, htake_split]
    -- Finally match the trailing `D`s!
    let ilast := (uPos ⟨n - 1, by omega⟩).val
    have hilast_lt : ilast < P.val.length := (uPos ⟨n - 1, by omega⟩).isLt
    let T := P.val.drop (ilast + 1)
    have hTlen : T.length = P.val.length - (ilast + 1) := List.length_drop
    have hsplit : P.val = P.val.take (ilast + 1) ++ T := (List.take_append_drop (ilast + 1) P.val).symm
    have hnoU : ∀ t (ht : t < T.length), T[t] ≠ .U := by
      intro t ht hU
      have hU' : P.val[ilast + 1 + t]'(by omega) = .U := by simpa [T] using hU
      have hmem : (⟨ilast + 1 + t, by omega⟩ : Fin P.val.length) ∈ (Uset : Set (Fin P.val.length)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU'⟩
      rw [← Finset.range_orderEmbOfFin Uset hUcard] at hmem
      obtain ⟨q, hq⟩ := Set.mem_range.mp hmem
      have h1 : (⟨n - 1, by omega⟩ : Fin n) < q := uPos.lt_iff_lt.mp (by rw [hq]; show ilast < ilast + 1 + t; omega)
      have : n - 1 < q.val := h1; omega
    have hTsum : ilast + 1 + T.length = P.val.length := by omega
    have hnoDW : ∀ t (ht : t + 1 < T.length),
        ¬ (T[t] = .W ∧ T[t + 1] = .D) ∧ ¬ (T[t] = .D ∧ T[t + 1] = .W) := fun t ht => by
      simp only [T, List.getElem_drop]
      have hltP : ilast + 1 + t + 1 < P.val.length := by omega
      have heq : ilast + 1 + (t + 1) = ilast + 1 + t + 1 := by omega
      simp only [heq]
      exact P.prop.2.2.1 (ilast + 1 + t) hltP
    have hT_eq : T = List.replicate (n - d.val.val ⟨n - 1, by omega⟩) .D := by
      have hpos_end : pathPos P.val P.val.length =
          ((pathPos P.val (ilast + 1)).1 + (pathPos T T.length).1,
           (pathPos P.val (ilast + 1)).2 + (pathPos T T.length).2) := by
        conv_lhs => rw [hsplit, List.length_append, pathPos_append_right]
        rw [hptake (ilast + 1) (by omega)]
      have hpos_last : pathPos P.val (ilast + 1) =
          ((n : ℤ) + (d.val.val ⟨n - 1, by omega⟩ : ℤ), (n : ℤ) - (d.val.val ⟨n - 1, by omega⟩ : ℤ)) := by
        have hp := prefixOfUpSeq_end d.val n hn le_rfl
        rw [hpref n hn le_rfl] at hp
        rw [hptake (ilast + 1) (by omega)] at hp
        exact hp
      rw [P.prop.1, hpos_last] at hpos_end
      have hd_lt : d.val.val ⟨n - 1, by omega⟩ < n := by have := d.val.prop ⟨n - 1, by omega⟩; dsimp only at this; omega
      rcases list_noU_noDW_eq_replicate T hnoU hnoDW with hTD | hTW
      · have hTp : pathPos T T.length = ((T.length : ℤ), -(T.length : ℤ)) := by
          conv_lhs => rw [hTD]; simp [pathPos, stepDx, stepDy]
        rw [hTp] at hpos_end
        have hlen : T.length = n - d.val.val ⟨n - 1, by omega⟩ := by
          have h1 := congrArg Prod.fst hpos_end; dsimp only at h1; omega
        rw [hTD, hlen]
      · have hTp : pathPos T T.length = (-(T.length : ℤ), (T.length : ℤ)) := by
          conv_lhs => rw [hTW]; simp [pathPos, stepDx, stepDy]
        rw [hTp] at hpos_end
        have h1 := congrArg Prod.fst hpos_end; dsimp only at h1; omega
    change pathOfUpSeq hn d.val = P.val
    unfold pathOfUpSeq
    rw [hpref n hn le_rfl, ← hT_eq, ← hsplit]
  right_inv := fun d => by
    classical
    apply Subtype.ext; apply Subtype.ext; funext r
    set P : SteadyPath n := ⟨pathOfUpSeq hn d.val, pathOfUpSeq_isSteady hn d⟩
    let Uset : Finset (Fin P.val.length) := Finset.univ.filter fun i => P.val[i.val] = .U
    have hUcard : Uset.card = n := by
      rw [← count_eq_card_filter_fin P.val .U]; exact steadyPath_count_U P.prop
    let uPos : Fin n ↪o Fin P.val.length := Uset.orderEmbOfFin hUcard
    -- Show `(uPos r).val = (prefixOfUpSeq d.val (r + 1) _).length - 1`!
    have hpos_r : ∀ k (hk : k < n),
        (uPos ⟨k, hk⟩).val + 1 = (prefixOfUpSeq d.val (k + 1) (by omega)).length := by
      -- Every `prefixOfUpSeq d.val (k + 1)` is a prefix of `P.val`, ends in `.U`, and has `k + 1` `.U`s!
      have hpre_take : ∀ m (hm : 1 ≤ m) (hmn : m ≤ n),
          P.val.take (prefixOfUpSeq d.val m hmn).length = prefixOfUpSeq d.val m hmn := by
        intro m hm hmn
        have hgen : ∀ q (hq : m ≤ q) (hqn : q ≤ n),
            (prefixOfUpSeq d.val q hqn).take (prefixOfUpSeq d.val m hmn).length = prefixOfUpSeq d.val m hmn := by
          intro q; induction q with
          | zero => intro hq; omega
          | succ s ihs =>
            intro hq hqn
            by_cases hmq : m = s + 1
            · subst hmq; exact List.take_length
            · cases s with
              | zero => omega
              | succ s' =>
                simp only [prefixOfUpSeq]
                have hle : (prefixOfUpSeq d.val m hmn).length ≤ (prefixOfUpSeq d.val (s' + 1) (by omega)).length := by
                  have h1 := ihs (by omega) (by omega)
                  have := congrArg List.length h1
                  simp only [List.length_take] at this; omega
                rw [List.append_assoc, List.take_append_of_le_length hle]
                exact ihs (by omega) (by omega)
        have hfull := hgen n hmn le_rfl
        have hle : (prefixOfUpSeq d.val m hmn).length ≤ (prefixOfUpSeq d.val n le_rfl).length := by
          have := congrArg List.length hfull; simp only [List.length_take] at this; omega
        change (prefixOfUpSeq d.val n le_rfl ++ _).take _ = _
        rw [List.take_append_of_le_length hle]
        exact hfull
      intro k hk
      set len := (prefixOfUpSeq d.val (k + 1) (by omega)).length
      have hlast := (prefixOfUpSeq_cone_and_noDW d.val (k + 1) (by omega) (by omega)).2.2
      have hlen_pos : 0 < len := by
        cases h : prefixOfUpSeq d.val (k + 1) (by omega) with
        | nil => rw [h] at hlast; simp at hlast
        | cons _ _ => simp [len, h]
      have hlen_le : len ≤ P.val.length := by
        have := congrArg List.length (hpre_take (k + 1) (by omega) (by omega))
        simp only [List.length_take] at this; omega
      have hU_at : P.val[len - 1]'(by omega) = .U := by
        have h1 : (prefixOfUpSeq d.val (k + 1) (by omega))[len - 1]'(by omega) = .U := by
          rw [List.getLast?_eq_getElem?] at hlast
          simpa [len, List.getElem?_eq_getElem (by omega : len - 1 < len)] using hlast
        have h := congrArg (fun l => l[len - 1]?) (hpre_take (k + 1) (by omega) (by omega))
        rw [List.getElem?_take, if_pos (by omega), List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_getElem (by omega)] at h
        exact (Option.some.inj h).trans h1
      have hcnt_before : (P.val.take (len - 1)).count .U = k := by
        have htake1 : P.val.take len = P.val.take (len - 1) ++ [.U] := by
          conv_lhs => rw [show len = (len - 1) + 1 by omega]
          rw [List.take_succ_eq_append_getElem (by omega), hU_at]
        have hcnt := prefixOfUpSeq_count_U d.val (k + 1) (by omega)
        rw [← hpre_take (k + 1) (by omega) (by omega), htake1, List.count_append, List.count_singleton] at hcnt
        simp at hcnt; omega
      -- Since `P.val[len - 1] = .U` and there are `k` `.U`s before it, `uPos ⟨k, hk⟩ = ⟨len - 1, _⟩`!
      have hmem_range : ∀ x : Fin P.val.length, x ∈ Uset → x ∈ Set.range uPos := fun x hx => by
        have hx' : x ∈ (Uset : Set (Fin P.val.length)) := hx
        rwa [← Finset.range_orderEmbOfFin Uset hUcard] at hx'
      have hmem : (⟨len - 1, by omega⟩ : Fin P.val.length) ∈ Uset :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU_at⟩
      obtain ⟨q, hq⟩ := Set.mem_range.mp (hmem_range _ hmem)
      have hq_cnt : (P.val.take (uPos q).val).count .U = q.val := by
        rw [count_eq_card_filter_fin]
        have hlen_t : (P.val.take (uPos q).val).length = (uPos q).val := List.length_take_of_le (le_of_lt (uPos q).isLt)
        rw [← Finset.card_range q.val]
        refine Finset.card_bij (fun (i : Fin (P.val.take (uPos q).val).length) hi =>
          ((Set.mem_range.mp (hmem_range ⟨i.val, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hi).2; rwa [List.getElem_take] at this⟩))).choose).val) ?_ ?_ ?_
        · intro i hi
          have hidx_mem : (⟨i.val, by omega⟩ : Fin P.val.length) ∈ Uset :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; rwa [List.getElem_take] at this⟩
          have hspec := (Set.mem_range.mp (hmem_range _ hidx_mem)).choose_spec
          have hlt : (Set.mem_range.mp (hmem_range _ hidx_mem)).choose < q := by
            rw [← uPos.lt_iff_lt, hspec]; show i.val < (uPos q).val; omega
          exact Finset.mem_range.mpr hlt
        · intro i1 hi1 i2 hi2 heq
          have hm1 : (⟨i1.val, by omega⟩ : Fin P.val.length) ∈ Uset :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi1).2; rwa [List.getElem_take] at this⟩
          have hm2 : (⟨i2.val, by omega⟩ : Fin P.val.length) ∈ Uset :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi2).2; rwa [List.getElem_take] at this⟩
          have h1 := (Set.mem_range.mp (hmem_range _ hm1)).choose_spec
          have h2 := (Set.mem_range.mp (hmem_range _ hm2)).choose_spec
          have hcheq : (Set.mem_range.mp (hmem_range _ hm1)).choose =
              (Set.mem_range.mp (hmem_range _ hm2)).choose := Fin.ext heq
          have : (⟨i1.val, by omega⟩ : Fin P.val.length) = ⟨i2.val, by omega⟩ := by
            rw [← h1, ← h2, hcheq]
          exact Fin.ext (congrArg (Fin.val (n := P.val.length)) this)
        · intro t ht
          let tf : Fin n := ⟨t, by have := Finset.mem_range.mp ht; omega⟩
          have hlt : (uPos tf).val < (uPos q).val := uPos.lt_iff_lt.mpr (Finset.mem_range.mp ht)
          refine ⟨⟨(uPos tf).val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [List.getElem_take]; exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Uset hUcard tf)).2⟩, ?_⟩
          have hspec := (Set.mem_range.mp (hmem_range (uPos tf)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Uset hUcard tf)).2⟩))).choose_spec
          exact congrArg Fin.val (uPos.injective hspec)
      rw [hq] at hq_cnt
      dsimp only at hq_cnt
      rw [hcnt_before] at hq_cnt
      have hqk : q = ⟨k, hk⟩ := Fin.ext hq_cnt.symm
      rw [← hqk, hq]; dsimp only; omega
    -- Compute `pathPos P.val (uPos r).val` from `prefixOfUpSeq_end`!
    have hpre_end := prefixOfUpSeq_end d.val (r.val + 1) (by omega) (by omega)
    have hpos_eq := hpos_r r.val r.isLt
    have hU_r : P.val[(uPos r).val] = .U := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Uset hUcard r)).2
    have htake_eq : P.val.take ((uPos r).val + 1) = prefixOfUpSeq d.val (r.val + 1) (by omega) := by
      rw [hpos_eq]
      have hgen : ∀ q (hq : r.val + 1 ≤ q) (hqn : q ≤ n),
          (prefixOfUpSeq d.val q hqn).take (prefixOfUpSeq d.val (r.val + 1) (by omega)).length =
            prefixOfUpSeq d.val (r.val + 1) (by omega) := by
        intro q; induction q with
        | zero => intro hq; omega
        | succ s ihs =>
          intro hq hqn
          by_cases hmq : r.val + 1 = s + 1
          · have hs : s = r.val := by omega
            subst hs; exact List.take_length
          · cases s with
            | zero => omega
            | succ s' =>
              simp only [prefixOfUpSeq]
              have hle : (prefixOfUpSeq d.val (r.val + 1) (by omega)).length ≤ (prefixOfUpSeq d.val (s' + 1) (by omega)).length := by
                have := congrArg List.length (ihs (by omega) (by omega)); simp only [List.length_take] at this; omega
              rw [List.append_assoc, List.take_append_of_le_length hle]; exact ihs (by omega) (by omega)
      have hfull := hgen n (by omega) le_rfl
      have hle : (prefixOfUpSeq d.val (r.val + 1) (by omega)).length ≤ (prefixOfUpSeq d.val n le_rfl).length := by
        have := congrArg List.length hfull; simp only [List.length_take] at this; omega
      change (prefixOfUpSeq d.val n le_rfl ++ _).take _ = _
      rw [List.take_append_of_le_length hle]; exact hfull
    have hpos_succ : pathPos P.val ((uPos r).val + 1) =
        ((pathPos P.val (uPos r).val).1 + 1, (pathPos P.val (uPos r).val).2 + 1) := by
      rw [pathPos_succ P.val (uPos r).isLt, hU_r]; rfl
    have hpos_pre : pathPos P.val ((uPos r).val + 1) =
        ((r.val + 1 : ℤ) + (d.val.val r : ℤ), (r.val + 1 : ℤ) - (d.val.val r : ℤ)) := by
      have : pathPos (P.val.take ((uPos r).val + 1)) (P.val.take ((uPos r).val + 1)).length =
          pathPos P.val ((uPos r).val + 1) := by
        simp only [pathPos, List.length_take, Nat.min_eq_left (by have := (uPos r).isLt; omega : (uPos r).val + 1 ≤ P.val.length),
          List.take_take, Nat.min_self]
      rw [← this, htake_eq]
      simpa using hpre_end
    have hdiff : (pathPos P.val (uPos r).val).1 - (pathPos P.val (uPos r).val).2 = 2 * (d.val.val r : ℤ) := by
      rw [hpos_succ] at hpos_pre
      have h1 := congrArg Prod.fst hpos_pre; have h2 := congrArg Prod.snd hpos_pre
      dsimp only at h1 h2; omega
    dsimp only [upSeqOfPath]
    change ((pathPos P.val (uPos r).val).1 - (pathPos P.val (uPos r).val).2).toNat / 2 = d.val.val r
    rw [hdiff]; omega

/-! ### Generating Tree `Ω_steady` for `SteadyPath`, Prop 19, and Theorem 20 (`AV_1342`) -/

private lemma steadyUpSeq_grows_ruleSteady : GrowsByRule SteadyUpSeq ruleSteady := by
  classical
  let edgeLine (n : ℕ) (d : InvSeq (n + 1)) : ℕ :=
    ((Finset.univ : Finset (Fin n)).filter fun r =>
      d.val ⟨r.val + 1, by omega⟩ ≤ d.val ⟨r.val, by omega⟩).sup
      fun r => d.val ⟨r.val + 1, by omega⟩
  have hedge_le_last : ∀ n (d : SteadyUpSeq (n + 1)), edgeLine n d.val ≤ d.val.val ⟨n, by omega⟩ := by
    intro n d
    refine Finset.sup_le fun r hr => ?_
    have hle := (Finset.mem_filter.mp hr).2
    by_cases hlast : r.val + 1 = n
    · have : (⟨r.val + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext hlast
      rw [this]
    · exact d.prop r.val (by omega) hle n (by omega) (by omega)
  have hdrop : ∀ n (f : SteadyUpSeq (n + 2)), IsSteadyUpSeq (dropRight f.val) := by
    intro n f r hr hle l hl hrl
    exact f.prop r (by omega) hle l (by omega) hrl
  have hsnoc_iff : ∀ n (d : InvSeq (n + 1)), IsSteadyUpSeq d →
      ∀ (p : ℕ) (hp : p ≤ n + 1), IsSteadyUpSeq (snocInv d p hp) ↔ edgeLine n d ≤ p := by
    intro n d hd p hp
    constructor
    · intro h'
      refine Finset.sup_le fun r hr => ?_
      have hle := (Finset.mem_filter.mp hr).2
      have hres := h' r.val (by omega)
        (by simpa [snocInv, show r.val + 1 < n + 1 by omega, show r.val < n + 1 by omega] using hle)
        (n + 1) (by omega) (by omega)
      simpa [snocInv, show r.val + 1 < n + 1 by omega] using hres
    · intro hge r hr hle l hl hrl
      have hrn : r + 1 < n + 1 := by omega
      by_cases hln : l < n + 1
      · simp only [snocInv, hrn, show r < n + 1 by omega, hln, ↓reduceDIte] at hle ⊢
        exact hd r hrn hle l hln hrl
      · simp only [snocInv, hrn, show r < n + 1 by omega, hln, ↓reduceDIte] at hle ⊢
        have hmem : (⟨r, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)).filter
            fun q => d.val ⟨q.val + 1, by omega⟩ ≤ d.val ⟨q.val, by omega⟩ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        exact le_trans (Finset.le_sup (f := fun q : Fin n => d.val ⟨q.val + 1, by omega⟩) hmem) hge
  have hedge_snoc : ∀ n (d : SteadyUpSeq (n + 1)) (p : ℕ) (hp : p ≤ n + 1), edgeLine n d.val ≤ p →
      edgeLine (n + 1) (snocInv d.val p hp) =
        if p ≤ d.val.val ⟨n, by omega⟩ then p else edgeLine n d.val := by
    intro n d p hp hge
    split_ifs with hle_last
    · apply le_antisymm
      · refine Finset.sup_le fun r hr => ?_
        have hle := (Finset.mem_filter.mp hr).2
        by_cases hrn : r.val < n
        · simp only [snocInv, show r.val + 1 < n + 1 by omega, show r.val < n + 1 by omega, ↓reduceDIte] at hle ⊢
          exact le_trans (Finset.le_sup (f := fun q : Fin n => d.val.val ⟨q.val + 1, by omega⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨r.val, hrn⟩, hle⟩)) hge
        · have hr_eq : r.val = n := by omega
          simp only [snocInv, hr_eq, show ¬ (n + 1 < n + 1) by omega, ↓reduceDIte]; exact le_rfl
      · have hmem : (⟨n, by omega⟩ : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))).filter
            fun q => (snocInv d.val p hp).val ⟨q.val + 1, by omega⟩ ≤ (snocInv d.val p hp).val ⟨q.val, by omega⟩ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simpa [snocInv] using hle_last
        dsimp only [edgeLine]
        simpa [snocInv] using Finset.le_sup
          (f := fun q : Fin (n + 1) => (snocInv d.val p hp).val ⟨q.val + 1, by omega⟩) hmem
    · apply le_antisymm
      · refine Finset.sup_le fun r hr => ?_
        have hle := (Finset.mem_filter.mp hr).2
        by_cases hrn : r.val < n
        · simp only [snocInv, show r.val + 1 < n + 1 by omega, show r.val < n + 1 by omega, ↓reduceDIte] at hle ⊢
          have hm : (⟨r.val, hrn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)).filter
              fun q => d.val.val ⟨q.val + 1, by omega⟩ ≤ d.val.val ⟨q.val, by omega⟩ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
          exact Finset.le_sup (f := fun q : Fin n => d.val.val ⟨q.val + 1, by omega⟩) hm
        · have hr_eq : r.val = n := by omega
          simp only [snocInv, hr_eq, show ¬ (n + 1 < n + 1) by omega, show n < n + 1 by omega, ↓reduceDIte] at hle
          omega
      · refine Finset.sup_le fun r hr => ?_
        have hle := (Finset.mem_filter.mp hr).2
        have hmem : (⟨r.val, by omega⟩ : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))).filter
            fun q => (snocInv d.val p hp).val ⟨q.val + 1, by omega⟩ ≤ (snocInv d.val p hp).val ⟨q.val, by omega⟩ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simpa [snocInv, show r.val + 1 < n + 1 by omega, show r.val < n + 1 by omega] using hle
        dsimp only [edgeLine]
        simpa [snocInv, show r.val + 1 < n + 1 by omega] using Finset.le_sup
          (f := fun q : Fin (n + 1) => (snocInv d.val p hp).val ⟨q.val + 1, by omega⟩) hmem
  let lbl : ∀ n, SteadyUpSeq (n + 1) → ℕ × ℕ := fun n d =>
    (d.val.val ⟨n, by omega⟩ - edgeLine n d.val, n + 2 - d.val.val ⟨n, by omega⟩)
  let par : ∀ n, SteadyUpSeq (n + 2) → SteadyUpSeq (n + 1) := fun n f => ⟨dropRight f.val, hdrop n f⟩
  have huniq1 : ∀ x y : SteadyUpSeq 1, x = y := fun x y => Subtype.ext (Subtype.ext (funext fun i => by
    have hx : x.val.val i ≤ i.val := x.val.prop i
    have hy : y.val.val i ≤ i.val := y.val.prop i
    have hi : i.val < 1 := i.isLt
    omega))
  refine ⟨lbl, par, ?_, huniq1, ?_⟩
  · let d0 : SteadyUpSeq 1 := ⟨⟨fun _ => 0, fun _ => Nat.zero_le _⟩, fun _ hr => by omega⟩
    refine ⟨d0, ?_, fun y _ => huniq1 y d0⟩
    have he0 : edgeLine 0 d0.val = 0 := by simp [edgeLine]
    simp [lbl, d0, he0, ruleSteady]
  · intro n d
    have hle_e := hedge_le_last n d
    have hle_last : d.val.val ⟨n, by omega⟩ ≤ n := d.val.prop ⟨n, by omega⟩
    obtain ⟨S, hSmem, hSmap⟩ := fiber_snoc_multiset (P := fun _ => IsSteadyUpSeq)
      (fun m => match m with | 0 => fun _ => (0, 0) | k + 1 => lbl k)
      d (edgeLine n d.val) (by omega) (hsnoc_iff n d.val d.prop) (hdrop n)
    refine ⟨S, hSmem, ?_⟩
    rw [hSmap]
    set e := edgeLine n d.val
    set last := d.val.val ⟨n, by omega⟩
    set h := last - e
    set k := n + 2 - last
    have hlist_eq : ((List.range (n + 2 - e)).attach.map fun t =>
        lbl (n + 1) ⟨snocInv d.val (e + t.val) (by have := List.mem_range.mp t.prop; omega),
          (hsnoc_iff n d.val d.prop _ _).mpr (by omega)⟩) =
        ((List.range (h + 1)).map fun t => (0, h + k + 1 - t)) ++
          ((List.range (k - 1)).map fun i => (h + 1 + i, k - i)) := by
      refine List.ext_getElem (by simp; omega) fun idx hi1 hi2 => ?_
      have hidx : idx < n + 2 - e := by simpa using hi1
      have he' := hedge_snoc n d (e + idx) (by omega) (by omega)
      simp only [List.getElem_map, List.getElem_attach, List.getElem_range, lbl, he']
      have hsnoc_last : (snocInv d.val (e + idx) (by omega)).val ⟨n + 1, by omega⟩ = e + idx := by
        simp [snocInv]
      rw [hsnoc_last]
      by_cases ht : idx < h + 1
      · rw [if_pos (by omega), List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range]
        ext <;> dsimp only <;> omega
      · rw [if_neg (by omega), List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range]
        simp only [List.length_map, List.length_range]
        ext <;> dsimp only <;> omega
    rw [hlist_eq]
    simp only [ruleSteady, Multiset.coe_eq_coe]
    refine List.Perm.trans (List.perm_append_comm) ?_
    refine List.Perm.append ?_ ?_
    · have hrev1 : ((List.range (k - 1)).map fun i => (h + 1 + i, k - i)) =
          (((List.range (k - 1)).map fun i => (h + k - 1 - i, i + 2)).reverse) := by
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        simp only [List.length_map, List.length_range] at hi1
        simp only [List.getElem_map, List.getElem_reverse, List.length_map, List.length_range, List.getElem_range]
        exact Prod.ext (by omega) (by omega)
      rw [hrev1]; exact List.reverse_perm _
    · have hrev2 : ((List.range (h + 1)).map fun t => (0, h + k + 1 - t)) =
          (((List.range (h + 1)).map fun i => (0, k + 1 + i)).reverse) := by
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        simp only [List.length_map, List.length_range] at hi1
        simp only [List.getElem_map, List.getElem_reverse, List.length_map, List.length_range, List.getElem_range]
        exact Prod.ext rfl (by omega)
      rw [hrev2]; exact List.reverse_perm _

private theorem steadyPath_grows_ruleSteady : GrowsByRule SteadyPath ruleSteady := by
  obtain ⟨lbl, par, hroot, huniq, hfib⟩ := steadyUpSeq_grows_ruleSteady
  let eqv (n : ℕ) : SteadyPath (n + 1) ≃ SteadyUpSeq (n + 1) := steadyPathEquivUpSeq (by omega)
  refine ⟨fun n P => lbl n (eqv n P), fun n P => (eqv n).symm (par n (eqv (n + 1) P)), ?_, ?_, ?_⟩
  · obtain ⟨x0, hx0, hux0⟩ := hroot
    refine ⟨(eqv 0).symm x0, by simpa using hx0, fun y hy => ?_⟩
    exact (eqv 0).injective (by simpa using hux0 (eqv 0 y) hy)
  · intro x y; exact (eqv 0).injective (huniq (eqv 0 x) (eqv 0 y))
  · intro n P
    obtain ⟨S, hSmem, hSmap⟩ := hfib n (eqv n P)
    refine ⟨S.map (eqv (n + 1)).symm.toEmbedding, fun Q => ?_, ?_⟩
    · simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨y, hy, rfl⟩; simp [(hSmem y).mp hy]
      · intro hpar
        refine ⟨eqv (n + 1) Q, (hSmem _).mpr ?_, (eqv (n + 1)).symm_apply_apply Q⟩
        exact (eqv n).symm.injective (hpar.trans ((eqv n).symm_apply_apply P).symm)
    · rw [Finset.map_val, Multiset.map_map]
      simpa [Function.comp_def] using hSmap

/-- Proposition 19: `ruleCount ruleSteady n = ruleCount rule1234 n` for all `n ≥ 1`. -/
private theorem ruleCount_ruleSteady_eq_rule1234 (n : ℕ) (hn : 1 ≤ n) :
    ruleCount ruleSteady n = ruleCount rule1234 n := by
  let f : ℕ × ℕ → ℕ × ℕ := fun p => if p.1 = 1 then (0, p.2 + 1) else (p.2, p.1)
  have hpos : ∀ m, 1 ≤ m → ∀ p ∈ ruleLevel rule1234 m, 1 ≤ p.1 := by
    intro m; induction m with
    | zero => intro hm; omega
    | succ r ih =>
      cases r with
      | zero =>
        intro _ p hp; simp only [ruleLevel, rule1234, Multiset.mem_singleton] at hp; simp [hp]
      | succ q =>
        intro _ p hp
        simp only [ruleLevel, Multiset.mem_bind] at hp
        obtain ⟨x, hx, hpx⟩ := hp
        simp only [rule1234] at hpx
        split_ifs at hpx with hx1
        · simp only [Multiset.mem_coe, List.mem_map, List.mem_range] at hpx
          obtain ⟨i, _, rfl⟩ := hpx; omega
        · simp only [Multiset.mem_coe, List.mem_append, List.mem_map, List.mem_range] at hpx
          rcases hpx with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ <;> omega
  have hprod : ∀ p : ℕ × ℕ, 1 ≤ p.1 → (rule1234.prod p).map f = ruleSteady.prod (f p) := by
    rintro ⟨h, k⟩ hh
    simp only [rule1234, ruleSteady, f]
    by_cases hh1 : h = 1
    · subst hh1
      simp only [↓reduceIte, Multiset.map_coe, Multiset.coe_eq_coe]
      have hlhs : ((List.range (k + 1)).map fun i => (i + 1, k + 1 - i)).map
          (fun p : ℕ × ℕ => if p.1 = 1 then (0, p.2 + 1) else (p.2, p.1)) =
          [(0, k + 2)] ++ ((List.range k).map fun i => (k - i, i + 2)) := by
        refine List.ext_getElem (by simp) fun idx hi1 hi2 => ?_
        simp only [List.length_map, List.length_range] at hi1
        cases idx with
        | zero => simp
        | succ t =>
          simp only [List.singleton_append, List.getElem_map, List.getElem_range, List.getElem_cons_succ]
          rw [if_neg (by omega)]
          exact Prod.ext (by omega) (by omega)
      rw [hlhs]
      have hrhs : (((List.range (k + 1 - 1)).map fun i => (0 + (k + 1) - 1 - i, i + 2)) ++
          (List.range (0 + 1)).map fun i => (0, k + 1 + 1 + i)) =
          ((List.range k).map fun i => (k - i, i + 2)) ++ [(0, k + 2)] := by
        congr 1
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        simp only [List.length_map, List.length_range] at hi1
        simp only [List.getElem_map, List.getElem_range]; exact Prod.ext (by omega) (by omega)
      rw [hrhs]
      exact List.perm_append_comm
    · simp only [hh1, ↓reduceIte, Multiset.map_coe, Multiset.coe_eq_coe]
      have hge2 : 2 ≤ h := by omega
      have hlhs : (((List.range h).map fun i => (i + 1, h + k - i)) ++
            (List.range k).map fun i => (h + i + 1, 0)).map
          (fun p : ℕ × ℕ => if p.1 = 1 then (0, p.2 + 1) else (p.2, p.1)) =
          [(0, h + k + 1)] ++ ((List.range (h - 1)).map fun i => (k + h - 1 - i, i + 2)) ++
            ((List.range k).map fun i => (0, h + 1 + i)) := by
        refine List.ext_getElem (by simp; omega) fun idx hi1 hi2 => ?_
        have hidx : idx < h + k := by simpa using hi1
        simp only [List.getElem_map]
        cases idx with
        | zero =>
          rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range, if_pos rfl]
          simp [Nat.add_comm]
        | succ t =>
          by_cases ht : t + 1 < h
          · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range, if_neg (by omega)]
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp),
                List.getElem_map, List.getElem_range]
            simp only [List.length_singleton]
            exact Prod.ext (by omega) (by omega)
          · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range, if_neg (by omega)]
            rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range]
            simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
            exact Prod.ext rfl (by omega)
      rw [hlhs]
      have hrhs : (((List.range (h - 1)).map fun i => (k + h - 1 - i, i + 2)) ++
          (List.range (k + 1)).map fun i => (0, h + 1 + i)) =
          ((List.range (h - 1)).map fun i => (k + h - 1 - i, i + 2)) ++
          ((List.range k).map fun i => (0, h + 1 + i)) ++ [(0, h + k + 1)] := by
        rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
        congr 2; exact Prod.ext rfl (by omega)
      rw [hrhs]
      rw [List.append_assoc]
      exact List.perm_append_comm.trans (by rw [List.append_assoc])
  have hlevel : ∀ m, 1 ≤ m → (ruleLevel rule1234 m).map f = ruleLevel ruleSteady m := by
    intro m; induction m with
    | zero => intro hm; omega
    | succ r ih =>
      cases r with
      | zero => intro _; simp [ruleLevel, rule1234, ruleSteady, f]
      | succ q =>
        intro _
        change ((ruleLevel rule1234 (q + 1)).bind rule1234.prod).map f =
          (ruleLevel ruleSteady (q + 1)).bind ruleSteady.prod
        rw [← ih (by omega), Multiset.map_bind, Multiset.bind_map]
        refine Multiset.bind_congr (fun p hp => hprod p (hpos (q + 1) (by omega) p hp))
  unfold ruleCount
  rw [← hlevel n hn, Multiset.card_map]

/-- Theorem 20: Explicit bijection `SteadyPath n ≃ AV_1342 n` for all `n ≥ 1`. -/
private theorem isSteadyUpSeq_revLehmer_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsSteadyUpSeq (revLehmer π) ↔ Avoids1_34_2 π := by
  have hiff : IsSteadyUpSeq (revLehmer π) ↔
      ∀ (j : Fin n) (hj : j.val + 1 < n),
        lehmerTable π j ≤ lehmerTable π ⟨j.val + 1, hj⟩ →
        ∀ i : Fin n, i < j → lehmerTable π j ≤ lehmerTable π i := by
    constructor
    · intro h j hj hle i hij
      have hres := h (n - 2 - j.val) (by omega)
        (by
          simp only [revLehmer]
          have h1 : (⟨n - 1 - (n - 2 - j.val + 1), by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
          have h2 : (⟨n - 1 - (n - 2 - j.val), by omega⟩ : Fin n) = ⟨j.val + 1, hj⟩ := Fin.ext (by dsimp only; omega)
          rw [h1, h2]; exact hle)
        (n - 1 - i.val) (by omega) (by have : i.val < j.val := hij; omega)
      simp only [revLehmer] at hres
      have h1 : (⟨n - 1 - (n - 2 - j.val + 1), by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
      have h3 : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
      rw [h1, h3] at hres; exact hres
    · intro h r hr hle l hl hrl
      exact h ⟨n - 1 - (r + 1), by omega⟩ (by dsimp only; omega)
        (by
          have h2 : (⟨n - 1 - (r + 1) + 1, by omega⟩ : Fin n) = ⟨n - 1 - r, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h2]; exact hle)
        ⟨n - 1 - l, by omega⟩ (by show n - 1 - l < n - 1 - (r + 1); omega)
  rw [hiff]
  constructor
  · intro hst i j k hj hij hjk ⟨h1, h2, h3⟩
    let S := (Finset.univ : Finset (Fin n)).filter fun a => a < j ∧ π a < π k
    have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, h1⟩⟩
    let i' := S.max' hSne
    have hi'm := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hi'max : ∀ a : Fin n, a < j → π a < π k → a ≤ i' := fun a ha hpk =>
      Finset.le_max' S a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hpk⟩)
    have htj : lehmerTable π j ≤ lehmerTable π ⟨j.val + 1, hj⟩ := by
      unfold lehmerTable; apply Finset.card_le_card; intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      refine ⟨?_, lt_trans hs.2 h3⟩
      have hne : s ≠ ⟨j.val + 1, hj⟩ := fun heq => by rw [heq] at hs; exact not_lt.mpr (le_of_lt h3) hs.2
      have h1s : j.val < s.val := hs.1
      have h2s : s.val ≠ j.val + 1 := fun h => hne (Fin.ext h)
      show j.val + 1 < s.val; omega
    have hlt_ti' : lehmerTable π i' < lehmerTable π j := by
      unfold lehmerTable
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun s hs => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        refine ⟨?_, lt_trans hs.2 (lt_trans hi'm.2.2 h2)⟩
        have hnotlt : ¬ (s < j) := fun hsj => not_le.mpr hs.1 (hi'max s hsj (lt_trans hs.2 hi'm.2.2))
        have hnej : s ≠ j := fun heq => by rw [heq] at hs; exact not_lt.mpr (le_of_lt (lt_trans hi'm.2.2 h2)) hs.2
        have : ¬ (s.val < j.val) := hnotlt
        have : s.val ≠ j.val := fun h => hnej (Fin.ext h)
        show j.val < s.val; omega
      · have hk : k ∈ (Finset.univ : Finset (Fin n)).filter (fun s => j < s ∧ π s < π j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show j.val < k.val; omega, h2⟩
        rw [← heq] at hk
        exact not_lt.mpr (le_of_lt hi'm.2.2) (Finset.mem_filter.mp hk).2.2
    have hge := hst j hj htj i' hi'm.2.1
    omega
  · intro hav j hj htj i hij
    by_contra hlt
    have hlt' : lehmerTable π i < lehmerTable π j := by omega
    have hpij : π i < π j := lt_of_lehmerTable_le π hij (le_of_lt hlt')
    have hpjj1 : π j < π ⟨j.val + 1, hj⟩ := lt_of_lehmerTable_le π (by show j.val < j.val + 1; omega) htj
    obtain ⟨k, hjk, hik, hkj⟩ := exists_between_of_lehmerTable_lt π hij hpij hlt'
    have hne : k ≠ ⟨j.val + 1, hj⟩ := fun heq => by rw [heq] at hkj; exact not_lt.mpr (le_of_lt hpjj1) hkj
    have hjk1 : j.val + 1 < k.val := by
      have : j.val < k.val := hjk
      have : k.val ≠ j.val + 1 := fun h => hne (Fin.ext h)
      omega
    exact hav i j k hj hij hjk1 ⟨hik, hkj, hpjj1⟩

private theorem steadyPath_equiv_av1342 (n : ℕ) (hn : 1 ≤ n) : Nonempty (SteadyPath n ≃ AV_1342 n) :=
  ⟨(steadyPathEquivUpSeq hn).trans (((revLehmerEquiv n).subtypeEquiv fun π => (isSteadyUpSeq_revLehmer_iff π).symm).symm)⟩

/-! ### Part 4B: `VMDyckPath` Enumeration (`Nat.card (VMDyckPath n) = pCat n`) -/

/-- Sequence encoding of a valley-marked Dyck path of semi-length `n`:
a weakly increasing inversion sequence `d` (`0 = d 0 ≤ d 1 ≤ ... ≤ d (n-1)`) together with
marks `m : Fin n → ℕ` supported only on strict ascents (`d r < d (r + 1)`) and bounded by `r + 1 - d (r + 1)`. -/
private structure VMDyckSeq (n : ℕ) where
  d : InvSeq n
  mono : ∀ (r : ℕ) (hr : r + 1 < n), d.val ⟨r, by omega⟩ ≤ d.val ⟨r + 1, hr⟩
  m : Fin n → ℕ
  m_zero_head : ∀ (h : 0 < n), m ⟨0, h⟩ = 0
  m_zero_flat : ∀ (r : ℕ) (hr : r + 1 < n), d.val ⟨r, by omega⟩ = d.val ⟨r + 1, hr⟩ → m ⟨r + 1, hr⟩ = 0
  m_le : ∀ (r : ℕ) (hr : r + 1 < n), m ⟨r + 1, hr⟩ ≤ (r + 1) - d.val ⟨r + 1, hr⟩

private lemma vmDyckSeq_ext {n : ℕ} {x y : VMDyckSeq n} (hd : x.d = y.d) (hm : x.m = y.m) : x = y := by
  cases x; cases y; simp only at hd hm; subst hd; subst hm; rfl

private lemma vmDyckSeq_grows_rulePCat : GrowsByRule VMDyckSeq rulePCat := by
  classical
  let lbl : ∀ n, VMDyckSeq (n + 1) → ℕ := fun n x => n + 1 - x.d.val ⟨n, by omega⟩
  let par : ∀ n, VMDyckSeq (n + 2) → VMDyckSeq (n + 1) := fun n y =>
    { d := dropRight y.d
      mono := fun r hr => y.mono r (by omega)
      m := fun i => y.m ⟨i.val, by omega⟩
      m_zero_head := fun _ => y.m_zero_head (by omega)
      m_zero_flat := fun r hr hflat => y.m_zero_flat r (by omega) hflat
      m_le := fun r hr => y.m_le r (by omega) }
  have huniq1 : ∀ x y : VMDyckSeq 1, x = y := fun x y => by
    apply vmDyckSeq_ext
    · apply Subtype.ext; funext i
      have hx : x.d.val i ≤ i.val := x.d.prop i
      have hy : y.d.val i ≤ i.val := y.d.prop i
      have hi : i.val < 1 := i.isLt
      omega
    · funext i
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
      rw [hi, x.m_zero_head, y.m_zero_head]
  refine ⟨lbl, par, ?_, huniq1, ?_⟩
  · let x0 : VMDyckSeq 1 :=
      { d := ⟨fun _ => 0, fun _ => Nat.zero_le _⟩
        mono := fun _ hr => by omega
        m := fun _ => 0
        m_zero_head := fun _ => rfl
        m_zero_flat := fun _ hr _ => by omega
        m_le := fun _ hr => by omega }
    refine ⟨x0, by simp [lbl, x0, rulePCat], fun y _ => huniq1 y x0⟩
  · intro n x
    set dlast := x.d.val ⟨n, by omega⟩
    have hdlast_le : dlast ≤ n := x.d.prop ⟨n, by omega⟩
    set k := n + 1 - dlast
    have hk_pos : 1 ≤ k := by omega
    let paramType := (Σ i : Fin k, Fin (i.val + 1)) ⊕ Unit
    let mkChild : paramType → VMDyckSeq (n + 2)
      | Sum.inl ⟨i, mv⟩ =>
        { d := snocInv x.d (n + 1 - i.val) (by omega)
          mono := fun r hr => by
            by_cases hrn : r + 1 < n + 1
            · simp only [snocInv, hrn, show r < n + 1 by omega, ↓reduceDIte]
              exact x.mono r hrn
            · have hr_eq : r = n := by omega
              simp only [snocInv, hr_eq, show n < n + 1 by omega, show ¬ (n + 1 < n + 1) by omega, ↓reduceDIte]
              change dlast ≤ n + 1 - i.val; omega
          m := fun idx => if h : idx.val < n + 1 then x.m ⟨idx.val, h⟩ else mv.val
          m_zero_head := fun _ => by simpa using x.m_zero_head (by omega)
          m_zero_flat := fun r hr hflat => by
            by_cases hrn : r + 1 < n + 1
            · simp only [snocInv, hrn, show r < n + 1 by omega, ↓reduceDIte] at hflat
              simp only [hrn, ↓reduceDIte]
              exact x.m_zero_flat r hrn hflat
            · have hr_eq : r = n := by omega
              simp only [snocInv, hr_eq, show n < n + 1 by omega, show ¬ (n + 1 < n + 1) by omega, ↓reduceDIte] at hflat
              change dlast = n + 1 - i.val at hflat; omega
          m_le := fun r hr => by
            by_cases hrn : r + 1 < n + 1
            · simp only [snocInv, hrn, ↓reduceDIte]; exact x.m_le r hrn
            · have hr_eq : r = n := by omega
              simp only [snocInv, hr_eq, show ¬ (n + 1 < n + 1) by omega, ↓reduceDIte]
              have := mv.isLt; omega }
      | Sum.inr () =>
        { d := snocInv x.d dlast (by omega)
          mono := fun r hr => by
            by_cases hrn : r + 1 < n + 1
            · simp only [snocInv, hrn, show r < n + 1 by omega, ↓reduceDIte]
              exact x.mono r hrn
            · have hr_eq : r = n := by omega
              simp only [snocInv, hr_eq, show n < n + 1 by omega, show ¬ (n + 1 < n + 1) by omega, ↓reduceDIte]
              exact le_rfl
          m := fun idx => if h : idx.val < n + 1 then x.m ⟨idx.val, h⟩ else 0
          m_zero_head := fun _ => by simpa using x.m_zero_head (by omega)
          m_zero_flat := fun r hr hflat => by
            by_cases hrn : r + 1 < n + 1
            · simp only [snocInv, hrn, show r < n + 1 by omega, ↓reduceDIte] at hflat
              simp only [hrn, ↓reduceDIte]
              exact x.m_zero_flat r hrn hflat
            · simp only [hrn, ↓reduceDIte]
          m_le := fun r hr => by
            by_cases hrn : r + 1 < n + 1
            · simp only [snocInv, hrn, ↓reduceDIte]; exact x.m_le r hrn
            · simp only [hrn, ↓reduceDIte]; exact Nat.zero_le _ }
    have hmk_par : ∀ p : paramType, par n (mkChild p) = x := by
      rintro (⟨i, mv⟩ | ⟨⟩) <;> {
        apply vmDyckSeq_ext
        · exact dropRight_snocInv x.d _ (by omega)
        · funext idx; simp [par, mkChild, idx.isLt] }
    have hmk_lbl : ∀ p : paramType, lbl (n + 1) (mkChild p) =
        match p with | Sum.inl ⟨i, _⟩ => i.val + 1 | Sum.inr () => k + 1 := by
      rintro (⟨i, mv⟩ | ⟨⟩) <;> { simp only [lbl, mkChild, snocInv, show ¬ (n + 1 < n + 1) by omega, ↓reduceDIte]; omega }
    have hmk_inj : Function.Injective mkChild := by
      intro p1 p2 heq
      have hlbl := congrArg (lbl (n + 1)) heq
      rw [hmk_lbl, hmk_lbl] at hlbl
      cases p1 with
      | inr _ =>
        cases p2 with
        | inr _ => rfl
        | inl q => dsimp only at hlbl; omega
      | inl q1 =>
        cases p2 with
        | inr _ => dsimp only at hlbl; omega
        | inl q2 =>
          rcases q1 with ⟨i1, m1⟩; rcases q2 with ⟨i2, m2⟩
          dsimp only at hlbl
          have hi : i1 = i2 := Fin.ext (by omega)
          subst hi
          have hm : m1 = m2 := by
            have hlast := congrArg (fun y : VMDyckSeq (n + 2) => y.m ⟨n + 1, by omega⟩) heq
            simp only [mkChild, show ¬ (n + 1 < n + 1) by omega, ↓reduceDIte] at hlast
            exact Fin.ext hlast
          subst hm; rfl
    refine ⟨(Finset.univ : Finset paramType).image mkChild, ?_, ?_⟩
    · intro y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨p, rfl⟩; exact hmk_par p
      · intro hpar
        have hd_eq : dropRight y.d = x.d := congrArg VMDyckSeq.d hpar
        have hm_eq : ∀ i : Fin (n + 1), y.m ⟨i.val, by omega⟩ = x.m i := fun i =>
          congrFun (congrArg VMDyckSeq.m hpar) i
        have hmono_last : dlast ≤ y.d.val ⟨n + 1, by omega⟩ := by
          have := y.mono n (by omega)
          have hprev : y.d.val ⟨n, by omega⟩ = dlast := congrFun (congrArg Subtype.val hd_eq) ⟨n, by omega⟩
          rwa [hprev] at this
        have hle_last : y.d.val ⟨n + 1, by omega⟩ ≤ n + 1 := y.d.prop ⟨n + 1, by omega⟩
        by_cases hflat : y.d.val ⟨n + 1, by omega⟩ = dlast
        · refine ⟨Sum.inr (), ?_⟩
          apply vmDyckSeq_ext
          · apply Subtype.ext; funext idx
            by_cases hidx : idx.val < n + 1
            · simp only [mkChild, snocInv, hidx, ↓reduceDIte]
              exact (congrFun (congrArg Subtype.val hd_eq) ⟨idx.val, hidx⟩).symm
            · have hEq : idx = ⟨n + 1, by omega⟩ := Fin.ext (by have := idx.isLt; dsimp only; omega)
              rw [hEq]; simp [mkChild, snocInv, hflat]
          · funext idx
            by_cases hidx : idx.val < n + 1
            · simp only [mkChild, hidx, ↓reduceDIte]; exact (hm_eq ⟨idx.val, hidx⟩).symm
            · have hEq : idx = ⟨n + 1, by omega⟩ := Fin.ext (by have := idx.isLt; dsimp only; omega)
              rw [hEq]; simp only [mkChild, show ¬ (n + 1 < n + 1) by omega, ↓reduceDIte]
              have hprev : y.d.val ⟨n, by omega⟩ = y.d.val ⟨n + 1, by omega⟩ := by
                rw [hflat]; exact congrFun (congrArg Subtype.val hd_eq) ⟨n, by omega⟩
              exact (y.m_zero_flat n (by omega) hprev).symm
        · let iv : ℕ := n + 1 - y.d.val ⟨n + 1, by omega⟩
          have hiv : iv < k := by omega
          have hmv : y.m ⟨n + 1, by omega⟩ < iv + 1 := by
            have := y.m_le n (by omega); omega
          refine ⟨Sum.inl ⟨⟨iv, hiv⟩, ⟨y.m ⟨n + 1, by omega⟩, hmv⟩⟩, ?_⟩
          apply vmDyckSeq_ext
          · apply Subtype.ext; funext idx
            by_cases hidx : idx.val < n + 1
            · simp only [mkChild, snocInv, hidx, ↓reduceDIte]
              exact (congrFun (congrArg Subtype.val hd_eq) ⟨idx.val, hidx⟩).symm
            · have hEq : idx = ⟨n + 1, by omega⟩ := Fin.ext (by have := idx.isLt; dsimp only; omega)
              rw [hEq]; simp only [mkChild, snocInv, show ¬ (n + 1 < n + 1) by omega, ↓reduceDIte]; omega
          · funext idx
            by_cases hidx : idx.val < n + 1
            · simp only [mkChild, hidx, ↓reduceDIte]; exact (hm_eq ⟨idx.val, hidx⟩).symm
            · have hEq : idx = ⟨n + 1, by omega⟩ := Fin.ext (by have := idx.isLt; dsimp only; omega)
              rw [hEq]; simp [mkChild]
    · rw [Finset.image_val_of_injOn (fun a _ b _ h => hmk_inj h), Multiset.map_map]
      have hcomp : ((lbl (n + 1)) ∘ mkChild) =
          fun p => match p with | Sum.inl ⟨i, _⟩ => i.val + 1 | Sum.inr () => k + 1 :=
        funext hmk_lbl
      rw [hcomp]
      simp only [rulePCat]
      have hsum_univ : (Finset.univ : Finset paramType) =
          (Finset.univ : Finset (Σ i : Fin k, Fin (i.val + 1))).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          ({Sum.inr ()} : Finset paramType) := by ext (a | ⟨⟩) <;> simp
      have hdisj : Disjoint
          ((Finset.univ : Finset (Σ i : Fin k, Fin (i.val + 1))).map ⟨Sum.inl, Sum.inl_injective⟩)
          ({Sum.inr ()} : Finset paramType) := by simp [Finset.disjoint_singleton_right]
      rw [hsum_univ, ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val, Multiset.map_add]
      have hrhs : ((((List.range k).flatMap fun i => List.replicate (i + 1) (i + 1)) ++ [k + 1] : List ℕ) : Multiset ℕ) =
          (((List.range k).flatMap fun i => List.replicate (i + 1) (i + 1) : List ℕ) : Multiset ℕ) + {k + 1} := by
        rw [← Multiset.coe_add]; rfl
      rw [hrhs]
      congr 1
      rw [Finset.map_val, Multiset.map_map]
      apply Multiset.ext.mpr; intro x
      rw [Multiset.count_map]
      dsimp only [Function.comp_def, Function.Embedding.coeFn_mk]
      have hcount_lhs : (Multiset.filter (fun p : Σ i : Fin k, Fin (i.val + 1) => x = p.1.val + 1)
          (Finset.univ : Finset (Σ i : Fin k, Fin (i.val + 1))).val).card =
          if 1 ≤ x ∧ x ≤ k then x else 0 := by
        change ((Finset.univ : Finset (Σ i : Fin k, Fin (i.val + 1))).filter
          fun p => x = p.1.val + 1).card = _
        split_ifs with hx
        · let ix : Fin k := ⟨x - 1, by omega⟩
          have hbij : ((Finset.univ : Finset (Σ i : Fin k, Fin (i.val + 1))).filter
              fun p => x = p.1.val + 1).card = (Finset.univ : Finset (Fin (ix.val + 1))).card := by
            refine Finset.card_bij (fun p hp => by
              have h1 : p.1 = ix := Fin.ext (by have := (Finset.mem_filter.mp hp).2; dsimp [ix]; omega)
              exact h1 ▸ p.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro p1 hp1 p2 hp2 heq
              have h1 : p1.1 = ix := Fin.ext (by have := (Finset.mem_filter.mp hp1).2; dsimp [ix]; omega)
              have h2 : p2.1 = ix := Fin.ext (by have := (Finset.mem_filter.mp hp2).2; dsimp [ix]; omega)
              rcases p1 with ⟨i1, m1⟩; rcases p2 with ⟨i2, m2⟩
              dsimp only at h1 h2 heq; subst h1; subst h2; simpa using heq
            · intro m _
              refine ⟨⟨ix, m⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [ix]; omega⟩, rfl⟩
          rw [hbij, Finset.card_fin]; dsimp [ix]; omega
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p _ hEq; omega
      rw [hcount_lhs, Multiset.coe_count, List.count_flatMap]
      have hgen : ∀ m, ((List.range m).map fun i => (List.replicate (i + 1) (i + 1)).count x).sum =
          if 1 ≤ x ∧ x ≤ m then x else 0 := by
        intro m; induction m with
        | zero => simp; omega
        | succ r ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton, List.sum_singleton,
              List.count_replicate]
          by_cases hxr : x = r + 1
          · subst hxr; simp
          · have hbeq : ((r + 1) == x) = false := beq_false_of_ne (Ne.symm hxr)
            rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            split_ifs <;> omega
      exact (hgen k).symm

private lemma dyck_iff_mono_upSeq {n : ℕ} (hn : 1 ≤ n) (d : SteadyUpSeq n) :
    numW (pathOfUpSeq hn d.val) = 0 ↔ ∀ (r : ℕ) (hr : r + 1 < n), d.val.val ⟨r, by omega⟩ ≤ d.val.val ⟨r + 1, hr⟩ := by
  have hpref_W : ∀ k (hk : 1 ≤ k) (hkn : k ≤ n),
      (prefixOfUpSeq d.val k hkn).count .W = 0 ↔
        ∀ (r : ℕ) (hr : r + 1 < k), d.val.val ⟨r, by omega⟩ ≤ d.val.val ⟨r + 1, by omega⟩ := by
    intro k; induction k with
    | zero => intro hk; omega
    | succ m ih =>
      cases m with
      | zero => intro _ _; simp [prefixOfUpSeq]
      | succ q =>
        intro _ hkn
        simp only [prefixOfUpSeq, List.count_append, List.count_singleton]
        have hU_W : (PathStep.U == PathStep.W) = false := rfl
        have hlast_W : ([PathStep.U].count .W) = 0 := rfl
        have hDW : (PathStep.D == PathStep.W) = false := rfl
        have hB_W : (dwBlock (d.val.val ⟨q, by omega⟩) (d.val.val ⟨q + 1, by omega⟩)).count .W = 0 ↔
            d.val.val ⟨q, by omega⟩ ≤ d.val.val ⟨q + 1, by omega⟩ := by
          unfold dwBlock; split_ifs with hle
          · simp [List.count_replicate, hDW, hle]
          · simp only [List.count_replicate, beq_self_eq_true, ↓reduceIte]; omega
        rw [Nat.add_eq_zero_iff, Nat.add_eq_zero_iff, ih (by omega) (by omega), hB_W]
        simp only [hU_W, Bool.false_eq_true, ↓reduceIte, and_true]
        constructor
        · rintro ⟨h1, h2⟩ r hr
          by_cases hlt : r + 1 < q + 1
          · exact h1 r hlt
          · have : r = q := by omega
            subst this; exact h2
        · intro hall
          exact ⟨fun r hr => hall r (by omega), hall q (by omega)⟩
  unfold numW pathOfUpSeq
  rw [List.count_append]
  have hDW : (PathStep.D == PathStep.W) = false := rfl
  have hD_W : (List.replicate (n - d.val.val ⟨n - 1, by omega⟩) PathStep.D).count .W = 0 := by
    simp [List.count_replicate, hDW]
  rw [hD_W, add_zero]
  exact hpref_W n hn le_rfl

/-- Helper: index of `U_r` in `pathOfUpSeq hn d` for a weakly increasing `d` is `r + d r`! -/
private lemma prefixOfUpSeq_length_mono {n : ℕ} (d : InvSeq n)
    (hmono : ∀ (r : ℕ) (hr : r + 1 < n), d.val ⟨r, by omega⟩ ≤ d.val ⟨r + 1, hr⟩) :
    ∀ k (hk : 1 ≤ k) (hkn : k ≤ n),
      (prefixOfUpSeq d k hkn).length = k + d.val ⟨k - 1, by omega⟩ := by
  intro k; induction k with
  | zero => intro hk; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ hkn
      have hd0 : d.val ⟨0, by omega⟩ = 0 := by have := d.prop ⟨0, by omega⟩; dsimp only at this; omega
      simp [prefixOfUpSeq, hd0]
    | succ q =>
      intro _ hkn
      have hih := ih (by omega) (by omega)
      have hle := hmono q (by omega)
      simp only [prefixOfUpSeq, List.length_append, List.length_singleton, hih]
      simp only [Nat.add_sub_cancel]
      have hBlen : (dwBlock (d.val ⟨q, by omega⟩) (d.val ⟨q + 1, by omega⟩)).length =
          d.val ⟨q + 1, by omega⟩ - d.val ⟨q, by omega⟩ := by
        unfold dwBlock; rw [if_pos hle]; simp
      rw [hBlen]; omega

private lemma pathOfUpSeq_valleys_mono {n : ℕ} (hn : 1 ≤ n) (d : InvSeq n)
    (hmono : ∀ (r : ℕ) (hr : r + 1 < n), d.val ⟨r, by omega⟩ ≤ d.val ⟨r + 1, hr⟩) :
    let P := pathOfUpSeq hn d
    (∀ idx : ℕ, isValley P idx ↔
      ∃ (r : ℕ) (hr : r + 1 < n), d.val ⟨r, by omega⟩ < d.val ⟨r + 1, hr⟩ ∧
        idx = (r + 1) + d.val ⟨r + 1, hr⟩) ∧
    (∀ (r : ℕ) (hr : r + 1 < n),
      (pathPos P ((r + 1) + d.val ⟨r + 1, hr⟩)).2 = ((r + 1 : ℕ) : ℤ) - (d.val ⟨r + 1, hr⟩ : ℤ)) := by
  set P := pathOfUpSeq hn d
  have hpre_take : ∀ m (hm : 1 ≤ m) (hmn : m ≤ n),
      P.take (prefixOfUpSeq d m hmn).length = prefixOfUpSeq d m hmn := by
    intro m hm hmn
    have hgen : ∀ q (hq : m ≤ q) (hqn : q ≤ n),
        (prefixOfUpSeq d q hqn).take (prefixOfUpSeq d m hmn).length = prefixOfUpSeq d m hmn := by
      intro q; induction q with
      | zero => intro hq; omega
      | succ s ihs =>
        intro hq hqn
        by_cases hmq : m = s + 1
        · subst hmq; exact List.take_length
        · cases s with
          | zero => omega
          | succ s' =>
            simp only [prefixOfUpSeq]
            have hle : (prefixOfUpSeq d m hmn).length ≤ (prefixOfUpSeq d (s' + 1) (by omega)).length := by
              rw [prefixOfUpSeq_length_mono d hmono m hm hmn, prefixOfUpSeq_length_mono d hmono (s' + 1) (by omega) (by omega)]
              simp only [Nat.add_sub_cancel]
              have hmon : ∀ a b (ha : a < n) (hb : b < n), a ≤ b → d.val ⟨a, ha⟩ ≤ d.val ⟨b, hb⟩ := by
                intro a b ha hb hab
                induction b with
                | zero =>
                  have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
                  subst ha0; exact le_rfl
                | succ t iht =>
                  by_cases h : a = t + 1
                  · subst h; exact le_rfl
                  · exact le_trans (iht (by omega) (by omega)) (hmono t hb)
              have := hmon (m - 1) s' (by omega) (by omega) (by omega); omega
            rw [List.append_assoc, List.take_append_of_le_length hle]; exact ihs (by omega) (by omega)
    have hfull := hgen n hmn le_rfl
    have hle : (prefixOfUpSeq d m hmn).length ≤ (prefixOfUpSeq d n le_rfl).length := by
      have := congrArg List.length hfull; simp only [List.length_take] at this; omega
    change (prefixOfUpSeq d n le_rfl ++ _).take _ = _
    rw [List.take_append_of_le_length hle]; exact hfull
  have hP_len : P.length = 2 * n := by
    simp only [P, pathOfUpSeq, List.length_append, List.length_replicate,
      prefixOfUpSeq_length_mono d hmono n hn le_rfl]
    have := d.prop ⟨n - 1, by omega⟩; dsimp only at this; omega
  have hU_pos : ∀ (r : ℕ) (hr : r < n), P[r + d.val ⟨r, hr⟩]? = some .U := by
    intro r hr
    have hlen := prefixOfUpSeq_length_mono d hmono (r + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hlen
    have hlast := (prefixOfUpSeq_cone_and_noDW d (r + 1) (by omega) (by omega)).2.2
    have htake := hpre_take (r + 1) (by omega) (by omega)
    have hidx : r + d.val ⟨r, hr⟩ < (prefixOfUpSeq d (r + 1) (by omega)).length := by rw [hlen]; omega
    have h1 : (prefixOfUpSeq d (r + 1) (by omega))[r + d.val ⟨r, hr⟩]? = some .U := by
      rw [List.getLast?_eq_getElem?, hlen] at hlast
      simpa [show r + 1 + d.val ⟨r, hr⟩ - 1 = r + d.val ⟨r, hr⟩ by omega] using hlast
    rw [← htake, List.getElem?_take_of_lt hidx] at h1
    exact h1
  have hheight : ∀ (r : ℕ) (hr : r + 1 < n),
      (pathPos P ((r + 1) + d.val ⟨r + 1, hr⟩)).2 = ((r + 1 : ℕ) : ℤ) - (d.val ⟨r + 1, hr⟩ : ℤ) := by
    intro r hr
    have hlen := prefixOfUpSeq_length_mono d hmono (r + 2) (by omega) (by omega)
    have hend := prefixOfUpSeq_end d (r + 2) (by omega) (by omega)
    have hidx2 : (⟨r + 2 - 1, by omega⟩ : Fin n) = ⟨r + 1, hr⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx2] at hlen hend
    have htake := hpre_take (r + 2) (by omega) (by omega)
    have hpos_full : pathPos P ((r + 2) + d.val ⟨r + 1, hr⟩) =
        (((r + 2 : ℕ) : ℤ) + (d.val ⟨r + 1, hr⟩ : ℤ), ((r + 2 : ℕ) : ℤ) - (d.val ⟨r + 1, hr⟩ : ℤ)) := by
      have : pathPos (P.take (prefixOfUpSeq d (r + 2) (by omega)).length) (prefixOfUpSeq d (r + 2) (by omega)).length =
          pathPos P (prefixOfUpSeq d (r + 2) (by omega)).length := by
        simp only [pathPos, List.take_take, Nat.min_self]
      rw [← hlen, ← this, htake]; exact hend
    have hlt : (r + 1) + d.val ⟨r + 1, hr⟩ < P.length := by
      have := d.prop ⟨r + 1, hr⟩; dsimp only at this; omega
    have hsucc := pathPos_succ P hlt
    have hU := hU_pos (r + 1) hr
    rw [List.getElem?_eq_getElem hlt] at hU
    have hU' : P[(r + 1) + d.val ⟨r + 1, hr⟩]'hlt = .U := Option.some.inj hU
    rw [show (r + 1) + d.val ⟨r + 1, hr⟩ + 1 = (r + 2) + d.val ⟨r + 1, hr⟩ by omega, hpos_full, hU'] at hsucc
    have h2 := congrArg Prod.snd hsucc; simp only [stepDy] at h2; push_cast at h2 ⊢; omega
  refine ⟨?_, hheight⟩
  -- Characterize all valleys in `prefixOfUpSeq d m hm` by induction!
  have hval_pre : ∀ m (hm : 1 ≤ m) (hmn : m ≤ n) (idx : ℕ),
      isValley (prefixOfUpSeq d m hmn) idx ↔
        ∃ (r : ℕ) (hr : r + 1 < m), d.val ⟨r, by omega⟩ < d.val ⟨r + 1, by omega⟩ ∧
          idx = (r + 1) + d.val ⟨r + 1, by omega⟩ := by
    intro m; induction m with
    | zero => intro hm; omega
    | succ s ih =>
      cases s with
      | zero =>
        intro _ _ idx
        constructor
        · rintro ⟨h1, h2, _, _⟩; simp [prefixOfUpSeq] at h2; omega
        · rintro ⟨r, hr, _⟩; omega
      | succ q =>
        intro _ hkn idx
        set Q := prefixOfUpSeq d (q + 1) (by omega)
        set B := dwBlock (d.val ⟨q, by omega⟩) (d.val ⟨q + 1, by omega⟩)
        have hQlen : Q.length = (q + 1) + d.val ⟨q, by omega⟩ := prefixOfUpSeq_length_mono d hmono (q + 1) (by omega) (by omega)
        have hBlen : B.length = d.val ⟨q + 1, by omega⟩ - d.val ⟨q, by omega⟩ := by
          unfold B dwBlock; rw [if_pos (hmono q (by omega))]; simp
        have hQBlen : (Q ++ B).length = (q + 1) + d.val ⟨q + 1, by omega⟩ := by
          have := hmono q (by omega); simp only [List.length_append, hQlen, hBlen]; omega
        change isValley (Q ++ B ++ [.U]) idx ↔ _
        constructor
        · rintro ⟨hpos, hlt, hD, hU⟩
          by_cases hltQ : idx < Q.length
          · rw [List.append_assoc, List.getElem?_append_left (by omega)] at hD
            rw [List.append_assoc, List.getElem?_append_left hltQ] at hU
            obtain ⟨r, hr, hlt_d, hidx⟩ := (ih (by omega) (by omega) idx).mp ⟨hpos, hltQ, hD, hU⟩
            exact ⟨r, by omega, hlt_d, hidx⟩
          · have hidx_end : idx = (Q ++ B).length := by
              by_contra hne
              have hltQB : idx < (Q ++ B).length := by
                simp only [List.length_append, List.length_singleton] at hlt hne ⊢; omega
              rw [List.getElem?_append_left hltQB, List.getElem?_append_right (by omega)] at hU
              unfold B dwBlock at hU; rw [if_pos (hmono q (by omega))] at hU
              rw [List.getElem?_replicate] at hU; split_ifs at hU; cases hU
            have hBpos : 0 < B.length := by
              by_contra h0
              have hB0 : B = [] := List.eq_nil_of_length_eq_zero (by omega)
              rw [hidx_end, hB0, List.append_nil, List.getElem?_append_left (by omega)] at hD
              have hQlast := (prefixOfUpSeq_cone_and_noDW d (q + 1) (by omega) (by omega)).2.2
              rw [List.getLast?_eq_getElem?] at hQlast
              rw [hQlast] at hD; cases hD
            refine ⟨q, by omega, by omega, ?_⟩
            rw [hidx_end, hQBlen]
        · rintro ⟨r, hr, hlt_d, rfl⟩
          by_cases hltq : r + 1 < q + 1
          · obtain ⟨h1, h2, hD, hU⟩ := (ih (by omega) (by omega) _).mpr ⟨r, hltq, hlt_d, rfl⟩
            change r + 1 + d.val ⟨r + 1, _⟩ < Q.length at h2
            refine ⟨h1, by simp; omega, ?_, ?_⟩
            · rw [List.append_assoc, List.getElem?_append_left (by omega)]; exact hD
            · rw [List.append_assoc, List.getElem?_append_left h2]; exact hU
          · have hr_eq : r = q := by omega
            subst r
            have hidx_eq : (q + 1) + d.val ⟨q + 1, by omega⟩ = (Q ++ B).length := hQBlen.symm
            refine ⟨by omega, by rw [hidx_eq]; simp, ?_, ?_⟩
            · rw [hidx_eq, List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_right (by simp only [List.length_append]; omega)]
              unfold B dwBlock; rw [if_pos (hmono q (by omega)), List.getElem?_replicate, if_pos (by simp only [List.length_append, List.length_replicate] at *; omega)]
            · rw [hidx_eq, List.getElem?_append_right le_rfl]; simp
  intro idx
  set P1 := prefixOfUpSeq d n le_rfl
  set Dtail := List.replicate (n - d.val ⟨n - 1, by omega⟩) PathStep.D
  change isValley (P1 ++ Dtail) idx ↔ _
  constructor
  · rintro ⟨h1, h2, hD, hU⟩
    have hlt1 : idx < P1.length := by
      by_contra hge
      rw [List.getElem?_append_right (by omega)] at hU
      simp only [Dtail, List.getElem?_replicate] at hU; split_ifs at hU; cases hU
    rw [List.getElem?_append_left (by omega)] at hD
    rw [List.getElem?_append_left hlt1] at hU
    exact (hval_pre n hn le_rfl idx).mp ⟨h1, hlt1, hD, hU⟩
  · intro h
    obtain ⟨h1, h2, hD, hU⟩ := (hval_pre n hn le_rfl idx).mpr h
    change idx < P1.length at h2
    exact ⟨h1, by simp; omega, by rw [List.getElem?_append_left (by omega)]; exact hD,
           by rw [List.getElem?_append_left h2]; exact hU⟩

private noncomputable def vmDyckPathEquivSeq {n : ℕ} (hn : 1 ≤ n) : VMDyckPath n ≃ VMDyckSeq n := by
  classical
  let toSeq (V : VMDyckPath n) : VMDyckSeq n := by
    let d := upSeqOfPath hn ⟨V.path, V.isDyck.1⟩
    have hpath : pathOfUpSeq hn d.val = V.path :=
      congrArg Subtype.val ((steadyPathEquivUpSeq hn).left_inv ⟨V.path, V.isDyck.1⟩)
    have hmono : ∀ (r : ℕ) (hr : r + 1 < n), d.val.val ⟨r, by omega⟩ ≤ d.val.val ⟨r + 1, hr⟩ :=
      (dyck_iff_mono_upSeq hn d).mp (hpath ▸ V.isDyck.2)
    have hval := pathOfUpSeq_valleys_mono hn d.val hmono
    rw [hpath] at hval
    exact
      { d := d.val
        mono := hmono
        m := fun r => if r.val = 0 then 0 else V.mark (r.val + d.val.val r)
        m_zero_head := fun _ => by simp
        m_zero_flat := fun r hr hflat => by
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          apply V.mark_zero_of_not_valley
          rw [hval.1]
          rintro ⟨q, hq, hlt, heq⟩
          have hqr : q = r := by
            by_contra hne
            have hmon : ∀ a b (ha : a < n) (hb : b < n), a ≤ b → d.val.val ⟨a, ha⟩ ≤ d.val.val ⟨b, hb⟩ := by
              intro a b ha hb hab; induction b with
              | zero =>
                have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
                subst ha0; exact le_rfl
              | succ t iht =>
                by_cases h : a = t + 1
                · subst h; exact le_rfl
                · exact le_trans (iht (by omega) (by omega)) (hmono t hb)
            rcases lt_or_gt_of_ne hne with h1 | h2
            · have := hmon (q + 1) (r + 1) hq hr (by omega); omega
            · have := hmon (r + 1) (q + 1) hr hq (by omega); omega
          subst hqr; omega
        m_le := fun r hr => by
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          by_cases hval_r : isValley V.path ((r + 1) + d.val.val ⟨r + 1, hr⟩)
          · have hle := V.mark_le_height _ hval_r
            rw [hval.2 r hr] at hle
            have := d.val.prop ⟨r + 1, hr⟩; dsimp only at this; omega
          · rw [V.mark_zero_of_not_valley _ hval_r]; exact Nat.zero_le _ }
  let ofSeq (S : VMDyckSeq n) : VMDyckPath n := by
    have hst : IsSteadyUpSeq S.d := by
      intro r hr hle l hl hrl
      have hmon : ∀ a b (ha : a < n) (hb : b < n), a ≤ b → S.d.val ⟨a, ha⟩ ≤ S.d.val ⟨b, hb⟩ := by
        intro a b ha hb hab; induction b with
        | zero =>
          have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
          subst ha0; exact le_rfl
        | succ t iht =>
          by_cases h : a = t + 1
          · subst h; exact le_rfl
          · exact le_trans (iht (by omega) (by omega)) (S.mono t hb)
      exact hmon (r + 1) l hr hl (by omega)
    let d : SteadyUpSeq n := ⟨S.d, hst⟩
    have hdyck : IsDyckPath n (pathOfUpSeq hn S.d) :=
      ⟨pathOfUpSeq_isSteady hn d, (dyck_iff_mono_upSeq hn d).mpr S.mono⟩
    have hval := pathOfUpSeq_valleys_mono hn S.d S.mono
    let mk : ℕ → ℕ := fun idx =>
      if h : ∃ (r : ℕ) (hr : r + 1 < n), S.d.val ⟨r, by omega⟩ < S.d.val ⟨r + 1, hr⟩ ∧ idx = (r + 1) + S.d.val ⟨r + 1, hr⟩ then
        S.m ⟨h.choose + 1, h.choose_spec.choose⟩
      else 0
    exact
      { path := pathOfUpSeq hn S.d
        isDyck := hdyck
        mark := mk
        mark_zero_of_not_valley := fun idx hnv => by
          rw [hval.1] at hnv; simp [mk, hnv]
        mark_le_height := fun idx hv => by
          have hv' := (hval.1 idx).mp hv
          simp only [mk, dif_pos hv']
          set r := hv'.choose
          have hr : r + 1 < n := hv'.choose_spec.choose
          have hspec := hv'.choose_spec.choose_spec
          conv_rhs => rw [hspec.2, hval.2 r hr]
          have hle := S.m_le r hr
          have hdle := S.d.prop ⟨r + 1, hr⟩; dsimp only at hdle
          change (S.m ⟨r + 1, hr⟩ : ℤ) ≤ _
          omega }
  have hmon_gen : ∀ (d : InvSeq n),
      (∀ (r : ℕ) (hr : r + 1 < n), d.val ⟨r, by omega⟩ ≤ d.val ⟨r + 1, hr⟩) →
      ∀ a b (ha : a < n) (hb : b < n), a ≤ b → d.val ⟨a, ha⟩ ≤ d.val ⟨b, hb⟩ := by
    intro d hmono a b ha hb hab; induction b with
    | zero =>
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha0; exact le_rfl
    | succ t iht =>
      by_cases h : a = t + 1
      · subst h; exact le_rfl
      · exact le_trans (iht (by omega) (by omega)) (hmono t hb)
  refine
    { toFun := toSeq
      invFun := ofSeq
      left_inv := fun V => by
        cases V with
        | mk path isDyck mark mz ml =>
          have hpath : pathOfUpSeq hn (upSeqOfPath hn ⟨path, isDyck.1⟩).val = path :=
            congrArg Subtype.val ((steadyPathEquivUpSeq hn).left_inv ⟨path, isDyck.1⟩)
          have hW0 : numW (pathOfUpSeq hn (upSeqOfPath hn ⟨path, isDyck.1⟩).val) = 0 := by
            rw [hpath]; exact isDyck.2
          have hmono : ∀ (r : ℕ) (hr : r + 1 < n),
              (upSeqOfPath hn ⟨path, isDyck.1⟩).val.val ⟨r, by omega⟩ ≤
              (upSeqOfPath hn ⟨path, isDyck.1⟩).val.val ⟨r + 1, hr⟩ :=
            (dyck_iff_mono_upSeq hn _).mp hW0
          have hval := pathOfUpSeq_valleys_mono hn (upSeqOfPath hn ⟨path, isDyck.1⟩).val hmono
          dsimp only [ofSeq, toSeq]
          congr 1
          funext idx
          by_cases hv : isValley path idx
          · have hv' := (hval.1 idx).mp (hpath.symm ▸ hv)
            rw [dif_pos hv']
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            rw [← hv'.choose_spec.choose_spec.2]
          · have hv' : ¬ ∃ (r : ℕ) (hr : r + 1 < n), _ := fun h => hv (hpath ▸ (hval.1 idx).mpr h)
            rw [dif_neg hv', mz idx hv]
      right_inv := fun S => by
        apply vmDyckSeq_ext
        · have hst : IsSteadyUpSeq S.d := fun r hr _ l hl hrl => hmon_gen S.d S.mono (r + 1) l hr hl (by omega)
          exact congrArg Subtype.val ((steadyPathEquivUpSeq hn).right_inv ⟨S.d, hst⟩)
        · have hst : IsSteadyUpSeq S.d := fun r hr _ l hl hrl => hmon_gen S.d S.mono (r + 1) l hr hl (by omega)
          have hd_eq : (upSeqOfPath hn ⟨pathOfUpSeq hn S.d, pathOfUpSeq_isSteady hn ⟨S.d, hst⟩⟩).val = S.d :=
            congrArg Subtype.val ((steadyPathEquivUpSeq hn).right_inv ⟨S.d, hst⟩)
          funext r
          cases hr_val : r.val with
          | zero =>
            have hr0 : r = ⟨0, by omega⟩ := Fin.ext hr_val
            rw [hr0, S.m_zero_head (by omega)]
            simp [toSeq]
          | succ q =>
            have hq : q + 1 < n := by omega
            have hr_eq : r = ⟨q + 1, hq⟩ := Fin.ext hr_val
            rw [hr_eq]
            dsimp only [toSeq, ofSeq]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hd_eq]
            by_cases hlt : S.d.val ⟨q, by omega⟩ < S.d.val ⟨q + 1, hq⟩
            · have hex : ∃ (r' : ℕ) (hr' : r' + 1 < n),
                  S.d.val ⟨r', by omega⟩ < S.d.val ⟨r' + 1, hr'⟩ ∧
                  q + 1 + S.d.val ⟨q + 1, hq⟩ = (r' + 1) + S.d.val ⟨r' + 1, hr'⟩ := ⟨q, hq, hlt, rfl⟩
              rw [dif_pos hex]
              have hch_eq : hex.choose = q := by
                have heq := hex.choose_spec.choose_spec.2
                by_contra hne
                rcases lt_or_gt_of_ne hne with h1 | h2
                · have := hmon_gen S.d S.mono (hex.choose + 1) (q + 1) hex.choose_spec.choose hq (by omega); omega
                · have := hmon_gen S.d S.mono (q + 1) (hex.choose + 1) hq hex.choose_spec.choose (by omega); omega
              congr 1; exact Fin.ext (by dsimp only; omega)
            · have hflat : S.d.val ⟨q, by omega⟩ = S.d.val ⟨q + 1, hq⟩ := le_antisymm (S.mono q hq) (not_lt.mp hlt)
              have hno : ¬ ∃ (r' : ℕ) (hr' : r' + 1 < n),
                  S.d.val ⟨r', by omega⟩ < S.d.val ⟨r' + 1, hr'⟩ ∧
                  q + 1 + S.d.val ⟨q + 1, hq⟩ = (r' + 1) + S.d.val ⟨r' + 1, hr'⟩ := by
                rintro ⟨r', hr', hlt', heq'⟩
                have hr'q : r' = q := by
                  by_contra hne
                  rcases lt_or_gt_of_ne hne with h1 | h2
                  · have := hmon_gen S.d S.mono (r' + 1) (q + 1) hr' hq (by omega); omega
                  · have := hmon_gen S.d S.mono (q + 1) (r' + 1) hq hr' (by omega); omega
                subst hr'q; omega
              rw [dif_neg hno, S.m_zero_flat q hq hflat] }

private theorem card_vmDyckPath (n : ℕ) (hn : 1 ≤ n) : Nat.card (VMDyckPath n) = pCat n := by
  rw [Nat.card_congr (vmDyckPathEquivSeq hn),
      card_eq_ruleCount_of_growsByRule vmDyckSeq_grows_rulePCat n hn,
      ← card_eq_ruleCount_of_growsByRule pCatInvSeq_grows_rulePCat n hn,
      card_pCatInvSeq n hn]

/-! ### Part 4C: Section 9 — Bijection `SteadyPath n ≃ VMDyckPath n` (Theorem 21) -/

/-- Valley-marked steady path (Definition 22 of the paper). -/
private structure VMSteadyPath (n : ℕ) where
  path : List PathStep
  isSteady : IsSteadyPath n path
  mark : ℕ → ℕ
  mark_zero_of_not_valley : ∀ k, ¬ isValley path k → mark k = 0
  mark_le_height : ∀ k, isValley path k → (mark k : ℤ) ≤ (pathPos path k).2
  m2 : ∀ v w, isValley path v → 0 < mark v → path[w]? = some .W → (pathPos path v).2 ≤ (pathPos path w).2
  m3 : ∀ v w, isValley path v → 0 < mark v → path[w]? = some .W → (pathPos path v).2 = (pathPos path w).2 → w < v

private lemma vmSteadyPath_ext {n : ℕ} {X Y : VMSteadyPath n} (hp : X.path = Y.path) (hm : X.mark = Y.mark) : X = Y := by
  cases X; cases Y; simp only at hp hm; subst hp; subst hm; rfl

private def vmTotalMark {n : ℕ} (V : VMSteadyPath n) : ℕ :=
  ∑ k ∈ Finset.range V.path.length, V.mark k

private noncomputable def vmReturnsToMark {n : ℕ} (V : VMSteadyPath n) : ℕ := by
  classical
  exact ((Finset.range V.path.length).filter fun k =>
    isValley V.path k ∧ (V.mark k : ℤ) = (pathPos V.path k).2).card

private def vmOfSteady {n : ℕ} (P : SteadyPath n) : VMSteadyPath n where
  path := P.val
  isSteady := P.prop
  mark := fun _ => 0
  mark_zero_of_not_valley := fun _ _ => rfl
  mark_le_height := fun k hk => by exact (P.prop.2.1 k (le_of_lt hk.2.1)).1
  m2 := fun _ _ _ h => absurd h (Nat.lt_irrefl 0)
  m3 := fun _ _ _ h => absurd h (Nat.lt_irrefl 0)

private def vmOfVMDyck {n : ℕ} (V : VMDyckPath n) : VMSteadyPath n where
  path := V.path
  isSteady := V.isDyck.1
  mark := V.mark
  mark_zero_of_not_valley := V.mark_zero_of_not_valley
  mark_le_height := V.mark_le_height
  m2 := fun _ w _ _ hw => by
    exfalso
    have hcnt : V.path.count .W = 0 := V.isDyck.2
    have hmem : PathStep.W ∈ V.path := List.mem_of_getElem? hw
    exact absurd (List.count_pos_iff.mpr hmem) (by omega)
  m3 := fun _ w _ _ hw => by
    exfalso
    have hcnt : V.path.count .W = 0 := V.isDyck.2
    have hmem : PathStep.W ∈ V.path := List.mem_of_getElem? hw
    exact absurd (List.count_pos_iff.mpr hmem) (by omega)

private lemma vmReturnsToMark_ofSteady {n : ℕ} (P : SteadyPath n) :
    vmReturnsToMark (vmOfSteady P) = returnsToAxis P.val := by
  classical
  unfold vmReturnsToMark vmOfSteady returnsToAxis
  have hiff : ∀ k < P.val.length,
      (isValley P.val k ∧ ((0 : ℕ) : ℤ) = (pathPos P.val k).2) ↔
      (0 < k ∧ (pathPos P.val k).2 = 0) := by
    intro k hk
    constructor
    · rintro ⟨hv, hy⟩; exact ⟨hv.1, hy.symm⟩
    · rintro ⟨hk0, hy0⟩
      refine ⟨⟨hk0, hk, ?_, ?_⟩, hy0.symm⟩
      · -- `P[k - 1]` must be `D` (since `y(k - 1) ≥ 0` and `y(k) = 0`)
        have hsucc := pathPos_succ P.val (show k - 1 < P.val.length by omega)
        have hcone := P.prop.2.1 (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at hsucc
        have hy := congrArg Prod.snd hsucc
        rw [hy0] at hy
        rw [List.getElem?_eq_getElem (by omega)]
        cases hstep : P.val[k - 1]'(by omega) with
        | D => rfl
        | U => simp [hstep, stepDy] at hy; omega
        | W => simp [hstep, stepDy] at hy; omega
      · -- `P[k]` must be `U` (not `D` since `y(k+1) ≥ 0`, not `W` since `P[k-1] = D` and no `DW`)
        have hprevD : P.val[k - 1]'(by omega) = .D := by
          have hsucc := pathPos_succ P.val (show k - 1 < P.val.length by omega)
          have hcone := P.prop.2.1 (k - 1) (by omega)
          rw [show k - 1 + 1 = k by omega] at hsucc
          have hy := congrArg Prod.snd hsucc; rw [hy0] at hy
          cases hstep : P.val[k - 1]'(by omega) with
          | D => rfl
          | U => simp [hstep, stepDy] at hy; omega
          | W => simp [hstep, stepDy] at hy; omega
        have hsucc := pathPos_succ P.val hk
        have hcone := P.prop.2.1 (k + 1) (by omega)
        have hy := congrArg Prod.snd hsucc; rw [hy0] at hy
        rw [List.getElem?_eq_getElem hk]
        cases hstep : P.val[k]'hk with
        | U => rfl
        | D => simp [hstep, stepDy] at hy; omega
        | W =>
          have hno := P.prop.2.2.1 (k - 1) (by omega)
          have hk_eq : k - 1 + 1 = k := by omega
          exact absurd ⟨hprevD, by convert hstep using 2⟩ hno.2
  have hcard : ((Finset.range P.val.length).filter fun k => isValley P.val k ∧ ((0 : ℕ) : ℤ) = (pathPos P.val k).2).card =
      ((Finset.range P.val.length).filter fun k => 0 < k ∧ (pathPos P.val k).2 = 0).card := by
    congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨hk, h⟩ => ⟨hk, (hiff k hk).mp h⟩, fun ⟨hk, h⟩ => ⟨hk, (hiff k hk).mpr h⟩⟩
  rw [hcard]
  have hlist : ∀ m (p : ℕ → Prop) [DecidablePred p],
      ((List.range m).filter fun k => decide (p k)).length = ((Finset.range m).filter p).card := by
    intro m p _; induction m with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one, Finset.filter_insert]
      by_cases hr : p r
      · rw [if_pos hr, Finset.card_insert_of_notMem (by simp)]; simp [hr]
      · rw [if_neg hr]; simp [hr]
  exact (hlist P.val.length (fun k => 0 < k ∧ (pathPos P.val k).2 = 0)).symm

/-- Balanced factor: ends at relative height `0` and stays at height `≥ 0`. -/
private def Balanced (F : List PathStep) : Prop :=
  (pathPos F F.length).2 = 0 ∧ ∀ j ≤ F.length, 0 ≤ (pathPos F j).2

private lemma balanced_nil : Balanced [] := ⟨rfl, fun j hj => by simp at hj; subst hj; exact le_rfl⟩

private lemma balanced_first_ne_D {F : List PathStep} (hb : Balanced F) (hne : F ≠ []) :
    F[0]'(List.length_pos_of_ne_nil hne) ≠ .D := by
  intro hD
  have h1 := hb.2 1 (List.length_pos_of_ne_nil hne)
  rw [pathPos_succ F (List.length_pos_of_ne_nil hne), pathPos_zero, hD] at h1
  simp [stepDy] at h1

private lemma balanced_last_eq_D {F : List PathStep} (hb : Balanced F) (hne : F ≠ []) :
    F[F.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one) = .D := by
  have hpos : 0 < F.length := List.length_pos_of_ne_nil hne
  have hsucc := pathPos_succ F (show F.length - 1 < F.length by omega)
  rw [show F.length - 1 + 1 = F.length by omega] at hsucc
  have hy := congrArg Prod.snd hsucc
  rw [hb.1] at hy
  have hge := hb.2 (F.length - 1) (by omega)
  cases h : F[F.length - 1]'(by omega) with
  | D => rfl
  | U => simp [h, stepDy] at hy; omega
  | W => simp [h, stepDy] at hy; omega

private lemma balanced_nonempty_delta_ge_two {F : List PathStep} (hb : Balanced F) (hne : F ≠ [])
    (hnoDW : ∀ i (hi : i + 1 < F.length),
      ¬ (F[i] = .W ∧ F[i + 1] = .D) ∧ ¬ (F[i] = .D ∧ F[i + 1] = .W)) :
    2 ≤ (pathPos F F.length).1 - (pathPos F F.length).2 := by
  have hposU : 1 ≤ F.count .U := by
    by_contra h0
    have hnoU : ∀ i (hi : i < F.length), F[i] ≠ .U := fun i hi hU => by
      have : PathStep.U ∈ F := by rw [← hU]; exact List.getElem_mem hi
      have := List.count_pos_iff.mpr this; omega
    have hpos : 0 < F.length := List.length_pos_of_ne_nil hne
    rcases list_noU_noDW_eq_replicate F hnoU hnoDW with hFD | hFW
    · have h0D : F[0]'hpos = .D := by
        have h := congrArg (fun l => l[0]?) hFD
        rw [List.getElem?_eq_getElem hpos, List.getElem?_replicate, if_pos hpos] at h
        exact Option.some.inj h
      exact balanced_first_ne_D hb hne h0D
    · have hlW : F[F.length - 1]'(by omega) = .W := by
        have h := congrArg (fun l => l[F.length - 1]?) hFW
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_replicate, if_pos (by omega)] at h
        exact Option.some.inj h
      have hlD := balanced_last_eq_D hb hne
      rw [hlW] at hlD; cases hlD
  have hadd := pathPos_add_eq_two_count_U F F.length
  rw [List.take_length, hb.1] at hadd
  rw [hb.1]; omega

/-- Helper: given a path `P` and an index `i` with `y(i) ≥ y0` and a later index `j > i` with `y(j) < y0`,
find the FIRST index `r` with `i ≤ r < j` where `y(r) = y0` and `P[r] = .D` (so `y` stays `≥ y0` on `[i, r]`). -/
private lemma exists_first_drop (P : List PathStep) (i j : ℕ) (y0 : ℤ)
    (hij : i < j) (hj : j ≤ P.length) (hyi : y0 ≤ (pathPos P i).2) (hyj : (pathPos P j).2 < y0) :
    ∃ (r : ℕ) (_hr : r < P.length), i ≤ r ∧ r < j ∧ (pathPos P r).2 = y0 ∧ P[r] = .D ∧
      (∀ t, i ≤ t → t ≤ r → y0 ≤ (pathPos P t).2) := by
  classical
  let S := (Finset.Icc (i + 1) j).filter fun t => (pathPos P t).2 < y0
  have hSne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hyj⟩⟩
  set t0 := S.min' hSne
  have ht0m := Finset.mem_filter.mp (show t0 ∈ S from Finset.min'_mem S hSne)
  have ht0_icc := Finset.mem_Icc.mp ht0m.1
  have hr_ge : ∀ t, i ≤ t → t ≤ t0 - 1 → y0 ≤ (pathPos P t).2 := by
    intro t ht1 ht2
    by_cases hti : t = i
    · subst hti; exact hyi
    · by_contra hlt; push Not at hlt
      have hmem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlt⟩
      have : t0 ≤ t := Finset.min'_le S t hmem; omega
  have hsucc := pathPos_succ P (show t0 - 1 < P.length by omega)
  rw [show t0 - 1 + 1 = t0 by omega] at hsucc
  have hy_prev := hr_ge (t0 - 1) (by omega) le_rfl
  have hy_eq := congrArg Prod.snd hsucc
  have hstepD : P[t0 - 1]'(by omega) = .D := by
    cases h : P[t0 - 1]'(by omega) with
    | D => rfl
    | U => simp [h, stepDy] at hy_eq; omega
    | W => simp [h, stepDy] at hy_eq; omega
  have hy_t01 : (pathPos P (t0 - 1)).2 = y0 := by
    rw [hstepD] at hy_eq; simp [stepDy] at hy_eq; omega
  exact ⟨t0 - 1, by omega, by omega, by omega, hy_t01, hstepD, hr_ge⟩

/-- Helper: given a path `P` starting at `y(0) = 0` and an index `i ≤ P.length` with `y(i) ≥ y0 + 1` (`y0 ≥ 0`),
find the LAST index `p < i` with `y(p) = y0` (so `P[p] ∈ {U, W}`, `y(p + 1) = y0 + 1`, and `y(t) ≥ y0 + 1` for all `p + 1 ≤ t ≤ i`). -/
private lemma exists_last_rise (P : List PathStep) (i : ℕ) (y0 : ℤ)
    (hi : i ≤ P.length) (hy0 : 0 ≤ y0) (hyi : y0 + 1 ≤ (pathPos P i).2) :
    ∃ (p : ℕ) (_hp : p < P.length), p < i ∧ (pathPos P p).2 = y0 ∧ (P[p] = .U ∨ P[p] = .W) ∧
      (∀ t, p + 1 ≤ t → t ≤ i → y0 + 1 ≤ (pathPos P t).2) := by
  classical
  let S := (Finset.range i).filter fun t => (pathPos P t).2 ≤ y0
  have hi_pos : 0 < i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    subst hi0; simp [pathPos] at hyi; omega
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_pos, by simp [pathPos]; omega⟩⟩
  set p := S.max' hSne
  have hpm := Finset.mem_filter.mp (show p ∈ S from Finset.max'_mem S hSne)
  have hpi : p < i := Finset.mem_range.mp hpm.1
  have hge_after : ∀ t, p + 1 ≤ t → t ≤ i → y0 + 1 ≤ (pathPos P t).2 := by
    intro t ht1 ht2
    by_cases hti : t = i
    · subst hti; exact hyi
    · by_contra hlt; push Not at hlt
      have hmem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      have : t ≤ p := Finset.le_max' S t hmem; omega
  have hsucc := pathPos_succ P (show p < P.length by omega)
  have hy_eq := congrArg Prod.snd hsucc
  have hy_next := hge_after (p + 1) le_rfl (by omega)
  have hstep : P[p]'(by omega) = .U ∨ P[p]'(by omega) = .W := by
    cases h : P[p]'(by omega) with
    | U => left; rfl
    | W => right; rfl
    | D => simp [h, stepDy] at hy_eq; omega
  have hyp : (pathPos P p).2 = y0 := by
    rcases hstep with h | h <;> { rw [h] at hy_eq; simp [stepDy] at hy_eq; omega }
  exact ⟨p, by omega, hpi, hyp, hstep, hge_after⟩

/-- Decomposition for `φ` around the rightmost among the bottommost `W` steps of `V`. -/
private structure PhiSplit {n : ℕ} (V : VMSteadyPath n) where
  Pr : List PathStep
  A : List PathStep
  B : List PathStep
  C : List PathStep
  S : List PathStep
  k : ℕ
  hEq : V.path = Pr ++ [.U] ++ A ++ [.D, .U, .W] ++ B ++ [.D] ++ C ++ [.D] ++ S
  hPr_y : (pathPos Pr Pr.length).2 = (k : ℤ)
  hBalA : Balanced A
  hBalB : Balanced B
  hBne : B ≠ []
  hBalC : Balanced C
  hW_min : ∀ i, V.path[i]? = some .W → (k : ℤ) + 1 ≤ (pathPos V.path i).2
  hW_right : ∀ i, V.path[i]? = some .W → (pathPos V.path i).2 = (k : ℤ) + 1 → i ≤ Pr.length + 1 + A.length + 2

/-- Decomposition for `θ` around the leftmost among the topmost nontrivially marked valleys of `V`. -/
private structure ThetaSplit {n : ℕ} (V : VMSteadyPath n) where
  Pr : List PathStep
  A : List PathStep
  B : List PathStep
  C : List PathStep
  S : List PathStep
  k : ℕ
  hEq : V.path = Pr ++ [.U] ++ A ++ [.U] ++ B ++ [.D] ++ C ++ [.D] ++ S
  hPr_y : (pathPos Pr Pr.length).2 = (k : ℤ)
  hBalA : Balanced A
  hAne : A ≠ []
  hBalB : Balanced B
  hBalC : Balanced C
  hMark_pos : 0 < V.mark (Pr.length + 1 + A.length)
  hMark_max : ∀ v, isValley V.path v → 0 < V.mark v → (pathPos V.path v).2 ≤ (k : ℤ) + 1
  hMark_left : ∀ v, isValley V.path v → 0 < V.mark v → (pathPos V.path v).2 = (k : ℤ) + 1 → Pr.length + 1 + A.length ≤ v

/-- Existence of `PhiSplit` whenever `0 < numW V.path`. -/
private lemma exists_phiSplit {n : ℕ} (V : VMSteadyPath n) (hW : 0 < numW V.path) :
    Nonempty (PhiSplit V) := by
  classical
  let Wset : Finset ℕ := (Finset.range V.path.length).filter fun i => V.path[i]? = some .W
  have hWne : Wset.Nonempty := by
    have hmem : PathStep.W ∈ V.path := List.count_pos_iff.mp hW
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, by rw [List.getElem?_eq_getElem hi, hget]⟩⟩
  let minY : ℤ := (Wset.image fun i => (pathPos V.path i).2).min' (Finset.Nonempty.image hWne (fun i => (pathPos V.path i).2))
  let Wbot : Finset ℕ := Wset.filter fun i => (pathPos V.path i).2 = minY
  have hWbot_ne : Wbot.Nonempty := by
    obtain ⟨i, hi, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (Finset.Nonempty.image hWne (fun i => (pathPos V.path i).2)))
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hEq⟩⟩
  let w := Wbot.max' hWbot_ne
  have hwm := Finset.mem_filter.mp (Finset.max'_mem Wbot hWbot_ne)
  have hw_set := Finset.mem_filter.mp hwm.1
  have hw_lt : w < V.path.length := Finset.mem_range.mp hw_set.1
  have hw_W : V.path[w]'hw_lt = .W := Option.some.inj (by rw [← List.getElem?_eq_getElem hw_lt]; exact hw_set.2)
  have hw_min : ∀ i, V.path[i]? = some .W → (pathPos V.path w).2 ≤ (pathPos V.path i).2 := by
    intro i hi
    have hilt : i < V.path.length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
    rw [hwm.2]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hilt, hi⟩))
  have hw_right : ∀ i, V.path[i]? = some .W → (pathPos V.path i).2 = (pathPos V.path w).2 → i ≤ w := by
    intro i hi hy
    have hilt : i < V.path.length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
    exact Finset.le_max' Wbot i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hilt, hi⟩, hy.trans hwm.2⟩)
  -- `w ≥ 1`, `P[w - 1] = .U`, `w ≥ 2`, `P[w - 2] = .D`!
  have hw_pos : 0 < w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    have h1 := V.isSteady.2.1 1 (by omega)
    rw [show (1 : ℕ) = w + 1 by omega, pathPos_succ V.path hw_lt, hw_W, hw0, pathPos_zero] at h1
    simp [stepDx, stepDy] at h1
  have hw_prev_U : V.path[w - 1]'(by omega) = .U := by
    cases h : V.path[w - 1]'(by omega) with
    | U => rfl
    | D =>
      have hno := V.isSteady.2.2.1 (w - 1) (by omega)
      exact absurd ⟨h, by convert hw_W using 2; omega⟩ hno.2
    | W =>
      have hsucc := pathPos_succ V.path (show w - 1 < V.path.length by omega)
      rw [show w - 1 + 1 = w by omega, h] at hsucc
      have hy := congrArg Prod.snd hsucc; simp [stepDy] at hy
      have hle := hw_min (w - 1) (by rw [List.getElem?_eq_getElem (by omega), h])
      omega
  have hw_ge2 : 2 ≤ w := by
    by_contra hlt; have hw1 : w = 1 := by omega
    have hcone := V.isSteady.2.1 2 (by omega)
    rw [pathPos_succ V.path (by omega), pathPos_succ V.path (by omega), pathPos_zero] at hcone
    have h0 : V.path[0]'(by omega) = .U := by convert hw_prev_U using 2; omega
    have h1 : V.path[1]'(by omega) = .W := by convert hw_W using 2; omega
    rw [h0, h1] at hcone; simp [stepDx, stepDy] at hcone
  have hw_prev2_D : V.path[w - 2]'(by omega) = .D := by
    cases h : V.path[w - 2]'(by omega) with
    | D => rfl
    | U =>
      have hS := V.isSteady.2.2.2 (w - 2) (by omega) (Or.inl h)
        (by convert hw_prev_U using 2; omega) (w + 1) (by omega) (by omega)
      rw [show w - 2 + 1 = w - 1 by omega] at hS
      have hs1 := pathPos_succ V.path (show w - 1 < V.path.length by omega)
      have hs2 := pathPos_succ V.path hw_lt
      rw [show w - 1 + 1 = w by omega, hw_prev_U] at hs1
      rw [hw_W] at hs2
      have hx1 := congrArg Prod.fst hs1; have hy1 := congrArg Prod.snd hs1
      have hx2 := congrArg Prod.fst hs2; have hy2 := congrArg Prod.snd hs2
      simp [stepDx, stepDy] at hx1 hy1 hx2 hy2; omega
    | W =>
      have hS := V.isSteady.2.2.2 (w - 2) (by omega) (Or.inr h)
        (by convert hw_prev_U using 2; omega) (w + 1) (by omega) (by omega)
      rw [show w - 2 + 1 = w - 1 by omega] at hS
      have hs1 := pathPos_succ V.path (show w - 1 < V.path.length by omega)
      have hs2 := pathPos_succ V.path hw_lt
      rw [show w - 1 + 1 = w by omega, hw_prev_U] at hs1
      rw [hw_W] at hs2
      have hx1 := congrArg Prod.fst hs1; have hy1 := congrArg Prod.snd hs1
      have hx2 := congrArg Prod.fst hs2; have hy2 := congrArg Prod.snd hs2
      simp [stepDx, stepDy] at hx1 hy1 hx2 hy2; omega
  -- Heights around `w`: `y(w - 2) = k + 1`, `y(w - 1) = k`, `y(w) = k + 1`, `y(w + 1) = k + 2`!
  have hy_w1_ge0 : 0 ≤ (pathPos V.path (w - 1)).2 := (V.isSteady.2.1 (w - 1) (by omega)).1
  let k : ℕ := (pathPos V.path (w - 1)).2.toNat
  have hk_eq : (pathPos V.path (w - 1)).2 = (k : ℤ) := by dsimp [k]; omega
  have hy_w2 : (pathPos V.path (w - 2)).2 = (k : ℤ) + 1 := by
    have hs := pathPos_succ V.path (show w - 2 < V.path.length by omega)
    rw [show w - 2 + 1 = w - 1 by omega, hw_prev2_D] at hs
    have := congrArg Prod.snd hs; simp [stepDy] at this; omega
  have hy_w : (pathPos V.path w).2 = (k : ℤ) + 1 := by
    have hs := pathPos_succ V.path (show w - 1 < V.path.length by omega)
    rw [show w - 1 + 1 = w by omega, hw_prev_U] at hs
    have := congrArg Prod.snd hs; simp [stepDy] at this; omega
  have hy_w1 : (pathPos V.path (w + 1)).2 = (k : ℤ) + 2 := by
    have hs := pathPos_succ V.path hw_lt
    rw [hw_W] at hs
    have := congrArg Prod.snd hs; simp [stepDy] at this; omega
  -- Find `p < w - 2` (matching `U` of `P[w - 2] = D`), `b > w` (matching `D` of `W`), `c > b` (matching `D` of `U`)!
  obtain ⟨p, hp_len, hp_lt, hp_y, hp_UW, hp_above⟩ :=
    exists_last_rise V.path (w - 2) (k : ℤ) (by omega) (by omega) (by omega)
  have hp_U : V.path[p]'hp_len = .U := by
    rcases hp_UW with hU | hW'
    · exact hU
    · exfalso
      have hle := hw_min p (by rw [List.getElem?_eq_getElem hp_len, hW'])
      omega
  have hy_end : (pathPos V.path V.path.length).2 = 0 := by rw [V.isSteady.1]
  have hw1_lt : w + 1 < V.path.length := by
    by_contra hge; have heq : w + 1 = V.path.length := by omega
    rw [heq] at hy_w1; omega
  obtain ⟨b, hb_len, hb_ge, hb_lt, hb_y, hb_D, hb_above⟩ :=
    exists_first_drop V.path (w + 1) V.path.length ((k : ℤ) + 2) hw1_lt le_rfl (by omega) (by omega)
  have hb_gt : w + 1 < b := by
    by_contra hle; have hbe : b = w + 1 := by omega
    have hno := V.isSteady.2.2.1 w (by omega)
    exact absurd ⟨hw_W, by convert hb_D using 2; omega⟩ hno.1
  have hy_b1 : (pathPos V.path (b + 1)).2 = (k : ℤ) + 1 := by
    have hs := pathPos_succ V.path hb_len
    rw [hb_D] at hs; have := congrArg Prod.snd hs; simp [stepDy] at this; omega
  have hb1_lt : b + 1 < V.path.length := by
    by_contra hge; have heq : b + 1 = V.path.length := by omega
    rw [heq] at hy_b1; omega
  obtain ⟨c, hc_len, hc_ge, hc_lt, hc_y, hc_D, hc_above⟩ :=
    exists_first_drop V.path (b + 1) V.path.length ((k : ℤ) + 1) hb1_lt le_rfl (by omega) (by omega)
  -- Slice `V.path` at `p`, `p + 1`, `w - 2`, `w + 1`, `b`, `b + 1`, `c`, `c + 1`!
  let Pr := V.path.take p
  let A := (V.path.drop (p + 1)).take (w - 2 - (p + 1))
  let B := (V.path.drop (w + 1)).take (b - (w + 1))
  let C := (V.path.drop (b + 1)).take (c - (b + 1))
  let S := V.path.drop (c + 1)
  have hPr_len : Pr.length = p := List.length_take_of_le (by omega)
  have hA_len : A.length = w - 2 - (p + 1) := by simp only [A, List.length_take, List.length_drop]; omega
  have hB_len : B.length = b - (w + 1) := by simp only [B, List.length_take, List.length_drop]; omega
  have hC_len : C.length = c - (b + 1) := by simp only [C, List.length_take, List.length_drop]; omega
  have hS_len : S.length = V.path.length - (c + 1) := by simp [S]
  have hEq : V.path = Pr ++ [.U] ++ A ++ [.D, .U, .W] ++ B ++ [.D] ++ C ++ [.D] ++ S := by
    have hslice : ∀ (a d : ℕ), a ≤ d → d ≤ V.path.length →
        V.path.take d = V.path.take a ++ (V.path.drop a).take (d - a) := by
      intro a d had hdl
      refine List.ext_getElem (by simp; omega) fun idx h1 h2 => ?_
      by_cases hlt : idx < a
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_take]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_take, List.getElem_drop]
        congr 1; simp; omega
    have h1 : V.path.take (p + 1) = Pr ++ [.U] := by
      rw [List.take_succ_eq_append_getElem hp_len, hp_U]
    have h2 : V.path.take (w - 2) = Pr ++ [.U] ++ A := by
      rw [hslice (p + 1) (w - 2) (by omega) (by omega), h1]
    have h3 : V.path.take (w + 1) = Pr ++ [.U] ++ A ++ [.D, .U, .W] := by
      rw [List.take_succ_eq_append_getElem hw_lt, hw_W]
      rw [show w = (w - 1) + 1 by omega, List.take_succ_eq_append_getElem (by omega), hw_prev_U]
      rw [show w - 1 = (w - 2) + 1 by omega, List.take_succ_eq_append_getElem (by omega), hw_prev2_D, h2]
      simp [List.append_assoc]
    have h4 : V.path.take b = Pr ++ [.U] ++ A ++ [.D, .U, .W] ++ B := by
      rw [hslice (w + 1) b (by omega) (by omega), h3]
    have h5 : V.path.take (b + 1) = Pr ++ [.U] ++ A ++ [.D, .U, .W] ++ B ++ [.D] := by
      rw [List.take_succ_eq_append_getElem hb_len, hb_D, h4]
    have h6 : V.path.take c = Pr ++ [.U] ++ A ++ [.D, .U, .W] ++ B ++ [.D] ++ C := by
      rw [hslice (b + 1) c (by omega) (by omega), h5]
    have h7 : V.path.take (c + 1) = Pr ++ [.U] ++ A ++ [.D, .U, .W] ++ B ++ [.D] ++ C ++ [.D] := by
      rw [List.take_succ_eq_append_getElem hc_len, hc_D, h6]
    rw [← h7]; exact (List.take_append_drop (c + 1) V.path).symm
  have hsub_pos : ∀ (L : List PathStep) (s len : ℕ), s + len ≤ L.length →
      ∀ j ≤ len, (pathPos ((L.drop s).take len) j).2 = (pathPos L (s + j)).2 - (pathPos L s).2 := by
    intro L s len hsl j hj
    have htake : L.take (s + j) = L.take s ++ ((L.drop s).take len).take j := by
      rw [List.take_take, Nat.min_eq_left hj]
      refine List.ext_getElem (by simp; omega) fun idx h1 h2 => ?_
      by_cases hlt : idx < s
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_take]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_take, List.getElem_drop]
        congr 1; simp; omega
    have h := congrArg (fun M => (M.map stepDy).sum) htake
    simp only [List.map_append, List.sum_append] at h
    change (pathPos L (s + j)).2 = (pathPos L s).2 + (pathPos ((L.drop s).take len) j).2 at h
    omega
  refine ⟨⟨Pr, A, B, C, S, k, hEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [Pr, pathPos, List.length_take, Nat.min_eq_left (by omega : p ≤ V.path.length), List.take_take, Nat.min_self]
    exact hp_y
  · refine ⟨?_, fun j hj => ?_⟩
    · rw [hA_len, hsub_pos V.path (p + 1) (w - 2 - (p + 1)) (by omega) _ le_rfl]
      rw [show p + 1 + (w - 2 - (p + 1)) = w - 2 by omega, hy_w2]
      have hs := pathPos_succ V.path (show p < V.path.length by omega)
      rw [hp_U] at hs; have := congrArg Prod.snd hs; simp [stepDy] at this; omega
    · rw [hA_len] at hj
      rw [hsub_pos V.path (p + 1) (w - 2 - (p + 1)) (by omega) j hj]
      have hs := pathPos_succ V.path (show p < V.path.length by omega)
      rw [hp_U] at hs; have := congrArg Prod.snd hs; simp [stepDy] at this
      have hge := hp_above (p + 1 + j) (by omega) (by omega)
      omega
  · refine ⟨?_, fun j hj => ?_⟩
    · rw [hB_len, hsub_pos V.path (w + 1) (b - (w + 1)) (by omega) _ le_rfl]
      rw [show w + 1 + (b - (w + 1)) = b by omega, hb_y, hy_w1]; omega
    · rw [hB_len] at hj
      rw [hsub_pos V.path (w + 1) (b - (w + 1)) (by omega) j hj]
      have hge := hb_above (w + 1 + j) (by omega) (by omega)
      omega
  · intro h0; have := congrArg List.length h0; rw [hB_len] at this; simp at this; omega
  · refine ⟨?_, fun j hj => ?_⟩
    · rw [hC_len, hsub_pos V.path (b + 1) (c - (b + 1)) (by omega) _ le_rfl]
      rw [show b + 1 + (c - (b + 1)) = c by omega, hc_y, hy_b1]; omega
    · rw [hC_len] at hj
      rw [hsub_pos V.path (b + 1) (c - (b + 1)) (by omega) j hj]
      have hge := hc_above (b + 1 + j) (by omega) (by omega)
      omega
  · intro i hi; have := hw_min i hi; omega
  · intro i hi hy; have := hw_right i hi (by omega); simp [hPr_len, hA_len]; omega

/-- Existence of `ThetaSplit` whenever `0 < vmTotalMark V`. -/
private lemma exists_thetaSplit {n : ℕ} (V : VMSteadyPath n) (hM : 0 < vmTotalMark V) :
    Nonempty (ThetaSplit V) := by
  classical
  let Mset : Finset ℕ := (Finset.range V.path.length).filter fun v => 0 < V.mark v
  have hMne : Mset.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : vmTotalMark V = 0 := by
      unfold vmTotalMark
      refine Finset.sum_eq_zero fun v hv => ?_
      by_contra hne
      have hmem : v ∈ Mset := Finset.mem_filter.mpr ⟨hv, Nat.pos_of_ne_zero hne⟩
      rw [hemp] at hmem; exact Finset.notMem_empty v hmem
    omega
  let maxY : ℤ := (Mset.image fun v => (pathPos V.path v).2).max' (Finset.Nonempty.image hMne (fun v => (pathPos V.path v).2))
  let Mtop : Finset ℕ := Mset.filter fun v => (pathPos V.path v).2 = maxY
  have hMtop_ne : Mtop.Nonempty := by
    obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (Finset.Nonempty.image hMne (fun v => (pathPos V.path v).2)))
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hEq⟩⟩
  set v := Mtop.min' hMtop_ne
  have hvm := Finset.mem_filter.mp (show v ∈ Mtop from Finset.min'_mem Mtop hMtop_ne)
  have hv_set := Finset.mem_filter.mp hvm.1
  have hv_lt : v < V.path.length := Finset.mem_range.mp hv_set.1
  have hv_mpos : 0 < V.mark v := hv_set.2
  have hv_val : isValley V.path v := by
    by_contra hnv
    have := V.mark_zero_of_not_valley v hnv
    omega
  have hv_pos : 0 < v := hv_val.1
  have hv_prevD : V.path[v - 1]'(by omega) = .D :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega)]; exact hv_val.2.2.1)
  have hv_U : V.path[v]'hv_lt = .U :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem hv_lt]; exact hv_val.2.2.2)
  have hv_max : ∀ u, isValley V.path u → 0 < V.mark u → (pathPos V.path u).2 ≤ (pathPos V.path v).2 := by
    intro u hu hum
    rw [hvm.2]
    have hm : u ∈ Mset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu.2.1, hum⟩
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun u => (pathPos V.path u).2) hm)
  have hv_left : ∀ u, isValley V.path u → 0 < V.mark u → (pathPos V.path u).2 = (pathPos V.path v).2 → v ≤ u := by
    intro u hu hum hy
    have hm : u ∈ Mset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu.2.1, hum⟩
    exact Finset.min'_le Mtop u (Finset.mem_filter.mpr ⟨hm, hy.trans hvm.2⟩)
  have hy_v_ge1 : 1 ≤ (pathPos V.path v).2 := by
    have := V.mark_le_height v hv_val; omega
  let k : ℕ := ((pathPos V.path v).2 - 1).toNat
  have hy_v : (pathPos V.path v).2 = (k : ℤ) + 1 := by dsimp [k]; omega
  have hy_v1 : (pathPos V.path (v + 1)).2 = (k : ℤ) + 2 := by
    have hs := pathPos_succ V.path hv_lt
    rw [hv_U] at hs; have := congrArg Prod.snd hs; simp [stepDy] at this; omega
  obtain ⟨p, hp_len, hp_lt, hp_y, hp_UW, hp_above⟩ :=
    exists_last_rise V.path v (k : ℤ) (by omega) (by omega) (by omega)
  have hp_U : V.path[p]'hp_len = .U := by
    rcases hp_UW with hU | hW'
    · exact hU
    · exfalso
      have hle := V.m2 v p hv_val hv_mpos (by rw [List.getElem?_eq_getElem hp_len, hW'])
      omega
  have hp1_lt_v : p + 1 < v := by
    by_contra hge
    have hp_eq : p = v - 1 := by omega
    have h1 : V.path[p]'hp_len = V.path[v - 1]'(by omega) := by congr 1
    rw [hp_U, hv_prevD] at h1; cases h1
  have hy_end : (pathPos V.path V.path.length).2 = 0 := by rw [V.isSteady.1]
  have hv1_lt : v + 1 < V.path.length := by
    by_contra hge; have heq : v + 1 = V.path.length := by omega
    rw [heq] at hy_v1; omega
  obtain ⟨b, hb_len, hb_ge, hb_lt, hb_y, hb_D, hb_above⟩ :=
    exists_first_drop V.path (v + 1) V.path.length ((k : ℤ) + 2) hv1_lt le_rfl (by omega) (by omega)
  have hy_b1 : (pathPos V.path (b + 1)).2 = (k : ℤ) + 1 := by
    have hs := pathPos_succ V.path hb_len
    rw [hb_D] at hs; have := congrArg Prod.snd hs; simp [stepDy] at this; omega
  have hb1_lt : b + 1 < V.path.length := by
    by_contra hge; have heq : b + 1 = V.path.length := by omega
    rw [heq] at hy_b1; omega
  obtain ⟨c, hc_len, hc_ge, hc_lt, hc_y, hc_D, hc_above⟩ :=
    exists_first_drop V.path (b + 1) V.path.length ((k : ℤ) + 1) hb1_lt le_rfl (by omega) (by omega)
  let Pr := V.path.take p
  let A := (V.path.drop (p + 1)).take (v - (p + 1))
  let B := (V.path.drop (v + 1)).take (b - (v + 1))
  let C := (V.path.drop (b + 1)).take (c - (b + 1))
  let S := V.path.drop (c + 1)
  have hPr_len : Pr.length = p := List.length_take_of_le (by omega)
  have hA_len : A.length = v - (p + 1) := by simp only [A, List.length_take, List.length_drop]; omega
  have hB_len : B.length = b - (v + 1) := by simp only [B, List.length_take, List.length_drop]; omega
  have hC_len : C.length = c - (b + 1) := by simp only [C, List.length_take, List.length_drop]; omega
  have hS_len : S.length = V.path.length - (c + 1) := by simp [S]
  have hEq : V.path = Pr ++ [.U] ++ A ++ [.U] ++ B ++ [.D] ++ C ++ [.D] ++ S := by
    have hslice : ∀ (a d : ℕ), a ≤ d → d ≤ V.path.length →
        V.path.take d = V.path.take a ++ (V.path.drop a).take (d - a) := by
      intro a d had hdl
      refine List.ext_getElem (by simp; omega) fun idx h1 h2 => ?_
      by_cases hlt : idx < a
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_take]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_take, List.getElem_drop]
        congr 1; simp; omega
    have h1 : V.path.take (p + 1) = Pr ++ [.U] := by rw [List.take_succ_eq_append_getElem hp_len, hp_U]
    have h2 : V.path.take v = Pr ++ [.U] ++ A := by rw [hslice (p + 1) v (by omega) (by omega), h1]
    have h3 : V.path.take (v + 1) = Pr ++ [.U] ++ A ++ [.U] := by rw [List.take_succ_eq_append_getElem hv_lt, hv_U, h2]
    have h4 : V.path.take b = Pr ++ [.U] ++ A ++ [.U] ++ B := by rw [hslice (v + 1) b (by omega) (by omega), h3]
    have h5 : V.path.take (b + 1) = Pr ++ [.U] ++ A ++ [.U] ++ B ++ [.D] := by rw [List.take_succ_eq_append_getElem hb_len, hb_D, h4]
    have h6 : V.path.take c = Pr ++ [.U] ++ A ++ [.U] ++ B ++ [.D] ++ C := by rw [hslice (b + 1) c (by omega) (by omega), h5]
    have h7 : V.path.take (c + 1) = Pr ++ [.U] ++ A ++ [.U] ++ B ++ [.D] ++ C ++ [.D] := by rw [List.take_succ_eq_append_getElem hc_len, hc_D, h6]
    rw [← h7]; exact (List.take_append_drop (c + 1) V.path).symm
  have hsub_pos : ∀ (L : List PathStep) (s len : ℕ), s + len ≤ L.length →
      ∀ j ≤ len, (pathPos ((L.drop s).take len) j).2 = (pathPos L (s + j)).2 - (pathPos L s).2 := by
    intro L s len hsl j hj
    have htake : L.take (s + j) = L.take s ++ ((L.drop s).take len).take j := by
      rw [List.take_take, Nat.min_eq_left hj]
      refine List.ext_getElem (by simp; omega) fun idx h1 h2 => ?_
      by_cases hlt : idx < s
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_take]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_take, List.getElem_drop]
        congr 1; simp; omega
    have h := congrArg (fun M => (M.map stepDy).sum) htake
    simp only [List.map_append, List.sum_append] at h
    change (pathPos L (s + j)).2 = (pathPos L s).2 + (pathPos ((L.drop s).take len) j).2 at h
    omega
  refine ⟨⟨Pr, A, B, C, S, k, hEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [Pr, pathPos, List.length_take, Nat.min_eq_left (by omega : p ≤ V.path.length), List.take_take, Nat.min_self]
    exact hp_y
  · refine ⟨?_, fun j hj => ?_⟩
    · rw [hA_len, hsub_pos V.path (p + 1) (v - (p + 1)) (by omega) _ le_rfl]
      rw [show p + 1 + (v - (p + 1)) = v by omega, hy_v]
      have hs := pathPos_succ V.path (show p < V.path.length by omega)
      rw [hp_U] at hs; have := congrArg Prod.snd hs; simp [stepDy] at this; omega
    · rw [hA_len] at hj
      rw [hsub_pos V.path (p + 1) (v - (p + 1)) (by omega) j hj]
      have hs := pathPos_succ V.path (show p < V.path.length by omega)
      rw [hp_U] at hs; have := congrArg Prod.snd hs; simp [stepDy] at this
      have hge := hp_above (p + 1 + j) (by omega) (by omega); omega
  · intro h0; have := congrArg List.length h0; rw [hA_len] at this; simp at this; omega
  · refine ⟨?_, fun j hj => ?_⟩
    · rw [hB_len, hsub_pos V.path (v + 1) (b - (v + 1)) (by omega) _ le_rfl]
      rw [show v + 1 + (b - (v + 1)) = b by omega, hb_y, hy_v1]; omega
    · rw [hB_len] at hj
      rw [hsub_pos V.path (v + 1) (b - (v + 1)) (by omega) j hj]
      have hge := hb_above (v + 1 + j) (by omega) (by omega); omega
  · refine ⟨?_, fun j hj => ?_⟩
    · rw [hC_len, hsub_pos V.path (b + 1) (c - (b + 1)) (by omega) _ le_rfl]
      rw [show b + 1 + (c - (b + 1)) = c by omega, hc_y, hy_b1]; omega
    · rw [hC_len] at hj
      rw [hsub_pos V.path (b + 1) (c - (b + 1)) (by omega) j hj]
      have hge := hc_above (b + 1 + j) (by omega) (by omega); omega
  · rw [show Pr.length + 1 + A.length = v by omega]; exact hv_mpos
  · intro u hu hum; have := hv_max u hu hum; omega
  · intro u hu hum hy; rw [show Pr.length + 1 + A.length = v by omega]; exact hv_left u hu hum (by omega)

/-! #### Shared Structural Properties of the `(phiPath, thetaPath)` Pair -/

private def phiPath (Pr A B C S : List PathStep) : List PathStep :=
  Pr ++ [.U] ++ A ++ [.D, .U, .W] ++ B ++ [.D] ++ C ++ [.D] ++ S

private def thetaPath (Pr A' B' C S : List PathStep) : List PathStep :=
  Pr ++ [.U] ++ A' ++ [.U] ++ B' ++ [.D] ++ C ++ [.D] ++ S

private def deltaPos (P : List PathStep) (j : ℕ) : ℤ :=
  (pathPos P j).1 - (pathPos P j).2

private lemma deltaPos_append_left (P Q : List PathStep) {j : ℕ} (hj : j ≤ P.length) :
    deltaPos (P ++ Q) j = deltaPos P j := by
  simp [deltaPos, pathPos_append_left P Q hj]

private lemma deltaPos_append_right (P Q : List PathStep) (j : ℕ) :
    deltaPos (P ++ Q) (P.length + j) = deltaPos P P.length + deltaPos Q j := by
  simp [deltaPos, pathPos_append_right]; ring

private lemma pathPos_append_len (P Q : List PathStep) :
    pathPos (P ++ Q) (P ++ Q).length =
      ((pathPos P P.length).1 + (pathPos Q Q.length).1, (pathPos P P.length).2 + (pathPos Q Q.length).2) := by
  rw [List.length_append, pathPos_append_right]

private lemma deltaPos_append_len (P Q : List PathStep) :
    deltaPos (P ++ Q) (P ++ Q).length = deltaPos P P.length + deltaPos Q Q.length := by
  rw [List.length_append, deltaPos_append_right]

private lemma pathPos_U_len : pathPos [.U] 1 = (1, 1) := by decide
private lemma pathPos_D_len : pathPos [.D] 1 = (1, -1) := by decide
private lemma pathPos_DUW_len : pathPos [.D, .U, .W] 3 = (1, 1) := by decide
private lemma pathPos_U_len' : pathPos [PathStep.U] [PathStep.U].length = (1, 1) := by decide
private lemma pathPos_D_len' : pathPos [PathStep.D] [PathStep.D].length = (1, -1) := by decide
private lemma pathPos_DUW_len' : pathPos [PathStep.D, PathStep.U, PathStep.W] [PathStep.D, PathStep.U, PathStep.W].length = (1, 1) := by decide
private lemma PhiSplit.hEq' {n : ℕ} {V : VMSteadyPath n} (s : PhiSplit V) : V.path = phiPath s.Pr s.A s.B s.C s.S := s.hEq
private lemma ThetaSplit.hEq' {n : ℕ} {V : VMSteadyPath n} (s : ThetaSplit V) : V.path = thetaPath s.Pr s.A s.B s.C s.S := s.hEq
private lemma deltaPos_U_len : deltaPos [PathStep.U] [PathStep.U].length = 0 := by decide
private lemma deltaPos_D_len : deltaPos [PathStep.D] [PathStep.D].length = 2 := by decide
private lemma deltaPos_DUW_len : deltaPos [PathStep.D, PathStep.U, PathStep.W] [PathStep.D, PathStep.U, PathStep.W].length = 0 := by decide

/-- Shifted count of diagonal `U` steps: `U` steps at `i` with `d + δ(L, i) = 0`. -/
private def diagCountShift (d : ℤ) (L : List PathStep) : ℕ :=
  ((List.range L.length).filter fun i => L[i]? = some .U ∧ d + deltaPos L i = 0).length

private lemma diagCountShift_zero (L : List PathStep) : diagCountShift 0 L = diagSteps L := by
  unfold diagCountShift diagSteps
  congr 1; apply List.filter_congr
  intro i _
  simp only [deltaPos, zero_add, sub_eq_zero]

private lemma diagCountShift_append (d : ℤ) (L₁ L₂ : List PathStep) :
    diagCountShift d (L₁ ++ L₂) = diagCountShift d L₁ + diagCountShift (d + deltaPos L₁ L₁.length) L₂ := by
  unfold diagCountShift
  rw [List.length_append, List.range_add, List.filter_append, List.length_append]
  congr 1
  · congr 1; apply List.filter_congr
    intro i hi
    have hlt : i < L₁.length := List.mem_range.mp hi
    rw [List.getElem?_append_left hlt, deltaPos_append_left L₁ L₂ (le_of_lt hlt)]
  · rw [List.filter_map, List.length_map]
    congr 1; apply List.filter_congr
    intro i hi
    have hlt : i < L₂.length := List.mem_range.mp hi
    simp only [Function.comp_apply, List.getElem?_append_right (Nat.le_add_right L₁.length i),
      Nat.add_sub_cancel_left, deltaPos_append_right, add_assoc]

private lemma diagCountShift_nil (d : ℤ) : diagCountShift d [] = 0 := rfl
private lemma diagCountShift_U (d : ℤ) : diagCountShift d [.U] = if d = 0 then 1 else 0 := by
  unfold diagCountShift
  have hr : List.range 1 = [0] := rfl
  have h0 : deltaPos [.U] 0 = 0 := rfl
  simp only [List.length_singleton, hr, List.filter_cons, List.filter_nil,
    List.getElem?_cons_zero, h0, add_zero, true_and, decide_eq_true_eq]
  split_ifs <;> rfl
private lemma diagCountShift_D (d : ℤ) : diagCountShift d [.D] = 0 := by
  unfold diagCountShift; simp [List.range_succ]
private lemma diagCountShift_DUW (d : ℤ) : diagCountShift d [.D, .U, .W] = if d + 2 = 0 then 1 else 0 := by
  unfold diagCountShift
  have hr : List.range 3 = [0, 1, 2] := rfl
  have h1 : deltaPos [.D, .U, .W] 1 = 2 := by decide
  simp only [List.length_cons, List.length_nil, hr, List.filter_cons, List.filter_nil,
    List.getElem?_cons_zero, List.getElem?_cons_succ, h1, Option.some.injEq, reduceCtorEq,
    false_and, true_and, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  split_ifs <;> rfl

/-- Exact `pathPos` formulas in all regions of `phiPath Pr A B C S`. -/
private lemma phiPath_pos_Pr (Pr A B C S : List PathStep) {j : ℕ} (hj : j ≤ Pr.length) :
    pathPos (phiPath Pr A B C S) j = pathPos Pr j := by
  unfold phiPath
  simp only [List.append_assoc]
  exact pathPos_append_left Pr _ hj

private lemma phiPath_pos_A (Pr A B C S : List PathStep) {r : ℕ} (hr : r ≤ A.length) :
    pathPos (phiPath Pr A B C S) (Pr.length + 1 + r) =
      ((pathPos Pr Pr.length).1 + 1 + (pathPos A r).1, (pathPos Pr Pr.length).2 + 1 + (pathPos A r).2) := by
  have heq : phiPath Pr A B C S = (Pr ++ [PathStep.U] ++ A) ++ ([PathStep.D, PathStep.U, PathStep.W] ++ B ++ [PathStep.D] ++ C ++ [PathStep.D] ++ S) := by
    unfold phiPath; simp only [List.append_assoc]
  rw [heq, pathPos_append_left (Pr ++ [PathStep.U] ++ A) _ (by simp; omega)]
  have h1 : Pr.length + 1 + r = (Pr ++ [PathStep.U]).length + r := by simp
  rw [h1, pathPos_append_right (Pr ++ [PathStep.U]) A r, pathPos_append_len Pr [PathStep.U], pathPos_U_len']

private lemma phiPath_pos_mid1 (Pr A B C S : List PathStep) :
    pathPos (phiPath Pr A B C S) (Pr.length + 1 + A.length + 1) =
      ((pathPos Pr Pr.length).1 + 1 + (pathPos A A.length).1 + 1,
       (pathPos Pr Pr.length).2 + 1 + (pathPos A A.length).2 - 1) := by
  have heq : phiPath Pr A B C S = (Pr ++ [PathStep.U] ++ A) ++ ([PathStep.D, PathStep.U, PathStep.W] ++ (B ++ [PathStep.D] ++ C ++ [PathStep.D] ++ S)) := by
    unfold phiPath; simp only [List.append_assoc]
  have h1 : Pr.length + 1 + A.length + 1 = (Pr ++ [PathStep.U] ++ A).length + 1 := by simp; omega
  rw [heq, h1, pathPos_append_right (Pr ++ [PathStep.U] ++ A),
      pathPos_append_left [PathStep.D, PathStep.U, PathStep.W] _ (by decide),
      pathPos_append_len (Pr ++ [PathStep.U]) A, pathPos_append_len Pr [PathStep.U], pathPos_U_len']
  have hd : pathPos [PathStep.D, PathStep.U, PathStep.W] 1 = (1, -1) := by decide
  rw [hd]; exact Prod.ext (by ring) (by ring)

private lemma phiPath_pos_mid2 (Pr A B C S : List PathStep) :
    pathPos (phiPath Pr A B C S) (Pr.length + 1 + A.length + 2) =
      ((pathPos Pr Pr.length).1 + 1 + (pathPos A A.length).1 + 2,
       (pathPos Pr Pr.length).2 + 1 + (pathPos A A.length).2) := by
  have heq : phiPath Pr A B C S = (Pr ++ [PathStep.U] ++ A) ++ ([PathStep.D, PathStep.U, PathStep.W] ++ (B ++ [PathStep.D] ++ C ++ [PathStep.D] ++ S)) := by
    unfold phiPath; simp only [List.append_assoc]
  have h1 : Pr.length + 1 + A.length + 2 = (Pr ++ [PathStep.U] ++ A).length + 2 := by simp; omega
  rw [heq, h1, pathPos_append_right (Pr ++ [PathStep.U] ++ A),
      pathPos_append_left [PathStep.D, PathStep.U, PathStep.W] _ (by decide),
      pathPos_append_len (Pr ++ [PathStep.U]) A, pathPos_append_len Pr [PathStep.U], pathPos_U_len']
  have hdu : pathPos [PathStep.D, PathStep.U, PathStep.W] 2 = (2, 0) := by decide
  rw [hdu]; exact Prod.ext (by ring) (by ring)

private lemma phiPath_pos_B (Pr A B C S : List PathStep) {r : ℕ} (hr : r ≤ B.length) :
    pathPos (phiPath Pr A B C S) (Pr.length + 1 + A.length + 3 + r) =
      ((pathPos Pr Pr.length).1 + 1 + (pathPos A A.length).1 + 1 + (pathPos B r).1,
       (pathPos Pr Pr.length).2 + 1 + (pathPos A A.length).2 + 1 + (pathPos B r).2) := by
  have heq : phiPath Pr A B C S = (Pr ++ [PathStep.U] ++ A ++ [PathStep.D, PathStep.U, PathStep.W]) ++ (B ++ ([PathStep.D] ++ C ++ [PathStep.D] ++ S)) := by
    unfold phiPath; simp only [List.append_assoc]
  have h1 : Pr.length + 1 + A.length + 3 + r = (Pr ++ [PathStep.U] ++ A ++ [PathStep.D, PathStep.U, PathStep.W]).length + r := by simp; omega
  rw [heq, h1, pathPos_append_right (Pr ++ [PathStep.U] ++ A ++ [PathStep.D, PathStep.U, PathStep.W]),
      pathPos_append_left B _ hr,
      pathPos_append_len (Pr ++ [PathStep.U] ++ A) [PathStep.D, PathStep.U, PathStep.W],
      pathPos_append_len (Pr ++ [PathStep.U]) A, pathPos_append_len Pr [PathStep.U], pathPos_U_len', pathPos_DUW_len']

private lemma phiPath_pos_tail (Pr A B C S : List PathStep) (t : ℕ) :
    pathPos (phiPath Pr A B C S) (Pr.length + A.length + B.length + 5 + t) =
      ((pathPos Pr Pr.length).1 + 1 + (pathPos A A.length).1 + 1 + (pathPos B B.length).1 + 1 + (pathPos (C ++ [.D] ++ S) t).1,
       (pathPos Pr Pr.length).2 + 1 + (pathPos A A.length).2 + 1 + (pathPos B B.length).2 - 1 + (pathPos (C ++ [.D] ++ S) t).2) := by
  have heq : phiPath Pr A B C S = (Pr ++ [PathStep.U] ++ A ++ [PathStep.D, PathStep.U, PathStep.W] ++ B ++ [PathStep.D]) ++ (C ++ [PathStep.D] ++ S) := by
    unfold phiPath; simp only [List.append_assoc]
  have h1 : Pr.length + A.length + B.length + 5 + t = (Pr ++ [PathStep.U] ++ A ++ [PathStep.D, PathStep.U, PathStep.W] ++ B ++ [PathStep.D]).length + t := by simp; omega
  rw [heq, h1, pathPos_append_right,
      pathPos_append_len (Pr ++ [PathStep.U] ++ A ++ [PathStep.D, PathStep.U, PathStep.W] ++ B) [PathStep.D],
      pathPos_append_len (Pr ++ [PathStep.U] ++ A ++ [PathStep.D, PathStep.U, PathStep.W]) B,
      pathPos_append_len (Pr ++ [PathStep.U] ++ A) [PathStep.D, PathStep.U, PathStep.W],
      pathPos_append_len (Pr ++ [PathStep.U]) A, pathPos_append_len Pr [PathStep.U],
      pathPos_U_len', pathPos_DUW_len', pathPos_D_len']
  exact Prod.ext (by ring) (by ring)

/-- Exact `pathPos` formulas in all regions of `thetaPath Pr A' B' C S`. -/
private lemma thetaPath_pos_Pr (Pr A' B' C S : List PathStep) {j : ℕ} (hj : j ≤ Pr.length) :
    pathPos (thetaPath Pr A' B' C S) j = pathPos Pr j := by
  unfold thetaPath
  simp only [List.append_assoc]
  exact pathPos_append_left Pr _ hj

private lemma thetaPath_pos_A (Pr A' B' C S : List PathStep) {r : ℕ} (hr : r ≤ A'.length) :
    pathPos (thetaPath Pr A' B' C S) (Pr.length + 1 + r) =
      ((pathPos Pr Pr.length).1 + 1 + (pathPos A' r).1, (pathPos Pr Pr.length).2 + 1 + (pathPos A' r).2) := by
  have heq : thetaPath Pr A' B' C S = (Pr ++ [PathStep.U] ++ A') ++ ([PathStep.U] ++ B' ++ [PathStep.D] ++ C ++ [PathStep.D] ++ S) := by
    unfold thetaPath; simp only [List.append_assoc]
  rw [heq, pathPos_append_left (Pr ++ [PathStep.U] ++ A') _ (by simp; omega)]
  have h1 : Pr.length + 1 + r = (Pr ++ [PathStep.U]).length + r := by simp
  rw [h1, pathPos_append_right (Pr ++ [PathStep.U]) A' r, pathPos_append_len Pr [PathStep.U], pathPos_U_len']

private lemma thetaPath_pos_B (Pr A' B' C S : List PathStep) {r : ℕ} (hr : r ≤ B'.length) :
    pathPos (thetaPath Pr A' B' C S) (Pr.length + 1 + A'.length + 1 + r) =
      ((pathPos Pr Pr.length).1 + 1 + (pathPos A' A'.length).1 + 1 + (pathPos B' r).1,
       (pathPos Pr Pr.length).2 + 1 + (pathPos A' A'.length).2 + 1 + (pathPos B' r).2) := by
  have heq : thetaPath Pr A' B' C S = (Pr ++ [PathStep.U] ++ A' ++ [PathStep.U]) ++ (B' ++ ([PathStep.D] ++ C ++ [PathStep.D] ++ S)) := by
    unfold thetaPath; simp only [List.append_assoc]
  have h1 : Pr.length + 1 + A'.length + 1 + r = (Pr ++ [PathStep.U] ++ A' ++ [PathStep.U]).length + r := by simp; omega
  rw [heq, h1, pathPos_append_right (Pr ++ [PathStep.U] ++ A' ++ [PathStep.U]),
      pathPos_append_left B' _ hr,
      pathPos_append_len (Pr ++ [PathStep.U] ++ A') [PathStep.U],
      pathPos_append_len (Pr ++ [PathStep.U]) A', pathPos_append_len Pr [PathStep.U], pathPos_U_len']

private lemma thetaPath_pos_tail (Pr A' B' C S : List PathStep) (t : ℕ) :
    pathPos (thetaPath Pr A' B' C S) (Pr.length + A'.length + B'.length + 3 + t) =
      ((pathPos Pr Pr.length).1 + 1 + (pathPos A' A'.length).1 + 1 + (pathPos B' B'.length).1 + 1 + (pathPos (C ++ [.D] ++ S) t).1,
       (pathPos Pr Pr.length).2 + 1 + (pathPos A' A'.length).2 + 1 + (pathPos B' B'.length).2 - 1 + (pathPos (C ++ [.D] ++ S) t).2) := by
  have heq : thetaPath Pr A' B' C S = (Pr ++ [PathStep.U] ++ A' ++ [PathStep.U] ++ B' ++ [PathStep.D]) ++ (C ++ [PathStep.D] ++ S) := by
    unfold thetaPath; simp only [List.append_assoc]
  have h1 : Pr.length + A'.length + B'.length + 3 + t = (Pr ++ [PathStep.U] ++ A' ++ [PathStep.U] ++ B' ++ [PathStep.D]).length + t := by simp; omega
  rw [heq, h1, pathPos_append_right,
      pathPos_append_len (Pr ++ [PathStep.U] ++ A' ++ [PathStep.U] ++ B') [PathStep.D],
      pathPos_append_len (Pr ++ [PathStep.U] ++ A' ++ [PathStep.U]) B',
      pathPos_append_len (Pr ++ [PathStep.U] ++ A') [PathStep.U],
      pathPos_append_len (Pr ++ [PathStep.U]) A', pathPos_append_len Pr [PathStep.U],
      pathPos_U_len', pathPos_D_len']
  exact Prod.ext (by ring) (by ring)

private lemma phiPath_pos_C (Pr A B C S : List PathStep) {r : ℕ} (hr : r ≤ C.length) :
    pathPos (phiPath Pr A B C S) (Pr.length + A.length + B.length + 5 + r) =
      ((pathPos Pr Pr.length).1 + 1 + (pathPos A A.length).1 + 1 + (pathPos B B.length).1 + 1 + (pathPos C r).1,
       (pathPos Pr Pr.length).2 + 1 + (pathPos A A.length).2 + 1 + (pathPos B B.length).2 - 1 + (pathPos C r).2) := by
  rw [phiPath_pos_tail, List.append_assoc C [.D] S, pathPos_append_left C _ hr]

private lemma thetaPath_pos_C (Pr A' B' C S : List PathStep) {r : ℕ} (hr : r ≤ C.length) :
    pathPos (thetaPath Pr A' B' C S) (Pr.length + A'.length + B'.length + 3 + r) =
      ((pathPos Pr Pr.length).1 + 1 + (pathPos A' A'.length).1 + 1 + (pathPos B' B'.length).1 + 1 + (pathPos C r).1,
       (pathPos Pr Pr.length).2 + 1 + (pathPos A' A'.length).2 + 1 + (pathPos B' B'.length).2 - 1 + (pathPos C r).2) := by
  rw [thetaPath_pos_tail, List.append_assoc C [.D] S, pathPos_append_left C _ hr]

/-- Uniqueness of `PhiSplit`. -/
private lemma phiSplit_unique {n : ℕ} {V : VMSteadyPath n} (s1 s2 : PhiSplit V) :
    s1.Pr = s2.Pr ∧ s1.A = s2.A ∧ s1.B = s2.B ∧ s1.C = s2.C ∧ s1.S = s2.S := by
  have hw_get : ∀ s : PhiSplit V, V.path[s.Pr.length + 1 + s.A.length + 2]? = some .W := fun s => by
    have heq : V.path = (s.Pr ++ [PathStep.U] ++ s.A) ++ ([PathStep.D, PathStep.U, PathStep.W] ++ s.B ++ [PathStep.D] ++ s.C ++ [PathStep.D] ++ s.S) := by
      rw [s.hEq]; simp only [List.append_assoc]
    have h1 : s.Pr.length + 1 + s.A.length + 2 = (s.Pr ++ [PathStep.U] ++ s.A).length + 2 := by simp; omega
    rw [heq, h1, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; rfl
  have hw_y : ∀ s : PhiSplit V, (pathPos V.path (s.Pr.length + 1 + s.A.length + 2)).2 = (s.k : ℤ) + 1 := fun s => by
    rw [s.hEq]; change (pathPos (phiPath s.Pr s.A s.B s.C s.S) _).2 = _
    rw [phiPath_pos_mid2, s.hPr_y, s.hBalA.1]; ring
  have hk_eq : s1.k = s2.k := by
    have h1 := s1.hW_min _ (hw_get s2); rw [hw_y s2] at h1
    have h2 := s2.hW_min _ (hw_get s1); rw [hw_y s1] at h2
    omega
  have hw_eq : s1.Pr.length + 1 + s1.A.length + 2 = s2.Pr.length + 1 + s2.A.length + 2 := by
    have h1 := s1.hW_right _ (hw_get s2) (by rw [hw_y s2, hk_eq])
    have h2 := s2.hW_right _ (hw_get s1) (by rw [hw_y s1, hk_eq])
    omega
  have hp_le : ∀ s1 s2 : PhiSplit V, s1.k = s2.k →
      s1.Pr.length + 1 + s1.A.length = s2.Pr.length + 1 + s2.A.length → s1.Pr.length ≤ s2.Pr.length := by
    intro a b hke hwe
    by_contra hgt
    have ha_y : (pathPos V.path a.Pr.length).2 = (a.k : ℤ) := by
      rw [a.hEq]; change (pathPos (phiPath a.Pr a.A a.B a.C a.S) _).2 = _
      rw [phiPath_pos_Pr _ _ _ _ _ le_rfl, a.hPr_y]
    have hb_ge : (b.k : ℤ) + 1 ≤ (pathPos V.path a.Pr.length).2 := by
      have hr : a.Pr.length - (b.Pr.length + 1) ≤ b.A.length := by omega
      rw [b.hEq]; change _ ≤ (pathPos (phiPath b.Pr b.A b.B b.C b.S) _).2
      rw [show a.Pr.length = b.Pr.length + 1 + (a.Pr.length - (b.Pr.length + 1)) by omega,
          phiPath_pos_A _ _ _ _ _ hr, b.hPr_y]
      have := b.hBalA.2 _ hr; omega
    omega
  have hp_eq : s1.Pr.length = s2.Pr.length :=
    le_antisymm (hp_le s1 s2 hk_eq (by omega)) (hp_le s2 s1 hk_eq.symm (by omega))
  have ha_eq : s1.A.length = s2.A.length := by omega
  have hb_le : ∀ a b : PhiSplit V, a.k = b.k → a.Pr.length = b.Pr.length → a.A.length = b.A.length →
      a.B.length ≤ b.B.length := by
    intro a b hke hpe hae
    by_contra hgt
    -- At `j = a.Pr.length + a.A.length + b.B.length + 5`, `y` in `b` is `k + 1` (start of `b.C`), while in `a` it's inside `a.B` (`y ≥ k + 2`)!
    have hb_y : (pathPos V.path (b.Pr.length + b.A.length + b.B.length + 5)).2 = (b.k : ℤ) + 1 := by
      rw [b.hEq]; change (pathPos (phiPath b.Pr b.A b.B b.C b.S) _).2 = _
      have := phiPath_pos_C b.Pr b.A b.B b.C b.S (Nat.zero_le _)
      simp only [add_zero, pathPos_zero] at this
      rw [this, b.hPr_y, b.hBalA.1, b.hBalB.1]; ring
    have ha_ge : (a.k : ℤ) + 2 ≤ (pathPos V.path (b.Pr.length + b.A.length + b.B.length + 5)).2 := by
      have hr : b.B.length + 1 ≤ a.B.length := by omega
      rw [a.hEq]; change _ ≤ (pathPos (phiPath a.Pr a.A a.B a.C a.S) _).2
      rw [show b.Pr.length + b.A.length + b.B.length + 5 = a.Pr.length + 1 + a.A.length + 3 + (b.B.length + 1) by omega,
          phiPath_pos_B _ _ _ _ _ hr, a.hPr_y, a.hBalA.1]
      have := a.hBalB.2 _ hr; omega
    omega
  have hb_eq : s1.B.length = s2.B.length :=
    le_antisymm (hb_le s1 s2 hk_eq hp_eq ha_eq) (hb_le s2 s1 hk_eq.symm hp_eq.symm ha_eq.symm)
  have hc_le : ∀ a b : PhiSplit V, a.k = b.k → a.Pr.length = b.Pr.length → a.A.length = b.A.length →
      a.B.length = b.B.length → a.C.length ≤ b.C.length := by
    intro a b hke hpe hae hbe
    by_contra hgt
    have hb_y : (pathPos V.path (b.Pr.length + b.A.length + b.B.length + 5 + (b.C.length + 1))).2 = (b.k : ℤ) := by
      rw [b.hEq]; change (pathPos (phiPath b.Pr b.A b.B b.C b.S) _).2 = _
      rw [phiPath_pos_tail, b.hPr_y, b.hBalA.1, b.hBalB.1]
      have hcd : (pathPos (b.C ++ [.D] ++ b.S) (b.C.length + 1)).2 = -1 := by
        rw [pathPos_append_left (b.C ++ [PathStep.D]) b.S (by simp), pathPos_append_right b.C [PathStep.D] 1,
            b.hBalC.1, pathPos_D_len]; ring
      rw [hcd]; ring
    have ha_ge : (a.k : ℤ) + 1 ≤ (pathPos V.path (b.Pr.length + b.A.length + b.B.length + 5 + (b.C.length + 1))).2 := by
      have hr : b.C.length + 1 ≤ a.C.length := by omega
      rw [a.hEq]; change _ ≤ (pathPos (phiPath a.Pr a.A a.B a.C a.S) _).2
      rw [show b.Pr.length + b.A.length + b.B.length + 5 + (b.C.length + 1) =
            a.Pr.length + a.A.length + a.B.length + 5 + (b.C.length + 1) by omega,
          phiPath_pos_C _ _ _ _ _ hr, a.hPr_y, a.hBalA.1, a.hBalB.1]
      have := a.hBalC.2 _ hr; omega
    omega
  have hc_eq : s1.C.length = s2.C.length :=
    le_antisymm (hc_le s1 s2 hk_eq hp_eq ha_eq hb_eq) (hc_le s2 s1 hk_eq.symm hp_eq.symm ha_eq.symm hb_eq.symm)
  have h12 : phiPath s1.Pr s1.A s1.B s1.C s1.S = phiPath s2.Pr s2.A s2.B s2.C s2.S := s1.hEq.symm.trans s2.hEq
  have htake_eq : ∀ (P1 Q1 P2 Q2 : List PathStep), P1 ++ Q1 = P2 ++ Q2 → P1.length = P2.length → P1 = P2 ∧ Q1 = Q2 := by
    intro P1 Q1 P2 Q2 heq hlen
    have hP : P1 = P2 := by
      have := congrArg (List.take P1.length) heq
      rwa [List.take_left, hlen, List.take_left] at this
    subst hP; exact ⟨rfl, List.append_cancel_left heq⟩
  unfold phiPath at h12
  simp only [List.append_assoc] at h12
  obtain ⟨hPr, h12⟩ := htake_eq _ _ _ _ h12 hp_eq
  have h12 := List.append_cancel_left h12
  obtain ⟨hA, h12⟩ := htake_eq _ _ _ _ h12 ha_eq
  have h12 := List.append_cancel_left h12
  obtain ⟨hB, h12⟩ := htake_eq _ _ _ _ h12 hb_eq
  have h12 := List.append_cancel_left h12
  obtain ⟨hC, h12⟩ := htake_eq _ _ _ _ h12 hc_eq
  have hS := List.append_cancel_left h12
  exact ⟨hPr, hA, hB, hC, hS⟩

/-- Uniqueness of `ThetaSplit`. -/
private lemma thetaSplit_unique {n : ℕ} {V : VMSteadyPath n} (s1 s2 : ThetaSplit V) :
    s1.Pr = s2.Pr ∧ s1.A = s2.A ∧ s1.B = s2.B ∧ s1.C = s2.C ∧ s1.S = s2.S := by
  have hv_val : ∀ s : ThetaSplit V, isValley V.path (s.Pr.length + 1 + s.A.length) := fun s => by
    have hlast : s.A[s.A.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil s.hAne) Nat.zero_lt_one) = .D :=
      balanced_last_eq_D s.hBalA s.hAne
    have hApos : 0 < s.A.length := List.length_pos_of_ne_nil s.hAne
    refine ⟨by omega, by rw [s.hEq]; simp; omega, ?_, ?_⟩
    · have heq : V.path = (s.Pr ++ [PathStep.U] ++ s.A) ++ ([PathStep.U] ++ s.B ++ [PathStep.D] ++ s.C ++ [PathStep.D] ++ s.S) := by
        rw [s.hEq]; simp only [List.append_assoc]
      have h1 : s.Pr.length + 1 + s.A.length - 1 = (s.Pr ++ [PathStep.U]).length + (s.A.length - 1) := by simp; omega
      rw [heq, List.getElem?_append_left (by simp), h1,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem (by omega), hlast]
    · have heq : V.path = (s.Pr ++ [PathStep.U] ++ s.A) ++ ([PathStep.U] ++ s.B ++ [PathStep.D] ++ s.C ++ [PathStep.D] ++ s.S) := by
        rw [s.hEq]; simp only [List.append_assoc]
      have h1 : s.Pr.length + 1 + s.A.length = (s.Pr ++ [PathStep.U] ++ s.A).length + 0 := by simp; omega
      rw [heq, h1, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; rfl
  have hv_y : ∀ s : ThetaSplit V, (pathPos V.path (s.Pr.length + 1 + s.A.length)).2 = (s.k : ℤ) + 1 := fun s => by
    rw [s.hEq]; change (pathPos (thetaPath s.Pr s.A s.B s.C s.S) _).2 = _
    rw [thetaPath_pos_A _ _ _ _ _ le_rfl, s.hPr_y, s.hBalA.1]; ring
  have hk_eq : s1.k = s2.k := by
    have h1 := s1.hMark_max _ (hv_val s2) s2.hMark_pos; rw [hv_y s2] at h1
    have h2 := s2.hMark_max _ (hv_val s1) s1.hMark_pos; rw [hv_y s1] at h2
    omega
  have hv_eq : s1.Pr.length + 1 + s1.A.length = s2.Pr.length + 1 + s2.A.length := by
    have h1 := s1.hMark_left _ (hv_val s2) s2.hMark_pos (by rw [hv_y s2, hk_eq])
    have h2 := s2.hMark_left _ (hv_val s1) s1.hMark_pos (by rw [hv_y s1, hk_eq])
    omega
  have hp_le : ∀ a b : ThetaSplit V, a.k = b.k →
      a.Pr.length + 1 + a.A.length = b.Pr.length + 1 + b.A.length → a.Pr.length ≤ b.Pr.length := by
    intro a b hke hve
    by_contra hgt
    have ha_y : (pathPos V.path a.Pr.length).2 = (a.k : ℤ) := by
      rw [a.hEq]; change (pathPos (thetaPath a.Pr a.A a.B a.C a.S) _).2 = _
      rw [thetaPath_pos_Pr _ _ _ _ _ le_rfl, a.hPr_y]
    have hb_ge : (b.k : ℤ) + 1 ≤ (pathPos V.path a.Pr.length).2 := by
      have hr : a.Pr.length - (b.Pr.length + 1) ≤ b.A.length := by omega
      rw [b.hEq]; change _ ≤ (pathPos (thetaPath b.Pr b.A b.B b.C b.S) _).2
      rw [show a.Pr.length = b.Pr.length + 1 + (a.Pr.length - (b.Pr.length + 1)) by omega,
          thetaPath_pos_A _ _ _ _ _ hr, b.hPr_y]
      have := b.hBalA.2 _ hr; omega
    omega
  have hp_eq : s1.Pr.length = s2.Pr.length :=
    le_antisymm (hp_le s1 s2 hk_eq hv_eq) (hp_le s2 s1 hk_eq.symm hv_eq.symm)
  have ha_eq : s1.A.length = s2.A.length := by omega
  have hb_le : ∀ a b : ThetaSplit V, a.k = b.k → a.Pr.length = b.Pr.length → a.A.length = b.A.length →
      a.B.length ≤ b.B.length := by
    intro a b hke hpe hae
    by_contra hgt
    have hb_y : (pathPos V.path (b.Pr.length + b.A.length + b.B.length + 3)).2 = (b.k : ℤ) + 1 := by
      rw [b.hEq]; change (pathPos (thetaPath b.Pr b.A b.B b.C b.S) _).2 = _
      have := thetaPath_pos_C b.Pr b.A b.B b.C b.S (Nat.zero_le _)
      simp only [add_zero, pathPos_zero] at this
      rw [this, b.hPr_y, b.hBalA.1, b.hBalB.1]; ring
    have ha_ge : (a.k : ℤ) + 2 ≤ (pathPos V.path (b.Pr.length + b.A.length + b.B.length + 3)).2 := by
      have hr : b.B.length + 1 ≤ a.B.length := by omega
      rw [a.hEq]; change _ ≤ (pathPos (thetaPath a.Pr a.A a.B a.C a.S) _).2
      rw [show b.Pr.length + b.A.length + b.B.length + 3 = a.Pr.length + 1 + a.A.length + 1 + (b.B.length + 1) by omega,
          thetaPath_pos_B _ _ _ _ _ hr, a.hPr_y, a.hBalA.1]
      have := a.hBalB.2 _ hr; omega
    omega
  have hb_eq : s1.B.length = s2.B.length :=
    le_antisymm (hb_le s1 s2 hk_eq hp_eq ha_eq) (hb_le s2 s1 hk_eq.symm hp_eq.symm ha_eq.symm)
  have hc_le : ∀ a b : ThetaSplit V, a.k = b.k → a.Pr.length = b.Pr.length → a.A.length = b.A.length →
      a.B.length = b.B.length → a.C.length ≤ b.C.length := by
    intro a b hke hpe hae hbe
    by_contra hgt
    have hb_y : (pathPos V.path (b.Pr.length + b.A.length + b.B.length + 3 + (b.C.length + 1))).2 = (b.k : ℤ) := by
      rw [b.hEq]; change (pathPos (thetaPath b.Pr b.A b.B b.C b.S) _).2 = _
      rw [thetaPath_pos_tail, b.hPr_y, b.hBalA.1, b.hBalB.1]
      have hcd : (pathPos (b.C ++ [.D] ++ b.S) (b.C.length + 1)).2 = -1 := by
        rw [pathPos_append_left (b.C ++ [PathStep.D]) b.S (by simp), pathPos_append_right b.C [PathStep.D] 1,
            b.hBalC.1, pathPos_D_len]; ring
      rw [hcd]; ring
    have ha_ge : (a.k : ℤ) + 1 ≤ (pathPos V.path (b.Pr.length + b.A.length + b.B.length + 3 + (b.C.length + 1))).2 := by
      have hr : b.C.length + 1 ≤ a.C.length := by omega
      rw [a.hEq]; change _ ≤ (pathPos (thetaPath a.Pr a.A a.B a.C a.S) _).2
      rw [show b.Pr.length + b.A.length + b.B.length + 3 + (b.C.length + 1) =
            a.Pr.length + a.A.length + a.B.length + 3 + (b.C.length + 1) by omega,
          thetaPath_pos_C _ _ _ _ _ hr, a.hPr_y, a.hBalA.1, a.hBalB.1]
      have := a.hBalC.2 _ hr; omega
    omega
  have hc_eq : s1.C.length = s2.C.length :=
    le_antisymm (hc_le s1 s2 hk_eq hp_eq ha_eq hb_eq) (hc_le s2 s1 hk_eq.symm hp_eq.symm ha_eq.symm hb_eq.symm)
  have h12 : thetaPath s1.Pr s1.A s1.B s1.C s1.S = thetaPath s2.Pr s2.A s2.B s2.C s2.S := s1.hEq.symm.trans s2.hEq
  have htake_eq : ∀ (P1 Q1 P2 Q2 : List PathStep), P1 ++ Q1 = P2 ++ Q2 → P1.length = P2.length → P1 = P2 ∧ Q1 = Q2 := by
    intro P1 Q1 P2 Q2 heq hlen
    have hP : P1 = P2 := by
      have := congrArg (List.take P1.length) heq
      rwa [List.take_left, hlen, List.take_left] at this
    subst hP; exact ⟨rfl, List.append_cancel_left heq⟩
  unfold thetaPath at h12
  simp only [List.append_assoc] at h12
  obtain ⟨hPr, h12⟩ := htake_eq _ _ _ _ h12 hp_eq
  have h12 := List.append_cancel_left h12
  obtain ⟨hA, h12⟩ := htake_eq _ _ _ _ h12 ha_eq
  have h12 := List.append_cancel_left h12
  obtain ⟨hB, h12⟩ := htake_eq _ _ _ _ h12 hb_eq
  have h12 := List.append_cancel_left h12
  obtain ⟨hC, h12⟩ := htake_eq _ _ _ _ h12 hc_eq
  have hS := List.append_cancel_left h12
  exact ⟨hPr, hA, hB, hC, hS⟩

/-- Step lookup helpers for `phiPath` and `thetaPath`. -/
private lemma phiPath_len (Pr A B C S : List PathStep) :
    (phiPath Pr A B C S).length = Pr.length + A.length + B.length + C.length + S.length + 6 := by
  unfold phiPath; simp; omega

private lemma thetaPath_len (Pr A' B' C S : List PathStep) :
    (thetaPath Pr A' B' C S).length = Pr.length + A'.length + B'.length + C.length + S.length + 4 := by
  unfold thetaPath; simp; omega

private lemma phiPath_get?_Pr (Pr A B C S : List PathStep) {i : ℕ} (hi : i < Pr.length) :
    (phiPath Pr A B C S)[i]? = Pr[i]? := by
  unfold phiPath; simp only [List.append_assoc]; exact List.getElem?_append_left hi

private lemma phiPath_get?_U0 (Pr A B C S : List PathStep) :
    (phiPath Pr A B C S)[Pr.length]? = some .U := by
  unfold phiPath; simp only [List.append_assoc]
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

private lemma phiPath_get?_A (Pr A B C S : List PathStep) {r : ℕ} (hr : r < A.length) :
    (phiPath Pr A B C S)[Pr.length + 1 + r]? = A[r]? := by
  have heq : phiPath Pr A B C S = (Pr ++ [PathStep.U]) ++ (A ++ ([PathStep.D, PathStep.U, PathStep.W] ++ B ++ [PathStep.D] ++ C ++ [PathStep.D] ++ S)) := by
    unfold phiPath; simp only [List.append_assoc]
  rw [heq, show Pr.length + 1 + r = (Pr ++ [PathStep.U]).length + r by simp,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left hr]

private lemma phiPath_get?_D1 (Pr A B C S : List PathStep) :
    (phiPath Pr A B C S)[Pr.length + 1 + A.length]? = some .D := by
  have heq : phiPath Pr A B C S = (Pr ++ [PathStep.U] ++ A) ++ ([PathStep.D, PathStep.U, PathStep.W] ++ B ++ [PathStep.D] ++ C ++ [PathStep.D] ++ S) := by
    unfold phiPath; simp only [List.append_assoc]
  rw [heq, show Pr.length + 1 + A.length = (Pr ++ [PathStep.U] ++ A).length + 0 by simp; omega,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; rfl

private lemma phiPath_get?_U1 (Pr A B C S : List PathStep) :
    (phiPath Pr A B C S)[Pr.length + 1 + A.length + 1]? = some .U := by
  have heq : phiPath Pr A B C S = (Pr ++ [PathStep.U] ++ A) ++ ([PathStep.D, PathStep.U, PathStep.W] ++ B ++ [PathStep.D] ++ C ++ [PathStep.D] ++ S) := by
    unfold phiPath; simp only [List.append_assoc]
  rw [heq, show Pr.length + 1 + A.length + 1 = (Pr ++ [PathStep.U] ++ A).length + 1 by simp; omega,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; rfl

private lemma phiPath_get?_W1 (Pr A B C S : List PathStep) :
    (phiPath Pr A B C S)[Pr.length + 1 + A.length + 2]? = some .W := by
  have heq : phiPath Pr A B C S = (Pr ++ [PathStep.U] ++ A) ++ ([PathStep.D, PathStep.U, PathStep.W] ++ B ++ [PathStep.D] ++ C ++ [PathStep.D] ++ S) := by
    unfold phiPath; simp only [List.append_assoc]
  rw [heq, show Pr.length + 1 + A.length + 2 = (Pr ++ [PathStep.U] ++ A).length + 2 by simp; omega,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; rfl

private lemma phiPath_get?_B (Pr A B C S : List PathStep) {r : ℕ} (hr : r < B.length) :
    (phiPath Pr A B C S)[Pr.length + 1 + A.length + 3 + r]? = B[r]? := by
  have heq : phiPath Pr A B C S = (Pr ++ [PathStep.U] ++ A ++ [PathStep.D, PathStep.U, PathStep.W]) ++ (B ++ ([PathStep.D] ++ C ++ [PathStep.D] ++ S)) := by
    unfold phiPath; simp only [List.append_assoc]
  rw [heq, show Pr.length + 1 + A.length + 3 + r = (Pr ++ [PathStep.U] ++ A ++ [PathStep.D, PathStep.U, PathStep.W]).length + r by simp; omega,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left hr]

private lemma phiPath_get?_D2 (Pr A B C S : List PathStep) :
    (phiPath Pr A B C S)[Pr.length + A.length + B.length + 4]? = some .D := by
  have heq : phiPath Pr A B C S = (Pr ++ [PathStep.U] ++ A ++ [PathStep.D, PathStep.U, PathStep.W] ++ B) ++ ([PathStep.D] ++ C ++ [PathStep.D] ++ S) := by
    unfold phiPath; simp only [List.append_assoc]
  rw [heq, show Pr.length + A.length + B.length + 4 = (Pr ++ [PathStep.U] ++ A ++ [PathStep.D, PathStep.U, PathStep.W] ++ B).length + 0 by simp; omega,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; rfl

private lemma phiPath_get?_tail (Pr A B C S : List PathStep) (t : ℕ) :
    (phiPath Pr A B C S)[Pr.length + A.length + B.length + 5 + t]? = (C ++ [.D] ++ S)[t]? := by
  have heq : phiPath Pr A B C S = (Pr ++ [PathStep.U] ++ A ++ [PathStep.D, PathStep.U, PathStep.W] ++ B ++ [PathStep.D]) ++ (C ++ [PathStep.D] ++ S) := by
    unfold phiPath; simp only [List.append_assoc]
  rw [heq, show Pr.length + A.length + B.length + 5 + t = (Pr ++ [PathStep.U] ++ A ++ [PathStep.D, PathStep.U, PathStep.W] ++ B ++ [PathStep.D]).length + t by simp; omega,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private lemma thetaPath_get?_Pr (Pr A' B' C S : List PathStep) {i : ℕ} (hi : i < Pr.length) :
    (thetaPath Pr A' B' C S)[i]? = Pr[i]? := by
  unfold thetaPath; simp only [List.append_assoc]; exact List.getElem?_append_left hi

private lemma thetaPath_get?_U0 (Pr A' B' C S : List PathStep) :
    (thetaPath Pr A' B' C S)[Pr.length]? = some .U := by
  unfold thetaPath; simp only [List.append_assoc]
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

private lemma thetaPath_get?_A (Pr A' B' C S : List PathStep) {r : ℕ} (hr : r < A'.length) :
    (thetaPath Pr A' B' C S)[Pr.length + 1 + r]? = A'[r]? := by
  have heq : thetaPath Pr A' B' C S = (Pr ++ [PathStep.U]) ++ (A' ++ ([PathStep.U] ++ B' ++ [PathStep.D] ++ C ++ [PathStep.D] ++ S)) := by
    unfold thetaPath; simp only [List.append_assoc]
  rw [heq, show Pr.length + 1 + r = (Pr ++ [PathStep.U]).length + r by simp,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left hr]

private lemma thetaPath_get?_U1 (Pr A' B' C S : List PathStep) :
    (thetaPath Pr A' B' C S)[Pr.length + 1 + A'.length]? = some .U := by
  have heq : thetaPath Pr A' B' C S = (Pr ++ [PathStep.U] ++ A') ++ ([PathStep.U] ++ B' ++ [PathStep.D] ++ C ++ [PathStep.D] ++ S) := by
    unfold thetaPath; simp only [List.append_assoc]
  rw [heq, show Pr.length + 1 + A'.length = (Pr ++ [PathStep.U] ++ A').length + 0 by simp; omega,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; rfl

private lemma thetaPath_get?_B (Pr A' B' C S : List PathStep) {r : ℕ} (hr : r < B'.length) :
    (thetaPath Pr A' B' C S)[Pr.length + 1 + A'.length + 1 + r]? = B'[r]? := by
  have heq : thetaPath Pr A' B' C S = (Pr ++ [PathStep.U] ++ A' ++ [PathStep.U]) ++ (B' ++ ([PathStep.D] ++ C ++ [PathStep.D] ++ S)) := by
    unfold thetaPath; simp only [List.append_assoc]
  rw [heq, show Pr.length + 1 + A'.length + 1 + r = (Pr ++ [PathStep.U] ++ A' ++ [PathStep.U]).length + r by simp; omega,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left hr]

private lemma thetaPath_get?_D2 (Pr A' B' C S : List PathStep) :
    (thetaPath Pr A' B' C S)[Pr.length + A'.length + B'.length + 2]? = some .D := by
  have heq : thetaPath Pr A' B' C S = (Pr ++ [PathStep.U] ++ A' ++ [PathStep.U] ++ B') ++ ([PathStep.D] ++ C ++ [PathStep.D] ++ S) := by
    unfold thetaPath; simp only [List.append_assoc]
  rw [heq, show Pr.length + A'.length + B'.length + 2 = (Pr ++ [PathStep.U] ++ A' ++ [PathStep.U] ++ B').length + 0 by simp; omega,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; rfl

private lemma thetaPath_get?_tail (Pr A' B' C S : List PathStep) (t : ℕ) :
    (thetaPath Pr A' B' C S)[Pr.length + A'.length + B'.length + 3 + t]? = (C ++ [.D] ++ S)[t]? := by
  have heq : thetaPath Pr A' B' C S = (Pr ++ [PathStep.U] ++ A' ++ [PathStep.U] ++ B' ++ [PathStep.D]) ++ (C ++ [PathStep.D] ++ S) := by
    unfold thetaPath; simp only [List.append_assoc]
  rw [heq, show Pr.length + A'.length + B'.length + 3 + t = (Pr ++ [PathStep.U] ++ A' ++ [PathStep.U] ++ B' ++ [PathStep.D]).length + t by simp; omega,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private lemma numW_phiPath_eq (Pr A B C S : List PathStep) :
    numW (phiPath Pr A B C S) =
      numW (if A = [] then thetaPath Pr B [] C S else thetaPath Pr A B C S) + 1 := by
  split_ifs with hA
  · subst hA; unfold numW phiPath thetaPath
    simp only [List.count_append, List.count_cons, List.count_nil, beq_iff_eq, reduceCtorEq, ↓reduceIte]
    omega
  · unfold numW phiPath thetaPath
    simp only [List.count_append, List.count_cons, List.count_nil, beq_iff_eq, reduceCtorEq, ↓reduceIte]
    omega

private lemma isSteady_phi_to_theta {n : ℕ} {Pr A B C S : List PathStep} {k : ℕ}
    (hPr_y : (pathPos Pr Pr.length).2 = (k : ℤ))
    (hBalA : Balanced A) (hBalB : Balanced B) (hBne : B ≠ []) (_hBalC : Balanced C) :
    IsSteadyPath n (phiPath Pr A B C S) →
      IsSteadyPath n (if A = [] then thetaPath Pr B [] C S else thetaPath Pr A B C S) := by
  let A' := if A = [] then B else A
  let B' := if A = [] then [] else B
  have hQ_eq : (if A = [] then thetaPath Pr B [] C S else thetaPath Pr A B C S) = thetaPath Pr A' B' C S := by
    by_cases hA : A = [] <;> simp [A', B', hA]
  rw [hQ_eq]
  set P := phiPath Pr A B C S
  set Q := thetaPath Pr A' B' C S
  have hlenP : P.length = Pr.length + A.length + B.length + C.length + S.length + 6 := phiPath_len Pr A B C S
  have hlenQ : Q.length = Pr.length + A'.length + B'.length + C.length + S.length + 4 := thetaPath_len Pr A' B' C S
  have hab_len : A'.length + B'.length = A.length + B.length := by
    by_cases hA : A = [] <;> simp [A', B', hA]
  have hab_pos : (pathPos A' A'.length).1 + (pathPos B' B'.length).1 = (pathPos A A.length).1 + (pathPos B B.length).1 ∧
      (pathPos A' A'.length).2 + (pathPos B' B'.length).2 = (pathPos A A.length).2 + (pathPos B B.length).2 := by
    by_cases hA : A = []
    · subst hA; simp [A', B', pathPos]
    · simp [A', B', hA]
  have htail_pos : ∀ t, pathPos Q (Pr.length + A.length + B.length + 3 + t) =
      pathPos P (Pr.length + A.length + B.length + 5 + t) := fun t => by
    have h1 := thetaPath_pos_tail Pr A' B' C S t
    have h2 := phiPath_pos_tail Pr A B C S t
    rw [show Pr.length + A'.length + B'.length + 3 + t = Pr.length + A.length + B.length + 3 + t by omega] at h1
    rw [h1, h2]; ext <;> dsimp <;> linarith [hab_pos.1, hab_pos.2]
  have hend_eq : pathPos Q Q.length = pathPos P P.length := by
    have := htail_pos (C.length + 1 + S.length)
    rwa [show Pr.length + A.length + B.length + 3 + (C.length + 1 + S.length) = Q.length by omega,
         show Pr.length + A.length + B.length + 5 + (C.length + 1 + S.length) = P.length by omega] at this
  -- Monotone `δ`-preserving map `f : ℕ → ℕ` from `Q`-vertices to `P`-vertices!
  let f : ℕ → ℕ := fun j =>
    if A = [] then
      if j ≤ Pr.length then j
      else if j ≤ Pr.length + 1 + B.length then j + 3
      else if j = Pr.length + 2 + B.length then Pr.length + 4 + B.length
      else j + 2
    else
      if j ≤ Pr.length + 1 + A.length then j
      else j + 2
  have hf_le : ∀ j ≤ Q.length, f j ≤ P.length := fun j hj => by
    dsimp only [f]; split_ifs <;> omega
  have hf_mono : ∀ j₁ j₂, j₁ ≤ j₂ → f j₁ ≤ f j₂ := fun j₁ j₂ h => by
    dsimp only [f]; split_ifs <;> omega
  have hf_delta : ∀ j ≤ Q.length, deltaPos Q j = deltaPos P (f j) := fun j hj => by
    by_cases hA : A = []
    · subst hA
      have hA' : A' = B := if_pos rfl
      have hB' : B' = [] := if_pos rfl
      by_cases h1 : j ≤ Pr.length
      · have hf1 : f j = j := by simp [f, h1]
        rw [hf1]; simp [deltaPos, Q, P, thetaPath_pos_Pr _ _ _ _ _ h1, phiPath_pos_Pr _ _ _ _ _ h1]
      · by_cases h2 : j ≤ Pr.length + 1 + B.length
        · have hf2 : f j = j + 3 := by simp [f, h1, h2]
          rw [hf2]
          let r := j - (Pr.length + 1)
          have hr : r ≤ B.length := by omega
          have hj1 : j = Pr.length + 1 + r := by omega
          have hj2 : j + 3 = Pr.length + 1 + ([] : List PathStep).length + 3 + r := by simp; omega
          have hq := thetaPath_pos_A Pr A' B' C S (show r ≤ A'.length by simp [hA']; exact hr)
          have hp := phiPath_pos_B Pr [] B C S hr
          simp only [hA', pathPos_zero, List.length_nil] at hq hp
          rw [deltaPos, deltaPos, hj1]; simp only [Q, P, hA']; rw [hq, ← hj1, hj2]; simp only [List.length_nil]; rw [hp]; simp; ring
        · by_cases h3 : j = Pr.length + 2 + B.length
          · have hf3 : f j = Pr.length + 4 + B.length := by simp [f, h3]; omega
            rw [hf3, h3]
            have hq := thetaPath_pos_B Pr A' B' C S (show 0 ≤ B'.length by omega)
            have hp := phiPath_pos_B Pr [] B C S le_rfl
            simp only [hA', hB', pathPos_zero, List.length_nil] at hq hp
            rw [show Pr.length + 2 + B.length = Pr.length + 1 + B.length + 1 + 0 by omega,
                show Pr.length + 4 + B.length = Pr.length + 1 + 0 + 3 + B.length by omega]
            rw [deltaPos, deltaPos]; simp only [Q, P, hA', hB']; rw [hq, hp]; simp; ring
          · have hf4 : f j = j + 2 := by simp [f, h1, h2, h3]
            rw [hf4]
            have ht := htail_pos (j - (Pr.length + 3 + B.length))
            simp only [List.length_nil] at ht
            rw [show Pr.length + 0 + B.length + 3 + (j - (Pr.length + 3 + B.length)) = j by omega,
                show Pr.length + 0 + B.length + 5 + (j - (Pr.length + 3 + B.length)) = j + 2 by omega] at ht
            simp [deltaPos, ht]
    · have hA' : A' = A := if_neg hA
      have hB' : B' = B := if_neg hA
      by_cases h1 : j ≤ Pr.length
      · have hf1 : f j = j := by simp [f, hA, show j ≤ Pr.length + 1 + A.length by omega]
        rw [hf1]; simp [deltaPos, Q, P, thetaPath_pos_Pr _ _ _ _ _ h1, phiPath_pos_Pr _ _ _ _ _ h1]
      · by_cases h2 : j ≤ Pr.length + 1 + A.length
        · have hf2 : f j = j := by simp [f, hA, h2]
          rw [hf2]
          let r := j - (Pr.length + 1)
          have hr : r ≤ A.length := by omega
          rw [show j = Pr.length + 1 + r by omega]
          have hq := thetaPath_pos_A Pr A' B' C S (show r ≤ A'.length by simp [hA']; exact hr)
          have hp := phiPath_pos_A Pr A B C S hr
          simp only [hA'] at hq
          simp [deltaPos, Q, P, hA', hq, hp]
        · by_cases h3 : j ≤ Pr.length + 1 + A.length + 1 + B.length
          · have hf3 : f j = j + 2 := by simp [f, hA, h2]
            rw [hf3]
            let r := j - (Pr.length + 1 + A.length + 1)
            have hr : r ≤ B.length := by omega
            have hq := thetaPath_pos_B Pr A' B' C S (show r ≤ B'.length by simp [hB']; exact hr)
            have hp := phiPath_pos_B Pr A B C S hr
            simp only [hA', hB'] at hq
            rw [show j = Pr.length + 1 + A.length + 1 + r by omega,
                show Pr.length + 1 + A.length + 1 + r + 2 = Pr.length + 1 + A.length + 3 + r by omega]
            simp [deltaPos, Q, P, hA', hB', hq, hp]
          · have hf4 : f j = j + 2 := by simp [f, hA, h2]
            rw [hf4]
            have ht := htail_pos (j - (Pr.length + A.length + B.length + 3))
            rw [show Pr.length + A.length + B.length + 3 + (j - (Pr.length + A.length + B.length + 3)) = j by omega,
                show Pr.length + A.length + B.length + 5 + (j - (Pr.length + A.length + B.length + 3)) = j + 2 by omega] at ht
            simp [deltaPos, ht]
  have hB_first : B[0]'(List.length_pos_of_ne_nil hBne) ≠ .D := balanced_first_ne_D hBalB hBne
  have hB_last : B[B.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hBne) Nat.zero_lt_one) = .D :=
    balanced_last_eq_D hBalB hBne
  have hget_eq : ∀ (L : List PathStep) (i : ℕ) (hi : i < L.length) (s : PathStep), L[i]? = some s → L[i]'hi = s :=
    fun L i hi s h => Option.some.inj (by rwa [← List.getElem?_eq_getElem hi])
  have hget?_of : ∀ (L : List PathStep) (i : ℕ) (hi : i < L.length), L[i]? = some (L[i]'hi) :=
    fun L i hi => List.getElem?_eq_getElem hi
  intro hP
  refine ⟨hend_eq.trans hP.1, ?_, ?_, ?_⟩
  · -- Cone `0 ≤ y ≤ x` for `Q`
    intro j hj
    have hd : 0 ≤ deltaPos Q j := by
      rw [hf_delta j hj]; have := hP.2.1 (f j) (hf_le j hj); unfold deltaPos; omega
    have hy : 0 ≤ (pathPos Q j).2 := by
      by_cases h1 : j ≤ Pr.length
      · rw [thetaPath_pos_Pr _ _ _ _ _ h1, ← phiPath_pos_Pr Pr A B C S h1]
        exact (hP.2.1 j (by omega)).1
      · by_cases h2 : j ≤ Pr.length + 1 + A'.length
        · let r := j - (Pr.length + 1)
          have hr : r ≤ A'.length := by omega
          rw [show j = Pr.length + 1 + r by omega, thetaPath_pos_A _ _ _ _ _ hr, hPr_y]
          have hba : 0 ≤ (pathPos A' r).2 := by
            by_cases hA : A = []
            · simp only [A', if_pos hA] at hr ⊢; exact hBalB.2 r hr
            · simp only [A', if_neg hA] at hr ⊢; exact hBalA.2 r hr
          omega
        · by_cases h3 : j ≤ Pr.length + 1 + A'.length + 1 + B'.length
          · let r := j - (Pr.length + 1 + A'.length + 1)
            have hr : r ≤ B'.length := by omega
            rw [show j = Pr.length + 1 + A'.length + 1 + r by omega, thetaPath_pos_B _ _ _ _ _ hr, hPr_y]
            have hba : (pathPos A' A'.length).2 = 0 := by
              by_cases hA : A = [] <;> simp [A', hA, hBalA.1, hBalB.1]
            have hbb : 0 ≤ (pathPos B' r).2 := by
              by_cases hA : A = []
              · simp only [B', if_pos hA, List.length_nil] at hr ⊢; rw [show r = 0 by omega]; simp [pathPos]
              · simp only [B', if_neg hA] at hr ⊢; exact hBalB.2 r hr
            omega
          · have ht := htail_pos (j - (Pr.length + A.length + B.length + 3))
            rw [show Pr.length + A.length + B.length + 3 + (j - (Pr.length + A.length + B.length + 3)) = j by omega] at ht
            rw [ht]; exact (hP.2.1 _ (by omega)).1
    unfold deltaPos at hd; omega
  · -- No `WD` or `DW` in `Q`
    intro i hi
    have hpair_from_P : ∀ i', i' + 1 < P.length → Q[i]? = P[i']? → Q[i + 1]? = P[i' + 1]? →
        ¬ (Q[i]'(by omega) = .W ∧ Q[i + 1]'hi = .D) ∧ ¬ (Q[i]'(by omega) = .D ∧ Q[i + 1]'hi = .W) := by
      intro i' hi' h0 h1
      have he0 : Q[i]'(by omega) = P[i']'(by omega) := hget_eq Q i (by omega) _ (h0.trans (hget?_of P i' (by omega)))
      have he1 : Q[i + 1]'hi = P[i' + 1]'hi' := hget_eq Q (i + 1) hi _ (h1.trans (hget?_of P (i' + 1) hi'))
      rw [he0, he1]; exact hP.2.2.1 i' hi'
    by_cases h1 : i + 1 < Pr.length
    · exact hpair_from_P i (by omega)
        ((thetaPath_get?_Pr _ _ _ _ _ (by omega)).trans (phiPath_get?_Pr _ _ _ _ _ (by omega)).symm)
        ((thetaPath_get?_Pr _ _ _ _ _ h1).trans (phiPath_get?_Pr _ _ _ _ _ h1).symm)
    · by_cases h2 : i + 1 = Pr.length
      · exact hpair_from_P i (by omega)
          ((thetaPath_get?_Pr _ _ _ _ _ (by omega)).trans (phiPath_get?_Pr _ _ _ _ _ (by omega)).symm)
          (by rw [h2, thetaPath_get?_U0, phiPath_get?_U0])
      · by_cases h3 : i = Pr.length
        · have hQi : Q[i]'(by omega) = .U := hget_eq Q i (by omega) .U (by rw [h3, thetaPath_get?_U0])
          rw [hQi]; simp
        · by_cases h4 : i + 1 < Pr.length + 1 + A'.length
          · by_cases hA : A = []
            · subst hA; simp only [A', if_pos rfl] at h4
              let r := i - (Pr.length + 1)
              exact hpair_from_P (Pr.length + 4 + r) (by omega)
                (by rw [show i = Pr.length + 1 + r by omega, thetaPath_get?_A _ _ _ _ _ (by simp [A']; omega)]
                    have := phiPath_get?_B Pr [] B C S (show r < B.length by omega)
                    simp only [List.length_nil] at this; rw [show Pr.length + 4 + r = Pr.length + 1 + 0 + 3 + r by omega, this]; simp [A'])
                (by rw [show i + 1 = Pr.length + 1 + (r + 1) by omega, thetaPath_get?_A _ _ _ _ _ (by simp [A']; omega)]
                    have := phiPath_get?_B Pr [] B C S (show r + 1 < B.length by omega)
                    simp only [List.length_nil] at this; rw [show Pr.length + 4 + r + 1 = Pr.length + 1 + 0 + 3 + (r + 1) by omega, this]; simp [A'])
            · simp only [A', if_neg hA] at h4
              let r := i - (Pr.length + 1)
              exact hpair_from_P i (by omega)
                (by rw [show i = Pr.length + 1 + r by omega, thetaPath_get?_A _ _ _ _ _ (by simp [A', hA]; omega),
                        phiPath_get?_A _ _ _ _ _ (by omega)]; simp [A', hA])
                (by rw [show i + 1 = Pr.length + 1 + (r + 1) by omega, thetaPath_get?_A _ _ _ _ _ (by simp [A', hA]; omega),
                        phiPath_get?_A _ _ _ _ _ (by omega)]; simp [A', hA])
          · by_cases h5 : i + 1 = Pr.length + 1 + A'.length
            · have hQ1 : Q[i + 1]'hi = .U := hget_eq Q (i + 1) hi .U (by rw [h5, thetaPath_get?_U1])
              rw [hQ1]; simp
            · by_cases h6 : i = Pr.length + 1 + A'.length
              · have hQi : Q[i]'(by omega) = .U := hget_eq Q i (by omega) .U (by rw [h6, thetaPath_get?_U1])
                rw [hQi]; simp
              · by_cases h7 : i + 1 < Pr.length + 1 + A'.length + 1 + B'.length
                · have hA : A ≠ [] := by
                    intro h0; simp [B', h0] at h7; omega
                  have hA' : A' = A := if_neg hA
                  have hB' : B' = B := if_neg hA
                  let r := i - (Pr.length + 1 + A.length + 1)
                  have hi_eq : i = Pr.length + 1 + A.length + 1 + r := by rw [hA'] at h4 h5 h6; omega
                  have hr1 : r < B.length := by rw [hA', hB'] at h7; omega
                  have hr2 : r + 1 < B.length := by rw [hA', hB'] at h7; omega
                  exact hpair_from_P (i + 2) (by omega)
                    (by dsimp only [Q, P]; rw [hi_eq, hA', hB', thetaPath_get?_B _ _ _ _ _ hr1,
                          show Pr.length + 1 + A.length + 1 + r + 2 = Pr.length + 1 + A.length + 3 + r by omega,
                          phiPath_get?_B Pr A B C S hr1])
                    (by dsimp only [Q, P]; rw [show i + 1 = Pr.length + 1 + A.length + 1 + (r + 1) by omega,
                          hA', hB', thetaPath_get?_B _ _ _ _ _ hr2,
                          show i + 2 + 1 = Pr.length + 1 + A.length + 3 + (r + 1) by omega,
                          phiPath_get?_B Pr A B C S hr2])
                · by_cases h8 : i + 1 = Pr.length + A'.length + B'.length + 2
                  · have hA : A ≠ [] := by intro h0; simp [B', h0] at h6 h8; omega
                    have hB' : B' = B := if_neg hA
                    have hBpos : 0 < B.length := List.length_pos_of_ne_nil hBne
                    have hQ1 : Q[i + 1]'hi = .D := hget_eq Q (i + 1) hi .D (by rw [h8, thetaPath_get?_D2])
                    have hQi : Q[i]'(by omega) = .D := by
                      apply hget_eq Q i (by omega) .D
                      dsimp only [Q]
                      rw [show i = Pr.length + 1 + A'.length + 1 + (B'.length - 1) by rw [hB'] at h8 ⊢; omega,
                          thetaPath_get?_B _ _ _ _ _ (by rw [hB']; exact Nat.sub_lt hBpos Nat.zero_lt_one)]
                      simp only [hB', List.getElem?_eq_getElem (Nat.sub_lt hBpos Nat.zero_lt_one), hB_last]
                    rw [hQi, hQ1]; simp
                  · by_cases h9 : i = Pr.length + A'.length + B'.length + 2
                    · exact hpair_from_P (i + 2) (by omega)
                        (by rw [h9, thetaPath_get?_D2, show Pr.length + A'.length + B'.length + 2 + 2 = Pr.length + A.length + B.length + 4 by omega, phiPath_get?_D2])
                        (by rw [show i + 1 = Pr.length + A'.length + B'.length + 3 + 0 by omega, thetaPath_get?_tail,
                                show i + 2 + 1 = Pr.length + A.length + B.length + 5 + 0 by omega, phiPath_get?_tail])
                    · let t := i - (Pr.length + A'.length + B'.length + 3)
                      exact hpair_from_P (i + 2) (by omega)
                        (by rw [show i = Pr.length + A'.length + B'.length + 3 + t by omega, thetaPath_get?_tail,
                                show Pr.length + A'.length + B'.length + 3 + t + 2 = Pr.length + A.length + B.length + 5 + t by omega, phiPath_get?_tail])
                        (by rw [show i + 1 = Pr.length + A'.length + B'.length + 3 + (t + 1) by omega, thetaPath_get?_tail,
                                show i + 2 + 1 = Pr.length + A.length + B.length + 5 + (t + 1) by omega, phiPath_get?_tail])
  · -- `(S1)/(S2)` for `Q` via monotone `δ`-preserving map `f`!
    intro i hi hUW hU j hij hjQ
    change deltaPos Q (i + 1) ≤ deltaPos Q j
    rw [hf_delta (i + 1) (by omega), hf_delta j hjQ]
    -- Show `(f (i + 1) - 1, f (i + 1))` is a `(U|W)U` pair in `P`!
    have hpairP : ∃ i' : ℕ, ∃ hi' : i' + 1 < P.length, i' + 1 = f (i + 1) ∧
        (P[i']'(by omega) = .U ∨ P[i']'(by omega) = .W) ∧ P[i' + 1]'hi' = .U := by
      have hQi_get : Q[i]? = some (Q[i]'(by omega)) := hget?_of Q i (by omega)
      have hQi1_get : Q[i + 1]? = some .U := by rw [hget?_of Q (i + 1) hi, hU]
      by_cases h1 : i + 1 < Pr.length
      · refine ⟨i, by omega, by dsimp [f]; split_ifs <;> omega, ?_, ?_⟩
        · have he : P[i]'(by omega) = Q[i]'(by omega) :=
            hget_eq P i (by omega) _ ((phiPath_get?_Pr _ _ _ _ _ (by omega)).trans ((thetaPath_get?_Pr _ _ _ _ _ (by omega)).symm.trans hQi_get))
          rwa [he]
        · exact hget_eq P (i + 1) (by omega) .U ((phiPath_get?_Pr _ _ _ _ _ h1).trans ((thetaPath_get?_Pr _ _ _ _ _ h1).symm.trans hQi1_get))
      · by_cases h2 : i + 1 = Pr.length
        · refine ⟨i, by omega, by dsimp [f]; split_ifs <;> omega, ?_, ?_⟩
          · have he : P[i]'(by omega) = Q[i]'(by omega) :=
              hget_eq P i (by omega) _ ((phiPath_get?_Pr _ _ _ _ _ (by omega)).trans ((thetaPath_get?_Pr _ _ _ _ _ (by omega)).symm.trans hQi_get))
            rwa [he]
          · exact hget_eq P (i + 1) (by omega) .U (by rw [h2, phiPath_get?_U0])
        · by_cases h3 : i = Pr.length
          · -- `Q[i] = .U`, `Q[i+1] = A'[0] = .U`
            by_cases hA : A = []
            · subst hA
              have hB0 : B[0]'(List.length_pos_of_ne_nil hBne) = .U := by
                have h := thetaPath_get?_A Pr A' B' C S (show 0 < A'.length by simp [A']; exact List.length_pos_of_ne_nil hBne)
                simp only [add_zero] at h; rw [← h3] at h
                have h' : Q[i + 1]? = A'[0]? := h
                rw [hQi1_get] at h'; simp only [A', if_pos rfl] at h'
                exact hget_eq B 0 (List.length_pos_of_ne_nil hBne) .U h'.symm
              refine ⟨Pr.length + 3, by omega, by simp [f, h3], Or.inr ?_, ?_⟩
              · exact hget_eq P (Pr.length + 3) (by omega) .W (by have := phiPath_get?_W1 Pr [] B C S; simpa using this)
              · exact hget_eq P (Pr.length + 4) (by omega) .U (by
                  have := phiPath_get?_B Pr [] B C S (List.length_pos_of_ne_nil hBne)
                  simp only [List.length_nil, add_zero] at this
                  rw [show Pr.length + 3 + 1 = Pr.length + 1 + 3 by omega, this, hget?_of B 0 (List.length_pos_of_ne_nil hBne), hB0])
            · have hAne : A ≠ [] := hA
              have hA0 : A[0]'(List.length_pos_of_ne_nil hAne) = .U := by
                have h := thetaPath_get?_A Pr A' B' C S (show 0 < A'.length by simp [A', hA]; exact List.length_pos_of_ne_nil hAne)
                simp only [add_zero] at h; rw [← h3] at h
                have h' : Q[i + 1]? = A'[0]? := h
                rw [hQi1_get] at h'; simp only [A', if_neg hA] at h'
                exact hget_eq A 0 (List.length_pos_of_ne_nil hAne) .U h'.symm
              refine ⟨Pr.length, by omega, by simp [f, hA, h3], Or.inl ?_, ?_⟩
              · exact hget_eq P Pr.length (by omega) .U (phiPath_get?_U0 _ _ _ _ _)
              · exact hget_eq P (Pr.length + 1) (by omega) .U (by
                  have := phiPath_get?_A Pr A B C S (List.length_pos_of_ne_nil hAne)
                  simp only [add_zero] at this; rw [this, hget?_of A 0 (List.length_pos_of_ne_nil hAne), hA0])
          · by_cases h4 : i + 1 < Pr.length + 1 + A'.length
            · by_cases hA : A = []
              · subst hA
                have hA' : A' = B := if_pos rfl
                rw [hA'] at h4
                let r := i - (Pr.length + 1)
                refine ⟨Pr.length + 4 + r, by omega, by dsimp only [f]; rw [if_pos rfl]; split_ifs <;> omega, ?_, ?_⟩
                · have he : P[Pr.length + 4 + r]'(by omega) = Q[i]'(by omega) := by
                    apply hget_eq P _ (by omega) _
                    have h1' := phiPath_get?_B Pr [] B C S (show r < B.length by omega)
                    simp only [List.length_nil] at h1'
                    rw [show Pr.length + 4 + r = Pr.length + 1 + 0 + 3 + r by omega, h1']
                    have h2' := thetaPath_get?_A Pr A' B' C S (show r < A'.length by rw [hA']; omega)
                    rw [show Pr.length + 1 + r = i by omega] at h2'
                    exact ((h2' : Q[i]? = A'[r]?).trans (by rw [hA'])).symm.trans hQi_get
                  rwa [he]
                · apply hget_eq P _ (by omega) .U
                  have h1' := phiPath_get?_B Pr [] B C S (show r + 1 < B.length by omega)
                  simp only [List.length_nil] at h1'
                  rw [show Pr.length + 4 + r + 1 = Pr.length + 1 + 0 + 3 + (r + 1) by omega, h1']
                  have h2' := thetaPath_get?_A Pr A' B' C S (show r + 1 < A'.length by rw [hA']; omega)
                  rw [show Pr.length + 1 + (r + 1) = i + 1 by omega] at h2'
                  exact ((h2' : Q[i + 1]? = A'[r + 1]?).trans (by rw [hA'])).symm.trans hQi1_get
              · have hA' : A' = A := if_neg hA
                rw [hA'] at h4
                let r := i - (Pr.length + 1)
                refine ⟨i, by omega, by dsimp only [f]; rw [if_neg hA]; split_ifs <;> omega, ?_, ?_⟩
                · have he : P[i]'(by omega) = Q[i]'(by omega) := by
                    apply hget_eq P i (by omega) _
                    have h1' := phiPath_get?_A Pr A B C S (show r < A.length by omega)
                    rw [show Pr.length + 1 + r = i by omega] at h1'
                    have h2' := thetaPath_get?_A Pr A' B' C S (show r < A'.length by rw [hA']; omega)
                    rw [show Pr.length + 1 + r = i by omega] at h2'
                    exact (h1' : P[i]? = A[r]?).trans (((h2' : Q[i]? = A'[r]?).trans (by rw [hA'])).symm.trans hQi_get)
                  rwa [he]
                · apply hget_eq P (i + 1) (by omega) .U
                  have h1' := phiPath_get?_A Pr A B C S (show r + 1 < A.length by omega)
                  rw [show Pr.length + 1 + (r + 1) = i + 1 by omega] at h1'
                  have h2' := thetaPath_get?_A Pr A' B' C S (show r + 1 < A'.length by rw [hA']; omega)
                  rw [show Pr.length + 1 + (r + 1) = i + 1 by omega] at h2'
                  exact (h1' : P[i + 1]? = A[r + 1]?).trans (((h2' : Q[i + 1]? = A'[r + 1]?).trans (by rw [hA'])).symm.trans hQi1_get)
            · by_cases h5 : i + 1 = Pr.length + 1 + A'.length
              · exfalso
                have hA'ne : A' ≠ [] := by by_cases hA : A = [] <;> simp [A', hA, hBne]
                have hA'lt : A'.length - 1 < A'.length := Nat.sub_lt (List.length_pos_of_ne_nil hA'ne) Nat.zero_lt_one
                have hA'last : A'[A'.length - 1]'hA'lt = .D := by
                  by_cases hA : A = []
                  · simp only [A', if_pos hA]; exact hB_last
                  · simp only [A', if_neg hA]; exact balanced_last_eq_D hBalA hA
                have hQiD : Q[i]'(by omega) = .D := by
                  apply hget_eq Q i (by omega) .D
                  rw [show i = Pr.length + 1 + (A'.length - 1) by have := List.length_pos_of_ne_nil hA'ne; omega,
                      thetaPath_get?_A _ _ _ _ _ hA'lt, hget?_of A' (A'.length - 1) hA'lt, hA'last]
                rcases hUW with h | h <;> rw [hQiD] at h <;> cases h
              · by_cases h6 : i = Pr.length + 1 + A'.length
                · have hA : A ≠ [] := by
                    intro h0
                    have hD : Q[i + 1]? = some .D := by
                      have h := thetaPath_get?_D2 Pr A' B' C S
                      rwa [show Pr.length + A'.length + B'.length + 2 = i + 1 by simp [A', B', h0] at h6 ⊢; omega] at h
                    rw [hQi1_get] at hD; cases hD
                  have hA' : A' = A := if_neg hA
                  have hB' : B' = B := if_neg hA
                  have hB0 : B[0]'(List.length_pos_of_ne_nil hBne) = .U := by
                    have h := thetaPath_get?_B Pr A' B' C S (show 0 < B'.length by rw [hB']; exact List.length_pos_of_ne_nil hBne)
                    simp only [add_zero] at h
                    rw [show Pr.length + 1 + A'.length + 1 = i + 1 by omega] at h
                    have h' : Q[i + 1]? = B[0]? := (h : Q[i + 1]? = B'[0]?).trans (by rw [hB'])
                    rw [hQi1_get] at h'
                    exact hget_eq B 0 (List.length_pos_of_ne_nil hBne) .U h'.symm
                  refine ⟨Pr.length + 1 + A.length + 2, by omega, by dsimp only [f]; rw [if_neg hA]; rw [hA'] at h6; split_ifs <;> omega, Or.inr ?_, ?_⟩
                  · exact hget_eq P _ (by omega) .W (phiPath_get?_W1 _ _ _ _ _)
                  · exact hget_eq P _ (by omega) .U (by
                      have := phiPath_get?_B Pr A B C S (List.length_pos_of_ne_nil hBne)
                      simp only [add_zero] at this
                      rw [show Pr.length + 1 + A.length + 2 + 1 = Pr.length + 1 + A.length + 3 by omega,
                          this, hget?_of B 0 (List.length_pos_of_ne_nil hBne), hB0])
                · by_cases h7 : i + 1 < Pr.length + 1 + A'.length + 1 + B'.length
                  · have hA : A ≠ [] := by intro h0; simp [B', h0] at h7; omega
                    have hA' : A' = A := if_neg hA
                    have hB' : B' = B := if_neg hA
                    rw [hA'] at h4 h5 h6
                    rw [hA', hB'] at h7
                    let r := i - (Pr.length + 1 + A.length + 1)
                    have hr1 : r < B.length := by omega
                    have hr2 : r + 1 < B.length := by omega
                    refine ⟨i + 2, by omega, by dsimp only [f]; rw [if_neg hA]; split_ifs <;> omega, ?_, ?_⟩
                    · have he : P[i + 2]'(by omega) = Q[i]'(by omega) := by
                        apply hget_eq P _ (by omega) _
                        have h1' := phiPath_get?_B Pr A B C S hr1
                        have h2' := thetaPath_get?_B Pr A' B' C S (show r < B'.length by rw [hB']; exact hr1)
                        rw [show Pr.length + 1 + A.length + 3 + r = i + 2 by omega] at h1'
                        rw [show Pr.length + 1 + A'.length + 1 + r = i by rw [hA']; omega] at h2'
                        exact (h1' : P[i + 2]? = B[r]?).trans (((h2' : Q[i]? = B'[r]?).trans (by rw [hB'])).symm.trans hQi_get)
                      rwa [he]
                    · apply hget_eq P _ (by omega) .U
                      have h1' := phiPath_get?_B Pr A B C S hr2
                      have h2' := thetaPath_get?_B Pr A' B' C S (show r + 1 < B'.length by rw [hB']; exact hr2)
                      rw [show Pr.length + 1 + A.length + 3 + (r + 1) = i + 2 + 1 by omega] at h1'
                      rw [show Pr.length + 1 + A'.length + 1 + (r + 1) = i + 1 by rw [hA']; omega] at h2'
                      exact (h1' : P[i + 2 + 1]? = B[r + 1]?).trans (((h2' : Q[i + 1]? = B'[r + 1]?).trans (by rw [hB'])).symm.trans hQi1_get)
                  · by_cases h8 : i + 1 = Pr.length + A'.length + B'.length + 2
                    · exfalso
                      have hD := thetaPath_get?_D2 Pr A' B' C S
                      rw [← h8, hQi1_get] at hD; cases hD
                    · by_cases h9 : i = Pr.length + A'.length + B'.length + 2
                      · exfalso
                        have hD : Q[i]'(by omega) = .D := hget_eq Q i (by omega) .D (by rw [h9, thetaPath_get?_D2])
                        rcases hUW with h | h <;> rw [hD] at h <;> cases h
                      · let t := i - (Pr.length + A'.length + B'.length + 3)
                        refine ⟨i + 2, by omega, by dsimp [f]; split_ifs <;> omega, ?_, ?_⟩
                        · have he : P[i + 2]'(by omega) = Q[i]'(by omega) := by
                            apply hget_eq P _ (by omega) _
                            rw [show i + 2 = Pr.length + A.length + B.length + 5 + t by omega, phiPath_get?_tail,
                                ← thetaPath_get?_tail Pr A' B' C S t,
                                show Pr.length + A'.length + B'.length + 3 + t = i by omega]; exact hQi_get
                          rwa [he]
                        · apply hget_eq P _ (by omega) .U
                          rw [show i + 2 + 1 = Pr.length + A.length + B.length + 5 + (t + 1) by omega, phiPath_get?_tail,
                              ← thetaPath_get?_tail Pr A' B' C S (t + 1),
                              show Pr.length + A'.length + B'.length + 3 + (t + 1) = i + 1 by omega]; exact hQi1_get
    obtain ⟨i', hi', hfeq, hUW', hU'⟩ := hpairP
    rw [← hfeq]
    exact hP.2.2.2 i' hi' hUW' hU' (f j) (by rw [hfeq]; exact hf_mono (i + 1) j hij) (hf_le j hjQ)

private lemma phi_theta_g_map {Pr A B C S : List PathStep} :
    let A' := if A = [] then B else A
    let B' := if A = [] then [] else B
    let P := phiPath Pr A B C S
    let Q := thetaPath Pr A' B' C S
    ∃ g : ℕ → ℕ,
      (∀ j ≤ P.length, g j ≤ Q.length) ∧
      (∀ j₁ j₂, j₁ ≤ j₂ → g j₁ ≤ g j₂) ∧
      (∀ j ≤ P.length, deltaPos Q (g j) ≤ deltaPos P j) ∧
      (∀ j, g j =
        if A = [] then
          if j ≤ Pr.length then j
          else if j ≤ Pr.length + 3 then Pr.length + 1
          else if j ≤ Pr.length + 4 + B.length then j - 3
          else j - 2
        else
          if j ≤ Pr.length + 1 + A.length then j
          else if j ≤ Pr.length + 1 + A.length + 2 then Pr.length + 1 + A.length
          else j - 2) := by
  let A' := if A = [] then B else A
  let B' := if A = [] then [] else B
  have hQ_eq : (if A = [] then thetaPath Pr B [] C S else thetaPath Pr A B C S) = thetaPath Pr A' B' C S := by
    by_cases hA : A = [] <;> simp [A', B', hA]
  set P := phiPath Pr A B C S
  set Q := thetaPath Pr A' B' C S
  have hlenP : P.length = Pr.length + A.length + B.length + C.length + S.length + 6 := phiPath_len Pr A B C S
  have hlenQ : Q.length = Pr.length + A'.length + B'.length + C.length + S.length + 4 := thetaPath_len Pr A' B' C S
  have hab_len : A'.length + B'.length = A.length + B.length := by
    by_cases hA : A = [] <;> simp [A', B', hA]
  have hab_pos : (pathPos A' A'.length).1 + (pathPos B' B'.length).1 = (pathPos A A.length).1 + (pathPos B B.length).1 ∧
      (pathPos A' A'.length).2 + (pathPos B' B'.length).2 = (pathPos A A.length).2 + (pathPos B B.length).2 := by
    by_cases hA : A = []
    · subst hA; simp [A', B', pathPos]
    · simp [A', B', hA]
  have htail_pos : ∀ t, pathPos Q (Pr.length + A.length + B.length + 3 + t) =
      pathPos P (Pr.length + A.length + B.length + 5 + t) := fun t => by
    have h1 := thetaPath_pos_tail Pr A' B' C S t
    have h2 := phiPath_pos_tail Pr A B C S t
    rw [show Pr.length + A'.length + B'.length + 3 + t = Pr.length + A.length + B.length + 3 + t by omega] at h1
    rw [h1, h2]; ext <;> dsimp <;> linarith [hab_pos.1, hab_pos.2]
  have hend_eq : pathPos Q Q.length = pathPos P P.length := by
    have := htail_pos (C.length + 1 + S.length)
    rwa [show Pr.length + A.length + B.length + 3 + (C.length + 1 + S.length) = Q.length by omega,
         show Pr.length + A.length + B.length + 5 + (C.length + 1 + S.length) = P.length by omega] at this
  -- Monotone map `g : ℕ → ℕ` from `P`-vertices to `Q`-vertices with `deltaPos Q (g j) ≤ deltaPos P j`!
  let g : ℕ → ℕ := fun j =>
    if A = [] then
      if j ≤ Pr.length then j
      else if j ≤ Pr.length + 3 then Pr.length + 1
      else if j ≤ Pr.length + 4 + B.length then j - 3
      else j - 2
    else
      if j ≤ Pr.length + 1 + A.length then j
      else if j ≤ Pr.length + 1 + A.length + 2 then Pr.length + 1 + A.length
      else j - 2
  have hg_le : ∀ j ≤ P.length, g j ≤ Q.length := fun j hj => by
    dsimp only [g]; split_ifs <;> omega
  have hg_mono : ∀ j₁ j₂, j₁ ≤ j₂ → g j₁ ≤ g j₂ := fun j₁ j₂ h => by
    dsimp only [g]; split_ifs <;> omega
  have hg_delta : ∀ j ≤ P.length, deltaPos Q (g j) ≤ deltaPos P j := fun j hj => by
    by_cases hA : A = []
    · subst hA
      have hA' : A' = B := if_pos rfl
      have hB' : B' = [] := if_pos rfl
      by_cases h1 : j ≤ Pr.length
      · have hg1 : g j = j := by simp [g, h1]
        rw [hg1]; simp [deltaPos, Q, P, thetaPath_pos_Pr _ _ _ _ _ h1, phiPath_pos_Pr _ _ _ _ _ h1]
      · by_cases h2 : j ≤ Pr.length + 3
        · have hg2 : g j = Pr.length + 1 := by simp [g, h1, h2]
          rw [hg2]
          have hq := thetaPath_pos_A Pr A' B' C S (Nat.zero_le _)
          simp only [add_zero, pathPos_zero] at hq
          have hcases : j = Pr.length + 1 ∨ j = Pr.length + 2 ∨ j = Pr.length + 3 := by omega
          rcases hcases with rfl | rfl | rfl
          · have hp := phiPath_pos_A Pr [] B C S (Nat.zero_le _)
            simp only [add_zero, pathPos_zero] at hp
            rw [deltaPos, deltaPos, hq, hp]
          · have hp := phiPath_pos_mid1 Pr [] B C S
            simp only [List.length_nil, add_zero, pathPos_zero] at hp
            rw [show Pr.length + 2 = Pr.length + 1 + 1 by omega, deltaPos, deltaPos, hq, hp]; dsimp; omega
          · have hp := phiPath_pos_mid2 Pr [] B C S
            simp only [List.length_nil, add_zero, pathPos_zero] at hp
            rw [show Pr.length + 3 = Pr.length + 1 + 2 by omega, deltaPos, deltaPos, hq, hp]; dsimp; omega
        · by_cases h3 : j ≤ Pr.length + 4 + B.length
          · have hg3 : g j = j - 3 := by simp [g, h1, h2, h3]
            rw [hg3]
            let r := j - (Pr.length + 4)
            have hr : r ≤ B.length := by omega
            have hq := thetaPath_pos_A Pr A' B' C S (show r ≤ A'.length by simp [hA']; exact hr)
            have hp := phiPath_pos_B Pr [] B C S hr
            simp only [hA', List.length_nil, pathPos_zero] at hq hp
            rw [show j - 3 = Pr.length + 1 + r by omega,
                show j = Pr.length + 1 + 0 + 3 + r by omega, deltaPos, deltaPos]
            simp only [Q, P, hA']; rw [hq, hp]; simp; omega
          · have hg4 : g j = j - 2 := by simp [g, h1, h2, h3]
            rw [hg4]
            have ht := htail_pos (j - (Pr.length + 5 + B.length))
            simp only [List.length_nil] at ht
            rw [show Pr.length + 0 + B.length + 3 + (j - (Pr.length + 5 + B.length)) = j - 2 by omega,
                show Pr.length + 0 + B.length + 5 + (j - (Pr.length + 5 + B.length)) = j by omega] at ht
            simp [deltaPos, ht]
    · have hA' : A' = A := if_neg hA
      have hB' : B' = B := if_neg hA
      by_cases h1 : j ≤ Pr.length
      · have hg1 : g j = j := by simp [g, hA, show j ≤ Pr.length + 1 + A.length by omega]
        rw [hg1]; simp [deltaPos, Q, P, thetaPath_pos_Pr _ _ _ _ _ h1, phiPath_pos_Pr _ _ _ _ _ h1]
      · by_cases h2 : j ≤ Pr.length + 1 + A.length
        · have hg2 : g j = j := by simp [g, hA, h2]
          rw [hg2]
          let r := j - (Pr.length + 1)
          have hr : r ≤ A.length := by omega
          have hq := thetaPath_pos_A Pr A' B' C S (show r ≤ A'.length by simp [hA']; exact hr)
          have hp := phiPath_pos_A Pr A B C S hr
          simp only [hA'] at hq
          rw [show j = Pr.length + 1 + r by omega]; simp [deltaPos, Q, P, hA', hq, hp]
        · by_cases h3 : j ≤ Pr.length + 1 + A.length + 2
          · have hg3 : g j = Pr.length + 1 + A.length := by simp [g, hA, h2, h3]
            rw [hg3]
            have hq := thetaPath_pos_A Pr A' B' C S (show A.length ≤ A'.length by simp [hA'])
            simp only [hA'] at hq
            have hcases : j = Pr.length + 1 + A.length + 1 ∨ j = Pr.length + 1 + A.length + 2 := by omega
            rcases hcases with rfl | rfl
            · have hp := phiPath_pos_mid1 Pr A B C S
              rw [deltaPos, deltaPos]; simp only [Q, P, hA']; rw [hq, hp]; dsimp; omega
            · have hp := phiPath_pos_mid2 Pr A B C S
              rw [deltaPos, deltaPos]; simp only [Q, P, hA']; rw [hq, hp]; dsimp; omega
          · by_cases h4 : j ≤ Pr.length + 1 + A.length + 3 + B.length
            · have hg4 : g j = j - 2 := by simp [g, hA, h2, h3]
              rw [hg4]
              let r := j - (Pr.length + 1 + A.length + 3)
              have hr : r ≤ B.length := by omega
              have hq := thetaPath_pos_B Pr A' B' C S (show r ≤ B'.length by simp [hB']; exact hr)
              have hp := phiPath_pos_B Pr A B C S hr
              simp only [hA', hB'] at hq
              rw [show j - 2 = Pr.length + 1 + A.length + 1 + r by omega,
                  show j = Pr.length + 1 + A.length + 3 + r by omega]
              simp [deltaPos, Q, P, hA', hB', hq, hp]
            · have hg5 : g j = j - 2 := by simp [g, hA, h2, h3]
              rw [hg5]
              have ht := htail_pos (j - (Pr.length + A.length + B.length + 5))
              rw [show Pr.length + A.length + B.length + 3 + (j - (Pr.length + A.length + B.length + 5)) = j - 2 by omega,
                  show Pr.length + A.length + B.length + 5 + (j - (Pr.length + A.length + B.length + 5)) = j by omega] at ht
              simp [deltaPos, ht]
  exact ⟨g, hg_le, hg_mono, hg_delta, fun _ => rfl⟩

private lemma isSteady_theta_to_phi_S1S2 {n : ℕ} {Pr A B C S : List PathStep} {k : ℕ}
    (_hPr_y : (pathPos Pr Pr.length).2 = (k : ℤ))
    (hBalA : Balanced A) (_hBalB : Balanced B) (hBne : B ≠ []) (_hBalC : Balanced C) :
    IsSteadyPath n (if A = [] then thetaPath Pr B [] C S else thetaPath Pr A B C S) →
    ∀ (i : ℕ) (hi : i + 1 < (phiPath Pr A B C S).length),
      ((phiPath Pr A B C S)[i]'(by omega) = .U ∨ (phiPath Pr A B C S)[i]'(by omega) = .W) →
      (phiPath Pr A B C S)[i + 1]'hi = .U →
      ∀ j, i + 1 ≤ j → j ≤ (phiPath Pr A B C S).length →
        (pathPos (phiPath Pr A B C S) (i + 1)).1 - (pathPos (phiPath Pr A B C S) (i + 1)).2 ≤
          (pathPos (phiPath Pr A B C S) j).1 - (pathPos (phiPath Pr A B C S) j).2 := by
  let A' := if A = [] then B else A
  let B' := if A = [] then [] else B
  let P := phiPath Pr A B C S
  let Q := thetaPath Pr A' B' C S
  have hQ_eq : (if A = [] then thetaPath Pr B [] C S else thetaPath Pr A B C S) = Q := by
    by_cases hA : A = [] <;> simp [A', B', Q, hA]
  rw [hQ_eq]
  have hlenP : P.length = Pr.length + A.length + B.length + C.length + S.length + 6 := phiPath_len Pr A B C S
  have hlenQ : Q.length = Pr.length + A'.length + B'.length + C.length + S.length + 4 := thetaPath_len Pr A' B' C S
  have hab_len : A'.length + B'.length = A.length + B.length := by
    by_cases hA : A = [] <;> simp [A', B', hA]
  have hab_pos : (pathPos A' A'.length).1 + (pathPos B' B'.length).1 = (pathPos A A.length).1 + (pathPos B B.length).1 ∧
      (pathPos A' A'.length).2 + (pathPos B' B'.length).2 = (pathPos A A.length).2 + (pathPos B B.length).2 := by
    by_cases hA : A = [] <;> simp [A', B', hA, pathPos_zero]
  have htail_pos : ∀ t : ℕ, pathPos Q (Pr.length + A.length + B.length + 3 + t) =
      pathPos P (Pr.length + A.length + B.length + 5 + t) := by
    intro t
    have h1 := thetaPath_pos_tail Pr A' B' C S t
    have h2 := phiPath_pos_tail Pr A B C S t
    rw [show Pr.length + A'.length + B'.length + 3 + t = Pr.length + A.length + B.length + 3 + t by omega] at h1
    change pathPos Q _ = pathPos P _; rw [h1, h2]
    exact Prod.ext (by omega) (by omega)
  obtain ⟨g, hg_le, hg_mono, hg_delta, hg_def⟩ := @phi_theta_g_map Pr A B C S
  have hget_eq : ∀ (L : List PathStep) (i : ℕ) (hi : i < L.length) (s : PathStep), L[i]? = some s → L[i]'hi = s :=
    fun L i hi s h => Option.some.inj (by rwa [← List.getElem?_eq_getElem hi])
  have hget?_of : ∀ (L : List PathStep) (i : ℕ) (hi : i < L.length), L[i]? = some (L[i]'hi) :=
    fun L i hi => List.getElem?_eq_getElem hi
  intro hQ i hi hUW hU j hij hjP
  change i + 1 < P.length at hi
  change j ≤ P.length at hjP
  change deltaPos P (i + 1) ≤ deltaPos P j
  have hpairQ : ∃ i' : ℕ, ∃ hi' : i' + 1 < Q.length, i' + 1 = g (i + 1) ∧
      deltaPos P (i + 1) = deltaPos Q (g (i + 1)) ∧
      (Q[i']'(by omega) = .U ∨ Q[i']'(by omega) = .W) ∧ Q[i' + 1]'hi' = .U := by
    have hPi_get : P[i]? = some (P[i]'(by omega)) := hget?_of P i (by omega)
    have hPi1_get : P[i + 1]? = some .U := by rw [hget?_of P (i + 1) hi, hU]
    by_cases h1 : i + 1 < Pr.length
    · refine ⟨i, by omega, by rw [hg_def]; split_ifs <;> omega,
        by have hg1 : g (i + 1) = i + 1 := by rw [hg_def]; split_ifs <;> omega
           rw [hg1]; unfold deltaPos; dsimp only [P, Q]
           rw [phiPath_pos_Pr _ _ _ _ _ (by omega), thetaPath_pos_Pr _ _ _ _ _ (by omega)], ?_, ?_⟩
      · have he : Q[i]'(by omega) = P[i]'(by omega) :=
          hget_eq Q i (by omega) _ ((thetaPath_get?_Pr _ _ _ _ _ (by omega)).trans ((phiPath_get?_Pr _ _ _ _ _ (by omega)).symm.trans hPi_get))
        rwa [he]
      · exact hget_eq Q (i + 1) (by omega) .U ((thetaPath_get?_Pr _ _ _ _ _ h1).trans ((phiPath_get?_Pr _ _ _ _ _ h1).symm.trans hPi1_get))
    · by_cases h2 : i + 1 = Pr.length
      · refine ⟨i, by omega, by rw [hg_def]; split_ifs <;> omega,
          by have hg1 : g (i + 1) = i + 1 := by rw [hg_def]; split_ifs <;> omega
             rw [hg1]; unfold deltaPos; dsimp only [P, Q]
             rw [phiPath_pos_Pr _ _ _ _ _ (by omega), thetaPath_pos_Pr _ _ _ _ _ (by omega)], ?_, ?_⟩
        · have he : Q[i]'(by omega) = P[i]'(by omega) :=
            hget_eq Q i (by omega) _ ((thetaPath_get?_Pr _ _ _ _ _ (by omega)).trans ((phiPath_get?_Pr _ _ _ _ _ (by omega)).symm.trans hPi_get))
          rwa [he]
        · exact hget_eq Q (i + 1) (by omega) .U (by rw [h2, thetaPath_get?_U0])
      · by_cases h3 : i = Pr.length
        · have hA : A ≠ [] := by
            intro h0
            have hD : P[i + 1]? = some .D := by
              have h := phiPath_get?_D1 Pr A B C S
              rwa [show Pr.length + 1 + A.length = i + 1 by rw [h0, List.length_nil]; omega] at h
            rw [hPi1_get] at hD; cases hD
          have hA0 : A[0]'(List.length_pos_of_ne_nil hA) = .U := by
            have h := phiPath_get?_A Pr A B C S (List.length_pos_of_ne_nil hA)
            simp only [add_zero] at h; rw [← h3, hPi1_get] at h
            exact hget_eq A 0 (List.length_pos_of_ne_nil hA) .U h.symm
          have hA' : A' = A := if_neg hA
          refine ⟨Pr.length, by omega, by rw [hg_def]; rw [if_neg hA]; split_ifs <;> omega,
            by have hg1 : g (i + 1) = Pr.length + 1 := by rw [hg_def]; rw [if_neg hA]; split_ifs <;> omega
               rw [hg1, h3]
               have hp := phiPath_pos_A Pr A B C S (Nat.zero_le _)
               have hq := thetaPath_pos_A Pr A' B' C S (Nat.zero_le _)
               simp only [add_zero] at hp hq; unfold deltaPos; dsimp only [P, Q]; rw [hp, hq, hA'], Or.inl ?_, ?_⟩
          · exact hget_eq Q Pr.length (by omega) .U (thetaPath_get?_U0 _ _ _ _ _)
          · exact hget_eq Q (Pr.length + 1) (by omega) .U (by
              have h := thetaPath_get?_A Pr A' B' C S (show 0 < A'.length by rw [hA']; exact List.length_pos_of_ne_nil hA)
              simp only [add_zero] at h
              exact ((h : Q[Pr.length + 1]? = A'[0]?).trans (by rw [hA'])).trans (by rw [hget?_of A 0 (List.length_pos_of_ne_nil hA), hA0]))
        · by_cases h4 : i + 1 < Pr.length + 1 + A.length
          · have hA : A ≠ [] := by intro h0; rw [h0] at h4; simp at h4; omega
            have hA' : A' = A := if_neg hA
            let r := i - (Pr.length + 1)
            refine ⟨i, by omega, by rw [hg_def]; rw [if_neg hA]; split_ifs <;> omega,
              by have hg1 : g (i + 1) = i + 1 := by rw [hg_def]; rw [if_neg hA]; split_ifs <;> omega
                 rw [hg1, show i + 1 = Pr.length + 1 + (r + 1) by omega]
                 have hp := phiPath_pos_A Pr A B C S (show r + 1 ≤ A.length by omega)
                 have hq := thetaPath_pos_A Pr A' B' C S (show r + 1 ≤ A'.length by rw [hA']; omega)
                 simp only [hA'] at hq; unfold deltaPos; dsimp only [P, Q]; rw [hA', hp, hq], ?_, ?_⟩
            · have he : Q[i]'(by omega) = P[i]'(by omega) := by
                apply hget_eq Q i (by omega) _
                have h1' := thetaPath_get?_A Pr A' B' C S (show r < A'.length by rw [hA']; omega)
                have h2' := phiPath_get?_A Pr A B C S (show r < A.length by omega)
                rw [show Pr.length + 1 + r = i by omega] at h1' h2'
                exact ((h1' : Q[i]? = A'[r]?).trans (by rw [hA'])).trans ((h2' : P[i]? = A[r]?).symm.trans hPi_get)
              rwa [he]
            · apply hget_eq Q (i + 1) (by omega) .U
              have h1' := thetaPath_get?_A Pr A' B' C S (show r + 1 < A'.length by rw [hA']; omega)
              have h2' := phiPath_get?_A Pr A B C S (show r + 1 < A.length by omega)
              rw [show Pr.length + 1 + (r + 1) = i + 1 by omega] at h1' h2'
              exact ((h1' : Q[i + 1]? = A'[r + 1]?).trans (by rw [hA'])).trans ((h2' : P[i + 1]? = A[r + 1]?).symm.trans hPi1_get)
          · by_cases h5 : i + 1 = Pr.length + 1 + A.length
            · exfalso; have hD := phiPath_get?_D1 Pr A B C S; rw [← h5, hPi1_get] at hD; cases hD
            · by_cases h6 : i = Pr.length + 1 + A.length
              · exfalso
                have hD : P[i]'(by omega) = .D := hget_eq P i (by omega) .D (by rw [h6, phiPath_get?_D1])
                rcases hUW with h | h <;> rw [hD] at h <;> cases h
              · by_cases h7 : i = Pr.length + 1 + A.length + 1
                · exfalso
                  have hW := phiPath_get?_W1 Pr A B C S
                  rw [show Pr.length + 1 + A.length + 2 = i + 1 by omega, hPi1_get] at hW; cases hW
                · by_cases h8 : i = Pr.length + 1 + A.length + 2
                  · -- `P[i] = .W`, `P[i+1] = B[0] = .U`!
                    have hB0 : B[0]'(List.length_pos_of_ne_nil hBne) = .U := by
                      have h := phiPath_get?_B Pr A B C S (List.length_pos_of_ne_nil hBne)
                      simp only [add_zero] at h
                      rw [show Pr.length + 1 + A.length + 3 = i + 1 by omega, hPi1_get] at h
                      exact hget_eq B 0 (List.length_pos_of_ne_nil hBne) .U h.symm
                    by_cases hA : A = []
                    · subst hA; simp only [List.length_nil] at h8 hlenP
                      have hA' : A' = B := if_pos rfl
                      have hg1 : g (i + 1) = Pr.length + 1 := by
                        rw [hg_def, if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos (by have := List.length_pos_of_ne_nil hBne; omega)]; omega
                      refine ⟨Pr.length, by rw [hA'] at hlenQ; have := List.length_pos_of_ne_nil hBne; omega,
                        hg1.symm,
                        by rw [hg1, h8]
                           have hp := phiPath_pos_B Pr [] B C S (Nat.zero_le _)
                           have hq := thetaPath_pos_A Pr A' B' C S (Nat.zero_le _)
                           simp only [List.length_nil, add_zero, pathPos_zero] at hp hq
                           rw [show Pr.length + 1 + 0 + 2 + 1 = Pr.length + 1 + 0 + 3 by omega,
                               deltaPos, deltaPos]; dsimp only [P, Q]; rw [hp, hq]; dsimp; omega, Or.inl ?_, ?_⟩
                      · exact hget_eq Q Pr.length (by omega) .U (thetaPath_get?_U0 _ _ _ _ _)
                      · exact hget_eq Q (Pr.length + 1) (by omega) .U (by
                          have h := thetaPath_get?_A Pr A' B' C S (show 0 < A'.length by rw [hA']; exact List.length_pos_of_ne_nil hBne)
                          simp only [add_zero] at h
                          exact ((h : Q[Pr.length + 1]? = A'[0]?).trans (by rw [hA'])).trans (by rw [hget?_of B 0 (List.length_pos_of_ne_nil hBne), hB0]))
                    · have hA' : A' = A := if_neg hA
                      have hB' : B' = B := if_neg hA
                      have hg1 : g (i + 1) = Pr.length + 1 + A.length + 1 := by
                        rw [hg_def, if_neg hA, if_neg (by omega), if_neg (by omega)]; omega
                      refine ⟨Pr.length + 1 + A.length, by rw [hA', hB'] at hlenQ; have := List.length_pos_of_ne_nil hBne; omega,
                        hg1.symm,
                        by rw [hg1, h8]
                           have hp := phiPath_pos_B Pr A B C S (Nat.zero_le _)
                           have hq := thetaPath_pos_B Pr A' B' C S (Nat.zero_le _)
                           simp only [add_zero, hA', hB'] at hp hq
                           rw [show Pr.length + 1 + A.length + 2 + 1 = Pr.length + 1 + A.length + 3 by omega,
                               deltaPos, deltaPos]; dsimp only [P, Q]; rw [hA', hB', hp, hq], Or.inl ?_, ?_⟩
                      · exact hget_eq Q (Pr.length + 1 + A.length) (by omega) .U (by
                          have h := thetaPath_get?_U1 Pr A' B' C S
                          rw [show Pr.length + 1 + A.length = Pr.length + 1 + A'.length by rw [hA']]; exact h)
                      · exact hget_eq Q (Pr.length + 1 + A.length + 1) (by omega) .U (by
                          have h := thetaPath_get?_B Pr A' B' C S (show 0 < B'.length by rw [hB']; exact List.length_pos_of_ne_nil hBne)
                          simp only [add_zero] at h; rw [show Pr.length + 1 + A'.length + 1 = Pr.length + 1 + A.length + 1 by rw [hA']] at h
                          exact ((h : Q[Pr.length + 1 + A.length + 1]? = B'[0]?).trans (by rw [hB'])).trans (by rw [hget?_of B 0 (List.length_pos_of_ne_nil hBne), hB0]))
                  · by_cases h9 : i + 1 < Pr.length + 1 + A.length + 3 + B.length
                    · by_cases hA : A = []
                      · subst hA; simp only [List.length_nil] at h8 h9 hlenP
                        let r := i - (Pr.length + 1 + 0 + 3)
                        have hA' : A' = B := if_pos rfl
                        have hr1 : r < B.length := by omega
                        have hr2 : r + 1 < B.length := by omega
                        have hg1 : g (i + 1) = Pr.length + 1 + (r + 1) := by
                          rw [hg_def, if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
                        refine ⟨Pr.length + 1 + r, by rw [hA'] at hlenQ; omega,
                          by rw [hg1]; omega,
                          by rw [hg1]
                             have hp := phiPath_pos_B Pr [] B C S (le_of_lt hr2)
                             have hq := thetaPath_pos_A Pr A' B' C S (show r + 1 ≤ A'.length by rw [hA']; omega)
                             simp only [List.length_nil, pathPos_zero, hA'] at hp hq
                             rw [show i + 1 = Pr.length + 1 + 0 + 3 + (r + 1) by omega, deltaPos, deltaPos]
                             dsimp only [P, Q]; rw [hA', hp, hq]; dsimp; omega, ?_, ?_⟩
                        · have he : Q[Pr.length + 1 + r]'(by rw [hA'] at hlenQ; omega) = P[i]'(by omega) := by
                            apply hget_eq Q _ (by rw [hA'] at hlenQ; omega) _
                            have h2' := thetaPath_get?_A Pr A' B' C S (show r < A'.length by rw [hA']; exact hr1)
                            have h1' := phiPath_get?_B Pr [] B C S hr1
                            simp only [List.length_nil] at h1'
                            rw [show Pr.length + 1 + 0 + 3 + r = i by omega] at h1'
                            exact ((h2' : Q[Pr.length + 1 + r]? = A'[r]?).trans (by rw [hA'])).trans ((h1' : P[i]? = B[r]?).symm.trans hPi_get)
                          rwa [he]
                        · apply hget_eq Q _ (by rw [hA'] at hlenQ; omega) .U
                          have h2' := thetaPath_get?_A Pr A' B' C S (show r + 1 < A'.length by rw [hA']; exact hr2)
                          rw [show Pr.length + 1 + (r + 1) = Pr.length + 1 + r + 1 by omega] at h2'
                          have h1' := phiPath_get?_B Pr [] B C S hr2
                          simp only [List.length_nil] at h1'
                          rw [show Pr.length + 1 + 0 + 3 + (r + 1) = i + 1 by omega] at h1'
                          exact ((h2' : Q[Pr.length + 1 + r + 1]? = A'[r + 1]?).trans (by rw [hA'])).trans ((h1' : P[i + 1]? = B[r + 1]?).symm.trans hPi1_get)
                      · let r := i - (Pr.length + 1 + A.length + 3)
                        have hA' : A' = A := if_neg hA
                        have hB' : B' = B := if_neg hA
                        have hg1 : g (i + 1) = i - 1 := by
                          rw [hg_def, if_neg hA, if_neg (by omega), if_neg (by omega)]; omega
                        refine ⟨i - 2, by omega, by rw [hg1]; omega,
                          by rw [hg1]
                             have hp := phiPath_pos_B Pr A B C S (show r + 1 ≤ B.length by omega)
                             have hq := thetaPath_pos_B Pr A' B' C S (show r + 1 ≤ B'.length by rw [hB']; omega)
                             simp only [hA', hB'] at hq
                             rw [show i + 1 = Pr.length + 1 + A.length + 3 + (r + 1) by omega,
                                 show i - 1 = Pr.length + 1 + A.length + 1 + (r + 1) by omega, deltaPos, deltaPos]
                             dsimp only [P, Q]; rw [hA', hB', hp, hq], ?_, ?_⟩
                        · have he : Q[i - 2]'(by omega) = P[i]'(by omega) := by
                            apply hget_eq Q _ (by omega) _
                            have h2' := thetaPath_get?_B Pr A' B' C S (show r < B'.length by rw [hB']; omega)
                            rw [show Pr.length + 1 + A'.length + 1 + r = i - 2 by rw [hA']; omega] at h2'
                            have h1' := phiPath_get?_B Pr A B C S (show r < B.length by omega)
                            rw [show Pr.length + 1 + A.length + 3 + r = i by omega] at h1'
                            exact ((h2' : Q[i - 2]? = B'[r]?).trans (by rw [hB'])).trans ((h1' : P[i]? = B[r]?).symm.trans hPi_get)
                          rwa [he]
                        · apply hget_eq Q _ (by omega) .U
                          have h2' := thetaPath_get?_B Pr A' B' C S (show r + 1 < B'.length by rw [hB']; omega)
                          rw [show Pr.length + 1 + A'.length + 1 + (r + 1) = i - 2 + 1 by rw [hA']; omega] at h2'
                          have h1' := phiPath_get?_B Pr A B C S (show r + 1 < B.length by omega)
                          rw [show Pr.length + 1 + A.length + 3 + (r + 1) = i + 1 by omega] at h1'
                          exact ((h2' : Q[i - 2 + 1]? = B'[r + 1]?).trans (by rw [hB'])).trans ((h1' : P[i + 1]? = B[r + 1]?).symm.trans hPi1_get)
                    · by_cases h10 : i + 1 = Pr.length + A.length + B.length + 4
                      · exfalso; have hD := phiPath_get?_D2 Pr A B C S; rw [← h10, hPi1_get] at hD; cases hD
                      · by_cases h11 : i = Pr.length + A.length + B.length + 4
                        · exfalso
                          have hD : P[i]'(by omega) = .D := hget_eq P i (by omega) .D (by rw [h11, phiPath_get?_D2])
                          rcases hUW with h | h <;> rw [hD] at h <;> cases h
                        · let t := i - (Pr.length + A.length + B.length + 5)
                          have hg1 : g (i + 1) = i - 1 := by
                            rw [hg_def]; by_cases hA : A = []
                            · rw [if_pos hA, if_neg (by omega), if_neg (by omega), if_neg (by rw [hA, List.length_nil] at h10 h11; omega)]; omega
                            · rw [if_neg hA, if_neg (by omega), if_neg (by omega)]; omega
                          refine ⟨i - 2, by omega, by rw [hg1]; omega,
                            by
                               rw [hg1]
                               have ht := htail_pos (t + 1)
                               rw [show Pr.length + A.length + B.length + 3 + (t + 1) = i - 1 by omega,
                                   show Pr.length + A.length + B.length + 5 + (t + 1) = i + 1 by omega] at ht
                               simp [deltaPos, ht], ?_, ?_⟩
                          · have he : Q[i - 2]'(by omega) = P[i]'(by omega) := by
                              apply hget_eq Q _ (by omega) _
                              rw [show i - 2 = Pr.length + A'.length + B'.length + 3 + t by omega, thetaPath_get?_tail,
                                  ← phiPath_get?_tail Pr A B C S t,
                                  show Pr.length + A.length + B.length + 5 + t = i by omega]; exact hPi_get
                            rwa [he]
                          · apply hget_eq Q _ (by omega) .U
                            rw [show i - 2 + 1 = Pr.length + A'.length + B'.length + 3 + (t + 1) by omega, thetaPath_get?_tail,
                                ← phiPath_get?_tail Pr A B C S (t + 1),
                                show Pr.length + A.length + B.length + 5 + (t + 1) = i + 1 by omega]; exact hPi1_get
  obtain ⟨i', hi', hgeq, hdeq, hUW', hU'⟩ := hpairQ
  calc deltaPos P (i + 1) = deltaPos Q (g (i + 1)) := hdeq
    _ = deltaPos Q (i' + 1) := by rw [hgeq]
    _ ≤ deltaPos Q (g j) := hQ.2.2.2 i' hi' hUW' hU' (g j) (by rw [hgeq]; exact hg_mono (i + 1) j hij) (hg_le j hjP)
    _ ≤ deltaPos P j := hg_delta j hjP

private lemma isSteady_theta_to_phi {n : ℕ} {Pr A B C S : List PathStep} {k : ℕ}
    (hPr_y : (pathPos Pr Pr.length).2 = (k : ℤ))
    (hBalA : Balanced A) (hBalB : Balanced B) (hBne : B ≠ []) (hBalC : Balanced C) :
    IsSteadyPath n (if A = [] then thetaPath Pr B [] C S else thetaPath Pr A B C S) →
      IsSteadyPath n (phiPath Pr A B C S) := by
  let A' := if A = [] then B else A
  let B' := if A = [] then [] else B
  have hQ_eq : (if A = [] then thetaPath Pr B [] C S else thetaPath Pr A B C S) = thetaPath Pr A' B' C S := by
    by_cases hA : A = [] <;> simp [A', B', hA]
  rw [hQ_eq]
  set P := phiPath Pr A B C S
  set Q := thetaPath Pr A' B' C S
  have hlenP : P.length = Pr.length + A.length + B.length + C.length + S.length + 6 := phiPath_len Pr A B C S
  have hlenQ : Q.length = Pr.length + A'.length + B'.length + C.length + S.length + 4 := thetaPath_len Pr A' B' C S
  have hab_len : A'.length + B'.length = A.length + B.length := by
    by_cases hA : A = [] <;> simp [A', B', hA]
  have hab_pos : (pathPos A' A'.length).1 + (pathPos B' B'.length).1 = (pathPos A A.length).1 + (pathPos B B.length).1 ∧
      (pathPos A' A'.length).2 + (pathPos B' B'.length).2 = (pathPos A A.length).2 + (pathPos B B.length).2 := by
    by_cases hA : A = []
    · subst hA; simp [A', B', pathPos]
    · simp [A', B', hA]
  have htail_pos : ∀ t, pathPos Q (Pr.length + A.length + B.length + 3 + t) =
      pathPos P (Pr.length + A.length + B.length + 5 + t) := fun t => by
    have h1 := thetaPath_pos_tail Pr A' B' C S t
    have h2 := phiPath_pos_tail Pr A B C S t
    rw [show Pr.length + A'.length + B'.length + 3 + t = Pr.length + A.length + B.length + 3 + t by omega] at h1
    rw [h1, h2]; ext <;> dsimp <;> linarith [hab_pos.1, hab_pos.2]
  have hend_eq : pathPos Q Q.length = pathPos P P.length := by
    have := htail_pos (C.length + 1 + S.length)
    rwa [show Pr.length + A.length + B.length + 3 + (C.length + 1 + S.length) = Q.length by omega,
         show Pr.length + A.length + B.length + 5 + (C.length + 1 + S.length) = P.length by omega] at this
  obtain ⟨g, hg_le, hg_mono, hg_delta, hg_def⟩ := @phi_theta_g_map Pr A B C S
  have hB_first : B[0]'(List.length_pos_of_ne_nil hBne) ≠ .D := balanced_first_ne_D hBalB hBne
  have hB_last : B[B.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hBne) Nat.zero_lt_one) = .D :=
    balanced_last_eq_D hBalB hBne
  have hget_eq : ∀ (L : List PathStep) (i : ℕ) (hi : i < L.length) (s : PathStep), L[i]? = some s → L[i]'hi = s :=
    fun L i hi s h => Option.some.inj (by rwa [← List.getElem?_eq_getElem hi])
  have hget?_of : ∀ (L : List PathStep) (i : ℕ) (hi : i < L.length), L[i]? = some (L[i]'hi) :=
    fun L i hi => List.getElem?_eq_getElem hi
  intro hQ
  refine ⟨hend_eq.symm.trans hQ.1, ?_, ?_, ?_⟩
  · -- Cone `0 ≤ y ≤ x` for `P`
    intro j hj
    have hd : 0 ≤ deltaPos P j := by
      have h1 := hg_delta j hj
      have h2 := hQ.2.1 (g j) (hg_le j hj)
      dsimp only [P, Q, A', B'] at h2 ⊢; unfold deltaPos at h1 ⊢; omega
    have hy : 0 ≤ (pathPos P j).2 := by
      by_cases h1 : j ≤ Pr.length
      · rw [phiPath_pos_Pr _ _ _ _ _ h1, ← thetaPath_pos_Pr Pr A' B' C S h1]
        exact (hQ.2.1 j (by omega)).1
      · by_cases h2 : j ≤ Pr.length + 1 + A.length
        · let r := j - (Pr.length + 1)
          have hr : r ≤ A.length := by omega
          rw [show j = Pr.length + 1 + r by omega, phiPath_pos_A _ _ _ _ _ hr, hPr_y]
          have := hBalA.2 r hr; omega
        · by_cases h3 : j = Pr.length + 1 + A.length + 1
          · rw [h3, phiPath_pos_mid1, hPr_y, hBalA.1]; omega
          · by_cases h4 : j = Pr.length + 1 + A.length + 2
            · rw [h4, phiPath_pos_mid2, hPr_y, hBalA.1]; omega
            · by_cases h5 : j ≤ Pr.length + 1 + A.length + 3 + B.length
              · let r := j - (Pr.length + 1 + A.length + 3)
                have hr : r ≤ B.length := by omega
                rw [show j = Pr.length + 1 + A.length + 3 + r by omega, phiPath_pos_B _ _ _ _ _ hr, hPr_y, hBalA.1]
                have := hBalB.2 r hr; omega
              · have ht := htail_pos (j - (Pr.length + A.length + B.length + 5))
                rw [show Pr.length + A.length + B.length + 5 + (j - (Pr.length + A.length + B.length + 5)) = j by omega] at ht
                rw [← ht]; exact (hQ.2.1 _ (by omega)).1
    unfold deltaPos at hd; omega
  · -- No `WD` or `DW` in `P`
    intro i hi
    have hpair_from_Q : ∀ i', i' + 1 < Q.length → P[i]? = Q[i']? → P[i + 1]? = Q[i' + 1]? →
        ¬ (P[i]'(by omega) = .W ∧ P[i + 1]'hi = .D) ∧ ¬ (P[i]'(by omega) = .D ∧ P[i + 1]'hi = .W) := by
      intro i' hi' h0 h1
      have he0 : P[i]'(by omega) = Q[i']'(by omega) := hget_eq P i (by omega) _ (h0.trans (hget?_of Q i' (by omega)))
      have he1 : P[i + 1]'hi = Q[i' + 1]'hi' := hget_eq P (i + 1) hi _ (h1.trans (hget?_of Q (i' + 1) hi'))
      rw [he0, he1]; exact hQ.2.2.1 i' hi'
    by_cases h1 : i + 1 < Pr.length
    · exact hpair_from_Q i (by omega)
        ((phiPath_get?_Pr _ _ _ _ _ (by omega)).trans (thetaPath_get?_Pr _ _ _ _ _ (by omega)).symm)
        ((phiPath_get?_Pr _ _ _ _ _ h1).trans (thetaPath_get?_Pr _ _ _ _ _ h1).symm)
    · by_cases h2 : i + 1 = Pr.length
      · exact hpair_from_Q i (by omega)
          ((phiPath_get?_Pr _ _ _ _ _ (by omega)).trans (thetaPath_get?_Pr _ _ _ _ _ (by omega)).symm)
          (by rw [h2, phiPath_get?_U0, thetaPath_get?_U0])
      · by_cases h3 : i = Pr.length
        · have hPi : P[i]'(by omega) = .U := hget_eq P i (by omega) .U (by rw [h3, phiPath_get?_U0])
          rw [hPi]; simp
        · by_cases h4 : i + 1 < Pr.length + 1 + A.length
          · have hA : A ≠ [] := by intro h0; rw [h0] at h4; simp at h4; omega
            let r := i - (Pr.length + 1)
            have hA' : A' = A := if_neg hA
            exact hpair_from_Q i (by omega)
              (by have h1' := phiPath_get?_A Pr A B C S (show r < A.length by omega)
                  have h2' := thetaPath_get?_A Pr A' B' C S (show r < A'.length by rw [hA']; omega)
                  rw [show Pr.length + 1 + r = i by omega] at h1' h2'
                  exact (h1' : P[i]? = A[r]?).trans (((h2' : Q[i]? = A'[r]?).trans (by rw [hA'])).symm))
              (by have h1' := phiPath_get?_A Pr A B C S (show r + 1 < A.length by omega)
                  have h2' := thetaPath_get?_A Pr A' B' C S (show r + 1 < A'.length by rw [hA']; omega)
                  rw [show Pr.length + 1 + (r + 1) = i + 1 by omega] at h1' h2'
                  exact (h1' : P[i + 1]? = A[r + 1]?).trans (((h2' : Q[i + 1]? = A'[r + 1]?).trans (by rw [hA'])).symm))
          · by_cases h5 : i + 1 = Pr.length + 1 + A.length
            · have hA : A ≠ [] := by intro h0; rw [h0] at h5; simp at h5; omega
              have hAlast : A[A.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hA) Nat.zero_lt_one) = .D :=
                balanced_last_eq_D hBalA hA
              have hPi : P[i]'(by omega) = .D := by
                apply hget_eq P i (by omega) .D
                have hAlt : A.length - 1 < A.length := Nat.sub_lt (List.length_pos_of_ne_nil hA) Nat.zero_lt_one
                rw [show i = Pr.length + 1 + (A.length - 1) by have := List.length_pos_of_ne_nil hA; omega,
                    phiPath_get?_A _ _ _ _ _ hAlt, hget?_of A (A.length - 1) hAlt, hAlast]
              have hP1 : P[i + 1]'hi = .D := hget_eq P (i + 1) hi .D (by rw [h5, phiPath_get?_D1])
              rw [hPi, hP1]; simp
            · by_cases h6 : i = Pr.length + 1 + A.length
              · have hP1 : P[i + 1]'hi = .U := hget_eq P (i + 1) hi .U (by rw [h6, phiPath_get?_U1])
                rw [hP1]; simp
              · by_cases h7 : i = Pr.length + 1 + A.length + 1
                · have hPi : P[i]'(by omega) = .U := hget_eq P i (by omega) .U (by rw [h7, phiPath_get?_U1])
                  rw [hPi]; simp
                · by_cases h8 : i = Pr.length + 1 + A.length + 2
                  · have hPi : P[i]'(by omega) = .W := hget_eq P i (by omega) .W (by rw [h8, phiPath_get?_W1])
                    have hP1 : P[i + 1]'hi ≠ .D := by
                      intro hD
                      have hget := phiPath_get?_B Pr A B C S (List.length_pos_of_ne_nil hBne)
                      simp only [add_zero] at hget
                      rw [show Pr.length + 1 + A.length + 3 = i + 1 by omega, hget?_of P (i + 1) hi, hD, hget?_of B 0 (List.length_pos_of_ne_nil hBne)] at hget
                      exact hB_first (Option.some.inj hget.symm)
                    rw [hPi]; exact ⟨fun h => hP1 h.2, by simp⟩
                  · by_cases h9 : i + 1 < Pr.length + 1 + A.length + 3 + B.length
                    · by_cases hA : A = []
                      · subst hA; simp only [List.length_nil] at h8 h9 hlenP
                        let r := i - (Pr.length + 1 + 0 + 3)
                        have hA' : A' = B := if_pos rfl
                        exact hpair_from_Q (Pr.length + 1 + r) (by rw [hA'] at hlenQ; omega)
                          (by have h1' := phiPath_get?_B Pr [] B C S (show r < B.length by omega)
                              simp only [List.length_nil] at h1'
                              rw [show Pr.length + 1 + 0 + 3 + r = i by omega] at h1'
                              have h2' := thetaPath_get?_A Pr A' B' C S (show r < A'.length by rw [hA']; omega)
                              exact (h1' : P[i]? = B[r]?).trans (((h2' : Q[Pr.length + 1 + r]? = A'[r]?).trans (by rw [hA'])).symm))
                          (by have h1' := phiPath_get?_B Pr [] B C S (show r + 1 < B.length by omega)
                              simp only [List.length_nil] at h1'
                              rw [show Pr.length + 1 + 0 + 3 + (r + 1) = i + 1 by omega] at h1'
                              have h2' := thetaPath_get?_A Pr A' B' C S (show r + 1 < A'.length by rw [hA']; omega)
                              rw [show Pr.length + 1 + (r + 1) = Pr.length + 1 + r + 1 by omega] at h2'
                              exact (h1' : P[i + 1]? = B[r + 1]?).trans (((h2' : Q[Pr.length + 1 + r + 1]? = A'[r + 1]?).trans (by rw [hA'])).symm))
                      · let r := i - (Pr.length + 1 + A.length + 3)
                        have hA' : A' = A := if_neg hA
                        have hB' : B' = B := if_neg hA
                        exact hpair_from_Q (i - 2) (by omega)
                          (by have h1' := phiPath_get?_B Pr A B C S (show r < B.length by omega)
                              rw [show Pr.length + 1 + A.length + 3 + r = i by omega] at h1'
                              have h2' := thetaPath_get?_B Pr A' B' C S (show r < B'.length by rw [hB']; omega)
                              rw [show Pr.length + 1 + A'.length + 1 + r = i - 2 by rw [hA']; omega] at h2'
                              exact (h1' : P[i]? = B[r]?).trans (((h2' : Q[i - 2]? = B'[r]?).trans (by rw [hB'])).symm))
                          (by have h1' := phiPath_get?_B Pr A B C S (show r + 1 < B.length by omega)
                              rw [show Pr.length + 1 + A.length + 3 + (r + 1) = i + 1 by omega] at h1'
                              have h2' := thetaPath_get?_B Pr A' B' C S (show r + 1 < B'.length by rw [hB']; omega)
                              rw [show Pr.length + 1 + A'.length + 1 + (r + 1) = i - 2 + 1 by rw [hA']; omega] at h2'
                              exact (h1' : P[i + 1]? = B[r + 1]?).trans (((h2' : Q[i - 2 + 1]? = B'[r + 1]?).trans (by rw [hB'])).symm))
                    · by_cases h10 : i + 1 = Pr.length + A.length + B.length + 4
                      · have hPi : P[i]'(by omega) = .D := by
                          apply hget_eq P i (by omega) .D
                          have hBlt : B.length - 1 < B.length := Nat.sub_lt (List.length_pos_of_ne_nil hBne) Nat.zero_lt_one
                          rw [show i = Pr.length + 1 + A.length + 3 + (B.length - 1) by have := List.length_pos_of_ne_nil hBne; omega,
                              phiPath_get?_B _ _ _ _ _ hBlt, hget?_of B (B.length - 1) hBlt, hB_last]
                        have hP1 : P[i + 1]'hi = .D := hget_eq P (i + 1) hi .D (by rw [h10, phiPath_get?_D2])
                        rw [hPi, hP1]; simp
                      · by_cases h11 : i = Pr.length + A.length + B.length + 4
                        · exact hpair_from_Q (i - 2) (by omega)
                            (by rw [h11, phiPath_get?_D2, show Pr.length + A.length + B.length + 4 - 2 = Pr.length + A'.length + B'.length + 2 by omega, thetaPath_get?_D2])
                            (by rw [show i + 1 = Pr.length + A.length + B.length + 5 + 0 by omega, phiPath_get?_tail,
                                    show i - 2 + 1 = Pr.length + A'.length + B'.length + 3 + 0 by omega, thetaPath_get?_tail])
                        · let t := i - (Pr.length + A.length + B.length + 5)
                          exact hpair_from_Q (i - 2) (by omega)
                            (by rw [show i = Pr.length + A.length + B.length + 5 + t by omega, phiPath_get?_tail,
                                    show Pr.length + A.length + B.length + 5 + t - 2 = Pr.length + A'.length + B'.length + 3 + t by omega, thetaPath_get?_tail])
                            (by rw [show i + 1 = Pr.length + A.length + B.length + 5 + (t + 1) by omega, phiPath_get?_tail,
                                    show i - 2 + 1 = Pr.length + A'.length + B'.length + 3 + (t + 1) by omega, thetaPath_get?_tail])
  · rw [← hQ_eq] at hQ
    exact isSteady_theta_to_phi_S1S2 hPr_y hBalA hBalB hBne hBalC hQ

/-- Key symmetric invariance theorem: `phiPath` is steady iff the paired `thetaPath` is steady! -/
private lemma isSteady_phi_iff_theta {n : ℕ} {Pr A B C S : List PathStep} {k : ℕ}
    (hPr_y : (pathPos Pr Pr.length).2 = (k : ℤ))
    (hBalA : Balanced A) (hBalB : Balanced B) (hBne : B ≠ []) (hBalC : Balanced C) :
    IsSteadyPath n (phiPath Pr A B C S) ↔
      IsSteadyPath n (if A = [] then thetaPath Pr B [] C S else thetaPath Pr A B C S) :=
  ⟨isSteady_phi_to_theta hPr_y hBalA hBalB hBne hBalC, isSteady_theta_to_phi hPr_y hBalA hBalB hBne hBalC⟩

/-- `diagSteps` is invariant between `phiPath` and its paired `thetaPath`! -/
private lemma diagSteps_phi_eq_theta {n : ℕ} {Pr A B C S : List PathStep}
    (hBalA : Balanced A) (hBalB : Balanced B) (hBne : B ≠ [])
    (hP : IsSteadyPath n (phiPath Pr A B C S)) :
    diagSteps (if A = [] then thetaPath Pr B [] C S else thetaPath Pr A B C S) =
      diagSteps (phiPath Pr A B C S) := by
  have hnoDW_sub : ∀ (L₁ L₂ L₃ : List PathStep),
      (∀ i (hi : i + 1 < (L₁ ++ L₂ ++ L₃).length),
        ¬ ((L₁ ++ L₂ ++ L₃)[i] = .W ∧ (L₁ ++ L₂ ++ L₃)[i + 1] = .D) ∧
        ¬ ((L₁ ++ L₂ ++ L₃)[i] = .D ∧ (L₁ ++ L₂ ++ L₃)[i + 1] = .W)) →
      ∀ i (hi : i + 1 < L₂.length),
        ¬ (L₂[i] = .W ∧ L₂[i + 1] = .D) ∧ ¬ (L₂[i] = .D ∧ L₂[i + 1] = .W) := by
    intro L₁ L₂ L₃ hno i hi
    have h := hno (L₁.length + i) (by simp; omega)
    have h0 : (L₁ ++ L₂ ++ L₃)[L₁.length + i]'(by simp; omega) = L₂[i]'(by omega) := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (Nat.le_add_right _ _)]
      simp
    have h1 : (L₁ ++ L₂ ++ L₃)[L₁.length + i + 1]'(by simp; omega) = L₂[i + 1]'hi := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      congr 1; omega
    rwa [h0, h1] at h
  have hd0_ge0 : 0 ≤ deltaPos Pr Pr.length := by
    have := hP.2.1 Pr.length (by rw [phiPath_len]; omega)
    rw [phiPath_pos_Pr _ _ _ _ _ le_rfl] at this; unfold deltaPos; omega
  have hdA_ge0 : 0 ≤ deltaPos Pr Pr.length + deltaPos A A.length := by
    have := hP.2.1 (Pr.length + 1 + A.length) (by rw [phiPath_len]; omega)
    rw [phiPath_pos_A _ _ _ _ _ le_rfl] at this; unfold deltaPos; dsimp at this; omega
  have hnoDW_A : ∀ i (hi : i + 1 < A.length), ¬ (A[i] = .W ∧ A[i + 1] = .D) ∧ ¬ (A[i] = .D ∧ A[i + 1] = .W) := by
    apply hnoDW_sub (Pr ++ [.U]) A ([.D, .U, .W] ++ B ++ [.D] ++ C ++ [.D] ++ S)
    simpa [phiPath, List.append_assoc] using hP.2.2.1
  have hnoDW_B : ∀ i (hi : i + 1 < B.length), ¬ (B[i] = .W ∧ B[i + 1] = .D) ∧ ¬ (B[i] = .D ∧ B[i + 1] = .W) := by
    apply hnoDW_sub (Pr ++ [.U] ++ A ++ [.D, .U, .W]) B ([.D] ++ C ++ [.D] ++ S)
    simpa [phiPath, List.append_assoc] using hP.2.2.1
  have hB_d : 2 ≤ deltaPos B B.length := balanced_nonempty_delta_ge_two hBalB hBne hnoDW_B
  rw [← diagCountShift_zero, ← diagCountShift_zero]
  unfold phiPath
  simp only [diagCountShift_append, deltaPos_append_len, diagCountShift_U, diagCountShift_D, diagCountShift_DUW,
    deltaPos_U_len, deltaPos_D_len, deltaPos_DUW_len, zero_add, add_zero]
  have hduw0 : (if deltaPos Pr Pr.length + deltaPos A A.length + 2 = 0 then 1 else 0) = 0 := if_neg (by omega)
  rw [hduw0]
  by_cases hA : A = []
  · rw [if_pos hA]; subst hA; unfold thetaPath
    simp only [diagCountShift_append, deltaPos_append_len, diagCountShift_U, diagCountShift_D, diagCountShift_nil,
      deltaPos_U_len, deltaPos_D_len, zero_add, add_zero]
    have hnil_d : deltaPos ([] : List PathStep) ([] : List PathStep).length = 0 := rfl
    simp only [hnil_d, add_zero]
    have hB0 : (if deltaPos Pr Pr.length + deltaPos B B.length = 0 then 1 else 0) = 0 := if_neg (by omega)
    rw [hB0]; omega
  · rw [if_neg hA]; unfold thetaPath
    simp only [diagCountShift_append, deltaPos_append_len, diagCountShift_U, diagCountShift_D,
      deltaPos_U_len, deltaPos_D_len, zero_add, add_zero]
    have hA_d : 2 ≤ deltaPos A A.length := balanced_nonempty_delta_ge_two hBalA hA hnoDW_A
    have hA0 : (if deltaPos Pr Pr.length + deltaPos A A.length = 0 then 1 else 0) = 0 := if_neg (by omega)
    rw [hA0]; omega

/-! #### The Transformations `phiStep` and `thetaStep` and Their Exact Inverseness -/

/-- All valleys strictly inside `A` or `B` in `PhiSplit V` have mark `0`! -/
private lemma phiSplit_mark_zero_mid {n : ℕ} {V : VMSteadyPath n} (s : PhiSplit V) :
    ∀ j, s.Pr.length < j → j < s.Pr.length + s.A.length + s.B.length + 5 →
      j ≠ s.Pr.length + 1 + s.A.length + 1 → V.mark j = 0 := by
  intro j hj1 hj2 hjne
  by_contra hpos
  have hpos' : 0 < V.mark j := Nat.pos_of_ne_zero hpos
  have hval : isValley V.path j := by
    by_contra hnv; exact hpos (V.mark_zero_of_not_valley j hnv)
  have hw_get : V.path[s.Pr.length + 1 + s.A.length + 2]? = some .W := by
    rw [s.hEq]; exact phiPath_get?_W1 _ _ _ _ _
  have hw_y : (pathPos V.path (s.Pr.length + 1 + s.A.length + 2)).2 = (s.k : ℤ) + 1 := by
    rw [s.hEq]; change (pathPos (phiPath s.Pr s.A s.B s.C s.S) _).2 = _
    rw [phiPath_pos_mid2, s.hPr_y, s.hBalA.1]; ring
  have hm2 := V.m2 j _ hval hpos' hw_get
  rw [hw_y] at hm2
  by_cases h1 : j = s.Pr.length + 1
  · -- Preceded by `.U`, not a valley!
    have hU : V.path[j - 1]? = some .U := by rw [h1, s.hEq]; exact phiPath_get?_U0 _ _ _ _ _
    rw [hval.2.2.1] at hU; cases hU
  · by_cases h2 : j < s.Pr.length + 1 + s.A.length
    · let r := j - (s.Pr.length + 1)
      have hr : r ≤ s.A.length := by omega
      have hj_y : (s.k : ℤ) + 1 ≤ (pathPos V.path j).2 := by
        rw [s.hEq]; change _ ≤ (pathPos (phiPath s.Pr s.A s.B s.C s.S) j).2
        rw [show j = s.Pr.length + 1 + r by omega, phiPath_pos_A _ _ _ _ _ hr, s.hPr_y]
        have := s.hBalA.2 r hr; omega
      have hlt := V.m3 j _ hval hpos' hw_get (by omega)
      omega
    · by_cases h3 : j = s.Pr.length + 1 + s.A.length
      · have hD : V.path[j]? = some .D := by rw [h3, s.hEq]; exact phiPath_get?_D1 _ _ _ _ _
        rw [hval.2.2.2] at hD; cases hD
      · by_cases h4 : j = s.Pr.length + 1 + s.A.length + 2
        · have hW : V.path[j]? = some .W := by rw [h4, s.hEq]; exact phiPath_get?_W1 _ _ _ _ _
          rw [hval.2.2.2] at hW; cases hW
        · by_cases h5 : j = s.Pr.length + 1 + s.A.length + 3
          · have hW : V.path[j - 1]? = some .W := by
              rw [show j - 1 = s.Pr.length + 1 + s.A.length + 2 by omega, s.hEq]; exact phiPath_get?_W1 _ _ _ _ _
            rw [hval.2.2.1] at hW; cases hW
          · by_cases h6 : j < s.Pr.length + 1 + s.A.length + 3 + s.B.length
            · let r := j - (s.Pr.length + 1 + s.A.length + 3)
              have hr : r ≤ s.B.length := by omega
              have hj_y : (s.k : ℤ) + 2 ≤ (pathPos V.path j).2 := by
                rw [s.hEq]; change _ ≤ (pathPos (phiPath s.Pr s.A s.B s.C s.S) j).2
                rw [show j = s.Pr.length + 1 + s.A.length + 3 + r by omega, phiPath_pos_B _ _ _ _ _ hr, s.hPr_y, s.hBalA.1]
                have := s.hBalB.2 r hr; omega
              omega
            · have hD : V.path[j]? = some .D := by
                rw [show j = s.Pr.length + s.A.length + s.B.length + 4 by omega, s.hEq]
                exact phiPath_get?_D2 _ _ _ _ _
              rw [hval.2.2.2] at hD; cases hD

/-- All valleys strictly inside `A` or `B` in `ThetaSplit V` have mark `0`! -/
private lemma thetaSplit_mark_zero_mid {n : ℕ} {V : VMSteadyPath n} (s : ThetaSplit V) :
    ∀ j, s.Pr.length < j → j < s.Pr.length + s.A.length + s.B.length + 3 →
      j ≠ s.Pr.length + 1 + s.A.length → V.mark j = 0 := by
  intro j hj1 hj2 hjne
  by_contra hpos
  have hpos' : 0 < V.mark j := Nat.pos_of_ne_zero hpos
  have hval : isValley V.path j := by
    by_contra hnv; exact hpos (V.mark_zero_of_not_valley j hnv)
  have hmax := s.hMark_max j hval hpos'
  by_cases h1 : j = s.Pr.length + 1
  · have hU : V.path[j - 1]? = some .U := by rw [h1, s.hEq]; exact thetaPath_get?_U0 _ _ _ _ _
    rw [hval.2.2.1] at hU; cases hU
  · by_cases h2 : j < s.Pr.length + 1 + s.A.length
    · let r := j - (s.Pr.length + 1)
      have hr : r ≤ s.A.length := by omega
      have hj_y : (s.k : ℤ) + 1 ≤ (pathPos V.path j).2 := by
        rw [s.hEq]; change _ ≤ (pathPos (thetaPath s.Pr s.A s.B s.C s.S) j).2
        rw [show j = s.Pr.length + 1 + r by omega, thetaPath_pos_A _ _ _ _ _ hr, s.hPr_y]
        have := s.hBalA.2 r hr; omega
      have hle := s.hMark_left j hval hpos' (by omega)
      omega
    · by_cases h3 : j = s.Pr.length + 1 + s.A.length + 1
      · have hU : V.path[j - 1]? = some .U := by
          rw [show j - 1 = s.Pr.length + 1 + s.A.length by omega, s.hEq]; exact thetaPath_get?_U1 _ _ _ _ _
        rw [hval.2.2.1] at hU; cases hU
      · by_cases h4 : j < s.Pr.length + 1 + s.A.length + 1 + s.B.length
        · let r := j - (s.Pr.length + 1 + s.A.length + 1)
          have hr : r ≤ s.B.length := by omega
          have hj_y : (s.k : ℤ) + 2 ≤ (pathPos V.path j).2 := by
            rw [s.hEq]; change _ ≤ (pathPos (thetaPath s.Pr s.A s.B s.C s.S) j).2
            rw [show j = s.Pr.length + 1 + s.A.length + 1 + r by omega, thetaPath_pos_B _ _ _ _ _ hr, s.hPr_y, s.hBalA.1]
            have := s.hBalB.2 r hr; omega
          omega
        · have hD : V.path[j]? = some .D := by
            rw [show j = s.Pr.length + s.A.length + s.B.length + 2 by omega, s.hEq]
            exact thetaPath_get?_D2 _ _ _ _ _
          rw [hval.2.2.2] at hD; cases hD

/-- Build the `VMSteadyPath` produced by `φ` from a `PhiSplit V`. -/
private def phiFromSplit {n : ℕ} (V : VMSteadyPath n) (s : PhiSplit V) : VMSteadyPath n :=
  let A' := if s.A = [] then s.B else s.A
  let B' := if s.A = [] then [] else s.B
  let Q := thetaPath s.Pr A' B' s.C s.S
  let p0 := s.Pr.length
  let L := p0 + s.A.length + s.B.length
  let vNew := p0 + 1 + A'.length
  let vOld := p0 + 1 + s.A.length + 1
  have hab_len : A'.length + B'.length = s.A.length + s.B.length := by
    by_cases hA : s.A = [] <;> simp [A', B', hA]
  have hQ_len : Q.length = V.path.length - 2 := by
    rw [s.hEq']; change (thetaPath s.Pr A' B' s.C s.S).length = (phiPath s.Pr s.A s.B s.C s.S).length - 2
    rw [thetaPath_len, phiPath_len]; omega
  have hA'ne : A' ≠ [] := by by_cases hA : s.A = [] <;> simp [A', hA, s.hBne]
  have hBalA' : Balanced A' := by by_cases hA : s.A = [] <;> simp [A', hA, s.hBalA, s.hBalB]
  have hBalB' : Balanced B' := by by_cases hA : s.A = [] <;> simp [B', hA, s.hBalB, balanced_nil]
  have hSteadyQ : IsSteadyPath n Q := by
    have hP : IsSteadyPath n (phiPath s.Pr s.A s.B s.C s.S) := s.hEq' ▸ V.isSteady
    have h := (isSteady_phi_iff_theta s.hPr_y s.hBalA s.hBalB s.hBne s.hBalC).mp hP
    by_cases hA : s.A = []
    · simp only [Q, A', B', if_pos hA] at h ⊢; exact h
    · simp only [Q, A', B', if_neg hA] at h ⊢; exact h
  have hvNew_val : isValley Q vNew := by
    have hA'pos : 0 < A'.length := List.length_pos_of_ne_nil hA'ne
    refine ⟨by omega, by rw [thetaPath_len]; omega, ?_, ?_⟩
    · rw [show vNew - 1 = p0 + 1 + (A'.length - 1) by omega,
          thetaPath_get?_A _ _ _ _ _ (Nat.sub_lt hA'pos Nat.zero_lt_one),
          List.getElem?_eq_getElem (Nat.sub_lt hA'pos Nat.zero_lt_one),
          balanced_last_eq_D hBalA' hA'ne]
    · exact thetaPath_get?_U1 _ _ _ _ _
  have hvOld_val : isValley V.path vOld := by
    refine ⟨by omega, by rw [s.hEq', phiPath_len]; omega, ?_, ?_⟩
    · rw [show vOld - 1 = p0 + 1 + s.A.length by omega, s.hEq']; exact phiPath_get?_D1 _ _ _ _ _
    · rw [s.hEq']; exact phiPath_get?_U1 _ _ _ _ _
  have hQ_pos_tail : ∀ t, pathPos Q (L + 3 + t) = pathPos V.path (L + 5 + t) := fun t => by
    rw [s.hEq']
    have h1 := thetaPath_pos_tail s.Pr A' B' s.C s.S t
    have h2 := phiPath_pos_tail s.Pr s.A s.B s.C s.S t
    rw [show s.Pr.length + A'.length + B'.length + 3 + t = L + 3 + t by omega] at h1
    rw [show s.Pr.length + s.A.length + s.B.length + 5 + t = L + 5 + t by omega] at h2
    rw [h1, h2]
    by_cases hA : s.A = []
    · simp only [A', B', if_pos hA, hA, pathPos_zero, List.length_nil]; ext <;> dsimp <;> ring
    · simp only [A', B', if_neg hA]
  have hval_Pr : ∀ j ≤ p0, isValley Q j ↔ isValley V.path j := fun j hj => by
    unfold isValley
    have hlen_iff : j < Q.length ↔ j < V.path.length := by
      have : p0 < Q.length := by rw [thetaPath_len]; omega
      have : p0 < V.path.length := by rw [s.hEq', phiPath_len]; omega
      omega
    have h0 : Q[j]? = V.path[j]? := by
      by_cases hlt : j < p0
      · rw [s.hEq', thetaPath_get?_Pr _ _ _ _ _ hlt, phiPath_get?_Pr _ _ _ _ _ hlt]
      · have hje : j = p0 := by omega
        rw [hje, s.hEq', thetaPath_get?_U0, phiPath_get?_U0]
    have hm1 : 0 < j → Q[j - 1]? = V.path[j - 1]? := fun hj0 => by
      rw [s.hEq', thetaPath_get?_Pr _ _ _ _ _ (by omega), phiPath_get?_Pr _ _ _ _ _ (by omega)]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, hlen_iff.mp h2, by rwa [← hm1 h1], by rwa [← h0]⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, hlen_iff.mpr h2, by rwa [hm1 h1], by rwa [h0]⟩
  have hval_tail : ∀ j, L + 3 ≤ j → (isValley Q j ↔ isValley V.path (j + 2)) := fun j hj => by
    unfold isValley
    have hlen_iff : j < Q.length ↔ j + 2 < V.path.length := by rw [hQ_len]; omega
    let t := j - (L + 3)
    have h0 : Q[j]? = V.path[j + 2]? := by
      rw [s.hEq', show j + 2 = s.Pr.length + s.A.length + s.B.length + 5 + t by omega, phiPath_get?_tail,
          show j = s.Pr.length + A'.length + B'.length + 3 + t by omega, thetaPath_get?_tail]
    have hm1 : Q[j - 1]? = V.path[j + 2 - 1]? := by
      by_cases ht0 : t = 0
      · have hje : j = L + 3 := by omega
        rw [s.hEq', show j - 1 = s.Pr.length + A'.length + B'.length + 2 by omega, thetaPath_get?_D2,
            show j + 2 - 1 = s.Pr.length + s.A.length + s.B.length + 4 by omega, phiPath_get?_D2]
      · rw [s.hEq', show j + 2 - 1 = s.Pr.length + s.A.length + s.B.length + 5 + (t - 1) by omega, phiPath_get?_tail,
            show j - 1 = s.Pr.length + A'.length + B'.length + 3 + (t - 1) by omega, thetaPath_get?_tail]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by omega, hlen_iff.mp h2, by rwa [← hm1], by rwa [← h0]⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by omega, hlen_iff.mpr h2, by rwa [hm1], by rwa [h0]⟩
  -- Locate any `W` step in `Q` back inside `V.path` to prove `(M2)` and `(M3)`!
  have hW_in_Q : ∀ w, Q[w]? = some .W →
      (w < p0 ∧ V.path[w]? = some .W ∧ pathPos Q w = pathPos V.path w) ∨
      (p0 < w ∧ w < vNew ∧ (s.k : ℤ) + 1 ≤ (pathPos Q w).2 ∧
        (∃ w', w' < p0 + 1 + s.A.length + 2 ∧ V.path[w']? = some .W ∧ (pathPos V.path w').2 = (pathPos Q w).2)) ∨
      (s.A = [] ∧ p0 < w ∧ w < vNew ∧ (s.k : ℤ) + 1 ≤ (pathPos Q w).2 ∧
        (∃ w', V.path[w']? = some .W ∧ (pathPos V.path w').2 = (pathPos Q w).2 + 1)) ∨
      (vNew < w ∧ w < L + 2 ∧ (s.k : ℤ) + 2 ≤ (pathPos Q w).2) ∨
      (L + 3 ≤ w ∧ V.path[w + 2]? = some .W ∧ pathPos Q w = pathPos V.path (w + 2) ∧ (s.k : ℤ) + 2 ≤ (pathPos Q w).2) := by
    intro w hw
    by_cases h1 : w < p0
    · left
      refine ⟨h1, ?_, ?_⟩
      · rw [s.hEq', phiPath_get?_Pr _ _ _ _ _ h1, ← thetaPath_get?_Pr s.Pr A' B' s.C s.S h1]; exact hw
      · rw [s.hEq', thetaPath_pos_Pr _ _ _ _ _ (le_of_lt h1), phiPath_pos_Pr _ _ _ _ _ (le_of_lt h1)]
    · by_cases h2 : w = p0
      · exfalso; rw [h2, thetaPath_get?_U0] at hw; cases hw
      · by_cases h3 : w < vNew
        · let r := w - (p0 + 1)
          have hr : r < A'.length := by omega
          have hyQ : (pathPos Q w).2 = (s.k : ℤ) + 1 + (pathPos A' r).2 := by
            rw [show w = p0 + 1 + r by omega, thetaPath_pos_A _ _ _ _ _ (le_of_lt hr), s.hPr_y]
          have hr_ge0 : 0 ≤ (pathPos A' r).2 := hBalA'.2 r (le_of_lt hr)
          by_cases hA : s.A = []
          · have hA' : A' = s.B := if_pos hA
            right; right; left
            refine ⟨hA, by omega, h3, by omega, p0 + 1 + s.A.length + 3 + r, ?_, ?_⟩
            · have h1' := phiPath_get?_B s.Pr s.A s.B s.C s.S (show r < s.B.length by rw [hA'] at hr; exact hr)
              have h2' := thetaPath_get?_A s.Pr A' B' s.C s.S hr
              rw [show s.Pr.length + 1 + r = w by omega] at h2'
              rw [s.hEq', h1']
              exact ((h2' : Q[w]? = A'[r]?).trans (by rw [hA'])).symm.trans hw
            · rw [s.hEq', phiPath_pos_B _ _ _ _ _ (show r ≤ s.B.length by rw [hA'] at hr; exact le_of_lt hr),
                  s.hPr_y, s.hBalA.1]
              rw [hA'] at hyQ; omega
          · have hA' : A' = s.A := if_neg hA
            right; left
            refine ⟨by omega, h3, by omega, w, by dsimp only [vNew] at h3; rw [hA'] at h3; omega, ?_, ?_⟩
            · have h1' := phiPath_get?_A s.Pr s.A s.B s.C s.S (show r < s.A.length by rw [hA'] at hr; exact hr)
              have h2' := thetaPath_get?_A s.Pr A' B' s.C s.S hr
              rw [show s.Pr.length + 1 + r = w by omega] at h1' h2'
              rw [s.hEq', h1']
              exact ((h2' : Q[w]? = A'[r]?).trans (by rw [hA'])).symm.trans hw
            · rw [hyQ, hA', s.hEq', show w = p0 + 1 + r by omega,
                  phiPath_pos_A _ _ _ _ _ (show r ≤ s.A.length by rw [hA'] at hr; exact le_of_lt hr),
                  s.hPr_y]
        · by_cases h4 : w = vNew
          · exfalso; rw [h4, thetaPath_get?_U1] at hw; cases hw
          · by_cases h5 : w < L + 2
            · right; right; right; left
              refine ⟨by omega, h5, ?_⟩
              let r := w - (vNew + 1)
              have hr : r < B'.length := by omega
              rw [show w = p0 + 1 + A'.length + 1 + r by omega, thetaPath_pos_B _ _ _ _ _ (le_of_lt hr),
                  s.hPr_y, hBalA'.1]
              have := hBalB'.2 r (le_of_lt hr); omega
            · by_cases h6 : w = L + 2
              · exfalso; rw [show w = s.Pr.length + A'.length + B'.length + 2 by omega, thetaPath_get?_D2] at hw; cases hw
              · right; right; right; right
                let t := w - (L + 3)
                have hwP : V.path[w + 2]? = some .W := by
                  rw [s.hEq', show w + 2 = s.Pr.length + s.A.length + s.B.length + 5 + t by omega, phiPath_get?_tail,
                      ← thetaPath_get?_tail s.Pr A' B' s.C s.S t,
                      show s.Pr.length + A'.length + B'.length + 3 + t = w by omega]; exact hw
                have hpos_eq : pathPos Q w = pathPos V.path (w + 2) := by
                  have := hQ_pos_tail t
                  rwa [show L + 3 + t = w by omega, show L + 5 + t = w + 2 by omega] at this
                have hge1 : (s.k : ℤ) + 1 ≤ (pathPos V.path (w + 2)).2 := s.hW_min (w + 2) hwP
                have hne1 : (pathPos V.path (w + 2)).2 ≠ (s.k : ℤ) + 1 := fun heq => by
                  have hle := s.hW_right (w + 2) hwP heq; omega
                refine ⟨by omega, hwP, hpos_eq, by rw [hpos_eq]; omega⟩
  { path := Q
    isSteady := hSteadyQ
    mark := fun j =>
      if j ≤ p0 then V.mark j
      else if j = vNew then V.mark vOld + 1
      else if L + 3 ≤ j then V.mark (j + 2)
      else 0
    mark_zero_of_not_valley := fun j hnv => by
      split_ifs with h1 h2 h3
      · exact V.mark_zero_of_not_valley j (fun hv => hnv ((hval_Pr j h1).mpr hv))
      · subst h2; exact absurd hvNew_val hnv
      · exact V.mark_zero_of_not_valley (j + 2) (fun hv => hnv ((hval_tail j h3).mpr hv))
      · rfl
    mark_le_height := fun j hj => by
      split_ifs with h1 h2 h3
      · rw [thetaPath_pos_Pr _ _ _ _ _ h1, ← phiPath_pos_Pr s.Pr s.A s.B s.C s.S h1, ← s.hEq']
        exact V.mark_le_height j ((hval_Pr j h1).mp hj)
      · subst h2
        have hyNew : (pathPos Q vNew).2 = (s.k : ℤ) + 1 := by
          rw [thetaPath_pos_A _ _ _ _ _ le_rfl, s.hPr_y, hBalA'.1]; ring
        have hyOld : (pathPos V.path vOld).2 = (s.k : ℤ) := by
          rw [s.hEq']
          rw [phiPath_pos_mid1, s.hPr_y, s.hBalA.1]; ring
        have hle := V.mark_le_height vOld hvOld_val
        rw [hyOld] at hle; rw [hyNew]; push_cast; omega
      · have hpos := hQ_pos_tail (j - (L + 3))
        rw [show L + 3 + (j - (L + 3)) = j by omega, show L + 5 + (j - (L + 3)) = j + 2 by omega] at hpos
        rw [hpos]; exact V.mark_le_height (j + 2) ((hval_tail j h3).mp hj)
      · simp [(hSteadyQ.2.1 j (le_of_lt hj.2.1)).1]
    m2 := fun v w hv hmp hw => by
      have hw_cases := hW_in_Q w hw
      have hv_y_le : (pathPos Q v).2 ≤ (s.k : ℤ) + 1 := by
        split_ifs at hmp with h1 h2 h3
        · rw [thetaPath_pos_Pr _ _ _ _ _ h1, ← phiPath_pos_Pr s.Pr s.A s.B s.C s.S h1, ← s.hEq']
          have hw1 : V.path[p0 + 1 + s.A.length + 2]? = some .W := by rw [s.hEq']; exact phiPath_get?_W1 _ _ _ _ _
          have := V.m2 v _ ((hval_Pr v h1).mp hv) hmp hw1
          rw [s.hEq'] at this; change _ ≤ (pathPos (phiPath s.Pr s.A s.B s.C s.S) _).2 at this
          rw [phiPath_pos_mid2, s.hPr_y, s.hBalA.1] at this; rw [s.hEq']; omega
        · subst h2; rw [thetaPath_pos_A _ _ _ _ _ le_rfl, s.hPr_y, hBalA'.1]; omega
        · have hpos := hQ_pos_tail (v - (L + 3))
          rw [show L + 3 + (v - (L + 3)) = v by omega, show L + 5 + (v - (L + 3)) = v + 2 by omega] at hpos
          rw [hpos]
          have hw1 : V.path[p0 + 1 + s.A.length + 2]? = some .W := by rw [s.hEq']; exact phiPath_get?_W1 _ _ _ _ _
          have := V.m2 (v + 2) _ ((hval_tail v h3).mp hv) hmp hw1
          rw [s.hEq'] at this; change _ ≤ (pathPos (phiPath s.Pr s.A s.B s.C s.S) _).2 at this
          rw [phiPath_pos_mid2, s.hPr_y, s.hBalA.1] at this; rw [s.hEq']; omega
        · omega
      rcases hw_cases with ⟨hw1, hwP, hwp⟩ | ⟨_, _, hwy, _⟩ | ⟨_, _, _, hwy, _⟩ | ⟨_, _, hwy⟩ | ⟨_, _, _, hwy⟩
      · have hwy : (s.k : ℤ) + 1 ≤ (pathPos Q w).2 := by rw [hwp]; exact s.hW_min w hwP
        omega
      · omega
      · omega
      · omega
      · omega
    m3 := fun v w hv hmp hw hyeq => by
      have hw_cases := hW_in_Q w hw
      have hvw_Pr_false : ∀ v_orig, isValley V.path v_orig → 0 < V.mark v_orig →
          (pathPos V.path v_orig).2 = (s.k : ℤ) + 1 → p0 + 1 + s.A.length + 2 < v_orig := fun vo hvo hmo hyo => by
        have hw1 : V.path[p0 + 1 + s.A.length + 2]? = some .W := by rw [s.hEq']; exact phiPath_get?_W1 _ _ _ _ _
        have hy1 : (pathPos V.path (p0 + 1 + s.A.length + 2)).2 = (s.k : ℤ) + 1 := by
          rw [s.hEq']
          rw [phiPath_pos_mid2, s.hPr_y, s.hBalA.1]; ring
        exact V.m3 vo _ hvo hmo hw1 (hyo.trans hy1.symm)
      split_ifs at hmp with h1 h2 h3
      · -- `v ≤ p0`: `y(v) ≤ k` (cannot equal `k + 1` because `v ≤ p0 < p0 + 1 + |A| + 2`!), so `y(w) ≤ k`, contradicting `y(w) ≥ k + 1`!
        exfalso
        have hposv : pathPos Q v = pathPos V.path v := by
          rw [s.hEq', thetaPath_pos_Pr _ _ _ _ _ h1, phiPath_pos_Pr _ _ _ _ _ h1]
        have hwy_ge : (s.k : ℤ) + 1 ≤ (pathPos Q w).2 := by
          rcases hw_cases with ⟨_, hwP, hwp⟩ | ⟨_, _, hwy, _⟩ | ⟨_, _, _, hwy, _⟩ | ⟨_, _, hwy⟩ | ⟨_, _, _, hwy⟩
          · rw [hwp]; exact s.hW_min w hwP
          · exact hwy
          · exact hwy
          · omega
          · omega
        have hvy_le : (pathPos V.path v).2 ≤ (s.k : ℤ) + 1 := by
          have hw1 : V.path[p0 + 1 + s.A.length + 2]? = some .W := by rw [s.hEq']; exact phiPath_get?_W1 _ _ _ _ _
          have := V.m2 v _ ((hval_Pr v h1).mp hv) hmp hw1
          rw [s.hEq'] at this; change _ ≤ (pathPos (phiPath s.Pr s.A s.B s.C s.S) _).2 at this
          rw [phiPath_pos_mid2, s.hPr_y, s.hBalA.1] at this; rw [s.hEq']; omega
        have := hvw_Pr_false v ((hval_Pr v h1).mp hv) hmp (by rw [hposv] at hyeq; omega)
        omega
      · -- `v = vNew`: `y(v) = k + 1`, so `y(w) = k + 1`, hence `w < vNew`!
        subst h2
        have hyNew : (pathPos Q vNew).2 = (s.k : ℤ) + 1 := by
          rw [thetaPath_pos_A _ _ _ _ _ le_rfl, s.hPr_y, hBalA'.1]; ring
        rcases hw_cases with ⟨hw1, _, _⟩ | ⟨_, hw3, _, _⟩ | ⟨_, _, hw3, _, _⟩ | ⟨_, _, hwy⟩ | ⟨_, _, _, hwy⟩
        · omega
        · exact hw3
        · exact hw3
        · omega
        · omega
      · -- `v ≥ L + 3`: `y(v) ≤ k + 1`, so `y(w) ≤ k + 1`, hence `w < L + 2 < L + 3 ≤ v`!
        have hvy_le : (pathPos Q v).2 ≤ (s.k : ℤ) + 1 := by
          have hpos := hQ_pos_tail (v - (L + 3))
          rw [show L + 3 + (v - (L + 3)) = v by omega, show L + 5 + (v - (L + 3)) = v + 2 by omega] at hpos
          rw [hpos]
          have hw1 : V.path[p0 + 1 + s.A.length + 2]? = some .W := by rw [s.hEq']; exact phiPath_get?_W1 _ _ _ _ _
          have := V.m2 (v + 2) _ ((hval_tail v h3).mp hv) hmp hw1
          rw [s.hEq'] at this; change _ ≤ (pathPos (phiPath s.Pr s.A s.B s.C s.S) _).2 at this
          rw [phiPath_pos_mid2, s.hPr_y, s.hBalA.1] at this; rw [s.hEq']; omega
        rcases hw_cases with ⟨hw1, _, _⟩ | ⟨_, hw3, _, _⟩ | ⟨_, _, hw3, _, _⟩ | ⟨_, _, hwy⟩ | ⟨_, _, _, hwy⟩
        · omega
        · omega
        · omega
        · omega
        · omega
      · omega }

/-- Build the `ThetaSplit` of `phiFromSplit V s` with the exact same `(Pr, A', B', C, S, k)`! -/
private def phiFromSplit_thetaSplit {n : ℕ} (V : VMSteadyPath n) (s : PhiSplit V) :
    ThetaSplit (phiFromSplit V s) :=
  let A' := if s.A = [] then s.B else s.A
  let B' := if s.A = [] then [] else s.B
  let p0 := s.Pr.length
  let L := p0 + s.A.length + s.B.length
  let vNew := p0 + 1 + A'.length
  have hab_len : A'.length + B'.length = s.A.length + s.B.length := by
    by_cases hA : s.A = [] <;> simp [A', B', hA]
  have hA'ne : A' ≠ [] := by by_cases hA : s.A = [] <;> simp [A', hA, s.hBne]
  have hBalA' : Balanced A' := by by_cases hA : s.A = [] <;> simp [A', hA, s.hBalA, s.hBalB]
  have hBalB' : Balanced B' := by by_cases hA : s.A = [] <;> simp [B', hA, s.hBalB, balanced_nil]
  { Pr := s.Pr
    A := A'
    B := B'
    C := s.C
    S := s.S
    k := s.k
    hEq := rfl
    hPr_y := s.hPr_y
    hBalA := hBalA'
    hAne := hA'ne
    hBalB := hBalB'
    hBalC := s.hBalC
    hMark_pos := by
      dsimp only [phiFromSplit]
      have hne : ¬ p0 + 1 + A'.length ≤ p0 := by omega
      rw [if_neg hne, if_pos rfl]; omega
    hMark_max := fun v hv hmp => by
      have hmp' : 0 < (if v ≤ p0 then V.mark v else if v = vNew then V.mark (p0 + 1 + s.A.length + 1) + 1
          else if L + 3 ≤ v then V.mark (v + 2) else 0) := hmp
      by_cases h1 : v ≤ p0
      · rw [if_pos h1] at hmp'
        change (pathPos (thetaPath s.Pr A' B' s.C s.S) v).2 ≤ _
        rw [thetaPath_pos_Pr _ _ _ _ _ h1, ← phiPath_pos_Pr s.Pr s.A s.B s.C s.S h1, ← s.hEq']
        have hw1 : V.path[p0 + 1 + s.A.length + 2]? = some .W := by rw [s.hEq']; exact phiPath_get?_W1 _ _ _ _ _
        have hvv : isValley V.path v := by
          have hv1 := hv.1
          refine ⟨hv1, by rw [s.hEq', phiPath_len]; omega, ?_, ?_⟩
          · rw [s.hEq', phiPath_get?_Pr _ _ _ _ _ (by omega), ← thetaPath_get?_Pr s.Pr A' B' s.C s.S (by omega)]; exact hv.2.2.1
          · by_cases hlt : v < p0
            · rw [s.hEq', phiPath_get?_Pr _ _ _ _ _ hlt, ← thetaPath_get?_Pr s.Pr A' B' s.C s.S hlt]; exact hv.2.2.2
            · have : v = p0 := by omega
              rw [this, s.hEq', phiPath_get?_U0]
        have := V.m2 v _ hvv hmp' hw1
        rw [s.hEq'] at this; change _ ≤ (pathPos (phiPath s.Pr s.A s.B s.C s.S) _).2 at this
        rw [phiPath_pos_mid2, s.hPr_y, s.hBalA.1] at this; rw [s.hEq']; omega
      · rw [if_neg h1] at hmp'
        by_cases h2 : v = vNew
        · rw [h2]; change (pathPos (thetaPath s.Pr A' B' s.C s.S) vNew).2 ≤ _
          rw [thetaPath_pos_A _ _ _ _ _ le_rfl, s.hPr_y, hBalA'.1]; omega
        · rw [if_neg h2] at hmp'
          by_cases h3 : L + 3 ≤ v
          · rw [if_pos h3] at hmp'
            have ht : pathPos (thetaPath s.Pr A' B' s.C s.S) v = pathPos V.path (v + 2) := by
              let t := v - (L + 3)
              rw [s.hEq']
              have h1' := thetaPath_pos_tail s.Pr A' B' s.C s.S t
              have h2' := phiPath_pos_tail s.Pr s.A s.B s.C s.S t
              rw [show s.Pr.length + A'.length + B'.length + 3 + t = v by omega] at h1'
              rw [show s.Pr.length + s.A.length + s.B.length + 5 + t = v + 2 by omega] at h2'
              rw [h1', h2']
              by_cases hA : s.A = []
              · simp only [A', B', if_pos hA, hA, pathPos_zero, List.length_nil]; ext <;> dsimp <;> ring
              · simp only [A', B', if_neg hA]
            change (pathPos (thetaPath s.Pr A' B' s.C s.S) v).2 ≤ _
            rw [ht]
            have hw1 : V.path[p0 + 1 + s.A.length + 2]? = some .W := by rw [s.hEq']; exact phiPath_get?_W1 _ _ _ _ _
            have hvv : isValley V.path (v + 2) := by
              by_contra hnv; have := V.mark_zero_of_not_valley (v + 2) hnv; omega
            have := V.m2 (v + 2) _ hvv hmp' hw1
            rw [s.hEq'] at this; change _ ≤ (pathPos (phiPath s.Pr s.A s.B s.C s.S) _).2 at this
            rw [phiPath_pos_mid2, s.hPr_y, s.hBalA.1] at this; rw [s.hEq']; omega
          · rw [if_neg h3] at hmp'; omega
    hMark_left := fun v hv hmp hy => by
      have hmp' : 0 < (if v ≤ p0 then V.mark v else if v = vNew then V.mark (p0 + 1 + s.A.length + 1) + 1
          else if L + 3 ≤ v then V.mark (v + 2) else 0) := hmp
      by_cases h1 : v ≤ p0
      · rw [if_pos h1] at hmp'
        exfalso
        have hvv : isValley V.path v := by by_contra hnv; have := V.mark_zero_of_not_valley v hnv; omega
        have hposv : pathPos (thetaPath s.Pr A' B' s.C s.S) v = pathPos V.path v := by
          rw [s.hEq', thetaPath_pos_Pr _ _ _ _ _ h1, phiPath_pos_Pr _ _ _ _ _ h1]
        have hw1 : V.path[p0 + 1 + s.A.length + 2]? = some .W := by rw [s.hEq']; exact phiPath_get?_W1 _ _ _ _ _
        have hy1 : (pathPos V.path (p0 + 1 + s.A.length + 2)).2 = (s.k : ℤ) + 1 := by
          rw [s.hEq', phiPath_pos_mid2, s.hPr_y, s.hBalA.1]; ring
        have hy' : (pathPos (thetaPath s.Pr A' B' s.C s.S) v).2 = (s.k : ℤ) + 1 := hy
        have := V.m3 v _ hvv hmp' hw1 (by rw [← hposv, hy', hy1])
        omega
      · rw [if_neg h1] at hmp'
        by_cases h2 : v = vNew
        · omega
        · rw [if_neg h2] at hmp'
          by_cases h3 : L + 3 ≤ v
          · omega
          · rw [if_neg h3] at hmp'; omega }

/-- Statistics of `phiFromSplit V s`: `totalMark + 1`, `numW - 1`, `diagSteps` preserved, `returnsToMark` preserved! -/
private lemma phiFromSplit_stats {n : ℕ} (V : VMSteadyPath n) (s : PhiSplit V) :
    vmTotalMark (phiFromSplit V s) = vmTotalMark V + 1 ∧
    numW (phiFromSplit V s).path + 1 = numW V.path ∧
    diagSteps (phiFromSplit V s).path = diagSteps V.path ∧
    vmReturnsToMark (phiFromSplit V s) = vmReturnsToMark V := by
  classical
  let A' := if s.A = [] then s.B else s.A
  let B' := if s.A = [] then [] else s.B
  let p0 := s.Pr.length
  let L := p0 + s.A.length + s.B.length
  let vNew := p0 + 1 + A'.length
  let vOld := p0 + 1 + s.A.length + 1
  have hab_len : A'.length + B'.length = s.A.length + s.B.length := by
    by_cases hA : s.A = [] <;> simp [A', B', hA]
  have hA'ne : A' ≠ [] := by by_cases hA : s.A = [] <;> simp [A', hA, s.hBne]
  have hBalA' : Balanced A' := by by_cases hA : s.A = [] <;> simp [A', hA, s.hBalA, s.hBalB]
  have hlenP : V.path.length = L + s.C.length + s.S.length + 6 := by rw [s.hEq', phiPath_len]
  have hlenQ : (phiFromSplit V s).path.length = L + s.C.length + s.S.length + 4 := by
    change (thetaPath s.Pr A' B' s.C s.S).length = _; rw [thetaPath_len]; omega
  have hnumW : numW (phiFromSplit V s).path + 1 = numW V.path := by
    rw [s.hEq']; change numW (thetaPath s.Pr A' B' s.C s.S) + 1 = numW (phiPath s.Pr s.A s.B s.C s.S)
    have h := numW_phiPath_eq s.Pr s.A s.B s.C s.S
    by_cases hA : s.A = [] <;> simp [A', B', hA] at h ⊢ <;> omega
  have hdiag : diagSteps (phiFromSplit V s).path = diagSteps V.path := by
    rw [s.hEq']; change diagSteps (thetaPath s.Pr A' B' s.C s.S) = diagSteps (phiPath s.Pr s.A s.B s.C s.S)
    have h := diagSteps_phi_eq_theta s.hBalA s.hBalB s.hBne (s.hEq' ▸ V.isSteady)
    by_cases hA : s.A = [] <;> simp [A', B', hA] at h ⊢ <;> exact h
  have htot : vmTotalMark (phiFromSplit V s) = vmTotalMark V + 1 := by
    unfold vmTotalMark
    -- Split both sums into `[0, p0]`, middle, and tail `[L+3, lenQ)` / `[L+5, lenP)`!
    have hsplit_sum : ∀ (f : ℕ → ℕ) (a b c : ℕ), a ≤ b → b ≤ c →
        (∑ j ∈ Finset.range c, f j) =
          (∑ j ∈ Finset.range a, f j) + (∑ j ∈ Finset.Ico a b, f j) + (∑ j ∈ Finset.Ico b c, f j) := by
      intro f a b c hab hbc
      rw [Finset.sum_range_add_sum_Ico f hab, Finset.sum_range_add_sum_Ico f hbc]
    rw [hsplit_sum _ (p0 + 1) (L + 3) (phiFromSplit V s).path.length (by omega) (by omega),
        hsplit_sum _ (p0 + 1) (L + 5) V.path.length (by omega) (by omega)]
    have hPr_sum : (∑ j ∈ Finset.range (p0 + 1), (phiFromSplit V s).mark j) =
        ∑ j ∈ Finset.range (p0 + 1), V.mark j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ p0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only [phiFromSplit]; rw [if_pos hjle]
    have hMidQ : (∑ j ∈ Finset.Ico (p0 + 1) (L + 3), (phiFromSplit V s).mark j) = V.mark vOld + 1 := by
      rw [Finset.sum_eq_single vNew]
      · dsimp only [phiFromSplit]; rw [if_neg (by omega), if_pos rfl]
      · intro j hj hne
        have := Finset.mem_Ico.mp hj
        dsimp only [phiFromSplit]; rw [if_neg (by omega), if_neg hne, if_neg (by omega)]
      · intro hnot; exfalso; apply hnot; exact Finset.mem_Ico.mpr ⟨by omega, by have := List.length_pos_of_ne_nil hA'ne; omega⟩
    have hMidP : (∑ j ∈ Finset.Ico (p0 + 1) (L + 5), V.mark j) = V.mark vOld := by
      rw [Finset.sum_eq_single vOld]
      · intro j hj hne
        have := Finset.mem_Ico.mp hj
        exact phiSplit_mark_zero_mid s j (by omega) (by omega) hne
      · intro hnot; exfalso; apply hnot; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hvNew_lt : p0 + 1 + (if s.A = [] then s.B else s.A).length < L + 3 := by change vNew < L + 3; omega
    have hTail : (∑ j ∈ Finset.Ico (L + 3) (phiFromSplit V s).path.length, (phiFromSplit V s).mark j) =
        ∑ j ∈ Finset.Ico (L + 5) V.path.length, V.mark j := by
      refine Finset.sum_nbij (· + 2) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro a _ b _ h; dsimp only at h; omega
      · intro j hj; simp only [Finset.mem_coe, Finset.mem_Ico] at hj
        exact ⟨j - 2, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro j hj; simp only [Finset.mem_Ico] at hj
        dsimp only [phiFromSplit]; rw [if_neg (by omega), if_neg (by omega), if_pos hj.1]
    rw [hPr_sum, hMidQ, hMidP, hTail]; omega
  have hret : vmReturnsToMark (phiFromSplit V s) = vmReturnsToMark V := by
    unfold vmReturnsToMark
    -- Explicit bijection between the two return-to-mark Finsets: `j ≤ p0 ↦ j`, `vNew ↦ vOld`, `j ≥ L+3 ↦ j+2`!
    -- Wait: what about valleys inside `A` or `B`? Their mark is `0` and their height is `≥ k + 1 ≥ 1 > 0`, so NONE is a return to mark!
    have hno_ret_midQ : ∀ j, p0 < j → j < L + 3 → j ≠ vNew →
        ¬ (isValley (phiFromSplit V s).path j ∧ (((phiFromSplit V s).mark j : ℤ) = (pathPos (phiFromSplit V s).path j).2)) := by
      intro j hj1 hj2 hne ⟨hv, hyeq⟩
      have hm0 : (phiFromSplit V s).mark j = 0 := by
        dsimp only [phiFromSplit]; rw [if_neg (by omega), if_neg hne, if_neg (by omega)]
      rw [hm0] at hyeq; simp only [Nat.cast_zero] at hyeq
      by_cases h1 : j ≤ p0 + 1 + A'.length
      · let r := j - (p0 + 1)
        have hy : (pathPos (phiFromSplit V s).path j).2 = (s.k : ℤ) + 1 + (pathPos A' r).2 := by
          change (pathPos (thetaPath s.Pr A' B' s.C s.S) j).2 = _
          rw [show j = p0 + 1 + r by omega, thetaPath_pos_A _ _ _ _ _ (by omega), s.hPr_y]
        have := hBalA'.2 r (by omega); omega
      · let r := j - (p0 + 1 + A'.length + 1)
        have hBalB' : Balanced B' := by by_cases hA : s.A = [] <;> simp [B', hA, s.hBalB, balanced_nil]
        have hy : (pathPos (phiFromSplit V s).path j).2 = (s.k : ℤ) + 2 + (pathPos B' r).2 := by
          change (pathPos (thetaPath s.Pr A' B' s.C s.S) j).2 = _
          rw [show j = p0 + 1 + A'.length + 1 + r by omega, thetaPath_pos_B _ _ _ _ _ (by omega), s.hPr_y, hBalA'.1]; ring
        have := hBalB'.2 r (by omega); omega
    have hno_ret_midP : ∀ j, p0 < j → j < L + 5 → j ≠ vOld →
        ¬ (isValley V.path j ∧ ((V.mark j : ℤ) = (pathPos V.path j).2)) := by
      intro j hj1 hj2 hne ⟨hv, hyeq⟩
      have hm0 := phiSplit_mark_zero_mid s j hj1 hj2 hne
      rw [hm0] at hyeq; simp only [Nat.cast_zero] at hyeq
      by_cases h1 : j ≤ p0 + 1 + s.A.length
      · let r := j - (p0 + 1)
        have hy : (pathPos V.path j).2 = (s.k : ℤ) + 1 + (pathPos s.A r).2 := by
          rw [s.hEq']
          rw [show j = p0 + 1 + r by omega, phiPath_pos_A _ _ _ _ _ (by omega), s.hPr_y]
        have := s.hBalA.2 r (by omega); omega
      · by_cases h2 : j = p0 + 1 + s.A.length + 2
        · have hy : (pathPos V.path j).2 = (s.k : ℤ) + 1 := by
            rw [h2, s.hEq']
            rw [phiPath_pos_mid2, s.hPr_y, s.hBalA.1]; ring
          omega
        · let r := j - (p0 + 1 + s.A.length + 3)
          have hy : (pathPos V.path j).2 = (s.k : ℤ) + 2 + (pathPos s.B r).2 := by
            rw [s.hEq']
            rw [show j = p0 + 1 + s.A.length + 3 + r by omega, phiPath_pos_B _ _ _ _ _ (by omega), s.hPr_y, s.hBalA.1]; ring
          have := s.hBalB.2 r (by omega); omega
    have hval_Pr : ∀ j ≤ p0, isValley (phiFromSplit V s).path j ↔ isValley V.path j := fun j hj => by
      unfold isValley
      have h0 : (phiFromSplit V s).path[j]? = V.path[j]? := by
        by_cases hlt : j < p0
        · rw [s.hEq']; change (thetaPath s.Pr A' B' s.C s.S)[j]? = (phiPath s.Pr s.A s.B s.C s.S)[j]?
          rw [thetaPath_get?_Pr _ _ _ _ _ hlt, phiPath_get?_Pr _ _ _ _ _ hlt]
        · have hje : j = p0 := by omega
          rw [hje, s.hEq']; change (thetaPath s.Pr A' B' s.C s.S)[p0]? = (phiPath s.Pr s.A s.B s.C s.S)[p0]?
          rw [thetaPath_get?_U0, phiPath_get?_U0]
      have hm1 : 0 < j → (phiFromSplit V s).path[j - 1]? = V.path[j - 1]? := fun hj0 => by
        rw [s.hEq']; change (thetaPath s.Pr A' B' s.C s.S)[j - 1]? = (phiPath s.Pr s.A s.B s.C s.S)[j - 1]?
        rw [thetaPath_get?_Pr _ _ _ _ _ (by omega), phiPath_get?_Pr _ _ _ _ _ (by omega)]
      constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, by omega, ?_, ?_⟩
      · rwa [← hm1 h1]
      · rwa [← h0]
      · rwa [hm1 h1]
      · rwa [h0]
    have hval_tail : ∀ j, L + 3 ≤ j → (isValley (phiFromSplit V s).path j ↔ isValley V.path (j + 2)) := fun j hj => by
      unfold isValley
      let t := j - (L + 3)
      have h0 : (phiFromSplit V s).path[j]? = V.path[j + 2]? := by
        rw [s.hEq']; change (thetaPath s.Pr A' B' s.C s.S)[j]? = (phiPath s.Pr s.A s.B s.C s.S)[j + 2]?
        have h1' := thetaPath_get?_tail s.Pr A' B' s.C s.S t
        have h2' := phiPath_get?_tail s.Pr s.A s.B s.C s.S t
        rw [show s.Pr.length + A'.length + B'.length + 3 + t = j by omega] at h1'
        rw [show s.Pr.length + s.A.length + s.B.length + 5 + t = j + 2 by omega] at h2'
        rw [h1', h2']
      have hm1 : (phiFromSplit V s).path[j - 1]? = V.path[j + 2 - 1]? := by
        by_cases ht0 : t = 0
        · rw [s.hEq']; change (thetaPath s.Pr A' B' s.C s.S)[j - 1]? = (phiPath s.Pr s.A s.B s.C s.S)[j + 2 - 1]?
          rw [show j - 1 = s.Pr.length + A'.length + B'.length + 2 by omega, thetaPath_get?_D2,
              show j + 2 - 1 = s.Pr.length + s.A.length + s.B.length + 4 by omega, phiPath_get?_D2]
        · rw [s.hEq']; change (thetaPath s.Pr A' B' s.C s.S)[j - 1]? = (phiPath s.Pr s.A s.B s.C s.S)[j + 2 - 1]?
          rw [show j - 1 = s.Pr.length + A'.length + B'.length + 3 + (t - 1) by omega, thetaPath_get?_tail,
              show j + 2 - 1 = s.Pr.length + s.A.length + s.B.length + 5 + (t - 1) by omega, phiPath_get?_tail]
      constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨by omega, by omega, ?_, ?_⟩
      · rwa [← hm1]
      · rwa [← h0]
      · rwa [hm1]
      · rwa [h0]
    have hpos_tail : ∀ j, L + 3 ≤ j → pathPos (phiFromSplit V s).path j = pathPos V.path (j + 2) := fun j hj => by
      let t := j - (L + 3)
      rw [s.hEq']; change pathPos (thetaPath s.Pr A' B' s.C s.S) j = pathPos (phiPath s.Pr s.A s.B s.C s.S) (j + 2)
      have h1 := thetaPath_pos_tail s.Pr A' B' s.C s.S t
      have h2 := phiPath_pos_tail s.Pr s.A s.B s.C s.S t
      rw [show s.Pr.length + A'.length + B'.length + 3 + t = j by omega] at h1
      rw [show s.Pr.length + s.A.length + s.B.length + 5 + t = j + 2 by omega] at h2
      rw [h1, h2]
      by_cases hA : s.A = []
      · simp only [A', B', if_pos hA, hA, pathPos_zero, List.length_nil]; ext <;> dsimp <;> ring
      · simp only [A', B', if_neg hA]
    let mapIdx : ℕ → ℕ := fun j => if j ≤ p0 then j else if j = vNew then vOld else j + 2
    refine Finset.card_bij (fun j _ => mapIdx j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      rcases hj with ⟨hjlt, hv, hyeq⟩
      by_cases h1 : j ≤ p0
      · have hm : mapIdx j = j := if_pos h1
        rw [hm]
        have hpos : pathPos (phiFromSplit V s).path j = pathPos V.path j := by
          rw [s.hEq']; change pathPos (thetaPath s.Pr A' B' s.C s.S) j = pathPos (phiPath s.Pr s.A s.B s.C s.S) j
          rw [thetaPath_pos_Pr _ _ _ _ _ h1, phiPath_pos_Pr _ _ _ _ _ h1]
        have hmk : (phiFromSplit V s).mark j = V.mark j := by dsimp only [phiFromSplit]; rw [if_pos h1]
        rw [hpos, hmk] at hyeq
        exact ⟨by omega, (hval_Pr j h1).mp hv, hyeq⟩
      · by_cases h2 : j = vNew
        · subst h2
          have hm : mapIdx vNew = vOld := by dsimp [mapIdx]; rw [if_neg (by omega), if_pos rfl]
          rw [hm]
          have hmk : (phiFromSplit V s).mark vNew = V.mark vOld + 1 := by
            dsimp only [phiFromSplit]; rw [if_neg (by omega), if_pos rfl]
          have hyNew : (pathPos (phiFromSplit V s).path vNew).2 = (s.k : ℤ) + 1 := by
            change (pathPos (thetaPath s.Pr A' B' s.C s.S) _).2 = _
            rw [thetaPath_pos_A _ _ _ _ _ le_rfl, s.hPr_y, hBalA'.1]; ring
          have hyOld : (pathPos V.path vOld).2 = (s.k : ℤ) := by
            rw [s.hEq']
            rw [phiPath_pos_mid1, s.hPr_y, s.hBalA.1]; ring
          rw [hmk, hyNew] at hyeq
          refine ⟨by omega, ⟨by omega, by omega, ?_, ?_⟩, by rw [hyOld]; push_cast at hyeq; omega⟩
          · rw [show vOld - 1 = p0 + 1 + s.A.length by omega, s.hEq']; exact phiPath_get?_D1 _ _ _ _ _
          · rw [s.hEq']; exact phiPath_get?_U1 _ _ _ _ _
        · by_cases h3 : L + 3 ≤ j
          · have hm : mapIdx j = j + 2 := by dsimp [mapIdx]; rw [if_neg h1, if_neg h2]
            rw [hm]
            have hmk : (phiFromSplit V s).mark j = V.mark (j + 2) := by
              dsimp only [phiFromSplit]; rw [if_neg h1, if_neg h2, if_pos h3]
            rw [hmk, hpos_tail j h3] at hyeq
            exact ⟨by omega, (hval_tail j h3).mp hv, hyeq⟩
          · exact absurd ⟨hv, hyeq⟩ (hno_ret_midQ j (by omega) (by omega) h2)
    · intro a ha b hb heq
      simp only [Finset.mem_filter, Finset.mem_range] at ha hb
      have hmid_a : a ≤ p0 ∨ a = vNew ∨ L + 3 ≤ a := by
        by_contra h; push Not at h; exact hno_ret_midQ a (by omega) (by omega) h.2.1 ha.2
      have hmid_b : b ≤ p0 ∨ b = vNew ∨ L + 3 ≤ b := by
        by_contra h; push Not at h; exact hno_ret_midQ b (by omega) (by omega) h.2.1 hb.2
      have hA'pos : 0 < A'.length := List.length_pos_of_ne_nil hA'ne
      have hvNew_gt : ¬ vNew ≤ p0 := by omega
      have hvNew_lt : vNew < L + 3 := by omega
      have hvOld_gt : p0 < vOld := by omega
      have hvOld_lt : vOld < L + 5 := by omega
      dsimp only [mapIdx] at heq
      rcases hmid_a with ha1 | rfl | ha3 <;> rcases hmid_b with hb1 | rfl | hb3
      · rw [if_pos ha1, if_pos hb1] at heq; exact heq
      · rw [if_pos ha1, if_neg hvNew_gt, if_pos rfl] at heq; omega
      · rw [if_pos ha1, if_neg (show ¬ b ≤ p0 by omega), if_neg (show b ≠ vNew by omega)] at heq; omega
      · rw [if_neg hvNew_gt, if_pos rfl, if_pos hb1] at heq; omega
      · rfl
      · rw [if_neg hvNew_gt, if_pos rfl, if_neg (show ¬ b ≤ p0 by omega), if_neg (show b ≠ vNew by omega)] at heq; omega
      · rw [if_neg (show ¬ a ≤ p0 by omega), if_neg (show a ≠ vNew by omega), if_pos hb1] at heq; omega
      · rw [if_neg (show ¬ a ≤ p0 by omega), if_neg (show a ≠ vNew by omega), if_neg hvNew_gt, if_pos rfl] at heq; omega
      · rw [if_neg (show ¬ a ≤ p0 by omega), if_neg (show a ≠ vNew by omega), if_neg (show ¬ b ≤ p0 by omega), if_neg (show b ≠ vNew by omega)] at heq; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      rcases hj with ⟨hjlt, hv, hyeq⟩
      by_cases h1 : j ≤ p0
      · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (hval_Pr j h1).mpr hv, ?_⟩, if_pos h1⟩
        have hpos : pathPos (phiFromSplit V s).path j = pathPos V.path j := by
          rw [s.hEq']; change pathPos (thetaPath s.Pr A' B' s.C s.S) j = pathPos (phiPath s.Pr s.A s.B s.C s.S) j
          rw [thetaPath_pos_Pr _ _ _ _ _ h1, phiPath_pos_Pr _ _ _ _ _ h1]
        have hmk : (phiFromSplit V s).mark j = V.mark j := by dsimp only [phiFromSplit]; rw [if_pos h1]
        rw [hpos, hmk]; exact hyeq
      · by_cases h2 : j = vOld
        · subst h2
          have hvNew_val : isValley (phiFromSplit V s).path vNew := by
            have hA'pos : 0 < A'.length := List.length_pos_of_ne_nil hA'ne
            refine ⟨by omega, by omega, ?_, ?_⟩
            · change (thetaPath s.Pr A' B' s.C s.S)[vNew - 1]? = some .D
              rw [show vNew - 1 = p0 + 1 + (A'.length - 1) by omega,
                  thetaPath_get?_A _ _ _ _ _ (Nat.sub_lt hA'pos Nat.zero_lt_one),
                  List.getElem?_eq_getElem (Nat.sub_lt hA'pos Nat.zero_lt_one),
                  balanced_last_eq_D hBalA' hA'ne]
            · exact thetaPath_get?_U1 _ _ _ _ _
          have hmk : (phiFromSplit V s).mark vNew = V.mark vOld + 1 := by
            dsimp only [phiFromSplit]; rw [if_neg (by omega), if_pos rfl]
          have hyNew : (pathPos (phiFromSplit V s).path vNew).2 = (s.k : ℤ) + 1 := by
            change (pathPos (thetaPath s.Pr A' B' s.C s.S) _).2 = _
            rw [thetaPath_pos_A _ _ _ _ _ le_rfl, s.hPr_y, hBalA'.1]; ring
          have hyOld : (pathPos V.path vOld).2 = (s.k : ℤ) := by
            rw [s.hEq']
            rw [phiPath_pos_mid1, s.hPr_y, s.hBalA.1]; ring
          rw [hyOld] at hyeq
          refine ⟨vNew, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hvNew_val, ?_⟩,
            by dsimp [mapIdx]; rw [if_neg (by omega), if_pos rfl]⟩
          rw [hmk, hyNew]; push_cast; omega
        · by_cases h3 : L + 5 ≤ j
          · refine ⟨j - 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
              (hval_tail (j - 2) (by omega)).mpr (by rwa [show j - 2 + 2 = j by omega]), ?_⟩,
              by dsimp [mapIdx]; rw [if_neg (by omega), if_neg (by omega)]; omega⟩
            have hvNew_lt : p0 + 1 + (if s.A = [] then s.B else s.A).length < L + 3 := by change vNew < L + 3; omega
            have hmk : (phiFromSplit V s).mark (j - 2) = V.mark j := by
              dsimp only [phiFromSplit]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show j - 2 + 2 = j by omega]
            have hp := hpos_tail (j - 2) (by omega)
            rw [show j - 2 + 2 = j by omega] at hp
            rw [hmk, hp]; exact hyeq
          · exact absurd ⟨hv, hyeq⟩ (hno_ret_midP j (by omega) (by omega) h2)
  exact ⟨htot, hnumW, hdiag, hret⟩

/-- Build the `VMSteadyPath` produced by `θ` from a `ThetaSplit V`. -/
private def thetaFromSplit {n : ℕ} (V : VMSteadyPath n) (s : ThetaSplit V) : VMSteadyPath n :=
  let A0 := if s.B = [] then [] else s.A
  let B0 := if s.B = [] then s.A else s.B
  let P := phiPath s.Pr A0 B0 s.C s.S
  let p0 := s.Pr.length
  let L := p0 + s.A.length + s.B.length
  let vNew := p0 + 1 + A0.length + 1
  let vOld := p0 + 1 + s.A.length
  have hab_len : A0.length + B0.length = s.A.length + s.B.length := by
    by_cases hB : s.B = [] <;> simp [A0, B0, hB]
  have hB0ne : B0 ≠ [] := by by_cases hB : s.B = [] <;> simp [B0, hB, s.hAne]
  have hBalA0 : Balanced A0 := by by_cases hB : s.B = [] <;> simp [A0, hB, s.hBalA, balanced_nil]
  have hBalB0 : Balanced B0 := by by_cases hB : s.B = [] <;> simp [B0, hB, s.hBalA, s.hBalB]
  have hSteadyP : IsSteadyPath n P := by
    have hQ : IsSteadyPath n (if A0 = [] then thetaPath s.Pr B0 [] s.C s.S else thetaPath s.Pr A0 B0 s.C s.S) := by
      by_cases hB : s.B = []
      · simp only [A0, B0, if_pos hB]
        have heq : thetaPath s.Pr s.A [] s.C s.S = V.path := by rw [← hB, s.hEq']
        rw [heq]; exact V.isSteady
      · simp only [A0, B0, if_neg hB, if_neg s.hAne]; exact s.hEq' ▸ V.isSteady
    exact (isSteady_phi_iff_theta s.hPr_y hBalA0 hBalB0 hB0ne s.hBalC).mpr hQ
  have hP_len : P.length = V.path.length + 2 := by
    rw [s.hEq']; change (phiPath s.Pr A0 B0 s.C s.S).length = (thetaPath s.Pr s.A s.B s.C s.S).length + 2
    rw [phiPath_len, thetaPath_len]; omega
  have hvNew_val : isValley P vNew := by
    refine ⟨by omega, by rw [phiPath_len]; omega, ?_, ?_⟩
    · rw [show vNew - 1 = p0 + 1 + A0.length by omega]; exact phiPath_get?_D1 _ _ _ _ _
    · exact phiPath_get?_U1 _ _ _ _ _
  have hvOld_val : isValley V.path vOld := by
    have hApos : 0 < s.A.length := List.length_pos_of_ne_nil s.hAne
    refine ⟨by omega, by rw [s.hEq', thetaPath_len]; omega, ?_, ?_⟩
    · rw [s.hEq', show vOld - 1 = p0 + 1 + (s.A.length - 1) by omega,
          thetaPath_get?_A _ _ _ _ _ (Nat.sub_lt hApos Nat.zero_lt_one),
          List.getElem?_eq_getElem (Nat.sub_lt hApos Nat.zero_lt_one),
          balanced_last_eq_D s.hBalA s.hAne]
    · rw [s.hEq']; exact thetaPath_get?_U1 _ _ _ _ _
  have hP_pos_tail : ∀ t, pathPos P (L + 5 + t) = pathPos V.path (L + 3 + t) := fun t => by
    rw [s.hEq']
    have h1 := phiPath_pos_tail s.Pr A0 B0 s.C s.S t
    have h2 := thetaPath_pos_tail s.Pr s.A s.B s.C s.S t
    rw [show s.Pr.length + A0.length + B0.length + 5 + t = L + 5 + t by omega] at h1
    rw [show s.Pr.length + s.A.length + s.B.length + 3 + t = L + 3 + t by omega] at h2
    rw [h1, h2]
    by_cases hB : s.B = []
    · simp only [A0, B0, if_pos hB, hB, pathPos_zero, List.length_nil]; ext <;> dsimp <;> ring
    · simp only [A0, B0, if_neg hB]
  have hval_Pr : ∀ j ≤ p0, isValley P j ↔ isValley V.path j := fun j hj => by
    unfold isValley
    have hp0_lt : p0 < V.path.length := by rw [s.hEq', thetaPath_len]; omega
    have h0 : P[j]? = V.path[j]? := by
      by_cases hlt : j < p0
      · rw [s.hEq', phiPath_get?_Pr _ _ _ _ _ hlt, thetaPath_get?_Pr _ _ _ _ _ hlt]
      · have : j = p0 := by omega
        rw [this, s.hEq', phiPath_get?_U0, thetaPath_get?_U0]
    have hm1 : 0 < j → P[j - 1]? = V.path[j - 1]? := fun hj0 => by
      rw [s.hEq', phiPath_get?_Pr _ _ _ _ _ (by omega), thetaPath_get?_Pr _ _ _ _ _ (by omega)]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, by omega, ?_, ?_⟩
    · rwa [← hm1 h1]
    · rwa [← h0]
    · rwa [hm1 h1]
    · rwa [h0]
  have hval_tail : ∀ j, L + 5 ≤ j → (isValley P j ↔ isValley V.path (j - 2)) := fun j hj => by
    unfold isValley
    let t := j - (L + 5)
    have h0 : P[j]? = V.path[j - 2]? := by
      rw [s.hEq', show j - 2 = s.Pr.length + s.A.length + s.B.length + 3 + t by omega, thetaPath_get?_tail,
          show j = s.Pr.length + A0.length + B0.length + 5 + t by omega, phiPath_get?_tail]
    have hm1 : P[j - 1]? = V.path[j - 2 - 1]? := by
      by_cases ht0 : t = 0
      · rw [s.hEq', show j - 1 = s.Pr.length + A0.length + B0.length + 4 by omega, phiPath_get?_D2,
            show j - 2 - 1 = s.Pr.length + s.A.length + s.B.length + 2 by omega, thetaPath_get?_D2]
      · rw [s.hEq', show j - 2 - 1 = s.Pr.length + s.A.length + s.B.length + 3 + (t - 1) by omega, thetaPath_get?_tail,
            show j - 1 = s.Pr.length + A0.length + B0.length + 5 + (t - 1) by omega, phiPath_get?_tail]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨by omega, by omega, ?_, ?_⟩
    · rwa [← hm1]
    · rwa [← h0]
    · rwa [hm1]
    · rwa [h0]
  -- Locate any `W` step in `P`: all have height `≥ k + 1`, and any at height `k + 1` has `w ≤ p0 + 1 + A0.length + 2`!
  have hW_in_P : ∀ w, P[w]? = some .W →
      (s.k : ℤ) + 1 ≤ (pathPos P w).2 ∧
      ((pathPos P w).2 = (s.k : ℤ) + 1 → w ≤ p0 + 1 + A0.length + 2) := by
    intro w hw
    have hy_vOld : (pathPos V.path vOld).2 = (s.k : ℤ) + 1 := by
      rw [s.hEq']
      rw [thetaPath_pos_A _ _ _ _ _ le_rfl, s.hPr_y, s.hBalA.1]; ring
    by_cases h1 : w < p0
    · have hwV : V.path[w]? = some .W := by
        rw [s.hEq', thetaPath_get?_Pr _ _ _ _ _ h1, ← phiPath_get?_Pr s.Pr A0 B0 s.C s.S h1]; exact hw
      have hpos : pathPos P w = pathPos V.path w := by
        rw [s.hEq', phiPath_pos_Pr _ _ _ _ _ (le_of_lt h1), thetaPath_pos_Pr _ _ _ _ _ (le_of_lt h1)]
      have hle := V.m2 vOld w hvOld_val s.hMark_pos hwV
      rw [hy_vOld] at hle
      exact ⟨by rw [hpos]; exact hle, fun _ => by omega⟩
    · by_cases h2 : w = p0
      · exfalso; rw [h2, phiPath_get?_U0] at hw; cases hw
      · by_cases h3 : w < p0 + 1 + A0.length
        · let r := w - (p0 + 1)
          have hr : r < A0.length := by omega
          have hyP : (pathPos P w).2 = (s.k : ℤ) + 1 + (pathPos A0 r).2 := by
            rw [show w = p0 + 1 + r by omega, phiPath_pos_A _ _ _ _ _ (le_of_lt hr), s.hPr_y]
          have := hBalA0.2 r (le_of_lt hr)
          exact ⟨by omega, fun _ => by omega⟩
        · by_cases h4 : w = p0 + 1 + A0.length
          · exfalso; rw [h4, phiPath_get?_D1] at hw; cases hw
          · by_cases h5 : w = p0 + 1 + A0.length + 1
            · exfalso; rw [h5, phiPath_get?_U1] at hw; cases hw
            · by_cases h6 : w = p0 + 1 + A0.length + 2
              · have hyP : (pathPos P w).2 = (s.k : ℤ) + 1 := by
                  rw [h6, phiPath_pos_mid2, s.hPr_y, hBalA0.1]; ring
                exact ⟨by omega, fun _ => by omega⟩
              · by_cases h7 : w < p0 + 1 + A0.length + 3 + B0.length
                · let r := w - (p0 + 1 + A0.length + 3)
                  have hr : r < B0.length := by omega
                  have hyP : (pathPos P w).2 = (s.k : ℤ) + 2 + (pathPos B0 r).2 := by
                    rw [show w = p0 + 1 + A0.length + 3 + r by omega, phiPath_pos_B _ _ _ _ _ (le_of_lt hr), s.hPr_y, hBalA0.1]; ring
                  have := hBalB0.2 r (le_of_lt hr)
                  exact ⟨by omega, fun h => by omega⟩
                · by_cases h8 : w = L + 4
                  · exfalso; rw [show w = s.Pr.length + A0.length + B0.length + 4 by omega, phiPath_get?_D2] at hw; cases hw
                  · let t := w - (L + 5)
                    have hwV : V.path[w - 2]? = some .W := by
                      rw [s.hEq', show w - 2 = s.Pr.length + s.A.length + s.B.length + 3 + t by omega, thetaPath_get?_tail,
                          ← phiPath_get?_tail s.Pr A0 B0 s.C s.S t,
                          show s.Pr.length + A0.length + B0.length + 5 + t = w by omega]; exact hw
                    have hpos : pathPos P w = pathPos V.path (w - 2) := by
                      have := hP_pos_tail t
                      rwa [show L + 5 + t = w by omega, show L + 3 + t = w - 2 by omega] at this
                    have hle := V.m2 vOld (w - 2) hvOld_val s.hMark_pos hwV
                    rw [hy_vOld] at hle
                    have hne : (pathPos V.path (w - 2)).2 ≠ (s.k : ℤ) + 1 := fun heq => by
                      have hlt := V.m3 vOld (w - 2) hvOld_val s.hMark_pos hwV (hy_vOld.trans heq.symm)
                      omega
                    exact ⟨by rw [hpos]; omega, fun h => by rw [hpos] at h; omega⟩
  { path := P
    isSteady := hSteadyP
    mark := fun j =>
      if j ≤ p0 then V.mark j
      else if j = vNew then V.mark vOld - 1
      else if L + 5 ≤ j then V.mark (j - 2)
      else 0
    mark_zero_of_not_valley := fun j hnv => by
      split_ifs with h1 h2 h3
      · exact V.mark_zero_of_not_valley j (fun hv => hnv ((hval_Pr j h1).mpr hv))
      · subst h2; exact absurd hvNew_val hnv
      · exact V.mark_zero_of_not_valley (j - 2) (fun hv => hnv ((hval_tail j h3).mpr hv))
      · rfl
    mark_le_height := fun j hj => by
      split_ifs with h1 h2 h3
      · rw [phiPath_pos_Pr _ _ _ _ _ h1, ← thetaPath_pos_Pr s.Pr s.A s.B s.C s.S h1, ← s.hEq']
        exact V.mark_le_height j ((hval_Pr j h1).mp hj)
      · subst h2
        have hyNew : (pathPos P vNew).2 = (s.k : ℤ) := by
          rw [phiPath_pos_mid1, s.hPr_y, hBalA0.1]; ring
        have hyOld : (pathPos V.path vOld).2 = (s.k : ℤ) + 1 := by
          rw [s.hEq']
          rw [thetaPath_pos_A _ _ _ _ _ le_rfl, s.hPr_y, s.hBalA.1]; ring
        have hle := V.mark_le_height vOld hvOld_val
        have hmp := s.hMark_pos
        rw [hyOld] at hle; rw [hyNew]; omega
      · have hp := hP_pos_tail (j - (L + 5))
        rw [show L + 5 + (j - (L + 5)) = j by omega, show L + 3 + (j - (L + 5)) = j - 2 by omega] at hp
        rw [hp]; exact V.mark_le_height (j - 2) ((hval_tail j h3).mp hj)
      · simp [(hSteadyP.2.1 j (le_of_lt hj.2.1)).1]
    m2 := fun v w hv hmp hw => by
      have hw1 := (hW_in_P w hw).1
      split_ifs at hmp with h1 h2 h3
      · rw [phiPath_pos_Pr _ _ _ _ _ h1, ← thetaPath_pos_Pr s.Pr s.A s.B s.C s.S h1, ← s.hEq']
        have := s.hMark_max v ((hval_Pr v h1).mp hv) hmp; omega
      · subst h2; rw [phiPath_pos_mid1, s.hPr_y, hBalA0.1]; omega
      · have hp := hP_pos_tail (v - (L + 5))
        rw [show L + 5 + (v - (L + 5)) = v by omega, show L + 3 + (v - (L + 5)) = v - 2 by omega] at hp
        rw [hp]; have := s.hMark_max (v - 2) ((hval_tail v h3).mp hv) hmp; omega
      · omega
    m3 := fun v w hv hmp hw hyeq => by
      obtain ⟨hw1, hw2⟩ := hW_in_P w hw
      split_ifs at hmp with h1 h2 h3
      · exfalso
        have hposv : pathPos P v = pathPos V.path v := by
          rw [s.hEq', phiPath_pos_Pr _ _ _ _ _ h1, thetaPath_pos_Pr _ _ _ _ _ h1]
        have hvy : (pathPos P v).2 = (pathPos V.path v).2 := congrArg Prod.snd hposv
        have hle := s.hMark_max v ((hval_Pr v h1).mp hv) hmp
        have hleft := s.hMark_left v ((hval_Pr v h1).mp hv) hmp (by omega)
        omega
      · exfalso; subst h2; rw [phiPath_pos_mid1, s.hPr_y, hBalA0.1] at hyeq; omega
      · have hp := hP_pos_tail (v - (L + 5))
        rw [show L + 5 + (v - (L + 5)) = v by omega, show L + 3 + (v - (L + 5)) = v - 2 by omega] at hp
        have hvy : (pathPos P v).2 = (pathPos V.path (v - 2)).2 := congrArg Prod.snd hp
        have hle := s.hMark_max (v - 2) ((hval_tail v h3).mp hv) hmp
        have hwle := hw2 (by omega)
        omega
      · omega }

/-- Build the `PhiSplit` of `thetaFromSplit V s` with the exact same `(Pr, A0, B0, C, S, k)`! -/
private def thetaFromSplit_phiSplit {n : ℕ} (V : VMSteadyPath n) (s : ThetaSplit V) :
    PhiSplit (thetaFromSplit V s) :=
  let A0 := if s.B = [] then [] else s.A
  let B0 := if s.B = [] then s.A else s.B
  let p0 := s.Pr.length
  let L := p0 + s.A.length + s.B.length
  have hab_len : A0.length + B0.length = s.A.length + s.B.length := by
    by_cases hB : s.B = [] <;> simp [A0, B0, hB]
  have hB0ne : B0 ≠ [] := by by_cases hB : s.B = [] <;> simp [B0, hB, s.hAne]
  have hBalA0 : Balanced A0 := by by_cases hB : s.B = [] <;> simp [A0, hB, s.hBalA, balanced_nil]
  have hBalB0 : Balanced B0 := by by_cases hB : s.B = [] <;> simp [B0, hB, s.hBalA, s.hBalB]
  have hvOld_val : isValley V.path (p0 + 1 + s.A.length) := by
    have hApos : 0 < s.A.length := List.length_pos_of_ne_nil s.hAne
    refine ⟨by omega, by rw [s.hEq', thetaPath_len]; omega, ?_, ?_⟩
    · rw [s.hEq', show p0 + 1 + s.A.length - 1 = p0 + 1 + (s.A.length - 1) by omega,
          thetaPath_get?_A _ _ _ _ _ (Nat.sub_lt hApos Nat.zero_lt_one),
          List.getElem?_eq_getElem (Nat.sub_lt hApos Nat.zero_lt_one),
          balanced_last_eq_D s.hBalA s.hAne]
    · rw [s.hEq']; exact thetaPath_get?_U1 _ _ _ _ _
  have hy_vOld : (pathPos V.path (p0 + 1 + s.A.length)).2 = (s.k : ℤ) + 1 := by
    rw [s.hEq']
    rw [thetaPath_pos_A _ _ _ _ _ le_rfl, s.hPr_y, s.hBalA.1]; ring
  have hW_prop : ∀ w, (phiPath s.Pr A0 B0 s.C s.S)[w]? = some .W →
      (s.k : ℤ) + 1 ≤ (pathPos (phiPath s.Pr A0 B0 s.C s.S) w).2 ∧
      ((pathPos (phiPath s.Pr A0 B0 s.C s.S) w).2 = (s.k : ℤ) + 1 → w ≤ p0 + 1 + A0.length + 2) := by
    intro w hw
    by_cases h1 : w < p0
    · have hwV : V.path[w]? = some .W := by
        rw [s.hEq', thetaPath_get?_Pr _ _ _ _ _ h1, ← phiPath_get?_Pr s.Pr A0 B0 s.C s.S h1]; exact hw
      have hpos : pathPos (phiPath s.Pr A0 B0 s.C s.S) w = pathPos V.path w := by
        rw [s.hEq', phiPath_pos_Pr _ _ _ _ _ (le_of_lt h1), thetaPath_pos_Pr _ _ _ _ _ (le_of_lt h1)]
      have hle := V.m2 _ w hvOld_val s.hMark_pos hwV
      rw [hy_vOld] at hle; exact ⟨by rw [hpos]; exact hle, fun _ => by omega⟩
    · by_cases h2 : w = p0
      · exfalso; rw [h2, phiPath_get?_U0] at hw; cases hw
      · by_cases h3 : w < p0 + 1 + A0.length
        · let r := w - (p0 + 1)
          have hr : r < A0.length := by omega
          have hyP : (pathPos (phiPath s.Pr A0 B0 s.C s.S) w).2 = (s.k : ℤ) + 1 + (pathPos A0 r).2 := by
            rw [show w = p0 + 1 + r by omega, phiPath_pos_A _ _ _ _ _ (le_of_lt hr), s.hPr_y]
          have := hBalA0.2 r (le_of_lt hr); exact ⟨by omega, fun _ => by omega⟩
        · by_cases h4 : w = p0 + 1 + A0.length
          · exfalso; rw [h4, phiPath_get?_D1] at hw; cases hw
          · by_cases h5 : w = p0 + 1 + A0.length + 1
            · exfalso; rw [h5, phiPath_get?_U1] at hw; cases hw
            · by_cases h6 : w = p0 + 1 + A0.length + 2
              · have hyP : (pathPos (phiPath s.Pr A0 B0 s.C s.S) w).2 = (s.k : ℤ) + 1 := by
                  rw [h6, phiPath_pos_mid2, s.hPr_y, hBalA0.1]; ring
                exact ⟨by omega, fun _ => by omega⟩
              · by_cases h7 : w < p0 + 1 + A0.length + 3 + B0.length
                · let r := w - (p0 + 1 + A0.length + 3)
                  have hr : r < B0.length := by omega
                  have hyP : (pathPos (phiPath s.Pr A0 B0 s.C s.S) w).2 = (s.k : ℤ) + 2 + (pathPos B0 r).2 := by
                    rw [show w = p0 + 1 + A0.length + 3 + r by omega, phiPath_pos_B _ _ _ _ _ (le_of_lt hr), s.hPr_y, hBalA0.1]; ring
                  have := hBalB0.2 r (le_of_lt hr); exact ⟨by omega, fun _ => by omega⟩
                · by_cases h8 : w = L + 4
                  · exfalso; rw [show w = s.Pr.length + A0.length + B0.length + 4 by omega, phiPath_get?_D2] at hw; cases hw
                  · let t := w - (L + 5)
                    have hwV : V.path[w - 2]? = some .W := by
                      rw [s.hEq', show w - 2 = s.Pr.length + s.A.length + s.B.length + 3 + t by omega, thetaPath_get?_tail,
                          ← phiPath_get?_tail s.Pr A0 B0 s.C s.S t,
                          show s.Pr.length + A0.length + B0.length + 5 + t = w by omega]; exact hw
                    have hpos : pathPos (phiPath s.Pr A0 B0 s.C s.S) w = pathPos V.path (w - 2) := by
                      rw [s.hEq']
                      have h1' := phiPath_pos_tail s.Pr A0 B0 s.C s.S t
                      have h2' := thetaPath_pos_tail s.Pr s.A s.B s.C s.S t
                      rw [show s.Pr.length + A0.length + B0.length + 5 + t = w by omega] at h1'
                      rw [show s.Pr.length + s.A.length + s.B.length + 3 + t = w - 2 by omega] at h2'
                      rw [h1', h2']
                      by_cases hB : s.B = []
                      · simp only [A0, B0, if_pos hB, hB, pathPos_zero, List.length_nil]; ext <;> dsimp <;> ring
                      · simp only [A0, B0, if_neg hB]
                    have hle := V.m2 _ (w - 2) hvOld_val s.hMark_pos hwV
                    rw [hy_vOld] at hle
                    have hne : (pathPos V.path (w - 2)).2 ≠ (s.k : ℤ) + 1 := fun heq => by
                      have := V.m3 _ (w - 2) hvOld_val s.hMark_pos hwV (hy_vOld.trans heq.symm); omega
                    exact ⟨by rw [hpos]; omega, fun h => by rw [hpos] at h; omega⟩
  { Pr := s.Pr
    A := A0
    B := B0
    C := s.C
    S := s.S
    k := s.k
    hEq := rfl
    hPr_y := s.hPr_y
    hBalA := hBalA0
    hBalB := hBalB0
    hBne := hB0ne
    hBalC := s.hBalC
    hW_min := fun w hw => (hW_prop w hw).1
    hW_right := fun w hw hy => (hW_prop w hw).2 hy }

private lemma thetaFromSplit_stats {n : ℕ} (V : VMSteadyPath n) (s : ThetaSplit V) :
    vmTotalMark (thetaFromSplit V s) + 1 = vmTotalMark V ∧
    numW (thetaFromSplit V s).path = numW V.path + 1 := by
  let A0 := if s.B = [] then [] else s.A
  let B0 := if s.B = [] then s.A else s.B
  let p0 := s.Pr.length
  let L := p0 + s.A.length + s.B.length
  let vNew := p0 + 1 + A0.length + 1
  let vOld := p0 + 1 + s.A.length
  have hab_len : A0.length + B0.length = s.A.length + s.B.length := by
    by_cases hB : s.B = [] <;> simp [A0, B0, hB]
  have hlenV : V.path.length = L + s.C.length + s.S.length + 4 := by rw [s.hEq', thetaPath_len]
  have hlenP : (thetaFromSplit V s).path.length = L + s.C.length + s.S.length + 6 := by
    change (phiPath s.Pr A0 B0 s.C s.S).length = _; rw [phiPath_len]; omega
  have hnumW : numW (thetaFromSplit V s).path = numW V.path + 1 := by
    rw [s.hEq']; change numW (phiPath s.Pr A0 B0 s.C s.S) = numW (thetaPath s.Pr s.A s.B s.C s.S) + 1
    have h := numW_phiPath_eq s.Pr A0 B0 s.C s.S
    by_cases hB : s.B = []
    · have h1 : (if A0 = [] then thetaPath s.Pr B0 [] s.C s.S else thetaPath s.Pr A0 B0 s.C s.S) =
          thetaPath s.Pr s.A s.B s.C s.S := by simp only [A0, B0, if_pos hB, ↓reduceIte, hB]
      rwa [h1] at h
    · have h1 : (if A0 = [] then thetaPath s.Pr B0 [] s.C s.S else thetaPath s.Pr A0 B0 s.C s.S) =
          thetaPath s.Pr s.A s.B s.C s.S := by simp only [A0, B0, if_neg hB, if_neg s.hAne]
      rwa [h1] at h
  have htot : vmTotalMark (thetaFromSplit V s) + 1 = vmTotalMark V := by
    unfold vmTotalMark
    have hsplit_sum : ∀ (f : ℕ → ℕ) (a b c : ℕ), a ≤ b → b ≤ c →
        (∑ j ∈ Finset.range c, f j) =
          (∑ j ∈ Finset.range a, f j) + (∑ j ∈ Finset.Ico a b, f j) + (∑ j ∈ Finset.Ico b c, f j) := by
      intro f a b c hab hbc
      rw [Finset.sum_range_add_sum_Ico f hab, Finset.sum_range_add_sum_Ico f hbc]
    rw [hsplit_sum _ (p0 + 1) (L + 5) (thetaFromSplit V s).path.length (by omega) (by omega),
        hsplit_sum _ (p0 + 1) (L + 3) V.path.length (by omega) (by omega)]
    have hPr_sum : (∑ j ∈ Finset.range (p0 + 1), (thetaFromSplit V s).mark j) =
        ∑ j ∈ Finset.range (p0 + 1), V.mark j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      dsimp only [thetaFromSplit]; rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    have hMidP : (∑ j ∈ Finset.Ico (p0 + 1) (L + 5), (thetaFromSplit V s).mark j) = V.mark vOld - 1 := by
      rw [Finset.sum_eq_single vNew]
      · dsimp only [thetaFromSplit]; rw [if_neg (by omega), if_pos rfl]
      · intro j hj hne; have := Finset.mem_Ico.mp hj
        dsimp only [thetaFromSplit]; rw [if_neg (by omega), if_neg hne, if_neg (by omega)]
      · intro hnot; exfalso; apply hnot; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hMidV : (∑ j ∈ Finset.Ico (p0 + 1) (L + 3), V.mark j) = V.mark vOld := by
      rw [Finset.sum_eq_single vOld]
      · intro j hj hne; have := Finset.mem_Ico.mp hj
        exact thetaSplit_mark_zero_mid s j (by omega) (by omega) hne
      · intro hnot; exfalso; apply hnot
        have := List.length_pos_of_ne_nil s.hAne
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hvNew_lt : p0 + 1 + (if s.B = [] then [] else s.A).length + 1 < L + 5 := by change vNew < L + 5; omega
    have hTail : (∑ j ∈ Finset.Ico (L + 5) (thetaFromSplit V s).path.length, (thetaFromSplit V s).mark j) =
        ∑ j ∈ Finset.Ico (L + 3) V.path.length, V.mark j := by
      refine Finset.sum_nbij (· - 2) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro a ha b hb h; simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp only at h; omega
      · intro j hj; simp only [Finset.mem_coe, Finset.mem_Ico] at hj
        exact ⟨j + 2, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro j hj; simp only [Finset.mem_Ico] at hj
        dsimp only [thetaFromSplit]; rw [if_neg (by omega), if_neg (by omega), if_pos hj.1]
    have hmpos : 0 < V.mark vOld := s.hMark_pos
    rw [hPr_sum, hMidP, hMidV, hTail]; omega
  exact ⟨htot, hnumW⟩

private noncomputable def phiStep {n : ℕ} (V : VMSteadyPath n) (hW : 0 < numW V.path) : VMSteadyPath n :=
  phiFromSplit V (Classical.choice (exists_phiSplit V hW))

private noncomputable def thetaStep {n : ℕ} (V : VMSteadyPath n) (hM : 0 < vmTotalMark V) : VMSteadyPath n :=
  thetaFromSplit V (Classical.choice (exists_thetaSplit V hM))

private lemma phiStep_stats {n : ℕ} (V : VMSteadyPath n) (hW : 0 < numW V.path) :
    vmTotalMark (phiStep V hW) = vmTotalMark V + 1 ∧
    numW (phiStep V hW).path + 1 = numW V.path ∧
    diagSteps (phiStep V hW).path = diagSteps V.path ∧
    vmReturnsToMark (phiStep V hW) = vmReturnsToMark V :=
  phiFromSplit_stats V (Classical.choice (exists_phiSplit V hW))

private lemma thetaStep_stats {n : ℕ} (V : VMSteadyPath n) (hM : 0 < vmTotalMark V) :
    vmTotalMark (thetaStep V hM) + 1 = vmTotalMark V ∧
    numW (thetaStep V hM).path = numW V.path + 1 :=
  thetaFromSplit_stats V (Classical.choice (exists_thetaSplit V hM))

private lemma thetaStep_phiStep {n : ℕ} (V : VMSteadyPath n) (hW : 0 < numW V.path)
    (hM : 0 < vmTotalMark (phiStep V hW)) :
    thetaStep (phiStep V hW) hM = V := by
  let s := Classical.choice (exists_phiSplit V hW)
  let t1 := phiFromSplit_thetaSplit V s
  let t2 := Classical.choice (exists_thetaSplit (phiFromSplit V s) hM)
  obtain ⟨hPr, hA, hB, hC, hS⟩ := thetaSplit_unique t2 t1
  apply vmSteadyPath_ext
  · change phiPath t2.Pr (if t2.B = [] then [] else t2.A) (if t2.B = [] then t2.A else t2.B) t2.C t2.S = V.path
    rw [hPr, hA, hB, hC, hS, s.hEq]
    dsimp only [t1, phiFromSplit_thetaSplit]
    by_cases hA0 : s.A = []
    · simp only [hA0, ↓reduceIte, phiPath]
    · simp only [hA0, s.hBne, ↓reduceIte, phiPath]
  · funext j
    change (thetaFromSplit (phiFromSplit V s) t2).mark j = V.mark j
    dsimp only [thetaFromSplit]
    rw [hPr, hA, hB]
    dsimp only [t1, phiFromSplit_thetaSplit, phiFromSplit]
    by_cases hA0 : s.A = []
    · simp only [hA0, ↓reduceIte, List.length_nil, add_zero]
      by_cases h1 : j ≤ s.Pr.length
      · rw [if_pos h1, if_pos h1]
      · by_cases h2 : j = s.Pr.length + 1 + 1
        · rw [if_neg h1, if_pos h2, if_neg (by omega), h2]; omega
        · by_cases h3 : s.Pr.length + s.B.length + 5 ≤ j
          · rw [if_neg h1, if_neg h2, if_pos h3, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            congr 1; omega
          · rw [if_neg h1, if_neg h2, if_neg h3]
            exact (phiSplit_mark_zero_mid s j (by omega) (by simp [hA0]; omega) (by simp [hA0]; omega)).symm
    · simp only [if_neg hA0, if_neg s.hBne]
      by_cases h1 : j ≤ s.Pr.length
      · rw [if_pos h1, if_pos h1]
      · by_cases h2 : j = s.Pr.length + 1 + s.A.length + 1
        · rw [if_neg h1, if_pos h2, if_neg (by omega), if_pos trivial, h2]; omega
        · by_cases h3 : s.Pr.length + s.A.length + s.B.length + 5 ≤ j
          · rw [if_neg h1, if_neg h2, if_pos h3, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            congr 1; omega
          · rw [if_neg h1, if_neg h2, if_neg h3]
            exact (phiSplit_mark_zero_mid s j (by omega) (by omega) h2).symm

private lemma phiStep_thetaStep {n : ℕ} (V : VMSteadyPath n) (hM : 0 < vmTotalMark V)
    (hW : 0 < numW (thetaStep V hM).path) :
    phiStep (thetaStep V hM) hW = V := by
  let s := Classical.choice (exists_thetaSplit V hM)
  let p1 := thetaFromSplit_phiSplit V s
  let p2 := Classical.choice (exists_phiSplit (thetaFromSplit V s) hW)
  obtain ⟨hPr, hA, hB, hC, hS⟩ := phiSplit_unique p2 p1
  apply vmSteadyPath_ext
  · change thetaPath p2.Pr (if p2.A = [] then p2.B else p2.A) (if p2.A = [] then [] else p2.B) p2.C p2.S = V.path
    rw [hPr, hA, hB, hC, hS, s.hEq]
    dsimp only [p1, thetaFromSplit_phiSplit]
    by_cases hB0 : s.B = []
    · simp only [hB0, ↓reduceIte, thetaPath]
    · simp only [hB0, s.hAne, ↓reduceIte, thetaPath]
  · funext j
    change (phiFromSplit (thetaFromSplit V s) p2).mark j = V.mark j
    dsimp only [phiFromSplit]
    rw [hPr, hA, hB]
    dsimp only [p1, thetaFromSplit_phiSplit, thetaFromSplit]
    have hmp := s.hMark_pos
    by_cases hB0 : s.B = []
    · simp only [hB0, ↓reduceIte, List.length_nil, add_zero]
      by_cases h1 : j ≤ s.Pr.length
      · rw [if_pos h1, if_pos h1]
      · by_cases h2 : j = s.Pr.length + 1 + s.A.length
        · rw [if_neg h1, if_pos h2, if_neg (by omega), h2]; omega
        · by_cases h3 : s.Pr.length + s.A.length + 3 ≤ j
          · rw [if_neg h1, if_neg h2, if_pos h3, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            simp
          · rw [if_neg h1, if_neg h2, if_neg h3]
            exact (thetaSplit_mark_zero_mid s j (by omega) (by simp [hB0]; omega) h2).symm
    · simp only [if_neg hB0, if_neg s.hAne]
      by_cases h1 : j ≤ s.Pr.length
      · rw [if_pos h1, if_pos h1]
      · by_cases h2 : j = s.Pr.length + 1 + s.A.length
        · rw [if_neg h1, if_pos h2, if_neg (by omega), if_pos trivial, h2]; omega
        · by_cases h3 : s.Pr.length + s.A.length + s.B.length + 3 ≤ j
          · rw [if_neg h1, if_neg h2, if_pos h3, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            simp
          · rw [if_neg h1, if_neg h2, if_neg h3]
            exact (thetaSplit_mark_zero_mid s j (by omega) (by omega) h2).symm

/-- Iterated `φ` and `θ` (`m` steps). -/
private noncomputable def phiSteps {n : ℕ} : (m : ℕ) → (V : VMSteadyPath n) → m ≤ numW V.path → VMSteadyPath n
  | 0, V, _ => V
  | m + 1, V, h =>
    have hW : 0 < numW V.path := by omega
    phiSteps m (phiStep V hW) (by have := (phiStep_stats V hW).2.1; omega)

private noncomputable def thetaSteps {n : ℕ} : (m : ℕ) → (V : VMSteadyPath n) → m ≤ vmTotalMark V → VMSteadyPath n
  | 0, V, _ => V
  | m + 1, V, h =>
    have hM : 0 < vmTotalMark V := by omega
    thetaSteps m (thetaStep V hM) (by have := (thetaStep_stats V hM).1; omega)

private lemma phiSteps_stats {n : ℕ} : ∀ (m : ℕ) (V : VMSteadyPath n) (h : m ≤ numW V.path),
    vmTotalMark (phiSteps m V h) = vmTotalMark V + m ∧
    numW (phiSteps m V h).path + m = numW V.path ∧
    diagSteps (phiSteps m V h).path = diagSteps V.path ∧
    vmReturnsToMark (phiSteps m V h) = vmReturnsToMark V
  | 0, V, _ => ⟨by simp [phiSteps], by simp [phiSteps], rfl, rfl⟩
  | m + 1, V, h => by
    have hW : 0 < numW V.path := by omega
    have h1 := phiStep_stats V hW
    have h2 := phiSteps_stats m (phiStep V hW) (by omega)
    dsimp only [phiSteps]
    exact ⟨by omega, by omega, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

private lemma thetaSteps_stats {n : ℕ} : ∀ (m : ℕ) (V : VMSteadyPath n) (h : m ≤ vmTotalMark V),
    vmTotalMark (thetaSteps m V h) + m = vmTotalMark V ∧
    numW (thetaSteps m V h).path = numW V.path + m
  | 0, V, _ => ⟨by simp [thetaSteps], by simp [thetaSteps]⟩
  | m + 1, V, h => by
    have hM : 0 < vmTotalMark V := by omega
    have h1 := thetaStep_stats V hM
    have h2 := thetaSteps_stats m (thetaStep V hM) (by omega)
    dsimp only [thetaSteps]
    exact ⟨by omega, by omega⟩

private lemma thetaSteps_succ_outer {n : ℕ} : ∀ (m : ℕ) (V : VMSteadyPath n) (h : m + 1 ≤ vmTotalMark V),
    thetaSteps (m + 1) V h =
      thetaStep (thetaSteps m V (by omega)) (by have := (thetaSteps_stats m V (by omega)).1; omega)
  | 0, _, _ => rfl
  | m + 1, V, h => by
    dsimp only [thetaSteps]
    exact thetaSteps_succ_outer m (thetaStep V (by omega)) (by have := (thetaStep_stats V (by omega)).1; omega)

private lemma phiSteps_succ_outer {n : ℕ} : ∀ (m : ℕ) (V : VMSteadyPath n) (h : m + 1 ≤ numW V.path),
    phiSteps (m + 1) V h =
      phiStep (phiSteps m V (by omega)) (by have := (phiSteps_stats m V (by omega)).2.1; omega)
  | 0, _, _ => rfl
  | m + 1, V, h => by
    dsimp only [phiSteps]
    exact phiSteps_succ_outer m (phiStep V (by omega)) (by have := (phiStep_stats V (by omega)).2.1; omega)

private lemma thetaSteps_phiSteps {n : ℕ} : ∀ (m : ℕ) (V : VMSteadyPath n) (h : m ≤ numW V.path)
    (h' : m ≤ vmTotalMark (phiSteps m V h)),
    thetaSteps m (phiSteps m V h) h' = V
  | 0, _, _, _ => rfl
  | m + 1, V, h, h' => by
    rw [thetaSteps_succ_outer m (phiSteps (m + 1) V h) h']
    have hW : 0 < numW V.path := by omega
    have hinner : thetaSteps m (phiSteps (m + 1) V h) (by omega) = phiStep V hW := by
      dsimp only [phiSteps]
      exact thetaSteps_phiSteps m (phiStep V hW) (by have := (phiStep_stats V hW).2.1; omega) _
    have hstep : thetaStep (thetaSteps m (phiSteps (m + 1) V h) (by omega))
        (by have := (thetaSteps_stats m (phiSteps (m + 1) V h) (by omega)).1; omega) =
        thetaStep (phiStep V hW) (by have := (phiStep_stats V hW).1; omega) := by
      congr 1
    rw [hstep, thetaStep_phiStep]

private lemma phiSteps_thetaSteps {n : ℕ} : ∀ (m : ℕ) (V : VMSteadyPath n) (h : m ≤ vmTotalMark V)
    (h' : m ≤ numW (thetaSteps m V h).path),
    phiSteps m (thetaSteps m V h) h' = V
  | 0, _, _, _ => rfl
  | m + 1, V, h, h' => by
    rw [phiSteps_succ_outer m (thetaSteps (m + 1) V h) h']
    have hM : 0 < vmTotalMark V := by omega
    have hinner : phiSteps m (thetaSteps (m + 1) V h) (by omega) = thetaStep V hM := by
      dsimp only [thetaSteps]
      exact phiSteps_thetaSteps m (thetaStep V hM) (by have := (thetaStep_stats V hM).1; omega) _
    have hstep : phiStep (phiSteps m (thetaSteps (m + 1) V h) (by omega))
        (by have := (phiSteps_stats m (thetaSteps (m + 1) V h) (by omega)).2.1; omega) =
        phiStep (thetaStep V hM) (by have := (thetaStep_stats V hM).2; omega) := by
      congr 1
    rw [hstep, phiStep_thetaStep]

private lemma thetaSteps_congr {n : ℕ} {m₁ m₂ : ℕ} {V₁ V₂ : VMSteadyPath n}
    (hm : m₁ = m₂) (hV : V₁ = V₂) (h1 : m₁ ≤ vmTotalMark V₁) (h2 : m₂ ≤ vmTotalMark V₂) :
    thetaSteps m₁ V₁ h1 = thetaSteps m₂ V₂ h2 := by subst hm; subst hV; rfl

private lemma phiSteps_congr {n : ℕ} {m₁ m₂ : ℕ} {V₁ V₂ : VMSteadyPath n}
    (hm : m₁ = m₂) (hV : V₁ = V₂) (h1 : m₁ ≤ numW V₁.path) (h2 : m₂ ≤ numW V₂.path) :
    phiSteps m₁ V₁ h1 = phiSteps m₂ V₂ h2 := by subst hm; subst hV; rfl

private lemma vmDyckPath_ext {n : ℕ} {A B : VMDyckPath n} (hp : A.path = B.path) (hm : A.mark = B.mark) : A = B := by
  cases A; cases B; dsimp only at hp hm; subst hp; subst hm; rfl

/-- Theorem 21 of the paper: statistic-preserving bijection `SteadyPath n ≃ VMDyckPath n`! -/
private theorem steadyPath_equiv_vmDyckPath (n : ℕ) (_hn : 1 ≤ n) :
    ∃ Φ : SteadyPath n ≃ VMDyckPath n,
      (∀ P : SteadyPath n, totalMark (Φ P) = numW P.val) ∧
      (∀ P : SteadyPath n, diagSteps (Φ P).path = diagSteps P.val) ∧
      (∀ P : SteadyPath n, returnsToMark (Φ P) = returnsToAxis P.val) := by
  let toVM : SteadyPath n → VMDyckPath n := fun P =>
    let W := phiSteps (numW P.val) (vmOfSteady P) le_rfl
    { path := W.path
      isDyck := ⟨W.isSteady, by have h := (phiSteps_stats (numW P.val) (vmOfSteady P) le_rfl).2.1; change numW W.path + numW P.val = numW P.val at h; omega⟩
      mark := W.mark
      mark_zero_of_not_valley := W.mark_zero_of_not_valley
      mark_le_height := W.mark_le_height }
  let ofVM : VMDyckPath n → SteadyPath n := fun V =>
    let W := thetaSteps (totalMark V) (vmOfVMDyck V) le_rfl
    ⟨W.path, W.isSteady⟩
  have hvm_to : ∀ P : SteadyPath n, vmOfVMDyck (toVM P) = phiSteps (numW P.val) (vmOfSteady P) le_rfl :=
    fun _ => vmSteadyPath_ext rfl rfl
  have hvm_of : ∀ V : VMDyckPath n, vmOfSteady (ofVM V) = thetaSteps (totalMark V) (vmOfVMDyck V) le_rfl := fun V => by
    refine vmSteadyPath_ext rfl ?_
    funext k
    have htot0 : vmTotalMark (thetaSteps (totalMark V) (vmOfVMDyck V) le_rfl) = 0 := by
      have := (thetaSteps_stats (totalMark V) (vmOfVMDyck V) le_rfl).1
      change _ + totalMark V = totalMark V at this; omega
    by_cases hlt : k < (thetaSteps (totalMark V) (vmOfVMDyck V) le_rfl).path.length
    · have hk0 : (thetaSteps (totalMark V) (vmOfVMDyck V) le_rfl).mark k = 0 := by
        unfold vmTotalMark at htot0
        exact (Finset.sum_eq_zero_iff.mp htot0) k (Finset.mem_range.mpr hlt)
      exact hk0.symm
    · exact ((thetaSteps (totalMark V) (vmOfVMDyck V) le_rfl).mark_zero_of_not_valley k (fun hv => hlt hv.2.1)).symm
  have htot_to : ∀ P : SteadyPath n, totalMark (toVM P) = numW P.val := fun P => by
    have h := (phiSteps_stats (numW P.val) (vmOfSteady P) le_rfl).1
    have h0 : vmTotalMark (vmOfSteady P) = 0 := by simp [vmTotalMark, vmOfSteady]
    change vmTotalMark (phiSteps (numW P.val) (vmOfSteady P) le_rfl) = numW P.val
    omega
  have hnumW_of : ∀ V : VMDyckPath n, numW (ofVM V).val = totalMark V := fun V => by
    have h := (thetaSteps_stats (totalMark V) (vmOfVMDyck V) le_rfl).2
    have h0 : numW (vmOfVMDyck V).path = 0 := V.isDyck.2
    change numW (thetaSteps (totalMark V) (vmOfVMDyck V) le_rfl).path = totalMark V
    omega
  refine ⟨{ toFun := toVM
            invFun := ofVM
            left_inv := fun P => by
              apply Subtype.ext
              have hle : numW P.val ≤ vmTotalMark (phiSteps (numW P.val) (vmOfSteady P) le_rfl) := by
                have := (phiSteps_stats (numW P.val) (vmOfSteady P) le_rfl).1; omega
              have h2 : thetaSteps (totalMark (toVM P)) (vmOfVMDyck (toVM P)) le_rfl = vmOfSteady P :=
                (thetaSteps_congr (htot_to P) (hvm_to P) le_rfl hle).trans
                  (thetaSteps_phiSteps (numW P.val) (vmOfSteady P) le_rfl hle)
              exact congrArg VMSteadyPath.path h2
            right_inv := fun V => by
              have hle : totalMark V ≤ numW (thetaSteps (totalMark V) (vmOfVMDyck V) le_rfl).path := by
                have := (thetaSteps_stats (totalMark V) (vmOfVMDyck V) le_rfl).2; omega
              have h2 : phiSteps (numW (ofVM V).val) (vmOfSteady (ofVM V)) le_rfl = vmOfVMDyck V :=
                (phiSteps_congr (hnumW_of V) (hvm_of V) le_rfl hle).trans
                  (phiSteps_thetaSteps (totalMark V) (vmOfVMDyck V) le_rfl hle)
              exact vmDyckPath_ext (congrArg VMSteadyPath.path h2) (congrArg VMSteadyPath.mark h2) },
    htot_to,
    fun P => (phiSteps_stats (numW P.val) (vmOfSteady P) le_rfl).2.2.1,
    fun P => ((phiSteps_stats (numW P.val) (vmOfSteady P) le_rfl).2.2.2).trans (vmReturnsToMark_ofSteady P)⟩

/-! ### Final Assembly of All 17 Conjuncts of `OMA.S_arxiv_1808_04114.main` -/

theorem main_proof : type_of% @OMA.S_arxiv_1808_04114.main :=
  ⟨hierarchy,
   catInvSeq_grows_ruleCat,
   catInvSeq_grows_ruleCat2,
   card_catInvSeq,
   catInvSeq_equiv_avCatPerm,
   threeCross_grows_rule3Cros,
   baxInvSeq_grows_ruleBax,
   semiBax_grows_ruleSemi,
   pCatInvSeq_grows_rulePCat,
   card_pCatInvSeq_zeros,
   card_pCatInvSeq,
   av1234_grows_rule1234,
   steadyPath_grows_ruleSteady,
   ruleCount_ruleSteady_eq_rule1234,
   steadyPath_equiv_av1342,
   steadyPath_equiv_vmDyckPath,
   card_vmDyckPath⟩

end OMA.P_arxiv_1808_04114

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_04114.main :=
  OMA.P_arxiv_1808_04114.main_proof
