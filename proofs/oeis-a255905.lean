import OMAStatements.S_oeis_a255905

namespace OMA.Proof_oeis_a255905

open OMA.S_oeis_a255905

/-! ## Part A: Combinatorial alternating-sum identity for `secant` -/

lemma altList_add_two (i : ℕ) (l : List ℕ) : altList (i + 2) l = altList i l := by
  induction l generalizing i with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u =>
      simp only [altList, Nat.add_mod_right]
      congr 1
      exact ih (i + 1)

lemma altList_map_orderIso {m N : ℕ} {S : Finset (Fin N)} (hS : S.card = m)
    (i : ℕ) (l : List (Fin m)) :
    altList i (l.map fun x => (S.orderIsoOfFin hS x).val.val) = altList i (l.map Fin.val) := by
  induction l generalizing i with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u =>
      simp only [List.map_cons, altList]
      have hba : ((S.orderIsoOfFin hS b).val.val < (S.orderIsoOfFin hS a).val.val) ↔ (b.val < a.val) :=
        (S.orderIsoOfFin hS).lt_iff_lt (x := b) (y := a)
      have hab : ((S.orderIsoOfFin hS a).val.val < (S.orderIsoOfFin hS b).val.val) ↔ (a.val < b.val) :=
        (S.orderIsoOfFin hS).lt_iff_lt (x := a) (y := b)
      congr 1
      · by_cases h : i % 2 = 0
        · rw [if_pos h, if_pos h, decide_eq_decide]; exact hba
        · rw [if_neg h, if_neg h, decide_eq_decide]; exact hab
      · exact ih (i + 1)

noncomputable def allLists (n : ℕ) : Finset (List (Fin (2 * n))) :=
  (Finset.range (2 * n + 1)).biUnion fun k =>
    (Finset.univ : Finset (Fin k → Fin (2 * n))).image List.ofFn

lemma mem_allLists_of_nodup {n : ℕ} {B : List (Fin (2 * n))} (hB : B.Nodup) :
    B ∈ allLists n := by
  rw [allLists, Finset.mem_biUnion]
  refine ⟨B.length, Finset.mem_range.mpr ?_, Finset.mem_image.mpr ?_⟩
  · have h1 : B.length = B.toFinset.card := (List.toFinset_card_of_nodup hB).symm
    have h2 : B.toFinset.card ≤ Fintype.card (Fin (2 * n)) := Finset.card_le_univ _
    simp only [Fintype.card_fin] at h2
    omega
  · refine ⟨fun i => B[i.val], Finset.mem_univ _, List.ofFn_getElem⟩

def StatePred (n : ℕ) (p : Finset (Fin (2 * n)) × List (Fin (2 * n))) : Prop :=
  p.1.card % 2 = 0 ∧ p.2.Nodup ∧ Disjoint p.1 p.2.toFinset ∧
  p.1 ∪ p.2.toFinset = Finset.univ ∧ altList 0 (p.2.map Fin.val) = true

noncomputable def StateSet (n : ℕ) : Finset (Finset (Fin (2 * n)) × List (Fin (2 * n))) :=
  letI := Classical.propDecidable
  (Finset.univ ×ˢ allLists n).filter (StatePred n)

lemma mem_StateSet {n : ℕ} {p : Finset (Fin (2 * n)) × List (Fin (2 * n))} :
    p ∈ StateSet n ↔ StatePred n p := by
  classical
  simp only [StateSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨mem_allLists_of_nodup h.2.1, h⟩⟩

lemma card_add_length_eq {n : ℕ} {p : Finset (Fin (2 * n)) × List (Fin (2 * n))}
    (hp : StatePred n p) : p.1.card + p.2.length = 2 * n := by
  rcases hp with ⟨_, hnodup, hdisj, hunion, _⟩
  have h1 : (p.1 ∪ p.2.toFinset).card = p.1.card + p.2.toFinset.card :=
    Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, List.toFinset_card_of_nodup hnodup] at h1
  omega

lemma list_length_even {n : ℕ} {p : Finset (Fin (2 * n)) × List (Fin (2 * n))}
    (hp : StatePred n p) : p.2.length % 2 = 0 := by
  have h := card_add_length_eq hp
  have h1 := hp.1
  omega

def phi (n : ℕ) (p : Finset (Fin (2 * n)) × List (Fin (2 * n))) :
    Finset (Fin (2 * n)) × List (Fin (2 * n)) :=
  match p.1.sort (· ≤ ·), p.2 with
  | a₀ :: a₁ :: _, [] => ((p.1.erase a₀).erase a₁, a₁ :: a₀ :: [])
  | a₀ :: a₁ :: _, b₀ :: b₁ :: rest =>
    if a₀ < b₀ then ((p.1.erase a₀).erase a₁, a₁ :: a₀ :: b₀ :: b₁ :: rest)
    else (insert b₁ (insert b₀ p.1), rest)
  | _, b₀ :: b₁ :: rest => (insert b₁ (insert b₀ p.1), rest)
  | _, _ => p

lemma finset_pairwise_lt_sort {N : ℕ} (A : Finset (Fin N)) :
    (A.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (A.sort (· ≤ ·)).Pairwise (· ≤ ·) := A.pairwise_sort (· ≤ ·)
  have hnd : (A.sort (· ≤ ·)).Pairwise (· ≠ ·) := A.sort_nodup (· ≤ ·)
  exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2

lemma sort_pair_props {N : ℕ} {A : Finset (Fin N)} {a₀ a₁ : Fin N} {r : List (Fin N)}
    (hs : A.sort (· ≤ ·) = a₀ :: a₁ :: r) :
    a₀ < a₁ ∧ a₀ ∈ A ∧ a₁ ∈ A ∧ (∀ x ∈ A, a₀ ≤ x) ∧
    (∀ x ∈ (A.erase a₀).erase a₁, a₁ < x) := by
  have hp : (A.sort (· ≤ ·)).Pairwise (· < ·) := finset_pairwise_lt_sort A
  rw [hs] at hp
  rcases List.pairwise_cons.mp hp with ⟨h0, hp1⟩
  rcases List.pairwise_cons.mp hp1 with ⟨h1, _⟩
  have ha01 : a₀ < a₁ := h0 a₁ (by simp)
  have ha0 : a₀ ∈ A := (A.mem_sort (· ≤ ·)).mp (by simp [hs])
  have ha1 : a₁ ∈ A := (A.mem_sort (· ≤ ·)).mp (by simp [hs])
  have hmin : ∀ x ∈ A, a₀ ≤ x := by
    intro x hx
    have hx' : x ∈ a₀ :: a₁ :: r := by rw [← hs]; exact (A.mem_sort (· ≤ ·)).mpr hx
    rcases List.mem_cons.mp hx' with rfl | hx'
    · exact le_rfl
    · exact (h0 x hx').le
  have hmin2 : ∀ x ∈ (A.erase a₀).erase a₁, a₁ < x := by
    intro x hx
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    rcases hx with ⟨hx1, hx0, hxA⟩
    have hx' : x ∈ a₀ :: a₁ :: r := by rw [← hs]; exact (A.mem_sort (· ≤ ·)).mpr hxA
    rcases List.mem_cons.mp hx' with h | hx'
    · exact absurd h hx0
    · rcases List.mem_cons.mp hx' with h | hx'
      · exact absurd h hx1
      · exact h1 x hx'
  exact ⟨ha01, ha0, ha1, hmin, hmin2⟩

lemma sort_insert_two {N : ℕ} {A : Finset (Fin N)} {b₀ b₁ : Fin N}
    (hb : b₁ < b₀) (hA : ∀ x ∈ A, b₀ < x) :
    ∃ r, (insert b₁ (insert b₀ A)).sort (· ≤ ·) = b₁ :: b₀ :: r := by
  set A' := insert b₁ (insert b₀ A)
  have hb1_not : b₁ ∉ insert b₀ A := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hb.ne, fun h => (hb.trans (hA b₁ h)).ne rfl⟩
  have hb0_not : b₀ ∉ A := fun h => (hA b₀ h).ne rfl
  have hcard : 2 ≤ A'.card := by
    rw [Finset.card_insert_of_notMem hb1_not, Finset.card_insert_of_notMem hb0_not]
    omega
  have hlen : 2 ≤ (A'.sort (· ≤ ·)).length := by simpa [Finset.length_sort] using hcard
  rcases hsort : A'.sort (· ≤ ·) with _ | ⟨x, r0⟩
  · simp [hsort] at hlen
  · rcases r0 with _ | ⟨y, r⟩
    · simp [hsort] at hlen
    · refine ⟨r, ?_⟩
      have hp : (A'.sort (· ≤ ·)).Pairwise (· < ·) := finset_pairwise_lt_sort A'
      rw [hsort] at hp
      rcases List.pairwise_cons.mp hp with ⟨hx, hp1⟩
      rcases List.pairwise_cons.mp hp1 with ⟨hy, _⟩
      have hmem : ∀ z, z ∈ A' ↔ z = x ∨ z = y ∨ z ∈ r := by
        intro z
        rw [← A'.mem_sort (· ≤ ·), hsort]
        simp
      have hx_le : ∀ z ∈ A', x ≤ z := by
        intro z hz
        rcases (hmem z).mp hz with rfl | hzy | hz
        · exact le_rfl
        · rw [hzy]; exact (hx y (by simp)).le
        · exact (hx z (by simp [hz])).le
      have hb1_mem : b₁ ∈ A' := Finset.mem_insert_self _ _
      have hb0_mem : b₀ ∈ A' := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hx_eq : x = b₁ := by
        apply le_antisymm (hx_le b₁ hb1_mem)
        have hxA : x ∈ A' := (A'.mem_sort (· ≤ ·)).mp (by simp [hsort])
        rcases Finset.mem_insert.mp hxA with rfl | hx1
        · exact le_rfl
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact hb.le
          · exact (hb.trans (hA x hx2)).le
      subst hx_eq
      have hy_mem : y ∈ insert b₀ A := by
        have hyA : y ∈ A' := (A'.mem_sort (· ≤ ·)).mp (by simp [hsort])
        rcases Finset.mem_insert.mp hyA with rfl | hy1
        · exfalso; exact (hx y (by simp)).ne rfl
        · exact hy1
      have hy_eq : y = b₀ := by
        apply le_antisymm
        · rcases (hmem b₀).mp hb0_mem with h | h | h
          · exfalso; exact hb.ne h.symm
          · exact h.symm.le
          · exact (hy b₀ h).le
        · rcases Finset.mem_insert.mp hy_mem with rfl | hy2
          · exact le_rfl
          · exact (hA y hy2).le
      subst hy_eq
      rfl

lemma altList_zero_cons_cons {a b : ℕ} {t : List ℕ} :
    altList 0 (a :: b :: t) = true ↔
      b < a ∧ (t = [] ∨ ∃ c u, t = c :: u ∧ b < c ∧ altList 0 (c :: u) = true) := by
  simp only [altList, Nat.zero_mod, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hba, h1⟩
    refine ⟨hba, ?_⟩
    cases t with
    | nil => exact Or.inl rfl
    | cons c u =>
      right
      refine ⟨c, u, rfl, ?_⟩
      unfold altList at h1
      simp only [Nat.zero_add, Nat.mod_succ, one_ne_zero, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at h1
      rw [altList_add_two] at h1
      exact h1
  · rintro ⟨hba, rfl | ⟨c, u, rfl, hbc, hu⟩⟩
    · exact ⟨hba, rfl⟩
    · refine ⟨hba, ?_⟩
      unfold altList
      simp only [Nat.zero_add, Nat.mod_succ, one_ne_zero, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq]
      rw [altList_add_two]
      exact ⟨hbc, hu⟩

lemma phi_mem_and_invol {n : ℕ} (hn : 1 ≤ n) {p : Finset (Fin (2 * n)) × List (Fin (2 * n))}
    (hp : StatePred n p) :
    StatePred n (phi n p) ∧ phi n (phi n p) = p ∧ (phi n p).1.card ≠ p.1.card ∧
    ((phi n p).1.card / 2) % 2 ≠ (p.1.card / 2) % 2 := by
  have hlen_even := list_length_even hp
  have hsum := card_add_length_eq hp
  rcases hp with ⟨hcard_even, hnodup, hdisj, hunion, halt⟩
  have hlenA : (p.1.sort (· ≤ ·)).length = p.1.card := Finset.length_sort _
  rcases hA : p.1.sort (· ≤ ·) with _ | ⟨a₀, rA0⟩
  · -- p.1 = ∅
    have hp1_empty : p.1 = ∅ := by
      rw [← Finset.card_eq_zero, ← hlenA, hA]; rfl
    rcases hB : p.2 with _ | ⟨b₀, rB0⟩
    · exfalso; rw [hp1_empty, hB] at hsum; simp at hsum; omega
    · rcases rB0 with _ | ⟨b₁, rest⟩
      · exfalso; simp [hB] at hlen_even
      · have hphi : phi n p = (insert b₁ (insert b₀ p.1), rest) := by
          simp [phi, hA, hB]
        rw [hB] at hnodup hdisj hunion halt hlen_even
        have hrest_even : rest.length % 2 = 0 := by simp at hlen_even; omega
        simp only [List.map_cons, altList_zero_cons_cons, Fin.val_fin_lt] at halt
        rcases halt with ⟨hb10, hrest⟩
        have hb0_ne_b1 : b₀ ≠ b₁ := hb10.ne'
        have hb1_not : b₁ ∉ insert b₀ p.1 := by simp [hp1_empty, hb0_ne_b1.symm]
        have hb0_not : b₀ ∉ p.1 := by simp [hp1_empty]
        have hA'_empty : ∀ x ∈ p.1, b₀ < x := by simp [hp1_empty]
        obtain ⟨r', hsort'⟩ := sort_insert_two hb10 hA'_empty
        have hnodup_rest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).2
        have hb0_not_rest : b₀ ∉ rest :=
          (List.nodup_cons.mp hnodup).1 |> fun h => fun hm => h (List.mem_cons_of_mem _ hm)
        have hb1_not_rest : b₁ ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
        have hdisj' : Disjoint (insert b₁ (insert b₀ p.1)) rest.toFinset := by
          rw [Finset.disjoint_left]
          intro x hx hxrest
          rw [List.mem_toFinset] at hxrest
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hb1_not_rest hxrest
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hb0_not_rest hxrest
            · exact Finset.disjoint_left.mp hdisj hx (by simp [hxrest])
        have hunion' : insert b₁ (insert b₀ p.1) ∪ rest.toFinset = Finset.univ := by
          rw [← hunion]
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
          tauto
        have halt' : altList 0 (rest.map Fin.val) = true := by
          rcases hrest with hnil | ⟨c, u, hcu, _, hu⟩
          · have hnil' : rest = [] := List.map_eq_nil_iff.mp hnil
            rw [hnil']; rfl
          · rw [← hcu] at hu; exact hu
        have hcard' : (phi n p).1.card = p.1.card + 2 := by
          rw [hphi, Finset.card_insert_of_notMem hb1_not, Finset.card_insert_of_notMem hb0_not]
        have hp' : StatePred n (phi n p) := by
          rw [hphi]
          refine ⟨?_, hnodup_rest, hdisj', hunion', halt'⟩
          rw [Finset.card_insert_of_notMem hb1_not, Finset.card_insert_of_notMem hb0_not]
          omega
        refine ⟨hp', ?_, by rw [hcard']; omega, by rw [hcard']; omega⟩
        rw [hphi]
        rcases hrest with hnil | ⟨c, u, hcu, hb1c, _⟩
        · have hnil' : rest = [] := List.map_eq_nil_iff.mp hnil
          rw [hnil']
          simp only [phi, hsort']
          ext1
          · simp [Finset.erase_insert hb1_not, Finset.erase_insert hb0_not]
          · rw [hB, hnil']
        · rcases rest with _ | ⟨c', u'⟩
          · simp at hcu
          · rcases u' with _ | ⟨d', u''⟩
            · exfalso; simp at hrest_even
            · simp only [List.map_cons, List.cons.injEq] at hcu
              rcases hcu with ⟨hc_eq, _⟩
              have hb1c' : b₁ < c' := Fin.lt_def.mpr (hc_eq ▸ hb1c)
              simp only [phi, hsort', hb1c', ↓reduceIte]
              ext1
              · simp [Finset.erase_insert hb1_not, Finset.erase_insert hb0_not]
              · exact hB.symm
  · rcases rA0 with _ | ⟨a₁, rA⟩
    · exfalso; rw [← hlenA, hA] at hcard_even; simp at hcard_even
    · obtain ⟨ha01, ha0, ha1, ha_min, ha_min2⟩ := sort_pair_props hA
      have hcard_ge2 : 2 ≤ p.1.card := by rw [← hlenA, hA]; simp
      rcases hB : p.2 with _ | ⟨b₀, rB0⟩
      · -- B = []
        have hphi : phi n p = ((p.1.erase a₀).erase a₁, a₁ :: a₀ :: []) := by
          simp [phi, hA, hB]
        have ha1_in_erase : a₁ ∈ p.1.erase a₀ := Finset.mem_erase.mpr ⟨ha01.ne', ha1⟩
        have hcard' : ((p.1.erase a₀).erase a₁).card = p.1.card - 2 := by
          rw [Finset.card_erase_of_mem ha1_in_erase, Finset.card_erase_of_mem ha0]
          omega
        have hcard_phi : (phi n p).1.card = p.1.card - 2 := by rw [hphi]; exact hcard'
        have hnodup' : ([a₁, a₀] : List (Fin (2 * n))).Nodup := by simp [ha01.ne']
        have hdisj' : Disjoint ((p.1.erase a₀).erase a₁) ([a₁, a₀] : List (Fin (2 * n))).toFinset := by
          rw [Finset.disjoint_left]
          intro x hx hxlist
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
            Finset.notMem_empty, or_false] at hxlist
          rcases hxlist with rfl | rfl <;> tauto
        have hunion' : (p.1.erase a₀).erase a₁ ∪ ([a₁, a₀] : List (Fin (2 * n))).toFinset = Finset.univ := by
          rw [hB] at hunion
          simp only [List.toFinset_nil, Finset.union_empty] at hunion
          rw [← hunion]
          ext x
          simp only [Finset.mem_union, Finset.mem_erase, List.toFinset_cons, List.toFinset_nil,
            Finset.mem_insert, Finset.notMem_empty, or_false]
          constructor
          · rintro (⟨_, _, hx⟩ | rfl | rfl) <;> assumption
          · intro hx
            by_cases h1 : x = a₁
            · right; left; exact h1
            · by_cases h0 : x = a₀
              · right; right; exact h0
              · left; exact ⟨h1, h0, hx⟩
        have halt' : altList 0 (([a₁, a₀] : List (Fin (2 * n))).map Fin.val) = true := by
          simp [altList, Fin.lt_def.mp ha01]
        have hp' : StatePred n (phi n p) := by
          rw [hphi]
          exact ⟨by dsimp only; omega, hnodup', hdisj', hunion', halt'⟩
        refine ⟨hp', ?_, by rw [hcard_phi]; omega, by rw [hcard_phi]; omega⟩
        rw [hphi]
        rcases hsort' : ((p.1.erase a₀).erase a₁).sort (· ≤ ·) with _ | ⟨x, r0'⟩
        · simp only [phi, hsort']
          ext1
          · ext z
            simp only [Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro (rfl | rfl | ⟨_, _, hz⟩) <;> assumption
            · intro hz; by_cases z = a₀ <;> by_cases z = a₁ <;> tauto
          · exact hB.symm
        · rcases r0' with _ | ⟨y, r'⟩
          · exfalso
            have h1 : (((p.1.erase a₀).erase a₁).sort (· ≤ ·)).length = ((p.1.erase a₀).erase a₁).card :=
              Finset.length_sort _
            rw [hsort', hcard'] at h1
            simp only [List.length_cons, List.length_nil] at h1
            omega
          · have hx_in : x ∈ (p.1.erase a₀).erase a₁ :=
              (((p.1.erase a₀).erase a₁).mem_sort (· ≤ ·)).mp (by simp [hsort'])
            have ha1_lt_x : a₁ < x := ha_min2 x hx_in
            have hnot : ¬ (x < a₁) := by omega
            simp only [phi, hsort', hnot, ↓reduceIte]
            ext1
            · ext z
              simp only [Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro (rfl | rfl | ⟨_, _, hz⟩) <;> assumption
              · intro hz; by_cases z = a₀ <;> by_cases z = a₁ <;> tauto
            · exact hB.symm
      · rcases rB0 with _ | ⟨b₁, rest⟩
        · exfalso; simp [hB] at hlen_even
        · -- B = b₀ :: b₁ :: rest, A = a₀ :: a₁ :: rA
          rw [hB] at hnodup hdisj hunion halt hlen_even
          have hrest_even : rest.length % 2 = 0 := by simp at hlen_even; omega
          by_cases hcmp : a₀ < b₀
          · have hphi : phi n p = ((p.1.erase a₀).erase a₁, a₁ :: a₀ :: b₀ :: b₁ :: rest) := by
              simp [phi, hA, hB, hcmp]
            have ha1_in_erase : a₁ ∈ p.1.erase a₀ := Finset.mem_erase.mpr ⟨ha01.ne', ha1⟩
            have hcard' : ((p.1.erase a₀).erase a₁).card = p.1.card - 2 := by
              rw [Finset.card_erase_of_mem ha1_in_erase, Finset.card_erase_of_mem ha0]
              omega
            have hcard_phi : (phi n p).1.card = p.1.card - 2 := by rw [hphi]; exact hcard'
            have ha0_not_B : a₀ ∉ b₀ :: b₁ :: rest := fun hm =>
              Finset.disjoint_left.mp hdisj ha0 (List.mem_toFinset.mpr hm)
            have ha1_not_B : a₁ ∉ b₀ :: b₁ :: rest := fun hm =>
              Finset.disjoint_left.mp hdisj ha1 (List.mem_toFinset.mpr hm)
            have hnodup' : (a₁ :: a₀ :: b₀ :: b₁ :: rest).Nodup := by
              rw [List.nodup_cons, List.nodup_cons]
              refine ⟨?_, ha0_not_B, hnodup⟩
              simp [ha01.ne', ha1_not_B]
            have hdisj' : Disjoint ((p.1.erase a₀).erase a₁) (a₁ :: a₀ :: b₀ :: b₁ :: rest).toFinset := by
              rw [Finset.disjoint_left]
              intro x hx hxlist
              rw [Finset.mem_erase, Finset.mem_erase] at hx
              simp only [List.toFinset_cons, Finset.mem_insert] at hxlist
              rcases hxlist with rfl | rfl | hxlist
              · exact hx.1 rfl
              · exact hx.2.1 rfl
              · exact Finset.disjoint_left.mp hdisj hx.2.2 (by simpa [List.mem_toFinset] using hxlist)
            have hunion' : (p.1.erase a₀).erase a₁ ∪ (a₁ :: a₀ :: b₀ :: b₁ :: rest).toFinset = Finset.univ := by
              rw [← hunion]
              ext x
              simp only [Finset.mem_union, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert,
                List.mem_toFinset]
              constructor
              · rintro (⟨_, _, hx⟩ | rfl | rfl | rfl | rfl | hx)
                · left; exact hx
                · left; exact ha1
                · left; exact ha0
                · right; left; rfl
                · right; right; left; rfl
                · right; right; right; exact hx
              · rintro (hx | rfl | rfl | hx)
                · by_cases h1 : x = a₁
                  · right; left; exact h1
                  · by_cases h0 : x = a₀
                    · right; right; left; exact h0
                    · left; exact ⟨h1, h0, hx⟩
                · right; right; right; left; rfl
                · right; right; right; right; left; rfl
                · right; right; right; right; right; exact hx
            have halt' : altList 0 ((a₁ :: a₀ :: b₀ :: b₁ :: rest).map Fin.val) = true := by
              rw [List.map_cons, List.map_cons, altList_zero_cons_cons]
              refine ⟨Fin.lt_def.mp ha01, Or.inr ⟨b₀.val, (b₁ :: rest).map Fin.val, by simp, Fin.lt_def.mp hcmp, ?_⟩⟩
              simpa using halt
            have hp' : StatePred n (phi n p) := by
              rw [hphi]
              exact ⟨by dsimp only; omega, hnodup', hdisj', hunion', halt'⟩
            refine ⟨hp', ?_, by rw [hcard_phi]; omega, by rw [hcard_phi]; omega⟩
            rw [hphi]
            rcases hsort' : ((p.1.erase a₀).erase a₁).sort (· ≤ ·) with _ | ⟨x, r0'⟩
            · simp only [phi, hsort']
              ext1
              · ext z
                simp only [Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro (rfl | rfl | ⟨_, _, hz⟩) <;> assumption
                · intro hz; by_cases z = a₀ <;> by_cases z = a₁ <;> tauto
              · exact hB.symm
            · rcases r0' with _ | ⟨y, r'⟩
              · exfalso
                have h1 : (((p.1.erase a₀).erase a₁).sort (· ≤ ·)).length = ((p.1.erase a₀).erase a₁).card :=
                  Finset.length_sort _
                rw [hsort', hcard'] at h1
                simp only [List.length_cons, List.length_nil] at h1
                omega
              · have hx_in : x ∈ (p.1.erase a₀).erase a₁ :=
                  (((p.1.erase a₀).erase a₁).mem_sort (· ≤ ·)).mp (by simp [hsort'])
                have ha1_lt_x : a₁ < x := ha_min2 x hx_in
                have hnot : ¬ (x < a₁) := by omega
                simp only [phi, hsort', hnot, ↓reduceIte]
                ext1
                · ext z
                  simp only [Finset.mem_insert, Finset.mem_erase]
                  constructor
                  · rintro (rfl | rfl | ⟨_, _, hz⟩) <;> assumption
                  · intro hz; by_cases z = a₀ <;> by_cases z = a₁ <;> tauto
                · exact hB.symm
          · have hphi : phi n p = (insert b₁ (insert b₀ p.1), rest) := by
              simp [phi, hA, hB, hcmp]
            have hb0_not : b₀ ∉ p.1 := fun hm =>
              Finset.disjoint_left.mp hdisj hm (List.mem_toFinset.mpr (by simp))
            have hb0_lt_a0 : b₀ < a₀ := by
              have : b₀ ≠ a₀ := fun h => hb0_not (h ▸ ha0)
              omega
            have hA_gt : ∀ x ∈ p.1, b₀ < x := fun x hx => lt_of_lt_of_le hb0_lt_a0 (ha_min x hx)
            simp only [List.map_cons, altList_zero_cons_cons, Fin.val_fin_lt] at halt
            rcases halt with ⟨hb10, hrest⟩
            have hb1_not : b₁ ∉ insert b₀ p.1 := by
              simp only [Finset.mem_insert, not_or]
              exact ⟨hb10.ne, fun h => (hb10.trans (hA_gt b₁ h)).ne rfl⟩
            obtain ⟨r', hsort'⟩ := sort_insert_two hb10 hA_gt
            have hnodup_rest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).2
            have hb0_not_rest : b₀ ∉ rest :=
              (List.nodup_cons.mp hnodup).1 |> fun h => fun hm => h (List.mem_cons_of_mem _ hm)
            have hb1_not_rest : b₁ ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
            have hdisj' : Disjoint (insert b₁ (insert b₀ p.1)) rest.toFinset := by
              rw [Finset.disjoint_left]
              intro x hx hxrest
              rw [List.mem_toFinset] at hxrest
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact hb1_not_rest hxrest
              · rcases Finset.mem_insert.mp hx with rfl | hx
                · exact hb0_not_rest hxrest
                · exact Finset.disjoint_left.mp hdisj hx (by simp [hxrest])
            have hunion' : insert b₁ (insert b₀ p.1) ∪ rest.toFinset = Finset.univ := by
              rw [← hunion]
              ext x
              simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
              tauto
            have halt' : altList 0 (rest.map Fin.val) = true := by
              rcases hrest with hnil | ⟨c, u, hcu, _, hu⟩
              · have hnil' : rest = [] := List.map_eq_nil_iff.mp hnil
                rw [hnil']; rfl
              · rw [← hcu] at hu; exact hu
            have hcard' : (phi n p).1.card = p.1.card + 2 := by
              rw [hphi, Finset.card_insert_of_notMem hb1_not, Finset.card_insert_of_notMem hb0_not]
            have hp' : StatePred n (phi n p) := by
              rw [hphi]
              refine ⟨?_, hnodup_rest, hdisj', hunion', halt'⟩
              rw [Finset.card_insert_of_notMem hb1_not, Finset.card_insert_of_notMem hb0_not]
              omega
            refine ⟨hp', ?_, by rw [hcard']; omega, by rw [hcard']; omega⟩
            rw [hphi]
            rcases hrest with hnil | ⟨c, u, hcu, hb1c, _⟩
            · have hnil' : rest = [] := List.map_eq_nil_iff.mp hnil
              rw [hnil']
              simp only [phi, hsort']
              ext1
              · simp [Finset.erase_insert hb1_not, Finset.erase_insert hb0_not]
              · rw [hB, hnil']
            · rcases rest with _ | ⟨c', u'⟩
              · simp at hcu
              · rcases u' with _ | ⟨d', u''⟩
                · exfalso; simp at hrest_even
                · simp only [List.map_cons, List.cons.injEq] at hcu
                  rcases hcu with ⟨hc_eq, _⟩
                  have hb1c' : b₁ < c' := Fin.lt_def.mpr (hc_eq ▸ hb1c)
                  simp only [phi, hsort', hb1c', ↓reduceIte]
                  ext1
                  · simp [Finset.erase_insert hb1_not, Finset.erase_insert hb0_not]
                  · exact hB.symm

lemma neg_one_pow_mod_two (m : ℕ) : (-1 : ℤ) ^ m = if m % 2 = 0 then 1 else -1 := by
  rw [← Nat.div_add_mod m 2, pow_add, pow_mul]
  norm_num
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]

lemma sum_StateSet_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ StateSet n, (-1 : ℤ) ^ (p.1.card / 2) = 0 := by
  have hsum : ∑ p ∈ StateSet n, (-1 : ℤ) ^ (p.1.card / 2) =
      ∑ p ∈ StateSet n, (-1 : ℤ) ^ ((phi n p).1.card / 2) := by
    refine Finset.sum_bij (fun p _ => phi n p) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_StateSet] at hp ⊢
      exact (phi_mem_and_invol hn hp).1
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [mem_StateSet] at hp₁ hp₂
      have h1 := (phi_mem_and_invol hn hp₁).2.1
      have h2 := (phi_mem_and_invol hn hp₂).2.1
      rw [← h1, heq, h2]
    · intro q hq
      rw [mem_StateSet] at hq
      have hq' := phi_mem_and_invol hn hq
      exact ⟨phi n q, mem_StateSet.mpr hq'.1, hq'.2.1⟩
    · intro p hp
      rw [mem_StateSet] at hp
      rw [(phi_mem_and_invol hn hp).2.1]
  have hneg : ∑ p ∈ StateSet n, (-1 : ℤ) ^ ((phi n p).1.card / 2) =
      - ∑ p ∈ StateSet n, (-1 : ℤ) ^ (p.1.card / 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [mem_StateSet] at hp
    have hpar := (phi_mem_and_invol hn hp).2.2.2
    rw [neg_one_pow_mod_two, neg_one_pow_mod_two]
    rcases Nat.mod_two_eq_zero_or_one (p.1.card / 2) with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one ((phi n p).1.card / 2) with h' | h' <;>
      simp_all
  omega

lemma fiber_card_eq {n k : ℕ} (hk : k ≤ n) (A : Finset (Fin (2 * n))) (hA : A.card = 2 * k) :
    ((allLists n).filter fun B =>
      B.Nodup ∧ Disjoint A B.toFinset ∧ A ∪ B.toFinset = Finset.univ ∧
      altList 0 (B.map Fin.val) = true).card = secant (n - k) := by
  have hAc : Aᶜ.card = 2 * (n - k) := by
    rw [Finset.card_compl, Fintype.card_fin, hA]
    omega
  set e := Aᶜ.orderIsoOfFin hAc
  have hbij : ((Finset.univ : Finset (Equiv.Perm (Fin (2 * (n - k))))).filter (AltPerm (n - k))).card =
      ((allLists n).filter fun B =>
        B.Nodup ∧ Disjoint A B.toFinset ∧ A ∪ B.toFinset = Finset.univ ∧
        altList 0 (B.map Fin.val) = true).card := by
    refine Finset.card_bij
      (fun s _ => (List.finRange (2 * (n - k))).map fun i => (e (s i)).val)
      ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter] at hs
      rw [Finset.mem_filter]
      have hnodup : ((List.finRange (2 * (n - k))).map fun i => (e (s i)).val).Nodup := by
        refine List.Nodup.map ?_ (List.nodup_finRange _)
        intro i j hij
        exact s.injective (e.injective (Subtype.ext hij))
      refine ⟨mem_allLists_of_nodup hnodup, hnodup, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hx hxlist
        rw [List.mem_toFinset, List.mem_map] at hxlist
        rcases hxlist with ⟨i, _, rfl⟩
        have := (e (s i)).2
        rw [Finset.mem_compl] at this
        exact this hx
      · ext x
        simp only [Finset.mem_union, Finset.mem_univ, iff_true, List.mem_toFinset, List.mem_map,
          List.mem_finRange, true_and]
        by_cases hx : x ∈ A
        · exact Or.inl hx
        · right
          have hx' : x ∈ Aᶜ := Finset.mem_compl.mpr hx
          refine ⟨s.symm (e.symm ⟨x, hx'⟩), ?_⟩
          simp
      · have hcomp : ((List.finRange (2 * (n - k))).map fun i => (e (s i)).val).map Fin.val =
            ((List.finRange (2 * (n - k))).map s).map fun x => (e x).val.val := by
          simp [List.map_map, Function.comp_def]
        rw [hcomp, altList_map_orderIso hAc]
        simpa [AltPerm, List.map_map, Function.comp_def] using hs.2
    · intro s₁ _ s₂ _ heq
      ext i
      have h1 : ((List.finRange (2 * (n - k))).map fun j => (e (s₁ j)).val)[i.val]'(by simp) =
          ((List.finRange (2 * (n - k))).map fun j => (e (s₂ j)).val)[i.val]'(by simp) := by
        simp only [heq]
      simp only [List.getElem_map, List.getElem_finRange] at h1
      have h2 := e.injective (Subtype.ext h1)
      exact congrArg Fin.val h2
    · intro B hB
      rw [Finset.mem_filter] at hB
      rcases hB with ⟨_, hnodup, hdisj, hunion, halt⟩
      have hB_toFinset : B.toFinset = Aᶜ := by
        ext x
        rw [Finset.mem_compl]
        constructor
        · intro hx hxA; exact Finset.disjoint_left.mp hdisj hxA hx
        · intro hx
          have : x ∈ A ∪ B.toFinset := hunion ▸ Finset.mem_univ x
          exact (Finset.mem_union.mp this).resolve_left hx
      have hB_len : B.length = 2 * (n - k) := by
        rw [← List.toFinset_card_of_nodup hnodup, hB_toFinset, hAc]
      let f : Fin (2 * (n - k)) → Fin (2 * (n - k)) := fun i =>
        e.symm ⟨B[i.val]'(by omega), by
          rw [← hB_toFinset, List.mem_toFinset]
          exact List.getElem_mem _⟩
      have hf_inj : Function.Injective f := by
        intro i j hij
        have h1 : (e (f i)).val = (e (f j)).val := by rw [hij]
        simp only [f, OrderIso.apply_symm_apply] at h1
        exact Fin.ext (hnodup.getElem_inj_iff.mp h1)
      let s : Equiv.Perm (Fin (2 * (n - k))) :=
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
      refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hmap : (List.finRange (2 * (n - k))).map (fun i => (e (s i)).val) = B := by
          refine List.ext_getElem (by simp [hB_len]) fun i hi1 hi2 => ?_
          simp [s, f]
        have hcomp : ((List.finRange (2 * (n - k))).map s).map (fun x => (e x).val.val) =
            B.map Fin.val := by
          rw [← hmap]; simp [List.map_map, Function.comp_def]
        have := altList_map_orderIso hAc 0 ((List.finRange (2 * (n - k))).map s)
        rw [hcomp, halt] at this
        simpa [AltPerm, List.map_map, Function.comp_def] using this.symm
      · refine List.ext_getElem (by simp [hB_len]) fun i hi1 hi2 => ?_
        simp [s, f]
  rw [← hbij]
  rfl

theorem secant_alt_sum (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * (Nat.choose (2 * n) (2 * k) : ℤ) * (secant (n - k) : ℤ) = 0 := by
  classical
  have h0 := sum_StateSet_eq_zero hn
  have hsplit : ∑ p ∈ StateSet n, (-1 : ℤ) ^ (p.1.card / 2) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ p ∈ (StateSet n).filter (fun p => p.1.card / 2 = k), (-1 : ℤ) ^ (p.1.card / 2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := StateSet n) (t := Finset.range (n + 1))
      (g := fun p => p.1.card / 2) (f := fun p => (-1 : ℤ) ^ (p.1.card / 2))]
    intro p hp
    rw [mem_StateSet] at hp
    have hsum := card_add_length_eq hp
    rw [Finset.mem_range]
    omega
  rw [hsplit] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hk_le : k ≤ n := by omega
  have hconst : ∑ p ∈ (StateSet n).filter (fun p => p.1.card / 2 = k), (-1 : ℤ) ^ (p.1.card / 2) =
      (((StateSet n).filter (fun p => p.1.card / 2 = k)).card : ℤ) * (-1 : ℤ) ^ k := by
    calc ∑ p ∈ (StateSet n).filter (fun p => p.1.card / 2 = k), (-1 : ℤ) ^ (p.1.card / 2)
        = ∑ _p ∈ (StateSet n).filter (fun p => p.1.card / 2 = k), (-1 : ℤ) ^ k := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.mem_filter] at hp
          rw [hp.2]
      _ = (((StateSet n).filter (fun p => p.1.card / 2 = k)).card : ℤ) * (-1 : ℤ) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  have hcard : ((StateSet n).filter (fun p => p.1.card / 2 = k)).card =
      Nat.choose (2 * n) (2 * k) * secant (n - k) := by
    let S_A : Finset (Finset (Fin (2 * n))) :=
      (Finset.univ : Finset (Fin (2 * n))).powersetCard (2 * k)
    have hfib : ((StateSet n).filter (fun p => p.1.card / 2 = k)).card =
        ∑ A ∈ S_A,
          ((allLists n).filter fun B =>
            B.Nodup ∧ Disjoint A B.toFinset ∧ A ∪ B.toFinset = Finset.univ ∧
            altList 0 (B.map Fin.val) = true).card := by
      have hset : (StateSet n).filter (fun p => p.1.card / 2 = k) =
          S_A.biUnion fun A => ((allLists n).filter fun B =>
              B.Nodup ∧ Disjoint A B.toFinset ∧ A ∪ B.toFinset = Finset.univ ∧
              altList 0 (B.map Fin.val) = true).image (fun B => (A, B)) := by
        rw [Finset.ext_iff]
        rintro ⟨A, B⟩
        rw [Finset.mem_filter, mem_StateSet, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨h1, h2, h3, h4, h5⟩, hdiv⟩
          dsimp only at h1 hdiv
          refine ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩, ?_⟩
          rw [Finset.mem_image]
          exact ⟨B, Finset.mem_filter.mpr ⟨mem_allLists_of_nodup h2, h2, h3, h4, h5⟩, rfl⟩
        · rintro ⟨A', hA', hB'⟩
          rw [Finset.mem_powersetCard] at hA'
          rw [Finset.mem_image] at hB'
          rcases hB' with ⟨B', hB', hAB⟩
          rw [← hAB]
          rw [Finset.mem_filter] at hB'
          rcases hB' with ⟨_, h2, h3, h4, h5⟩
          dsimp only
          exact ⟨⟨by rw [hA'.2]; omega, h2, h3, h4, h5⟩, by rw [hA'.2]; omega⟩
      rw [hset, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun A _ => Finset.card_image_of_injective _ ?_
        intro B₁ B₂ h
        exact (Prod.ext_iff.mp h).2
      · intro A₁ _ A₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ⟨A, B⟩ h1 h2
        rw [Finset.mem_image] at h1 h2
        rcases h1 with ⟨_, _, h1⟩
        rcases h2 with ⟨_, _, h2⟩
        exact hne ((Prod.ext_iff.mp h1).1.trans (Prod.ext_iff.mp h2).1.symm)
    rw [hfib]
    have hsum_sec : ∑ A ∈ S_A,
        ((allLists n).filter fun B =>
          B.Nodup ∧ Disjoint A B.toFinset ∧ A ∪ B.toFinset = Finset.univ ∧
          altList 0 (B.map Fin.val) = true).card =
        ∑ _A ∈ S_A, secant (n - k) := by
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [Finset.mem_powersetCard] at hA
      exact fiber_card_eq hk_le A hA.2
    rw [hsum_sec, Finset.sum_const, smul_eq_mul]
    congr 1
    simp [S_A, Finset.card_powersetCard]
  rw [hcard, Nat.cast_mul]
  ring

/-! ## Part B: p-adic congruences for `secant` and `R` -/

lemma secant_zero : secant 0 = 1 := by
  simp [secant, AltPerm, altList]

lemma coeff_one_add_X_pow_pow (R : Type*) [CommRing R] (d N j : ℕ) (hd : 1 ≤ d) :
    ((1 + Polynomial.X ^ d : Polynomial R) ^ N).coeff j =
      if d ∣ j then (Nat.choose N (j / d) : R) else 0 := by
  rw [add_comm 1 (Polynomial.X ^ d), add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (N + 1),
      ((Polynomial.X ^ d) ^ i * (1 : Polynomial R) ^ (N - i) * (Nat.choose N i : Polynomial R)).coeff j =
      if d * i = j then (Nat.choose N i : R) else 0 := by
    intro i _
    have h1 : (Polynomial.X ^ d) ^ i * (1 : Polynomial R) ^ (N - i) * (Nat.choose N i : Polynomial R) =
        Polynomial.C (Nat.choose N i : R) * Polynomial.X ^ (d * i) := by
      rw [one_pow, mul_one, ← pow_mul, mul_comm, Polynomial.C_eq_natCast]
    rw [h1, Polynomial.coeff_C_mul_X_pow]
    simp [eq_comm]
  rw [Finset.sum_congr rfl hterm]
  by_cases hdvd : d ∣ j
  · rw [if_pos hdvd]
    rcases hdvd with ⟨q, rfl⟩
    have hq : d * q / d = q := Nat.mul_div_cancel_left q (by omega)
    rw [hq]
    by_cases hqn : q ∈ Finset.range (N + 1)
    · rw [Finset.sum_eq_single q]
      · simp
      · intro i _ hi
        rw [if_neg]
        intro heq
        exact hi (Nat.eq_of_mul_eq_mul_left (by omega) heq)
      · intro h
        exact absurd hqn h
    · rw [Finset.mem_range, not_lt] at hqn
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      rw [Finset.sum_eq_zero]
      intro i hi
      rw [Finset.mem_range] at hi
      rw [if_neg]
      intro heq
      have : i = q := Nat.eq_of_mul_eq_mul_left (by omega) heq
      omega
  · rw [if_neg hdvd, Finset.sum_eq_zero]
    intro i _
    rw [if_neg]
    intro heq
    exact hdvd ⟨i, heq.symm⟩

lemma choose_two_mul_mod_two (n k : ℕ) :
    Nat.choose (2 * n) (2 * k) % 2 = Nat.choose n k % 2 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    ext i
    simp [← Polynomial.C_ofNat, h2z]
  have hsq : (1 + Polynomial.X : Polynomial (ZMod 2)) ^ 2 = 1 + Polynomial.X ^ 2 := by
    calc (1 + Polynomial.X : Polynomial (ZMod 2)) ^ 2
        = 1 + 2 * Polynomial.X + Polynomial.X ^ 2 := by ring
      _ = 1 + Polynomial.X ^ 2 := by rw [h2]; ring
  have hpow : (1 + Polynomial.X : Polynomial (ZMod 2)) ^ (2 * n) =
      (1 + Polynomial.X ^ 2 : Polynomial (ZMod 2)) ^ n := by
    rw [pow_mul, hsq]
  have hc := congrArg (fun P : Polynomial (ZMod 2) => P.coeff (2 * k)) hpow
  have hL := coeff_one_add_X_pow_pow (ZMod 2) 1 (2 * n) (2 * k) le_rfl
  rw [pow_one] at hL
  rw [hL, coeff_one_add_X_pow_pow _ 2 n (2 * k) (by omega)] at hc
  simp only [one_dvd, ↓reduceIte, Nat.div_one, dvd_mul_right,
    Nat.mul_div_cancel_left _ (by omega : 0 < 2)] at hc
  rw [ZMod.natCast_eq_natCast_iff'] at hc
  exact hc

lemma secant_odd (n : ℕ) : secant n % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simp [secant_zero]
    · have hsum := congrArg (Int.castRingHom (ZMod 2)) (secant_alt_sum (n + 1) (by omega))
      simp only [map_sum, map_zero, map_mul, map_pow, map_neg, map_one,
        Int.coe_castRingHom, Int.cast_natCast] at hsum
      rw [Finset.sum_range_succ'] at hsum
      simp only [pow_zero, mul_zero, Nat.sub_zero, Nat.choose_zero_right,
        Nat.cast_one, one_mul] at hsum
      have htail : ∑ k ∈ Finset.range (n + 1),
          (-1 : ZMod 2) ^ (k + 1) * (Nat.choose (2 * (n + 1)) (2 * (k + 1)) : ZMod 2) *
            (secant (n + 1 - (k + 1)) : ZMod 2) = 1 := by
        have h1 : ∀ k ∈ Finset.range (n + 1),
            (-1 : ZMod 2) ^ (k + 1) * (Nat.choose (2 * (n + 1)) (2 * (k + 1)) : ZMod 2) *
              (secant (n + 1 - (k + 1)) : ZMod 2) =
            (Nat.choose (n + 1) (k + 1) : ZMod 2) := by
          intro k hk
          rw [Finset.mem_range] at hk
          have hneg : (-1 : ZMod 2) = 1 := by decide
          have hch : (Nat.choose (2 * (n + 1)) (2 * (k + 1)) : ZMod 2) =
              (Nat.choose (n + 1) (k + 1) : ZMod 2) := by
            rw [ZMod.natCast_eq_natCast_iff']
            exact choose_two_mul_mod_two (n + 1) (k + 1)
          have hsec : (secant (n + 1 - (k + 1)) : ZMod 2) = ((1 : ℕ) : ZMod 2) := by
            rw [ZMod.natCast_eq_natCast_iff']
            simpa using ih (n + 1 - (k + 1)) (by omega)
          rw [Nat.cast_one] at hsec
          rw [hneg, one_pow, one_mul, hch, hsec, mul_one]
        rw [Finset.sum_congr rfl h1]
        have hbin : ∑ k ∈ Finset.range (n + 1 + 1), (Nat.choose (n + 1) k : ZMod 2) = 0 := by
          rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
          have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
          rw [h2, zero_pow (by omega)]
        rw [Finset.sum_range_succ'] at hbin
        simp only [Nat.choose_zero_right, Nat.cast_one] at hbin
        have : (∑ k ∈ Finset.range (n + 1), (Nat.choose (n + 1) (k + 1) : ZMod 2)) + 1 = 0 := hbin
        have hneg1 : (-1 : ZMod 2) = 1 := by decide
        linear_combination this + hneg1
      rw [add_comm, htail] at hsum
      have hsec : (secant (n + 1) : ZMod 2) = ((1 : ℕ) : ZMod 2) := by
        have h2 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [Nat.cast_one]
        linear_combination hsum - h2
      rw [ZMod.natCast_eq_natCast_iff'] at hsec
      simpa using hsec

lemma exists_C_mul_of_dvd_coeff (P : Polynomial ℤ) (m : ℤ) (h : ∀ j, m ∣ P.coeff j) :
    ∃ Q : Polynomial ℤ, P = Polynomial.C m * Q := by
  refine ⟨∑ j ∈ P.support, Polynomial.C (P.coeff j / m) * Polynomial.X ^ j, ?_⟩
  rw [Finset.mul_sum]
  ext k
  rw [Polynomial.finsetSum_coeff]
  simp only [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      exact (Int.mul_ediv_cancel' (h k)).symm
    · intro j _ hjk; simp [hjk.symm]
    · intro h1; exact absurd hk h1
  · rw [Finset.sum_eq_zero]
    · exact Polynomial.notMem_support_iff.mp hk
    · intro j hj
      rw [if_neg]
      rintro rfl
      exact hk hj

lemma poly_pow_dvd_sub {A B : Polynomial ℤ} {m : ℤ} (h : ∀ j, m ∣ (A - B).coeff j) (N : ℕ) :
    ∀ j, m ∣ (A ^ N - B ^ N).coeff j := by
  obtain ⟨Q, hQ⟩ := exists_C_mul_of_dvd_coeff (A - B) m h
  have hdvd : Polynomial.C m ∣ A ^ N - B ^ N :=
    dvd_trans ⟨Q, hQ⟩ (sub_dvd_pow_sub_pow A B N)
  rcases hdvd with ⟨Q', hQ'⟩
  intro j
  rw [hQ', Polynomial.coeff_C_mul]
  exact dvd_mul_right _ _

lemma poly_one_add_X_prime_pow_dvd (p : ℕ) (hp : p.Prime) :
    ∀ r : ℕ, 1 ≤ r → ∀ j : ℕ,
      (p : ℤ) ^ r ∣ ((1 + Polynomial.X : Polynomial ℤ) ^ (p ^ r) -
        (1 + Polynomial.X ^ p : Polynomial ℤ) ^ (p ^ (r - 1))).coeff j := by
  have : Fact p.Prime := ⟨hp⟩
  intro r hr
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  clear hr
  induction s with
  | zero =>
    intro j
    simp only [Nat.zero_add, pow_one, Nat.sub_self, pow_zero]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmap : Polynomial.map (Int.castRingHom (ZMod p))
        ((1 + Polynomial.X : Polynomial ℤ) ^ p - (1 + Polynomial.X ^ p : Polynomial ℤ)) = 0 := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
        Polynomial.map_one, Polynomial.map_X]
      rw [add_pow_char, one_pow, sub_self]
    have hc := congrArg (fun P : Polynomial (ZMod p) => P.coeff j) hmap
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    exact hc
  | succ s ih =>
    set A : Polynomial ℤ := (1 + Polynomial.X) ^ (p ^ (s + 1))
    set B : Polynomial ℤ := (1 + Polynomial.X ^ p) ^ (p ^ s)
    have hAB : ∀ j, (p : ℤ) ^ (s + 1) ∣ (A - B).coeff j := by
      intro j
      simpa [A, B] using ih j
    obtain ⟨Q, hQ⟩ := exists_C_mul_of_dvd_coeff (A - B) ((p : ℤ) ^ (s + 1)) hAB
    have hA_eq : A = B + Polynomial.C ((p : ℤ) ^ (s + 1)) * Q := by
      rw [← hQ]; ring
    have hp_pow : p ^ (s + 1 + 1) = p ^ (s + 1) * p := pow_succ p (s + 1)
    have hsub : A ^ p - B ^ p =
        ∑ k ∈ Finset.Ico 1 (p + 1),
          Polynomial.C (Nat.choose p k : ℤ) * B ^ (p - k) *
            (Polynomial.C ((p : ℤ) ^ (s + 1)) * Q) ^ k := by
      rw [hA_eq, add_comm B (Polynomial.C ((p : ℤ) ^ (s + 1)) * Q), add_pow,
          Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p + 1)]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        add_sub_cancel_left]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.C_eq_natCast]
      ring
    have hAp : (1 + Polynomial.X : Polynomial ℤ) ^ (p ^ (s + 1 + 1)) = A ^ p := by
      rw [hp_pow, pow_mul]
    have hBp : (1 + Polynomial.X ^ p : Polynomial ℤ) ^ (p ^ (s + 1 + 1 - 1)) = B ^ p := by
      have : s + 1 + 1 - 1 = s + 1 := by omega
      rw [this, pow_succ, pow_mul]
    intro j
    rw [hAp, hBp, hsub, Polynomial.finsetSum_coeff]
    refine Finset.dvd_sum fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hterm : (Polynomial.C (Nat.choose p k : ℤ) * B ^ (p - k) *
          (Polynomial.C ((p : ℤ) ^ (s + 1)) * Q) ^ k).coeff j =
        (Nat.choose p k : ℤ) * ((p : ℤ) ^ (s + 1)) ^ k * (B ^ (p - k) * Q ^ k).coeff j := by
      have heq : Polynomial.C (Nat.choose p k : ℤ) * B ^ (p - k) *
            (Polynomial.C ((p : ℤ) ^ (s + 1)) * Q) ^ k =
          Polynomial.C ((Nat.choose p k : ℤ) * ((p : ℤ) ^ (s + 1)) ^ k) * (B ^ (p - k) * Q ^ k) := by
        rw [mul_pow, ← Polynomial.C_pow, Polynomial.C_mul]
        ring
      rw [heq, Polynomial.coeff_C_mul]
    rw [hterm]
    refine dvd_mul_of_dvd_left ?_ _
    by_cases hkp : k = p
    · rw [hkp]
      have hle : s + 1 + 1 ≤ (s + 1) * p := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      rw [← pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hle) _
    · have hlt : k < p := by omega
      have hdvd_ch : (p : ℤ) ∣ (Nat.choose p k : ℤ) := by
        exact_mod_cast hp.dvd_choose_self (by omega) hlt
      have hpow_dvd : (p : ℤ) ^ (s + 1) ∣ ((p : ℤ) ^ (s + 1)) ^ k := by
        rw [← pow_mul]
        exact pow_dvd_pow (p : ℤ) (Nat.le_mul_of_pos_right (s + 1) (by omega))
      have hmul : (p : ℤ) * (p : ℤ) ^ (s + 1) ∣
          (Nat.choose p k : ℤ) * ((p : ℤ) ^ (s + 1)) ^ k :=
        mul_dvd_mul hdvd_ch hpow_dvd
      rwa [mul_comm, ← pow_succ] at hmul

lemma choose_prime_pow_dvd {p : ℕ} (hp : p.Prime) {r M j : ℕ} (hr : 1 ≤ r) (hndvd : ¬ p ∣ j) :
    (p : ℤ) ^ r ∣ (Nat.choose (p ^ r * M) j : ℤ) := by
  have h := poly_pow_dvd_sub (poly_one_add_X_prime_pow_dvd p hp r hr) M j
  have hL := coeff_one_add_X_pow_pow ℤ 1 (p ^ r * M) j le_rfl
  rw [pow_one] at hL
  rw [Polynomial.coeff_sub, ← pow_mul, ← pow_mul, hL,
      coeff_one_add_X_pow_pow _ p (p ^ (r - 1) * M) j hp.one_le] at h
  simp only [one_dvd, ↓reduceIte, Nat.div_one, if_neg hndvd, sub_zero] at h
  exact h

lemma choose_prime_pow_congr {p : ℕ} (hp : p.Prime) {r M k : ℕ} (hr : 1 ≤ r) :
    (p : ℤ) ^ r ∣ (Nat.choose (p ^ r * M) (p * k) : ℤ) - (Nat.choose (p ^ (r - 1) * M) k : ℤ) := by
  have h := poly_pow_dvd_sub (poly_one_add_X_prime_pow_dvd p hp r hr) M (p * k)
  have hL := coeff_one_add_X_pow_pow ℤ 1 (p ^ r * M) (p * k) le_rfl
  rw [pow_one] at hL
  rw [Polynomial.coeff_sub, ← pow_mul, ← pow_mul, hL,
      coeff_one_add_X_pow_pow _ p (p ^ (r - 1) * M) (p * k) hp.one_le] at h
  simp only [one_dvd, ↓reduceIte, Nat.div_one, dvd_mul_right,
    Nat.mul_div_cancel_left _ hp.pos] at h
  exact h

lemma pow_dvd_choose_of_dvd {p : ℕ} (hp : p.Prime) {n k a : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ha : p ^ a ∣ n) : p ^ (a - padicValNat p k) ∣ Nat.choose n k := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hmul : (k' + 1) * Nat.choose (n' + 1) (k' + 1) = (n' + 1) * Nat.choose n' k' :=
    (mul_comm _ _).trans (Nat.add_one_mul_choose_eq n' k').symm
  have hc1 : Nat.choose (n' + 1) (k' + 1) ≠ 0 := (Nat.choose_pos hkn).ne'
  have hc2 : Nat.choose n' k' ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hval := congrArg (padicValNat p) hmul
  rw [padicValNat.mul (by omega) hc1, padicValNat.mul (by omega) hc2] at hval
  have ha_le : a ≤ padicValNat p (n' + 1) := (padicValNat_dvd_iff_le (by omega)).mp ha
  have hle : a - padicValNat p (k' + 1) ≤ padicValNat p (Nat.choose (n' + 1) (k' + 1)) := by omega
  exact (padicValNat_dvd_iff_le hc1).mpr hle

lemma dvd_pow_sub_of_le {p : ℕ} (hp : p.Prime) {a b : ℕ} (h : p ^ a ∣ b) (hb : b ≠ 0) :
    a ≤ padicValNat p b := by
  have : Fact p.Prime := ⟨hp⟩
  exact (padicValNat_dvd_iff_le hb).mp h

lemma term_dwork_dvd {p r m M k : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hM : M = p ^ (r - 1) * m)
    (hk1 : 1 ≤ k) (hkM : k < M)
    (hsec : (p : ℤ) ^ (padicValNat p (M - k) + 1) ∣
      (secant (p * (M - k)) : ℤ) - (secant (M - k) : ℤ)) :
    (p : ℤ) ^ r ∣
      (Nat.choose (2 * (p * M)) (2 * (p * k)) : ℤ) * (secant (p * (M - k)) : ℤ) -
        (Nat.choose (2 * M) (2 * k) : ℤ) * (secant (M - k) : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  set N := M - k
  have hpow_M : p ^ (r - 1) ∣ M := by rw [hM]; exact dvd_mul_right _ m
  have hch_congr : (p : ℤ) ^ r ∣
      (Nat.choose (2 * (p * M)) (2 * (p * k)) : ℤ) - (Nat.choose (2 * M) (2 * k) : ℤ) := by
    have h1 : 2 * (p * M) = p ^ r * (2 * m) := by
      rw [hM, show p ^ r = p * p ^ (r - 1) from by rw [← pow_succ', Nat.sub_add_cancel hr]]
      ring
    have h2 : 2 * M = p ^ (r - 1) * (2 * m) := by rw [hM]; ring
    have h3 : 2 * (p * k) = p * (2 * k) := by ring
    rw [h1, h2, h3]
    exact choose_prime_pow_congr hp hr
  have hsplit : (Nat.choose (2 * (p * M)) (2 * (p * k)) : ℤ) * (secant (p * N) : ℤ) -
      (Nat.choose (2 * M) (2 * k) : ℤ) * (secant N : ℤ) =
      ((Nat.choose (2 * (p * M)) (2 * (p * k)) : ℤ) - (Nat.choose (2 * M) (2 * k) : ℤ)) *
        (secant (p * N) : ℤ) +
      (Nat.choose (2 * M) (2 * k) : ℤ) * ((secant (p * N) : ℤ) - (secant N : ℤ)) := by ring
  rw [hsplit]
  refine dvd_add (dvd_mul_of_dvd_left hch_congr _) ?_
  have hchoose_dvd : p ^ (r - 1 - padicValNat p k) ∣ Nat.choose (2 * M) (2 * k) := by
    by_cases hp2 : p = 2
    · subst hp2
      have h2M : 2 ^ r ∣ 2 * M := by
        rw [show 2 ^ r = 2 * 2 ^ (r - 1) from by rw [← pow_succ', Nat.sub_add_cancel hr]]
        exact Nat.mul_dvd_mul_left 2 hpow_M
      have hv2k : padicValNat 2 (2 * k) = padicValNat 2 k + 1 := by
        rw [padicValNat.mul (by omega) (by omega), padicValNat_self, add_comm]
      have hd := pow_dvd_choose_of_dvd hp (by omega : 1 ≤ 2 * k) (by omega : 2 * k ≤ 2 * M) h2M
      rwa [hv2k, show r - (padicValNat 2 k + 1) = r - 1 - padicValNat 2 k by omega] at hd
    · have h2M : p ^ (r - 1) ∣ 2 * M := dvd_mul_of_dvd_right hpow_M 2
      have hv2k : padicValNat p (2 * k) = padicValNat p k := by
        rw [padicValNat.mul (by omega) (by omega)]
        have h2 : padicValNat p 2 = 0 := padicValNat.eq_zero_of_not_dvd fun h =>
          hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
        omega
      have hd := pow_dvd_choose_of_dvd hp (by omega : 1 ≤ 2 * k) (by omega : 2 * k ≤ 2 * M) h2M
      rwa [hv2k] at hd
  have hcomb : (p : ℤ) ^ (r - 1 - padicValNat p k) * (p : ℤ) ^ (padicValNat p N + 1) ∣
      (Nat.choose (2 * M) (2 * k) : ℤ) * ((secant (p * N) : ℤ) - (secant N : ℤ)) :=
    mul_dvd_mul (by exact_mod_cast hchoose_dvd) hsec
  refine dvd_trans ?_ hcomb
  rw [← pow_add]
  apply pow_dvd_pow
  by_cases hbk : padicValNat p k < r - 1
  · have hpk : p ^ padicValNat p k ∣ k := pow_padicValNat_dvd
    have hpM' : p ^ padicValNat p k ∣ M :=
      (pow_dvd_pow p (by omega : padicValNat p k ≤ r - 1)).trans hpow_M
    have hpN : p ^ padicValNat p k ∣ N := Nat.dvd_sub hpM' hpk
    have hleN : padicValNat p k ≤ padicValNat p N := dvd_pow_sub_of_le hp hpN (by omega)
    omega
  · have hpk : p ^ (r - 1) ∣ k :=
      (pow_dvd_pow p (by omega : r - 1 ≤ padicValNat p k)).trans pow_padicValNat_dvd
    have hpN : p ^ (r - 1) ∣ N := Nat.dvd_sub hpow_M hpk
    have hleN : r - 1 ≤ padicValNat p N := dvd_pow_sub_of_le hp hpN (by omega)
    omega

lemma secant_kummer (p : ℕ) (hp : p.Prime) :
    ∀ M : ℕ, 1 ≤ M → ((p : ℤ) ^ (padicValNat p M + 1)) ∣ (secant (p * M) : ℤ) - (secant M : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM
    by_cases hp2_v0 : p = 2 ∧ padicValNat 2 M = 0
    · rcases hp2_v0 with ⟨rfl, hv0⟩
      rw [hv0, zero_add, pow_one]
      have h1 := secant_odd (2 * M)
      have h2 := secant_odd M
      omega
    · set r := padicValNat p M + 1
      have hr : 1 ≤ r := by omega
      have hr2_if_2 : p = 2 → 2 ≤ r := by
        intro hp2
        subst hp2
        have : padicValNat 2 M ≠ 0 := fun h => hp2_v0 ⟨rfl, h⟩
        omega
      have hpow_M : p ^ (r - 1) ∣ M := pow_padicValNat_dvd
      have hpow_pM : p ^ r ∣ p * M := by
        rw [show p ^ r = p * p ^ (r - 1) from by rw [← pow_succ', Nat.sub_add_cancel hr]]
        exact Nat.mul_dvd_mul_left p hpow_M
      have hsum1 := secant_alt_sum (p * M) (by nlinarith [hp.two_le])
      have hsum0 := secant_alt_sum M hM
      have hdiff : (∑ j ∈ Finset.range (p * M + 1),
          (-1 : ℤ) ^ j * (Nat.choose (2 * (p * M)) (2 * j) : ℤ) * (secant (p * M - j) : ℤ)) -
          (∑ k ∈ Finset.range (M + 1),
          (-1 : ℤ) ^ k * (Nat.choose (2 * M) (2 * k) : ℤ) * (secant (M - k) : ℤ)) = 0 := by
        rw [hsum1, hsum0, sub_zero]
      rw [Finset.sum_range_succ'] at hdiff
      conv at hdiff =>
        lhs
        arg 2
        rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        one_mul] at hdiff
      have hsplit_j : ∑ j ∈ Finset.range (p * M),
          (-1 : ℤ) ^ (j + 1) * (Nat.choose (2 * (p * M)) (2 * (j + 1)) : ℤ) *
            (secant (p * M - (j + 1)) : ℤ) =
          (∑ j ∈ (Finset.Ico 1 (p * M + 1)).filter (fun j => p ∣ j),
            (-1 : ℤ) ^ j * (Nat.choose (2 * (p * M)) (2 * j) : ℤ) * (secant (p * M - j) : ℤ)) +
          (∑ j ∈ (Finset.Ico 1 (p * M + 1)).filter (fun j => ¬ p ∣ j),
            (-1 : ℤ) ^ j * (Nat.choose (2 * (p * M)) (2 * j) : ℤ) * (secant (p * M - j) : ℤ)) := by
        rw [Finset.sum_filter_add_sum_filter_not]
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
        · intro j₁ _ j₂ _ h; omega
        · intro j hj; rw [Finset.mem_Ico] at hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      have hmul_p : ∑ j ∈ (Finset.Ico 1 (p * M + 1)).filter (fun j => p ∣ j),
          (-1 : ℤ) ^ j * (Nat.choose (2 * (p * M)) (2 * j) : ℤ) * (secant (p * M - j) : ℤ) =
          ∑ k ∈ Finset.Ico 1 (M + 1),
            (-1 : ℤ) ^ (p * k) * (Nat.choose (2 * (p * M)) (2 * (p * k)) : ℤ) *
              (secant (p * M - p * k) : ℤ) := by
        refine Finset.sum_bij (fun j _ => j / p) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter, Finset.mem_Ico] at hj
          rcases hj with ⟨⟨hj1, hj2⟩, ⟨k, rfl⟩⟩
          rw [Finset.mem_Ico, Nat.mul_div_cancel_left k hp.pos]
          have : 1 ≤ k := by nlinarith
          have : k ≤ M := by nlinarith [hp.pos]
          omega
        · intro j₁ hj₁ j₂ hj₂ heq
          rw [Finset.mem_filter] at hj₁ hj₂
          rcases hj₁.2 with ⟨k₁, rfl⟩
          rcases hj₂.2 with ⟨k₂, rfl⟩
          rw [Nat.mul_div_cancel_left k₁ hp.pos, Nat.mul_div_cancel_left k₂ hp.pos] at heq
          rw [heq]
        · intro k hk
          rw [Finset.mem_Ico] at hk
          refine ⟨p * k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by nlinarith [hp.pos], by nlinarith⟩, dvd_mul_right p k⟩, ?_⟩
          exact Nat.mul_div_cancel_left k hp.pos
        · intro j hj
          rw [Finset.mem_filter] at hj
          rcases hj.2 with ⟨k, rfl⟩
          rw [Nat.mul_div_cancel_left k hp.pos]
      have hsplit_k : ∑ k ∈ Finset.range M,
          (-1 : ℤ) ^ (k + 1) * (Nat.choose (2 * M) (2 * (k + 1)) : ℤ) * (secant (M - (k + 1)) : ℤ) =
          ∑ k ∈ Finset.Ico 1 (M + 1),
            (-1 : ℤ) ^ k * (Nat.choose (2 * M) (2 * k) : ℤ) * (secant (M - k) : ℤ) := by
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
        · intro k₁ _ k₂ _ h; omega
        · intro k hk; rw [Finset.mem_Ico] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      rw [hsplit_j, hmul_p, hsplit_k] at hdiff
      have h_eq : (secant (p * M) : ℤ) - (secant M : ℤ) =
          - (∑ j ∈ (Finset.Ico 1 (p * M + 1)).filter (fun j => ¬ p ∣ j),
              (-1 : ℤ) ^ j * (Nat.choose (2 * (p * M)) (2 * j) : ℤ) * (secant (p * M - j) : ℤ))
          - ∑ k ∈ Finset.Ico 1 (M + 1),
              ((-1 : ℤ) ^ (p * k) * (Nat.choose (2 * (p * M)) (2 * (p * k)) : ℤ) *
                (secant (p * M - p * k) : ℤ) -
              (-1 : ℤ) ^ k * (Nat.choose (2 * M) (2 * k) : ℤ) * (secant (M - k) : ℤ)) := by
        rw [Finset.sum_sub_distrib]
        linear_combination hdiff
      rw [h_eq]
      refine dvd_sub (dvd_neg.mpr ?_) ?_
      · refine Finset.dvd_sum fun j hj => ?_
        rw [Finset.mem_filter, Finset.mem_Ico] at hj
        rcases hj with ⟨⟨hj1, hj2⟩, hndvd⟩
        refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
        by_cases hp2 : p = 2
        · subst hp2
          have h2M : 2 ^ (r + 1) ∣ 2 * (2 * M) := by
            rw [pow_succ, mul_comm (2 ^ r) 2]
            exact Nat.mul_dvd_mul_left 2 hpow_pM
          have hval2j : padicValNat 2 (2 * j) = 1 := by
            rw [padicValNat.mul (by omega) (by omega), padicValNat_self]
            have : padicValNat 2 j = 0 := padicValNat.eq_zero_of_not_dvd hndvd
            omega
          have hdvd := pow_dvd_choose_of_dvd hp (by omega : 1 ≤ 2 * j) (by omega : 2 * j ≤ 2 * (2 * M)) h2M
          rw [hval2j, Nat.add_sub_cancel] at hdvd
          exact_mod_cast hdvd
        · have hndvd2j : ¬ p ∣ 2 * j := by
            intro h
            rcases hp.dvd_mul.mp h with h2 | hj'
            · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
            · exact hndvd hj'
          rcases hpow_pM with ⟨m, hm⟩
          have hpm : 2 * (p * M) = p ^ r * (2 * m) := by rw [hm]; ring
          rw [hpm]
          exact choose_prime_pow_dvd hp hr hndvd2j
      · refine Finset.dvd_sum fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        rcases hk with ⟨hk1, hkM⟩
        by_cases hk_eq : k = M
        · subst hk_eq
          simp only [Nat.sub_self, secant_zero, Nat.choose_self, Nat.cast_one, mul_one]
          have hsign : (-1 : ℤ) ^ (p * k) = (-1 : ℤ) ^ k := by
            by_cases hp2 : p = 2
            · subst hp2
              have hr2 : 2 ≤ r := hr2_if_2 rfl
              have h2k : 2 ∣ k := (pow_dvd_pow 2 (by omega : 1 ≤ r - 1)).trans hpow_M
              rcases h2k with ⟨t, rfl⟩
              simp [pow_mul]
            · have hp_odd : Odd p := hp.odd_of_ne_two hp2
              rw [pow_mul, hp_odd.neg_one_pow]
          rw [hsign, sub_self]
          exact dvd_zero _
        · have hk_lt : k < M := by omega
          set N := M - k
          have hN_pos : 1 ≤ N := by omega
          have hN_lt : N < M := by omega
          have hsub_N : p * M - p * k = p * N := by rw [← Nat.mul_sub_left_distrib]
          rw [hsub_N]
          have hpow_M' := hpow_M
          rcases hpow_M' with ⟨m, hm⟩
          have hM_eq : M = p ^ (r - 1) * m := hm
          by_cases hsign_eq : (-1 : ℤ) ^ (p * k) = (-1 : ℤ) ^ k
          · rw [hsign_eq]
            have hmul_eq : (-1 : ℤ) ^ k * (Nat.choose (2 * (p * M)) (2 * (p * k)) : ℤ) * (secant (p * N) : ℤ) -
                (-1 : ℤ) ^ k * (Nat.choose (2 * M) (2 * k) : ℤ) * (secant N : ℤ) =
                (-1 : ℤ) ^ k * ((Nat.choose (2 * (p * M)) (2 * (p * k)) : ℤ) * (secant (p * N) : ℤ) -
                  (Nat.choose (2 * M) (2 * k) : ℤ) * (secant N : ℤ)) := by ring
            rw [hmul_eq]
            exact dvd_mul_of_dvd_right (term_dwork_dvd hp hr hM_eq hk1 hk_lt (ih N hN_lt hN_pos)) _
          · have hp2 : p = 2 := by
              by_contra hne
              have hp_odd : Odd p := hp.odd_of_ne_two hne
              exact hsign_eq (by rw [pow_mul, hp_odd.neg_one_pow])
            subst hp2
            have hk_odd : k % 2 = 1 := by
              rcases Nat.mod_two_eq_zero_or_one k with h | h
              · exfalso
                exact hsign_eq (by rw [neg_one_pow_mod_two, neg_one_pow_mod_two, Nat.mul_mod_right, h])
              · exact h
            have hneg1k : (-1 : ℤ) ^ k = -1 := by rw [neg_one_pow_mod_two, hk_odd]; rfl
            have hpos2k : (-1 : ℤ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
            rw [hpos2k, hneg1k]
            have hch_congr : (2 : ℤ) ^ r ∣
                (Nat.choose (2 * (2 * M)) (2 * (2 * k)) : ℤ) - (Nat.choose (2 * M) (2 * k) : ℤ) := by
              rw [show 2 * (2 * M) = 2 ^ r * (2 * m) by
                    rw [hm, show 2 ^ r = 2 * 2 ^ (r - 1) from by rw [← pow_succ', Nat.sub_add_cancel hr]]; ring,
                  show 2 * M = 2 ^ (r - 1) * (2 * m) by rw [hm]; ring,
                  show 2 * (2 * k) = 2 * (2 * k) by rfl]
              exact choose_prime_pow_congr hp hr
            have hsplit_t : 1 * (Nat.choose (2 * (2 * M)) (2 * (2 * k)) : ℤ) * (secant (2 * N) : ℤ) -
                (-1) * (Nat.choose (2 * M) (2 * k) : ℤ) * (secant N : ℤ) =
                ((Nat.choose (2 * (2 * M)) (2 * (2 * k)) : ℤ) - (Nat.choose (2 * M) (2 * k) : ℤ)) *
                  (secant (2 * N) : ℤ) +
                (Nat.choose (2 * M) (2 * k) : ℤ) * ((secant (2 * N) : ℤ) + (secant N : ℤ)) := by ring
            rw [hsplit_t]
            refine dvd_add (dvd_mul_of_dvd_left hch_congr _) ?_
            have h2M : 2 ^ r ∣ 2 * M := by
              rw [show 2 ^ r = 2 * 2 ^ (r - 1) from by rw [← pow_succ', Nat.sub_add_cancel hr]]
              exact Nat.mul_dvd_mul_left 2 hpow_M
            have hv2k : padicValNat 2 (2 * k) = 1 := by
              rw [padicValNat.mul (by omega) (by omega), padicValNat_self]
              have hnd2k : ¬ 2 ∣ k := fun h => by omega
              have : padicValNat 2 k = 0 := padicValNat.eq_zero_of_not_dvd hnd2k
              omega
            have hd := pow_dvd_choose_of_dvd hp (by omega : 1 ≤ 2 * k) (by omega : 2 * k ≤ 2 * M) h2M
            rw [hv2k] at hd
            have hd_int : (2 : ℤ) ^ (r - 1) ∣ (Nat.choose (2 * M) (2 * k) : ℤ) := by exact_mod_cast hd
            have h2_sum : (2 : ℤ) ∣ (secant (2 * N) : ℤ) + (secant N : ℤ) := by
              have h1 := secant_odd (2 * N)
              have h2 := secant_odd N
              omega
            have hmul := mul_dvd_mul hd_int h2_sum
            rwa [← pow_succ, show r - 1 + 1 = r by omega] at hmul

noncomputable def R_int (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((Nat.choose (2 * n) (2 * k) : ℤ) * (secant (n - k) : ℤ)) * Polynomial.X ^ k

lemma R_eq_map_R_int (n : ℕ) : R n = (R_int n).map (Int.castRingHom ℚ) := by
  simp only [R, R_int, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast, Polynomial.C_mul]

lemma coeff_R_int (n j : ℕ) :
    (R_int n).coeff j =
      if j ≤ n then (Nat.choose (2 * n) (2 * j) : ℤ) * (secant (n - j) : ℤ) else 0 := by
  rw [R_int, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j ≤ n
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro h; exfalso; apply h; rw [Finset.mem_range]; omega
  · rw [if_neg hj, Finset.sum_eq_zero]
    intro k hk
    rw [Finset.mem_range] at hk
    rw [if_neg]
    omega

lemma R_int_dwork {p r m : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hm : 1 ≤ m) (j : ℕ) :
    (p : ℤ) ^ r ∣ (R_int (p ^ r * m) - (R_int (p ^ (r - 1) * m)).comp (Polynomial.X ^ p)).coeff j := by
  have : Fact p.Prime := ⟨hp⟩
  have hpr : p ^ r = p * p ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
  have hcomp : ((R_int (p ^ (r - 1) * m)).comp (Polynomial.X ^ p)).coeff j =
      if p ∣ j then (R_int (p ^ (r - 1) * m)).coeff (j / p) else 0 := by
    rw [R_int, Polynomial.sum_comp]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hpj : p ∣ j
    · rw [if_pos hpj]
      rcases hpj with ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left k hp.pos]
      have hrint := coeff_R_int (p ^ (r - 1) * m) k
      rw [R_int, Polynomial.finsetSum_coeff] at hrint
      simp only [Polynomial.coeff_C_mul_X_pow] at hrint
      have hsum : (∑ x ∈ Finset.range (p ^ (r - 1) * m + 1),
          if p * k = p * x then
            (Nat.choose (2 * (p ^ (r - 1) * m)) (2 * x) : ℤ) * (secant (p ^ (r - 1) * m - x) : ℤ)
          else 0) =
          ∑ x ∈ Finset.range (p ^ (r - 1) * m + 1),
            if k = x then
              (Nat.choose (2 * (p ^ (r - 1) * m)) (2 * x) : ℤ) * (secant (p ^ (r - 1) * m - x) : ℤ)
            else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have heq : (p * k = p * i) ↔ (k = i) :=
          ⟨fun h => Nat.eq_of_mul_eq_mul_left hp.pos h, fun h => by rw [h]⟩
        simp [heq]
      rw [hsum, hrint]
    · rw [if_neg hpj, Finset.sum_eq_zero]
      intro i _
      rw [if_neg]
      intro h
      exact hpj ⟨i, h⟩
  rw [Polynomial.coeff_sub, coeff_R_int, hcomp]
  by_cases hj : j ≤ p ^ r * m
  · rw [if_pos hj]
    by_cases hpj : p ∣ j
    · rw [if_pos hpj]
      rcases hpj with ⟨k, rfl⟩
      have hk : k ≤ p ^ (r - 1) * m := by
        have h1 : p * k ≤ p * (p ^ (r - 1) * m) := by
          calc p * k ≤ p ^ r * m := hj
            _ = p * (p ^ (r - 1) * m) := by rw [hpr, mul_assoc]
        exact Nat.le_of_mul_le_mul_left h1 hp.pos
      rw [Nat.mul_div_cancel_left k hp.pos, coeff_R_int, if_pos hk]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [mul_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
        rw [hpr, mul_assoc]
        have hM_pos : 1 ≤ p ^ (r - 1) * m := by nlinarith [Nat.one_le_pow (r - 1) p hp.pos]
        have hd := secant_kummer p hp (p ^ (r - 1) * m) hM_pos
        refine dvd_trans ?_ hd
        apply pow_dvd_pow
        have hval : r - 1 ≤ padicValNat p (p ^ (r - 1) * m) :=
          dvd_pow_sub_of_le hp (dvd_mul_right _ m) (by omega)
        omega
      · by_cases hkM : k = p ^ (r - 1) * m
        · subst hkM
          have h1 : p * (p ^ (r - 1) * m) = p ^ r * m := by rw [hpr, mul_assoc]
          rw [h1, Nat.sub_self, Nat.sub_self, Nat.choose_self, Nat.choose_self, sub_self]
          exact dvd_zero _
        · set M := p ^ (r - 1) * m
          have hpm_eq : p ^ r * m = p * M := by rw [hpr, mul_assoc]
          rw [hpm_eq, ← Nat.mul_sub_left_distrib]
          have hsec := secant_kummer p hp (M - k) (by omega)
          exact term_dwork_dvd hp hr rfl (by omega) (by omega) hsec
    · rw [if_neg hpj, sub_zero]
      refine dvd_mul_of_dvd_left ?_ _
      have hj_pos : 1 ≤ j := by
        by_contra hj0
        have : j = 0 := by omega
        subst this
        exact hpj (dvd_zero p)
      by_cases hp2 : p = 2
      · subst hp2
        have h2M : 2 ^ (r + 1) ∣ 2 * (2 ^ r * m) := by
          rw [pow_succ]; exact ⟨m, by ring⟩
        have hv2j : padicValNat 2 (2 * j) = 1 := by
          rw [padicValNat.mul (by omega) (by omega), padicValNat_self]
          have : padicValNat 2 j = 0 := padicValNat.eq_zero_of_not_dvd hpj
          omega
        have hd := pow_dvd_choose_of_dvd hp (by omega : 1 ≤ 2 * j) (by omega : 2 * j ≤ 2 * (2 ^ r * m)) h2M
        rw [hv2j, Nat.add_sub_cancel] at hd
        exact_mod_cast hd
      · have hndvd2j : ¬ p ∣ 2 * j := fun h => by
          rcases hp.dvd_mul.mp h with h2 | hj'
          · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
          · exact hpj hj'
        rw [show 2 * (p ^ r * m) = p ^ r * (2 * m) by ring]
        exact choose_prime_pow_dvd hp hr hndvd2j
  · rw [if_neg hj]
    by_cases hpj : p ∣ j
    · rw [if_pos hpj, coeff_R_int, if_neg]
      · simp
      · rcases hpj with ⟨k, rfl⟩
        rw [Nat.mul_div_cancel_left k hp.pos]
        intro hk
        apply hj
        calc p * k ≤ p * (p ^ (r - 1) * m) := Nat.mul_le_mul_left p hk
          _ = p ^ r * m := by rw [hpr, mul_assoc]
    · rw [if_neg hpj, sub_zero]
      exact dvd_zero _

/-! ## Part C: Dwork p-adic integrality for `C n` -/

def IsPInt (p : ℕ) (q : ℚ) : Prop := ¬ p ∣ q.den

lemma isPInt_int {p : ℕ} (hp : p.Prime) (z : ℤ) : IsPInt p (z : ℚ) := by
  simp [IsPInt, hp.not_dvd_one]

lemma isPInt_nat {p : ℕ} (hp : p.Prime) (n : ℕ) : IsPInt p (n : ℚ) := by
  simp [IsPInt, hp.not_dvd_one]

lemma isPInt_zero {p : ℕ} (hp : p.Prime) : IsPInt p 0 := isPInt_nat hp 0

lemma isPInt_one {p : ℕ} (hp : p.Prime) : IsPInt p 1 := isPInt_nat hp 1

lemma isPInt_neg {p : ℕ} {q : ℚ} (hq : IsPInt p q) : IsPInt p (-q) := by
  simpa [IsPInt] using hq

lemma isPInt_add {p : ℕ} (hp : p.Prime) {a b : ℚ} (ha : IsPInt p a) (hb : IsPInt p b) :
    IsPInt p (a + b) := by
  intro hd
  have h1 := hd.trans (Rat.add_den_dvd a b)
  rcases hp.dvd_mul.mp h1 with h | h
  · exact ha h
  · exact hb h

lemma isPInt_sub {p : ℕ} (hp : p.Prime) {a b : ℚ} (ha : IsPInt p a) (hb : IsPInt p b) :
    IsPInt p (a - b) := by
  rw [sub_eq_add_neg]
  exact isPInt_add hp ha (isPInt_neg hb)

lemma isPInt_mul {p : ℕ} (hp : p.Prime) {a b : ℚ} (ha : IsPInt p a) (hb : IsPInt p b) :
    IsPInt p (a * b) := by
  intro hd
  have h1 := hd.trans (Rat.mul_den_dvd a b)
  rcases hp.dvd_mul.mp h1 with h | h
  · exact ha h
  · exact hb h

lemma isPInt_pow {p : ℕ} (hp : p.Prime) {a : ℚ} (ha : IsPInt p a) (k : ℕ) :
    IsPInt p (a ^ k) := by
  induction k with
  | zero => simpa using isPInt_one hp
  | succ k ih => simpa [pow_succ] using isPInt_mul hp ih ha

lemma isPInt_div_nat {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : IsPInt p q)
    {n : ℕ} (_hn : n ≠ 0) (hnd : ¬ p ∣ n) : IsPInt p (q / n) := by
  have heq : q / (n : ℚ) = Rat.divInt q.num ((q.den * n : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, Nat.cast_mul, ← div_div, Rat.num_div_den]
  have hdvd : ((q / (n : ℚ)).den : ℤ) ∣ (q.den * n : ℕ) := by
    rw [heq]
    exact Rat.den_dvd q.num (q.den * n : ℕ)
  have hdvd_nat : (q / (n : ℚ)).den ∣ q.den * n := Int.ofNat_dvd.mp hdvd
  intro hd
  rcases hp.dvd_mul.mp (hd.trans hdvd_nat) with h | h
  · exact hq h
  · exact hnd h

lemma isPInt_z_div_nat {p : ℕ} (hp : p.Prime) (z : ℤ) {n : ℕ} (hn : n ≠ 0) (hnd : ¬ p ∣ n) :
    IsPInt p ((z : ℚ) / n) :=
  isPInt_div_nat hp (isPInt_int hp z) hn hnd

lemma isPInt_prime_pow_div_factorial {p : ℕ} (hp : p.Prime) {d : ℕ} (hd : 1 ≤ d) :
    IsPInt p ((p : ℚ) ^ (d - 1) / (d.factorial : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p d.factorial
  have hv_lt : v < d := padicValNat_factorial_lt_of_ne_zero p (by omega)
  have hdvd : p ^ v ∣ d.factorial := pow_padicValNat_dvd
  rcases hdvd with ⟨m, hm⟩
  have hm_ne : m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm
    exact Nat.factorial_ne_zero d hm
  have hm_ndvd : ¬ p ∣ m := by
    intro ⟨k, hk⟩
    have h1 : p ^ (v + 1) ∣ d.factorial := by
      rw [hm, hk, pow_succ]; exact ⟨k, by ring⟩
    have hle : v + 1 ≤ padicValNat p d.factorial :=
      (padicValNat_dvd_iff_le (Nat.factorial_ne_zero d)).mp h1
    omega
  have heq : (p : ℚ) ^ (d - 1) / (d.factorial : ℚ) =
      ((p ^ (d - 1 - v) : ℕ) : ℚ) / (m : ℚ) := by
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
    have hfac0 : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    rw [div_eq_div_iff hfac0 hm0]
    have hnat : p ^ (d - 1) * m = p ^ (d - 1 - v) * d.factorial := by
      rw [hm, ← mul_assoc, ← pow_add, show d - 1 - v + v = d - 1 by omega]
    exact_mod_cast hnat
  rw [heq]
  exact isPInt_div_nat hp (isPInt_nat hp _) hm_ne hm_ndvd

lemma isPInt_fermat {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : IsPInt p q) :
    IsPInt p ((q ^ p - q) / p) := by
  have : Fact p.Prime := ⟨hp⟩
  set a : ℤ := q.num
  set d : ℕ := q.den
  have hd_pos : 0 < d := Nat.pos_of_ne_zero q.den_nz
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hq_eq : q = (a : ℚ) / (d : ℚ) := (Rat.num_div_den q).symm
  have hnum_dvd : (p : ℤ) ∣ a ^ p - a * (d : ℤ) ^ (p - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_natCast]
    have hd_ne : (d : ZMod p) ≠ 0 := by
      intro hz
      rw [ZMod.natCast_eq_zero_iff] at hz
      exact hq hz
    rw [ZMod.pow_card, ZMod.pow_card_sub_one_eq_one hd_ne, mul_one, sub_self]
  rcases hnum_dvd with ⟨z, hz⟩
  have heq : (q ^ p - q) / p = (z : ℚ) / ((d ^ p : ℕ) : ℚ) := by
    rw [hq_eq]
    have hdp0 : ((d : ℚ) ^ p) ≠ 0 := pow_ne_zero p hd0
    have hnum_q : (a : ℚ) ^ p - (a : ℚ) * (d : ℚ) ^ (p - 1) = (p : ℚ) * (z : ℚ) := by
      exact_mod_cast hz
    calc (((a : ℚ) / (d : ℚ)) ^ p - (a : ℚ) / (d : ℚ)) / (p : ℚ)
        = (((a : ℚ) ^ p - (a : ℚ) * (d : ℚ) ^ (p - 1)) / (d : ℚ) ^ p) / (p : ℚ) := by
          rw [div_pow]
          have hd_pow : (d : ℚ) ^ p = (d : ℚ) * (d : ℚ) ^ (p - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
          rw [hd_pow]
          field_simp
      _ = ((p : ℚ) * (z : ℚ) / (d : ℚ) ^ p) / (p : ℚ) := by rw [hnum_q]
      _ = (z : ℚ) / ((d ^ p : ℕ) : ℚ) := by
          push_cast
          field_simp
  rw [heq]
  exact isPInt_z_div_nat hp z (pow_ne_zero p hd_pos.ne') fun h => hq (hp.dvd_of_dvd_pow h)

def IsPIntPoly (p : ℕ) (P : Polynomial ℚ) : Prop := ∀ k, IsPInt p (P.coeff k)

def IsPDvdPoly (p : ℕ) (P : Polynomial ℚ) : Prop := ∀ k, IsPInt p (P.coeff k / p)

lemma isPIntPoly_zero {p : ℕ} (hp : p.Prime) : IsPIntPoly p 0 := fun _ => by
  simpa using isPInt_zero hp

lemma isPIntPoly_one {p : ℕ} (hp : p.Prime) : IsPIntPoly p 1 := fun k => by
  simp only [Polynomial.coeff_one]
  split_ifs
  · exact isPInt_one hp
  · exact isPInt_zero hp

lemma isPIntPoly_C {p : ℕ} {q : ℚ} (hp : p.Prime) (hq : IsPInt p q) :
    IsPIntPoly p (Polynomial.C q) := fun k => by
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hq
  · exact isPInt_zero hp

lemma isPIntPoly_X_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    IsPIntPoly p (Polynomial.X ^ n) := fun k => by
  rw [Polynomial.coeff_X_pow]
  split_ifs
  · exact isPInt_one hp
  · exact isPInt_zero hp

lemma isPIntPoly_add {p : ℕ} (hp : p.Prime) {P Q : Polynomial ℚ}
    (hP : IsPIntPoly p P) (hQ : IsPIntPoly p Q) : IsPIntPoly p (P + Q) := fun k => by
  rw [Polynomial.coeff_add]
  exact isPInt_add hp (hP k) (hQ k)

lemma isPIntPoly_sub {p : ℕ} (hp : p.Prime) {P Q : Polynomial ℚ}
    (hP : IsPIntPoly p P) (hQ : IsPIntPoly p Q) : IsPIntPoly p (P - Q) := fun k => by
  rw [Polynomial.coeff_sub]
  exact isPInt_sub hp (hP k) (hQ k)

lemma isPIntPoly_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → Polynomial ℚ)
    (hf : ∀ i ∈ s, IsPIntPoly p (f i)) : IsPIntPoly p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isPIntPoly_zero hp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPIntPoly_add hp (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isPIntPoly_smul {p : ℕ} (hp : p.Prime) {c : ℚ} (hc : IsPInt p c) {P : Polynomial ℚ}
    (hP : IsPIntPoly p P) : IsPIntPoly p (c • P) := fun k => by
  rw [Polynomial.coeff_smul, smul_eq_mul]
  exact isPInt_mul hp hc (hP k)

lemma isPIntPoly_mul {p : ℕ} (hp : p.Prime) {P Q : Polynomial ℚ}
    (hP : IsPIntPoly p P) (hQ : IsPIntPoly p Q) : IsPIntPoly p (P * Q) := fun k => by
  rw [Polynomial.coeff_mul]
  have hsum : ∀ s : Finset (ℕ × ℕ), (∀ x ∈ s, IsPInt p (P.coeff x.1 * Q.coeff x.2)) →
      IsPInt p (∑ x ∈ s, P.coeff x.1 * Q.coeff x.2) := by
    intro s hs
    induction s using Finset.induction with
    | empty => simpa using isPInt_zero hp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isPInt_add hp (hs a (Finset.mem_insert_self a s))
        (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))
  exact hsum _ fun x _ => isPInt_mul hp (hP x.1) (hQ x.2)

lemma isPIntPoly_pow {p : ℕ} (hp : p.Prime) {P : Polynomial ℚ}
    (hP : IsPIntPoly p P) (n : ℕ) : IsPIntPoly p (P ^ n) := by
  induction n with
  | zero => simpa using isPIntPoly_one hp
  | succ n ih => simpa [pow_succ] using isPIntPoly_mul hp ih hP

lemma coeff_comp_X_pow {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d) (P : Polynomial R) (j : ℕ) :
    (P.comp (Polynomial.X ^ d)).coeff j = if d ∣ j then P.coeff (j / d) else 0 := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
  simp only [Polynomial.finsetSum_coeff, ← pow_mul, Polynomial.coeff_C_mul_X_pow]
  by_cases hdj : d ∣ j
  · rw [if_pos hdj]
    rcases hdj with ⟨k, rfl⟩
    rw [Nat.mul_div_cancel_left k (by omega)]
    by_cases hk : k ∈ P.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        rw [if_neg]
        intro h
        exact hik (Nat.eq_of_mul_eq_mul_left (by omega) h.symm)
      · intro h; exact absurd hk h
    · rw [Polynomial.notMem_support_iff.mp hk, Finset.sum_eq_zero]
      intro i hi
      rw [if_neg]
      intro h
      have : i = k := Nat.eq_of_mul_eq_mul_left (by omega) h.symm
      subst this
      exact hk hi
  · rw [if_neg hdj, Finset.sum_eq_zero]
    intro i _
    rw [if_neg]
    intro h
    exact hdj ⟨i, h⟩

lemma isPIntPoly_comp_X_pow {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) {P : Polynomial ℚ}
    (hP : IsPIntPoly p P) : IsPIntPoly p (P.comp (Polynomial.X ^ d)) := fun k => by
  rw [coeff_comp_X_pow hd]
  split_ifs
  · exact hP (k / d)
  · exact isPInt_zero hp

lemma isPIntPoly_map_int {p : ℕ} (hp : p.Prime) (P : Polynomial ℤ) :
    IsPIntPoly p (P.map (Int.castRingHom ℚ)) := fun k => by
  rw [Polynomial.coeff_map, eq_intCast]
  exact isPInt_int hp (P.coeff k)

lemma isPIntPoly_R {p : ℕ} (hp : p.Prime) (n : ℕ) : IsPIntPoly p (R n) := by
  rw [R_eq_map_R_int]
  exact isPIntPoly_map_int hp (R_int n)

lemma isPDvdPoly_zero {p : ℕ} (hp : p.Prime) : IsPDvdPoly p 0 := fun _ => by
  simpa using isPInt_zero hp

lemma isPDvdPoly_add {p : ℕ} (hp : p.Prime) {P Q : Polynomial ℚ}
    (hP : IsPDvdPoly p P) (hQ : IsPDvdPoly p Q) : IsPDvdPoly p (P + Q) := fun k => by
  rw [Polynomial.coeff_add, add_div]
  exact isPInt_add hp (hP k) (hQ k)

lemma isPDvdPoly_sub {p : ℕ} (hp : p.Prime) {P Q : Polynomial ℚ}
    (hP : IsPDvdPoly p P) (hQ : IsPDvdPoly p Q) : IsPDvdPoly p (P - Q) := fun k => by
  rw [Polynomial.coeff_sub, sub_div]
  exact isPInt_sub hp (hP k) (hQ k)

lemma isPDvdPoly_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → Polynomial ℚ)
    (hf : ∀ i ∈ s, IsPDvdPoly p (f i)) : IsPDvdPoly p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isPDvdPoly_zero hp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPDvdPoly_add hp (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isPDvdPoly_smul_prime {p : ℕ} (hp : p.Prime) {P : Polynomial ℚ}
    (hP : IsPIntPoly p P) : IsPDvdPoly p ((p : ℚ) • P) := fun k => by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [Polynomial.coeff_smul, smul_eq_mul, mul_div_cancel_left₀ _ hp0]
  exact hP k

lemma isPIntPoly_of_isPDvdPoly_smul {p : ℕ} (hp : p.Prime) {P : Polynomial ℚ}
    (hP : IsPDvdPoly p ((p : ℚ) • P)) : IsPIntPoly p P := fun k => by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h := hP k
  rwa [Polynomial.coeff_smul, smul_eq_mul, mul_div_cancel_left₀ _ hp0] at h

lemma isPDvdPoly_mul_left {p : ℕ} (hp : p.Prime) {A B : Polynomial ℚ}
    (hA : IsPIntPoly p A) (hB : IsPDvdPoly p B) : IsPDvdPoly p (A * B) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set B' : Polynomial ℚ := ((1 / (p : ℚ)) • B)
  have hB' : IsPIntPoly p B' := fun k => by
    rw [Polynomial.coeff_smul, smul_eq_mul, one_div_mul_eq_div]
    exact hB k
  have hAB : A * B = (p : ℚ) • (A * B') := by
    ext k
    simp [B', smul_smul, hp0]
  rw [hAB]
  exact isPDvdPoly_smul_prime hp (isPIntPoly_mul hp hA hB')

lemma isPDvdPoly_mul_right {p : ℕ} (hp : p.Prime) {A B : Polynomial ℚ}
    (hA : IsPDvdPoly p A) (hB : IsPIntPoly p B) : IsPDvdPoly p (A * B) := by
  rw [mul_comm]
  exact isPDvdPoly_mul_left hp hB hA

lemma isPDvdPoly_smul {p : ℕ} (hp : p.Prime) {c : ℚ} (hc : IsPInt p c) {P : Polynomial ℚ}
    (hP : IsPDvdPoly p P) : IsPDvdPoly p (c • P) := by
  rw [← Polynomial.C_mul']
  exact isPDvdPoly_mul_left hp (isPIntPoly_C hp hc) hP

lemma isPDvdPoly_sum_pow_sub {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (f : ι → Polynomial ℚ) (hf : ∀ i ∈ s, IsPIntPoly p (f i)) :
    IsPDvdPoly p ((∑ i ∈ s, f i) ^ p - ∑ i ∈ s, f i ^ p) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, zero_pow hp.ne_zero, sub_self]
    exact isPDvdPoly_zero hp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    set A := f a
    set B := ∑ i ∈ s, f i
    have hA : IsPIntPoly p A := hf a (Finset.mem_insert_self a s)
    have hB : IsPIntPoly p B := isPIntPoly_sum hp s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hAB : (A + B) ^ p - (A ^ p + B ^ p) =
        ∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : ℚ) • (A ^ k * B ^ (p - k)) := by
      rw [add_pow, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p + 1)]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      rw [Finset.sum_Ico_succ_top hp.one_le]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
      have hcongr : ∑ k ∈ Finset.Ico 1 p, A ^ k * B ^ (p - k) * (Nat.choose p k : Polynomial ℚ) =
          ∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : ℚ) • (A ^ k * B ^ (p - k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm _ (Nat.choose p k : Polynomial ℚ), ← nsmul_eq_mul,
          ← Nat.cast_smul_eq_nsmul ℚ]
      rw [hcongr]
      ring
    have hsplit : (A + B) ^ p - (A ^ p + ∑ i ∈ s, f i ^ p) =
        ((A + B) ^ p - (A ^ p + B ^ p)) + (B ^ p - ∑ i ∈ s, f i ^ p) := by ring
    rw [hsplit]
    refine isPDvdPoly_add hp ?_ (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [hAB]
    refine isPDvdPoly_sum hp _ _ fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    obtain ⟨m, hm⟩ := hp.dvd_choose_self (by omega) hk.2
    have hmul : (Nat.choose p k : ℚ) • (A ^ k * B ^ (p - k)) =
        (p : ℚ) • ((m : ℚ) • (A ^ k * B ^ (p - k))) := by
      rw [smul_smul, ← Nat.cast_mul, ← hm]
    rw [hmul]
    exact isPDvdPoly_smul_prime hp (isPIntPoly_smul hp (isPInt_nat hp m)
      (isPIntPoly_mul hp (isPIntPoly_pow hp hA k) (isPIntPoly_pow hp hB (p - k))))

lemma isPDvdPoly_pow_sub_comp' {p : ℕ} (hp : p.Prime) {P : Polynomial ℚ}
    (hP : IsPIntPoly p P) : IsPDvdPoly p (P ^ p - P.comp (Polynomial.X ^ p)) := by
  have hP_sum : P = ∑ k ∈ P.support, Polynomial.C (P.coeff k) * Polynomial.X ^ k :=
    Polynomial.as_sum_support_C_mul_X_pow P
  have hcomp_sum : P.comp (Polynomial.X ^ p) =
      ∑ k ∈ P.support, Polynomial.C (P.coeff k) * Polynomial.X ^ (p * k) := by
    conv_lhs => rw [hP_sum]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul]
  have hsplit : P ^ p - P.comp (Polynomial.X ^ p) =
      ((∑ k ∈ P.support, Polynomial.C (P.coeff k) * Polynomial.X ^ k) ^ p -
        ∑ k ∈ P.support, (Polynomial.C (P.coeff k) * Polynomial.X ^ k) ^ p) +
      ∑ k ∈ P.support, ((Polynomial.C (P.coeff k) * Polynomial.X ^ k) ^ p -
        Polynomial.C (P.coeff k) * Polynomial.X ^ (p * k)) := by
    conv_lhs => arg 1; rw [hP_sum]
    rw [hcomp_sum, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  refine isPDvdPoly_add hp ?_ ?_
  · exact isPDvdPoly_sum_pow_sub hp P.support
      (fun k => Polynomial.C (P.coeff k) * Polynomial.X ^ k)
      fun k _ => isPIntPoly_mul hp (isPIntPoly_C hp (hP k)) (isPIntPoly_X_pow hp k)
  · refine isPDvdPoly_sum hp _ _ fun k _ => ?_
    have heq : (Polynomial.C (P.coeff k) * Polynomial.X ^ k) ^ p -
          Polynomial.C (P.coeff k) * Polynomial.X ^ (p * k) =
        (p : ℚ) • (Polynomial.C ((P.coeff k ^ p - P.coeff k) / (p : ℚ)) * Polynomial.X ^ (p * k)) := by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      ext j
      simp only [Polynomial.coeff_sub, mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm k p,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_smul, smul_eq_mul]
      split_ifs with hj
      · rw [mul_div_cancel₀ _ hp0]
      · simp
    rw [heq]
    exact isPDvdPoly_smul_prime hp
      (isPIntPoly_mul hp (isPIntPoly_C hp (isPInt_fermat hp (hP k))) (isPIntPoly_X_pow hp (p * k)))

/-! ### PowerSeries Dwork Argument -/

noncomputable def F_ps : PowerSeries (Polynomial ℚ) := PowerSeries.mk C

noncomputable def R_ps : PowerSeries (Polynomial ℚ) := PowerSeries.mk (fun j => R (j + 1))

lemma coeff_F_ps (n : ℕ) : PowerSeries.coeff n F_ps = C n := PowerSeries.coeff_mk _ _

lemma coeff_R_ps (n : ℕ) : PowerSeries.coeff n R_ps = R (n + 1) := PowerSeries.coeff_mk _ _

lemma constantCoeff_F_ps : PowerSeries.constantCoeff F_ps = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_F_ps, C]

lemma deriv_F_ps : PowerSeries.derivative (Polynomial ℚ) F_ps = R_ps * F_ps := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_derivative, coeff_F_ps, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_R_ps, coeff_F_ps]
  have hC : C (n + 1) = Polynomial.C (((n : ℚ) + 1)⁻¹) *
      ∑ j ∈ Finset.range (n + 1), R (j + 1) * C (n - j) := by
    rw [C]
  have hC_n1 : (n : Polynomial ℚ) + 1 = Polynomial.C ((n : ℚ) + 1) := by
    rw [← Polynomial.C_eq_natCast, ← Polynomial.C_1, ← Polynomial.C_add]
  rw [hC, hC_n1]
  rw [mul_comm (Polynomial.C _ * _) (Polynomial.C ((n : ℚ) + 1)), ← mul_assoc,
    ← Polynomial.C_mul]
  have hne : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [mul_inv_cancel₀ hne, Polynomial.C_1, one_mul]

lemma powerSeries_ode_unique {A_ps f g : PowerSeries (Polynomial ℚ)}
    (hf : PowerSeries.derivative (Polynomial ℚ) f = A_ps * f)
    (hg : PowerSeries.derivative (Polynomial ℚ) g = A_ps * g)
    (hc : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) : f = g := by
  refine PowerSeries.ext fun n => ?_
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hc
    · have h1 := congrArg (PowerSeries.coeff n) hf
      have h2 := congrArg (PowerSeries.coeff n) hg
      rw [PowerSeries.coeff_derivative] at h1 h2
      have hmul : PowerSeries.coeff n (A_ps * f) = PowerSeries.coeff n (A_ps * g) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        dsimp only
        rw [ih (n - k) (by omega)]
      have heq : PowerSeries.coeff (n + 1) f * ((n + 1 : ℕ) : Polynomial ℚ) =
          PowerSeries.coeff (n + 1) g * ((n + 1 : ℕ) : Polynomial ℚ) := by
        push_cast at h1 h2 ⊢
        rw [h1, hmul, ← h2]
      exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) heq

lemma coeff_pow_eq_zero_of_constantCoeff_zero {M : PowerSeries (Polynomial ℚ)}
    (hM : PowerSeries.constantCoeff M = 0) :
    ∀ d n : ℕ, n < d → PowerSeries.coeff n (M ^ d) = 0 := by
  intro d
  induction d with
  | zero => intro n hn; omega
  | succ d ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    dsimp only
    rcases eq_or_ne (n - k) 0 with hnk | hnk
    · rw [hnk, PowerSeries.coeff_zero_eq_constantCoeff, hM, mul_zero]
    · rw [ih k (by omega), zero_mul]

lemma isPDvdPoly_poly_sum_pow_sub {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (f : ι → Polynomial (Polynomial ℚ))
    (hf : ∀ i ∈ s, ∀ d, IsPIntPoly p ((f i).coeff d)) :
    ∀ d, IsPDvdPoly p (((∑ i ∈ s, f i) ^ p - ∑ i ∈ s, f i ^ p).coeff d) := by
  classical
  have hmul_int : ∀ A B : Polynomial (Polynomial ℚ),
      (∀ d, IsPIntPoly p (A.coeff d)) → (∀ d, IsPIntPoly p (B.coeff d)) →
      ∀ d, IsPIntPoly p ((A * B).coeff d) := by
    intro A B hA hB d
    rw [Polynomial.coeff_mul]
    exact isPIntPoly_sum hp _ _ fun ⟨i, j⟩ _ => isPIntPoly_mul hp (hA i) (hB j)
  have hpow_int : ∀ A : Polynomial (Polynomial ℚ),
      (∀ d, IsPIntPoly p (A.coeff d)) → ∀ k d, IsPIntPoly p ((A ^ k).coeff d) := by
    intro A hA k
    induction k with
    | zero =>
      intro d
      rw [pow_zero, Polynomial.coeff_one]
      split_ifs
      · exact isPIntPoly_one hp
      · exact isPIntPoly_zero hp
    | succ k ih =>
      intro d
      rw [pow_succ]
      exact hmul_int _ _ ih hA d
  induction s using Finset.induction with
  | empty =>
    intro d
    simp only [Finset.sum_empty, zero_pow hp.ne_zero, sub_self, Polynomial.coeff_zero]
    exact isPDvdPoly_zero hp
  | @insert a s ha ih =>
    intro d
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    set A := f a
    set B := ∑ i ∈ s, f i
    have hA : ∀ k, IsPIntPoly p (A.coeff k) := hf a (Finset.mem_insert_self a s)
    have hB : ∀ k, IsPIntPoly p (B.coeff k) := by
      intro k
      rw [Polynomial.finsetSum_coeff]
      exact isPIntPoly_sum hp s _ fun i hi => hf i (Finset.mem_insert_of_mem hi) k
    have hAB : (A + B) ^ p - (A ^ p + B ^ p) =
        ∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : ℚ) • (A ^ k * B ^ (p - k)) := by
      rw [add_pow, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p + 1)]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      rw [Finset.sum_Ico_succ_top hp.one_le]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
      have hcongr : ∑ k ∈ Finset.Ico 1 p,
            A ^ k * B ^ (p - k) * (Nat.choose p k : Polynomial (Polynomial ℚ)) =
          ∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : ℚ) • (A ^ k * B ^ (p - k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm _ (Nat.choose p k : Polynomial (Polynomial ℚ)), ← nsmul_eq_mul,
          ← Nat.cast_smul_eq_nsmul ℚ]
      rw [hcongr]
      ring
    have hsplit : (A + B) ^ p - (A ^ p + ∑ i ∈ s, f i ^ p) =
        ((A + B) ^ p - (A ^ p + B ^ p)) + (B ^ p - ∑ i ∈ s, f i ^ p) := by ring
    rw [hsplit, Polynomial.coeff_add]
    refine isPDvdPoly_add hp ?_ (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) d)
    rw [hAB, Polynomial.finsetSum_coeff]
    refine isPDvdPoly_sum hp _ _ fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    obtain ⟨m, hm⟩ := hp.dvd_choose_self (by omega) hk.2
    rw [Polynomial.coeff_smul, hm, Nat.cast_mul, mul_smul]
    have hint : IsPIntPoly p ((m : ℚ) • (A ^ k * B ^ (p - k)).coeff d) :=
      isPIntPoly_smul hp (isPInt_nat hp m)
        (hmul_int _ _ (hpow_int A hA k) (hpow_int B hB (p - k)) d)
    exact isPDvdPoly_smul_prime hp hint

noncomputable def sigmaP (p : ℕ) : Polynomial ℚ →+* Polynomial ℚ :=
  Polynomial.compRingHom (Polynomial.X ^ p)

noncomputable def F_p_ps (p : ℕ) (hp : p.Prime) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.expand p hp.ne_zero (F_ps.map (sigmaP p))

noncomputable def S_ps (p : ℕ) (hp : p.Prime) : PowerSeries (Polynomial ℚ) :=
  (p : ℚ) • (PowerSeries.X ^ (p - 1) * PowerSeries.expand p hp.ne_zero (R_ps.map (sigmaP p)))

lemma constantCoeff_F_p_ps (p : ℕ) (hp : p.Prime) :
    PowerSeries.constantCoeff (F_p_ps p hp) = 1 := by
  rw [F_p_ps, PowerSeries.constantCoeff_expand, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_F_ps, map_one]

lemma deriv_F_p_ps (p : ℕ) (hp : p.Prime) :
    PowerSeries.derivative (Polynomial ℚ) (F_p_ps p hp) = S_ps p hp * F_p_ps p hp := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_derivative]
  have hS_mul : S_ps p hp * F_p_ps p hp =
      (p : ℚ) • (PowerSeries.X ^ (p - 1) *
        PowerSeries.expand p hp.ne_zero ((R_ps * F_ps).map (sigmaP p))) := by
    simp only [S_ps, F_p_ps, map_mul, smul_mul_assoc, mul_assoc]
  rw [hS_mul, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul']
  by_cases hdiv : p ∣ n + 1
  · rcases hdiv with ⟨k1, hk1⟩
    have hk1_pos : 1 ≤ k1 := by
      by_contra h0
      have hk0 : k1 = 0 := by omega
      rw [hk0, mul_zero] at hk1
      omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k1 ≠ 0)
    rw [Nat.succ_eq_add_one] at hk1
    have hnp : p - 1 ≤ n := by
      have hp_le : p ≤ p * (k + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos k)
      omega
    have hsub_eq : n - (p - 1) = p * k := by
      zify [hnp, hp.one_le]
      linarith
    rw [if_pos hnp, hsub_eq, PowerSeries.coeff_expand_mul]
    have hLHS : PowerSeries.coeff (n + 1) (F_p_ps p hp) = sigmaP p (C (k + 1)) := by
      simp [F_p_ps, hk1, PowerSeries.coeff_expand_mul, coeff_F_ps]
    have hn_cast : (n : Polynomial ℚ) + 1 = (p : Polynomial ℚ) * ((k : Polynomial ℚ) + 1) := by
      exact_mod_cast hk1
    rw [hLHS, hn_cast]
    have hderiv_k : PowerSeries.coeff k (R_ps * F_ps) =
        C (k + 1) * ((k + 1 : ℕ) : Polynomial ℚ) := by
      rw [← deriv_F_ps, PowerSeries.coeff_derivative, coeff_F_ps]
      push_cast
      rfl
    rw [PowerSeries.coeff_map, hderiv_k, map_mul, map_natCast,
      Nat.cast_smul_eq_nsmul ℚ p _, nsmul_eq_mul]
    push_cast
    ring
  · rw [F_p_ps, PowerSeries.coeff_expand_of_not_dvd p hp.ne_zero _ hdiv, zero_mul]
    split_ifs with hnp
    · have hnd_sub : ¬ p ∣ n - (p - 1) := by
        intro ⟨q, hq⟩
        apply hdiv
        refine ⟨q + 1, ?_⟩
        zify [hnp, hp.one_le] at hq ⊢
        linarith
      rw [PowerSeries.coeff_expand_of_not_dvd p hp.ne_zero _ hnd_sub, smul_zero]
    · rw [smul_zero]

noncomputable def uFp (p : ℕ) (hp : p.Prime) : (PowerSeries (Polynomial ℚ))ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [constantCoeff_F_p_ps p hp]; exact isUnit_one)).unit

lemma uFp_coe (p : ℕ) (hp : p.Prime) :
    (uFp p hp : PowerSeries (Polynomial ℚ)) = F_p_ps p hp := by
  unfold uFp
  exact IsUnit.unit_spec _

noncomputable def G_ps (p : ℕ) (hp : p.Prime) : PowerSeries (Polynomial ℚ) :=
  F_ps ^ p * ((uFp p hp)⁻¹ : (PowerSeries (Polynomial ℚ))ˣ).val

lemma F_ps_pow_eq (p : ℕ) (hp : p.Prime) : F_ps ^ p = G_ps p hp * F_p_ps p hp := by
  rw [G_ps, ← uFp_coe p hp, mul_assoc, Units.inv_mul, mul_one]

lemma constantCoeff_G_ps (p : ℕ) (hp : p.Prime) :
    PowerSeries.constantCoeff (G_ps p hp) = 1 := by
  have h1 : PowerSeries.constantCoeff
      ((uFp p hp : PowerSeries (Polynomial ℚ)) *
        ((uFp p hp)⁻¹ : (PowerSeries (Polynomial ℚ))ˣ).val) = 1 := by
    simp
  rw [map_mul, uFp_coe, constantCoeff_F_p_ps, one_mul] at h1
  rw [G_ps, map_mul, map_pow, constantCoeff_F_ps, one_pow, one_mul, h1]

noncomputable def L_deriv_ps (p : ℕ) (hp : p.Prime) : PowerSeries (Polynomial ℚ) :=
  (p : ℚ) • R_ps - S_ps p hp

lemma ps_deriv_mul (f g : PowerSeries (Polynomial ℚ)) :
    PowerSeries.derivative (Polynomial ℚ) (f * g) =
      f * PowerSeries.derivative (Polynomial ℚ) g +
      PowerSeries.derivative (Polynomial ℚ) f * g := by
  refine PowerSeries.ext fun n => ?_
  rw [map_add, PowerSeries.coeff_derivative, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  simp only [PowerSeries.coeff_derivative]
  have h1 : (∑ i ∈ Finset.range (n + 1),
      PowerSeries.coeff i f * (PowerSeries.coeff (n - i + 1) g * (((n - i : ℕ) : Polynomial ℚ) + 1))) =
      ∑ i ∈ Finset.range (n + 2),
        PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g *
          ((n + 1 - i : ℕ) : Polynomial ℚ) := by
    symm
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hnat : n - i + 1 = n + 1 - i := by omega
    have hc : ((n - i : ℕ) : Polynomial ℚ) + 1 = ((n + 1 - i : ℕ) : Polynomial ℚ) := by
      have hc0 : (((n - i : ℕ) + 1 : ℕ) : Polynomial ℚ) = ((n + 1 - i : ℕ) : Polynomial ℚ) :=
        congrArg Nat.cast hnat
      simpa using hc0
    rw [hnat, hc, mul_assoc]
  have h2 : (∑ i ∈ Finset.range (n + 1),
      PowerSeries.coeff (i + 1) f * ((i : Polynomial ℚ) + 1) * PowerSeries.coeff (n - i) g) =
      ∑ i ∈ Finset.range (n + 2),
        PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g * (i : Polynomial ℚ) := by
    symm
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show n + 1 - (i + 1) = n - i by omega]
    push_cast
    ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hcast : ((n + 1 - i : ℕ) : Polynomial ℚ) + (i : Polynomial ℚ) = (n : Polynomial ℚ) + 1 := by
    have hnat : (n + 1 - i) + i = n + 1 := by omega
    have hc0 : (((n + 1 - i) + i : ℕ) : Polynomial ℚ) = ((n + 1 : ℕ) : Polynomial ℚ) :=
      congrArg Nat.cast hnat
    simpa using hc0
  calc PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g * ((n : Polynomial ℚ) + 1)
      = PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g *
          (((n + 1 - i : ℕ) : Polynomial ℚ) + (i : Polynomial ℚ)) := by rw [hcast]
    _ = PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g *
            ((n + 1 - i : ℕ) : Polynomial ℚ) +
          PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g * (i : Polynomial ℚ) := by
        ring

lemma deriv_G_ps (p : ℕ) (hp : p.Prime) :
    PowerSeries.derivative (Polynomial ℚ) (G_ps p hp) = L_deriv_ps p hp * G_ps p hp := by
  have hFp_inv : F_p_ps p hp * ((uFp p hp)⁻¹ : (PowerSeries (Polynomial ℚ))ˣ).val = 1 := by
    rw [← uFp_coe p hp]
    simp
  have hinv_deriv : PowerSeries.derivative (Polynomial ℚ)
      ((uFp p hp)⁻¹ : (PowerSeries (Polynomial ℚ))ˣ).val =
      -(((uFp p hp)⁻¹ : (PowerSeries (Polynomial ℚ))ˣ).val) ^ 2 *
        (S_ps p hp * F_p_ps p hp) := by
    have hd1 := congrArg (PowerSeries.derivative (Polynomial ℚ)) hFp_inv
    rw [ps_deriv_mul, deriv_F_p_ps, PowerSeries.derivative_one] at hd1
    have hd2 := congrArg
      (fun x => ((uFp p hp)⁻¹ : (PowerSeries (Polynomial ℚ))ˣ).val * x) hd1
    rw [mul_zero] at hd2
    have hmul_inv : ((uFp p hp)⁻¹ : (PowerSeries (Polynomial ℚ))ˣ).val * F_p_ps p hp = 1 := by
      rw [mul_comm, hFp_inv]
    linear_combination hd2 - PowerSeries.derivative (Polynomial ℚ)
      ((uFp p hp)⁻¹ : (PowerSeries (Polynomial ℚ))ˣ).val * hmul_inv
  have h1 : PowerSeries.derivative (Polynomial ℚ) (G_ps p hp) =
      PowerSeries.derivative (Polynomial ℚ) (F_ps ^ p) *
        ((uFp p hp)⁻¹ : (PowerSeries (Polynomial ℚ))ˣ).val +
      F_ps ^ p * PowerSeries.derivative (Polynomial ℚ)
        ((uFp p hp)⁻¹ : (PowerSeries (Polynomial ℚ))ˣ).val := by
    rw [G_ps, ps_deriv_mul]
    ring
  rw [PowerSeries.derivative_pow, deriv_F_ps, hinv_deriv] at h1
  have hp_smul : (p : ℚ) • R_ps = (p : PowerSeries (Polynomial ℚ)) * R_ps := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  have hF_pow : F_ps ^ (p - 1) * F_ps = F_ps ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
  calc PowerSeries.derivative (Polynomial ℚ) (G_ps p hp)
      = (↑p * F_ps ^ (p - 1) * (R_ps * F_ps)) *
            ((uFp p hp)⁻¹ : (PowerSeries (Polynomial ℚ))ˣ).val +
          F_ps ^ p * (-(((uFp p hp)⁻¹ : (PowerSeries (Polynomial ℚ))ˣ).val) ^ 2 *
            (S_ps p hp * F_p_ps p hp)) := h1
    _ = ((p : PowerSeries (Polynomial ℚ)) * R_ps) *
          ((F_ps ^ (p - 1) * F_ps) * ((uFp p hp)⁻¹ : (PowerSeries (Polynomial ℚ))ˣ).val) -
          S_ps p hp * (F_ps ^ p * ((uFp p hp)⁻¹ : (PowerSeries (Polynomial ℚ))ˣ).val) *
            (F_p_ps p hp * ((uFp p hp)⁻¹ : (PowerSeries (Polynomial ℚ))ˣ).val) := by
        ring
    _ = ((p : ℚ) • R_ps) * G_ps p hp - S_ps p hp * G_ps p hp * 1 := by
        rw [hp_smul, hF_pow, hFp_inv]
        rfl
    _ = L_deriv_ps p hp * G_ps p hp := by simp only [L_deriv_ps]; ring

noncomputable def M_ps (p : ℕ) (hp : p.Prime) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun m =>
    if m = 0 then 0 else (1 / ((p : ℚ) * m)) • PowerSeries.coeff (m - 1) (L_deriv_ps p hp)

noncomputable def L_ps (p : ℕ) (hp : p.Prime) : PowerSeries (Polynomial ℚ) :=
  (p : ℚ) • M_ps p hp

lemma constantCoeff_M_ps (p : ℕ) (hp : p.Prime) : PowerSeries.constantCoeff (M_ps p hp) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, M_ps, PowerSeries.coeff_mk, if_pos rfl]

lemma constantCoeff_L_ps (p : ℕ) (hp : p.Prime) : PowerSeries.constantCoeff (L_ps p hp) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, L_ps, PowerSeries.coeff_smul,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_M_ps, smul_zero]

lemma deriv_L_ps (p : ℕ) (hp : p.Prime) :
    PowerSeries.derivative (Polynomial ℚ) (L_ps p hp) = L_deriv_ps p hp := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_derivative, L_ps, PowerSeries.coeff_smul, M_ps, PowerSeries.coeff_mk,
    if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
  have hmul_nat : ∀ P : Polynomial ℚ,
      P * ((n : Polynomial ℚ) + 1) = ((n + 1 : ℕ) : ℚ) • P := by
    intro P
    rw [show (n : Polynomial ℚ) + 1 = Polynomial.C ((n + 1 : ℕ) : ℚ) by
      rw [← Polynomial.C_eq_natCast, ← Polynomial.C_1, ← Polynomial.C_add]; push_cast; rfl,
      mul_comm, ← Polynomial.smul_eq_C_mul]
  rw [hmul_nat, smul_smul, smul_smul]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hn0 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hmul1 : ((n + 1 : ℕ) : ℚ) * (p : ℚ) * (1 / ((p : ℚ) * ((n + 1 : ℕ) : ℚ))) = 1 := by
    field_simp
  rw [hmul1, one_smul]

lemma isPIntPoly_coeff_M_ps (p : ℕ) (hp : p.Prime) (m : ℕ) :
    IsPIntPoly p (PowerSeries.coeff m (M_ps p hp)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [M_ps, PowerSeries.coeff_mk]
  split_ifs with hm0
  · exact isPIntPoly_zero hp
  · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    set n := m - 1
    have hmn : m = n + 1 := by omega
    have hL_coeff : PowerSeries.coeff n (L_deriv_ps p hp) =
        if p ∣ m then (p : ℚ) • (R m - sigmaP p (R (m / p)))
        else (p : ℚ) • R m := by
      simp only [L_deriv_ps, map_sub, PowerSeries.coeff_smul, coeff_R_ps,
        S_ps, PowerSeries.coeff_X_pow_mul']
      rw [← hmn]
      by_cases hpm : p ∣ m
      · rw [if_pos hpm]
        rcases hpm with ⟨k, rfl⟩
        have hk_pos : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, mul_zero] at hmn
          omega
        have hnp : p - 1 ≤ n := by
          have hp_le : p ≤ p * k := Nat.le_mul_of_pos_right p hk_pos
          omega
        have hsub : n - (p - 1) = p * (k - 1) := by
          have hk_mul : p * k = p * (k - 1) + p := by
            cases k with
            | zero => omega
            | succ k' => simp [Nat.mul_add]
          zify [hnp, hp.one_le]
          linarith
        rw [if_pos hnp, hsub, PowerSeries.coeff_expand_mul, PowerSeries.coeff_map, coeff_R_ps,
          Nat.mul_div_cancel_left k hp.pos, show k - 1 + 1 = k by omega, smul_sub]
      · rw [if_neg hpm]
        split_ifs with hnp
        · have hnd : ¬ p ∣ n - (p - 1) := fun ⟨q, hq⟩ => hpm ⟨q + 1, by
            zify [hnp, hp.one_le] at hq ⊢; linarith⟩
          rw [PowerSeries.coeff_expand_of_not_dvd p hp.ne_zero _ hnd, smul_zero, sub_zero]
        · rw [smul_zero, sub_zero]
    rw [hL_coeff]
    by_cases hpm : p ∣ m
    · rw [if_pos hpm]
      set k := m / p
      have hmk : m = p * k := (Nat.mul_div_cancel' hpm).symm
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk_eq0 : k = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hk0)
        rw [hk_eq0, mul_zero] at hmk
        omega
      set v := padicValNat p k
      have hpk_dvd : p ^ v ∣ k := pow_padicValNat_dvd
      rcases hpk_dvd with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        by_contra hq0
        have hq_eq0 : q = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hq0)
        rw [hq_eq0, mul_zero] at hq
        omega
      have hq_ndvd : ¬ p ∣ q := by
        intro ⟨t, ht⟩
        have : p ^ (v + 1) ∣ k := by rw [hq, ht, pow_succ]; exact ⟨t, by ring⟩
        have : v + 1 ≤ v := (padicValNat_dvd_iff_le (Nat.one_le_iff_ne_zero.mp hk_pos)).mp this
        omega
      have hm_eq : m = p ^ (v + 1) * q := by rw [hmk, hq, pow_succ]; ring
      have hk_eq : k = p ^ (v + 1 - 1) * q := by simpa using hq
      have hdvd_poly := R_int_dwork hp (by omega : 1 ≤ v + 1) hq_pos
      rw [← hm_eq, ← hk_eq] at hdvd_poly
      have hR_diff : R m - sigmaP p (R k) =
          (R_int m - (R_int k).comp (Polynomial.X ^ p)).map (Int.castRingHom ℚ) := by
        rw [R_eq_map_R_int m, R_eq_map_R_int k]
        simp only [sigmaP, Polynomial.coe_compRingHom, Polynomial.map_sub, Polynomial.map_comp,
          Polynomial.map_pow, Polynomial.map_X]
      have hsimpl : (1 / ((p : ℚ) * (m : ℚ))) • ((p : ℚ) • (R m - sigmaP p (R k))) =
          (1 / ((p ^ (v + 1) * q : ℕ) : ℚ)) • (R m - sigmaP p (R k)) := by
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        rw [← hm_eq, smul_smul]
        congr 1
        field_simp
      rw [hsimpl, hR_diff]
      intro j
      rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_map, eq_intCast]
      obtain ⟨z, hz⟩ := hdvd_poly j
      rw [hz]
      have hpv0 : ((p : ℚ) ^ (v + 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hdiv_eq : 1 / ((p : ℚ) ^ (v + 1) * (q : ℚ)) * ((p : ℚ) ^ (v + 1) * (z : ℚ)) =
          (z : ℚ) / (q : ℚ) := by field_simp
      push_cast
      rw [hdiv_eq]
      exact isPInt_z_div_nat hp z (Nat.one_le_iff_ne_zero.mp hq_pos) hq_ndvd
    · rw [if_neg hpm, smul_smul]
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hsimpl : 1 / ((p : ℚ) * (m : ℚ)) * (p : ℚ) = 1 / (m : ℚ) := by field_simp
      rw [hsimpl]
      exact isPIntPoly_smul hp (isPInt_z_div_nat hp 1 hm0 hpm) (isPIntPoly_R hp m)

lemma isPDvdPoly_coeff_G_ps (p : ℕ) (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    IsPDvdPoly p (PowerSeries.coeff n (G_ps p hp)) := by
  have hM_pow_int : ∀ d m : ℕ, IsPIntPoly p (PowerSeries.coeff m (M_ps p hp ^ d)) := by
    intro d
    induction d with
    | zero =>
      intro m
      rw [pow_zero, PowerSeries.coeff_one]
      split_ifs
      · exact isPIntPoly_one hp
      · exact isPIntPoly_zero hp
    | succ d ih =>
      intro m
      rw [pow_succ, PowerSeries.coeff_mul]
      exact isPIntPoly_sum hp _ _ fun ⟨i, j⟩ _ => isPIntPoly_mul hp (ih i) (isPIntPoly_coeff_M_ps p hp j)
  have hhasSubst : PowerSeries.HasSubst (L_ps p hp) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_L_ps p hp)
  have hG_eq_E : G_ps p hp = (PowerSeries.exp (Polynomial ℚ)).subst (L_ps p hp) := by
    refine powerSeries_ode_unique (deriv_G_ps p hp) ?_ ?_
    · rw [PowerSeries.derivative_subst hhasSubst, PowerSeries.derivative_exp, deriv_L_ps, mul_comm]
    · rw [constantCoeff_G_ps, ← PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.coeff_subst' hhasSubst]
      have hfin0 : (finsum fun d => PowerSeries.coeff d (PowerSeries.exp (Polynomial ℚ)) •
            PowerSeries.coeff 0 ((L_ps p hp) ^ d)) =
          ∑ d ∈ ({0} : Finset ℕ), PowerSeries.coeff d (PowerSeries.exp (Polynomial ℚ)) •
            PowerSeries.coeff 0 ((L_ps p hp) ^ d) := by
        refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
        rw [Function.mem_support] at hd
        rw [Finset.mem_coe, Finset.mem_singleton]
        by_contra hne
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
        exact hd (by simp [pow_succ, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
          constantCoeff_L_ps])
      rw [hfin0, Finset.sum_singleton]
      simp
  rw [hG_eq_E, PowerSeries.coeff_subst' hhasSubst]
  have hfin : (finsum fun d => PowerSeries.coeff d (PowerSeries.exp (Polynomial ℚ)) •
        PowerSeries.coeff n ((L_ps p hp) ^ d)) =
      ∑ d ∈ Finset.range (n + 1),
        PowerSeries.coeff d (PowerSeries.exp (Polynomial ℚ)) •
          PowerSeries.coeff n ((L_ps p hp) ^ d) := by
    refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hle
    have hlt : n < d := by omega
    have hL0 : PowerSeries.coeff n ((L_ps p hp) ^ d) = 0 :=
      coeff_pow_eq_zero_of_constantCoeff_zero (constantCoeff_L_ps p hp) d n hlt
    exact hd (by simp [hL0])
  rw [hfin]
  refine isPDvdPoly_sum hp _ _ fun d _ => ?_
  rcases d with _ | d
  · simp only [pow_zero, PowerSeries.coeff_one, if_neg (by omega : n ≠ 0), smul_zero]
    exact isPDvdPoly_zero hp
  · have hL_pow : (L_ps p hp) ^ (d + 1) = ((p : ℚ) ^ (d + 1)) • ((M_ps p hp) ^ (d + 1)) := by
      simp only [L_ps, smul_pow]
    rw [hL_pow, PowerSeries.coeff_smul, PowerSeries.coeff_exp, smul_eq_mul,
      Polynomial.algebraMap_eq]
    have heq : Polynomial.C (1 / ((d + 1).factorial : ℚ)) *
          (((p : ℚ) ^ (d + 1)) • PowerSeries.coeff n ((M_ps p hp) ^ (d + 1))) =
        (p : ℚ) • (((p : ℚ) ^ d / ((d + 1).factorial : ℚ)) •
          PowerSeries.coeff n ((M_ps p hp) ^ (d + 1))) := by
      ext k
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_smul, smul_eq_mul]
      rw [pow_succ']
      ring
    rw [heq]
    refine isPDvdPoly_smul_prime hp (isPIntPoly_smul hp ?_ (hM_pow_int (d + 1) n))
    simpa using isPInt_prime_pow_div_factorial hp (by omega : 1 ≤ d + 1)

lemma isPInt_C_all_primes (p : ℕ) (hp : p.Prime) : ∀ n : ℕ, IsPIntPoly p (C n) := by
  have hσ_int : ∀ P : Polynomial ℚ, IsPIntPoly p P → IsPIntPoly p (sigmaP p P) := by
    intro P hP
    have hcomp : P.comp (Polynomial.X ^ p) =
        ∑ k ∈ P.support, Polynomial.C (P.coeff k) * Polynomial.X ^ (p * k) := by
      conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow P]
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        ← pow_mul]
    rw [sigmaP, Polynomial.coe_compRingHom]
    dsimp only
    rw [hcomp]
    refine isPIntPoly_sum hp _ _ fun k _ => ?_
    intro d
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · exact hP k
    · exact isPInt_zero hp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simpa [C] using isPIntPoly_one hp
    · set m := n + 1
      have hm_pos : 1 ≤ m := by omega
      let A : Polynomial (Polynomial ℚ) := PowerSeries.trunc m F_ps
      let B : PowerSeries (Polynomial ℚ) := PowerSeries.mk fun k => C (m + k)
      have hF_split : F_ps = PowerSeries.X ^ m * B + (A : PowerSeries (Polynomial ℚ)) := by
        refine PowerSeries.ext fun k => ?_
        rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc,
          PowerSeries.coeff_X_pow_mul']
        by_cases hk : k < m
        · rw [if_neg (by omega), if_pos hk, zero_add, coeff_F_ps]
        · rw [if_pos (by omega), if_neg hk, add_zero, PowerSeries.coeff_mk, coeff_F_ps,
            show m + (k - m) = k by omega]
      have hFp_lhs : PowerSeries.coeff m (F_ps ^ p) =
          PowerSeries.coeff m ((A : PowerSeries (Polynomial ℚ)) ^ p) + (p : ℚ) • C m := by
        rw [hF_split, add_pow, map_sum,
          Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p + 1)]
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        congr 1
        rw [Finset.sum_eq_single 1]
        · simp only [pow_one, Nat.choose_one_right]
          have heq1 : PowerSeries.X ^ m * B * (A : PowerSeries (Polynomial ℚ)) ^ (p - 1) *
                (p : PowerSeries (Polynomial ℚ)) =
              PowerSeries.X ^ m * ((p : PowerSeries (Polynomial ℚ)) * B *
                (A : PowerSeries (Polynomial ℚ)) ^ (p - 1)) := by ring
          rw [heq1, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
            PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul, map_pow]
          have hcB : PowerSeries.constantCoeff B = C m := by
            rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, add_zero]
          have hcA : PowerSeries.constantCoeff (A : PowerSeries (Polynomial ℚ)) = 1 := by
            rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
              PowerSeries.coeff_trunc, if_pos (by omega : 0 < m), coeff_F_ps, C]
          have hcp : PowerSeries.constantCoeff (p : PowerSeries (Polynomial ℚ)) =
              (p : Polynomial ℚ) := by simp
          rw [hcB, hcA, one_pow, mul_one, hcp, ← Polynomial.C_eq_natCast,
            Polynomial.smul_eq_C_mul, mul_comm]
        · intro j hj hj1
          rw [Finset.mem_Ico] at hj
          have hj2 : 2 ≤ j := by omega
          rw [mul_pow, ← pow_mul]
          have h2m : m < m * j := by nlinarith
          have heq : PowerSeries.X ^ (m * j) * B ^ j *
                (A : PowerSeries (Polynomial ℚ)) ^ (p - j) *
                (Nat.choose p j : PowerSeries (Polynomial ℚ)) =
              PowerSeries.X ^ (m * j) * (B ^ j * (A : PowerSeries (Polynomial ℚ)) ^ (p - j) *
                (Nat.choose p j : PowerSeries (Polynomial ℚ))) := by ring
          rw [heq, PowerSeries.coeff_X_pow_mul', if_neg (Nat.not_le_of_lt h2m)]
        · intro h1; exfalso; apply h1; rw [Finset.mem_Ico]
          exact ⟨le_rfl, Nat.lt_succ_of_le (le_trans (by norm_num) hp.two_le)⟩
      have hGFp_rhs : PowerSeries.coeff m (G_ps p hp * F_p_ps p hp) =
          PowerSeries.coeff m (F_p_ps p hp) +
          ∑ k ∈ Finset.Ico 1 (m + 1),
            PowerSeries.coeff k (G_ps p hp) * PowerSeries.coeff (m - k) (F_p_ps p hp) := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ']
        have hG0 : PowerSeries.coeff 0 (G_ps p hp) = 1 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_G_ps]
        rw [Nat.sub_zero, hG0, one_mul, add_comm]
        congr 1
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
        · intro k₁ _ k₂ _ h; omega
        · intro k hk; rw [Finset.mem_Ico] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      have hmain_eq : (p : ℚ) • C m =
          (PowerSeries.coeff m (F_p_ps p hp) -
            PowerSeries.coeff m ((A : PowerSeries (Polynomial ℚ)) ^ p)) +
          ∑ k ∈ Finset.Ico 1 (m + 1),
            PowerSeries.coeff k (G_ps p hp) * PowerSeries.coeff (m - k) (F_p_ps p hp) := by
        have h1 := congrArg (PowerSeries.coeff m) (F_ps_pow_eq p hp)
        rw [hFp_lhs, hGFp_rhs] at h1
        linear_combination h1
      refine isPIntPoly_of_isPDvdPoly_smul hp ?_
      rw [hmain_eq]
      refine isPDvdPoly_add hp ?_ ?_
      · have hA_eq : A = ∑ j ∈ Finset.range m, Polynomial.monomial j (C j) := by
          ext k
          rw [Polynomial.finsetSum_coeff]
          have hA_coeff : A.coeff k = if k < m then C k else 0 := by
            rw [PowerSeries.coeff_trunc, coeff_F_ps]
          rw [hA_coeff]
          by_cases hk : k < m
          · rw [if_pos hk, Finset.sum_eq_single k]
            · simp
            · intro j _ hj; simp [Polynomial.coeff_monomial, hj]
            · intro h; exfalso; apply h; exact Finset.mem_range.mpr hk
          · rw [if_neg hk, Finset.sum_eq_zero]
            intro j hj
            rw [Finset.mem_range] at hj
            simp [Polynomial.coeff_monomial, show j ≠ k by omega]
        let A_p : Polynomial (Polynomial ℚ) :=
          ∑ j ∈ Finset.range m, Polynomial.monomial (p * j) (sigmaP p (C j))
        have hFp_eq_Ap : PowerSeries.coeff m (F_p_ps p hp) = A_p.coeff m := by
          rw [Polynomial.finsetSum_coeff]
          simp only [F_p_ps, PowerSeries.coeff_expand, PowerSeries.coeff_map, coeff_F_ps,
            Polynomial.coeff_monomial]
          by_cases hpm : p ∣ m
          · rw [if_pos hpm]
            rcases hpm with ⟨k, hk_eq⟩
            have hk_pos : 1 ≤ k := by
              by_contra hk0
              have hk0' : k = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hk0)
              rw [hk0', mul_zero] at hk_eq
              omega
            have hk_lt : k < p * k := by nlinarith [hp.two_le]
            rw [hk_eq, Nat.mul_div_cancel_left k hp.pos, Finset.sum_eq_single k]
            · simp
            · intro j _ hj
              rw [if_neg]
              intro h
              exact hj (Nat.eq_of_mul_eq_mul_left hp.pos h)
            · intro h; exfalso; apply h; rw [Finset.mem_range]; exact hk_lt
          · rw [if_neg hpm, Finset.sum_eq_zero]
            intro j _
            rw [if_neg]
            intro h
            exact hpm ⟨j, h.symm⟩
        have hAp_pow_eq : PowerSeries.coeff m ((A : PowerSeries (Polynomial ℚ)) ^ p) =
            (A ^ p).coeff m := by
          have hcoe_pow : ∀ k : ℕ, (A : PowerSeries (Polynomial ℚ)) ^ k =
              ((A ^ k : Polynomial (Polynomial ℚ)) : PowerSeries (Polynomial ℚ)) := by
            intro k
            induction k with
            | zero => simp
            | succ k ih => rw [pow_succ, pow_succ, ih, Polynomial.coe_mul]
          rw [hcoe_pow p, Polynomial.coeff_coe]
        rw [hFp_eq_Ap, hAp_pow_eq, ← Polynomial.coeff_sub]
        have hsub_eq : A_p - A ^ p =
            (∑ j ∈ Finset.range m, (Polynomial.monomial (p * j) (sigmaP p (C j)) -
              (Polynomial.monomial j (C j)) ^ p)) +
            (∑ j ∈ Finset.range m, (Polynomial.monomial j (C j)) ^ p - A ^ p) := by
          rw [Finset.sum_sub_distrib]
          ring
        rw [hsub_eq, Polynomial.coeff_add]
        refine isPDvdPoly_add hp ?_ ?_
        · rw [Polynomial.finsetSum_coeff]
          refine isPDvdPoly_sum hp _ _ fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [Polynomial.coeff_sub, Polynomial.monomial_pow, Polynomial.coeff_monomial,
            Polynomial.coeff_monomial, mul_comm j p]
          split_ifs
          · have hneg : sigmaP p (C j) - (C j) ^ p = -((C j) ^ p - sigmaP p (C j)) := by ring
            rw [hneg]
            have hpd := isPDvdPoly_pow_sub_comp' hp (ih j hj)
            intro k
            rw [Polynomial.coeff_neg, neg_div]
            simpa [sigmaP] using isPInt_neg (hpd k)
          · simp only [sub_zero]
            exact isPDvdPoly_zero hp
        · have hneg : ∑ j ∈ Finset.range m, (Polynomial.monomial j (C j)) ^ p - A ^ p =
              -(A ^ p - ∑ j ∈ Finset.range m, (Polynomial.monomial j (C j)) ^ p) := by ring
          rw [hneg, Polynomial.coeff_neg]
          have hpd := isPDvdPoly_poly_sum_pow_sub hp (Finset.range m)
            (fun j => Polynomial.monomial j (C j)) (fun j hj d => by
              rw [Finset.mem_range] at hj
              rw [Polynomial.coeff_monomial]
              split_ifs
              · exact ih j hj
              · exact isPIntPoly_zero hp) m
          have hA_sub : (A ^ p - ∑ j ∈ Finset.range m, (Polynomial.monomial j (C j)) ^ p) =
              ((∑ j ∈ Finset.range m, Polynomial.monomial j (C j)) ^ p -
                ∑ j ∈ Finset.range m, (Polynomial.monomial j (C j)) ^ p) := by
            rw [← hA_eq]
          rw [← hA_sub] at hpd
          intro k
          rw [Polynomial.coeff_neg, neg_div]
          simpa using isPInt_neg (hpd k)
      · refine isPDvdPoly_sum hp _ _ fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        refine isPDvdPoly_mul_right hp (isPDvdPoly_coeff_G_ps p hp hk.1) ?_
        simp only [F_p_ps, PowerSeries.coeff_expand, PowerSeries.coeff_map, coeff_F_ps]
        split_ifs with hdiv
        · refine hσ_int _ (ih ((m - k) / p) ?_)
          have hle : (m - k) / p ≤ m - k := Nat.div_le_self _ _
          omega
        · exact isPIntPoly_zero hp

end OMA.Proof_oeis_a255905

theorem OMA.solution : type_of% @OMA.S_oeis_a255905.main := by
  intro n k
  have hden : ((OMA.S_oeis_a255905.C n).coeff k).den = 1 := by
    by_contra hne
    have hp : (((OMA.S_oeis_a255905.C n).coeff k).den).minFac.Prime := Nat.minFac_prime hne
    exact OMA.Proof_oeis_a255905.isPInt_C_all_primes _ hp n k (Nat.minFac_dvd _)
  refine ⟨((OMA.S_oeis_a255905.C n).coeff k).num, ?_⟩
  calc ((OMA.S_oeis_a255905.C n).coeff k)
      = (((OMA.S_oeis_a255905.C n).coeff k).num : ℚ) /
          (((OMA.S_oeis_a255905.C n).coeff k).den : ℚ) := (Rat.num_div_den _).symm
    _ = (((OMA.S_oeis_a255905.C n).coeff k).num : ℚ) := by rw [hden, Nat.cast_one, div_one]
