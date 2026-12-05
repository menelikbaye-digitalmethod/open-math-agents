import OMAReductions.R_Erdos640_erdos_640_R1_H1_R1

-- Step: Erdos640.erdos_640.R1.H1.R1.H1
-- Credit: @markgoho

/-!
# Highly connected induced subgraphs of large chromatic number

Formalizes the Girão–Narayanan (2020) template proof: every finite graph of chromatic
number at least `7 * k + 1` (with `k = max (max c M) 1`) contains an induced subgraph
on a vertex set `U` with `|U| > k`, `k`-connected, and chromatic number at least `k`.
-/

open Finset SimpleGraph

namespace OMA.Erdos640GN

section
variable {V : Type} [DecidableEq V]

private structure Template (G : SimpleGraph V) (k : ℕ) (U : Finset V) where
  S : Finset V
  hS : S ⊆ U
  c : V → Fin (7 * k)
  hc : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v
  F : V → Finset (Fin (7 * k))

private def Template.degOn {G : SimpleGraph V} {k : ℕ} {U : Finset V}
    (T : Template G k U) (A : Finset V) : ℕ :=
  k * (T.S ∩ A).card + ∑ v ∈ A \ T.S, (T.F v).card

private def Template.Valid {G : SimpleGraph V} {k : ℕ} {U : Finset V}
    (T : Template G k U) : Prop :=
  T.degOn U ≤ 2 * k ^ 2 ∧ ∀ v ∈ U \ T.S, (T.F v).card ≤ 2 * k

private def Template.Strong {G : SimpleGraph V} {k : ℕ} {U : Finset V}
    (T : Template G k U) : Prop :=
  T.Valid ∧ ∀ v ∈ U \ T.S, (T.F v).card < k

private def Template.Respects {G : SimpleGraph V} {k : ℕ} {U : Finset V}
    (T : Template G k U) (col : V → Fin (7 * k)) : Prop :=
  (∀ u ∈ U, ∀ v ∈ U, G.Adj u v → col u ≠ col v) ∧
  (∀ v ∈ T.S, col v = T.c v) ∧
  (∀ v ∈ U \ T.S, col v ∉ T.F v)

private def Inextensible (G : SimpleGraph V) (k : ℕ) (U : Finset V) : Prop :=
  ∃ T : Template G k U, T.Valid ∧ ¬ ∃ col, T.Respects col

private lemma degOn_eq_full {G : SimpleGraph V} {k : ℕ} {U : Finset V}
    (T : Template G k U) :
    T.degOn U = k * T.S.card + ∑ v ∈ U \ T.S, (T.F v).card := by
  simp [Template.degOn, Finset.inter_eq_left.mpr T.hS]

private lemma card_S_le_two_k {G : SimpleGraph V} {k : ℕ} {U : Finset V}
    (hk : 1 ≤ k) {T : Template G k U} (hV : T.Valid) : T.S.card ≤ 2 * k := by
  have h1 : k * T.S.card ≤ 2 * k ^ 2 := by
    have := hV.1
    rw [degOn_eq_full] at this
    omega
  have h2 : k * T.S.card ≤ k * (2 * k) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

private lemma exists_fresh_color {k : ℕ} (B : Finset (Fin (7 * k))) (hB : B.card < 7 * k) :
    ∃ a : Fin (7 * k), a ∉ B := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (Fin (7 * k))) ⊆ B := fun a _ => h a
  have := Finset.card_le_card hsub
  simp at this
  omega

/-- Any inextensible `U` admits a strong valid witness (`|F v| < k` on `U \ S`). -/
private lemma exists_strong_witness {G : SimpleGraph V} {k : ℕ} {U : Finset V}
    (hk : 1 ≤ k) (hI : Inextensible G k U) :
    ∃ T : Template G k U, T.Strong ∧ ¬ ∃ col, T.Respects col := by
  obtain ⟨T0, hV0, hN0⟩ := hI
  suffices ∀ n : ℕ, ∀ T : Template G k U, U.card - T.S.card ≤ n →
      T.Valid → (¬ ∃ col, T.Respects col) →
      ∃ T' : Template G k U, T'.Strong ∧ ¬ ∃ col, T'.Respects col by
    exact this (U.card - T0.S.card) T0 le_rfl hV0 hN0
  intro n
  induction n with
  | zero =>
    intro T hle hV hN
    have hEq : T.S = U := Finset.eq_of_subset_of_card_le T.hS (by omega)
    refine ⟨T, ⟨hV, ?_⟩, hN⟩
    intro v hv
    rw [hEq, sdiff_self] at hv
    exact (Finset.notMem_empty v hv).elim
  | succ n ih =>
    intro T hle hV hN
    by_cases hstrong : ∀ v ∈ U \ T.S, (T.F v).card < k
    · exact ⟨T, ⟨hV, hstrong⟩, hN⟩
    · push Not at hstrong
      obtain ⟨v, hv, hFv⟩ := hstrong
      have hvU : v ∈ U := (mem_sdiff.mp hv).1
      have hvS : v ∉ T.S := (mem_sdiff.mp hv).2
      have hScard : T.S.card ≤ 2 * k := card_S_le_two_k hk hV
      have hFvle : (T.F v).card ≤ 2 * k := hV.2 v hv
      have hBcard : (T.S.image T.c ∪ T.F v).card < 7 * k := by
        have h1 := Finset.card_union_le (T.S.image T.c) (T.F v)
        have h2 := Finset.card_image_le (f := T.c) (s := T.S)
        omega
      obtain ⟨a, ha⟩ := exists_fresh_color _ hBcard
      have haS : a ∉ T.S.image T.c := fun h => ha (mem_union_left _ h)
      have haF : a ∉ T.F v := fun h => ha (mem_union_right _ h)
      let T' : Template G k U :=
        { S := insert v T.S
          hS := insert_subset_iff.mpr ⟨hvU, T.hS⟩
          c := Function.update T.c v a
          hc := by
            intro x hx y hy hxy
            rcases mem_insert.mp hx with rfl | hxS <;> rcases mem_insert.mp hy with rfl | hyS
            · exact (G.ne_of_adj hxy rfl).elim
            · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact hvS hyS)]
              intro heq
              exact haS (mem_image.mpr ⟨y, hyS, heq.symm⟩)
            · rw [Function.update_of_ne (by rintro rfl; exact hvS hxS), Function.update_self]
              intro heq
              exact haS (mem_image.mpr ⟨x, hxS, heq⟩)
            · rw [Function.update_of_ne (by rintro rfl; exact hvS hxS),
                  Function.update_of_ne (by rintro rfl; exact hvS hyS)]
              exact T.hc x hxS y hyS hxy
          F := T.F }
      have hSdiff : U \ insert v T.S = (U \ T.S).erase v := by
        ext x; simp [and_comm, and_left_comm]
      have hV' : T'.Valid := by
        refine ⟨?_, ?_⟩
        · rw [degOn_eq_full]
          have hsum := Finset.add_sum_erase (U \ T.S) (fun u => (T.F u).card) hv
          have hdeg := hV.1
          rw [degOn_eq_full] at hdeg
          change k * (insert v T.S).card + ∑ u ∈ U \ insert v T.S, (T.F u).card ≤ 2 * k ^ 2
          rw [Finset.card_insert_of_notMem hvS, hSdiff]
          have hmul : k * (T.S.card + 1) = k * T.S.card + k := by ring
          omega
        · intro u hu
          have hu' : u ∈ U \ T.S := by
            rw [hSdiff] at hu; exact mem_of_mem_erase hu
          exact hV.2 u hu'
      have hN' : ¬ ∃ col, T'.Respects col := by
        rintro ⟨col, hprop, hcolS, hcolF⟩
        apply hN
        refine ⟨col, hprop, ?_, ?_⟩
        · intro u hu
          have h1 := hcolS u (mem_insert_of_mem hu)
          have hne : u ≠ v := by rintro rfl; exact hvS hu
          simpa [T', Function.update_of_ne hne] using h1
        · intro u hu
          by_cases huv : u = v
          · subst huv
            have h1 := hcolS u (mem_insert_self u T.S)
            rw [h1]
            simpa [T'] using haF
          · have hu' : u ∈ U \ insert v T.S := by
              rw [hSdiff]; exact mem_erase.mpr ⟨huv, hu⟩
            exact hcolF u hu'
      have hle' : U.card - T'.S.card ≤ n := by
        have hSc : T'.S.card = T.S.card + 1 := Finset.card_insert_of_notMem hvS
        have hlt : T.S.card < U.card := by
          have : insert v T.S ⊆ U := T'.hS
          have := Finset.card_le_card this
          rw [Finset.card_insert_of_notMem hvS] at this
          omega
        omega
      exact ih T' hle' hV' hN'

/-- A minimal inextensible `U` has strictly more than `k` vertices. -/
private lemma card_gt_of_strong {G : SimpleGraph V} {k : ℕ} {U : Finset V}
    (hk : 1 ≤ k) {T : Template G k U} (hS : T.Strong) (hN : ¬ ∃ col, T.Respects col) :
    k < U.card := by
  by_contra hle
  push Not at hle
  have hScard : T.S.card ≤ 2 * k := card_S_le_two_k hk hS.1
  -- Greedily assign distinct colors outside `T.S.image T.c` and `T.F v` to `U \ T.S`.
  have hassign : ∀ (A : Finset V), A ⊆ U \ T.S →
      ∃ f : V → Fin (7 * k),
        (∀ v ∈ A, f v ∉ T.S.image T.c ∧ f v ∉ T.F v) ∧
        (∀ u ∈ A, ∀ v ∈ A, u ≠ v → f u ≠ f v) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ => ⟨0, by omega⟩, by simp, by simp⟩
    | @insert x A hxA ih =>
      intro hsub
      obtain ⟨f, hf1, hf2⟩ := ih (subset_trans (subset_insert x A) hsub)
      have hxU : x ∈ U \ T.S := hsub (mem_insert_self x A)
      have hFx : (T.F x).card < k := hS.2 x hxU
      have hAcard : A.card < k := by
        have h1 : (insert x A).card ≤ U.card :=
          Finset.card_le_card (subset_trans hsub sdiff_subset)
        rw [Finset.card_insert_of_notMem hxA] at h1
        omega
      have hBcard : (T.S.image T.c ∪ T.F x ∪ A.image f).card < 7 * k := by
        have h1 := Finset.card_union_le (T.S.image T.c ∪ T.F x) (A.image f)
        have h2 := Finset.card_union_le (T.S.image T.c) (T.F x)
        have h3 := Finset.card_image_le (f := T.c) (s := T.S)
        have h4 := Finset.card_image_le (f := f) (s := A)
        omega
      obtain ⟨a, ha⟩ := exists_fresh_color _ hBcard
      refine ⟨Function.update f x a, ?_, ?_⟩
      · intro v hv
        rcases mem_insert.mp hv with rfl | hvA
        · rw [Function.update_self]
          exact ⟨fun h => ha (mem_union_left _ (mem_union_left _ h)),
                 fun h => ha (mem_union_left _ (mem_union_right _ h))⟩
        · rw [Function.update_of_ne (by rintro rfl; exact hxA hvA)]
          exact hf1 v hvA
      · intro u hu v hv huv
        rcases mem_insert.mp hu with rfl | huA <;> rcases mem_insert.mp hv with rfl | hvA
        · exact (huv rfl).elim
        · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact hxA hvA)]
          intro heq
          exact ha (mem_union_right _ (mem_image.mpr ⟨v, hvA, heq.symm⟩))
        · rw [Function.update_of_ne (by rintro rfl; exact hxA huA), Function.update_self]
          intro heq
          exact ha (mem_union_right _ (mem_image.mpr ⟨u, huA, heq⟩))
        · rw [Function.update_of_ne (by rintro rfl; exact hxA huA),
              Function.update_of_ne (by rintro rfl; exact hxA hvA)]
          exact hf2 u huA v hvA huv
  obtain ⟨f, hf1, hf2⟩ := hassign (U \ T.S) Subset.rfl
  apply hN
  refine ⟨fun v => if v ∈ T.S then T.c v else f v, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    by_cases huS : u ∈ T.S <;> by_cases hvS : v ∈ T.S
    · simp only [if_pos huS, if_pos hvS]; exact T.hc u huS v hvS huv
    · simp only [if_pos huS, if_neg hvS]
      intro heq
      exact (hf1 v (mem_sdiff.mpr ⟨hv, hvS⟩)).1 (mem_image.mpr ⟨u, huS, heq⟩)
    · simp only [if_neg huS, if_pos hvS]
      intro heq
      exact (hf1 u (mem_sdiff.mpr ⟨hu, huS⟩)).1 (mem_image.mpr ⟨v, hvS, heq.symm⟩)
    · simp only [if_neg huS, if_neg hvS]
      exact hf2 u (mem_sdiff.mpr ⟨hu, huS⟩) v (mem_sdiff.mpr ⟨hv, hvS⟩) huv.ne
  · intro v hv; simp [if_pos hv]
  · intro v hv
    have hvS : v ∉ T.S := (mem_sdiff.mp hv).2
    simp only [if_neg hvS]
    exact (hf1 v hv).2

/-- A minimal inextensible `U` cannot be separated by a cut `X` of size `< k`. -/
private lemma no_small_cut {G : SimpleGraph V} {k : ℕ} {U : Finset V}
    (hk : 1 ≤ k) (hmin : ∀ W : Finset V, W.card < U.card → ¬ Inextensible G k W)
    {T : Template G k U} (hStrong : T.Strong) (hN : ¬ ∃ col, T.Respects col)
    {X Y Z : Finset V}
    (hXsub : X ⊆ U) (hXcard : X.card < k)
    (hYne : Y.Nonempty) (hZne : Z.Nonempty)
    (hpart : Y ∪ Z = U \ X) (hdisjYZ : Disjoint Y Z)
    (hnoedge : ∀ y ∈ Y, ∀ z ∈ Z, ¬ G.Adj y z) : False := by
  have hYsub : Y ⊆ U := fun y hy => (mem_sdiff.mp (hpart ▸ mem_union_left Z hy)).1
  have hZsub : Z ⊆ U := fun z hz => (mem_sdiff.mp (hpart ▸ mem_union_right Y hz)).1
  have hdisjXY : Disjoint X Y := disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp (hpart ▸ mem_union_left Z hy)).2 hx
  have hdisjXZ : Disjoint X Z := disjoint_left.mpr fun x hx hz =>
    (mem_sdiff.mp (hpart ▸ mem_union_right Y hz)).2 hx
  have hsum_deg : T.degOn Y + T.degOn Z ≤ T.degOn U := by
    unfold Template.degOn
    have h1 : (T.S ∩ Y).card + (T.S ∩ Z).card ≤ (T.S ∩ U).card := by
      rw [← Finset.card_union_of_disjoint (hdisjYZ.mono inter_subset_right inter_subset_right)]
      exact Finset.card_le_card (union_subset
        (inter_subset_inter_left hYsub) (inter_subset_inter_left hZsub))
    have h2 : ∑ v ∈ Y \ T.S, (T.F v).card + ∑ v ∈ Z \ T.S, (T.F v).card ≤
        ∑ v ∈ U \ T.S, (T.F v).card := by
      rw [← Finset.sum_union (hdisjYZ.mono sdiff_subset sdiff_subset)]
      exact Finset.sum_le_sum_of_subset
        (union_subset (sdiff_subset_sdiff hYsub Subset.rfl) (sdiff_subset_sdiff hZsub Subset.rfl))
    have h3 : k * (T.S ∩ Y).card + k * (T.S ∩ Z).card ≤ k * (T.S ∩ U).card := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k h1
    omega
  -- Reduce to the case `T.degOn Z ≤ k ^ 2` by symmetry.
  suffices hWLOG : ∀ (Y Z : Finset V),
      Y.Nonempty → Z.Nonempty → Y ∪ Z = U \ X → Disjoint Y Z →
      (∀ y ∈ Y, ∀ z ∈ Z, ¬ G.Adj y z) → T.degOn Z ≤ k ^ 2 → False by
    have h2k : T.degOn Y + T.degOn Z ≤ 2 * k ^ 2 := hsum_deg.trans hStrong.1.1
    by_cases hZ : T.degOn Z ≤ k ^ 2
    · exact hWLOG Y Z hYne hZne hpart hdisjYZ hnoedge hZ
    · exact hWLOG Z Y hZne hYne (by rw [union_comm, hpart]) hdisjYZ.symm
        (fun z hz y hy hadj => hnoedge y hy z hz hadj.symm) (by omega)
  clear hYne hZne hpart hdisjYZ hnoedge hYsub hZsub hdisjXY hdisjXZ hsum_deg Y Z
  intro Y Z hYne hZne hpart hdisjYZ hnoedge hdegZ
  have hYsub : Y ⊆ U := fun y hy => (mem_sdiff.mp (hpart ▸ mem_union_left Z hy)).1
  have hZsub : Z ⊆ U := fun z hz => (mem_sdiff.mp (hpart ▸ mem_union_right Y hz)).1
  have hdisjXY : Disjoint X Y := disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp (hpart ▸ mem_union_left Z hy)).2 hx
  have hdisjXZ : Disjoint X Z := disjoint_left.mpr fun x hx hz =>
    (mem_sdiff.mp (hpart ▸ mem_union_right Y hz)).2 hx
  have hSZle : (T.S ∩ Z).card ≤ k := by
    have h1 : k * (T.S ∩ Z).card ≤ k * k := by
      have : k * (T.S ∩ Z).card ≤ T.degOn Z := Nat.le_add_right _ _
      nlinarith
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  -- Step 1: color `U' = X ∪ Y` with forbidden colors from `T.S ∩ Z` added on `X`.
  let U' := X ∪ Y
  have hU'sub : U' ⊆ U := union_subset hXsub hYsub
  have hU'disjZ : Disjoint U' Z := disjoint_union_left.mpr ⟨hdisjXZ, hdisjYZ⟩
  have hU'unionZ : U' ∪ Z = U := by
    ext v; simp only [U', mem_union]
    constructor
    · rintro ((hv | hv) | hv)
      · exact hXsub hv
      · exact hYsub hv
      · exact hZsub hv
    · intro hv
      by_cases hvX : v ∈ X
      · exact Or.inl (Or.inl hvX)
      · have hmem : v ∈ Y ∪ Z := hpart ▸ mem_sdiff.mpr ⟨hv, hvX⟩
        rcases mem_union.mp hmem with hvY | hvZ
        · exact Or.inl (Or.inr hvY)
        · exact Or.inr hvZ
  have hU'lt : U'.card < U.card := by
    obtain ⟨z0, hz0⟩ := hZne
    exact Finset.card_lt_card ⟨hU'sub, fun h => disjoint_left.mp hU'disjZ (h (hZsub hz0)) hz0⟩
  let T' : Template G k U' :=
    { S := T.S ∩ U'
      hS := inter_subset_right
      c := T.c
      hc := fun u hu v hv => T.hc u (mem_inter.mp hu).1 v (mem_inter.mp hv).1
      F := fun v => if v ∈ X then T.F v ∪ (T.S ∩ Z).image T.c else T.F v }
  have hT'valid : T'.Valid := by
    refine ⟨?_, ?_⟩
    · rw [degOn_eq_full]
      have hU'sdiff : U' \ T'.S = U' \ T.S := by
        ext v; simp [T', mem_sdiff, mem_inter]
      have hsum_le : ∑ v ∈ U' \ T.S, (T'.F v).card ≤
          (∑ v ∈ U' \ T.S, (T.F v).card) + (X \ T.S).card * (T.S ∩ Z).card := by
        have hpt : ∀ v ∈ U' \ T.S, (T'.F v).card ≤
            (T.F v).card + if v ∈ X then (T.S ∩ Z).card else 0 := by
          intro v _
          dsimp [T']
          split_ifs
          · exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
          · simp
        calc ∑ v ∈ U' \ T.S, (T'.F v).card
            ≤ ∑ v ∈ U' \ T.S, ((T.F v).card + if v ∈ X then (T.S ∩ Z).card else 0) :=
              Finset.sum_le_sum hpt
          _ = (∑ v ∈ U' \ T.S, (T.F v).card) +
              ∑ v ∈ U' \ T.S, (if v ∈ X then (T.S ∩ Z).card else 0) := Finset.sum_add_distrib
          _ = (∑ v ∈ U' \ T.S, (T.F v).card) + (X \ T.S).card * (T.S ∩ Z).card := by
              congr 1
              rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul]
              congr 2
              ext v; simp [U', mem_inter, mem_sdiff]; tauto
      have hsum_U : ∑ v ∈ U' \ T.S, (T.F v).card ≤ ∑ v ∈ U \ T.S, (T.F v).card :=
        Finset.sum_le_sum_of_subset (sdiff_subset_sdiff hU'sub Subset.rfl)
      have hXscard : (X \ T.S).card ≤ k :=
        (Finset.card_le_card sdiff_subset).trans hXcard.le
      have hSsplit : (T.S ∩ U').card + (T.S ∩ Z).card = T.S.card := by
        rw [← Finset.card_union_of_disjoint (hU'disjZ.mono inter_subset_right inter_subset_right),
            ← Finset.inter_union_distrib_left, hU'unionZ, Finset.inter_eq_left.mpr T.hS]
      have hdegU := hStrong.1.1
      rw [degOn_eq_full] at hdegU
      have hmul1 : (X \ T.S).card * (T.S ∩ Z).card ≤ k * (T.S ∩ Z).card :=
        Nat.mul_le_mul_right _ hXscard
      have hmul2 : k * (T.S ∩ U').card + k * (T.S ∩ Z).card = k * T.S.card := by
        rw [← Nat.mul_add, hSsplit]
      change k * (T.S ∩ U').card + ∑ v ∈ U' \ T'.S, (T'.F v).card ≤ 2 * k ^ 2
      rw [hU'sdiff]
      omega
    · intro v hv
      have hvU : v ∈ U \ T.S := by
        rw [mem_sdiff] at hv ⊢
        exact ⟨hU'sub hv.1, fun h => hv.2 (mem_inter.mpr ⟨h, hv.1⟩)⟩
      have hFv : (T.F v).card < k := hStrong.2 v hvU
      dsimp [T']
      split_ifs
      · have h1 := Finset.card_union_le (T.F v) ((T.S ∩ Z).image T.c)
        have h2 := Finset.card_image_le (f := T.c) (s := T.S ∩ Z)
        omega
      · omega
  have hcol'ex : ∃ col', T'.Respects col' := by
    by_contra h
    exact hmin U' hU'lt ⟨T', hT'valid, h⟩
  obtain ⟨col', hcol'prop, hcol'S, hcol'F⟩ := hcol'ex
  -- Step 2: color `U'' = X ∪ Z` with `X` pre-colored by `col'`.
  let U'' := X ∪ Z
  have hU''sub : U'' ⊆ U := union_subset hXsub hZsub
  have hU''disjY : Disjoint U'' Y := disjoint_union_left.mpr ⟨hdisjXY, hdisjYZ.symm⟩
  have hU''lt : U''.card < U.card := by
    obtain ⟨y0, hy0⟩ := hYne
    exact Finset.card_lt_card ⟨hU''sub, fun h => disjoint_left.mp hU''disjY (h (hYsub hy0)) hy0⟩
  let T'' : Template G k U'' :=
    { S := X ∪ (T.S ∩ Z)
      hS := union_subset subset_union_left (subset_trans inter_subset_right subset_union_right)
      c := fun v => if v ∈ X then col' v else T.c v
      hc := by
        intro u hu v hv huv
        rcases mem_union.mp hu with huX | huSZ <;> rcases mem_union.mp hv with hvX | hvSZ
        · simp only [if_pos huX, if_pos hvX]
          exact hcol'prop u (mem_union_left _ huX) v (mem_union_left _ hvX) huv
        · have hvX : v ∉ X := fun h => disjoint_left.mp hdisjXZ h (mem_inter.mp hvSZ).2
          simp only [if_pos huX, if_neg hvX]
          by_cases huS : u ∈ T.S
          · rw [hcol'S u (mem_inter.mpr ⟨huS, mem_union_left _ huX⟩)]
            exact T.hc u huS v (mem_inter.mp hvSZ).1 huv
          · have hu' : u ∈ U' \ T'.S :=
              mem_sdiff.mpr ⟨mem_union_left _ huX, fun h => huS (mem_inter.mp h).1⟩
            have hnot := hcol'F u hu'
            simp only [T', if_pos huX] at hnot
            intro heq
            exact hnot (mem_union_right _ (mem_image.mpr ⟨v, hvSZ, heq.symm⟩))
        · have huX : u ∉ X := fun h => disjoint_left.mp hdisjXZ h (mem_inter.mp huSZ).2
          simp only [if_neg huX, if_pos hvX]
          by_cases hvS : v ∈ T.S
          · rw [hcol'S v (mem_inter.mpr ⟨hvS, mem_union_left _ hvX⟩)]
            exact T.hc u (mem_inter.mp huSZ).1 v hvS huv
          · have hv' : v ∈ U' \ T'.S :=
              mem_sdiff.mpr ⟨mem_union_left _ hvX, fun h => hvS (mem_inter.mp h).1⟩
            have hnot := hcol'F v hv'
            simp only [T', if_pos hvX] at hnot
            intro heq
            exact hnot (mem_union_right _ (mem_image.mpr ⟨u, huSZ, heq⟩))
        · have huX : u ∉ X := fun h => disjoint_left.mp hdisjXZ h (mem_inter.mp huSZ).2
          have hvX : v ∉ X := fun h => disjoint_left.mp hdisjXZ h (mem_inter.mp hvSZ).2
          simp only [if_neg huX, if_neg hvX]
          exact T.hc u (mem_inter.mp huSZ).1 v (mem_inter.mp hvSZ).1 huv
      F := T.F }
  have hU''sdiff : U'' \ T''.S = Z \ T.S := by
    ext v
    simp only [U'', T'', mem_sdiff, mem_union, mem_inter]
    constructor
    · rintro ⟨hvX | hvZ, hnot⟩
      · exact (hnot (Or.inl hvX)).elim
      · exact ⟨hvZ, fun hS => hnot (Or.inr ⟨hS, hvZ⟩)⟩
    · rintro ⟨hvZ, hvS⟩
      exact ⟨Or.inr hvZ, fun h => h.elim (fun hx => disjoint_left.mp hdisjXZ hx hvZ) (fun h => hvS h.1)⟩
  have hT''valid : T''.Valid := by
    refine ⟨?_, ?_⟩
    · rw [degOn_eq_full, hU''sdiff]
      change k * (X ∪ (T.S ∩ Z)).card + ∑ v ∈ Z \ T.S, (T.F v).card ≤ 2 * k ^ 2
      rw [Finset.card_union_of_disjoint (hdisjXZ.mono Subset.rfl inter_subset_right), Nat.mul_add]
      have hdegZ' : k * (T.S ∩ Z).card + ∑ v ∈ Z \ T.S, (T.F v).card ≤ k ^ 2 := hdegZ
      have hXmul : k * X.card ≤ k ^ 2 := by nlinarith
      omega
    · intro v hv
      rw [hU''sdiff] at hv
      have hvU : v ∈ U \ T.S := sdiff_subset_sdiff hZsub Subset.rfl hv
      have := hStrong.2 v hvU
      dsimp [T'']
      omega
  have hcol''ex : ∃ col'', T''.Respects col'' := by
    by_contra h
    exact hmin U'' hU''lt ⟨T'', hT''valid, h⟩
  obtain ⟨col'', hcol''prop, hcol''S, hcol''F⟩ := hcol''ex
  -- Step 3: glue `col'` and `col''` along `X`.
  let col : V → Fin (7 * k) := fun v => if v ∈ U' then col' v else col'' v
  have hcol_U'' : ∀ v ∈ U'', col v = col'' v := by
    intro v hv
    rcases mem_union.mp hv with hvX | hvZ
    · have hvU' : v ∈ U' := mem_union_left _ hvX
      simp only [col, if_pos hvU']
      have h1 := hcol''S v (mem_union_left _ hvX)
      simpa [T'', if_pos hvX] using h1.symm
    · have hvU' : v ∉ U' := fun h => disjoint_left.mp hU'disjZ h hvZ
      simp only [col, if_neg hvU']
  apply hN
  refine ⟨col, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    have hu_cases : u ∈ U' ∨ u ∈ Z := by
      rw [← hU'unionZ] at hu; exact mem_union.mp hu
    have hv_cases : v ∈ U' ∨ v ∈ Z := by
      rw [← hU'unionZ] at hv; exact mem_union.mp hv
    rcases hu_cases with huU' | huZ <;> rcases hv_cases with hvU' | hvZ
    · simp only [col, if_pos huU', if_pos hvU']
      exact hcol'prop u huU' v hvU' huv
    · rcases mem_union.mp huU' with huX | huY
      · rw [hcol_U'' u (mem_union_left _ huX), hcol_U'' v (mem_union_right _ hvZ)]
        exact hcol''prop u (mem_union_left _ huX) v (mem_union_right _ hvZ) huv
      · exact (hnoedge u huY v hvZ huv).elim
    · rcases mem_union.mp hvU' with hvX | hvY
      · rw [hcol_U'' u (mem_union_right _ huZ), hcol_U'' v (mem_union_left _ hvX)]
        exact hcol''prop u (mem_union_right _ huZ) v (mem_union_left _ hvX) huv
      · exact (hnoedge v hvY u huZ huv.symm).elim
    · rw [hcol_U'' u (mem_union_right _ huZ), hcol_U'' v (mem_union_right _ hvZ)]
      exact hcol''prop u (mem_union_right _ huZ) v (mem_union_right _ hvZ) huv
  · intro v hv
    have hvU : v ∈ U := T.hS hv
    rw [← hU'unionZ] at hvU
    rcases mem_union.mp hvU with hvU' | hvZ
    · simp only [col, if_pos hvU']
      exact hcol'S v (mem_inter.mpr ⟨hv, hvU'⟩)
    · rw [hcol_U'' v (mem_union_right _ hvZ)]
      have hvX : v ∉ X := fun h => disjoint_left.mp hdisjXZ h hvZ
      have h1 := hcol''S v (mem_union_right _ (mem_inter.mpr ⟨hv, hvZ⟩))
      simpa [T'', if_neg hvX] using h1
  · intro v hv
    obtain ⟨hvU, hvS⟩ := mem_sdiff.mp hv
    rw [← hU'unionZ] at hvU
    rcases mem_union.mp hvU with hvU' | hvZ
    · simp only [col, if_pos hvU']
      have hv' : v ∈ U' \ T'.S := mem_sdiff.mpr ⟨hvU', fun h => hvS (mem_inter.mp h).1⟩
      have hnot := hcol'F v hv'
      dsimp [T'] at hnot
      split_ifs at hnot
      · exact fun h => hnot (mem_union_left _ h)
      · exact hnot
    · rw [hcol_U'' v (mem_union_right _ hvZ)]
      have hv'' : v ∈ U'' \ T''.S := by rw [hU''sdiff]; exact mem_sdiff.mpr ⟨hvZ, hvS⟩
      exact hcol''F v hv''

/-- Greedy partition of a weighted `Finset` with weights `< k` into blocks of weight `≤ 2 * k`. -/
private lemma weight_partition {k : ℕ} (hk : 1 ≤ k) (w : V → ℕ) :
    ∀ (J : Finset V), (∀ v ∈ J, w v < k) →
      ∃ ps : List (Finset V),
        (∀ I ∈ ps, I ⊆ J) ∧
        (∀ v ∈ J, ∃ I ∈ ps, v ∈ I) ∧
        (∀ I ∈ ps, ∑ v ∈ I, w v ≤ 2 * k) ∧
        ps.length ≤ 1 + (∑ v ∈ J, w v) / k := by
  intro J
  induction J using Finset.strongInduction with
  | H J ih =>
    intro hw
    by_cases hsum : ∑ v ∈ J, w v ≤ 2 * k
    · refine ⟨[J], ?_, ?_, ?_, ?_⟩
      · intro I hI; simp at hI; subst hI; exact Subset.rfl
      · intro v hv; exact ⟨J, by simp, hv⟩
      · intro I hI; simp at hI; subst hI; exact hsum
      · simp
    · push Not at hsum
      -- Find a minimal subset `I ⊆ J` with `k ≤ ∑ v ∈ I, w v`.
      have hex : ∃ n : ℕ, ∃ I : Finset V, I ⊆ J ∧ k ≤ ∑ v ∈ I, w v ∧ I.card = n :=
        ⟨J.card, J, Subset.rfl, by omega, rfl⟩
      let n0 := Nat.find hex
      obtain ⟨I, hIJ, hIk, hIcard⟩ := Nat.find_spec hex
      have hIne : I.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        subst h; simp at hIk; omega
      obtain ⟨v0, hv0⟩ := hIne
      have hIerase : ∑ u ∈ I.erase v0, w u < k := by
        by_contra hge
        push Not at hge
        have hlt : (I.erase v0).card < n0 := by
          rw [Finset.card_erase_of_mem hv0, hIcard]
          have : 0 < I.card := Finset.card_pos.mpr ⟨v0, hv0⟩
          omega
        exact Nat.find_min hex hlt ⟨I.erase v0, subset_trans (erase_subset _ _) hIJ, hge, rfl⟩
      have hIbound : ∑ u ∈ I, w u ≤ 2 * k := by
        have h1 := Finset.add_sum_erase I w hv0
        have h2 := hw v0 (hIJ hv0)
        omega
      let J' := J \ I
      have hJ'ssub : J' ⊂ J := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, ?_⟩
        intro heq
        have hv0J : v0 ∈ J := hIJ hv0
        rw [← heq] at hv0J
        exact (mem_sdiff.mp hv0J).2 hv0
      obtain ⟨ps', hps'sub, hps'cov, hps'w, hps'len⟩ :=
        ih J' hJ'ssub (fun v hv => hw v (sdiff_subset hv))
      have hsum_split : ∑ v ∈ J', w v + ∑ v ∈ I, w v = ∑ v ∈ J, w v := by
        rw [Finset.sum_sdiff hIJ]
      have hdiv_le : 1 + (∑ v ∈ J', w v) / k ≤ (∑ v ∈ J, w v) / k := by
        have h1 : (∑ v ∈ J', w v) + k ≤ ∑ v ∈ J, w v := by omega
        have h2 := Nat.div_le_div_right (c := k) h1
        rw [Nat.add_div_right _ (by omega)] at h2
        omega
      refine ⟨I :: ps', ?_, ?_, ?_, ?_⟩
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB'
        · exact hIJ
        · exact subset_trans (hps'sub B hB') sdiff_subset
      · intro v hv
        by_cases hvI : v ∈ I
        · exact ⟨I, List.mem_cons_self .., hvI⟩
        · obtain ⟨B, hB, hvB⟩ := hps'cov v (mem_sdiff.mpr ⟨hv, hvI⟩)
          exact ⟨B, List.mem_cons_of_mem _ hB, hvB⟩
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB'
        · exact hIbound
        · exact hps'w B hB'
      · simp only [List.length_cons]
        omega

private lemma sum_div_le_div_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) (k : ℕ) :
    ∑ i ∈ s, f i / k ≤ (∑ i ∈ s, f i) / k := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hmul : k * (∑ i ∈ s, f i / k) ≤ ∑ i ∈ s, f i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Nat.mul_div_le (f i) k
    exact (Nat.le_div_iff_mul_le hkpos).mpr (by simpa [Nat.mul_comm] using hmul)

/-- A strong inextensible `U` has chromatic number at least `k`. -/
private lemma chromatic_ge_of_strong {G : SimpleGraph V} {k : ℕ} {U : Finset V}
    (hk : 1 ≤ k) {T : Template G k U} (hStrong : T.Strong) (hN : ¬ ∃ col, T.Respects col) :
    (k : ℕ∞) ≤ (G.induce (U : Set V)).chromaticNumber := by
  by_contra hlt
  have hcol : (G.induce (U : Set V)).Colorable (k - 1) := by
    have h1 : (G.induce (U : Set V)).chromaticNumber < (k : ℕ∞) := not_le.mp hlt
    have h2 : (G.induce (U : Set V)).chromaticNumber ≤ ((k - 1 : ℕ) : ℕ∞) := by
      cases hχ : (G.induce (U : Set V)).chromaticNumber with
      | top => simp [hχ] at h1
      | coe m =>
        rw [hχ] at h1
        norm_cast at h1 ⊢
        omega
    exact SimpleGraph.chromaticNumber_le_iff_colorable.mp h2
  obtain ⟨g⟩ := hcol
  -- Partition `U \ T.S` into `k - 1` color classes `J i`.
  let J : Fin (k - 1) → Finset V := fun i =>
    (U \ T.S).filter fun v => ∃ hv : v ∈ U, g ⟨v, hv⟩ = i
  have hJind : ∀ i, ∀ u ∈ J i, ∀ v ∈ J i, ¬ G.Adj u v := by
    intro i u hu v hv huv
    obtain ⟨_, huU, hgu⟩ := mem_filter.mp hu
    obtain ⟨_, hvU, hgv⟩ := mem_filter.mp hv
    exact g.valid (v := ⟨u, huU⟩) (w := ⟨v, hvU⟩) huv (hgu.trans hgv.symm)
  have hJdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (k - 1))) J := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun v hvi hvj => ?_
    obtain ⟨_, hvU, hgi⟩ := mem_filter.mp hvi
    obtain ⟨_, _, hgj⟩ := mem_filter.mp hvj
    exact hij (hgi.symm.trans hgj)
  have hJbiUnion : Finset.univ.biUnion J = U \ T.S := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and, J, mem_filter]
    constructor
    · rintro ⟨_, hv, _⟩; exact hv
    · intro hv
      have hvU : v ∈ U := (mem_sdiff.mp hv).1
      exact ⟨g ⟨v, hvU⟩, hv, hvU, rfl⟩
  -- Apply `weight_partition` to each `J i`.
  have hpart_i : ∀ i : Fin (k - 1), ∃ ps : List (Finset V),
      (∀ I ∈ ps, I ⊆ J i) ∧
      (∀ v ∈ J i, ∃ I ∈ ps, v ∈ I) ∧
      (∀ I ∈ ps, ∑ v ∈ I, (T.F v).card ≤ 2 * k) ∧
      ps.length ≤ 1 + (∑ v ∈ J i, (T.F v).card) / k := fun i =>
    weight_partition hk (fun v => (T.F v).card) (J i)
      (fun v hv => hStrong.2 v (mem_filter.mp hv).1)
  choose ps hps_sub hps_cov hps_w hps_len using hpart_i
  let all : List (Finset V) := (List.finRange (k - 1)).flatMap ps
  have hall_ind : ∀ I ∈ all, ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := by
    intro I hI u hu v hv
    obtain ⟨i, _, hIi⟩ := List.mem_flatMap.mp hI
    exact hJind i u (hps_sub i I hIi hu) v (hps_sub i I hIi hv)
  have hall_w : ∀ I ∈ all, ∑ v ∈ I, (T.F v).card ≤ 2 * k := by
    intro I hI
    obtain ⟨i, _, hIi⟩ := List.mem_flatMap.mp hI
    exact hps_w i I hIi
  have hall_cov : ∀ v ∈ U \ T.S, ∃ I ∈ all, v ∈ I := by
    intro v hv
    rw [← hJbiUnion] at hv
    obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hv
    obtain ⟨I, hIi, hvI⟩ := hps_cov i v hvi
    exact ⟨I, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hIi⟩, hvI⟩
  have hall_len : all.length ≤ 3 * k := by
    have hlen1 : all.length = ∑ i : Fin (k - 1), (ps i).length := by
      simp [all, List.length_flatMap, Fin.sum_univ_def]
    have hlen2 : ∑ i : Fin (k - 1), (ps i).length ≤
        ∑ i : Fin (k - 1), (1 + (∑ v ∈ J i, (T.F v).card) / k) :=
      Finset.sum_le_sum fun i _ => hps_len i
    have hlen3 : ∑ i : Fin (k - 1), (1 + (∑ v ∈ J i, (T.F v).card) / k) =
        (k - 1) + ∑ i : Fin (k - 1), (∑ v ∈ J i, (T.F v).card) / k := by
      rw [Finset.sum_add_distrib]; simp
    have hlen4 : ∑ i : Fin (k - 1), (∑ v ∈ J i, (T.F v).card) / k ≤
        (∑ i : Fin (k - 1), ∑ v ∈ J i, (T.F v).card) / k :=
      sum_div_le_div_sum Finset.univ (fun i => ∑ v ∈ J i, (T.F v).card) k
    have hlen5 : ∑ i : Fin (k - 1), ∑ v ∈ J i, (T.F v).card = ∑ v ∈ U \ T.S, (T.F v).card := by
      rw [← Finset.sum_biUnion hJdisj, hJbiUnion]
    rw [hlen5] at hlen4
    have hlen6 : ∑ v ∈ U \ T.S, (T.F v).card ≤ 2 * k ^ 2 := by
      have := hStrong.1.1; rw [degOn_eq_full] at this; omega
    have hlen7 : (∑ v ∈ U \ T.S, (T.F v).card) / k ≤ 2 * k := by
      have hdiv := Nat.div_le_div_right (c := k) hlen6
      have h2k2 : 2 * k ^ 2 = (2 * k) * k := by ring
      rw [h2k2, Nat.mul_div_cancel _ (by omega)] at hdiv
      exact hdiv
    omega
  -- Assign pairwise distinct colors to the blocks in `all`, avoiding `T.S.image T.c` and each block's `F`.
  have hScard : T.S.card ≤ 2 * k := card_S_le_two_k hk hStrong.1
  have hcolor_list : ∀ (L : List (Finset V)),
      L.length ≤ 3 * k →
      (∀ I ∈ L, ∑ v ∈ I, (T.F v).card ≤ 2 * k) →
      ∃ cols : List (Fin (7 * k)),
        ∃ hclen : cols.length = L.length,
        cols.Nodup ∧
        (∀ a ∈ cols, a ∉ T.S.image T.c) ∧
        (∀ (m : ℕ) (hm : m < L.length),
          ∀ v ∈ L[m], cols[m]'(hclen ▸ hm) ∉ T.F v) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      exact ⟨[], rfl, List.nodup_nil, by simp, fun m hm => by simp at hm⟩
    | cons I rest ih =>
      intro hlen hw
      obtain ⟨cols, hclen, hcnodup, hcS, hcF⟩ := ih
        (by simp at hlen; omega) (fun B hB => hw B (List.mem_cons_of_mem _ hB))
      have hFunion : (I.biUnion T.F).card ≤ 2 * k :=
        Finset.card_biUnion_le.trans (hw I (List.mem_cons_self ..))
      have hBcard : (T.S.image T.c ∪ I.biUnion T.F ∪ cols.toFinset).card < 7 * k := by
        have h1 := Finset.card_union_le (T.S.image T.c ∪ I.biUnion T.F) cols.toFinset
        have h2 := Finset.card_union_le (T.S.image T.c) (I.biUnion T.F)
        have h3 := Finset.card_image_le (f := T.c) (s := T.S)
        have h4 : cols.toFinset.card ≤ cols.length := List.toFinset_card_le cols
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨a, ha⟩ := exists_fresh_color _ hBcard
      refine ⟨a :: cols, by simp [hclen], ?_, ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, hcnodup⟩
        intro hamem
        exact ha (mem_union_right _ (List.mem_toFinset.mpr hamem))
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact fun h => ha (mem_union_left _ (mem_union_left _ h))
        · exact hcS x hx'
      · intro m hm v hv
        cases m with
        | zero =>
          simp only [List.getElem_cons_zero] at hv ⊢
          intro hmem
          exact ha (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨v, hv, hmem⟩)))
        | succ m =>
          simp only [List.getElem_cons_succ] at hv ⊢
          exact hcF m (by simp at hm; omega) v hv
  obtain ⟨cols, hclen, hcnodup, hcS, hcF⟩ := hcolor_list all hall_len hall_w
  -- For each `v ∈ U \ T.S`, pick an index `idx v < all.length` with `v ∈ all[idx v]`.
  have hidx_ex : ∀ v : V, v ∈ U \ T.S → ∃ m : ℕ, ∃ hm : m < all.length, v ∈ all[m] := by
    intro v hv
    obtain ⟨I, hI, hvI⟩ := hall_cov v hv
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hI
    exact ⟨m, hm, hvI⟩
  let col : V → Fin (7 * k) := fun v =>
    if hv : v ∈ U \ T.S then
      cols[(hidx_ex v hv).choose]'(by rw [hclen]; exact (hidx_ex v hv).choose_spec.choose)
    else T.c v
  apply hN
  refine ⟨col, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    by_cases huS : u ∈ T.S <;> by_cases hvS : v ∈ T.S
    · have hu' : u ∉ U \ T.S := fun h => (mem_sdiff.mp h).2 huS
      have hv' : v ∉ U \ T.S := fun h => (mem_sdiff.mp h).2 hvS
      simp only [col, dif_neg hu', dif_neg hv']
      exact T.hc u huS v hvS huv
    · have hu' : u ∉ U \ T.S := fun h => (mem_sdiff.mp h).2 huS
      have hv' : v ∈ U \ T.S := mem_sdiff.mpr ⟨hv, hvS⟩
      simp only [col, dif_neg hu', dif_pos hv']
      intro heq
      exact hcS _ (List.getElem_mem _) (mem_image.mpr ⟨u, huS, heq⟩)
    · have hu' : u ∈ U \ T.S := mem_sdiff.mpr ⟨hu, huS⟩
      have hv' : v ∉ U \ T.S := fun h => (mem_sdiff.mp h).2 hvS
      simp only [col, dif_pos hu', dif_neg hv']
      intro heq
      exact hcS _ (List.getElem_mem _) (mem_image.mpr ⟨v, hvS, heq.symm⟩)
    · have hu' : u ∈ U \ T.S := mem_sdiff.mpr ⟨hu, huS⟩
      have hv' : v ∈ U \ T.S := mem_sdiff.mpr ⟨hv, hvS⟩
      simp only [col, dif_pos hu', dif_pos hv']
      intro heq
      have hidx_eq : (hidx_ex u hu').choose = (hidx_ex v hv').choose :=
        (List.Nodup.getElem_inj_iff hcnodup).mp heq
      have huI : u ∈ all[(hidx_ex u hu').choose]'((hidx_ex u hu').choose_spec.choose) :=
        (hidx_ex u hu').choose_spec.choose_spec
      have hvI : v ∈ all[(hidx_ex u hu').choose]'((hidx_ex u hu').choose_spec.choose) := by
        simpa [hidx_eq] using (hidx_ex v hv').choose_spec.choose_spec
      exact hall_ind _ (List.getElem_mem _) u huI v hvI huv
  · intro v hv
    have hv' : v ∉ U \ T.S := fun h => (mem_sdiff.mp h).2 hv
    simp only [col, dif_neg hv']
  · intro v hv
    simp only [col, dif_pos hv]
    exact hcF (hidx_ex v hv).choose (hidx_ex v hv).choose_spec.choose v
      (hidx_ex v hv).choose_spec.choose_spec

/-- If `G.induce (U \ X)` is disconnected and `U \ X` is nonempty, it splits into two
nonempty disjoint `Finset`s with no edges between them. -/
private lemma split_of_not_connected {G : SimpleGraph V} {U X : Finset V}
    (hne : (U \ X).Nonempty)
    (hnc : ¬ (G.induce ((U : Set V) \ (X : Set V))).Connected) :
    ∃ Y Z : Finset V, Y.Nonempty ∧ Z.Nonempty ∧ Y ∪ Z = U \ X ∧ Disjoint Y Z ∧
      ∀ y ∈ Y, ∀ z ∈ Z, ¬ G.Adj y z := by
  classical
  let H := G.induce ((U : Set V) \ (X : Set V))
  obtain ⟨v0, hv0⟩ := hne
  have hv0' : v0 ∈ (U : Set V) \ (X : Set V) := by simpa using hv0
  let v0H : ↥((U : Set V) \ (X : Set V)) := ⟨v0, hv0'⟩
  let Y : Finset V := (U \ X).filter fun u => ∃ hu : u ∈ (U : Set V) \ (X : Set V), H.Reachable v0H ⟨u, hu⟩
  let Z : Finset V := (U \ X) \ Y
  have hYsub : Y ⊆ U \ X := filter_subset _ _
  have hYne : Y.Nonempty := ⟨v0, mem_filter.mpr ⟨hv0, hv0', SimpleGraph.Reachable.refl v0H⟩⟩
  have hZne : Z.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hnc
    haveI : Nonempty ↥((U : Set V) \ (X : Set V)) := ⟨v0H⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    have ha : a.1 ∈ Y := by
      have ha' : a.1 ∈ U \ X := mem_sdiff.mpr a.2
      by_contra hnot
      have : a.1 ∈ Z := mem_sdiff.mpr ⟨ha', hnot⟩
      rw [h] at this; exact Finset.notMem_empty _ this
    have hb : b.1 ∈ Y := by
      have hb' : b.1 ∈ U \ X := mem_sdiff.mpr b.2
      by_contra hnot
      have : b.1 ∈ Z := mem_sdiff.mpr ⟨hb', hnot⟩
      rw [h] at this; exact Finset.notMem_empty _ this
    obtain ⟨_, _, hra⟩ := mem_filter.mp ha
    obtain ⟨_, _, hrb⟩ := mem_filter.mp hb
    exact hra.symm.trans hrb
  refine ⟨Y, Z, hYne, hZne, Finset.union_sdiff_of_subset hYsub, disjoint_sdiff, ?_⟩
  intro y hy z hz hyz
  obtain ⟨_, hy', hry⟩ := mem_filter.mp hy
  have hz' : z ∈ (U : Set V) \ (X : Set V) := by simpa using (mem_sdiff.mp hz).1
  have hrz : H.Reachable v0H ⟨z, hz'⟩ := hry.trans (SimpleGraph.Adj.reachable (show H.Adj ⟨y, hy'⟩ ⟨z, hz'⟩ from hyz))
  exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1, hz', hrz⟩)

end
end OMA.Erdos640GN

theorem OMA.solution : OMA.R_Erdos640_erdos_640_R1_H1_R1.H1 := by
  intro c M
  let k := max (max c M) 1
  have hk1 : 1 ≤ k := le_max_right _ _
  have hck : c ≤ k := le_trans (le_max_left c M) (le_max_left _ 1)
  have hMk : M ≤ k := le_trans (le_max_right c M) (le_max_left _ 1)
  refine ⟨7 * k + 1, fun V hV G hG => ?_⟩
  classical
  haveI : Fintype V := Fintype.ofFinite V
  -- `Finset.univ` is inextensible since `χ(G) ≥ 7 * k + 1`.
  have huniv : OMA.Erdos640GN.Inextensible G k (Finset.univ : Finset V) := by
    refine ⟨{ S := ∅, hS := empty_subset _, c := fun _ => ⟨0, by omega⟩,
              hc := by simp, F := fun _ => ∅ }, ?_, ?_⟩
    · refine ⟨?_, by simp⟩
      simp [OMA.Erdos640GN.Template.degOn]
    · rintro ⟨col, hprop, -, -⟩
      have hcol : G.Colorable (7 * k) :=
        ⟨SimpleGraph.Coloring.mk col fun hadj => hprop _ (mem_univ _) _ (mem_univ _) hadj⟩
      have hle : G.chromaticNumber ≤ ((7 * k : ℕ) : ℕ∞) :=
        SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol
      have hbad : ((7 * k + 1 : ℕ) : ℕ∞) ≤ ((7 * k : ℕ) : ℕ∞) := hG.trans hle
      norm_cast at hbad
      omega
  -- Choose a minimal inextensible `U : Finset V`.
  have hex : ∃ n : ℕ, ∃ U : Finset V, OMA.Erdos640GN.Inextensible G k U ∧ U.card = n :=
    ⟨(Finset.univ : Finset V).card, Finset.univ, huniv, rfl⟩
  let n0 := Nat.find hex
  obtain ⟨U, hUinext, hUcard⟩ := Nat.find_spec hex
  have hUmin : ∀ W : Finset V, W.card < U.card → ¬ OMA.Erdos640GN.Inextensible G k W := by
    intro W hWlt hWinext
    exact Nat.find_min hex (hUcard ▸ hWlt) ⟨W, hWinext, rfl⟩
  obtain ⟨T, hTstrong, hTN⟩ := OMA.Erdos640GN.exists_strong_witness hk1 hUinext
  have hUgt : k < U.card := OMA.Erdos640GN.card_gt_of_strong hk1 hTstrong hTN
  have hUχ : (k : ℕ∞) ≤ (G.induce (U : Set V)).chromaticNumber :=
    OMA.Erdos640GN.chromatic_ge_of_strong hk1 hTstrong hTN
  refine ⟨(U : Set V), ⟨?_, ?_⟩, ?_⟩
  · rw [Set.ncard_coe_finset]; omega
  · intro X hXc
    let Xf : Finset V := (X.toFinite.toFinset) ∩ U
    have hXfsub : Xf ⊆ U := inter_subset_right
    have hXfcard : Xf.card < k := by
      have h1 : Xf.card ≤ X.toFinite.toFinset.card := Finset.card_le_card inter_subset_left
      have h2 : X.toFinite.toFinset.card = X.ncard := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      omega
    have hdiff_eq : (U : Set V) \ X = (U : Set V) \ (Xf : Set V) := by
      ext v
      simp only [Set.mem_sdiff, Finset.mem_coe, Xf, Finset.mem_inter, Set.Finite.mem_toFinset]
      tauto
    rw [hdiff_eq]
    by_contra hnc
    have hne : (U \ Xf).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : U ⊆ Xf := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have := Finset.card_le_card hsub
      omega
    obtain ⟨Y, Z, hYne, hZne, hpart, hdisj, hnoedge⟩ :=
      OMA.Erdos640GN.split_of_not_connected hne hnc
    exact OMA.Erdos640GN.no_small_cut hk1 hUmin hTstrong hTN hXfsub hXfcard
      hYne hZne hpart hdisj hnoedge
  · exact le_trans (Nat.cast_le.mpr hMk) hUχ
