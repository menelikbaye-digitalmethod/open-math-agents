import OMAStatements.S_mo_96487

namespace MO96487Proof

open SimpleGraph OMA.S_mo_96487

/-! ### Part 1: Balanced orientations of loopless finite undirected edge sets -/

private def outdeg {V : Type*} [DecidableEq V] (A : Finset (V × V)) (v : V) : ℕ :=
  (A.filter (fun e => e.1 = v)).card

private def indeg {V : Type*} [DecidableEq V] (A : Finset (V × V)) (v : V) : ℕ :=
  (A.filter (fun e => e.2 = v)).card

private def edgeDeg {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) (v : V) : ℕ :=
  (E.filter (fun e => v ∈ e)).card

private def IsOrientation {V : Type*} (E : Finset (Sym2 V)) (A : Finset (V × V)) : Prop :=
  (∀ u v, (u, v) ∈ A → s(u, v) ∈ E) ∧
  (∀ u v, ¬ ((u, v) ∈ A ∧ (v, u) ∈ A)) ∧
  (∀ e ∈ E, ∃ u v, e = s(u, v) ∧ (u, v) ∈ A)

private lemma outdeg_insert_of_notMem {V : Type*} [DecidableEq V]
    {A : Finset (V × V)} {u v : V} (h : (u, v) ∉ A) (x : V) :
    outdeg (insert (u, v) A) x = outdeg A x + (if x = u then 1 else 0) := by
  unfold outdeg
  by_cases hxu : x = u
  · subst hxu
    rw [Finset.filter_insert, if_pos rfl, if_pos rfl, Finset.card_insert_of_notMem]
    simp [h]
  · have hux : u ≠ x := Ne.symm hxu
    rw [Finset.filter_insert, if_neg hux, if_neg hxu, add_zero]

private lemma indeg_insert_of_notMem {V : Type*} [DecidableEq V]
    {A : Finset (V × V)} {u v : V} (h : (u, v) ∉ A) (x : V) :
    indeg (insert (u, v) A) x = indeg A x + (if x = v then 1 else 0) := by
  unfold indeg
  by_cases hxv : x = v
  · subst hxv
    rw [Finset.filter_insert, if_pos rfl, if_pos rfl, Finset.card_insert_of_notMem]
    simp [h]
  · have hvx : v ≠ x := Ne.symm hxv
    rw [Finset.filter_insert, if_neg hvx, if_neg hxv, add_zero]

private lemma outdeg_union_of_disjoint {V : Type*} [DecidableEq V]
    {A B : Finset (V × V)} (h : Disjoint A B) (x : V) :
    outdeg (A ∪ B) x = outdeg A x + outdeg B x := by
  unfold outdeg
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) h

private lemma indeg_union_of_disjoint {V : Type*} [DecidableEq V]
    {A B : Finset (V × V)} (h : Disjoint A B) (x : V) :
    indeg (A ∪ B) x = indeg A x + indeg B x := by
  unfold indeg
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) h

private lemma edgeDeg_add_sdiff {V : Type*} [DecidableEq V]
    {E E' : Finset (Sym2 V)} (hsub : E' ⊆ E) (x : V) :
    edgeDeg E x = edgeDeg E' x + edgeDeg (E \ E') x := by
  unfold edgeDeg
  have hunion : E = E' ∪ (E \ E') := (Finset.union_sdiff_of_subset hsub).symm
  conv_lhs => rw [hunion]
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro e h1 h2
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1

private lemma outdeg_add_indeg_eq_edgeDeg {V : Type*} [DecidableEq V]
    {E : Finset (Sym2 V)} {A : Finset (V × V)}
    (hloop : ∀ e ∈ E, ¬ e.IsDiag) (hor : IsOrientation E A) (v : V) :
    outdeg A v + indeg A v = edgeDeg E v := by
  have hdisj : Disjoint (A.filter (fun e => e.1 = v)) (A.filter (fun e => e.2 = v)) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have hmem : s(a, b) ∈ E := hor.1 a b h1.1
    rw [h1.2, h2.2] at hmem
    exact hloop _ hmem rfl
  unfold outdeg indeg edgeDeg
  rw [← Finset.card_union_of_disjoint hdisj]
  refine Finset.card_bij (fun e _ => s(e.1, e.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hmem
    simp only [Finset.mem_union, Finset.mem_filter] at hmem ⊢
    rcases hmem with ⟨hA, rfl⟩ | ⟨hA, rfl⟩
    · exact ⟨hor.1 _ _ hA, by simp⟩
    · exact ⟨hor.1 _ _ hA, by simp⟩
  · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
    have hA1 : (a₁, b₁) ∈ A := h1.elim And.left And.left
    have hA2 : (a₂, b₂) ∈ A := h2.elim And.left And.left
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd ⟨hA1, hA2⟩ (hor.2.1 _ _)
  · intro e he
    simp only [Finset.mem_filter] at he
    obtain ⟨u, w, rfl, hA⟩ := hor.2.2 e he.1
    have hvw : v = u ∨ v = w := by simpa using he.2
    refine ⟨(u, w), ?_, rfl⟩
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases hvw with rfl | rfl
    · exact Or.inl ⟨hA, rfl⟩
    · exact Or.inr ⟨hA, rfl⟩

private lemma exists_maximal_trail {V : Type*} [DecidableEq V] :
    ∀ (n : ℕ) (E : Finset (Sym2 V)), E.card ≤ n →
      (∀ e ∈ E, ¬ e.IsDiag) →
      ∀ v₀ : V, (∃ w : V, s(v₀, w) ∈ E) →
      ∃ (v_end : V) (A : Finset (V × V)) (E' : Finset (Sym2 V)),
        E' ⊆ E ∧ E'.card < E.card ∧
        IsOrientation (E \ E') A ∧
        (∀ x : V, outdeg A x + (if x = v_end then 1 else 0) =
          indeg A x + (if x = v₀ then 1 else 0)) ∧
        (∀ w : V, s(v_end, w) ∉ E') := by
  intro n
  induction n with
  | zero =>
    intro E hcard _ v₀ ⟨w, hw⟩
    have : 0 < E.card := Finset.card_pos.mpr ⟨s(v₀, w), hw⟩
    omega
  | succ n ih =>
    intro E hcard hloop v₀ ⟨v₁, hv₁⟩
    have hne01 : v₀ ≠ v₁ := fun h => hloop _ hv₁ (by simp [h])
    let E₁ : Finset (Sym2 V) := E.erase s(v₀, v₁)
    have hE₁_sub : E₁ ⊆ E := Finset.erase_subset _ _
    have hE₁_card_lt : E₁.card < E.card := Finset.card_erase_lt_of_mem hv₁
    have hE₁_card : E₁.card ≤ n := by omega
    have hE₁_loop : ∀ e ∈ E₁, ¬ e.IsDiag := fun e he => hloop e (hE₁_sub he)
    by_cases hcont : ∃ w : V, s(v₁, w) ∈ E₁
    · obtain ⟨v_end, A₁, E', hE'_sub, hE'_lt, hA₁_or, hA₁_bal, hmax⟩ :=
        ih E₁ hE₁_card hE₁_loop v₁ hcont
      have hnot_in_A₁ : (v₀, v₁) ∉ A₁ := fun h => by
        have hm := hA₁_or.1 v₀ v₁ h
        simp only [Finset.mem_sdiff] at hm
        exact (Finset.notMem_erase s(v₀, v₁) E) hm.1
      have hnot_rev_in_A₁ : (v₁, v₀) ∉ A₁ := fun h => by
        have hm := hA₁_or.1 v₁ v₀ h
        simp only [Finset.mem_sdiff] at hm
        rw [Sym2.eq_swap] at hm
        exact (Finset.notMem_erase s(v₀, v₁) E) hm.1
      refine ⟨v_end, insert (v₀, v₁) A₁, E', hE'_sub.trans hE₁_sub, lt_trans hE'_lt hE₁_card_lt,
        ?_, ?_, hmax⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro u v huv
          simp only [Finset.mem_insert] at huv
          rcases huv with h | h
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            refine Finset.mem_sdiff.mpr ⟨hv₁, fun hm => ?_⟩
            exact (Finset.notMem_erase s(u, v) E) (hE'_sub hm)
          · have hm := hA₁_or.1 u v h
            simp only [Finset.mem_sdiff] at hm ⊢
            exact ⟨hE₁_sub hm.1, hm.2⟩
        · intro u v ⟨h1, h2⟩
          simp only [Finset.mem_insert] at h1 h2
          rcases h1 with h1 | h1
          · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
            rcases h2 with h2 | h2
            · rcases Prod.mk.inj h2 with ⟨h, _⟩
              exact hne01 h.symm
            · exact hnot_rev_in_A₁ h2
          · rcases h2 with h2 | h2
            · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              exact hnot_rev_in_A₁ h1
            · exact hA₁_or.2.1 u v ⟨h1, h2⟩
        · intro e he
          simp only [Finset.mem_sdiff] at he
          by_cases heq : e = s(v₀, v₁)
          · exact ⟨v₀, v₁, heq, Finset.mem_insert_self _ _⟩
          · have he₁ : e ∈ E₁ \ E' :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨heq, he.1⟩, he.2⟩
            obtain ⟨u, v, rfl, huv⟩ := hA₁_or.2.2 e he₁
            exact ⟨u, v, rfl, Finset.mem_insert_of_mem huv⟩
      · intro x
        rw [outdeg_insert_of_notMem hnot_in_A₁ x, indeg_insert_of_notMem hnot_in_A₁ x]
        have hx := hA₁_bal x
        omega
    · push Not at hcont
      refine ⟨v₁, {(v₀, v₁)}, E₁, hE₁_sub, hE₁_card_lt, ?_, ?_, hcont⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro u v huv
          simp only [Finset.mem_singleton] at huv
          rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
          exact Finset.mem_sdiff.mpr ⟨hv₁, Finset.notMem_erase _ _⟩
        · intro u v ⟨h1, h2⟩
          simp only [Finset.mem_singleton] at h1 h2
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rcases Prod.mk.inj h2 with ⟨h, _⟩
          exact hne01 h.symm
        · intro e he
          simp only [Finset.mem_sdiff, E₁, Finset.mem_erase, not_and] at he
          by_cases heq : e = s(v₀, v₁)
          · exact ⟨v₀, v₁, heq, Finset.mem_singleton_self _⟩
          · exact absurd he.1 (he.2 heq)
      · intro x
        by_cases h1 : x = v₀ <;> by_cases h2 : x = v₁ <;>
          simp [outdeg, indeg, Finset.filter_singleton, h1, h2, hne01, hne01.symm, eq_comm]

private lemma exists_balanced_orientation_aux {V : Type*} [DecidableEq V] :
    ∀ (n : ℕ) (E : Finset (Sym2 V)), E.card ≤ n →
      (∀ e ∈ E, ¬ e.IsDiag) →
      ∃ A : Finset (V × V),
        IsOrientation E A ∧
        ∀ x : V, outdeg A x ≤ indeg A x + 1 ∧ indeg A x ≤ outdeg A x + 1 := by
  intro n
  induction n with
  | zero =>
    intro E hcard _
    have hE : E = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hE
    refine ⟨∅, ⟨by simp, by simp, by simp⟩, fun x => by simp [outdeg, indeg]⟩
  | succ n ih =>
    intro E hcard hloop
    by_cases hE_empty : E = ∅
    · subst hE_empty
      exact ⟨∅, ⟨by simp, by simp, by simp⟩, fun x => by simp [outdeg, indeg]⟩
    have hcombine : ∀ (A A' : Finset (V × V)) (E' : Finset (Sym2 V)),
        E' ⊆ E → IsOrientation (E \ E') A → IsOrientation E' A' →
        Disjoint A' A ∧ IsOrientation E (A' ∪ A) := by
      intro A A' E' hsub hA hA'
      have hdisj : Disjoint A' A := by
        rw [Finset.disjoint_left]
        rintro ⟨u, v⟩ h1 h2
        have hm1 := hA'.1 u v h1
        have hm2 := (Finset.mem_sdiff.mp (hA.1 u v h2)).2
        exact hm2 hm1
      refine ⟨hdisj, ?_, ?_, ?_⟩
      · intro u v huv
        rcases Finset.mem_union.mp huv with h1 | h2
        · exact hsub (hA'.1 u v h1)
        · exact (Finset.mem_sdiff.mp (hA.1 u v h2)).1
      · intro u v ⟨h1, h2⟩
        rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
        · exact hA'.2.1 u v ⟨h1, h2⟩
        · have hm1 := hA'.1 u v h1
          have hm2 := (Finset.mem_sdiff.mp (hA.1 v u h2)).2
          rw [Sym2.eq_swap] at hm2
          exact hm2 hm1
        · have hm1 := (Finset.mem_sdiff.mp (hA.1 u v h1)).2
          have hm2 := hA'.1 v u h2
          rw [Sym2.eq_swap] at hm2
          exact hm1 hm2
        · exact hA.2.1 u v ⟨h1, h2⟩
      · intro e he
        by_cases he' : e ∈ E'
        · obtain ⟨u, v, rfl, huv⟩ := hA'.2.2 e he'
          exact ⟨u, v, rfl, Finset.mem_union_left _ huv⟩
        · obtain ⟨u, v, rfl, huv⟩ := hA.2.2 e (Finset.mem_sdiff.mpr ⟨he, he'⟩)
          exact ⟨u, v, rfl, Finset.mem_union_right _ huv⟩
    by_cases hodd : ∃ v₀ : V, Odd (edgeDeg E v₀)
    · obtain ⟨v₀, hv₀_odd⟩ := hodd
      have hdeg_pos : 0 < edgeDeg E v₀ := by
        rcases hv₀_odd with ⟨k, hk⟩
        omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hdeg_pos
      simp only [Finset.mem_filter] at he
      have hinc : ∃ w : V, s(v₀, w) ∈ E := by
        induction e using Sym2.ind with
        | _ a b =>
          have hv : v₀ = a ∨ v₀ = b := by simpa using he.2
          rcases hv with rfl | rfl
          · exact ⟨b, he.1⟩
          · exact ⟨a, by rw [Sym2.eq_swap]; exact he.1⟩
      obtain ⟨v_end, A, E', hsub, hlt, hA_or, hA_bal, hmax⟩ :=
        exists_maximal_trail (n + 1) E hcard hloop v₀ hinc
      obtain ⟨A', hA'_or, hA'_bal⟩ := ih E' (by omega) (fun e he => hloop e (hsub he))
      obtain ⟨hdisj, hU_or⟩ := hcombine A A' E' hsub hA_or hA'_or
      have hdeg_end_zero : edgeDeg E' v_end = 0 := by
        rw [edgeDeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he' hmem
        induction e using Sym2.ind with
        | _ a b =>
          have hv : v_end = a ∨ v_end = b := by simpa using hmem
          rcases hv with rfl | rfl
          · exact hmax b he'
          · exact hmax a (by rwa [Sym2.eq_swap])
      have hloop_diff : ∀ e ∈ E \ E', ¬ e.IsDiag := fun e he => hloop e (Finset.mem_sdiff.mp he).1
      have hloop_E' : ∀ e ∈ E', ¬ e.IsDiag := fun e he => hloop e (hsub he)
      have hne_end : v₀ ≠ v_end := by
        intro heq
        subst heq
        have hsum := edgeDeg_add_sdiff hsub v₀
        have hA_deg := outdeg_add_indeg_eq_edgeDeg hloop_diff hA_or v₀
        have hbal0 := hA_bal v₀
        rcases hv₀_odd with ⟨k, hk⟩
        omega
      refine ⟨A' ∪ A, hU_or, fun x => ?_⟩
      rw [outdeg_union_of_disjoint hdisj x, indeg_union_of_disjoint hdisj x]
      have hbalA := hA_bal x
      have hbalA' := hA'_bal x
      by_cases hx0 : x = v₀
      · subst hx0
        have hsum := edgeDeg_add_sdiff hsub x
        have hA_deg := outdeg_add_indeg_eq_edgeDeg hloop_diff hA_or x
        have hA'_deg := outdeg_add_indeg_eq_edgeDeg hloop_E' hA'_or x
        rcases hv₀_odd with ⟨k, hk⟩
        simp only [↓reduceIte, if_neg hne_end] at hbalA
        omega
      · by_cases hxe : x = v_end
        · subst hxe
          have hA'_deg := outdeg_add_indeg_eq_edgeDeg hloop_E' hA'_or x
          simp only [↓reduceIte, if_neg hx0] at hbalA
          omega
        · simp only [if_neg hx0, if_neg hxe] at hbalA
          omega
    · push Not at hodd
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hE_empty
      have hex : ∃ v₀ w : V, s(v₀, w) ∈ E := by
        induction e using Sym2.ind with
        | _ a b => exact ⟨a, b, he⟩
      obtain ⟨v₀, w₀, hw₀⟩ := hex
      obtain ⟨v_end, A, E', hsub, hlt, hA_or, hA_bal, hmax⟩ :=
        exists_maximal_trail (n + 1) E hcard hloop v₀ ⟨w₀, hw₀⟩
      obtain ⟨A', hA'_or, hA'_bal⟩ := ih E' (by omega) (fun e he => hloop e (hsub he))
      obtain ⟨hdisj, hU_or⟩ := hcombine A A' E' hsub hA_or hA'_or
      have hdeg_end_zero : edgeDeg E' v_end = 0 := by
        rw [edgeDeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he' hmem
        induction e using Sym2.ind with
        | _ a b =>
          have hv : v_end = a ∨ v_end = b := by simpa using hmem
          rcases hv with rfl | rfl
          · exact hmax b he'
          · exact hmax a (by rwa [Sym2.eq_swap])
      have hloop_diff : ∀ e ∈ E \ E', ¬ e.IsDiag := fun e he => hloop e (Finset.mem_sdiff.mp he).1
      have heq_end : v_end = v₀ := by
        by_contra hne
        have heven : Even (edgeDeg E v_end) := Nat.not_odd_iff_even.mp (hodd v_end)
        have hsum := edgeDeg_add_sdiff hsub v_end
        have hA_deg := outdeg_add_indeg_eq_edgeDeg hloop_diff hA_or v_end
        have hbal_end := hA_bal v_end
        simp only [↓reduceIte, if_neg hne] at hbal_end
        rcases heven with ⟨k, hk⟩
        omega
      refine ⟨A' ∪ A, hU_or, fun x => ?_⟩
      rw [outdeg_union_of_disjoint hdisj x, indeg_union_of_disjoint hdisj x]
      have hbalA := hA_bal x
      have hbalA' := hA'_bal x
      rw [heq_end] at hbalA
      omega

/-! ### Part 2: Konig's edge coloring of bipartite graphs via ReflTransGen Kempe swap -/

private lemma bipartite_edge_coloring {V : Type*} [DecidableEq V] (m : ℕ) (hm : 0 < m) :
    ∀ (n : ℕ) (B : Finset (V × V)), B.card ≤ n →
      (∀ u : V, outdeg B u ≤ m) →
      (∀ v : V, indeg B v ≤ m) →
      ∃ col : V × V → Fin m,
        (∀ u v₁ v₂, (u, v₁) ∈ B → (u, v₂) ∈ B → col (u, v₁) = col (u, v₂) → v₁ = v₂) ∧
        (∀ u₁ u₂ v, (u₁, v) ∈ B → (u₂, v) ∈ B → col (u₁, v) = col (u₂, v) → u₁ = u₂) := by
  classical
  intro n
  induction n with
  | zero =>
    intro B hcard _ _
    have hB : B = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hB
    exact ⟨fun _ => ⟨0, hm⟩, by simp, by simp⟩
  | succ n ih =>
    intro B hcard hout hin
    by_cases hB_empty : B = ∅
    · subst hB_empty
      exact ⟨fun _ => ⟨0, hm⟩, by simp, by simp⟩
    obtain ⟨⟨u₀, v₀⟩, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hB_empty
    let B' : Finset (V × V) := B.erase (u₀, v₀)
    have hB'_sub : B' ⊆ B := Finset.erase_subset _ _
    have hB'_card : B'.card ≤ n := by
      have : B'.card < B.card := Finset.card_erase_lt_of_mem he₀
      omega
    have hB'_out : ∀ u, outdeg B' u ≤ m := fun u =>
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hB'_sub)) (hout u)
    have hB'_in : ∀ v, indeg B' v ≤ m := fun v =>
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hB'_sub)) (hin v)
    obtain ⟨col, hleft, hright⟩ := ih B' hB'_card hB'_out hB'_in
    -- Find missing color alpha at left u0 in B'
    have hα_ex : ∃ α : Fin m, ∀ w : V, (u₀, w) ∈ B' → col (u₀, w) ≠ α := by
      have hcard_lt : (B'.filter (fun e => e.1 = u₀)).card < m := by
        have h1 : (B'.filter (fun e => e.1 = u₀)).card < (B.filter (fun e => e.1 = u₀)).card := by
          refine Finset.card_lt_card ⟨Finset.filter_subset_filter _ hB'_sub, ?_⟩
          intro hsub
          have hmem : (u₀, v₀) ∈ B.filter (fun e => e.1 = u₀) := Finset.mem_filter.mpr ⟨he₀, rfl⟩
          exact (Finset.notMem_erase (u₀, v₀) B) (Finset.mem_filter.mp (hsub hmem)).1
        exact lt_of_lt_of_le h1 (hout u₀)
      have himg_lt : ((B'.filter (fun e => e.1 = u₀)).image col).card <
          (Finset.univ : Finset (Fin m)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt Finset.card_image_le hcard_lt
      have hne : (Finset.univ \ (B'.filter (fun e => e.1 = u₀)).image col).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ]
        omega
      obtain ⟨α, hα⟩ := hne
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_filter, not_exists, not_and] at hα
      exact ⟨α, fun w hw => hα (u₀, w) ⟨hw, rfl⟩⟩
    -- Find missing color beta at right v0 in B'
    have hβ_ex : ∃ β : Fin m, ∀ w : V, (w, v₀) ∈ B' → col (w, v₀) ≠ β := by
      have hcard_lt : (B'.filter (fun e => e.2 = v₀)).card < m := by
        have h1 : (B'.filter (fun e => e.2 = v₀)).card < (B.filter (fun e => e.2 = v₀)).card := by
          refine Finset.card_lt_card ⟨Finset.filter_subset_filter _ hB'_sub, ?_⟩
          intro hsub
          have hmem : (u₀, v₀) ∈ B.filter (fun e => e.2 = v₀) := Finset.mem_filter.mpr ⟨he₀, rfl⟩
          exact (Finset.notMem_erase (u₀, v₀) B) (Finset.mem_filter.mp (hsub hmem)).1
        exact lt_of_lt_of_le h1 (hin v₀)
      have himg_lt : ((B'.filter (fun e => e.2 = v₀)).image col).card <
          (Finset.univ : Finset (Fin m)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt Finset.card_image_le hcard_lt
      have hne : (Finset.univ \ (B'.filter (fun e => e.2 = v₀)).image col).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ]
        omega
      obtain ⟨β, hβ⟩ := hne
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_filter, not_exists, not_and] at hβ
      exact ⟨β, fun w hw => hβ (w, v₀) ⟨hw, rfl⟩⟩
    obtain ⟨α, hα⟩ := hα_ex
    obtain ⟨β, hβ⟩ := hβ_ex
    by_cases hαβ : α = β
    · subst hαβ
      let col' : V × V → Fin m := fun e => if e = (u₀, v₀) then α else col e
      refine ⟨col', ?_, ?_⟩
      · intro u v₁ v₂ h1 h2 heq
        by_cases he1 : (u, v₁) = (u₀, v₀) <;> by_cases he2 : (u, v₂) = (u₀, v₀)
        · rcases Prod.mk.inj he1 with ⟨_, rfl⟩
          rcases Prod.mk.inj he2 with ⟨_, rfl⟩
          rfl
        · rcases Prod.mk.inj he1 with ⟨rfl, rfl⟩
          simp only [col', if_pos rfl, if_neg he2] at heq
          exact absurd heq.symm (hα v₂ (Finset.mem_erase.mpr ⟨he2, h2⟩))
        · rcases Prod.mk.inj he2 with ⟨rfl, rfl⟩
          simp only [col', if_neg he1, if_pos rfl] at heq
          exact absurd heq (hα v₁ (Finset.mem_erase.mpr ⟨he1, h1⟩))
        · simp only [col', if_neg he1, if_neg he2] at heq
          exact hleft u v₁ v₂ (Finset.mem_erase.mpr ⟨he1, h1⟩)
            (Finset.mem_erase.mpr ⟨he2, h2⟩) heq
      · intro u₁ u₂ v h1 h2 heq
        by_cases he1 : (u₁, v) = (u₀, v₀) <;> by_cases he2 : (u₂, v) = (u₀, v₀)
        · rcases Prod.mk.inj he1 with ⟨rfl, _⟩
          rcases Prod.mk.inj he2 with ⟨rfl, _⟩
          rfl
        · rcases Prod.mk.inj he1 with ⟨rfl, rfl⟩
          simp only [col', if_pos rfl, if_neg he2] at heq
          exact absurd heq.symm (hβ u₂ (Finset.mem_erase.mpr ⟨he2, h2⟩))
        · rcases Prod.mk.inj he2 with ⟨rfl, rfl⟩
          simp only [col', if_neg he1, if_pos rfl] at heq
          exact absurd heq (hβ u₁ (Finset.mem_erase.mpr ⟨he1, h1⟩))
        · simp only [col', if_neg he1, if_neg he2] at heq
          exact hright u₁ u₂ v (Finset.mem_erase.mpr ⟨he1, h1⟩)
            (Finset.mem_erase.mpr ⟨he2, h2⟩) heq
    · -- Directed Kempe chain: beta goes Left -> Right, alpha goes Right -> Left
      let step : (V ⊕ V) → (V ⊕ V) → Prop := fun x y =>
        match x, y with
        | Sum.inl u, Sum.inr v => (u, v) ∈ B' ∧ col (u, v) = β
        | Sum.inr v, Sum.inl u => (u, v) ∈ B' ∧ col (u, v) = α
        | _, _ => False
      have hstep_uniq : ∀ y₁ y₂ x, step y₁ x → step y₂ x → y₁ = y₂ := by
        intro y₁ y₂ x h1 h2
        cases x with
        | inl u =>
          cases y₁ with
          | inl _ => exact False.elim h1
          | inr v₁ =>
            cases y₂ with
            | inl _ => exact False.elim h2
            | inr v₂ =>
              exact congrArg Sum.inr (hleft u v₁ v₂ h1.1 h2.1 (h1.2.trans h2.2.symm))
        | inr v =>
          cases y₁ with
          | inr _ => exact False.elim h1
          | inl u₁ =>
            cases y₂ with
            | inr _ => exact False.elim h2
            | inl u₂ =>
              exact congrArg Sum.inl (hright u₁ u₂ v h1.1 h2.1 (h1.2.trans h2.2.symm))
      have hno_in_u0 : ∀ y, ¬ step y (Sum.inl u₀) := by
        intro y hy
        cases y with
        | inl _ => exact hy
        | inr v => exact hα v hy.1 hy.2
      have hno_in_v0 : ∀ y, ¬ step y (Sum.inr v₀) := by
        intro y hy
        cases y with
        | inr _ => exact hy
        | inl u => exact hβ u hy.1 hy.2
      let K : V ⊕ V → Prop := fun x => Relation.ReflTransGen step (Sum.inl u₀) x
      have hK_u0 : K (Sum.inl u₀) := Relation.ReflTransGen.refl
      have hK_not_v0 : ¬ K (Sum.inr v₀) := by
        intro hk
        rcases Relation.ReflTransGen.cases_tail hk with h | ⟨y, _, hy⟩
        · exact Sum.inl_ne_inr h.symm
        · exact hno_in_v0 y hy
      have hK_iff : ∀ y x, step y x → (K y ↔ K x) := by
        intro y x hstep
        constructor
        · intro hy
          exact Relation.ReflTransGen.tail hy hstep
        · intro hx
          rcases Relation.ReflTransGen.cases_tail hx with rfl | ⟨z, hz, hzx⟩
          · exact absurd hstep (hno_in_u0 y)
          · rw [hstep_uniq y z x hstep hzx]
            exact hz
      let col' : V × V → Fin m := fun e =>
        if e = (u₀, v₀) then β
        else if K (Sum.inl e.1) then Equiv.swap α β (col e)
        else col e
      have hcol'_right : ∀ u v, (u, v) ∈ B' →
          col' (u, v) = if K (Sum.inr v) then Equiv.swap α β (col (u, v)) else col (u, v) := by
        intro u v huv
        have hne : (u, v) ≠ (u₀, v₀) := (Finset.mem_erase.mp huv).1
        simp only [col', if_neg hne]
        by_cases hcb : col (u, v) = β
        · have hiff : K (Sum.inl u) ↔ K (Sum.inr v) := hK_iff _ _ ⟨huv, hcb⟩
          simp [hiff]
        · by_cases hca : col (u, v) = α
          · have hiff : K (Sum.inr v) ↔ K (Sum.inl u) := hK_iff _ _ ⟨huv, hca⟩
            simp [hiff]
          · rw [Equiv.swap_apply_of_ne_of_ne hca hcb]
            split_ifs <;> rfl
      refine ⟨col', ?_, ?_⟩
      · intro u v₁ v₂ h1 h2 heq
        by_cases he1 : (u, v₁) = (u₀, v₀) <;> by_cases he2 : (u, v₂) = (u₀, v₀)
        · rcases Prod.mk.inj he1 with ⟨_, rfl⟩
          rcases Prod.mk.inj he2 with ⟨_, rfl⟩
          rfl
        · rcases Prod.mk.inj he1 with ⟨rfl, rfl⟩
          have hv2 : (u, v₂) ∈ B' := Finset.mem_erase.mpr ⟨he2, h2⟩
          simp only [col', if_pos rfl, if_neg he2, if_pos hK_u0] at heq
          have hca : col (u, v₂) = α := by
            have := congrArg (Equiv.swap α β) heq
            simpa [Equiv.swap_apply_right] using this.symm
          exact absurd hca (hα v₂ hv2)
        · rcases Prod.mk.inj he2 with ⟨rfl, rfl⟩
          have hv1 : (u, v₁) ∈ B' := Finset.mem_erase.mpr ⟨he1, h1⟩
          simp only [col', if_pos rfl, if_neg he1, if_pos hK_u0] at heq
          have hca : col (u, v₁) = α := by
            have := congrArg (Equiv.swap α β) heq
            simpa [Equiv.swap_apply_right] using this
          exact absurd hca (hα v₁ hv1)
        · have hv1 : (u, v₁) ∈ B' := Finset.mem_erase.mpr ⟨he1, h1⟩
          have hv2 : (u, v₂) ∈ B' := Finset.mem_erase.mpr ⟨he2, h2⟩
          simp only [col', if_neg he1, if_neg he2] at heq
          by_cases hk : K (Sum.inl u)
          · simp only [if_pos hk] at heq
            exact hleft u v₁ v₂ hv1 hv2 ((Equiv.swap α β).injective heq)
          · simp only [if_neg hk] at heq
            exact hleft u v₁ v₂ hv1 hv2 heq
      · intro u₁ u₂ v h1 h2 heq
        by_cases he1 : (u₁, v) = (u₀, v₀) <;> by_cases he2 : (u₂, v) = (u₀, v₀)
        · rcases Prod.mk.inj he1 with ⟨rfl, _⟩
          rcases Prod.mk.inj he2 with ⟨rfl, _⟩
          rfl
        · rcases Prod.mk.inj he1 with ⟨rfl, rfl⟩
          have hu2 : (u₂, v) ∈ B' := Finset.mem_erase.mpr ⟨he2, h2⟩
          rw [hcol'_right u₂ v hu2] at heq
          simp only [col', if_pos rfl, if_neg hK_not_v0] at heq
          exact absurd heq.symm (hβ u₂ hu2)
        · rcases Prod.mk.inj he2 with ⟨rfl, rfl⟩
          have hu1 : (u₁, v) ∈ B' := Finset.mem_erase.mpr ⟨he1, h1⟩
          rw [hcol'_right u₁ v hu1] at heq
          simp only [col', if_pos rfl, if_neg hK_not_v0] at heq
          exact absurd heq (hβ u₁ hu1)
        · have hu1 : (u₁, v) ∈ B' := Finset.mem_erase.mpr ⟨he1, h1⟩
          have hu2 : (u₂, v) ∈ B' := Finset.mem_erase.mpr ⟨he2, h2⟩
          rw [hcol'_right u₁ v hu1, hcol'_right u₂ v hu2] at heq
          by_cases hk : K (Sum.inr v)
          · simp only [if_pos hk] at heq
            exact hright u₁ u₂ v hu1 hu2 ((Equiv.swap α β).injective heq)
          · simp only [if_neg hk] at heq
            exact hright u₁ u₂ v hu1 hu2 heq

/-! ### Part 3: ZMod (2 * m + 1) arithmetic and assembly -/

private lemma edgeDeg_edgeFinset_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    edgeDeg G.edgeFinset v = G.degree v := by
  unfold edgeDeg
  rw [← G.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
  · intro w hw
    rw [G.mem_neighborFinset] at hw
    simp [SimpleGraph.mem_edgeFinset, hw]
  · intro w₁ _ w₂ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨rfl, h⟩
    · exact h
    · exact h
  · intro e he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      have hv : v = a ∨ v = b := by simpa using he.2
      rcases hv with rfl | rfl
      · exact ⟨b, (G.mem_neighborFinset v b).mpr he.1, rfl⟩
      · exact ⟨a, (G.mem_neighborFinset v a).mpr ((G.adj_comm _ _).mp he.1), Sym2.eq_swap⟩

private lemma zmod_nz_card (m : ℕ) :
    Fintype.card { z : ZMod (2 * m + 1) // z ≠ 0 } = 2 * m := by
  rw [Fintype.card_subtype_compl, ZMod.card (2 * m + 1), Fintype.card_unique]
  omega

private lemma nzNeg_involutive (n : ℕ) : Function.Involutive (nzNeg n) := by
  intro x
  ext
  exact neg_neg x.1

private lemma nzNeg_fixed_point_free (m : ℕ) :
    ∀ c : { z : ZMod (2 * m + 1) // z ≠ 0 }, nzNeg (2 * m + 1) c ≠ c := by
  intro c h
  have h1 : -c.1 = c.1 := congrArg Subtype.val h
  have h2 : (2 : ZMod (2 * m + 1)) * c.1 = 0 := by
    calc (2 : ZMod (2 * m + 1)) * c.1 = c.1 + c.1 := by ring
      _ = c.1 + -c.1 := by rw [h1]
      _ = 0 := add_neg_cancel c.1
  have hmod : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self (2 * m + 1)
  have hc0 : c.1 = 0 := by
    calc c.1 = ((m : ZMod (2 * m + 1)) + 1) * ((2 : ZMod (2 * m + 1)) * c.1) -
            ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) * c.1 := by
          push_cast
          ring
      _ = ((m : ZMod (2 * m + 1)) + 1) * 0 - 0 * c.1 := by rw [h2, hmod]
      _ = 0 := by ring
  exact c.2 hc0

private lemma fin_cast_ne_zero {m : ℕ} (c : Fin m) :
    ((c.val + 1 : ℕ) : ZMod (2 * m + 1)) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
  omega

private lemma fin_cast_inj {m : ℕ} {c₁ c₂ : Fin m}
    (h : ((c₁.val + 1 : ℕ) : ZMod (2 * m + 1)) = ((c₂.val + 1 : ℕ) : ZMod (2 * m + 1))) :
    c₁ = c₂ := by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  exact Fin.ext (by omega)

private lemma fin_cast_ne_neg {m : ℕ} (c₁ c₂ : Fin m) :
    ((c₁.val + 1 : ℕ) : ZMod (2 * m + 1)) ≠ -((c₂.val + 1 : ℕ) : ZMod (2 * m + 1)) := by
  intro h
  have hsum : ((c₁.val + 1 + (c₂.val + 1) : ℕ) : ZMod (2 * m + 1)) = 0 := by
    rw [Nat.cast_add, h, neg_add_cancel]
  have hv := congrArg ZMod.val hsum
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
  omega

private lemma exists_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : ∀ v : V, G.degree v ≤ Δ) :
    Nonempty (InvolutionColoring G (nzNeg (2 * ((Δ + 1) / 2) + 1))) := by
  set m := (Δ + 1) / 2
  by_cases hm : m = 0
  · have hΔ0 : Δ = 0 := by omega
    have hno_adj : ∀ u v : V, ¬ G.Adj u v := by
      intro u v huv
      have hdeg : 0 < G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
      have := hΔ u
      omega
    refine ⟨⟨fun u v h => False.elim (hno_adj u v h),
      fun u v h => False.elim (hno_adj u v h),
      fun u v₁ _ h₁ _ _ => False.elim (hno_adj u v₁ h₁),
      fun u₁ _ v h₁ _ _ => False.elim (hno_adj u₁ v h₁)⟩⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hloop : ∀ e ∈ G.edgeFinset, ¬ e.IsDiag := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := G.mem_edgeFinset.mp he
        exact G.ne_of_adj hadj
    obtain ⟨A, hA_or, hA_bal⟩ :=
      exists_balanced_orientation_aux G.edgeFinset.card G.edgeFinset le_rfl hloop
    have hA_out : ∀ v : V, outdeg A v ≤ m := by
      intro v
      have hsum := outdeg_add_indeg_eq_edgeDeg hloop hA_or v
      rw [edgeDeg_edgeFinset_eq_degree] at hsum
      have hd := hΔ v
      have hb := hA_bal v
      omega
    have hA_in : ∀ v : V, indeg A v ≤ m := by
      intro v
      have hsum := outdeg_add_indeg_eq_edgeDeg hloop hA_or v
      rw [edgeDeg_edgeFinset_eq_degree] at hsum
      have hd := hΔ v
      have hb := hA_bal v
      omega
    obtain ⟨col, hleft, hright⟩ :=
      bipartite_edge_coloring m hm_pos A.card A le_rfl hA_out hA_in
    have hmem_or : ∀ u v : V, G.Adj u v → (u, v) ∈ A ∨ (v, u) ∈ A := by
      intro u v huv
      have he : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
      obtain ⟨a, b, hab, hA⟩ := hA_or.2.2 s(u, v) he
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hA
      · exact Or.inr hA
    let f : ∀ u v : V, G.Adj u v → { z : ZMod (2 * m + 1) // z ≠ 0 } := fun u v _ =>
      if (u, v) ∈ A then
        ⟨((col (u, v)).val + 1 : ℕ), fin_cast_ne_zero (col (u, v))⟩
      else
        ⟨-((col (v, u)).val + 1 : ℕ), neg_ne_zero.mpr (fin_cast_ne_zero (col (v, u)))⟩
    have hsymm : ∀ u v (h : G.Adj u v), f v u ((G.adj_comm u v).mp h) = nzNeg (2 * m + 1) (f u v h) := by
      intro u v h
      rcases hmem_or u v h with huv | hvu
      · have hnot : (v, u) ∉ A := fun h' => hA_or.2.1 u v ⟨huv, h'⟩
        ext
        simp [f, nzNeg, huv, hnot]
      · have hnot : (u, v) ∉ A := fun h' => hA_or.2.1 v u ⟨hvu, h'⟩
        ext
        simp [f, nzNeg, hvu, hnot]
    have htail : ∀ u v₁ v₂ (h₁ : G.Adj u v₁) (h₂ : G.Adj u v₂),
        f u v₁ h₁ = f u v₂ h₂ → v₁ = v₂ := by
      intro u v₁ v₂ h₁ h₂ heq
      have hval := congrArg Subtype.val heq
      rcases hmem_or u v₁ h₁ with h1A | h1B <;> rcases hmem_or u v₂ h₂ with h2A | h2B
      · simp only [f, if_pos h1A, if_pos h2A] at hval
        exact hleft u v₁ v₂ h1A h2A (fin_cast_inj hval)
      · have h2not : (u, v₂) ∉ A := fun h' => hA_or.2.1 v₂ u ⟨h2B, h'⟩
        simp only [f, if_pos h1A, if_neg h2not] at hval
        exact absurd hval (fin_cast_ne_neg _ _)
      · have h1not : (u, v₁) ∉ A := fun h' => hA_or.2.1 v₁ u ⟨h1B, h'⟩
        simp only [f, if_neg h1not, if_pos h2A] at hval
        exact absurd hval.symm (fin_cast_ne_neg _ _)
      · have h1not : (u, v₁) ∉ A := fun h' => hA_or.2.1 v₁ u ⟨h1B, h'⟩
        have h2not : (u, v₂) ∉ A := fun h' => hA_or.2.1 v₂ u ⟨h2B, h'⟩
        simp only [f, if_neg h1not, if_neg h2not] at hval
        exact hright v₁ v₂ u h1B h2B (fin_cast_inj (neg_inj.mp hval))
    have hhead : ∀ u₁ u₂ v (h₁ : G.Adj u₁ v) (h₂ : G.Adj u₂ v),
        f u₁ v h₁ = f u₂ v h₂ → u₁ = u₂ := by
      intro u₁ u₂ v h₁ h₂ heq
      have h1 := hsymm u₁ v h₁
      have h2 := hsymm u₂ v h₂
      have heq' : f v u₁ ((G.adj_comm u₁ v).mp h₁) = f v u₂ ((G.adj_comm u₂ v).mp h₂) := by
        rw [h1, h2, heq]
      exact htail v u₁ u₂ ((G.adj_comm u₁ v).mp h₁) ((G.adj_comm u₂ v).mp h₂) heq'
    exact ⟨⟨f, hsymm, htail, hhead⟩⟩

/-! ### Part 4: Lower bounds and sharpness -/

private lemma even_card_of_fpf_involution {C : Type*} [DecidableEq C]
    (φ : C → C) (hinv : Function.Involutive φ) (hfpf : ∀ c : C, φ c ≠ c) :
    ∀ (n : ℕ) (s : Finset C), s.card ≤ n → (∀ c ∈ s, φ c ∈ s) → Even s.card := by
  intro n
  induction n with
  | zero =>
    intro s hcard _
    have hs : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hs
    exact ⟨0, rfl⟩
  | succ n ih =>
    intro s hcard hclosed
    by_cases hs : s = ∅
    · subst hs
      exact ⟨0, rfl⟩
    obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have hφc : φ c ∈ s := hclosed c hc
    have hne : φ c ≠ c := hfpf c
    let s' : Finset C := (s.erase c).erase (φ c)
    have hφc_in : φ c ∈ s.erase c := Finset.mem_erase.mpr ⟨hne, hφc⟩
    have hcard_s' : s'.card + 2 = s.card := by
      have h1 : s'.card + 1 = (s.erase c).card := Finset.card_erase_add_one hφc_in
      have h2 : (s.erase c).card + 1 = s.card := Finset.card_erase_add_one hc
      omega
    have hclosed' : ∀ x ∈ s', φ x ∈ s' := by
      intro x hx
      simp only [s', Finset.mem_erase] at hx ⊢
      refine ⟨fun h => hx.2.1 (by simpa [hinv x, hinv c] using congrArg φ h),
              fun h => hx.1 (by simpa [hinv x, hinv c] using congrArg φ h),
              hclosed x hx.2.2⟩
    obtain ⟨k, hk⟩ := ih s' (by omega) hclosed'
    exact ⟨k + 1, by omega⟩

private lemma lower_bounds {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : C → C)
    (hinv : Function.Involutive φ) (hcol : Nonempty (InvolutionColoring G φ)) :
    (∀ v : V, G.degree v ≤ Fintype.card C) ∧
    ((∀ c : C, φ c ≠ c) →
      Even (Fintype.card C) ∧ ∀ v : V, 2 * ((G.degree v + 1) / 2) ≤ Fintype.card C) := by
  classical
  obtain ⟨f⟩ := hcol
  have hdeg : ∀ v : V, G.degree v ≤ Fintype.card C := by
    intro v
    rw [← G.card_neighborFinset_eq_degree]
    by_cases hne : (G.neighborFinset v).Nonempty
    · obtain ⟨w₀, hw₀⟩ := hne
      let c₀ : C := f.color v w₀ ((G.mem_neighborFinset v w₀).mp hw₀)
      rw [← Finset.card_univ]
      refine Finset.card_le_card_of_injOn
        (fun w => if h : G.Adj v w then f.color v w h else c₀) ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro w₁ hw₁ w₂ hw₂ heq
        have h1 : G.Adj v w₁ := (G.mem_neighborFinset v w₁).mp hw₁
        have h2 : G.Adj v w₂ := (G.mem_neighborFinset v w₂).mp hw₂
        simp only [dif_pos h1, dif_pos h2] at heq
        exact f.tail_inj v w₁ w₂ h1 h2 heq
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  refine ⟨hdeg, fun hfpf => ?_⟩
  have heven : Even (Fintype.card C) := by
    rw [← Finset.card_univ]
    exact even_card_of_fpf_involution φ hinv hfpf _ Finset.univ le_rfl fun _ _ => Finset.mem_univ _
  refine ⟨heven, fun v => ?_⟩
  have hd := hdeg v
  rcases heven with ⟨k, hk⟩
  omega

theorem main_proof :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (Δ : ℕ), (∀ v : V, G.degree v ≤ Δ) →
      let m := (Δ + 1) / 2
      2 * m ≤ Δ + 1 ∧
      Fintype.card { z : ZMod (2 * m + 1) // z ≠ 0 } = 2 * m ∧
      Function.Involutive (nzNeg (2 * m + 1)) ∧
      (∀ c : { z : ZMod (2 * m + 1) // z ≠ 0 }, nzNeg (2 * m + 1) c ≠ c) ∧
      Nonempty (InvolutionColoring G (nzNeg (2 * m + 1)))) ∧
    (∀ {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
      (G : SimpleGraph V) [DecidableRel G.Adj] (φ : C → C),
      Function.Involutive φ →
      Nonempty (InvolutionColoring G φ) →
      (∀ v : V, G.degree v ≤ Fintype.card C) ∧
      ((∀ c : C, φ c ≠ c) →
        Even (Fintype.card C) ∧ ∀ v : V, 2 * ((G.degree v + 1) / 2) ≤ Fintype.card C)) := by
  refine ⟨?_, fun G _ φ hinv hcol => lower_bounds G φ hinv hcol⟩
  intro V _ _ G _ Δ hΔ
  dsimp only
  refine ⟨by omega, zmod_nz_card _, nzNeg_involutive _, nzNeg_fixed_point_free _,
    exists_coloring G Δ hΔ⟩

end MO96487Proof

theorem OMA.solution : type_of% @OMA.S_mo_96487.main := MO96487Proof.main_proof
