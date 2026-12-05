import OMAStatements.S_mo_89863
import Mathlib.Combinatorics.SimpleGraph.Star

open OMA.S_mo_89863 SimpleGraph

private lemma nodup_idxOf_getElem {α : Type*} [DecidableEq α] {L : List α} (hL : L.Nodup)
    (i : ℕ) (hi : i < L.length) : L.idxOf L[i] = i := by
  have hmem : L[i] ∈ L := List.getElem_mem hi
  have hlt : L.idxOf L[i] < L.length := List.idxOf_lt_length_of_mem hmem
  have hget : L[L.idxOf L[i]] = L[i] := List.getElem_idxOf hlt
  have hinj := List.nodup_iff_injective_getElem.1 hL
  exact Fin.val_eq_of_eq (@hinj ⟨L.idxOf L[i], hlt⟩ ⟨i, hi⟩ hget)

private lemma subpath_support_subset {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsAcyclic) {u v x y : V} {p : T.Walk u v} (hp : p.IsPath)
    (hx : x ∈ p.support) (hy : y ∈ p.support) (q : T.Path x y) :
    q.val.support ⊆ p.support := by
  have hy' : y ∈ (p.takeUntil x hx).support ∨ y ∈ (p.dropUntil x hx).support := by
    rw [← Walk.mem_support_append_iff, Walk.take_spec]
    exact hy
  rcases hy' with hyL | hyR
  · let r₀ := (p.takeUntil x hx).dropUntil y hyL
    have hr₀ : r₀.IsSubwalk p :=
      (Walk.isSubwalk_dropUntil _ _).trans (Walk.isSubwalk_takeUntil _ _)
    have hr₀p : r₀.IsPath :=
      Walk.IsPath.mk' ((hp.support_nodup).sublist (Walk.isSubwalk_iff_support_isInfix.mp hr₀).sublist)
    have hqeq : q = ⟨r₀.reverse, hr₀p.reverse⟩ :=
      (hT.subsingleton_path x y).elim q ⟨r₀.reverse, hr₀p.reverse⟩
    rw [hqeq]
    intro z hz
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact hr₀.support_subset hz
  · let r₀ := (p.dropUntil x hx).takeUntil y hyR
    have hr₀ : r₀.IsSubwalk p :=
      (Walk.isSubwalk_takeUntil _ _).trans (Walk.isSubwalk_dropUntil _ _)
    have hr₀p : r₀.IsPath :=
      Walk.IsPath.mk' ((hp.support_nodup).sublist (Walk.isSubwalk_iff_support_isInfix.mp hr₀).sublist)
    have hqeq : q = ⟨r₀, hr₀p⟩ := (hT.subsingleton_path x y).elim q ⟨r₀, hr₀p⟩
    rw [hqeq]
    exact hr₀.support_subset

private lemma exists_path_of_mem_support {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {u v x y : V} {p : T.Walk u v} (hp : p.IsPath)
    (hx : x ∈ p.support) (hy : y ∈ p.support) :
    ∃ q : T.Path x y, q.val.support ⊆ p.support := by
  have hy' : y ∈ (p.takeUntil x hx).support ∨ y ∈ (p.dropUntil x hx).support := by
    rw [← Walk.mem_support_append_iff, Walk.take_spec]
    exact hy
  rcases hy' with hyL | hyR
  · let r₀ := (p.takeUntil x hx).dropUntil y hyL
    have hr₀ : r₀.IsSubwalk p :=
      (Walk.isSubwalk_dropUntil _ _).trans (Walk.isSubwalk_takeUntil _ _)
    have hr₀p : r₀.IsPath :=
      Walk.IsPath.mk' ((hp.support_nodup).sublist (Walk.isSubwalk_iff_support_isInfix.mp hr₀).sublist)
    refine ⟨⟨r₀.reverse, hr₀p.reverse⟩, fun z hz => ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact hr₀.support_subset hz
  · let r₀ := (p.dropUntil x hx).takeUntil y hyR
    have hr₀ : r₀.IsSubwalk p :=
      (Walk.isSubwalk_takeUntil _ _).trans (Walk.isSubwalk_dropUntil _ _)
    have hr₀p : r₀.IsPath :=
      Walk.IsPath.mk' ((hp.support_nodup).sublist (Walk.isSubwalk_iff_support_isInfix.mp hr₀).sublist)
    exact ⟨⟨r₀, hr₀p⟩, hr₀.support_subset⟩

private lemma common_vertex_of_three_aux {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsAcyclic) {a b c : V}
    (q₁₂ : T.Walk a b) (hq₁₂ : q₁₂.IsPath)
    (q₁₃ : T.Walk a c) (hq₁₃ : q₁₃.IsPath)
    (q₂₃ : T.Walk b c) (hq₂₃ : q₂₃.IsPath) :
    ∃ x, x ∈ q₁₂.support ∧ x ∈ q₁₃.support ∧ x ∈ q₂₃.support := by
  induction q₁₂ with
  | nil =>
    exact ⟨_, Walk.start_mem_support _, Walk.start_mem_support _, Walk.start_mem_support _⟩
  | @cons u a' b hadj rest ih =>
    by_cases ha' : a' ∈ q₁₃.support
    · have hrest : rest.IsPath := hq₁₂.of_cons
      have hdrop : (q₁₃.dropUntil a' ha').IsPath := hq₁₃.dropUntil ha'
      obtain ⟨x, hx1, hx2, hx3⟩ := ih hrest (q₁₃.dropUntil a' ha') hdrop q₂₃ hq₂₃
      exact ⟨x, List.mem_cons_of_mem _ hx1, Walk.support_dropUntil_subset_support _ _ hx2, hx3⟩
    · refine ⟨u, Walk.start_mem_support _, Walk.start_mem_support _, ?_⟩
      have hdisj : ∀ z ∈ q₁₃.support, z ∉ rest.support := by
        intro z hz1 hz2
        have hp1 : (q₁₃.takeUntil z hz1).IsPath := hq₁₃.takeUntil hz1
        have hp2 : (Walk.cons hadj (rest.takeUntil z hz2)).IsPath := by
          refine (Walk.cons_isPath_iff hadj _).2 ⟨hq₁₂.of_cons.takeUntil hz2, ?_⟩
          intro hu
          exact (Walk.cons_isPath_iff hadj rest).1 hq₁₂ |>.2
            (Walk.support_takeUntil_subset_support _ _ hu)
        have heq := Subtype.mk.inj <|
          (hT.subsingleton_path u z).elim ⟨_, hp1⟩ ⟨_, hp2⟩
        have ha'_in : a' ∈ (Walk.cons hadj (rest.takeUntil z hz2)).support := by
          simp [Walk.start_mem_support]
        rw [← heq] at ha'_in
        exact ha' (Walk.support_takeUntil_subset_support _ _ ha'_in)
      have hcomb_isPath : (q₁₃.reverse.append (Walk.cons hadj rest)).IsPath := by
        rw [Walk.isPath_def, Walk.support_append_eq_support_dropLast_append]
        refine List.Nodup.append ?_ hq₁₂.support_nodup ?_
        · exact hq₁₃.reverse.support_nodup.sublist (List.dropLast_sublist _)
        · intro z hz1 hz2
          have hz1' : z ∈ q₁₃.support := by
            have := (List.dropLast_sublist _).subset hz1
            rwa [Walk.support_reverse, List.mem_reverse] at this
          rcases List.mem_cons.1 hz2 with rfl | hz2'
          · have hnodup : q₁₃.reverse.support.Nodup := hq₁₃.reverse.support_nodup
            have hlast : q₁₃.reverse.support.getLast (by simp) = z := by simp
            have hdrop_len : q₁₃.reverse.support.dropLast ++ [z] = q₁₃.reverse.support := by
              simpa [hlast] using List.dropLast_concat_getLast (by simp : q₁₃.reverse.support ≠ [])
            rw [← hdrop_len] at hnodup
            exact (List.nodup_append.1 hnodup).2.2 z hz1 z (List.mem_singleton.2 rfl) rfl
          · exact hdisj z hz1' hz2'
      have heq := Subtype.mk.inj <|
        (hT.subsingleton_path c b).elim ⟨q₂₃.reverse, hq₂₃.reverse⟩ ⟨_, hcomb_isPath⟩
      have hu_mem : u ∈ (q₁₃.reverse.append (Walk.cons hadj rest)).support := by
        simp [Walk.mem_support_append_iff]
      rw [← heq, Walk.support_reverse, List.mem_reverse] at hu_mem
      exact hu_mem

private lemma common_vertex_of_three {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsAcyclic) {u₁ v₁ u₂ v₂ u₃ v₃ : V}
    {p₁ : T.Walk u₁ v₁} (hp₁ : p₁.IsPath)
    {p₂ : T.Walk u₂ v₂} (hp₂ : p₂.IsPath)
    {p₃ : T.Walk u₃ v₃} (hp₃ : p₃.IsPath)
    {a b c : V}
    (ha₁ : a ∈ p₁.support) (ha₂ : a ∈ p₂.support)
    (hb₁ : b ∈ p₁.support) (hb₃ : b ∈ p₃.support)
    (hc₂ : c ∈ p₂.support) (hc₃ : c ∈ p₃.support) :
    ∃ x, x ∈ p₁.support ∧ x ∈ p₂.support ∧ x ∈ p₃.support := by
  obtain ⟨q₁₂, hq12⟩ := exists_path_of_mem_support hp₁ ha₁ hb₁
  obtain ⟨q₁₃, hq13⟩ := exists_path_of_mem_support hp₂ ha₂ hc₂
  obtain ⟨q₂₃, hq23⟩ := exists_path_of_mem_support hp₃ hb₃ hc₃
  obtain ⟨x, hx1, hx2, hx3⟩ :=
    common_vertex_of_three_aux hT q₁₂.val q₁₂.isPath q₁₃.val q₁₃.isPath q₂₃.val q₂₃.isPath
  exact ⟨x, hq12 hx1, hq13 hx2, hq23 hx3⟩

private lemma support_interval_mem {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsAcyclic) {u v u' v' : V}
    {p : T.Walk u v} (hp : p.IsPath) {q : T.Walk u' v'} (hq : q.IsPath)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hk : k < p.support.length)
    (hiq : p.support[i] ∈ q.support) (hkq : p.support[k] ∈ q.support) :
    p.support[j] ∈ q.support := by
  have hi : i < p.support.length := Nat.lt_of_le_of_lt (hij.trans hjk) hk
  have hmem_k : p.support[k] ∈ p.support := List.getElem_mem hk
  let p₁ := p.takeUntil p.support[k] hmem_k
  have hp₁ : p₁.IsPath := hp.takeUntil hmem_k
  have hp₁_supp : p₁.support = p.support.take (k + 1) := by
    dsimp only [p₁]
    rw [Walk.takeUntil_eq_take, Walk.support_copy, Walk.support_take]
    congr 1
    rw [nodup_idxOf_getElem hp.support_nodup k hk]
  have hp_len : p.support.length = p.length + 1 := Walk.length_support p
  have hmem_i : p.support[i] ∈ p₁.support := by
    rw [hp₁_supp, List.mem_iff_getElem]
    refine ⟨i, ?_, ?_⟩
    · rw [List.length_take]
      omega
    · simp [List.getElem_take]
  let p₂ := p₁.dropUntil p.support[i] hmem_i
  have hp₂ : p₂.IsPath := hp₁.dropUntil hmem_i
  have hj_p₂ : p.support[j] ∈ p₂.support := by
    have hlt_i : i < p₁.support.length := by
      rw [hp₁_supp, List.length_take]
      omega
    have hidx_i : p₁.support.idxOf p.support[i] = i := by
      have hget : p₁.support[i] = p.support[i] := by simp [hp₁_supp]
      rw [← hget]
      exact nodup_idxOf_getElem hp₁.support_nodup i hlt_i
    dsimp only [p₂]
    rw [Walk.dropUntil_eq_drop, Walk.support_copy, Walk.drop_support_eq_support_drop_min, hidx_i]
    rw [List.mem_iff_getElem]
    have hp1_len : p₁.length = k := by
      dsimp only [p₁]
      rw [Walk.length_takeUntil, nodup_idxOf_getElem hp.support_nodup k hk]
    have hmin : min i p₁.length = i := by omega
    rw [hmin]
    have hlen : j - i < (p₁.support.drop i).length := by
      rw [List.length_drop, hp₁_supp, List.length_take]
      omega
    refine ⟨j - i, hlen, ?_⟩
    rw [List.getElem_drop]
    simp [hp₁_supp, List.getElem_take, show i + (j - i) = j by omega]
  exact subpath_support_subset hT hq hiq hkq ⟨p₂, hp₂⟩ hj_p₂

private lemma common_vertex_of_four {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsAcyclic) {u : Fin 4 → V} {v : Fin 4 → V}
    (p : ∀ i : Fin 4, T.Path (u i) (v i))
    (hinter : ∀ i j : Fin 4, i ≠ j → ∃ x, x ∈ (p i).val.support ∧ x ∈ (p j).val.support) :
    ∃ x, ∀ i : Fin 4, x ∈ (p i).val.support := by
  let n : ℕ := (p (0 : Fin 4)).val.support.length
  let I : Fin 4 → Finset (Fin n) := fun i =>
    Finset.univ.filter (fun k : Fin n => (p (0 : Fin 4)).val.support[k.1] ∈ (p i).val.support)
  have hne : ∀ i : Fin 4, (I i).Nonempty := by
    intro i
    by_cases hi : i = 0
    · subst hi
      refine ⟨⟨0, by simp [n]⟩, ?_⟩
      simp [I]
    · obtain ⟨x, hx0, hxi⟩ := hinter 0 i (Ne.symm hi)
      obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.1 hx0
      exact ⟨⟨k, hk⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hkx ▸ hxi⟩⟩
  let l : Fin 4 → Fin n := fun i => (I i).min' (hne i)
  let r : Fin 4 → Fin n := fun i => (I i).max' (hne i)
  have hpair : ∀ i j : Fin 4, l i ≤ r j := by
    intro i j
    by_cases hi : i = 0
    · subst hi
      have hmem0 : (r j) ∈ I 0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, List.getElem_mem (r j).isLt⟩
      exact Finset.min'_le _ _ hmem0
    by_cases hj : j = 0
    · subst hj
      have hmem0 : (l i) ∈ I 0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, List.getElem_mem (l i).isLt⟩
      exact Finset.le_max' _ _ hmem0
    by_cases hij : i = j
    · subst hij
      exact Finset.min'_le _ _ (Finset.max'_mem (I i) (hne i))
    · obtain ⟨a, ha0, hai⟩ := hinter 0 i (Ne.symm hi)
      obtain ⟨b, hb0, hbj⟩ := hinter 0 j (Ne.symm hj)
      obtain ⟨c, hci, hcj⟩ := hinter i j hij
      obtain ⟨x, hx0, hxi, hxj⟩ := common_vertex_of_three hT
        (p (0 : Fin 4)).isPath (p i).isPath (p j).isPath ha0 hai hb0 hbj hci hcj
      obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.1 hx0
      have hki : (⟨k, hk⟩ : Fin n) ∈ I i := Finset.mem_filter.2 ⟨Finset.mem_univ _, hkx ▸ hxi⟩
      have hkj : (⟨k, hk⟩ : Fin n) ∈ I j := Finset.mem_filter.2 ⟨Finset.mem_univ _, hkx ▸ hxj⟩
      exact (Finset.min'_le _ _ hki).trans (Finset.le_max' _ _ hkj)
  let kstar : Fin n := max (max (l 1) (l 2)) (l 3)
  refine ⟨(p (0 : Fin 4)).val.support[kstar.1], fun i => ?_⟩
  fin_cases i
  · exact List.getElem_mem kstar.isLt
  · exact support_interval_mem hT (p (0 : Fin 4)).isPath (p 1).isPath
      ((le_max_left _ _).trans (le_max_left _ _))
      (max_le (max_le (hpair 1 1) (hpair 2 1)) (hpair 3 1))
      (r 1).isLt
      (Finset.mem_filter.1 (Finset.min'_mem (I 1) (hne 1))).2
      (Finset.mem_filter.1 (Finset.max'_mem (I 1) (hne 1))).2
  · exact support_interval_mem hT (p (0 : Fin 4)).isPath (p 2).isPath
      ((le_max_right _ _).trans (le_max_left _ _))
      (max_le (max_le (hpair 1 2) (hpair 2 2)) (hpair 3 2))
      (r 2).isLt
      (Finset.mem_filter.1 (Finset.min'_mem (I 2) (hne 2))).2
      (Finset.mem_filter.1 (Finset.max'_mem (I 2) (hne 2))).2
  · exact support_interval_mem hT (p (0 : Fin 4)).isPath (p 3).isPath
      (le_max_right _ _)
      (max_le (max_le (hpair 1 3) (hpair 2 3)) (hpair 3 3))
      (r 3).isLt
      (Finset.mem_filter.1 (Finset.min'_mem (I 3) (hne 3))).2
      (Finset.mem_filter.1 (Finset.max'_mem (I 3) (hne 3))).2

private lemma no_common_dart_opposite_from_start {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsAcyclic) {v x₁ x₂ : V}
    {r₁ : T.Walk v x₁} (hr₁ : r₁.IsPath)
    {r₂ : T.Walk v x₂} (hr₂ : r₂.IsPath)
    {d : T.Dart} (hd1 : d ∈ r₁.darts) (hd2 : d.symm ∈ r₂.darts) : False := by
  have h1_inf : [d.fst, d.snd] <:+: r₁.support := (Walk.mem_darts_iff_infix_support d.adj).1 hd1
  have h2_inf : [d.snd, d.fst] <:+: r₂.support := (Walk.mem_darts_iff_infix_support d.adj.symm).1 hd2
  have hf1 : d.fst ∈ r₁.support := h1_inf.subset (by simp)
  have hs1 : d.snd ∈ r₁.support := h1_inf.subset (by simp)
  have hf2 : d.fst ∈ r₂.support := h2_inf.subset (by simp)
  have hs2 : d.snd ∈ r₂.support := h2_inf.subset (by simp)
  have hlen1 : (r₁.takeUntil d.snd hs1).length = (r₁.takeUntil d.fst hf1).length + 1 := by
    rw [Walk.length_takeUntil, Walk.length_takeUntil]
    obtain ⟨s, t, hst⟩ := h1_inf
    have hlt1 : s.length < r₁.support.length := by rw [← hst]; simp
    have hlt2 : s.length + 1 < r₁.support.length := by rw [← hst]; simp
    have hidx1 : r₁.support.idxOf d.fst = s.length := by
      have : r₁.support[s.length]'hlt1 = d.fst := by simp [← hst]
      rw [← this]
      exact nodup_idxOf_getElem hr₁.support_nodup s.length hlt1
    have hidx2 : r₁.support.idxOf d.snd = s.length + 1 := by
      have : r₁.support[s.length + 1]'hlt2 = d.snd := by simp [← hst]
      rw [← this]
      exact nodup_idxOf_getElem hr₁.support_nodup (s.length + 1) hlt2
    omega
  have hlen2 : (r₂.takeUntil d.fst hf2).length = (r₂.takeUntil d.snd hs2).length + 1 := by
    rw [Walk.length_takeUntil, Walk.length_takeUntil]
    obtain ⟨s, t, hst⟩ := h2_inf
    have hlt1 : s.length < r₂.support.length := by rw [← hst]; simp
    have hlt2 : s.length + 1 < r₂.support.length := by rw [← hst]; simp
    have hidx1 : r₂.support.idxOf d.snd = s.length := by
      have : r₂.support[s.length]'hlt1 = d.snd := by simp [← hst]
      rw [← this]
      exact nodup_idxOf_getElem hr₂.support_nodup s.length hlt1
    have hidx2 : r₂.support.idxOf d.fst = s.length + 1 := by
      have : r₂.support[s.length + 1]'hlt2 = d.fst := by simp [← hst]
      rw [← this]
      exact nodup_idxOf_getElem hr₂.support_nodup (s.length + 1) hlt2
    omega
  have heq_f : r₁.takeUntil d.fst hf1 = r₂.takeUntil d.fst hf2 :=
    Subtype.mk.inj <| (hT.subsingleton_path v d.fst).elim
      ⟨_, hr₁.takeUntil hf1⟩ ⟨_, hr₂.takeUntil hf2⟩
  have heq_s : r₁.takeUntil d.snd hs1 = r₂.takeUntil d.snd hs2 :=
    Subtype.mk.inj <| (hT.subsingleton_path v d.snd).elim
      ⟨_, hr₁.takeUntil hs1⟩ ⟨_, hr₂.takeUntil hs2⟩
  rw [heq_f] at hlen1
  rw [heq_s] at hlen1
  omega

private noncomputable def firstNbr {V : Type*} {T : SimpleGraph V} {v x : V}
    (r : T.Walk v x) : Option V := by
  classical
  exact if ¬ r.Nil then some r.snd else none

private lemma same_dart_same_firstNbr {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsAcyclic) {v x₁ x₂ : V}
    {r₁ : T.Walk v x₁} (hr₁ : r₁.IsPath)
    {r₂ : T.Walk v x₂} (hr₂ : r₂.IsPath)
    {e : T.Dart} (he1 : e ∈ r₁.darts) (he2 : e ∈ r₂.darts) :
    ∃ z, firstNbr r₁ = some z ∧ firstNbr r₂ = some z := by
  have hne1 : ¬ r₁.Nil := by cases r₁ <;> simp_all
  have hne2 : ¬ r₂.Nil := by cases r₂ <;> simp_all
  have hs1 : e.snd ∈ r₁.support := (Walk.mem_darts_iff_infix_support e.adj).1 he1 |>.subset (by simp)
  have hs2 : e.snd ∈ r₂.support := (Walk.mem_darts_iff_infix_support e.adj).1 he2 |>.subset (by simp)
  have hne_v : e.snd ≠ v := by
    intro h
    obtain ⟨s, t, hst⟩ := (Walk.mem_darts_iff_infix_support e.adj).1 he1
    have hnodup := hr₁.support_nodup
    have hlt0 : 0 < r₁.support.length := by simp
    have hlt1 : s.length + 1 < r₁.support.length := by rw [← hst]; simp
    have hv0 : r₁.support[0]'hlt0 = v := Walk.support_getElem_zero r₁
    have hidx : r₁.support[s.length + 1]'hlt1 = e.snd := by simp [← hst]
    have hinj := List.nodup_iff_injective_getElem.1 hnodup
    have heq_idx := @hinj ⟨0, hlt0⟩ ⟨s.length + 1, hlt1⟩ (by simpa [hv0, hidx] using h.symm)
    simp at heq_idx
  have heq : r₁.takeUntil e.snd hs1 = r₂.takeUntil e.snd hs2 :=
    Subtype.mk.inj <| (hT.subsingleton_path v e.snd).elim
      ⟨_, hr₁.takeUntil hs1⟩ ⟨_, hr₂.takeUntil hs2⟩
  have hsnd1 : (r₁.takeUntil e.snd hs1).snd = r₁.snd := Walk.snd_takeUntil hne_v r₁ hs1
  have hsnd2 : (r₂.takeUntil e.snd hs2).snd = r₂.snd := Walk.snd_takeUntil hne_v r₂ hs2
  refine ⟨r₁.snd, ?_, ?_⟩
  · simp [firstNbr, hne1]
  · simp [firstNbr, hne2, ← hsnd1, ← hsnd2, heq]

private lemma inNbr_ne_outNbr {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {u v w : V} {p : T.Walk u w} (hp : p.IsPath) (hv : v ∈ p.support) {z : V}
    (hin : firstNbr (p.takeUntil v hv).reverse = some z)
    (hout : firstNbr (p.dropUntil v hv) = some z) : False := by
  classical
  simp only [firstNbr] at hin hout
  split_ifs at hin with h1
  split_ifs at hout with h2
  simp only [Option.some.injEq] at hin hout
  have hsp : p.support = (p.takeUntil v hv).support.dropLast ++ (p.dropUntil v hv).support := by
    have := congrArg Walk.support (p.take_spec hv)
    rw [Walk.support_append_eq_support_dropLast_append] at this
    exact this.symm
  have hnodup := hp.support_nodup
  rw [hsp] at hnodup
  have hz_in : z ∈ (p.takeUntil v hv).support.dropLast := by
    have hz1 : z ∈ (p.takeUntil v hv).reverse.support.tail := by
      rw [← hin]
      exact Walk.snd_mem_tail_support h1
    have hrev_tail : (p.takeUntil v hv).reverse.support.tail =
        (p.takeUntil v hv).support.dropLast.reverse := by
      rw [Walk.support_reverse, List.tail_reverse]
    rw [hrev_tail, List.mem_reverse] at hz1
    exact hz1
  have hz_out : z ∈ (p.dropUntil v hv).support := by
    rw [← hout]
    exact List.mem_of_mem_tail (Walk.snd_mem_tail_support h2)
  exact (List.nodup_append.1 hnodup).2.2 z hz_in z hz_out rfl

private lemma conflict_at_vertex {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsAcyclic) {v u₁ w₁ u₂ w₂ : V}
    {p : T.Walk u₁ w₁} (hp : p.IsPath) (hvp : v ∈ p.support)
    {q : T.Walk u₂ w₂} (hq : q.IsPath) (hvq : v ∈ q.support)
    {d : T.Dart} (hd1 : d ∈ p.darts) (hd2 : d.symm ∈ q.darts) :
    (∃ z, firstNbr (p.takeUntil v hvp).reverse = some z ∧
          firstNbr (q.dropUntil v hvq) = some z) ∨
    (∃ z, firstNbr (p.dropUntil v hvp) = some z ∧
          firstNbr (q.takeUntil v hvq).reverse = some z) := by
  have hp_darts : d ∈ (p.takeUntil v hvp).darts ∨ d ∈ (p.dropUntil v hvp).darts := by
    have := congrArg Walk.darts (p.take_spec hvp)
    rw [Walk.darts_append] at this
    rw [← this, List.mem_append] at hd1
    exact hd1
  have hq_darts : d.symm ∈ (q.takeUntil v hvq).darts ∨ d.symm ∈ (q.dropUntil v hvq).darts := by
    have := congrArg Walk.darts (q.take_spec hvq)
    rw [Walk.darts_append] at this
    rw [← this, List.mem_append] at hd2
    exact hd2
  rcases hp_darts with hpL | hpR <;> rcases hq_darts with hqL | hqR
  · exfalso
    have h1 : d.symm ∈ (p.takeUntil v hvp).reverse.darts := by
      rw [Walk.darts_reverse, List.mem_reverse, List.mem_map]
      exact ⟨d, hpL, rfl⟩
    have h2 : d ∈ (q.takeUntil v hvq).reverse.darts := by
      rw [Walk.darts_reverse, List.mem_reverse, List.mem_map]
      exact ⟨d.symm, hqL, Dart.symm_symm d⟩
    exact no_common_dart_opposite_from_start hT
      (hp.takeUntil hvp).reverse (hq.takeUntil hvq).reverse h1 (by simpa using h2)
  · left
    have h1 : d.symm ∈ (p.takeUntil v hvp).reverse.darts := by
      rw [Walk.darts_reverse, List.mem_reverse, List.mem_map]
      exact ⟨d, hpL, rfl⟩
    exact same_dart_same_firstNbr hT (hp.takeUntil hvp).reverse (hq.dropUntil hvq) h1 hqR
  · right
    have h2 : d ∈ (q.takeUntil v hvq).reverse.darts := by
      rw [Walk.darts_reverse, List.mem_reverse, List.mem_map]
      exact ⟨d.symm, hqL, Dart.symm_symm d⟩
    exact same_dart_same_firstNbr hT (hp.dropUntil hvp) (hq.takeUntil hvq).reverse hpR h2
  · exfalso
    exact no_common_dart_opposite_from_start hT (hp.dropUntil hvp) (hq.dropUntil hvq) hpR hqR

private theorem conflictGraph_cliqueFree_four (V : Type) (T : SimpleGraph V) (hT : T.IsTree)
    (P : Set (DirPath T)) : (conflictGraph T P).CliqueFree 4 := by
  classical
  intro t ht
  have ht4 : t.card = 4 := ht.card_eq
  let e : t ≃ Fin 4 := t.equivFinOfCardEq ht4
  let f : Fin 4 → DirPath T := fun i => (e.symm i).1.1
  let p : ∀ i : Fin 4, T.Path (f i).1 (f i).2.1 := fun i => (f i).2.2
  have hadj : ∀ i j : Fin 4, i ≠ j → ∃ d ∈ (p i).val.darts, d.symm ∈ (p j).val.darts := by
    intro i j hij
    have hne : e.symm i ≠ e.symm j := e.symm.injective.ne hij
    have hne' : (e.symm i).1 ≠ (e.symm j).1 := Subtype.coe_injective.ne hne
    exact (ht.isClique (e.symm i).2 (e.symm j).2 hne').2
  have hinter : ∀ i j : Fin 4, i ≠ j → ∃ x, x ∈ (p i).val.support ∧ x ∈ (p j).val.support := by
    intro i j hij
    obtain ⟨d, hd1, hd2⟩ := hadj i j hij
    exact ⟨d.fst, (Walk.mem_darts_iff_infix_support d.adj).1 hd1 |>.subset (by simp),
      (Walk.mem_darts_iff_infix_support d.adj.symm).1 hd2 |>.subset (by simp)⟩
  obtain ⟨v, hv⟩ := common_vertex_of_four hT.isAcyclic p hinter
  let inN : Fin 4 → Option V := fun i => firstNbr ((p i).val.takeUntil v (hv i)).reverse
  let outN : Fin 4 → Option V := fun i => firstNbr ((p i).val.dropUntil v (hv i))
  have hconf : ∀ i j : Fin 4, i ≠ j →
      (∃ z, inN i = some z ∧ outN j = some z) ∨
      (∃ z, outN i = some z ∧ inN j = some z) := by
    intro i j hij
    obtain ⟨d, hd1, hd2⟩ := hadj i j hij
    exact conflict_at_vertex hT.isAcyclic (p i).isPath (hv i) (p j).isPath (hv j) hd1 hd2
  have hne_io : ∀ i : Fin 4, ∀ z, inN i = some z → outN i = some z → False :=
    fun i z hin hout => inNbr_ne_outNbr (p i).isPath (hv i) hin hout
  have h_same_out : ∀ {j k : Fin 4} {z : V}, j ≠ k → outN j = some z → outN k = some z → False := by
    intro j k z hjk hj hk
    rcases hconf j k hjk with ⟨w, h1, h2⟩ | ⟨w, h1, h2⟩
    · obtain rfl : w = z := Option.some.inj (h2.symm.trans hk)
      exact hne_io j w h1 hj
    · obtain rfl : w = z := Option.some.inj (h1.symm.trans hj)
      exact hne_io k w h2 hk
  have h_same_in : ∀ {j k : Fin 4} {z : V}, j ≠ k → inN j = some z → inN k = some z → False := by
    intro j k z hjk hj hk
    rcases hconf j k hjk with ⟨w, h1, h2⟩ | ⟨w, h1, h2⟩
    · obtain rfl : w = z := Option.some.inj (h1.symm.trans hj)
      exact hne_io k w hk h2
    · obtain rfl : w = z := Option.some.inj (h2.symm.trans hk)
      exact hne_io j w hj h1
  rcases hconf 0 1 (by decide) with ⟨z1, h01_a, h01_b⟩ | ⟨z1, h01_a, h01_b⟩ <;>
  rcases hconf 0 2 (by decide) with ⟨z2, h02_a, h02_b⟩ | ⟨z2, h02_a, h02_b⟩ <;>
  rcases hconf 0 3 (by decide) with ⟨z3, h03_a, h03_b⟩ | ⟨z3, h03_a, h03_b⟩
  · exact h_same_out (by decide : (1 : Fin 4) ≠ 2) h01_b
      (by rw [h01_a] at h02_a; obtain rfl := Option.some.inj h02_a; exact h02_b)
  · exact h_same_out (by decide : (1 : Fin 4) ≠ 2) h01_b
      (by rw [h01_a] at h02_a; obtain rfl := Option.some.inj h02_a; exact h02_b)
  · exact h_same_out (by decide : (1 : Fin 4) ≠ 3) h01_b
      (by rw [h01_a] at h03_a; obtain rfl := Option.some.inj h03_a; exact h03_b)
  · exact h_same_in (by decide : (2 : Fin 4) ≠ 3) h02_b
      (by rw [h02_a] at h03_a; obtain rfl := Option.some.inj h03_a; exact h03_b)
  · exact h_same_out (by decide : (2 : Fin 4) ≠ 3) h02_b
      (by rw [h02_a] at h03_a; obtain rfl := Option.some.inj h03_a; exact h03_b)
  · exact h_same_in (by decide : (1 : Fin 4) ≠ 3) h01_b
      (by rw [h01_a] at h03_a; obtain rfl := Option.some.inj h03_a; exact h03_b)
  · exact h_same_in (by decide : (1 : Fin 4) ≠ 2) h01_b
      (by rw [h01_a] at h02_a; obtain rfl := Option.some.inj h02_a; exact h02_b)
  · exact h_same_in (by decide : (1 : Fin 4) ≠ 2) h01_b
      (by rw [h01_a] at h02_a; obtain rfl := Option.some.inj h02_a; exact h02_b)

private def starTwoPath {N : ℕ} (a b : Fin (N + 1)) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (starGraph (0 : Fin (N + 1))).Path a b :=
  ⟨Walk.cons (starGraph_center_adj' ha.symm) (Walk.cons (starGraph_center_adj hb.symm) Walk.nil),
    Walk.IsPath.mk' (by simp [ha, hb.symm, hab])⟩

private theorem conflictGraph_unbounded_chromatic (k : ℕ) :
    ∃ (V : Type) (T : SimpleGraph V), Finite V ∧ T.IsTree ∧
      ∃ (P : Set (DirPath T)), P.Finite ∧ ¬ (conflictGraph T P).Colorable k := by
  let M := 2 ^ k + 1
  let V := Fin (M + 1)
  let T : SimpleGraph V := starGraph 0
  let mkP : ∀ (i j : Fin M), i < j → DirPath T := fun i j hij =>
    ⟨⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩,
      starTwoPath ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩
        (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp))
        (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.add_lt_add_right hij 1)))⟩
  let P : Set (DirPath T) :=
    { x | ∃ (i j : Fin M) (hij : i < j), x = mkP i j hij }
  have hP_fin : P.Finite := by
    have : Finite (DirPath T) := by
      have : ∀ u v : V, Finite (T.Path u v) := fun u v => by
        have := (isTree_starGraph (0 : V)).isAcyclic.subsingleton_path u v
        exact Finite.of_subsingleton
      infer_instance
    exact Set.toFinite P
  refine ⟨V, T, inferInstance, isTree_starGraph 0, P, hP_fin, ?_⟩
  rintro ⟨C⟩
  let elem : ∀ (i j : Fin M), i < j → P := fun i j hij => ⟨mkP i j hij, i, j, hij, rfl⟩
  have hadj : ∀ {a b c : Fin M} (hab : a < b) (hbc : b < c),
      (conflictGraph T P).Adj (elem a b hab) (elem b c hbc) := by
    intro a b c hab hbc
    refine ⟨?_, ?_⟩
    · intro h
      have h1 := congrArg (fun x => x.1.1.1) h
      simp [elem, mkP] at h1
      omega
    · let d : T.Dart := ⟨(0, ⟨b.1 + 1, by omega⟩), starGraph_center_adj (Fin.ne_of_val_ne (by simp))⟩
      refine ⟨d, ?_, ?_⟩
      · simp [elem, mkP, starTwoPath, d]
      · simp [elem, mkP, starTwoPath, d]
  let S : Fin M → Finset (Fin k) := fun j =>
    (Finset.univ.filter (fun i : Fin M => i < j)).attach.image
      (fun (i : { x : Fin M // x ∈ Finset.univ.filter (fun i : Fin M => i < j) }) =>
        C (elem i.1 j (Finset.mem_filter.1 i.2).2))
  have hS_inj : Function.Injective S := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem_b : C (elem a b hlt) ∈ S b :=
        Finset.mem_image.2
          ⟨⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩⟩, Finset.mem_attach _ _, rfl⟩
      rw [← hab] at hmem_b
      obtain ⟨⟨m, hm⟩, _, hcm⟩ := Finset.mem_image.1 hmem_b
      exact C.valid (hadj (Finset.mem_filter.1 hm).2 hlt) hcm
    · have hmem_a : C (elem b a hgt) ∈ S a :=
        Finset.mem_image.2
          ⟨⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩⟩, Finset.mem_attach _ _, rfl⟩
      rw [hab] at hmem_a
      obtain ⟨⟨m, hm⟩, _, hcm⟩ := Finset.mem_image.1 hmem_a
      exact C.valid (hadj (Finset.mem_filter.1 hm).2 hgt) hcm
  have hcard := Fintype.card_le_of_injective S hS_inj
  simp [M] at hcard

theorem OMA.solution : type_of% @OMA.S_mo_89863.main :=
  ⟨conflictGraph_cliqueFree_four, conflictGraph_unbounded_chromatic⟩
