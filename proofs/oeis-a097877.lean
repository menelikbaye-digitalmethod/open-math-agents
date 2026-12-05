import OMAStatements.S_oeis_a097877

namespace A097877Proof

open OMA.S_oeis_a097877 DyckStep DyckWord

private def ofStep : DyckStep → Bool
  | .U => true
  | .D => false

private def toStep : Bool → DyckStep
  | true => .U
  | false => .D

private lemma ofStep_injective : Function.Injective ofStep := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

private lemma ofStep_toStep (b : Bool) : ofStep (toStep b) = b := by
  cases b <;> rfl

private lemma count_true_eq_count_U (l : List DyckStep) :
    (l.map ofStep).count true = l.count .U := by
  change (l.map ofStep).count (ofStep .U) = l.count .U
  exact List.count_map_of_injective l ofStep ofStep_injective .U

private lemma count_false_eq_count_D (l : List DyckStep) :
    (l.map ofStep).count false = l.count .D := by
  change (l.map ofStep).count (ofStep .D) = l.count .D
  exact List.count_map_of_injective l ofStep ofStep_injective .D

private lemma count_U_eq_count_true (l : List Bool) :
    (l.map toStep).count .U = l.count true := by
  simpa [List.map_map, Function.comp_def, ofStep_toStep] using
    (count_true_eq_count_U (l.map toStep)).symm

private lemma count_D_eq_count_false (l : List Bool) :
    (l.map toStep).count .D = l.count false := by
  simpa [List.map_map, Function.comp_def, ofStep_toStep] using
    (count_false_eq_count_D (l.map toStep)).symm

private def toBool (p : DyckWord) : List Bool := p.toList.map ofStep

private lemma isDyck_toBool (p : DyckWord) : IsDyck (toBool p) := by
  refine ⟨?_, fun i _ => ?_⟩
  · simp [toBool, count_true_eq_count_U, count_false_eq_count_D, p.count_U_eq_count_D]
  · simp only [toBool, ← List.map_take, count_true_eq_count_U, count_false_eq_count_D]
    exact p.count_D_le_count_U i

private def ofBool (l : List Bool) (hl : IsDyck l) : DyckWord where
  toList := l.map toStep
  count_U_eq_count_D := by
    rw [count_U_eq_count_true, count_D_eq_count_false]
    exact hl.1
  count_D_le_count_U i := by
    rw [← List.map_take, count_U_eq_count_true, count_D_eq_count_false]
    by_cases hi : i ≤ l.length
    · exact hl.2 i hi
    · rw [List.take_of_length_le (by omega)]
      exact hl.1.ge

private lemma toBool_ofBool (l : List Bool) (hl : IsDyck l) : toBool (ofBool l hl) = l := by
  simp [toBool, ofBool, List.map_map, Function.comp_def, ofStep_toStep]

@[simp]
private lemma toBool_zero : toBool 0 = [] := rfl

@[simp]
private lemma toBool_add (p q : DyckWord) : toBool (p + q) = toBool p ++ toBool q := by
  change List.map ofStep (p.toList ++ q.toList) =
    List.map ofStep p.toList ++ List.map ofStep q.toList
  exact List.map_append

@[simp]
private lemma toBool_nest (p : DyckWord) : toBool p.nest = [true] ++ toBool p ++ [false] := by
  simp [toBool, DyckWord.nest, ofStep]

private def swapStep : DyckStep → DyckStep
  | .U => .D
  | .D => .U

@[simp]
private lemma swapStep_swapStep (s : DyckStep) : swapStep (swapStep s) = s := by
  cases s <;> rfl

private lemma swapStep_injective : Function.Injective swapStep := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

private lemma count_swapStep_U (l : List DyckStep) :
    (l.map swapStep).count .U = l.count .D := by
  change (l.map swapStep).count (swapStep .D) = l.count .D
  exact List.count_map_of_injective l swapStep swapStep_injective .D

private lemma count_swapStep_D (l : List DyckStep) :
    (l.map swapStep).count .D = l.count .U := by
  change (l.map swapStep).count (swapStep .U) = l.count .U
  exact List.count_map_of_injective l swapStep swapStep_injective .U

private def revFlip (p : DyckWord) : DyckWord where
  toList := p.toList.reverse.map swapStep
  count_U_eq_count_D := by
    rw [count_swapStep_U, count_swapStep_D, List.count_reverse, List.count_reverse]
    exact p.count_U_eq_count_D.symm
  count_D_le_count_U i := by
    rw [← List.map_take, count_swapStep_U, count_swapStep_D]
    have htake : p.toList.reverse.take i = (p.toList.drop (p.toList.length - i)).reverse := by
      rw [List.take_reverse]
    rw [htake, List.count_reverse, List.count_reverse]
    have hsplit := List.take_append_drop (p.toList.length - i) p.toList
    have hU := congrArg (List.count .U) hsplit
    have hD := congrArg (List.count .D) hsplit
    simp only [List.count_append] at hU hD
    have hbal := p.count_U_eq_count_D
    have hpref := p.count_D_le_count_U (p.toList.length - i)
    omega

@[simp]
private lemma revFlip_revFlip (p : DyckWord) : revFlip (revFlip p) = p := by
  ext1
  simp [revFlip, List.map_reverse, List.map_map, Function.comp_def]

@[simp]
private lemma revFlip_add (p q : DyckWord) : revFlip (p + q) = revFlip q + revFlip p := by
  ext1
  change (p.toList ++ q.toList).reverse.map swapStep =
    (q.toList.reverse.map swapStep) ++ (p.toList.reverse.map swapStep)
  simp [List.reverse_append, List.map_append]

@[simp]
private lemma revFlip_nest (p : DyckWord) : revFlip p.nest = (revFlip p).nest := by
  ext1
  change ([U] ++ p.toList ++ [D]).reverse.map swapStep =
    [U] ++ (p.toList.reverse.map swapStep) ++ [D]
  simp [swapStep, List.reverse_append, List.map_append]

private lemma isDyck_nil : IsDyck [] := ⟨rfl, fun _ _ => by simp⟩

private lemma isDyck_take_le {w : List Bool} (hw : IsDyck w) (j : ℕ) :
    (w.take j).count false ≤ (w.take j).count true := by
  by_cases hj : j ≤ w.length
  · exact hw.2 j hj
  · rw [List.take_of_length_le (by omega)]
    exact hw.1.ge

private lemma isDyck_append {u v : List Bool} (hu : IsDyck u) (hv : IsDyck v) :
    IsDyck (u ++ v) := by
  refine ⟨by simp [List.count_append, hu.1, hv.1], fun j _ => ?_⟩
  rw [List.take_append]
  simp only [List.count_append]
  by_cases hj : j ≤ u.length
  · rw [Nat.sub_eq_zero_of_le hj, List.take_zero]
    simpa using hu.2 j hj
  · rw [List.take_of_length_le (by omega)]
    exact Nat.add_le_add hu.1.ge (isDyck_take_le hv (j - u.length))

private lemma isDyck_drop_of_append {u v : List Bool} (hu : IsDyck u) (huv : IsDyck (u ++ v)) :
    IsDyck v := by
  refine ⟨?_, fun j hj => ?_⟩
  · have := huv.1
    simp only [List.count_append, hu.1] at this
    omega
  · have h := huv.2 (u.length + j) (by simp; omega)
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left] at h
    simp only [List.count_append, hu.1] at h
    omega

private lemma isDyck_take_of_append {u v : List Bool} (hv : IsDyck v) (huv : IsDyck (u ++ v)) :
    IsDyck u := by
  refine ⟨?_, fun j hj => ?_⟩
  · have := huv.1
    simp only [List.count_append, hv.1] at this
    omega
  · have h := huv.2 j (by simp; omega)
    rw [List.take_append, Nat.sub_eq_zero_of_le hj, List.take_zero] at h
    simpa using h

private lemma isDyck_nest {u : List Bool} (hu : IsDyck u) :
    IsDyck ([true] ++ u ++ [false]) := by
  rw [← toBool_ofBool u hu, ← toBool_nest]
  exact isDyck_toBool _

private lemma isDyck_even_length {w : List Bool} (hw : IsDyck w) :
    w.length = 2 * w.count true := by
  have hlen : ∀ l : List Bool, l.length = l.count true + l.count false := by
    intro l
    induction l with
    | nil => rfl
    | cons b t ih =>
      cases b
      · rw [List.length_cons, List.count_cons_of_ne (by decide), List.count_cons_self, ih]
        omega
      · rw [List.length_cons, List.count_cons_self, List.count_cons_of_ne (by decide), ih]
        omega
  have := hlen w
  have := hw.1
  omega

private lemma isDyck_head_true {w : List Bool} (hw : IsDyck w) (hne : w ≠ []) :
    ∃ t, w = true :: t := by
  rcases w with _ | ⟨b, t⟩
  · exact absurd rfl hne
  · cases b
    · have h1 := hw.2 1 (by simp)
      simp at h1
    · exact ⟨t, rfl⟩

private lemma isDyck_getLast_false {w : List Bool} (hw : IsDyck w) (hne : w ≠ []) :
    ∃ t, w = t ++ [false] := by
  rcases List.eq_nil_or_concat w with rfl | ⟨t, b, rfl⟩
  · exact absurd rfl hne
  · rw [List.concat_eq_append] at hw ⊢
    cases b
    · exact ⟨t, rfl⟩
    · have h1 := hw.2 t.length (by simp)
      rw [List.take_append, List.take_of_length_le le_rfl, Nat.sub_self, List.take_zero,
        List.append_nil] at h1
      have hbal := hw.1
      simp at hbal
      omega

private lemma isPrimitive_toBool_nest {q : DyckWord} : IsPrimitive (toBool q.nest) := by
  refine ⟨by simp, isDyck_toBool _, fun j hj0 hjlen hdyck => ?_⟩
  rw [toBool_nest] at hjlen hdyck
  have h1 : (([true] ++ toBool q ++ [false]).take j) = [true] ++ (toBool q).take (j - 1) := by
    have hj_ge1 : [true].length ≤ j := by simp; omega
    have hqlen : j - 1 ≤ (toBool q).length := by
      simp only [List.length_append, List.length_singleton] at hjlen
      omega
    rw [List.append_assoc, List.take_append, List.take_of_length_le hj_ge1,
      List.length_singleton, List.take_append_of_le_length hqlen]
  rw [h1] at hdyck
  have hcnt := hdyck.1
  have hpref := isDyck_take_le (isDyck_toBool q) (j - 1)
  simp at hcnt
  omega

private lemma isPrimitive_iff_nest {l : List Bool} :
    IsPrimitive l ↔ ∃ q : DyckWord, l = toBool q.nest := by
  constructor
  · rintro ⟨hne, hdyck, hmin⟩
    obtain ⟨t1, rfl⟩ := isDyck_head_true hdyck hne
    have hne' : true :: t1 ≠ [] := by simp
    obtain ⟨u_full, hlast⟩ := isDyck_getLast_false hdyck hne'
    rcases u_full with _ | ⟨b, u⟩
    · simp at hlast
    · simp only [List.cons_append, List.cons.injEq] at hlast
      rcases hlast with ⟨rfl, rfl⟩
      have hform : true :: (u ++ [false]) = [true] ++ u ++ [false] := rfl
      rw [hform] at hdyck hmin
      have hu : IsDyck u := by
        have hbal : u.count true = u.count false := by
          have := hdyck.1
          simp [List.count_append] at this
          omega
        refine ⟨hbal, fun k hk => ?_⟩
        by_cases hkeq : k = u.length
        · subst hkeq; rw [List.take_length]; exact hbal.ge
        · have hkle : k + 1 < ([true] ++ u ++ [false]).length := by simp; omega
          have hnot := hmin (k + 1) (by omega) hkle
          have hpref : ([true] ++ u ++ [false]).take (k + 1) = [true] ++ u.take k := by
            have hk1 : [true].length ≤ k + 1 := by simp
            rw [List.append_assoc, List.take_append, List.take_of_length_le hk1,
              List.length_singleton, Nat.add_sub_cancel, List.take_append_of_le_length hk]
          have hle := hdyck.2 (k + 1) (by omega)
          rw [hpref] at hle hnot
          by_contra hlt'
          have hbal_k : ([true] ++ u.take k).count true = ([true] ++ u.take k).count false := by
            simp at hle ⊢
            omega
          apply hnot
          refine ⟨hbal_k, fun m hm => ?_⟩
          have hm_le : m ≤ ([true] ++ u ++ [false]).length := by
            simp only [List.length_append, List.length_singleton, List.length_take] at hm ⊢
            omega
          have hle_m := hdyck.2 m hm_le
          have hm_min : min m (k + 1) = m := Nat.min_eq_left (by
            simp only [List.length_append, List.length_singleton, List.length_take] at hm
            omega)
          have hpref_m : ([true] ++ u.take k).take m = ([true] ++ u ++ [false]).take m := by
            rw [← hpref, List.take_take, hm_min]
          rw [hpref_m]
          exact hle_m
      exact ⟨ofBool u hu, by rw [toBool_nest, toBool_ofBool]; rfl⟩
  · rintro ⟨q, rfl⟩
    exact isPrimitive_toBool_nest

private lemma split_last_primitive {M : List Bool} (hM : IsDyck M) (hne : M ≠ []) :
    ∃ M1 e : List Bool, IsDyck M1 ∧ IsPrimitive e ∧ M = M1 ++ e := by
  let p := ofBool M hM
  have hp0 : revFlip p ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : DyckWord => (revFlip x).toList) h0
    simp only [revFlip_revFlip] at h1
    change p.toList = [] at h1
    have h2 : toBool p = [] := by simp [toBool, h1]
    rw [toBool_ofBool M hM] at h2
    exact hne h2
  have hdec := DyckWord.nest_insidePart_add_outsidePart hp0
  have hrev := congrArg revFlip hdec
  rw [revFlip_add, revFlip_nest, revFlip_revFlip] at hrev
  refine ⟨toBool (revFlip (revFlip p).outsidePart),
    toBool (revFlip (revFlip p).insidePart).nest,
    isDyck_toBool _, isPrimitive_toBool_nest, ?_⟩
  rw [← toBool_add, hrev, toBool_ofBool]

private lemma last_primitive_unique {M1 M2 e1 e2 : List Bool}
    (h1 : IsDyck M1) (h2 : IsDyck M2) (he1 : IsPrimitive e1) (he2 : IsPrimitive e2)
    (heq : M1 ++ e1 = M2 ++ e2) : M1 = M2 ∧ e1 = e2 := by
  have hlen : M1.length + e1.length = M2.length + e2.length := by
    simpa [List.length_append] using congrArg List.length heq
  have he1_pos : 0 < e1.length := List.length_pos_of_ne_nil he1.1
  have he2_pos : 0 < e2.length := List.length_pos_of_ne_nil he2.1
  rcases lt_trichotomy e1.length e2.length with hlt | heql | hgt
  · exfalso
    have hm21 : M2.length < M1.length := by omega
    have htake := congrArg (List.take M1.length) heq
    rw [List.take_append, List.take_of_length_le le_rfl, Nat.sub_self, List.take_zero,
      List.append_nil, List.take_append, List.take_of_length_le hm21.le] at htake
    have hd : IsDyck (e2.take (M1.length - M2.length)) :=
      isDyck_drop_of_append h2 (htake ▸ h1)
    have hpos : 0 < M1.length - M2.length := Nat.sub_pos_of_lt hm21
    have hlt2 : M1.length - M2.length < e2.length := by
      rw [Nat.sub_lt_iff_lt_add hm21.le]; omega
    exact he2.2.2 (M1.length - M2.length) hpos hlt2 hd
  · have hmlen : M1.length = M2.length := by omega
    exact List.append_inj heq hmlen
  · exfalso
    have hm12 : M1.length < M2.length := by omega
    have htake := congrArg (List.take M2.length) heq.symm
    rw [List.take_append, List.take_of_length_le le_rfl, Nat.sub_self, List.take_zero,
      List.append_nil, List.take_append, List.take_of_length_le hm12.le] at htake
    have hd : IsDyck (e1.take (M2.length - M1.length)) :=
      isDyck_drop_of_append h1 (htake ▸ h2)
    have hpos : 0 < M2.length - M1.length := Nat.sub_pos_of_lt hm12
    have hlt1 : M2.length - M1.length < e1.length := by
      rw [Nat.sub_lt_iff_lt_add hm12.le]; omega
    exact he1.2.2 (M2.length - M1.length) hpos hlt1 hd

open Classical in
private noncomputable def Z (w : List Bool) : Finset ℕ :=
  (Finset.range (w.length + 1)).filter (fun k => IsDyck (w.take k))

private lemma zero_mem_Z (w : List Bool) : 0 ∈ Z w := by
  simp [Z, isDyck_nil]

private lemma length_mem_Z {w : List Bool} (hw : IsDyck w) : w.length ∈ Z w := by
  simp [Z, hw]

private lemma rotation_spec_props {a e b p q : List Bool}
    (ha : IsDyck (a ++ [false])) (he : IsPrimitive e) (hb : IsDyck b)
    (hp : p = a ++ [false] ++ e ++ b) (hq : q = a ++ e ++ [false] ++ b) :
    IsDyck p ∧ IsDyck q ∧
      a.length + 1 ∈ Z p ∧ a.length + 1 ∉ Z q ∧ Z q = (Z p).erase (a.length + 1) ∧
      a.length + e.length + 1 ∈ Z q ∧
      (∀ t, a.length + 1 ≤ t → t < a.length + e.length + 1 → t ∉ Z q) := by
  subst hp hq
  have ha_bal : a.count true = a.count false + 1 := by
    have := ha.1
    simp [List.count_append] at this
    omega
  have hae_dyck : IsDyck (a ++ e ++ [false]) := by
    refine ⟨?_, fun j hj => ?_⟩
    · simp [List.count_append, he.2.1.1]
      omega
    · rw [List.append_assoc, List.take_append]
      by_cases hja : j ≤ a.length
      · rw [Nat.sub_eq_zero_of_le hja, List.take_zero, List.append_nil]
        have h1 := ha.2 j (by simp; omega)
        rw [List.take_append, Nat.sub_eq_zero_of_le hja, List.take_zero, List.append_nil] at h1
        exact h1
      · have hjle : j - a.length ≤ e.length + 1 := by
          simp only [List.length_append, List.length_singleton] at hj
          omega
        rw [List.take_of_length_le (by omega)]
        by_cases hje : j - a.length ≤ e.length
        · rw [List.take_append_of_le_length hje]
          simp only [List.count_append]
          have hepref := he.2.1.2 (j - a.length) hje
          omega
        · have hjfull : j - a.length = e.length + 1 := by omega
          rw [hjfull, ← List.length_singleton (a := false), ← List.length_append,
            List.take_length]
          simp [List.count_append, he.2.1.1]
          omega
  have hp_dyck : IsDyck (a ++ [false] ++ e ++ b) :=
    isDyck_append (isDyck_append ha he.2.1) hb
  have hq_dyck : IsDyck (a ++ e ++ [false] ++ b) :=
    isDyck_append hae_dyck hb
  have hk_in_p : a.length + 1 ∈ Z (a ++ [false] ++ e ++ b) := by
    simp only [Z, Finset.mem_filter, Finset.mem_range, List.length_append, List.length_singleton]
    refine ⟨by omega, ?_⟩
    rw [List.append_assoc (a ++ [false]), List.take_append_of_le_length (by simp),
      List.take_of_length_le (by simp)]
    exact ha
  obtain ⟨t_e, hte⟩ := isDyck_head_true he.2.1 he.1
  have hmid_not_q : ∀ t, a.length + 1 ≤ t → t < a.length + e.length + 1 →
      t ∉ Z (a ++ e ++ [false] ++ b) := by
    intro t ht1 ht2 hmem
    simp only [Z, Finset.mem_filter] at hmem
    have hdy := hmem.2
    rw [List.append_assoc, List.append_assoc, List.take_append,
      List.take_of_length_le (by omega), List.take_append_of_le_length (by simp; omega)] at hdy
    have hcnt := hdy.1
    simp only [List.count_append] at hcnt
    have hpref := he.2.1.2 (t - a.length) (by omega)
    rcases eq_or_lt_of_le ht1 with rfl | htgt
    · rw [Nat.add_sub_cancel_left, hte] at hcnt
      simp at hcnt
      omega
    · omega
  have hmid_not_p : ∀ t, a.length + 1 < t → t < a.length + e.length + 1 →
      t ∉ Z (a ++ [false] ++ e ++ b) := by
    intro t ht1 ht2 hmem
    simp only [Z, Finset.mem_filter] at hmem
    have hdy := hmem.2
    rw [List.append_assoc (a ++ [false]), List.take_append,
      List.take_of_length_le (by simp; omega), List.take_append_of_le_length (by simp; omega)] at hdy
    have hed : IsDyck (e.take (t - (a.length + 1))) :=
      isDyck_drop_of_append ha (by simpa [List.length_append] using hdy)
    exact he.2.2 (t - (a.length + 1)) (by omega) (by omega) hed
  have hj_in_q : a.length + e.length + 1 ∈ Z (a ++ e ++ [false] ++ b) := by
    simp only [Z, Finset.mem_filter, Finset.mem_range, List.length_append, List.length_singleton]
    refine ⟨by omega, ?_⟩
    rw [List.take_append_of_le_length (by simp [List.length_append]),
      List.take_of_length_le (by simp [List.length_append]; omega)]
    exact hae_dyck
  have hZeq : Z (a ++ e ++ [false] ++ b) =
      (Z (a ++ [false] ++ e ++ b)).erase (a.length + 1) := by
    ext t
    rw [Finset.mem_erase]
    have hlen_eq : (a ++ e ++ [false] ++ b).length = (a ++ [false] ++ e ++ b).length := by
      simp [List.length_append]
      omega
    have he_len_pos : a.length + 1 < a.length + e.length + 1 := by
      rcases e with _ | _
      · exact absurd rfl he.1
      · simp
    rcases lt_trichotomy t (a.length + 1) with htlt | rfl | htgt
    · have htne : t ≠ a.length + 1 := by omega
      have htake : (a ++ e ++ [false] ++ b).take t = (a ++ [false] ++ e ++ b).take t := by
        have hq_assoc : a ++ e ++ [false] ++ b = a ++ (e ++ [false] ++ b) := by
          simp [List.append_assoc]
        have hp_assoc : a ++ [false] ++ e ++ b = a ++ ([false] ++ e ++ b) := by
          simp [List.append_assoc]
        rw [hq_assoc, hp_assoc, List.take_append_of_le_length (by omega),
          List.take_append_of_le_length (by omega)]
      simp only [Z, Finset.mem_filter, Finset.mem_range, hlen_eq, htake, htne, ne_eq,
        not_false_eq_true, true_and]
    · exact iff_of_false (hmid_not_q (a.length + 1) le_rfl he_len_pos) (fun h => h.1 rfl)
    · by_cases htin : t < a.length + e.length + 1
      · exact iff_of_false (hmid_not_q t (by omega) htin) (fun h => hmid_not_p t htgt htin h.2)
      · have htge : a.length + e.length + 1 ≤ t := by omega
        have htne : t ≠ a.length + 1 := by omega
        have htake_q : (a ++ e ++ [false] ++ b).take t =
            (a ++ e ++ [false]) ++ b.take (t - (a.length + e.length + 1)) := by
          rw [List.take_append, List.take_of_length_le (by simp [List.length_append]; omega)]
          simp only [List.length_append, List.length_singleton]
        have htake_p : (a ++ [false] ++ e ++ b).take t =
            (a ++ [false] ++ e) ++ b.take (t - (a.length + e.length + 1)) := by
          rw [List.take_append, List.take_of_length_le (by simp [List.length_append]; omega)]
          simp only [List.length_append, List.length_singleton, add_assoc]
          congr 2
          omega
        have hp_pref_dyck : IsDyck (a ++ [false] ++ e) := isDyck_append ha he.2.1
        have hiff : IsDyck ((a ++ e ++ [false] ++ b).take t) ↔
            IsDyck ((a ++ [false] ++ e ++ b).take t) := by
          rw [htake_q, htake_p]
          exact ⟨fun h => isDyck_append hp_pref_dyck (isDyck_drop_of_append hae_dyck h),
            fun h => isDyck_append hae_dyck (isDyck_drop_of_append hp_pref_dyck h)⟩
        simp only [Z, Finset.mem_filter, Finset.mem_range, hlen_eq, htne, ne_eq,
          not_false_eq_true, true_and]
        exact and_congr_right fun _ => hiff
  refine ⟨hp_dyck, hq_dyck, hk_in_p, ?_, hZeq, hj_in_q, hmid_not_q⟩
  exact hmid_not_q (a.length + 1) le_rfl (by
    rcases e with _ | _
    · exact absurd rfl he.1
    · simp)

private lemma rotation_card_lt {p q : List Bool} (h : Rotation p q) :
    (Z q).card + 1 = (Z p).card ∧ Z q ⊆ Z p := by
  rcases h with ⟨a, e, b, ha, he, hb, hp, hq⟩
  obtain ⟨_, _, hk, _, hZ, _, _⟩ := rotation_spec_props ha he hb hp hq
  rw [hZ]
  exact ⟨Finset.card_erase_add_one hk, Finset.erase_subset _ _⟩

private lemma combLE_card_le {p q : List Bool} (h : CombLE p q) :
    (Z q).card ≤ (Z p).card ∧ ((Z q).card = (Z p).card → p = q) := by
  induction h with
  | refl => exact ⟨le_rfl, fun _ => rfl⟩
  | tail _ hbc ih =>
    have ⟨hcard, _⟩ := rotation_card_lt hbc
    exact ⟨by omega, fun heq => by omega⟩

private lemma isCover_iff_rotation {q w : List Bool} : IsCover q w ↔ Rotation q w := by
  constructor
  · rintro ⟨hne, hqw, hmin⟩
    rcases hqw.cases_head with rfl | ⟨z, hqz, hzw⟩
    · exact absurd rfl hne
    · rcases hmin z (Relation.ReflTransGen.single hqz) hzw with rfl | rfl
      · have ⟨hcard, _⟩ := rotation_card_lt hqz
        omega
      · exact hqz
  · intro hqw
    have ⟨hcard, _⟩ := rotation_card_lt hqw
    refine ⟨fun heq => by subst heq; omega, Relation.ReflTransGen.single hqw, fun z hqz hzw => ?_⟩
    have ⟨hc1, he1⟩ := combLE_card_le hqz
    have ⟨hc2, he2⟩ := combLE_card_le hzw
    rcases Nat.eq_or_lt_of_le hc1 with hc1eq | hc1lt
    · exact Or.inl (he1 hc1eq).symm
    · exact Or.inr (he2 (by omega))

private lemma unique_rot_decomp {w q a1 e1 b1 a2 e2 b2 : List Bool}
    (ha1 : IsDyck (a1 ++ [false])) (he1 : IsPrimitive e1) (hb1 : IsDyck b1)
    (hw1 : q = a1 ++ [false] ++ e1 ++ b1) (hq1 : w = a1 ++ e1 ++ [false] ++ b1)
    (ha2 : IsDyck (a2 ++ [false])) (he2 : IsPrimitive e2) (hb2 : IsDyck b2)
    (hw2 : q = a2 ++ [false] ++ e2 ++ b2) (hq2 : w = a2 ++ e2 ++ [false] ++ b2) :
    a1 = a2 ∧ e1 = e2 ∧ b1 = b2 := by
  obtain ⟨_, _, hk1, hnk1, hZ1, hj1, hmid1⟩ := rotation_spec_props ha1 he1 hb1 hw1 hq1
  obtain ⟨_, _, hk2, hnk2, hZ2, hj2, hmid2⟩ := rotation_spec_props ha2 he2 hb2 hw2 hq2
  have hZeq : (Z q).erase (a1.length + 1) = (Z q).erase (a2.length + 1) := hZ1.symm.trans hZ2
  have hlen_a : a1.length = a2.length := by
    by_contra hne
    have hm : a1.length + 1 ∈ (Z q).erase (a2.length + 1) :=
      Finset.mem_erase.mpr ⟨by omega, hk1⟩
    rw [← hZeq] at hm
    exact (Finset.mem_erase.mp hm).1 rfl
  have hw_eq : a1 ++ e1 ++ [false] ++ b1 = a2 ++ e2 ++ [false] ++ b2 := hq1.symm.trans hq2
  have ha : a1 = a2 := by
    have ht := congrArg (List.take a1.length) hw_eq
    simpa [List.append_assoc, List.take_append, hlen_a] using ht
  subst ha
  have hj_eq : a1.length + e1.length + 1 = a1.length + e2.length + 1 := by
    rcases lt_trichotomy (a1.length + e1.length + 1) (a1.length + e2.length + 1) with hlt | heq | hgt
    · exfalso
      exact hmid2 (a1.length + e1.length + 1) (by omega) hlt hj1
    · exact heq
    · exfalso
      exact hmid1 (a1.length + e2.length + 1) (by omega) hgt hj2
  have hlen_e : e1.length = e2.length := by omega
  have heq_rest : e1 ++ ([false] ++ b1) = e2 ++ ([false] ++ b2) := by
    have h1 : a1 ++ (e1 ++ ([false] ++ b1)) = a1 ++ (e2 ++ ([false] ++ b2)) := by
      simpa [List.append_assoc] using hw_eq
    exact List.append_cancel_left h1
  obtain ⟨he, hrest⟩ := List.append_inj heq_rest hlen_e
  have hb : b1 = b2 := List.cons.inj hrest |>.2
  exact ⟨rfl, he, hb⟩

open Classical in
private noncomputable def idxOfRot (w q : List Bool) (hq : Rotation q w) : ℕ :=
  let a := Classical.choose hq
  let k := a.length + 1
  ((Z w).filter (· < k)).max' ⟨0, Finset.mem_filter.mpr ⟨zero_mem_Z w, by omega⟩⟩

open Classical in
private lemma idxOfRot_spec {w q : List Bool} (hq : Rotation q w)
    {a e b : List Bool} (ha : IsDyck (a ++ [false])) (he : IsPrimitive e) (hb : IsDyck b)
    (hq_eq : q = a ++ [false] ++ e ++ b) (hw_eq : w = a ++ e ++ [false] ++ b) :
    let i := idxOfRot w q hq
    let j := a.length + e.length + 1
    i ∈ Z w ∧ i < a.length ∧ j ∈ Z w ∧ a.length + 1 < j ∧
      (∀ t, i < t → t < j → t ∉ Z w) ∧
      IsPrimitive ((w.drop i).take (j - i)) ∧ i + 2 < j ∧ j ≤ w.length := by
  have ha' := (Classical.choose_spec hq)
  rcases ha' with ⟨e', b', ha', he', hb', hq', hw'⟩
  obtain ⟨ha_eq, he_eq, hb_eq⟩ := unique_rot_decomp ha' he' hb' hq' hw' ha he hb hq_eq hw_eq
  dsimp only [idxOfRot]
  set k := (Classical.choose hq).length + 1
  have hk_eq : k = a.length + 1 := congrArg (·.length + 1) ha_eq
  set S := (Z w).filter (· < k)
  have hneS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨zero_mem_Z w, by omega⟩⟩
  set i := S.max' hneS
  have hi_mem := Finset.mem_filter.mp (S.max'_mem hneS)
  have hiZ : i ∈ Z w := hi_mem.1
  have hik : i < a.length + 1 := hk_eq ▸ hi_mem.2
  have hi_ne_a : i ≠ a.length := by
    intro hia
    have hdy := (Finset.mem_filter.mp hiZ).2
    rw [hia, hw_eq, List.append_assoc, List.append_assoc, List.take_append_of_le_length (by simp),
      List.take_of_length_le le_rfl] at hdy
    have hcnt := hdy.1
    have hacnt := ha.1
    simp [List.count_append] at hacnt
    omega
  have hi_lt_a : i < a.length := by omega
  obtain ⟨_, _, _, _, _, hjZ, hmid_not⟩ := rotation_spec_props ha he hb hq_eq hw_eq
  have hj_gt : a.length + 1 < a.length + e.length + 1 := by
    rcases e with _ | _
    · exact absurd rfl he.1
    · simp
  have he_even := isDyck_even_length he.2.1
  have he_pos : 2 ≤ e.length := by
    rcases e with _ | _
    · exact absurd rfl he.1
    · simp at he_even ⊢; omega
  have hij_gap : i + 2 < a.length + e.length + 1 := by omega
  have hj_le : a.length + e.length + 1 ≤ w.length := by
    rw [hw_eq]
    simp [List.length_append]
  have hno_Z : ∀ t, i < t → t < a.length + e.length + 1 → t ∉ Z w := by
    intro t ht1 ht2 htZ
    by_cases htk : t < a.length + 1
    · have htS : t ∈ S := Finset.mem_filter.mpr ⟨htZ, hk_eq.symm ▸ htk⟩
      have hle := S.le_max' t htS
      omega
    · exact hmid_not t (by omega) ht2 htZ
  have hL_dyck : IsDyck ((w.drop i).take (a.length + e.length + 1 - i)) := by
    have hi_dyck : IsDyck (w.take i) := (Finset.mem_filter.mp hiZ).2
    have hj_dyck : IsDyck (w.take (a.length + e.length + 1)) := (Finset.mem_filter.mp hjZ).2
    have hsplit : w.take (a.length + e.length + 1) =
        w.take i ++ (w.drop i).take (a.length + e.length + 1 - i) := by
      conv_lhs => rw [← List.take_append_drop i (w.take (a.length + e.length + 1))]
      rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take]
    exact isDyck_drop_of_append hi_dyck (hsplit ▸ hj_dyck)
  have hL_prim : IsPrimitive ((w.drop i).take (a.length + e.length + 1 - i)) := by
    refine ⟨by intro h0; have := congrArg List.length h0; simp at this; omega, hL_dyck, ?_⟩
    intro s hs0 hslen hsdyck
    simp only [List.length_take, List.length_drop] at hslen
    have hti : i + s ∈ Z w := by
      simp only [Z, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hi_dyck : IsDyck (w.take i) := (Finset.mem_filter.mp hiZ).2
      have htake_eq : w.take (i + s) =
          w.take i ++ ((w.drop i).take (a.length + e.length + 1 - i)).take s := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
        conv_lhs => rw [← List.take_append_drop i (w.take (i + s))]
        rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take,
          Nat.add_sub_cancel_left]
      rw [htake_eq]
      exact isDyck_append hi_dyck hsdyck
    exact hno_Z (i + s) (by omega) (by omega) hti
  exact ⟨hiZ, hi_lt_a, hjZ, hj_gt, hno_Z, hL_prim, hij_gap, hj_le⟩

open Classical in
private lemma idxOfRot_slc {w q : List Bool} (hq : Rotation q w) :
    StartsLargeComponent w (idxOfRot w q hq) := by
  have ⟨a, e, b, ha, he, hb, hq_eq, hw_eq⟩ := hq
  have hsp := idxOfRot_spec hq ha he hb hq_eq hw_eq
  refine ⟨(Finset.mem_filter.mp hsp.1).2, a.length + e.length + 1, hsp.2.2.2.2.2.2.1,
    hsp.2.2.2.2.2.2.2, hsp.2.2.2.2.2.1⟩

open Classical in
private lemma idxOfRot_injective {w : List Bool} (_hw : IsDyck w) :
    ∀ {q1 q2 : List Bool} (h1 : Rotation q1 w) (h2 : Rotation q2 w),
      idxOfRot w q1 h1 = idxOfRot w q2 h2 → q1 = q2 := by
  intro q1 q2 h1 h2 hieq
  have ⟨a1, e1, b1, ha1, he1, hb1, hq1, hw1⟩ := h1
  have ⟨a2, e2, b2, ha2, he2, hb2, hq2, hw2⟩ := h2
  have hsp1 := idxOfRot_spec h1 ha1 he1 hb1 hq1 hw1
  have hsp2 := idxOfRot_spec h2 ha2 he2 hb2 hq2 hw2
  set i := idxOfRot w q1 h1
  have hi2 : idxOfRot w q2 h2 = i := hieq.symm
  have hj1 : a1.length + e1.length + 1 = a2.length + e2.length + 1 := by
    rcases lt_trichotomy (a1.length + e1.length + 1) (a2.length + e2.length + 1) with hlt | heq | hgt
    · exfalso; exact hsp2.2.2.2.2.1 (a1.length + e1.length + 1) (by omega) hlt hsp1.2.2.1
    · exact heq
    · exfalso; exact hsp1.2.2.2.2.1 (a2.length + e2.length + 1) (by omega) hgt hsp2.2.2.1
  set j := a1.length + e1.length + 1
  have hb_eq : b1 = b2 := by
    have hd1 := congrArg (List.drop j) hw1
    have hd2 := congrArg (List.drop j) hw2
    have hj1_len : (a1 ++ e1 ++ [false]).length = j := by
      simp [j, List.length_append, add_assoc]
    have hj2_len : (a2 ++ e2 ++ [false]).length = j := by
      simp [hj1, List.length_append, add_assoc]
    rw [List.drop_append, List.drop_of_length_le hj1_len.le, hj1_len, Nat.sub_self,
      List.drop_zero, List.nil_append] at hd1
    rw [List.drop_append, List.drop_of_length_le hj2_len.le, hj2_len, Nat.sub_self,
      List.drop_zero, List.nil_append] at hd2
    exact hd1.symm.trans hd2
  have hi_dyck : IsDyck (w.take i) := (Finset.mem_filter.mp hsp1.1).2
  have hpref1 : a1 = w.take i ++ a1.drop i := by
    conv_lhs => rw [← List.take_append_drop i a1]
    congr 1
    rw [hw1, List.append_assoc, List.append_assoc, List.take_append_of_le_length (by omega)]
  have hpref2 : a2 = w.take i ++ a2.drop i := by
    conv_lhs => rw [← List.take_append_drop i a2]
    congr 1
    rw [hw2, List.append_assoc, List.append_assoc,
      List.take_append_of_le_length (by rw [← hi2]; exact hsp2.2.1.le)]
  have ha1d : IsDyck (a1.drop i ++ [false]) := by
    have := hpref1 ▸ ha1
    rw [List.append_assoc] at this
    exact isDyck_drop_of_append hi_dyck this
  have ha2d : IsDyck (a2.drop i ++ [false]) := by
    have := hpref2 ▸ ha2
    rw [List.append_assoc] at this
    exact isDyck_drop_of_append hi_dyck this
  have hprim_drop : ∀ (ar er br : List Bool),
      w = ar ++ er ++ [false] ++ br →
      i < ar.length →
      ar = w.take i ++ ar.drop i →
      IsDyck (ar.drop i ++ [false]) →
      (∀ t, i < t → t < ar.length + er.length + 1 → t ∉ Z w) →
      ∃ Mr, ar.drop i = [true] ++ Mr ∧ IsDyck Mr := by
    intro ar er br hwr hia hpref hard hno
    have har_prim : IsPrimitive (ar.drop i ++ [false]) := by
      refine ⟨by simp, hard, fun s hs0 hslen hsdy => ?_⟩
      simp only [List.length_append, List.length_drop, List.length_singleton] at hslen
      have hs_le : s ≤ ar.length - i := by omega
      have htake_s : (ar.drop i ++ [false]).take s = (w.drop i).take s := by
        rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        have har_take : ar = w.take ar.length := by
          rw [hwr, List.append_assoc, List.append_assoc, List.take_append_of_le_length le_rfl,
            List.take_length]
        rw [har_take, List.drop_take, List.take_take, Nat.min_eq_left hs_le]
      rw [htake_s] at hsdy
      have hZ_in : i + s ∈ Z w := by
        simp only [Z, Finset.mem_filter, Finset.mem_range]
        have hlen_ar : ar.length + er.length + 1 ≤ w.length := by
          rw [hwr]; simp [List.length_append]
        refine ⟨by omega, ?_⟩
        have hsplit : w.take (i + s) = w.take i ++ (w.drop i).take s := by
          conv_lhs => rw [← List.take_append_drop i (w.take (i + s))]
          rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take,
            Nat.add_sub_cancel_left]
        rw [hsplit]
        exact isDyck_append hi_dyck hsdy
      exact hno (i + s) (by omega) (by omega) hZ_in
    obtain ⟨mr_dw, hmr_eq⟩ := isPrimitive_iff_nest.mp har_prim
    rw [toBool_nest] at hmr_eq
    have hdrop_eq : ar.drop i = [true] ++ toBool mr_dw := by
      have h1 := List.append_inj hmr_eq (by
        have := congrArg List.length hmr_eq
        simp only [List.length_append, List.length_singleton] at this ⊢
        omega)
      exact h1.1
    exact ⟨toBool mr_dw, hdrop_eq, isDyck_toBool mr_dw⟩
  obtain ⟨M1, hm1_str, hM1⟩ := hprim_drop a1 e1 b1 hw1 hsp1.2.1 hpref1 ha1d hsp1.2.2.2.2.1
  obtain ⟨M2, hm2_str, hM2⟩ := hprim_drop a2 e2 b2 hw2 (by rw [← hi2]; exact hsp2.2.1) hpref2 ha2d
    (by rw [← hi2]; exact hsp2.2.2.2.2.1)
  have hw_join : a1 ++ e1 ++ [false] ++ b1 = a2 ++ e2 ++ [false] ++ b2 := hw1.symm.trans hw2
  rw [hpref1, hpref2, hm1_str, hm2_str] at hw_join
  have h1' : w.take i ++ ([true] ++ M1 ++ e1 ++ [false] ++ b1) =
      w.take i ++ ([true] ++ M2 ++ e2 ++ [false] ++ b2) := by
    simpa [List.append_assoc] using hw_join
  have h2' := List.append_cancel_left h1'
  have h3' := List.cons.inj h2' |>.2
  have h4' : (M1 ++ e1) ++ ([false] ++ b1) = (M2 ++ e2) ++ ([false] ++ b2) := by
    simpa [List.append_assoc] using h3'
  have hlenM : (M1 ++ e1).length = (M2 ++ e2).length := by
    have := congrArg List.length hw1
    have := congrArg List.length hw2
    simp only [List.length_append, List.length_singleton] at *
    have hlt1 : (w.take i).length = i := List.length_take_of_le (by omega)
    have hlen_a1 : a1.length = i + 1 + M1.length := by
      have := congrArg List.length hpref1
      rw [hm1_str] at this
      simp only [hlt1, List.length_append, List.length_singleton] at this
      omega
    have hlen_a2 : a2.length = i + 1 + M2.length := by
      have := congrArg List.length hpref2
      rw [hm2_str] at this
      simp only [hlt1, List.length_append, List.length_singleton] at this
      omega
    omega
  obtain ⟨hMeq, _⟩ := List.append_inj h4' hlenM
  obtain ⟨hM12, he12⟩ := last_primitive_unique hM1 hM2 he1 he2 hMeq
  have ha12 : a1 = a2 := by rw [hpref1, hpref2, hm1_str, hm2_str, hM12]
  rw [hq1, hq2, ha12, he12, hb_eq]

open Classical in
private lemma idxOfRot_surjective {w : List Bool} (hw : IsDyck w) :
    ∀ i, StartsLargeComponent w i → ∃ q, ∃ hq : Rotation q w, idxOfRot w q hq = i := by
  intro i ⟨hi_dyck, j, hij, hjw, hL_prim⟩
  have hL_len : ((w.drop i).take (j - i)).length = j - i := by
    rw [List.length_take, List.length_drop]
    omega
  obtain ⟨u, hu_eq⟩ := isPrimitive_iff_nest.mp hL_prim
  have hM_dyck : IsDyck (toBool u) := isDyck_toBool u
  have hM_ne : toBool u ≠ [] := by
    intro h0
    rw [hu_eq, toBool_nest, h0] at hL_len
    simp at hL_len
    omega
  obtain ⟨M1, e, hM1, he, hMeq⟩ := split_last_primitive hM_dyck hM_ne
  let a := w.take i ++ [true] ++ M1
  let b := w.drop j
  let q := a ++ [false] ++ e ++ b
  have ha : IsDyck (a ++ [false]) := by
    rw [show a ++ [false] = w.take i ++ ([true] ++ M1 ++ [false]) by
      simp [a, List.append_assoc]]
    exact isDyck_append hi_dyck (isDyck_nest hM1)
  have hj_dyck : IsDyck (w.take j) := by
    have htake : w.take j = w.take i ++ (w.drop i).take (j - i) := by
      conv_lhs => rw [← List.take_append_drop i (w.take j)]
      rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take]
    rw [htake]
    exact isDyck_append hi_dyck hL_prim.2.1
  have hb : IsDyck b := isDyck_drop_of_append hj_dyck (by simpa [b] using hw)
  have hw_eq : w = a ++ e ++ [false] ++ b := by
    have hsplit : w = w.take i ++ (w.drop i).take (j - i) ++ w.drop j := by
      have h1 := List.take_append_drop j w
      have h2 : w.take j = w.take i ++ (w.drop i).take (j - i) := by
        conv_lhs => rw [← List.take_append_drop i (w.take j)]
        rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take]
      rw [← h2]
      exact h1.symm
    rw [hsplit]
    have hnest_eq : toBool u.nest = [true] ++ M1 ++ e ++ [false] := by
      rw [toBool_nest, hMeq]
      simp [List.append_assoc]
    rw [hu_eq, hnest_eq]
    simp [a, b, List.append_assoc]
  have hrot : Rotation q w := ⟨a, e, b, ha, he, hb, rfl, hw_eq⟩
  refine ⟨q, hrot, ?_⟩
  have hsp := idxOfRot_spec hrot ha he hb rfl hw_eq
  set i' := idxOfRot w q hrot
  have hi_le_w : i ≤ w.length := by omega
  have ha_len : a.length = i + 1 + M1.length := by
    simp [a, List.length_append, List.length_take, hi_le_w]
    omega
  have hj_eq : a.length + e.length + 1 = j := by
    have hlen_u : (toBool u).length = M1.length + e.length := by
      rw [hMeq, List.length_append]
    have hlen_nest : (toBool u.nest).length = M1.length + e.length + 2 := by
      simp only [toBool_nest, List.length_append, List.length_singleton, hlen_u]
      omega
    rw [← hu_eq, hL_len] at hlen_nest
    omega
  have hi'Z : i' ∈ Z w := hsp.1
  have hi_Z : i ∈ Z w := by
    simp only [Z, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hi_dyck⟩
  have hno_between : ∀ t, i < t → t < j → t ∉ Z w := by
    intro t ht1 ht2 htZ
    simp only [Z, Finset.mem_filter] at htZ
    have ht_dyck := htZ.2
    have hsub : w.take t = w.take i ++ (toBool u.nest).take (t - i) := by
      have h1 : w.take t = w.take i ++ (w.drop i).take (t - i) := by
        conv_lhs => rw [← List.take_append_drop i (w.take t)]
        rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take]
      rw [h1]
      congr 1
      rw [← hu_eq, List.take_take, Nat.min_eq_left (by omega)]
    have hpref_dyck : IsDyck ((toBool u.nest).take (t - i)) :=
      isDyck_drop_of_append hi_dyck (hsub ▸ ht_dyck)
    exact isPrimitive_toBool_nest.2.2 (t - i) (by omega)
      (by rw [← hu_eq, hL_len]; omega) hpref_dyck
  rcases lt_trichotomy i' i with hlt | heq | hgt
  · exfalso
    have hmem : i ∈ (Z w).filter (· < (Classical.choose hrot).length + 1) := by
      have ha_chosen : Classical.choose hrot = a := by
        rcases Classical.choose_spec hrot with ⟨e', b', ha', he', hb', hq', hw'⟩
        exact (unique_rot_decomp ha' he' hb' hq' hw' ha he hb rfl hw_eq).1
      rw [ha_chosen, ha_len]
      exact Finset.mem_filter.mpr ⟨hi_Z, by omega⟩
    have hle := Finset.le_max' _ i hmem
    change i ≤ i' at hle
    omega
  · exact heq
  · exfalso
    exact hno_between i' hgt (by omega) hi'Z

open Classical in
private lemma ncard_cover_eq_ncard_slc {w : List Bool} (hw : IsDyck w) :
    {q : List Bool | IsCover q w}.ncard = {i : ℕ | StartsLargeComponent w i}.ncard := by
  have heq : {q : List Bool | IsCover q w} = {q : List Bool | Rotation q w} := by
    ext q
    exact isCover_iff_rotation
  rw [heq]
  let A := {q : List Bool | Rotation q w}
  let B := {i : ℕ | StartsLargeComponent w i}
  let f : A → B := fun q => ⟨idxOfRot w q.1 q.2, idxOfRot_slc q.2⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun q1 q2 h => Subtype.ext (idxOfRot_injective hw q1.2 q2.2 (congrArg Subtype.val h)),
      fun ⟨i, hi⟩ => ?_⟩
    obtain ⟨q, hq, hiq⟩ := idxOfRot_surjective hw i hi
    exact ⟨⟨q, hq⟩, Subtype.ext hiq⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective f hf_bij)

end A097877Proof

open OMA.S_oeis_a097877 in
theorem OMA.solution : type_of% @OMA.S_oeis_a097877.main := by
  intro n k
  have hset :
      {w : List Bool | IsDyck w ∧ w.length = 2 * n ∧
        {q : List Bool | IsCover q w}.ncard = k} =
      {w : List Bool | IsDyck w ∧ w.length = 2 * n ∧
        {i : ℕ | StartsLargeComponent w i}.ncard = k} := by
    ext w
    refine and_congr_right fun hw => and_congr_right fun _ => ?_
    rw [A097877Proof.ncard_cover_eq_ncard_slc hw]
  rw [hset]
