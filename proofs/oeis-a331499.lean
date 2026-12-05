import OMAStatements.S_oeis_a331499

namespace A331499Proof

open OMA.S_oeis_a331499 DyckStep DyckWord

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

private lemma toBool_injective : Function.Injective toBool := by
  intro p q h
  exact DyckWord.ext (List.map_injective_iff.mpr ofStep_injective h)

@[simp]
private lemma toBool_add (p q : DyckWord) : toBool (p + q) = toBool p ++ toBool q := by
  change List.map ofStep (p.toList ++ q.toList) =
    List.map ofStep p.toList ++ List.map ofStep q.toList
  exact List.map_append

@[simp]
private lemma toBool_nest (p : DyckWord) : toBool p.nest = [true] ++ toBool p ++ [false] := by
  simp [toBool, DyckWord.nest, ofStep]

private lemma length_toBool (p : DyckWord) : (toBool p).length = 2 * p.semilength := by
  rw [toBool, List.length_map, p.two_mul_semilength_eq_length]

private lemma isDyck_toBool (p : DyckWord) : IsDyck (toBool p) := by
  refine ⟨?_, fun i => ?_⟩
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
    exact hl.2 i

private lemma toBool_ofBool (l : List Bool) (hl : IsDyck l) : toBool (ofBool l hl) = l := by
  simp [toBool, ofBool, List.map_map, Function.comp_def, ofStep_toStep]

private lemma isDyck_iff (l : List Bool) : IsDyck l ↔ ∃ p : DyckWord, toBool p = l :=
  ⟨fun hl => ⟨ofBool l hl, toBool_ofBool l hl⟩, fun ⟨p, hp⟩ => hp ▸ isDyck_toBool p⟩

private def StepD (w w' : DyckWord) : Prop :=
  ∃ u v x : DyckWord, w = u.nest + v + x.nest ∧ w' = u + v.nest + x

private lemma step_toBool_iff {w w' : DyckWord} :
    Step (toBool w) (toBool w') ↔ StepD w w' := by
  constructor
  · rintro ⟨u, v, x, hu, hv, hx, hw, hw'⟩
    rw [isDyck_iff] at hu hv hx
    rcases hu with ⟨u', rfl⟩
    rcases hv with ⟨v', rfl⟩
    rcases hx with ⟨x', rfl⟩
    refine ⟨u', v', x', toBool_injective ?_, toBool_injective ?_⟩
    · simpa [toBool_add, toBool_nest, List.append_assoc] using hw
    · simpa [toBool_add, toBool_nest, List.append_assoc] using hw'
  · rintro ⟨u, v, x, rfl, rfl⟩
    refine ⟨toBool u, toBool v, toBool x, isDyck_toBool u, isDyck_toBool v, isDyck_toBool x, ?_, ?_⟩
    · simp [toBool_add, toBool_nest, List.append_assoc]
    · simp [toBool_add, toBool_nest, List.append_assoc]

private lemma reflTransGen_step_iff {w p : DyckWord} :
    Relation.ReflTransGen Step (toBool w) (toBool p) ↔ Relation.ReflTransGen StepD w p := by
  constructor
  · intro h
    have hgen : ∀ a b, Relation.ReflTransGen Step a b →
        ∀ w, toBool w = a → ∀ p, toBool p = b → Relation.ReflTransGen StepD w p := by
      intro a b hab
      induction hab with
      | refl =>
        intro w hw p hp
        obtain rfl := toBool_injective (hw.trans hp.symm)
        exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        intro w hw p hp
        subst hp
        rcases hbc with ⟨u, v, x, hu, hv, hx, hbc1, hp'⟩
        rw [isDyck_iff] at hu hv hx
        rcases hu with ⟨u', rfl⟩
        rcases hv with ⟨v', rfl⟩
        rcases hx with ⟨x', rfl⟩
        have hst : StepD (u'.nest + v' + x'.nest) p :=
          ⟨u', v', x', rfl, toBool_injective (by simpa [toBool_add, toBool_nest, List.append_assoc] using hp')⟩
        exact (ih w hw (u'.nest + v' + x'.nest)
          (by simpa [toBool_add, toBool_nest, List.append_assoc] using hbc1.symm)).tail hst
    exact hgen _ _ h w rfl p rfl
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail (step_toBool_iff.mpr hbc)

private lemma stepD_semilength {w w' : DyckWord} (h : StepD w w') :
    w.semilength = w'.semilength + 1 := by
  rcases h with ⟨u, v, x, rfl, rfl⟩
  simp only [semilength_add, semilength_nest]
  omega

private lemma reflTransGen_stepD_le {w p : DyckWord} (h : Relation.ReflTransGen StepD w p) :
    p.semilength ≤ w.semilength ∧ (p.semilength = w.semilength → w = p) := by
  induction h with
  | refl => exact ⟨le_rfl, fun _ => rfl⟩
  | tail hab hbc ih =>
    have hlen := stepD_semilength hbc
    exact ⟨by omega, fun heq => by omega⟩

private lemma two_step_of_semilength {w p : DyckWord} (h : Relation.ReflTransGen StepD w p)
    (hlen : w.semilength = p.semilength + 2) :
    ∃ w1, StepD w w1 ∧ StepD w1 p := by
  rcases h.cases_head with rfl | ⟨w1, hw1, h1p⟩
  · omega
  · have hs1 := stepD_semilength hw1
    rcases h1p.cases_head with rfl | ⟨w2, hw2, h2p⟩
    · omega
    · have hs2 := stepD_semilength hw2
      have ⟨_, hEq⟩ := reflTransGen_stepD_le h2p
      obtain rfl := hEq (by omega)
      exact ⟨w1, hw1, hw2⟩

private def OneExtD (p : DyckWord) : Prop := ∃ q : DyckWord, p = q.nest

private lemma oneExterior_toBool_iff {p : DyckWord} :
    OneExterior (toBool p) ↔ OneExtD p := by
  constructor
  · rintro ⟨q, hq, hp⟩
    rw [isDyck_iff] at hq
    rcases hq with ⟨q', rfl⟩
    refine ⟨q', toBool_injective ?_⟩
    simpa [toBool_nest] using hp
  · rintro ⟨q, rfl⟩
    exact ⟨toBool q, isDyck_toBool q, by simp [toBool_nest]⟩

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

private lemma revFlip_injective : Function.Injective revFlip :=
  Function.LeftInverse.injective revFlip_revFlip

@[simp]
private lemma revFlip_zero : revFlip 0 = 0 := by
  ext1
  rfl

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

private lemma semilength_revFlip (p : DyckWord) : (revFlip p).semilength = p.semilength := by
  have := p.two_mul_semilength_eq_length
  have h2 := (revFlip p).two_mul_semilength_eq_length
  have hl : (revFlip p).toList.length = p.toList.length := by
    simp [revFlip]
  omega

private def eWord : DyckWord := (0 : DyckWord).nest

@[simp]
private lemma revFlip_eWord : revFlip eWord = eWord := by
  simp [eWord]

@[simp]
private lemma semilength_eWord : eWord.semilength = 1 := by
  simp [eWord]

private lemma eWord_ne_zero : eWord ≠ 0 := nest_ne_zero

private lemma add_eq_nest_iff {u v1 x q : DyckWord} :
    u + v1.nest + x = q.nest ↔ u = 0 ∧ x = 0 ∧ v1 = q := by
  constructor
  · intro h
    have hu : u = 0 := by
      by_contra hne
      have ho := congrArg outsidePart h
      rw [add_assoc, outsidePart_add hne, outsidePart_nest] at ho
      have := congrArg semilength ho
      simp only [semilength_add, semilength_nest, semilength_zero] at this
      omega
    subst hu
    rw [zero_add] at h
    have hx : x = 0 := by
      have ho := congrArg outsidePart h
      rw [outsidePart_add nest_ne_zero, outsidePart_nest, outsidePart_nest, zero_add] at ho
      exact ho
    subst hx
    rw [add_zero] at h
    have hq : v1 = q := by
      have hi := congrArg insidePart h
      simpa using hi
    exact ⟨rfl, rfl, hq⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

private lemma left_split_of_eWord {u a r : DyckWord} (h : u + a = eWord + r) :
    u = 0 ∨ ∃ u', u = eWord + u' := by
  by_cases hu : u = 0
  · exact Or.inl hu
  · refine Or.inr ⟨u.outsidePart, ?_⟩
    have hi := congrArg insidePart h
    rw [insidePart_add hu, insidePart_add eWord_ne_zero] at hi
    have hi0 : u.insidePart = 0 := by
      simpa [eWord] using hi
    conv_lhs => rw [← nest_insidePart_add_outsidePart hu, hi0]
    rfl

private lemma right_split_of_eWord {a x l : DyckWord} (h : a + x = l + eWord) :
    x = 0 ∨ ∃ x', x = x' + eWord := by
  have hrev := congrArg revFlip h
  simp only [revFlip_add, revFlip_eWord] at hrev
  rcases left_split_of_eWord hrev with hx | ⟨x', hx'⟩
  · exact Or.inl (revFlip_injective (by simpa using hx))
  · refine Or.inr ⟨revFlip x', revFlip_injective ?_⟩
    simpa [revFlip_add, revFlip_eWord] using hx'

private lemma v_eq_zero_of_zero_add_nest {v x' v1 : DyckWord}
    (h : v.nest + x' = eWord + v1) : v = 0 ∧ x' = v1 := by
  have hi := congrArg insidePart h
  rw [insidePart_add nest_ne_zero, insidePart_nest, insidePart_add eWord_ne_zero] at hi
  have hv : v = 0 := by simpa [eWord] using hi
  subst hv
  change eWord + x' = eWord + v1 at h
  exact ⟨rfl, add_left_cancel h⟩

private lemma v_eq_zero_of_add_nest_zero {u' v v1 : DyckWord}
    (h : u' + v.nest = v1 + eWord) : v = 0 ∧ u' = v1 := by
  have hrev := congrArg revFlip h
  simp only [revFlip_add, revFlip_nest, revFlip_eWord] at hrev
  obtain ⟨hv, hu⟩ := v_eq_zero_of_zero_add_nest hrev
  exact ⟨revFlip_injective (by simpa using hv), revFlip_injective hu⟩

private def TargetD (n : ℕ) : Set DyckWord :=
  {w : DyckWord | w.semilength = n ∧
    ∃ p, Relation.ReflTransGen StepD w p ∧ OneExtD p ∧ p.semilength = n - 2}

private lemma target_eq_image_toBool (n : ℕ) :
    {w : List Bool | w.length = 2 * n ∧ IsDyck w ∧
      ∃ p, Relation.ReflTransGen Step w p ∧ OneExterior p ∧ p.length = 2 * (n - 2)} =
      toBool '' TargetD n := by
  ext l
  constructor
  · rintro ⟨hl, hdyck, p, hred, hpext, hplen⟩
    rw [isDyck_iff] at hdyck
    rcases hdyck with ⟨w, rfl⟩
    have hpd : IsDyck p := by
      rcases hpext with ⟨q, hq, rfl⟩
      rw [← toBool_ofBool q hq, ← toBool_nest]
      exact isDyck_toBool _
    rw [isDyck_iff] at hpd
    rcases hpd with ⟨p', rfl⟩
    refine ⟨w, ⟨?_, p', reflTransGen_step_iff.mp hred, oneExterior_toBool_iff.mp hpext, ?_⟩, rfl⟩
    · have := length_toBool w
      omega
    · have := length_toBool p'
      omega
  · rintro ⟨w, ⟨hwlen, p, hred, hpext, hplen⟩, rfl⟩
    refine ⟨by rw [length_toBool, hwlen], isDyck_toBool w, toBool p,
      reflTransGen_step_iff.mpr hred, oneExterior_toBool_iff.mpr hpext,
      by rw [length_toBool, hplen]⟩

private def phi (n : ℕ) :
    {d : DyckWord // d.semilength = n - 2} ⊕ {v1 : DyckWord // v1.semilength = n - 3} → DyckWord
  | .inl ⟨d, _⟩ =>
    if d.outsidePart = 0 then
      eWord + (d.insidePart + eWord).nest
    else
      (eWord + d.insidePart).nest + d.outsidePart.insidePart +
        (d.outsidePart.outsidePart + eWord).nest
  | .inr ⟨v1, _⟩ => (eWord + v1).nest + eWord

private lemma phi_mem {n : ℕ} (hn : 3 ≤ n)
    (z : {d : DyckWord // d.semilength = n - 2} ⊕ {v1 : DyckWord // v1.semilength = n - 3}) :
    phi n z ∈ TargetD n := by
  rcases z with ⟨d, hd⟩ | ⟨v1, hv1⟩
  · have hd0 : d ≠ 0 := by
      intro h0
      subst h0
      simp only [semilength_zero] at hd
      omega
    by_cases hbout : d.outsidePart = 0
    · refine ⟨?_, d.insidePart.nest, ?_, ⟨d.insidePart, rfl⟩, ?_⟩
      · have hlen := semilength_insidePart_add_semilength_outsidePart_add_one hd0
        rw [hbout, semilength_zero, add_zero] at hlen
        dsimp only [phi]
        rw [if_pos hbout]
        simp only [semilength_add, semilength_nest, semilength_eWord]
        omega
      · dsimp only [phi]
        rw [if_pos hbout]
        have hs1 : StepD (eWord + (d.insidePart + eWord).nest)
            (eWord + d.insidePart + eWord) :=
          ⟨0, 0, d.insidePart + eWord, by simp [eWord], by simp [eWord, add_assoc]⟩
        have hs2 : StepD (eWord + d.insidePart + eWord) d.insidePart.nest :=
          ⟨0, d.insidePart, 0, by simp [eWord, add_assoc], by simp⟩
        exact (Relation.ReflTransGen.single hs1).tail hs2
      · have hlen := semilength_insidePart_add_semilength_outsidePart_add_one hd0
        rw [hbout, semilength_zero, add_zero] at hlen
        simp only [semilength_nest]
        omega
    · have hlen1 := semilength_insidePart_add_semilength_outsidePart_add_one hd0
      have hlen2 := semilength_insidePart_add_semilength_outsidePart_add_one hbout
      let u' := d.insidePart
      let v := d.outsidePart.insidePart
      let x' := d.outsidePart.outsidePart
      let v1 := u' + v.nest + x'
      refine ⟨?_, v1.nest, ?_, ⟨v1, rfl⟩, ?_⟩
      · dsimp only [phi]
        rw [if_neg hbout]
        simp only [semilength_add, semilength_nest, semilength_eWord]
        omega
      · dsimp only [phi]
        rw [if_neg hbout]
        have hs1 : StepD ((eWord + u').nest + v + (x' + eWord).nest)
            (eWord + v1 + eWord) :=
          ⟨eWord + u', v, x' + eWord, rfl, by simp [v1, add_assoc]⟩
        have hs2 : StepD (eWord + v1 + eWord) v1.nest :=
          ⟨0, v1, 0, by simp [eWord, add_assoc], by simp⟩
        exact (Relation.ReflTransGen.single hs1).tail hs2
      · simp only [semilength_nest, v1, semilength_add]
        dsimp only [u', v, x']
        omega
  · refine ⟨?_, v1.nest, ?_, ⟨v1, rfl⟩, ?_⟩
    · simp only [phi, semilength_add, semilength_nest, semilength_eWord]
      omega
    · dsimp only [phi]
      have hs1 : StepD ((eWord + v1).nest + eWord) (eWord + v1 + eWord) :=
        ⟨eWord + v1, 0, 0, by simp [eWord], by simp [eWord]⟩
      have hs2 : StepD (eWord + v1 + eWord) v1.nest :=
        ⟨0, v1, 0, by simp [eWord, add_assoc], by simp⟩
      exact (Relation.ReflTransGen.single hs1).tail hs2
    · simp only [semilength_nest]
      omega

private lemma revFlip_phi_insidePart_eq_zero_iff {n : ℕ}
    (z : {d : DyckWord // d.semilength = n - 2} ⊕ {v1 : DyckWord // v1.semilength = n - 3}) :
    (revFlip (phi n z)).insidePart = 0 ↔ ∃ v1, z = .inr v1 := by
  rcases z with ⟨d, hd⟩ | ⟨v1, hv1⟩
  · refine iff_of_false ?_ (by rintro ⟨_, h⟩; cases h)
    by_cases hbout : d.outsidePart = 0
    · dsimp only [phi]
      rw [if_pos hbout, revFlip_add, revFlip_nest, revFlip_eWord,
        insidePart_add nest_ne_zero, insidePart_nest]
      intro h0
      have := congrArg semilength h0
      simp only [revFlip_add, revFlip_eWord, semilength_add, semilength_eWord,
        semilength_zero] at this
      omega
    · dsimp only [phi]
      rw [if_neg hbout, revFlip_add, revFlip_add, revFlip_nest, revFlip_nest,
        insidePart_add nest_ne_zero, insidePart_nest]
      intro h0
      have := congrArg semilength h0
      simp only [revFlip_add, revFlip_eWord, semilength_add, semilength_eWord,
        semilength_zero] at this
      omega
  · dsimp only [phi]
    rw [revFlip_add, revFlip_nest, revFlip_eWord, insidePart_add eWord_ne_zero]
    simp only [eWord, insidePart_nest, exists_apply_eq_apply']

private lemma phi_injective {n : ℕ} (hn : 3 ≤ n) : Function.Injective (phi n) := by
  intro z1 z2 hz
  by_cases h1 : (revFlip (phi n z1)).insidePart = 0
  · have h2 : (revFlip (phi n z2)).insidePart = 0 := by rwa [← hz]
    rw [revFlip_phi_insidePart_eq_zero_iff] at h1 h2
    rcases h1 with ⟨⟨v1, hv1⟩, rfl⟩
    rcases h2 with ⟨⟨v2, hv2⟩, rfl⟩
    simp only [phi] at hz
    have h1' := add_right_cancel hz
    have h2' := congrArg insidePart h1'
    simp only [insidePart_nest] at h2'
    have h3' := add_left_cancel h2'
    subst h3'
    rfl
  · have h2 : (revFlip (phi n z2)).insidePart ≠ 0 := by rwa [← hz]
    rcases z1 with ⟨d1, hd1⟩ | ⟨v1, hv1⟩
    · rcases z2 with ⟨d2, hd2⟩ | ⟨v2, hv2⟩
      · have hd10 : d1 ≠ 0 := by intro h0; subst h0; simp at hd1; omega
        have hd20 : d2 ≠ 0 := by intro h0; subst h0; simp at hd2; omega
        by_cases hb1 : d1.outsidePart = 0 <;> by_cases hb2 : d2.outsidePart = 0
        · simp only [phi, hb1, hb2, ite_true] at hz
          have h1' := add_left_cancel hz
          have h2' := congrArg insidePart h1'
          simp only [insidePart_nest] at h2'
          have h3' := add_right_cancel h2'
          have hd : d1 = d2 := by
            rw [← nest_insidePart_add_outsidePart hd10, hb1, add_zero,
              ← nest_insidePart_add_outsidePart hd20, hb2, add_zero, h3']
          subst hd
          rfl
        · simp only [phi, hb1, hb2, ite_true, ite_false] at hz
          have hi := congrArg insidePart hz
          rw [insidePart_add eWord_ne_zero, add_assoc, insidePart_add nest_ne_zero,
            insidePart_nest] at hi
          have hlen := congrArg semilength hi
          simp only [eWord, insidePart_nest, semilength_zero, semilength_add, semilength_nest] at hlen
          omega
        · simp only [phi, hb1, hb2, ite_true, ite_false] at hz
          have hi := congrArg insidePart hz
          rw [add_assoc, insidePart_add nest_ne_zero, insidePart_nest,
            insidePart_add eWord_ne_zero] at hi
          have hlen := congrArg semilength hi
          simp only [eWord, insidePart_nest, semilength_zero, semilength_add, semilength_nest] at hlen
          omega
        · simp only [phi, hb1, hb2, ite_false] at hz
          have hi := congrArg insidePart hz
          rw [add_assoc, add_assoc, insidePart_add nest_ne_zero, insidePart_nest,
            insidePart_add nest_ne_zero, insidePart_nest] at hi
          have hu' : d1.insidePart = d2.insidePart := add_left_cancel hi
          have ho := congrArg outsidePart hz
          rw [add_assoc, add_assoc, outsidePart_add nest_ne_zero, outsidePart_nest, zero_add,
            outsidePart_add nest_ne_zero, outsidePart_nest, zero_add] at ho
          have hrev := congrArg revFlip ho
          simp only [revFlip_add, revFlip_nest, revFlip_eWord] at hrev
          have hri := congrArg insidePart hrev
          rw [insidePart_add nest_ne_zero, insidePart_nest,
            insidePart_add nest_ne_zero, insidePart_nest] at hri
          have hx' : d1.outsidePart.outsidePart = d2.outsidePart.outsidePart :=
            revFlip_injective (add_left_cancel hri)
          have hro := congrArg outsidePart hrev
          rw [outsidePart_add nest_ne_zero, outsidePart_nest, zero_add,
            outsidePart_add nest_ne_zero, outsidePart_nest, zero_add] at hro
          have hv : d1.outsidePart.insidePart = d2.outsidePart.insidePart :=
            revFlip_injective hro
          have hb : d1.outsidePart = d2.outsidePart := by
            rw [← nest_insidePart_add_outsidePart hb1, ← nest_insidePart_add_outsidePart hb2,
              hv, hx']
          have hd : d1 = d2 := by
            rw [← nest_insidePart_add_outsidePart hd10, ← nest_insidePart_add_outsidePart hd20,
              hu', hb]
          subst hd
          rfl
      · exfalso
        exact h2 ((revFlip_phi_insidePart_eq_zero_iff (.inr ⟨v2, hv2⟩)).mpr ⟨_, rfl⟩)
    · exfalso
      exact h1 ((revFlip_phi_insidePart_eq_zero_iff (.inr ⟨v1, hv1⟩)).mpr ⟨_, rfl⟩)

private lemma phi_surjective {n : ℕ} (hn : 3 ≤ n) :
    ∀ w ∈ TargetD n, ∃ z, phi n z = w := by
  rintro w ⟨hwlen, p, hred, ⟨q, rfl⟩, hplen⟩
  obtain ⟨w1, hw1, h1p⟩ := two_step_of_semilength hred (by omega)
  rcases h1p with ⟨u1, v1, x1, rfl, hp⟩
  obtain ⟨rfl, rfl, hq⟩ := add_eq_nest_iff.mp hp.symm
  subst hq
  have hv1len : v1.semilength = n - 3 := by
    simp only [semilength_nest] at hplen
    omega
  rcases hw1 with ⟨u, v, x, rfl, hw1⟩
  replace hw1 : u + v.nest + x = eWord + v1 + eWord := hw1.symm
  have hu_split : u = 0 ∨ ∃ u', u = eWord + u' :=
    left_split_of_eWord (by simpa [add_assoc] using hw1)
  have hx_split : x = 0 ∨ ∃ x', x = x' + eWord :=
    right_split_of_eWord hw1
  rcases hu_split with rfl | ⟨u', rfl⟩ <;> rcases hx_split with rfl | ⟨x', rfl⟩
  · exfalso
    simp only [zero_add, add_zero] at hw1
    have ho := congrArg outsidePart hw1
    rw [outsidePart_nest, add_assoc, outsidePart_add eWord_ne_zero,
      show eWord.outsidePart = 0 from outsidePart_nest, zero_add] at ho
    have := congrArg semilength ho
    simp only [semilength_zero, semilength_add, semilength_eWord] at this
    omega
  · simp only [zero_add] at hw1
    rw [← add_assoc] at hw1
    have hcan := add_right_cancel hw1
    obtain ⟨rfl, rfl⟩ := v_eq_zero_of_zero_add_nest hcan
    refine ⟨.inl ⟨x'.nest, by simp [hv1len]; omega⟩, ?_⟩
    dsimp only [phi]
    rw [if_pos outsidePart_nest, insidePart_nest]
    simp [eWord]
  · simp only [add_zero] at hw1
    rw [add_assoc, add_assoc] at hw1
    have hcan := add_left_cancel hw1
    obtain ⟨rfl, rfl⟩ := v_eq_zero_of_add_nest_zero hcan
    refine ⟨.inr ⟨u', hv1len⟩, ?_⟩
    simp [phi, eWord]
  · rw [add_assoc eWord u', add_assoc eWord _ (x' + eWord), add_assoc eWord v1 eWord] at hw1
    have h1 := add_left_cancel hw1
    rw [← add_assoc] at h1
    have h2 : u' + v.nest + x' = v1 := add_right_cancel h1
    set d : DyckWord := u'.nest + (v.nest + x')
    have hdlen : d.semilength = n - 2 := by
      have := congrArg semilength h2
      simp only [semilength_add, semilength_nest] at this
      simp only [d, semilength_add, semilength_nest]
      omega
    have hdin : d.insidePart = u' := by
      simp [d, insidePart_add nest_ne_zero]
    have hdout : d.outsidePart = v.nest + x' := by
      simp [d, outsidePart_add nest_ne_zero]
    have hdout0 : d.outsidePart ≠ 0 := by
      rw [hdout]
      intro h0
      have := congrArg semilength h0
      simp only [semilength_add, semilength_nest, semilength_zero] at this
      omega
    have hbin : d.outsidePart.insidePart = v := by
      rw [hdout, insidePart_add nest_ne_zero, insidePart_nest]
    have hbout : d.outsidePart.outsidePart = x' := by
      rw [hdout, outsidePart_add nest_ne_zero, outsidePart_nest, zero_add]
    refine ⟨.inl ⟨d, hdlen⟩, ?_⟩
    dsimp only [phi]
    rw [if_neg hdout0, hdin, hbin, hbout]

private lemma T_eq_catalan_add {n : ℕ} (hn : 3 ≤ n) :
    T n (n - 2) = catalan (n - 2) + catalan (n - 3) := by
  unfold T
  rw [target_eq_image_toBool, Set.ncard_image_of_injective _ toBool_injective]
  let e : {d : DyckWord // d.semilength = n - 2} ⊕ {v1 : DyckWord // v1.semilength = n - 3} ≃
      TargetD n :=
    Equiv.ofBijective (fun z => ⟨phi n z, phi_mem hn z⟩)
      ⟨fun z1 z2 h => phi_injective hn (congrArg Subtype.val h),
       fun ⟨w, hw⟩ => let ⟨z, hz⟩ := phi_surjective hn w hw; ⟨z, Subtype.ext hz⟩⟩
  have hcard : Nat.card (TargetD n) =
      Nat.card ({d : DyckWord // d.semilength = n - 2} ⊕
        {v1 : DyckWord // v1.semilength = n - 3}) :=
    Nat.card_congr e.symm
  rw [← Nat.card_coe_set_eq, hcard, Nat.card_eq_fintype_card,
    Fintype.card_sum, DyckWord.card_dyckWord_semilength_eq_catalan,
    DyckWord.card_dyckWord_semilength_eq_catalan]

end A331499Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a331499.main := by
  intro n hn
  exact A331499Proof.T_eq_catalan_add hn
