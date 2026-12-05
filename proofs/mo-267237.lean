import OMAStatements.S_mo_267237
import Mathlib

open ContinuousMap

private theorem mapGroup {X Y : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] : IsTopologicalGroup C(X,Y) := by
  let : ContinuousMul C(X,Y) := ⟨continuous_of_continuous_uncurry _ ((continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))⟩
  let : ContinuousInv C(X,Y) := ⟨continuous_of_continuous_uncurry _ continuous_eval.inv⟩
  exact IsTopologicalGroup.mk

theorem OMA.solution : type_of% @OMA.S_mo_267237.main := by
  intro G A B P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i j hi hj univ a b p ha hb hp ca cb pm pa pb
  let : IsTopologicalGroup C(G,P) := mapGroup
  let f : A →* C(G,P) := {
    toFun := fun x => ⟨fun g => i (a g x), hi.comp (continuous_eval_const x |>.comp ca)⟩
    map_one' := by
      ext g
      obtain ⟨k,hk⟩ := pm g
      change i (a g 1) = 1
      rw [← pa, map_one, ← hk, map_one]
    map_mul' := by
      intro x y
      ext g
      obtain ⟨k,hk⟩ := pm g
      change i (a g (x*y)) = i (a g x) * i (a g y)
      simp only [← pa, ← hk, map_mul] }
  let h : B →* C(G,P) := {
    toFun := fun x => ⟨fun g => j (b g x), hj.comp (continuous_eval_const x |>.comp cb)⟩
    map_one' := by
      ext g
      obtain ⟨k,hk⟩ := pm g
      change j (b g 1) = 1
      rw [← pb, map_one, ← hk, map_one]
    map_mul' := by
      intro x y
      ext g
      obtain ⟨k,hk⟩ := pm g
      change j (b g (x*y)) = j (b g x) * j (b g y)
      simp only [← pb, ← hk, map_mul] }
  have cf : Continuous f := by
    apply continuous_of_continuous_uncurry
    exact hi.comp (continuous_eval.comp ((ca.comp continuous_snd).prodMk continuous_fst))
  have ch : Continuous h := by
    apply continuous_of_continuous_uncurry
    exact hj.comp (continuous_eval.comp ((cb.comp continuous_snd).prodMk continuous_fst))
  obtain ⟨k, ⟨ck, ki, kj⟩, _⟩ := univ _ f h cf ch
  have eq (g x) : k x g = p g x := by
    let ev : C(G,P) →* P := ⟨⟨fun q => q g, rfl⟩, fun _ _ => rfl⟩
    obtain ⟨t, ht⟩ := pm g
    obtain ⟨u, _, hu⟩ := univ P (ev.comp f) (ev.comp h)
      ((continuous_eval_const g).comp cf) ((continuous_eval_const g).comp ch)
    have e₁ : ev.comp k = u := hu _ ⟨(continuous_eval_const g).comp ck,
      by rw [MonoidHom.comp_assoc, ki], by rw [MonoidHom.comp_assoc, kj]⟩
    have e₂ : t = u := hu _ ⟨ht ▸ hp g, by ext x; exact (congrFun ht _).trans (pa g x),
      by ext x; exact (congrFun ht _).trans (pb g x)⟩
    exact (congrArg (fun q : P →* P => q x) (e₁.trans e₂.symm)).trans (congrFun ht x)
  apply continuous_of_continuous_uncurry
  have c := continuous_eval.comp ((ck.comp continuous_snd).prodMk continuous_fst)
  exact c.congr (fun z => eq z.1 z.2)
