import OMAStatements.S_mo_126592
import Mathlib
open OMA.S_mo_126592
private def build (k : ℕ) (s : Strategy) (r : Play) (n : ℕ) : ℕ :=
  if n % 2 = k then s (List.ofFn fun i : Fin n => build k s r i) else r (n/2)
termination_by n
decreasing_by exact i.isLt
private theorem fresh (k : ℕ) (hk : k < 2) (s : Strategy) {T : Type} (old : T → Play)
    (hT : Cardinal.mk T < Cardinal.mk Play) : ∃ p, follows k s p ∧ p ∉ Set.range old := by
  classical
  have inj : Function.Injective (build k s) := by
    intro r t h
    funext n
    have e := congrFun h (2*n+(1-k))
    have hn : (2*n+(1-k))%2 ≠ k := by omega
    have hd : (2*n+(1-k))/2 = n := by omega
    rw [build.eq_1, if_neg hn, build.eq_1, if_neg hn, hd] at e
    exact e
  by_contra! h
  have H (r : Play) : build k s r ∈ Set.range old := by
    apply h
    intro n hn
    rw [build.eq_1, if_pos hn]
  choose g hg using H
  apply (not_le_of_gt hT) (Cardinal.mk_le_of_injective (f := g) ?_)
  intro r t e
  apply inj
  rw [← hg r, ← hg t, e]

theorem OMA.solution : type_of% @OMA.S_mo_126592.main := by
  classical
  rintro ⟨M,hM,hdet⟩
  let D := (Cardinal.mk Play).ord.ToType
  have hc : Cardinal.mk D = Cardinal.mk Play := by simp [D, Cardinal.mk_toType]
  let e : D ≃ Play := Classical.choice (Cardinal.eq.mp hc)
  let k (d : D) := e d 0 % 2
  let s (d : D) : Strategy := fun l => e d (Encodable.encode l + 1)
  have onto (i : ℕ) (hi : i < 2) (t : Strategy) : ∃ d, k d = i ∧ s d = t := by
    let r : Play := fun n => match n with | 0 => i | m+1 => ((Encodable.decode (α := List ℕ) m).map t).getD 0
    obtain ⟨d, hd⟩ := e.surjective r
    refine ⟨d, ?_, ?_⟩
    · simp [k, hd, r, Nat.mod_eq_of_lt hi]
    · funext l
      simp [s, hd, r]
  have small (d : D) : Cardinal.mk (Set.Iio d) < Cardinal.mk Play := by
    apply lt_of_lt_of_eq (Cardinal.mk_Iio_lt d ?_) hc
    exact (congrArg Cardinal.ord hc).trans (Ordinal.type_toType _).symm
  let pick (d : D) (f : (b : D) → b < d → Play) := (fresh (k d) (Nat.mod_lt _ (by decide)) (s d) (fun b : Set.Iio d => f b b.property) (small d)).choose
  let p : D → Play := wellFounded_lt.fix pick
  have spec (d : D) : follows (k d) (s d) (p d) ∧ p d ∉ Set.range (fun b : Set.Iio d => p b) := by
    have eqn : p d = pick d (fun b _ => p b) := WellFounded.fix_eq _ _ _
    rw [eqn]
    exact (fresh (k d) (Nat.mod_lt _ (by decide)) (s d) (fun b : Set.Iio d => p b) (small d)).choose_spec
  have distinct (a b : D) (h : a < b) : p a ≠ p b := fun he => (spec b).2 ⟨⟨a,h⟩, he⟩
  have inj : Function.Injective p := by
    intro a b h
    rcases lt_trichotomy a b with hab|hab|hab
    · exact (distinct a b hab h).elim
    · exact hab
    · exact (distinct b a hab h.symm).elim
  let A : Set Play := {x | ∃ d, k d = 1 ∧ p d = x}
  rcases hdet A (fun x _ => hM x) with ⟨t, ht⟩ | ⟨t, ht⟩
  · obtain ⟨d, hk, hs⟩ := onto 0 (by decide) t
    have hf := (spec d).1
    rw [hk, hs] at hf
    rcases ht _ hf with ⟨b,hb,he⟩ | hbad
    · have := inj he
      subst b
      omega
    · exact hbad.2 (hM _)
  · obtain ⟨d, hk, hs⟩ := onto 1 (by decide) t
    have hf := (spec d).1
    rw [hk, hs] at hf
    exact ht _ hf (Or.inl ⟨d,hk,rfl⟩)
