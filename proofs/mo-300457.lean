import OMAStatements.S_mo_300457
import Mathlib

namespace OMA.P_mo_300457

open OMA.S_mo_300457

universe u

/-- `C τ c x`: `c` is a child of `x`. -/
def C {A : Type u} (τ : RTree A) (c x : A) : Prop :=
  ∃ hc : c ≠ τ.root, τ.parent ⟨c, hc⟩ = x

lemma reach' {A : Type u} (τ : RTree A) (x : A) : ∃ n : ℕ, τ.step^[n] x = τ.root :=
  τ.reach x

/-- The parent relation is well-founded. -/
lemma acc_parent {A : Type u} (τ : RTree A) (x : A) : Acc (fun y x => C τ x y) x := by
  obtain ⟨n, hn⟩ := reach' τ x
  induction n generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hn
    subst hn
    exact Acc.intro _ (fun y ⟨hc, _⟩ => absurd rfl hc)
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    have hs := ih _ hn
    refine Acc.intro _ (fun y ⟨hc, hy⟩ => ?_)
    have : τ.step x = y := by
      simp only [RTree.step, dif_neg hc, hy]
    rw [← this]
    exact hs

/-- If the root is accessible for the child relation, every vertex is. -/
lemma acc_all {A : Type u} (τ : RTree A) (h : Acc (C τ) τ.root) (x : A) : Acc (C τ) x := by
  obtain ⟨n, hn⟩ := reach' τ x
  induction n generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hn
    subst hn
    exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    have hs := ih _ hn
    by_cases hx : x = τ.root
    · subst hx; exact h
    · have : C τ x (τ.step x) := ⟨hx, by simp only [RTree.step, dif_neg hx]⟩
      exact hs.inv this

lemma build {A B : Type u} (τ : RTree A) (θ : RTree B) (P : A → B → Prop)
    (h0 : P τ.root θ.root)
    (hstep : ∀ (x : A) (hx : x ≠ τ.root) (b : B), P (τ.parent ⟨x, hx⟩) b →
      ∃ (b' : B) (hb : b' ≠ θ.root), θ.parent ⟨b', hb⟩ = b ∧ P x b') :
    Embeds τ θ := by
  classical
  have wf : WellFounded (fun y x => C τ x y) := ⟨acc_parent τ⟩
  let F : ∀ x : A, (∀ y : A, C τ x y → {b : B // P y b}) → {b : B // P x b} :=
    fun x ih =>
      if hx : x = τ.root then ⟨θ.root, hx ▸ h0⟩ else
        ⟨Classical.choose (hstep x hx _ (ih (τ.parent ⟨x, hx⟩) ⟨hx, rfl⟩).2),
         (Classical.choose_spec (Classical.choose_spec
           (hstep x hx _ (ih (τ.parent ⟨x, hx⟩) ⟨hx, rfl⟩).2))).2⟩
  let H : ∀ x : A, {b : B // P x b} := wf.fix F
  have hH : ∀ x, H x = F x (fun y _ => H y) := fun x => wf.fix_eq F x
  refine ⟨fun x => (H x).1, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      subst hx
      show (H τ.root).1 = θ.root
      rw [hH]
      simp only [F, dif_pos rfl]
    · intro hb
      by_contra hx
      change (H x).1 = θ.root at hb
      rw [hH] at hb
      simp only [F, dif_neg hx] at hb
      exact (Classical.choose (Classical.choose_spec
        (hstep x hx _ (H (τ.parent ⟨x, hx⟩)).2))) hb
  · intro x hx hy
    have e := hH x
    have key := (Classical.choose_spec (Classical.choose_spec
      (hstep x hx _ (H (τ.parent ⟨x, hx⟩)).2))).1
    have e2 : (H x).1 = Classical.choose (hstep x hx _ (H (τ.parent ⟨x, hx⟩)).2) := by
      rw [e]; simp only [F, dif_neg hx]
    show (H (τ.parent ⟨x, hx⟩)).1 = θ.parent ⟨(H x).1, hy⟩
    simp only [← e2] at key
    exact key.symm

/-- Every tree embeds into a tree with an infinite branch (a non-accessible vertex). -/
lemma into_divine {A B : Type u} (τ : RTree A) (θ : RTree B)
    (hθ : ¬ WellFounded (C θ)) : Embeds τ θ := by
  have h0 : ¬ Acc (C θ) θ.root := fun h => hθ ⟨acc_all θ h⟩
  refine build τ θ (fun _ b => ¬ Acc (C θ) b) h0 ?_
  intro x hx b hb
  by_contra hne
  push Not at hne
  apply hb
  refine Acc.intro _ (fun b' ⟨hb', he⟩ => ?_)
  by_contra hna
  exact hna (hne b' hb' he)

lemma by_rank {A B : Type u} (τ : RTree A) (θ : RTree B)
    (hτ : WellFounded (C τ)) (hθ : WellFounded (C θ))
    (hle : (hτ.apply τ.root).rank ≤ (hθ.apply θ.root).rank) : Embeds τ θ := by
  refine build τ θ (fun x b => (hτ.apply x).rank ≤ (hθ.apply b).rank) hle ?_
  intro x hx b hb
  have hlt : (hτ.apply x).rank < (hθ.apply b).rank :=
    lt_of_lt_of_le (Acc.rank_lt_of_rel (hτ.apply _) ⟨hx, rfl⟩) hb
  by_contra hne
  push Not at hne
  have : (hθ.apply b).rank ≤ (hτ.apply x).rank := by
    rw [Acc.rank_eq]
    apply Ordinal.iSup_le
    intro c
    obtain ⟨c, hc', he⟩ := c
    exact Order.succ_le_of_lt (hne c hc' he)
  exact absurd hlt (not_lt.mpr this)

theorem total {A B : Type u} (τ : RTree A) (θ : RTree B) : Embeds τ θ ∨ Embeds θ τ := by
  by_cases hθ : WellFounded (C θ)
  · by_cases hτ : WellFounded (C τ)
    · rcases le_total (hτ.apply τ.root).rank (hθ.apply θ.root).rank with h | h
      · exact Or.inl (by_rank τ θ hτ hθ h)
      · exact Or.inr (by_rank θ τ hθ hτ h)
    · exact Or.inr (into_divine θ τ hτ)
  · exact Or.inl (into_divine τ θ hθ)

end OMA.P_mo_300457

theorem OMA.solution : type_of% @OMA.S_mo_300457.main := fun τ θ => OMA.P_mo_300457.total τ θ
