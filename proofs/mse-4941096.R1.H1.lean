import OMAReductions.R_mse_4941096_R1
import Mathlib

/-! Every bounded-step strongly connected digraph on the integer line has a positive injective directed ray. A last-exit argument preserves unbounded reachable endpoints when appending a fresh vertex. This is the finite-branching compactness step of Archr’s reduction. -/

namespace PositiveRay
open OMA.S_mse_4941096
open Relation

private def walk (out : ℤ → Finset ℤ) (A : Set ℤ) :=
  ReflTransGen (fun x y => y ∈ out x ∧ y ∈ A)

private def large (out : ℤ → Finset ℤ) (A : Set ℤ) (x : ℤ) : Prop :=
  ∀ B : ℤ, ∃ z > B, walk out A x z

private theorem finite_choice {s : Finset ℤ} {P : ℤ → ℤ → Prop}
    (h : ∀ B : ℤ, ∃ z > B, ∃ x ∈ s, P x z) :
    ∃ x ∈ s, ∀ B : ℤ, ∃ z > B, P x z := by
  classical
  by_contra! hn
  choose! bound hb using hn
  obtain ⟨B,hB⟩ := (s.finite_toSet.image bound).bddAbove
  obtain ⟨z,hz,x,hx,hxz⟩ := h B
  have le := hB (Set.mem_image_of_mem bound (show x ∈ (s : Set ℤ) from hx))
  exact hb x hx z (by omega) hxz

private theorem initial {out : ℤ → Finset ℤ} (h : exampleGraph out) :
    ∃ x : ℤ, 0 < x ∧ large out (Set.Ioi 0) x := by
  classical
  obtain ⟨_,_,conn,⟨W,hw⟩,_⟩ := h
  let s := Finset.Icc (1 : ℤ) (W : ℤ)
  have last {z : ℤ} (w : ReflTransGen (fun x y => y ∈ out x) 0 z) :
      0 < z → ∃ x ∈ s, walk out (Set.Ioi 0) x z := by
    induction w with
    | refl => omega
    | @tail u v _ e ih =>
      intro hv
      by_cases hu : 0 < u
      · obtain ⟨x,hx,m⟩ := ih hu
        exact ⟨x,hx,m.tail ⟨e,hv⟩⟩
      · have := (hw _ _ e).2
        exact ⟨v,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,.refl⟩
  obtain ⟨x,hx,hlarge⟩ := finite_choice (s:=s) (P:=walk out (Set.Ioi 0))
    (fun B => ⟨max B 0 + 1,by omega,last (conn _ _) (by omega)⟩)
  exact ⟨x,(Finset.mem_Icc.mp hx).1,hlarge⟩

private def allowed (ban : Finset ℤ) := {z : ℤ | 0 < z ∧ z ∉ ban}

private theorem extend {out : ℤ → Finset ℤ} {ban : Finset ℤ} {x : ℤ}
    (h : large out (allowed ban) x) : ∃ y ∈ out x,
      y ∈ allowed (insert x ban) ∧ large out (allowed (insert x ban)) y := by
  classical
  let A := allowed (insert x ban)
  let s := (out x).filter (· ∈ A)
  have last {z : ℤ} (w : walk out (allowed ban) x z) :
      z ≠ x → ∃ y ∈ s, walk out A y z := by
    induction w with
    | refl => simp
    | @tail u v _ e ih =>
      intro hv
      have hvA : v ∈ A := ⟨e.2.1,by simpa [Finset.mem_insert, hv] using e.2.2⟩
      by_cases hu : u = x
      · subst u
        exact ⟨v,Finset.mem_filter.mpr ⟨e.1,hvA⟩,.refl⟩
      · obtain ⟨y,hy,m⟩ := ih hu
        exact ⟨y,hy,m.tail ⟨e.1,hvA⟩⟩
  obtain ⟨y,hy,hylarge⟩ := finite_choice (s:=s) (P:=walk out A) (fun B => by
    obtain ⟨z,hz,m⟩ := h (max B x)
    exact ⟨z,by omega,last m (by omega)⟩)
  exact ⟨y,(Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2,hylarge⟩

private structure State (out : ℤ → Finset ℤ) where
  ban : Finset ℤ
  x : ℤ
  good : x ∈ allowed ban
  many : large out (allowed ban) x

private noncomputable def step {out : ℤ → Finset ℤ} (a : State out) : State out :=
  let h := extend a.many
  ⟨insert a.x a.ban,h.choose,h.choose_spec.2.1,h.choose_spec.2.2⟩

theorem positive_ray (out : ℤ → Finset ℤ) (h : exampleGraph out) :
    ∃ f : ℕ → ℤ, Function.Injective f ∧ (∀ i, f (i+1) ∈ out (f i)) ∧ ∀ i, 0 < f i := by
  classical
  obtain ⟨x,hx,hh⟩ := initial h
  have he : allowed ∅ = Set.Ioi 0 := by ext; simp [allowed]
  let a : State out := ⟨∅,x,⟨hx,by simp⟩,he ▸ hh⟩
  let states (n : ℕ) := Nat.rec (motive := fun _ => State out) a (fun _ prev => step prev) n
  have old {i j : ℕ} (lt : i < j) : (states i).x ∈ (states j).ban := by
    induction j with
    | zero => omega
    | succ j ih =>
      change (states i).x ∈ insert (states j).x (states j).ban
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with hlt | rfl
      · exact Finset.mem_insert_of_mem (ih hlt)
      · exact Finset.mem_insert_self ..
  refine ⟨fun n => (states n).x,?_,fun i => (extend (states i).many).choose_spec.1,
    fun i => (states i).good.1⟩
  intro i j hEq
  change (states i).x = (states j).x at hEq
  by_contra hne
  rcases lt_or_gt_of_ne hne with lt | gt
  · exact (states j).good.2 (hEq ▸ old lt)
  · exact (states i).good.2 (hEq.symm ▸ old gt)

end PositiveRay

theorem OMA.solution : OMA.R_mse_4941096_R1.H1 := PositiveRay.positive_ray
