import OMAStatements.S_mo_441979
import Mathlib
open OMA.S_mo_441979
universe u v
theorem OMA.solution : type_of% @OMA.S_mo_441979.main := by
  classical
  intro Sig ar K A
  constructor
  · intro H
    let I := Σ B : K, A.Carrier → B.val.Carrier
    let B : I → ChainAlgebra ar := fun i => i.1.val
    let E : Term ar A.Carrier → (∀ i : I, (B i).Carrier) := fun t i => eval (B i) i.2 t
    let S := Set.range E
    have congrE (s t : Term ar A.Carrier) (hst : E s = E t) : eval A id s = eval A id t := by
      apply H A.Carrier false s t _ id
      intro C hC ρ
      exact congrFun hst ⟨⟨C, hC⟩, ρ⟩
    let rep (x : S) : Term ar A.Carrier := Classical.choose x.property
    have hr (x : S) : E (rep x) = x.val := Classical.choose_spec x.property
    let hop (f : Sig) (x : Fin (ar f) → S) : (fun i => (B i).op f (fun j => (x j).val i)) ∈ S := by
      refine ⟨.app f (fun j => rep (x j)), ?_⟩
      funext i
      change (B i).op f (fun j => E (rep (x j)) i) = _
      congr 1
      funext j
      exact congrFun (hr (x j)) i
    let hmin (x y : S) : (fun i => min (x.val i) (y.val i)) ∈ S := by
      refine ⟨.meet (rep x) (rep y), ?_⟩
      funext i
      change min (E (rep x) i) (E (rep y) i) = _
      rw [hr, hr]
    let hmax (x y : S) : (fun i => max (x.val i) (y.val i)) ∈ S := by
      refine ⟨.join (rep x) (rep y), ?_⟩
      funext i
      change max (E (rep x) i) (E (rep y) i) = _
      rw [hr, hr]
    let h : S → A.Carrier := fun x => eval A id (rep x)
    have he (t : Term ar A.Carrier) (x : S) (hx : E t = x.val) : h x = eval A id t := congrE _ _ ((hr x).trans hx.symm)
    refine ⟨I, B, fun i => i.1.property, S, hop, hmin, hmax, h, ?_, ?_, ?_, ?_⟩
    · intro a
      exact ⟨⟨E (.var a), ⟨.var a, rfl⟩⟩, he (.var a) _ rfl⟩
    · intro f x
      refine he (.app f (fun j => rep (x j))) _ ?_
      funext i
      change (B i).op f (fun j => E (rep (x j)) i) = _
      congr 1
      funext j
      exact congrFun (hr (x j)) i
    · intro x y
      refine he (.meet (rep x) (rep y)) _ ?_
      funext i
      change min (E (rep x) i) (E (rep y) i) = _
      rw [hr, hr]
    · intro x y
      refine he (.join (rep x) (rep y)) _ ?_
      funext i
      change max (E (rep x) i) (E (rep y) i) = _
      rw [hr, hr]
  · rintro ⟨I, B, hB, S, hop, hmin, hmax, h, hs, hf, hm, hj⟩ X b s t H ρ
    let σ (x : X) : S := Classical.choose (hs (ρ x))
    have hσ (x : X) : h (σ x) = ρ x := Classical.choose_spec (hs (ρ x))
    let F : Term ar X → S := fun t => by
      induction t with
      | var x => exact σ x
      | app f ts ih => exact ⟨_, hop f ih⟩
      | meet s t si ti => exact ⟨_, hmin si ti⟩
      | join s t si ti => exact ⟨_, hmax si ti⟩
    have hF (t : Term ar X) : h (F t) = eval A ρ t := by
      induction t with
      | var x => exact hσ x
      | app f ts ih =>
        change h ⟨_, hop f (fun j => F (ts j))⟩ = _
        rw [hf]
        simp only [eval, ih]
      | meet s t si ti =>
        change h ⟨_, hmin (F s) (F t)⟩ = _
        rw [hm, si, ti]
        rfl
      | join s t si ti =>
        change h ⟨_, hmax (F s) (F t)⟩ = _
        rw [hj, si, ti]
        rfl
    have pF (t : Term ar X) (i : I) : (F t).val i = eval (B i) (fun x => (σ x).val i) t := by
      induction t with
      | var x => rfl
      | app f ts ih =>
        change (B i).op f (fun j => (F (ts j)).val i) = _
        simp only [eval, ih]
      | meet s t si ti =>
        change min ((F s).val i) ((F t).val i) = _
        simp only [eval, si, ti]
      | join s t si ti =>
        change max ((F s).val i) ((F t).val i) = _
        simp only [eval, si, ti]
    cases b with
    | false =>
      change eval A ρ s = eval A ρ t
      rw [← hF s, ← hF t]
      apply congrArg h
      apply Subtype.ext
      funext i
      rw [pF, pF]
      exact H (B i) (hB i) (fun x => (σ x).val i)
    | true =>
      change eval A ρ s ≤ eval A ρ t
      rw [← hF s, ← hF t, ← min_eq_left_iff, ← hm]
      apply congrArg h
      apply Subtype.ext
      funext i
      change min ((F s).val i) ((F t).val i) = (F s).val i
      rw [pF, pF]
      exact min_eq_left (H (B i) (hB i) (fun x => (σ x).val i))
