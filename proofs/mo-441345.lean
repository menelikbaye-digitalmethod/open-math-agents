import OMAStatements.S_mo_441345
import Mathlib

namespace OMA.P_mo_441345

open OMA.S_mo_441345

private theorem fromProducts {G : Type*} [Nonempty G] (p : List G → G)
    (h : HasGroupProducts p) :
    ∃ group : Group G,
      letI : Group G := group
      ∀ xs : List G, xs ≠ [] → p xs = xs.prod := by
  classical
  obtain ⟨hblock, hslot⟩ := h
  let : Mul G := ⟨fun a b => p [a, b]⟩
  have assoc (a b c : G) : (a * b) * c = a * (b * c) := by
    change p [p [a, b], c] = p [a, p [b, c]]
    have hl : p [a, b, c] = p [p [a, b], c] :=
      hblock [] [a, b] [c] (by simp)
    have hr : p [a, b, c] = p [a, p [b, c]] :=
      hblock [a] [b, c] [] (by simp)
    exact hl.symm.trans hr
  have hsingle (a : G) : p [a] = a := by
    have heq : p [a, a] = p [p [a], a] :=
      hblock [] [a] [a] (by simp)
    exact (hslot [] [a] (p [a, a]) (by simp)).unique heq.symm rfl
  let a : G := Classical.choice ‹Nonempty G›
  have existsIdentity : ∃ e : G, e * a = a :=
    (hslot [] [a] a (by simp)).exists
  let e := Classical.choose existsIdentity
  let : One G := ⟨e⟩
  have one_a : (1 : G) * a = a := Classical.choose_spec existsIdentity
  have one_left (b : G) : 1 * b = b := by
    have hs : ∃ x : G, a * x = b := (hslot [a] [] b (by simp)).exists
    obtain ⟨x, rfl⟩ := hs
    rw [← assoc, one_a]
  have existsInverse (b : G) : ∃ x : G, x * b = 1 :=
    (hslot [] [b] 1 (by simp)).exists
  let : Inv G := ⟨fun b => Classical.choose (existsInverse b)⟩
  let group : Group G :=
    Group.ofLeftAxioms assoc one_left (fun b => Classical.choose_spec (existsInverse b))
  refine ⟨group, ?_⟩
  let : Group G := group
  change ∀ xs : List G, xs ≠ [] → p xs = xs.prod
  intro xs
  induction xs with
  | nil => simp
  | cons a as ih =>
    intro _
    cases as with
    | nil => simpa only [List.prod_cons, List.prod_nil, mul_one] using hsingle a
    | cons b bs =>
      have hstep : p (a :: b :: bs) = p [a, p (b :: bs)] := by
        simpa using hblock [a] (b :: bs) [] (by simp)
      rw [hstep, ih (by simp), List.prod_cons]
      rfl

private theorem ofGroup {G : Type*} [Group G] (p : List G → G)
    (hp : ∀ xs : List G, xs ≠ [] → p xs = xs.prod) : HasGroupProducts p := by
  constructor
  · intro left block right hb
    rw [hp _ (by simp [hb]), hp _ (by simp), hp _ hb]
    simp [List.prod_append]
  · intro left right target _
    have hproduct (x : G) : p (left ++ x :: right) = left.prod * x * right.prod := by
      rw [hp _ (by simp), List.prod_append, List.prod_cons, mul_assoc]
    refine ⟨left.prod⁻¹ * target * right.prod⁻¹, ?_, ?_⟩
    · change p (left ++ (left.prod⁻¹ * target * right.prod⁻¹) :: right) = target
      rw [hproduct]
      group
    · intro x hx
      change p (left ++ x :: right) = target at hx
      rw [hproduct] at hx
      calc
        x = left.prod⁻¹ * (left.prod * x * right.prod) * right.prod⁻¹ := by group
        _ = _ := by rw [hx]

end OMA.P_mo_441345

theorem OMA.solution : type_of% @OMA.S_mo_441345.main := by
  intro G hG p
  constructor
  · exact OMA.P_mo_441345.fromProducts p
  · rintro ⟨group, hp⟩
    let : Group G := group
    exact OMA.P_mo_441345.ofGroup p hp
