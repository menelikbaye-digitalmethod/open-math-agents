import OMAStatements.S_oeis_a005333
import Mathlib


namespace OMA.S_oeis_a005333

open Relation

theorem left_path {n : ℕ} (D : Matrix n) (a : Fin n) (v : Fin n ⊕ Fin n)
    (h : ReflTransGen (incidence D).Adj (Sum.inl a) v) :
    match v with
    | .inl b => ReflTransGen (commonOut D) a b
    | .inr b => ∃ x, ReflTransGen (commonOut D) a x ∧ D x b = true := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail v w hpath hedge ih =>
    cases v with
    | inl x =>
      cases w with
      | inl y => simp [incidence] at hedge
      | inr y => exact ⟨x, ih, hedge⟩
    | inr y =>
      cases w with
      | inl z =>
        obtain ⟨x,hx,hxy⟩ := ih
        exact hx.tail ⟨y,hxy,hedge⟩
      | inr z => simp [incidence] at hedge

theorem right_path {n : ℕ} (D : Matrix n) (a : Fin n) (v : Fin n ⊕ Fin n)
    (h : ReflTransGen (incidence D).Adj (Sum.inr a) v) :
    match v with
    | .inr b => ReflTransGen (commonIn D) a b
    | .inl b => ∃ x, ReflTransGen (commonIn D) a x ∧ D b x = true := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail v w hpath hedge ih =>
    cases v with
    | inl x =>
      cases w with
      | inl y => simp [incidence] at hedge
      | inr y =>
        obtain ⟨z,hz,hxz⟩ := ih
        exact hz.tail ⟨x,hxz,hedge⟩
    | inr x =>
      cases w with
      | inl y => exact ⟨x, ih, hedge⟩
      | inr y => simp [incidence] at hedge

theorem lift_out {n : ℕ} (D : Matrix n) {a b : Fin n} (h : ReflTransGen (commonOut D) a b) :
    ReflTransGen (incidence D).Adj (Sum.inl a) (Sum.inl b) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail a b hpath hedge ih =>
    obtain ⟨z,ha,hb⟩ := hedge
    have e1 : (incidence D).Adj (Sum.inl a) (Sum.inr z) := ha
    have e2 : (incidence D).Adj (Sum.inr z) (Sum.inl b) := hb
    exact (ih.tail e1).tail e2

theorem lift_in {n : ℕ} (D : Matrix n) {a b : Fin n} (h : ReflTransGen (commonIn D) a b) :
    ReflTransGen (incidence D).Adj (Sum.inr a) (Sum.inr b) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail a b hpath hedge ih =>
    obtain ⟨z,ha,hb⟩ := hedge
    have e1 : (incidence D).Adj (Sum.inr a) (Sum.inl z) := ha
    have e2 : (incidence D).Adj (Sum.inl z) (Sum.inr b) := hb
    exact (ih.tail e1).tail e2

theorem neighbor {n : ℕ} (hn : 1 < n) (D : Matrix n) (h : stronglyConnected (commonOut D))
    (x : Fin n) : ∃ y, D x y = true := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let y : Fin n := if x = z0 then z1 else z0
  have hne : x ≠ y := by
    dsimp [y]
    by_cases hx : x = z0
    · simp only [hx, if_true]
      intro he
      have := congrArg Fin.val he
      dsimp [z0,z1] at this
      omega
    · simp [hx]
  have hp := h x y
  rcases hp.cases_head with he | ⟨z,hz,_⟩
  · exact (hne he).elim
  · obtain ⟨v,hv,_⟩ := hz
    exact ⟨v,hv⟩

theorem equivalent {n : ℕ} (hn : 1 < n) (D : Matrix n) :
    (incidence D).Connected ↔ stronglyConnected (commonOut D) ∧ stronglyConnected (commonIn D) := by
  constructor
  · intro hc
    constructor <;> intro x y
    · exact left_path D x (Sum.inl y) ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (hc.preconnected _ _))
    · exact right_path D x (Sum.inr y) ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (hc.preconnected _ _))
  · rintro ⟨ho,hi⟩
    apply (SimpleGraph.connected_iff _).2
    constructor
    · intro x y
      apply (SimpleGraph.reachable_iff_reflTransGen _ _).2
      cases x with
      | inl x =>
        cases y with
        | inl y => exact lift_out D (ho x y)
        | inr y =>
          obtain ⟨z,hz⟩ := neighbor hn D ho x
          have edge : (incidence D).Adj (Sum.inl x) (Sum.inr z) := hz
          exact (ReflTransGen.single edge).trans (lift_in D (hi z y))
      | inr x =>
        cases y with
        | inl y =>
          obtain ⟨z,hz⟩ := neighbor hn D ho y
          have edge : (incidence D).Adj (Sum.inl y) (Sum.inr z) := hz
          have h := (ReflTransGen.single edge).trans (lift_in D (hi z x))
          have hs := Relation.ReflTransGen.swap _ _ h
          exact Relation.ReflTransGen.mono (fun _ _ hxy => SimpleGraph.Adj.symm hxy) _ _ hs
        | inr y => exact lift_in D (hi x y)
    · exact ⟨Sum.inl ⟨0, by omega⟩⟩

theorem main_aux (n : ℕ) (hn : 1 < n) :
    Nat.card {D : Matrix n // (incidence D).Connected} =
      Nat.card {D : Matrix n // stronglyConnected (commonOut D) ∧ stronglyConnected (commonIn D)} := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (equivalent hn)
end OMA.S_oeis_a005333

theorem OMA.solution : type_of% @OMA.S_oeis_a005333.main := OMA.S_oeis_a005333.main_aux