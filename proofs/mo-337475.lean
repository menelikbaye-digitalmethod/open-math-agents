import OMAStatements.S_mo_337475
import Mathlib

open Encodable

namespace OMA.P337475

def allSome (l : List (Option ℕ)) : Option (List ℕ) :=
  l.foldr (fun o acc => o.bind (fun x => acc.map (fun r => x :: r))) (some [])

theorem allSome_map_some : ∀ v : List ℕ, allSome (v.map some) = some v
  | [] => rfl
  | a :: v => by
    have := allSome_map_some v
    simp only [allSome, List.map_cons, List.foldr_cons] at this ⊢
    rw [this]; rfl

theorem allSome_eq_some : ∀ (l : List (Option ℕ)) (v : List ℕ), allSome l = some v → l = v.map some
  | [], v, h => by
    simp [allSome] at h; subst h; rfl
  | o :: l, v, h => by
    simp only [allSome, List.foldr_cons] at h
    cases o with
    | none => simp at h
    | some x =>
      simp only [Option.bind_some] at h
      cases hl : allSome l with
      | none =>
        simp only [allSome] at hl
        rw [hl] at h; simp at h
      | some r =>
        simp only [allSome] at hl
        rw [hl] at h
        simp at h
        subst h
        have := allSome_eq_some l r (by simpa [allSome] using hl)
        simp [this]

variable {n : ℕ} (arity : Fin n → ℕ) (f : (i : Fin n) → (Fin (arity i) → ℕ) → ℕ)

def G (i : Fin n) (vals : List ℕ) : Option ℕ :=
  if vals.length = arity i then some (f i (fun j => vals.getD j 0)) else none

def body (h : List (Option ℕ)) (k : ℕ) : Option ℕ :=
  (decode₂ (Fin n) k.unpair.1).bind (fun i =>
    (decode₂ (List ℕ) k.unpair.2).bind (fun l =>
      (allSome (l.map (fun c => h.getD c none))).bind (fun vals => G arity f i vals)))

def step (h : List (Option ℕ)) : Option ℕ :=
  Nat.casesOn (motive := fun _ => Option ℕ) h.length (some 0) (fun k => body arity f h k)

def hist : ℕ → List (Option ℕ)
  | 0 => []
  | m + 1 => hist m ++ [step arity f (hist m)]

def F (m : ℕ) : Option ℕ := step arity f (hist arity f m)

theorem hist_eq : ∀ m, hist arity f m = (List.range m).map (F arity f)
  | 0 => rfl
  | m + 1 => by
    rw [hist, hist_eq m, List.range_succ, List.map_append]
    simp [F, hist_eq m]

theorem F_zero : F arity f 0 = some 0 := rfl

theorem F_succ (k : ℕ) : F arity f (k + 1) = body arity f ((List.range (k + 1)).map (F arity f)) k := by
  have h1 : F arity f (k + 1) = step arity f ((List.range (k + 1)).map (F arity f)) := by
    rw [F, hist_eq]
  rw [h1, step]
  simp

end OMA.P337475

namespace OMA.P337475
open Encodable

theorem allSome_primrec : Primrec allSome := by
  unfold allSome
  refine Primrec.list_foldr (f := fun l : List (Option ℕ) => l) (g := fun _ => (some [] : Option (List ℕ)))
    (h := fun _ p => p.1.bind (fun x => p.2.map (fun r => x :: r))) Primrec.id (Primrec.const _) ?_
  refine Primrec.option_bind (Primrec.fst.comp Primrec.snd) ?_
  refine Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) ?_
  exact (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

variable {n : ℕ} (arity : Fin n → ℕ) (f : (i : Fin n) → (Fin (arity i) → ℕ) → ℕ)

theorem G_primrec (hf : ∀ i, Primrec (f i)) (i : Fin n) : Primrec (G arity f i) := by
  unfold G
  refine Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.list_length (Primrec.const _)) ?_ (Primrec.const none)
  refine Primrec.option_some.comp ((hf i).comp ?_)
  refine Primrec.fin_curry.2 ?_
  exact (Primrec.list_getD 0).comp Primrec.fst (Primrec.fin_val.comp Primrec.snd)

theorem G2_primrec (hf : ∀ i, Primrec (f i)) : Primrec₂ (G arity f) :=
  Primrec.fin_curry₁.2 (G_primrec arity f hf)

theorem body_primrec (hf : ∀ i, Primrec (f i)) : Primrec₂ (body arity f) := by
  unfold body
  refine Primrec.option_bind (Primrec.decode₂.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))) ?_
  refine Primrec.option_bind (Primrec.decode₂.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))) ?_
  refine Primrec.option_bind (allSome_primrec.comp (Primrec.list_map Primrec.snd ?_)) ?_
  · exact (Primrec.list_getD none).comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd
  · exact (G2_primrec arity f hf).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd

theorem step_primrec (hf : ∀ i, Primrec (f i)) : Primrec (step arity f) := by
  unfold step
  exact Primrec.nat_casesOn Primrec.list_length (Primrec.const _) (body_primrec arity f hf)

theorem F_primrec (hf : ∀ i, Primrec (f i)) : Primrec (F arity f) := by
  have h2 : Primrec₂ (fun (_ : Unit) m => F arity f m) :=
    Primrec.nat_strong_rec (fun _ m => F arity f m) (g := fun _ h => some (step arity f h))
      (Primrec.option_some.comp ((step_primrec arity f hf).comp Primrec.snd))
      (by intro a m; show some (step arity f ((List.range m).map (F arity f))) = some (F arity f m); rw [F, hist_eq])
  exact h2.comp (Primrec.const ()) Primrec.id

end OMA.P337475

namespace OMA.P337475
open Encodable OMA.S_mo_337475

theorem lt_encode : ∀ (L : List ℕ), ∀ x ∈ L, x < encode L
  | [], x, hx => by simp at hx
  | a :: L, x, hx => by
    rw [encode_list_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · have := Nat.left_le_pair (encode x) (encode L)
      simp only [Encodable.encode_nat] at this ⊢
      omega
    · have h1 := lt_encode L x hx
      have h2 := Nat.right_le_pair (encode a) (encode L)
      omega

theorem fin_encode {n : ℕ} (i : Fin n) : encode i = i.1 := rfl

variable {n : ℕ} {arity : Fin n → ℕ} (f : (i : Fin n) → (Fin (arity i) → ℕ) → ℕ)

theorem getD_range (k c : ℕ) (hc : c < k + 1) :
    ((List.range (k + 1)).map (F arity f)).getD c none = F arity f c := by
  simp [List.getD_eq_getElem?_getD, hc]

theorem F_godel : ∀ t : Term arity, F arity f (godel t) = some (eval f t)
  | .zero => rfl
  | .app i args => by
    have ih : ∀ j, F arity f (godel (args j)) = some (eval f (args j)) := fun j => F_godel (args j)
    rw [godel, F_succ, body]
    simp only [Nat.unpair_pair]
    rw [← fin_encode i, encodek₂, Option.bind_some, encodek₂, Option.bind_some]
    have hmap : (List.ofFn fun j => godel (args j)).map
        (fun c => ((List.range (Nat.pair (encode i) (encode (List.ofFn fun j => godel (args j))) + 1)).map
          (F arity f)).getD c none) = (List.ofFn fun j => eval f (args j)).map some := by
      rw [List.map_ofFn, List.map_ofFn]
      congr 1
      funext j
      simp only [Function.comp]
      rw [getD_range f _ _ ?_, ih]
      have h1 := lt_encode (List.ofFn fun j => godel (args j)) (godel (args j)) (by simp)
      have h2 := Nat.right_le_pair (encode i) (encode (List.ofFn fun j => godel (args j)))
      omega
    rw [hmap, allSome_map_some, Option.bind_some, G]
    simp [eval]

theorem F_none : ∀ m v, F arity f m = some v → ∃ t : Term arity, godel t = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro v hv
    cases m with
    | zero => exact ⟨.zero, rfl⟩
    | succ k =>
      rw [F_succ, body] at hv
      simp only [Option.bind_eq_some_iff] at hv
      obtain ⟨i, hi, L, hL, vals, hvals, hG⟩ := hv
      replace hi : encode i = k.unpair.1 := Encodable.mem_decode₂.1 hi
      replace hL : encode L = k.unpair.2 := Encodable.mem_decode₂.1 hL
      have hG' : vals.length = arity i := by
        unfold G at hG
        split_ifs at hG with h
        · exact h
      have hmap := allSome_eq_some _ _ hvals
      have hlenL : L.length = arity i := by
        have := congrArg List.length hmap
        simp at this
        omega
      have hltk : ∀ c ∈ L, c < k + 1 := by
        intro c hc
        have h1 := lt_encode L c hc
        have h2 := Nat.unpair_right_le k
        omega
      have hex : ∀ c ∈ L, ∃ t : Term arity, godel t = c := by
        intro c hc
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
        have hm := congrArg (fun l => l[idx]?) hmap
        simp only [List.getElem?_map] at hm
        rw [List.getElem?_eq_getElem hidx] at hm
        simp only [Option.map_some] at hm
        rw [getD_range f _ _ (hltk _ hc)] at hm
        have hidx2 : idx < vals.length := by
          have := congrArg List.length hmap
          simp at this
          omega
        rw [List.getElem?_eq_getElem hidx2] at hm
        simp only [Option.map_some, Option.some.injEq] at hm
        exact IH _ (hltk _ hc) _ hm
      let args : Fin (arity i) → Term arity := fun j =>
        Classical.choose (hex (L[j.1]'(by omega)) (List.getElem_mem _))
      have hargs : ∀ j, godel (args j) = L[j.1]'(by omega) := fun j =>
        Classical.choose_spec (hex (L[j.1]'(by omega)) (List.getElem_mem _))
      refine ⟨.app i args, ?_⟩
      have hofn : (List.ofFn fun j => godel (args j)) = L := by
        apply List.ext_getElem
        · simp [hlenL]
        · intro idx h1 h2
          simp [hargs]
      rw [godel, hofn, hL, ← fin_encode i, hi]
      simp

end OMA.P337475

theorem OMA.solution : type_of% @OMA.S_mo_337475.main := by
  intro n arity f hf
  refine ⟨fun m => (OMA.P337475.F arity f m).getD 0, ?_, ?_, ?_⟩
  · exact Primrec.nat_iff.1 (Primrec.option_getD.comp (OMA.P337475.F_primrec arity f hf) (Primrec.const 0))
  · intro t
    simp [OMA.P337475.F_godel]
  · intro m hm
    cases h : OMA.P337475.F arity f m with
    | none => simp [h]
    | some v =>
      obtain ⟨t, ht⟩ := OMA.P337475.F_none f m v h
      exact absurd ht (hm t)
