import OMAStatements.S_mo_231960
import Mathlib
namespace OMA.S_mo_231960
variable {V W : Type} [DecidableEq V] [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
private def search (vs : List V) (e : V → V → Option W) (T : W) : Nat → List V → V → W → List (V × List V × W)
| n, seen, x, a => if a < T then (x,[],a) :: (match n with
  | 0 => []
  | k+1 => vs.flatMap fun y => if y ∈ seen then [] else match e x y with
    | none => []
    | some b => (search vs e T k (y::seen) y (a+b)).map fun (z,p,d) => (z,y::p,d)) else []
private theorem spec (vs : List V) (hv : ∀ y, y ∈ vs) (e : V → V → Option W) (he : ∀ x y b, e x y = some b → 0 ≤ b) (T : W) (n : Nat) (seen : List V) (x z : V) (a d : W) (p : List V) : (z,p,d) ∈ search vs e T n seen x a ↔ ∃ b, Route e seen x z p b ∧ d = a+b ∧ d < T ∧ p.length ≤ n := by
  have pos : ∀ {l u v q c}, Route e l u v q c → 0 ≤ c := by
    intro l u v q c h; induction h with
    | stop => exact le_rfl
    | step _ h _ ih => exact add_nonneg (he _ _ _ h) ih
  induction n generalizing seen x z a d p with
  | zero =>
    rw [search]; split <;> rename_i h
    · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]; constructor
      · rintro ⟨rfl,rfl,rfl⟩; exact ⟨0,.stop,by simp,h,by simp⟩
      · rintro ⟨b,r,rfl,_,hp⟩; cases r <;> simp_all
    · simp only [List.not_mem_nil,false_iff]; rintro ⟨b,r,rfl,hd,_⟩; exact h ((le_add_of_nonneg_right (pos r)).trans_lt hd)
  | succ n ih =>
    rw [search]; split <;> rename_i h
    · simp only [List.mem_cons,List.mem_flatMap]; constructor
      · rintro (hh|⟨y,_,hh⟩)
        · cases hh; exact ⟨0,.stop,by simp,h,by simp⟩
        · by_cases hy : y ∈ seen
          · simp [hy] at hh
          cases hb : e x y with
          | none => simp [hy,hb] at hh
          | some b =>
            simp only [if_neg hy,hb,List.mem_map] at hh
            obtain ⟨⟨v,q,c⟩,hm,eq⟩ := hh; cases eq
            obtain ⟨f,r,rfl,lt,len⟩ := (ih ..).mp hm
            exact ⟨b+f,.step hy hb r,add_assoc ..,lt,by simpa using len⟩
      · rintro ⟨b,r,rfl,lt,len⟩; cases r with
        | stop => simp
        | @step _ _ y _ q f g hy hf r =>
          right; refine ⟨y,hv y,?_⟩; simp only [if_neg hy,hf,List.mem_map]; refine ⟨(_,q,(a+f)+g), (ih ..).mpr ⟨g,r,rfl,by simpa [add_assoc] using lt,by simpa using len⟩,by simp [add_assoc]⟩
    · simp only [List.not_mem_nil,false_iff]; rintro ⟨b,r,rfl,hd,_⟩; exact h ((le_add_of_nonneg_right (pos r)).trans_lt hd)
private def best : List (List V × W) → Option (List V × W)
| [] => none
| u::us => match best us with | none => some u | some v => if u.2 ≤ v.2 then some u else some v
private theorem bestSpec (l : List (List V × W)) : (best l = none ↔ l = []) ∧ ∀ u, best l = some u → u ∈ l ∧ ∀ v ∈ l, u.2 ≤ v.2 := by
  induction l with
  | nil => simp [best]
  | cons x xs ih =>
    cases hb : best xs with
    | none => have := ih.1.mp hb; subst xs; simp [best]
    | some y =>
      obtain ⟨hy,hm⟩ := ih.2 y hb
      simp only [best,hb]; split <;> rename_i h <;> simp_all [List.mem_cons] <;> grind
end OMA.S_mo_231960
open OMA.S_mo_231960 in
theorem OMA.solution : type_of% @OMA.S_mo_231960.main := by
  intro n W _ _ _
  let vs := List.finRange n
  let candidates := fun (e : Fin n → Fin n → Option W) T s (t : Fin n) => (search vs e T n [s] s 0).filterMap fun (z,p,d) => if z = t then some (p,d) else none
  refine ⟨fun e T s t => best (candidates e T s t), ?_⟩
  intro e T _ he s t
  have mem (p : List (Fin n)) (d : W) : (p,d) ∈ candidates e T s t ↔ Route e [s] s t p d ∧ d < T := by
    have bound {l x z q b} (r : Route e l x z q b) : l.Nodup → (q.reverse ++ l).Nodup := by
      induction r with
      | stop => simp
      | step h _ _ ih => simpa [List.append_assoc] using fun hl => ih (List.nodup_cons.mpr ⟨h,hl⟩)
    simp only [candidates,List.mem_filterMap]; constructor
    · rintro ⟨⟨z,q,b⟩,hm,h⟩; split at h <;> simp_all only [reduceCtorEq]; cases h; obtain ⟨c,r,eq,lt,_⟩ := (spec vs (by simp [vs]) e he T ..).mp hm; simp_all
    · rintro ⟨r,h⟩; refine ⟨(t,p,d),(spec vs (by simp [vs]) e he T ..).mpr ⟨d,r,by simp,h,?_⟩,by simp⟩
      have := (bound r (by simp)).length_le_card; simp at this; omega
  have bs := bestSpec (candidates e T s t)
  constructor
  · rw [bs.1]; constructor
    · rintro hn ⟨p,d,h⟩; have := (mem p d).mpr h; simp_all
    · intro h; cases hl : candidates e T s t with
      | nil => rfl
      | cons u us => exact False.elim (h ⟨u.1,u.2,(mem ..).mp (by rw [hl]; exact List.mem_cons_self)⟩)
  · intro p d h; obtain ⟨hm,hs⟩ := bs.2 _ h; obtain ⟨r,lt⟩ := (mem ..).mp hm; refine ⟨r,lt,?_⟩; intro q b rq; by_cases hb : b < T
    · exact hs (q,b) ((mem ..).mpr ⟨rq,hb⟩)
    · exact lt.le.trans (le_of_not_gt hb)
