import OMAStatements.S_mo_416239
import Mathlib
open OMA.S_mo_416239
private abbrev underlying (x : C) : Finset ℕ := OrderDual.ofDual x.val
private lemma inc {x y : C} : x ≤ y ↔ underlying y ⊆ underlying x := Iff.rfl
private def obj (s : Finset ℕ) (h : s.card ≠ 1) : C := ⟨OrderDual.toDual s,h⟩
private def meet (a b : C) : C := obj (underlying a ∪ underlying b) (by
 intro h
 have ha := Finset.card_le_card (Finset.subset_union_left (s₂ := underlying b) (s₁ := underlying a))
 have hb := Finset.card_le_card (Finset.subset_union_right (s₂ := underlying b) (s₁ := underlying a))
 have a0 := a.property
 have b0 := b.property
 change (underlying a).card ≠ 1 at a0
 change (underlying b).card ≠ 1 at b0
 have ea : underlying a = ∅ := Finset.card_eq_zero.mp (by omega)
 have eb : underlying b = ∅ := Finset.card_eq_zero.mp (by omega)
 simp [ea,eb] at h)
private lemma mle (w a b : C) : w ≤ meet a b ↔ w ≤ a ∧ w ≤ b := by change underlying a ∪ underlying b ⊆ underlying w ↔ _; exact Finset.union_subset_iff
private lemma attained (s : Set C) (hs : s.Nonempty) (hd : DirectedOn (· ≤ ·) s) : ∃ x ∈ s, ∀ y ∈ s, y ≤ x := by
 classical
 let P := fun n : ℕ => ∃ x ∈ s, (underlying x).card = n
 have ex : ∃ n, P n := ⟨_,hs.choose,hs.choose_spec,rfl⟩
 obtain ⟨x,hx,hc⟩ := Nat.find_spec ex
 refine ⟨x,hx,fun y hy => ?_⟩
 obtain ⟨z,hz,hxz,hyz⟩ := hd x hx y hy
 have h := Nat.find_min' ex (show P (underlying z).card from ⟨z,hz,rfl⟩)
 have eq := Finset.eq_of_subset_of_card_le (inc.mp hxz) (hc.trans_le h)
 exact inc.mpr (eq ▸ inc.mp hyz)
theorem OMA.solution : type_of% @OMA.S_mo_416239.main := by
 classical
 refine ⟨⟨obj ∅ (by decide),fun x => Finset.empty_subset _⟩, ?_, ?_, ?_, ?_, ?_⟩
 · intro a b
   refine ⟨meet a b, ?_, ?_⟩
   · have h := (mle (meet a b) a b).mp le_rfl
     simpa [lowerBounds] using h
   · intro w hw
     apply (mle ..).mpr
     exact ⟨hw (by simp),hw (by simp)⟩
 · intro s hs hd
   obtain ⟨x,hx,h⟩ := attained s hs hd
   exact ⟨x,h,fun _ hu => hu hx⟩
 · intro n p hp s u hs hd hu
   have mono : Monotone p := by
     intro a b hab
     apply (hp b).2
     rintro _ ⟨i,rfl⟩
     exact ((hp a).1 ⟨i,rfl⟩).trans hab
   obtain ⟨x,hx,h⟩ := attained s hs hd
   have eq : x = u := le_antisymm (hu.1 hx) (hu.2 h)
   subst u
   exact ⟨fun _ ⟨y,hy,e⟩ => e ▸ mono (h y hy),fun _ hv => hv ⟨x,hx,rfl⟩⟩
 · let a := obj {0,1} (by decide)
   let b := obj {1,2} (by decide)
   let c := obj {2,3} (by decide)
   let d := obj {2,4} (by decide)
   refine ⟨a,b,?_⟩
   rintro ⟨e,he⟩
   have aux (z : C) (hz : underlying b ⊆ underlying z ∪ underlying a) : z ≤ e := (he z).2 (fun w hw ha => hz.trans (Finset.union_subset (inc.mp hw) (inc.mp ha)))
   have hc := inc.mp (aux c (by decide))
   have hd := inc.mp (aux d (by decide))
   have sub : underlying e ⊆ {2} := by
     intro k hk
     have h1 := hc hk
     have h2 := hd hk
     simp [c,d,obj,underlying] at h1 h2 ⊢
     omega
   have card := Finset.card_le_card sub
   have ne := e.property
   change (underlying e).card ≠ 1 at ne
   simp at card
   have emp := Finset.card_eq_zero.mp (show (underlying e).card = 0 by omega)
   have bad := (he e).1 le_rfl a (inc.mpr (emp ▸ Finset.empty_subset _)) le_rfl
   exact (by decide : ¬ a ≤ b) bad
 · rintro ⟨i,hi⟩
   obtain ⟨k,hk⟩ := (underlying i).exists_notMem
   let x := obj {k,k+1} (by simp)
   exact hk (inc.mp (hi x) (by simp [x,obj,underlying]))
