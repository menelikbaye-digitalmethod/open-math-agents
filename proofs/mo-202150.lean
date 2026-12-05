import OMAStatements.S_mo_202150
import Mathlib
open OMA.S_mo_202150
private lemma coherent {M G : Type} [Monoid M] [Group G] [Finite G] {R : M → G → Prop} (r : Rel R) {x y : M} (eqn : y*x*y=y) {g : G} (rg : R x g) : R y g⁻¹ := by
  obtain ⟨h,rh⟩ := r.1 y
  have rep (n : ℕ) : R y ((h*g)^n*h) := by
    induction n with
    | zero => simpa using rh
    | succ n ih => simpa [pow_succ', mul_assoc, ← mul_assoc y x y, eqn] using r.2.2 _ _ _ _ (r.2.2 _ _ _ _ rh rg) ih
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (orderOf_pos (h*g)))
  have e := pow_orderOf_eq_one (h*g)
  rw [hn,pow_succ, ← mul_assoc] at e
  have e' : (h*g)^n*h = g⁻¹ := eq_inv_of_mul_eq_one_left e
  simpa [e'] using rep n
private def attainable {M : Type} [Monoid M] (p : ℕ) (s : Finset M) := ∃ (G : Type) (_ : Group G) (_ : Finite G), IsPGroup p G ∧ ∃ R : M → G → Prop, Rel R ∧ ∀ m ∈ s, ¬ R m 1
private lemma combine {M : Type} [Monoid M] [DecidableEq M] {p : ℕ} [Fact p.Prime] (s : Finset M) (bad : ∀ m ∈ s, ¬ kernel p m) : attainable p s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Multiplicative (ZMod p), inferInstance, inferInstance, IsPGroup.of_card (n := 1) (by simp [Nat.card_eq_fintype_card]), fun _ _ => True, ⟨fun _ => ⟨1,trivial⟩, trivial, by simp⟩, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨G,iG,fG,pg,R,r,hr⟩ := ih (fun m hm => bad m (Finset.mem_insert_of_mem hm))
    have ba := bad a (Finset.mem_insert_self ..)
    unfold kernel at ba
    push_neg at ba
    obtain ⟨K,iK,fK,pk,S,t,hs⟩ := ba
    obtain ⟨b,hb⟩ := IsPGroup.iff_card.mp pg
    obtain ⟨c,hc⟩ := IsPGroup.iff_card.mp pk
    refine ⟨G × K,inferInstance,inferInstance,IsPGroup.of_card (n := b+c) (by rw [Nat.card_prod,hb,hc,pow_add]),fun m z => R m z.1 ∧ S m z.2, ?_, ?_⟩
    · refine ⟨?_,⟨r.2.1,t.2.1⟩,fun m g n h u v => ⟨r.2.2 _ _ _ _ u.1 v.1,t.2.2 _ _ _ _ u.2 v.2⟩⟩
      intro m
      obtain ⟨g,hg⟩ := r.1 m
      obtain ⟨k,hk⟩ := t.1 m
      exact ⟨(g,k),hg,hk⟩
    · intro m hm u
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hs u.2
      · exact hr m hm u.1
 theorem OMA.solution : type_of% @OMA.S_mo_202150.main := by
  classical
  intro p hp A Q M _ _ _ C H fg loops dense i j
  letI := Fintype.ofFinite M
  let s := Finset.univ.filter (fun m => C.app m i = some j)
  by_contra! neg
  obtain ⟨G,iG,fG,pg,R,r,avoid⟩ := combine s (fun m hm hk => neg m hk (Finset.mem_filter.mp hm).2)
  choose g hg using fun a : A => r.1 (C.read [(a,true)])
  let f := FreeGroup.lift g
  have words (w : Word A) : R (C.read w) (f (val w)) := by
    induction w with
    | nil => simpa [val,C.empty] using r.2.1
    | cons a w ih =>
      obtain ⟨a,b⟩ := a
      rw [show (a,b)::w = [(a,b)]++w from rfl,C.join]
      cases b
      · simpa [val,f] using r.2.2 _ _ _ _ (coherent r (C.inverse a) (hg a)) ih
      · simpa [val,f] using r.2.2 _ _ _ _ (hg a) ih
  obtain ⟨u,hu⟩ := C.back i
  obtain ⟨v,hv⟩ := C.reach j
  let z := (val u)⁻¹ * (val v)⁻¹
  have hz := Subgroup.mem_map_of_mem f (show z ∈ (⊤ : Subgroup (FreeGroup A)) from trivial)
  rw [← dense G pg f] at hz
  obtain ⟨x,hx,ex⟩ := hz
  obtain ⟨w,ew,hw⟩ := (loops x).mp hx
  let m := C.read u * C.read w * C.read v
  have path : C.app m i = some j := by simp [m,C.act,hu,hw,hv]
  apply avoid m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,path⟩)
  have h := r.2.2 _ _ _ _ (r.2.2 _ _ _ _ (words u) (words w)) (words v)
  simpa [m,ew,ex,z,mul_assoc] using h
