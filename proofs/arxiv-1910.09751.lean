import OMAStatements.S_arxiv_1910_09751
import Mathlib

namespace LinearPiqueTests

open OMA.S_arxiv_1910_09751
open scoped Classical

variable {S A B ι : Type} [CommRing S] [AddCommGroup A] [Module S A]
  [AddCommGroup B] [Module S B]

lemma transport {P : Pique S A} {Q : Pique S B} (e : A ≃ₗ[S] B)
    (hr : ∀ a, e (P.right a) = Q.right (e a)) (hl : ∀ a, e (P.left a) = Q.left (e a))
    (v : ι → A) (t : Term S ι) : value Q (e ∘ v) t = e (value P v t) := by
  induction t <;> simp_all [value]

lemma invariance {P : Pique S A} {Q : Pique S B} (h : Isomorphic P Q) (E : Finset (Term S ι)) :
    entry P E = entry Q E := by
  obtain ⟨e,hr,hl⟩ := h
  apply Nat.card_congr
  apply Equiv.subtypeEquiv ((Equiv.refl ι).arrowCongr e.toEquiv)
  intro v
  change (∀ t ∈ E, value P v t = 0) ↔ ∀ t ∈ E, value Q (e ∘ v) t = 0
  simp_rw [transport e hr hl]
  simp

variable [Fintype A] [Fintype B]

noncomputable def mixed [Fintype ι] (P : Pique S A) (E D : Finset (Term S ι)) :
    Finset (ι → A) := Finset.univ.filter fun v =>
      (∀ t ∈ E, value P v t = 0) ∧ ∀ t ∈ D, value P v t ≠ 0

@[simp] lemma mem_mixed [Fintype ι] (P : Pique S A) (v : ι → A) (E D : Finset (Term S ι)) :
    v ∈ mixed P E D ↔ (∀ t ∈ E, value P v t = 0) ∧ ∀ t ∈ D, value P v t ≠ 0 := by
  simp [mixed]

lemma empty_count [Fintype ι] (P : Pique S A) (E : Finset (Term S ι)) :
    (mixed P E ∅).card = entry P E := by
  unfold entry
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro v
  simp

lemma partition_count [Fintype ι] (P : Pique S A) (E D : Finset (Term S ι)) (t : Term S ι) :
    (mixed P (insert t E) D).card + (mixed P E (insert t D)).card = (mixed P E D).card := by
  convert (mixed P E D).card_filter_add_card_filter_not (fun v => value P v t = 0) using 2 <;>
    congr 1 <;> ext v <;> simp [and_assoc,and_comm,and_left_comm]

lemma all_mixed [Fintype ι] {P : Pique S A} {Q : Pique S B}
    (h : ∀ E : Finset (Term S ι), entry P E = entry Q E) (D E : Finset (Term S ι)) :
    (mixed P E D).card = (mixed Q E D).card := by
  induction D using Finset.induction_on generalizing E with
  | empty => simpa only [empty_count] using h E
  | insert t D _ ih =>
    have hp := partition_count P E D t
    have hq := partition_count Q E D t
    rw [ih E, ih (insert t E)] at hp
    omega

/-- A finite target has only finitely many assignments. If each has a
different zero pattern from the identity, select one distinguishing term per assignment. -/
lemma match_identity {P : Pique S A} {Q : Pique S B}
    (h : ∀ E : Finset (Term S A), entry P E = entry Q E) :
    ∃ g : A → B, ∀ t : Term S A, value P id t = 0 ↔ value Q g t = 0 := by
  classical
  by_contra! hn
  have bad : ∀ g : A → B, ∃ t : Term S A, ¬(value P id t = 0 ↔ value Q g t = 0) := by
    intro g
    by_contra! hc
    exact (hn g).elim fun t ht => by specialize hc t; tauto
  choose w hw using bad
  let T := Finset.univ.image w
  let E := T.filter fun t => value P id t = 0
  let D := T.filter fun t => value P id t ≠ 0
  have hid : id ∈ mixed P E D := by
    simp only [mem_mixed]
    exact ⟨fun t ht => (Finset.mem_filter.mp ht).2, fun t ht => (Finset.mem_filter.mp ht).2⟩
  obtain ⟨g,hg⟩ := Finset.card_pos.mp ((all_mixed h D E) ▸ Finset.card_pos.mpr ⟨id,hid⟩)
  obtain ⟨he,hd⟩ := (mem_mixed ..).mp hg
  have hwT : w g ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ g)
  apply hw g
  by_cases h₀ : value P id (w g) = 0
  · exact iff_of_true h₀ (he _ (Finset.mem_filter.mpr ⟨hwT,h₀⟩))
  · exact iff_of_false h₀ (hd _ (Finset.mem_filter.mpr ⟨hwT,h₀⟩))

lemma reconstruct {P : Pique S A} {Q : Pique S B}
    (h : ∀ (ι : Type) [Fintype ι] (E : Finset (Term S ι)), entry P E = entry Q E) :
    Isomorphic P Q := by
  obtain ⟨g,hg⟩ := match_identity (h A)
  have rel (t u : Term S A) : value P id t = value P id u ↔ value Q g t = value Q g u := by
    simpa only [value,sub_eq_zero] using hg (.sub t u)
  let L : A →ₗ[S] B := {
    toFun := g
    map_add' := fun x y => (rel (.var (x+y)) (.add (.var x) (.var y))).mp rfl
    map_smul' := fun s x => (rel (.var (s • x)) (.smul s (.var x))).mp rfl }
  have hi : Function.Injective L := fun {x y} he => (rel (.var x) (.var y)).mpr he
  have card0 (C : Type) [AddCommGroup C] [Module S C] [Fintype C] (R : Pique S C) :
      entry R (∅ : Finset (Term S Unit)) = Fintype.card C := by
    rw [← empty_count]
    simp [mixed]
  have same := h Unit ∅
  rw [card0,card0] at same
  let e := LinearEquiv.ofBijective L ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,same⟩)
  exact ⟨e, fun a => (rel (.var (P.right a)) (.right (.var a))).mp rfl,
    fun a => (rel (.var (P.left a)) (.left (.var a))).mp rfl⟩

omit [Fintype A] in
lemma value_add (P : Pique S A) (u v : ι → A) (t : Term S ι) :
    value P (u+v) t = value P u t + value P v t := by
  induction t <;> simp_all [value,smul_add] <;> abel

lemma column_count [Fintype ι] (P : Pique S A) (E : Finset (Term S ι)) :
    entry P E * Nat.card (columns P E) = Fintype.card A ^ Fintype.card ι := by
  classical
  let F : (ι → A) →+ (E → A) := AddMonoidHom.mk' (fun v t => value P v t.val)
    (fun u v => funext (fun t => value_add P u v t.val))
  have hcol : F.range = columns P E := by
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      rw [← Finset.univ_sum_single v, map_sum]
      exact AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.subset_closure ⟨(i,v i),rfl⟩)
    · apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨⟨i,a⟩,rfl⟩
      exact ⟨Pi.single i a,rfl⟩
  have hker : entry P E = Nat.card F.ker := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro v
    change (∀ t ∈ E, value P v t = 0) ↔ (fun t : E => value P v t.val) = 0
    constructor
    · intro h; exact funext fun t => h _ t.property
    · intro h t ht; exact congrFun h ⟨t,ht⟩
  rw [hker,← hcol,mul_comm,← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange F).toEquiv,
    ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup]
  simp [Nat.card_eq_fintype_card]

end LinearPiqueTests

open OMA.S_arxiv_1910_09751 LinearPiqueTests

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_09751.main := by
  intro S A B _ _ _ _ _ _ _ P Q
  exact ⟨⟨fun h _ _ _ => invariance h _,reconstruct⟩,fun _ _ _ => column_count P _⟩
