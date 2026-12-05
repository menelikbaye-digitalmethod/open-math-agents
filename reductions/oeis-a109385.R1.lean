import OMAStatements.S_oeis_a109385
import Mathlib

/-! If one coordinate is monotone in either direction, its two sections are
nested. Each maximal true face either uses both sections and projects to a
prime face of the smaller section, or fixes the coordinate in the larger
section and projects to a prime face there. These projections give an
injection and reduce the dimension by one. -/
namespace OMA.R_oeis_a109385_R1
open OMA.S_oeis_a109385

/-- The best symmetric count at least doubles on adding a variable. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
    2 * (((functionsOn n).filter (fun f => symmetric f = true)).sup primeCount) ≤
    ((functionsOn (n+1)).filter (fun f => symmetric f = true)).sup primeCount

/-- Bound functions which have both a rising and a falling edge in each coordinate. -/
def H2 : Prop := ∀ (n : ℕ) (f : TruthSet n), 2 ≤ n →
    (∀ i : Fin n, (∃ x : Assignment n, i∉x ∧ x∈f ∧ insert i x ∉ f) ∧
      (∃ x : Assignment n, i∉x ∧ x∉f ∧ insert i x ∈ f)) →
    primeCount f ≤ ((functionsOn n).filter (fun g => symmetric g = true)).sup primeCount

section

open Finset

lemma card_pairs_by_second {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (t : Finset β) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    ((Finset.univ : Finset (α × β)).filter (fun z => z.2 ∈ t ∧ P z.1 z.2)).card =
      ∑ b ∈ t, (Finset.univ.filter fun a => P a b).card := by
  let s : Finset (α × β) := Finset.univ.filter (fun z => z.2 ∈ t ∧ P z.1 z.2)
  change s.card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
    (fun z hz => (Finset.mem_filter.mp hz).2.1)]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.card_nbij' Prod.fst (fun a => ((a,b) : α × β))
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, s, Finset.mem_univ, true_and] at hz ⊢
    exact hz.2 ▸ hz.1.2
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, s, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨⟨hb,ha⟩,trivial⟩
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, s, Finset.mem_univ, true_and] at hz
    exact Prod.ext rfl hz.2.symm
  · intro a _
    rfl

lemma bool_relations : ∀ x y : Bool,
    (x ≤ y ↔ (x=true → y=true)) ∧
    (x≠y → (!x)=y ∧ x=(!y)) ∧
    (x≠y → x≤y → x=false ∧ y=true) := by decide

set_option maxHeartbeats 1800000 in
lemma reduce_one (m : ℕ) (g : TruthSet (m+1)) (K : ℕ)
    (bound : ∀ q : TruthSet m, primeCount q ≤ K)
    (notBoth : ¬ (∀ i : Fin (m+1), (∃ x : Assignment (m+1), i∉x ∧ x∈g ∧ insert i x ∉ g) ∧
      (∃ x : Assignment (m+1), i∉x ∧ x∉g ∧ insert i x ∈ g))) :
    primeCount g ≤ K+K := by
  classical
  let PrimeFace {n : ℕ} (f : TruthSet n) (lo hi : Assignment n) : Prop :=
    lo ⊆ hi ∧ implicant f lo hi = true ∧
    (∀ i ∈ lo, implicant f (lo.erase i) hi = false) ∧
    (∀ i ∈ Finset.univ \ hi, implicant f lo (insert i hi) = false)
  have implicant_spec {n : ℕ} (f : TruthSet n) (lo hi : Assignment n) :
      implicant f lo hi = true ↔ lo ⊆ hi ∧ ∀ x, lo ⊆ x → x ⊆ hi → x ∈ f := by
    simp only [implicant, decide_eq_true_eq, Finset.mem_powerset]
    constructor
    · exact fun ⟨h,c⟩ => ⟨h,fun x lx xh => c x xh lx⟩
    · exact fun ⟨h,c⟩ => ⟨h,fun x xh lx => c x lx xh⟩
  have primeFace_iff_maxFace {n : ℕ} (f : TruthSet n) (lo hi : Assignment n) :
      PrimeFace f lo hi ↔ implicant f lo hi = true ∧
        ∀ a b, a ⊆ lo → hi ⊆ b → implicant f a b = true → a = lo ∧ b = hi := by
    constructor
    · rintro ⟨h,base,left,right⟩
      refine ⟨base,?_⟩
      intro a b al hb goes
      obtain ⟨_,mem⟩ := (implicant_spec f a b).mp goes
      constructor
      · by_contra ne
        obtain ⟨i,il,ia⟩ := (Finset.not_subset.mp (fun la => ne (Finset.Subset.antisymm al la)))
        have aErase : a ⊆ lo.erase i := fun j hj =>
          Finset.mem_erase.mpr ⟨fun eq => ia (eq ▸ hj),al hj⟩
        have e : implicant f (lo.erase i) hi = true := (implicant_spec _ _ _).mpr
          ⟨Finset.erase_subset _ _ |>.trans h,fun x hx xh => mem x (aErase.trans hx) (xh.trans hb)⟩
        rw [left i il] at e
        contradiction
      · by_contra ne
        obtain ⟨i,ib,ih⟩ := (Finset.not_subset.mp (fun bh => ne (Finset.Subset.antisymm bh hb)))
        have insertIn : insert i hi ⊆ b := Finset.insert_subset_iff.mpr ⟨ib,hb⟩
        have e : implicant f lo (insert i hi) = true := (implicant_spec _ _ _).mpr
          ⟨h.trans (Finset.subset_insert _ _),fun x hx xh => mem x (al.trans hx) (xh.trans insertIn)⟩
        rw [right i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,ih⟩)] at e
        contradiction
    · rintro ⟨base,maximal⟩
      refine ⟨((implicant_spec _ _ _).mp base).1,base,?_,?_⟩
      · intro i hi'
        apply Bool.eq_false_iff.mpr
        intro e
        have eq := (maximal (lo.erase i) hi (Finset.erase_subset _ _) (Finset.Subset.refl _) e).1
        exact (Finset.notMem_erase i lo) (by rwa [eq])
      · intro i hi'
        apply Bool.eq_false_iff.mpr
        intro e
        have eq := (maximal lo (insert i hi) (Finset.Subset.refl _) (Finset.subset_insert _ _) e).2
        exact (Finset.mem_sdiff.mp hi').2 (by rw [← eq]; exact Finset.mem_insert_self _ _)
  have primeCount_card {n : ℕ} (f : TruthSet n) :
      primeCount f = (by
        classical
        exact ((Finset.univ : Finset (Assignment n × Assignment n)).filter
          (fun z => PrimeFace f z.1 z.2)).card) := by
    classical
    have all : assignments n = (Finset.univ : Finset (Assignment n)) := by
      ext x
      simp [assignments]
    unfold primeCount
    rw [all]
    have c := card_pairs_by_second (Finset.univ : Finset (Assignment n)) (PrimeFace f)
    simp only [Finset.mem_univ, true_and] at c
    rw [c]
    apply Finset.sum_congr rfl
    intro hi _
    congr 1
    ext lo
    simp [PrimeFace]
  let trim {n : ℕ} (i : Fin (n+1)) (x : Assignment (n+1)) : Assignment n :=
    univ.filter (fun j => i.succAbove j ∈ x)
  let fill {n : ℕ} (i : Fin (n+1)) (b : Bool) (x : Assignment n) : Assignment (n+1) :=
    (if b then {i} else ∅) ∪ x.map i.succAboveEmb
  have fill_at {n : ℕ} (i : Fin (n+1)) (b : Bool) (x : Assignment n) :
      i ∈ fill i b x ↔ b = true := by
    have h : i ∉ x.map i.succAboveEmb := by
      rintro hy
      obtain ⟨j,_,e⟩ := mem_map.mp hy
      exact i.succAbove_ne j e
    cases b <;> simp [fill,h]
  have fill_away {n : ℕ} (i : Fin (n+1)) (b : Bool) (x : Assignment n) (j : Fin n) :
      i.succAbove j ∈ fill i b x ↔ j ∈ x := by
    have h : i.succAbove j ∈ x.map i.succAboveEmb ↔ j∈x := by
      change i.succAboveEmb j ∈ x.map i.succAboveEmb ↔ _
      exact mem_map' _
    cases b <;> simp [fill,h,i.succAbove_ne]
  have trim_fill {n : ℕ} (i : Fin (n+1)) (b : Bool) (x : Assignment n) :
      trim i (fill i b x) = x := by ext j; simp [trim,fill_away]
  have fill_trim {n : ℕ} (i : Fin (n+1)) (x : Assignment (n+1)) :
      fill i (decide (i∈x)) (trim i x) = x := by
    ext j
    by_cases h : j=i
    · subst j; simp [fill_at]
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
      simp [fill_away,trim]
  have fill_le {n : ℕ} (i : Fin (n+1)) {b c : Bool} {x y : Assignment n} :
      fill i b x ⊆ fill i c y ↔ x ⊆ y ∧ b ≤ c := by
    constructor
    · intro h
      refine ⟨fun j hj => (fill_away i c y j).mp (h ((fill_away i b x j).mpr hj)),?_⟩
      have imp : b=true → c=true := fun z => (fill_at i c y).mp (h ((fill_at i b x).mpr z))
      exact (bool_relations b c).1.mpr imp
    · rintro ⟨xy,bc⟩ j hj
      by_cases e : j=i
      · subst j
        have hb := (fill_at i b x).mp hj
        apply (fill_at i c y).mpr
        exact (bool_relations b c).1.mp bc hb
      · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq e
        exact (fill_away i c y k).mpr (xy ((fill_away i b x k).mp hj))
  let row {n : ℕ} (i : Fin (n+1)) (f : TruthSet (n+1)) (b : Bool) : TruthSet n :=
    univ.filter (fun x => fill i b x ∈ f)
  let face {n : ℕ} (f : TruthSet n) (l u : Assignment n) : Prop :=
    l⊆u ∧ ∀ x, l⊆x → x⊆u → x∈f
  let maximal {n : ℕ} (f : TruthSet n) (l u : Assignment n) : Prop :=
    face f l u ∧ ∀ a b, a⊆l → u⊆b → face f a b → a=l ∧ b=u
  have face_lift {n : ℕ} (i : Fin (n+1)) (f : TruthSet (n+1))
      (b c : Bool) (l u : Assignment n) :
      face f (fill i b l) (fill i c u) ↔ b ≤ c ∧ l ⊆ u ∧
        ∀ d, b ≤ d → d ≤ c → face (row i f d) l u := by
    constructor
    · rintro ⟨lu,base⟩
      obtain ⟨le,bc⟩ := (fill_le i).mp lu
      refine ⟨bc,le,fun d bd dc => ⟨le,?_⟩⟩
      intro x lx xu
      simpa [row] using base (fill i d x) ((fill_le i).mpr ⟨lx,bd⟩) ((fill_le i).mpr ⟨xu,dc⟩)
    · rintro ⟨bc,lu,h⟩
      refine ⟨(fill_le i).mpr ⟨lu,bc⟩,?_⟩
      intro x lx xu
      rw [← fill_trim i x] at lx xu ⊢
      obtain ⟨ll,bd⟩ := (fill_le i).mp lx
      obtain ⟨uu,dc⟩ := (fill_le i).mp xu
      have e := (h _ bd dc).2 _ ll uu
      simpa [row] using e
  have prefer_project {n : ℕ} (i : Fin (n+1)) (f : TruthSet (n+1)) (b c t : Bool)
      (l u : Assignment n) (h : maximal f (fill i b l) (fill i c u))
      (bt : b≤t) (tc : t≤c) (weak : ∀ d, b≤d → d≤c → row i f t ⊆ row i f d) :
      maximal (row i f t) l u := by
    have parts := (face_lift i f b c l u).mp h.1
    refine ⟨parts.2.2 t bt tc,?_⟩
    intro a v al uv wide
    have bigger := (face_lift i f b c a v).mpr ⟨parts.1,wide.1,fun d bd dc =>
      ⟨wide.1,fun x ax xv => weak d bd dc (wide.2 x ax xv)⟩⟩
    obtain ⟨af,vf⟩ := h.2 _ _ ((fill_le i).mpr ⟨al,le_rfl⟩) ((fill_le i).mpr ⟨uv,le_rfl⟩) bigger
    exact ⟨by simpa only [trim_fill] using congrArg (trim i) af,
      by simpa only [trim_fill] using congrArg (trim i) vf⟩
  have row_weaker {n : ℕ} (i : Fin (n+1)) (f : TruthSet (n+1)) (t : Bool)
      (incl : row i f t ⊆ row i f (!t)) (d : Bool) : row i f t ⊆ row i f d := by
    by_cases e : t=d
    · subst d; exact Finset.Subset.refl _
    · have e' : (!t)=d := ((bool_relations t d).2.1 e).1
      rwa [←e']
  have smaller_fixed_impossible {n : ℕ} (i : Fin (n+1)) (f : TruthSet (n+1)) (t : Bool)
      (incl : row i f t ⊆ row i f (!t)) (l u : Assignment n)
      (h : maximal f (fill i t l) (fill i t u)) : False := by
    have q := (face_lift i f t t l u).mp h.1
    have fr := q.2.2 t le_rfl le_rfl
    have both : face f (fill i false l) (fill i true u) := by
      apply (face_lift i f false true l u).mpr
      exact ⟨by decide,fr.1,fun d _ _ => ⟨fr.1,fun x xl xu => row_weaker i f t incl d (fr.2 x xl xu)⟩⟩
    obtain ⟨low,high⟩ := h.2 _ _ ((fill_le i).mpr ⟨Finset.Subset.refl _,Bool.false_le _⟩)
      ((fill_le i).mpr ⟨Finset.Subset.refl _,Bool.le_true _⟩) both
    cases t with
    | false =>
      have mo := (fill_at i true u).mpr rfl
      rw [high] at mo
      exact Bool.noConfusion ((fill_at i false u).mp mo)
    | true =>
      have mo := (fill_at i true l).mpr rfl
      rw [←low] at mo
      exact Bool.noConfusion ((fill_at i false l).mp mo)
  have lift_class {n : ℕ} (i : Fin (n+1)) (f : TruthSet (n+1)) (t : Bool)
      (incl : row i f t ⊆ row i f (!t)) (b c : Bool) (l u : Assignment n)
      (h : maximal f (fill i b l) (fill i c u)) :
      (b=false ∧ c=true ∧ maximal (row i f t) l u) ∨
      (b=(!t) ∧ c=(!t) ∧ maximal (row i f (!t)) l u) := by
    by_cases e : b=c
    · subst c
      by_cases v : b=t
      · subst b; exact (smaller_fixed_impossible i f t incl l u h).elim
      have v' : b=(!t) := ((bool_relations b t).2.1 v).2
      subst b
      exact Or.inr ⟨rfl,rfl,prefer_project i f (!t) (!t) (!t) l u h le_rfl le_rfl
        (fun d lo hi => by rw [le_antisymm hi lo])⟩
    · have bc := ((face_lift i f b c l u).mp h.1).1
      have ee : b=false ∧ c=true := (bool_relations b c).2.2 e bc
      obtain ⟨rfl,rfl⟩ := ee
      exact Or.inl ⟨rfl,rfl,prefer_project i f false true t l u h (Bool.false_le _) (Bool.le_true _)
        (fun d _ _ => row_weaker i f t incl d)⟩
  have face_class {n : ℕ} (i : Fin (n+1)) (f : TruthSet (n+1)) (t : Bool)
      (incl : row i f t ⊆ row i f (!t)) (l u : Assignment (n+1)) (h : maximal f l u) :
      (decide (i∈l)=false ∧ decide (i∈u)=true ∧ maximal (row i f t) (trim i l) (trim i u)) ∨
      (decide (i∈l)=(!t) ∧ decide (i∈u)=(!t) ∧ maximal (row i f (!t)) (trim i l) (trim i u)) := by
    apply lift_class i f t incl
    simpa only [fill_trim] using h
  let faces {n : ℕ} (f : TruthSet n) : Finset (Assignment n × Assignment n) := by
    classical exact univ.filter (fun z => maximal f z.1 z.2)
  have mem_faces {n : ℕ} {f : TruthSet n} {z : Assignment n × Assignment n} :
      z ∈ faces f ↔ maximal f z.1 z.2 := by classical simp [faces]
  let key {n : ℕ} (i : Fin (n+1)) (z : Assignment (n+1) × Assignment (n+1)) :
      (Assignment n × Assignment n) ⊕ (Assignment n × Assignment n) :=
    if decide (i∈z.1) = decide (i∈z.2) then .inr (trim i z.1,trim i z.2)
    else .inl (trim i z.1,trim i z.2)
  let restore {n : ℕ} (i : Fin (n+1)) (t : Bool) :
      (Assignment n × Assignment n) ⊕ (Assignment n × Assignment n) →
        Assignment (n+1) × Assignment (n+1) := fun
    | .inl (l,u) => (fill i false l,fill i true u)
    | .inr (l,u) => (fill i (!t) l,fill i (!t) u)
  have key_spec {n : ℕ} (i : Fin (n+1)) (f : TruthSet (n+1)) (t : Bool)
      (incl : row i f t ⊆ row i f (!t)) (z : Assignment (n+1) × Assignment (n+1)) (hz : z∈faces f) :
      key i z ∈ (faces (row i f t)).disjSum (faces (row i f (!t))) ∧
      restore i t (key i z) = z := by
    obtain ⟨l,u⟩ := z
    rcases face_class i f t incl l u (mem_faces.mp hz) with ⟨hl,hu,proj⟩ | ⟨hl,hu,proj⟩
    · have le := fill_trim i l
      have ue := fill_trim i u
      rw [hl] at le
      rw [hu] at ue
      simp only [key,hl,hu,Bool.false_eq_true,if_false,inl_mem_disjSum,mem_faces,restore,le,ue,and_true]
      exact proj
    · have le := fill_trim i l
      have ue := fill_trim i u
      rw [hl] at le
      rw [hu] at ue
      simp only [key,hl,hu,if_true,inr_mem_disjSum,mem_faces,restore,le,ue,and_true]
      exact proj
  have comparable_cards {n : ℕ} (i : Fin (n+1)) (f : TruthSet (n+1)) (t : Bool)
      (incl : row i f t ⊆ row i f (!t)) :
      (faces f).card ≤ (faces (row i f t)).card + (faces (row i f (!t))).card := by
    rw [← Finset.card_disjSum]
    apply Finset.card_le_card_of_injOn (key i)
    · intro z hz
      exact (key_spec i f t incl z hz).1
    · intro x hx y hy eq
      rw [← (key_spec i f t incl x hx).2,← (key_spec i f t incl y hy).2,eq]
  have card_faces {n : ℕ} (f : TruthSet n) : (faces f).card = primeCount f := by
    classical
    rw [primeCount_card]
    apply congrArg Finset.card
    ext z
    simp only [mem_faces,mem_filter,mem_univ,true_and]
    rw [primeFace_iff_maxFace]
    simp only [maximal,face,implicant_spec]
  have comparable_bound {n : ℕ} (i : Fin (n+1)) (f : TruthSet (n+1)) (t : Bool)
      (incl : row i f t ⊆ row i f (!t)) :
      primeCount f ≤ primeCount (row i f t) + primeCount (row i f (!t)) := by
    simpa only [card_faces] using comparable_cards i f t incl
  let binate {n : ℕ} (f : TruthSet n) : Prop := ∀ i : Fin n,
      (∃ x : Assignment n, i∉x ∧ x∈f ∧ insert i x ∉ f) ∧
      (∃ x : Assignment n, i∉x ∧ x∉f ∧ insert i x ∈ f)
  have fill_insert {n : ℕ} (i : Fin (n+1)) (x : Assignment n) :
      fill i true x = insert i (fill i false x) := by simp [fill]
  have comparable_of_not_binate {n : ℕ} (f : TruthSet (n+1)) (notBoth : ¬ binate f) :
      ∃ i : Fin (n+1), ∃ t : Bool, row i f t ⊆ row i f (!t) := by
    classical
    by_contra! no
    apply notBoth
    intro i
    obtain ⟨x,xa,xb⟩ := Finset.not_subset.mp (no i false)
    obtain ⟨y,ya,yb⟩ := Finset.not_subset.mp (no i true)
    simp only [row,mem_filter,mem_univ,true_and,Bool.not_false,Bool.not_true] at xa xb ya yb
    refine ⟨⟨fill i false x,?_,xa,?_⟩,⟨fill i false y,?_,yb,?_⟩⟩
    · simp [fill_at]
    · rwa [←fill_insert]
    · simp [fill_at]
    · rwa [←fill_insert]
  obtain ⟨i,t,incl⟩ := comparable_of_not_binate g notBoth
  exact (comparable_bound i g t incl).trans (add_le_add (bound _) (bound _))

lemma in_functions {n : ℕ} (f : TruthSet n) : f ∈ functionsOn n := by
  unfold functionsOn
  apply Finset.mem_powerset.mpr
  intro x hx
  simpa [assignments] using (Finset.subset_univ x)

lemma one_bound (f : TruthSet 1) :
    primeCount f ≤ ((functionsOn 1).filter (fun g => symmetric g = true)).sup primeCount := by
  have all : ∀ g ∈ functionsOn 1, primeCount g ≤
      ((functionsOn 1).filter (fun v => symmetric v = true)).sup primeCount := by decide +kernel
  exact all f (in_functions f)

lemma by_dimension (growth : H1) (hard : H2) (n : ℕ) (hn : 1 ≤ n) (f : TruthSet n) :
    primeCount f ≤ ((functionsOn n).filter (fun g => symmetric g = true)).sup primeCount := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases me : m=0
    · subst m; exact one_bound f
    by_cases full : (∀ i : Fin (m+1), (∃ x : Assignment (m+1), i∉x ∧ x∈f ∧ insert i x ∉ f) ∧
      (∃ x : Assignment (m+1), i∉x ∧ x∉f ∧ insert i x ∈ f))
    · exact hard (m+1) f (by omega) full
    have sub := reduce_one m f _ (ih (by omega)) full
    exact le_trans sub (by simpa only [two_mul] using growth m (by omega))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109385.main := by
  intro growth hard n pos
  apply le_antisymm
  · exact Finset.sup_mono (Finset.filter_subset _ _)
  · apply Finset.sup_le
    intro f _
    exact by_dimension growth hard n pos f

end
end OMA.R_oeis_a109385_R1
