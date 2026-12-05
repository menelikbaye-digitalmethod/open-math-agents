import OMAStatements.S_mse_4941096
import Mathlib

namespace CleanArcs
open OMA.S_mse_4941096 Finset

/-- There is no infinite directed walk consisting entirely of arcs whose endpoints
have disjoint out-neighbourhoods. The walk may repeat vertices. -/
theorem no_walk {out : ℤ → Finset ℤ} (h : exampleGraph out) (f : ℕ → ℤ)
    (edge : ∀ j, f (j+1) ∈ out (f j))
    (clean : ∀ j, Disjoint (out (f j)) (out (f (j+1)))) : False := by
  classical
  obtain ⟨_,_,conn,⟨W,bound⟩,tight⟩ := h
  have sub (j : ℕ) : out (f (j+1)) ⊆ second out (f j) := by
    intro y hy
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,edge j,hy⟩,fun e => disjoint_left.mp (clean j) e hy⟩
  let deg (i : ℕ) := (out (f i)).card
  have drop (j : ℕ) : deg (j+1) ≤ deg j := by
    change (out (f (j+1))).card ≤ (out (f j)).card
    rw [tight (f j)]
    exact card_le_card (sub _)
  have ex : ∃ d : ℕ, ∃ i, deg i = d := ⟨_,0,rfl⟩
  obtain ⟨i,hi⟩ := Nat.find_spec ex
  have eqdeg : ∀ j ≥ i, deg j = Nat.find ex := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => exact hi
    | succ j _ ih => exact Nat.le_antisymm ((drop j).trans ih.le) (Nat.find_min' ex ⟨_,rfl⟩)
  have layer {j : ℕ} (hj : i ≤ j) {x y : ℤ} (hx : x ∈ out (f j)) (hy : y ∈ out x) :
      y ∈ out (f j) ∨ y ∈ out (f (j+1)) := by
    have eq : out (f (j+1)) = second out (f j) := by
      apply eq_of_subset_of_card_le (sub j)
      rw [←tight]
      exact (eqdeg j hj).trans (eqdeg (j+1) (by omega)).symm |>.le
    by_cases already : y ∈ out (f j)
    · exact .inl already
    · exact .inr (eq ▸ mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,hx,hy⟩,already⟩)
  have norep {a b : ℕ} (ha : i ≤ a) (hab : a < b) : f a ≠ f b := by
    intro hh
    let S := (Ico a b).biUnion (fun j => out (f j))
    obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset S
    have start : f (a+1) ∈ S := mem_biUnion.mpr ⟨a,mem_Ico.mpr ⟨le_rfl,hab⟩,edge a⟩
    have closed {x y : ℤ} (hx : x ∈ S) (hy : y ∈ out x) : y ∈ S := by
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
      obtain ⟨lo,up⟩ := mem_Ico.mp hj
      rcases layer (ha.trans lo) hxj hy with stay | advance
      · exact mem_biUnion.mpr ⟨j,hj,stay⟩
      by_cases e : j+1 = b
      · rw [e,←hh] at advance
        exact mem_biUnion.mpr ⟨a,mem_Ico.mpr ⟨le_rfl,hab⟩,advance⟩
      · exact mem_biUnion.mpr ⟨j+1,mem_Ico.mpr ⟨by omega,by omega⟩,advance⟩
    have trap {w : ℤ} (walk : Relation.ReflTransGen (fun u v => v ∈ out u) (f (a+1)) w) : w ∈ S := by
      induction walk with
      | refl => exact start
      | tail _ e ih => exact closed ih e
    exact hz (trap (conn _ _))
  let g (j : ℕ) := f (i+j)
  have inj : Function.Injective g := by
    intro a b eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact norep (a:=i+a) (b:=i+b) (by omega) (by omega) eq
    · exact norep (a:=i+b) (b:=i+a) (by omega) (by omega) eq.symm
  have finite := (Set.finite_Icc (-(W:ℤ)) (W:ℤ)).preimage inj.injOn
  obtain ⟨k,hk⟩ := finite.bddAbove
  have escape {j : ℕ} (hj : k < j) : (0:ℤ) ∉ out (g j) := by
    intro hh
    have ⟨lo,hi'⟩ := bound _ _ hh
    have mem : j ∈ g ⁻¹' Set.Icc (-(W:ℤ)) (W:ℤ) := ⟨by omega,by omega⟩
    exact (Nat.not_lt_of_ge (hk mem)) hj
  have trap {z : ℤ} (walk : Relation.ReflTransGen (fun u v => v ∈ out u) (g (k+2)) z) :
      ∃ j > k, z ∈ out (g j) := by
    induction walk with
    | refl => exact ⟨k+1,by omega,edge (i+(k+1))⟩
    | tail _ next ih =>
      obtain ⟨j,hj,prev⟩ := ih
      rcases layer (j:=i+j) (by omega) prev next with stay | advance
      · exact ⟨j,hj,stay⟩
      · exact ⟨j+1,by omega,advance⟩
  obtain ⟨j,hj,hz⟩ := trap (conn _ 0)
  exact escape hj hz

theorem all_successors_share {out : ℤ → Finset ℤ} (h : exampleGraph out) :
    ∃ v : ℤ, ∀ w ∈ out v, ∃ z ∈ out v, z ∈ out w := by
  classical
  by_contra! all
  choose next he hd using all
  let f (n : ℕ) := Nat.rec (motive:=fun _ => ℤ) 0 (fun _ x => next x) n
  apply no_walk h f (fun j => he (f j))
  intro j
  exact disjoint_left.mpr (fun {z} hz hz' => hd (f j) z hz hz')

theorem min_degree_terminal {out : ℤ → Finset ℤ} (h : exampleGraph out) :
    ∃ v : ℤ, (∀ x, (out v).card ≤ (out x).card) ∧
      ∀ w ∈ out v, ∃ z ∈ out v, z ∈ out w := by
  classical
  have exists_degree : ∃ d : ℕ, ∃ x : ℤ, (out x).card = d := ⟨_,0,rfl⟩
  obtain ⟨v,hv⟩ := Nat.find_spec exists_degree
  let D := {x : ℤ // (out x).card = Nat.find exists_degree}
  have minimum (x : ℤ) : Nat.find exists_degree ≤ (out x).card := Nat.find_min' exists_degree ⟨x,rfl⟩
  by_contra! neg
  have pick (x : D) : ∃ y : D, y.val ∈ out x.val ∧ Disjoint (out x.val) (out y.val) := by
    obtain ⟨w,hw,hd⟩ := neg x.val (fun z => x.property.le.trans (minimum z))
    have dj : Disjoint (out x.val) (out w) := disjoint_left.mpr (fun {z} hz hwz => hd z hz hwz)
    have sub : out w ⊆ second out x.val := fun z hz => mem_sdiff.mpr
      ⟨mem_biUnion.mpr ⟨_,hw,hz⟩, fun he => disjoint_left.mp dj he hz⟩
    have le := card_le_card sub
    rw [←h.2.2.2.2,x.property] at le
    exact ⟨⟨w,Nat.le_antisymm le (minimum w)⟩,hw,dj⟩
  choose step he hd using pick
  let f (n : ℕ) := Nat.rec (motive:=fun _ => D) ⟨v,hv⟩ (fun _ y => step y) n
  exact no_walk h (fun n => (f n).val) (fun n => he (f n)) (fun n => hd (f n))

end CleanArcs

namespace OMA.R_mse_4941096_R1
open OMA.S_mse_4941096

/-- Positive simple paths of unbounded length have a positive directed ray. -/
def H1 : Prop := ∀ out : ℤ → Finset ℤ, exampleGraph out →
  ∃ f : ℕ → ℤ, Function.Injective f ∧ (∀ i, f (i+1) ∈ out (f i)) ∧ ∀ i, 0 < f i

/-- An upper barrier for shared out-neighbours along a positive simple ray,
within the remaining minimum-degree case. -/
def H2 : Prop := ∀ out : ℤ → Finset ℤ, exampleGraph out →
  (∃ v : ℤ, (∀ x, (out v).card ≤ (out x).card) ∧ ∀ w ∈ out v, ∃ z ∈ out v, z ∈ out w) →
  ∀ f : ℕ → ℤ, Function.Injective f → (∀ i, f (i+1) ∈ out (f i)) → (∀ i, 0 < f i) →
  ∃ B : ℤ, ∀ i, B < f i → Disjoint (out (f i)) (out (f (i+1)))

theorem main : H1 → H2 → type_of% @OMA.S_mse_4941096.main := by
  rintro hRay hBound ⟨out,h⟩
  obtain ⟨f,hinj,edge,positive⟩ := hRay out h
  obtain ⟨B,hB⟩ := hBound out h (CleanArcs.min_degree_terminal h) f hinj edge positive
  have fin := (Set.finite_Icc (0 : ℤ) B).preimage hinj.injOn
  obtain ⟨k,hk⟩ := fin.bddAbove
  apply CleanArcs.no_walk h (fun j => f (k+1+j)) (fun j => edge (k+1+j))
  intro j
  apply hB
  by_contra! low
  have mem : k+1+j ∈ f ⁻¹' Set.Icc 0 B := ⟨(positive _).le,low⟩
  have := hk mem
  omega

end OMA.R_mse_4941096_R1
