import OMAStatements.S_mo_482432

/-!
# Sums and differences of nonorthogonal pairs

We prove the stronger affine assertion for a finite abelian group killed by
an odd modulus. Integral vertex weights dualize the finite matching problem.
Induction removes one direction, covers its zero layer by the internal
directions, and groups the other directions by the circles they can reach.
Differences of directions in each class give a smaller problem on a quotient.
Each quotient edge lifts to a covering of two center circles and four outside
circles. Even offsets and odd gaps allow the remaining vertices to be paired.

Credit: @kent234535
-/

section

open scoped BigOperators

namespace ProbeCover

def Covered {V : Type*} (R : V → V → Prop) : Prop :=
  ∃ π : Equiv.Perm V, ∀ x, R x (π x)

def Balanced {V : Type*} [Fintype V] (R : V → V → Prop) : Prop :=
  ∀ w : V → ℤ, (∀ x y, R x y → w x + w y ≤ 0) → ∑ x, w x ≤ 0

theorem balanced_of_covered {V : Type*} [Fintype V] {R : V → V → Prop}
    (h : Covered R) : Balanced R := by
  obtain ⟨π,hπ⟩ := h
  intro w hw
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hw x _ (hπ x))
  simp only [Finset.sum_add_distrib, Finset.sum_const_zero, Equiv.sum_comp π] at hs
  omega

theorem covered_of_balanced {V : Type*} [Fintype V] {R : V → V → Prop}
    (hsymm : ∀ {x y}, R x y → R y x) (h : Balanced R) : Covered R := by
  classical
  let N (x : V) := Finset.univ.filter (R x)
  have hall (P : Finset V) : P.card ≤ (P.biUnion N).card := by
    let T := P.biUnion N
    let mark (S : Finset V) (x : V) : ℤ := if x ∈ S then 1 else 0
    have edge {x y : V} (hxy : R x y) : mark P x ≤ mark T y := by
      by_cases hx : x ∈ P
      · have hy : y ∈ T := Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy⟩⟩
        simp [mark,hx,hy]
      · simp [mark,hx]
        split <;> omega
    have hs := h (fun x => mark P x - mark T x) (by
      intro x y hxy
      have h₁ := edge hxy
      have h₂ := edge (hsymm hxy)
      omega)
    have eval (S : Finset V) : ∑ x, mark S x = (S.card : ℤ) := by
      simp [mark]
    simp only [Finset.sum_sub_distrib, eval] at hs
    change P.card ≤ T.card
    omega
  obtain ⟨f,hinj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  refine ⟨Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩,fun x => ?_⟩
  exact (Finset.mem_filter.mp (hf x)).2

/-- Two copies of a block are counted separately, including a loop of the permutation. -/
theorem sum_blocks_nonpos {I : Type*} [Fintype I] (π : Equiv.Perm I) (mass : I → ℤ)
    (h : ∀ i, mass i + mass (π i) ≤ 0) : ∑ i, mass i ≤ 0 := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_add_distrib, Finset.sum_const_zero, Equiv.sum_comp π] at hs
  omega

/-- Partition a set into the fibers of its block index. -/
theorem sum_by_block {V I : Type*} [Fintype I] [DecidableEq I] (S : Finset V)
    (index : V → I) (w : V → ℤ) :
    ∑ i, ∑ x ∈ S.filter (fun x => index x = i), w x = ∑ x ∈ S, w x := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

end ProbeCover

end

section

open scoped BigOperators

namespace ProbeCover

structure Form (A : Type*) [AddCommGroup A] (m : ℕ) where
  B : A →+ A →+ ZMod m
  alternating : ∀ x, B x x = 0

structure Label (A : Type*) (m : ℕ) where
  dir : A
  bias : ZMod m

namespace Form

variable {A : Type*} [AddCommGroup A] {m : ℕ} (F : Form A m)

theorem skew (x y : A) : F.B x y = -F.B y x := by
  have h := F.alternating (x+y)
  simp only [map_add,AddMonoidHom.add_apply,F.alternating,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h)

def gate (q : Label A m) (x : A) := q.bias + F.B x q.dir

@[simp] theorem gate_add_self (q : Label A m) (x : A) :
    F.gate q (x+q.dir) = F.gate q x := by
  simp [gate,F.alternating]

@[simp] theorem gate_sub_self (q : Label A m) (x : A) :
    F.gate q (x-q.dir) = F.gate q x := by
  simp [gate,F.alternating]

def Live (Q : Finset (Label A m)) (x : A) : Prop :=
  ∃ q ∈ Q, F.gate q x ≠ 0

def Move (Q : Finset (Label A m)) (x y : A) : Prop :=
  ∃ q ∈ Q, F.gate q x ≠ 0 ∧ (y = x+q.dir ∨ y = x-q.dir)

theorem move_symm {Q : Finset (Label A m)} {x y} (h : F.Move Q x y) : F.Move Q y x := by
  obtain ⟨q,hq,ha,rfl|rfl⟩ := h
  · exact ⟨q,hq,by simpa using ha, Or.inr (by simp)⟩
  · exact ⟨q,hq,by simpa using ha, Or.inl (by simp)⟩

theorem live_of_move {Q : Finset (Label A m)} {x y} (h : F.Move Q x y) : F.Live Q x := by
  obtain ⟨q,hq,ha,_⟩ := h
  exact ⟨q,hq,ha⟩

def FixedOrMove (Q : Finset (Label A m)) (x y : A) : Prop :=
  F.Move Q x y ∨ (¬F.Live Q x ∧ y = x)

open Classical in
noncomputable def Score [Fintype A] (Q : Finset (Label A m)) : Prop :=
  ∀ w : A → ℤ, (∀ x y, F.Move Q x y → w x + w y ≤ 0) →
    ∑ x, (if F.Live Q x then w x else 0) ≤ 0

theorem cover_of_score [Fintype A] {Q : Finset (Label A m)} (hQ : F.Score Q) :
    Covered (F.FixedOrMove Q) := by
  classical
  apply covered_of_balanced
  · intro x y e
    obtain h | ⟨hn,rfl⟩ := e
    · exact Or.inl (F.move_symm h)
    · exact Or.inr ⟨hn,rfl⟩
  intro w hw
  have h := hQ w (fun x y e => hw x y (Or.inl e))
  refine le_trans (Finset.sum_le_sum (s:=Finset.univ)
    (f:=w) (g:=fun x => if F.Live Q x then w x else 0) ?_) h
  intro x _
  by_cases hx : F.Live Q x
  · simp [hx]
  · have h0 := hw x x (Or.inr ⟨hx,rfl⟩)
    simp [hx]
    omega

end Form

end ProbeCover

end

section

open scoped BigOperators
open Classical

namespace ProbeCover

noncomputable def mass {A : Type*} [Fintype A] (w : A → ℤ) (S : Set A) : ℤ :=
  ∑ x, if x ∈ S then w x else 0

theorem mass_split {A : Type*} [Fintype A] (w : A → ℤ) (S T : Set A) (h : T ⊆ S) :
    mass w S = mass w T + mass w (S \ T) := by
  classical
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ T
  · simp [hx,h hx]
  · simp [hx]

theorem mass_empty {A : Type*} [Fintype A] (w : A → ℤ) : mass w ∅ = 0 := by simp [mass]

/-- Sum an edge inequality on an invariant part of a permutation. -/
theorem mass_nonpos_of_cycle {A : Type*} [Fintype A] (w : A → ℤ) (S : Set A)
    (p : Equiv.Perm A) (hinv : ∀ x, p x ∈ S ↔ x ∈ S)
    (h : ∀ x ∈ S, w x + w (p x) ≤ 0) : mass w S ≤ 0 := by
  classical
  apply sum_blocks_nonpos p
  intro x
  by_cases hx : x ∈ S
  · simpa [hx,(hinv x).2 hx] using h x hx
  · simp [hx,hinv]

namespace Form

variable {A : Type*} [AddCommGroup A] [Fintype A] {m : ℕ} (F : Form A m)

/-- Centers awaiting their first active label. -/
def zeroSet (seen : Finset (Label A m)) : Set A := {x | ∀ q ∈ seen, F.gate q x = 0}

def cloud (s : A) (D : Set A) (q : Label A m) : Set A :=
  {y | ∃ x ∈ D, ∃ k : ℤ, y = x+q.dir+k • s ∨ y = x-q.dir+k • s}

omit [Fintype A] in
theorem cloud_mono (s : A) {D D' : Set A} (h : D' ⊆ D) (q : Label A m) :
    cloud s D' q ⊆ cloud s D q := by
  rintro y ⟨x,hx,k,hk⟩
  exact ⟨x,h hx,k,hk⟩

omit [Fintype A] in
theorem cloud_shift (s : A) (D : Set A) (q : Label A m) (y : A) :
    y+s ∈ cloud s D q ↔ y ∈ cloud s D q := by
  constructor
  · rintro ⟨x,hx,k,h|h⟩
    · exact ⟨x,hx,k-1,Or.inl (by rw [sub_zsmul,one_zsmul]; rw [← add_right_cancel_iff (a:=s)]; abel_nf at *; assumption)⟩
    · exact ⟨x,hx,k-1,Or.inr (by rw [sub_zsmul,one_zsmul]; rw [← add_right_cancel_iff (a:=s)]; abel_nf at *; assumption)⟩
  · rintro ⟨x,hx,k,rfl|rfl⟩
    · exact ⟨x,hx,k+1,Or.inl (by rw [add_zsmul,one_zsmul]; abel)⟩
    · exact ⟨x,hx,k+1,Or.inr (by rw [add_zsmul,one_zsmul]; abel)⟩

/-- A class can be removed once its centers and outside orbits have been covered. -/
structure ClassBound (s : A) (seen remaining : Finset (Label A m)) (w : A → ℤ) where
  group : Finset (Label A m)
  nonempty : group.Nonempty
  sub : group ⊆ remaining
  q : Label A m
  member : q ∈ group
  apart : ∀ r ∈ remaining \ group, Disjoint (cloud s (F.zeroSet seen) q)
    (cloud s (F.zeroSet seen) r)
  bound : mass w (F.zeroSet seen ∩ {x | F.Live group x}) +
    mass w (cloud s (F.zeroSet seen) q) ≤ 0

theorem process_classes (s : A) (w : A → ℤ) (start R : Finset (Label A m))
    (W : Set A) (outside : ∀ x ∈ W, w x + w (x+s) ≤ 0)
    (stable : ∀ x, x+s ∈ W ↔ x ∈ W)
    (available : ∀ q ∈ R, cloud s (F.zeroSet start) q ⊆ W)
    (take : ∀ seen rem : Finset (Label A m), start ⊆ seen → rem ⊆ R →
      (F.zeroSet seen).Nonempty → rem.Nonempty → Nonempty (F.ClassBound s seen rem w)) :
    mass w (F.zeroSet start ∩ {x | F.Live R x}) + mass w W ≤ 0 := by
  classical
  suffices loop : ∀ (n : ℕ) (seen rem : Finset (Label A m)) (Z : Set A),
      rem.card = n → start ⊆ seen → rem ⊆ R → Z ⊆ W →
      (∀ x, x+s ∈ Z ↔ x ∈ Z) → (∀ q ∈ rem, cloud s (F.zeroSet seen) q ⊆ Z) →
      mass w (F.zeroSet seen ∩ {x | F.Live rem x}) + mass w Z ≤ 0 by
    exact loop R.card start R W rfl (fun _ h => h) (fun _ h => h) (fun _ h => h) stable available
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro seen rem Z hcard hs hr hZ hstable hav
    by_cases work : (F.zeroSet seen).Nonempty ∧ rem.Nonempty
    · obtain ⟨g⟩ := take seen rem hs hr work.1 work.2
      let K := cloud s (F.zeroSet seen) g.q
      have hK : K ⊆ Z := hav _ (g.sub g.member)
      have hlt : (rem \ g.group).card < n := by
        rw [← hcard]
        apply Finset.card_lt_card
        exact Finset.sdiff_ssubset g.sub g.nonempty
      have hDom : F.zeroSet (seen ∪ g.group) ⊆ F.zeroSet seen := by
        intro x hx q hq
        exact hx q (Finset.mem_union_left _ hq)
      have htail := ih _ hlt (seen ∪ g.group) (rem \ g.group) (Z \ K) rfl
        (hs.trans Finset.subset_union_left) (Finset.sdiff_subset.trans hr)
        (fun _ hx => hZ hx.1)
        (by intro x; simp only [Set.mem_sdiff,hstable,K,cloud_shift])
        (by
          intro q hq x hx
          have old := cloud_mono s hDom q hx
          exact ⟨hav q (Finset.mem_sdiff.mp hq).1 old,
            fun hi => Set.disjoint_left.mp (g.apart q hq) hi old⟩)
      let D := F.zeroSet seen ∩ {x | F.Live rem x}
      let G := F.zeroSet seen ∩ {x | F.Live g.group x}
      have subG : G ⊆ D := by
        rintro x ⟨hx,q,hq,h⟩
        exact ⟨hx,q,g.sub hq,h⟩
      have heq : D \ G = F.zeroSet (seen ∪ g.group) ∩ {x | F.Live (rem \ g.group) x} := by
        ext x
        simp only [D,G,Set.mem_sdiff,Set.mem_inter_iff,Set.mem_ofPred_eq,zeroSet,
          Live,Finset.mem_union,Finset.mem_sdiff]
        aesop
      have a := mass_split w D G subG
      have b := mass_split w Z K hK
      rw [heq] at a
      have c : mass w G + mass w K ≤ 0 := g.bound
      change mass w D + mass w Z ≤ 0
      omega
    · have hempty : F.zeroSet seen ∩ {x | F.Live rem x} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx,q,hq,_⟩
        exact work ⟨⟨x,hx⟩,q,hq⟩
      rw [hempty,mass_empty,zero_add]
      exact mass_nonpos_of_cycle w Z (Equiv.addRight s) hstable
        (fun x hx => outside x (hZ hx))

end Form
end ProbeCover

end

section

open Classical
open scoped BigOperators
namespace ProbeCover

variable {A : Type*} [AddCommGroup A]

/-- Natural coordinates on the actual circle generated by a direction. -/
noncomputable def circular (s : A) : ZMod (addOrderOf s) →+ A :=
  ZMod.lift _ ⟨zmultiplesHom A s,by simp⟩

@[simp] theorem circular_cast (s : A) (k : ℤ) : circular s (k : ZMod (addOrderOf s)) = k • s := by
  simp [circular]

@[simp] theorem circular_one (s : A) : circular s 1 = s := by
  simpa using circular_cast s 1

theorem circular_injective (s : A) : Function.Injective (circular s) := by
  intro x y eq
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
  rw [circular_cast,circular_cast] at eq
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub a b _).mpr
  apply addOrderOf_dvd_iff_zsmul_eq_zero.mpr
  simp [sub_zsmul,eq]

/-- Support and weight of an honest circle, independent of the choice of its initial point. -/
def orbitAt (s x : A) : Set A := {y | ∃ k : ℤ, y = x+k • s}

theorem orbitAt_translate (s x : A) (k : ℤ) : orbitAt s (x+k • s) = orbitAt s x := by
  ext y
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨k+j,by rw [add_zsmul]; abel⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j-k,by rw [sub_zsmul]; abel⟩

theorem orbitAt_eq_of_mem {s x y : A} (h : y ∈ orbitAt s x) : orbitAt s y = orbitAt s x := by
  obtain ⟨k,rfl⟩ := h
  exact orbitAt_translate _ _ _

theorem mass_image_of_inj {V I : Type*} [Fintype V] [Fintype I] (f : I → V)
    (hf : Function.Injective f) (w : V → ℤ) :
    mass w (Set.range f) = ∑ i, w (f i) := by
  classical
  unfold mass
  have set_eq : Finset.univ.filter (fun x : V => x ∈ Set.range f) = Finset.univ.image f := by
    ext x
    simp
  calc
    _ = ∑ x ∈ Finset.univ.filter (fun x : V => x ∈ Set.range f), w x := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x ∈ Set.range f <;> simp [h]
    _ = _ := by rw [set_eq,Finset.sum_image hf.injOn]

theorem mass_orbitAt [Fintype A] (s x : A) [NeZero (addOrderOf s)] (w : A → ℤ) :
    mass w (orbitAt s x) = ∑ i : ZMod (addOrderOf s), w (x+circular s i) := by
  let f (i : ZMod (addOrderOf s)) := x + circular s i
  have eq : orbitAt s x = Set.range f := by
    ext y
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨(k : ZMod (addOrderOf s)),by simp [f]⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨k,rfl⟩ := ZMod.intCast_surjective i
      exact ⟨k,by simp [f]⟩
  rw [eq]
  exact mass_image_of_inj f (fun x y h => circular_injective s (add_left_cancel h)) w

/-- Splitting any resource into disjoint fibers lets their masses be summed. -/
theorem mass_partition {V I : Type*} [Fintype V] [Fintype I] (w : V → ℤ)
    (S : Set V) (T : I → Set V) (unique : ∀ x, (x ∈ S ↔ ∃ i, x ∈ T i))
    (disj : ∀ {i j x}, x ∈ T i → x ∈ T j → i = j) :
    mass w S = ∑ i, mass w (T i) := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x ∈ S
  · obtain ⟨i,hi⟩ := (unique x).mp h
    rw [if_pos h,Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      exact if_neg (fun hx => hj (disj hx hi))
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun hi => h ((unique x).mpr ⟨i,hi⟩))

end ProbeCover

end

section

namespace ProbeCover.Form

variable {A : Type*} [AddCommGroup A] {m : ℕ}

theorem coarse_period_iff (H : AddSubgroup A) (s : A) (k : ℤ) :
    k • s ∈ H ↔ (addOrderOf (QuotientAddGroup.mk' H s) : ℤ) ∣ k := by
  rw [addOrderOf_dvd_iff_zsmul_eq_zero, ← map_zsmul]
  exact (QuotientAddGroup.eq_zero_iff (k • s)).symm

theorem coarse_period_mem (H : AddSubgroup A) (s : A) :
    addOrderOf (QuotientAddGroup.mk' H s) • s ∈ H := by
  have h := (coarse_period_iff H s (addOrderOf (QuotientAddGroup.mk' H s))).mpr (dvd_refl _)
  simpa using h

/-- An odd index gives a small even representative of every residue class. -/
theorem short_even_representative (k l : ℤ) (hl : 0<l) (ho : Odd l) :
    ∃ u z : ℤ, Even u ∧ -l<u ∧ u<l ∧ k=u+l*z := by
  let a := k%l
  have h0 : 0≤a := Int.emod_nonneg _ (by omega)
  have h1 : a<l := Int.emod_lt_of_pos _ hl
  have he : a+l*(k/l)=k := Int.emod_add_mul_ediv _ _
  by_cases ha : Even a
  · exact ⟨a,k/l,ha,by omega,h1,he.symm⟩
  · obtain ⟨j,hj⟩ := ho
    have hint : a%2=1 := by
      by_contra h
      apply ha
      exact ⟨a/2,by omega⟩
    refine ⟨a-l,k/l+1,⟨a/2-j,by omega⟩,?_,by omega,?_⟩
    · have : 0<a := by omega
      omega
    · rw [mul_add,mul_one]
      omega

theorem normalized_difference (H : AddSubgroup A) (s r q : A) (l : ℕ)
    (hl : 0<l) (ho : Odd (l : ℤ)) (hs : l • s ∈ H)
    (h : r-q ∈ H ⊔ AddSubgroup.zmultiples s) :
    ∃ d : H, ∃ u : ℤ, Even u ∧ -(l : ℤ)<u ∧ u<l ∧ r=q+(d:A)+u • s := by
  obtain ⟨v,hv,w,hw,he⟩ := AddSubgroup.mem_sup.mp h
  obtain ⟨k,rfl⟩ := hw
  obtain ⟨u,z,hu,hu₁,hu₂,hk⟩ := short_even_representative k l (by exact_mod_cast hl) ho
  refine ⟨⟨v+z • (l • s),H.add_mem hv (H.zsmul_mem hs z)⟩,u,hu,hu₁,hu₂,?_⟩
  change v+k • s=r-q at he
  rw [hk,add_zsmul,mul_comm (l:ℤ) z,mul_zsmul,natCast_zsmul] at he
  change r=q+(v+z • (l • s))+u • s
  rw [← sub_add_cancel r q,← he]
  abel

end ProbeCover.Form

end

section

open Classical
namespace ProbeCover.Form

variable {A : Type*} [AddCommGroup A] {m : ℕ} (F : Form A m)

def zeroGroup (seen : Finset (Label A m)) : AddSubgroup A where
  carrier := {a | ∀ q ∈ seen, F.B a q.dir = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb q hq
    simp [map_add,ha q hq,hb q hq]
  neg_mem' := by
    intro a ha q hq
    simp [ha q hq]

theorem shift_zero_iff (E : Finset (Label A m)) {o : A} (ho : o ∈ F.zeroSet E) (v : A) :
    o+v ∈ F.zeroSet E ↔ v ∈ F.zeroGroup E := by
  constructor
  · intro h q hq
    have a := ho q hq
    change q.bias + F.B o q.dir = 0 at a
    have b := h q hq
    simp only [gate,map_add,AddMonoidHom.add_apply,← add_assoc,a,zero_add] at b
    exact b
  · intro h q hq
    simp [gate,map_add,h q hq]
    exact ho q hq

theorem zero_iff_sub (E : Finset (Label A m)) {o : A} (ho : o ∈ F.zeroSet E) (v : A) :
    v ∈ F.zeroSet E ↔ v-o ∈ F.zeroGroup E := by
  simpa only [add_sub_cancel] using F.shift_zero_iff E ho (v-o)

def orbitGroup (s : A) (E : Finset (Label A m)) : AddSubgroup A :=
  F.zeroGroup E ⊔ AddSubgroup.zmultiples s

theorem orbit_mem (s : A) (E : Finset (Label A m)) (a : A) :
    a ∈ F.orbitGroup s E ↔ ∃ v ∈ F.zeroGroup E, ∃ k : ℤ, a = v+k • s := by
  rw [orbitGroup, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨v,hv,z,⟨k,rfl⟩,rfl⟩
    exact ⟨v,hv,k,rfl⟩
  · rintro ⟨v,hv,k,rfl⟩
    exact ⟨v,hv,k • s,⟨k,rfl⟩,rfl⟩

/-- A group's two outside resources are the two signed cosets of the orbit group. -/
theorem cloud_iff (s : A) (E : Finset (Label A m)) {o : A} (ho : o ∈ F.zeroSet E)
    (q : Label A m) (y : A) :
    y ∈ cloud s (F.zeroSet E) q ↔
       y-o-q.dir ∈ F.orbitGroup s E ∨ y-o+q.dir ∈ F.orbitGroup s E := by
  rw [F.orbit_mem,F.orbit_mem]
  constructor
  · rintro ⟨z,hz,k,rfl|rfl⟩
    · exact Or.inl ⟨z-o,(F.zero_iff_sub E ho z).mp hz,k,by abel⟩
    · exact Or.inr ⟨z-o,(F.zero_iff_sub E ho z).mp hz,k,by abel⟩
  · rintro (⟨v,hv,k,h⟩|⟨v,hv,k,h⟩)
    · exact ⟨o+v,(F.shift_zero_iff E ho v).mpr hv,k,Or.inl (by calc
        y = (v+k • s)+o+q.dir := by rw [← h]; abel
        _ = _ := by abel)⟩
    · exact ⟨o+v,(F.shift_zero_iff E ho v).mpr hv,k,Or.inr (by calc
        y = (v+k • s)+o-q.dir := by rw [← h]; abel
        _ = _ := by abel)⟩

noncomputable def classAt (E rem : Finset (Label A m)) (s : A) (q : Label A m) :=
  rem.filter fun r => r.dir-q.dir ∈ F.orbitGroup s E ∨ r.dir+q.dir ∈ F.orbitGroup s E

theorem class_member (E R : Finset (Label A m)) (s : A) {q : Label A m} (hq : q ∈ R) :
    q ∈ F.classAt E R s q := by
  simp [classAt,hq]

theorem class_apart (E R : Finset (Label A m)) (s : A) {o : A} (ho : o ∈ F.zeroSet E)
    (q : Label A m) {r : Label A m} (hr : r ∈ R \ F.classAt E R s q) :
    Disjoint (cloud s (F.zeroSet E) q) (cloud s (F.zeroSet E) r) := by
  refine Set.disjoint_left.mpr ?_
  intro y hy hy'
  let H := F.orbitGroup s E
  have contra : ¬(r.dir-q.dir ∈ H ∨ r.dir+q.dir ∈ H) := by
    intro h
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hr).1,h⟩)
  apply contra
  rcases (F.cloud_iff s E ho q y).mp hy with a|a <;>
    rcases (F.cloud_iff s E ho r y).mp hy' with b|b
  · exact Or.inl (by convert H.sub_mem a b using 1 <;> abel)
  · exact Or.inr (by convert H.sub_mem b a using 1 <;> abel)
  · exact Or.inr (by convert H.sub_mem a b using 1 <;> abel)
  · exact Or.inl (by convert H.sub_mem b a using 1 <;> abel)

end ProbeCover.Form

end

section

open Classical
open scoped BigOperators
namespace ProbeCover

variable {A : Type*} [AddCommGroup A] {m : ℕ}

namespace Circles

noncomputable abbrev fineIndex (H : AddSubgroup A) (s : A) := addOrderOf (QuotientAddGroup.mk' H s)
noncomputable def gen (H : AddSubgroup A) (s : A) : H :=
  ⟨fineIndex H s • s,Form.coarse_period_mem H s⟩
noncomputable abbrev inner (H : AddSubgroup A) (s : A) := AddSubgroup.zmultiples (gen H s)
abbrev W (H : AddSubgroup A) (s : A) := H ⧸ inner H s
noncomputable abbrev idx (H : AddSubgroup A) (s : A) := QuotientAddGroup.mk' (inner H s)
noncomputable def rep (H : AddSubgroup A) (s : A) (i : W H s) : H :=
  (QuotientAddGroup.mk'_surjective (inner H s) i).choose
@[simp] theorem idx_rep (H : AddSubgroup A) (s : A) (i : W H s) : idx H s (rep H s i) = i :=
  (QuotientAddGroup.mk'_surjective (inner H s) i).choose_spec

theorem same_idx (H : AddSubgroup A) (s : A) (x y : H) :
    idx H s x = idx H s y ↔ ∃ k : ℤ, (x:A)=(y:A)+k • ((gen H s):A) := by
  change ((x : W H s) = y) ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem]
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,by
      have hh := congrArg (fun z : H => (z:A)) h
      change k • ((gen H s):A) = (x:A)-(y:A) at hh
      rw [hh]; abel⟩
  · rintro ⟨k,h⟩
    exact ⟨k,Subtype.ext (by change k • ((gen H s):A) = (x:A)-(y:A); rw [h]; abel)⟩

theorem idx_of_fine_eq (H : AddSubgroup A) (s : A) (x y : H) (k : ℤ)
    (h : (x:A)=(y:A)+k • s) : idx H s x = idx H s y := by
  have mem : k • s ∈ H := by convert H.sub_mem x.2 y.2 using 1; rw [h]; abel
  obtain ⟨j,hj⟩ := (Form.coarse_period_iff H s k).mp mem
  apply (same_idx H s x y).mpr
  refine ⟨j,?_⟩
  change (x:A)=(y:A)+j • (fineIndex H s • s)
  rw [h,hj,mul_comm,mul_zsmul,natCast_zsmul]

theorem orbit_coarse_rebase (H : AddSubgroup A) (s o : A) (x : H) :
    orbitAt (gen H s : A) (o+(rep H s (idx H s x):A)) = orbitAt (gen H s:A) (o+(x:A)) := by
  obtain ⟨k,hk⟩ := (same_idx H s _ x).mp (idx_rep H s _)
  rw [hk,← add_assoc,orbitAt_translate]

theorem orbit_fine_rebase (H : AddSubgroup A) (s o d : A) (x : H) :
    orbitAt s (o+(rep H s (idx H s x):A)+d) = orbitAt s (o+(x:A)+d) := by
  obtain ⟨k,hk⟩ := (same_idx H s _ x).mp (idx_rep H s _)
  change (rep H s (idx H s x):A)=(x:A)+k • (fineIndex H s • s) at hk
  have eq : o+(rep H s (idx H s x):A)+d = (o+(x:A)+d)+(k*(fineIndex H s:ℤ)) • s := by
    rw [hk,mul_zsmul,natCast_zsmul]; abel
  rw [eq,orbitAt_translate]

def fineSide (H : AddSubgroup A) (s o d : A) : Set A :=
  {z | ∃ h : H, z ∈ orbitAt s (o+(h:A)+d)}

theorem fine_unique (H : AddSubgroup A) (s o d : A) (i j : W H s) {z : A}
    (hi : z ∈ orbitAt s (o+(rep H s i:A)+d)) (hj : z ∈ orbitAt s (o+(rep H s j:A)+d)) : i=j := by
  obtain ⟨k,hk⟩ := hi
  obtain ⟨l,hl⟩ := hj
  rw [← idx_rep H s i,← idx_rep H s j]
  apply idx_of_fine_eq H s _ _ (l-k)
  have h := hk.symm.trans hl
  rw [sub_zsmul]
  calc
    _ = (o+(rep H s i:A)+d+k • s) - o - d - k • s := by abel
    _ = _ := by rw [h]; abel

theorem mass_sides [Fintype A] (H : AddSubgroup A) (s o d : A) [Fintype (W H s)] (w : A → ℤ) :
    mass w (fineSide H s o d) = ∑ i : W H s, mass w (orbitAt s (o+(rep H s i:A)+d)) := by
  apply mass_partition
  · intro y
    constructor
    · rintro ⟨h,hh⟩
      exact ⟨idx H s h,by rwa [orbit_fine_rebase]⟩
    · rintro ⟨i,hi⟩
      exact ⟨rep H s i,hi⟩
  · exact fun hi hj => fine_unique H s o d _ _ hi hj

theorem mass_centers [Fintype A] (H : AddSubgroup A) (s o : A) [Fintype (W H s)]
    (D V : Set A) (hD : ∀ y, y ∈ D ↔ y-o ∈ H) (w : A → ℤ) :
    mass w (D ∩ V) = ∑ i : W H s, mass w (orbitAt (gen H s:A) (o+(rep H s i:A)) ∩ V) := by
  apply mass_partition
  · intro y
    constructor
    · rintro ⟨hd,hv⟩
      let x : H := ⟨y-o,(hD y).mp hd⟩
      refine ⟨idx H s x,?_,hv⟩
      rw [orbit_coarse_rebase]
      exact ⟨0,by simp [x,add_comm]⟩
    · rintro ⟨i,⟨k,rfl⟩,hv⟩
      refine ⟨(hD _).mpr ?_,hv⟩
      convert H.add_mem (rep H s i).2 (H.zsmul_mem (gen H s).2 k) using 1
      abel
  · rintro i j y ⟨⟨k,hk⟩,_⟩ ⟨⟨l,hl⟩,_⟩
    rw [← idx_rep H s i,← idx_rep H s j]
    apply (same_idx H s _ _).mpr
    refine ⟨l-k,?_⟩
    have h := hk.symm.trans hl
    rw [sub_zsmul]
    calc
      _ = (o+(rep H s i:A)+k • (gen H s:A))-o-k • (gen H s:A) := by abel
      _ = _ := by rw [h]; abel

end Circles
end ProbeCover

end

section

namespace MatchingResearch.GroupStage

variable {A R I : Type*} [AddCommGroup A] [AddCommGroup R]

/-- Pairing against a fixed second argument. -/
def leftCharacter (B : A →+ A →+ R) (y : A) : A →+ R where
  toFun x := B x y
  map_zero' := by simp
  map_add' x z := by simp

/-- The difference character on the coarse circle quotient. -/
def coarseCharacter (B : A →+ A →+ R) (H : AddSubgroup A) (N : AddSubgroup H)
    (d : H) (orth : ∀ z ∈ N, B (z : A) (d : A) = 0) : H ⧸ N →+ R :=
  QuotientAddGroup.lift N ((leftCharacter B d).comp H.subtype) orth

@[simp] theorem coarseCharacter_mk (B : A →+ A →+ R) (H : AddSubgroup A)
    (N : AddSubgroup H) (d x : H) (orth : ∀ z ∈ N, B (z : A) (d : A) = 0) :
    coarseCharacter B H N d orth (QuotientAddGroup.mk' N x) = B (x : A) d := rfl

/-- Common internal directions are perpendicular to the coarse-period subgroup. -/
theorem orth_zmultiples (B : A →+ A →+ R) (H : AddSubgroup A)
    (s : A) (l : ℕ) (hs : l • s ∈ H) (hperp : ∀ h : H, B s (h : A) = 0)
    (d : H) : ∀ z ∈ AddSubgroup.zmultiples (⟨l • s, hs⟩ : H), B (z : A) (d : A) = 0 := by
  intro z hz
  obtain ⟨k, rfl⟩ := hz
  simp [hperp]

/-- On the center coset the two original characters differ by a character on the quotient. -/
theorem coarse_delta (B : A →+ A →+ R) (H : AddSubgroup A) (N : AddSubgroup H)
    (x₀ s r q : A) (u : ℤ) (d : H) (hr : r = q + (d : A) + u • s)
    (hs : ∀ x : H, B (x : A) s = 0)
    (orth : ∀ z ∈ N, B (z : A) (d : A) = 0)
    (cr cq : R) (x : H) :
    (cr + B (x₀ + (x : A)) r) - (cq + B (x₀ + (x : A)) q) =
      (cr + B x₀ r - (cq + B x₀ q)) +
      coarseCharacter B H N d orth (QuotientAddGroup.mk' N x) := by
  rw [coarseCharacter_mk, hr]
  simp [hs]
  abel

/-- Encoding the inactive case by zero displacement permits an empty index type. -/
def step {W : Type*} [AddCommGroup W] (d : I → W) (label : Option (I × Bool)) : W :=
  match label with
  | none => 0
  | some (i, true) => d i
  | some (i, false) => -d i

@[simp] theorem map_step {W V : Type*} [AddCommGroup W] [AddCommGroup V]
    (F : W →+ V) (d : I → W) (l : Option (I × Bool)) :
    F (step d l) = step (fun i => F (d i)) l := by
  rcases l with _|⟨i,b⟩
  · simp [step]
  · cases b <;> simp [step]

/-- A permutation prescribed on affine signatures lifts along its signed translation labels. -/
def liftSignaturePerm {W V : Type*} [AddCommGroup W] [AddCommGroup V]
    (F : W →+ V) (offset : V) (d : I → W) (label : V → Option (I × Bool))
    (p : Equiv.Perm V)
    (hp : ∀ y, p y = y + step (fun i => F (d i)) (label y)) : Equiv.Perm W where
  toFun x := x + step d (label (offset + F x))
  invFun y := y - step d (label (p.symm (offset + F y)))
  left_inv x := by
    have h : offset + F (x + step d (label (offset + F x))) = p (offset + F x) := by
      rw [hp, map_add, map_step, add_assoc]
    dsimp only
    rw [h, Equiv.symm_apply_apply, add_sub_cancel_right]
  right_inv y := by
    let z := p.symm (offset + F y)
    have h₁ : z + F (step d (label z)) = offset + F y := by
      rw [map_step, ← hp, Equiv.apply_symm_apply]
    have h₂ : offset + F (y - step d (label z)) = z := by
      rw [map_sub, ← add_sub_assoc, ← h₁, add_sub_cancel_right]
    change y - step d (label z) + step d (label (offset + F (y - step d (label z)))) = y
    rw [h₂, sub_add_cancel]

@[simp] theorem liftSignaturePerm_apply {W V : Type*} [AddCommGroup W] [AddCommGroup V]
    (F : W →+ V) (offset : V) (d : I → W) (l : V → Option (I × Bool))
    (p : Equiv.Perm V) (hp : ∀ y, p y = y + step (fun i => F (d i)) (l y)) (x : W) :
    liftSignaturePerm F offset d l p hp x = x + step d (l (offset + F x)) := rfl

end MatchingResearch.GroupStage

end

section

namespace ProbeCover.Form

variable {A : Type*} [AddCommGroup A] {m : ℕ}

private def innerLift (F : Form A m) (H : AddSubgroup A) (N : AddSubgroup H)
    (rad : ∀ z ∈ N, ∀ x : H, F.B (z : A) (x : A) = 0) (x : H) :
    H ⧸ N →+ ZMod m :=
  QuotientAddGroup.lift N ((F.B (x : A)).comp H.subtype) (by
    intro z hz
    change F.B (x : A) (z : A) = 0
    rw [F.skew, rad z hz x, neg_zero])

private def innerFamily (F : Form A m) (H : AddSubgroup A) (N : AddSubgroup H)
    (rad : ∀ z ∈ N, ∀ x : H, F.B (z : A) (x : A) = 0) :
    H →+ ((H ⧸ N) →+ ZMod m) where
  toFun := innerLift F H N rad
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective N y
    change F.B (0 : A) (z : A) = 0
    simp
  map_add' x y := by
    apply AddMonoidHom.ext
    intro w
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective N w
    change F.B ((x : A)+(y : A)) (z : A) = F.B (x : A) (z : A) + F.B (y : A) (z : A)
    simp

/-- The form induced on the space of coarse center circles. -/
def circleQuotientForm (F : Form A m) (H : AddSubgroup A) (N : AddSubgroup H)
    (rad : ∀ z ∈ N, ∀ x : H, F.B (z : A) (x : A) = 0) : Form (H ⧸ N) m where
  B := QuotientAddGroup.lift N (innerFamily F H N rad) (by
    intro z hz
    apply AddMonoidHom.ext
    intro w
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective N w
    exact rad z hz x)
  alternating x := by
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective N x
    exact F.alternating z

@[simp] theorem circleQuotientForm_mk (F : Form A m) (H : AddSubgroup A) (N : AddSubgroup H)
    (rad : ∀ z ∈ N, ∀ x : H, F.B (z : A) (x : A) = 0) (x y : H) :
    (F.circleQuotientForm H N rad).B (QuotientAddGroup.mk' N x)
      (QuotientAddGroup.mk' N y) = F.B (x : A) (y : A) := rfl

/-- The bias records the center-coset origin, while the direction is the normalized difference. -/
def circleDiffLabel (F : Form A m) (H : AddSubgroup A) (N : AddSubgroup H)
    (x₀ : A) (q r : Label A m) (d : H) : Label (H ⧸ N) m :=
  ⟨QuotientAddGroup.mk' N d, F.gate r x₀ - F.gate q x₀⟩

@[simp] theorem circleDiff_gate (F : Form A m) (H : AddSubgroup A) (N : AddSubgroup H)
    (rad : ∀ z ∈ N, ∀ x : H, F.B (z : A) (x : A) = 0)
    (x₀ s : A) (q r : Label A m) (u : ℤ) (d x : H)
    (hr : r.dir = q.dir + (d : A) + u • s) (hs : ∀ y : H, F.B (y : A) s = 0) :
    (F.circleQuotientForm H N rad).gate (F.circleDiffLabel H N x₀ q r d)
      (QuotientAddGroup.mk' N x) = F.gate r (x₀+(x : A)) - F.gate q (x₀+(x : A)) := by
  exact (MatchingResearch.GroupStage.coarse_delta F.B H N x₀ s r.dir q.dir u d hr hs
    (fun z hz => rad z hz d) r.bias q.bias x).symm

end ProbeCover.Form

end

section

namespace ProbeCover.Form

variable {A : Type*} [AddCommGroup A] {m : ℕ}

open Classical in
noncomputable def circleLabels (F : Form A m) (H : AddSubgroup A) (N : AddSubgroup H)
    (x₀ : A) (q : Label A m) (S : Finset (Label A m)) (d : S → H) : Finset (Label (H ⧸ N) m) :=
  S.attach.image fun r => F.circleDiffLabel H N x₀ q r.val (d r)

theorem circleLabels_card_le (F : Form A m) (H : AddSubgroup A) (N : AddSubgroup H)
    (x₀ : A) (q : Label A m) (S : Finset (Label A m)) (d : S → H) :
    (F.circleLabels H N x₀ q S d).card ≤ S.card := by
  classical
  exact (Finset.card_image_le.trans (le_of_eq (Finset.card_attach (s:=S))))

theorem circleLabels_card_lt (F : Form A m) (H : AddSubgroup A) (N : AddSubgroup H)
    (x₀ : A) (q : Label A m) (S Q : Finset (Label A m)) (d : S → H)
    (hSQ : S ⊆ Q) (hq : q ∈ Q) (hqn : q ∉ S) :
    (F.circleLabels H N x₀ q S d).card < Q.card := by
  classical
  apply lt_of_le_of_lt (F.circleLabels_card_le H N x₀ q S d)
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨hSQ,fun h => hqn (h ▸ hq)⟩

theorem circleLabels_mem_iff (F : Form A m) (H : AddSubgroup A) (N : AddSubgroup H)
    (x₀ : A) (q : Label A m) (S : Finset (Label A m)) (d : S → H) (v : Label (H ⧸ N) m) :
    v ∈ F.circleLabels H N x₀ q S d ↔ ∃ r : S, F.circleDiffLabel H N x₀ q r.val (d r) = v := by
  classical
  simp [circleLabels]

theorem circleLive_iff (F : Form A m) (H : AddSubgroup A) (N : AddSubgroup H)
    (rad : ∀ z ∈ N, ∀ x : H, F.B (z : A) (x : A) = 0)
    (x₀ s : A) (q : Label A m) (S : Finset (Label A m)) (d : S → H) (u : S → ℤ)
    (hr : ∀ r : S, r.val.dir = q.dir+(d r : A)+u r • s)
    (hs : ∀ y : H, F.B (y : A) s = 0) (x : H) :
    (F.circleQuotientForm H N rad).Live (F.circleLabels H N x₀ q S d) (QuotientAddGroup.mk' N x) ↔
      ∃ r : S, F.gate r.val (x₀+(x:A)) ≠ F.gate q (x₀+(x:A)) := by
  constructor
  · rintro ⟨v,hv,hg⟩
    obtain ⟨r,rfl⟩ := (F.circleLabels_mem_iff H N x₀ q S d v).mp hv
    rw [F.circleDiff_gate H N rad x₀ s q r (u r) (d r) x (hr r) hs] at hg
    exact ⟨r,sub_ne_zero.mp hg⟩
  · rintro ⟨r,hg⟩
    refine ⟨_,(F.circleLabels_mem_iff H N x₀ q S d _).mpr ⟨r,rfl⟩,?_⟩
    rw [F.circleDiff_gate H N rad x₀ s q r (u r) (d r) x (hr r) hs]
    exact sub_ne_zero.mpr hg

theorem circleMove_iff (F : Form A m) (H : AddSubgroup A) (N : AddSubgroup H)
    (rad : ∀ z ∈ N, ∀ x : H, F.B (z : A) (x : A) = 0)
    (x₀ s : A) (q : Label A m) (S : Finset (Label A m)) (d : S → H) (u : S → ℤ)
    (hr : ∀ r : S, r.val.dir = q.dir+(d r : A)+u r • s)
    (hs : ∀ y : H, F.B (y : A) s = 0) (x : H) (v : H ⧸ N) :
    (F.circleQuotientForm H N rad).Move (F.circleLabels H N x₀ q S d) (QuotientAddGroup.mk' N x) v ↔
    ∃ r : S, F.gate r.val (x₀+(x:A)) ≠ F.gate q (x₀+(x:A)) ∧
      (v = QuotientAddGroup.mk' N (x+d r) ∨ v = QuotientAddGroup.mk' N (x-d r)) := by
  constructor
  · rintro ⟨l,hl,hg,hv⟩
    obtain ⟨r,rfl⟩ := (F.circleLabels_mem_iff H N x₀ q S d l).mp hl
    rw [F.circleDiff_gate H N rad x₀ s q r (u r) (d r) x (hr r) hs] at hg
    exact ⟨r,sub_ne_zero.mp hg,by simpa [circleDiffLabel] using hv⟩
  · rintro ⟨r,hg,hv⟩
    refine ⟨_,(F.circleLabels_mem_iff H N x₀ q S d _).mpr ⟨r,rfl⟩,?_,?_⟩
    · rw [F.circleDiff_gate H N rad x₀ s q r (u r) (d r) x (hr r) hs]
      exact sub_ne_zero.mpr hg
    · simpa [circleDiffLabel] using hv

/-- Apply the smaller-label score hypothesis and decode a real signed difference at each circle. -/
theorem circlePerm_of_smaller (F : Form A m) (H : AddSubgroup A) (N : AddSubgroup H)
    [Fintype (H ⧸ N)] (rad : ∀ z ∈ N, ∀ x : H, F.B (z : A) (x : A) = 0)
    (x₀ s : A) (q : Label A m) (S Q : Finset (Label A m)) (d : S → H) (u : S → ℤ)
    (hr : ∀ r : S, r.val.dir = q.dir+(d r : A)+u r • s) (hs : ∀ y : H, F.B (y : A) s = 0)
    (hSQ : S ⊆ Q) (hq : q ∈ Q) (hqn : q ∉ S)
    (ih : ∀ T : Finset (Label (H ⧸ N) m), T.card < Q.card → (F.circleQuotientForm H N rad).Score T) :
    ∃ π : Equiv.Perm (H ⧸ N), ∀ x : H,
      ((∀ r : S, F.gate r.val (x₀+(x:A)) = F.gate q (x₀+(x:A))) ∧
        π (QuotientAddGroup.mk' N x) = QuotientAddGroup.mk' N x) ∨
      ∃ r : S, F.gate r.val (x₀+(x:A)) ≠ F.gate q (x₀+(x:A)) ∧
        (π (QuotientAddGroup.mk' N x) = QuotientAddGroup.mk' N (x+d r) ∨
         π (QuotientAddGroup.mk' N x) = QuotientAddGroup.mk' N (x-d r)) := by
  classical
  obtain ⟨π,hπ⟩ := (F.circleQuotientForm H N rad).cover_of_score
    (ih (F.circleLabels H N x₀ q S d) (F.circleLabels_card_lt H N x₀ q S Q d hSQ hq hqn))
  refine ⟨π,fun x => ?_⟩
  rcases hπ (QuotientAddGroup.mk' N x) with h|⟨no,fixed⟩
  · exact Or.inr ((F.circleMove_iff H N rad x₀ s q S d u hr hs x _).mp h)
  · refine Or.inl ⟨fun r => ?_,fixed⟩
    by_contra bad
    exact no ((F.circleLive_iff H N rad x₀ s q S d u hr hs x).mpr ⟨r,bad⟩)

end ProbeCover.Form

end

section

open scoped BigOperators
open Classical
namespace ProbeCover

/-- The induction input at a strict cardinality bound. -/
def SmallerScore (m k : ℕ) : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A], (∀ x : A, m • x = 0) →
    ∀ (F : Form A m) (Q : Finset (Label A m)), Q.card < k → F.Score Q

/-- Local goal delegated to the coarse-circle construction. -/
def ClassEngine (m : ℕ) : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (_ann : ∀ x : A, m • x = 0)
    (F : Form A m) (Q : Finset (Label A m)), SmallerScore m Q.card →
    ∀ (s : Label A m), s ∈ Q → ∀ (w : A → ℤ), (∀ x y, F.Move Q x y → w x+w y ≤ 0) →
    ∀ (seen rem : Finset (Label A m)), s ∈ seen → rem ⊆ Q →
    (∀ r ∈ rem, F.B r.dir s.dir ≠ 0) →
    ∀ (o : A), o ∈ F.zeroSet seen → ∀ (q : Label A m), q ∈ rem →
    Nonempty (F.ClassBound s.dir seen rem w)

namespace Form

variable {A : Type} [AddCommGroup A] {m : ℕ}

def restrictForm (F : Form A m) (H : AddSubgroup A) : Form H m where
  B := {
    toFun := fun x => (F.B (x : A)).comp H.subtype
    map_zero' := by ext; simp
    map_add' := by intro x y; ext; simp
  }
  alternating x := F.alternating x

private theorem affine_sum [Fintype A] (H : AddSubgroup A) [Fintype H] (o : A)
    (D U : Set A) (hD : ∀ x, x ∈ D ↔ x-o ∈ H) (w : A → ℤ) :
    mass w (D ∩ U) = ∑ h : H, if o+(h:A) ∈ U then w (o+(h:A)) else 0 := by
  classical
  let g (x : A) := if x ∈ U then w x else 0
  have hh : (∑ h : H, g (o+(h:A))) = ∑ x ∈ Finset.univ.filter (· ∈ D), g x := by
    apply Finset.sum_bij (s:=(Finset.univ : Finset H)) (t:=Finset.univ.filter (· ∈ D)) (fun (h : H) _ => o+(h:A))
    · intro h _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply (hD _).mpr
      simpa [add_comm] using h.property
    · intro i _ j _ h
      exact Subtype.ext (add_left_cancel h)
    · intro x hx
      have xd := (hD x).mp (Finset.mem_filter.mp hx).2
      exact ⟨⟨x-o,xd⟩,Finset.mem_univ _,by change o+(x-o)=x; abel⟩
    · intro _ _; rfl
  change _ = ∑ h : H, g (o+(h:A))
  rw [hh,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases xd : x ∈ D <;> simp [g,xd]

private theorem internal_mass [Fintype A] (F : Form A m) (Q T : Finset (Label A m))
    (s : Label A m) (ann : ∀ x : A, m • x = 0) (ih : SmallerScore m Q.card)
    (hT : T ⊆ Q) (lt : T.card < Q.card) (inside : ∀ q ∈ T, F.B q.dir s.dir = 0)
    (w : A → ℤ) (hw : ∀ x y, F.Move Q x y → w x + w y ≤ 0) :
    mass w (F.zeroSet {s} ∩ {x | F.Live T x}) ≤ 0 := by
  classical
  by_cases existsO : (F.zeroSet {s}).Nonempty
  · obtain ⟨o,ho⟩ := existsO
    let H := F.zeroGroup {s}
    let _ : Fintype H := Fintype.ofFinite _
    let G := F.restrictForm H
    let label (r : T) : Label H m :=
      ⟨⟨r.val.dir,by intro q hq; have := Finset.mem_singleton.mp hq; subst q; exact inside r r.property⟩,
        F.gate r.val o⟩
    let E := T.attach.image label
    have hl (r : T) (x : H) : G.gate (label r) x = F.gate r.val (o+(x:A)) := by
      change F.gate r.val o+F.B (x:A) r.val.dir=_
      simp [gate,add_assoc]
    have he : E.card < Q.card := lt_of_le_of_lt
      (Finset.card_image_le.trans (le_of_eq (Finset.card_attach (s:=T)))) lt
    have alive (x : H) : G.Live E x ↔ F.Live T (o+(x:A)) := by
      constructor
      · rintro ⟨l,hl',ha⟩
        obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hl'
        exact ⟨r,r.property,(hl r x) ▸ ha⟩
      · rintro ⟨r,hr,ha⟩
        exact ⟨label ⟨r,hr⟩, Finset.mem_image.mpr ⟨⟨r,hr⟩,Finset.mem_attach _ _,rfl⟩,
          (hl ⟨r,hr⟩ x).symm ▸ ha⟩
    have hscore := ih H (fun x => Subtype.ext (by simpa using ann (x:A))) G E he
    have bound := hscore (fun x => w (o+(x:A))) (by
      rintro x y ⟨l,hl',hg,hmove⟩
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hl'
      apply hw
      refine ⟨r,hT r.property,(hl r x) ▸ hg,?_⟩
      rcases hmove with rfl|rfl
      · left; change o+((x:A)+r.val.dir)=o+(x:A)+r.val.dir; abel
      · right; change o+((x:A)-r.val.dir)=o+(x:A)-r.val.dir; abel)
    rw [affine_sum H o _ _ (F.zero_iff_sub {s} ho) w]
    simpa only [Set.mem_ofPred_eq,←alive] using bound
  · have he := Set.not_nonempty_iff_eq_empty.mp existsO
    simp [he,mass_empty]

/-- One strong-induction step, with one actual pivot and its internal zero-level subproblem. -/
theorem score_of_engine_step [Fintype A] (F : Form A m) (Q : Finset (Label A m))
    (ann : ∀ x : A, m • x = 0) (ih : SmallerScore m Q.card) (engine : ClassEngine m) : F.Score Q := by
  classical
  intro w hw
  by_cases hn : Q.Nonempty
  · obtain ⟨s,hs⟩ := hn
    let T := (Q.erase s).filter (fun q => F.B q.dir s.dir = 0)
    let R := Q.filter (fun q => F.B q.dir s.dir ≠ 0)
    let D := F.zeroSet ({s} : Finset (Label A m))
    let W : Set A := {x | F.gate s x ≠ 0}
    have hT : T ⊆ Q := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have hR : R ⊆ Q := Finset.filter_subset _ _
    have ht (q) (hq : q ∈ T) : F.B q.dir s.dir = 0 := (Finset.mem_filter.mp hq).2
    have hc (q) (hq : q ∈ R) : F.B q.dir s.dir ≠ 0 := (Finset.mem_filter.mp hq).2
    have hl : T.card < Q.card := lt_of_le_of_lt (Finset.card_filter_le _ _) (Finset.card_erase_lt_of_mem hs)
    have bin := F.internal_mass Q T s ann ih hT hl ht w hw
    have bout := F.process_classes s.dir w (insert s T) R W
      (by intro x hx; exact hw x _ ⟨s,hs,hx,Or.inl rfl⟩)
      (by intro x; change F.gate s (x+s.dir) ≠ 0 ↔ F.gate s x ≠ 0; rw [F.gate_add_self])
      (by
        rintro r hr y ⟨x,hx,k,rfl|rfl⟩
        · have hz := hx s (Finset.mem_insert_self _ _)
          change F.gate s (x+r.dir+k • s.dir) ≠ 0
          change s.bias+F.B x s.dir=0 at hz
          simpa [gate,map_add,F.alternating,← add_assoc,hz] using hc r hr
        · have hz := hx s (Finset.mem_insert_self _ _)
          change F.gate s (x-r.dir+k • s.dir) ≠ 0
          have g : F.gate s (x-r.dir+k • s.dir) = F.gate s x-F.B r.dir s.dir := by
            simp [gate,map_add,map_sub,F.alternating]; abel
          rw [g,hz,zero_sub,neg_ne_zero]
          exact hc r hr)
      (by
        intro seen rem hseen hrem hO hq
        obtain ⟨o,ho⟩ := hO
        obtain ⟨q,hq⟩ := hq
        exact engine A ann F Q ih s hs w hw seen rem (hseen (Finset.mem_insert_self _ _))
          (hrem.trans hR) (fun r hr => hc r (hrem hr)) o ho q hq)
    have whole : (∑ x, if F.Live Q x then w x else 0) =
        mass w (D ∩ {x | F.Live T x}) +
        (mass w (F.zeroSet (insert s T) ∩ {x | F.Live R x}) + mass w W) := by
      unfold mass
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases s0 : F.gate s x=0
      · have xd : x ∈ D := by simpa [D,zeroSet] using s0
        by_cases xt : F.Live T x
        · have xall : F.Live Q x := by obtain ⟨q,hq,h⟩ := xt; exact ⟨q,hT hq,h⟩
          have xseen : x ∉ F.zeroSet (insert s T) := by
            obtain ⟨q,hq,h⟩ := xt
            exact fun z => h (z q (Finset.mem_insert_of_mem hq))
          simp [xd,xt,xall,xseen,W,s0]
        · have xseen : x ∈ F.zeroSet (insert s T) := by
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl|hq
            · exact s0
            · by_contra! h; exact xt ⟨q,hq,h⟩
          have all : F.Live Q x ↔ F.Live R x := by
            constructor
            · rintro ⟨q,hq,h⟩
              have hqs : q≠s := by rintro rfl; exact h s0
              have hcross : F.B q.dir s.dir≠0 := by
                intro hz
                exact xt ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqs,hq⟩,hz⟩,h⟩
              exact ⟨q,Finset.mem_filter.mpr ⟨hq,hcross⟩,h⟩
            · rintro ⟨q,hq,h⟩; exact ⟨q,hR hq,h⟩
          simp [xd,xt,xseen,W,s0,all]
      · have xd : x ∉ D := fun z => s0 (z s (Finset.mem_singleton_self _))
        have xall : F.Live Q x := ⟨s,hs,s0⟩
        have xseen : x ∉ F.zeroSet (insert s T) := fun z => s0 (z s (Finset.mem_insert_self _ _))
        simp [xd,xall,xseen,W,s0]
    exact whole ▸ add_nonpos bin bout
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he,Live]

end Form

theorem all_scores_of_engine (m : ℕ) (engine : ClassEngine m) (A : Type) [AddCommGroup A] [Fintype A]
    (ann : ∀ x : A, m • x = 0) (F : Form A m) (Q : Finset (Label A m)) : F.Score Q := by
  suffices all : ∀ k, SmallerScore m k from all (Q.card+1) A ann F Q (by omega)
  intro k
  induction k with
  | zero => intro A _ _ ann F Q h; omega
  | succ k ih =>
    intro A _ _ ann F Q hQ
    apply F.score_of_engine_step Q ann _ engine
    intro B _ _ annB f q hq
    exact ih B annB f q (by omega)

end ProbeCover

end

section

open Classical
open scoped BigOperators

namespace ProbeCover.Form

variable {A : Type} [AddCommGroup A] [Fintype A] {m : ℕ}

/-- The permutation supplied by the smaller circle problem assembles any local block weights. -/
theorem classLocalSum (F : Form A m) (H : AddSubgroup A) (x₀ : A)
    (s q : Label A m) (C : Finset (Label A m)) (hq : q ∈ C)
    [Fintype (Circles.W H s.dir)] (ann : ∀ x : A, m • x = 0)
    (bound : ℕ) (hcard : (C.erase q).card < bound) (ih : SmallerScore m bound)
    (d : (C.erase q) → H) (u : (C.erase q) → ℤ)
    (hr : ∀ r : C.erase q, r.val.dir=q.dir+(d r:A)+u r • s.dir)
    (hs : ∀ y : H, F.B (y:A) s.dir=0)
    (block : H → ℤ)
    (rebase : ∀ x : H, block (Circles.rep H s.dir (Circles.idx H s.dir x)) = block x)
    (noneCase : ∀ x : H, (∀ r : C.erase q,
      F.gate r.val (x₀+(x:A)) = F.gate q (x₀+(x:A))) → block x ≤ 0)
    (pairCase : ∀ (x : H) (r : C.erase q), F.gate r.val (x₀+(x:A)) ≠ F.gate q (x₀+(x:A)) →
      block x + block (x+d r) ≤ 0) :
    ∑ i : Circles.W H s.dir, block (Circles.rep H s.dir i) ≤ 0 := by
  classical
  let N := Circles.inner H s.dir
  have rad (z : H) (hz : z ∈ N) (y : H) : F.B (z:A) (y:A) = 0 := by
    apply MatchingResearch.GroupStage.orth_zmultiples F.B H s.dir (Circles.fineIndex H s.dir)
      (coarse_period_mem H s.dir) _ y z hz
    intro j
    rw [F.skew,hs,neg_zero]
  have hC : C.card ≤ bound := by
    have := Finset.card_erase_add_one hq
    omega
  have qAnn (y : Circles.W H s.dir) : m • y = 0 := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective N y
    rw [←map_nsmul]
    have h : m • a = 0 := Subtype.ext (by simpa using ann (a:A))
    rw [h,map_zero]
  obtain ⟨π,step⟩ := F.circlePerm_of_smaller H N rad x₀ s.dir q (C.erase q) C d u hr hs
    (Finset.erase_subset _ _) hq (Finset.notMem_erase _ _)
    (fun T h => ih _ qAnn _ T (lt_of_lt_of_le h hC))
  apply sum_blocks_nonpos π
  intro i
  let x := Circles.rep H s.dir i
  have xi : Circles.idx H s.dir x = i := Circles.idx_rep _ _ _
  specialize step x
  change ((_) ∧ π (Circles.idx H s.dir x) = Circles.idx H s.dir x) ∨ _ at step
  rw [xi] at step
  rcases step with ⟨same,hfix⟩|⟨r,diff,hpos|hneg⟩
  · rw [hfix]
    exact add_nonpos (noneCase x same) (noneCase x same)
  · change π i = Circles.idx H s.dir (x+d r) at hpos
    rw [hpos,rebase]
    exact pairCase x r diff
  · change π i = Circles.idx H s.dir (x-d r) at hneg
    rw [hneg,rebase,add_comm]
    have hd : F.gate r.val (x₀+((x-d r:H):A)) ≠ F.gate q (x₀+((x-d r:H):A)) := by
      have a : F.B (d r:A) r.val.dir = F.B (d r:A) q.dir := by
        rw [hr r]; simp [hs,F.alternating]
      intro hh
      apply diff
      change r.val.bias + F.B (x₀+((x:A)-(d r:A))) r.val.dir =
        q.bias + F.B (x₀+((x:A)-(d r:A))) q.dir at hh
      simp only [map_add,map_sub,AddMonoidHom.add_apply,AddMonoidHom.sub_apply,a] at hh
      change r.val.bias+F.B (x₀+(x:A)) r.val.dir=q.bias+F.B (x₀+(x:A)) q.dir
      simp only [map_add,AddMonoidHom.add_apply]
      apply add_right_cancel (b:=-F.B (d r:A) q.dir)
      convert hh using 1 <;> abel
    simpa using pairCase (x-d r) r hd

end ProbeCover.Form

end

section

namespace OddSpacing

/-- Extend a one-period translation law to every integer multiple. -/
theorem all_periods (f : ℤ → ℤ) (p t : ℤ) (h : ∀ j, f (j+p) = f j+t)
    (j k : ℤ) : f (j+k*p) = f j+k*t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show j+(↑k+1)*p = (j+↑k*p)+p by ring, h, ih]
    ring
  | pred k ih =>
    have hh := h (j+(-↑k-1)*p)
    rw [show j+(-↑k-1)*p+p=j+(-↑k)*p by ring, ih] at hh
    linarith

private theorem bracket {L : ℕ} [NeZero L] (cut : ℤ → ℤ) (p : ℤ)
    (hs : StrictMono cut) (hp : ∀ i k, cut (i+k*p)=cut i+k*(L:ℤ))
    (x : ℤ) : ∃ i, cut i ≤ x ∧ x < cut (i+1) := by
  let k := (x-cut 0)/(L:ℤ)
  have hl : 0 < (L:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hmod := Int.emod_add_ediv_mul (x-cut 0) (L:ℤ)
  have hm0 := Int.emod_nonneg (x-cut 0) (ne_of_gt hl)
  have hm1 := Int.emod_lt_of_pos (x-cut 0) hl
  have bounds : cut (k*p) ≤ x ∧ x < cut ((k+1)*p) := by
    rw [← zero_add (k*p), hp, ← zero_add ((k+1)*p), hp]
    dsimp [k]
    constructor <;> nlinarith
  obtain ⟨i, hi, hmax⟩ := Int.exists_greatest_of_bdd (P := fun j => cut j ≤ x)
    (Hbdd := ⟨(k+1)*p, fun j h => (hs.lt_iff_lt.mp (h.trans_lt bounds.2)).le⟩)
    (Hinh := ⟨k*p,bounds.1⟩)
  refine ⟨i,hi,?_⟩
  by_contra! hh
  have := hmax (i+1) hh
  omega

private def segMate (a x : ℤ) : ℤ :=
  if x=a then x else if (x-a)%2=1 then x+1 else x-1

private theorem seg_spec (a b x : ℤ) (ha : a ≤ x) (hb : x < b) (hg : (b-a)%2=1) :
    a ≤ segMate a x ∧ segMate a x < b ∧ segMate a (segMate a x) = x := by
  unfold segMate
  split_ifs <;> omega

/-- A strictly increasing periodic sequence of occupied vertices with odd gaps.
The returned involution fixes occupied vertices and pairs all other vertices along cycle edges. -/
theorem exists_cover {L : ℕ} [NeZero L] (cut : ℤ → ℤ) (p : ℤ)
    (hs : StrictMono cut) (hper : ∀ i, cut (i+p)=cut i+(L:ℤ))
    (hg : ∀ i, (cut (i+1)-cut i)%2=1) :
    ∃ e : Equiv.Perm (ZMod L), Function.Involutive e ∧
      (∀ i, e (cut i : ZMod L) = cut i) ∧
      ∀ x, (∀ i, x ≠ (cut i : ZMod L)) → e x = x+1 ∨ e x = x-1 := by
  classical
  have hp := all_periods cut p L hper
  let idx (x : ℤ) := (bracket cut p hs hp x).choose
  have hb (x : ℤ) : cut (idx x) ≤ x ∧ x < cut (idx x+1) :=
    (bracket cut p hs hp x).choose_spec
  have unique (x i : ℤ) (lo : cut i ≤ x) (hi : x < cut (i+1)) : idx x = i := by
    have a := hs.lt_iff_lt.mp ((hb x).1.trans_lt hi)
    have b := hs.lt_iff_lt.mp (lo.trans_lt (hb x).2)
    omega
  let f (x : ℤ) := segMate (cut (idx x)) x
  have finv (x : ℤ) : f (f x) = x := by
    obtain ⟨lo,hi,inv⟩ := seg_spec _ _ x (hb x).1 (hb x).2 (hg _)
    change segMate (cut (idx (f x))) (f x) = x
    rw [unique _ _ lo hi]
    exact inv
  have fp (x k : ℤ) : f (x+k*(L:ℤ)) = f x+k*(L:ℤ) := by
    have b := hb x
    have idp : idx (x+k*(L:ℤ)) = idx x+k*p := by
      apply unique
      · rw [hp]; omega
      · rw [show idx x+k*p+1=(idx x+1)+k*p by ring,hp]; omega
    dsimp only [f]
    rw [idp,hp]
    unfold segMate
    split_ifs <;> omega
  let g (x : ZMod L) : ZMod L := (f (x.val : ℤ) : ZMod L)
  have castg (x : ℤ) : g (x : ZMod L) = (f x : ZMod L) := by
    change ((f (((x : ZMod L).val : ℤ))) : ZMod L) = _
    rw [ZMod.val_intCast]
    have part : x % (L:ℤ) = x + (-(x/(L:ℤ)))*(L:ℤ) := by
      have := Int.emod_add_ediv_mul x (L:ℤ)
      nlinarith
    rw [part,fp]
    simp
  have gi : Function.Involutive g := by
    intro z
    obtain ⟨x,rfl⟩ := ZMod.intCast_surjective z
    rw [castg x,castg (f x),finv]
  refine ⟨⟨g,g,gi,gi⟩,gi,?_,?_⟩
  · intro i
    change g _ = _
    rw [castg]
    have hi := unique (cut i) i le_rfl (hs (show i < i + 1 by omega))
    simp [f,hi,segMate]
  · intro z hz
    obtain ⟨x,rfl⟩ := ZMod.intCast_surjective z
    have hne : x ≠ cut (idx x) := fun h => hz _ (congrArg (fun z : ℤ => (z : ZMod L)) h)
    change g _ = _ ∨ g _ = _
    rw [castg]
    dsimp only [f]
    unfold segMate
    rw [if_neg hne]
    split <;> simp

/-- Perturb each occupied coarse slot by either zero or the same even offset.
The perturbation is shorter than one coarse slot. -/
theorem exists_shifted_cover {L : ℕ} [NeZero L]
    (ell u period T origin : ℤ) (coarse offset : ℤ → ℤ)
    (hell : 0 < ell) (hellOdd : ell % 2 = 1) (hu : u % 2 = 0)
    (hsmall : -ell < u ∧ u < ell) (hsize : T*ell = (L:ℤ))
    (hstep : ∀ i, coarse i < coarse (i+1))
    (hodd : ∀ i, (coarse (i+1)-coarse i)%2=1)
    (hcoarse : ∀ i, coarse (i+period)=coarse i+T)
    (hoff : ∀ i, offset i=0 ∨ offset i=u)
    (hoffper : ∀ i, offset (i+period)=offset i) :
    let cut := fun i => origin + coarse i*ell + offset i
    ∃ e : Equiv.Perm (ZMod L), Function.Involutive e ∧
      (∀ i, e (cut i : ZMod L) = cut i) ∧
      ∀ x, (∀ i, x ≠ (cut i : ZMod L)) → e x = x+1 ∨ e x = x-1 := by
  dsimp only
  apply exists_cover (fun i => origin + coarse i*ell + offset i) period
  · apply strictMono_int_of_lt_succ
    intro i
    have ht : coarse i + 1 ≤ coarse (i+1) := by have := hstep i; omega
    have hadd := mul_le_mul_of_nonneg_right ht hell.le
    rcases hoff i with hi|hi <;> rcases hoff (i+1) with hj|hj <;>
      rw [hi,hj] <;> nlinarith
  · intro i
    rw [hcoarse,hoffper,add_mul,hsize]
    ring
  · intro i
    have hr : (origin + coarse (i+1)*ell + offset (i+1)) -
        (origin + coarse i*ell + offset i) =
        (coarse (i+1)-coarse i)*ell + (offset (i+1)-offset i) := by ring
    rw [hr, Int.add_emod, Int.mul_emod, hodd, hellOdd]
    have ha : offset i % 2=0 := (hoff i).elim (fun e => by rw [e]; decide) (fun e => e ▸ hu)
    have hb : offset (i+1) % 2=0 := (hoff (i+1)).elim (fun e => by rw [e]; decide)
      (fun e => e ▸ hu)
    omega

end OddSpacing

end

section

open scoped BigOperators

namespace OddMass

/-- Healthy cycle mass is bounded by the mass of the positions already used. -/
theorem cycle_le_hits {L : ℕ} [NeZero L] (S : Finset (ZMod L)) (w : ZMod L → ℤ)
    (edge : ∀ x, w x + w (x+1) ≤ 0) (e : Equiv.Perm (ZMod L))
    (fixed : ∀ x ∈ S, e x=x)
    (other : ∀ x ∉ S, e x=x+1 ∨ e x=x-1) : ∑ x, w x ≤ ∑ x ∈ S, w x := by
  classical
  let v (x : ZMod L) := if x ∈ S then 0 else w x
  have hv : ∑ x, v x ≤ 0 := ProbeCover.sum_blocks_nonpos e v (by
    intro x
    by_cases hx : x ∈ S
    · simp [v,hx,fixed x hx]
    · have hy : e x ∉ S := by
        intro hyn
        have h' : e (e x) = e x := fixed _ hyn
        exact hx ((e.injective h') ▸ hyn)
      simp only [v, if_neg hx, if_neg hy]
      rcases other x hx with h|h
      · simpa [h] using edge x
      · simpa [h,add_comm] using edge (x-1))
  have split : ∑ x, w x = ∑ x, v x + ∑ x ∈ S, w x := by
    have hs : ∑ x, (if x ∈ S then w x else 0) = ∑ x ∈ S, w x := by
      rw [← Finset.sum_filter]; simp
    rw [← hs, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : x ∈ S <;> simp [v,h]
  omega

theorem cycle_le_zero {L : ℕ} [NeZero L] (w : ZMod L → ℤ)
    (edge : ∀ x, w x + w (x+1) ≤ 0) : ∑ x, w x ≤ 0 := by
  exact ProbeCover.sum_blocks_nonpos (Equiv.addRight (1 : ZMod L)) w edge

end OddMass

end

section

namespace SixCuts

/-- A full integer lift of the occupied coarse slots. -/
structure Cuts (P : ℤ → Prop) (T : ℤ) where
  point : ℤ → ℤ
  period : ℤ
  period_pos : 0 < period
  exact_range : ∀ k, P k ↔ ∃ i, point i=k
  step_pos : ∀ i, point i < point (i+1)
  step_odd : ∀ i, Odd (point (i+1) - point i)
  periodic : ∀ i, point (i+period) = point i + T

def full (T : ℤ) (ht : 0<T) : Cuts (fun _ => True) T where
  point i := i
  period := T
  period_pos := ht
  exact_range k := ⟨fun _ => ⟨k,rfl⟩,fun _ => trivial⟩
  step_pos _ := by omega
  step_odd i := ⟨0,by ring⟩
  periodic _ := rfl

def single (r T : ℤ) (ht : 0<T) (odd : Odd T) : Cuts (fun k => k ≡ r [ZMOD T]) T where
  point i := r+i*T
  period := 1
  period_pos := by decide
  exact_range k := by
    rw [Int.modEq_comm,Int.modEq_iff_dvd]
    constructor
    · rintro ⟨i,hi⟩; exact ⟨i,by linear_combination -hi⟩
    · rintro ⟨i,hi⟩; exact ⟨i,by linear_combination -hi⟩
  step_pos i := by nlinarith
  step_odd i := by convert odd using 1; ring
  periodic i := by ring

private def block (r T i : ℤ) := r + 2 + i + 2*(i/(T-2))

private theorem block_range (r T k : ℤ) (hT : 2<T) :
    (¬k ≡ r [ZMOD T]) ∧ (¬k ≡ r+1 [ZMOD T]) ↔ ∃ i, block r T i=k := by
  have ht : 0 < T := by omega
  have hq : 0 < T-2 := by omega
  let z := k-r
  have hz : k = r+z := by dsimp [z]; ring
  have h₀ : k ≡ r [ZMOD T] ↔ z%T=0 := by
    change k%T=r%T ↔ _
    exact ⟨fun e => by simp [z,Int.sub_emod,e],fun e => by
      rw [hz,Int.add_emod,e,add_zero,Int.emod_emod]⟩
  have h₁ : k ≡ r+1 [ZMOD T] ↔ z%T=1 := by
    constructor
    · intro e
      change k%T=(r+1)%T at e
      calc
        z%T = ((r+1)-r)%T := by
          dsimp [z]; rw [Int.sub_emod k r, e, ← Int.sub_emod]
        _ = 1 := by simpa using Int.emod_eq_of_lt (by decide : (0:ℤ)≤1) (by omega : (1:ℤ)<T)
    · intro e
      change k%T=(r+1)%T
      rw [hz,Int.add_emod r z,e,Int.add_emod r 1,Int.emod_eq_of_lt (by decide : (0:ℤ)≤1) (by omega : (1:ℤ)<T)]
  rw [h₀,h₁]
  constructor
  · rintro ⟨n₀,n₁⟩
    have zmod0 := Int.emod_nonneg z ht.ne'
    have zmodT := Int.emod_lt_of_pos z ht
    let j := z%T-2
    have j₀ : 0 ≤ j := by dsimp [j]; omega
    have jq : j < T-2 := by dsimp [j]; omega
    refine ⟨j+(T-2)*(z/T),?_⟩
    have div : (j+(T-2)*(z/T))/(T-2) = z/T := by
      rw [Int.add_mul_ediv_left _ _ hq.ne',Int.ediv_eq_zero_of_lt j₀ jq,zero_add]
    unfold block
    rw [div,hz]
    dsimp [j]
    linear_combination Int.emod_add_mul_ediv z T
  · rintro ⟨i,hi⟩
    let j := i%(T-2)
    have j₀ : 0 ≤ j := Int.emod_nonneg _ hq.ne'
    have jq : j < T-2 := Int.emod_lt_of_pos _ hq
    have eq : z=(j+2)+T*(i/(T-2)) := by
      dsimp [z,j]
      unfold block at hi
      linear_combination -hi - (Int.emod_add_mul_ediv i (T-2))
    have zrem : z%T=j+2 := by
      rw [eq,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
    omega

/-- In each odd period remove two consecutive slots. The ranges across
the two removed slots have gap three, while all other gaps have length one. -/
def exceptTwo (r T : ℤ) (ht : 2<T) :
    Cuts (fun k => (¬ k ≡ r [ZMOD T]) ∧ (¬ k ≡ r+1 [ZMOD T])) T where
  point := block r T
  period := T-2
  period_pos := by omega
  exact_range k := block_range r T k ht
  step_pos i := by
    have hm : i/(T-2) ≤ (i+1)/(T-2) := Int.ediv_le_ediv (by omega) (by omega)
    unfold block; omega
  step_odd i := by
    refine ⟨(i+1)/(T-2)-i/(T-2),?_⟩
    unfold block; ring
  periodic i := by
    unfold block
    rw [Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self (by omega : T-2 ≠ 0)]
    ring

def Cuts.congr {P Q : ℤ → Prop} {T : ℤ} (c : Cuts P T) (eq : ∀ k, Q k ↔ P k) : Cuts Q T :=
  {c with exact_range := fun k => (eq k).trans (c.exact_range k)}

def Cuts.multiple {P : ℤ → Prop} {T : ℤ} (c : Cuts P T) (n : ℕ) (hn : 0<n) :
    Cuts P ((n : ℤ)*T) where
  point := c.point
  period := (n : ℤ)*c.period
  period_pos := mul_pos (by exact_mod_cast hn) c.period_pos
  exact_range := c.exact_range
  step_pos := c.step_pos
  step_odd := c.step_odd
  periodic i := by
    have aux (k : ℕ) : c.point (i+(k:ℤ)*c.period) = c.point i+(k:ℤ)*T := by
      induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        rw [add_mul,one_mul,← add_assoc,c.periodic,ih]
        ring
    exact aux n

end SixCuts

end

section

namespace SixSlots

inductive Bank | UL | VL | UR | VR deriving DecidableEq, Repr

inductive Plan
  | bothQ | bothR | plusBad | plusNear | minusBad | minusNear
  deriving DecidableEq, Repr

def Plan.left : Plan → Bank
  | .bothQ | .plusNear => .VL
  | .bothR | .minusBad => .UR
  | .plusBad | .minusNear => .UL

def Plan.right : Plan → Bank
  | .bothQ | .minusNear => .UR
  | .bothR | .plusBad => .VL
  | .plusNear | .minusBad => .VR

def Plan.leftR : Plan → Bool
  | .bothR | .minusBad => true
  | _ => false

def Plan.rightR : Plan → Bool
  | .bothR | .plusBad => true
  | _ => false

def Plan.Legal {m : ℕ} (p : Plan) (a e d : ZMod m) : Prop :=
  (if p.leftR then a+d else a) ≠ 0 ∧
  (if p.rightR then a+e+d else a+e) ≠ 0

def Plan.Hits (p : Plan) (s : Bank) : Prop := p.left=s ∨ p.right=s

theorem Plan.separate (p : Plan) : p.left ≠ p.right := by cases p <;> decide

theorem Plan.correct_banks (p : Plan) :
    (if p.leftR then p.left = .UR else p.left = .UL ∨ p.left = .VL) ∧
    (if p.rightR then p.right = .VL else p.right = .UR ∨ p.right = .VR) := by
  cases p <;> decide

inductive Profile (R : Type*) | empty | full | one (a : R) | exceptTwo (a b : R)

def Profile.member {R : Type*} (z : R) : Profile R → Prop
  | .empty => False
  | .full => True
  | .one a => z=a
  | .exceptTwo a b => z ≠ a ∧ z ≠ b

private def primary {m : ℕ} (a e : ZMod m) : Plan :=
  if a ≠ 0 ∧ a+e ≠ 0 then .bothQ else .bothR

private theorem primary_hits {m : ℕ} (a e : ZMod m) (s : Bank) :
    (primary a e).Hits s ↔ s=.VL ∨ s=.UR := by
  unfold primary
  split <;> cases s <;> simp [Plan.Hits,Plan.left,Plan.right]

private theorem primary_legal {m : ℕ} (a e d : ZMod m) (hd : d ≠ 0)
    (safe : ¬((e=d ∧ a= -d) ∨ (e= -d ∧ a=0))) : (primary a e).Legal a e d := by
  unfold primary
  split
  · exact ‹_›
  · rename_i h
    change a+d ≠ 0 ∧ a+e+d ≠ 0
    constructor
    · intro eq
      by_cases z : a=0
      · exact hd (by simpa [z] using eq)
      have az : a+e=0 := by by_contra hn; exact h ⟨z,hn⟩
      exact safe (Or.inl ⟨by linear_combination az-eq,by linear_combination eq⟩)
    · intro eq
      by_cases z : a=0
      · exact safe (Or.inr ⟨by linear_combination eq-z,z⟩)
      have az : a+e=0 := by by_contra hn; exact h ⟨z,hn⟩
      exact hd (by linear_combination eq-az)

private def plusPlan {m : ℕ} (a d j : ZMod m) : Plan :=
  if a= -d then .plusBad else if a= -d+j then .plusNear else primary a d

private def minusPlan {m : ℕ} (a d j : ZMod m) : Plan :=
  if a=0 then .minusBad else if a=j then .minusNear else primary a (-d)

def plusProfile {m : ℕ} (d j : ZMod m) : Bank → Profile (ZMod m)
  | .UL => .one (-d)
  | .VL => .full
  | .UR => .exceptTwo (-d) (-d+j)
  | .VR => .one (-d+j)

def minusProfile {m : ℕ} (j : ZMod m) : Bank → Profile (ZMod m)
  | .UL => .one j
  | .VL => .exceptTwo 0 j
  | .UR => .full
  | .VR => .one 0

def primaryProfile {m : ℕ} : Bank → Profile (ZMod m)
  | .VL | .UR => .full
  | .UL | .VR => .empty

private theorem plus_legal {m : ℕ} (a d j : ZMod m) (odd : Odd m)
    (hd : d ≠ 0) (hj : j ≠ 0) (hjd : j ≠ d) : (plusPlan a d j).Legal a d d := by
  unfold plusPlan
  split
  · rename_i h
    change a ≠ 0 ∧ a+d+d ≠ 0
    simpa [h] using And.intro (neg_ne_zero.mpr hd) hd
  split
  · rename_i h
    change a ≠ 0 ∧ a+d ≠ 0
    exact ⟨fun e => hjd (by linear_combination e-h),fun e => hj (by linear_combination e-h)⟩
  · apply primary_legal _ _ _ hd
    intro h
    rcases h with ⟨_,e⟩ | ⟨e,_⟩
    · contradiction
    · exact ZMod.ne_neg_self odd hd e

private theorem minus_legal {m : ℕ} (a d j : ZMod m) (odd : Odd m)
    (hd : d ≠ 0) (hj : j ≠ 0) (hjd : j ≠ d) : (minusPlan a d j).Legal a (-d) d := by
  unfold minusPlan
  split
  · rename_i h
    change a+d ≠ 0 ∧ a+ -d ≠ 0
    simpa [h] using And.intro hd (neg_ne_zero.mpr hd)
  split
  · rename_i h
    change a ≠ 0 ∧ a+ -d ≠ 0
    exact ⟨fun e => hj (h.symm.trans e),fun e => hjd (by linear_combination e-h)⟩
  · apply primary_legal _ _ _ hd
    intro h
    rcases h with ⟨e,_⟩ | ⟨_,e⟩
    · exact ZMod.ne_neg_self odd hd e.symm
    · contradiction

private theorem plus_hits {m : ℕ} (a d j : ZMod m) (hj : j ≠ 0) (s : Bank) :
    (plusPlan a d j).Hits s ↔ (plusProfile d j s).member a := by
  have sep : -d ≠ -d+j := fun e => hj (add_eq_left.mp e.symm)
  unfold plusPlan
  split
  · rename_i h
    cases s <;> simp [Plan.Hits,Plan.left,Plan.right,plusProfile,Profile.member,h,sep]
  split
  · rename_i h
    cases s <;> simp_all [Plan.Hits,Plan.left,Plan.right,plusProfile,Profile.member]
  · rw [primary_hits]
    cases s <;> simp_all [plusProfile,Profile.member]

private theorem minus_hits {m : ℕ} (a d j : ZMod m) (hj : j ≠ 0) (s : Bank) :
    (minusPlan a d j).Hits s ↔ (minusProfile j s).member a := by
  unfold minusPlan
  split
  · rename_i h
    cases s <;> simp [Plan.Hits,Plan.left,Plan.right,minusProfile,Profile.member,h,Ne.symm hj]
  split
  · rename_i h
    cases s <;> simp_all [Plan.Hits,Plan.left,Plan.right,minusProfile,Profile.member]
  · rw [primary_hits]
    cases s <;> simp_all [minusProfile,Profile.member]

/-- A nonconstant arithmetic progression of gates can use the adjacent slot
at increment j=b or j=-b. These profiles describe each occupied healthy slot exactly. -/
theorem schedule {m : ℕ} (odd : Odd m) (b e d : ZMod m) (hb : b ≠ 0) (hd : d ≠ 0) :
    ∃ j : ZMod m, (j=b ∨ j= -b) ∧ j≠0 ∧ j≠d ∧
      ∃ plan : ZMod m → Plan, (∀ a, (plan a).Legal a e d) ∧
        ∀ a s, (plan a).Hits s ↔
          ((if e=d then plusProfile d j else if e= -d then minusProfile j
            else primaryProfile) s).member a := by
  classical
  obtain ⟨j,step,hj,hjd⟩ : ∃ j : ZMod m, (j=b ∨ j= -b) ∧ j≠0 ∧ j≠d := by
    by_cases he : b=d
    · exact ⟨-b,Or.inr rfl,neg_ne_zero.mpr hb,he ▸ (ZMod.ne_neg_self odd hb).symm⟩
    · exact ⟨b,Or.inl rfl,hb,he⟩
  refine ⟨j,step,hj,hjd,?_⟩
  by_cases hp : e=d
  · subst e
    exact ⟨fun a => plusPlan a d j,fun a => plus_legal a d j odd hd hj hjd,
      fun a s => by simpa using plus_hits a d j hj s⟩
  by_cases hm : e= -d
  · subst e
    exact ⟨fun a => minusPlan a d j,fun a => minus_legal a d j odd hd hj hjd,
      fun a s => by simpa [hp] using minus_hits a d j hj s⟩
  · refine ⟨fun a => primary a e,fun a => primary_legal a e d hd (by simp [hp,hm]),?_⟩
    intro a s
    rw [primary_hits]
    cases s <;> simp [hp,hm,primaryProfile,Profile.member]

/-- If the increment b is zero, the same legal placement works in every slot. -/
theorem constant_schedule {m : ℕ} (a e d : ZMod m) (hd : d ≠ 0) :
    ∃ p : Plan, p.Legal a e d := by
  by_cases h : (e=d ∧ a= -d) ∨ (e= -d ∧ a=0)
  · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨.plusBad,by simpa [Plan.Legal,Plan.leftR,Plan.rightR] using And.intro (neg_ne_zero.mpr hd) hd⟩
    · exact ⟨.minusBad,by simpa [Plan.Legal,Plan.leftR,Plan.rightR] using And.intro hd (neg_ne_zero.mpr hd)⟩
  · exact ⟨primary a e,primary_legal a e d hd h⟩

end SixSlots

end

section

namespace SixSlots

/-- Either a healthy circle receives no center, or its occupied coarse-slot
indices have an ordered periodic enumeration with positive odd successive gaps. -/
def Spaced (P : ℤ → Prop) (T : ℕ) : Prop :=
  (∀ k, ¬ P k) ∨ Nonempty (SixCuts.Cuts P T)

theorem Spaced.congr {P Q : ℤ → Prop} {T : ℕ} (s : Spaced P T) (eq : ∀ k, Q k ↔ P k) :
    Spaced Q T := by
  unfold Spaced at s
  cases s with
  | inl empty => exact Or.inl (fun k h => empty k ((eq k).mp h))
  | inr existsCut =>
    cases existsCut with
    | intro c => exact Or.inr ⟨SixCuts.Cuts.congr c eq⟩

theorem regular {m N : ℕ} (odd : Odd m) (hm : 0 < m) (_hN : 0<N)
    (a b : ZMod m) (hb : b ≠ 0) (cycle : N • b = 0) :
    let gate := fun k : ℤ => a+k • b
    let H := addOrderOf b
    2 < H ∧ Odd H ∧ H ∣ N ∧
      ∀ i j : ℤ, gate i=gate j ↔ i ≡ j [ZMOD H] := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hd : addOrderOf b ∣ m := by apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr; simp [nsmul_eq_mul]
  have ho := odd.of_dvd_nat hd
  have hpos : 0<addOrderOf b := Nat.pos_of_dvd_of_pos hd hm
  have hone : addOrderOf b ≠ 1 := fun e => hb (AddMonoid.addOrderOf_eq_one_iff.mp e)
  have ht : 2<addOrderOf b := by obtain ⟨z,hz⟩ := ho; omega
  refine ⟨ht,ho,addOrderOf_dvd_iff_nsmul_eq_zero.mpr cycle,?_⟩
  intro i j
  simpa using (zsmul_eq_zsmul_iff_modEq (x:=b) (m:=i) (n:=j))

private theorem multiple_cuts {P : ℤ → Prop} {H N : ℕ} (hn : 0<N) (h : H ∣ N)
    (cut : SixCuts.Cuts P H) : Spaced P N := by
  obtain ⟨n,hn'⟩ := h
  have np : 0<n := by
    by_contra! he
    have en : n=0 := by omega
    rw [en,mul_zero] at hn'
    omega
  have e : (N : ℤ)=(n : ℤ)*(H : ℤ) := by rw [hn',Nat.cast_mul,mul_comm]
  exact Or.inr ⟨e ▸ cut.multiple n np⟩

theorem level_spaced {H N : ℕ} (hn : 0<N) (ht : 2<H) (odd : Odd H) (dvd : H ∣ N)
    {m : ℕ} (gate : ℤ → ZMod m) (eq : ∀ i j, gate i=gate j ↔ i ≡ j [ZMOD H])
    (value : ZMod m) : Spaced (fun k => gate k=value) N := by
  by_cases ex : ∃ i, gate i=value
  · obtain ⟨r,hr⟩ := ex
    have ho : Odd (H : ℤ) := by exact_mod_cast odd
    exact (multiple_cuts hn dvd (SixCuts.single r H (by omega) ho)).congr
      (fun i => hr ▸ eq i r)
  · exact Or.inl (fun i hi => ex ⟨i,hi⟩)

theorem except_spaced {H N : ℕ} (hn : 0<N) (ht : 2<H) (dvd : H ∣ N)
    {m : ℕ} (gate : ℤ → ZMod m) (eq : ∀ i j, gate i=gate j ↔ i ≡ j [ZMOD H])
    (x b : ZMod m) (post : ∀ i, gate (i+1)=gate i+b) :
    Spaced (fun k => gate k ≠ x ∧ gate k ≠ x+b) N := by
  by_cases ex : ∃ i, gate i=x
  · obtain ⟨r,hr⟩ := ex
    have hs : gate (r+1)=x+b := by rw [post,hr]
    apply (multiple_cuts hn dvd (SixCuts.exceptTwo r H (by omega))).congr
    intro k
    exact and_congr ((hr ▸ eq k r).not) ((hs ▸ eq k (r+1)).not)
  · apply Spaced.congr (P:=fun _ => True) (Or.inr ⟨SixCuts.full N (by omega)⟩)
    intro k
    have e₁ : gate k ≠ x := fun e => ex ⟨k,e⟩
    have e₂ : gate k ≠ x+b := by
      intro e
      apply ex
      refine ⟨k-1,?_⟩
      have hz := post (k-1)
      rw [sub_add_cancel] at hz
      exact add_right_cancel (hz.symm.trans e)
    simp [e₁,e₂]

/-- A full schedule ready for the spacing lemma, including b=0 and unattained bad values.
Each cut period covers the entire coarse circle of N slots. -/
theorem cyclic_schedule {m N : ℕ} (odd : Odd m) (hm : 0 < m) (hN : 0<N)
    (a b e d : ZMod m) (hd : d ≠ 0) (cycle : N • b = 0) :
    ∃ f : ℤ → Plan, (∀ k, (f k).Legal (a+k • b) e d) ∧
      (∀ k, f (k+N)=f k) ∧ (∀ s, Spaced (fun k => (f k).Hits s) N) := by
  classical
  by_cases bz : b=0
  · subst b
    obtain ⟨p,hp⟩ := constant_schedule a e d hd
    refine ⟨fun _ => p,by simpa using fun _ : ℤ => hp, fun _ => rfl,?_⟩
    intro s
    by_cases hs : p.Hits s
    · exact Or.inr ⟨(SixCuts.full N (by omega)).congr (fun _ => by simpa using hs)⟩
    · exact Or.inl (fun _ => hs)
  · let gate (k : ℤ) := a+k • b
    let H := addOrderOf b
    obtain ⟨ht,ho,dvd,eq⟩ := regular odd hm hN a b bz cycle
    obtain ⟨j,side,_,_,plan,hp,profile⟩ := schedule odd b e d bz hd
    refine ⟨fun k => plan (gate k),fun k => hp _,?_,?_⟩
    · intro k
      have hz : ((N : ℤ) • b)=0 := by exact_mod_cast cycle
      simp only [gate,add_zsmul,hz,add_zero]
    · intro s
      have full : Spaced (fun _ => True) N := Or.inr ⟨SixCuts.full N (by omega)⟩
      have empty : Spaced (fun _ => False) N := Or.inl (fun _ => id)
      have one (x : ZMod m) : Spaced (fun k => gate k=x) N := level_spaced hN ht ho dvd gate eq x
      have succ (k : ℤ) : gate (k+1)=gate k+b := by simp only [gate,add_zsmul,one_zsmul,add_assoc]
      have two (x : ZMod m) : Spaced (fun k => gate k≠x ∧ gate k≠x+j) N := by
        rcases side with fwd | back
        · rw [fwd]; exact except_spaced hN ht dvd gate eq x b succ
        · rw [back]
          apply (except_spaced hN ht dvd gate eq (x+ -b) b succ).congr
          intro k
          simp [and_comm]
      have X : Spaced (fun k => ((if e=d then plusProfile d j else if e= -d then minusProfile j
          else primaryProfile) s).member (gate k)) N := by
        by_cases pos : e=d
        · simp only [if_pos pos]
          cases s with
          | UL => exact one _
          | VL => exact full
          | UR => exact two _
          | VR => exact one _
        by_cases neg : e= -d
        · simp only [if_neg pos,if_pos neg]
          cases s with
          | UL => exact one _
          | VL => simpa [minusProfile,Profile.member] using two 0
          | UR => exact full
          | VR => exact one _
        · simp only [if_neg pos,if_neg neg]
          cases s with
          | UL | VR => exact empty
          | VL | UR => exact full
      exact X.congr (fun k => profile (gate k) s)

end SixSlots

end

section

open scoped BigOperators

namespace SingleCircle

def slot {N L : ℕ} (origin ell : ℤ) (k : ZMod N) : ZMod L :=
  ((origin + (k.val : ℤ)*ell : ℤ) : ZMod L)

theorem slot_cast {N L : ℕ} [NeZero N] (origin ell : ℤ)
    (size : (N:ℤ)*ell=(L:ℤ)) (k : ℤ) :
    slot (N:=N) (L:=L) origin ell (k : ZMod N) = ((origin+k*ell : ℤ) : ZMod L) := by
  unfold slot
  rw [ZMod.val_intCast,ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨k/(N:ℤ),?_⟩
  have he := Int.emod_add_ediv_mul k (N:ℤ)
  rw [← size]
  linear_combination -ell*he

theorem slot_inj {N L : ℕ} [NeZero N] (origin ell : ℤ) (he : 0 < ell)
    (size : (N:ℤ)*ell=(L:ℤ)) : Function.Injective (slot (N:=N) (L:=L) origin ell) := by
  intro x y h
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective y
  rw [slot_cast _ _ size,slot_cast _ _ size,ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨k,hk⟩ := h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨k,?_⟩
  apply mul_right_cancel₀ (ne_of_gt he)
  rw [← size] at hk
  linear_combination hk

theorem slots_le {N L : ℕ} [NeZero N] [NeZero L] (P : ZMod N → Prop) [DecidablePred P]
    (origin ell : ℤ) (hel : 0<ell) (hoe : ell%2=1) (size : (N:ℤ)*ell=(L:ℤ))
    (sp : SixSlots.Spaced (fun k => P (k : ZMod N)) N)
    (w : ZMod L → ℤ) (edge : ∀ x, w x + w (x+1) ≤ 0) :
    ∑ x, w x ≤ ∑ k ∈ Finset.univ.filter P, w (slot (L:=L) origin ell k) := by
  classical
  let K := Finset.univ.filter P
  let E := K.image (slot (L:=L) origin ell)
  have sumE : ∑ x ∈ E, w x = ∑ k ∈ K, w (slot (L:=L) origin ell k) :=
    Finset.sum_image (fun _ _ _ _ h => slot_inj origin ell hel size h)
  change _ ≤ ∑ k ∈ K, _
  rw [← sumE]
  change (∀ k : ℤ, ¬P (k:ZMod N)) ∨ Nonempty (SixCuts.Cuts _ _) at sp
  rcases sp with none|hc
  · have empty : K = ∅ := by
      ext k
      obtain ⟨i,rfl⟩ := ZMod.intCast_surjective k
      simp [K,none i]
    simpa [E,empty] using OddMass.cycle_le_zero w edge
  · obtain ⟨cut⟩ := hc
    let point (i : ℤ) := origin + cut.point i*ell
    have inc : StrictMono point := strictMono_int_of_lt_succ fun i => by
      have h := mul_lt_mul_of_pos_right (cut.step_pos i) hel
      dsimp only [point]
      omega
    have per (i) : point (i+cut.period) = point i + (L:ℤ) := by
      unfold point
      rw [cut.periodic,add_mul,size]
      ring
    have oddgap (i) : (point (i+1)-point i)%2=1 := by
      obtain ⟨z,hz⟩ := cut.step_odd i
      have eq : point (i+1)-point i = (2*z+1)*ell := by dsimp [point]; linear_combination ell*hz
      rw [eq,Int.mul_emod,hoe]; omega
    obtain ⟨e,_,fix,away⟩ := OddSpacing.exists_cover point cut.period inc per oddgap
    have iffE (x : ZMod L) : x ∈ E ↔ ∃ i : ℤ, (point i : ZMod L)=x := by
      simp only [E,K,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨k,hk,hx⟩
        obtain ⟨j,rfl⟩ := ZMod.intCast_surjective k
        obtain ⟨i,hi⟩ := (cut.exact_range j).mp hk
        exact ⟨i,by simpa [point,hi,slot_cast origin ell size] using hx⟩
      · rintro ⟨i,rfl⟩
        exact ⟨(cut.point i : ZMod N),(cut.exact_range _).mpr ⟨i,rfl⟩,slot_cast _ _ size _⟩
    apply OddMass.cycle_le_hits E w edge e
    · intro x hx
      obtain ⟨i,rfl⟩ := (iffE _).mp hx
      exact fix _
    · intro x hx
      exact away x (fun i h => hx ((iffE _).mpr ⟨i,h.symm⟩))

/-- A single gate on a center circle; the two adjacent healthy circles contain all physical
slots, while an inactive center slot contributes zero. -/
theorem three_mass {m N L : ℕ} [NeZero N] [NeZero L] (hm : 0 < m) (hmOdd : Odd m)
    (origin ell : ℤ) (hel : 0<ell) (hoe : ell%2=1) (size : (N:ℤ)*ell=(L:ℤ))
    (a b : ZMod m) (cycle : N • b=0)
    (gate : ZMod N → ZMod m) (formula : ∀ k : ℤ, gate (k:ZMod N)=a+k • b)
    (C : ZMod N → ℤ) (U V : ZMod L → ℤ)
    (hU : ∀ x, U x + U (x+1) ≤ 0) (hV : ∀ x, V x + V (x+1) ≤ 0)
    (pos : ∀ k, gate k ≠ 0 → C k+U (slot origin ell k) ≤ 0)
    (neg : ∀ k, gate k ≠ 0 → C k+V (slot origin ell k) ≤ 0) :
    (∑ k, if gate k ≠ 0 then C k else 0) + (∑ x, U x) + (∑ x, V x) ≤ 0 := by
  classical
  let P (k : ZMod N) := gate k ≠ 0 ∧ (b=0 ∨ gate k=b)
  let M (k : ZMod N) := gate k ≠ 0 ∧ ¬(b=0 ∨ gate k=b)
  have hn : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
  have spacing : SixSlots.Spaced (fun k : ℤ => P (k : ZMod N)) N ∧
      SixSlots.Spaced (fun k : ℤ => M (k : ZMod N)) N := by
    by_cases bz : b=0
    · have hf (k : ℤ) : gate (k:ZMod N)=a := by simp [formula,bz]
      constructor
      · by_cases az : a=0
        · exact Or.inl (by intro k; simp [P,hf,az])
        · exact SixSlots.Spaced.congr (P := fun _ => True) (Or.inr ⟨SixCuts.full N (by omega)⟩) (fun k => by simp [P,bz,hf,az])
      · exact Or.inl (by intro k; simp [M,bz])
    · obtain ⟨ht,ho,dvd,eq⟩ := SixSlots.regular hmOdd hm hn a b bz cycle
      have post (k : ℤ) : a+(k+1) • b = a+k • b+b := by simp [add_smul,add_assoc]
      constructor
      · apply (SixSlots.level_spaced hn ht ho dvd (fun k : ℤ => a+k • b) eq b).congr
        intro k
        change (gate (k:ZMod N) ≠ 0 ∧ (_ ∨ gate (k:ZMod N)=b)) ↔ _
        rw [formula]
        exact ⟨fun h => h.2.resolve_left bz, fun h => ⟨ne_of_eq_of_ne h bz, Or.inr h⟩⟩
      · apply (SixSlots.except_spaced hn ht dvd (fun k : ℤ => a+k • b) eq 0 b post).congr
        intro k
        simp [M,formula,bz]
  have su := slots_le P origin ell hel hoe size spacing.1 U hU
  have sv := slots_le M origin ell hel hoe size spacing.2 V hV
  have upper := Finset.sum_le_sum (s:=Finset.univ) (fun k _ =>
    show (if gate k ≠ 0 then C k else 0) +
      (if P k then U (slot origin ell k) else 0) +
      (if M k then V (slot origin ell k) else 0) ≤ (0:ℤ) by
      by_cases hz : gate k ≠ 0
      · by_cases ty : b=0 ∨ gate k=b
        · have hp : P k := ⟨hz,ty⟩
          have hm : ¬ M k := fun h => h.2 ty
          simpa only [if_pos hz,if_pos hp,if_neg hm,add_zero] using pos k hz
        · have hp : ¬ P k := fun h => ty h.2
          have hm : M k := ⟨hz,ty⟩
          simpa only [if_pos hz,if_neg hp,if_pos hm,add_zero] using neg k hz
      · simp [P,M,hz])
  simp only [Finset.sum_add_distrib,Finset.sum_const_zero] at upper
  rw [Finset.sum_filter] at su sv
  dsimp only [P,M] at upper
  omega

end SingleCircle

end

section

open Classical
open scoped BigOperators

namespace ProbeCover

theorem mass_filter_orbit {A : Type*} [AddCommGroup A] [Fintype A] (t x : A)
    [NeZero (addOrderOf t)] (w : A → ℤ) (P : A → Prop) [DecidablePred P] :
    mass w (orbitAt t x ∩ {y | P y}) =
    ∑ i : ZMod (addOrderOf t), if P (x+circular t i) then w (x+circular t i) else 0 := by
  rw [← mass_orbitAt t x (fun y => if P y then w y else 0)]
  unfold mass
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : y ∈ orbitAt t x <;> by_cases hy : P y <;> simp [h,hy]

/-- Coarse slot k is exactly the same group point in the two cyclic charts. -/
theorem circular_coarse_slot {A : Type*} [AddCommGroup A] (s : A) (ell : ℤ)
    [NeZero (addOrderOf (ell • s))]
    (size : (addOrderOf (ell • s) : ℤ)*ell=(addOrderOf s : ℤ))
    (k : ZMod (addOrderOf (ell • s))) :
    circular s (SingleCircle.slot 0 ell k) = circular (ell • s) k := by
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective k
  rw [SingleCircle.slot_cast _ _ size]
  rw [zero_add,circular_cast,circular_cast,mul_zsmul]

namespace Form

variable {A : Type*} [AddCommGroup A] {m : ℕ}

theorem gate_orbit (F : Form A m) (s : Label A m) (x : A)
    (k : ZMod (addOrderOf s.dir)) :
    F.gate s (x+circular s.dir k)=F.gate s x := by
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective k
  simp [gate,F.alternating]

/-- The single-label local inequality directly on the three physical group circles. Only
the coarse centers where q is legal contribute to the first mass. -/
theorem singlePhysical [Fintype A] (F : Form A m) (w : A → ℤ) (s q : Label A m)
    (x : A) (ell : ℤ) [NeZero (addOrderOf s.dir)] [NeZero (addOrderOf (ell • s.dir))]
    (hm : 0 < m) (hmOdd : Odd m) (hel : 0<ell) (hodd : ell%2=1)
    (size : (addOrderOf (ell • s.dir):ℤ)*ell=(addOrderOf s.dir:ℤ))
    (center : F.gate s x=0) (cross : F.B q.dir s.dir ≠0)
    (hs : ∀ y, F.gate s y≠0 → w y + w (y+s.dir) ≤ 0)
    (hp : ∀ y, F.gate q y≠0 → w y + w (y+q.dir) ≤ 0)
    (hn : ∀ y, F.gate q y≠0 → w y + w (y-q.dir) ≤ 0) :
    mass w (orbitAt (ell • s.dir) x ∩ {y | F.gate q y≠0}) +
    mass w (orbitAt s.dir (x+q.dir)) + mass w (orbitAt s.dir (x-q.dir)) ≤ 0 := by
  classical
  let t := ell • s.dir
  let b := F.B t q.dir
  let gate (k : ZMod (addOrderOf t)) := F.gate q (x+circular t k)
  have cycle : addOrderOf t • b=0 := by
    calc
      _ = F.B (addOrderOf t • t) q.dir := by rw [map_nsmul,AddMonoidHom.nsmul_apply]
      _ = 0 := by rw [addOrderOf_nsmul_eq_zero]; simp
  have calcGate (k : ℤ) : gate (k : ZMod (addOrderOf t))=F.gate q x+k • b := by
    simp [gate,Form.gate,b,add_assoc]
  have su : F.gate s (x+q.dir) ≠ 0 := by
    change s.bias+F.B x s.dir=0 at center
    simpa [Form.gate,← add_assoc,center] using cross
  have sv : F.gate s (x-q.dir) ≠ 0 := by
    change s.bias+F.B x s.dir=0 at center
    simpa [Form.gate,sub_eq_add_neg,← add_assoc,center] using cross
  rw [mass_filter_orbit,mass_orbitAt,mass_orbitAt]
  apply SingleCircle.three_mass hm hmOdd 0 ell hel hodd size (F.gate q x) b cycle gate calcGate
    (fun k => w (x+circular t k)) (fun z => w (x+q.dir+circular s.dir z))
    (fun z => w (x-q.dir+circular s.dir z))
  · intro z
    simpa only [map_add,circular_one,← add_assoc] using
      hs (x+q.dir+circular s.dir z) (by rw [gate_orbit]; exact su)
  · intro z
    simpa only [map_add,circular_one,← add_assoc] using
      hs (x-q.dir+circular s.dir z) (by rw [gate_orbit]; exact sv)
  · intro k hk
    rw [circular_coarse_slot _ _ size]
    simpa only [add_right_comm] using hp (x+circular t k) hk
  · intro k hk
    rw [circular_coarse_slot _ _ size]
    simpa only [sub_eq_add_neg,add_right_comm] using hn (x+circular t k) hk

end Form
end ProbeCover

end

section

namespace SixSlots

theorem periodic_multiple {α : Type*} {f : ℤ → α} (N : ℤ) (hp : ∀ k, f (k+N)=f k)
    (i n : ℤ) : f (i+n*N)=f i := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [show i+(↑n+1)*N=(i+↑n*N)+N by ring,hp,ih]
  | pred n ih =>
    have H := hp (i+(-↑n-1)*N)
    rw [show i+(-↑n-1)*N+N=i+(-↑n)*N by ring,ih] at H
    exact H.symm

def Plan.offset (p : Plan) (s : Bank) (u : ℤ) : ℤ :=
  match s with
  | .UL | .VR => 0
  | .UR => if p.leftR then u else 0
  | .VL => if p.rightR then -u else 0

def Bank.shift (s : Bank) (u : ℤ) : ℤ :=
  match s with
  | .UL | .VR => 0
  | .UR => u
  | .VL => -u

theorem Plan.offset_cases (p : Plan) (s : Bank) (u : ℤ) :
    p.offset s u=0 ∨ p.offset s u=s.shift u := by cases s <;> cases p <;> simp [Plan.offset,Bank.shift,Plan.leftR,Plan.rightR]

def loc (f : ℤ → Plan) (s : Bank) (O ell u k : ℤ) : ℤ :=
  O+k*ell+(f k).offset s u

theorem loc_strict (f : ℤ → Plan) (s : Bank) (O ell u : ℤ) (he : 0<ell)
    (hsmall : -ell<u ∧ u<ell) : StrictMono (loc f s O ell u) := by
  apply strictMono_int_of_lt_succ
  intro k
  have lim : -ell<s.shift u ∧ s.shift u<ell := by cases s <;> simp [Bank.shift] <;> omega
  unfold loc
  rcases (f k).offset_cases s u with h|h <;> rcases (f (k+1)).offset_cases s u with g|g <;>
    rw [h,g] <;> linarith only [lim.1,lim.2,he]

theorem loc_periodic {N L : ℕ} (f : ℤ → Plan) (s : Bank) (O ell u : ℤ)
    (hp : ∀ k, f (k+N)=f k) (size : (N:ℤ)*ell=L) (k : ℤ) :
    loc f s O ell u (k+N)=loc f s O ell u k + L := by
  simp only [loc,hp,add_mul,size]; ring

theorem loc_cast_iff {N L : ℕ} (f : ℤ → Plan) (s : Bank) (O ell u : ℤ) (he : 0<ell)
    (hsmall : -ell<u ∧ u<ell) (hp : ∀ k, f (k+N)=f k) (size : (N:ℤ)*ell=L)
    (x y : ℤ) : ((loc f s O ell u x : ℤ) : ZMod L)=((loc f s O ell u y : ℤ) : ZMod L) ↔
      (x : ZMod N)=(y : ZMod N) := by
  let g := loc f s O ell u
  have mono := loc_strict f s O ell u he hsmall
  have shift := OddSpacing.all_periods g N L (loc_periodic f s O ell u hp size)
  rw [ZMod.intCast_eq_intCast_iff, ZMod.intCast_eq_intCast_iff,
      Int.modEq_iff_dvd,Int.modEq_iff_dvd]
  change (L:ℤ) ∣ g y-g x ↔ (N:ℤ) ∣ y-x
  constructor
  · rintro ⟨k,hk⟩
    have e : g y=g (x+k*N) := by rw [shift]; linear_combination hk
    have ex := mono.injective e
    exact ⟨k,by linear_combination ex⟩
  · rintro ⟨k,hk⟩
    have e : y=x+k*N := by linear_combination hk
    rw [e,shift]
    exact ⟨k,by ring⟩

end SixSlots

end

section

namespace SixSlots

instance : Fintype Bank := ⟨{.UL,.VL,.UR,.VR},by intro s; cases s <;> simp⟩

instance (p : Plan) (s : Bank) : Decidable (p.Hits s) := by unfold Plan.Hits; infer_instance

private theorem bank_sum (p : Plan) (w : Bank → ℤ) :
    (∑ s, if p.Hits s then w s else 0) = w p.left + w p.right := by
  classical
  change (∑ s ∈ ({.UL,.VL,.UR,.VR}:Finset Bank), if p.Hits s then w s else 0) = _
  cases p <;> simp [Plan.Hits,Plan.left,Plan.right,add_comm]

private theorem int_rep {N : ℕ} [NeZero N] (f : ℤ → Plan) (p : ∀ k, f (k+N)=f k)
    (k : ℤ) : f (((k : ZMod N).val : ℕ) : ℤ)=f k := by
  rw [ZMod.val_intCast]
  have eq : k%N=k+(-(k/N))*(N:ℤ) := by
    have part := Int.emod_add_ediv_mul k (N:ℤ)
    linear_combination part
  rw [eq,periodic_multiple _ p]

/-- One bank's total weight is bounded by the weights at the positions used by
the selected centers. The injection of shifted coarse slots is proved internally. -/
private theorem bank_mass {N L : ℕ} [NeZero N] [NeZero L]
    (f : ℤ → Plan) (s : Bank) (O ell u : ℤ) (w : ZMod L → ℤ)
    (he : 0<ell) (ho : ell%2=1) (hu : u%2=0) (small : -ell<u ∧ u<ell)
    (size : (N:ℤ)*ell=L) (per : ∀ k, f (k+N)=f k)
    (space : Spaced (fun k => (f k).Hits s) N) (edges : ∀ z, w z+w (z+1)≤0) :
    ∑ z, w z ≤ ∑ i : ZMod N, if (f (i.val : ℤ)).Hits s then w (loc f s O ell u i.val : ZMod L) else 0 := by
  classical
  let pos (i : ZMod N) : ZMod L := (loc f s O ell u i.val : ZMod L)
  have inj : Function.Injective pos := by
    intro x y h
    have eq := (loc_cast_iff f s O ell u he small per size (x.val : ℤ) (y.val : ℤ)).mp h
    simpa using eq
  let used := (Finset.univ : Finset (ZMod N)).filter (fun i => (f (i.val : ℤ)).Hits s)
  let S := used.image pos
  have hits (x : ZMod L) : x ∈ S ↔ ∃ k : ℤ, (f k).Hits s ∧ x=(loc f s O ell u k : ZMod L) := by
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i.val,(Finset.mem_filter.mp hi).2,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      refine Finset.mem_image.mpr ⟨(k : ZMod N),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · simpa only [int_rep _ per] using hk
      · apply (loc_cast_iff f s O ell u he small per size _ k).mpr
        simp
  have bound : ∑ z, w z ≤ ∑ z ∈ S, w z := by
    rcases space with empty | cuts
    · have hs : S=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨k,hk,_⟩ := (hits x).mp hx
        exact empty k hk
      simpa [hs] using OddMass.cycle_le_zero w edges
    · obtain ⟨cut⟩ := cuts
      let off (j : ℤ) := (f (cut.point j)).offset s u
      have hs : -ell<s.shift u ∧ s.shift u<ell := by cases s <;> simp [Bank.shift] <;> omega
      have hu' : (s.shift u)%2=0 := by cases s <;> simp [Bank.shift] <;> omega
      obtain ⟨g,_,fixed,other⟩ := OddSpacing.exists_shifted_cover (L:=L)
        ell (s.shift u) cut.period N O cut.point off he ho hu' hs size cut.step_pos
        (fun i => by obtain ⟨t,ht⟩ := cut.step_odd i; omega) cut.periodic
        (fun i => (f _).offset_cases s u) (fun i => by simp only [off,cut.periodic,per])
      apply OddMass.cycle_le_hits S w edges g
      · intro x hx
        obtain ⟨k,hk,rfl⟩ := (hits _).mp hx
        obtain ⟨i,rfl⟩ := (cut.exact_range k).mp hk
        exact fixed i
      · intro x hx
        apply other
        intro i e
        exact hx ((hits _).mpr ⟨cut.point i,(cut.exact_range _).mpr ⟨i,rfl⟩,e⟩)
  calc
    ∑ z, w z ≤ ∑ z ∈ S, w z := bound
    _ = ∑ i ∈ used, w (pos i) := Finset.sum_image (fun _ _ _ _ e => inj e)
    _ = _ := by unfold used pos; rw [Finset.sum_filter]

/-- Six-circle inequality. O supplies an independent integer origin on each
healthy circle. Each plan edge at a coarse index has its actual offset built in. -/
theorem six_mass {m N L : ℕ} [NeZero N] [NeZero L]
    (odd : Odd m) (hm : 0 < m) (a b e d : ZMod m) (hd : d ≠ 0) (cycle : N • b=0)
    (ell u : ℤ) (O : Bank → ℤ) (he : 0<ell) (ho : ell%2=1) (hu : u%2=0)
    (small : -ell<u ∧ u<ell) (size : (N:ℤ)*ell=L)
    (left right : ZMod N → ℤ) (w : Bank → ZMod L → ℤ)
    (edges : ∀ s z, w s z+w s (z+1)≤0)
    (center : ∀ (k : ℤ) (p : Plan), p.Legal (a+k • b) e d →
      left (k : ZMod N)+w p.left ((O p.left+k*ell+p.offset p.left u : ℤ) : ZMod L)≤0 ∧
      right (k : ZMod N)+w p.right ((O p.right+k*ell+p.offset p.right u : ℤ) : ZMod L)≤0) :
    (∑ i, left i)+(∑ i, right i)+(∑ s, ∑ z, w s z)≤0 := by
  classical
  obtain ⟨f,legal,per,spaces⟩ := cyclic_schedule odd hm (Nat.pos_of_ne_zero (NeZero.ne N)) a b e d hd cycle
  let mass (s : Bank) (i : ZMod N) :=
    if (f (i.val : ℤ)).Hits s then w s (loc f s (O s) ell u i.val : ZMod L) else 0
  have hbank (s : Bank) : ∑ z, w s z ≤ ∑ i, mass s i :=
    bank_mass f s (O s) ell u (w s) he ho hu small size per (spaces s) (edges s)
  have hcenter (i : ZMod N) : left i+right i+∑ s, mass s i ≤0 := by
    have eq := bank_sum (f (i.val : ℤ)) (fun s => w s (loc f s (O s) ell u i.val : ZMod L))
    have h := center i.val (f (i.val : ℤ)) (legal _)
    simp only [Int.cast_natCast,ZMod.natCast_zmod_val] at h
    dsimp only [mass]
    rw [eq]
    dsimp only [loc]
    omega
  have total := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => hcenter i)
  simp only [Finset.sum_add_distrib] at total
  have bnd := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => hbank s)
  rw [Finset.sum_comm (f:=mass)] at bnd
  omega

end SixSlots

end

section

namespace SixSlots

/-- Direct form using the two healthy neighbors of q on each center circle
and the single specified healthy neighbor of r. The two r offsets are +u and -u. -/
theorem six_mass_edges {m N L : ℕ} [NeZero N] [NeZero L]
    (odd : Odd m) (hm : 0 < m) (a b e d : ZMod m) (hd : d ≠ 0) (cycle : N • b=0)
    (ell u : ℤ) (O : Bank → ℤ) (he : 0<ell) (ho : ell%2=1) (hu : u%2=0)
    (small : -ell<u ∧ u<ell) (size : (N:ℤ)*ell=L)
    (left right : ZMod N → ℤ) (w : Bank → ZMod L → ℤ)
    (edges : ∀ s z, w s z+w s (z+1)≤0)
    (lq : ∀ k : ℤ, a+k • b ≠ 0 →
      left (k : ZMod N)+w .UL ((O .UL+k*ell : ℤ) : ZMod L)≤0 ∧
      left (k : ZMod N)+w .VL ((O .VL+k*ell : ℤ) : ZMod L)≤0)
    (rq : ∀ k : ℤ, a+k • b+e ≠ 0 →
      right (k : ZMod N)+w .UR ((O .UR+k*ell : ℤ) : ZMod L)≤0 ∧
      right (k : ZMod N)+w .VR ((O .VR+k*ell : ℤ) : ZMod L)≤0)
    (lr : ∀ k : ℤ, a+k • b+d ≠ 0 →
      left (k : ZMod N)+w .UR ((O .UR+k*ell+u : ℤ) : ZMod L)≤0)
    (rr : ∀ k : ℤ, a+k • b+e+d ≠ 0 →
      right (k : ZMod N)+w .VL ((O .VL+k*ell-u : ℤ) : ZMod L)≤0) :
    (∑ i, left i)+(∑ i, right i)+(∑ s, ∑ z, w s z)≤0 := by
  apply six_mass odd hm a b e d hd cycle ell u O he ho hu small size left right w edges
  intro k p h
  cases p with
  | bothQ => exact ⟨by simpa [Plan.left,Plan.right,Plan.offset,Plan.rightR] using (lq k h.1).2,
      by simpa [Plan.left,Plan.right,Plan.offset,Plan.leftR] using (rq k h.2).1⟩
  | bothR => exact ⟨by simpa [Plan.left,Plan.right,Plan.offset,Plan.leftR] using lr k h.1,
      by simpa [Plan.left,Plan.right,Plan.offset,Plan.rightR,sub_eq_add_neg] using rr k h.2⟩
  | plusBad => exact ⟨by simpa [Plan.left,Plan.right,Plan.offset] using (lq k h.1).1,
      by simpa [Plan.left,Plan.right,Plan.offset,Plan.rightR,sub_eq_add_neg] using rr k h.2⟩
  | plusNear => exact ⟨by simpa [Plan.left,Plan.right,Plan.offset,Plan.rightR] using (lq k h.1).2,
      by simpa [Plan.left,Plan.right,Plan.offset] using (rq k h.2).2⟩
  | minusBad => exact ⟨by simpa [Plan.left,Plan.right,Plan.offset,Plan.leftR] using lr k h.1,
      by simpa [Plan.left,Plan.right,Plan.offset] using (rq k h.2).2⟩
  | minusNear => exact ⟨by simpa [Plan.left,Plan.right,Plan.offset] using (lq k h.1).1,
      by simpa [Plan.left,Plan.right,Plan.offset,Plan.leftR] using (rq k h.2).1⟩

end SixSlots

end

section

open scoped BigOperators
namespace ProbeCover.Form

variable {A : Type*} [AddCommGroup A] [Fintype A] {m : ℕ}

private def bankOrigin (x D q : A) : SixSlots.Bank → A
  | .UL => x+q
  | .VL => x-q
  | .UR => x+D+q
  | .VR => x+D-q

omit [Fintype A] in
private theorem bil_shift (F : Form A m) (s q : Label A m) (x : A) (z : ℤ) :
    F.gate q (x+z • s.dir) = F.gate q x+z • F.B s.dir q.dir := by
  simp only [gate,map_add,map_zsmul,AddMonoidHom.add_apply,AddMonoidHom.zsmul_apply]
  abel

/-- Actual-group six-circle inequality with the r-label displacement decomposed
into the q displacement, the neighboring-center displacement D, and the even
within-circle offset. The two center blocks have step ell times the pivot direction. -/
theorem six_physical (F : Form A m) (odd : Odd m) (hm : 0 < m)
    (Q : Finset (Label A m)) (w : A → ℤ)
    (hw : ∀ x y, F.Move Q x y → w x+w y≤0)
    (s q r : Label A m) (hs : s∈Q) (hq : q∈Q) (hr : r∈Q)
    (x D : A) (ell u : ℤ) (he : 0<ell) (ho : ell%2=1) (hu : u%2=0)
    (small : -ell<u ∧ u<ell) (rel : r.dir=q.dir+D+u • s.dir)
    (perp : F.B D s.dir=0) (zero : F.gate s x=0) (external : F.B q.dir s.dir ≠ 0)
    (hd : F.gate r x-F.gate q x ≠ 0)
    (size : (addOrderOf (ell • s.dir) : ℤ)*ell=addOrderOf s.dir) :
    (mass w (orbitAt (ell • s.dir) x)+mass w (orbitAt s.dir (x+q.dir))+
      mass w (orbitAt s.dir (x-q.dir)))+
    (mass w (orbitAt (ell • s.dir) (x+D))+mass w (orbitAt s.dir (x+D+q.dir))+
      mass w (orbitAt s.dir (x+D-q.dir))) ≤ 0 := by
  classical
  let t := ell • s.dir
  let N := addOrderOf t
  let L := addOrderOf s.dir
  let _ : NeZero N := ⟨(addOrderOf_pos t).ne'⟩
  let _ : NeZero L := ⟨(addOrderOf_pos s.dir).ne'⟩
  let a := F.gate q x
  let b := F.B t q.dir
  let e := F.B D q.dir
  let d := F.gate r x - F.gate q x
  let l (i : ZMod N) := w (x+circular t i)
  let rr (i : ZMod N) := w (x+D+circular t i)
  let W (S : SixSlots.Bank) (z : ZMod L) := w (bankOrigin x D q.dir S + circular s.dir z)
  have cycle : N • b=0 := by
    dsimp only [N,b]
    have h := congrArg (fun y => F.B y q.dir) (addOrderOf_nsmul_eq_zero t)
    simpa only [map_nsmul,AddMonoidHom.nsmul_apply,map_zero,AddMonoidHom.zero_apply] using h
  have rs : F.B s.dir r.dir = F.B s.dir q.dir := by
    rw [rel,map_add,map_add,map_zsmul,F.alternating,F.skew s.dir D,perp]
    simp
  have rd : F.B D r.dir = F.B D q.dir := by
    rw [rel,map_add,map_add,map_zsmul,F.alternating,perp]
    simp
  have gates (k : ℤ) :
      F.gate q (x+k • t) = a+k • b ∧
      F.gate q (x+D+k • t) = a+k • b+e ∧
      F.gate r (x+k • t) = a+k • b+d ∧
      F.gate r (x+D+k • t) = a+k • b+e+d := by
    have bt : F.B t r.dir=F.B t q.dir := by
      simp only [t,map_zsmul,AddMonoidHom.zsmul_apply,rs]
    simp only [gate,a,b,e,d,map_add,map_zsmul,AddMonoidHom.add_apply,AddMonoidHom.zsmul_apply]
    constructor
    · abel
    constructor
    · abel
    constructor <;> simp only [bt,rd] <;> abel
  have C (n : ℤ) : n • t=(n*ell) • s.dir := by simp [t,mul_smul]
  have cS (k : ℤ) : circular s.dir (k : ZMod L) = k • s.dir := circular_cast _ _
  have cT (k : ℤ) : circular t (k : ZMod N) = k • t := circular_cast _ _
  have healthy (S : SixSlots.Bank) : F.gate s (bankOrigin x D q.dir S) ≠ 0 := by
    have z : s.bias+F.B x s.dir=0 := zero
    cases S <;>
      simp only [bankOrigin,gate,map_add,map_sub,AddMonoidHom.add_apply,AddMonoidHom.sub_apply,
        perp,add_zero] <;>
      first | (intro hh; apply external; linear_combination hh-z)
            | (intro hh; apply external; linear_combination z-hh)
  have plus (p : Label A m) (hp : p∈Q) (y : A) (hy : F.gate p y ≠ 0) :
      w y+w (y+p.dir) ≤ 0 := hw _ _ ⟨p,hp,hy,Or.inl rfl⟩
  have minus (p : Label A m) (hp : p∈Q) (y : A) (hy : F.gate p y ≠ 0) :
      w y+w (y-p.dir) ≤ 0 := hw _ _ ⟨p,hp,hy,Or.inr rfl⟩
  have edges (S : SixSlots.Bank) (z : ZMod L) : W S z + W S (z+1)≤0 := by
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective z
    have h := plus s hs (bankOrigin x D q.dir S+k • s.dir) (by
      rw [bil_shift,F.alternating,zsmul_zero,add_zero]
      exact healthy S)
    simpa only [W,map_add,circular_one,cS,add_assoc] using h
  have bound := SixSlots.six_mass_edges (N:=N) (L:=L) odd hm a b e d hd cycle ell u
    (fun _ => 0) he ho hu small size l rr W edges
  have base := bound (by
    intro k hk
    have h : F.gate q (x+k • t) ≠ 0 := by rwa [(gates k).1]
    constructor
    · convert plus q hq (x+k • t) h using 1 <;>
        simp only [l,W,bankOrigin,cS,cT,zero_add,C] <;> abel
    · convert minus q hq (x+k • t) h using 1 <;>
        simp only [l,W,bankOrigin,cS,cT,zero_add,C] <;> abel)
    (by
    intro k hk
    have h : F.gate q (x+D+k • t) ≠ 0 := by rwa [(gates k).2.1]
    constructor
    · convert plus q hq (x+D+k • t) h using 1 <;>
        simp only [rr,W,bankOrigin,cS,cT,zero_add,C] <;> abel
    · convert minus q hq (x+D+k • t) h using 1 <;>
        simp only [rr,W,bankOrigin,cS,cT,zero_add,C] <;> abel)
    (by
    intro k hk
    have h : F.gate r (x+k • t) ≠ 0 := by rwa [(gates k).2.2.1]
    convert plus r hr (x+k • t) h using 1 <;>
      simp only [l,W,bankOrigin,cS,cT,zero_add,C,rel,add_smul] <;> abel)
    (by
    intro k hk
    have h : F.gate r (x+D+k • t) ≠ 0 := by rwa [(gates k).2.2.2]
    convert minus r hr (x+D+k • t) h using 1 <;>
      simp only [rr,W,bankOrigin,cS,cT,zero_add,C,rel,sub_smul] <;> abel)
  have bsum : (∑ S, ∑ z, W S z) =
      (∑ z, W .UL z)+(∑ z, W .VL z)+(∑ z, W .UR z)+(∑ z, W .VR z) := by
    change (∑ S ∈ ({.UL,.VL,.UR,.VR} : Finset SixSlots.Bank), ∑ z, W S z) = _
    simp; abel
  rw [bsum] at base
  simp only [mass_orbitAt]
  dsimp only [W,l,rr,bankOrigin,L,N,t] at base
  omega

end ProbeCover.Form

end

section

open Classical
namespace ProbeCover.Form

variable {A : Type*} [AddCommGroup A] [Fintype A] {m : ℕ}

noncomputable def physBlock (F : Form A m) (w : A → ℤ)
    (C : Finset (Label A m)) (s q : Label A m) (ell : ℤ) (x : A) : ℤ :=
  mass w (orbitAt (ell • s.dir) x ∩ {y | F.Live C y}) +
  mass w (orbitAt s.dir (x+q.dir)) + mass w (orbitAt s.dir (x-q.dir))

omit [Fintype A] in
theorem physical_slopes (F : Form A m) (s q r : Label A m) (d : A) (u : ℤ)
    (rel : r.dir=q.dir+d+u • s.dir) (perp : F.B d s.dir=0) :
    F.B s.dir r.dir = F.B s.dir q.dir ∧ F.B d r.dir = F.B d q.dir := by
  constructor
  · rw [rel,map_add,map_add,map_zsmul,F.alternating,F.skew s.dir d,perp]
    simp
  · rw [rel,map_add,map_add,map_zsmul,F.alternating,perp]
    simp

omit [Fintype A] in
private theorem delta_move (F : Form A m) (q r : Label A m) (x v : A)
    (h : F.B v r.dir = F.B v q.dir) :
    F.gate r (x+v)-F.gate q (x+v)=F.gate r x-F.gate q x := by
  simp only [gate,map_add,AddMonoidHom.add_apply,h]
  abel

omit [Fintype A] in
private theorem delta_orbit (F : Form A m) (s q r : Label A m) (ell : ℤ) {x y : A}
    (h : F.B s.dir r.dir=F.B s.dir q.dir) (hy : y ∈ orbitAt (ell • s.dir) x) :
    F.gate r y - F.gate q y = F.gate r x - F.gate q x := by
  obtain ⟨k,rfl⟩ := hy
  apply F.delta_move
  simp only [map_zsmul,AddMonoidHom.zsmul_apply,h]

omit [Fintype A] in
private theorem all_live (F : Form A m) (C : Finset (Label A m)) (s q r : Label A m)
    (hq : q∈C) (hr : r∈C) (ell : ℤ) (x : A)
    (slope : F.B s.dir r.dir=F.B s.dir q.dir)
    (active : F.gate r x-F.gate q x≠0) :
    orbitAt (ell • s.dir) x ∩ {y | F.Live C y}=orbitAt (ell • s.dir) x := by
  ext y
  constructor
  · exact And.left
  · intro hy
    refine ⟨hy,?_⟩
    by_cases hq0 : F.gate q y=0
    · refine ⟨r,hr,?_⟩
      intro hr0
      apply active
      rw [← F.delta_orbit s q r ell slope hy,hq0,hr0,sub_self]
    · exact ⟨q,hq,hq0⟩

theorem physBlock_inactive (F : Form A m) (w : A → ℤ) (C : Finset (Label A m))
    (s q : Label A m) (hq : q∈C)
    (hw : ∀ x y, F.Move (insert s C) x y → w x+w y≤0)
    (ell : ℤ) (x : A) (odd : Odd m) (hm : 0 < m)
    (he : 0<ell) (ho : ell%2=1)
    (size : (addOrderOf (ell • s.dir):ℤ)*ell=addOrderOf s.dir)
    (zero : F.gate s x=0) (cross : F.B q.dir s.dir≠0)
    (slopes : ∀ r∈C, F.B s.dir r.dir=F.B s.dir q.dir)
    (inactive : ∀ r∈C, F.gate r x=F.gate q x) :
    F.physBlock w C s q ell x ≤ 0 := by
  classical
  let _ : NeZero (addOrderOf s.dir) := ⟨(addOrderOf_pos _).ne'⟩
  let _ : NeZero (addOrderOf (ell • s.dir)) := ⟨(addOrderOf_pos _).ne'⟩
  have support : orbitAt (ell • s.dir) x ∩ {y | F.Live C y} =
      orbitAt (ell • s.dir) x ∩ {y | F.gate q y≠0} := by
    ext y
    constructor
    · rintro ⟨hy,r,hr,act⟩
      refine ⟨hy,?_⟩
      have hh := F.delta_orbit s q r ell (slopes r hr) hy
      rw [inactive r hr,sub_self,sub_eq_zero] at hh
      change F.gate q y ≠ 0
      rwa [← hh]
    · rintro ⟨hy,act⟩
      exact ⟨hy,q,hq,act⟩
  unfold physBlock
  rw [support]
  exact F.singlePhysical w s q x ell hm odd he ho size zero cross
    (fun y h => hw _ _ ⟨s,Finset.mem_insert_self _ _,h,Or.inl rfl⟩)
    (fun y h => hw _ _ ⟨q,Finset.mem_insert_of_mem hq,h,Or.inl rfl⟩)
    (fun y h => hw _ _ ⟨q,Finset.mem_insert_of_mem hq,h,Or.inr rfl⟩)

theorem physBlock_forward (F : Form A m) (w : A → ℤ) (C : Finset (Label A m))
    (s q r : Label A m) (hq : q∈C) (hr : r∈C)
    (hw : ∀ x y, F.Move (insert s C) x y → w x+w y≤0)
    (ell u : ℤ) (x d : A) (odd : Odd m) (hm : 0 < m)
    (he : 0<ell) (ho : ell%2=1) (hu : u%2=0) (small : -ell<u ∧ u<ell)
    (size : (addOrderOf (ell • s.dir):ℤ)*ell=addOrderOf s.dir)
    (rel : r.dir=q.dir+d+u • s.dir) (perp : F.B d s.dir=0)
    (zero : F.gate s x=0) (cross : F.B q.dir s.dir≠0)
    (active : F.gate r x-F.gate q x≠0) :
    F.physBlock w C s q ell x + F.physBlock w C s q ell (x+d) ≤ 0 := by
  obtain ⟨sl,dl⟩ := F.physical_slopes s q r d u rel perp
  have a' : F.gate r (x+d)-F.gate q (x+d) ≠ 0 := by rwa [F.delta_move q r x d dl]
  unfold physBlock
  rw [F.all_live C s q r hq hr ell x sl active,F.all_live C s q r hq hr ell (x+d) sl a']
  exact F.six_physical odd hm (insert s C) w hw s q r (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem hq) (Finset.mem_insert_of_mem hr) x d ell u he ho hu small
    rel perp zero cross active size

theorem physBlock_backward (F : Form A m) (w : A → ℤ) (C : Finset (Label A m))
    (s q r : Label A m) (hq : q∈C) (hr : r∈C)
    (hw : ∀ x y, F.Move (insert s C) x y → w x+w y≤0)
    (ell u : ℤ) (x d : A) (odd : Odd m) (hm : 0 < m)
    (he : 0<ell) (ho : ell%2=1) (hu : u%2=0) (small : -ell<u ∧ u<ell)
    (size : (addOrderOf (ell • s.dir):ℤ)*ell=addOrderOf s.dir)
    (rel : r.dir=q.dir+d+u • s.dir) (perp : F.B d s.dir=0)
    (zero : F.gate s x=0) (cross : F.B q.dir s.dir≠0)
    (active : F.gate r x-F.gate q x≠0) :
    F.physBlock w C s q ell x + F.physBlock w C s q ell (x-d) ≤ 0 := by
  have dl := (F.physical_slopes s q r d u rel perp).2
  have a' : F.gate r (x-d)-F.gate q (x-d) ≠ 0 := by
    rw [show x-d=x+(-d) from sub_eq_add_neg _ _,F.delta_move q r x (-d) (by simp only [map_neg,AddMonoidHom.neg_apply,dl])]
    exact active
  have z' : F.gate s (x-d)=0 := by simpa [gate,perp] using zero
  have bound := F.physBlock_forward w C s q r hq hr hw ell u (x-d) d odd hm he ho hu small
    size rel perp z' cross a'
  rw [sub_add_cancel] at bound
  omega

end ProbeCover.Form

end

section

open Classical
open scoped BigOperators

namespace ProbeCover.Form

/-- Local class contribution after choosing small even representatives of its difference probes. -/
theorem classLocal {A : Type} [AddCommGroup A] [Fintype A] {m : ℕ}
    (F : Form A m) (H : AddSubgroup A) (x₀ : A)
    (s q : Label A m) (C : Finset (Label A m)) (hq : q ∈ C)
    [Fintype (Circles.W H s.dir)] (ann : ∀ x : A, m • x=0)
    (bound : ℕ) (hcard : (C.erase q).card < bound) (ih : SmallerScore m bound)
    (w : A → ℤ) (hw : ∀ x y, F.Move (insert s C) x y → w x+w y≤0)
    (d : (C.erase q) → H) (u : (C.erase q) → ℤ)
    (rel : ∀ r : C.erase q, r.val.dir=q.dir+(d r:A)+u r • s.dir)
    (hu : ∀ r, Even (u r))
    (small : ∀ r, -(Circles.fineIndex H s.dir : ℤ)<u r ∧ u r<Circles.fineIndex H s.dir)
    (perp : ∀ z : H, F.B (z:A) s.dir=0) (zero : F.gate s x₀=0) (cross : F.B q.dir s.dir≠0)
    (hm : 0 < m) (odd : Odd m) (he : 0<(Circles.fineIndex H s.dir : ℤ))
    (ho : (Circles.fineIndex H s.dir : ℤ)%2=1)
    (size : (addOrderOf ((Circles.fineIndex H s.dir : ℤ) • s.dir) : ℤ) *
      (Circles.fineIndex H s.dir : ℤ) = (addOrderOf s.dir : ℤ)) :
    ∑ i : Circles.W H s.dir, F.physBlock w C s q (Circles.fineIndex H s.dir : ℤ)
      (x₀+(Circles.rep H s.dir i:A)) ≤ 0 := by
  classical
  let ell : ℤ := Circles.fineIndex H s.dir
  let block (z : H) := F.physBlock w C s q ell (x₀+(z:A))
  have base (z : H) : F.gate s (x₀+(z:A))=0 := by
    simpa [gate,perp] using zero
  have slopes (r : Label A m) (hr : r∈C) : F.B s.dir r.dir=F.B s.dir q.dir := by
    by_cases eq : r=q
    · rw [eq]
    · let j : C.erase q := ⟨r,Finset.mem_erase.mpr ⟨eq,hr⟩⟩
      exact (F.physical_slopes s q r (d j:A) (u j) (rel j) (perp _)).1
  apply F.classLocalSum H x₀ s q C hq ann bound hcard ih d u rel perp block
  · intro z
    unfold block physBlock
    have hco := Circles.orbit_coarse_rebase H s.dir x₀ z
    change orbitAt (Circles.fineIndex H s.dir • s.dir) _ = orbitAt _ _ at hco
    simp only [ell,natCast_zsmul,hco,Circles.orbit_fine_rebase,sub_eq_add_neg] <;> rfl
  · intro z same
    apply F.physBlock_inactive w C s q hq hw ell _ odd hm he ho size (base z) cross slopes
    intro r hr
    by_cases e : r=q
    · rw [e]
    · exact same ⟨r,Finset.mem_erase.mpr ⟨e,hr⟩⟩
  · intro z r diff
    have b := F.physBlock_forward w C s q r.val hq (Finset.mem_of_mem_erase r.property)
      hw ell (u r) (x₀+(z:A)) (d r:A) odd hm he ho (by obtain ⟨i,hi⟩ := hu r; omega)
      (small r) size (rel r) (perp _) (base z) cross (sub_ne_zero.mpr diff)
    simpa only [block,AddSubgroup.coe_add,add_assoc] using b

end ProbeCover.Form

end

section

open Classical

namespace ProbeCover.Form
variable {A : Type*} [AddCommGroup A] {m : ℕ} (F : Form A m)

def reverseLabel (q : Label A m) : Label A m := ⟨-q.dir,-q.bias⟩

@[simp] theorem gate_reverseLabel (q : Label A m) (x : A) :
    F.gate (reverseLabel q) x = -F.gate q x := by
  simp [reverseLabel,gate,neg_add_rev,add_comm]

noncomputable def orientTo (H : AddSubgroup A) (q r : Label A m) : Label A m :=
  if r.dir-q.dir ∈ H then r else reverseLabel r

theorem orient_gap {H : AddSubgroup A} {q r : Label A m}
    (h : r.dir-q.dir ∈ H ∨ r.dir+q.dir ∈ H) : (orientTo H q r).dir-q.dir ∈ H := by
  unfold orientTo
  split
  · assumption
  · rename_i hn
    have hb := H.neg_mem (h.resolve_left hn)
    change -r.dir-q.dir ∈ H
    convert hb using 1 <;> abel

theorem orient_gate_iff (H : AddSubgroup A) (q r : Label A m) (x : A) :
    F.gate (orientTo H q r) x ≠ 0 ↔ F.gate r x ≠ 0 := by
  unfold orientTo
  split <;> simp

/-- A weight inequality for a real label also holds after reversing its orientation. -/
theorem orient_edge (Q : Finset (Label A m)) (w : A → ℤ)
    (hw : ∀ x y, F.Move Q x y → w x + w y ≤ 0)
    (H : AddSubgroup A) (q r : Label A m) (hr : r ∈ Q)
    (x y : A) (act : F.gate (orientTo H q r) x ≠ 0)
    (endpt : y=x+(orientTo H q r).dir ∨ y=x-(orientTo H q r).dir) : w x+w y≤0 := by
  apply hw x y
  refine ⟨r,hr,(F.orient_gate_iff _ _ _ _).mp act,?_⟩
  unfold orientTo at endpt
  split at endpt
  · exact endpt
  · simpa [reverseLabel,sub_eq_add_neg,or_comm] using endpt

noncomputable def orientedClass (E R : Finset (Label A m)) (s : A) (q : Label A m) :=
  (F.classAt E R s q).image (orientTo (F.orbitGroup s E) q)

theorem oriented_q (E R : Finset (Label A m)) (s : A) {q : Label A m} (hq : q ∈ R) :
    q ∈ F.orientedClass E R s q := by
  exact Finset.mem_image.mpr ⟨q,F.class_member E R s hq,by simp [orientTo]⟩

theorem oriented_live (E R : Finset (Label A m)) (s : A) (q : Label A m) (x : A) :
    F.Live (F.orientedClass E R s q) x ↔ F.Live (F.classAt E R s q) x := by
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨i,hi,(F.orient_gate_iff _ _ _ _).mp h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨_,Finset.mem_image_of_mem _ hi,(F.orient_gate_iff _ _ _ _).mpr h⟩

theorem oriented_gap (E R : Finset (Label A m)) (s : A) (q : Label A m)
    {r : Label A m} (hr : r ∈ F.orientedClass E R s q) : r.dir-q.dir ∈ F.orbitGroup s E := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
  exact orient_gap (Finset.mem_filter.mp hi).2

theorem oriented_edge (E R Q : Finset (Label A m)) (hR : R ⊆ Q) (s : A) (q : Label A m)
    (w : A → ℤ) (hw : ∀ x y, F.Move Q x y → w x+w y≤0) (r : Label A m)
    (hr : r ∈ F.orientedClass E R s q) (x y : A) (ha : F.gate r x ≠ 0)
    (hy : y=x+r.dir ∨ y=x-r.dir) : w x+w y≤0 := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
  exact F.orient_edge Q w hw _ q i (hR (Finset.mem_filter.mp hi).1) x y ha hy

end ProbeCover.Form

end

section

namespace ProbeCover.Circles

variable {A : Type*} [AddCommGroup A] [Fintype A]

theorem index_dvd (H : AddSubgroup A) (s : A) : fineIndex H s ∣ addOrderOf s :=
  addOrderOf_map_dvd (QuotientAddGroup.mk' H) s

theorem index_pos (H : AddSubgroup A) (s : A) : 0 < fineIndex H s :=
  addOrderOf_pos _

theorem index_odd {m : ℕ} (odd : Odd m) (ann : ∀ x : A, m • x = 0) (H : AddSubgroup A)
    (s : A) : Odd (fineIndex H s) :=
  odd.of_dvd_nat ((index_dvd H s).trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (ann s)))

theorem index_size (H : AddSubgroup A) (s : A) :
    (addOrderOf ((fineIndex H s : ℤ) • s):ℤ)*(fineIndex H s : ℤ)=addOrderOf s := by
  rw [natCast_zsmul]
  have h : addOrderOf (fineIndex H s • s) = addOrderOf s / fineIndex H s :=
    addOrderOf_nsmul_of_dvd (index_pos H s).ne' (index_dvd H s)
  exact_mod_cast h ▸ Nat.div_mul_cancel (index_dvd H s)

theorem inner_rad {m : ℕ} (F : Form A m) (H : AddSubgroup A) (s : A)
    (ort : ∀ x : H, F.B (x:A) s = 0) :
    ∀ z ∈ inner H s, ∀ x : H, F.B (z:A) (x:A)=0 := by
  rintro z ⟨k,rfl⟩ x
  change F.B (k • (fineIndex H s • s)) (x:A) = 0
  have hz : F.B s (x:A) = 0 := by rw [F.skew,ort,neg_zero]
  simp [hz]

theorem quotient_exp {m : ℕ} (ann : ∀ x : A, m • x = 0) (H : AddSubgroup A) (s : A)
    (v : W H s) : m • v = 0 := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (inner H s) v
  rw [← map_nsmul]
  have hx : m•x=0 := Subtype.ext (ann x)
  simp [hx]

end ProbeCover.Circles

end

section

open Classical
open scoped BigOperators
namespace ProbeCover

theorem mass_union_disjoint {A : Type*} [Fintype A] (w : A → ℤ) (S T : Set A)
    (h : Disjoint S T) : mass w (S ∪ T) = mass w S + mass w T := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ S
  · have hz : x ∉ T := fun ht => Set.disjoint_left.mp h hx ht
    simp [hx,hz]
  · simp [hx]

namespace Form
variable {A : Type*} [AddCommGroup A] {m : ℕ} (F : Form A m)

theorem side_gate (E : Finset (Label A m)) {s : Label A m} (hs : s∈E) {o : A}
    (ho : o∈F.zeroSet E) (d : A) {y : A}
    (hy : y ∈ Circles.fineSide (F.zeroGroup E) s.dir o d) :
    F.gate s y = F.B d s.dir := by
  obtain ⟨h,k,rfl⟩ := hy
  have base := ho s hs
  change s.bias+F.B o s.dir=0 at base
  have ort : F.B (h:A) s.dir=0 := h.2 s hs
  simp [gate,map_zsmul,AddMonoidHom.zsmul_apply,F.alternating,ort,← add_assoc,base]

theorem cloud_sides (E : Finset (Label A m)) {o : A} (ho : o∈F.zeroSet E) (s : A)
    (q : Label A m) : cloud s (F.zeroSet E) q =
      Circles.fineSide (F.zeroGroup E) s o q.dir ∪ Circles.fineSide (F.zeroGroup E) s o (-q.dir) := by
  ext y
  constructor
  · rintro ⟨x,hx,k,h|h⟩
    · refine Or.inl ⟨⟨x-o,(F.zero_iff_sub E ho x).mp hx⟩,k,?_⟩
      simpa [add_comm,add_left_comm,add_assoc] using h
    · refine Or.inr ⟨⟨x-o,(F.zero_iff_sub E ho x).mp hx⟩,k,?_⟩
      simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using h
  · rintro (⟨h,k,hk⟩|⟨h,k,hk⟩)
    · exact ⟨o+(h:A),(F.shift_zero_iff _ ho _).mpr h.2,k,Or.inl hk⟩
    · exact ⟨o+(h:A),(F.shift_zero_iff _ ho _).mpr h.2,k,Or.inr (by simpa [sub_eq_add_neg] using hk)⟩

theorem cloud_mass_eq [Fintype A] (odd : Odd m) (E : Finset (Label A m))
    {s : Label A m} (hs : s∈E) (o : A) (ho : o∈F.zeroSet E) (q : Label A m)
    (cross : F.B q.dir s.dir ≠ 0) (C : Finset (Label A m)) (w : A → ℤ)
    [Fintype (Circles.W (F.zeroGroup E) s.dir)] :
    mass w (F.zeroSet E ∩ {x | F.Live C x}) + mass w (cloud s.dir (F.zeroSet E) q) =
    ∑ i : Circles.W (F.zeroGroup E) s.dir,
      let x := o + (Circles.rep (F.zeroGroup E) s.dir i:A)
      mass w (orbitAt (Circles.gen (F.zeroGroup E) s.dir:A) x ∩ {z | F.Live C z}) +
        mass w (orbitAt s.dir (x+q.dir)) + mass w (orbitAt s.dir (x-q.dir)) := by
  let H := F.zeroGroup E
  have dis : Disjoint (Circles.fineSide H s.dir o q.dir) (Circles.fineSide H s.dir o (-q.dir)) := by
    apply Set.disjoint_left.mpr
    intro y hp hn
    have a := F.side_gate E hs ho _ hp
    have b := F.side_gate E hs ho _ hn
    simp only [map_neg,AddMonoidHom.neg_apply] at b
    exact ZMod.ne_neg_self odd cross (a.symm.trans b)
  rw [F.cloud_sides E ho, mass_union_disjoint _ _ _ dis,
    Circles.mass_centers H s.dir o _ _ (F.zero_iff_sub _ ho) w,
    Circles.mass_sides H s.dir o q.dir w,Circles.mass_sides H s.dir o (-q.dir) w]
  simp only [sub_eq_add_neg,Finset.sum_add_distrib]
  abel

end Form
end ProbeCover

end

section

open Classical
open scoped BigOperators
namespace ProbeCover

theorem classEngine_of_odd {m : ℕ} (hm : 0 < m) (odd : Odd m) : ClassEngine m := by
  intro A _ _ ann F Q ih s hs w hw seen rem hss hrem crosses o ho q hq
  let H := F.zeroGroup seen
  let G := F.classAt seen rem s.dir q
  let C := F.orientedClass seen rem s.dir q
  let ell := Circles.fineIndex H s.dir
  letI : Fintype (Circles.W H s.dir) := Fintype.ofFinite _
  have hqg : q ∈ G := F.class_member seen rem s.dir hq
  have hqc : q ∈ C := F.oriented_q seen rem s.dir hq
  have sub : G ⊆ rem := Finset.filter_subset _ _
  refine ⟨⟨G,⟨q,hqg⟩,sub,q,hqg,fun r hr => F.class_apart seen rem s.dir ho q hr,?_⟩⟩
  have cards : (C.erase q).card < Q.card := by
    exact (Finset.card_erase_lt_of_mem hqc).trans_le
      (Finset.card_image_le.trans (Finset.card_le_card (sub.trans hrem)))
  have pos : 0 < ell := Circles.index_pos H s.dir
  have oell : Odd ell := Circles.index_odd odd ann H s.dir
  have oellZ : Odd (ell:ℤ) := by exact_mod_cast oell
  have little (r : C.erase q) : ∃ d : H, ∃ u : ℤ, Even u ∧
      -(ell : ℤ)<u ∧ u<ell ∧ r.val.dir=q.dir+(d:A)+u • s.dir := by
    apply Form.normalized_difference H s.dir r.val.dir q.dir ell pos oellZ (Form.coarse_period_mem H s.dir)
    exact F.oriented_gap seen rem s.dir q (Finset.mem_of_mem_erase r.2)
  choose d u hu lo hi eq using little
  have edge : ∀ x y, F.Move (insert s C) x y → w x+w y≤0 := by
    rintro x y ⟨r,hr,ha,hxy⟩
    rcases Finset.mem_insert.mp hr with rfl|h
    · exact hw x y ⟨r,hs,ha,hxy⟩
    · exact F.oriented_edge seen rem Q hrem s.dir q w hw r h x y ha hxy
  have pair := F.classLocal H o s q C hqc ann Q.card cards ih w edge d u eq hu
    (fun r => ⟨lo r,hi r⟩) (fun z => z.2 s hss) (ho s hss) (crosses q hq)
    hm odd (by exact_mod_cast pos) (Int.odd_iff.mp oellZ) (Circles.index_size H s.dir)
  have dom : {x | F.Live G x} = {x | F.Live C x} := by
    ext x
    exact (F.oriented_live seen rem s.dir q x).symm
  rw [dom,F.cloud_mass_eq odd seen hss o ho q (crosses _ hq) C w]
  simpa only [Form.physBlock, Circles.gen,natCast_zsmul] using pair

end ProbeCover

end

section

open OMA.S_mo_482432
open scoped BigOperators

namespace OfficialTarget

private theorem pairing_skew {m n : ℕ} (p q : Vec m n) : pairing p q = -pairing q p := by
  unfold pairing
  rw [Finset.sum_comm (f:=fun i j => q i * _ * p j)]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h,not_lt_of_gt h,mul_comm]
  · simp
  · simp [h,not_lt_of_gt h,mul_comm]

/-- The repository's signed coordinate pairing, as an additive alternating form. -/
def form {m n : ℕ} (odd : Odd m) : ProbeCover.Form (Vec m n) m where
  B := {
    toFun := fun p => {
      toFun := pairing p
      map_zero' := by simp [pairing]
      map_add' := by intro q r; simp only [pairing,Pi.add_apply,mul_add,Finset.sum_add_distrib] }
    map_zero' := by
      apply AddMonoidHom.ext
      intro q
      change pairing 0 q = 0
      simp [pairing]
    map_add' := by
      intro p q
      apply AddMonoidHom.ext
      intro r
      change pairing (p+q) r = pairing p r + pairing q r
      simp only [pairing,Pi.add_apply,add_mul,Finset.sum_add_distrib] }
  alternating p := (ZMod.add_self_eq_zero_iff_eq_zero odd).mp
    (eq_neg_iff_add_eq_zero.mp (pairing_skew p p))

def label {m n : ℕ} (q : Vec m n) : ProbeCover.Label (Vec m n) m := ⟨q,0⟩

noncomputable def labels {m n : ℕ} (Q : Finset (Vec m n)) : Finset (ProbeCover.Label (Vec m n) m) :=
  Q.map ⟨label,fun _ _ e => congrArg ProbeCover.Label.dir e⟩

@[simp] theorem gate_label {m n : ℕ} (odd : Odd m) (p q : Vec m n) :
    (form odd).gate (label q) p = pairing p q := zero_add _

theorem odd_card {m n : ℕ} [NeZero m] (odd : Odd m) : Odd (Fintype.card (Vec m n)) := by
  simpa [Vec,Fintype.card_fun] using odd.pow (n:=n)

/-- Convert a proved score for the actual finite set of zero-bias directions
straight into the exact set-cardinality conclusion in the repository statement. -/
theorem bound_of_score {m n : ℕ} [NeZero m] (odd : Odd m) (P Q : Finset (Vec m n))
    (hscore : (form odd).Score (labels Q))
    (live : ∀ p ∈ P, ∃ q ∈ Q, pairing p q ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  obtain ⟨π,hπ⟩ := ProbeCover.Form.cover_of_score (form odd) hscore
  let V := (values P Q).toFinset
  have hv : (V : Set (Vec m n)) = values P Q := Set.coe_toFinset _
  rw [← hv,Set.ncard_coe_finset]
  apply Finset.card_le_card_of_injOn π _ π.injective.injOn
  intro p hp
  apply Set.mem_toFinset.mpr
  obtain ⟨q,hq,hn⟩ := live p hp
  have hl : (form odd).Live (labels Q) p :=
    ⟨label q,Finset.mem_map.mpr ⟨q,hq,rfl⟩,by simpa using hn⟩
  rcases hπ p with move | idle
  · obtain ⟨tag,htag,hact,hstep⟩ := move
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp htag
    change (form odd).gate (label z) p ≠ 0 at hact
    exact ⟨p,hp,z,hz,by simpa using hact,hstep⟩
  · exact (idle.1 hl).elim

/-- Only the score for the actual coordinate form and actual zero-bias labels is
required. The resulting theorem has exactly the type of the official target. -/
theorem target_of_scores
    (h : ∀ (m n : ℕ) [NeZero m] (_hm : 2 < m) (odd : Odd m) (Q : Finset (Vec m n)),
      (form odd).Score (labels Q)) : type_of% @OMA.S_mo_482432.main := by
  intro m n hm odd P Q live
  let _ : NeZero m := ⟨by omega⟩
  exact bound_of_score odd P Q (h m n hm odd Q) live

end OfficialTarget

end

theorem OMA.solution : type_of% @OMA.S_mo_482432.main := by
  apply OfficialTarget.target_of_scores
  intro m n _ hm odd Q
  apply ProbeCover.all_scores_of_engine m (ProbeCover.classEngine_of_odd (by omega) odd)
  intro x
  exact ZModModule.char_nsmul_eq_zero m x
