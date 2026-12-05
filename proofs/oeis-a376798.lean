import OMAStatements.S_oeis_a376798
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Lattice.Nat

/-! # Rigid symmetries of polycubes

Cell centres are points of the integer lattice. A cubic-lattice
isometry consists of a permutation and three independent sign choices
on the coordinates, followed by translation. This includes reflections.
For a nonempty finite shape the translation of a symmetry is determined
by its signed permutation, since the symmetry fixes the barycentre.
-/

namespace Conjectures.Polycube
open Finset
abbrev Axis := Fin 3
abbrev V := Axis → ℤ
abbrev Orient := Equiv.Perm Axis × (Axis → Bool)

theorem orientation_count : Fintype.card Orient=48 := by
  simp [Fintype.card_perm];decide

def turn (g : Orient) (p : V) : V := fun i => if g.2 i then -p (g.1 i) else p (g.1 i)
def ident : Orient := (Equiv.refl _,fun _ => false)
def compose (g h : Orient) : Orient :=
  (g.1.trans h.1,fun i => g.2 i ^^ h.2 (g.1 i))
def inverse (g : Orient) : Orient := (g.1.symm,fun i => g.2 (g.1.symm i))

theorem turn_id (p : V) : turn ident p=p := rfl
theorem turn_comp (g h : Orient) (p : V) : turn (compose g h) p=turn g (turn h p) := by
  funext i
  simp only [turn,compose,Equiv.trans_apply]
  have signs (a b : Bool) (z : ℤ) : (if a ^^ b then -z else z) =
      (if a then -(if b then -z else z) else if b then -z else z) := by
    cases a <;> cases b <;> simp
  exact signs _ _ _

theorem turn_left (g : Orient) (p : V) : turn (inverse g) (turn g p)=p := by
  funext i;simp only [turn,inverse,Equiv.apply_symm_apply]
  cases g.2 (g.1.symm i) <;> simp

theorem turn_inj (g : Orient) : Function.Injective (turn g) :=
  Function.LeftInverse.injective (turn_left g)

def linear (g : Orient) : V →+ V where
  toFun := turn g
  map_zero' := by funext i;simp [turn]
  map_add' p q := by funext i;cases h : g.2 i <;> simp [turn,h,Pi.add_apply,add_comm]

structure Rigid where
  orient : Orient
  shift : V

def Rigid.act (f : Rigid) (p : V) := linear f.orient p + f.shift
theorem Rigid.inj (f : Rigid) : Function.Injective f.act := fun _ _ eq =>
  turn_inj f.orient (add_right_cancel eq)

def Rigid.comp (f g : Rigid) : Rigid :=
  ⟨compose f.orient g.orient,linear f.orient g.shift+f.shift⟩
theorem Rigid.comp_act (f g : Rigid) (p : V) : (f.comp g).act p=f.act (g.act p) := by
  simp only [Rigid.comp,Rigid.act,map_add,← add_assoc]
  rw [show linear (compose f.orient g.orient) p=linear f.orient (linear g.orient p) from turn_comp ..]

def Sym (S : Finset V) (f : Rigid) := S.image f.act=S

theorem sym_iff {S : Finset V} {f : Rigid} : Sym S f ↔ ∀ p∈S,f.act p∈S := by
  constructor
  · intro h p hp;rw [←h];exact mem_image_of_mem _ hp
  · intro h;apply eq_of_subset_of_card_le (image_subset_iff.mpr h)
    rw [card_image_of_injective _ f.inj]

theorem sym_comp {S : Finset V} {f g : Rigid} (hf : Sym S f) (hg : Sym S g) : Sym S (f.comp g) := by
  apply sym_iff.mpr
  intro p hp
  rw [Rigid.comp_act];exact sym_iff.mp hf _ (sym_iff.mp hg p hp)

def center (S : Finset V) (p : V) := S.card • p - ∑ q∈S,q

theorem center_inj {S : Finset V} (hs : S.Nonempty) : Function.Injective (center S) := by
  intro p q h
  have e := sub_left_inj.mp h
  funext i
  have eq := congrFun e i
  have hn : (0:ℤ)<S.card := by exact_mod_cast card_pos.mpr hs
  change (S.card:ℤ)*p i=(S.card:ℤ)*q i at eq
  exact mul_left_cancel₀ hn.ne' eq

theorem center_act {S : Finset V} {f : Rigid} (h : Sym S f) (p : V) :
    center S (f.act p)=linear f.orient (center S p) := by
  have s : (∑ q∈S,f.act q)=∑ q∈S,q := by
    conv_rhs => rw [← h]
    exact (sum_image (f:=fun q : V => q) (s:=S) (g:=f.act) (fun _ _ _ _ eq => f.inj eq)).symm
  have e : (∑ q∈S,q)=linear f.orient (∑ q∈S,q)+S.card • f.shift := by
    calc
      _ = ∑ q∈S,f.act q := s.symm
      _ = _ := by simp only [Rigid.act,sum_add_distrib,sum_const,map_sum]
  rw [center,center,Rigid.act,nsmul_add,map_sub,map_nsmul]
  nth_rw 1 [e]
  abel

theorem same_shift {S : Finset V} (hs : S.Nonempty) {f g : Rigid} (hf : Sym S f)
    (hg : Sym S g) (e : f.orient=g.orient) : f=g := by
  have eq : f.act 0=g.act 0 := center_inj hs (by rw [center_act hf,center_act hg,e])
  cases f with | mk a u =>
  cases g with | mk b v =>
  simp only [Rigid.act,map_zero,zero_add] at eq
  cases e;cases eq;rfl

end Conjectures.Polycube

/-! # Cell orbits and their 48 possible orientations

For each allowed signed permutation pick its unique symmetry
translation. The orbit of a point is the set of its images under
those maps. An orbit of size 48 uses every signed permutation once.
-/

namespace Conjectures.Polycube
open Finset
noncomputable section
open Classical

def allowed (S : Finset V) (g : Orient) := ∃ w : V,Sym S ⟨g,w⟩
noncomputable def rotations (S : Finset V) := univ.filter (allowed S)
noncomputable def lift (S : Finset V) (g : Orient) : Rigid :=
  ⟨g,if h : allowed S g then h.choose else 0⟩
def orbit (S : Finset V) (x : V) := (rotations S).image fun g => (lift S g).act x
def equivalent (S : Finset V) (x y : V) := ∃ f : Rigid,Sym S f ∧ f.act x=y

theorem mem_rot {S : Finset V} {g : Orient} : g∈rotations S ↔ allowed S g := by simp [rotations]

theorem lifted {S : Finset V} {g : Orient} (h : g∈rotations S) : Sym S (lift S g) := by
  have a:=mem_rot.mp h
  simpa only [lift,dif_pos a] using a.choose_spec

theorem lifted_eq {S : Finset V} (hs : S.Nonempty) {f : Rigid} (hf : Sym S f) :
    lift S f.orient=f := by
  apply same_shift (f:=lift S f.orient) (g:=f) hs _ hf rfl
  apply lifted
  exact mem_rot.mpr ⟨f.shift,hf⟩

theorem mem_orbit {S : Finset V} (hs : S.Nonempty) {x y : V} :
    y∈orbit S x ↔ equivalent S x y := by
  constructor
  · intro h;obtain ⟨g,hg,e⟩:=mem_image.mp h
    exact ⟨_,lifted hg,e⟩
  · rintro ⟨f,hf,e⟩
    exact mem_image.mpr ⟨f.orient,mem_rot.mpr ⟨f.shift,hf⟩,by rw [lifted_eq hs hf,e]⟩

theorem self_equiv (S : Finset V) (x : V) : equivalent S x x := by
  let f : Rigid:=⟨ident,0⟩
  have h (v : V) : f.act v=v := by simp [f,Rigid.act,linear,turn_id]
  exact ⟨f,sym_iff.mpr (fun p hp => by rw [h];exact hp),h x⟩

theorem equiv_trans {S : Finset V} {x y z : V} (a : equivalent S x y)
    (b : equivalent S y z) : equivalent S x z := by
  obtain ⟨f,hf,h⟩:=a;obtain ⟨g,hg,k⟩:=b
  exact ⟨g.comp f,sym_comp hg hf,by rw [Rigid.comp_act,h,k]⟩

theorem orbit_bound (S : Finset V) (p : V) : (orbit S p).card≤48 := by
  calc
    _ ≤ (rotations S).card := card_image_le
    _ ≤ Fintype.card Orient := card_le_univ _
    _ = 48 := orientation_count

theorem full_orbit {S : Finset V} {x : V} (h : (orbit S x).card=48) :
    rotations S=univ ∧ Function.Injective (fun g => (lift S g).act x) := by
  have eq : (rotations S).card=48 := by
    have a : (orbit S x).card≤(rotations S).card := card_image_le
    have b:=card_le_univ (rotations S)
    rw [orientation_count] at b;omega
  have r : rotations S=univ := eq_univ_of_card _ (eq.trans orientation_count.symm)
  refine ⟨r,?_⟩
  have inj := (card_image_iff (s:=rotations S) (f:=fun g => (lift S g).act x)).mp (h.trans eq.symm)
  intro i j hi;exact inj (by simp [r]) (by simp [r]) hi

theorem full_card {S : Finset V} (all : rotations S=univ) {x : V}
    (inj : Function.Injective (fun g => (lift S g).act x)) : (orbit S x).card=48 := by
  rw [orbit,card_image_of_injective _ inj,all,card_univ,orientation_count]

theorem orbit_sym {S : Finset V} (hs : S.Nonempty) {f : Rigid} (hf : Sym S f) (y : V) :
    Sym (orbit S y) f := by
  apply sym_iff.mpr
  intro p hp
  obtain ⟨g,hg,e⟩:=(mem_orbit hs).mp hp
  exact (mem_orbit hs).mpr ⟨f.comp g,sym_comp hf hg,by rw [Rigid.comp_act,e]⟩

theorem sym_union {S T : Finset V} {f : Rigid} (s : Sym S f) (t : Sym T f) : Sym (S∪T) f := by
  apply sym_iff.mpr
  intro p hp
  rcases mem_union.mp hp with hp|hp
  · exact mem_union_left _ (sym_iff.mp s _ hp)
  · exact mem_union_right _ (sym_iff.mp t _ hp)

theorem orbit_disjoint {S : Finset V} (hs : S.Nonempty) {y : V} (hy : y∉S) :
    Disjoint S (orbit S y) := by
  apply disjoint_left.mpr
  intro p hp ho
  obtain ⟨f,hf,e⟩:=(mem_orbit hs).mp ho
  have mem : p∈S.image f.act := by rw [show S.image f.act=S from hf];exact hp
  obtain ⟨x,hx,k⟩:=mem_image.mp mem
  exact hy (by rw [f.inj (e.trans k.symm)];exact hx)

end
end Conjectures.Polycube

/-! # Face connectivity and orbit representatives

A polycube is a finite set of integer cell centres connected by unit
axis steps. A representative set meets every symmetry orbit. Attaching
an entire orbit along one face at each new cell preserves connectivity
and costs at most one additional representative.
-/

namespace Conjectures.Polycube
open Finset
noncomputable section

def unit (i : Axis) (neg : Bool) : V := fun j => if j=i then (if neg then -1 else 1) else 0
def Adj (x y : V) := ∃ i b,y=x+unit i b
def Walk (S : Finset V) := Relation.ReflTransGen (fun x y : V => y∈S ∧ Adj x y)
def Connected (S : Finset V) := ∃ x∈S, ∀ y∈S,Walk S x y
def Covers (S R : Finset V) := R⊆S ∧ ∀ y∈S,∃ x∈R,equivalent S x y

theorem connected_ne {S : Finset V} (hc : Connected S) : S.Nonempty := by
  obtain ⟨x,h,_⟩:=hc;exact ⟨x,h⟩

theorem turn_unit (g : Orient) (i : Axis) (b : Bool) :
    turn g (unit i b)=unit (g.1.symm i) (g.2 (g.1.symm i) ^^ b) := by
  funext j
  by_cases h : j=g.1.symm i
  · subst j
    simp only [turn,unit,Equiv.apply_symm_apply,if_pos rfl]
    cases b <;> by_cases a : g.2 (g.1.symm i)=true <;> simp_all
  · have e : g.1 j≠i := fun e => h (g.1.injective (e.trans (g.1.apply_symm_apply i).symm))
    simp [turn,unit,h,e]

theorem adj_act (f : Rigid) {x y : V} (h : Adj x y) : Adj (f.act x) (f.act y) := by
  obtain ⟨i,b,rfl⟩:=h
  refine ⟨f.orient.1.symm i,f.orient.2 (f.orient.1.symm i) ^^ b,?_⟩
  simp only [Rigid.act,map_add]
  rw [show linear f.orient (unit i b)=_ from turn_unit f.orient i b];abel

theorem walk_mono {S T : Finset V} (h : S⊆T) {x y : V} (p : Walk S x y) : Walk T x y :=
  Relation.ReflTransGen.mono (fun a b (e : b∈S ∧ Adj a b) => (⟨h e.1,e.2⟩ : b∈T ∧ Adj a b)) _ _ p

theorem connected_attach {S T : Finset V} (hc : Connected S)
    (h : ∀ y∈T,∃ x∈S,Adj x y) : Connected (S∪T) := by
  obtain ⟨r,hr,paths⟩:=hc
  refine ⟨r,mem_union_left _ hr,?_⟩
  intro y hy
  rcases mem_union.mp hy with old|new
  · exact walk_mono subset_union_left (paths y old)
  · obtain ⟨x,hx,adj⟩:=h y new
    exact (walk_mono subset_union_left (paths x hx)).tail ⟨hy,adj⟩

theorem connected_orbit {S : Finset V} (hc : Connected S) {z y : V} (hz : z∈S)
    (h : Adj z y) : Connected (S∪orbit S y) := by
  apply connected_attach hc
  intro p hp
  obtain ⟨f,hf,e⟩:=(mem_orbit (connected_ne hc)).mp hp
  exact ⟨f.act z,sym_iff.mp hf z hz,e ▸ adj_act f h⟩

theorem preserve_equiv {S : Finset V} (hs : S.Nonempty) (z : V) {x y : V}
    (e : equivalent S x y) : equivalent (S∪orbit S z) x y := by
  obtain ⟨f,hf,h⟩:=e;exact ⟨f,sym_union hf (orbit_sym hs hf _),h⟩

theorem orbit_mono_attach {S : Finset V} (hs : S.Nonempty) (z x : V) :
    orbit S x⊆orbit (S∪orbit S z) x := by
  intro y hy
  exact (mem_orbit (hs.mono subset_union_left)).mpr (preserve_equiv hs z ((mem_orbit hs).mp hy))

theorem cover_attach {S R : Finset V} (hs : S.Nonempty) (hc : Covers S R) (z : V) :
    Covers (S∪orbit S z) (insert z R) := by
  have hz : z∈orbit S z := (mem_orbit hs).mpr (self_equiv S z)
  constructor
  · intro x hx
    rcases mem_insert.mp hx with rfl|hr
    · exact mem_union_right _ hz
    · exact mem_union_left _ (hc.1 hr)
  · intro y hy
    rcases mem_union.mp hy with old|new
    · obtain ⟨r,hr,h⟩:=hc.2 y old
      exact ⟨r,mem_insert_of_mem hr,preserve_equiv hs z h⟩
    · exact ⟨z,mem_insert_self ..,preserve_equiv hs z ((mem_orbit hs).mp new)⟩

theorem cover_bound {S R : Finset V} (hs : S.Nonempty) (hc : Covers S R)
    {b : ℕ} (bound : ∀ r∈R,(orbit S r).card≤b) : S.card≤R.card*b := by
  have sub : S⊆R.biUnion (orbit S) := by
    intro y hy;obtain ⟨r,hr,e⟩:=hc.2 y hy
    exact mem_biUnion.mpr ⟨r,hr,(mem_orbit hs).mpr e⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _r∈R,b := sum_le_sum bound
    _ = _ := by simp

end
end Conjectures.Polycube

/-! # Extending a free orbit by 48 cells

Move a cell along a coordinate of maximal absolute displacement from
the barycentre, in the outward direction. Clipping all three centred
coordinates to the old maximum recovers the original point. Clipping
commutes with signed permutations, so distinct symmetry images stay
distinct all along this ray. Its first unoccupied point therefore
contributes 48 new cells, each attached by a face.
-/

namespace Conjectures.Polycube
open Finset
noncomputable section

def clip1 (M z : ℤ) := max (-M) (min M z)
def clip (M : ℤ) (v : V) : V := fun i => clip1 M (v i)
theorem clip_neg {M : ℤ} (h : 0≤M) (z : ℤ) : clip1 M (-z)= -clip1 M z := by unfold clip1;omega
theorem clip_turn {M : ℤ} (h : 0≤M) (g : Orient) (v : V) :
    clip M (linear g v)=linear g (clip M v) := by
  funext i;change clip1 M (if g.2 i then -v (g.1 i) else v (g.1 i))=_
  change _=(if g.2 i then -clip1 M (v (g.1 i)) else clip1 M (v (g.1 i)))
  split_ifs <;> simp [clip_neg h]

def ray (x : V) (i : Axis) (b : Bool) (t : ℕ) := x+t • unit i b
theorem ray_succ (x : V) (i : Axis) (b : Bool) (t : ℕ) :
    ray x i b (t+1)=ray x i b t+unit i b := by unfold ray;rw [succ_nsmul];abel

theorem clipped (S : Finset V) (x : V) {i : Axis}
    (largest : ∀ j,|(center S x) j|≤|(center S x) i|) (t : ℕ) :
    clip (|(center S x) i|) (center S (ray x i (decide (center S x i<0)) t))=center S x := by
  funext j
  have c : center S (ray x i (decide (center S x i<0)) t) j=
      center S x j+(S.card:ℤ)*(t:ℤ)*unit i (decide (center S x i<0)) j := by
    change (S.card:ℤ)*(x j+(t:ℤ)*_)-_=((S.card:ℤ)*x j-_)+_;ring
  change clip1 _ _=_
  rw [c];have h:=largest j
  have non : 0≤(S.card:ℤ)*(t:ℤ) := by positivity
  by_cases e : j=i
  · subst j
    by_cases neg : center S x i<0
    · simp [unit,neg,abs_of_neg neg,clip1];omega
    · simp [unit,neg,abs_of_nonneg (by omega : 0≤center S x i),clip1];omega
  · simp [unit,e,clip1];rw [abs_le] at h;omega

theorem exit_ray (S : Finset V) {x : V} (hx : x∈S) (i : Axis) (b : Bool) :
    ∃ t,ray x i b (t+1)∉S ∧ ray x i b t∈S := by
  let M:=S.sup fun z => (z i).natAbs
  have ex : ∃ t,ray x i b t∉S := by
    refine ⟨M+(x i).natAbs+1,?_⟩
    intro h
    have le:=le_sup (f:=fun z : V => (z i).natAbs) h
    change (ray x i b (M+(x i).natAbs+1) i).natAbs≤M at le
    change (x i+((M+(x i).natAbs+1:ℕ):ℤ)*(if i=i then (if b then -1 else 1) else 0)).natAbs≤M at le
    have pos:=le_abs_self (x i)
    have neg:=neg_le_abs (x i)
    cases b <;> simp only [if_pos rfl,Bool.false_eq_true,if_false,if_true,mul_neg,mul_one] at le <;> omega
  let t:=Nat.find ex
  have h:=Nat.find_spec ex
  have nz : t≠0 := by intro e;change ray x i b t∉S at h;apply h;simpa [e,ray] using hx
  have e : t-1+1=t := by omega
  exact ⟨t-1,by rw [e];exact h,not_not.mp (Nat.find_min ex (by change t-1<t;omega))⟩

theorem fresh_orbit {S : Finset V} {x : V} (hx : x∈S) (full : (orbit S x).card=48) :
    ∃ y,y∉S ∧ (orbit S y).card=48 ∧ ∃ z∈S,Adj z y := by
  obtain ⟨i,_,hm⟩:=univ.exists_max_image (fun i : Axis => |center S x i|) univ_nonempty
  have largest j := hm j (mem_univ j)
  let b:=decide (center S x i<0)
  obtain ⟨t,hy,hz⟩:=exit_ray S hx i b
  let y:=ray x i b (t+1)
  have hs : S.Nonempty:=⟨x,hx⟩
  obtain ⟨all,inj⟩:=full_orbit full
  have sy (g : Orient) : Sym S (lift S g) := lifted (by rw [all];exact mem_univ _)
  refine ⟨y,hy,full_card all ?_,ray x i b t,hz,i,b,ray_succ ..⟩
  intro g h e
  have eq:=congrArg (center S) e
  rw [center_act (sy g),center_act (sy h)] at eq
  have recovered:=congrArg (clip |center S x i|) eq
  have c : clip |center S x i| (center S y)=center S x := clipped S x largest (t+1)
  rw [clip_turn (abs_nonneg _),clip_turn (abs_nonneg _),c,← center_act (sy g),← center_act (sy h)] at recovered
  exact inj (center_inj hs recovered)

theorem enlarge {S R : Finset V} (hc : Connected S) (hr : Covers S R) {x : V}
    (hx : x∈S) (full : (orbit S x).card=48) :
    ∃ T U : Finset V,Connected T ∧ Covers T U ∧ T.card=S.card+48 ∧ U.card≤R.card+1 ∧
      ∃ y∈T,(orbit T y).card=48 := by
  obtain ⟨y,hy,hw,z,hz,face⟩:=fresh_orbit hx full
  have hs:=connected_ne hc
  have mem : y∈orbit S y := (mem_orbit hs).mpr (self_equiv S y)
  refine ⟨S∪orbit S y,insert y R,connected_orbit hc hz face,cover_attach hs hr y,?_,
    card_insert_le ..,y,mem_union_right _ mem,?_⟩
  · rw [card_union_of_disjoint (orbit_disjoint hs hy),hw]
  · exact le_antisymm (orbit_bound ..) (hw ▸ card_le_card (orbit_mono_attach hs y y))

end
end Conjectures.Polycube

/-! # Explicit integer-centred symmetric building blocks -/

namespace Conjectures.Polycube
open Finset

def point (a b c : ℤ) : V := ![a,b,c]
def block (x : V) : Finset V := univ.image fun g : Orient => turn g x
def Invariant (S : Finset V) := ∀ g : Orient,Sym S ⟨g,0⟩

theorem lin_act (g : Orient) (p : V) : (Rigid.mk g 0).act p=turn g p := by
  simp only [Rigid.act,add_zero];rfl

theorem block_invariant (x : V) : Invariant (block x) := by
  intro g;apply sym_iff.mpr
  intro q hq
  obtain ⟨h,_,rfl⟩:=mem_image.mp hq
  exact mem_image.mpr ⟨compose g h,mem_univ _,by rw [lin_act,turn_comp]⟩

theorem block_self (x : V) : x∈block x :=
  mem_image.mpr ⟨ident,mem_univ _,turn_id x⟩
theorem inv_union {S T : Finset V} (h : Invariant S) (k : Invariant T) : Invariant (S∪T) :=
  fun g => sym_union (h g) (k g)

theorem add_block {S : Finset V} (hc : Connected S) (hi : Invariant S)
    {x y : V} (hx : x∈S) (h : Adj x y) : Connected (S∪block y) := by
  apply connected_attach hc
  intro v hv
  obtain ⟨g,_,rfl⟩:=mem_image.mp hv
  refine ⟨(Rigid.mk g 0).act x,sym_iff.mp (hi g) x hx,?_⟩
  rw [← lin_act];exact adj_act _ h

theorem block_subset {S : Finset V} (hs : S.Nonempty) (hi : Invariant S) (x : V) :
    block x⊆orbit S x := by
  intro p hp
  obtain ⟨g,_,e⟩:=mem_image.mp hp
  exact (mem_orbit hs).mpr ⟨⟨g,0⟩,hi g,(lin_act g x).trans e⟩

set_option maxRecDepth 8000 in
theorem generic_size : (block (point 3 2 1)).card=48 := by decide +kernel

end Conjectures.Polycube

/-! # Connected symmetric seeds in every residue class modulo 48

The central cross and its edge neighbours are connected. Attach the
signed coordinate orbits of six successive representative cells to
reach a generic cell (3,2,1). An optional centre adds one cell. One or
two optional diagonal orbits add eight cells each. Up to seven extra
axis layers add six cells apiece. Together these choices realize all
48 residues while retaining the generic orbit.
-/

namespace Conjectures.Polycube
open Finset

instance (x y : V) : Decidable (Adj x y) := by unfold Adj;infer_instance

def near (S : Finset V) (y : V) := decide (∃ x∈S,Adj x y)
theorem near_iff {S : Finset V} {y : V} : near S y=true ↔ ∃ x∈S,Adj x y := by simp [near]

def seedRoot := point 1 0 0
def cross := block seedRoot ∪ block (point 1 1 0)
def crossOrder : List V := [point 1 (-1) 0,point 1 0 (-1),point 1 0 1,point 1 1 0,point 0 (-1) 0,point 0 0 (-1),point 0 0 1,point 0 1 0,point (-1) (-1) 0,point 0 (-1) (-1),point 0 (-1) 1,point (-1) 0 (-1),point 0 1 (-1),point (-1) 0 1,point 0 1 1,point (-1) 1 0,point (-1) 0 0]

def insertCells (S : Finset V) : List V → Finset V
  | [] => S
  | y::ys => insertCells (insert y S) ys
def cellsOK (S : Finset V) : List V → Bool
  | [] => true
  | y::ys => near S y && cellsOK (insert y S) ys

theorem insertCells_conn (S : Finset V) (xs : List V) (h : Connected S)
    (ok : cellsOK S xs=true) : Connected (insertCells S xs) := by
  induction xs generalizing S with
  | nil => exact h
  | cons y ys ih =>
    have e:=Bool.and_eq_true_iff.mp ok
    apply ih _ _ e.2
    rw [← singleton_union,union_comm]
    apply connected_attach h
    intro z hz
    rw [mem_singleton.mp hz]
    exact near_iff.mp e.1

set_option maxRecDepth 8000 in
theorem cross_certified : cellsOK {seedRoot} crossOrder=true ∧ insertCells {seedRoot} crossOrder=cross := by decide +kernel

theorem cross_connected : Connected cross := by
  have h : Connected {seedRoot} := by
    refine ⟨seedRoot,mem_singleton_self _,?_⟩
    intro y hy;rw [mem_singleton.mp hy];exact Relation.ReflTransGen.refl
  rw [← cross_certified.2];exact insertCells_conn _ _ h cross_certified.1

end Conjectures.Polycube

/-! # Counting a disjoint union of signed-permutation orbits

The sum of the fourth powers of the coordinates is invariant under
every signed permutation. Distinct values distinguish all the orbit
types in the seed construction, so their cardinalities add.
-/

namespace Conjectures.Polycube
open Finset
abbrev Code := ℤ×ℤ×ℤ
abbrev Piece := Code×ℕ
def emit (p : Code) := point p.1 p.2.1 p.2.2
def tag (p : V) : ℤ := ∑ i,p i^4
def key (p : Piece) := p.1.1^4+p.1.2.1^4+p.1.2.2^4

theorem tag_emit (p : Piece) : tag (emit p.1)=key p := by
  simp [tag,emit,point,key,Fin.sum_univ_succ,add_assoc]

theorem tag_turn (g : Orient) (p : V) : tag (turn g p)=tag p := by
  unfold tag
  calc
    _ = ∑ i,p (g.1 i)^4 := sum_congr rfl fun i _ => by
      simp only [turn];split_ifs <;> ring
    _ = _ := Equiv.sum_comp g.1 (fun i => p i^4)

theorem tag_block {y : V} {p : Piece} (h : y∈block (emit p.1)) : tag y=key p := by
  obtain ⟨g,_,rfl⟩:=mem_image.mp h
  rw [tag_turn,tag_emit]

def assembly : List Piece → Finset V
  | [] => ∅
  | p::ps => block (emit p.1)∪assembly ps

theorem assembly_mem {ps : List Piece} {y : V} :
    y∈assembly ps ↔ ∃ p∈ps,y∈block (emit p.1) := by
  induction ps with
  | nil => simp [assembly]
  | cons p ps ih => simp [assembly,ih]

theorem assembly_size (ps : List Piece) (keys : (ps.map key).Nodup)
    (sizes : ∀ p∈ps,(block (emit p.1)).card=p.2) :
    (assembly ps).card=(ps.map Prod.snd).sum := by
  induction ps with
  | nil => simp [assembly]
  | cons p ps ih =>
    have no:=List.nodup_cons.mp keys
    have dis : Disjoint (block (emit p.1)) (assembly ps) := by
      apply disjoint_left.mpr
      intro y hp hps
      obtain ⟨q,hq,hy⟩:=assembly_mem.mp hps
      exact no.1 (List.mem_map.mpr ⟨q,hq,(tag_block hy).symm.trans (tag_block hp)⟩)
    rw [assembly,card_union_of_disjoint dis,sizes p (by simp),
      ih no.2 (fun q hq => sizes q (List.mem_cons_of_mem _ hq))]
    rfl

def grow (S : Finset V) : List Piece → Finset V
  | [] => S
  | p::ps => grow (S∪block (emit p.1)) ps

theorem grow_eq (S : Finset V) (ps : List Piece) : grow S ps=S∪assembly ps := by
  induction ps generalizing S with
  | nil => simp [grow,assembly]
  | cons p ps ih => rw [grow,ih,assembly,union_assoc]

def parentsOK (seen : List Code) : List Piece → Bool
  | [] => true
  | p::ps => (seen.any fun q => decide (Adj (emit q) (emit p.1))) &&
      parentsOK (p.1::seen) ps

theorem grow_connected (ps : List Piece) (S : Finset V) (seen : List Code)
    (base : ∀ q∈seen,emit q∈S) (c : Connected S) (inv : Invariant S)
    (ok : parentsOK seen ps=true) : Connected (grow S ps) ∧ Invariant (grow S ps) := by
  induction ps generalizing S seen with
  | nil => exact ⟨c,inv⟩
  | cons p ps ih =>
    have pair:=Bool.and_eq_true_iff.mp ok
    obtain ⟨q,hq,adj⟩:=List.any_eq_true.mp pair.1
    refine ih _ _ ?_ (add_block c inv (base q hq) (of_decide_eq_true adj))
      (inv_union inv (block_invariant _)) pair.2
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact mem_union_right _ (block_self _)
    · exact mem_union_left _ (base z hz)

end Conjectures.Polycube

/-! # A free-orbit seed for each residue modulo 48

Cells are specified by short lists of orbit representatives. The
certificate checks that each new representative touches an earlier
one, that the fourth-power invariants are distinct, and that the sum
of the independently verified orbit sizes has the requested residue.
Thus it only enumerates small lists of representatives.
-/

namespace Conjectures.Polycube
open Finset
def bases : List Piece := [((1,0,0),6),((1,1,0),12)]
def backbone : List Piece := [((2,0,0),6),((2,1,0),24),((2,1,1),24),((2,2,0),12),((2,2,1),24),((3,2,1),48)]
def stock : List Piece := [((1,0,0),6),((1,1,0),12),((2,0,0),6),((2,1,0),24),((2,1,1),24),((2,2,0),12),((2,2,1),24),((3,2,1),48),((0,0,0),1),((1,1,1),8),((2,2,2),8),((3,0,0),6),((4,0,0),6),((5,0,0),6),((6,0,0),6),((7,0,0),6),((8,0,0),6),((9,0,0),6)]
set_option maxRecDepth 8000 in
private theorem size0 : (block (emit (1,0,0))).card=6 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem size1 : (block (emit (1,1,0))).card=12 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem size2 : (block (emit (2,0,0))).card=6 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem size3 : (block (emit (2,1,0))).card=24 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem size4 : (block (emit (2,1,1))).card=24 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem size5 : (block (emit (2,2,0))).card=12 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem size6 : (block (emit (2,2,1))).card=24 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem size7 : (block (emit (3,2,1))).card=48 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem size8 : (block (emit (0,0,0))).card=1 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem size9 : (block (emit (1,1,1))).card=8 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem size10 : (block (emit (2,2,2))).card=8 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem size11 : (block (emit (3,0,0))).card=6 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem size12 : (block (emit (4,0,0))).card=6 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem size13 : (block (emit (5,0,0))).card=6 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem size14 : (block (emit (6,0,0))).card=6 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem size15 : (block (emit (7,0,0))).card=6 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem size16 : (block (emit (8,0,0))).card=6 := by decide +kernel
set_option maxRecDepth 8000 in
private theorem size17 : (block (emit (9,0,0))).card=6 := by decide +kernel

theorem stock_sizes {p : Piece} (h : p∈stock) : (block (emit p.1)).card=p.2 := by
  simp only [stock,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact size0
  · exact size1
  · exact size2
  · exact size3
  · exact size4
  · exact size5
  · exact size6
  · exact size7
  · exact size8
  · exact size9
  · exact size10
  · exact size11
  · exact size12
  · exact size13
  · exact size14
  · exact size15
  · exact size16
  · exact size17

def pieces (r : ℕ) : List Piece :=
  let o:=r%2
  let s:=r%6/2
  let k:=(r+240-(156+o+8*s))%48/6
  backbone ++ (if o=1 then [((0,0,0),1)] else []) ++
    (if 0<s then [((1,1,1),8)] else []) ++
    (if 1<s then [((2,2,2),8)] else []) ++
    (List.range k).map (fun i => ((((3+i:ℕ):ℤ),0,0),6))

def seed (r : ℕ) := grow cross (pieces r)

def good (r : ℕ) := parentsOK (bases.map Prod.fst) (pieces r)=true ∧
  (bases++pieces r).all (fun p => decide (p∈stock))=true ∧
  ((bases++pieces r).map key).Nodup ∧
  ((bases++pieces r).map Prod.snd).sum%48=r ∧
  (((3,2,1),48):Piece)∈pieces r

theorem base_assembly : assembly bases=cross := by
  simp [bases,assembly,cross,seedRoot,emit]

theorem assembly_append (ps qs : List Piece) : assembly (ps++qs)=assembly ps∪assembly qs := by
  induction ps with
  | nil => simp [assembly]
  | cons p ps ih => simp [assembly,ih,union_assoc]

theorem seed_of_good (r : ℕ) (ok : good r) :
    Connected (seed r) ∧ (seed r).card%48=r ∧ ∃ x∈seed r,(orbit (seed r) x).card=48 := by
  obtain ⟨ok,known,distinct,total,generic⟩:=ok
  have incl (p : Piece) (h : p∈bases++pieces r) : p∈stock :=
    of_decide_eq_true (List.all_eq_true.mp known p h)
  have base (q : Code) (h : q∈bases.map Prod.fst) : emit q∈cross := by
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp h
    rw [← base_assembly];exact assembly_mem.mpr ⟨p,hp,block_self _⟩
  obtain ⟨c,inv⟩:=grow_connected _ _ _ base cross_connected (inv_union (block_invariant _) (block_invariant _)) ok
  have eq : seed r=assembly (bases++pieces r) := by rw [seed,grow_eq,assembly_append,base_assembly]
  have card:=assembly_size _ distinct (fun p h => stock_sizes (incl p h))
  have mem : point 3 2 1∈seed r := by
    rw [eq];exact assembly_mem.mpr ⟨((3,2,1),48),List.mem_append_right _ generic,block_self _⟩
  refine ⟨c,by rw [eq,card];exact total,_,mem,le_antisymm (orbit_bound ..) ?_⟩
  exact generic_size ▸ card_le_card (block_subset (connected_ne c) inv (point 3 2 1))

end Conjectures.Polycube

/-! # The minimum number of symmetry orbits

A representative set has one representative for each class at its
minimum. The sequence minimizes this number over all connected
n-cell shapes. A seed with a free orbit gives an upper bound along
its residue class. Consequently every sufficiently large minimizer
must itself contain an orbit of size 48.
-/

namespace Conjectures.Polycube
open Finset
noncomputable section

def counts (n : ℕ) : Set ℕ := {k | ∃ S R : Finset V,Connected S ∧
  S.card=n ∧ Covers S R ∧ R.card=k}
def minimum (n : ℕ) := sInf (counts n)
def FreeSeed (m : ℕ) := ∃ S : Finset V,Connected S ∧ S.card=m ∧ ∃ x∈S,(orbit S x).card=48

theorem cover_self (S : Finset V) : Covers S S :=
  ⟨subset_rfl,fun x hx => ⟨x,hx,self_equiv S x⟩⟩

theorem seed_tower {m : ℕ} (s : FreeSeed m) (t : ℕ) :
    ∃ S R : Finset V,Connected S ∧ Covers S R ∧ S.card=m+48*t ∧ R.card≤m+t ∧
    ∃ x∈S,(orbit S x).card=48 := by
  induction t with
  | zero =>
    obtain ⟨S,c,h,x,hx,full⟩:=s
    exact ⟨S,S,c,cover_self S,by omega,by omega,x,hx,full⟩
  | succ t ih =>
    obtain ⟨S,R,c,h,ns,nr,x,hx,full⟩:=ih
    obtain ⟨T,U,ct,cu,nt,nu,y,hy,fy⟩:=enlarge c h hx full
    exact ⟨T,U,ct,cu,by omega,by omega,y,hy,fy⟩

theorem minimum_tower {m : ℕ} (s : FreeSeed m) (t : ℕ) :
    (counts (m+48*t)).Nonempty ∧ minimum (m+48*t)≤m+t := by
  obtain ⟨S,R,cs,cr,ns,nr,_⟩:=seed_tower s t
  have e : R.card∈counts (m+48*t) := ⟨S,R,cs,ns,cr,rfl⟩
  exact ⟨⟨_,e⟩,(Nat.sInf_le e).trans nr⟩

theorem minimum_lower {n : ℕ} (h : (counts n).Nonempty) : n≤48*minimum n := by
  obtain ⟨S,R,c,ns,r,nr⟩:=Nat.sInf_mem h
  change R.card=minimum n at nr
  have b:=cover_bound (connected_ne c) r (fun x _ => orbit_bound S x)
  rw [ns,nr] at b;omega

theorem minimum_extend {n : ℕ} (h : (counts n).Nonempty) (cheap : 47*minimum n<n) :
    minimum (n+48)≤minimum n+1 := by
  obtain ⟨S,R,c,ns,r,nr⟩:=Nat.sInf_mem h
  change R.card=minimum n at nr
  have large : ∃ x∈R,(orbit S x).card=48 := by
    by_contra! bad
    have b:=cover_bound (connected_ne c) r (b:=47) (fun x hx => by
      have :=bad x hx;have :=orbit_bound S x;omega)
    rw [ns,nr] at b;omega
  obtain ⟨x,hx,full⟩:=large
  obtain ⟨T,U,ct,cu,nt,nu,_⟩:=enlarge c r (r.1 hx) full
  exact (Nat.sInf_le (show U.card∈counts (n+48) from ⟨T,U,ct,by omega,cu,rfl⟩)).trans (nr ▸ nu)

theorem seed_eventual {m : ℕ} (s : FreeSeed m) : ∃ T,∀ t,T≤t →
    minimum (m+48*(t+1))=minimum (m+48*t)+1 := by
  let f:=fun t => minimum (m+48*t)-t
  let limit:=46*m+1
  have next (t : ℕ) (ht : limit≤t) : f (t+1)≤f t := by
    obtain ⟨h,b⟩:=minimum_tower s t
    have step:=minimum_extend h (by dsimp [limit] at ht;omega)
    dsimp [f]
    rw [show m+48*(t+1)=m+48*t+48 by omega]
    omega
  let values : Set ℕ := {v | ∃ t,limit≤t ∧ f t=v}
  have hv : values.Nonempty := ⟨f limit,limit,le_refl _,rfl⟩
  obtain ⟨T,hT,lowest⟩:=Nat.sInf_mem hv
  have stable (t : ℕ) (ht : T≤t) : f t=sInf values := by
    induction t,ht using Nat.le_induction with
    | base => exact lowest
    | succ t ht ih =>
      have hi:=next t (by omega)
      have lo:=Nat.sInf_le (show f (t+1)∈values from ⟨t+1,by omega,rfl⟩)
      omega
  refine ⟨T,fun t ht => ?_⟩
  have a:=(stable (t+1) (by omega)).trans (stable t ht).symm
  have b:=minimum_lower (minimum_tower s t).1
  have c:=minimum_lower (minimum_tower s (t+1)).1
  dsimp [f] at a
  omega

theorem all_residues (seeds : ∀ r : Fin 48,∃ m,m%48=r.val ∧ FreeSeed m) :
    ∃ N,∀ n,N≤n → minimum (n+48)=minimum n+1 := by
  have localBound (r : Fin 48) : ∃ B,∀ n,B≤n → n%48=r.val → minimum (n+48)=minimum n+1 := by
    obtain ⟨m,modulus,s⟩:=seeds r
    obtain ⟨T,h⟩:=seed_eventual s
    refine ⟨m+48*T,?_⟩
    intro n hn hr
    let t:=(n-m)/48
    have e : m+48*t=n := by dsimp [t];omega
    have g:=h t (by omega)
    rwa [show m+48*(t+1)=n+48 by omega,e] at g
  choose bound hb using localBound
  refine ⟨univ.sup bound,?_⟩
  intro n hn
  let r : Fin 48:=⟨n%48,Nat.mod_lt _ (by decide)⟩
  exact hb r n ((le_sup (f:=bound) (mem_univ r)).trans hn) rfl

end
end Conjectures.Polycube

/-! # The 48 small seed certificates

Each certificate computes a short list of orbit representatives.
The geometric and counting interpretation of every checked field is
proved in PolycubeSeeds.
-/

namespace Conjectures.Polycube
set_option maxRecDepth 8000 in
private theorem residue0 : good 0 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue1 : good 1 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue2 : good 2 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue3 : good 3 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue4 : good 4 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue5 : good 5 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue6 : good 6 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue7 : good 7 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue8 : good 8 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue9 : good 9 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue10 : good 10 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue11 : good 11 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue12 : good 12 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue13 : good 13 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue14 : good 14 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue15 : good 15 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue16 : good 16 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue17 : good 17 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue18 : good 18 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue19 : good 19 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue20 : good 20 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue21 : good 21 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue22 : good 22 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue23 : good 23 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue24 : good 24 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue25 : good 25 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue26 : good 26 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue27 : good 27 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue28 : good 28 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue29 : good 29 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue30 : good 30 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue31 : good 31 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue32 : good 32 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue33 : good 33 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue34 : good 34 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue35 : good 35 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue36 : good 36 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue37 : good 37 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue38 : good 38 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue39 : good 39 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue40 : good 40 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue41 : good 41 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue42 : good 42 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue43 : good 43 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue44 : good 44 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue45 : good 45 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue46 : good 46 := by unfold good; decide +kernel
set_option maxRecDepth 8000 in
private theorem residue47 : good 47 := by unfold good; decide +kernel

theorem certified_residue (r : ℕ) (hr : r<48) : good r := by
  interval_cases r
  · exact residue0
  · exact residue1
  · exact residue2
  · exact residue3
  · exact residue4
  · exact residue5
  · exact residue6
  · exact residue7
  · exact residue8
  · exact residue9
  · exact residue10
  · exact residue11
  · exact residue12
  · exact residue13
  · exact residue14
  · exact residue15
  · exact residue16
  · exact residue17
  · exact residue18
  · exact residue19
  · exact residue20
  · exact residue21
  · exact residue22
  · exact residue23
  · exact residue24
  · exact residue25
  · exact residue26
  · exact residue27
  · exact residue28
  · exact residue29
  · exact residue30
  · exact residue31
  · exact residue32
  · exact residue33
  · exact residue34
  · exact residue35
  · exact residue36
  · exact residue37
  · exact residue38
  · exact residue39
  · exact residue40
  · exact residue41
  · exact residue42
  · exact residue43
  · exact residue44
  · exact residue45
  · exact residue46
  · exact residue47

theorem seed_classes (r : Fin 48) : ∃ m,m%48=r.val ∧ FreeSeed m := by
  obtain ⟨c,e,x,hx,full⟩:=seed_of_good r (certified_residue r r.isLt)
  exact ⟨(seed r).card,e,seed r,c,rfl,x,hx,full⟩

end Conjectures.Polycube

/-! # Eventual periodicity of polycube orbit minima

Pontus von Brömssen conjectured that A376798(n)−n/48 has period 48
for all sufficiently large n. The sequence uses the full symmetry group
of each face-connected polycube, including reflections. A representative
set contains at least one cell of each orbit; minimizing its size is
exactly the number of inequivalent cells.

The integer increment is one every 48 cells. The rational offset
therefore has period 48, and its fractional part rules out every
smaller positive eventual period.
-/

namespace Conjectures.Polycube
open Finset
noncomputable section

def rigidImage (g : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (v x : V) : V :=
  fun i => (if s i then -x (g i) else x (g i))+v i

def sameClass (S : Finset V) (x y : V) := ∃ g s v,
  S.image (rigidImage g s v)=S ∧ rigidImage g s v x=y

def adjacent (x y : V) := ∃ (i : Fin 3) (b : Bool),
  y=x+(fun j => if j=i then (if b then -1 else 1) else 0)
def connectedCells (S : Finset V) := ∃ x∈S,∀ y∈S,
  Relation.ReflTransGen (fun a b : V => b∈S ∧ adjacent a b) x y
def A (n : ℕ) := sInf {k : ℕ | ∃ S R : Finset V,connectedCells S ∧
  S.card=n ∧ R⊆S ∧ (∀ y∈S,∃ x∈R,sameClass S x y) ∧ R.card=k}
def offset (n : ℕ) : ℚ := (A n:ℚ)-(n:ℚ)/48

theorem class_iff (S : Finset V) (x y : V) : sameClass S x y ↔ equivalent S x y := by
  constructor
  · rintro ⟨g,s,v,h,e⟩;exact ⟨⟨(g,s),v⟩,h,e⟩
  · rintro ⟨⟨⟨g,s⟩,v⟩,h,e⟩;exact ⟨g,s,v,h,e⟩

theorem A_eq (n : ℕ) : A n=minimum n := by
  unfold A minimum counts
  apply congrArg sInf;ext k
  simp only [Set.mem_setOf_eq,class_iff]
  constructor
  · rintro ⟨S,R,c,ns,sub,rep,nr⟩;exact ⟨S,R,c,ns,⟨sub,rep⟩,nr⟩
  · rintro ⟨S,R,c,ns,⟨sub,rep⟩,nr⟩;exact ⟨S,R,c,ns,sub,rep,nr⟩

theorem period_divisor (n p : ℕ) (h : offset (n+p)=offset n) : 48∣p := by
  unfold offset at h
  push_cast at h
  have q : (p:ℚ)=48*((A (n+p):ℚ)-A n) := by linarith
  have z : (p:ℤ)=48*((A (n+p):ℤ)-A n) := by exact_mod_cast q
  exact_mod_cast (show (48:ℤ)∣(p:ℤ) from ⟨_,z⟩)

theorem von_bromssen : (∃ N : ℕ,∀ n,N≤n → A (n+48)=A n+1 ∧ offset (n+48)=offset n) ∧
    ∀ p : ℕ,(∃ N : ℕ,∀ n,N≤n → offset (n+p)=offset n) → 48∣p := by
  obtain ⟨N,h⟩:=all_residues seed_classes
  constructor
  · refine ⟨N,?_⟩
    intro n hn
    have e : A (n+48)=A n+1 := by simp only [A_eq,h n hn]
    refine ⟨e,?_⟩
    rw [offset,offset,e];push_cast;ring
  · rintro p ⟨n,hp⟩;exact period_divisor n p (hp n (le_refl _))

end
end Conjectures.Polycube

theorem OMA.solution : type_of% @OMA.S_oeis_a376798.main := Conjectures.Polycube.von_bromssen
