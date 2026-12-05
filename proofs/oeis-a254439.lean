import OMAStatements.S_oeis_a254439
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic

/-! # Feasible partitions on a two-pan balance

Each piece can be put on the left pan, left aside, or put on the right
pan. Adding the total mass changes these coefficients from −1,0,1 to
0,1,2. For a sorted list, its ternary digit sums fill the whole interval
exactly when each next piece weighs at most twice the preceding sum
plus one.
-/

namespace Conjectures.Balance

inductive Placement : List ℕ → ℤ → Prop
  | nil : Placement [] 0
  | cons {L : List ℕ} {z : ℤ} (w : ℕ) (d : Fin 3) (h : Placement L z) :
      Placement (w::L) (((d.val:ℤ)-1)*w+z)

inductive Load : List ℕ → ℕ → Prop
  | nil : Load [] 0
  | cons {L : List ℕ} {z : ℕ} (w : ℕ) (d : Fin 3) (h : Load L z) :
      Load (w::L) (d.val*w+z)

def Balanced (L : List ℕ) : Prop := ∀ z : ℤ,
  -(L.sum:ℤ) ≤ z → z ≤ L.sum → Placement L z

theorem load_place {L : List ℕ} {z : ℕ} (h : Load L z) : Placement L ((z:ℤ)-L.sum) := by
  induction h with
  | nil => simpa using Placement.nil
  | @cons L z w d h ih =>
    convert Placement.cons w d ih using 1 <;> simp [List.sum_cons] <;> ring

theorem place_load {L : List ℕ} {z : ℤ} (h : Placement L z) :
    ∃ n,Load L n ∧ z=(n:ℤ)-L.sum := by
  induction h with
  | nil => exact ⟨0,Load.nil,by simp⟩
  | @cons L z w d h ih =>
    obtain ⟨n,hn,hz⟩ := ih
    exact ⟨d.val*w+n,Load.cons w d hn,by push_cast; simp [hz]; ring⟩

def Filled (s : ℕ) (L : List ℕ) : Prop := ∀ n, n ≤ 2*(s+L.sum) →
    ∃ a b, a ≤ 2*s ∧ Load L b ∧ a+b=n

theorem balanced_filled (L : List ℕ) : Balanced L ↔ Filled 0 L := by
  constructor
  · intro h n hn
    obtain ⟨b,hb,he⟩ := place_load (h ((n:ℤ)-L.sum) (by omega) (by omega))
    exact ⟨0,b,by omega,hb,by omega⟩
  · intro h z hl hu
    obtain ⟨a,b,ha,hb,he⟩ := h (z+L.sum).toNat (by omega)
    exact (show (b:ℤ)-L.sum=z by omega) ▸ load_place hb

def Good : ℕ → List ℕ → Prop
  | _,[] => True
  | s,w::L => w ≤ 2*s+1 ∧ Good (s+w) L

theorem load_min {L : List ℕ} {n : ℕ} (h : Load L n) (w : ℕ)
    (hw : ∀ x∈L,w ≤ x) : n=0 ∨ w ≤ n := by
  induction h with
  | nil => exact Or.inl rfl
  | @cons L n a d h ih =>
    have ha := hw a (by simp)
    obtain hn|hn := ih (fun x hx => hw x (by simp [hx]))
    · subst n
      by_cases hd : d.val=0
      · simp [hd]
      · right
        simpa using (ha.trans (Nat.le_mul_of_pos_left a (by omega : 0<d.val)))
    · omega

private theorem digit_split {s w k : ℕ} (hw : w ≤ 2*s+1) (hk : k ≤ 2*(s+w)) :
    ∃ (a : ℕ) (d : Fin 3), a ≤ 2*s ∧ a+d.val*w=k := by
  by_cases h : k ≤ 2*s
  · exact ⟨k,0,h,by simp⟩
  by_cases g : k ≤ 2*s+w
  · exact ⟨k-w,1,by omega,by simp; omega⟩
  exact ⟨k-2*w,2,by omega,by change k-2*w+2*w=k; omega⟩

theorem filled_tail {s w : ℕ} {L : List ℕ} (h : Filled s (w::L)) : Filled (s+w) L := by
  intro n hn
  obtain ⟨a,b,ha,hb,hab⟩ := h n (by simpa only [List.sum_cons,Nat.add_assoc] using hn)
  cases hb with
  | @cons _ z _ d hz =>
    have hd:=Nat.mul_le_mul_right w (show d.val ≤ 2 by omega)
    exact ⟨a+d.val*w,z,by omega,hz,by omega⟩

theorem filled_cons {s w : ℕ} {L : List ℕ} (hw : w ≤ 2*s+1) (h : Filled (s+w) L) :
    Filled s (w::L) := by
  intro n hn
  obtain ⟨b,z,hb,hz,hbz⟩ := h n (by simpa only [List.sum_cons,Nat.add_assoc] using hn)
  obtain ⟨a,d,ha,he⟩ := digit_split hw hb
  exact ⟨a,d.val*w+z,ha,Load.cons w d hz,by omega⟩

theorem filled_iff (L : List ℕ) (s : ℕ) (ordered : L.Pairwise (· ≤ ·)) :
    Filled s L ↔ Good s L := by
  induction L generalizing s with
  | nil =>
    constructor
    · exact fun _ => trivial
    · intro _ n hn
      exact ⟨n,0,by simpa using hn,Load.nil,by simp⟩
  | cons w L ih =>
    obtain ⟨hle,ht⟩ := List.pairwise_cons.mp ordered
    constructor
    · intro h
      constructor
      · by_contra! bad
        obtain ⟨a,b,ha,hb,hab⟩ := h (2*s+1) (by simp only [List.sum_cons]; omega)
        have eb:=load_min hb w (by simpa using hle)
        omega
      · exact (ih (s+w) ht).mp (filled_tail h)
    · rintro ⟨hw,h⟩
      exact filled_cons hw ((ih (s+w) ht).mpr h)

theorem growth {L : List ℕ} {s : ℕ} (h : Good s L) :
    2*(s+L.sum)+1 ≤ 3^L.length*(2*s+1) := by
  induction L generalizing s with
  | nil => simp
  | cons w L ih =>
    obtain ⟨hw,ht⟩ := h
    have g := ih ht
    have e := Nat.mul_le_mul_left (3^L.length) (show 2*(s+w)+1 ≤ 3*(2*s+1) by omega)
    simp only [List.sum_cons,List.length_cons,pow_succ]
    rw [← Nat.add_assoc,Nat.mul_assoc]
    exact g.trans e

end Conjectures.Balance

/-! # Nested choices for weighing a power of three

After j pieces the least possible prefix sum is 3^(j−1). Record the
excess u above this baseline p. At the next prefix the excess may be
any v from 0 to 3u+1. The endpoints determine the last piece uniquely.
The invariant 2u+1 ≤ p also ensures that each new piece exceeds the
sum of all earlier pieces.
-/

namespace Conjectures.Balance
open Finset

def Trail (r p u : ℕ) := {L : List ℕ // L.length=r+1 ∧
  Good (p+u) L ∧ p+u+L.sum=3^(r+1)*p}

def nextWeight (p u v : ℕ) := 3*p+v-(p+u)

theorem step_bounds {p u : ℕ} (hp : 2*u+1 ≤ p) (v : Fin (3*u+2)) :
    p+u+nextWeight p u v.val=3*p+v.val ∧ p+u < nextWeight p u v.val ∧
    nextWeight p u v.val ≤ 2*(p+u)+1 ∧ 2*v.val+1 ≤ 3*p := by
  unfold nextWeight
  have := v.isLt
  omega

def extend {r p u : ℕ} (hp : 2*u+1 ≤ p) (z : Σ v : Fin (3*u+2),Trail r (3*p) v.val) :
    Trail (r+1) p u :=
  ⟨nextWeight p u z.1.val::z.2.val,by
    obtain ⟨v,L,hn,hg,hs⟩ := z
    obtain ⟨he,_,hw,_⟩ := step_bounds hp v
    refine ⟨by simp [hn],⟨hw,by change Good (p+u+nextWeight p u v.val) L; rwa [he]⟩,?_⟩
    simp only [List.sum_cons,← Nat.add_assoc,he]
    rw [hs,pow_succ (3:ℕ) (r+1)]
    ring⟩

theorem next_lower {r p u w : ℕ} {L : List ℕ} (hl : L.length=r+1)
    (hg : Good (p+u+w) L) (hs : p+u+(w+L.sum)=3^(r+1+1)*p) :
    3*p ≤ p+u+w := by
  have g:=growth hg
  rw [hl] at g
  rw [← Nat.add_assoc,pow_succ] at hs
  rw [hs] at g
  by_contra! h
  have b:=Nat.mul_le_mul_left (3^(r+1)) (show 2*(p+u+w)+1 ≤ 2*(3*p) by omega)
  nlinarith

theorem extend_inj {r p u : ℕ} (hp : 2*u+1 ≤ p) : Function.Injective (@extend r p u hp) := by
  rintro ⟨v,L⟩ ⟨w,K⟩ h
  have hv := congrArg Subtype.val h
  change nextWeight p u v.val::L.val=nextWeight p u w.val::K.val at hv
  obtain ⟨he,hl⟩ := List.cons.inj hv
  have ev : v=w := Fin.ext (by have := (step_bounds hp v).1; have := (step_bounds hp w).1; omega)
  subst w
  exact congrArg (Sigma.mk v) (Subtype.ext hl)

theorem extend_surj {r p u : ℕ} (hp : 2*u+1 ≤ p) : Function.Surjective (@extend r p u hp) := by
  rintro ⟨L,hn,hg,hs⟩
  cases L with
  | nil => simp at hn
  | cons w L =>
    obtain ⟨hw,ht⟩ := hg
    have hl : L.length=r+1 := by simpa using hn
    have lo := next_lower hl ht hs
    let v : Fin (3*u+2) := ⟨p+u+w-3*p,by omega⟩
    have hv : 3*p+v.val=p+u+w := by dsimp [v]; omega
    have he : nextWeight p u v.val=w := by unfold nextWeight; omega
    let K : Trail r (3*p) v.val := ⟨L,hl,hv.symm ▸ ht,by
      rw [hv]
      simp only [List.sum_cons,← Nat.add_assoc] at hs
      rw [hs,pow_succ (3:ℕ) (r+1)]; ring⟩
    exact ⟨⟨v,K⟩,Subtype.ext (show nextWeight p u v.val::L=w::L by rw [he])⟩

def lastTrail (p u : ℕ) (hp : 2*u+1 ≤ p) : Trail 0 p u :=
  ⟨[nextWeight p u 0],rfl,⟨(step_bounds hp (0:Fin (3*u+2))).2.2.1,trivial⟩,by
    simp only [List.sum_cons,List.sum_nil,add_zero,pow_one]
    exact (step_bounds hp (0:Fin (3*u+2))).1⟩

theorem last_unique (p u : ℕ) (hp : 2*u+1 ≤ p) (L : Trail 0 p u) : L=lastTrail p u hp := by
  rcases L with ⟨L,hn,_,hs⟩
  obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp hn
  apply Subtype.ext
  change [w]=[nextWeight p u 0]
  simp only [List.sum_cons,List.sum_nil,add_zero,pow_one] at hs
  unfold nextWeight
  congr 1
  omega

def Chain : ℕ → ℕ → Type
  | 0,_ => Unit
  | r+1,u => Σ v : Fin (3*u+2),Chain r v.val

noncomputable def chainEquiv : ∀ (r p u : ℕ), 2*u+1 ≤ p → Trail r p u ≃ Chain r u
  | 0,p,u,hp =>
    { toFun := fun _ => ()
      invFun := fun _ => lastTrail p u hp
      left_inv := fun L => (last_unique p u hp L).symm
      right_inv := fun _ => rfl }
  | r+1,p,u,hp =>
    (Equiv.ofBijective (extend hp) ⟨extend_inj hp,extend_surj hp⟩).symm.trans
      (Equiv.sigmaCongrRight fun v => chainEquiv r (3*p) v.val (step_bounds hp v).2.2.2)

instance chainFinite (r u : ℕ) : Finite (Chain r u) := by
  induction r generalizing u with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ r ih =>
    letI (v : Fin (3*u+2)) : Finite (Chain r v.val) := ih _
    exact inferInstanceAs (Finite (Σ v : Fin (3*u+2),Chain r v.val))

def nested : ℕ → ℕ → ℕ
  | 0,_ => 1
  | r+1,x => ∑ j∈Icc 1 (3*x-1),nested r j

theorem chain_card (r u : ℕ) : Nat.card (Chain r u)=nested r (u+1) := by
  induction r generalizing u with
  | zero => exact Nat.card_unique (α:=Unit)
  | succ r ih =>
    change Nat.card (Σ v : Fin (3*u+2),Chain r v.val)=_
    rw [Nat.card_sigma,nested]
    simp only [ih]
    rw [Fin.sum_univ_eq_sum_range (fun j => nested r (j+1))]
    have eq : Icc 1 (3*(u+1)-1)=Ico 1 (3*u+3) := by ext j; simp; omega
    rw [eq,sum_Ico_eq_sum_range,show 3*u+3-1=3*u+2 by omega]
    apply sum_congr rfl
    intro j _
    rw [Nat.add_comm 1 j]

def Super : ℕ → List ℕ → Prop
  | _,[] => True
  | s,w::L => s<w ∧ Super (s+w) L

theorem trail_super (r p u : ℕ) (hp : 2*u+1 ≤ p) (L : Trail r p u) : Super (p+u) L.val := by
  induction r generalizing p u with
  | zero =>
    rw [last_unique p u hp L]
    exact ⟨(step_bounds hp (0:Fin (3*u+2))).2.1,trivial⟩
  | succ r ih =>
    obtain ⟨⟨v,K⟩,rfl⟩ := extend_surj hp L
    obtain ⟨he,hw,_,hc⟩ := step_bounds hp v
    exact ⟨hw,by change Super (p+u+nextWeight p u v.val) K.val; rw [he]; exact ih _ _ hc K⟩

end Conjectures.Balance

/-! # Minimum-piece partitions at the midpoint of a ternary size interval

The objects being counted are nondecreasing lists of positive weights
on an actual two-pan balance. Minimality compares their length against
every other feasible partition of the same mass.
-/

namespace Conjectures.Balance

def Feasible (N : ℕ) (L : List ℕ) : Prop :=
  L.sum=N ∧ (∀ w∈L,0<w) ∧ L.Pairwise (· ≤ ·) ∧ Balanced L

def Partition (N : ℕ) := {L : List ℕ // Feasible N L ∧
  ∀ K,Feasible N K → L.length ≤ K.length}

theorem super_ordered {s : ℕ} {L : List ℕ} (h : Super s L) :
    (∀ w∈L,s<w) ∧ L.Pairwise (· ≤ ·) := by
  induction L generalizing s with
  | nil => simp
  | cons w L ih =>
    obtain ⟨hw,ht⟩ := h
    obtain ⟨hb,ho⟩ := ih ht
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hw
      · have := hb a ha; omega
    · exact List.pairwise_cons.mpr ⟨fun a ha => by have := hb a ha; omega,ho⟩

theorem feasible_length {r : ℕ} {L : List ℕ} (h : Feasible (3^(r+1)) L) : r+2 ≤ L.length := by
  obtain ⟨hs,_,ord,hb⟩ := h
  have hg := growth ((filled_iff L 0 ord).mp ((balanced_filled L).mp hb))
  simp only [zero_add,hs,Nat.mul_zero,Nat.zero_add,Nat.mul_one] at hg
  by_contra! hn
  have hl := Nat.pow_le_pow_right (by decide : 0<3) (show L.length ≤ r+1 by omega)
  omega

theorem feasible_trail (r : ℕ) (z : Trail r 1 0) : Feasible (3^(r+1)) (1::z.val) := by
  have sup : Super 0 (1::z.val) := ⟨by decide,trail_super r 1 0 (by decide) z⟩
  obtain ⟨hp,ho⟩ := super_ordered sup
  refine ⟨by simpa using z.2.2.2,hp,ho,(balanced_filled _).mpr ((filled_iff _ _ ho).mpr ?_)⟩
  exact ⟨by decide,z.2.2.1⟩

def makePartition (r : ℕ) (z : Trail r 1 0) : Partition (3^(r+1)) :=
  ⟨1::z.val,feasible_trail r z,fun K h => by
    simpa only [List.length_cons,z.2.1] using feasible_length h⟩

def chainZero : ∀ r u, Chain r u
  | 0,_ => ()
  | r+1,u => ⟨0,chainZero r 0⟩

theorem exact_length (r : ℕ) (p : Partition (3^(r+1))) : p.val.length=r+2 := by
  apply le_antisymm _ (feasible_length p.2.1)
  let z := (chainEquiv r 1 0 (by decide)).symm (chainZero r 0)
  have h := p.2.2 _ (feasible_trail r z)
  simpa only [List.length_cons,z.2.1] using h

theorem make_bijective (r : ℕ) : Function.Bijective (makePartition r) := by
  constructor
  · intro a b h
    exact Subtype.ext (List.cons.inj (congrArg Subtype.val h)).2
  · intro z
    have len := exact_length r z
    obtain ⟨L,hL,minimal⟩ := z
    change L.length=r+2 at len
    cases L with
    | nil => simp at len
    | cons w L =>
      obtain ⟨hs,hp,ho,hb⟩ := hL
      obtain ⟨hw,hd⟩ := (filled_iff _ _ ho).mp ((balanced_filled _).mp hb)
      have hw' := hp w (by simp)
      have ew : w=1 := by omega
      subst w
      let u : Trail r 1 0 := ⟨L,by simpa using len,hd,by simpa using hs⟩
      exact ⟨u,rfl⟩

theorem partition_count (r : ℕ) : Nat.card (Partition (3^(r+1)))=nested r 1 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (make_bijective r)),
    Nat.card_congr (chainEquiv r 1 0 (by decide))]
  exact chain_card r 0

end Conjectures.Balance

/-! # The large values predicted from Irwin's sum

For G(d,x) = nested(d,x+1), increasing x by one adds three terms.
Factorial-scaled integer polynomials satisfy this difference equation and
its value at zero. All certificate identities are polynomial identities
in an arbitrary integer x.
-/

namespace Conjectures.Balance
open Finset

def evalList : List ℤ → ℤ → ℤ
  | [],_ => 0
  | c::rest,x => c+x*evalList rest x

def coefficients (d : Fin 13) : List ℤ :=
  match d.val with
  | 0 => [1]
  | 1 => [2, 3]
  | 2 => [14, 39, 27]
  | 3 => [282, 1179, 1620, 729]
  | 4 => [16368, 92970, 193995, 176418, 59049]
  | 5 => [2775840, 20094408, 56930850, 78998085, 53734590, 14348907]
  | 6 => [1377951120, 12206765232, 44111958642, 83237712075, 86544281115, 47050066053, 10460353203]
  | 7 => [2004569269920, 21137150289888, 93589315548750, 225391969822509, 318872676131730, 265145503158522, 120084854770440, 22876792454961]
  | 8 => [8568859205733120, 105282192591821520, 555095803870966140, 1638336609419779836, 2958865183870904889, 3348456383750874480, 2319972761714997690, 900522058197084804, 150094635296999121]
  | 9 => [107943870124124052480, 1518420754397484883296, 9327704334232585675320, 32785212242856985458156, 72569901271799683476522, 104845871748606900029811, 98871933865243152140100, 58714938945276050855214, 19941273056288709217818, 2954312706550833698643]
  | 10 => [4017454566655006335398400, 63752572922646264414806880, 448352736238781815530831912, 1836135858617953546073060700, 4840197642825187789674769770, 8570884202666389675930882275, 10318900670724805478469444231, 8340706117829326286395266750, 4333922733458400469685562780, 1308361696786634965949532195, 174449211009120179071170507]
  | 11 => [442680681874338121322527372800, 7828829990814709873473589510560, 62117139120815545670491697708280, 291232683977128974154165213611324, 894508002186719066063969032597770, 1886385413228543758420456573880775, 2783618522841714269052938085165600, 2872558050218333443994699301483447, 2031629051579821692085540284843330, 938357808534880189094899196475165, 254950543921388776905352849160220, 30903154382632612361920641803529]
  | _ => [144659694736158500567046618251827200, 2822968572031957675892400046230341760, 24963740093269270624329764568427196160, 132048125340132526544768206916981260584, 464324332984763553520182801202775301684, 1140919062719453266916901092026949333190, 2005021801472013284166283932560980791495, 2536009825489318719618081225963654904002, 2289904873494225108365117100792337737327, 1439593596418144158678920387182528257450, 598419704236695371530097323037798876445, 147808736704882775418246124444457887014, 16423203268260658146231467800709255289]

private theorem difference_cert (d : Fin 12) (x : ℤ) :
    evalList (coefficients d.succ) (x+1)=evalList (coefficients d.succ) x+
      ((d.val:ℤ)+1)*(evalList (coefficients d.castSucc) (3*x+2)+
        evalList (coefficients d.castSucc) (3*x+3)+evalList (coefficients d.castSucc) (3*x+4)) := by
  fin_cases d <;> norm_num [coefficients,evalList,Fin.succ,Fin.castSucc] <;> ring

private theorem initial_cert : ∀ d : Fin 12,
    evalList (coefficients d.succ) 0=
      ((d.val:ℤ)+1)*(evalList (coefficients d.castSucc) 0+evalList (coefficients d.castSucc) 1) := by
  decide +kernel

private theorem as_range (r z : ℕ) : nested (r+1) (z+1)=∑ j∈range (3*z+2),nested r (j+1) := by
  rw [nested]
  have h : Icc 1 (3*(z+1)-1)=Ico 1 (3*z+3) := by ext j; simp; omega
  rw [h,sum_Ico_eq_sum_range,show 3*z+3-1=3*z+2 by omega]
  apply sum_congr rfl
  intro j _
  rw [Nat.add_comm 1 j]

private theorem initial_sum (r : ℕ) : nested (r+1) 1=nested r 1+nested r 2 := by
  simpa [sum_range_succ] using as_range r 0

private theorem difference_sum (d z : ℕ) :
    nested (d+1) (z+1+1)=nested (d+1) (z+1)+
      (nested d (3*z+2+1)+nested d (3*z+3+1)+nested d (3*z+4+1)) := by
  rw [as_range,as_range,show 3*(z+1)+2=3*z+2+1+1+1 by omega]
  rw [sum_range_succ,sum_range_succ,sum_range_succ]
  omega

theorem evaluation (d : ℕ) (hd : d<13) (x : ℕ) :
    evalList (coefficients ⟨d,hd⟩) (x:ℤ)=(d.factorial:ℤ)*(nested d (x+1):ℤ) := by
  induction d generalizing x with
  | zero => simp [coefficients,evalList,nested]
  | succ d ih =>
    let k : Fin 12 := ⟨d,by omega⟩
    have prev (y : ℕ) : evalList (coefficients k.castSucc) (y:ℤ)=
        (d.factorial:ℤ)*(nested d (y+1):ℤ) := ih (by omega) y
    change evalList (coefficients k.succ) (x:ℤ)=_
    induction x with
    | zero =>
      rw [Nat.cast_zero,initial_cert,show (1:ℤ)=(1:ℕ) by simp,← Nat.cast_zero (R:=ℤ),prev,prev]
      simp only [zero_add,initial_sum,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      dsimp only [k]
      ring
    | succ x hx =>
      rw [Nat.cast_succ,difference_cert,hx]
      have e (j : ℕ) : (3:ℤ)*x+j=((3*x+j:ℕ):ℤ) := by push_cast; rfl
      have e₂ := e 2
      have e₃ := e 3
      have e₄ := e 4
      norm_num only [Nat.cast_ofNat] at e₂ e₃ e₄
      rw [e₂,e₃,e₄,prev,prev,prev,difference_sum,Nat.factorial_succ]
      push_cast
      dsimp only [k]
      ring

theorem predictions :
    Nat.card (Partition (3^11))=1107102779611719118 ∧
    Nat.card (Partition (3^12))=11090084422457163934046 ∧
    Nat.card (Partition (3^13))=302002529294596303158583642 := by
  rw [partition_count 10,partition_count 11,partition_count 12]
  have term (d v : ℕ) (hd : d<13)
      (h : evalList (coefficients ⟨d,hd⟩) 0=(d.factorial:ℤ)*v) : nested d 1=v := by
    have e:=evaluation d hd 0
    simp only [Nat.cast_zero,zero_add] at e
    have eq := mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero d : (d.factorial:ℤ)≠0) (e.symm.trans h)
    exact_mod_cast eq
  exact ⟨term 10 _ (by decide) (by decide +kernel),term 11 _ (by decide) (by decide +kernel),
    term 12 _ (by decide) (by decide +kernel)⟩

end Conjectures.Balance

/-! # Irwin's nested sum for the midpoint balance partitions

The degree r counts r successive bounded choices. The theorem also
evaluates the three further terms predicted in the catalogue.
-/

namespace Conjectures.Balance

theorem irwin :
    (∀ r : ℕ, Nat.card (Partition (3^(r+1)))=nested r 1) ∧
    Nat.card (Partition (3^11))=1107102779611719118 ∧
    Nat.card (Partition (3^12))=11090084422457163934046 ∧
    Nat.card (Partition (3^13))=302002529294596303158583642 :=
  ⟨partition_count,predictions⟩

end Conjectures.Balance

open Conjectures.Balance in
theorem OMA.solution : type_of% @OMA.S_oeis_a254439.main := by
  have place {L : List ℕ} {z : ℤ} : OMA.S_oeis_a254439.Placement L z ↔ Placement L z := by
    constructor <;> intro h
    · induction h with
      | nil => exact .nil
      | cons w d _ ih => exact .cons w d ih
    · induction h with
      | nil => exact .nil
      | cons w d _ ih => exact .cons w d ih
  have feasible (N : ℕ) (L : List ℕ) : OMA.S_oeis_a254439.feasible N L ↔ Feasible N L := by
    simp only [OMA.S_oeis_a254439.feasible,Feasible,Conjectures.Balance.Balanced,place]
  have count (N : ℕ) : Nat.card (OMA.S_oeis_a254439.Partition N)=Nat.card (Partition N) :=
    Nat.card_congr (Equiv.subtypeEquivProp (by funext L; simp only [feasible]))
  have sums (r x : ℕ) : OMA.S_oeis_a254439.nested r x=nested r x := by
    induction r generalizing x with
    | zero => rfl
    | succ r ih => simp only [OMA.S_oeis_a254439.nested,nested,ih]
  simpa only [count,sums] using irwin
