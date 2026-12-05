import OMAReductions.R_mo_370694_R1
import Mathlib.Tactic

/-!
Root gathering in complete binary trees.
Credit: @Chihiro-g

At each height, clear a band of levels into the root and recurse on the
remaining core. Heights through 62 have explicit checked move certificates.
From height 63 onward a uniform construction clears the deepest six levels.
-/

/- The heap labels start at one. Repeatedly halving the larger label
computes the graph distance. Moves internal to a smaller tree lift to an ambient
tree with the frogs from the removed levels already gathered at its root. -/
namespace FrogDistance
open OMA.S_mo_370694

def steps (a b : ℕ) : ℕ :=
  if a = b then 0 else if a < b then steps a (b / 2) + 1 else steps (a / 2) b + 1
termination_by a + b
decreasing_by all_goals omega

@[simp] theorem self (a : ℕ) : steps a a = 0 := by rw [steps]; simp
theorem left {a b : ℕ} (h : b < a) : steps a b = steps (a/2) b + 1 := by
  rw [steps]; simp [Nat.ne_of_gt h, Nat.not_lt_of_ge h.le]
theorem right {a b : ℕ} (h : a < b) : steps a b = steps a (b/2) + 1 := by
  rw [steps]; simp [Nat.ne_of_lt h, h]

theorem lip (a b : ℕ) : steps a b ≤ steps (a/2) b + 1 ∧
    steps (a/2) b ≤ steps a b + 1 := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases lt_trichotomy a b with hlt | he | hgt
    · rw [right hlt, right (show a/2<b by omega)]
      obtain ⟨hl,hr⟩ := ih (b/2) (by omega)
      omega
    · subst b
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · rw [right (show a/2<a by omega), self, self]
        omega
    · rw [left hgt]
      omega

theorem adjLip {h : ℕ} {u v : Vertex h} (ha : (binaryTree h).Adj u v) (a : ℕ) :
    steps (u.val+1) a ≤ steps (v.val+1) a + 1 := by
  change _ ∧ (_ ∨ _) at ha
  rcases ha.2 with hp | hp
  · change (u.val+1)/2 = v.val+1 at hp
    exact hp ▸ (lip (u.val+1) a).1
  · change (v.val+1)/2 = u.val+1 at hp
    exact hp ▸ (lip (v.val+1) a).2

theorem lower {h : ℕ} {u v : Vertex h} (p : (binaryTree h).Walk u v) :
    steps (u.val+1) (v.val+1) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w ha p ih =>
    have := adjLip ha (w.val+1)
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem walk {h : ℕ} (u v : Vertex h) :
    ∃ p : (binaryTree h).Walk u v, p.length = steps (u.val+1) (v.val+1) := by
  rcases lt_trichotomy u.val v.val with hl | he | hg
  · let t : Vertex h := ⟨(v.val+1)/2-1, by have := v.isLt; omega⟩
    have ht : t.val+1=(v.val+1)/2 := by dsimp [t]; omega
    have ha : (binaryTree h).Adj t v := by
      change t ≠ v ∧ (_ ∨ _)
      exact ⟨fun e => by have := congrArg Fin.val e; omega, Or.inr ht.symm⟩
    obtain ⟨p,hp⟩ := walk u t
    refine ⟨p.concat ha,?_⟩
    rw [SimpleGraph.Walk.length_concat,hp,right (by omega : u.val+1<v.val+1),ht]
  · have e : u=v := Fin.ext he
    subst v
    exact ⟨.nil, by simp⟩
  · let t : Vertex h := ⟨(u.val+1)/2-1, by have := u.isLt; omega⟩
    have ht : t.val+1=(u.val+1)/2 := by dsimp [t]; omega
    have ha : (binaryTree h).Adj u t := by
      change u ≠ t ∧ (_ ∨ _)
      exact ⟨fun e => by have := congrArg Fin.val e; omega, Or.inl ht.symm⟩
    obtain ⟨p,hp⟩ := walk t v
    refine ⟨.cons ha p,?_⟩
    rw [SimpleGraph.Walk.length_cons,hp,left (by omega : v.val+1<u.val+1),ht]
termination_by u.val+v.val
decreasing_by all_goals omega

theorem distance {h : ℕ} (u v : Vertex h) :
    (binaryTree h).dist u v = steps (u.val+1) (v.val+1) := by
  obtain ⟨p,hp⟩ := walk u v
  apply Nat.le_antisymm
  · exact hp ▸ SimpleGraph.dist_le p
  · obtain ⟨q,hq⟩ := (show (binaryTree h).Reachable u v from ⟨p⟩).exists_walk_length_eq_dist
    exact hq ▸ lower q
end FrogDistance

namespace FrogDistance

theorem symmetric (a b : ℕ) : steps a b = steps b a := by
  rcases lt_trichotomy a b with hab | he | hba
  · rw [right hab, left hab, symmetric a (b/2)]
  · subst b; rfl
  · rw [left hba, right hba, symmetric (a/2) b]
termination_by a+b
decreasing_by all_goals omega

theorem rootDepth (e a : ℕ) (hl : 2^e ≤ a) (hr : a < 2^(e+1)) :
    steps a 1 = e := by
  induction e generalizing a with
  | zero =>
    norm_num at hl hr
    have ea : a=1 := by omega
    subst a; exact self 1
  | succ e ih =>
    rw [pow_succ] at hl hr
    have hp : 0 < 2^e := by positivity
    rw [left (by omega : 1 < a), ih (a/2) (by omega) (by omega)]
end FrogDistance

namespace FrogBatch
open OMA.S_mo_370694
open Finset
variable {h : ℕ} {ι : Type} [DecidableEq ι]

def partialMove (a : Vertex h → ℕ) (src dst : ι → Vertex h) (n : ℕ) (s : Finset ι)
    (v : Vertex h) : ℕ :=
  if v ∈ s.image src then 0 else a v + if v ∈ s.image dst then n else 0

theorem transfer (a : Vertex h → ℕ) (src dst : ι → Vertex h) (n : ℕ)
    (hs : Function.Injective src) (hd : Function.Injective dst)
    (separate : ∀ i j, src i ≠ dst j) (hn : 0<n)
    (source : ∀ i, a (src i)=n) (target : ∀ i, 0<a (dst i))
    (length : ∀ i, (binaryTree h).dist (src i) (dst i)=n) (s : Finset ι) :
    Relation.ReflTransGen (Move h) a (partialMove a src dst n s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : partialMove a src dst n ∅ = a := by funext v; simp [partialMove]
    rw [he]
  | @insert i s hi ih =>
    have ns : src i ∉ s.image src := by simpa [Finset.mem_image,hs.eq_iff] using hi
    have nd : dst i ∉ s.image dst := by simpa [Finset.mem_image,hd.eq_iff] using hi
    have nst : src i ∉ s.image dst := by simp [Finset.mem_image, fun j => Ne.symm (separate i j)]
    have nds : dst i ∉ s.image src := by simp [Finset.mem_image,fun j => separate j i]
    have vs : partialMove a src dst n s (src i)=n := by simp [partialMove,ns,nst,source]
    have vd : partialMove a src dst n s (dst i)=a (dst i) := by simp [partialMove,nds,nd]
    apply ih.tail
    refine ⟨src i,dst i,separate i i,by rwa [vs],by rw [vd]; exact target i,by rw [vs]; exact length i,?_⟩
    funext v
    by_cases hx : v=src i
    · subst v; simp [partialMove]
    by_cases hy : v=dst i
    · subst v; simp [partialMove, hx,nds,nd,ns,nst,source]
    · simp [partialMove,hx,hy]

def partialRoot (a : Vertex h → ℕ) (src : ι → Vertex h) (r : Vertex h)
    (n : ℕ) (s : Finset ι) (v : Vertex h) : ℕ :=
  if v ∈ s.image src then 0 else a v + if v=r then s.card*n else 0

theorem collect (a : Vertex h → ℕ) (src : ι → Vertex h) (r : Vertex h) (n : ℕ)
    (hs : Function.Injective src) (hr : ∀ i, src i ≠ r) (hn : 0<n)
    (source : ∀ i, a (src i)=n) (target : 0<a r)
    (length : ∀ i, (binaryTree h).dist (src i) r=n) (s : Finset ι) :
    Relation.ReflTransGen (Move h) a (partialRoot a src r n s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : partialRoot a src r n ∅ = a := by funext v; simp [partialRoot]
    rw [he]
  | @insert i s hi ih =>
    have ns : src i ∉ s.image src := by simpa [Finset.mem_image,hs.eq_iff] using hi
    have nr : r ∉ s.image src := by simp [Finset.mem_image,hr]
    have vs : partialRoot a src r n s (src i)=n := by simp [partialRoot,ns,hr,source]
    have vd : partialRoot a src r n s r=a r+s.card*n := by simp [partialRoot,nr]
    apply ih.tail
    refine ⟨src i,r,hr i,by rwa [vs],by rw [vd]; omega,by rw [vs]; exact length i,?_⟩
    funext v
    by_cases hx : v=src i
    · subst v; simp [partialRoot]
    by_cases hy : v=r
    · subst v; simp [partialRoot, hx,nr,hi,Nat.add_mul,Nat.add_assoc,hr,source,ns]
    · simp [partialRoot,hx,hy]
end FrogBatch

namespace FrogDistance

/-- Paths meeting just above opposite children of p have length i+j+2. -/
theorem fork (p i j a b : ℕ) (hp : 0<p)
    (ha : (2*p)*2^i ≤ a) (ha' : a < (2*p+1)*2^i)
    (hb : (2*p+1)*2^j ≤ b) (hb' : b < (2*p+2)*2^j) :
    steps a b=i+j+2 := by
  have orderLeft (he : i ≤ j) : a<b :=
    lt_of_lt_of_le ha' ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) he)).trans hb)
  have orderRight (he : j < i) : b<a := by
    have h1 : 2^(j+1) ≤ 2^i := Nat.pow_le_pow_right (by decide) he
    have h2 := Nat.mul_le_mul_left (2*p) h1
    rw [pow_succ] at h2
    have h3 := Nat.mul_le_mul_right (2^j) (by omega : 2*p+2 ≤ 4*p)
    nlinarith
  by_cases he : i ≤ j
  · have hab := orderLeft he
    rw [right hab]
    cases j with
    | zero =>
      have iz : i=0 := by omega
      subst i
      simp only [pow_zero, Nat.mul_one] at *
      have ea : a=2*p := by omega
      have eb : b=2*p+1 := by omega
      subst a; subst b
      rw [show (2*p+1)/2=p by omega, left (by omega : p<2*p), show 2*p/2=p by omega, self]
    | succ j =>
      rw [pow_succ, ← Nat.mul_assoc] at hb hb'
      have shorter := fork p i j a (b/2) hp ha ha' (by omega) (by omega)
      omega
  · have hba := orderRight (by omega)
    rw [left hba]
    cases i with
    | zero => omega
    | succ i =>
      rw [pow_succ, ← Nat.mul_assoc] at ha ha'
      have shorter := fork p i j (a/2) b hp (by omega) (by omega) hb hb'
      omega
termination_by i+j
end FrogDistance
namespace FrogDistance

theorem suffixBound {z d t u : ℕ} (ht : t < 2^z) (hu : u < 2^d) :
    t*2^d+u < 2^(z+d) := by
  rw [pow_add]
  have hm := Nat.mul_le_mul_right (2^d) (show t+1 ≤ 2^z by omega)
  rw [Nat.add_mul,Nat.one_mul] at hm
  omega

/-- Toggle one prefix bit, keeping all other copy bits. Local descendants may have
different depths and suffixes. This is the geometry used by each cross-copy row. -/
theorem crossCopy (p z t d e u v : ℕ) (hp : 0<p)
    (ht : t<2^z) (hu : u<2^d) (hv : v<2^e) :
    steps (((2*p)*2^z+t)*2^d+u) (((2*p+1)*2^z+t)*2^e+v) =
      (z+d)+(z+e)+2 := by
  have su := suffixBound ht hu
  have sv := suffixBound ht hv
  have first : ((2*p)*2^z+t)*2^d+u = 2*p*2^(z+d)+(t*2^d+u) := by rw [pow_add]; ring
  have last : ((2*p+1)*2^z+t)*2^e+v = (2*p+1)*2^(z+e)+(t*2^e+v) := by rw [pow_add]; ring
  rw [first,last]
  apply fork p (z+d) (z+e) _ _ hp
  · omega
  · rw [Nat.add_mul,Nat.one_mul]; omega
  · omega
  · calc
      _ < (2*p+1)*2^(z+e)+2^(z+e) := Nat.add_lt_add_left sv _
      _ = _ := by ring
end FrogDistance

/- A local type represents one vertex in each of a family of isomorphic
subtrees. A jump between two distinct types may permute the copies. Injectivity
lets us perform those jumps one at a time without changing the source masses. -/

namespace FrogModel
open OMA.S_mo_370694
open Finset
variable {h : ℕ} {G T : Type} [Fintype G] [DecidableEq T]

structure Frame (h : ℕ) (G T : Type) where
  site : G × T ↪ Vertex h
  root : Vertex h
  avoids : ∀ z, site z ≠ root

noncomputable def paint (F : Frame h G T) (base : Vertex h → ℕ)
    (b : Option T → ℕ) (v : Vertex h) : ℕ := by
  classical
  exact if hv : ∃ z, F.site z = v then b (some hv.choose.2)
    else if v = F.root then base v + Fintype.card G * b none else base v

theorem atSite (F : Frame h G T) (base : Vertex h → ℕ) (b : Option T → ℕ) (g : G) (t : T) :
    paint F base b (F.site (g,t)) = b (some t) := by
  classical
  let hv : ∃ z, F.site z = F.site (g,t) := ⟨_,rfl⟩
  rw [paint, dif_pos hv, F.site.injective hv.choose_spec]

theorem atRoot (F : Frame h G T) (base : Vertex h → ℕ) (b : Option T → ℕ) :
    paint F base b F.root = base F.root + Fintype.card G * b none := by
  classical
  simp [paint, F.avoids]

theorem outside (F : Frame h G T) (base : Vertex h → ℕ) (b : Option T → ℕ)
    (x : Vertex h) (hx : ¬ ∃ z, F.site z=x) (hr : x ≠ F.root) :
    paint F base b x = base x := by classical simp [paint,hx,hr]

def update (b : Option T → ℕ) (i : T) (j : Option T) (t : Option T) : ℕ :=
  if t=some i then 0 else if t=j then b j+b (some i) else b t

theorem imageIff (F : Frame h G T) (p : G ≃ G) (i t : T) (g : G) :
    F.site (g,t) ∈ (univ.image (fun a => F.site (p a,i))) ↔ t=i := by
  classical
  simp only [mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨z,hz⟩
    exact (congrArg Prod.snd (F.site.injective hz)).symm
  · rintro rfl
    exact ⟨p.symm g, by simp⟩

theorem internal (F : Frame h G T) (base : Vertex h → ℕ) (b : Option T → ℕ)
    (i j : T) (ne : i ≠ j) (p : G ≃ G)
    (si : 0<b (some i)) (sj : 0<b (some j))
    (dist : ∀ g, (binaryTree h).dist (F.site (g,i)) (F.site (p g,j)) = b (some i)) :
    Relation.ReflTransGen (Move h) (paint F base b) (paint F base (update b i (some j))) := by
  classical
  have run := FrogBatch.transfer (paint F base b) (fun g => F.site (g,i))
    (fun g => F.site (p g,j)) (b (some i))
    (fun _ _ hd => congrArg Prod.fst (F.site.injective hd))
    (fun _ _ hd => p.injective (congrArg Prod.fst (F.site.injective hd)))
    (fun _ _ hd => ne (congrArg Prod.snd (F.site.injective hd))) si
    (fun _ => atSite ..) (fun _ => by simpa only [atSite] using sj) dist univ
  convert run using 1
  funext x
  by_cases hx : ∃ z, F.site z = x
  · obtain ⟨⟨g,t⟩,rfl⟩ := hx
    have hm := imageIff F (Equiv.refl G) i t g
    simp only [Equiv.refl_apply] at hm
    simp only [FrogBatch.partialMove,hm,imageIff,atSite,update,Option.some.injEq]
    split_ifs <;> simp_all [Nat.add_comm]
  · have miss (f : G → G) (v : T) : x ∉ univ.image (fun a => F.site (f a,v)) := by
      rintro he
      obtain ⟨g,_,hg⟩ := mem_image.mp he
      exact hx ⟨_,hg⟩
    have src := miss id i
    simp only [id_eq] at src
    simp only [FrogBatch.partialMove,if_neg src,if_neg (miss p j),Nat.add_zero]
    by_cases hr : x=F.root
    · subst x; simp [atRoot,update]
    · rw [outside F base _ x hx hr,outside F base _ x hx hr]

theorem toRoot (F : Frame h G T) (base : Vertex h → ℕ) (b : Option T → ℕ) (i : T)
    (si : 0<b (some i)) (sr : 0<base F.root)
    (dist : ∀ g, (binaryTree h).dist (F.site (g,i)) F.root = b (some i)) :
    Relation.ReflTransGen (Move h) (paint F base b) (paint F base (update b i none)) := by
  classical
  have run := FrogBatch.collect (paint F base b) (fun g => F.site (g,i))
    F.root (b (some i)) (fun _ _ hd => congrArg Prod.fst (F.site.injective hd))
    (fun _ => F.avoids _) si (fun _ => atSite ..) (by rw [atRoot]; omega) dist univ
  convert run using 1
  funext x
  by_cases hx : ∃ z, F.site z = x
  · obtain ⟨⟨g,t⟩,rfl⟩ := hx
    have hm := imageIff F (Equiv.refl G) i t g
    simp only [Equiv.refl_apply] at hm
    simp [FrogBatch.partialRoot,hm,F.avoids,atSite,update]
  · have miss : x ∉ univ.image (fun g => F.site (g,i)) := by
      rintro he
      obtain ⟨g,_,hg⟩ := mem_image.mp he
      exact hx ⟨_,hg⟩
    simp only [FrogBatch.partialRoot,if_neg miss,card_univ]
    by_cases hr : x=F.root
    · subst x; simp [atRoot,update,Nat.mul_add,Nat.add_assoc]
    · simp [outside F base _ x hx hr,hr]
end FrogModel

namespace FrogLabels
def width (i : ℕ) := 2^i.log2
def offset (i : ℕ) := i-width i
def label (p i : ℕ) := p*width i+offset i

theorem wpos (i : ℕ) : 0 < width i := by unfold width; positivity
theorem offset_lt {i : ℕ} (hi : 0 < i) : offset i < width i := by
  have hl := Nat.log2_self_le (by omega : i≠0)
  have hu := Nat.lt_log2_self (n:=i)
  rw [pow_succ] at hu
  unfold offset width
  omega

theorem level {b p i : ℕ} (lo : 2^b ≤ p) (up : p < 2^(b+1)) (hi : 0 < i) :
    (label p i).log2 = b+i.log2 := by
  have hw := wpos i
  have ho := offset_lt hi
  have hlo := Nat.mul_le_mul_right (width i) lo
  have hup := Nat.mul_le_mul_right (width i) (show p+1 ≤ 2^(b+1) by omega)
  rw [Nat.add_mul,Nat.one_mul] at hup
  have hp : 0 < 2^b := by positivity
  have hn : 0 < p*width i := Nat.mul_pos (by omega) hw
  apply (Nat.log2_eq_iff (by unfold label; omega)).mpr
  rw [pow_add,show b+i.log2+1=(b+1)+i.log2 by omega,pow_add (2:ℕ) (b+1)]
  change 2^b*width i ≤ p*width i+offset i ∧ p*width i+offset i < 2^(b+1)*width i
  omega

theorem recover {b p q i j : ℕ} (pl : 2^b ≤ p) (pu : p < 2^(b+1))
    (ql : 2^b ≤ q) (qu : q < 2^(b+1)) (hi : 0 < i) (hj : 0<j)
    (he : label p i = label q j) : p=q ∧ i=j := by
  have a := congrArg Nat.log2 he
  rw [level pl pu hi,level ql qu hj] at a
  have hw : width i = width j := by unfold width; rw [show i.log2=j.log2 by omega]
  have d (x n : ℕ) (hn : 0<n) : label x n / width n = x := by
    rw [label,Nat.mul_comm x _,Nat.add_comm, Nat.add_mul_div_left _ _ (wpos n),
      Nat.div_eq_of_lt (offset_lt hn),Nat.zero_add]
  have qeq : p=q := by rw [← d p i hi, he,hw,d q j hj]
  have os : offset i = offset j := by unfold label at he; rw [qeq,hw] at he; omega
  have li := Nat.log2_self_le (by omega : i≠0)
  have lj := Nat.log2_self_le (by omega : j≠0)
  change width i ≤ i at li
  change width j ≤ j at lj
  unfold offset at os
  exact ⟨qeq,by omega⟩

theorem alternate {p i : ℕ} (hp : 0<p) (hi : 0 < i) :
    label p i = (p-1)*width i + i := by
  have w := Nat.log2_self_le (by omega : i≠0)
  change width i ≤ i at w
  have ep : p-1+1=p := by omega
  have a := congrArg (fun n => n*width i) ep
  simp only [Nat.add_mul,Nat.one_mul] at a
  unfold label offset
  omega

theorem ordered {p i j : ℕ} (hp : 0<p) (hi : 0 < i) (hlt : i<j) : label p i < label p j := by
  have hw : width i ≤ width j := Nat.pow_le_pow_right (by decide) ((Nat.le_log2 (by omega : j ≠ 0)).mpr ((Nat.log2_self_le (by omega : i ≠ 0)).trans hlt.le))
  rw [alternate hp hi, alternate hp (by omega)]
  have := Nat.mul_le_mul_left (p-1) hw
  omega

theorem halve {p i : ℕ} (hp : 0<p) (hi : 2 ≤ i) : label p i / 2 = label p (i/2) := by
  have l := Nat.log2_self_le (by omega : i/2≠0)
  have u := Nat.lt_log2_self (n:=i/2)
  have e : i.log2=(i/2).log2+1 := by
    apply (Nat.log2_eq_iff (by omega)).mpr
    rw [pow_succ,pow_succ (2:ℕ) ((i/2).log2+1)]
    omega
  have hw : width i=width (i/2)*2 := by simp [width,e,pow_succ]
  rw [alternate hp (by omega),alternate hp (by omega),hw,← Nat.mul_assoc,
    Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0<2),Nat.add_comm]

theorem localDistance (p i j : ℕ) (hp : 0<p) (hi : 0 < i) (hj : 0<j) :
    FrogDistance.steps (label p i) (label p j) = FrogDistance.steps i j := by
  rcases lt_trichotomy i j with hs | he | hg
  · rw [FrogDistance.right (ordered hp hi hs), FrogDistance.right hs, halve hp (by omega),
      localDistance p i (j/2) hp hi (by omega)]
  · subst j; simp
  · rw [FrogDistance.left (ordered hp hj hg), FrogDistance.left hg, halve hp (by omega),
      localDistance p (i/2) j hp (by omega) hj]
termination_by i+j
decreasing_by all_goals omega
end FrogLabels

namespace FrogBand
open OMA.S_mo_370694
open FrogLabels
abbrev Slot (z L : ℕ) := {i : ℕ // 2^z ≤ i ∧ i < 2^(L+1)}
abbrev Groups (b : ℕ) := Fin (2^b)
def pref {b : ℕ} (g : Groups b) : ℕ := 2^b+g.val

theorem prefixBounds {b : ℕ} (g : Groups b) : 2^b ≤ pref g ∧ pref g < 2^(b+1) := by
  have := g.isLt
  simp only [pref,pow_succ]; omega

theorem slotBounds {z L : ℕ} (i : Slot z L) : 0 < i.val ∧ z ≤ i.val.log2 ∧ i.val.log2 ≤ L := by
  obtain ⟨a,d⟩ := i.property
  have hp : 0<2^z := by positivity
  have hi : 0 < i.val := by omega
  exact ⟨hi,(Nat.le_log2 (by omega)).mpr a, by have := (Nat.log2_lt (by omega)).mpr d; omega⟩

theorem bounds {b z L : ℕ} (g : Groups b) (i : Slot z L) :
    2^(b+z) ≤ label (pref g) i.val ∧ label (pref g) i.val < 2^(b+L+1) := by
  obtain ⟨hp,hq⟩ := prefixBounds g
  obtain ⟨hi,hz,hl⟩ := slotBounds i
  have he := level hp hq hi
  have hpos : 0<label (pref g) i.val := by
    have pp : 0<2^b := by positivity
    have hh := Nat.mul_pos (lt_of_lt_of_le pp hp) (wpos i.val)
    unfold label; omega
  exact ⟨(Nat.le_log2 (by omega)).mp (by omega),(Nat.log2_lt (by omega)).mp (by omega)⟩

def root (h : ℕ) : Vertex h := ⟨0,by have : 1 < 2^(h+1) := one_lt_pow₀ (by decide) (by omega); omega⟩

def point {h b z L : ℕ} (bh : b+L≤h) (g : Groups b) (i : Slot z L) : Vertex h :=
  ⟨label (pref g) i.val-1, by
    obtain ⟨lo,up⟩ := bounds g i
    have hp : 0<2^(b+z) := by positivity
    have cap := Nat.pow_le_pow_right (by decide : 0<2) (show b+L+1 ≤ h+1 by omega)
    omega⟩

theorem point_label {h b z L : ℕ} (bh : b+L≤h) (g : Groups b) (i : Slot z L) :
    (point bh g i).val+1=label (pref g) i.val := by
  have lo := (bounds g i).1
  have hp : 0<2^(b+z) := by positivity
  unfold point; dsimp; omega

def frame {h b z L : ℕ} (hb : 0<b) (bh : b+L≤h) : FrogModel.Frame h (Groups b) (Slot z L) where
  site := ⟨fun z => point bh z.1 z.2, by
    rintro ⟨g,i⟩ ⟨g',i'⟩ eq
    have e := congrArg (fun v : Vertex h => v.val+1) eq
    change (point bh g i).val+1=(point bh g' i').val+1 at e
    rw [point_label,point_label] at e
    obtain ⟨pg,ig⟩ := recover (prefixBounds g).1 (prefixBounds g).2 (prefixBounds g').1
      (prefixBounds g').2 (slotBounds i).1 (slotBounds i').1 e
    exact Prod.ext (Fin.ext (Nat.add_left_cancel pg)) (Subtype.ext ig)⟩
  root := root h
  avoids := by
    rintro ⟨g,i⟩ eq
    have hp : 1<2^(b+z) := one_lt_pow₀ (by decide) (by omega)
    have lo := (bounds g i).1
    have e := point_label bh g i
    change point bh g i=root h at eq
    rw [eq] at e
    change 0+1=label (pref g) i.val at e
    omega

theorem represented {h b z L : ℕ} (bh : b+L≤h) (x : Vertex h)
    (lo : 2^(b+z) ≤ x.val+1) (up : x.val+1 < 2^(b+L+1)) :
    ∃ g : Groups b, ∃ i : Slot z L, point bh g i=x := by
  let a := x.val+1
  let d := a.log2-b
  have low : b+z ≤ a.log2 := (Nat.le_log2 (by dsimp [a]; omega)).mpr lo
  have high : a.log2 < b+L+1 := (Nat.log2_lt (by dsimp [a]; omega)).mpr up
  have bd : b+d=a.log2 := by dsimp [d]; omega
  have dl : z ≤ d := by dsimp [d]; omega
  have du : d ≤ L := by dsimp [d]; omega
  let W := 2^d
  have wp : 0<W := by dsimp [W]; positivity
  have alo : 2^b*W ≤ a := by rw [← pow_add,bd]; exact Nat.log2_self_le (by dsimp [a]; omega)
  have ahi : a < 2^(b+1)*W := by
    change a < 2^(b+1)*2^d
    rw [← pow_add,show b+1+d=a.log2+1 by omega]
    exact Nat.lt_log2_self
  let p := a/W
  have pl : 2^b ≤ p := (Nat.le_div_iff_mul_le wp).mpr alo
  have pu : p < 2^(b+1) := (Nat.div_lt_iff_lt_mul wp).mpr ahi
  let g : Groups b := ⟨p-2^b,by rw [pow_succ] at pu; omega⟩
  have pg : pref g=p := by simp only [pref,g]; omega
  let u := W+a%W
  have rem := Nat.mod_lt a wp
  have ul : u.log2=d := (Nat.log2_eq_iff (by dsimp [u]; omega)).mpr (by
    change W ≤ W+a%W ∧ W+a%W < 2^(d+1)
    rw [pow_succ]; change _ ∧ _ < W*2; omega)
  let i : Slot z L := ⟨u,(Nat.le_log2 (by dsimp [u]; omega)).mp (by omega),
    (Nat.log2_lt (by dsimp [u]; omega)).mp (by omega)⟩
  refine ⟨g,i,Fin.ext ?_⟩
  have w : width u=W := by simp [width,ul,W]
  have eql : label (pref g) i.val=a := by
    change pref g * width u + (u-width u) = a
    rw [pg,w]
    have div := Nat.div_add_mod a W
    change p*W + (W+a%W-W)=a
    simpa [p,Nat.mul_comm] using div
  have finish := point_label bh g i
  change (point bh g i).val=x.val
  dsimp [a] at eql; omega
end FrogBand

/- Two labels in different copies meet above the first differing
prefix bit. Switching that bit realizes any length of the right parity between
the two bounds in Cross. -/
namespace FrogBand
open OMA.S_mo_370694 FrogLabels
def join (a r b : ℕ) (eb : b=a+1+r) : (Groups a × (Fin 2 × Groups r)) ≃ Groups b :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by rw [eb,pow_add,pow_succ]; ring))

theorem join_pref {a r b : ℕ} (eb : b=a+1+r) (c : Groups a) (j : Fin 2) (t : Groups r) :
    pref (join a r b eb (c,j,t)) = (2*pref c+j.val)*2^r+t.val := by
  change 2^b + (t.val + 2^r*j.val + (2*2^r)*c.val) =
    (2*(2^a+c.val)+j.val)*2^r+t.val
  rw [eb,pow_add,pow_succ]; ring

def flipped (a r b : ℕ) (eb : b=a+1+r) : Groups b ≃ Groups b :=
  ((join a r b eb).symm.trans (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl _)))).trans (join a r b eb)

theorem flip_apply {a r b : ℕ} (eb : b=a+1+r) (c : Groups a) (j : Fin 2) (t : Groups r) :
    flipped a r b eb (join a r b eb (c,j,t)) =
      join a r b eb (c,Equiv.swap (0 : Fin 2) 1 j,t) := by simp [flipped]

theorem across {a r b : ℕ} (eb : b=a+1+r) (g : Groups b) (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    FrogDistance.steps (label (pref g) i) (label (pref (flipped a r b eb g)) j) =
      (r+i.log2)+(r+j.log2)+2 := by
  obtain ⟨⟨c,f,t⟩,rfl⟩ := (join a r b eb).surjective g
  rw [flip_apply,join_pref,join_pref]
  have hp : 0<pref c := Nat.lt_of_lt_of_le (by positivity : 0<2^a) (prefixBounds c).1
  fin_cases f
  · simp only [Equiv.swap_apply_left,Fin.val_zero,Fin.val_one,Nat.add_zero]
    exact FrogDistance.crossCopy (pref c) r t.val i.log2 j.log2 (offset i) (offset j) hp t.isLt
      (offset_lt hi) (offset_lt hj)
  · simp only [Equiv.swap_apply_right,Fin.val_zero,Fin.val_one,Nat.add_zero]
    rw [FrogDistance.symmetric, Nat.add_comm (r+i.log2) (r+j.log2)]
    exact FrogDistance.crossCopy (pref c) r t.val j.log2 i.log2 (offset j) (offset i) hp t.isLt
      (offset_lt hj) (offset_lt hi)

def Cross (b i j w : ℕ) : Prop :=
  let n := i.log2+j.log2+2
  n ≤ w ∧ (w-n)%2 = 0 ∧ (w-n)/2 < b

theorem matchDistance {b i j w : ℕ} (hi : 0 < i) (hj : 0 < j)
    (ok : FrogDistance.steps i j=w ∨ Cross b i j w) :
    ∃ e : Groups b ≃ Groups b, ∀ g, FrogDistance.steps
      (label (pref g) i) (label (pref (e g)) j) = w := by
  rcases ok with he | hc
  · refine ⟨Equiv.refl _,fun g => ?_⟩
    exact (localDistance _ i j (Nat.lt_of_lt_of_le (by positivity : 0<2^b)
      (prefixBounds g).1) hi hj).trans he
  · obtain ⟨hle,heven,hr⟩ := hc
    let r := (w-(i.log2+j.log2+2))/2
    let a := b-1-r
    have hb : b=a+1+r := by dsimp [a,r]; omega
    refine ⟨flipped a r b hb,fun g => ?_⟩
    rw [across hb g i j hi hj]
    dsimp [r]
    omega

theorem rootLength {h b z L : ℕ} (bh : b+L≤h) (g : Groups b) (i : Slot z L) :
    (binaryTree h).dist (point bh g i) (root h) = b+i.val.log2 := by
  rw [FrogDistance.distance,point_label]
  change FrogDistance.steps (label (pref g) i.val) 1 = _
  have he := level (prefixBounds g).1 (prefixBounds g).2 (slotBounds i).1
  have pp : 0 < label (pref g) i.val := by
    have := (bounds g i).1
    have : 0<2^(b+z) := by positivity
    omega
  apply FrogDistance.rootDepth
  · exact (Nat.le_log2 (by omega)).mp he.ge
  · exact (Nat.log2_lt (by omega)).mp (by omega)
end FrogBand

/- The bounded cases use a sparse binary table of masses. Entry zero
counts the mass sent to the common root per copy. Every other active entry
represents one local heap label. The checker tests positivity, distance and
the final mass at every active entry. -/
namespace FrogCheck

inductive Table where
  | uniform (n : ℕ)
  | branch (left right : Table)

def Table.read (t : Table) (i : ℕ) : ℕ :=
  match t with
  | .uniform n => n
  | .branch l r => if i%2=0 then l.read (i/2) else r.read (i/2)

def Table.putAux : ℕ → Table → ℕ → ℕ → Table
  | 0, _, _, n => .uniform n
  | d+1, t, i, n =>
    let l := match t with | .uniform k => .uniform k | .branch a _ => a
    let r := match t with | .uniform k => .uniform k | .branch _ a => a
    if i%2=0 then .branch (putAux d l (i/2) n) r
    else .branch l (putAux d r (i/2) n)

theorem read_put (d : ℕ) (t : Table) (i j n : ℕ) (hi : i < 2^d) (hj : j < 2^d) :
    (Table.putAux d t i n).read j = if j=i then n else t.read j := by
  induction d generalizing t i j with
  | zero =>
    have e : j=i := by simp at hi hj; omega
    simp [Table.putAux,Table.read,e]
  | succ d ih =>
    rw [pow_succ] at hi hj
    have hi' : i/2 < 2^d := by omega
    have hj' : j/2 < 2^d := by omega
    by_cases pi : i%2=0 <;> by_cases pj : j%2=0 <;> cases t <;>
      simp [Table.putAux,Table.read,pi,pj,ih _ _ _ hi' hj'] <;> (try split_ifs) <;> first | rfl | omega

def heapDist : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, a, b => if a=b then 0 else if a<b then heapDist n a (b/2)+1 else heapDist n (a/2) b+1

def legal (b z L : ℕ) (t : Table) (i j : ℕ) : Bool :=
  let n := t.read i
  let k := i.log2+j.log2+2
  decide (2^z ≤ i ∧ i<2^(L+1) ∧ 0<n ∧
    (if j=0 then n=b+i.log2 else
      2^z ≤ j ∧ j<2^(L+1) ∧ i≠j ∧ 0<t.read j ∧
      (heapDist (i+j) i j = n ∨ (k ≤ n ∧ (n-k)%2=0 ∧ (n-k)/2<b))))

def move (L : ℕ) (t : Table) (i j : ℕ) : Table :=
  Table.putAux (L+1) (Table.putAux (L+1) t i 0) j (t.read j+t.read i)

def start (L : ℕ) := Table.putAux (L+1) (.uniform 1) 0 0

def run (b z L : ℕ) : List (ℕ × ℕ) → Table → Option Table
  | [], t => some t
  | (i,j)::rows, t => if legal b z L t i j then run b z L rows (move L t i j) else none

def finished (z L : ℕ) (t : Table) : Bool :=
  let n := 2^(L+1)-2^z
  t.read 0 == n && (List.range n).all fun k => t.read (2^z+k) == 0

end FrogCheck

namespace FrogBand
open OMA.S_mo_370694 FrogCheck FrogModel
def key {z L : ℕ} : Option (Slot z L) → ℕ
  | none => 0
  | some i => i.val

theorem keyInj {z L : ℕ} : Function.Injective (@key z L) := by
  intro x y e
  cases x <;> cases y <;> simp only [key] at e
  · rfl
  · rename_i j; have := (slotBounds j).1; omega
  · rename_i j; have := (slotBounds j).1; omega
  · exact congrArg some (Subtype.ext e)

theorem keyLt {z L : ℕ} (i : Option (Slot z L)) : key i < 2^(L+1) := by
  cases i with
  | none => exact Nat.two_pow_pos _
  | some i => exact i.property.2

def view {z L : ℕ} (t : Table) (i : Option (Slot z L)) := t.read (key i)

theorem viewMove {z L : ℕ} (t : Table) (i : Slot z L) (j : Option (Slot z L)) (hne : some i ≠ j) :
    view (move L t i.val (key j)) = update (view t) i j := by
  funext x
  simp only [view,move,read_put _ _ _ _ _ (keyLt j) (keyLt x),
    read_put _ _ _ _ _ i.property.2 (keyLt x),update,keyInj.eq_iff]
  have hx : key x = i.val ↔ x=some i := @Function.Injective.eq_iff _ _ _ (keyInj (z:=z) (L:=L)) x (some i)
  split_ifs <;> simp_all [view,key] <;> omega

theorem calc_eq (n i j : ℕ) (hl : i+j ≤ n) : heapDist n i j = FrogDistance.steps i j := by
  induction n generalizing i j with
  | zero =>
    have hi : i=0 := by omega
    have hj : j=0 := by omega
    subst i; subst j; simp [heapDist]
  | succ n ih =>
    rcases lt_trichotomy i j with hlt | he | hgt
    · simp only [heapDist,Nat.ne_of_lt hlt,if_false,hlt,if_true,FrogDistance.right hlt]
      rw [ih _ _ (by omega)]
    · subst j; simp [heapDist]
    · simp only [heapDist,Nat.ne_of_gt hgt,if_false,Nat.not_lt_of_ge hgt.le,FrogDistance.left hgt]
      rw [ih _ _ (by omega)]

theorem one {h b z L : ℕ} (hb : 0<b) (bh : b+L≤h) (base : Vertex h → ℕ)
    (hr : 0<base (root h)) (t : Table) (i j : ℕ) (hl : legal b z L t i j=true) :
    let F := frame (z:=z) hb bh
    Relation.ReflTransGen (Move h) (paint F base (view t)) (paint F base (view (move L t i j))) := by
  simp only [legal,decide_eq_true_eq] at hl
  obtain ⟨hil,hiu,hs,hl⟩ := hl
  let I : Slot z L := ⟨i,hil,hiu⟩
  let F := frame (z:=z) hb bh
  change Relation.ReflTransGen _ (paint F base (view t)) _
  by_cases zero : j=0
  · subst j
    simp only [if_pos rfl] at hl
    have hu := viewMove t I none (by simp)
    change view (move L t i 0) = update (view t) I none at hu
    rw [hu]
    apply toRoot F base (view t) I hs hr
    intro g
    exact (rootLength bh g I).trans hl.symm
  · simp only [if_neg zero] at hl
    obtain ⟨hjl,hju,hne,ht,hroute⟩ := hl
    let J : Slot z L := ⟨j,hjl,hju⟩
    have ne : I≠J := fun e => hne (congrArg Subtype.val e)
    have hu := viewMove t I (some J) (by simpa using ne)
    change view (move L t i j) = update (view t) I (some J) at hu
    rw [hu]
    rw [calc_eq _ _ _ (by omega)] at hroute
    obtain ⟨perm,dist⟩ := matchDistance (slotBounds I).1 (slotBounds J).1 hroute
    apply internal F base (view t) I J ne perm hs ht
    intro g
    change (binaryTree h).dist (point bh g I) (point bh (perm g) J) = _
    rw [FrogDistance.distance,point_label,point_label]
    exact dist g

def core (h k : ℕ) (v : Vertex h) := if v.val=0 then 2^(h+1)-2^(k+1)+1
  else if v.val+1<2^(k+1) then 1 else 0

theorem beginBand {h b z L : ℕ} (hb : 0<b) (bh : b+L≤h) :
    let F := frame (z:=z) hb bh
    paint F (core h (b+L)) (view (start L)) = core h (b+L) := by
  let F := frame (z:=z) hb bh
  funext v
  by_cases hv : ∃ q, F.site q=v
  · rcases hv with ⟨⟨g,i⟩,rfl⟩
    rw [atSite]
    have hn : (point bh g i).val≠0 := fun e => F.avoids (g,i) (Fin.ext e)
    have hu := (bounds g i).2
    have hlab := point_label bh g i
    change (start L).read i.val = core h (b+L) (point bh g i)
    rw [core,if_neg hn,if_pos (by omega)]
    simp [start,read_put _ _ _ _ _ (Nat.two_pow_pos _) i.property.2, (slotBounds i).1.ne',Table.read]
  · by_cases eq : v=F.root
    · subst v; rw [atRoot]
      simp [view,key,start,read_put _ _ _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _),F]
    · exact outside F _ _ v hv eq

theorem endBand {h b z L : ℕ} (hb : 0<b) (bh : b+L≤h) (zl : z≤L)
    (t : Table) (hf : finished z L t=true) : let F := frame (z:=z) hb bh
    paint F (core h (b+L)) (view t) = core h (b+z-1) := by
  let F := frame (z:=z) hb bh
  simp only [finished,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at hf
  obtain ⟨amount,empty⟩ := hf
  have sub : b+z-1+1=b+z := by omega
  have mul : 2^b*(2^(L+1)-2^z)=2^(b+L+1)-2^(b+z) := by
    rw [Nat.mul_sub,←pow_add,←pow_add, Nat.add_assoc]
  have lh := Nat.pow_le_pow_right (by decide : 0<2) (show b+L+1≤h+1 by omega)
  have zh := Nat.pow_le_pow_right (by decide : 0<2) (show b+z≤b+L+1 by omega)
  funext v
  by_cases hv : ∃ q, F.site q=v
  · rcases hv with ⟨⟨g,i⟩,rfl⟩
    rw [atSite]
    have e := empty (i.val-2^z) (by have := i.property; omega)
    rw [show 2^z+(i.val-2^z)=i.val by have := i.property.1; omega] at e
    have hn : (point bh g i).val≠0 := fun eq => F.avoids (g,i) (Fin.ext eq)
    have bl := (bounds g i).1
    have hlab := point_label bh g i
    change t.read i.val = core h (b+z-1) (point bh g i)
    simpa [core,hn,sub,hlab,Nat.not_lt_of_ge bl] using e
  · by_cases eq : v=F.root
    · subst v; rw [atRoot]
      change core h (b+L) (root h) + Fintype.card (Groups b)*t.read 0 = core h (b+z-1) (root h)
      simp only [core,root,if_true,Fintype.card_fin,amount,sub,mul]
      omega
    · rw [outside F _ _ v hv eq]
      have hn : v.val≠0 := fun e => eq (Fin.ext e)
      simp only [core,if_neg hn,sub]
      split_ifs <;> try rfl
      · exfalso
        obtain ⟨g,i,hi⟩ := represented (z:=z) bh v (by omega) (by assumption)
        exact hv ⟨(g,i),hi⟩
      · omega

end FrogBand

/- The finite witnesses pack groups of at most 32 commands into
natural numbers. The upper sentinel marks the end, the low three bits select a
move, and the next bit reuses the previous destination as the source. Commands
6 and 7 expand the two-move gathers on a cherry. Only the expanded and checked
list of legal moves is used in the proof. -/
namespace FrogCheck
def unpack (bits : ℕ) : ℕ → ℕ → ℕ → List (ℕ×ℕ)
  | 0, _, _ => []
  | fuel+1, word, previous =>
    if word=1 then [] else
    let op := word%8
    let rest := word/16
    let reused := (word/8)%2=1
    let i := if reused then previous else rest%2^bits
    let next := if reused then rest else rest/2^bits
    if op=6 then (2*i,i)::(2*i+1,i)::unpack bits fuel next i
    else if op=7 then (i,2*i+1)::(2*i+1,2*i)::unpack bits fuel next (2*i)
    else
      let j := match op with
        | 0 => 0 | 1 => i/2 | 2 => 2*i | 3 => 2*i+1
        | 4 => if i%2=0 then i+1 else i-1
        | _ => next%2^bits
      (i,j)::unpack bits fuel (if op=5 then next/2^bits else next) j

def rows (L : ℕ) (chunks : List ℕ) : List (ℕ×ℕ) :=
  chunks.flatMap (fun w => unpack (L+1) 32 w 0)
end FrogCheck

/- A packet occupies a finite set of local types. Forms records how
to gather it at a chosen host starting with a single frog on each type, while
preserving the rest of the board. Disjoint packets can subsequently be merged. -/
namespace FrogPacket
open OMA.S_mo_370694 FrogModel Finset
variable {h : ℕ} {G T : Type} [Fintype G] [DecidableEq T]

def joined (b : Option T → ℕ) (S : Finset T) (i : T) (n : ℕ) : Option T → ℕ
  | none => b none
  | some t => if t∈S then if t=i then n else 0 else b (some t)

def Forms (F : Frame h G T) (S : Finset T) (i : T) (n : ℕ) : Prop :=
  i ∈ S ∧ 0<n ∧ ∀ base b, (∀ t ∈ S, b (some t)=1) →
    Relation.ReflTransGen (Move h) (paint F base b) (paint F base (joined b S i n))

theorem single (F : Frame h G T) (i : T) : Forms F {i} i 1 := by
  refine ⟨by simp,by decide,?_⟩
  intro base b one
  have eq : joined b {i} i 1 = b := by
    funext t
    cases t with
    | none => rfl
    | some t =>
      by_cases e : t=i
      · subst t; simpa [joined] using (one i (by simp)).symm
      · simp [joined,e]
  rw [eq]

theorem merge (F : Frame h G T) {S U : Finset T} {i j : T} {m n : ℕ}
    (fs : Forms F S i m) (fu : Forms F U j n) (dis : Disjoint S U)
    (geom : ∃ p : G ≃ G, ∀ g, (binaryTree h).dist (F.site (g,i)) (F.site (p g,j))=m) :
    Forms F (S∪U) j (m+n) := by
  rcases fs with ⟨hi,hm,buildS⟩
  rcases fu with ⟨hj,hn,buildU⟩
  have nj : j ∉ S := fun he => disjoint_left.mp dis he hj
  have ni : i ∉ U := fun he => disjoint_left.mp dis hi he
  have ne : i≠j := fun e => nj (e ▸ hi)
  refine ⟨mem_union_right _ hj,by omega,?_⟩
  intro base b one
  have runS := buildS base b (fun a ha => one a (mem_union_left _ ha))
  let b1 := joined b S i m
  have runU := buildU base b1 (by
    intro a ha
    have ex : a ∉ S := fun hs => disjoint_left.mp dis hs ha
    simpa [b1,joined,ex] using one a (mem_union_right _ ha))
  let b2 := joined b1 U j n
  have bi : b2 (some i)=m := by simp [b2,b1,joined,hi,ni]
  have bj : b2 (some j)=n := by simp [b2,joined,hj]
  rcases geom with ⟨p,hp⟩
  have run := internal F base b2 i j ne p (by omega) (by omega) (fun g => (hp g).trans bi.symm)
  have finish : update b2 i (some j) = joined b (S∪U) j (m+n) := by
    funext a
    cases a with
    | none => rfl
    | some t =>
      by_cases ei : t=i
      · subst t; simp [update,joined,hi,ne]
      by_cases ej : t=j
      · subst t; simp [update,joined,hj,ei,bi,bj,Nat.add_comm]
      by_cases eu : t ∈ U
      · simp [update,b2,b1,joined,eu,ei,ej]
      · by_cases es : t ∈ S <;> simp [update,b2,b1,joined,eu,es,ei,ej]
  rw [finish] at run
  exact (runS.trans runU).trans run
end FrogPacket

/- Partition the six bottom levels into cherries, each consisting of
one parent and its two children. Their frog mass is three, and it can be gathered
at either the parent or its left child. This choice controls the depth parity. -/

namespace FrogCherry
open OMA.S_mo_370694 FrogBand FrogPacket FrogLabels Finset

abbrev Index (z : ℕ) := Fin (2^(z+4)) ⊕ (Fin (2^(z+2)) ⊕ Fin (2^z))
abbrev T (z : ℕ) := Slot z (z+5)

def depth {z : ℕ} : Index z → ℕ
  | .inl _ => z+4
  | .inr (.inl _) => z+2
  | .inr (.inr _) => z

def number {z : ℕ} : Index z → ℕ
  | .inl g => g.val
  | .inr (.inl g) => g.val
  | .inr (.inr g) => g.val

def parent {z : ℕ} (c : Index z) := 2^(depth c) + number c

theorem numberLt {z : ℕ} (c : Index z) : number c < 2^(depth c) := by
  rcases c with c | c
  · exact c.isLt
  · rcases c with c | c <;> exact c.isLt

theorem parentDepth {z : ℕ} (c : Index z) : (parent c).log2 = depth c := by
  have hn := numberLt c
  have hp : 0<2^(depth c) := by positivity
  apply (Nat.log2_eq_iff (by unfold parent; omega)).mpr
  unfold parent; rw [pow_succ]; omega

theorem parentRange {z : ℕ} (c : Index z) : 2^z ≤ parent c ∧ 2*parent c+1 < 2^(z+5+1) := by
  have dl : z ≤ depth c ∧ depth c ≤ z+4 := by rcases c with c | c; simp [depth]; rcases c with c | c <;> simp [depth]
  have h1 := Nat.pow_le_pow_right (by decide : 0<2) dl.1
  have h2 := Nat.pow_le_pow_right (by decide : 0<2) dl.2
  have hn := numberLt c
  change _ ∧ _ < 2^((z+4)+2)
  rw [pow_add (2:ℕ) (z+4) 2]
  unfold parent; omega

def center {z : ℕ} (c : Index z) : T z := ⟨parent c,(parentRange c).1,by have := (parentRange c).2; omega⟩
def child {z : ℕ} (c : Index z) (right : Bool) : T z :=
  ⟨2*parent c+right.toNat,by have := (parentRange c).1; omega,by
    have := (parentRange c).2; cases right <;> simp_all <;> omega⟩

def head {z : ℕ} (c : Index z) (leaf : Bool) : T z := if leaf then child c false else center c
def vertices {z : ℕ} (c : Index z) : Finset (T z) := {center c,child c false,child c true}

theorem childDepth {z : ℕ} (c : Index z) (right : Bool) : (child c right).val.log2 = depth c+1 := by
  have hl := Nat.log2_self_le (show parent c≠0 by
    have := (parentRange c).1; have hz : 0<2^z := by positivity
    omega)
  have hu := Nat.lt_log2_self (n:=parent c)
  rw [parentDepth] at hl hu
  have hp : 0<2^(depth c) := by positivity
  change (2*parent c+right.toNat).log2=depth c+1
  have hr : right.toNat ≤ 1 := by cases right <;> decide
  apply (Nat.log2_eq_iff (by omega)).mpr
  rw [pow_succ] at hu
  rw [pow_succ (2:ℕ) (depth c+1),pow_succ]; omega

theorem headDepth {z : ℕ} (c : Index z) (leaf : Bool) :
    (head c leaf).val.log2 = depth c+leaf.toNat := by
  cases leaf
  · simpa [head,center] using parentDepth c
  · simpa [head] using childDepth c false

theorem localGeom {h b z L : ℕ} (hb : 0<b) (bh : b+L≤h) {i j : Slot z L} {n : ℕ}
    (he : FrogDistance.steps i.val j.val=n ∨ Cross b i.val j.val n) :
    let F := frame (z:=z) hb bh
    ∃ p : Groups b ≃ Groups b, ∀ g, (binaryTree h).dist (F.site (g,i)) (F.site (p g,j))=n := by
  obtain ⟨p,hp⟩ := matchDistance (slotBounds i).1 (slotBounds j).1 he
  refine ⟨p,fun g => ?_⟩
  change (binaryTree h).dist (point bh g i) (point bh (p g) j) = n
  rw [FrogDistance.distance,point_label,point_label]
  exact hp g

theorem three {h b z : ℕ} (hb : 0<b) (bh : b+(z+5)≤h) (c : Index z) (leaf : Bool) :
    Forms (frame hb bh) (vertices c) (head c leaf) 3 := by
  let F := frame (z:=z) hb bh
  let u := center c
  let l := child c false
  let r := child c true
  have hp : 0<parent c := lt_of_lt_of_le (by positivity : 0<2^z) (parentRange c).1
  have hlu : l ≠ u := fun eq => by
    have he := congrArg Subtype.val eq
    change 2*parent c+0=parent c at he; omega
  have hru : r ≠ u := fun eq => by
    have he := congrArg Subtype.val eq
    change 2*parent c+1=parent c at he; omega
  have hrl : r ≠ l := fun eq => by
    have he := congrArg Subtype.val eq
    change 2*parent c+1=2*parent c+0 at he; omega
  have halfL : l.val/2=u.val := by change (2*parent c+0)/2=parent c; omega
  have halfR : r.val/2=u.val := by change (2*parent c+1)/2=parent c; omega
  have ul : u.val<l.val := by change parent c<2*parent c+0; omega
  have ur : u.val<r.val := by change parent c<2*parent c+1; omega
  have lr : l.val<r.val := by change 2*parent c+0<2*parent c+1; omega
  have toL : FrogDistance.steps u.val l.val=1 := by rw [FrogDistance.right ul,halfL,FrogDistance.self]
  have toR : FrogDistance.steps u.val r.val=1 := by rw [FrogDistance.right ur,halfR,FrogDistance.self]
  cases leaf
  · have first := merge F (single F l) (single F u) (by simpa using hlu)
      (localGeom hb bh (Or.inl (by rw [FrogDistance.symmetric]; exact toL)))
    have groups := merge F (single F r) first (by simp [hrl,hru])
      (localGeom hb bh (Or.inl (by rw [FrogDistance.symmetric]; exact toR)))
    have eq : {r}∪({l}∪{u})=vertices c := by ext x; simp [vertices,u,l,r]; tauto
    simpa only [head,Bool.false_eq_true,if_false,eq] using groups
  · have first := merge F (single F u) (single F r) (by simpa using Ne.symm hru)
      (localGeom hb bh (Or.inl toR))
    have across : FrogDistance.steps r.val l.val=2 := by rw [FrogDistance.left lr,halfR,toL]
    have groups := merge F first (single F l) (by simp [hlu,Ne.symm hrl])
      (localGeom hb bh (Or.inl across))
    have eq : ({u}∪{r})∪{l}=vertices c := by ext x; simp [vertices,u,l,r]; tauto
    simpa only [head,if_true,eq] using groups
end FrogCherry

namespace FrogCherry
open OMA.S_mo_370694 FrogBand FrogPacket FrogLabels Finset

theorem depthEven {z : ℕ} (c : Index z) : depth c % 2 = z % 2 := by
  rcases c with c | (c | c) <;> simp only [depth] <;> omega

theorem parentInj {z : ℕ} : Function.Injective (@parent z) := by
  intro c d he
  have hd : depth c = depth d := by simpa only [parentDepth] using congrArg Nat.log2 he
  have hn : number c = number d := by unfold parent at he; rw [hd] at he; omega
  rcases c with c | (c | c) <;> rcases d with d | (d | d) <;>
    simp only [depth,number] at hd hn <;> first | omega | congr 1 <;> first | exact Fin.ext hn | congr 1; exact Fin.ext hn

theorem owner {z : ℕ} {c : Index z} {v : T z} (hv : v∈vertices c) :
    (if v.val.log2%2=z%2 then v.val else v.val/2) = parent c := by
  have par := depthEven c
  simp only [vertices,mem_insert,mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · change (if (parent c).log2%2=z%2 then _ else _) = _
    rw [parentDepth,if_pos par]; rfl
  · rw [childDepth,if_neg (by omega)]
    change (2*parent c+0)/2=parent c; omega
  · rw [childDepth,if_neg (by omega)]
    change (2*parent c+1)/2=parent c; omega

theorem separate {z : ℕ} {c d : Index z} (hne : c≠d) : Disjoint (vertices c) (vertices d) := by
  intro S hc hd
  intro a ha
  exact (hne (parentInj ((owner (hc ha)).symm.trans (owner (hd ha))))).elim

def places {z : ℕ} (S : Finset (Index z)) := S.biUnion vertices

theorem placesSep {z : ℕ} {S U : Finset (Index z)} (hd : Disjoint S U) :
    Disjoint (places S) (places U) := by
  apply disjoint_left.mpr
  intro a h1 h2
  obtain ⟨c,hc,ac⟩ := mem_biUnion.mp h1
  obtain ⟨d,he,ad⟩ := mem_biUnion.mp h2
  exact disjoint_left.mp hd hc ((parentInj ((owner ac).symm.trans (owner ad))).symm ▸ he)

theorem placesUnion {z : ℕ} (S U : Finset (Index z)) :
    places (S∪U)=places S∪places U := Finset.union_biUnion

theorem covers {z : ℕ} (v : T z) : ∃ c : Index z, v∈vertices c := by
  let d := v.val.log2
  have lo : z ≤ d := (slotBounds v).2.1
  have hi : d ≤ z+5 := (slotBounds v).2.2
  have left := Nat.log2_self_le (show v.val≠0 from (slotBounds v).1.ne')
  have right := Nat.lt_log2_self (n:=v.val)
  change 2^d≤v.val at left
  change v.val<2^(d+1) at right
  have atLevel (e : ℕ) (f : Fin (2^e) → Index z) (hf : ∀ a, parent (f a)=2^e+a.val)
      (ed : d=e ∨ d=e+1) : ∃ c : Index z, v∈vertices c := by
    rcases ed with he | he
    · subst e
      rw [pow_succ (2:ℕ) d] at right
      let a : Fin (2^d) := ⟨v.val-2^d,by omega⟩
      refine ⟨f a, ?_⟩
      have eq : v=center (f a) := Subtype.ext (by
        change v.val=parent (f a); rw [hf]; dsimp [a]; omega)
      simp [vertices,eq]
    · rw [he,pow_succ (2:ℕ) e] at left
      rw [he,pow_succ (2:ℕ) (e+1),pow_succ (2:ℕ) e] at right
      let a : Fin (2^e) := ⟨v.val/2-2^e,by omega⟩
      have half : parent (f a) = v.val/2 := by rw [hf]; dsimp [a]; omega
      refine ⟨f a,?_⟩
      by_cases ev : v.val%2=0
      · have eq : v=child (f a) false := Subtype.ext (by change v.val=2*parent (f a)+0; rw [half]; omega)
        simp [vertices,eq]
      · have eq : v=child (f a) true := Subtype.ext (by change v.val=2*parent (f a)+1; rw [half]; omega)
        simp [vertices,eq]
  by_cases bot : z+4≤d
  · exact atLevel (z+4) Sum.inl (fun _ => rfl) (by omega)
  by_cases mid : z+2≤d
  · exact atLevel (z+2) (fun a => .inr (.inl a)) (fun _ => rfl) (by omega)
  · exact atLevel z (fun a => .inr (.inr a)) (fun _ => rfl) (by omega)

end FrogCherry

namespace FrogSeed
open OMA.S_mo_370694 FrogBand FrogCherry FrogPacket FrogModel Finset

variable {h b z : ℕ} {F : Frame h (Groups b) (T z)}

structure Seed (F : Frame h (Groups b) (T z)) (e : ℕ) (leaf : Bool) where
  trees : Finset (Index z)
  c : Index z
  member : c∈trees
  size : trees.card = 2^e
  forms : Forms F (places trees) (head c leaf) (3*2^e)

def Inside (p D : ℕ) (c : Index z) : Prop :=
  depth c=z+4 ∧ p*2^D ≤ parent c ∧ parent c < (p+1)*2^D

theorem halves (p D : ℕ) {c : Index z} :
    (Inside (2*p) D c ∨ Inside (2*p+1) D c) → Inside p (D+1) c := by
  simp only [Inside,pow_succ]
  rcases Nat.eq_zero_or_pos (2^D) with hx|hx <;> intro ha <;>
    rcases ha with ⟨hd,hl,hu⟩|⟨hd,hl,hu⟩ <;> exact ⟨hd,by nlinarith,by nlinarith⟩

theorem splitSep (p D : ℕ) {S U : Finset (Index z)}
    (ls : ∀ c∈S,Inside (2*p) D c) (rs : ∀ c∈U,Inside (2*p+1) D c) : Disjoint S U := by
  apply disjoint_left.mpr
  intro c h1 h2
  exact (ls c h1).2.2.not_ge (rs c h2).2.1

theorem insideDist {p D : ℕ} {c d : Index z} (hp : 0<p) (l : Inside (2*p) D c)
    (r : Inside (2*p+1) D d) (u v : Bool) :
    FrogDistance.steps (head c u).val (head d v).val = (D+u.toNat)+(D+v.toNat)+2 := by
  obtain ⟨_,cl,cr⟩ := l
  obtain ⟨_,dl,dr⟩ := r
  have scale (c : Index z) (a : Bool) : (head c a).val=parent c*2^a.toNat := by
    cases a <;> simp [head,center,child,Nat.mul_comm]
  rw [scale,scale]
  apply FrogDistance.fork p (D+u.toNat) (D+v.toNat) _ _ hp
  · rw [pow_add,←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ cl
  · rw [pow_add,←Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right cr (by positivity)
  · rw [pow_add,←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ dl
  · rw [pow_add,←Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right dr (by positivity)

structure Pool (F : Frame h (Groups b) (T z)) (D e p : ℕ) (leaf : Bool) where
  row : Fin (2^(D-e)) → Seed F e leaf
  inside : ∀ i c, c∈(row i).trees → Inside p D c
  apart : ∀ i j, i≠j → Disjoint (row i).trees (row j).trees

theorem singletonPool (hb : 0<b) (bh : b+(z+5)≤h)
    (p : ℕ) (l : 2^(z+4)≤p) (r : p<2^(z+5)) (w : Bool) :
    Nonempty (Pool (frame hb bh) 0 0 p w) := by
  have rp : p<2^(z+4)*2 := by simpa only [pow_succ (2:ℕ) (z+4)] using r
  let a : Fin (2^(z+4)) := ⟨p-2^(z+4),by omega⟩
  let c : Index z := Sum.inl a
  have idp : parent c=p := by change 2^(z+4)+(p-2^(z+4))=p; omega
  let s : Seed (frame hb bh) 0 w := ⟨{c},c,by simp,by simp,
    by simpa [places] using three hb bh c w⟩
  refine ⟨⟨fun _ => s,?_,?_⟩⟩
  · intro i d hd
    have eq : d=c := mem_singleton.mp hd
    subst d; exact ⟨rfl,by simp [idp],by simp [idp]⟩
  · intro i j ne
    exact (ne (show i=j from Fin.ext (by have hi := i.isLt; have hj := j.isLt; change i.val<1 at hi; change j.val<1 at hj; omega))).elim

noncomputable def widen {p D e : ℕ} {w : Bool} (de : e≤D)
    (A : Pool F D e (2*p) w) (B : Pool F D e (2*p+1) w) :
    Pool F (D+1) e p w := by
  let n := 2^(D-e)
  let split : (Fin n ⊕ Fin n) ≃ Fin (2^(D+1-e)) := finSumFinEquiv.trans (finCongr (by
    rw [show D+1-e=D-e+1 by omega,pow_succ]; dsimp [n]; omega))
  let row : (Fin n ⊕ Fin n) → Seed F e w := Sum.elim A.row B.row
  refine ⟨fun i => row (split.symm i),?_,?_⟩
  · intro i c hc
    cases hi : split.symm i with
    | inl a => rw [hi] at hc; exact halves p D (Or.inl (A.inside _ _ hc))
    | inr a => rw [hi] at hc; exact halves p D (Or.inr (B.inside _ _ hc))
  · intro i j hn
    have ne : split.symm i≠split.symm j := fun e => hn (split.symm.injective e)
    cases hi : split.symm i <;> cases hj : split.symm j <;> simp only [hi,hj] at ne
    · exact A.apart _ _ (fun e => ne (congrArg Sum.inl e))
    · exact splitSep p D (A.inside _) (B.inside _)
    · exact (splitSep p D (A.inside _) (B.inside _)).symm
    · exact B.apart _ _ (fun e => ne (congrArg Sum.inr e))

noncomputable def double (hb : 0<b) (bh : b+(z+5)≤h) {p D e : ℕ} {u w : Bool}
    (hp : 0<p) (dist : (D+u.toNat)+(D+w.toNat)+2=3*2^e)
    (A : Pool (frame hb bh) D e (2*p) u) (B : Pool (frame hb bh) D e (2*p+1) w) :
    Pool (frame hb bh) (D+1) (e+1) p w := by
  have dis (i j) := splitSep p D (A.inside i) (B.inside j)
  let row (i : Fin (2^(D-e))) : Seed (frame hb bh) (e+1) w :=
    ⟨(A.row i).trees∪(B.row i).trees, (B.row i).c, mem_union_right _ (B.row i).member,
      by rw [card_union_of_disjoint (dis i i),(A.row i).size,(B.row i).size,pow_succ]; omega,
      by
        rw [placesUnion]
        have geom := (insideDist hp (A.inside i _ (A.row i).member) (B.inside i _ (B.row i).member) u w).trans dist
        have joined := merge _ (A.row i).forms (B.row i).forms (placesSep (dis i i)) (localGeom hb bh (Or.inl geom))
        simpa only [show 3*2^(e+1)=3*2^e+3*2^e by rw [pow_succ]; omega] using joined⟩
  have eq : (D+1)-(e+1)=D-e := by omega
  let conv := finCongr (congrArg (2^·) eq)
  refine ⟨fun i => row (conv i),?_,?_⟩
  · intro i c hi
    rcases mem_union.mp hi with hc|hc
    · exact halves p D (Or.inl (A.inside _ _ hc))
    · exact halves p D (Or.inr (B.inside _ _ hc))
  · intro i j hn
    have ne : conv i≠conv j := fun e => hn (conv.injective e)
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨A.apart _ _ ne,dis _ _⟩,
      disjoint_union_right.mpr ⟨(dis _ _).symm,B.apart _ _ ne⟩⟩
end FrogSeed

/- Dyadically aligned blocks of bottom cherries supply disjoint seeds.
When two equal packets merge, their hosts lie in the two halves of the current
block. Its depth is chosen so their distance equals the moving packet's mass.
At other depths the independent pools in the two halves are simply combined. -/

namespace FrogSeed
open OMA.S_mo_370694 FrogBand FrogCherry FrogModel

def need : ℕ → Bool → ℕ
  | 0, _ => 0
  | 1, _ => 1
  | e+2, w => 3*2^e-w.toNat

theorem needGrow (e : ℕ) (w : Bool) : need e w < need (e+1) w := by
  obtain _|_|e := e
  · cases w <;> decide
  · cases w <;> decide
  · have pos : 0<2^e := by positivity
    change 3*2^e-w.toNat<3*2^(e+1)-w.toNat
    rw [pow_succ]; have le : w.toNat≤1 := by cases w <;> decide
    omega

theorem needBound (e : ℕ) (w : Bool) : e≤need e w := by
  induction e with
  | zero => exact Nat.zero_le _
  | succ e ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (needGrow e w))

theorem makePool {h b z : ℕ} (hb : 0<b) (bh : b+(z+5)≤h) (D e p : ℕ) (w : Bool)
    (en : need e w≤D) (lo : 2^(z+4)≤p*2^D) (hi : (p+1)*2^D≤2^(z+5)) :
    Nonempty (Pool (frame hb bh) D e p w) := by
  induction D generalizing e p w with
  | zero =>
    have ee := needBound e w
    have ez : e=0 := by omega
    subst e
    exact singletonPool hb bh p (by simpa using lo) (by simpa using hi) w
  | succ D ih =>
    have leftEq : (2*p)*2^D=p*2^(D+1) := by rw [pow_succ]; ring
    have rightEq : ((2*p+1)+1)*2^D=(p+1)*2^(D+1) := by rw [pow_succ]; ring
    have low : 2^(z+4)≤(2*p)*2^D := leftEq.symm ▸ lo
    have up : ((2*p+1)+1)*2^D≤2^(z+5) := rightEq.symm ▸ hi
    have mid : (2*p+1)*2^D≤2^(z+5) := (Nat.mul_le_mul_right _ (by omega : 2*p+1≤2*p+1+1)).trans up
    have mid' : 2^(z+4)≤(2*p+1)*2^D := low.trans (Nat.mul_le_mul_right _ (by omega))
    have pp : 0<p := by by_contra! hz; simp [Nat.le_zero.mp hz] at lo
    by_cases smaller : need e w≤D
    · obtain ⟨A⟩ := ih e (2*p) w smaller low mid
      obtain ⟨B⟩ := ih e (2*p+1) w smaller mid' up
      exact ⟨widen ((needBound e w).trans smaller) A B⟩
    · have fixed : D+1=need e w := by omega
      cases e with
      | zero => simp [need] at smaller
      | succ e =>
        cases e with
        | zero =>
          have D0 : D=0 := by simpa [need] using fixed
          obtain ⟨A⟩ := ih 0 (2*p) (!w) (by simp [need]) low mid
          obtain ⟨B⟩ := ih 0 (2*p+1) w (by simp [need]) mid' up
          exact ⟨double hb bh pp (by subst D; cases w <;> decide) A B⟩
        | succ e =>
          have less : need (e+1) w≤D := by have := needGrow (e+1) w; omega
          obtain ⟨A⟩ := ih (e+1) (2*p) w less low mid
          obtain ⟨B⟩ := ih (e+1) (2*p+1) w less mid' up
          have length : (D+w.toNat)+(D+w.toNat)+2=3*2^(e+1) := by
            have positive : 0<2^e := by positivity
            cases w <;> simp only [need,Bool.toNat,pow_succ] at fixed ⊢ <;> omega
          exact ⟨double hb bh pp length A B⟩
end FrogSeed

namespace FrogSeed
open OMA.S_mo_370694 FrogBand FrogCherry FrogModel Finset

theorem needPow (e : ℕ) (w : Bool) : need e w≤2^e := by
  obtain _|_|e := e
  · cases w <;> decide
  · cases w <;> decide
  · simp only [need,pow_succ]; omega

theorem select {h b z : ℕ} (hb : 0<b) (bh : b+(z+5)≤h) (e M : ℕ) (w : Fin M → Bool)
    (enough : ∀ f, need e f≤z+3) (cap : 2^e*M≤8*2^z) :
    ∃ s : (i : Fin M) → Seed (frame hb bh) e (w i),
      (∀ i j, i≠j → Disjoint (s i).trees (s j).trees) ∧
      (∀ i c, c∈(s i).trees → depth c=z+4) := by
  have bound : e≤z+3 := (needBound e false).trans (enough false)
  have le : M≤2^(z+3-e) := by
    apply Nat.le_of_mul_le_mul_left (c:=2^e) _ (Nat.two_pow_pos e)
    rw [←pow_add,show e+(z+3-e)=z+3 by omega,pow_add]
    simpa [Nat.mul_comm] using cap
  let index (i : Fin M) : Fin (2^(z+3-e)) := ⟨i.val,i.isLt.trans_le le⟩
  have inj : Function.Injective index := fun i j he => Fin.ext (congrArg (fun a : Fin (2^(z+3-e)) => a.val) he)
  obtain ⟨A⟩ := makePool hb bh (z+3) e 2 false (enough false)
    (by rw [show z+4=z+3+1 by omega,pow_succ]; omega)
    (by rw [show z+5=z+3+2 by omega,pow_add (2:ℕ) (z+3) 2]; omega)
  obtain ⟨B⟩ := makePool hb bh (z+3) e 3 true (enough true)
    (by rw [show z+4=z+3+1 by omega,pow_succ]; omega)
    (by rw [show z+5=z+3+2 by omega,pow_add (2:ℕ) (z+3) 2]; omega)
  let get (v : Bool) (i : Fin M) : Seed (frame hb bh) e v :=
    match v with | false => A.row (index i) | true => B.row (index i)
  have apart (vi vj : Bool) (i j : Fin M) (hn : i≠j) :
      Disjoint (get vi i).trees (get vj j).trees := by
    have ne : index i≠index j := fun he => hn (inj he)
    cases vi <;> cases vj
    · exact A.apart _ _ ne
    · exact splitSep 1 (z+3) (A.inside _) (B.inside _)
    · exact (splitSep 1 (z+3) (A.inside _) (B.inside _)).symm
    · exact B.apart _ _ ne
  have bottom (v : Bool) (i : Fin M) (c : Index z) (hc : c∈(get v i).trees) : depth c=z+4 := by
    cases v
    · exact (A.inside _ _ hc).1
    · exact (B.inside _ _ hc).1
  exact ⟨fun i => get (w i) i,fun i j hn => apart _ _ i j hn,fun i c hc => bottom _ i c hc⟩
end FrogSeed

/- After a seed is large enough, its mass exceeds twice the height
of the local template. Successive jumps can then reach a fresh cherry of any
type by choosing the host parity and permuting the copies. The parity recursion
works backward from the required terminal depth. -/
namespace FrogChain
open OMA.S_mo_370694 FrogBand FrogCherry FrogPacket FrogModel Finset

def want (i t p : ℕ) : ℕ := match t with
  | 0 => p%2
  | t+1 => (want (i+1) t p + 3*i)%2

theorem wantLt (i t p : ℕ) : want i t p<2 := by cases t <;> exact Nat.mod_lt _ (by decide)

def leafFor (d p : ℕ) : Bool := decide (d%2≠p%2)

theorem selected (d p : ℕ) : (d+(leafFor d p).toNat)%2=p%2 := by
  by_cases he : d%2=p%2 <;> simp [leafFor,he] <;> omega

theorem extend {h b z m : ℕ} (hb : 0<b) (bh : b+(z+5)≤h) {S : Finset (Index z)}
    {i : T z} (start : Forms (frame hb bh) (places S) i (3*m))
    (c : Index z) (w : Bool) (new : c∉S)
    (low : 2*(z+5)+2≤3*m) (high : 3*m≤b+(z+5)) (deep : 3<b+z)
    (par : i.val.log2%2=((head c w).val.log2+3*m)%2) :
    Forms (frame hb bh) (places (S∪{c})) (head c w) (3*(m+1)) := by
  have a := (slotBounds i).2
  have j := (slotBounds (head c w)).2
  have route : Cross b i.val (head c w).val (3*m) := by
    unfold Cross
    exact ⟨by omega,by omega,by omega⟩
  have one : Forms (frame hb bh) (places {c}) (head c w) 3 := by simpa [places] using three hb bh c w
  rw [placesUnion]
  convert merge _ start one (placesSep (by simpa using new)) (localGeom hb bh (Or.inr route)) using 1 <;> omega

theorem build {h b z : ℕ} (hb : 0<b) (bh : b+(z+5)≤h) (deep : 3<b+z)
    (rest : List (Index z)) (terminal : Index z) (w : Bool) (m : ℕ) (S : Finset (Index z)) (i : T z)
    (nodup : rest.Nodup) (fresh : ∀ c∈rest, c∉S) (term : terminal∉S) (unused : terminal∉rest)
    (start : Forms (frame hb bh) (places S) i (3*m)) (low : 2*(z+5)+2≤3*m)
    (high : 3*(m+rest.length+1)≤b+(z+5))
    (par : i.val.log2%2=want m (rest.length+1) (head terminal w).val.log2) :
    Forms (frame hb bh) (places (S∪rest.toFinset∪{terminal})) (head terminal w) (3*(m+rest.length+1)) := by
  induction rest generalizing m S i with
  | nil =>
    simp only [List.length_nil,Nat.add_zero,List.toFinset_nil,union_empty] at *
    exact extend hb bh start terminal w term low (by omega) deep (by simp only [want] at par; omega)
  | cons c cs ih =>
    have nol := List.nodup_cons.mp nodup
    have nc := fresh c (by simp)
    have nt : terminal≠c := by intro e; exact unused (by simp [e])
    let p := want (m+1) (cs.length+1) (head terminal w).val.log2
    let v := leafFor (depth c) p
    have ep : (head c v).val.log2%2=p := by
      rw [headDepth,selected,Nat.mod_eq_of_lt (wantLt ..)]
    have parity : i.val.log2%2=((head c v).val.log2+3*m)%2 := by
      change i.val.log2%2=(p+3*m)%2 at par
      omega
    have move := extend hb bh start c v nc low (by simp only [List.length_cons] at high; omega) deep parity
    have endrun := ih (m+1) (S∪{c}) (head c v) nol.2 (by
      intro a ha
      have hs := fresh a (List.mem_cons_of_mem _ ha)
      have ne : a≠c := fun e => nol.1 (e ▸ ha)
      simp [hs,ne]) (by simp [term,nt]) (fun he => unused (List.mem_cons_of_mem _ he)) move
      (by omega) (by simp only [List.length_cons] at high; omega) ep
    have sets : S∪(c::cs).toFinset∪{terminal} = (S∪{c})∪cs.toFinset∪{terminal} := by
      ext a; simp <;> tauto
    simpa only [sets,List.length_cons,show m+(cs.length+1)+1=m+1+cs.length+1 by omega] using endrun
end FrogChain

namespace FrogCherry
open FrogBand Finset

def eligible {z : ℕ} (d : ℕ) (B : Finset (Index z)) :=
  (univ.filter (fun c : Index z => depth c=d ∨ depth c+1=d)) \ B

theorem room {z d : ℕ} (B : Finset (Index z)) (bot : ∀ c∈B, depth c=z+4)
    (small : B.card≤8*2^z) (lo : z≤d) (hi : d≤z+5) : 2^z≤(eligible d B).card := by
  classical
  have tier (e : ℕ) (f : Fin (2^e) ↪ Index z) (he : ∀ a,depth (f a)=e)
      (atD : e=d ∨ e+1=d) :
      let A := univ.map f
      A \ B ⊆ eligible d B := by
    dsimp only
    intro c hc
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hc
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simpa [he] using atD⟩,hn⟩
  have freeTier (e : ℕ) (f : Fin (2^e) ↪ Index z) (he : ∀ a,depth (f a)=e)
      (atD : e=d ∨ e+1=d) (ne : e≠z+4) : 2^e≤(eligible d B).card := by
    have dis : Disjoint (univ.map f) B := by
      apply disjoint_left.mpr
      intro a h1 h2; obtain ⟨i,_,rfl⟩ := mem_map.mp h1
      exact ne ((he i).symm.trans (bot _ h2))
    have le := card_le_card (tier e f he atD)
    simpa [sdiff_eq_self_of_disjoint dis] using le
  by_cases hb : z+4≤d
  · let f : Fin (2^(z+4)) ↪ Index z := ⟨Sum.inl,Sum.inl_injective⟩
    have lower := card_le_card (tier (z+4) f (fun _ => rfl) (by omega))
    have count := le_card_sdiff B (univ.map f)
    have eq : (univ.map f).card=2^z*16 := by simp [pow_add]
    rw [eq] at count
    omega
  by_cases hm : z+2≤d
  · let f : Fin (2^(z+2)) ↪ Index z := ⟨fun a => Sum.inr (Sum.inl a),Sum.inr_injective.comp Sum.inl_injective⟩
    have lower := freeTier (z+2) f (fun _ => rfl) (by omega) (by omega)
    rw [pow_add] at lower; omega
  · let f : Fin (2^z) ↪ Index z := ⟨fun a => Sum.inr (Sum.inr a),Sum.inr_injective.comp Sum.inr_injective⟩
    exact freeTier z f (fun _ => rfl) (by omega) (by omega)
end FrogCherry

namespace FrogPacket
open OMA.S_mo_370694 FrogModel Finset
variable {h : ℕ} {G T I : Type} [Fintype G] [DecidableEq T] [DecidableEq I]

def cleared (b : Option T → ℕ) (S : Finset T) (mass : ℕ) : Option T → ℕ
  | none => b none+mass
  | some i => if i∈S then 0 else b (some i)

theorem harvest (F : Frame h G T) (base : Vertex h → ℕ) (hr : 0<base F.root)
    (b : Option T → ℕ) (S : I → Finset T) (t : I → T) (n : I → ℕ)
    (forms : ∀ i, Forms F (S i) (t i) (n i)) (apart : ∀ i j, i≠j → Disjoint (S i) (S j))
    (lengths : ∀ i g, (binaryTree h).dist (F.site (g,t i)) F.root=n i)
    (one : ∀ i v, v∈S i → b (some v)=1) (is : Finset I) :
    Relation.ReflTransGen (Move h) (paint F base b) (paint F base (cleared b (is.biUnion S) (∑ i∈is,n i))) := by
  induction is using Finset.induction_on with
  | empty =>
    have e : cleared b ∅ 0=b := by funext a; cases a <;> simp [cleared]
    simpa [e] using (Relation.ReflTransGen.refl : Relation.ReflTransGen (Move h) (paint F base b) (paint F base b))
  | insert i is hi ih =>
    let U := is.biUnion S
    let m := ∑ j∈is,n j
    let c := cleared b U m
    have free : Disjoint (S i) U := by
      apply disjoint_left.mpr
      intro a ha he
      obtain ⟨j,hj,ha'⟩ := mem_biUnion.mp he
      exact disjoint_left.mp (apart i j (by rintro rfl; contradiction)) ha ha'
    obtain ⟨ht,hp,make⟩ := forms i
    have build := make base c (by
      intro a ha
      have ex : a∉U := fun he => disjoint_left.mp free ha he
      simp [c,cleared,ex,one i a ha])
    let d := joined c (S i) (t i) (n i)
    have pile : d (some (t i))=n i := by simp [d,joined,ht]
    have drop := toRoot F base d (t i) (by omega) hr (fun g => (lengths i g).trans pile.symm)
    have e : update d (t i) none=cleared b ((insert i is).biUnion S) (∑ j∈insert i is,n j) := by
      funext a
      cases a with
      | none => simp [update,d,c,joined,cleared,ht,m,sum_insert hi,pile,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
      | some a =>
        by_cases et : a=t i
        · subst a; simp [update,cleared,ht]
        by_cases us : a∈S i <;> by_cases uu : a∈U <;>
          simp [update,d,c,joined,cleared,et,us,U] at *
    rw [e] at drop
    exact (ih.trans build).trans drop
end FrogPacket

namespace FrogAllocation
open Finset
variable {C I : Type} [DecidableEq C] [DecidableEq I] [Fintype C] [Fintype I]

theorem chooseDistinct (n : ℕ) (sets : Fin n → Finset C) (enough : ∀ i, n≤(sets i).card) :
    ∃ f : Fin n → C, Function.Injective f ∧ ∀ i, f i∈sets i := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    have ht := enough 0
    obtain ⟨c,hc⟩ := card_pos.mp (show 0<(sets 0).card by omega)
    let rest (i : Fin n) := (sets i.succ).erase c
    obtain ⟨g,inj,mem⟩ := ih rest (by
      intro i
      have he := enough i.succ
      by_cases hv : c∈sets i.succ
      · simp only [rest,card_erase_of_mem hv]; omega
      · simpa [rest,erase_eq_of_notMem hv] using le_trans (Nat.le_succ _) he)
    refine ⟨Fin.cons c g,?_,?_⟩
    · refine Fin.cons_injective_of_injective ?_ inj
      rintro ⟨a,ha⟩
      exact (mem_erase.mp (mem a)).1 ha
    · intro i; exact Fin.cases (by simpa using hc) (fun j => by simpa using (mem_erase.mp (mem j)).2) i

theorem divide (used : I → Finset C) (n : I → ℕ) (apart : ∀ i j, i≠j → Disjoint (used i) (used j))
    (amount : (∑ i,((used i).card+n i)) = Fintype.card C) :
    ∃ rest : I → List C,
      (∀ i, (rest i).Nodup ∧ (rest i).length=n i) ∧
      (∀ i j c, c∈rest i → c∉used j) ∧
      (∀ i j, i≠j → Disjoint (rest i).toFinset (rest j).toFinset) ∧
      (∀ c, ∃ i, c∈used i ∨ c∈rest i) := by
  classical
  let U := univ.biUnion used
  let free := univ \ U
  have size : U.card=∑ i,(used i).card := card_biUnion (fun _ _ _ _ ne => apart _ _ ne)
  have eqc : Fintype.card (Σ i, Fin (n i)) = Fintype.card (↥free) := by
    simp only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe]
    change _=(univ \ U).card
    rw [card_sdiff_of_subset (subset_univ U),card_univ,size]
    rw [Finset.sum_add_distrib] at amount; omega
  let bij := Fintype.equivOfCardEq eqc
  let get (i : I) (j : Fin (n i)) : C := (bij ⟨i,j⟩).val
  let rest (i : I) := List.ofFn (get i)
  have unique {i j : I} {a : Fin (n i)} {b : Fin (n j)} (he : get i a=get j b) :
      (⟨i,a⟩ : Σ i, Fin (n i))=⟨j,b⟩ := bij.injective (Subtype.ext he)
  refine ⟨rest,?_,?_,?_,?_⟩
  · intro i
    refine ⟨List.nodup_ofFn_ofInjective (fun a b he => ?_),List.length_ofFn⟩
    exact eq_of_heq (Sigma.mk.inj (unique he)).2
  · intro i j c hc hj
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hc
    have hfree := (bij ⟨i,a⟩).property
    exact (mem_sdiff.mp hfree).2 (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)
  · intro i j ne
    apply disjoint_left.mpr
    intro c hi hj
    obtain ⟨a,ha⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hi)
    obtain ⟨b,hb⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hj)
    exact ne (congrArg Sigma.fst (unique (ha.trans hb.symm)))
  · intro c
    by_cases yes : c∈U
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp yes
      exact ⟨i,Or.inl hi⟩
    · let v : ↥free := ⟨c,mem_sdiff.mpr ⟨mem_univ _,yes⟩⟩
      obtain ⟨⟨i,j⟩,hj⟩ := bij.surjective v
      exact ⟨i,Or.inr (List.mem_ofFn.mpr ⟨j,congrArg Subtype.val hj⟩)⟩
end FrogAllocation

/- Choose disjoint seeds, reserve a fresh terminal at each required
depth, and distribute every remaining cherry among the intermediate positions.
Each chain of k cherries finishes at depth 3k with mass 3k and jumps to the
global root. Together the chains exhaust the six bottom levels. -/
namespace FrogStrip
open OMA.S_mo_370694 FrogBand FrogPacket FrogModel FrogCherry FrogSeed FrogChain FrogAllocation Finset

theorem strip {h b z : ℕ} (hb : 0<b) (bh : b+(z+5)≤h) (deep : 3<b+z)
    (e M : ℕ) (k : Fin M → ℕ) (enough : ∀ f, need e f≤z+3) (cap : 2^e*M≤8*2^z)
    (num : M≤2^z) (seedLow : 2*(z+5)+2≤3*2^e) (growth : ∀ i, 2^e<k i)
    (terminalRange : ∀ i, b+z≤3*k i ∧ 3*k i≤b+(z+5)) (count : ∑ i,k i=21*2^z) :
    Relation.ReflTransGen (Move h) (core h (b+(z+5))) (core h (b+z-1)) := by
  classical
  let s := 2^e
  let F := frame (z:=z) hb bh
  let d (i : Fin M) := 3*k i-b
  let w (i : Fin M) := leafFor (z+4) (want s (k i-s) (d i))
  obtain ⟨seed,sep,bot⟩ := select hb bh e M w enough cap
  let A (i : Fin M) := (seed i).trees
  let B := univ.biUnion A
  have bmem {c : Index z} (hc : c∈B) : depth c=z+4 := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hc
    exact bot i c hi
  have bsize : B.card=s*M := by
    have eq := card_biUnion (s:=univ) (t:=A) (fun _ _ _ _ ne => sep _ _ ne)
    simpa [B,A,(fun i => (seed i).size),s,Nat.mul_comm] using eq
  have room' (i : Fin M) : M≤(eligible (d i) B).card := by
    have depthR := terminalRange i
    exact num.trans (room B (fun _ hc => bmem hc) (by simpa only [bsize,s] using cap)
      (by dsimp [d]; omega) (by dsimp [d]; omega))
  obtain ⟨t,inj,allowed⟩ := chooseDistinct M (fun i => eligible (d i) B) room'
  have out (i j : Fin M) : t i∉A j := by
    intro hv
    exact (mem_sdiff.mp (allowed i)).2 (mem_biUnion.mpr ⟨j,mem_univ _,hv⟩)
  let tw (i : Fin M) := leafFor (depth (t i)) (d i)
  have level (i : Fin M) : (head (t i) (tw i)).val.log2=d i := by
    have ht := (mem_filter.mp (mem_sdiff.mp (allowed i)).1).2
    rw [headDepth]
    rcases ht with he|he
    · simp [tw,leafFor,he]
    · have ne : depth (t i)%2 ≠ d i%2 := by omega
      simp [tw,leafFor,ne,he]
  let used (i : Fin M) := A i∪{t i}
  let n (i : Fin M) := k i-s-1
  have uSize (i) : (used i).card=s+1 := by
    change (A i ∪ {t i}).card=s+1
    rw [card_union_of_disjoint (by simpa using out i i),card_singleton]; exact congrArg (·+1) (seed i).size
  have uSep (i j) (ne : i≠j) : Disjoint (used i) (used j) := by
    have tne : t i≠t j := fun h => ne (inj h)
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨sep _ _ ne,by simpa using out j i⟩,
      disjoint_union_right.mpr ⟨by simpa using out i j,by simpa using tne⟩⟩
  have total : (∑ i, ((used i).card+n i))=Fintype.card (Index z) := by
    calc
      _ = ∑ i,k i := by
        apply sum_congr rfl; intro i _
        have hi := growth i
        rw [uSize]; dsimp [n,s]; omega
      _ = 21*2^z := count
      _ = _ := by simp [Fintype.card_sum,Index,pow_add] <;> ring
  obtain ⟨cs,csSize,csFree,csSep,coverage⟩ := divide used n uSep total
  let subset (i : Fin M) := A i∪(cs i).toFinset∪{t i}
  have member (i : Fin M) (c : Index z) : c∈subset i ↔ c∈used i ∨ c∈cs i := by
    simp [subset,used] <;> tauto
  have chains (i : Fin M) : Forms F (places (subset i)) (head (t i) (tw i)) (3*k i) := by
    have bigger := growth i
    change s<k i at bigger
    have len : s+(cs i).length+1=k i := by rw [(csSize i).2]; dsimp [n]; omega
    have ini : (head (seed i).c (w i)).val.log2%2=want s ((cs i).length+1) (head (t i) (tw i)).val.log2 := by
      rw [headDepth,bot i _ (seed i).member,level,show (cs i).length+1=k i-s by omega]
      exact (selected _ _).trans (Nat.mod_eq_of_lt (wantLt ..))
    have run := build hb bh deep (cs i) (t i) (tw i) s (A i) _ (csSize i).1
      (fun c hc ha => csFree i i c hc (mem_union_left _ ha)) (out i i)
      (fun hc => csFree i i _ hc (mem_union_right _ (mem_singleton_self _)))
      (seed i).forms seedLow (by rw [len]; exact (terminalRange i).2) ini
    simpa only [len] using run
  have dis (i j : Fin M) (ne : i≠j) : Disjoint (places (subset i)) (places (subset j)) := by
    apply placesSep
    apply disjoint_left.mpr
    intro c ha hb'
    rcases (member i c).mp ha with a|a <;> rcases (member j c).mp hb' with b'|b'
    · exact disjoint_left.mp (uSep i j ne) a b'
    · exact csFree _ _ _ b' a
    · exact csFree _ _ _ a b'
    · exact disjoint_left.mp (csSep i j ne) (List.mem_toFinset.mpr a) (List.mem_toFinset.mpr b')
  have all (v : T z) : v∈univ.biUnion (fun i => places (subset i)) := by
    obtain ⟨c,hc⟩ := covers v
    obtain ⟨i,hi⟩ := coverage c
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨c,(member i c).mpr hi,hc⟩⟩
  let base := core h (b+(z+5))
  let initial : Option (T z) → ℕ := view (FrogCheck.start (z+5))
  have initialOne (v : T z) : initial (some v)=1 := by
    change (FrogCheck.start (z+5)).read v.val=1
    simp [FrogCheck.start,FrogCheck.read_put _ _ _ _ _ (Nat.two_pow_pos _) v.property.2,(slotBounds v).1.ne',FrogCheck.Table.read]
  have run := harvest F base (by simp [base,F,frame,core,root]) initial _ _ _ chains dis (by
    intro i g
    change (binaryTree h).dist (point bh g (head (t i) (tw i))) (root h) = 3*k i
    rw [rootLength,level]
    have l := (terminalRange i).1
    dsimp [d]; omega) (fun _ v _ => initialOne v) univ
  let amount := 2^(z+5+1)-2^z
  let tab := FrogCheck.Table.putAux (z+5+1) (.uniform 0) 0 amount
  have readTab (a : ℕ) (ha : a<2^(z+5+1)) :
      tab.read a=if a=0 then amount else 0 := by
    simp only [tab,FrogCheck.read_put _ _ _ _ _ (Nat.two_pow_pos _) ha,FrogCheck.Table.read]
  have finalTab : FrogCheck.finished z (z+5) tab=true := by
    simp only [FrogCheck.finished,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range]
    refine ⟨by simp [readTab 0 (Nat.two_pow_pos _),amount],?_⟩
    intro j hj
    have hp : 0<2^z := by positivity
    rw [readTab _ (by omega),if_neg (by omega)]
  have eq : cleared initial (univ.biUnion fun i => places (subset i)) (∑ i : Fin M,3*k i)=view tab := by
    funext u
    cases u with
    | none =>
      have sum : (∑ i,3*k i)=3*(21*2^z) := by rw [←Finset.mul_sum,count]
      change (FrogCheck.start (z+5)).read 0 + _ = tab.read 0
      rw [readTab 0 (Nat.two_pow_pos _),if_pos rfl,sum]
      simp [FrogCheck.start,FrogCheck.read_put _ _ _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _),amount,pow_add]
      omega
    | some v =>
      change (if v∈_ then 0 else _) = tab.read v.val
      rw [if_pos (all v),readTab _ v.property.2,if_neg (slotBounds v).1.ne']
  rw [eq] at run
  exact (beginBand (z:=z) hb bh) ▸ (endBand hb bh (by omega : z≤z+5) tab finalTab) ▸ run
end FrogStrip

/- For large height t, let q be the integer part of t/3. The
terminal depths 3q and 3(q-1) lie in the bottom six levels. Choose a power-of-two
seed size and split all cherries into chains of q or q-1, subject to the supply
of seeds and terminals. -/

-- Reduction of the root-gathering problem to a bounded core and a six-level strip.
-- Credit: @Chihiro-g

namespace FrogStrip
open OMA.S_mo_370694 FrogBand FrogSeed Finset

theorem byCounts {h t e z x y : ℕ} (th : t≤h) (ht : z+5<t) (deep : 9≤t)
    (need : ∀ f, FrogSeed.need e f≤z+3) (lower : 2*(z+5)+2≤3*2^e)
    (growth : 2^e<t/3-1) (count : t/3*x+(t/3-1)*y=21*2^z)
    (num : x+y≤2^z) (cap : 2^e*(x+y)≤8*2^z) :
    Relation.ReflTransGen (Move h) (core h t) (core h (t-6)) := by
  let b := t-(z+5)
  have fit : b+(z+5)=t := by dsimp [b]; omega
  let len : Fin x ⊕ Fin y → ℕ := Sum.elim (fun _ => t/3) (fun _ => t/3-1)
  let k (i : Fin (x+y)) := len (finSumFinEquiv.symm i)
  have kg (i) : 2^e<k i := by
    dsimp only [k]
    cases finSumFinEquiv.symm i <;> dsimp [len] <;> omega
  have rng (i) : b+z≤3*k i ∧ 3*k i≤b+(z+5) := by
    dsimp only [k]
    cases finSumFinEquiv.symm i <;> dsimp [len] <;> omega
  have tot : (∑ i,k i)=21*2^z := by
    calc
      _ = ∑ i : Fin x ⊕ Fin y, len i := Equiv.sum_comp finSumFinEquiv.symm len
      _ = _ := by simpa [Fintype.sum_sum_type,len,Nat.mul_comm] using count
  have run := strip (show 0<b by omega) (show b+(z+5)≤h by omega) (by omega) e (x+y) k need cap num lower kg rng tot
  simpa only [fit,show b+z-1=t-6 by omega] using run

theorem uniform {h t : ℕ} (th : t≤h) (ht : 129≤t) :
    Relation.ReflTransGen (Move h) (core h t) (core h (t-6)) := by
  obtain ⟨e,x,y,params⟩ := OMA.R_mo_370694_R1.parameters t ht
  dsimp only at params
  obtain ⟨large,fit,low,grow,cnt,num,cap⟩ := params
  let z := 2^e+3-5
  have zz : z+5=2^e+3 := by dsimp [z]; omega
  exact byCounts (z:=z) th (by omega) (by omega) (fun f => (needPow e f).trans (by dsimp [z]; omega))
    (by omega) grow cnt num cap
end FrogStrip

/- For heights 63 through 128, the same construction uses the
explicit parameters below. Each line checks the size and capacity inequalities. -/

open OMA.S_mo_370694

theorem OMA.solution : OMA.R_mo_370694_R1.H2 := by
  intro h k kh hk
  exact FrogStrip.uniform kh hk
