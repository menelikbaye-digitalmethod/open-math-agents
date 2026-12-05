import OMAReductions.R_Arxiv_2605_02731_dean_conjecture_R1_H3_R1

-- Ported from proofs/Arxiv.2605.02731.dean_conjecture.variants.six_le.R1.H1.R1.H2.R1.H2.lean of this repository,
-- written by @aliuyar1234 (pull request #44425).
-- That step and this one have the same statement. Changed here: the import line, this note,
-- the name of the statement in the final theorem, and the renamings listed below.
-- DeanPorted.EvenGoal restates OMA.R_Arxiv_2605_02731_dean_conjecture_variants_six_le_R1_H1_R1.H2 (2 places), which is not imported here.

def DeanPorted.EvenGoal : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ},
    8 ≤ k → Even k → ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → k ≤ G.minDegree → ∃ m ∈ G.cycleLengths, k ∣ m
/-! The even case of Dean’s conjecture from the rooted path theorem. -/
namespace DeanPolygons
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

def PathIn (G : SimpleGraph V) (S : Set V) (x y : V) (n : ℕ) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ p.length = n ∧ ∀ v ∈ p.support, v ∈ S

def JoinAt (S T : Set V) (v : V) : Prop := ∀ z ∈ S, z ∈ T → z = v

private theorem edge_path {S : Set V} {x y : V} (h : G.Adj x y) (hx : x ∈ S) (hy : y ∈ S) :
    PathIn G S x y 1 := by
  refine ⟨.cons h .nil, Walk.IsPath.cons Walk.IsPath.nil (by simpa using h.ne), rfl, ?_⟩
  intro v hv
  simp at hv
  rcases hv with rfl | rfl <;> assumption

theorem join_paths {S T : Set V} {x y z : V} {n m : ℕ}
    (p : PathIn G S x y n) (q : PathIn G T y z m) (h : JoinAt S T y) :
    PathIn G (S ∪ T) x z (n+m) := by
  rcases p with ⟨p, hp, rfl, hs⟩
  rcases q with ⟨q, hq, rfl, ht⟩
  refine ⟨p.append q, ?_, Walk.length_append _ _, ?_⟩
  · rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
    refine ⟨hp.support_nodup, hq.support_nodup.tail, List.disjoint_left.mpr ?_⟩
    intro v hv hw
    have eq := h v (hs v hv) (ht v (List.mem_of_mem_tail hw))
    subst v
    have head : q.support = y :: q.support.tail := by cases q <;> rfl
    have nd := hq.support_nodup
    rw [head, List.nodup_cons] at nd
    exact nd.1 hw
  · intro v hv
    rw [Walk.support_append, List.mem_append] at hv
    exact hv.elim (fun hv => Or.inl (hs v hv)) (fun hv => Or.inr (ht v (List.mem_of_mem_tail hv)))

inductive Polygon (G : SimpleGraph V) : ℕ → V → V → Set V → ℕ → Prop
  | edge (d) {x y} (adj : G.Adj x y) : Polygon G d x y {x,y} 0
  | triangle {x u y S T s t} (base : G.Adj x y)
      (left : Polygon G 1 x u S s) (right : Polygon G 1 u y T t) (join : JoinAt S T u) :
      Polygon G 1 x y (S ∪ T) (s+t+1)
  | quadrangle {x u v y S T U s t r} (base : G.Adj x y)
      (left : Polygon G 2 x u S s) (middle : Polygon G 2 u v T t)
      (right : Polygon G 2 v y U r) (first : JoinAt S T u) (second : JoinAt (S ∪ T) U v) :
      Polygon G 2 x y ((S ∪ T) ∪ U) (s+t+r+1)

theorem Polygon.ends {d x y S n} (p : Polygon G d x y S n) : x ∈ S ∧ y ∈ S := by
  induction p with
  | edge => simp
  | triangle _ _ _ _ hl hr => exact ⟨Or.inl hl.1, Or.inr hr.2⟩
  | quadrangle _ _ _ _ _ _ hl _ hr => exact ⟨Or.inl (Or.inl hl.1), Or.inr hr.2⟩

private theorem split_index {i s t : ℕ} (hi : i ≤ s+t) :
    ∃ a ≤ s, ∃ b ≤ t, i = a+b := by
  refine ⟨min i s, Nat.min_le_right _ _, i-min i s, ?_, ?_⟩ <;> omega

theorem Polygon.paths {d x y S n} (p : Polygon G d x y S n) :
    ∀ i ≤ n, PathIn G S x y (1+d*i) := by
  induction p with
  | edge d h =>
    intro i hi
    have : i = 0 := by omega
    simpa [this] using edge_path h (by simp : _ ∈ ({_,_} : Set V)) (by simp)
  | triangle h l r j il ir =>
    intro i hi
    cases i with
    | zero => simpa using edge_path h (Or.inl l.ends.1) (Or.inr r.ends.2)
    | succ i =>
      obtain ⟨a, ha, b, hb, eq⟩ := split_index (Nat.le_of_succ_le_succ hi)
      convert join_paths (il a ha) (ir b hb) j using 1
      omega
  | quadrangle h l m r j j' il im ir =>
    intro i hi
    cases i with
    | zero => simpa using edge_path h (Or.inl (Or.inl l.ends.1)) (Or.inr r.ends.2)
    | succ i =>
      obtain ⟨w, hw, c, hc, eq⟩ := split_index (Nat.le_of_succ_le_succ hi)
      obtain ⟨a, ha, b, hb, eq'⟩ := split_index hw
      convert join_paths (join_paths (il a ha) (im b hb) j) (ir c hc) j' using 1
      omega

end DeanPolygons

namespace DeanPolygons
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

def vertexSet (f : ℕ → V) (n : ℕ) : Set V := {v | ∃ i < n, f i = v}

structure BoundaryOrder (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) : Prop where
  size : 2 ≤ n
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  step : ∀ i, i+1 < n → G.Adj (f i) (f (i+1))
  close : G.Adj (f (n-1)) (f 0)

theorem PathIn.enlarge {S T : Set V} {a b l} (p : PathIn G S a b l) (sub : S ⊆ T) :
    PathIn G T a b l := by
  obtain ⟨w,hw,hl,hs⟩ := p
  exact ⟨w,hw,hl,fun v hv => sub (hs v hv)⟩

theorem PathIn.rev {S : Set V} {a b l} (p : PathIn G S a b l) : PathIn G S b a l := by
  obtain ⟨w,hw,hl,hs⟩ := p
  exact ⟨w.reverse,hw.reverse,by simpa using hl,fun v hv => hs v (by simpa using hv)⟩

theorem interval_path {f : ℕ → V} {i t : ℕ}
    (inj : ∀ a, i ≤ a → a ≤ i+t → ∀ b, i ≤ b → b ≤ i+t → f a = f b → a = b)
    (step : ∀ a, i ≤ a → a < i+t → G.Adj (f a) (f (a+1))) :
    PathIn G (f '' Set.Icc i (i+t)) (f i) (f (i+t)) t := by
  induction t generalizing i with
  | zero =>
    exact ⟨.nil,Walk.IsPath.nil,rfl,by simp⟩
  | succ t ih =>
    have eq : i + (t+1) = (i+1)+t := by omega
    obtain ⟨w,hw,hl,hs⟩ := ih (i := i+1)
      (fun a ha hb b hc hd he => inj a (by omega) (by omega) b (by omega) (by omega) he)
      (fun a ha hb => step a (by omega) (by omega))
    rw [eq]
    refine ⟨w.cons (step i (by omega) (by omega)), hw.cons ?_, by simp [hl], ?_⟩
    · intro h
      obtain ⟨b,⟨hb,hb'⟩,he⟩ := hs _ h
      have := inj b (by omega) (by omega) i (by omega) (by omega) he
      omega
    · intro v hv
      simp only [Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ⟨i,⟨by omega,by omega⟩,rfl⟩
      obtain ⟨b,⟨hb,hb'⟩,he⟩ := hs _ hv
      exact ⟨b,⟨by omega,by omega⟩,he⟩

private theorem cyclic_arc {n f} (b : BoundaryOrder G n f) {i t : ℕ} (ht : t < n) :
    PathIn G (vertexSet f n) (f (i%n)) (f ((i+t)%n)) t := by
  have hn := b.size
  let g := fun a => f (a%n)
  apply PathIn.enlarge (interval_path (G := G) (f := g) (i := i) (t := t) ?_ ?_)
  · rintro _ ⟨a,_,rfl⟩
    exact ⟨a%n,Nat.mod_lt _ (by omega),rfl⟩
  · intro a ha ha' c hc hc' h
    have he := b.inj _ (Nat.mod_lt a (by omega)) _ (Nat.mod_lt c (by omega)) h
    have ea := Nat.mod_add_div a n
    have ec := Nat.mod_add_div c n
    by_contra hne
    rcases lt_trichotomy (a/n) (c/n) with hlt | heq | hgt
    · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at this
      omega
    · rw [heq] at ea
      omega
    · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_succ] at this
      omega
  · intro a _ _
    have hm := Nat.mod_lt a (by omega : 0 < n)
    change G.Adj (f (a%n)) (f ((a+1)%n))
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
    by_cases h : a%n+1 < n
    · rw [Nat.mod_eq_of_lt h]
      exact b.step _ h
    · rw [show a%n+1=n by omega, Nat.mod_self, show a%n=n-1 by omega]
      exact b.close

theorem BoundaryOrder.arcs {n f} (b : BoundaryOrder G n f) {i j : ℕ} (hij : i < j) (hj : j < n) :
    PathIn G (vertexSet f n) (f i) (f j) (j-i) ∧
    PathIn G (vertexSet f n) (f i) (f j) (n-(j-i)) := by
  constructor
  · simpa only [Nat.mod_eq_of_lt (by omega : i < n), show i+(j-i)=j by omega,
      Nat.mod_eq_of_lt hj] using cyclic_arc b (i := i) (t := j-i) (by omega)
  · simpa only [Nat.mod_eq_of_lt hj, show j+(n-(j-i))=i+n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i<n)] using (cyclic_arc b (i := j) (t := n-(j-i)) (by omega)).rev

inductive EarPolygon (G : SimpleGraph V) (d : ℕ) : ℕ → (ℕ → V) → Prop
  | edge {f} (boundary : BoundaryOrder G 2 f) : EarPolygon G d 2 f
  | rotate {n f g} (old : EarPolygon G d n f) (r : ℕ) (hr : r<n)
      (eq : ∀ i<n, g i = f ((i+r)%n)) : EarPolygon G d n g
  | grow {n f g} (old : EarPolygon G d n f) (boundary : BoundaryOrder G (n+d) g)
      (eq : ∀ i<n, f i = g i) : EarPolygon G d (n+d) g

def PairRange (n d gap l : ℕ) : Prop :=
  min gap (n-gap) ≤ l ∧ l ≤ max gap (n-gap) ∧ l%d = gap%d

private def PairPaths (G : SimpleGraph V) (n d : ℕ) (f : ℕ → V) : Prop :=
  ∀ i j, i<j → j<n → ∀ l, PairRange n d (j-i) l → PathIn G (vertexSet f n) (f i) (f j) l

private theorem extend_one {S : Set V} {a b c : V} {l}
    (p : PathIn G S a b l) (e : G.Adj b c) (fresh : c ∉ S) :
    PathIn G (insert c S) a c (l+1) := by
  obtain ⟨w,hw,hl,hs⟩ := p.rev
  apply PathIn.rev
  refine ⟨w.cons e.symm, hw.cons (fun h => fresh (hs _ h)), by simp [hl], ?_⟩
  intro v hv
  simp only [Walk.support_cons, List.mem_cons] at hv
  exact hv.elim Or.inl (fun h => Or.inr (hs _ h))

private theorem inside_shift {n d g e a b l : ℕ} (hd : d=1 ∨ d=2)
    (ha : g+e=a) (hb : b ≤ (n-g)+e) (hb' : (n-g)+e ≤ b+d)
    (lo : min a b ≤ l) (hi : l ≤ max a b) (nb : l≠b)
    (mod : l%d=a%d) (same : a%d=b%d) : PairRange n d g (l-e) ∧ e ≤ l := by
  have step : b<l → b+d ≤ l := by rcases hd with rfl|rfl <;> omega
  have cases : (g+e ≤ l ∧ l ≤ (n-g)+e) ∨ ((n-g)+e ≤ l ∧ l ≤ g+e) := by
    by_cases h : a<b
    · rw [min_eq_left h.le] at lo
      rw [max_eq_right h.le] at hi
      exact Or.inl ⟨by omega,by omega⟩
    · rw [min_eq_right (by omega)] at lo
      rw [max_eq_left (by omega)] at hi
      exact Or.inr ⟨hb'.trans (step (by omega)),by omega⟩
  have enough : e ≤ l := by rcases cases with h|h <;> omega
  refine ⟨⟨?_,?_,?_⟩,enough⟩
  · rcases cases with h|h
    · exact (min_le_left _ _).trans (by omega)
    · exact (min_le_right _ _).trans (by omega)
  · rcases cases with h|h
    · exact (show l-e ≤ n-g by omega).trans (le_max_right _ _)
    · exact (show l-e ≤ g by omega).trans (le_max_left _ _)
  · rcases hd with rfl|rfl <;> omega

private theorem grow_pairs {n d f g} (hd : d=1 ∨ d=2) (hn : 2 ≤ n)
    (par : d=2 → n%2=0)
    (old : PairPaths G n d f) (b : BoundaryOrder G (n+d) g)
    (eq : ∀ i<n, f i = g i) : PairPaths G (n+d) d g := by
  let S := vertexSet g n
  let T := vertexSet g (n+d)
  have pos : 0<d := by omega
  have incl : vertexSet f n ⊆ S := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,hi,(eq i hi).symm⟩
  have enlarge : S ⊆ T := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,by omega,rfl⟩
  have prior (i j l : ℕ) (hij : i<j) (hj : j<n) (hl : PairRange n d (j-i) l) :
      PathIn G S (g i) (g j) l := by
    rw [← eq i (by omega), ← eq j hj]
    exact (old i j hij hj l hl).enlarge incl
  have mem (i : ℕ) (hi : i<n+d) : g i ∈ T := ⟨i,hi,rfl⟩
  have fresh (i : ℕ) (ha : n ≤ i) (hb : i<n+d) : g i ∉ S := by
    rintro ⟨j,hj,he⟩
    have := b.inj j (by omega) i hb he
    omega
  have leftEdge : G.Adj (g (n-1)) (g n) := by
    convert b.step (n-1) (by omega) using 2; omega
  have lastEdge : G.Adj (g 0) (g (n+d-1)) := b.close.symm
  have extendLast (i j l : ℕ) (hj : n ≤ j) (hj' : j<n+d)
      (p : PathIn G S (g i) (g (n-1)) l) :
      PathIn G T (g i) (g j) (l+(j-(n-1))) := by
    have q := extend_one p leftEdge (fresh n (by omega) (by omega))
    by_cases h : j=n
    · subst j
      simpa only [show n-(n-1)=1 by omega] using q.enlarge (Set.insert_subset (mem _ (by omega)) enlarge)
    have hj1 : j=n+1 := by omega
    subst j
    have ne : g (n+1) ≠ g n := fun e => by
      have := b.inj _ (by omega) _ (by omega) e
      omega
    have q' := extend_one q (b.step n (by omega)) (by
      simpa only [Set.mem_insert_iff,not_or] using And.intro ne (fresh (n+1) (by omega) (by omega)))
    convert q'.enlarge (Set.insert_subset (mem _ (by omega)) (Set.insert_subset (mem _ (by omega)) enlarge)) using 1
    omega
  have extendFirst (i j l : ℕ) (hj : n ≤ j) (hj' : j<n+d)
      (p : PathIn G S (g i) (g 0) l) :
      PathIn G T (g i) (g j) (l+(n+d-j)) := by
    have q := extend_one p lastEdge (fresh (n+d-1) (by omega) (by omega))
    by_cases h : j=n+d-1
    · rw [h,show n+d-(n+d-1)=1 by omega]
      exact q.enlarge (Set.insert_subset (mem _ (by omega)) enlarge)
    have hj1 : j+1=n+d-1 := by omega
    have e := (b.step j (by omega)).symm
    rw [hj1] at e
    have ne : g j ≠ g (n+d-1) := fun he => h (b.inj _ hj' _ (by omega) he)
    have q' := extend_one q e (by
      simpa only [Set.mem_insert_iff,not_or] using And.intro ne (fresh j hj hj'))
    convert q'.enlarge (Set.insert_subset (mem _ hj') (Set.insert_subset (mem _ (by omega)) enlarge)) using 1
    omega
  intro i j hij hj l hl
  obtain ⟨arc,other⟩ := b.arcs hij hj
  by_cases h₁ : l = j-i
  · exact h₁ ▸ arc
  by_cases h₂ : l = n+d-(j-i)
  · exact h₂ ▸ other
  by_cases jo : j<n
  · apply (prior i j l hij jo ?_).enlarge enlarge
    unfold PairRange at *
    rcases hd with rfl|rfl <;> omega
  by_cases io : i<n
  · have hcases :
        (i<n-1 ∧ PairRange n d (n-1-i) (l-(j-(n-1))) ∧ j-(n-1) ≤ l) ∨
        (0 < i ∧ PairRange n d i (l-(n+d-j)) ∧ n+d-j ≤ l) := by
      obtain ⟨low,high,mod⟩ := hl
      have gap : (j-i)%d=(n+d-(j-i))%d := by
        rcases hd with rfl|rfl
        · omega
        · have := par rfl
          omega
      by_cases hi : i<n-1
      · left
        refine ⟨hi,inside_shift (a := j-i) (b := n+d-(j-i)) hd (by omega)
          (by rcases hd with rfl|rfl <;> omega) (by rcases hd with rfl|rfl <;> omega)
          low high h₂ mod gap⟩
      · right
        refine ⟨by omega,inside_shift (a := n+d-(j-i)) (b := j-i) hd (by omega)
          (by rcases hd with rfl|rfl <;> omega) (by rcases hd with rfl|rfl <;> omega)
          (by omega) (by omega) h₁ (mod.trans gap) gap.symm⟩
    rcases hcases with ⟨hi,hr,hb⟩ | ⟨hi,hr,hb⟩
    · simpa only [Nat.sub_add_cancel hb] using extendLast i j _ (by omega) hj
        (prior _ _ _ hi (by omega) hr)
    · convert extendFirst i j (l-(n+d-j)) (by omega) hj
        (prior 0 i _ hi io (by simpa using hr)).rev using 1; omega
  have htwo : d=2 := by omega
  subst d
  have he := par rfl
  have hiEq : i=n := by omega
  subst i
  obtain rfl : j=n+1 := by omega
  have hr : PairRange n 2 (n-1-0) (l-2) := by unfold PairRange at *; omega
  have q := extend_one (prior 0 (n-1) (l-2) (by omega) (by omega) hr) leftEdge
    (fresh n (by omega) (by omega))
  have e : G.Adj (g 0) (g (n+1)) := by simpa only [show n+2-1=n+1 by omega] using lastEdge
  have ne : g (n+1) ≠ g n := fun h => by
    have := b.inj _ (by omega) _ (by omega) h
    omega
  have q' := extend_one q.rev e (by
    simpa only [Set.mem_insert_iff,not_or] using And.intro ne (fresh (n+1) (by omega) (by omega)))
  convert q'.enlarge (Set.insert_subset (mem _ (by omega)) (Set.insert_subset (mem _ (by omega)) enlarge)) using 1
  unfold PairRange at hl
  omega

private theorem rotate_pairs {n d f g} (hd : d=1 ∨ d=2) (par : d=2 → n%2=0)
    (old : PairPaths G n d f) {r : ℕ} (hr : r<n) (eq : ∀ i<n, g i=f ((i+r)%n)) :
    PairPaths G n d g := by
  have shift (z : ℕ) (hz : z<n) :
      (z+r)%n = if z+r<n then z+r else z+r-n := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have incl : vertexSet f n ⊆ vertexSet g n := by
    rintro _ ⟨a,ha,rfl⟩
    by_cases h : r ≤ a
    · refine ⟨a-r,by omega,?_⟩
      rw [eq _ (by omega),show a-r+r=a by omega, Nat.mod_eq_of_lt ha]
    · refine ⟨n-r+a,by omega,?_⟩
      rw [eq _ (by omega),show n-r+a+r=a+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt ha]
  intro i j hij hj l hl
  have hi : i<n := by omega
  rw [eq i hi, eq j hj,shift i hi,shift j hj]
  split_ifs with h₁ h₂ h₃
  · exact (old _ _ (by omega) (by omega) l (by simpa only [show j+r-(i+r)=j-i by omega] using hl)).enlarge incl
  · apply PathIn.rev
    apply (old _ _ (by omega) (by omega) l ?_).enlarge incl
    unfold PairRange at *
    rcases hd with rfl|rfl <;> omega
  · omega
  · exact (old _ _ (by omega) (by omega) l (by simpa only [show j+r-n-(i+r-n)=j-i by omega] using hl)).enlarge incl

theorem EarPolygon.pair_paths {n d f} (p : EarPolygon G d n f) (hd : d=1 ∨ d=2)
    {i j l : ℕ} (hij : i<j) (hj : j<n) (hl : PairRange n d (j-i) l) :
    PathIn G (vertexSet f n) (f i) (f j) l := by
  suffices 2 ≤ n ∧ (d=2 → n%2=0) ∧ PairPaths G n d f from this.2.2 i j hij hj l hl
  clear hl hj hij i j l
  induction p with
  | edge b =>
    refine ⟨by omega,fun _ => rfl,?_⟩
    intro i j hij hj l hl
    obtain ⟨arc,_⟩ := b.arcs hij hj
    unfold PairRange at hl
    rwa [show l=j-i by omega]
  | rotate p r hr eq ih => exact ⟨ih.1,ih.2.1,rotate_pairs hd ih.2.1 ih.2.2 hr eq⟩
  | grow p b eq ih =>
    exact ⟨b.size,fun h => by have := ih.2.1 h; omega,grow_pairs hd ih.1 ih.2.1 ih.2.2 b eq⟩

end DeanPolygons

namespace DeanPolygons
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

theorem boundary_of_cycle {x : V} {p : G.Walk x x} (hp : p.IsCycle) :
    BoundaryOrder G p.length p.getVert := by
  have hn := hp.three_le_length
  refine ⟨by omega,fun i hi j hj eq => hp.getVert_injOn' (by change i ≤ _; omega)
    (by change j ≤ _; omega) eq,fun i hi => p.adj_getVert_succ (by omega),?_⟩
  simpa only [show p.length-1+1=p.length by omega,Walk.getVert_length,Walk.getVert_zero]
    using p.adj_getVert_succ (i := p.length-1) (by omega)

private lemma edge_order {n f} (b : BoundaryOrder G n f) : BoundaryOrder G 2 f := by
  have hn := b.size
  have adj : G.Adj (f 0) (f 1) := b.step 0 (by omega)
  refine ⟨by omega,fun i hi j hj eq => b.inj i (by omega) j (by omega) eq,?_,adj.symm⟩
  intro i hi
  obtain rfl : i=0 := by omega
  exact adj

theorem ear_of_cycle {d : ℕ} (hc : 2+d ∈ G.cycleLengths) :
    ∃ f, EarPolygon G d (2+d) f := by
  obtain ⟨x,p,hp,hl⟩ := hc
  have b := boundary_of_cycle hp
  rw [hl] at b
  exact ⟨p.getVert,.grow (.edge (edge_order b)) b (fun _ _ => rfl)⟩

theorem BoundaryOrder.rotate {n f g} (b : BoundaryOrder G n f) {r} (hr : r<n)
    (eq : ∀ i<n, g i=f ((i+r)%n)) : BoundaryOrder G n g := by
  have hn := b.size
  have shift (z : ℕ) (hz : z<n) :
      (z+r)%n = if z+r<n then z+r else z+r-n := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨hn,?_,?_,?_⟩
  · intro i hi j hj h
    rw [eq _ hi,eq _ hj] at h
    have he := b.inj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) h
    rw [shift i hi,shift j hj] at he
    split_ifs at he <;> omega
  · intro i hi
    rw [eq i (by omega),eq _ hi,shift i (by omega),shift _ hi]
    split_ifs with h h' h''
    · rw [show i+1+r=(i+r)+1 by omega]
      exact b.step _ (by omega)
    · rw [show i+r=n-1 by omega,show i+1+r-n=0 by omega]
      exact b.close
    · omega
    · convert b.step (i+r-n) (by omega) using 2; omega
  · rw [eq _ (by omega), eq 0 (by omega),Nat.zero_add,Nat.mod_eq_of_lt hr,shift _ (by omega)]
    split_ifs with h
    · obtain rfl : r=0 := by omega
      simpa using b.close
    · convert b.step (n-1+r-n) (by omega) using 2; omega

theorem EarPolygon.boundary {n d f} (p : EarPolygon G d n f) : BoundaryOrder G n f := by
  induction p with
  | edge b => exact b
  | rotate _ _ hr eq ih => exact ih.rotate hr eq
  | grow _ b _ _ => exact b

theorem EarPolygon.order_le [Fintype V] {n d f} (p : EarPolygon G d n f) :
    n ≤ Fintype.card V := by
  have := Fintype.card_le_of_injective (fun i : Fin n => f i.val) (fun i j eq =>
    Fin.ext (p.boundary.inj _ i.isLt _ j.isLt eq))
  simpa using this

theorem exists_optimal_ear [Fintype V] {d : ℕ} (hc : 2+d ∈ G.cycleLengths)
    (score : ℕ → (ℕ → V) → ℕ) (limit : ℕ) (bound : ∀ n f, EarPolygon G d n f → score n f ≤ limit) :
    ∃ n f, EarPolygon G d n f ∧ 2+d ≤ n ∧
      (∀ m g, EarPolygon G d m g → m ≤ n) ∧ (∀ g, EarPolygon G d n g → score n g ≤ score n f) := by
  classical
  let P := fun m => ∃ g, EarPolygon G d m g
  obtain ⟨seed,hseed⟩ := ear_of_cycle hc
  let n := Nat.findGreatest P (Fintype.card V)
  have hn : P n := Nat.findGreatest_spec hseed.order_le ⟨seed,hseed⟩
  obtain ⟨g,hg⟩ := hn
  let Q := fun s => ∃ f, EarPolygon G d n f ∧ score n f=s
  have hQ : Q (Nat.findGreatest Q limit) :=
    Nat.findGreatest_spec (bound n g hg) ⟨g,hg,rfl⟩
  obtain ⟨f,hf,eq⟩ := hQ
  exact ⟨n,f,hf,Nat.le_findGreatest hseed.order_le ⟨seed,hseed⟩,
    fun _ g h => Nat.le_findGreatest h.order_le ⟨g,h⟩,
    fun g h => eq ▸ Nat.le_findGreatest (P := Q) (bound n g h) ⟨g,h,rfl⟩⟩

theorem EarPolygon.contains_cycle {n d f} (p : EarPolygon G d n f) (hd : d=1 ∨ d=2)
    {m : ℕ} (hm : 3 ≤ m) (hn : m ≤ n) (step : (m-1)%d=1%d) : m ∈ G.cycleLengths := by
  have hsize := p.boundary.size
  have hr : PairRange n d (1-0) (m-1) := by unfold PairRange; simp only [Nat.sub_zero]; omega
  obtain ⟨w,hw,hl,_⟩ := p.pair_paths hd (i := 0) (j := 1) (by omega) (by omega) hr
  let c := w.cons (p.boundary.step 0 (by omega)).symm
  exact ⟨_,c, Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa [c] using hw,by simp [c,hl]; omega⟩,by simp [c,hl]; omega⟩

theorem trigonal_core_of_no_divisible [Fintype V] {k : ℕ} (hk : 3 ≤ k)
    (htri : 3 ∈ G.cycleLengths) (hno : ¬ ∃ m ∈ G.cycleLengths, k ∣ m) :
    ∃ n f, EarPolygon G 1 n f ∧ 3 ≤ n ∧ n < k ∧
      ∀ m g, EarPolygon G 1 m g → m ≤ n := by
  obtain ⟨n,f,p,hn,hm,_⟩ := exists_optimal_ear (d := 1) htri (fun _ _ => 0) 0 (by simp)
  refine ⟨n,f,p,hn,?_,hm⟩
  by_contra! h
  exact hno ⟨k,p.contains_cycle (Or.inl rfl) hk h (by omega),dvd_refl k⟩

end DeanPolygons

namespace DeanPolygons
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V}

private theorem grow_last {n f} (p : EarPolygon G 1 n f) {w : V}
    (out : w ∉ vertexSet f n) (last : G.Adj (f (n-1)) w) (first : G.Adj w (f 0)) :
    ∃ g, EarPolygon G 1 (n+1) g := by
  let g := fun i => if i=n then w else f i
  have hn := p.boundary.size
  have old (i : ℕ) (hi : i<n) : g i = f i := if_neg (by omega)
  have fresh (i : ℕ) (hi : i<n) : f i ≠ w := fun he => out ⟨i,hi,he⟩
  refine ⟨g,.grow p ⟨by omega,?_,?_,?_⟩ (fun i hi => (old i hi).symm)⟩
  · intro i hi j hj h
    by_cases ei : i=n <;> by_cases ej : j=n
    · omega
    · subst i
      rw [old j (by omega)] at h
      exact (fresh j (by omega) (by simpa [g] using h.symm)).elim
    · subst j
      rw [old i (by omega)] at h
      exact (fresh i (by omega) (by simpa [g] using h)).elim
    · exact p.boundary.inj i (by omega) j (by omega) (by simpa [g,ei,ej] using h)
  · intro i hi
    rw [old i (by omega)]
    by_cases e : i+1=n
    · rw [e,show g n=w by simp [g],show i=n-1 by omega]
      exact last
    · rw [old _ (by omega)]
      exact p.boundary.step _ (by omega)
  · simpa [g,show 0 ≠ n by omega] using first

theorem grow_on_edge {n f} (p : EarPolygon G 1 n f) {i : ℕ} (hi : i<n) {w : V}
    (out : w ∉ vertexSet f n) (here : G.Adj (f i) w) (prev : G.Adj (f ((n-1+i)%n)) w) :
    ∃ g, EarPolygon G 1 (n+1) g := by
  have size := p.boundary.size
  let g := fun j => f ((j+i)%n)
  have q : EarPolygon G 1 n g := .rotate p i hi (by intros; rfl)
  exact grow_last q (by rintro ⟨j,_,h⟩; exact out ⟨_,Nat.mod_lt _ (by omega),h⟩)
    prev (by simpa [g,Nat.mod_eq_of_lt hi] using here.symm)

theorem maximal_trigonal_neighbors [DecidableEq V] [DecidableRel G.Adj] {n f}
    (p : EarPolygon G 1 n f) (maximal : ∀ g, ¬ EarPolygon G 1 (n+1) g)
    {w : V} (out : w ∉ vertexSet f n) :
    2 * ((range n).filter (fun i => G.Adj w (f i))).card ≤ n := by
  classical
  let A := (range n).filter fun i => G.Adj w (f i)
  let prev := fun i : ℕ => (n-1+i)%n
  have size := p.boundary.size
  have ev (i : ℕ) (hi : i<n) : prev i = if i=0 then n-1 else i-1 := by
    split_ifs with hz
    · simp [prev,hz,Nat.mod_eq_of_lt (show n-1<n by omega)]
    · dsimp [prev]
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  have inj : Set.InjOn prev (↑A : Set ℕ) := by
    intro i hi j hj e
    have bi := mem_range.mp (mem_filter.mp hi).1
    have bj := mem_range.mp (mem_filter.mp hj).1
    rw [ev i bi,ev j bj] at e
    split_ifs at e <;> omega
  have sub : A.image prev ⊆ range n \ A := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨bi,ei⟩ := mem_filter.mp hi
    refine mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),fun h => ?_⟩
    obtain ⟨g,q⟩ := grow_on_edge p (mem_range.mp bi) out ei.symm (mem_filter.mp h).2.symm
    exact maximal g q
  have h := card_le_card sub
  rw [card_image_of_injOn inj,card_sdiff_of_subset (filter_subset ..),card_range] at h
  have hle := card_le_card (show A ⊆ range n from filter_subset ..)
  rw [card_range] at hle
  change A.card ≤ n-A.card at h
  change 2*A.card ≤ n
  omega

end DeanPolygons

namespace DeanPolygons
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

private def offset (n r i : ℕ) := if r ≤ i then i-r else n-r+i

private theorem offset_lt {n r i : ℕ} (hr : r<n) (hi : i<n) : offset n r i<n := by
  unfold offset
  split <;> omega

private theorem offset_vertex {n r i : ℕ} (hr : r<n) (hi : i<n) :
    (offset n r i+r)%n=i := by
  unfold offset
  split_ifs with h
  · rw [Nat.sub_add_cancel h,Nat.mod_eq_of_lt hi]
  · rw [show n-r+i+r=i+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hi]

theorem disjoint_arcs {n f} (b : BoundaryOrder G n f) (A B : Bool → ℕ)
    (ha : ∀ i, A i<n) (hb : ∀ i, B i<n) (da : ∀ i, A i ≠ A (!i)) (db : ∀ i, B i ≠ B (!i)) :
    ∃ (i j : Bool) (S T : Set V) (l m : ℕ),
      S ⊆ vertexSet f n ∧ T ⊆ vertexSet f n ∧ Disjoint S T ∧
      PathIn G S (f (A i)) (f (B j)) l ∧ PathIn G T (f (A (!i))) (f (B (!j))) m := by
  classical
  let delta (x : Bool × Bool) := offset n (A x.1) (B x.2)
  obtain ⟨⟨i,j⟩,_,least⟩ := Finset.univ.exists_min_image delta Finset.univ_nonempty
  let r := A i
  let s := offset n r (B j)
  let a := offset n r (A (!i))
  let t := offset n r (B (!j))
  have rr := ha i
  have sN : s<n := offset_lt rr (hb j)
  have aN : a<n := offset_lt rr (ha (!i))
  have tN : t<n := offset_lt rr (hb (!j))
  have ltBlue : s<t := by
    have h : s ≤ t := least (i,!j) (Finset.mem_univ _)
    have hs := offset_vertex rr (hb j)
    have ht := offset_vertex rr (hb (!j))
    change (s+r)%n=B j at hs
    change (t+r)%n=B (!j) at ht
    exact lt_of_le_of_ne h (fun he => db j (hs.symm.trans (he ▸ ht)))
  have ltRed : s<a := by
    have h : s ≤ offset n (A (!i)) (B j) := least (!i,j) (Finset.mem_univ _)
    have neq := da i
    have hr' := ha (!i)
    have hj := hb j
    dsimp [s,a,r,offset] at h ⊢
    split_ifs at h <;> split_ifs <;> omega
  let g := fun k => f ((k+r)%n)
  have bg : BoundaryOrder G n g := b.rotate rr (fun _ _ => rfl)
  have shift (k : ℕ) (hk : k<n) : g (offset n r k)=f k := congrArg f (offset_vertex rr hk)
  have atZero : g 0=f (A i) := by simp [g,r,Nat.mod_eq_of_lt rr]
  let low := min a t
  let high := max a t
  have lh : low ≤ high := by dsimp [low,high]; omega
  have highN : high<n := by dsimp [high]; omega
  have lowS : s<low := by dsimp [low]; omega
  have interval (l h : ℕ) (ord : l ≤ h) (bound : h<n) :
      PathIn G (g '' Set.Icc l h) (g l) (g h) (h-l) := by
    have q := interval_path (G := G) (f := g) (i := l) (t := h-l)
      (fun a _ ha b _ hb eq => bg.inj a (by omega) b (by omega) eq)
      (fun a _ ha => bg.step a (by omega))
    simpa only [Nat.add_sub_of_le ord] using q
  let S := g '' Set.Icc 0 s
  let T := g '' Set.Icc low high
  have subset (l h : ℕ) : g '' Set.Icc l h ⊆ vertexSet f n := by
    rintro _ ⟨k,_,rfl⟩
    exact ⟨(k+r)%n,Nat.mod_lt _ (by omega),rfl⟩
  refine ⟨i,j,S,T,s,high-low,subset _ _,subset _ _,?_,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨k,⟨_,hk⟩,rfl⟩ ⟨l,⟨hl,hl'⟩,he⟩
    have := bg.inj l (by omega) k (by omega) he
    omega
  · simpa only [Nat.sub_zero,atZero,show g s=f (B j) from shift _ (hb j)] using interval 0 s (by omega) sN
  · have q := interval low high lh highN
    have sa : g a=f (A (!i)) := shift _ (ha _)
    have st : g t=f (B (!j)) := shift _ (hb _)
    by_cases h : a ≤ t
    · simpa only [T,← sa,← st,show low=a from min_eq_left h, show high=t from max_eq_right h] using q
    · have h' := le_of_not_ge h
      simpa only [T,← sa,← st,show low=t from min_eq_right h',show high=a from max_eq_left h'] using q.rev

end DeanPolygons

namespace DeanBlocks
open SimpleGraph Finset

def IsTwoConn {W : Type*} (G : SimpleGraph W) : Prop :=
  G.Connected ∧ ∀ c : W, (G.induce {v : W | v ≠ c}).Connected

lemma induce_adj_val {W : Type*} {G : SimpleGraph W} {U : Set W}
    {u v : {w : W // w ∈ U}} (h : (G.induce U).Adj u v) : G.Adj u.1 v.1 := h

def liftWalk {W : Type*} {G : SimpleGraph W} {U : Set W} :
    ∀ {a b : {v : W // v ∈ U}}, (G.induce U).Walk a b → G.Walk a.1 b.1
  | _, _, .nil => .nil
  | _, _, .cons hadj rest => .cons (induce_adj_val hadj) (liftWalk rest)

lemma support_liftWalk_subset {W : Type*} {G : SimpleGraph W} {U : Set W}
    {a b : {v : W // v ∈ U}} (p : (G.induce U).Walk a b) :
    ∀ w ∈ (liftWalk p).support, w ∈ U := by
  induction p with
  | @nil u =>
    intro w hw
    dsimp only [liftWalk] at hw
    simp only [Walk.support_nil, List.mem_singleton] at hw
    subst hw
    exact u.2
  | @cons u _ _ _ rest ih =>
    intro w hw
    dsimp only [liftWalk] at hw
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact u.2
    · exact ih w hw

def pushWalk {W : Type*} {G : SimpleGraph W} {U : Set W} :
    ∀ {a b : W} (ha : a ∈ U) (hb : b ∈ U) (p : G.Walk a b),
      (∀ w ∈ p.support, w ∈ U) → (G.induce U).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, _, _, .nil, _ => .nil
  | _, _, ha, hb, .cons (v := c) hadj rest, hmem =>
    let hc : c ∈ U := hmem c (by simp)
    let hadj' : (G.induce U).Adj ⟨_, ha⟩ ⟨c, hc⟩ := hadj
    .cons hadj' (pushWalk hc hb rest (fun w hw ↦ hmem w (by simp [hw])))

lemma reachable_induce_iff {W : Type*} {G : SimpleGraph W} {U : Set W} {a b : W}
    (ha : a ∈ U) (hb : b ∈ U) :
    (G.induce U).Reachable ⟨a, ha⟩ ⟨b, hb⟩ ↔
      ∃ p : G.Walk a b, ∀ w ∈ p.support, w ∈ U := by
  constructor
  · rintro ⟨p⟩
    exact ⟨liftWalk p, support_liftWalk_subset p⟩
  · rintro ⟨p, hp⟩
    exact ⟨pushWalk ha hb p hp⟩

lemma connected_induce_of_base {W : Type*} {G : SimpleGraph W} {U : Set W} (b : W) (hb : b ∈ U)
    (hreach : ∀ a (ha : a ∈ U), (G.induce U).Reachable ⟨b, hb⟩ ⟨a, ha⟩) :
    (G.induce U).Connected :=
  @Connected.mk _ (G.induce U)
    (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ (hreach x hx).symm.trans (hreach y hy)) ⟨⟨b, hb⟩⟩

lemma first_exit {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    (Q : Finset W) {q z : W} (hq : q ∈ Q) (hz : z ∉ Q) (p : G.Walk q z) :
    ∃ q' ∈ Q, ∃ w ∉ Q, G.Adj q' w ∧ w ∈ p.support ∧
      ∃ r : G.Walk q q', ∀ t ∈ r.support, t ∈ Q ∧ t ∈ p.support := by
  induction p with
  | nil => exact (hz hq).elim
  | @cons a b c hadj rest ih =>
    by_cases hb : b ∈ Q
    · obtain ⟨q', hq'Q, w, hwQ, hadj', hwp, r, hr⟩ := ih hb hz
      refine ⟨q', hq'Q, w, hwQ, hadj', by simp [hwp], .cons hadj r, ?_⟩
      intro t ht
      simp only [Walk.support_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨hq, by simp⟩
      · exact ⟨(hr t ht).1, by simp [(hr t ht).2]⟩
    · refine ⟨a, hq, b, hb, hadj, by simp, .nil, ?_⟩
      intro t ht
      simp only [Walk.support_nil, List.mem_singleton] at ht
      subst ht
      exact ⟨hq, by simp⟩

noncomputable def compIn {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (U : Finset W) (s : W) : Finset W := by
  classical
  exact U.filter (fun v ↦ ∃ p : G.Walk s v, ∀ w ∈ p.support, w ∈ U)

lemma mem_compIn_iff {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {U : Finset W} {s v : W} :
    v ∈ compIn G U s ↔ v ∈ U ∧ ∃ p : G.Walk s v, ∀ w ∈ p.support, w ∈ U := by
  classical
  simp [compIn]

lemma self_mem_compIn {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {U : Finset W} {s : W} (hs : s ∈ U) : s ∈ compIn G U s := by
  rw [mem_compIn_iff]
  exact ⟨hs, .nil, by simp [hs]⟩

lemma compIn_subset {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {U : Finset W} {s : W} : compIn G U s ⊆ U := by
  intro v hv
  exact (mem_compIn_iff.mp hv).1

lemma compIn_no_edge_out {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {U : Finset W} {s a b : W} (ha : a ∈ compIn G U s) (hbU : b ∈ U) (hbC : b ∉ compIn G U s) :
    ¬ G.Adj a b := by
  intro hadj
  rcases mem_compIn_iff.mp ha with ⟨_, p, hp⟩
  apply hbC
  rw [mem_compIn_iff]
  refine ⟨hbU, p.append (.cons hadj .nil), ?_⟩
  intro w hw
  rw [Walk.support_append] at hw
  simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_append,
    List.mem_singleton] at hw
  rcases hw with hw | rfl
  · exact hp w hw
  · exact hbU

lemma walk_in_U_stays_in_compIn {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {U : Finset W} {s a b : W} (ha : a ∈ compIn G U s) (p : G.Walk a b)
    (hpU : ∀ w ∈ p.support, w ∈ U) :
    ∀ w ∈ p.support, w ∈ compIn G U s := by
  induction p with
  | nil =>
    intro w hw
    simp only [Walk.support_nil, List.mem_singleton] at hw
    rwa [hw]
  | @cons x y z hadj rest ih =>
    have hyU : y ∈ U := hpU y (by simp)
    have hyC : y ∈ compIn G U s := by
      by_contra hyC
      exact compIn_no_edge_out ha hyU hyC hadj
    intro w hw
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ha
    · exact ih hyC (fun t ht ↦ hpU t (by simp [ht])) w hw

lemma connected_induce_compIn {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    {U : Finset W} {s : W} (hs : s ∈ U) :
    (G.induce (compIn G U s : Set W)).Connected := by
  apply connected_induce_of_base s (self_mem_compIn hs)
  intro a ha
  rcases mem_compIn_iff.mp ha with ⟨_, p, hp⟩
  rw [reachable_induce_iff]
  exact ⟨p, walk_in_U_stays_in_compIn (self_mem_compIn hs) p hp⟩

lemma not_connected_induce_exists_disjoint_compIn {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} {U : Finset W} (hU : U.Nonempty)
    (hnc : ¬ (G.induce (U : Set W)).Connected) :
    ∃ u ∈ U, ∃ v ∈ U, Disjoint (compIn G U u) (compIn G U v) := by
  rcases hU with ⟨u, hu⟩
  by_contra hall
  push Not at hall
  apply hnc
  apply connected_induce_of_base u hu
  intro v hv
  obtain ⟨w, hw⟩ := Finset.not_disjoint_iff.mp (hall u hu v hv)
  rcases mem_compIn_iff.mp hw.1 with ⟨_, p1, hp1⟩
  rcases mem_compIn_iff.mp hw.2 with ⟨_, p2, hp2⟩
  rw [reachable_induce_iff]
  refine ⟨p1.append p2.reverse, ?_⟩
  intro t ht
  rw [Walk.support_append] at ht
  rcases List.mem_append.mp ht with ht1 | ht2
  · exact hp1 t ht1
  · have ht2' : t ∈ p2.reverse.support := List.mem_of_mem_tail ht2
    rw [Walk.support_reverse, List.mem_reverse] at ht2'
    exact hp2 t ht2'

lemma degree_induce_compIn_union {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {U X : Finset W} {s a : W} (ha : a ∈ compIn G U s)
    (hX : Finset.univ \ U ⊆ X) :
    (G.induce (((compIn G U s ∪ X) : Finset W) : Set W)).degree
      ⟨a, Finset.mem_coe.mpr (Finset.mem_union_left X ha)⟩ = G.degree a := by
  classical
  set S := compIn G U s ∪ X
  have haS : a ∈ (S : Set W) := Finset.mem_coe.mpr (Finset.mem_union_left X ha)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  apply Finset.card_bij (fun (w : {v : W // v ∈ (S : Set W)}) _ ↦ w.1)
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rw [SimpleGraph.mem_neighborFinset]
    exact hw
  · intro w1 _ w2 _ heq
    exact Subtype.ext heq
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hwS : w ∈ S := by
      by_cases hwU : w ∈ U
      · apply Finset.mem_union_left
        by_contra hwC
        exact compIn_no_edge_out ha hwU hwC hw
      · exact Finset.mem_union_right _ (hX (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwU⟩))
    exact ⟨⟨w, Finset.mem_coe.mpr hwS⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw, rfl⟩

def HasBlock {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (B : SimpleGraph W) (_ : DecidableRel B.Adj) (r : W),
    Nonempty (B ↪g G) ∧ 3 ≤ Fintype.card W ∧ IsTwoConn B ∧ ∀ v ≠ r, k ≤ B.degree v

def HasEndBlock {V : Type} (G : SimpleGraph V) (k : ℕ) (r : V) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (B : SimpleGraph W) (_ : DecidableRel B.Adj) (b : W)
    (f : B ↪g G), 3 ≤ Fintype.card W ∧ IsTwoConn B ∧ (∀ v ≠ b, k ≤ B.degree v) ∧
    (∀ v, f v = r → v=b) ∧ (∀ v w, G.Adj (f v) w → w ∉ Set.range f → v=b)

private theorem findBlock {k : ℕ} (hk : 2 ≤ k) :
    ∀ (N : ℕ) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (r : V), Fintype.card V = N → 3 ≤ Fintype.card V → G.Connected →
      (∀ v ≠ r, k ≤ G.degree v) → HasEndBlock G k r := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro V _ _ G _ r hN hcard3 hG_conn hdeg
    by_contra hno
    have h2G : IsTwoConn G := by
      refine ⟨hG_conn, fun b ↦ ?_⟩
      by_contra hb_cut
      set Ub := Finset.univ.erase b
      have hUb_ne : Ub.Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]
        omega
      have hnc_Ub : ¬ (G.induce (Ub : Set V)).Connected := by
        intro hconn
        apply hb_cut
        apply connected_induce_of_base hUb_ne.choose (Finset.mem_erase.mp hUb_ne.choose_spec).1
        intro a ha
        have haUb : a ∈ Ub := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
        obtain ⟨p, hp⟩ := (reachable_induce_iff hUb_ne.choose_spec haUb).mp
          (hconn.preconnected ⟨_, hUb_ne.choose_spec⟩ ⟨a, haUb⟩)
        exact (reachable_induce_iff _ ha).mpr ⟨p, fun w hw ↦ (Finset.mem_erase.mp (hp w hw)).1⟩
      obtain ⟨u1, hu1, u2, hu2, hdisj12⟩ :=
        not_connected_induce_exists_disjoint_compIn hUb_ne hnc_Ub
      
      have hex_no_r : ∃ u0 ∈ Ub, r ∉ compIn G Ub u0 ∧
          ∃ w_other ∈ Ub, w_other ∉ compIn G Ub u0 := by
        by_cases hr1 : r ∈ compIn G Ub u1
        · refine ⟨u2, hu2, Finset.disjoint_left.mp hdisj12 hr1, u1, hu1, ?_⟩
          exact Finset.disjoint_left.mp hdisj12 (self_mem_compIn hu1)
        · refine ⟨u1, hu1, hr1, u2, hu2, ?_⟩
          exact Finset.disjoint_right.mp hdisj12 (self_mem_compIn hu2)
      rcases hex_no_r with ⟨u0, hu0, hr_not_C0, w_other, hw_other_Ub, hw_not_C0⟩
      set C0 := compIn G Ub u0
      have hu0_C0 : u0 ∈ C0 := self_mem_compIn hu0
      set S0 := C0 ∪ ({b} : Finset V)
      have hb_not_C0 : b ∉ C0 := fun hm ↦ (Finset.mem_erase.mp (compIn_subset hm)).1 rfl
      have hdeg_u0 : k ≤ (G.induce (S0 : Set V)).degree
          ⟨u0, Finset.mem_coe.mpr (Finset.mem_union_left _ hu0_C0)⟩ := by
        rw [degree_induce_compIn_union hu0_C0]
        · exact hdeg u0 (fun h ↦ hr_not_C0 (h ▸ hu0_C0))
        · intro w hw
          simp only [Ub, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase,
            and_true, true_and, not_not] at hw
          exact Finset.mem_singleton.mpr hw
      have hcard_S0 : 3 ≤ Fintype.card (S0 : Set V) := by
        have hlt := (G.induce (S0 : Set V)).degree_lt_card_verts
          ⟨u0, Finset.mem_coe.mpr (Finset.mem_union_left _ hu0_C0)⟩
        omega
      have hlt_S0 : Fintype.card (S0 : Set V) < N := by
        have hc_eq : Fintype.card (S0 : Set V) = S0.card := by
          convert Fintype.card_coe S0
          exact Finset.mem_coe
        have hlt_card : S0.card < Fintype.card V := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
          refine ⟨w_other, Finset.mem_univ _, ?_⟩
          simp [S0, hw_not_C0, (Finset.mem_erase.mp hw_other_Ub).1]
        omega
      
      have hconn_S0 : (G.induce (S0 : Set V)).Connected := by
        obtain ⟨p_ub⟩ := hG_conn u0 b
        obtain ⟨q', hq'C0, w_ex, hw_exC0, hadj_qw, _, _, _⟩ :=
          first_exit C0 hu0_C0 hb_not_C0 p_ub
        have hw_eq_b : w_ex = b := by
          by_contra hneb
          exact compIn_no_edge_out hq'C0 (Finset.mem_erase.mpr ⟨hneb, Finset.mem_univ _⟩)
            hw_exC0 hadj_qw
        rw [hw_eq_b] at hadj_qw
        have hbS0 : b ∈ (S0 : Set V) := by simp [S0]
        apply connected_induce_of_base b hbS0
        intro a haS0
        have ha_cases : a ∈ C0 ∨ a = b := by
          have hm : a ∈ S0 := Finset.mem_coe.mp haS0
          simp only [S0, Finset.mem_union, Finset.mem_singleton] at hm
          exact hm
        rcases ha_cases with haC0 | rfl
        · have hC0_conn := connected_induce_compIn (G := G) hu0
          obtain ⟨p_qa⟩ := hC0_conn.preconnected ⟨q', hq'C0⟩ ⟨a, haC0⟩
          have hq'S0 : q' ∈ (S0 : Set V) := Finset.mem_coe.mpr (Finset.mem_union_left _ hq'C0)
          have hadj_bq : (G.induce (S0 : Set V)).Adj ⟨b, hbS0⟩ ⟨q', hq'S0⟩ := hadj_qw.symm
          have hreach_qa : (G.induce (S0 : Set V)).Reachable ⟨q', hq'S0⟩ ⟨a, haS0⟩ :=
            (reachable_induce_iff hq'S0 haS0).mpr ⟨liftWalk p_qa, fun t ht ↦
              Finset.mem_coe.mpr (Finset.mem_union_left _
                (Finset.mem_coe.mp (support_liftWalk_subset p_qa t ht)))⟩
          exact hadj_bq.reachable.trans hreach_qa
        · exact Reachable.refl _
      have hdeg_S0 : ∀ v : {w : V // w ∈ (S0 : Set V)},
          v ≠ ⟨b, by simp [S0]⟩ → k ≤ (G.induce (S0 : Set V)).degree v := by
        intro v hvb
        have hvC0 : v.1 ∈ C0 := by
          have hm : v.1 ∈ S0 := v.2
          simp only [S0, Finset.mem_union, Finset.mem_singleton] at hm
          rcases hm with hm | h_eq
          · exact hm
          · exact (hvb (Subtype.ext h_eq)).elim
        have hv_eq : (⟨v.1, Finset.mem_coe.mpr (Finset.mem_union_left _ hvC0)⟩ :
            {w : V // w ∈ (S0 : Set V)}) = v := Subtype.ext rfl
        rw [← hv_eq, degree_induce_compIn_union hvC0]
        · exact hdeg v.1 (fun h ↦ hr_not_C0 (h ▸ hvC0))
        · intro w hw
          simp only [Ub, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase,
            and_true, true_and, not_not] at hw
          exact Finset.mem_singleton.mpr hw
      have hcyc_S0 := ih _ hlt_S0 (G.induce (S0 : Set V)) ⟨b, by simp [S0]⟩
        rfl (by omega) hconn_S0 hdeg_S0
      obtain ⟨W, inst, B, dec, root, f, hsize, htwo, hd, mark, fringe⟩ := hcyc_S0
      let g : G.induce (S0 : Set V) ↪g G := Embedding.induce _
      refine hno ⟨W,inst,B,dec,root,f.trans g,hsize,htwo,hd,?_,?_⟩
      · intro v he
        change (f v).val=r at he
        apply mark
        apply Subtype.ext
        exact (mem_union.mp (f v).property).elim
          (fun hv => (hr_not_C0 (he ▸ hv)).elim) mem_singleton.mp
      · intro v z e hout
        change G.Adj (f v).val z at e
        by_cases hz : z ∈ S0
        · apply fringe v ⟨z,hz⟩ e
          rintro ⟨a,ha⟩
          exact hout ⟨a,congrArg Subtype.val ha⟩
        · apply mark
          apply Subtype.ext
          apply mem_singleton.mp
          apply (mem_union.mp (f v).property).resolve_left
          intro hv
          have zb : z ≠ b := fun he => hz (mem_union_right _ (mem_singleton.mpr he))
          exact compIn_no_edge_out hv (mem_erase.mpr ⟨zb,mem_univ _⟩)
            (fun hzC => hz (mem_union_left _ hzC)) e
    exact hno ⟨V,inferInstance,G,inferInstance,r,RelEmbedding.refl _,hcard3,h2G,hdeg,
      fun _ h => h,fun _ w _ h => (h ⟨w,rfl⟩).elim⟩

theorem exists_end_block_except {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (r : V) (hn : 3 ≤ Fintype.card V)
    (hc : G.Connected) (hd : ∀ v ≠ r, k ≤ G.degree v) : HasEndBlock G k r :=
  findBlock hk _ G r rfl hn hc hd

theorem exists_block_except {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (r : V) (hn : 3 ≤ Fintype.card V)
    (hc : G.Connected) (hd : ∀ v ≠ r, k ≤ G.degree v) : HasBlock G k := by
  obtain ⟨W,i,B,d,b,f,hs,ht,hv,_⟩ := exists_end_block_except G hk r hn hc hd
  exact ⟨W,i,B,d,b,⟨f⟩,hs,ht,hv⟩

theorem exists_block {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (hc : G.Connected) (hd : k ≤ G.minDegree) :
    HasBlock G k := by
  obtain ⟨r⟩ := hc.nonempty
  have hr := hd.trans (G.minDegree_le_degree r)
  have hcard := G.degree_lt_card_verts r
  exact exists_block_except G hk r (by omega) hc fun v _ => hd.trans (G.minDegree_le_degree v)

theorem divisible_of_block {k : ℕ} (hk : 2 ≤ k)
    (solve : ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W)
      [DecidableRel B.Adj] (r : W), 3 ≤ Fintype.card W → IsTwoConn B →
      (∀ v ≠ r, k ≤ B.degree v) → ∃ m ∈ B.cycleLengths, k ∣ m)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hd : k ≤ G.minDegree) : ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  obtain ⟨W, inst, B, dec, r, ⟨f⟩, hs, ht, hv⟩ := exists_block G hk hc hd
  obtain ⟨m, ⟨v, w, hw, rfl⟩, hm⟩ := solve B r hs ht hv
  exact ⟨w.length, ⟨f v, w.map f.toHom, hw.map f.injective, by simp⟩, hm⟩

end DeanBlocks

namespace DeanBlocks
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] in
private theorem cross_avoiding (ht : IsTwoConn G) (S : Finset V) (r : V)
    {a b : V} (ha : a ∈ S) (hb : b ∉ S) (har : a ≠ r) (hbr : b ≠ r) :
    ∃ u ∈ S, ∃ v ∉ S, u ≠ r ∧ v ≠ r ∧ G.Adj u v := by
  obtain ⟨w,hs⟩ := (reachable_induce_iff (U := {v | v ≠ r}) har hbr).mp
    ((ht.2 r) ⟨a,har⟩ ⟨b,hbr⟩)
  obtain ⟨u,hu,v,hv,e,hv',q,hq⟩ := first_exit S ha hb w
  exact ⟨u,hu,v,hv,hs u (hq u q.end_mem_support).2,hs v hv',e⟩

theorem disjoint_attachment_edges (ht : IsTwoConn G) (S : Finset V) {x y : V}
    (hx : x ∈ S) (hy : y ∉ S) (hadj : G.Adj x y)
    (hx' : ∃ a ∈ S, a ≠ x) (hy' : ∃ b ∉ S, b ≠ y) :
    ∃ u ∈ S, ∃ v ∉ S, ∃ w ∉ S, u ≠ x ∧ v ≠ w ∧ G.Adj x v ∧ G.Adj u w := by
  classical
  by_cases alt : ∃ u ∈ S, ∃ w ∉ S, u ≠ x ∧ w ≠ y ∧ G.Adj u w
  · obtain ⟨u,hu,w,hw,hux,hwy,e⟩ := alt
    exact ⟨u,hu,y,hy,w,hw,hux,Ne.symm hwy,hadj,e⟩
  obtain ⟨a,ha,hax⟩ := hx'
  obtain ⟨b,hb,hby⟩ := hy'
  obtain ⟨u,hu,w,hw,hux,_,e⟩ := cross_avoiding ht S x ha hy hax (fun h => hy (h ▸ hx))
  have he : w=y := by by_contra hh; exact alt ⟨u,hu,w,hw,hux,hh,e⟩
  subst w
  obtain ⟨s,hs,t,houtside,_,hty,edge⟩ := cross_avoiding ht S y hx hb (fun h => hy (h ▸ hx)) hby
  have he : s=x := by by_contra hh; exact alt ⟨s,hs,t,houtside,hh,hty,edge⟩
  exact ⟨u,hu,t,houtside,y,hy,hux,hty,he ▸ edge,e⟩

end DeanBlocks

namespace DeanProgressions
open SimpleGraph

def Run (S : Set ℕ) (a d n : ℕ) : Prop := ∀ i < n, a + d * i ∈ S

def Admissible (S : Set ℕ) (n : ℕ) : Prop :=
  ∃ a d, (d = 1 ∨ d = 2) ∧ Run S a d n

private theorem next_multiple {k : ℕ} (hk : 0 < k) (a : ℕ) :
    ∃ i < k, k ∣ a + i := by
  by_cases h : a % k = 0
  · exact ⟨0, hk, by simpa using Nat.dvd_of_mod_eq_zero h⟩
  · have hr := Nat.mod_lt a hk
    refine ⟨k - a % k, by omega, Nat.dvd_of_mod_eq_zero ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show k - a % k < k by omega),
      show a % k + (k - a % k) = k by omega, Nat.mod_self]

theorem divisible_of_consecutive {S : Set ℕ} {a k : ℕ} (hk : 0 < k)
    (h : Run S a 1 k) : ∃ m ∈ S, k ∣ m := by
  obtain ⟨i, hi, hm⟩ := next_multiple hk a
  exact ⟨_, by simpa using h i hi, hm⟩

theorem divisible_of_even_step_two {S : Set ℕ} {a q : ℕ} (hq : 0 < q)
    (he : Even a) (h : Run S a 2 q) : ∃ m ∈ S, (2*q) ∣ m := by
  obtain ⟨b, hb⟩ := he
  obtain ⟨i, hi, hm⟩ := next_multiple hq b
  refine ⟨_, h i hi, ?_⟩
  rw [show a + 2*i = 2*(b+i) by omega]
  exact Nat.mul_dvd_mul_left 2 hm

theorem add_same_step {X Y Z : Set ℕ} {a b d s t : ℕ}
    (hx : Run X a d (s+1)) (hy : Run Y b d (t+1))
    (hs : ∀ x ∈ X, ∀ y ∈ Y, x + y ∈ Z) : Run Z (a+b) d (s+t+1) := by
  intro i hi
  let j := min i s
  have hj : j ≤ s := Nat.min_le_right _ _
  have hji : j ≤ i := Nat.min_le_left _ _
  have hl : i-j ≤ t := by dsimp [j]; omega
  have h := hs _ (hx j (by omega)) _ (hy (i-j) (by omega))
  rwa [show a + d*j + (b + d*(i-j)) = a+b+d*i by
    have hsum : j + (i-j) = i := by omega
    linear_combination (norm := ring_nf) d * hsum] at h

theorem add_mixed_steps {X Y Z : Set ℕ} {a b s t : ℕ}
    (hx : Run X a 2 (s+1)) (hy : Run Y b 1 (t+2))
    (hs : ∀ x ∈ X, ∀ y ∈ Y, x + y ∈ Z) : Run Z (a+b) 1 (2*s+t+2) := by
  intro i hi
  let j := min (i/2) s
  have hj : j ≤ s := Nat.min_le_right _ _
  have hj2 : 2*j ≤ i := by dsimp [j]; omega
  have hl : i-2*j < t+2 := by dsimp [j]; omega
  have h := hs _ (hx j (by omega)) _ (hy (i-2*j) hl)
  rwa [show a+2*j+(b+1*(i-2*j)) = a+b+1*i by omega] at h

def Through {V : Type*} (G : SimpleGraph V) (x y : V) (S : Set V) : Set ℕ :=
  {m | ∃ p : G.Walk x y, p.IsPath ∧ p.length = m ∧
    ∀ v ∈ p.support, v = x ∨ v = y ∨ v ∈ S}

private theorem cons_support {V : Type*} {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    p.support = x :: p.support.tail := by cases p <;> rfl

theorem sum_through {V : Type*} {G : SimpleGraph V} {x y : V} {S T : Set V}
    (hne : x ≠ y) (hdis : Disjoint S T) {a b : ℕ}
    (ha : a ∈ Through G x y S) (hb : b ∈ Through G x y T) :
    a+b ∈ insert 2 G.cycleLengths := by
  obtain ⟨p, hp, rfl, hs⟩ := ha
  obtain ⟨q, hq, rfl, ht⟩ := hb
  by_cases h : p.length + q.length = 2
  · exact Or.inl h
  apply Or.inr
  have pos {u v : V} (w : G.Walk u v) (huv : u ≠ v) : 0 < w.length := by
    cases w with
    | nil => exact (huv rfl).elim
    | cons => simp
  have hp' := pos p hne
  have hq' := pos q hne
  have htail : p.support.tail.Disjoint q.reverse.support.tail := by
    apply List.disjoint_left.mpr
    intro v hv hw
    have np := hp.support_nodup
    rw [cons_support p, List.nodup_cons] at np
    have nq := hq.reverse.support_nodup
    rw [cons_support q.reverse, List.nodup_cons] at nq
    have nx : v ≠ x := fun he => np.1 (he ▸ hv)
    have ny : v ≠ y := fun he => nq.1 (he ▸ hw)
    have hs' := hs v (List.mem_of_mem_tail hv)
    have ht' := ht v (by simpa using List.mem_of_mem_tail hw)
    exact Set.disjoint_left.mp hdis (hs'.resolve_left nx |>.resolve_left ny)
      (ht'.resolve_left nx |>.resolve_left ny)
  refine ⟨x, p.append q.reverse, hp.isCycle_append hq.reverse htail ?_, by simp⟩
  rw [Walk.length_reverse]
  omega

theorem even_bipartite_half {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool)
    {q : ℕ} (hq : 2 ≤ q) (h : Admissible G.cycleLengths q) :
    ∃ m ∈ G.cycleLengths, 2*q ∣ m := by
  have he : ∀ m ∈ G.cycleLengths, Even m := by
    rintro m ⟨v,w,_,rfl⟩
    exact (c.even_length_iff_congr w).2 Iff.rfl
  obtain ⟨a,d,hd,hr⟩ := h
  have h0 := he _ (hr 0 (by omega))
  have h1 := he _ (hr 1 (by omega))
  simp only [Nat.mul_zero, Nat.add_zero] at h0
  rcases hd with rfl | rfl
  · obtain ⟨b,hb⟩ := h0
    obtain ⟨t,ht⟩ := h1
    omega
  · exact divisible_of_even_step_two (by omega) h0 hr

end DeanProgressions

namespace DeanSeparations
open SimpleGraph

def addEdge {W : Type*} (G : SimpleGraph W) (x y : W) : SimpleGraph W where
  Adj a b := G.Adj a b ∨ (x ≠ y ∧ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hne, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun a h ↦ by
    rcases h with h | ⟨hne, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
    · exact G.ne_of_adj h rfl
    · exact hne h2
    · exact hne h2.symm⟩

instance instDecidableRelAddEdge {W : Type*} [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (x y : W) : DecidableRel (addEdge G x y).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (G.Adj a b ∨ _))

lemma le_addEdge {W : Type*} (G : SimpleGraph W) (x y : W) : G ≤ addEdge G x y :=
  fun _ _ h ↦ Or.inl h

lemma addEdge_adj_self {W : Type*} (G : SimpleGraph W) {x y : W} (hxy : x ≠ y) :
    (addEdge G x y).Adj x y :=
  Or.inr ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩

theorem connected_of_accessible_projection {A B : Type*} {H : SimpleGraph A} {T : SimpleGraph B}
    (e : B ↪ A) (b : B) (hc : ∀ u v, H.Reachable (e u) (e v))
    (inside : ∀ u v, H.Adj (e u) (e v) → T.Adj u v)
    (cross : ∀ u v, H.Adj (e u) v → v ∉ Set.range e → u = b ∨ T.Adj u b) :
    T.Connected := by
  classical
  let f (v : A) : B := if h : v ∈ Set.range e then h.choose else b
  have retract (u : B) : f (e u) = u := by
    have hu : e u ∈ Set.range e := ⟨u, rfl⟩
    exact (dif_pos hu).trans (e.injective hu.choose_spec)
  have bridge {u v : A} (hu : u ∈ Set.range e) (hv : v ∉ Set.range e) (h : H.Adj u v) :
      T.Reachable (f u) (f v) := by
    obtain ⟨t,rfl⟩ := hu
    rw [retract, show f v = b from dif_neg hv]
    exact (cross t v h hv).elim (fun he => he ▸ Reachable.refl _) Adj.reachable
  have step {u v : A} (h : H.Adj u v) : T.Reachable (f u) (f v) := by
    by_cases hu : u ∈ Set.range e <;> by_cases hv : v ∈ Set.range e
    · obtain ⟨t,rfl⟩ := hu
      obtain ⟨s,rfl⟩ := hv
      rw [retract,retract]
      exact (inside t s h).reachable
    · exact bridge hu hv h
    · exact (bridge hv hu h.symm).symm
    · simp only [f, dif_neg hu, dif_neg hv]
      exact Reachable.refl _
  have follows {u v : A} (p : H.Walk u v) : T.Reachable (f u) (f v) := by
    induction p with
    | nil => exact Reachable.refl _
    | cons h _ ih => exact (step h).trans ih
  refine @Connected.mk _ T (fun u v => ?_) ⟨b⟩
  obtain ⟨p⟩ := hc u v
  simpa only [retract] using follows p

private theorem connected_projection {A B : Type*} {H : SimpleGraph A} {T : SimpleGraph B}
    (hc : H.Connected) (e : B ↪ A) (b : B)
    (inside : ∀ u v, H.Adj (e u) (e v) → T.Adj u v)
    (cross : ∀ u v, H.Adj (e u) v → v ∉ Set.range e → u = b ∨ T.Adj u b) :
    T.Connected := by
  exact connected_of_accessible_projection e b (fun u v => hc (e u) (e v)) inside cross

def Boundary {V : Type*} (G : SimpleGraph V) (W : Set V) (x y : W) : Prop :=
  ∀ (a : W) (v : V), G.Adj a.val v → v ∉ W → a = x ∨ a = y

theorem rooted_side {V : Type*} {G : SimpleGraph V}
    (hc : G.Connected) (hdel : ∀ r : V, (G.induce {v | v ≠ r}).Connected)
    {W : Set V} {x y : W} (hne : x ≠ y) (hb : Boundary G W x y) :
    let B := addEdge (G.induce W) x y
    B.Connected ∧ ∀ r : W, (B.induce {v | v ≠ r}).Connected := by
  let B := addEdge (G.induce W) x y
  have hxy : B.Adj x y := addEdge_adj_self _ hne
  have clique {a b : W} (ha : a = x ∨ a = y) (hb : b = x ∨ b = y) : a = b ∨ B.Adj a b := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hxy
    · exact Or.inr hxy.symm
    · exact Or.inl rfl
  constructor
  · apply connected_projection hc (Function.Embedding.subtype W) x (fun _ _ h => Or.inl h)
    intro u v h hv
    exact clique (hb u v h (fun hin => hv ⟨⟨v,hin⟩,rfl⟩)) (Or.inl rfl)
  · intro r
    classical
    have pick : ∃ b : W, (b = x ∨ b = y) ∧ b ≠ r := by
      by_cases h : x = r
      · exact ⟨y, Or.inr rfl, by grind⟩
      · exact ⟨x, Or.inl rfl, h⟩
    obtain ⟨b, hroot, hbr⟩ := pick
    let e : {a : W // a ≠ r} ↪ {v : V // v ≠ r.val} :=
      ⟨fun a => ⟨a.val.val, fun h => a.property (Subtype.ext h)⟩,
       fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t => t.val) h))⟩
    apply connected_projection (hdel r.val) e ⟨b,hbr⟩ (fun _ _ h => Or.inl h)
    intro a v h hv
    have outside : v.val ∉ W := by
      intro hin
      exact hv ⟨⟨⟨v.val,hin⟩, fun eq => v.property (congrArg Subtype.val eq)⟩, rfl⟩
    exact (clique (hb a.val v.val h outside) hroot).imp Subtype.ext id

theorem degree_on_side {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W : Set V} [DecidablePred (· ∈ W)] {x y : W}
    (hb : Boundary G W x y) (v : W) (hx : v ≠ x) (hy : v ≠ y) :
    (G.induce W).degree v = G.degree v.val := by
  apply degree_induce_of_neighborSet_subset
  intro u hu
  by_contra h
  exact (hb v u hu h).elim hx hy

end DeanSeparations

namespace DeanSeparations
open SimpleGraph DeanProgressions

def RootedPathTheorem (k : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (x y : V), x ≠ y → 4 ≤ Fintype.card V →
    (addEdge H x y).Connected → (∀ r, ((addEdge H x y).induce {v | v ≠ r}).Connected) →
    (∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → u ≠ v → k ≤ H.degree u ∨ k ≤ H.degree v) →
    Admissible (Through H x y Set.univ) (k-1)

theorem paths_on_side {k : ℕ} (hpaths : RootedPathTheorem k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hdel : ∀ r, (G.induce {v | v ≠ r}).Connected)
    (r : V) (hd : ∀ v ≠ r, k ≤ G.degree v)
    {W : Set V} [DecidablePred (· ∈ W)] (hsize : 4 ≤ Fintype.card W)
    (x y : W) (hne : x ≠ y) (hb : Boundary G W x y) :
    Admissible (Through G x.val y.val (W \ {x.val,y.val})) (k-1) := by
  obtain ⟨hconn,hdelete⟩ := rooted_side hc hdel hne hb
  have degree := fun v hx hy => degree_on_side hb v hx hy
  obtain ⟨a,d,hstep,hprog⟩ := hpaths (G.induce W) x y hne hsize hconn hdelete (by
    intro u v hux huy hvx hvy huv
    rw [degree u hux huy, degree v hvx hvy]
    by_cases hur : u.val = r
    · exact Or.inr (hd _ fun hvr => huv (Subtype.ext (hur.trans hvr.symm)))
    · exact Or.inl (hd _ hur))
  refine ⟨a,d,hstep,?_⟩
  intro i hi
  obtain ⟨p,hp,hpLen,_⟩ := hprog i hi
  let f : G.induce W ↪g G := Embedding.induce W
  have lifted : a+d*i ∈ Through G (f x) (f y) (W \ {x.val,y.val}) := by
    refine ⟨p.map f.toHom, hp.map f.injective, by simpa using hpLen, ?_⟩
    intro v hv
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨t,_,rfl⟩ := hv
    change t.val = x.val ∨ t.val = y.val ∨ t.val ∈ W \ {x.val,y.val}
    by_cases hx : t.val = x.val
    · exact Or.inl hx
    by_cases hy : t.val = y.val
    · exact Or.inr (Or.inl hy)
    exact Or.inr (Or.inr ⟨t.property, by simp [hx,hy]⟩)
  exact lifted

end DeanSeparations

namespace DeanSeparations
open SimpleGraph DeanBlocks DeanProgressions DeanPolygons

theorem paths_from_end_block {V W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {B : SimpleGraph W} [DecidableRel B.Adj] {k : ℕ}
    (paths : RootedPathTheorem k) (hc : G.Connected) (f : B ↪g G) (b : W)
    (hs : 4 ≤ Fintype.card W) (ht : IsTwoConn B) (hd : ∀ v ≠ b, k ≤ B.degree v)
    (boundary : ∀ v w, G.Adj (f v) w → w ∉ Set.range f → v=b)
    (u : W) (hub : u ≠ b) (v : V) (hne : f u ≠ v) :
    Admissible (Through G (f u) v Set.univ) (k-1) := by
  classical
  let S := Set.range f
  have family (t : W) (hut : u ≠ t) :
      ∃ a d, (d=1 ∨ d=2) ∧ ∀ i<k-1, PathIn G S (f u) (f t) (a+d*i) := by
    have aug : B ≤ addEdge B u t := le_addEdge _ _ _
    obtain ⟨a,d,step,run⟩ := paths B u t hut hs (ht.1.mono aug)
      (fun r => (ht.2 r).mono (fun _ _ h => Or.inl h)) (by
        intro v w _ _ _ _ h
        by_cases eq : v=b
        · exact Or.inr (hd w (fun he => h (eq.trans he.symm)))
        · exact Or.inl (hd v eq))
    refine ⟨a,d,step,fun i hi => ?_⟩
    obtain ⟨w,hw,hl,_⟩ := run i hi
    refine ⟨w.map f.toHom,hw.map f.injective,by simpa using hl,?_⟩
    intro z hz
    rw [Walk.support_map,List.mem_map] at hz
    obtain ⟨w,_,rfl⟩ := hz
    exact ⟨w,rfl⟩
  by_cases hv : v ∈ S
  · obtain ⟨t,rfl⟩ := hv
    obtain ⟨a,d,step,h⟩ := family t (fun e => hne (congrArg f e))
    refine ⟨a,d,step,fun i hi => ?_⟩
    obtain ⟨p,hp,hl,_⟩ := h i hi
    exact ⟨p,hp,hl,by simp⟩
  let T := {w : V | w=f b ∨ w ∉ S}
  let C : T := ⟨f b,Or.inl rfl⟩
  let Y : T := ⟨v,Or.inr hv⟩
  let incl := Function.Embedding.subtype T
  have htconn : (G.induce T).Connected := by
    apply connected_of_accessible_projection incl C (fun a b => hc (incl a) (incl b))
      (fun _ _ h => h)
    intro a w h hw
    have hout : w ∉ T := fun hin => hw ⟨⟨w,hin⟩,rfl⟩
    have win : w ∈ S := by by_contra miss; exact hout (Or.inr miss)
    obtain ⟨z,rfl⟩ := win
    left
    apply Subtype.ext
    exact a.property.resolve_right (fun ha => hout (Or.inl (congrArg f (boundary z a.val h.symm ha))))
  obtain ⟨q⟩ := htconn C Y
  let p := q.toPath
  let e : G.induce T ↪g G := Embedding.induce T
  have tail : PathIn G T (e C) (e Y) p.val.length := by
    refine ⟨p.val.map e.toHom,p.property.map e.injective,by simp,?_⟩
    intro w hw
    rw [Walk.support_map,List.mem_map] at hw
    obtain ⟨t,_,rfl⟩ := hw
    exact t.property
  obtain ⟨a,d,step,run⟩ := family b hub
  refine ⟨a+p.val.length,d,step,fun i hi => ?_⟩
  obtain ⟨w,hw,hl,_⟩ := join_paths (run i hi) tail (fun _ hin ht => ht.resolve_right (fun h => h hin))
  exact ⟨w,hw,hl.trans (by omega),by simp⟩

end DeanSeparations

namespace DeanShortest
open SimpleGraph DeanProgressions DeanPolygons DeanSeparations DeanBlocks Finset
variable {V : Type} {G : SimpleGraph V}

theorem with_attachments {S : Set V} {a b x y l} (p : PathIn G S a b l)
    (xa : G.Adj x a) (yb : G.Adj y b) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) :
    PathIn G (insert x (insert y S)) x y (l+2) := by
  obtain ⟨w,hw,hl,hs⟩ := p
  let q := w.cons xa
  have hq : q.IsPath := hw.cons (fun h => hx (hs _ h))
  let t := q.reverse.cons yb
  have ht : t.IsPath := hq.reverse.cons (by
    simp only [Walk.support_reverse,List.mem_reverse,q,Walk.support_cons,List.mem_cons,not_or]
    exact ⟨Ne.symm hxy,fun h => hy (hs _ h)⟩)
  refine ⟨t.reverse,ht.reverse,by simp [t,q,hl],?_⟩
  intro z hz
  simp only [t,q,Walk.support_reverse,List.mem_reverse,Walk.support_cons,List.mem_cons] at hz
  exact hz.elim (fun h => Or.inr (Or.inl h)) (fun h => h.imp_right fun h => Or.inr (hs _ h))

def ComponentPaths (G : SimpleGraph V) (M : Set V) (n : ℕ) (f : ℕ → V) (count : ℕ) : Prop :=
  ∃ A : Bool → ℕ, (∀ i, A i<n) ∧ (∀ i, A i ≠ A (!i)) ∧
    ∃ a d, (d=1 ∨ d=2) ∧ ∀ i j, j<count →
      PathIn G (insert (f (A i)) (insert (f (A (!i))) M)) (f (A i)) (f (A (!i))) (a+d*j+2)

end DeanShortest

namespace DeanPolygons
open SimpleGraph DeanShortest DeanProgressions Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
theorem PathIn.prepend_fresh {S : Set V} {x y z : V} {l : ℕ} (p : PathIn G S y z l)
    (xy : G.Adj x y) (xo : x ∉ S) : PathIn G (insert x S) x z (l+1) := by
  obtain ⟨w,hw,hl,hs⟩ := p
  refine ⟨w.cons xy,hw.cons (fun h => xo (hs _ h)),by simp [hl],?_⟩
  intro v hv
  exact (List.mem_cons.mp hv).imp_right (hs v)

end DeanPolygons

namespace DeanPolygons
open SimpleGraph DeanProgressions
variable {V : Type} {G : SimpleGraph V}

def CoreParity (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ p < 2, ∃ l, PathIn G S x y l ∧ l%2=p

theorem odd_boundary_parity {n f} (b : BoundaryOrder G n f) (odd : Odd n) :
    CoreParity G (vertexSet f n) := by
  have hn := Nat.odd_iff.mp odd
  have pick {i j : ℕ} (lt : i<j) (hj : j<n) (p : ℕ) (hp : p<2) :
      ∃ l, PathIn G (vertexSet f n) (f i) (f j) l ∧ l%2=p := by
    obtain ⟨u,v⟩ := b.arcs lt hj
    by_cases eq : (j-i)%2=p
    · exact ⟨_,u,eq⟩
    · exact ⟨_,v,by omega⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ ne p hp
  rcases lt_or_gt_of_ne (fun h => ne (congrArg f h)) with h|h
  · exact pick h hj p hp
  · obtain ⟨l,P,par⟩ := pick h hi p hp
    exact ⟨l,P.rev,par⟩

theorem trigonal_core_parity {n f} (p : EarPolygon G 1 n f) (hn : 3 ≤ n) :
    CoreParity G (vertexSet f n) := by
  induction p with
  | edge _ => omega
  | @rotate n f g old r hr eq ih =>
    have setEq : vertexSet g n=vertexSet f n := by
      ext v
      constructor
      · rintro ⟨j,hj,rfl⟩
        exact ⟨_,Nat.mod_lt _ (by omega),(eq j hj).symm⟩
      · rintro ⟨j,hj,rfl⟩
        by_cases le : r ≤ j
        · exact ⟨j-r,by omega,by rw [eq _ (by omega),Nat.sub_add_cancel le,Nat.mod_eq_of_lt hj]⟩
        · exact ⟨n-r+j,by omega,by rw [eq _ (by omega),show n-r+j+r=j+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]⟩
    exact setEq ▸ ih hn
  | @grow n f g old b eq ih =>
    by_cases small : n=2
    · apply odd_boundary_parity b
      exact ⟨1,by omega⟩
    have size := old.boundary.size
    have prev := ih (by omega)
    let S := vertexSet f n
    have same : vertexSet g (n+1)=insert (g n) S := by
      ext v
      constructor
      · rintro ⟨i,hi,rfl⟩
        by_cases last : i=n
        · exact Or.inl (congrArg g last)
        · exact Or.inr ⟨i,by omega,eq i (by omega)⟩
      · rintro (rfl|⟨i,hi,rfl⟩)
        · exact ⟨n,by omega,rfl⟩
        · exact ⟨i,by omega,(eq i hi).symm⟩
    have fresh : g n ∉ S := by
      rintro ⟨i,hi,h⟩
      have := b.inj i (by omega) n (by omega) ((eq i hi).symm.trans h)
      omega
    rw [same]
    have via {y : V} (ys : y ∈ S) (p : ℕ) (hp : p<2) :
        ∃ l, PathIn G (insert (g n) S) (g n) y l ∧ l%2=p := by
      have ports : ∃ w ∈ S, w ≠ y ∧ G.Adj (g n) w := by
        by_cases h : g 0=y
        · refine ⟨g (n-1),⟨n-1,by omega,eq _ (by omega)⟩,fun e => ?_,?_⟩
          · have := b.inj (n-1) (by omega) 0 (by omega) (e.trans h.symm)
            omega
          · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using (b.step (n-1) (by omega)).symm
        · exact ⟨g 0,⟨0,by omega,eq _ (by omega)⟩,h,by simpa using b.close⟩
      obtain ⟨w,ws,wy,e⟩ := ports
      obtain ⟨l,P,par⟩ := prev w ws y ys wy (1-p) (by omega)
      exact ⟨_,P.prepend_fresh e fresh,by omega⟩
    rintro x (rfl|xs) y (rfl|ys) ne p hp
    · exact (ne rfl).elim
    · exact via ys p hp
    · obtain ⟨l,P,par⟩ := via xs p hp
      exact ⟨l,P.rev,par⟩
    · obtain ⟨l,P,par⟩ := prev x xs y ys ne p hp
      exact ⟨l,P.enlarge (Set.subset_insert ..),par⟩

end DeanPolygons

namespace DeanShortest
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations
variable {V : Type} {G : SimpleGraph V}

private theorem add_linked_paths {S T M N X : Set V} {x y u v : V} (ne : x ≠ y)
    (hd : Disjoint M N) (hm : Disjoint M X) (hn : Disjoint N X)
    (sx : S ⊆ X) (tx : T ⊆ X) (st : Disjoint S T)
    {a b c e : ℕ} (P : PathIn G S x u a) (Q : PathIn G T y v b)
    (L : PathIn G (insert x (insert y M)) x y c) (R : PathIn G (insert u (insert v N)) u v e)
    (large : 2 < c+(a+e+b)) : c+(a+e+b) ∈ G.cycleLengths := by
  have endmem {F : Set V} {x y : V} {n : ℕ} (p : PathIn G F x y n) : y ∈ F := by
    obtain ⟨w,_,_,s⟩ := p
    exact s _ w.end_mem_support
  have us := endmem P
  have vt := endmem Q
  let K := insert u (insert v N)
  have meet : JoinAt S K u := by
    intro z zs h
    rcases h with eq|eq|zn
    · exact eq
    · exact (Set.disjoint_left.mp st zs (eq ▸ vt)).elim
    · exact (Set.disjoint_left.mp hn zn (sx zs)).elim
  have meet' : JoinAt (S ∪ K) T v := by
    rintro z (zs|eq|eq|zn) zt
    · exact (Set.disjoint_left.mp st zs zt).elim
    · exact (Set.disjoint_left.mp st (eq ▸ us) zt).elim
    · exact eq
    · exact (Set.disjoint_left.mp hn zn (tx zt)).elim
  obtain ⟨p,hp,lp,s⟩ := join_paths (join_paths P R meet) Q.rev meet'
  have other : a+e+b ∈ Through G x y (N ∪ X) := by
    refine ⟨p,hp,lp,fun z hz => Or.inr (Or.inr ?_)⟩
    rcases s z hz with (zs|(eq|eq|zn))|zt
    · exact Or.inr (sx zs)
    · exact Or.inr (sx (eq ▸ us))
    · exact Or.inr (tx (eq ▸ vt))
    · exact Or.inl zn
    · exact Or.inr (tx zt)
  exact (sum_through ne (Set.disjoint_union_right.mpr ⟨hd,hm⟩) L other).resolve_left (by change c+(a+e+b) ≠ 2; omega)

theorem even_component_sum {q n f} (hq : 0<q) (boundary : BoundaryOrder G n f)
    (parity : CoreParity G (vertexSet f n)) {M N : Set V} (hd : Disjoint M N)
    (hm : Disjoint M (vertexSet f n)) (hn : Disjoint N (vertexSet f n)) {s t : ℕ}
    (ms : q ≤ s) (mt : q ≤ t) (total : 2*q+1 ≤ s+t)
    (left : ComponentPaths G M n f s) (right : ComponentPaths G N n f t) :
    ∃ z ∈ G.cycleLengths, 2*q ∣ z := by
  by_contra miss
  have stepOne {X : Set V} (dis : Disjoint X (vertexSet f n)) {a d count : ℕ}
      (ds : d=1 ∨ d=2) (enough : q ≤ count) {x y : V}
      (xc : x ∈ vertexSet f n) (yc : y ∈ vertexSet f n) (xy : x ≠ y)
      (F : ∀ i<count, PathIn G (insert x (insert y X)) x y (a+d*i+2)) : d=1 := by
    rcases ds with h|rfl
    · exact h
    exfalso
    apply miss
    obtain ⟨l,P,par⟩ := parity x xc y yc xy (a%2) (by omega)
    have pos : 0<l := by
      obtain ⟨p,_,len,_⟩ := P
      by_contra! zero
      exact xy (Walk.exists_length_eq_zero_iff.mp ⟨p,by omega⟩)
    obtain ⟨w,hw,lw,ws⟩ := P
    have inner : l ∈ Through G x y (vertexSet f n) := ⟨w,hw,lw,fun z hz => Or.inr (Or.inr (ws _ hz))⟩
    apply divisible_of_even_step_two (a := a+2+l) hq (Nat.even_iff.mpr (by omega))
    intro i hi
    have cyc := (sum_through xy dis (show a+2*i+2 ∈ Through G x y X from F i (by omega)) inner).resolve_left
      (by change a+2*i+2+l ≠ 2; omega)
    convert cyc using 1; omega
  obtain ⟨A,ab,ad,a,d,ds,L⟩ := left
  obtain ⟨B,bb,bd,c,e,es,R⟩ := right
  have ain (i : Bool) : f (A i) ∈ vertexSet f n := ⟨_,ab _,rfl⟩
  have bin (i : Bool) : f (B i) ∈ vertexSet f n := ⟨_,bb _,rfl⟩
  have ane (i : Bool) : f (A i) ≠ f (A (!i)) := fun h => ad _ (boundary.inj _ (ab _) _ (ab _) h)
  have bne (i : Bool) : f (B i) ≠ f (B (!i)) := fun h => bd _ (boundary.inj _ (bb _) _ (bb _) h)
  obtain rfl := stepOne hm ds ms (ain false) (ain _) (ane false) (L false)
  obtain rfl := stepOne hn es mt (bin false) (bin _) (bne false) (R false)
  obtain ⟨i,j,S,T,l,m,sx,tx,st,P,Q⟩ := disjoint_arcs boundary A B ab bb ad bd
  apply miss
  apply divisible_of_consecutive (a := a+2+(l+(c+2)+m)) (by omega : 0<2*q)
  intro z hz
  let b := min z (s-1)
  have small := Nat.min_le_left z (s-1)
  have last := Nat.min_le_right z (s-1)
  have h := add_linked_paths (ane i) hd hm hn sx tx st P Q (L i b (by omega))
    (R j (z-b) (by dsimp [b]; omega)) (by omega)
  convert h using 1; omega

end DeanShortest

namespace DeanShortest
open SimpleGraph SimpleGraph.Walk
variable {V : Type*} {G : SimpleGraph V}

theorem complementary_arcs {o x y : V} (c : G.Walk o o) (hc : c.IsCycle)
    (hx : x ∈ c.support) (hy : y ∈ c.support) (hne : x ≠ y) :
    ∃ p q : G.Walk x y, p.IsPath ∧ q.IsPath ∧ p.length + q.length = c.length ∧
      p.support ⊆ c.support ∧ q.support ⊆ c.support := by
  classical
  let w := c.rotate x hx
  have hw : w.IsCycle := hc.rotate hx
  have hy' : y ∈ w.support := (c.mem_support_rotate_iff x hx).mpr hy
  let a := w.takeUntil y hy'
  let b := w.dropUntil y hy'
  have eq : a.append b = w := w.take_spec hy'
  have hlen : a.length + b.length = c.length := by
    rw [← Walk.length_append, eq, Walk.length_rotate]
  have ha : a.IsPath := hw.isPath_takeUntil hy'
  have hb : b.IsPath := (eq.symm ▸ hw).isPath_of_append_right (Walk.not_nil_of_ne hne)
  have sub : w.support ⊆ c.support := fun _ h => (c.mem_support_rotate_iff x hx).mp h
  refine ⟨a,b.reverse,ha,hb.reverse,by simpa using hlen,?_,?_⟩
  · exact fun _ h => sub ((w.support_takeUntil_prefix_support hy').sublist.subset h)
  · intro v hv
    have hvb : v ∈ b.support := by simpa using hv
    exact sub ((w.support_dropUntil_suffix_support hy').sublist.subset hvb)

private theorem positive_length {a b : V} (w : G.Walk a b) (hne : a ≠ b) : 0 < w.length := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons => simp

theorem close_via_outside {x y z : V} {p : G.Walk x y} (hp : p.IsPath)
    (hne : x ≠ y) (hz : z ∉ p.support) (h1 : G.Adj z x) (h2 : G.Adj z y) :
    p.length+2 ∈ G.cycleLengths := by
  let q := p.reverse.cons h2
  have hq : q.IsPath := hp.reverse.cons (by simpa using hz)
  let small := q.cons h1.symm
  have hpos := positive_length p hne
  have hsmall : small.IsCycle := isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa [small] using hq, by simp [small,q]; omega⟩
  exact ⟨_,small,hsmall,by simp [small,q]⟩

end DeanShortest

namespace DeanShortest
open SimpleGraph DeanPolygons DeanBlocks Finset

private theorem mem_indexed_cycle {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u u)
    (hp : p.IsCycle) : v ∈ p.support ↔ ∃ i < p.length, p.getVert i=v := by
  constructor
  · intro h
    obtain ⟨i,hi,hle⟩ := Walk.mem_support_iff_exists_getVert.mp h
    by_cases hn : i=p.length
    · exact ⟨0,by have := hp.three_le_length; omega,by simpa [hn] using hi⟩
    · exact ⟨i,by omega,hi⟩
  · rintro ⟨i,hi,rfl⟩
    exact p.getVert_mem_support i

theorem neighbor_index_gap {V : Type*} {G : SimpleGraph V} {u z : V} (p : G.Walk u u)
    (hp : p.IsCycle) (ho : Odd p.length)
    (small : ∀ m ∈ G.cycleLengths, Odd m → p.length ≤ m) (hz : z ∉ p.support)
    {i j : ℕ} (hij : i<j) (hj : j<p.length) (ha : G.Adj z (p.getVert i))
    (hb : G.Adj z (p.getVert j)) : j-i=2 ∨ j-i=p.length-2 := by
  have b := boundary_of_cycle hp
  have ne : p.getVert i ≠ p.getVert j := fun he => by
    have := b.inj i (by omega) j hj he
    omega
  have out : z ∉ vertexSet p.getVert p.length := fun h => hz ((mem_indexed_cycle p hp).mpr h)
  obtain ⟨⟨w,hw,hl,hs⟩,⟨w',hw',hl',hs'⟩⟩ := b.arcs hij hj
  have h := close_via_outside hw ne (fun h => out (hs _ h)) ha hb
  have h' := close_via_outside hw' ne (fun h => out (hs' _ h)) ha hb
  have par := Nat.odd_iff.mp ho
  by_cases oddgap : (j-i)%2=1
  · have := small _ h (Nat.odd_iff.mpr (by omega))
    omega
  · have := small _ h' (Nat.odd_iff.mpr (by omega))
    omega

theorem odd_cycle_neighbor_bound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u z : V} (p : G.Walk u u) (hp : p.IsCycle)
    (ho : Odd p.length) (hf : 5 ≤ p.length)
    (small : ∀ m ∈ G.cycleLengths, Odd m → p.length ≤ m) (hz : z ∉ p.support) :
    ((G.neighborFinset z) ∩ p.support.toFinset).card ≤ 2 := by
  classical
  let N := G.neighborFinset z ∩ p.support.toFinset
  have idx (x : V) (hx : x ∈ N) : ∃ i < p.length, p.getVert i=x :=
    (mem_indexed_cycle p hp).mp (List.mem_toFinset.mp (mem_inter.mp hx).2)
  have edge (x : V) (hx : x ∈ N) : G.Adj z x := (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
  change N.card ≤ 2
  by_contra! many
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<N.card)
  have cx := card_erase_of_mem hx
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0<(N.erase x).card)
  have cy := card_erase_of_mem hy
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0<((N.erase x).erase y).card)
  obtain ⟨hyx,hNy⟩ := mem_erase.mp hy
  obtain ⟨hvy,hv₁⟩ := mem_erase.mp hv
  obtain ⟨hvx,hNv⟩ := mem_erase.mp hv₁
  obtain ⟨i,hi,rfl⟩ := idx x hx
  obtain ⟨j,hj,rfl⟩ := idx y hNy
  obtain ⟨l,hl,rfl⟩ := idx v hNv
  have gap (a b : ℕ) (ha : a<p.length) (hb : b<p.length) (hne : a≠b)
      (h₁ : G.Adj z (p.getVert a)) (h₂ : G.Adj z (p.getVert b)) :
      b-a=2 ∨ b-a=p.length-2 ∨ a-b=2 ∨ a-b=p.length-2 := by
    rcases lt_or_gt_of_ne hne with hab|hab
    · exact (neighbor_index_gap p hp ho small hz hab hb h₁ h₂).imp_right Or.inl
    · exact Or.inr (Or.inr (neighbor_index_gap p hp ho small hz hab ha h₂ h₁))
  have g₁ := gap j i hj hi (fun h => hyx (congrArg _ h)) (edge _ hNy) (edge _ hx)
  have g₂ := gap l i hl hi (fun h => hvx (congrArg _ h)) (edge _ hNv) (edge _ hx)
  have g₃ := gap l j hl hj (fun h => hvy (congrArg _ h)) (edge _ hNv) (edge _ hNy)
  have := Nat.odd_iff.mp ho
  omega

end DeanShortest

namespace DeanShortest
open SimpleGraph DeanPolygons DeanBlocks DeanProgressions DeanSeparations Finset

theorem outside_of_chordless {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x} (p : G.Walk x x) 
    (chordless : ∀ {a b}, a<b → b<p.length → G.Adj (p.getVert a) (p.getVert b) →
      b-a=1 ∨ b-a=p.length-1) (i) (hi : i<p.length)
    (deg : 3 ≤ G.degree (p.getVert i)) : ∃ v ∉ p.support, G.Adj (p.getVert i) v := by
  let prev := if i=0 then p.length-1 else i-1
  let next := if i+1=p.length then 0 else i+1
  by_contra! bad
  have sub : G.neighborFinset (p.getVert i) ⊆ {p.getVert prev,p.getVert next} := by
    intro v hv
    have edge := (G.mem_neighborFinset _ _).mp hv
    have hsup : v ∈ p.support := by by_contra h; exact bad v h edge
    obtain ⟨j,he,hle⟩ := Walk.mem_support_iff_exists_getVert.mp hsup
    have idx : ∃ j<p.length, p.getVert j=v := by
      by_cases hn : j=p.length
      · exact ⟨0,by omega,by simpa [hn] using he⟩
      · exact ⟨j,by omega,he⟩
    obtain ⟨j,hj,rfl⟩ := idx
    have ne : i ≠ j := fun h => edge.ne (congrArg _ h)
    have cases : j=prev ∨ j=next := by
      rcases lt_or_gt_of_ne ne with h|h
      · have := chordless h hj edge
        dsimp [prev,next]
        split_ifs <;> omega
      · have := chordless h hi edge.symm
        dsimp [prev,next]
        split_ifs <;> omega
    simpa only [mem_insert,mem_singleton] using cases.imp (congrArg _) (congrArg _)
  have := card_le_card sub
  have := card_le_two (a := p.getVert prev) (b := p.getVert next)
  rw [← card_neighborFinset_eq_degree] at deg
  omega

theorem good_attachment {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T : Set V} (hG : IsTwoConn G) (x : V) (hx : x ∉ T)
    {W : Type} [Fintype W] {B : SimpleGraph W} (f : B ↪g G.induce T) (b z : W) (hz : z ≠ b)
    (boundary : ∀ u w, (G.induce T).Adj (f u) w → w ∉ Set.range f → u=b) :
    ∃ u ≠ b, ∃ t ∉ T, G.Adj (f u).val t := by
  classical
  let i (w : W) : V := (f w).val
  let R := univ.image i
  have inj : Function.Injective i := fun a b eq => f.injective (Subtype.ext eq)
  have hzr : i z ∈ R := mem_image.mpr ⟨z,mem_univ _,rfl⟩
  have hxr : x ∉ R := by
    rintro h
    obtain ⟨w,_,he⟩ := mem_image.mp h
    exact hx (he ▸ (f w).property)
  have xb : x ≠ i b := fun he => hx (he.symm ▸ (show i b ∈ T from (f b).property))
  have zb : i z ≠ i b := fun e => hz (inj e)
  obtain ⟨w,hw⟩ := (reachable_induce_iff (U := {v | v ≠ i b}) zb xb).mp
    ((hG.2 (i b)) ⟨i z,zb⟩ ⟨x,xb⟩)
  obtain ⟨v,hv,t,ht,edge,_,q,hq⟩ := first_exit R hzr hxr w
  obtain ⟨u,_,rfl⟩ := mem_image.mp hv
  have hub : u ≠ b := fun he => (hw _ (hq _ q.end_mem_support).2) (congrArg i he)
  refine ⟨u,hub,t,?_,edge⟩
  intro hin
  apply hub (boundary u ⟨t,hin⟩ edge ?_)
  rintro ⟨a,he⟩
  exact ht (mem_image.mpr ⟨a,mem_univ _,congrArg Subtype.val he⟩)

end DeanShortest

namespace DeanSeparations
open SimpleGraph DeanBlocks DeanProgressions DeanPolygons

theorem paths_from_end_block_except_terminals {V W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {B : SimpleGraph W} [DecidableRel B.Adj] {k : ℕ}
    (paths : RootedPathTheorem k) (hc : G.Connected) (f : B ↪g G) (b : W)
    (hs : 4 ≤ Fintype.card W) (ht : IsTwoConn B)
    (boundary : ∀ v w, G.Adj (f v) w → w ∉ Set.range f → v=b)
    (u : W) (hub : u ≠ b) (v : V) (hne : f u ≠ v)
    (hd : ∀ z ≠ b, z ≠ u → f z ≠ v → k ≤ B.degree z) :
    Admissible (Through G (f u) v Set.univ) (k-1) := by
  classical
  let S := Set.range f
  have family (t : W) (hut : u ≠ t) (avoid : ∀ z, z ≠ t → f z ≠ v) :
      ∃ a d, (d=1 ∨ d=2) ∧ ∀ i<k-1, PathIn G S (f u) (f t) (a+d*i) := by
    have aug : B ≤ addEdge B u t := le_addEdge _ _ _
    obtain ⟨a,d,step,run⟩ := paths B u t hut hs (ht.1.mono aug)
      (fun r => (ht.2 r).mono (fun _ _ h => Or.inl h)) (by
        intro v w vu vt wu wt h
        by_cases eq : v=b
        · exact Or.inr (hd w (fun he => h (eq.trans he.symm)) wu (avoid w wt))
        · exact Or.inl (hd v eq vu (avoid v vt)))
    refine ⟨a,d,step,fun i hi => ?_⟩
    obtain ⟨w,hw,hl,_⟩ := run i hi
    refine ⟨w.map f.toHom,hw.map f.injective,by simpa using hl,?_⟩
    intro z hz
    rw [Walk.support_map,List.mem_map] at hz
    obtain ⟨w,_,rfl⟩ := hz
    exact ⟨w,rfl⟩
  by_cases hv : v ∈ S
  · obtain ⟨t,rfl⟩ := hv
    obtain ⟨a,d,step,h⟩ := family t (fun e => hne (congrArg f e)) (fun z ne eq => ne (f.injective eq))
    refine ⟨a,d,step,fun i hi => ?_⟩
    obtain ⟨p,hp,hl,_⟩ := h i hi
    exact ⟨p,hp,hl,by simp⟩
  let T := {w : V | w=f b ∨ w ∉ S}
  let C : T := ⟨f b,Or.inl rfl⟩
  let Y : T := ⟨v,Or.inr hv⟩
  let incl := Function.Embedding.subtype T
  have htconn : (G.induce T).Connected := by
    apply connected_of_accessible_projection incl C (fun a b => hc (incl a) (incl b))
      (fun _ _ h => h)
    intro a w h hw
    have hout : w ∉ T := fun hin => hw ⟨⟨w,hin⟩,rfl⟩
    have win : w ∈ S := by by_contra miss; exact hout (Or.inr miss)
    obtain ⟨z,rfl⟩ := win
    left
    apply Subtype.ext
    exact a.property.resolve_right (fun ha => hout (Or.inl (congrArg f (boundary z a.val h.symm ha))))
  obtain ⟨q⟩ := htconn C Y
  let p := q.toPath
  let e : G.induce T ↪g G := Embedding.induce T
  have tail : PathIn G T (e C) (e Y) p.val.length := by
    refine ⟨p.val.map e.toHom,p.property.map e.injective,by simp,?_⟩
    intro w hw
    rw [Walk.support_map,List.mem_map] at hw
    obtain ⟨t,_,rfl⟩ := hw
    exact t.property
  obtain ⟨a,d,step,run⟩ := family b hub (fun z _ eq => hv ⟨z,eq⟩)
  refine ⟨a+p.val.length,d,step,fun i hi => ?_⟩
  obtain ⟨w,hw,hl,_⟩ := join_paths (run i hi) tail (fun _ hin ht => ht.resolve_right (fun h => h hin))
  exact ⟨w,hw,hl.trans (by omega),by simp⟩

end DeanSeparations

namespace DeanShortest
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations DeanBlocks Finset

theorem component_pivot_or_dense_end_block {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset V) (c₀ : V) (hc₀ : c₀ ∈ C)
    (hG : IsTwoConn G) {k L : ℕ} (hk : 3 ≤ k-L) (r : V) (high : ∀ v ≠ r, k ≤ G.degree v)
    (T : Set V) [DecidablePred (· ∈ T)] (con : (G.induce T).Connected)
    (dis : Disjoint T (C : Set V)) (boundaryC : ∀ v ∈ T, ∀ w ∉ T, G.Adj v w → w ∈ C)
    (large : ∃ v ∈ T, v ≠ r) (bounded : ∀ w ∈ T, w ≠ r → (G.neighborFinset w ∩ C).card ≤ L)
    (floor : ℕ) (floor_le : floor ≤ k) (Q : Prop)
    (dense : ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W) [DecidableRel B.Adj]
      (e : B ↪g G) (b : W), IsTwoConn B → (∀ w, e w ∈ T) →
      (∀ w ≠ b, k ≤ B.degree w + (G.neighborFinset (e w) ∩ C).card) →
      (∀ w ≠ b, (G.neighborFinset (e w) ∩ C).card ≤ L) →
      ∀ u v : W, u ≠ b → v ≠ b → u ≠ v → k-floor < (G.neighborFinset (e u) ∩ C).card →
        k-floor < (G.neighborFinset (e v) ∩ C).card → Q) :
    let loss := fun v : V => (G.neighborFinset v ∩ C).card
    Q ∨ ∃ u ∈ T, u ≠ r ∧ 1 ≤ loss u ∧
      ∀ v ∈ T, u ≠ v → ∀ j, (∀ w ∈ T, w ≠ u → w ≠ v → w ≠ r → loss w ≤ j) →
        RootedPathTheorem (max floor (k-min j (loss u))) →
        Admissible (Through G u v T) (k-min j (loss u)-1) := by
  classical
  let D := G.induce T
  let loss := fun v : V => (G.neighborFinset v ∩ C).card
  obtain ⟨a⟩ := con.nonempty
  let r' : T := if hr : r ∈ T then ⟨r,hr⟩ else a
  change Q ∨ ∃ u ∈ T, u ≠ r ∧ 1 ≤ loss u ∧ ∀ v ∈ T, u ≠ v → ∀ j,
    (∀ w ∈ T, w ≠ u → w ≠ v → w ≠ r → loss w ≤ j) → RootedPathTheorem (max floor (k-min j (loss u))) →
    Admissible (Through G u v T) (k-min j (loss u)-1)
  have lower (v : T) : G.degree v.val ≤ D.degree v+loss v.val := by
    let e := Function.Embedding.subtype (· ∈ T)
    have sub : G.neighborFinset v.val ⊆ (D.neighborFinset v).map e ∪ (G.neighborFinset v.val ∩ C) := by
      intro w hw
      by_cases h : w ∈ C
      · exact mem_union_right _ (mem_inter.mpr ⟨hw,h⟩)
      · exact mem_union_left _ (mem_map.mpr ⟨⟨w,by by_contra miss; exact h (boundaryC _ v.property _ miss ((G.mem_neighborFinset _ _).mp hw))⟩,(D.mem_neighborFinset _ _).mpr
          ((G.mem_neighborFinset _ _).mp hw),rfl⟩)
    have le := (card_le_card sub).trans (card_union_le ..)
    simpa [loss] using le
  have different (v : T) (hv : v ≠ r') : v.val ≠ r := by
    intro eq
    have hr : r ∈ T := eq ▸ v.property
    exact hv (Subtype.ext (by simpa [r',hr] using eq))
  have highD (v : T) (hv : v ≠ r') : k-L ≤ D.degree v := by
    have := high _ (different v hv)
    have := lower v
    have h : loss v.val ≤ L := bounded _ v.property (different v hv)
    omega
  obtain ⟨v,hv,vr⟩ := large
  let u₀ : T := ⟨v,hv⟩
  have sizeD : 3 ≤ Fintype.card T := by
    have lo := lower u₀
    have hi := high v vr
    have lV : loss v ≤ L := bounded v hv vr
    change G.degree v ≤ D.degree u₀ + loss v at lo
    have := D.degree_lt_card_verts u₀
    omega
  obtain ⟨W,inst,B,dec,b,f,sz,two,hd,mark,boundary⟩ :=
    exists_end_block_except D (by omega : 2 ≤ k-L) r' sizeD con highD
  let _ := inst
  let _ := dec
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card (s := {b}) (t := univ) (by simp; omega)
  have zb : z ≠ b := by simpa using hz
  have bsize := (hd z zb).trans_lt (B.degree_lt_card_verts z)
  obtain ⟨v,vb,t,out,e⟩ := good_attachment (T := T) hG c₀ (fun h => Set.disjoint_left.mp dis h hc₀) f b z zb boundary
  let I := univ.erase b
  obtain ⟨u,hu,maxl⟩ := exists_max_image I (fun w => loss (f w).val)
    ⟨v,mem_erase.mpr ⟨vb,mem_univ _⟩⟩
  have pos : 1 ≤ loss (f u).val := by
    apply le_trans _ (maxl v (mem_erase.mpr ⟨vb,mem_univ _⟩))
    exact card_pos.mpr ⟨t,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,boundaryC _ (f v).property _ out e⟩⟩
  have equality (w : W) (wb : w ≠ b) : B.degree w = D.degree (f w) := by
    have eq : (B.neighborFinset w).map f.toEmbedding = D.neighborFinset (f w) := by
      ext a
      constructor
      · rintro h
        obtain ⟨j,hj,rfl⟩ := mem_map.mp h
        exact (D.mem_neighborFinset _ _).mpr (f.map_rel_iff.mpr ((B.mem_neighborFinset _ _).mp hj))
      · intro h
        have edge := (D.mem_neighborFinset _ _).mp h
        have ran : a ∈ Set.range f := by by_contra miss; exact wb (boundary _ _ edge miss)
        obtain ⟨j,rfl⟩ := ran
        exact mem_map.mpr ⟨j,(B.mem_neighborFinset _ _).mpr (f.map_rel_iff.mp edge),rfl⟩
    simpa using congrArg Finset.card eq
  have degree (w : W) (wb : w ≠ b) : k ≤ B.degree w+loss (f w).val := by
    rw [equality w wb]
    exact (high _ (different (f w) (fun eq => wb (mark w eq)))).trans (lower (f w))
  by_cases bad : ∃ w : W, w ≠ b ∧ w ≠ u ∧ k-floor < loss (f w).val
  · obtain ⟨w,wb,wu,heavy⟩ := bad
    have max := maxl w (mem_erase.mpr ⟨wb,mem_univ _⟩)
    exact Or.inl (dense B (f.trans (Embedding.induce T)) b two (fun z => (f z).property) degree
      (fun z zb => bounded _ (f z).property (different _ (fun eq => zb (mark z eq))))
      w u wb (mem_erase.mp hu).1 wu heavy (heavy.trans_le max))
  right
  refine ⟨(f u).val,(f u).property,different _ (fun eq => (mem_erase.mp hu).1 (mark u eq)),pos,?_⟩
  intro v vm ne j cap rooted
  let W' : T := ⟨v,vm⟩
  have hb (w : W) (wb : w ≠ b) (wu : w ≠ u) (wv : f w ≠ W') :
      max floor (k-min j (loss (f u).val)) ≤ B.degree w := by
    have max := maxl w (mem_erase.mpr ⟨wb,mem_univ _⟩)
    have lim := cap _ (f w).property (fun e => wu (f.injective (Subtype.ext e)))
      (fun e => wv (Subtype.ext e)) (different _ (fun eq => wb (mark w eq)))
    have hi := degree w wb
    have le : loss (f w).val ≤ k-floor := by by_contra! miss; exact bad ⟨w,wb,wu,miss⟩
    omega
  obtain ⟨a,d,ds,run⟩ := paths_from_end_block_except_terminals rooted con f b (by omega) two boundary
    u (mem_erase.mp hu).1 W' (fun h => ne (congrArg Subtype.val h)) hb
  refine ⟨a,d,ds,fun i hi => ?_⟩
  obtain ⟨q,hq,hl,_⟩ := run i (by omega)
  let emb : D ↪g G := Embedding.induce T
  change _ ∈ Through G (emb (f u)) (emb W') T
  refine ⟨q.map emb.toHom,hq.map emb.injective,by simpa using hl,?_⟩
  intro z hz
  rw [Walk.support_map,List.mem_map] at hz
  obtain ⟨a,_,rfl⟩ := hz
  exact Or.inr (Or.inr a.property)

theorem component_two_largest_attachments {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset V) (c₀ : V) (hc₀ : c₀ ∈ C)
    (hG : IsTwoConn G) {k L : ℕ} (hk : 3 ≤ k-L) (r : V) (high : ∀ v ≠ r, k ≤ G.degree v)
    (T : Set V) [DecidablePred (· ∈ T)] (con : (G.induce T).Connected)
    (dis : Disjoint T (C : Set V)) (boundaryC : ∀ v ∈ T, ∀ w ∉ T, G.Adj v w → w ∈ C)
    (large : ∃ v ∈ T, v ≠ r) (bounded : ∀ w ∈ T, w ≠ r → (G.neighborFinset w ∩ C).card ≤ L)
    :
    let loss := fun v : V => (G.neighborFinset v ∩ C).card
    ∃ u ∈ T, u ≠ r ∧ 1 ≤ loss u ∧
      ∀ v ∈ T, u ≠ v → ∀ j, (∀ w ∈ T, w ≠ u → w ≠ v → w ≠ r → loss w ≤ j) →
        RootedPathTheorem (k-min j (loss u)) →
        Admissible (Through G u v T) (k-min j (loss u)-1) := by
  simpa only [false_or,Nat.zero_max] using component_pivot_or_dense_end_block G C c₀ hc₀ hG hk r high T con
    dis boundaryC large bounded 0 (Nat.zero_le _) False (by
      intro W _ _ B _ e b _ _ _ cap u v ub _ _ heavy _
      have := cap u ub
      omega)

end DeanShortest

namespace DeanShortest
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations DeanBlocks Finset

theorem mem_boundary_vertices {V : Type*} {G : SimpleGraph V} {x v : V} (p : G.Walk x x)
    (hp : p.IsCycle) : v ∈ vertexSet p.getVert p.length ↔ v ∈ p.support := by
  constructor
  · rintro ⟨i,_,rfl⟩
    exact p.getVert_mem_support _
  · intro h
    obtain ⟨i,he,hi⟩ := Walk.mem_support_iff_exists_getVert.mp h
    by_cases eq : i=p.length
    · exact ⟨0,by have := hp.three_le_length; omega,by simpa [eq] using he⟩
    · exact ⟨i,by omega,he⟩

theorem component_pivot_away_from_exception {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset V) (c₀ : V) (hc₀ : c₀ ∈ C)
    (hG : IsTwoConn G) {k L : ℕ} (hk : 4 ≤ k-L) (r : V) (high : ∀ v ≠ r, k ≤ G.degree v)
    (T : Set V) [DecidablePred (· ∈ T)] (con : (G.induce T).Connected)
    (dis : Disjoint T (C : Set V)) (boundaryC : ∀ v ∈ T, ∀ w ∉ T, G.Adj v w → w ∈ C)
    (large : ∃ v ∈ T, v ≠ r) (bounded : ∀ w ∈ T, w ≠ r → (G.neighborFinset w ∩ C).card ≤ L)
    (rooted : ∀ j, 1 ≤ j → j ≤ L → RootedPathTheorem (k-j)) :
    ∃ u ∈ T, u ≠ r ∧ 1 ≤ (G.neighborFinset u ∩ C).card ∧
      ∀ w ∈ T, u ≠ w → Admissible (Through G u w T) (k-(G.neighborFinset u ∩ C).card-1) := by
  obtain ⟨u,um,ur,pos,F⟩ := component_two_largest_attachments G C c₀ hc₀ hG (k := k) (L := L)
    (by omega) r high T con dis boundaryC large bounded
  have cap := bounded u um ur
  refine ⟨u,um,ur,pos,fun v vm ne => ?_⟩
  have eq := Nat.min_eq_right cap
  have P := F v vm ne L (fun w wm _ _ wr => bounded w wm wr)
    (by rw [eq]; exact rooted _ pos cap)
  simpa only [eq] using P

theorem component_pivot_at_reduced_degree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset V) (c₀ : V) (hc₀ : c₀ ∈ C)
    (hG : IsTwoConn G) {k L : ℕ} (hk : 4 ≤ k-L) (r : V) (high : ∀ v ≠ r, k ≤ G.degree v)
    (T : Set V) [DecidablePred (· ∈ T)] (con : (G.induce T).Connected)
    (dis : Disjoint T (C : Set V)) (boundaryC : ∀ v ∈ T, ∀ w ∉ T, G.Adj v w → w ∈ C)
    (large : ∃ v ∈ T, v ≠ r) (bounded : ∀ w ∈ T, w ≠ r → (G.neighborFinset w ∩ C).card ≤ L)
    (rooted : ∀ j, 1 ≤ j → j ≤ L → RootedPathTheorem (k-j)) :
    ∃ u ∈ T, 1 ≤ (G.neighborFinset u ∩ C).card ∧
      ∀ w ∈ T, u ≠ w → Admissible (Through G u w T) (k-(G.neighborFinset u ∩ C).card-1) := by
  obtain ⟨u,um,_,pos,F⟩ := component_pivot_away_from_exception G C c₀ hc₀ hG hk r high T con dis
    boundaryC large bounded rooted
  exact ⟨u,um,pos,F⟩

theorem component_paths_from_pivot {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (two : IsTwoConn G) {n : ℕ} {f : ℕ → V} (core : BoundaryOrder G n f)
    (M : Finset V) (dis : Disjoint (M : Set V) (vertexSet f n))
    (boundary : ∀ v ∈ M, ∀ w ∉ M, G.Adj v w → w ∈ vertexSet f n)
    (size : 2 ≤ M.card) {u : V} (hu : u ∈ M) {t : V} (ht : t ∉ M) (edge : G.Adj u t)
    {count : ℕ} (family : ∀ v ∈ M, u ≠ v → Admissible (Through G u v (M : Set V)) count) :
    ComponentPaths G (M : Set V) n f count := by
  classical
  have outside (i : ℕ) (hi : i<n) : f i ∉ M := fun h => Set.disjoint_left.mp dis h ⟨i,hi,rfl⟩
  have hn := core.size
  have twoOut : ∃ a ∉ M, a ≠ t := by
    by_cases h : f 0=t
    · exact ⟨_,outside 1 (by omega),fun eq => by
        have := core.inj 0 (by omega) 1 (by omega) (h.trans eq.symm)
        omega⟩
    · exact ⟨_,outside 0 (by omega),h⟩
  obtain ⟨v,hv,a,ha,b,hb,vu,ab,ua,vb⟩ :=
    disjoint_attachment_edges (S := M) two hu ht edge (exists_mem_ne size u) twoOut
  obtain ⟨i,hi,ei⟩ := boundary u hu a ha ua
  obtain ⟨j,hj,ej⟩ := boundary v hv b hb vb
  have ij : i ≠ j := fun eq => ab (ei.symm.trans ((congrArg _ eq).trans ej))
  obtain ⟨start,d,step,run⟩ := family v hv vu.symm
  let A := fun t : Bool => if t then j else i
  refine ⟨A,fun t => ?_,fun t => ?_,start,d,step,?_⟩
  · cases t <;> simp [A,hi,hj]
  · cases t <;> simp [A,ij,Ne.symm ij]
  intro t m hm
  obtain ⟨p,hp,hl,hs⟩ := run m hm
  have inside : PathIn G (M : Set V) u v (start+d*m) :=
    ⟨p,hp,hl,fun w hw => (hs w hw).elim (fun h => h ▸ hu) (fun h => h.elim (fun h => h ▸ hv) id)⟩
  cases t
  · simp only [A,Bool.false_eq_true,Bool.not_false,if_false,if_true,ei,ej]
    exact with_attachments inside ua.symm vb.symm ha hb ab
  · simp [A,ei,ej]
    exact with_attachments inside.rev vb.symm ua.symm hb ha ab.symm

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem disconnected_core_two_components {k : ℕ} (hk : 7 ≤ k) {x : V}
    (p : G.Walk x x) (hp : p.IsCycle)
    (rooted : ∀ j, 1 ≤ j → j ≤ 2 → RootedPathTheorem (k-j))
    (r : V) (high : ∀ v ≠ r, k ≤ G.degree v) (two : IsTwoConn G)
    (bounded : ∀ w ∉ p.support, (G.neighborFinset w ∩ p.support.toFinset).card ≤ 2)
    (neighbors : ∀ w ∉ p.support, ∃ v ∉ p.support, G.Adj w v)
    (nonempty : ∃ w, w ∉ p.support) (con : ¬ (G.induce {v | v ∉ p.support}).Connected) :
    ∃ M N : Set V, Disjoint M N ∧ Disjoint M (vertexSet p.getVert p.length) ∧
      Disjoint N (vertexSet p.getVert p.length) ∧
      ComponentPaths G M p.length p.getVert ((k-5)+2) ∧ ComponentPaths G N p.length p.getVert ((k-5)+2) := by
  classical
  let C := p.support.toFinset
  let U := univ.filter (fun v => v ∉ p.support)
  have hu (v : V) : v ∈ U ↔ v ∉ p.support := by simp [U]
  obtain ⟨w,hw⟩ := nonempty
  have edge_out (a : V) (ha : a ∈ U) : ∃ b ∈ U, G.Adj a b := by
    obtain ⟨b,hb,e⟩ := neighbors a ((hu _).mp ha)
    exact ⟨b,(hu _).mpr hb,e⟩
  have eq : (U : Set V)={v | v ∉ p.support} := by ext v; exact hu v
  obtain ⟨a,ha,b,hb,dis⟩ := not_connected_induce_exists_disjoint_compIn
    (G := G) (U := U) ⟨w,(hu _).mpr hw⟩ (by rwa [eq])
  have out (a : V) : Disjoint (compIn G U a : Set V) (vertexSet p.getVert p.length) :=
    Set.disjoint_left.mpr (fun v h c => (hu _).mp (compIn_subset h) ((mem_boundary_vertices p hp).mp c))
  have make (a : V) (ha : a ∈ U) : ComponentPaths G (compIn G U a : Set V) p.length p.getVert
      ((k-5)+2) := by
    let M := compIn G U a
    have am : a ∈ M := self_mem_compIn ha
    obtain ⟨b,hb,ab⟩ := edge_out a ha
    have bm : b ∈ M := by by_contra miss; exact compIn_no_edge_out am hb miss ab
    have size : 2 ≤ M.card := by
      have := card_le_card (show ({a,b} : Finset V) ⊆ M by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro am bm)
      rwa [card_pair ab.ne] at this
    have ex : ∃ v ∈ M, v ≠ r := by
      by_cases h : a=r
      · exact ⟨b,bm,h ▸ ab.ne.symm⟩
      · exact ⟨a,am,h⟩
    have sep : Disjoint (M : Set V) (C : Set V) := Set.disjoint_left.mpr
      (fun v hv hc => (hu _).mp (compIn_subset hv) (List.mem_toFinset.mp hc))
    have boundary (v : V) (hv : v ∈ M) (w : V) (hw : w ∉ M) (e : G.Adj v w) : w ∈ C := by
      by_contra miss
      exact compIn_no_edge_out hv ((hu _).mpr (fun h => miss (List.mem_toFinset.mpr h))) hw e
    have bound (w : V) (hw : w ∈ M) : (G.neighborFinset w ∩ C).card ≤ 2 :=
      bounded _ ((hu _).mp (compIn_subset hw))
    obtain ⟨u,um,pos,F⟩ := component_pivot_at_reduced_degree G C x (List.mem_toFinset.mpr p.start_mem_support)
      two (k := k) (L := 2) (by omega) r high M (connected_induce_compIn ha) sep boundary ex (fun v h _ => bound v h) rooted
    obtain ⟨t,ht⟩ := card_pos.mp pos
    obtain ⟨et,tc⟩ := mem_inter.mp ht
    apply component_paths_from_pivot two (boundary_of_cycle hp) M (out a)
      (fun v hv w hw e => (mem_boundary_vertices p hp).mpr (List.mem_toFinset.mp (boundary v hv w hw e)))
      size um (fun h => Set.disjoint_left.mp sep h tc) ((G.mem_neighborFinset _ _).mp et)
    intro v hv ne
    obtain ⟨s,d,step,R⟩ := F v hv ne
    have := bound u um
    exact ⟨s,d,step,fun i hi => R i (by omega)⟩
  exact ⟨_,_,Finset.disjoint_coe.mpr dis,out a,out b,make a ha,make b hb⟩

end DeanShortest

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanProgressions Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
private theorem dense_boundary_port {n f} (hn : 5 ≤ n) (p : EarPolygon G 1 n f)
    (maximum : ∀ g, ¬ EarPolygon G 1 (n+1) g) {u : V} (fresh : u ∉ vertexSet f n)
    (dense : n ≤ 2*((range n).filter (fun i => G.Adj u (f i))).card+1) :
    G.Adj u (f 1) ∨ G.Adj u (f (n-1)) ∨ (G.Adj u (f 0) ∧ (G.Adj u (f 2) ∨ G.Adj u (f (n-2)))) := by
  classical
  let A := (range n).filter (fun i => G.Adj u (f i))
  let prev (i : ℕ) := if i=0 then n-1 else i-1
  let next (i : ℕ) := if i+1=n then 0 else i+1
  have form (i : ℕ) (hi : i<n) : (n-1+i)%n=prev i := by
    dsimp [prev]
    split_ifs with z
    · simp [z,Nat.mod_eq_of_lt (by omega : n-1<n)]
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  have inv (i : ℕ) (hi : i<n) : next (prev i)=i := by dsimp [next,prev]; split_ifs <;> omega
  have inj : Set.InjOn prev (↑A : Set ℕ) := fun i hi j hj eq =>
    (inv i (mem_range.mp (mem_filter.mp hi).1)).symm.trans ((congrArg next eq).trans (inv j (mem_range.mp (mem_filter.mp hj).1)))
  let H := A ∪ A.image prev
  have dis : Disjoint A (A.image prev) := Finset.disjoint_left.mpr (by
    rintro a ha hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have jt := mem_range.mp (mem_filter.mp hj).1
    obtain ⟨g,P⟩ := grow_on_edge p jt fresh (mem_filter.mp hj).2.symm (form j jt ▸ (mem_filter.mp ha).2.symm)
    exact maximum g P)
  have sh : H ⊆ range n := by
    intro j hj
    rcases mem_union.mp hj with h|h
    · exact (mem_filter.mp h).1
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      have bound := mem_range.mp (mem_filter.mp ha).1
      exact mem_range.mpr (by dsimp [prev]; split <;> omega)
  have thin : ((range n) \ H).card ≤ 1 := by
    rw [card_sdiff_of_subset sh,card_range,show H.card=A.card+A.card from (card_union_of_disjoint dis).trans (by rw [card_image_of_injOn inj])]
    change n ≤ 2*A.card+1 at dense
    omega
  have hole (i : ℕ) (hi : i<n) (here : ¬ G.Adj u (f i)) (there : ¬ G.Adj u (f (next i))) : i ∈ range n \ H := by
    refine mem_sdiff.mpr ⟨mem_range.mpr hi,fun h => ?_⟩
    rcases mem_union.mp h with h|h
    · exact here (mem_filter.mp h).2
    · obtain ⟨j,hj,he⟩ := mem_image.mp h
      have e : next i=j := he ▸ inv j (mem_range.mp (mem_filter.mp hj).1)
      exact there (e ▸ (mem_filter.mp hj).2)
  by_cases r : G.Adj u (f 1)
  · exact Or.inl r
  by_cases l : G.Adj u (f (n-1))
  · exact Or.inr (Or.inl l)
  right; right
  have zero : G.Adj u (f 0) := by
    by_contra no
    have a := hole 0 (by omega) no (by simpa [next,show 1 ≠ n by omega] using r)
    have b := hole (n-1) (by omega) l (by simpa [next,Nat.sub_add_cancel (by omega : 1 ≤ n)] using no)
    have := card_le_one.mp thin _ a _ b
    omega
  refine ⟨zero,?_⟩
  by_contra! miss
  have a := hole 1 (by omega) r (by simpa [next,show 2 ≠ n by omega] using miss.1)
  have b := hole (n-2) (by omega) miss.2 (by simpa [next,show n-2+1=n-1 by omega,show n-1 ≠ n by omega] using l)
  have := card_le_one.mp thin _ a _ b
  omega

theorem close_dense_even_trigonal {q n : ℕ} {f : ℕ → V} (p : EarPolygon G 1 n f)
    (hq : 4 ≤ q) (ord : n<2*q) (maximum : ∀ g, ¬ EarPolygon G 1 (n+1) g)
    {M : Set V} (dis : Disjoint M (vertexSet f n)) {u w : V} (hu : u ∈ M) (hw : w ∈ M)
    (ne : u ≠ w) {i : ℕ} (hi : i<n) (edge : G.Adj w (f i))
    (C : Finset V) (hc : ∀ v, v ∈ C ↔ v ∈ vertexSet f n) (cardC : C.card=n)
    (heavy : 2*q-3 < 2*(G.neighborFinset u ∩ C).card)
    (bound : 2*(G.neighborFinset u ∩ C).card ≤ n)
    (F : Admissible (Through G u w M) (2*q-(G.neighborFinset u ∩ C).card-1)) :
    ∃ m ∈ G.cycleLengths, 2*q ∣ m := by
  classical
  have ct : (G.neighborFinset u ∩ C).card=q-1 := by omega
  let g := fun j => f ((j+i)%n)
  have P : EarPolygon G 1 n g := .rotate p i hi (by intros; rfl)
  have subset : (range n).image g ⊆ C := by
    rintro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact (hc _).mpr ⟨_,Nat.mod_lt _ (by omega),rfl⟩
  have inj : Set.InjOn g (↑(range n) : Set ℕ) := fun a ha b hb =>
    P.boundary.inj _ (mem_range.mp ha) _ (mem_range.mp hb)
  have cover := eq_of_subset_of_card_le subset (by rw [card_image_of_injOn inj,card_range,cardC])
  have eq : ((range n).filter (fun j => G.Adj u (g j))).image g = G.neighborFinset u ∩ C := by
    ext v
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨hj,e⟩ := mem_filter.mp hj
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,subset (mem_image.mpr ⟨_,hj,rfl⟩)⟩
    · intro h
      obtain ⟨e,c⟩ := mem_inter.mp h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (cover ▸ c)
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,(G.mem_neighborFinset _ _).mp e⟩,rfl⟩
  have full := congrArg Finset.card eq
  rw [card_image_of_injOn (inj.mono (by exact filter_subset ..)),ct] at full
  have dis' : Disjoint M (vertexSet g n) := Set.disjoint_left.mpr (fun v vm h => by
    obtain ⟨j,hj,rfl⟩ := h
    exact Set.disjoint_left.mp dis vm ((hc _).mp (subset (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩))))
  have z := dense_boundary_port (by omega : 5 ≤ n) P maximum (Set.disjoint_left.mp dis' hu) (by rw [full]; omega)
  have e0 : G.Adj w (g 0) := by simpa [g,Nat.mod_eq_of_lt hi] using edge
  obtain ⟨a,d,ds,R⟩ := F
  have arc {j t : ℕ} (jj : 0<j) (jn : j<n) (adj : G.Adj u (g j))
      (tlo : min j (n-j) ≤ t) (thi : t ≤ max j (n-j)) (c : ℕ) (cc : c<q) :
      a+d*c+(t+2) ∈ G.cycleLengths := by
    have inner := (P.pair_paths (Or.inl rfl) jj jn (l := t) (by
      unfold PairRange
      simpa only [Nat.sub_zero,Nat.mod_one] using And.intro tlo (And.intro thi (rfl : 0=0)))).rev
    obtain ⟨w',hp,lp,s⟩ := with_attachments inner adj e0 (Set.disjoint_left.mp dis' hu) (Set.disjoint_left.mp dis' hw) ne
    exact (sum_through ne dis' (R c (by omega)) ⟨w',hp,lp,s⟩).resolve_left (by change a+d*c+(t+2) ≠ 2; omega)
  have route {h j : ℕ} (hh : h=1 ∨ h=2) (atJ : j=h ∨ j=n-h) (adj : G.Adj u (g j))
      (i : ℕ) (hi : i<q) (t : ℕ) (lo : h ≤ t) (up : t ≤ n-h) :
      a+d*i+(t+2) ∈ G.cycleLengths :=
    arc (by omega) (by omega) adj (by omega) (by omega) i hi
  obtain ⟨h,j,hh,atJ,adj,common⟩ : ∃ h j, (h=1 ∨ h=2) ∧ (j=h ∨ j=n-h) ∧ G.Adj u (g j) ∧ (h=2 → G.Adj u (g 0)) := by
    rcases z with yes|yes|⟨z,yes|yes⟩
    · exact ⟨1,1,Or.inl rfl,Or.inl rfl,yes,by omega⟩
    · exact ⟨1,n-1,Or.inl rfl,Or.inr rfl,yes,by omega⟩
    · exact ⟨2,2,Or.inr rfl,Or.inl rfl,yes,fun _ => z⟩
    · exact ⟨2,n-2,Or.inr rfl,Or.inr rfl,yes,fun _ => z⟩
  have run := route hh atJ adj
  rcases ds with rfl|rfl
  · by_cases one : h=1
    · apply divisible_of_consecutive (a := a+3) (by omega : 0<2*q)
      intro b hb
      let i := min b (q-1)
      have low := Nat.min_le_left b (q-1)
      have high := Nat.min_le_right b (q-1)
      have res := run i (by omega) (b-i+1) (by omega) (by dsimp [i]; omega)
      convert res using 1; omega
    have z := common (by omega)
    have short : 2 ∈ Through G u w (vertexSet g n) := by
      refine ⟨.cons z e0.symm.toWalk,?_,rfl,?_⟩
      · simp [Adj.toWalk,Walk.cons_isPath_iff,z.ne,e0.ne.symm,ne]
      · intro y hy
        simp [Adj.toWalk] at hy
        rcases hy with eq|eq|eq
        · exact Or.inl eq
        · exact Or.inr (Or.inr ⟨0,by omega,eq.symm⟩)
        · exact Or.inr (Or.inl eq)
    apply divisible_of_consecutive (a := a+2) (by omega : 0<2*q)
    intro b hb
    by_cases early : b<q
    · have outer := R b (by omega)
      have big : a+1*b ≠ 0 := by
        obtain ⟨w',_,lw,_⟩ := outer
        exact fun zero => ne (Walk.exists_length_eq_zero_iff.mp ⟨w',lw.trans zero⟩)
      have res := (sum_through ne dis' outer short).resolve_left (by change a+1*b+2 ≠ 2; omega)
      convert res using 1; omega
    let i := min (b-2) (q-1)
    have lo := Nat.min_le_left (b-2) (q-1)
    have up := Nat.min_le_right (b-2) (q-1)
    have res := run i (by omega) (b-i) (by omega) (by dsimp [i]; omega)
    convert res using 1; omega
  · apply divisible_of_consecutive (a := a+(h+2)) (by omega : 0<2*q)
    intro b hb
    let i := min (b/2) (q-1)
    have lo := Nat.min_le_left (b/2) (q-1)
    have up := Nat.min_le_right (b/2) (q-1)
    have res := run i (by omega) (h+b-2*i) (by omega) (by dsimp [i]; omega)
    convert res using 1; omega

end DeanReduction

namespace DeanShortest
open SimpleGraph DeanPolygons DeanProgressions
variable {V : Type} {G : SimpleGraph V}

private theorem close_exception_arc {U M : Set V} {u w a b : V} {l m : ℕ} (dis : Disjoint M U)
    (ne : u ≠ w) (hu : u ∉ U) (hw : w ∉ U) (ua : G.Adj u a) (wb : G.Adj w b)
    (exterior : m ∈ Through G u w M) (arc : PathIn G U a b l) (len : 1 ≤ l) :
    m+(l+2) ∈ G.cycleLengths := by
  obtain ⟨q,hq,hl,hs⟩ := with_attachments arc ua wb hu hw ne
  have interior : l+2 ∈ Through G u w U := ⟨q,hq,hl,fun v hv => hs v hv⟩
  exact (sum_through ne dis exterior interior).resolve_left (fun h => by change m+(l+2)=2 at h; omega)

theorem odd_one_attachment_avoiding {s k : ℕ} {f : ℕ → V} (core : BoundaryOrder G (2*s+1) f)
    (size : 2 ≤ s) (hk : 7 ≤ k) {M : Set V} (dis : Disjoint M (vertexSet f (2*s+1)))
    {u w : V} (hu : u ∈ M) (hw : w ∈ M) (ne : u ≠ w) (e₀ : G.Adj u (f 0))
    {j : ℕ} (hj : j=s+2 ∨ j=s-1) (ew : G.Adj w (f j)) (family : Admissible (Through G u w M) (k-2)) :
    ∃ a, Run G.cycleLengths a 1 k := by
  obtain ⟨p,q⟩ := core.arcs (i := 0) (j := j) (by omega) (by omega)
  have attach := fun {l m} (h : m ∈ Through G u w M)
    (t : PathIn G (vertexSet f (2*s+1)) (f 0) (f j) l) (len : 1 ≤ l) =>
      close_exception_arc dis ne (Set.disjoint_left.mp dis hu) (Set.disjoint_left.mp dis hw) e₀ ew h t len
  obtain ⟨a,d,hd,h⟩ := family
  have low (i : ℕ) (hi : i<k-2) : a+d*i+(s+1) ∈ G.cycleLengths := by
    rcases hj with eq|eq
    · convert attach (h i hi) q (by omega) using 1; omega
    · convert attach (h i hi) p (by omega) using 1; omega
  have top (i : ℕ) (hi : i<k-2) : a+d*i+(s+4) ∈ G.cycleLengths := by
    rcases hj with eq|eq
    · convert attach (h i hi) p (by omega) using 1; omega
    · convert attach (h i hi) q (by omega) using 1; omega
  rcases hd with rfl|rfl
  · refine ⟨a+s+1,fun i hi => ?_⟩
    by_cases lt : i<k-2
    · convert low i lt using 1; omega
    · convert top (i-3) (by omega) using 1; omega
  · refine ⟨a+s+3,fun i hi => ?_⟩
    by_cases even : i%2=0
    · convert low ((i+2)/2) (by omega) using 1; omega
    · convert top ((i-1)/2) (by omega) using 1; omega

theorem odd_two_attachments_avoiding {s k : ℕ} {f : ℕ → V} (core : BoundaryOrder G (2*s+1) f)
    (size : 2 ≤ s) (hk : 7 ≤ k) {M : Set V} (dis : Disjoint M (vertexSet f (2*s+1)))
    {u w : V} (hu : u ∈ M) (hw : w ∈ M) (ne : u ≠ w) (e₀ : G.Adj u (f 0))
    (e₂ : G.Adj u (f 2)) {j : ℕ} (hj : j=s+2 ∨ j=s+1) (ew : G.Adj w (f j))
    (family : Admissible (Through G u w M) (k-3)) : ∃ a, Run G.cycleLengths a 1 k := by
  obtain ⟨p,q⟩ := core.arcs (i := 0) (j := j) (by omega) (by omega)
  obtain ⟨r,t⟩ := core.arcs (i := 2) (j := j) (by omega) (by omega)
  let X := Through G u w M
  let Y := Set.Icc (s+1) (s+4)
  have sum (m : ℕ) (hm : m ∈ X) (l : ℕ) (hl : l ∈ Y) : m+l ∈ G.cycleLengths := by
    obtain ⟨le,ge⟩ := hl
    have add := fun {i l} (e : G.Adj u (f i))
      (z : PathIn G (vertexSet f (2*s+1)) (f i) (f j) l) (len : 1 ≤ l) =>
      close_exception_arc dis ne (Set.disjoint_left.mp dis hu) (Set.disjoint_left.mp dis hw) e ew hm z len
    have choices : l=s+1 ∨ l=s+2 ∨ l=s+3 ∨ l=s+4 := by omega
    rcases hj with eq|eq
    · rcases choices with h|h|h|h
      · convert add e₀ q (by omega) using 1; omega
      · convert add e₂ r (by omega) using 1; omega
      · convert add e₂ t (by omega) using 1; omega
      · convert add e₀ p (by omega) using 1; omega
    · rcases choices with h|h|h|h
      · convert add e₂ r (by omega) using 1; omega
      · convert add e₀ q (by omega) using 1; omega
      · convert add e₀ p (by omega) using 1; omega
      · convert add e₂ t (by omega) using 1; omega
  have ry : Run Y (s+1) 1 4 := fun i hi => ⟨by omega,by omega⟩
  obtain ⟨a,d,step,rx⟩ := family
  have rx' : Run X a d ((k-4)+1) := fun i hi => rx i (by omega)
  rcases step with rfl|rfl
  · have h := add_same_step (s := k-4) (t := 3) rx' ry sum
    exact ⟨_,fun i hi => h i (by omega)⟩
  · have h := add_mixed_steps (s := k-4) (t := 2) rx' ry sum
    exact ⟨_,fun i hi => h i (by omega)⟩

end DeanShortest

namespace DeanShortest
open SimpleGraph DeanPolygons Finset

theorem shortest_odd_through_exception {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (r : V) (dr : 2 ≤ G.degree r)
    (oddExists : ∃ m ∈ G.cycleLengths, Odd m) :
    ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ Odd p.length ∧
      (∀ m ∈ G.cycleLengths, Odd m → p.length ≤ m) ∧
      (r ∉ p.support → ∃ v ∉ p.support, G.Adj r v) := by
  classical
  obtain ⟨⟨x,p,hp,len⟩,par⟩ := Nat.find_spec oddExists
  have odd : Odd p.length := len ▸ par
  have small (m : ℕ) (hm : m ∈ G.cycleLengths) (ho : Odd m) : p.length ≤ m :=
    len ▸ Nat.find_min' oddExists ⟨hm,ho⟩
  by_cases good : r ∉ p.support → ∃ v ∉ p.support, G.Adj r v
  · exact ⟨x,p,hp,odd,small,good⟩
  push Not at good
  obtain ⟨out,allIn⟩ := good
  have cn : 2 ≤ (G.neighborFinset r).card := by simpa using dr
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset r).card)
  obtain ⟨b,hb,ba⟩ := exists_mem_ne cn a
  have ra := (G.mem_neighborFinset _ _).mp ha
  have rb := (G.mem_neighborFinset _ _).mp hb
  have idx (w : V) (e : G.Adj r w) : ∃ i < p.length, p.getVert i=w :=
    (mem_boundary_vertices p hp).mpr (by by_contra miss; exact allIn w miss e)
  obtain ⟨i,hi,ei⟩ := idx a ra
  obtain ⟨j,hj,ej⟩ := idx b rb
  have construct {i j : ℕ} (lt : i<j) (hj : j<p.length) (e₁ : G.Adj r (p.getVert i))
      (e₂ : G.Adj r (p.getVert j)) :
      ∃ q : G.Walk r r, q.IsCycle ∧ q.length=p.length := by
    obtain ⟨a,b⟩ := (boundary_of_cycle hp).arcs lt hj
    have path : PathIn G (vertexSet p.getVert p.length) (p.getVert i) (p.getVert j) (p.length-2) := by
      rcases neighbor_index_gap p hp odd small out lt hj e₁ e₂ with h|h
      · simpa only [h] using b
      · simpa only [h] using a
    obtain ⟨t,ht,hl,hs⟩ := path
    have fresh : r ∉ t.support := fun h => out ((mem_boundary_vertices p hp).mp (hs _ h))
    let q := (t.cons e₁).reverse.cons e₂
    refine ⟨q,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,?_⟩,?_⟩
    · simp only [q,Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).mpr (show (t.cons e₁).IsPath from ht.cons fresh).reverse
    · have := hp.three_le_length
      simp [q,hl]; omega
    · have := hp.three_le_length
      simp [q,hl]; omega
  have ne : i ≠ j := fun h => ba (ej.symm.trans ((congrArg _ h.symm).trans ei))
  obtain ⟨q,hq,le⟩ : ∃ q : G.Walk r r, q.IsCycle ∧ q.length=p.length := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact construct h hj (ei ▸ ra) (ej ▸ rb)
    · exact construct h hi (ej ▸ rb) (ei ▸ ra)
  exact ⟨r,q,hq,le ▸ odd,fun m hm ho => le ▸ small m hm ho,fun h => (h q.start_mem_support).elim⟩

end DeanShortest

namespace DeanShortest
open SimpleGraph DeanPolygons DeanBlocks DeanProgressions DeanSeparations Finset

theorem component_family_of_loss {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V} (p : G.Walk x x) (hp : p.IsCycle)
    {loss : ℕ} (hloss : loss ≤ 2)
    (lowerExterior : ∀ a : {v : V // v ∉ p.support},
      G.degree a.val ≤ (G.induce {v | v ∉ p.support}).degree a + loss)
    {k : ℕ} (hk : 7 ≤ k) (rooted : RootedPathTheorem (k-loss)) (r : V) (deg : ∀ v ≠ r, k ≤ G.degree v)
    (mindeg : ∀ v, loss+1 ≤ G.degree v) (hG : IsTwoConn G)
    {U : Finset V} (hU : ∀ a, a ∈ U ↔ a ∉ p.support) (w : V) (hw : w ∈ U) :
    ComponentPaths G (compIn G U w : Set V) p.length p.getVert (k-loss-1) := by
  classical
  let M := compIn G U w
  let S : Set V := M
  let D := G.induce S
  let T := {v : V | v ∉ p.support}
  have incl (v : V) (hv : v ∈ S) : v ∈ T := (hU _).mp (compIn_subset hv)
  have exitToCycle (v : V) (hv : v ∈ S) (u : V) (hu : u ∉ S) (e : G.Adj v u) : u ∈ p.support := by
    by_contra h
    exact compIn_no_edge_out hv ((hU _).mpr h) hu e
  have lower (a : S) : G.degree a.val ≤ D.degree a+loss := by
    let b : T := ⟨a.val,incl _ a.property⟩
    have h := lowerExterior b
    have eq : D.degree a = (G.induce T).degree b := by
      have h₁ := congrArg Finset.card (map_neighborFinset_induce (G := G) (s := S) a)
      have h₂ := congrArg Finset.card (map_neighborFinset_induce (G := G) (s := T) b)
      simp only [card_map,card_neighborFinset_eq_degree] at h₁ h₂
      refine Eq.trans ?_ (h₁.trans (Eq.trans ?_ h₂.symm))
      · exact congrArg (@SimpleGraph.degree _ D a) (Subsingleton.elim _ _)
      apply congrArg Finset.card
      ext v
      simp only [mem_inter,Set.mem_toFinset,mem_neighborFinset]
      constructor
      · rintro ⟨e,hin⟩
        exact ⟨e,incl _ hin⟩
      · rintro ⟨e,hin⟩
        exact ⟨e,by by_contra miss; exact hin (exitToCycle _ a.property v miss e)⟩
    rw [eq]
    exact h
  let W : S := ⟨w,self_mem_compIn hw⟩
  let r' : S := if hr : r ∈ S then ⟨r,hr⟩ else W
  have high (v : S) (hv : v ≠ r') : k-loss ≤ D.degree v := by
    have hne : v.val ≠ r := by
      intro he
      have hr : r ∈ S := he ▸ v.property
      exact hv (Subtype.ext (by simpa [r',hr] using he))
    have := deg _ hne
    have := lower v
    omega
  have sizeD : 3 ≤ Fintype.card S := by
    have lw := lower W
    change G.degree w ≤ _ at lw
    have := mindeg w
    obtain ⟨t,et⟩ := (D.degree_pos_iff_exists_adj W).mp (by omega)
    by_cases h : W=r'
    · have := high t (fun he => et.ne (h.trans he.symm))
      have := D.degree_lt_card_verts t
      omega
    · have := high W h
      have := D.degree_lt_card_verts W
      omega
  have hconn : D.Connected := connected_induce_compIn hw
  obtain ⟨Z,inst,B,dec,b,f,sz,ht,hd,_,boundary⟩ :=
    exists_end_block_except D (by omega : 2 ≤ k-loss) r' sizeD hconn high
  let _ := inst
  let _ := dec
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card (s := {b}) (t := univ) (by simp; omega)
  have hzb : z ≠ b := by simpa using hz
  have bsize := (hd z hzb).trans_lt (B.degree_lt_card_verts z)
  have xo : x ∉ S := fun h => incl _ h p.start_mem_support
  obtain ⟨u,hub,t,hout,edge⟩ := good_attachment hG x xo f b z hzb boundary
  let X := (f u).val
  have hx : X ∈ M := (f u).property
  have sx : ∃ a ∈ M, a ≠ X := ⟨(f b).val,(f b).property,fun h => hub
    (f.injective (Subtype.ext h.symm))⟩
  have sy : ∃ a ∉ M, a ≠ t := by
    have := hp.three_le_length
    have hne := (boundary_of_cycle hp).inj 0 (by omega) 1 (by omega)
    have outside (i : ℕ) : p.getVert i ∉ M := fun h => incl _ h (p.getVert_mem_support i)
    by_cases he : p.getVert 0=t
    · exact ⟨_,outside 1,fun h => by have := hne (he.trans h.symm); omega⟩
    · exact ⟨_,outside 0,he⟩
  obtain ⟨y,hy,a,ha,b',hb',hyx,hab,ea,eb⟩ :=
    disjoint_attachment_edges (S := M) hG hx hout edge sx sy
  have index (v : V) (h : v ∈ p.support) : ∃ i<p.length, p.getVert i=v := by
    obtain ⟨i,he,hle⟩ := Walk.mem_support_iff_exists_getVert.mp h
    by_cases hn : i=p.length
    · exact ⟨0,by have := hp.three_le_length; omega,by simpa [hn] using he⟩
    · exact ⟨i,by omega,he⟩
  obtain ⟨i,hi,ei⟩ := index a (exitToCycle X hx a ha ea)
  obtain ⟨j,hj,ej⟩ := index b' (exitToCycle y hy b' hb' eb)
  have ij : i ≠ j := fun h => hab (ei.symm.trans ((congrArg _ h).trans ej))
  let Y : S := ⟨y,hy⟩
  obtain ⟨start,d,step,run⟩ := paths_from_end_block rooted hconn f b (by omega) ht hd boundary
    u hub Y (fun h => hyx (congrArg Subtype.val h).symm)
  let A := fun t : Bool => if t then j else i
  refine ⟨A,fun t => ?_,fun t => ?_,start,d,step,?_⟩
  · cases t <;> simp [A,hi,hj]
  · cases t <;> simp [A,ij,Ne.symm ij]
  intro t n hn
  obtain ⟨path,hp',hl,_⟩ := run n (by omega)
  let e : D ↪g G := Embedding.induce S
  have inside : PathIn G S (e (f u)) (e Y) (start+d*n) := by
    refine ⟨path.map e.toHom,hp'.map e.injective,by simpa using hl,?_⟩
    intro v h
    rw [Walk.support_map,List.mem_map] at h
    obtain ⟨a,_,rfl⟩ := h
    exact a.property
  cases t
  · simp only [A,Bool.false_eq_true,Bool.not_false,if_false,if_true,ei,ej]
    exact with_attachments inside ea.symm eb.symm ha hb' hab
  · simp [A,ei,ej]
    exact with_attachments inside.rev eb.symm ea.symm hb' ha (Ne.symm hab)

end DeanShortest

namespace DeanShortest
open SimpleGraph DeanPolygons DeanBlocks DeanProgressions DeanSeparations Finset

theorem odd_exterior_loss {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V} (p : G.Walk x x) (hp : p.IsCycle)
    (ho : Odd p.length) (hf : 5 ≤ p.length)
    (small : ∀ m ∈ G.cycleLengths, Odd m → p.length ≤ m)
    (a : {v : V // v ∉ p.support}) :
    G.degree a.val ≤ (G.induce {v | v ∉ p.support}).degree a + 2 := by
  classical
  let T := {v : V | v ∉ p.support}
  let D := G.induce T
  let N := G.neighborFinset a.val ∩ p.support.toFinset
  let e := Function.Embedding.subtype (· ∈ T)
  have sub : G.neighborFinset a.val ⊆ (D.neighborFinset a).map e ∪ N := by
    intro b hb
    by_cases h : b ∈ p.support
    · exact mem_union_right _ (mem_inter.mpr ⟨hb,List.mem_toFinset.mpr h⟩)
    · exact mem_union_left _ (mem_map.mpr ⟨⟨b,h⟩,(D.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp hb),rfl⟩)
  have loss := (card_le_card sub).trans (card_union_le ..)
  rw [card_map,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at loss
  have bound : N.card ≤ 2 := odd_cycle_neighbor_bound p hp ho hf small a.property
  change G.degree a.val ≤ D.degree a + 2
  omega

end DeanShortest

namespace DeanShortest
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations DeanBlocks Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem odd_boundary_chordless {x : V} (p : G.Walk x x) (hp : p.IsCycle) (odd : Odd p.length)
    (small : ∀ m ∈ G.cycleLengths, Odd m → p.length ≤ m)
    {i j : ℕ} (lt : i<j) (bound : j<p.length) (edge : G.Adj (p.getVert i) (p.getVert j)) :
    j-i=1 ∨ j-i=p.length-1 := by
  obtain ⟨a,b⟩ := (boundary_of_cycle hp).arcs lt bound
  have close {l} (h : PathIn G (vertexSet p.getVert p.length) (p.getVert i) (p.getVert j) l)
      (hl : 2 ≤ l) : l+1 ∈ G.cycleLengths := by
    obtain ⟨q,hq,len,_⟩ := h
    exact ⟨_,q.cons edge.symm,Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simpa using hq,by simp [len]; omega⟩,by simp [len]⟩
  by_contra! miss
  have par := Nat.odd_iff.mp odd
  by_cases even : (j-i)%2=0
  · have := small _ (close a (by omega)) (Nat.odd_iff.mpr (by omega))
    omega
  · have := small _ (close b (by omega)) (Nat.odd_iff.mpr (by omega))
    omega

private theorem orient_exception_pivot {x u a : V} (p : G.Walk x x) (hp : p.IsCycle) (odd : Odd p.length)
    (small : ∀ m ∈ G.cycleLengths, Odd m → p.length ≤ m) (out : u ∉ p.support)
    (ha : a ∈ G.neighborFinset u ∩ p.support.toFinset) :
    ∃ q : G.Walk a a, q.IsCycle ∧ q.length=p.length ∧
      (∀ v, v ∈ q.support ↔ v ∈ p.support) ∧
      ((G.neighborFinset u ∩ p.support.toFinset).card=2 → G.Adj u (q.getVert 2)) := by
  classical
  let N := G.neighborFinset u ∩ p.support.toFinset
  have haS := List.mem_toFinset.mp (mem_inter.mp ha).2
  have ea := (G.mem_neighborFinset _ _).mp (mem_inter.mp ha).1
  let c := p.rotate a haS
  have hc : c.IsCycle := hp.rotate haS
  have len : c.length=p.length := Walk.length_rotate .. 
  have supp (v : V) : v ∈ c.support ↔ v ∈ p.support := p.mem_support_rotate_iff .. 
  by_cases two : N.card=2
  · obtain ⟨b,hb,ba⟩ := exists_mem_ne (s := N) (by omega) a
    have bs := (supp b).mpr (List.mem_toFinset.mp (mem_inter.mp hb).2)
    have eb := (G.mem_neighborFinset _ _).mp (mem_inter.mp hb).1
    obtain ⟨j,eq,hj⟩ := Walk.mem_support_iff_exists_getVert.mp bs
    have bound : j<c.length := by
      by_contra! ge
      exact ba (by simpa [show j=c.length by omega] using eq.symm)
    have zero : 0<j := by
      by_contra! hz
      exact ba (by simpa [show j=0 by omega] using eq.symm)
    have gap := neighbor_index_gap c hc (len ▸ odd) (fun m hm h => len ▸ small m hm h)
      (fun h => out ((supp u).mp h)) zero bound (by simpa using ea) (eq ▸ eb)
    rcases gap with g|g
    · exact ⟨c,hc,len,supp,fun _ => by simpa [show j=2 by omega] using (eq ▸ eb : G.Adj u (c.getVert j))⟩
    · refine ⟨c.reverse,hc.reverse,by simpa using len,fun v => by simpa using supp v,fun _ => ?_⟩
      rw [Walk.getVert_reverse,show c.length-2=j by omega,eq]
      exact eb
  · exact ⟨c,hc,len,supp,fun h => (two h).elim⟩

theorem cycles_of_shortest_odd_connected_exception {x : V} (p : G.Walk x x) (hp : p.IsCycle)
    (odd : Odd p.length) (hf : 5 ≤ p.length) (small : ∀ m ∈ G.cycleLengths, Odd m → p.length ≤ m)
    {k : ℕ} (hk : 7 ≤ k) (rooted : ∀ j, 1 ≤ j → j ≤ 2 → RootedPathTheorem (k-j))
    (r : V) (high : ∀ v ≠ r, k ≤ G.degree v) (large : ∃ v ∉ p.support, v ≠ r) (two : IsTwoConn G)
    (con : (G.induce {v | v ∉ p.support}).Connected) : ∃ a, Run G.cycleLengths a 1 k := by
  classical
  let C := p.support.toFinset
  let M := {v : V | v ∉ C}
  have bound (v : V) (hv : v ∉ C) : (G.neighborFinset v ∩ C).card ≤ 2 :=
    odd_cycle_neighbor_bound p hp odd hf small (fun h => hv (List.mem_toFinset.mpr h))
  have eqC : {v : V | v ∉ C} = {v | v ∉ p.support} := by
    ext v
    exact not_congr List.mem_toFinset
  have conn : (G.induce {v | v ∉ C}).Connected := eqC ▸ con
  have sep : Disjoint M (C : Set V) := Set.disjoint_left.mpr (fun _ a b => a b)
  have front : ∀ v ∈ M, ∀ w ∉ M, G.Adj v w → w ∈ C := by
    intro _ _ w hw _
    by_contra miss
    exact hw miss
  obtain ⟨v,hv,vr⟩ := large
  obtain ⟨u,hu,pos,family⟩ := component_pivot_at_reduced_degree G C x
    (List.mem_toFinset.mpr p.start_mem_support) two (k := k) (L := 2) (by omega) r high
    M conn sep front ⟨v,fun h => hv (List.mem_toFinset.mp h),vr⟩ (fun w hw _ => bound w hw) rooted
  let N := G.neighborFinset u ∩ C
  obtain ⟨v,hv⟩ := card_pos.mp pos
  obtain ⟨q,hq,len,supp,second⟩ := orient_exception_pivot p hp odd small (fun h => hu (List.mem_toFinset.mpr h)) hv
  obtain ⟨s,hs⟩ := odd
  have eq : q.length=2*s+1 := by omega
  have hmin (m : ℕ) (hm : m ∈ G.cycleLengths) (ho : Odd m) : q.length ≤ m := len ▸ small _ hm ho
  have qo : Odd q.length := len ▸ ⟨s,hs⟩
  have core := boundary_of_cycle hq
  rw [eq] at core
  let alt := if N.card=1 then s-1 else s+1
  let j := if q.getVert (s+2)=r then alt else s+2
  have alt_lt : alt < 2*s+1 := by dsimp [alt]; split <;> omega
  have bounds : j < 2*s+1 := by dsimp [j]; split <;> omega
  have jr : q.getVert j ≠ r := by
    dsimp [j]
    split_ifs with h
    · intro eqr
      have he := core.inj alt alt_lt (s+2) (by omega) (eqr.trans h.symm)
      dsimp [alt] at he
      split at he <;> omega
    · exact h
  obtain ⟨w,hw,ew⟩ := outside_of_chordless q (fun lt hj e => odd_boundary_chordless q hq qo hmin lt hj e)
    j (by omega) ((by omega : 3 ≤ k).trans (high _ jr))
  have choice1 (one : N.card=1) : j=s+2 ∨ j=s-1 := by
    simp only [j,alt,if_pos one]; split <;> simp
  have choice2 (one : N.card ≠ 1) : j=s+2 ∨ j=s+1 := by
    simp only [j,alt,if_neg one]; split <;> simp
  have wM : w ∉ C := fun h => hw ((supp _).mpr (List.mem_toFinset.mp h))
  have dis : Disjoint M (vertexSet q.getVert (2*s+1)) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨i,_,rfl⟩
    exact h (List.mem_toFinset.mpr ((supp _).mp (q.getVert_mem_support i)))
  have ea : G.Adj u (q.getVert 0) := by simpa using (G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1
  have onN (i : ℕ) (e : G.Adj u (q.getVert i)) : q.getVert i ∈ N :=
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,List.mem_toFinset.mpr ((supp _).mp (q.getVert_mem_support i))⟩
  have diff (i j : ℕ) (hi : i<2*s+1) (hj : j<2*s+1) (neq : i≠j) : q.getVert i ≠ q.getVert j :=
    fun he => neq (core.inj _ hi _ hj he)
  by_cases one : N.card=1
  · have hj := choice1 one
    have ne : u ≠ w := by
      intro same
      have h := card_le_one.mp one.le _ (onN 0 ea) _ (onN j (same ▸ ew.symm))
      exact diff 0 j (by omega) (by omega) (by omega) h
    have paths := family w wM ne
    change Admissible (Through G u w M) (k-N.card-1) at paths
    rw [one] at paths
    exact odd_one_attachment_avoiding core (by omega) hk dis hu wM ne ea (choice1 one) ew.symm
      (by convert paths using 1; omega)
  · have hj := choice2 one
    have le := bound u hu
    change N.card ≤ 2 at le
    change 1 ≤ N.card at pos
    have twoN : N.card=2 := by omega
    have e₂ := second twoN
    have ne : u ≠ w := by
      intro same
      let z := q.getVert
      have h02 := diff 0 2 (by omega) (by omega) (by decide)
      have hz := diff 0 j (by omega) (by omega) (by omega)
      have h₂ := diff 2 j (by omega) (by omega) (by omega)
      have sub : ({z 0,z 2,z j} : Finset V) ⊆ N := by
        simpa only [insert_subset_iff,singleton_subset_iff] using
          (show z 0 ∈ N ∧ z 2 ∈ N ∧ z j ∈ N from ⟨onN 0 ea,onN 2 e₂,onN _ (same ▸ ew.symm)⟩)
      have ct := card_le_card sub
      have notin : z 0 ∉ ({z 2,z j} : Finset V) :=
        fun h => ((mem_insert.mp h).elim h02 (fun he => hz (mem_singleton.mp he)))
      rw [card_insert_of_notMem notin,card_pair h₂,twoN] at ct
      omega
    have paths := family w wM ne
    change Admissible (Through G u w M) (k-N.card-1) at paths
    rw [twoN] at paths
    exact odd_two_attachments_avoiding core (by omega) hk dis hu wM ne ea e₂ (choice2 one) ew.symm
      (by convert paths using 1; omega)

end DeanShortest

namespace DeanWeak
open SimpleGraph DeanSeparations DeanBlocks

def ThreeConnected {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧ G.Connected ∧ ∀ v : V, IsTwoConn (G.induce {w | w ≠ v})

abbrev Without {V : Type} (z : V) := {v : V // v ≠ z}

abbrev smooth {V : Type} (G : SimpleGraph V) (z : V) (x y : Without z) :=
  addEdge (G.induce {v | v ≠ z}) x y

def TypeII {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (z : V) : Prop :=
  ∃ (x y : Without z), x ≠ y ∧ (∀ v, G.Adj z v ↔ v = x.val ∨ v = y.val) ∧
    ThreeConnected (smooth G z x y) ∧ k ≤ (smooth G z x y).minDegree

def IsWeak {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : Prop :=
  (ThreeConnected G ∧ ∃ r, ∀ v ≠ r, k ≤ G.degree v) ∨ ∃ z, TypeII G k z

theorem smooth_degree_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V) (x y : Without z) (hx : G.Adj z x.val) (hy : G.Adj z y.val)
    (v : Without z) : (smooth G z x y).degree v ≤ G.degree v.val := by
  classical
  let H := smooth G z x y
  let f (w : Without z) : V := if G.Adj v.val w.val then w.val else z
  have new_neighbor {w : Without z} (ha : H.Adj v w) (hn : ¬G.Adj v.val w.val) :
      (v = x ∧ w = y) ∨ (v = y ∧ w = x) := (ha.resolve_left hn).2
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_injOn f
  · intro w hw
    have ha : H.Adj v w := (mem_neighborFinset ..).mp hw
    apply (mem_neighborFinset ..).mpr
    by_cases hadj : G.Adj v.val w.val
    · simp [f,hadj]
    · rw [show f w = z from if_neg hadj]
      rcases new_neighbor ha hadj with ⟨h,_⟩ | ⟨h,_⟩
      · simpa [h] using hx.symm
      · simpa [h] using hy.symm
  · intro a ha b hb he
    have ha' : H.Adj v a := (mem_neighborFinset ..).mp ha
    have hb' : H.Adj v b := (mem_neighborFinset ..).mp hb
    by_cases h1 : G.Adj v.val a.val <;> by_cases h2 : G.Adj v.val b.val
    · exact Subtype.ext (by simpa [f,h1,h2] using he)
    · exact (a.property (by simpa [f,h1,h2] using he)).elim
    · exact (b.property (by simpa [f,h1,h2] using he.symm)).elim
    · have ha'' := new_neighbor ha' h1
      have hb'' := new_neighbor hb' h2
      grind

theorem typeII_degrees {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {z : V} (h : TypeII G k z) :
    G.degree z = 2 ∧ ∀ v ≠ z, k ≤ G.degree v := by
  obtain ⟨x,y,hxy,hn,_,hk⟩ := h
  constructor
  · have hset : G.neighborFinset z = {x.val,y.val} := by
      ext v
      simp [hn]
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_pair (fun h => hxy (Subtype.ext h))]
  · intro v hv
    exact (hk.trans ((smooth G z x y).minDegree_le_degree ⟨v,hv⟩)).trans
      (smooth_degree_le G z x y ((hn _).mpr (Or.inl rfl)) ((hn _).mpr (Or.inr rfl)) ⟨v,hv⟩)

theorem second_degree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hw : IsWeak G k) : ∃ r, ∀ v ≠ r, k ≤ G.degree v := by
  rcases hw with ⟨_,h⟩ | ⟨r,h⟩
  · exact h
  · exact ⟨r,(typeII_degrees G h).2⟩

end DeanWeak

namespace DeanWeak
open SimpleGraph DeanBlocks DeanSeparations

private theorem omit_root {V : Type} (G : SimpleGraph V) (x y b : V)
    (hroot : b = x ∨ b = y) (hc : ((addEdge G x y).induce {v | v ≠ b}).Connected)
    {u v : V} (hu : u ≠ b) (hv : v ≠ b) : G.Reachable u v := by
  let f : (addEdge G x y).induce {v | v ≠ b} →g G := ⟨Subtype.val, by
    intro a t h
    rcases h with h | ⟨_, h | h⟩
    · exact h
    · exact (hroot.elim (fun hb => a.property (h.1.trans hb.symm))
        (fun hb => t.property (h.2.trans hb.symm))).elim
    · exact (hroot.elim (fun hb => t.property (h.2.trans hb.symm))
        (fun hb => a.property (h.1.trans hb.symm))).elim⟩
  exact (hc ⟨u,hu⟩ ⟨v,hv⟩).map f

theorem connected_before_root_edge {W : Type} [Fintype W] (G : SimpleGraph W) (x y : W)
    (hne : x ≠ y) (size : 3 ≤ Fintype.card W)
    (del : ∀ w, ((addEdge G x y).induce {v | v ≠ w}).Connected) : G.Connected := by
  classical
  obtain ⟨w,_,hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {x,y}) (t := Finset.univ) (by
      rw [Finset.card_univ, Finset.card_pair hne]
      omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  have reach (u : W) : G.Reachable u w := by
    by_cases h : u = x
    · exact omit_root G x y y (Or.inr rfl) (del y) (h ▸ hne) hw.2
    · exact omit_root G x y x (Or.inl rfl) (del x) h hw.1
  exact @Connected.mk _ G (fun u v => (reach u).trans (reach v).symm) ⟨x⟩

theorem connected_remove_shortcut {W : Type} [Fintype W] (G : SimpleGraph W) (x y : W)
    (hne : x ≠ y) (hH : ThreeConnected (addEdge G x y)) : G.Connected :=
  connected_before_root_edge G x y hne (by have := hH.1; omega) (fun v => (hH.2.2 v).1)

private theorem follow {A B : Type} {H : SimpleGraph A} {G : SimpleGraph B} (f : A → B)
    (h : ∀ {u v}, H.Adj u v → G.Reachable (f u) (f v)) {u v : A} (hr : H.Reachable u v) :
    G.Reachable (f u) (f v) := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact Reachable.refl _
  | cons ha _ ih => exact (h ha).trans ih

theorem typeII_two_connected {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {z : V} (h : TypeII G k z) : IsTwoConn G := by
  obtain ⟨x,y,hxy,hn,h3,_⟩ := h
  have hx := (hn _).mpr (Or.inl rfl : x.val = x.val ∨ x.val = y.val)
  have hy := (hn _).mpr (Or.inr rfl : y.val = x.val ∨ y.val = y.val)
  have hbase := connected_remove_shortcut (G.induce {v | v ≠ z}) x y hxy h3
  constructor
  · have reach (v : V) : G.Reachable z v := by
      by_cases h : v = z
      · exact h ▸ Reachable.refl _
      · exact hx.reachable.trans ((hbase x ⟨v,h⟩).map (Embedding.induce {v | v ≠ z}).toHom)
    exact @Connected.mk _ G (fun u v => (reach u).symm.trans (reach v)) ⟨z⟩
  · intro r
    by_cases hr : r = z
    · exact hr ▸ hbase
    let r' : Without z := ⟨r,hr⟩
    let T := G.induce {v | v ≠ r}
    let mid : Without r := ⟨z, Ne.symm hr⟩
    let f (a : {v : Without z // v ≠ r'}) : Without r :=
      ⟨a.val.val, fun eq => a.property (Subtype.ext eq)⟩
    have step {a b : {v : Without z // v ≠ r'}}
        (h : ((smooth G z x y).induce {v | v ≠ r'}).Adj a b) : T.Reachable (f a) (f b) := by
      rcases h with h | ⟨_,hh | hh⟩
      · exact (show T.Adj (f a) (f b) from h).reachable
      · have h1 : T.Adj mid (f a) := (hn _).mpr (Or.inl (congrArg Subtype.val hh.1))
        have h2 : T.Adj mid (f b) := (hn _).mpr (Or.inr (congrArg Subtype.val hh.2))
        exact h1.symm.reachable.trans h2.reachable
      · have h1 : T.Adj mid (f a) := (hn _).mpr (Or.inr (congrArg Subtype.val hh.1))
        have h2 : T.Adj mid (f b) := (hn _).mpr (Or.inl (congrArg Subtype.val hh.2))
        exact h1.symm.reachable.trans h2.reachable
    have root : ∃ a : {v : Without z // v ≠ r'}, T.Adj mid (f a) := by
      by_cases h : x = r'
      · exact ⟨⟨y, by grind⟩, hy⟩
      · exact ⟨⟨x,h⟩, hx⟩
    obtain ⟨a,ha⟩ := root
    have reach (v : Without r) : T.Reachable mid v := by
      by_cases hv : v.val = z
      · have he : v = mid := Subtype.ext hv
        exact he ▸ Reachable.refl _
      · let b : {v : Without z // v ≠ r'} :=
          ⟨⟨v.val,hv⟩, fun eq => v.property (congrArg Subtype.val eq)⟩
        exact ha.reachable.trans (follow f step ((h3.2.2 r').1 a b))
    exact @Connected.mk _ T (fun u v => (reach u).symm.trans (reach v)) ⟨mid⟩

theorem two_connected {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hw : IsWeak G k) : IsTwoConn G := by
  rcases hw with ⟨h,_⟩ | ⟨z,h⟩
  · exact ⟨h.2.1,fun v => (h.2.2 v).1⟩
  · exact typeII_two_connected G h

theorem smooth_degree_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V) (x y : Without z) (hne : x ≠ y) (hmiss : ¬G.Adj x.val y.val)
    (hn : ∀ w, G.Adj z w ↔ w = x.val ∨ w = y.val) (v : Without z) :
    (smooth G z x y).degree v = G.degree v.val := by
  classical
  refine le_antisymm (smooth_degree_le G z x y ((hn _).mpr (Or.inl rfl))
    ((hn _).mpr (Or.inr rfl)) v) ?_
  let H := smooth G z x y
  let f (w : Without z) : V := if G.Adj v.val w.val then w.val else z
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_surjOn f
  intro w hw
  have ha := (G.mem_neighborFinset _ _).mp hw
  by_cases hwz : w = z
  · subst w
    have root := (hn _).mp ha.symm
    rcases root with he | he
    · have vx : v = x := Subtype.ext he
      subst v
      exact ⟨y, (H.mem_neighborFinset ..).mpr (addEdge_adj_self _ hne), by simp [f,hmiss]⟩
    · have vy : v = y := Subtype.ext he
      subst v
      have hmiss' : ¬ G.Adj y.val x.val := fun h => hmiss h.symm
      exact ⟨x, (H.mem_neighborFinset ..).mpr (addEdge_adj_self _ hne).symm, by simp [f,hmiss']⟩
  · exact ⟨⟨w,hwz⟩, (H.mem_neighborFinset ..).mpr (Or.inl ha), by simp [f,ha]⟩

end DeanWeak

namespace DeanShortest
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations DeanBlocks Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem triangle_free_odd_degree_two_cases {k : ℕ} (hk : 7 ≤ k)
    (oddExists : ∃ m ∈ G.cycleLengths, Odd m) (triangleFree : 3 ∉ G.cycleLengths)
    (rooted : ∀ j, 1 ≤ j → j ≤ 2 → RootedPathTheorem (k-j))
    (r : V) (dr : 2 ≤ G.degree r) (high : ∀ v ≠ r, k ≤ G.degree v) (two : IsTwoConn G) {Q : Prop}
    (connected : ∀ a, Run G.cycleLengths a 1 k → Q)
    (separated : ∀ {x} (p : G.Walk x x), p.IsCycle → Odd p.length → ∀ M N : Set V,
      Disjoint M N → Disjoint M (vertexSet p.getVert p.length) → Disjoint N (vertexSet p.getVert p.length) →
      ComponentPaths G M p.length p.getVert ((k-5)+2) → ComponentPaths G N p.length p.getVert ((k-5)+2) → Q) : Q := by
  classical
  obtain ⟨x,p,hp,odd,small,good⟩ := shortest_odd_through_exception r dr oddExists
  let C := p.support.toFinset
  let U := univ.filter (fun v => v ∉ p.support)
  have hu (v : V) : v ∈ U ↔ v ∉ p.support := by simp [U]
  have hf : 5 ≤ p.length := by
    have := hp.three_le_length
    have := Nat.odd_iff.mp odd
    have h : p.length ≠ 3 := fun h => triangleFree ⟨_,p,hp,h⟩
    omega
  have edge_out (w : V) (hw : w ∈ U) : ∃ v ∈ U, G.Adj w v := by
    by_cases eq : w=r
    · subst w
      obtain ⟨v,hv,e⟩ := good ((hu _).mp hw)
      exact ⟨v,(hu _).mpr hv,e⟩
    let W : {v : V // v ∉ p.support} := ⟨w,(hu _).mp hw⟩
    let D := G.induce {v | v ∉ p.support}
    have loss := odd_exterior_loss G p hp odd hf small W
    change G.degree w ≤ D.degree W + 2 at loss
    have := high w eq
    obtain ⟨v,e⟩ := (D.degree_pos_iff_exists_adj W).mp (by omega)
    exact ⟨v.val,(hu _).mpr v.property,e⟩
  have pick : ∃ i<p.length, p.getVert i ≠ r := by
    by_cases h : p.getVert 0=r
    · exact ⟨1,by omega,fun e => by
        have := (boundary_of_cycle hp).inj 0 (by omega) 1 (by omega) (h.trans e.symm)
        omega⟩
    · exact ⟨0,by omega,h⟩
  obtain ⟨i,hi,ir⟩ := pick
  obtain ⟨w,hw,_⟩ := outside_of_chordless p (fun h b e => odd_boundary_chordless p hp odd small h b e)
    i hi ((by omega : 3 ≤ k).trans (high _ ir))
  by_cases con : (G.induce {v | v ∉ p.support}).Connected
  · have large : ∃ v ∉ p.support, v ≠ r := by
      by_cases eq : w=r
      · obtain ⟨v,hv,e⟩ := edge_out w ((hu _).mpr hw)
        exact ⟨v,(hu _).mp hv,eq ▸ e.ne.symm⟩
      · exact ⟨w,hw,eq⟩
    obtain ⟨s,h⟩ := cycles_of_shortest_odd_connected_exception p hp odd hf small hk rooted r high large two con
    exact connected s h
  have neighbors (a : V) (ha : a ∉ p.support) : ∃ b ∉ p.support, G.Adj a b := by
    obtain ⟨b,hb,e⟩ := edge_out a ((hu _).mpr ha)
    exact ⟨b,(hu _).mp hb,e⟩
  obtain ⟨M,N,dis,sm,sn,F,H⟩ := disconnected_core_two_components hk p hp rooted r high two
    (fun _ h => odd_cycle_neighbor_bound p hp odd hf small h) neighbors ⟨w,hw⟩ con
  exact separated p hp odd M N dis sm sn F H

end DeanShortest

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanProgressions DeanSeparations DeanBlocks Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem adjacent_boundary_cycles {n k L : ℕ} {f : ℕ → V} (p : EarPolygon G 1 n f)
    (hn : 5 ≤ n) (counts : L+3 ≤ n) (order : n ≤ k) {M : Set V} (dis : Disjoint M (vertexSet f n))
    {u v : V} (hu : u ∈ M) (hv : v ∈ M) (ne : u ≠ v) {j : ℕ} (hj : j=1 ∨ j=n-1)
    (eu : G.Adj u (f 0)) (ev : G.Adj v (f j)) (outer : Admissible (Through G u v M) (k-L-1)) :
    ∃ start, Run G.cycleLengths start 1 k := by
  classical
  let C := vertexSet f n
  have path (i : ℕ) (hi : i < n-1) : PathIn G C (f 0) (f j) (i+1) := by
    apply p.pair_paths (Or.inl rfl) (i := 0) (j := j) (by omega) (by omega)
    have h : j=1 ∨ j=n-1 := hj
    rcases h with h|h
    · change min (j-0) (n-(j-0)) ≤ i+1 ∧ i+1 ≤ max (j-0) (n-(j-0)) ∧ _ 
      rw [h,Nat.sub_zero,min_eq_left (by omega),max_eq_right (by omega)]
      exact ⟨by omega,by omega,(Nat.mod_one _).trans (Nat.mod_one _).symm⟩
    · change min (j-0) (n-(j-0)) ≤ i+1 ∧ i+1 ≤ max (j-0) (n-(j-0)) ∧ _
      rw [h,Nat.sub_zero,show n-(n-1)=1 by omega,min_eq_right (by omega),max_eq_left (by omega)]
      exact ⟨by omega,by omega,(Nat.mod_one _).trans (Nat.mod_one _).symm⟩
  have inside : Run {l | l ∈ Through G u v C ∧ 3 ≤ l} 3 1 ((n-3)+2) := by
    intro i hi
    obtain ⟨w,hw,len,s⟩ := with_attachments (path i (by omega)) eu ev
      (Set.disjoint_left.mp dis hu) (Set.disjoint_left.mp dis hv) ne
    exact ⟨⟨w,hw,len.trans (by omega),s⟩,by omega⟩
  obtain ⟨a,d,step,run⟩ := outer
  have run' : Run (Through G u v M) a d ((k-L-2)+1) := fun i h => run i (by omega)
  have add (x : ℕ) (hx : x ∈ Through G u v M) (y : ℕ) (hy : y ∈ {l | l ∈ Through G u v C ∧ 3 ≤ l}) :
      x+y ∈ G.cycleLengths :=
    (sum_through ne dis hx hy.1).resolve_left (fun h => by change x+y=2 at h; have := hy.2; omega)
  rcases step with rfl|rfl
  · refine ⟨_,fun i hi => add_same_step (t := n-3+1) run' inside add i (by omega)⟩
  · exact ⟨_,fun i hi => add_mixed_steps run' inside add i (by omega)⟩

theorem weak_trigonal_large_core_by_components {k n : ℕ} (hk : 7 ≤ k) {f : ℕ → V}
    (p : EarPolygon G 1 n f) (hn : 5 ≤ n) (nk : n < k)
    (maximal : ∀ g, ¬ EarPolygon G 1 (n+1) g)
    (rooted : ∀ j, 5 ≤ j → RootedPathTheorem j) (r : V)
    (high : ∀ v ≠ r, k ≤ G.degree v) (two : IsTwoConn G)
    (reduced : 5 ≤ k-n/2 ∨ ∀ w ∉ vertexSet f n, w ≠ r →
      (G.neighborFinset w ∩ (range n).image f).card ≤ k-5)
    (dense : ∀ {M : Set V}, Disjoint M (vertexSet f n) → ∀ {u w : V}, u ∈ M → w ∈ M → u ≠ w →
      ∀ {i : ℕ}, i<n → G.Adj w (f i) → ∀ C : Finset V, (∀ v, v ∈ C ↔ v ∈ vertexSet f n) → C.card=n →
      k-3 < 2*(G.neighborFinset u ∩ C).card → 2*(G.neighborFinset u ∩ C).card ≤ n →
      Admissible (Through G u w M) (k-(G.neighborFinset u ∩ C).card-1) → ∃ m ∈ G.cycleLengths, k ∣ m)
    (separated : ∀ M N : Set V, Disjoint M N → Disjoint M (vertexSet f n) → Disjoint N (vertexSet f n) →
      ComponentPaths G M n f ((k-(k-3)/2-3)+2) → ComponentPaths G N n f ((k-(k-3)/2-3)+2) →
      ∃ m ∈ G.cycleLengths, k ∣ m) : ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  by_cases noCycle : ∃ m ∈ G.cycleLengths, k ∣ m
  · exact noCycle
  let C := (range n).image f
  let U := univ \ C
  have memC {v : V} : v ∈ C ↔ v ∈ vertexSet f n := by simp [C,vertexSet]
  have image {i : ℕ} (hi : i<n) : f i ∈ C := memC.mpr ⟨i,hi,rfl⟩
  have inj : Set.InjOn f (↑(range n) : Set ℕ) := fun i hi j hj => p.boundary.inj _ (mem_range.mp hi) _ (mem_range.mp hj)
  have cardC : C.card=n := by simp [C,card_image_of_injOn inj]
  have out {v : V} : v ∈ U ↔ v ∉ C := by simp [U]
  let loss (w : V) := (G.neighborFinset w ∩ C).card
  have bound {w : V} (hw : w ∈ U) : loss w ≤ n/2 := by
    let S := (range n).filter (fun i => G.Adj w (f i))
    have eq : S.image f = G.neighborFinset w ∩ C := by
      ext v
      constructor
      · rintro h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        obtain ⟨hi,e⟩ := mem_filter.mp hi
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,image (mem_range.mp hi)⟩
      · intro h
        obtain ⟨a,b⟩ := mem_inter.mp h
        obtain ⟨i,hi,rfl⟩ := memC.mp b
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,(G.mem_neighborFinset _ _).mp a⟩,rfl⟩
    have b := maximal_trigonal_neighbors p maximal (fun h => (out.mp hw) (memC.mpr h))
    change 2*S.card ≤ n at b
    change (G.neighborFinset w ∩ C).card ≤ n/2
    rw [← eq,card_image_of_injOn (inj.mono (show (S : Set ℕ) ⊆ ↑(range n) from filter_subset ..))]
    omega
  let L := min (n/2) (k-5)
  have safe : 5 ≤ k-L := by dsimp [L]; omega
  have limit {v : V} (hv : v ∈ U) (vr : v ≠ r) : loss v ≤ L := by
    apply le_min (bound hv)
    rcases reduced with h|h
    · have := bound hv
      omega
    · exact h _ (fun h => (out.mp hv) (memC.mpr h)) vr
  have select (c u : V) (hc : c ∈ C) (hr : c ≠ r) (un : ¬ G.Adj c u) : ∃ w ∈ U, w ≠ r ∧ w ≠ u ∧ G.Adj c w := by
    by_contra! no
    have sub : G.neighborFinset c ⊆ insert r (C.erase c) := by
      intro w hw
      have e := (G.mem_neighborFinset _ _).mp hw
      by_cases wc : w ∈ C
      · exact mem_insert_of_mem (mem_erase.mpr ⟨e.ne.symm,wc⟩)
      · by_cases wr : w=r
        · simp [wr]
        · by_cases wu : w=u
          · exact (un (wu ▸ e)).elim
          · exact (no w (out.mpr wc) wr wu e).elim
    have h := (card_le_card sub).trans (card_insert_le ..)
    rw [card_erase_of_mem hc,cardC] at h
    rw [card_neighborFinset_eq_degree] at h
    have := high c hr
    omega
  have base : ∃ w ∈ U, w ≠ r := by
    have pick : ∃ c ∈ C, c ≠ r := exists_mem_ne (by omega : 2 ≤ C.card) r
    obtain ⟨c,hc,cr⟩ := pick
    obtain ⟨w,hw,wr,_⟩ := select c c hc cr (fun h => h.ne rfl)
    exact ⟨w,hw,wr⟩
  obtain ⟨w,hw,wr⟩ := base
  let M := compIn G U w
  have boundary (a x : V) (hx : x ∈ compIn G U a) (y : V) (hy : y ∉ compIn G U a)
      (e : G.Adj x y) : y ∈ C := by
    by_contra miss
    exact compIn_no_edge_out hx (out.mpr miss) hy e
  have sep (a : V) : Disjoint (compIn G U a : Set V) (C : Set V) :=
    Set.disjoint_left.mpr (fun _ h => out.mp (compIn_subset h))
  have sep' (a : V) : Disjoint (compIn G U a : Set V) (vertexSet f n) :=
    Set.disjoint_left.mpr (fun _ h hv => Set.disjoint_left.mp (sep a) h (memC.mpr hv))
  have pivot (a : V) (ha : a ∈ U) (ar : a ≠ r) :=
    component_pivot_at_reduced_degree G C (f 0) (image (by omega)) two
      (k := k) (L := L) (by omega) r high (compIn G U a : Set V) (connected_induce_compIn ha)
      (sep a) (boundary a) ⟨a,self_mem_compIn ha,ar⟩ (fun _ h vr => limit (compIn_subset h) vr)
      (fun j _ hj => rooted (k-j) (by omega))
  have make (a : V) (ha : a ∈ U) (ar : a ≠ r) : ComponentPaths G (compIn G U a : Set V) n f
      ((k-(k-3)/2-3)+2) := by
    obtain ⟨u,hum,pos,F⟩ := pivot a ha ar
    obtain ⟨t,ht⟩ := card_pos.mp pos
    obtain ⟨ut,tc⟩ := mem_inter.mp ht
    have sz : 2 ≤ (compIn G U a).card := by
      by_contra! one
      have am := self_mem_compIn (G := G) ha
      have sub : G.neighborFinset a ⊆ C := by
        intro v hv
        apply boundary a a am v _ ((G.mem_neighborFinset _ _).mp hv)
        intro vm
        exact ((G.mem_neighborFinset _ _).mp hv).ne (card_le_one.mp (by omega) _ am _ vm)
      have := card_le_card sub
      rw [card_neighborFinset_eq_degree,cardC] at this
      have := high a ar
      omega
    have manageable : (G.neighborFinset u ∩ C).card ≤ (k-3)/2 := by
      by_contra! heavy
      have bigOut : ∃ v ∉ compIn G U a, v ≠ t := by
        by_cases e : f 0=t
        · exact ⟨f 1,fun h => Set.disjoint_left.mp (sep a) h (image (by omega)),fun h => by
            have := p.boundary.inj 0 (by omega) 1 (by omega) (e.trans h.symm)
            omega⟩
        · exact ⟨f 0,fun h => Set.disjoint_left.mp (sep a) h (image (by omega)),e⟩
      obtain ⟨v,vm,_,_,b,bm,vu,_,_,vb⟩ := disjoint_attachment_edges two (compIn G U a)
        hum (fun h => Set.disjoint_left.mp (sep a) h tc) ((G.mem_neighborFinset _ _).mp ut)
        (exists_mem_ne sz u) bigOut
      obtain ⟨i,hi,e⟩ := memC.mp (boundary a v vm b bm vb)
      have b := bound (compIn_subset hum)
      change (G.neighborFinset u ∩ C).card ≤ n/2 at b
      exact noCycle (dense (sep' a) hum vm vu.symm hi
        (e ▸ vb) C (fun _ => memC) cardC (by omega) (by omega) (F v vm vu.symm))
    apply component_paths_from_pivot two p.boundary _ (sep' a)
      (fun v hv w hw e => memC.mp (boundary a v hv w hw e)) sz hum
      (fun h => Set.disjoint_left.mp (sep a) h tc) ((G.mem_neighborFinset _ _).mp ut)
    intro v hv ne
    obtain ⟨s,d,step,R⟩ := F v hv ne
    have b := bound (compIn_subset hum)
    change (G.neighborFinset u ∩ C).card ≤ _ at b
    exact ⟨s,d,step,fun i hi => R i (by omega)⟩
  by_cases extra : ∃ a ∈ U, a ≠ r ∧ a ∉ M
  · obtain ⟨a,ha,ar,am⟩ := extra
    have dis : Disjoint (M : Set V) (compIn G U a : Set V) := by
      apply Set.disjoint_left.mpr
      intro v vm hv
      obtain ⟨_,t,inside⟩ := mem_compIn_iff.mp hv
      exact am (walk_in_U_stays_in_compIn vm t.reverse (fun x hx => inside x (by simpa using hx))
        a t.reverse.end_mem_support)
    exact separated _ _ dis (sep' w) (sep' a) (make w hw wr) (make a ha ar)
  obtain ⟨u,um,pos,F⟩ := pivot w hw wr
  obtain ⟨a,ha⟩ := card_pos.mp pos
  obtain ⟨ua,ac⟩ := mem_inter.mp ha
  obtain ⟨i,hi,ei⟩ := memC.mp ac
  let g := fun j => f ((j+i)%n)
  have q : EarPolygon G 1 n g := .rotate p i hi (by intros; rfl)
  have gc (j : ℕ) : g j ∈ C := image (Nat.mod_lt _ (by omega))
  have e0 : G.Adj u (g 0) := by
    simpa [g,Nat.mod_eq_of_lt hi,ei] using (G.mem_neighborFinset _ _).mp ua
  have pick : ∃ j, (j=1 ∨ j=n-1) ∧ g j ≠ r := by
    by_cases h : g 1=r
    · exact ⟨n-1,Or.inr rfl,fun eq => by
        have := q.boundary.inj 1 (by omega) (n-1) (by omega) (h.trans eq.symm)
        omega⟩
    · exact ⟨1,Or.inl rfl,h⟩
  obtain ⟨j,hj,jr⟩ := pick
  have notU : ¬ G.Adj (g j) u := by
    intro ej
    have fresh : u ∉ vertexSet g n := by
      rintro ⟨h,_,e⟩
      exact Set.disjoint_left.mp (sep w) um (e ▸ gc h)
    rcases hj with h|h
    · obtain ⟨t,ht⟩ := grow_on_edge q (i := 1) (by omega) fresh (h ▸ ej)
        (by simpa [show n-1+1=n by omega] using e0.symm)
      exact maximal t ht
    · obtain ⟨t,ht⟩ := grow_on_edge q (i := 0) (by omega) fresh e0.symm
        (by simpa [Nat.mod_eq_of_lt (by omega : n-1<n),h] using ej)
      exact maximal t ht
  obtain ⟨v,vU,vr,vu,ev⟩ := select (g j) u (gc j) jr notU
  have vm : v ∈ M := by by_contra miss; exact extra ⟨v,vU,vr,miss⟩
  have dis : Disjoint (M : Set V) (vertexSet g n) := Set.disjoint_left.mpr
    (fun v h ⟨j,_,e⟩ => Set.disjoint_left.mp (sep w) h (e ▸ gc j))
  have b := bound (compIn_subset um)
  change (G.neighborFinset u ∩ C).card ≤ n/2 at b
  obtain ⟨s,R⟩ := adjacent_boundary_cycles q hn (by omega) (by omega : n ≤ k) dis um vm vu.symm hj
    e0 ev.symm (F v vm vu.symm)
  exact divisible_of_consecutive (by omega) R

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanSeparations DeanProgressions DeanBlocks DeanShortest
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

private def contractTriangle (G : SimpleGraph V) {c : V} (a b : {v : V // v ≠ c}) :
    SimpleGraph {v : V // v ≠ c} where
  Adj u v := (u ≠ b ∧ v ≠ b ∧ G.Adj u.val v.val) ∨
    (u=b ∧ v ≠ b ∧ v ≠ a ∧ (G.Adj b.val v.val ∨ G.Adj c v.val)) ∨
    (v=b ∧ u ≠ b ∧ u ≠ a ∧ (G.Adj b.val u.val ∨ G.Adj c u.val))
  symm := ⟨by rintro u v (⟨hu,hv,h⟩|h|h)
              · exact Or.inl ⟨hv,hu,h.symm⟩
              · exact Or.inr (Or.inr h)
              · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by rintro u (⟨_,_,h⟩|⟨e,h,_⟩|⟨e,h,_⟩)
                  · exact h.ne rfl
                  · exact h e
                  · exact h e⟩

private theorem contract_degree [Fintype V] [DecidableRel G.Adj]
    {c : V} (a b : {v : V // v ≠ c}) (u : {v : V // v ≠ c}) (ua : u ≠ a) (ub : u ≠ b)
    (unique : G.Adj u.val b.val → ¬ G.Adj u.val c) :
    letI := Classical.decRel (contractTriangle G a b).Adj
    G.degree u.val ≤ (contractTriangle G a b).degree u := by
  classical
  let H := contractTriangle G a b
  let proj (w : V) : {v : V // v ≠ c} := if h : w=c then b else ⟨w,h⟩
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_injOn proj
  · intro w hw
    have e := (G.mem_neighborFinset _ _).mp hw
    apply (H.mem_neighborFinset _ _).mpr
    by_cases wc : w=c
    · subst w
      simpa only [proj,dif_pos rfl] using (show H.Adj u b from Or.inr (Or.inr ⟨rfl,ub,ua,Or.inr e.symm⟩))
    · let W : {v : V // v ≠ c} := ⟨w,wc⟩
      change H.Adj u (proj w)
      rw [show proj w=W from dif_neg wc]
      by_cases wb : W=b
      · exact Or.inr (Or.inr ⟨wb,ub,ua,Or.inl (congrArg Subtype.val wb ▸ e.symm)⟩)
      · exact Or.inl ⟨ub,wb,e⟩
  · intro v hv w hw eq
    have ev := (G.mem_neighborFinset _ _).mp hv
    have ew := (G.mem_neighborFinset _ _).mp hw
    by_cases vc : v=c <;> by_cases wc : w=c
    · exact vc.trans wc.symm
    · have same : b.val=w := by simpa [proj,vc,wc] using congrArg Subtype.val eq
      exact (unique (same ▸ ew) (vc ▸ ev)).elim
    · have same : v=b.val := by simpa [proj,vc,wc] using congrArg Subtype.val eq
      exact (unique (same ▸ ev) (wc ▸ ew)).elim
    · simpa [proj,vc,wc] using congrArg Subtype.val eq

omit [DecidableEq V] in
private theorem lift_tail {c : V} {a b u v : {w : V // w ≠ c}}
    (p : (contractTriangle G a b).Walk u v) (avoid : b ∉ p.support) :
    ∃ q : G.Walk u.val v.val, q.support = p.support.map Subtype.val ∧ q.length=p.length := by
  induction p with
  | nil => exact ⟨.nil,rfl,rfl⟩
  | @cons u w v e t ih =>
    have hu : u ≠ b := fun h => avoid (by simp [h])
    have tail : b ∉ t.support := fun h => avoid (by simp [h])
    have hw : w ≠ b := fun h => tail (h ▸ t.start_mem_support)
    have edge : G.Adj u.val w.val := by
      rcases e with h|h|h
      · exact h.2.2
      · exact (hu h.1).elim
      · exact (hw h.1).elim
    obtain ⟨q,hs,hl⟩ := ih tail
    exact ⟨q.cons edge,by simp [hs],by simp [hl]⟩

omit [DecidableEq V] in
private theorem close_two_ways {a w b c : V} {p : G.Walk w a} (hp : p.IsPath)
    (wa : w ≠ a) (bc : G.Adj b c) (ba : G.Adj b a) (ca : G.Adj c a)
    (hb : b ∉ p.support) (hc : c ∉ p.support) (bw : G.Adj b w) :
    p.length+2 ∈ G.cycleLengths ∧ p.length+3 ∈ G.cycleLengths := by
  refine ⟨close_via_outside hp wa hb bw ba,?_⟩
  simpa [Nat.add_assoc] using close_via_outside (hp.cons hb) ba.ne
    (show c ∉ (p.cons bw).support by simp [bc.ne.symm,hc]) bc.symm ca

omit [DecidableEq V] in
private theorem contract_lengths {c : V} {a b : {v : V // v ≠ c}} (ab : G.Adj a.val b.val)
    (ac : G.Adj a.val c) (bc : G.Adj b.val c)
    (p : (contractTriangle G a b).Walk b a) (hp : p.IsPath) :
    p.length+1 ∈ G.cycleLengths ∧ p.length+2 ∈ G.cycleLengths := by
  have ne : b ≠ a := fun e => ab.ne (congrArg Subtype.val e.symm)
  generalize hstart : b = x at p
  cases p with
  | nil => exact (ne hstart).elim
  | @cons x w a' e t =>
    subst x
    have hs := (Walk.cons_isPath_iff _ _).mp hp
    obtain ⟨q,supp,len⟩ := lift_tail t hs.2
    have hq : q.IsPath := by
      rw [Walk.isPath_def,supp,List.nodup_map_iff Subtype.val_injective]
      exact hs.1.support_nodup
    have hb : b.val ∉ q.support := by
      rw [supp,List.mem_map]
      rintro ⟨v,h,eq⟩
      exact hs.2 ((Subtype.ext eq : v=b) ▸ h)
    have hc : c ∉ q.support := by
      rw [supp,List.mem_map]
      rintro ⟨v,_,eq⟩
      exact v.property eq
    have first : w ≠ a ∧ (G.Adj b.val w.val ∨ G.Adj c w.val) := by
      rcases e with h|h|h
      · exact (h.1 rfl).elim
      · exact h.2.2
      · exact (h.2.1 rfl).elim
    have wa := fun eq => first.1 (Subtype.ext eq)
    rcases first.2 with bw|cw
    · simpa [len,Nat.add_assoc] using close_two_ways hq wa bc ab.symm ac.symm hb hc bw
    · simpa [len,Nat.add_assoc] using close_two_ways hq wa bc.symm ac.symm ab.symm hc hb cw

theorem cycles_of_unique_triangle_edge [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} (hk : 5 ≤ k) (rooted : RootedPathTheorem k)
    {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
    (unique : ∀ v, G.Adj v b → G.Adj v c → v=a)
    (size : 4 ≤ Fintype.card {v : V // v ≠ c}) (two : IsTwoConn (G.induce {v | v ≠ c}))
    (r : V) (high : ∀ v ≠ r, k ≤ G.degree v) :
    ∃ start, Run G.cycleLengths start 1 k := by
  classical
  let A : {v : V // v ≠ c} := ⟨a,ac.ne⟩
  let B : {v : V // v ≠ c} := ⟨b,bc.ne⟩
  let H := contractTriangle G A B
  have ne : B ≠ A := fun e => ab.ne (congrArg Subtype.val e.symm)
  have sub : G.induce {v | v ≠ c} ≤ addEdge H B A := by
    intro u v e
    by_cases ub : u=B
    · by_cases va : v=A
      · exact Or.inr ⟨ne,Or.inl ⟨ub,va⟩⟩
      · exact Or.inl (Or.inr (Or.inl ⟨ub,fun h => e.ne (ub.trans h.symm),va,Or.inl (ub ▸ e)⟩))
    · by_cases vb : v=B
      · by_cases ua : u=A
        · exact Or.inr ⟨ne,Or.inr ⟨ua,vb⟩⟩
        · exact Or.inl (Or.inr (Or.inr ⟨vb,ub,ua,Or.inl (vb ▸ e.symm)⟩))
      · exact Or.inl (Or.inl ⟨ub,vb,e⟩)
  have deg (u : {v : V // v ≠ c}) (ub : u ≠ B) (ua : u ≠ A) (ur : u.val ≠ r) :
      k ≤ H.degree u := (high _ ur).trans (contract_degree A B u ua ub
        (fun h₁ h₂ => ua (Subtype.ext (unique u.val h₁ h₂))))
  obtain ⟨s,d,step,run⟩ := rooted H B A ne size (two.1.mono sub)
    (fun v => (two.2 v).mono (fun _ _ e => sub e)) (by
      intro u v ub ua vb va uv
      by_cases h : u.val=r
      · exact Or.inr (deg v vb va fun e => uv (Subtype.ext (h.trans e.symm)))
      · exact Or.inl (deg u ub ua h))
  have both (i : ℕ) (hi : i<k-1) :
      s+d*i+1 ∈ G.cycleLengths ∧ s+d*i+2 ∈ G.cycleLengths := by
    obtain ⟨p,hp,hl,_⟩ := run i hi
    simpa only [hl] using contract_lengths (a := A) (b := B) ab ac bc p hp
  refine ⟨s+1,fun i hi => ?_⟩
  rcases step with rfl|rfl
  · by_cases h : i<k-1
    · convert (both i h).1 using 1; omega
    · convert (both (i-1) (by omega)).2 using 1; omega
  · by_cases h : i%2=0
    · convert (both (i/2) (by omega)).1 using 1; omega
    · convert (both (i/2) (by omega)).2 using 1; omega

end DeanReduction

namespace DeanWeak
open SimpleGraph DeanSeparations DeanBlocks

private theorem lift_reach {A B : Type} {H : SimpleGraph A} {D : SimpleGraph B}
    (f : A → B) (step : ∀ {u v}, H.Adj u v → D.Reachable (f u) (f v))
    {u v : A} (h : H.Reachable u v) : D.Reachable (f u) (f v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | cons e _ ih => exact (step e).trans ih

theorem two_connected_delete_away_subdivision {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {z c : V} (hz : TypeII G k z)
    (cz : c ≠ z) (nc : ¬ G.Adj z c) : IsTwoConn (G.induce {v | v ≠ c}) := by
  classical
  have conn := (typeII_two_connected G hz).2 c
  obtain ⟨x,y,xy,neigh,three,_⟩ := hz
  let H := smooth G z x y
  let C : Without z := ⟨c,cz⟩
  let X : Without C := ⟨x,fun h => nc ((neigh _).mpr (Or.inl (congrArg Subtype.val h.symm)))⟩
  let Y : Without C := ⟨y,fun h => nc ((neigh _).mpr (Or.inr (congrArg Subtype.val h.symm)))⟩
  let H' := H.induce {v | v ≠ C}
  have htwo : IsTwoConn H' := three.2.2 C
  let Z : Without c := ⟨z,Ne.symm cz⟩
  refine ⟨conn, fun w => ?_⟩
  let D := (G.induce {v | v ≠ c}).induce {v | v ≠ w}
  let f (v : Without C) : Without c := ⟨v.val.val,fun eq => v.property (Subtype.ext eq)⟩
  have fx : G.Adj z (f X).val := (neigh _).mpr (Or.inl rfl)
  have fy : G.Adj z (f Y).val := (neigh _).mpr (Or.inr rfl)
  have range (t : Without c) (tz : t ≠ Z) : ∃ v, f v=t :=
    ⟨⟨⟨t.val,fun e => tz (Subtype.ext e)⟩,fun e => t.property (congrArg Subtype.val e)⟩,Subtype.ext rfl⟩
  by_cases wz : w=Z
  · subst w
    let F (v : Without C) : Without Z := ⟨f v,fun e => v.val.property (congrArg Subtype.val e)⟩
    have base (r : Without C) (root : r=X ∨ r=Y) {u v : Without C}
        (ur : u ≠ r) (vr : v ≠ r) : D.Reachable (F u) (F v) := by
      let hom : H'.induce {s | s ≠ r} →g D := ⟨fun t => F t.val,by
        intro i j e
        rcases e with orig|⟨_,⟨ix,jy⟩|⟨iy,jx⟩⟩
        · exact orig
        · rcases root with rfl|rfl
          · exact (i.property (Subtype.ext ix)).elim
          · exact (j.property (Subtype.ext jy)).elim
        · rcases root with rfl|rfl
          · exact (j.property (Subtype.ext jx)).elim
          · exact (i.property (Subtype.ext iy)).elim⟩
      exact ((htwo.2 r) ⟨u,ur⟩ ⟨v,vr⟩).map hom
    have size : 4 ≤ Fintype.card (Without z) := by
      convert three.1 using 1
      exact congrArg (@Fintype.card (Without z)) (Subsingleton.elim _ _)
    have sz : 3 ≤ Fintype.card (Without C) := by
      change 3 ≤ Fintype.card {v : Without z // ¬ v=C}
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
      omega
    obtain ⟨p,_,hp⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {X,Y}) (t := Finset.univ)
      (by have := Finset.card_le_two (a := X) (b := Y); rw [Finset.card_univ]; omega)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hp
    have path (v : Without Z) : D.Reachable v (F p) := by
      obtain ⟨u,e⟩ := range v.val v.property
      have eq : F u=v := Subtype.ext e
      rw [← eq]
      by_cases ex : u=X
      · exact base Y (Or.inr rfl) (fun ey => xy (congrArg Subtype.val (ex.symm.trans ey))) hp.2
      · exact base X (Or.inl rfl) ex hp.1
    exact @Connected.mk _ D (fun u v => (path u).trans (path v).symm) ⟨F p⟩
  · obtain ⟨W,hW⟩ := range w wz
    let mid : Without w := ⟨Z,Ne.symm wz⟩
    let F (v : Without W) : Without w := ⟨f v.val,fun eq => v.property
      (Subtype.ext (Subtype.ext (congrArg (fun t : Without c => t.val) (eq.trans hW.symm))))⟩
    have step {i j : Without W} (e : (H'.induce {v | v ≠ W}).Adj i j) :
        D.Reachable (F i) (F j) := by
      rcases e with orig|⟨_,⟨ix,jy⟩|⟨iy,jx⟩⟩
      · exact (show D.Adj (F i) (F j) from orig).reachable
      · have ei : D.Adj mid (F i) := (neigh _).mpr (Or.inl (congrArg Subtype.val ix))
        have ej : D.Adj mid (F j) := (neigh _).mpr (Or.inr (congrArg Subtype.val jy))
        exact ei.symm.reachable.trans ej.reachable
      · have ei : D.Adj mid (F i) := (neigh _).mpr (Or.inr (congrArg Subtype.val iy))
        have ej : D.Adj mid (F j) := (neigh _).mpr (Or.inl (congrArg Subtype.val jx))
        exact ei.symm.reachable.trans ej.reachable
    have pick : ∃ t, D.Adj mid (F t) := by
      by_cases h : X=W
      · exact ⟨⟨Y,fun he => xy (congrArg Subtype.val (h.trans he.symm))⟩,fy⟩
      · exact ⟨⟨X,h⟩,fx⟩
    obtain ⟨t,et⟩ := pick
    have reach (v : Without w) : D.Reachable mid v := by
      by_cases vz : v.val=Z
      · exact (show v=mid from Subtype.ext vz) ▸ Reachable.refl _
      obtain ⟨u,e⟩ := range v.val vz
      let U : Without W := ⟨u,fun eq => v.property (e.symm.trans ((congrArg f eq).trans hW))⟩
      have eq : F U=v := Subtype.ext e
      exact eq ▸ et.reachable.trans (lift_reach F step ((htwo.2 W) t U))
    exact @Connected.mk _ D (fun u v => (reach u).symm.trans (reach v)) ⟨mid⟩

end DeanWeak

namespace DeanSeparations
open SimpleGraph DeanProgressions DeanBlocks

private theorem edge_through {V : Type} {G : SimpleGraph V} {x y : V} (h : G.Adj x y) (T : Set V) :
    1 ∈ Through G x y T := by
  refine ⟨.cons h .nil, Walk.IsPath.cons Walk.IsPath.nil (by simpa using h.ne),rfl,?_⟩
  intro w hw
  simp at hw
  tauto

private theorem two_through {V : Type} {G : SimpleGraph V} {x y z : V}
    (hx : G.Adj x z) (hy : G.Adj z y) (hne : x ≠ y) :
    2 ∈ Through G x y {z} := by
  refine ⟨.cons hx (.cons hy .nil), ?_, rfl, ?_⟩
  · apply Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simpa using hy.ne))
    simp [hx.ne,hne]
  · intro w hw
    simp at hw ⊢
    tauto

theorem triangle_at_cut {k : ℕ} (hk : 3 ≤ k) (hpaths : RootedPathTheorem k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (htwo : IsTwoConn G) (hd : ∀ v ≠ r, k ≤ G.degree v)
    (x y : {v : V // v ≠ r}) (hadj : G.Adj x.val y.val)
    (hn : ∀ v, G.Adj r v ↔ v = x.val ∨ v = y.val)
    (hsize : 4 ≤ Fintype.card {v : V // v ≠ r}) : ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  have card_eq {A : Type} (i j : Fintype A) : @Fintype.card A i = @Fintype.card A j :=
    congrArg (@Fintype.card A) (Subsingleton.elim i j)
  let W : Set V := {v | v ≠ r}
  have bound : Boundary G W x y := by
    intro a v h hv
    have eq : v = r := by simpa [W] using hv
    obtain ha | ha := (hn _).mp (eq ▸ h.symm)
    · exact Or.inl (Subtype.ext ha)
    · exact Or.inr (Subtype.ext ha)
  obtain ⟨a,d,step,run⟩ := paths_on_side hpaths G htwo.1 htwo.2 r hd
    (W := W) (by convert hsize using 1; exact card_eq _ _) x y (fun e => hadj.ne (congrArg Subtype.val e)) bound
  let X := Through G x.val y.val (W \ {x.val,y.val})
  let Y := Through G x.val y.val {r}
  let Z := insert 2 G.cycleLengths
  have join : ∀ m ∈ X, ∀ n ∈ Y, m+n ∈ Z := by
    have dis : Disjoint (W \ {x.val,y.val}) ({r} : Set V) :=
      Set.disjoint_left.mpr (fun v hv hw => hv.1 (Set.mem_singleton_iff.mp hw))
    exact fun _ hm _ hn' => sum_through hadj.ne dis hm hn'
  have pair : Run Y 1 1 2 := by
    intro i hi
    interval_cases i
    · exact edge_through hadj _
    · exact two_through ((hn _).mpr (Or.inl rfl)).symm ((hn _).mpr (Or.inr rfl)) hadj.ne
  have eq : k-1 = (k-2)+1 := by omega
  rw [eq] at run
  have growth : Run Z (a+1) 1 k := by
    rcases step with rfl | rfl
    · exact fun i hi => add_same_step run pair join i (by omega)
    · exact fun i hi => add_mixed_steps run pair join i (by omega)
  obtain ⟨m, hm, hdiv⟩ := divisible_of_consecutive (by omega) growth
  rcases hm with h2 | hm
  · have := Nat.le_of_dvd (by decide : 0 < 2) (show k ∣ 2 from h2 ▸ hdiv)
    omega
  · exact ⟨_,hm,hdiv⟩

end DeanSeparations

namespace DeanReduction
open SimpleGraph DeanPolygons DeanSeparations DeanWeak DeanProgressions

theorem weak_unique_triangle_edge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k)
    (rooted : RootedPathTheorem k) (weak : IsWeak G k) (size : 5 ≤ Fintype.card V)
    {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c)
    (unique : ∀ v, G.Adj v b → G.Adj v c → v=a) :
    ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  have sz (v : V) : 4 ≤ Fintype.card {w : V // w ≠ v} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    omega
  obtain ⟨r,high⟩ := second_degree G weak
  have useC (hc : DeanBlocks.IsTwoConn (G.induce {v | v ≠ c})) : ∃ m ∈ G.cycleLengths, k ∣ m := by
    obtain ⟨s,R⟩ := cycles_of_unique_triangle_edge hk rooted ab ac bc unique (sz c) hc r high
    exact divisible_of_consecutive (by omega : 0 < k) R
  rcases weak with ⟨three,_⟩|⟨z,hz⟩
  · exact useC (three.2.2 c)
  have two := typeII_two_connected G hz
  have highZ := (typeII_degrees G hz).2
  obtain ⟨x,y,xy,neigh,three,minD⟩ := hz
  have hz' : TypeII G k z := ⟨x,y,xy,neigh,three,minD⟩
  by_cases adj : G.Adj x.val y.val
  · exact triangle_at_cut (by omega) rooted G z two highZ x y adj neigh (sz z)
  have independent {u v : V} (zu : G.Adj z u) (zv : G.Adj z v) : ¬ G.Adj u v := by
    intro e
    rcases (neigh _).mp zu with h|h <;> rcases (neigh _).mp zv with h'|h'
    · exact e.ne (h.trans h'.symm)
    · exact adj (h ▸ h' ▸ e)
    · exact adj (h ▸ h' ▸ e.symm)
    · exact e.ne (h.trans h'.symm)
  by_cases zc : G.Adj z c
  · have zb : ¬ G.Adj z b := fun h => independent h zc bc
    have bz : b ≠ z := fun eq => independent (eq ▸ ab.symm) (eq ▸ bc) ac
    have del := two_connected_delete_away_subdivision G hz' bz zb
    obtain ⟨s,R⟩ := cycles_of_unique_triangle_edge hk rooted ac ab bc.symm
      (fun v h₁ h₂ => unique v h₂ h₁) (sz b) del r high
    exact divisible_of_consecutive (by omega) R
  · have cz : c ≠ z := fun eq => independent (eq ▸ ac.symm) (eq ▸ bc.symm) ab
    exact useC (two_connected_delete_away_subdivision G hz' cz zc)

end DeanReduction

namespace DeanRootCores
open SimpleGraph DeanPolygons Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
private theorem edgeIn {a b : V} {U : Set V} (e : G.Adj a b) (ha : a ∈ U) (hb : b ∈ U) :
    PathIn G U a b 1 := by
  refine ⟨e.toWalk,by simp [e.ne], rfl,?_⟩
  intro w hw
  have h : w=a ∨ w=b := by simpa [Adj.toWalk] using hw
  exact h.elim (fun e => e ▸ ha) (fun e => e ▸ hb)

omit [DecidableEq V] in
private theorem prepend {a b c : V} {U W : Set V} {n : ℕ} (e : G.Adj a b)
    (p : PathIn G U b c n) (fresh : a ∉ U) (ha : a ∈ W) (sub : U ⊆ W) :
    PathIn G W a c (n+1) := by
  obtain ⟨p,hp,hl,hs⟩ := p
  refine ⟨.cons e p,hp.cons (fun h => fresh (hs _ h)),by simp [hl],?_⟩
  intro w hw
  exact (List.mem_cons.mp hw).elim (fun h => h ▸ ha) (fun h => sub (hs _ h))

private theorem clique_chain {a b : V} {T : Finset V} {j : ℕ}
    (hab : a ≠ b) (ha : a ∉ T) (hb : b ∉ T) (cl : G.IsClique (T : Set V))
    (ea : ∀ u ∈ T, G.Adj a u) (eb : ∀ u ∈ T, G.Adj u b)
    (bound : j ≤ T.card) (direct : j=0 → G.Adj a b) :
    PathIn G (↑(insert a (insert b T)) : Set V) a b (j+1) := by
  induction j generalizing a T with
  | zero => exact edgeIn (direct rfl) (by simp) (by simp)
  | succ j ih =>
    obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < T.card)
    have tail := ih (a := u) (T := T.erase u) (fun h => hb (h ▸ hu)) (notMem_erase _ _)
      (fun h => hb (mem_erase.mp h).2)
      (fun _ hi _ hj h => cl (mem_erase.mp hi).2 (mem_erase.mp hj).2 h)
      (fun v hv => cl hu (mem_erase.mp hv).2 (Ne.symm (mem_erase.mp hv).1))
      (fun v hv => eb v (mem_erase.mp hv).2) (by rw [card_erase_of_mem hu]; omega)
      (fun _ => eb u hu)
    apply prepend (ea u hu) tail
    · simp [show a ≠ u from fun h => ha (h ▸ hu),hab,ha]
    · simp
    · intro v hv
      simp only [coe_insert,Set.mem_insert_iff,mem_coe] at hv ⊢
      exact Or.inr (hv.elim (fun h => Or.inr (h ▸ hu))
        (fun h => h.imp_right (fun w => (mem_erase.mp w).2)))

structure CliqueCore (G : SimpleGraph V) (x : V) (T : Finset V) : Prop where
  fresh : x ∉ T
  clique : G.IsClique (T : Set V)
  edges : ∀ u ∈ T, G.Adj x u

theorem CliqueCore.paths {x t : V} {T : Finset V} (c : CliqueCore G x T) (ht : t ∈ T)
    {i : ℕ} (hi : i < T.card) : PathIn G (↑(insert x T) : Set V) x t (i+1) := by
  have p := clique_chain (T := T.erase t) (fun h => c.fresh (h ▸ ht))
    (a := x) (b := t) (fun h => c.fresh (mem_erase.mp h).2) (notMem_erase _ _)
    (fun _ hu _ hv h => c.clique (mem_erase.mp hu).2 (mem_erase.mp hv).2 h)
    (fun u hu => c.edges u (mem_erase.mp hu).2)
    (fun u hu => c.clique (mem_erase.mp hu).2 ht (mem_erase.mp hu).1)
    (j := i) (by rw [card_erase_of_mem ht]; omega) (fun _ => c.edges t ht)
  simpa [insert_erase ht] using p

end DeanRootCores

namespace DeanReduction
open SimpleGraph DeanShortest DeanPolygons DeanProgressions DeanBlocks DeanSeparations DeanRootCores Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem cycles_of_complete_core {x : V} (p : G.Walk x x) (hp : p.IsCycle)
    {k loss : ℕ} (hk : 7 ≤ k) (hl : loss ≤ 2)
    (rooted : RootedPathTheorem (k-loss)) (r : V) (high : ∀ v ≠ r, k ≤ G.degree v)
    (md : ∀ v, loss+1 ≤ G.degree v) (two : IsTwoConn G)
    (lossBound : ∀ a : {v : V // v ∉ p.support},
      G.degree a.val ≤ (G.induce {v | v ∉ p.support}).degree a + loss)
    (clique : G.IsClique (p.support.toFinset : Set V))
    (size : loss+3 ≤ p.support.toFinset.card) (outside : ∃ w, w ∉ p.support) :
    ∃ start, Run G.cycleLengths start 1 k := by
  classical
  let U := univ.filter (fun v => v ∉ p.support)
  have memU (v : V) : v ∈ U ↔ v ∉ p.support := by simp [U]
  obtain ⟨w,hw⟩ := outside
  let M : Set V := compIn G U w
  obtain ⟨A,ib,di,s,d,ds,F⟩ := component_family_of_loss G p hp hl lossBound hk rooted
    r high md two memU w ((memU _).mpr hw)
  let a := p.getVert (A false)
  let b := p.getVert (A true)
  let C := p.support.toFinset
  have ha : a ∈ C := List.mem_toFinset.mpr (p.getVert_mem_support _)
  have hb : b ∈ C := List.mem_toFinset.mpr (p.getVert_mem_support _)
  have ne : a ≠ b := fun h => di false ((boundary_of_cycle hp).inj _ (ib _) _ (ib _) h)
  have cl : CliqueCore G a (C.erase a) := ⟨notMem_erase _ _,
    fun _ hi _ hj neq => clique (mem_erase.mp hi).2 (mem_erase.mp hj).2 neq,
    fun _ hi => clique ha (mem_erase.mp hi).2 (Ne.symm (mem_erase.mp hi).1)⟩
  have outer : Run (Through G a b M) (s+2) d ((k-loss-2)+1) := by
    intro i hi
    obtain ⟨t,ht,le,supp⟩ := F false i (by omega)
    exact ⟨t,ht,le.trans (by omega),fun v hv => supp v hv⟩
  have inner : Run (Through G a b (C : Set V)) 1 1 (loss+2) := by
    intro i hi
    have bound : i < (C.erase a).card := by rw [card_erase_of_mem ha]; change loss+3 ≤ C.card at size; omega
    obtain ⟨t,ht,le,supp⟩ := cl.paths (mem_erase.mpr ⟨ne.symm,hb⟩) bound
    rw [insert_erase ha] at supp
    exact ⟨t,ht,le.trans (by omega),fun v hv => Or.inr (Or.inr (supp v hv))⟩
  have dis : Disjoint M (C : Set V) :=
    Set.disjoint_left.mpr (fun _ h h' => (memU _).mp (compIn_subset h) (List.mem_toFinset.mp h'))
  have add := fun (m : ℕ) (hm : m ∈ Through G a b M) (n : ℕ)
    (hn : n ∈ Through G a b (C : Set V)) => sum_through ne dis hm hn
  have extract {s : ℕ} (q : Run (insert 2 G.cycleLengths) s 1 k) (large : 3 ≤ s) :
      Run G.cycleLengths s 1 k := by
    intro i hi
    exact (q i hi).resolve_left (by change s+1*i ≠ 2; omega)
  rcases ds with rfl|rfl
  · refine ⟨s+2+1,extract (fun i hi => ?_) (by omega)⟩
    exact add_same_step (t := loss+1) outer inner add i (by omega)
  · refine ⟨s+2+1,extract (fun i hi => ?_) (by omega)⟩
    exact add_mixed_steps outer inner add i (by omega)

end DeanReduction

namespace DeanSeparations
open SimpleGraph DeanBlocks Finset

def LargeSideTheorem (k : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ r, (G.induce {v | v ≠ r}).Connected) →
    ∀ r : V, (∀ v ≠ r, k ≤ G.degree v) →
    ∀ {S T : Set V} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)],
    4 ≤ Fintype.card S → 4 ≤ Fintype.card T →
    ∀ (x y : V), x ≠ y → ∀ (hxS : x ∈ S) (hyS : y ∈ S) (hxT : x ∈ T) (hyT : y ∈ T),
    Boundary G S ⟨x,hxS⟩ ⟨y,hyS⟩ → Boundary G T ⟨x,hxT⟩ ⟨y,hyT⟩ →
    (∀ v ∈ S, v ∈ T → v = x ∨ v = y) → ∃ m ∈ G.cycleLengths, k ∣ m

private theorem component_reps {k : ℕ} (hk : 3 ≤ k) (cut : LargeSideTheorem k)
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (htwo : IsTwoConn G)
    (hd : ∀ v ≠ r, k ≤ G.degree v) (x y : V) (hxy : x ≠ y)
    (u v : V) (hu : u ∈ (univ \ {x,y} : Finset V)) (hv : v ∈ (univ \ {x,y} : Finset V))
    (hdj : Disjoint (compIn G (univ \ {x,y}) u) (compIn G (univ \ {x,y}) v)) :
    (∃ m ∈ G.cycleLengths, k ∣ m) ∨
      ((u = r ∨ v = r) ∧ r ≠ x ∧ r ≠ y ∧ G.neighborFinset r ⊆ {x,y}) := by
  classical
  have card_eq {A : Type} (i j : Fintype A) : @Fintype.card A i = @Fintype.card A j :=
    congrArg (@Fintype.card A) (Subsingleton.elim i j)
  let R : Finset V := {x,y}
  let U := univ \ R
  let C (u : V) := compIn G U u
  let W (u : V) := C u ∪ R
  have hUr : univ \ U ⊆ R := by simp [U]
  have hmem (a : V) : x ∈ W a ∧ y ∈ W a := by simp [W,R]
  have boundary (a : V) : Boundary G (W a : Set V) ⟨x,(hmem a).1⟩ ⟨y,(hmem a).2⟩ := by
    intro b t hab hout
    have hb : b.val ∈ C a ∨ b.val ∈ R := mem_union.mp b.property
    rcases hb with hin | hr
    · have ht : t ∉ C a := fun h => hout (mem_union_left _ h)
      have htr : t ∉ R := fun h => hout (mem_union_right _ h)
      exact (compIn_no_edge_out hin (mem_sdiff.mpr ⟨mem_univ _,htr⟩) ht hab).elim
    · rcases mem_insert.mp hr with hx | hy
      · exact Or.inl (Subtype.ext hx)
      · exact Or.inr (Subtype.ext (mem_singleton.mp hy))
  have small {a : V} (ha : a ∈ U) (hsmall : ¬ 4 ≤ Fintype.card (W a : Set V)) :
      a = r ∧ r ≠ x ∧ r ≠ y ∧ G.neighborFinset r ⊆ R := by
    have deg (v : V) (h : v ∈ C a) : G.degree v ≤ 2 := by
      have hlt := (G.induce (W a : Set V)).degree_lt_card_verts
        ⟨v, mem_union_left R h⟩
      rw [degree_induce_compIn_union h hUr] at hlt
      omega
    have eqr (v : V) (h : v ∈ C a) : v = r := by
      by_contra hne
      have := hd v hne
      have := deg v h
      omega
    have ha' : a ∈ C a := self_mem_compIn ha
    have ar := eqr a ha'
    have hnot := (mem_sdiff.mp ha).2
    have hx : a ≠ x := fun h => hnot (by simp [R,h])
    have hy : a ≠ y := fun h => hnot (by simp [R,h])
    refine ⟨ar,ar ▸ hx,ar ▸ hy,?_⟩
    intro w hw
    by_contra hwr
    have hadj := (mem_neighborFinset ..).mp hw
    have hwu : w ∈ U := mem_sdiff.mpr ⟨mem_univ _,hwr⟩
    by_cases hwc : w ∈ C a
    · exact hadj.ne (eqr w hwc).symm
    · exact compIn_no_edge_out ha' hwu hwc (ar ▸ hadj)
  by_cases su : 4 ≤ Fintype.card (W u : Set V)
  · by_cases sv : 4 ≤ Fintype.card (W v : Set V)
    · left
      apply cut G htwo.1 htwo.2 r hd (S := (W u : Set V)) (T := (W v : Set V))
        (by convert su using 1; exact card_eq _ _) (by convert sv using 1; exact card_eq _ _) x y hxy
        (hmem u).1 (hmem u).2 (hmem v).1 (hmem v).2 (boundary u) (boundary v)
      intro w hwu hwv
      by_cases hw : w ∈ R
      · simpa [R] using hw
      · exact (Finset.disjoint_left.mp hdj ((mem_union.mp hwu).resolve_right hw)
          ((mem_union.mp hwv).resolve_right hw)).elim
    · exact Or.inr ⟨Or.inr (small hv sv).1,(small hv sv).2⟩
  · exact Or.inr ⟨Or.inl (small hu su).1,(small hu su).2⟩

theorem component_alternative {k : ℕ} (hk : 3 ≤ k) (cut : LargeSideTheorem k)
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (htwo : IsTwoConn G)
    (hd : ∀ v ≠ r, k ≤ G.degree v) (x y : V) (hxy : x ≠ y)
    (hcut : ¬ (G.induce ((univ \ {x,y} : Finset V) : Set V)).Connected)
    (hsize : 3 ≤ Fintype.card V) :
    (∃ m ∈ G.cycleLengths, k ∣ m) ∨
      (r ≠ x ∧ r ≠ y ∧ G.neighborFinset r ⊆ {x,y}) := by
  classical
  let R : Finset V := {x,y}
  let U := univ \ R
  have hrs : R.card = 2 := card_pair hxy
  have hU : U.Nonempty := by
    apply card_pos.mp
    have h := card_sdiff_add_card_eq_card (subset_univ R)
    rw [card_univ] at h
    change 0 < (univ \ R).card
    omega
  obtain ⟨u,hu,v,hv,hdj⟩ := not_connected_induce_exists_disjoint_compIn hU hcut
  exact (component_reps hk cut G r htwo hd x y hxy u v hu hv hdj).imp_right And.right

theorem reachable_after_pair {k : ℕ} (hk : 3 ≤ k) (cut : LargeSideTheorem k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (htwo : IsTwoConn G) (hd : ∀ v ≠ r, k ≤ G.degree v)
    (hno : ¬ ∃ m ∈ G.cycleLengths, k ∣ m) (x y : V) (hxy : x ≠ y)
    (u v : ((univ \ {x,y} : Finset V) : Set V)) (hu : u.val ≠ r) (hv : v.val ≠ r) :
    (G.induce ((univ \ {x,y} : Finset V) : Set V)).Reachable u v := by
  classical
  by_contra hr
  let U : Finset V := univ \ {x,y}
  have hdj : Disjoint (compIn G U u.val) (compIn G U v.val) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨hwU,p,hp⟩ := mem_compIn_iff.mp hw
    obtain ⟨_,q,hq⟩ := mem_compIn_iff.mp hw'
    have pu := (reachable_induce_iff (U := (U : Set V)) u.property hwU).mpr ⟨p,hp⟩
    have qv := (reachable_induce_iff (U := (U : Set V)) v.property hwU).mpr ⟨q,hq⟩
    exact hr (pu.trans qv.symm)
  rcases component_reps hk cut G r htwo hd x y hxy u.val v.val u.property v.property hdj
    with h | ⟨eq,_⟩
  · exact hno h
  · exact eq.elim hu hv

end DeanSeparations

namespace DeanSeparations
open SimpleGraph DeanWeak DeanBlocks Finset

def delete_pair_iso {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (x : V) (y : Without x) :
    ((G.induce {v | v ≠ x}).induce {v | v ≠ y}) ≃g
      G.induce ((univ \ {x,y.val} : Finset V) : Set V) := by
  classical
  exact {
    toFun := fun v => ⟨v.val.val, by
      simp only [mem_coe,mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton,not_or]
      exact ⟨v.val.property, fun h => v.property (Subtype.ext h)⟩⟩
    invFun := fun v => by
      have h : v.val ≠ x ∧ v.val ≠ y.val := by simpa using v.property
      exact ⟨⟨v.val,h.1⟩, fun e => h.2 (congrArg Subtype.val e)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }

theorem typeI_or_cycle {k : ℕ} (hk : 3 ≤ k) (cut : LargeSideTheorem k)
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (htwo : IsTwoConn G)
    (hd : ∀ v ≠ r, k ≤ G.degree v) (hr : 3 ≤ G.degree r) :
    (ThreeConnected G ∧ ∃ s, ∀ v ≠ s, k ≤ G.degree v) ∨ ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  by_cases ans : ∃ m ∈ G.cycleLengths, k ∣ m
  · exact Or.inr ans
  left
  have hsize := G.degree_lt_card_verts r
  refine ⟨⟨by omega,htwo.1,?_⟩,⟨r,hd⟩⟩
  intro x
  refine ⟨htwo.2 x,?_⟩
  intro y
  apply (delete_pair_iso G x y).connected_iff.mpr
  by_contra hcut
  obtain h | ⟨_,_,hsub⟩ := component_alternative hk cut G r htwo hd x y.val
    (Ne.symm y.property) hcut (by omega)
  · exact ans h
  · have hle := card_le_card hsub
    rw [card_neighborFinset_eq_degree, card_pair (Ne.symm y.property)] at hle
    omega

end DeanSeparations

namespace DeanProgressions
open SimpleGraph

private theorem length_or_next {a k : ℕ} (hk : 0 < k) :
    (∃ i < k-1, k ∣ a+i) ∨ k ∣ a+(k-1) := by
  by_cases h : ∃ i < k-1, k ∣ a+i
  · exact Or.inl h
  · right
    have exists_i : ∃ i < k, k ∣ a+i := by
      obtain ⟨m, ⟨i,hi,rfl⟩, hm⟩ := divisible_of_consecutive
        (S := {m | ∃ i < k, a+i = m}) hk (a := a)
        (fun i hi => ⟨i,hi,by simp⟩)
      exact ⟨i,hi,hm⟩
    obtain ⟨i,hi,hdiv⟩ := exists_i
    by_cases hi' : i < k-1
    · exact (h ⟨i,hi',hdiv⟩).elim
    · rwa [show k-1 = i by omega]

theorem even_two_cut {V : Type*} {G : SimpleGraph V} {x y : V} {S T : Set V}
    {q : ℕ} (hq : 2 ≤ q) (hne : x ≠ y) (hd : Disjoint S T)
    (hs : Admissible (Through G x y S) (2*q-1))
    {p t : ℕ} (hp : p ∈ Through G x y T) (ht : t ∈ Through G x y T)
    (hpar : p % 2 ≠ t % 2) : ∃ m ∈ G.cycleLengths, 2*q ∣ m := by
  obtain ⟨a,d,hstep,run⟩ := hs
  let L := insert 2 G.cycleLengths
  have shift {b} (hb : b ∈ Through G x y T) : Run L (a+b) d (2*q-1) := by
    intro i hi
    rw [show a+b+d*i = (a+d*i)+b by omega]
    exact sum_through hne hd (run i hi) hb
  suffices ans : ∃ m ∈ L, 2*q ∣ m by
    obtain ⟨m,hm,hdiv⟩ := ans
    rcases hm with h2 | hcyc
    · have h := Nat.le_of_dvd (by decide : 0 < 2) (show 2*q ∣ 2 from h2 ▸ hdiv)
      omega
    · exact ⟨_,hcyc,hdiv⟩
  rcases hstep with rfl | rfl
  · rcases length_or_next (a := a+p) (by omega : 0 < 2*q) with ⟨i,hi,hm⟩ | hlast
    · exact ⟨_, by simpa using shift hp i hi, hm⟩
    rcases length_or_next (a := a+t) (by omega : 0 < 2*q) with ⟨i,hi,hm⟩ | hlast'
    · exact ⟨_, by simpa using shift ht i hi, hm⟩
    have h1 := dvd_trans (dvd_mul_right 2 q) hlast
    have h2 := dvd_trans (dvd_mul_right 2 q) hlast'
    omega
  · by_cases he : Even (a+p)
    · exact divisible_of_even_step_two (by omega) he (fun i hi => shift hp i (by omega))
    · have he' : Even (a+t) := by rw [Nat.even_iff] at *; omega
      exact divisible_of_even_step_two (by omega) he' (fun i hi => shift ht i (by omega))

end DeanProgressions

namespace DeanExceptions
open SimpleGraph

theorem cycleLengths_copy {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : Copy G H) : G.cycleLengths ⊆ H.cycleLengths := by
  rintro m ⟨v, w, hw, rfl⟩
  exact ⟨f v, w.map f.toHom, hw.map f.injective, by simp⟩

private def side {k : ℕ} (i : Fin (2*k)) : Fin k ⊕ Fin k :=
  let j : Fin k := ⟨i.val / 2, by omega⟩
  if i.val % 2 = 0 then Sum.inl j else Sum.inr j

end DeanExceptions

namespace DeanSeparations
open SimpleGraph DeanProgressions

def BipartiteCycleTheorem (q : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W) [DecidableRel B.Adj],
    B.Coloring Bool → 4 ≤ Fintype.card W → ∀ x y : W,
    (∀ w ≠ x, w ≠ y → 2*q ≤ B.degree w) → Admissible B.cycleLengths q

def RootParityTheorem : Prop :=
  ∀ {W : Type} [Fintype W] (B : SimpleGraph W) (x y : W), x ≠ y →
    4 ≤ Fintype.card W → (addEdge B x y).Connected →
    (∀ r, ((addEdge B x y).induce {v | v ≠ r}).Connected) →
    Nonempty (B.Coloring Bool) ∨ ∃ p ∈ Through B x y Set.univ,
      ∃ t ∈ Through B x y Set.univ, p % 2 ≠ t % 2

private theorem lift_through {V : Type} {G : SimpleGraph V} {S : Set V} (x y : S) :
    Through (G.induce S) x y Set.univ ⊆ Through G x.val y.val (S \ {x.val,y.val}) := by
  rintro m ⟨p,hp,rfl,_⟩
  let f : G.induce S ↪g G := Embedding.induce S
  have h : p.length ∈ Through G (f x) (f y) (S \ {x.val,y.val}) := by
    refine ⟨p.map f.toHom,hp.map f.injective,by simp,?_⟩
    intro v hv
    rw [Walk.support_map,List.mem_map] at hv
    obtain ⟨w,_,rfl⟩ := hv
    change w.val = x.val ∨ w.val = y.val ∨ w.val ∈ S \ {x.val,y.val}
    by_cases hx : w.val = x.val <;> by_cases hy : w.val = y.val <;> simp [hx,hy,w.property]
  exact h

theorem large_sides_of_even {q : ℕ} (hq : 2 ≤ q) (paths : RootedPathTheorem (2*q))
    (cycles : BipartiteCycleTheorem q) (parity : RootParityTheorem) : LargeSideTheorem (2*q) := by
  intro V _ _ G _ hc hdel r hd S T _ _ hs ht x y hxy hxS hyS hxT hyT bs bt sep
  let core (W : Set V) := W \ {x,y}
  have dis : Disjoint (core S) (core T) :=
    Set.disjoint_left.mpr (fun v hv hw => hv.2 (sep v hv.1 hw.1))
  have side {W U : Set V} [DecidablePred (· ∈ W)] (hx : x ∈ W) (hy : y ∈ W)
      (hsz : 4 ≤ Fintype.card W) (hb : Boundary G W ⟨x,hx⟩ ⟨y,hy⟩)
      (hdis : Disjoint (core U) (core W)) (hr : r ∉ core W)
      (hu : Admissible (Through G x y (core U)) (2*q-1)) :
      ∃ m ∈ G.cycleLengths, 2*q ∣ m := by
    let X : W := ⟨x,hx⟩
    let Y : W := ⟨y,hy⟩
    have ne : X ≠ Y := fun eq => hxy (congrArg Subtype.val eq)
    obtain ⟨hc',hdel'⟩ := rooted_side hc hdel ne hb
    rcases parity (G.induce W) X Y ne hsz hc' hdel' with hcolor | ⟨p,hp,t,ht,hpar⟩
    · obtain ⟨c⟩ := hcolor
      have hadm := cycles (G.induce W) c hsz X Y (by
        intro w hwx hwy
        rw [degree_on_side hb w hwx hwy]
        apply hd
        intro eq
        apply hr
        rw [← eq]
        exact ⟨w.property, fun h => (h.elim (fun he => hwx (Subtype.ext he))
          (fun he => hwy (Subtype.ext he)))⟩)
      obtain ⟨m,hm,hdiv⟩ := even_bipartite_half c hq hadm
      exact ⟨m,DeanExceptions.cycleLengths_copy (Embedding.induce W).toCopy hm,hdiv⟩
    · exact even_two_cut hq hxy hdis hu (lift_through X Y hp) (lift_through X Y ht) hpar
  by_cases hr : r ∈ core S
  · exact side hxT hyT ht bt dis (Set.disjoint_left.mp dis hr)
      (paths_on_side paths G hc hdel r hd hs _ _ (fun eq => hxy (congrArg Subtype.val eq)) bs)
  · exact side hxS hyS hs bs dis.symm hr
      (paths_on_side paths G hc hdel r hd ht _ _ (fun eq => hxy (congrArg Subtype.val eq)) bt)

end DeanSeparations

namespace DeanWeak
open SimpleGraph DeanSeparations Finset

theorem smooth_connected_after_pair {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (z : V) (x y : Without z) (hxy : x ≠ y) (hn : ∀ w, G.Adj z w ↔ w = x.val ∨ w = y.val)
    (a b : Without z)
    (hsize : (univ \ {a,b} : Finset (Without z)).Nonempty)
    (reach : ∀ u v : ((univ \ {a.val,b.val} : Finset V) : Set V), u.val ≠ z → v.val ≠ z →
      (G.induce ((univ \ {a.val,b.val} : Finset V) : Set V)).Reachable u v) :
    ((smooth G z x y).induce ((univ \ {a,b} : Finset (Without z)) : Set (Without z))).Connected := by
  classical
  let S : Finset V := univ \ {a.val,b.val}
  let T : Finset (Without z) := univ \ {a,b}
  let e : (T : Set (Without z)) ↪ (S : Set V) := {
    toFun := fun u => ⟨u.val.val, by
      have h : u.val ≠ a ∧ u.val ≠ b := by simpa [T] using u.property
      simpa [S] using And.intro (fun ha => h.1 (Subtype.ext ha)) (fun hb => h.2 (Subtype.ext hb))⟩
    inj' := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : (S : Set V) => t.val) h)) }
  have outside {v : (S : Set V)} (hv : v ∉ Set.range e) : v.val = z := by
    by_contra h
    let w : Without z := ⟨v.val,h⟩
    have hSv : v.val ≠ a.val ∧ v.val ≠ b.val := by simpa [S] using v.property
    have ht : w ∈ T := by
      simp only [T,mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton,not_or]
      exact ⟨fun he => hSv.1 (congrArg Subtype.val he),fun he => hSv.2 (congrArg Subtype.val he)⟩
    exact hv ⟨⟨w,ht⟩,rfl⟩
  let root (u : (T : Set (Without z))) := u.val = x ∨ u.val = y
  obtain ⟨w,hw⟩ := hsize
  let t : (T : Set (Without z)) := if h : ∃ u, root u then h.choose else ⟨w,hw⟩
  have ht (h : ∃ u, root u) : root t := by
    simpa only [t,dif_pos h] using h.choose_spec
  apply connected_of_accessible_projection (H := G.induce (S : Set V)) e t
    (fun u v => reach _ _ u.val.property v.val.property) (fun _ _ h => Or.inl h)
  intro u v h hv
  have hav : G.Adj v.val u.val.val := h.symm
  rw [outside hv] at hav
  have hu : root u := ((hn _).mp hav).imp Subtype.ext Subtype.ext
  have ht' := ht ⟨u,hu⟩
  change u = t ∨ (smooth G z x y).Adj u.val t.val
  rcases hu with hu | hu <;> rcases ht' with ht | ht
  · exact Or.inl (Subtype.ext (hu.trans ht.symm))
  · exact Or.inr (Or.inr ⟨hxy,Or.inl ⟨hu,ht⟩⟩)
  · exact Or.inr (Or.inr ⟨hxy,Or.inr ⟨hu,ht⟩⟩)
  · exact Or.inl (Subtype.ext (hu.trans ht.symm))

end DeanWeak

namespace DeanReduction
open SimpleGraph DeanWeak DeanBlocks DeanSeparations Finset

lemma two_le_degree {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card W) (h2 : IsTwoConn G) (v : W) :
    2 ≤ G.degree v := by
  by_contra hlt
  have hle1 : (G.neighborFinset v).card ≤ 1 := by
    rw [card_neighborFinset_eq_degree]
    omega
  rcases Nat.eq_zero_or_pos (G.neighborFinset v).card with h0 | hpos
  · have hex : ∃ w : W, w ≠ v := by
      by_contra hall
      push Not at hall
      have hsub : Fintype.card W ≤ 1 :=
        Fintype.card_le_one_iff.mpr (fun a b ↦ by rw [hall a, hall b])
      omega
    rcases hex with ⟨w, hwv⟩
    obtain ⟨p⟩ := h2.1 v w
    cases p with
    | nil => exact hwv rfl
    | cons hadj _ =>
      have hm : _ ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr hadj
      rw [Finset.card_eq_zero.mp h0] at hm
      simp at hm
  · have hc1 : (G.neighborFinset v).card = 1 := by omega
    rcases Finset.card_eq_one.mp hc1 with ⟨u, hu⟩
    have hex : ∃ w : W, w ≠ v ∧ w ≠ u := by
      have hsub : ({v, u} : Finset W).card ≤ 2 := Finset.card_le_two
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := {v, u}) (t := Finset.univ) (by simp; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      exact ⟨w, hw⟩
    rcases hex with ⟨w, hwv, hwu⟩
    have hv_ne_u : v ≠ u := by
      rintro rfl
      have hm : v ∈ G.neighborFinset v := by simp [hu]
      exact G.loopless.irrefl v ((G.mem_neighborFinset _ _).mp hm)
    obtain ⟨p, hp⟩ := (reachable_induce_iff (U := {t : W | t ≠ u}) hv_ne_u hwu).mp
      ((h2.2 u) ⟨v, hv_ne_u⟩ ⟨w, hwu⟩)
    cases p with
    | nil => exact hwv rfl
    | @cons _ nxt _ hadj _ =>
      have hm : nxt ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr hadj
      rw [hu, Finset.mem_singleton] at hm
      exact hp nxt (by simp) hm

theorem weak_or_cycle {k : ℕ} (hk : 7 ≤ k) (cut : LargeSideTheorem k) (hpaths : RootedPathTheorem k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (hc : 3 ≤ Fintype.card V) (htwo : IsTwoConn G)
    (hd : ∀ v ≠ r, k ≤ G.degree v) : IsWeak G k ∨ ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  by_cases ans : ∃ m ∈ G.cycleLengths, k ∣ m
  · exact Or.inr ans
  left
  by_cases hr : 3 ≤ G.degree r
  · exact Or.inl ((typeI_or_cycle (by omega) cut G r htwo hd hr).resolve_right ans)
  right
  have h2 := two_le_degree hc htwo r
  have d2 : (G.neighborFinset r).card = 2 := by rw [card_neighborFinset_eq_degree]; omega
  obtain ⟨x,y,hxy,heq⟩ := card_eq_two.mp d2
  have hn : ∀ w, G.Adj r w ↔ w = x ∨ w = y := by
    intro w
    rw [← mem_neighborFinset,heq,mem_insert,mem_singleton]
  have hx : G.Adj r x := (hn _).mpr (Or.inl rfl)
  have hy : G.Adj r y := (hn _).mpr (Or.inr rfl)
  let X : Without r := ⟨x,hx.ne.symm⟩
  let Y : Without r := ⟨y,hy.ne.symm⟩
  have hXY : X ≠ Y := fun e => hxy (congrArg Subtype.val e)
  have hcard : 4 ≤ Fintype.card (Without r) := by
    have hlarge := (hd x hx.ne.symm).trans_lt (G.degree_lt_card_verts x)
    change 4 ≤ Fintype.card {w : V // ¬ w = r}
    rw [Fintype.card_subtype_compl]
    rw [Fintype.card_subtype_eq]
    omega
  have miss : ¬ G.Adj X.val Y.val := fun h =>
    ans (triangle_at_cut (by omega) hpaths G r htwo hd X Y h hn hcard)
  let H := smooth G r X Y
  have dH (w : Without r) : k ≤ H.degree w := by
    rw [show H.degree w = G.degree w.val from smooth_degree_eq G r X Y hXY miss hn w]
    exact hd _ w.property
  have bnd : Boundary G {w | w ≠ r} X Y := by
    intro w v h hout
    have eq : v = r := by simpa using hout
    exact ((hn w.val).mp (eq ▸ h.symm)).imp Subtype.ext Subtype.ext
  obtain ⟨hH,hHr⟩ := rooted_side htwo.1 htwo.2 hXY bnd
  refine ⟨r,X,Y,hXY,hn,⟨hcard,hH,?_⟩,?_⟩
  · intro a
    refine ⟨hHr a,?_⟩
    intro b
    apply (delete_pair_iso H a b).connected_iff.mpr
    have hne : a ≠ b.val := Ne.symm b.property
    have hab : a.val ≠ b.val.val := fun eq => hne (Subtype.ext eq)
    have nonempty : (univ \ {a,b.val} : Finset (Without r)).Nonempty := by
      apply card_pos.mp
      have hh := card_sdiff_add_card_eq_card (subset_univ ({a,b.val} : Finset (Without r)))
      rw [card_univ,card_pair hne] at hh
      omega
    exact smooth_connected_after_pair G r X Y hXY hn a b.val nonempty
      (reachable_after_pair (by omega) cut G r htwo hd ans a.val b.val.val hab)
  · exact @SimpleGraph.le_minDegree_of_forall_le_degree _ H _ _ ⟨X⟩ k dH

theorem dean_ge_seven_of_weak {k : ℕ} (hk : 7 ≤ k)
    (cut : LargeSideTheorem k) (paths : RootedPathTheorem k)
    (weak : ∀ {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W) [DecidableRel B.Adj],
      IsWeak B k → ∃ m ∈ B.cycleLengths, k ∣ m)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hd : k ≤ G.minDegree) : ∃ m ∈ G.cycleLengths, k ∣ m := by
  apply divisible_of_block (k := k) (by omega) _ G hc hd
  intro W _ _ B _ r hs ht hv
  exact (weak_or_cycle hk cut paths B r hs ht hv).elim (weak B) id

theorem even_target_of_weak
    (paths : ∀ q, 4 ≤ q → RootedPathTheorem (2*q))
    (cycles : ∀ q, 4 ≤ q → BipartiteCycleTheorem q)
    (parity : RootParityTheorem)
    (weak : ∀ {V : Type} [Fintype V] [DecidableEq V] (q : ℕ), 4 ≤ q →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsWeak G (2*q) →
        ∃ m ∈ G.cycleLengths, (2*q) ∣ m) :
    DeanPorted.EvenGoal := by
  intro V _ _ k hk he G _ hc hd
  obtain ⟨q,hq⟩ := he
  obtain rfl : k = 2*q := by omega
  have h4 : 4 ≤ q := by omega
  exact dean_ge_seven_of_weak (by omega) (large_sides_of_even (by omega) (paths q h4)
    (cycles q h4) parity) (paths q h4) (fun B _ => weak q h4 B) G hc hd

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations DeanWeak DeanBlocks Finset
variable {V : Type} {G : SimpleGraph V}

private def four (a b c d : V) : ℕ → V
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private theorem diamond {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (da : G.Adj d a) (ac : G.Adj a c) (bd : b ≠ d) : EarPolygon G 1 4 (four a b c d) := by
  let f := four a b c d
  have inj (i : ℕ) (hi : i<4) (j : ℕ) (hj : j<4) : f i=f j → i=j := by
    have := ab.ne; have := bc.ne; have := cd.ne; have := da.ne; have := ac.ne
    interval_cases i <;> interval_cases j <;> simp_all [f,four,ne_comm]
  have step (i : ℕ) (hi : i+1<4) : G.Adj (f i) (f (i+1)) := by
    have bound : i ≤ 2 := by omega
    interval_cases i <;> first | exact ab | exact bc | exact cd
  have base : BoundaryOrder G 2 f := ⟨by decide,fun i hi j hj => inj i (by omega) j (by omega),
    fun i hi => step i (by omega),ab.symm⟩
  have tri : BoundaryOrder G 3 f := ⟨by decide,fun i hi j hj => inj i (by omega) j (by omega),
    fun i hi => step i (by omega),ac.symm⟩
  have sq : BoundaryOrder G 4 f := ⟨by decide,inj,step,da⟩
  exact .grow (.grow (.edge base) tri (fun _ _ => rfl)) sq (fun _ _ => rfl)

private theorem outside_four_clique [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {C : Finset V}
    (sz : 4 ≤ C.card) (cl : G.IsClique (C : Set V)) (small : ∀ f, ¬ EarPolygon G 1 5 f)
    {w : V} (out : w ∉ C) : (G.neighborFinset w ∩ C).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  by_contra ab
  let T := (C.erase a).erase b
  obtain ⟨wa,ac⟩ := mem_inter.mp ha
  obtain ⟨wb,bc⟩ := mem_inter.mp hb
  have bt : b ∈ C.erase a := mem_erase.mpr ⟨Ne.symm ab,bc⟩
  have st : 2 ≤ T.card := by simp [T,card_erase_of_mem bt,card_erase_of_mem ac]; omega
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<T.card)
  obtain ⟨y,hy,yx⟩ := exists_mem_ne st x
  have prop (z : V) (hz : z ∈ T) : z ≠ a ∧ z ≠ b ∧ z ∈ C :=
    ⟨(mem_erase.mp (mem_erase.mp hz).2).1,(mem_erase.mp hz).1,(mem_erase.mp (mem_erase.mp hz).2).2⟩
  obtain ⟨xa,xb,xc⟩ := prop x hx
  obtain ⟨ya,yb,yc⟩ := prop y hy
  have p := diamond (cl ac xc xa.symm) (cl xc yc yx.symm) (cl yc bc yb) (cl bc ac (Ne.symm ab))
    (cl ac yc ya.symm) xb
  have fresh : w ∉ vertexSet (four a x y b) 4 := by
    rintro ⟨i,hi,e⟩
    apply out
    rw [← e]
    interval_cases i <;> assumption
  obtain ⟨f,h⟩ := grow_on_edge p (i := 0) (by decide) fresh ((G.mem_neighborFinset _ _).mp wa).symm
    ((G.mem_neighborFinset _ _).mp wb).symm
  exact small f h

theorem weak_triangle_no_five {k : ℕ} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hk : 7 ≤ k) (rooted : ∀ j, 5 ≤ j → RootedPathTheorem j) (hw : IsWeak G k)
    (size : 5 ≤ Fintype.card V) (triangle : 3 ∈ G.cycleLengths)
    (small : ∀ f, ¬ EarPolygon G 1 5 f) : ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  obtain ⟨f,p⟩ := ear_of_cycle (d := 1) triangle
  let a := f 0
  let b := f 1
  let c := f 2
  have ab : G.Adj a b := p.boundary.step 0 (by decide)
  have bc : G.Adj b c := p.boundary.step 1 (by decide)
  have ca : G.Adj c a := p.boundary.close
  by_cases lone : ∀ v, G.Adj v a → G.Adj v c → v=b
  · exact weak_unique_triangle_edge G (by omega) (rooted k (by omega)) hw size ab.symm bc ca.symm lone
  push Not at lone
  obtain ⟨d,da,dc,db⟩ := lone
  have q := diamond ab bc dc.symm da ca.symm db.symm
  by_cases bd : G.Adj b d
  · let C : Finset V := {a,b,c,d}
    have ac : a ≠ c := ca.ne.symm
    have ad : a ≠ d := da.ne.symm
    have cd : c ≠ d := dc.ne.symm
    have sc : C.card=4 := by simp [C,ab.ne,ac,ad,bc.ne,bd.ne,cd]
    have cl : G.IsClique (C : Set V) := by
      intro u hu v hv ne
      simp only [C,mem_coe,mem_insert,mem_singleton] at hu hv
      rcases hu with rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl <;>
        first | contradiction | assumption | apply Adj.symm; assumption
    let t : G.Walk a a := .cons ab (.cons bc (.cons dc.symm da.toWalk))
    have ht : t.IsCycle := by
      apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      constructor
      · simp [t,Walk.cons_isPath_iff,Adj.toWalk,ab.ne.symm,bc.ne,bd.ne,ca.ne,cd,da.ne]
      · simp [t,Adj.toWalk]
    have eq : t.support.toFinset=C := by ext v; simp [t,C,Adj.toWalk]; tauto
    have lower (v : {v : V // v ∉ t.support}) :
        G.degree v.val ≤ (G.induce {v | v ∉ t.support}).degree v+1 := by
      let T := {v : V | v ∉ t.support}
      let D := G.induce T
      let e := Function.Embedding.subtype (· ∈ T)
      have sub : G.neighborFinset v.val ⊆ (D.neighborFinset v).map e ∪ (G.neighborFinset v.val ∩ C) := by
        intro w h
        by_cases wc : w ∈ C
        · exact mem_union_right _ (mem_inter.mpr ⟨h,wc⟩)
        · have wt : w ∈ T := fun h => wc (eq ▸ List.mem_toFinset.mpr h)
          exact mem_union_left _ (mem_map.mpr ⟨⟨w,wt⟩,(D.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h),rfl⟩)
      have h := (card_le_card sub).trans (card_union_le ..)
      rw [card_map,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at h
      have o : v.val ∉ C := fun h => v.property (List.mem_toFinset.mp (eq ▸ h))
      have := outside_four_clique sc.ge cl small o
      change G.degree v.val ≤ D.degree v+1
      omega
    obtain ⟨r,high⟩ := second_degree G hw
    have two := two_connected G hw
    obtain ⟨w,_,wc⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ)
      (by rw [sc,card_univ]; omega)
    obtain ⟨s,R⟩ := cycles_of_complete_core t ht hk (loss := 1) (by decide) (rooted (k-1) (by omega))
      r high (two_le_degree (by omega) two) two lower (eq ▸ cl) (by rw [eq,sc])
      ⟨w,fun h => wc (eq ▸ List.mem_toFinset.mpr h)⟩
    exact divisible_of_consecutive (by omega) R
  · apply weak_unique_triangle_edge G (by omega) (rooted k (by omega)) hw size ca bc.symm ab
    intro v va vb
    by_contra miss
    have outside : v ∉ vertexSet (four a b c d) 4 := by
      rintro ⟨i,hi,e⟩
      interval_cases i
      · exact va.ne e.symm
      · exact vb.ne e.symm
      · exact miss e.symm
      · change d=v at e
        exact bd (e ▸ vb.symm)
    obtain ⟨f,h⟩ := grow_on_edge q (i := 1) (by decide) outside vb.symm va.symm
    exact small f h

end DeanReduction

namespace DeanSeparations
open SimpleGraph DeanBlocks DeanProgressions Finset

private theorem block_cycle_run {V : Type} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] {k q : ℕ} (hk : q+3 ≤ k) (hq : 1 ≤ q)
    (rooted : RootedPathTheorem k) (r : V) (hn : 3 ≤ Fintype.card V) (ht : IsTwoConn B)
    (hd : ∀ v ≠ r, k ≤ B.degree v) : Admissible B.cycleLengths q := by
  obtain ⟨s,_,hs⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {r}) (t := univ)
    (by simp; omega)
  have hsr : s ≠ r := by simpa using hs
  have hds := hd s hsr
  have hsize := B.degree_lt_card_verts s
  obtain ⟨t,hadj⟩ := (B.degree_pos_iff_exists_adj s).mp (by omega : 0 < B.degree s)
  have eq : addEdge B s t = B := by
    ext a b
    constructor
    · rintro (h | ⟨_, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
      · exact h
      · exact hadj
      · exact hadj.symm
    · exact Or.inl
  obtain ⟨a,d,step,run⟩ := rooted B s t hadj.ne (by omega)
    (by simpa only [eq] using ht.1) (by simpa only [eq] using ht.2) (by
      intro u v _ _ _ _ huv
      by_cases hu : u=r
      · exact Or.inr (hd v fun h => huv (hu.trans h.symm))
      · exact Or.inl (hd u hu))
  refine ⟨a+2*d+1,d,step,?_⟩
  intro i hi
  obtain ⟨w,hw,hl,_⟩ := run (i+2) (by omega)
  let c := w.cons hadj.symm
  have hlen : c.length = a+2*d+1+d*i := by simp [c,hl]; ring
  refine ⟨_,c,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa [c] using hw,?_⟩,hlen⟩
  rw [hlen]
  rcases step with rfl|rfl <;> omega

theorem bipartite_cycles_from_odd_rooted {q : ℕ} (hq : 4 ≤ q)
    (rooted : RootedPathTheorem (2*q-1)) : BipartiteCycleTheorem q := by
  intro V _ _ B _ _ hn x y hd
  classical
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card (s := {x,y}) (t := univ) (by
    have := Finset.card_le_two (a := x) (b := y)
    rw [card_univ]
    omega)
  simp only [mem_insert, mem_singleton,not_or] at hw
  let U := univ.erase x
  have hwU : w ∈ U := mem_erase.mpr ⟨hw.1,mem_univ _⟩
  let C := compIn B U w
  let S : Set V := C
  let D := B.induce S
  have wc : w ∈ S := self_mem_compIn hwU
  have hconn : D.Connected := connected_induce_compIn hwU
  have lower (v : S) : B.degree v.val ≤ D.degree v+1 := by
    let e := Function.Embedding.subtype (· ∈ S)
    have sub : B.neighborFinset v.val ⊆ insert x ((D.neighborFinset v).map e) := by
      intro u hu
      by_cases h : u=x
      · exact mem_insert.mpr (Or.inl h)
      have adj := (B.mem_neighborFinset _ _).mp hu
      have hc : u ∈ S := by
        by_contra miss
        exact compIn_no_edge_out v.property (mem_erase.mpr ⟨h,mem_univ _⟩) miss adj
      exact mem_insert.mpr (Or.inr (mem_map.mpr ⟨⟨u,hc⟩,(D.mem_neighborFinset _ _).mpr adj,rfl⟩))
    have le1 := card_le_card sub
    have le2 := Finset.card_insert_le x ((D.neighborFinset v).map e)
    rw [card_map,card_neighborFinset_eq_degree] at le2
    rw [card_neighborFinset_eq_degree] at le1
    omega
  let r : S := if h : y ∈ S then ⟨y,h⟩ else ⟨w,wc⟩
  have deg (v : S) (hv : v ≠ r) : 2*q-1 ≤ D.degree v := by
    have vx := (mem_erase.mp (compIn_subset v.property)).1
    have vy : v.val ≠ y := by
      intro he
      have hy : y ∈ S := he ▸ v.property
      exact hv (Subtype.ext (by simpa [r,hy] using he))
    have := hd v.val vx vy
    have := lower v
    omega
  have cardD := D.degree_lt_card_verts ⟨w,wc⟩
  have hW := lower ⟨w,wc⟩
  have hwdeg := hd w hw.1 hw.2
  change B.degree w ≤ _ at hW
  obtain ⟨W,inst,H,dec,rH,⟨e⟩,hs,ht,hdeg⟩ :=
    exists_block_except D (by omega : 2 ≤ 2*q-1) r (by omega) hconn deg
  let _ := inst
  let _ := dec
  obtain ⟨a,d,hstep,run⟩ := block_cycle_run H (by omega : q+3 ≤ 2*q-1) (by omega)
    rooted rH hs ht hdeg
  exact ⟨a,d,hstep,fun i hi => DeanExceptions.cycleLengths_copy
    (show H ↪g B from e.trans (Embedding.induce S)).toCopy (run i hi)⟩

end DeanSeparations

namespace DeanReduction
open SimpleGraph DeanSeparations DeanProgressions DeanWeak

theorem even_weak_bipartite {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (hq : 4 ≤ q)
    (rooted : RootedPathTheorem (2*q-1)) (hw : IsWeak G (2*q))
    (color : G.Coloring Bool) : ∃ m ∈ G.cycleLengths, 2*q ∣ m := by
  have size : 4 ≤ Fintype.card V := by
    rcases hw with ⟨h,_⟩|⟨z,x,y,_,_,h,_⟩
    · exact h.1
    · exact h.1.trans (Fintype.card_le_of_injective (fun w : Without z => w.val) Subtype.val_injective)
  obtain ⟨r,deg⟩ := second_degree G hw
  exact even_bipartite_half color (by omega)
    (bipartite_cycles_from_odd_rooted hq rooted G color size r r (fun w h _ => deg w h))

end DeanReduction

namespace DeanSeparations
open scoped Classical
open SimpleGraph DeanPolygons DeanProgressions DeanBlocks Finset
variable {V : Type} {G : SimpleGraph V}

private def Pair (G : SimpleGraph V) (S : Set V) (u v : V) (lower : ℕ) : Prop :=
  ∃ a b, PathIn G S u v a ∧ PathIn G S u v b ∧ a%2 ≠ b%2 ∧ lower ≤ a ∧ lower ≤ b

private theorem Pair.rev {S u v l} (p : Pair G S u v l) : Pair G S v u l := by
  obtain ⟨a,b,x,y,hs,ha,hb⟩ := p
  exact ⟨a,b,x.rev,y.rev,hs,ha,hb⟩

private theorem Pair.mono {S U u v l m} (p : Pair G S u v l) (hs : S ⊆ U) (h : m ≤ l) :
    Pair G U u v m := by
  obtain ⟨a,b,x,y,hd,ha,hb⟩ := p
  exact ⟨a,b,x.enlarge hs,y.enlarge hs,hd,by omega,by omega⟩

private theorem Pair.prepend {S T u v w l m} (q : PathIn G T u v l)
    (p : Pair G S v w m) (meet : JoinAt T S v) : Pair G (T ∪ S) u w (l+m) := by
  obtain ⟨a,b,x,y,hd,ha,hb⟩ := p
  exact ⟨_,_,join_paths q x meet,join_paths q y meet,by omega,by omega,by omega⟩

private structure Ear (G : SimpleGraph V) (S : Set V) where
  n : ℕ
  f : ℕ → V
  size : 2 ≤ n
  first : f 0 ∈ S
  last : f n ∈ S
  inj : ∀ i ≤ n, ∀ j ≤ n, f i=f j → i=j
  edge : ∀ i<n, G.Adj (f i) (f (i+1))
  fresh : ∀ i, 0 < i → i<n → f i ∉ S

private theorem next_ear [Fintype V] [DecidableEq V] (S : Finset V)
    (ht : IsTwoConn G) (hs : 2 ≤ S.card) {t : V} (ht' : t ∉ S) :
    Nonempty (Ear G (S : Set V)) := by
  classical
  let U := univ \ S
  let K := compIn G U t
  have tK : t ∈ K := self_mem_compIn (mem_sdiff.mpr ⟨mem_univ _,ht'⟩)
  have out (a : V) (ha : a ∈ K) : a ∉ S := (mem_sdiff.mp (compIn_subset ha)).2
  have cross (a v : V) (ha : a ∈ K) (hv : v ∉ K) (e : G.Adj a v) : v ∈ S := by
    by_contra miss
    exact compIn_no_edge_out ha (mem_sdiff.mpr ⟨mem_univ _,miss⟩) hv e
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0<S.card)
  obtain ⟨w⟩ := ht.1 t z
  obtain ⟨a,ha,x,hx,e,_,_⟩ := first_exit K tK (fun h => out _ h hz) w
  have xs := cross a x ha hx e
  obtain ⟨y,hy,hne⟩ := exists_mem_ne hs x
  have tx : t ≠ x := fun he => ht' (he ▸ xs)
  obtain ⟨w',avoid⟩ := (reachable_induce_iff (U := {v | v ≠ x}) tx hne).mp
    ((ht.2 x) ⟨t,tx⟩ ⟨y,hne⟩)
  obtain ⟨b,hb,v,hv,e',hv',_⟩ := first_exit K tK (fun h => out _ h hy) w'
  have vs := cross b v hb hv e'
  have vx : v ≠ x := avoid _ hv'
  let A : (K : Set V) := ⟨a,ha⟩
  let B : (K : Set V) := ⟨b,hb⟩
  obtain ⟨q⟩ := (connected_induce_compIn (G := G) (show t ∈ U from mem_sdiff.mpr ⟨mem_univ _,ht'⟩)) A B
  let p := q.toPath
  let emb : G.induce (K : Set V) ↪g G := Embedding.induce _
  have pi : PathIn G (K : Set V) (emb A) (emb B) p.val.length := by
    refine ⟨p.val.map emb.toHom,p.property.map emb.injective,by simp,?_⟩
    intro z h
    rw [Walk.support_map,List.mem_map] at h
    obtain ⟨d,_,rfl⟩ := h
    exact d.property
  obtain ⟨q',path,len,supp⟩ := DeanShortest.with_attachments pi e.symm e'.symm hx hv (Ne.symm vx)
  have hi := path.getVert_injOn
  refine ⟨⟨q'.length,q'.getVert,by omega,by simpa using xs,by simpa using vs,
    fun i hi' j hj he => hi hi' hj he,fun _ h => q'.adj_getVert_succ h,?_⟩⟩
  intro i hp hn hin
  rcases supp _ (q'.getVert_mem_support i) with h|h|h
  · have := hi (show i ≤ q'.length by omega) (show 0 ≤ q'.length by omega)
      (show q'.getVert i=q'.getVert 0 by simpa using h)
    omega
  · have := hi (show i ≤ q'.length by omega) (show q'.length ≤ q'.length from le_rfl) (show q'.getVert i=q'.getVert q'.length by simpa using h)
    omega
  · exact out _ h hin

private def ParityCore (G : SimpleGraph V) (C S : Set V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u≠v → Pair G S u v (if u ∈ C ∧ v ∈ C then 1 else 2)

private theorem grow_parity {S C : Set V} (E : Ear G S) (core : ParityCore G C S) :
    ParityCore G C (S ∪ E.f '' Set.Icc 0 E.n) := by
  classical
  let T := S ∪ E.f '' Set.Icc 0 E.n
  have slice (i j : ℕ) (hij : i ≤ j) (hj : j ≤ E.n) :
      PathIn G (E.f '' Set.Icc i j) (E.f i) (E.f j) (j-i) := by
    have p := interval_path (G := G) (f := E.f) (i := i) (t := j-i)
      (fun a _ ha b _ hb eq => E.inj a (by omega) b (by omega) eq)
      (fun a _ ha => E.edge a (by omega))
    rwa [Nat.add_sub_of_le hij] at p
  have incl (i j : ℕ) (hj : j ≤ E.n) : E.f '' Set.Icc i j ⊆ T := by
    rintro _ ⟨a,⟨_,ha⟩,rfl⟩
    exact Or.inr ⟨a,⟨by omega,by omega⟩,rfl⟩
  have prefixMeet (i : ℕ) (hi : i<E.n) : JoinAt (E.f '' Set.Icc 0 i) S (E.f 0) := by
    rintro _ ⟨j,⟨_,hj⟩,rfl⟩ hs
    by_cases he : j=0
    · rw [he]
    · exact (E.fresh j (by omega) (by omega) hs).elim
  have suffixMeet (i : ℕ) (hi : 0 < i) : JoinAt (E.f '' Set.Icc i E.n) S (E.f E.n) := by
    rintro _ ⟨j,⟨hj,hj'⟩,rfl⟩ hs
    by_cases he : j=E.n
    · rw [he]
    · exact (E.fresh j (by omega) (by omega) hs).elim
  have old {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hne : a≠b) : Pair G S a b 1 := by
    exact (core _ ha _ hb hne).mono Set.Subset.rfl (by split <;> omega)
  have newOld (i : ℕ) (hi : 0 < i) (hi' : i<E.n) (z : V) (hz : z ∈ S) : Pair G T (E.f i) z 2 := by
    by_cases he : E.f 0=z
    · have ne : E.f E.n ≠ z := fun h => by
        have := E.inj _ le_rfl _ (Nat.zero_le _) (h.trans he.symm)
        have := E.size
        omega
      have h := (old E.last hz ne).prepend (slice i E.n (by omega) le_rfl) (suffixMeet i hi)
      exact h.mono (Set.union_subset (incl _ _ le_rfl) Set.subset_union_left) (by omega)
    · have h := (old E.first hz he).prepend (slice 0 i (by omega) (by omega)).rev (prefixMeet i hi')
      exact h.mono (Set.union_subset (incl _ _ (by omega)) Set.subset_union_left) (by omega)
  have newNew {i j : ℕ} (hi : 0 < i) (hij : i<j) (hj : j<E.n) : Pair G T (E.f i) (E.f j) 2 := by
    have ne : E.f 0 ≠ E.f E.n := fun h => by
      have := E.inj _ (Nat.zero_le _) _ le_rfl h
      omega
    have pref := (old E.first E.last ne).prepend (slice 0 i (by omega) (by omega)).rev
      (prefixMeet i (by omega))
    have meet : JoinAt (E.f '' Set.Icc j E.n) ((E.f '' Set.Icc 0 i) ∪ S) (E.f E.n) := by
      intro z hz hz'
      rcases hz' with hp|hs
      · obtain ⟨a,⟨ha,ha'⟩,rfl⟩ := hz
        obtain ⟨b,⟨_,hb⟩,eq⟩ := hp
        have := E.inj b (by omega) a ha' eq
        omega
      · exact suffixMeet j (by omega) z hz hs
    have h := pref.rev.prepend (slice j E.n (by omega) le_rfl) meet
    exact h.rev.mono (Set.union_subset (incl _ _ le_rfl)
      (Set.union_subset (incl _ _ (by omega)) Set.subset_union_left)) (by omega)
  intro u hu v hv ne
  have idx (a : V) (ha : a ∈ T) (hs : a ∉ S) : ∃ i, 0 < i ∧ i<E.n ∧ E.f i=a := by
    obtain ⟨i,⟨_,hi⟩,he⟩ := ha.resolve_left hs
    have hn : i ≠ E.n := fun eq => hs (he ▸ eq ▸ E.last)
    have h0 : i ≠ 0 := fun eq => hs (he ▸ eq ▸ E.first)
    exact ⟨i,by omega,by omega,he⟩
  by_cases us : u ∈ S <;> by_cases vs : v ∈ S
  · exact (core u us v vs ne).mono Set.subset_union_left le_rfl
  · obtain ⟨j,hj,hj',rfl⟩ := idx v hv vs
    exact (newOld j hj hj' u us).rev.mono Set.Subset.rfl (by split <;> omega)
  · obtain ⟨i,hi,hi',rfl⟩ := idx u hu us
    exact (newOld i hi hi' v vs).mono Set.Subset.rfl (by split <;> omega)
  · obtain ⟨i,hi,hi',rfl⟩ := idx u hu us
    obtain ⟨j,hj,hj',rfl⟩ := idx v hv vs
    have nij : i ≠ j := fun h => ne (congrArg _ h)
    have h : Pair G T (E.f i) (E.f j) 2 := (lt_or_gt_of_ne nij).elim
      (fun h => newNew hi h hj') (fun h => (newNew hj h hi').rev)
    exact h.mono Set.Subset.rfl (by split <;> omega)

theorem coloring_or_odd_cycle [Fintype V] (hc : G.Connected) :
    Nonempty (G.Coloring Bool) ∨ ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ Odd p.length := by
  classical
  obtain ⟨B,sub,tree⟩ := hc.exists_isTree_le
  let c := B.recolorOfEquiv finTwoEquiv tree.coloringTwo
  by_cases valid : ∀ u v, G.Adj u v → c u ≠ c v
  · exact Or.inl ⟨⟨c,fun {u v} h => valid u v h⟩⟩
  push Not at valid
  obtain ⟨u,v,e,eq⟩ := valid
  obtain ⟨w⟩ := tree.connected u v
  let q := w.toPath
  have even := (c.even_length_iff_congr q.val).mpr (by rw [eq])
  have pos : 0 < q.val.length := by
    have h := Walk.not_nil_of_ne (p := q.val) e.ne
    exact Walk.not_nil_iff_lt_length.mp h
  let f := SimpleGraph.Hom.ofLE sub
  let p := q.val.map f
  have hp : p.IsPath := q.property.map (Function.injective_id)
  have hl : p.length=q.val.length := Walk.length_map _ _
  let cy := p.cons e.symm
  have len : cy.length=q.val.length+1 := by simp [cy,hl]
  exact Or.inr ⟨_,cy,Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa [cy] using hp,by obtain ⟨a,ha⟩ := even; omega⟩,
    Nat.odd_iff.mpr (by have := Nat.even_iff.mp even; omega)⟩

private theorem on_odd_cycle {x} (p : G.Walk x x) (hp : p.IsCycle) (ho : Odd p.length)
    {u v} (hu : u ∈ p.support) (hv : v ∈ p.support) (ne : u≠v) :
    Pair G {z | z ∈ p.support} u v 1 := by
  obtain ⟨a,b,ha,hb,hl,sa,sb⟩ := DeanShortest.complementary_arcs p hp hu hv ne
  have pos (w : G.Walk u v) : 1 ≤ w.length := by
    cases w with
    | nil => exact (ne rfl).elim
    | cons => simp
  exact ⟨_,_,⟨a,ha,rfl,fun _ h => sa h⟩,⟨b,hb,rfl,fun _ h => sb h⟩,by
    have := Nat.odd_iff.mp ho
    omega,pos a,pos b⟩

private theorem Pair.lift {H : SimpleGraph V} (le : G ≤ H) {S u v lo}
    (p : Pair G S u v lo) : Pair H S u v lo := by
  have lift {l} (h : PathIn G S u v l) : PathIn H S u v l := by
    obtain ⟨w,hw,hl,hs⟩ := h
    let f := SimpleGraph.Hom.ofLE le
    have h' : PathIn H S (f u) (f v) l := by
      refine ⟨w.map f,hw.map Function.injective_id,by simpa using hl,?_⟩
      intro z hz
      rw [Walk.support_map,List.mem_map] at hz
      obtain ⟨a,ha,rfl⟩ := hz
      exact hs _ ha
    exact h'
  obtain ⟨a,b,ha,hb,ne,h₁,h₂⟩ := p
  exact ⟨a,b,lift ha,lift hb,ne,h₁,h₂⟩

private theorem spanning_parity [Fintype V] [DecidableEq V] (ht : IsTwoConn G)
    (C : Finset V) (sz : 2 ≤ C.card) (base : ParityCore G C C) :
    ParityCore G C Set.univ := by
  classical
  let good := fun S : Finset V => C ⊆ S ∧ ParityCore G C S
  let sets := univ.filter good
  have seed : C ∈ sets := mem_filter.mpr ⟨mem_univ _,Subset.rfl,base⟩
  obtain ⟨S,hS,maximal⟩ := sets.exists_max_image Finset.card ⟨C,seed⟩
  obtain ⟨sub,hs⟩ := (mem_filter.mp hS).2
  suffices eq : S=univ by simpa [eq] using hs
  by_contra bad
  obtain ⟨t,_,ht'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := S) (t := univ) (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,bad⟩))
  obtain ⟨ear⟩ := next_ear S ht (sz.trans (card_le_card sub)) ht'
  let U := S ∪ (Finset.Icc 0 ear.n).image ear.f
  have eq : (U : Set V) = (S : Set V) ∪ ear.f '' Set.Icc 0 ear.n := by ext; simp [U]
  have extend : ParityCore G (C : Set V) (U : Set V) := eq ▸ grow_parity ear hs
  have sub' : S ⊆ U := subset_union_left
  have hU : U ∈ sets := mem_filter.mpr ⟨mem_univ _,sub.trans sub',extend⟩
  have hlt : S.card < U.card := by
    apply card_lt_card (ssubset_iff_of_subset sub' |>.mpr ?_)
    have size := ear.size
    exact ⟨ear.f 1,mem_union_right _ (mem_image.mpr ⟨1,mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩),
      ear.fresh 1 (by omega) (by omega)⟩
  exact (Nat.not_lt_of_ge (maximal U hU)) hlt

private theorem omit_root_edge {G : SimpleGraph V} {x y : V} {n : ℕ}
    (h : PathIn (addEdge G x y) Set.univ x y n) (hn : 2 ≤ n) :
    n ∈ Through G x y Set.univ := by
  obtain ⟨w,hw,hl,_⟩ := h
  have keep : ∀ e ∈ w.edges, e ∈ G.edgeSet := by
    rintro ⟨a,b⟩ he
    have ha := w.edges_subset_edgeSet he
    rcases ha with ha | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ha
    · have := hw.length_eq_one_of_mem_edges he
      omega
    · have := hw.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)
      omega
  exact ⟨w.transfer G keep,by simpa [Walk.isPath_def] using hw.support_nodup,
    by simpa using hl,by simp⟩

theorem root_parity : RootParityTheorem := by
  classical
  intro V _ G x y hxy size hc del
  have conn := DeanWeak.connected_before_root_edge G x y hxy (by omega) del
  rcases coloring_or_odd_cycle conn with color|⟨z,p,cycle,odd⟩
  · exact Or.inl color
  right
  let C := p.support.toFinset
  let H := addEdge G x y
  have sz : 2 ≤ C.card := by
    let v := p.getVert 1
    have edge : G.Adj z v := by
      simpa [v] using p.adj_getVert_succ (i := 0) (by have := cycle.three_le_length; omega)
    have ne := edge.ne
    have sub : ({z,v} : Finset V) ⊆ C := by
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact List.mem_toFinset.mpr p.start_mem_support
      · obtain rfl := mem_singleton.mp ht
        exact List.mem_toFinset.mpr (p.getVert_mem_support _)
    simpa [card_pair ne] using card_le_card sub
  have initial (u v : V) (hu : u ∈ C) (hv : v ∈ C) (h : u≠v) : Pair G (C : Set V) u v 1 := by
    have h' := on_odd_cycle p cycle odd (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hv) h
    exact h'.mono (fun _ h => List.mem_toFinset.mpr h) le_rfl
  by_cases both : x ∈ C ∧ y ∈ C
  · obtain ⟨a,b,⟨w,hw,hl,_⟩,⟨w',hw',hl',_⟩,h,_,_⟩ := initial _ _ both.1 both.2 hxy
    exact ⟨a,⟨w,hw,hl,by simp⟩,b,⟨w',hw',hl',by simp⟩,h⟩
  have core : ParityCore H (C : Set V) C := by
    intro u hu v hv h
    rw [if_pos ⟨hu,hv⟩]
    exact (initial _ _ hu hv h).lift (le_addEdge _ _ _)
  have paths := spanning_parity (G := H) ⟨hc,del⟩ C sz core x (Set.mem_univ _) y (Set.mem_univ _) hxy
  simp only [Finset.mem_coe,if_neg both] at paths
  obtain ⟨a,b,ha,hb,par,lo,lo'⟩ := paths
  exact ⟨a,omit_root_edge ha lo,b,omit_root_edge hb lo',par⟩

end DeanSeparations

namespace DeanReduction
open SimpleGraph DeanBlocks DeanWeak DeanSeparations DeanPolygons DeanProgressions

theorem even_target_from_rooted_and_weak
    (paths : ∀ k, 7 ≤ k → RootedPathTheorem k)
    (weak : ∀ {V : Type} [Fintype V] [DecidableEq V] (q : ℕ), 4 ≤ q →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsWeak G (2*q) →
        ∃ m ∈ G.cycleLengths, (2*q) ∣ m) :
    DeanPorted.EvenGoal :=
  even_target_of_weak (fun q h => paths (2*q) (by omega))
    (fun q h => bipartite_cycles_from_odd_rooted h (paths (2*q-1) (by omega))) root_parity weak

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanProgressions DeanBlocks DeanWeak DeanSeparations

theorem even_weak_from_paths (paths : ∀ j, 5 ≤ j → RootedPathTheorem j)
    {V : Type} [Fintype V] [DecidableEq V] (q : ℕ) (hq : 4 ≤ q)
    (G : SimpleGraph V) [DecidableRel G.Adj] (weak : IsWeak G (2*q)) :
    ∃ m ∈ G.cycleLengths, (2*q) ∣ m := by
  classical
  have two := two_connected G weak
  obtain ⟨r,high⟩ := second_degree G weak
  have four : 4 ≤ Fintype.card V := by
    rcases weak with ⟨h,_⟩|⟨z,x,y,_,_,h,_⟩
    · exact h.1
    · exact h.1.trans (Fintype.card_le_of_injective (fun w : Without z => w.val) Subtype.val_injective)
  obtain ⟨v,vr⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) r
  have size := (high v vr).trans_lt (G.degree_lt_card_verts v)
  rcases coloring_or_odd_cycle two.1 with bip|⟨x,w,hw,wo⟩
  · exact even_weak_bipartite G hq (paths _ (by omega)) weak bip.some
  by_cases tri : 3 ∈ G.cycleLengths
  · by_contra miss
    obtain ⟨n,f,p,hn,nk,maximum⟩ := trigonal_core_of_no_divisible (by omega : 3 ≤ 2*q) tri miss
    have large : 5 ≤ n := by
      by_contra! little
      exact miss (weak_triangle_no_five (by omega) paths weak (by omega) tri (fun g t => by have := maximum _ g t; omega))
    have max' (g : ℕ → V) (t : EarPolygon G 1 (n+1) g) : False := by have := maximum _ g t; omega
    apply miss
    apply weak_trigonal_large_core_by_components (by omega) p large nk max' paths r high two (Or.inl (by omega))
      (fun {_} dis {_ _} hu hw ne {_} hi e C hc ct heavy bound F => close_dense_even_trigonal p hq nk max' dis hu hw ne hi e C hc ct heavy bound F)
    intro M N dis sm sn F H
    exact even_component_sum (by omega) p.boundary (trigonal_core_parity p (by omega)) dis sm sn
      (by omega) (by omega) (by omega) F H
  apply triangle_free_odd_degree_two_cases (by omega : 7 ≤ 2*q) ⟨w.length,⟨x,w,hw,rfl⟩,wo⟩ tri
    (fun j _ hj => paths _ (by omega)) r (two_le_degree (by omega) two r) high two
    (fun _ => divisible_of_consecutive (by omega))
  intro x p hp odd M N dis sm sn F H
  exact even_component_sum (by omega) (boundary_of_cycle hp) (odd_boundary_parity (boundary_of_cycle hp) odd)
    dis sm sn (by omega) (by omega) (by omega) F H

end DeanReduction

open SimpleGraph DeanSeparations DeanProgressions

private theorem edge_bridge {V : Type} (H : SimpleGraph V) {x y : V} (xy : x ≠ y) :
    H ⊔ SimpleGraph.fromEdgeSet {s(x, y)} = addEdge H x y := by
  ext a b
  change (H.Adj a b ∨ (SimpleGraph.edge x y).Adj a b) ↔
    H.Adj a b ∨ (x ≠ y ∧ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)))
  rw [SimpleGraph.edge_adj]
  grind

theorem OMA.solution : OMA.R_Arxiv_2605_02731_dean_conjecture_R1_H3_R1.H3 := by
  intro h
  have paths (k : ℕ) (hk : 5 ≤ k) : RootedPathTheorem k := by
    intro V _ _ H _ x y xy sz con cut high
    rw [← edge_bridge H xy] at con cut
    obtain ⟨a,d,hd,run⟩ := h k hk H x y xy sz con cut high
    refine ⟨a,d,hd,fun i hi => ?_⟩
    obtain ⟨p,hp,len⟩ := run i hi
    exact ⟨p,hp,len,by simp⟩
  apply DeanReduction.even_target_from_rooted_and_weak (fun k hk => paths k (by omega))
  intro V _ _ q hq G _ hw
  exact DeanReduction.even_weak_from_paths paths q hq G hw
