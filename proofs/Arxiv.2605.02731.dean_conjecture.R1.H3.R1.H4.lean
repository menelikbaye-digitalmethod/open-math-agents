import OMAReductions.R_Arxiv_2605_02731_dean_conjecture_R1_H3_R1

-- Ported from proofs/Arxiv.2605.02731.dean_conjecture.variants.six_le.R1.H2.R1.H2.lean of this repository,
-- written by @aliuyar1234 (pull request #43070).
-- That step and this one have the same statement. Changed here: the import line, this note,
-- the name of the statement in the final theorem, and the renamings listed below.
-- DeanPorted.OddGoal restates OMA.R_Arxiv_2605_02731_dean_conjecture_variants_six_le_R1.H2 (1 places), which is not imported here.

def DeanPorted.OddGoal : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ},
    7 ≤ k → Odd k → ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → k ≤ G.minDegree → ∃ m ∈ G.cycleLengths, k ∣ m
/-! The odd case of Dean’s conjecture from the rooted path theorem. -/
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

structure BicliqueCore (G : SimpleGraph V) (x : V) (S T : Finset V) : Prop where
  freshS : x ∉ S
  freshT : x ∉ T
  disjoint : Disjoint S T
  edges : ∀ a ∈ insert x S, ∀ b ∈ T, G.Adj a b

theorem BicliqueCore.odd_paths {x t : V} {S T : Finset V} (c : BicliqueCore G x S T)
    (ht : t ∈ T) {i : ℕ} (hs : i ≤ S.card) (hi : i < T.card) :
    PathIn G (↑(insert x (S ∪ T)) : Set V) x t (2*i+1) := by
  induction i generalizing x S T with
  | zero => exact edgeIn (c.edges x (mem_insert_self ..) t ht) (by simp) (by simp [ht])
  | succ i ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<S.card)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (T.erase t).card by rw [card_erase_of_mem ht]; omega)
    obtain ⟨hbt,hbT⟩ := mem_erase.mp hb
    have small : BicliqueCore G a (S.erase a) (T.erase b) := by
      refine ⟨notMem_erase _ _,fun h => Finset.disjoint_left.mp c.disjoint ha (mem_erase.mp h).2,
        c.disjoint.mono (erase_subset ..) (erase_subset ..),?_⟩
      intro v hv w hw
      exact c.edges v (mem_insert_of_mem ((mem_insert.mp hv).elim (fun h => h ▸ ha)
        (fun h => (mem_erase.mp h).2))) w (mem_erase.mp hw).2
    have p := ih small (mem_erase.mpr ⟨Ne.symm hbt,ht⟩)
      (by rw [card_erase_of_mem ha]; omega) (by rw [card_erase_of_mem hbT]; omega)
    let U := insert b (insert a ((S.erase a) ∪ (T.erase b)))
    have ba := (c.edges a (mem_insert_of_mem ha) b hbT).symm
    have hba := ba.ne
    have bS := Finset.disjoint_right.mp c.disjoint hbT
    have q := prepend (W := (U : Set V)) ba p (by simp [hba,bS]) (by simp [U])
      (fun _ h => mem_insert_of_mem h)
    have xa : x ≠ a := fun h => c.freshS (h ▸ ha)
    have xb : x ≠ b := fun h => c.freshT (h ▸ hbT)
    have r := prepend (W := (↑(insert x (S ∪ T)) : Set V)) (c.edges x (mem_insert_self ..) b hbT) q
      (by simp [U,xa,xb,c.freshS,c.freshT]) (by simp) (by
        intro v hv
        change v ∈ U at hv
        simp only [U,mem_insert,mem_union,mem_erase] at hv
        exact mem_insert_of_mem (mem_union.mpr (hv.elim (fun h => Or.inr (h ▸ hbT))
          (fun h => h.elim (fun he => Or.inl (he ▸ ha)) (fun w => w.imp And.right And.right)))))
    convert r using 1
    all_goals omega

theorem BicliqueCore.even_paths {x s : V} {S T : Finset V} (c : BicliqueCore G x S T)
    (hs : s ∈ S) {i : ℕ} (hi : i < S.card) (ht : i < T.card) :
    PathIn G (↑(insert x (S ∪ T)) : Set V) x s (2*i+2) := by
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0<T.card)
  have flip : BicliqueCore G b (T.erase b) S := by
    refine ⟨notMem_erase _ _,Finset.disjoint_right.mp c.disjoint hb,
      c.disjoint.symm.mono (erase_subset ..) (fun _ h => h),?_⟩
    intro u hu v hv
    rw [insert_erase hb] at hu
    exact (c.edges v (mem_insert_of_mem hv) u hu).symm
  have p := flip.odd_paths hs (i := i) (by rw [card_erase_of_mem hb]; omega) hi
  have xb : x ≠ b := fun e => c.freshT (e ▸ hb)
  exact prepend (c.edges x (mem_insert_self ..) b hb) p
    (by simp [xb,c.freshS,c.freshT]) (by simp) (by
      intro w hw
      simp only [coe_insert,Set.mem_insert_iff,coe_union,Set.mem_union,mem_coe] at hw ⊢
      exact Or.inr (hw.elim (fun e => Or.inr (e ▸ hb))
        (fun h => h.elim (fun h => Or.inr (mem_erase.mp h).2) Or.inl)))

end DeanRootCores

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

theorem divisible_of_odd_step_two {S : Set ℕ} {a k : ℕ} (ho : Odd k)
    (h : Run S a 2 k) : ∃ m ∈ S, k ∣ m := by
  obtain ⟨q, hq⟩ := ho
  obtain ⟨i, hi, hm⟩ := next_multiple (show 0 < k by omega) a
  rcases Nat.even_or_odd i with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact ⟨_, h j (by omega), by rw [show a + 2*j = a+i by omega]; exact hm⟩
  · refine ⟨_, h (j + q + 1) (by omega), ?_⟩
    rw [show a + 2 * (j + q + 1) = (a + i) + k by omega]
    exact dvd_add hm (dvd_refl k)

theorem divisible_of_odd_admissible {S : Set ℕ} {k : ℕ} (ho : Odd k)
    (h : Admissible S k) : ∃ m ∈ S, k ∣ m := by
  obtain ⟨a, d, rfl | rfl, h⟩ := h
  · exact divisible_of_consecutive ho.pos h
  · exact divisible_of_odd_step_two ho h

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

theorem add_admissible {X Y Z : Set ℕ} {s t : ℕ}
    (hx : Admissible X (s+2)) (hy : Admissible Y (t+2))
    (hs : ∀ x ∈ X, ∀ y ∈ Y, x + y ∈ Z) : Admissible Z (s+t+3) := by
  obtain ⟨a, d, rfl | rfl, hx⟩ := hx <;> obtain ⟨b, e, rfl | rfl, hy⟩ := hy
  · exact ⟨_, _, Or.inl rfl, fun i hi =>
      add_same_step hx hy hs i (by omega)⟩
  · have h := add_mixed_steps hy hx (Z := Z) (fun y hY x hX => add_comm x y ▸ hs x hX y hY)
    exact ⟨_, _, Or.inl rfl, fun i hi => h i (by omega)⟩
  · exact ⟨_, _, Or.inl rfl, fun i hi => add_mixed_steps hx hy hs i (by omega)⟩
  · exact ⟨_, _, Or.inr rfl, fun i hi => add_same_step hx hy hs i (by omega)⟩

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

theorem odd_two_cut {V : Type*} {G : SimpleGraph V} {x y : V} {S T : Set V}
    {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) (hne : x ≠ y) (hd : Disjoint S T)
    (hs : Admissible (Through G x y S) (k-1)) (ht : Admissible (Through G x y T) (k-1)) :
    ∃ m ∈ G.cycleLengths, k ∣ m := by
  have eq : k-1 = (k-3)+2 := by omega
  rw [eq] at hs ht
  obtain ⟨a,d,had,hr⟩ := add_admissible hs ht
    (fun _ h1 _ h2 => sum_through hne hd h1 h2)
  obtain ⟨m, hm, hdiv⟩ := divisible_of_odd_admissible ho
    ⟨a,d,had,fun i hi => hr i (by omega)⟩
  rcases hm with he | hm
  · have h2 : k ∣ 2 := he ▸ hdiv
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  · exact ⟨m,hm,hdiv⟩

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

theorem odd_separator {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) (hpaths : RootedPathTheorem k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hdel : ∀ r, (G.induce {v | v ≠ r}).Connected)
    (r : V) (hd : ∀ v ≠ r, k ≤ G.degree v)
    {S T : Set V} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)]
    (hs : 4 ≤ Fintype.card S) (ht : 4 ≤ Fintype.card T)
    (x y : V) (hne : x ≠ y) (hxS : x ∈ S) (hyS : y ∈ S) (hxT : x ∈ T) (hyT : y ∈ T)
    (bs : Boundary G S ⟨x,hxS⟩ ⟨y,hyS⟩) (bt : Boundary G T ⟨x,hxT⟩ ⟨y,hyT⟩)
    (sep : ∀ v ∈ S, v ∈ T → v = x ∨ v = y) : ∃ m ∈ G.cycleLengths, k ∣ m := by
  have sides : Disjoint (S \ {x,y}) (T \ {x,y}) := by
    apply Set.disjoint_left.mpr
    intro v hv hw
    exact hv.2 (sep v hv.1 hw.1)
  exact odd_two_cut hk ho hne sides
    (paths_on_side hpaths G hc hdel r hd hs _ _ (fun e => hne (congrArg Subtype.val e)) bs)
    (paths_on_side hpaths G hc hdel r hd ht _ _ (fun e => hne (congrArg Subtype.val e)) bt)

end DeanSeparations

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

namespace DeanRootCores
open SimpleGraph DeanPolygons DeanBlocks DeanProgressions DeanSeparations Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
private theorem attach {K : Finset V} {x y u : V} {n m a d : ℕ}
    (tail : PathIn G {v | v=u ∨ v ∉ K} u y m) (step : d=1 ∨ d=2)
    (family : ∀ i<n, PathIn G (K : Set V) x u (a+d*i)) :
    Admissible (Through G x y Set.univ) n := by
  refine ⟨a+m,d,step,fun i hi => ?_⟩
  obtain ⟨p,hp,hl,_⟩ := join_paths (family i hi) tail
    (fun w hw h => h.resolve_right (fun hn => hn hw))
  exact ⟨p,hp,hl.trans (by omega),by simp⟩

end DeanRootCores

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

theorem short_arc {o x y : V} (c : G.Walk o o) (hc : c.IsCycle)
    (hx : x ∈ c.support) (hy : y ∈ c.support) (hne : x ≠ y) :
    ∃ p : G.Walk x y, p.IsPath ∧ 2*p.length ≤ c.length ∧ p.support ⊆ c.support := by
  obtain ⟨p,q,hp,hq,hs,sp,sq⟩ := complementary_arcs c hc hx hy hne
  by_cases h : p.length ≤ q.length
  · exact ⟨p,hp,by omega,sp⟩
  · exact ⟨q,hq,by omega,sq⟩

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

theorem unique_neighbor {o z x y : V} (c : G.Walk o o) (hc : c.IsCycle)
    (hmin : ∀ m ∈ G.cycleLengths, c.length ≤ m) (hfive : 5 ≤ c.length)
    (hz : z ∉ c.support) (hx : x ∈ c.support) (hy : y ∈ c.support)
    (h1 : G.Adj z x) (h2 : G.Adj z y) : x = y := by
  by_contra hne
  obtain ⟨p,hp,hlen,hs⟩ := short_arc c hc hx hy hne
  have hle := hmin _ (close_via_outside hp hne (fun h => hz (hs h)) h1 h2)
  omega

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
open SimpleGraph DeanPolygons DeanBlocks DeanProgressions DeanSeparations Finset

private theorem close_adjacent {V : Type*} {G : SimpleGraph V} {x y : V} (e : G.Adj x y)
    (p : G.Walk x y) (hp : p.IsPath) (hl : 2 ≤ p.length) : p.length+1 ∈ G.cycleLengths := by
  let w := p.cons e.symm
  exact ⟨_,w,Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa [w] using hp,by simp [w]; omega⟩,by simp [w]⟩

private theorem shortest_cycle_adj {V : Type*} {G : SimpleGraph V} {x} (p : G.Walk x x)
    (hp : p.IsCycle) (small : ∀ m ∈ G.cycleLengths, p.length ≤ m)
    {i j} (hi : i<j) (hj : j<p.length) (edge : G.Adj (p.getVert i) (p.getVert j)) :
    j-i=1 ∨ j-i=p.length-1 := by
  obtain ⟨⟨w,hw,hl,_⟩,_⟩ := (boundary_of_cycle hp).arcs hi hj
  by_cases h : j-i=1
  · exact Or.inl h
  · have := small _ (close_adjacent edge w hw (by omega))
    omega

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

theorem outside_attachment {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x} (p : G.Walk x x) (hp : p.IsCycle)
    (small : ∀ m ∈ G.cycleLengths, p.length ≤ m) (i) (hi : i<p.length)
    (deg : 3 ≤ G.degree (p.getVert i)) : ∃ v ∉ p.support, G.Adj (p.getVert i) v :=
  outside_of_chordless p (fun h hj e => shortest_cycle_adj p hp small h hj e) i hi deg

private theorem bridge_arc {V : Type} {G : SimpleGraph V} {S : Set V} {u v x y : V} {a : ℕ}
    (p : PathIn G S x y a) (hu : u ∉ S) (hv : v ∉ S) (ne : u≠v)
    (ux : G.Adj u x) (vy : G.Adj v y) : a+2 ∈ Through G u v S := by
  obtain ⟨w,hw,hl,hs⟩ := p
  let q := w.cons ux
  have hq : q.IsPath := hw.cons (fun h => hu (hs _ h))
  let t := q.reverse.cons vy
  have ht : t.IsPath := hq.reverse.cons (by
    simp only [Walk.support_reverse,List.mem_reverse,q,Walk.support_cons,List.mem_cons,not_or]
    exact ⟨Ne.symm ne,fun h => hv (hs _ h)⟩)
  refine ⟨t.reverse,ht.reverse,by simp [t,q,hl],?_⟩
  intro z hz
  simp only [t,q,Walk.support_reverse,List.mem_reverse,Walk.support_cons,List.mem_cons] at hz
  exact hz.elim (fun h => Or.inr (Or.inl h)) (fun h => h.imp_right fun h => Or.inr (hs _ h))

private theorem filled_gap_four {X Z : Set ℕ} {k b : ℕ} (hk : 7 ≤ k)
    (hx : Admissible X (k-2)) (left : ∀ m ∈ X, m+b ∈ Z)
    (right : ∀ m ∈ X, m+(b+4) ∈ Z) : Admissible Z k := by
  obtain ⟨a,d,step,run⟩ := hx
  refine ⟨a+b,d,step,fun i hi => ?_⟩
  by_cases h : i<k-2
  · simpa only [Nat.add_right_comm a b (d*i)] using left _ (run i h)
  rcases step with rfl|rfl
  · have h' := right _ (run (i-4) (by omega))
    convert h' using 1; omega
  · have h' := right _ (run (i-2) (by omega))
    convert h' using 1; omega

theorem exterior_degree_loss {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V} (p : G.Walk x x)
    (hp : p.IsCycle) (small : ∀ m ∈ G.cycleLengths, p.length ≤ m) (hf : 5 ≤ p.length)
    (a : {v : V // v ∉ p.support}) :
    G.degree a.val ≤ (G.induce {v | v ∉ p.support}).degree a + 1 := by
  classical
  let T := {v : V | v ∉ p.support}
  let D := G.induce T
  let N := (G.neighborFinset a.val).filter (fun b => b ∈ p.support)
  have atMost : N.card ≤ 1 := Finset.card_le_one.mpr (by
    intro b hb c hc
    obtain ⟨hb,hbp⟩ := mem_filter.mp hb
    obtain ⟨hc,hcp⟩ := mem_filter.mp hc
    exact unique_neighbor p hp small (by omega) a.property hbp hcp
      ((G.mem_neighborFinset _ _).mp hb) ((G.mem_neighborFinset _ _).mp hc))
  let e := Function.Embedding.subtype (· ∈ T)
  have sub : G.neighborFinset a.val ⊆ (D.neighborFinset a).map e ∪ N := by
    intro b hb
    by_cases h : b ∈ p.support
    · exact mem_union_right _ (mem_filter.mpr ⟨hb,h⟩)
    · exact mem_union_left _ (mem_map.mpr ⟨⟨b,h⟩,(D.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp hb),rfl⟩)
  have h₁ := card_le_card sub
  have h₂ := card_union_le ((D.neighborFinset a).map e) N
  rw [card_map,card_neighborFinset_eq_degree] at h₂
  rw [card_neighborFinset_eq_degree] at h₁
  change G.degree a.val ≤ D.degree a+1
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

theorem admissible_connected_exterior_degree_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V} (p : G.Walk x x)
    (hp : p.IsCycle) (small : ∀ m ∈ G.cycleLengths, p.length ≤ m)
    {s k : ℕ} (hlen : p.length=2*s) (hsize : 3 ≤ s) (hk : 7 ≤ k)
    (rooted : RootedPathTheorem (k-1)) (r : V) (hdeg : ∀ v ≠ r, k ≤ G.degree v)
    (mindeg : ∀ v, 2 ≤ G.degree v) (hG : IsTwoConn G)
    (ht : (G.induce {v | v ∉ p.support}).Connected) : Admissible G.cycleLengths k := by
  classical
  let T := {v : V | v ∉ p.support}
  let D := G.induce T
  obtain ⟨a⟩ := ht.nonempty
  let r' : T := if hr : r ∈ T then ⟨r,hr⟩ else a
  have lower := exterior_degree_loss G p hp small (by omega)
  have high (v : T) (hv : v ≠ r') : k-1 ≤ D.degree v := by
    have ne : v.val ≠ r := by
      intro he
      have hr : r ∈ T := he ▸ v.property
      exact hv (Subtype.ext (by simpa [r',hr] using he))
    have := hdeg _ ne
    have := lower v
    change k-1 ≤ (G.induce {v | v ∉ p.support}).degree v
    omega
  have cardT : 3 ≤ Fintype.card T := by
    have := lower a
    have := mindeg a.val
    obtain ⟨z,e⟩ := (D.degree_pos_iff_exists_adj a).mp (by
      change 0 < (G.induce {v | v ∉ p.support}).degree a
      omega)
    by_cases h : a=r'
    · have := high z (fun he => e.ne (h.trans he.symm))
      have := D.degree_lt_card_verts z
      omega
    · have := high a h
      have := D.degree_lt_card_verts a
      omega
  obtain ⟨W,inst,B,dec,b,f,sz,two,deg,_,boundary⟩ :=
    exists_end_block_except D (by omega : 2 ≤ k-1) r' cardT ht high
  let _ := inst
  let _ := dec
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card (s := {b}) (t := univ) (by simp; omega)
  have hzb : z ≠ b := by simpa using hz
  have bsize := (deg z hzb).trans_lt (B.degree_lt_card_verts z)
  obtain ⟨u,hub,t,hout,edge⟩ := good_attachment (T := T) hG x (fun h => h p.start_mem_support)
    f b z hzb boundary
  have htp : t ∈ p.support := by by_contra h; exact hout h
  let c₀ := p.rotate t htp
  have hc₀ : c₀.IsCycle := hp.rotate htp
  have cl₀ : c₀.length=p.length := Walk.length_rotate .. 
  have oriented : ∃ c : G.Walk t t, c.IsCycle ∧ c.length=p.length ∧
      (∀ v, v ∈ c.support ↔ v ∈ p.support) ∧ c.getVert (s-2) ≠ r := by
    by_cases miss : c₀.getVert (s-2)=r
    · refine ⟨c₀.reverse,hc₀.reverse,by simpa using cl₀,fun v => by
        simp [c₀],?_⟩
      rw [Walk.getVert_reverse]
      intro eq
      have := (boundary_of_cycle hc₀).inj _ (by omega) _ (by omega) (eq.trans miss.symm)
      omega
    · exact ⟨c₀,hc₀,cl₀,fun v => p.mem_support_rotate_iff ..,miss⟩
  obtain ⟨c,hc,cl,hsupp,miss⟩ := oriented
  have hmin : ∀ m ∈ G.cycleLengths, c.length ≤ m := fun m hm => cl ▸ small m hm
  obtain ⟨v,hv,vy⟩ := outside_attachment c hc hmin (s-2) (by omega) (by have := hdeg _ miss; omega)
  let W' : T := ⟨v,fun h => hv ((hsupp _).mpr h)⟩
  have ux : G.Adj (c.getVert 0) (f u).val := by simpa using edge.symm
  have hu : (f u).val ∉ c.support := fun h => (f u).property ((hsupp _).mp h)
  have ne : (f u).val ≠ v := by
    intro he
    have hh := unique_neighbor c hc hmin (by omega) hu (c.getVert_mem_support 0)
      (c.getVert_mem_support (s-2)) ux.symm (by simpa [he] using vy.symm)
    have := (boundary_of_cycle hc).inj 0 (by omega) (s-2) (by omega) hh
    omega
  obtain ⟨b₀,d,hstep,run⟩ := paths_from_end_block rooted ht f b (by omega) two deg
    boundary u hub W' (fun h => ne (congrArg Subtype.val h))
  let X := Through G (f u).val v T
  have inside : Admissible X (k-2) := by
    refine ⟨b₀,d,hstep,fun i hi => ?_⟩
    obtain ⟨w,hw,hl,_⟩ := run i (by omega)
    let e : D ↪g G := Embedding.induce T
    change _ ∈ Through G (e (f u)) (e W') T
    refine ⟨w.map e.toHom,hw.map e.injective,by simpa using hl,?_⟩
    intro z hz
    rw [Walk.support_map,List.mem_map] at hz
    obtain ⟨a,_,rfl⟩ := hz
    exact Or.inr (Or.inr a.property)
  let S := vertexSet c.getVert c.length
  have idx (a : V) (ha : a ∈ S) : a ∈ c.support := by
    obtain ⟨i,_,rfl⟩ := ha
    exact c.getVert_mem_support i
  have dis : Disjoint T S := Set.disjoint_left.mpr (fun a h h' => h ((hsupp a).mp (idx a h')))
  have combine {l m} (hl : l ∈ X) (hm : m ∈ Through G (f u).val v S) (hs : 3 ≤ m) :
      l+m ∈ G.cycleLengths :=
    (sum_through ne dis hl hm).resolve_left (fun h => by change l+m=2 at h; omega)
  obtain ⟨one,two⟩ := (boundary_of_cycle hc).arcs (i := 0) (j := s-2) (by omega) (by omega)
  have short := bridge_arc one (fun h => hu (idx _ h)) (fun h => hv (idx _ h)) ne ux.symm vy.symm
  have long := bridge_arc two (fun h => hu (idx _ h)) (fun h => hv (idx _ h)) ne ux.symm vy.symm
  apply filled_gap_four hk inside (b := s)
  · intro m hm
    exact combine hm (by convert short using 1; omega) (by omega)
  · intro m hm
    exact combine hm (by convert long using 1; omega) (by omega)

end DeanShortest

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

private theorem ends {S : Set V} {a b l} (p : PathIn G S a b l) : a ∈ S ∧ b ∈ S := by
  obtain ⟨w,_,_,hs⟩ := p
  exact ⟨hs _ w.start_mem_support,hs _ w.end_mem_support⟩

def ComponentPaths (G : SimpleGraph V) (M : Set V) (n : ℕ) (f : ℕ → V) (count : ℕ) : Prop :=
  ∃ A : Bool → ℕ, (∀ i, A i<n) ∧ (∀ i, A i ≠ A (!i)) ∧
    ∃ a d, (d=1 ∨ d=2) ∧ ∀ i j, j<count →
      PathIn G (insert (f (A i)) (insert (f (A (!i))) M)) (f (A i)) (f (A (!i))) (a+d*j+2)

theorem component_path_sum {n f} (b : BoundaryOrder G n f) {M N : Set V}
    (hd : Disjoint M N) (hm : Disjoint M (vertexSet f n)) (hn : Disjoint N (vertexSet f n))
    {s t : ℕ} (left : ComponentPaths G M n f (s+2))
    (right : ComponentPaths G N n f (t+2)) : Admissible G.cycleLengths (s+t+3) := by
  obtain ⟨A,ab,ad,a,d,ds,L⟩ := left
  obtain ⟨B,bb,bd,c,e,es,R⟩ := right
  obtain ⟨i,j,S,T,l,m,subS,subT,st,arc,arc'⟩ := disjoint_arcs b A B ab bb ad bd
  let x := f (A i)
  let y := f (A (!i))
  let u := f (B j)
  let v := f (B (!j))
  have near : u ∈ S := (ends arc).2
  have far : v ∈ T := (ends arc').2
  have ne : x ≠ y := fun h => ad i (b.inj _ (ab _) _ (ab _) h)
  let X := {z : ℕ | z ∈ Through G x y M ∧ 2 ≤ z}
  let Y := {z : ℕ | z ∈ Through G x y (N ∪ vertexSet f n) ∧ 2 ≤ z}
  have runX : Admissible X (s+2) := by
    refine ⟨a+2,d,ds,fun t ht => ?_⟩
    refine ⟨?_,by omega⟩
    obtain ⟨w,hw,hl,hs⟩ := L i t ht
    exact ⟨w,hw,hl.trans (by omega),fun z hz => hs z hz⟩
  have runY : Admissible Y (t+2) := by
    refine ⟨l+c+2+m,e,es,fun t ht => ?_⟩
    refine ⟨?_,by omega⟩
    have q := R j t ht
    let U := insert u (insert v N)
    have meet : JoinAt S U u := by
      intro z hS hU
      rcases hU with hz|hz|hN
      · exact hz
      · exact (Set.disjoint_left.mp st hS (hz ▸ far)).elim
      · exact (Set.disjoint_left.mp hn hN (subS hS)).elim
    have meet' : JoinAt (S ∪ U) T v := by
      intro z hz hT
      rcases hz with hS | hU
      · exact (Set.disjoint_left.mp st hS hT).elim
      rcases hU with hu|hv|hN
      · exact (Set.disjoint_left.mp st (hu ▸ near) hT).elim
      · exact hv
      · exact (Set.disjoint_left.mp hn hN (subT hT)).elim
    obtain ⟨w,hw,hl,hs⟩ := join_paths (join_paths arc q meet) arc'.rev meet'
    refine ⟨w,hw,hl.trans (by omega),fun z hz => Or.inr (Or.inr ?_)⟩
    rcases hs z hz with (hS|hU)|hT
    · exact Or.inr (subS hS)
    · rcases hU with h|h|h
      · exact Or.inr (subS (h ▸ near))
      · exact Or.inr (subT (h ▸ far))
      · exact Or.inl h
    · exact Or.inr (subT hT)
  have sep : Disjoint M (N ∪ vertexSet f n) := Set.disjoint_union_right.mpr ⟨hd,hm⟩
  apply add_admissible runX runY
  intro h hX j hY
  have total := sum_through ne sep hX.1 hY.1
  exact total.resolve_left (fun he => by
    change h+j=2 at he
    have := hX.2
    have := hY.2
    omega)

theorem cycles_of_two_components {n f} (b : BoundaryOrder G n f) {M N : Set V}
    (hd : Disjoint M N) (hm : Disjoint M (vertexSet f n)) (hn : Disjoint N (vertexSet f n))
    {k : ℕ} (hk : 7 ≤ k) (left : ComponentPaths G M n f (k-2))
    (right : ComponentPaths G N n f (k-2)) : Admissible G.cycleLengths k := by
  have eq : k-2=(k-4)+2 := by omega
  rw [eq] at left right
  obtain ⟨a,d,step,h⟩ := component_path_sum b hd hm hn left right
  exact ⟨a,d,step,fun i hi => h i (by omega)⟩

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

theorem admissible_shortest_even_degree_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V} (p : G.Walk x x)
    (hp : p.IsCycle) (small : ∀ m ∈ G.cycleLengths, p.length ≤ m)
    {s k : ℕ} (hlen : p.length=2*s) (hsize : 3 ≤ s) (hk : 7 ≤ k)
    (rooted : RootedPathTheorem (k-1)) (r : V) (hdeg : ∀ v ≠ r, k ≤ G.degree v)
    (mindeg : ∀ v, 2 ≤ G.degree v) (hG : IsTwoConn G) : Admissible G.cycleLengths k := by
  classical
  by_cases con : (G.induce {v | v ∉ p.support}).Connected
  · exact admissible_connected_exterior_degree_two G p hp small hlen hsize hk rooted r hdeg mindeg hG con
  let U := univ.filter (fun v => v ∉ p.support)
  have hu (v : V) : v ∈ U ↔ v ∉ p.support := by simp [U]
  have heq : (U : Set V)={v | v ∉ p.support} := by ext v; exact hu v
  have disc : ¬ (G.induce (U : Set V)).Connected := by rwa [heq]
  have pick : ∃ i<p.length, p.getVert i ≠ r := by
    by_cases h : p.getVert 0=r
    · refine ⟨1,by omega,fun eq => ?_⟩
      have := (boundary_of_cycle hp).inj 0 (by omega) 1 (by omega) (h.trans eq.symm)
      omega
    · exact ⟨0,by omega,h⟩
  obtain ⟨i,hi,hr⟩ := pick
  obtain ⟨v,hv,_⟩ := outside_attachment p hp small i hi (by have := hdeg _ hr; omega)
  obtain ⟨a,ha,b,hb,dis⟩ := not_connected_induce_exists_disjoint_compIn ⟨v,(hu _).mpr hv⟩ disc
  have outside (w : V) : Disjoint (compIn G U w : Set V) (vertexSet p.getVert p.length) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨i,_,rfl⟩
    exact (hu _).mp (compIn_subset h) (p.getVert_mem_support i)
  exact cycles_of_two_components (boundary_of_cycle hp) (Finset.disjoint_coe.mpr dis)
    (outside a) (outside b) hk (component_family_of_loss G p hp (loss := 1) (by decide)
      (exterior_degree_loss G p hp small (by omega)) hk rooted r hdeg mindeg hG hu a ha)
    (component_family_of_loss G p hp (loss := 1) (by decide)
      (exterior_degree_loss G p hp small (by omega)) hk rooted r hdeg mindeg hG hu b hb)

theorem admissible_square_free_degree_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (color : G.Coloring Bool) (square : 4 ∉ G.cycleLengths)
    {k : ℕ} (hk : 7 ≤ k) (rooted : RootedPathTheorem (k-1)) (r : V)
    (hdeg : ∀ v ≠ r, k ≤ G.degree v) (mindeg : ∀ v, 2 ≤ G.degree v)
    (hG : IsTwoConn G) : Admissible G.cycleLengths k := by
  classical
  have hcard : 2 ≤ (G.neighborFinset r).card := by
    rw [card_neighborFinset_eq_degree]
    have := mindeg r
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset r).card)
  obtain ⟨b,hb,ne⟩ := exists_mem_ne hcard a
  have ea := (G.mem_neighborFinset _ _).mp ha
  have eb := (G.mem_neighborFinset _ _).mp hb
  let S := {v : V | v ≠ r}
  let A : S := ⟨a,ea.ne.symm⟩
  let B : S := ⟨b,eb.ne.symm⟩
  obtain ⟨w⟩ := hG.2 r A B
  let q := w.toPath
  let e : G.induce S ↪g G := Embedding.induce _
  let t := q.val.map e.toHom
  have out : r ∉ t.support := by
    intro h
    rw [show t=q.val.map e.toHom from rfl,Walk.support_map,List.mem_map] at h
    obtain ⟨v,_,hv⟩ := h
    exact v.property hv
  have hex : ∃ n, n ∈ G.cycleLengths :=
    ⟨_,close_via_outside (p := t) (q.property.map e.injective) (Ne.symm ne) out ea eb⟩
  obtain ⟨v,p,hp,hl⟩ := Nat.find_spec hex
  have even := (color.even_length_iff_congr p).mpr Iff.rfl
  obtain ⟨s,hs⟩ := even
  have not4 : p.length ≠ 4 := fun h => square ⟨v,p,hp,h⟩
  have := hp.three_le_length
  exact admissible_shortest_even_degree_two G p hp (fun m hm => hl ▸ Nat.find_min' hex hm)
    (by omega : p.length=2*s) (by omega) hk rooted r hdeg mindeg hG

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

namespace DeanExceptions
open SimpleGraph

private def side {k : ℕ} (i : Fin (2*k)) : Fin k ⊕ Fin k :=
  let j : Fin k := ⟨i.val / 2, by omega⟩
  if i.val % 2 = 0 then Sum.inl j else Sum.inr j

end DeanExceptions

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

theorem large_sides_of_odd {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) (hp : RootedPathTheorem k) :
    LargeSideTheorem k := by
  intro V _ _ G _ hc hdel r hd S T _ _ hs ht x y hxy hxS hyS hxT hyT bs bt sep
  exact odd_separator hk ho hp G hc hdel r hd hs ht x y hxy hxS hyS hxT hyT bs bt sep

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

theorem odd_target_of_weak
    (paths : ∀ k, 7 ≤ k → Odd k → RootedPathTheorem k)
    (weak : ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}, 7 ≤ k → Odd k →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsWeak G k →
        ∃ m ∈ G.cycleLengths, k ∣ m) :
    DeanPorted.OddGoal := by
  intro V _ _ k hk ho G _ hc hd
  apply divisible_of_block (k := k) (by omega) _ G hc hd
  intro W _ _ B _ r hsize htwo hdeg
  exact (weak_or_cycle hk (large_sides_of_odd (by omega) ho (paths k hk ho)) (paths k hk ho) B r hsize htwo hdeg).elim
    (weak hk ho B) id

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

end DeanSeparations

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

theorem triangle_free_odd_degree_two {k : ℕ} (hk : 7 ≤ k)
    (oddExists : ∃ m ∈ G.cycleLengths, Odd m) (triangleFree : 3 ∉ G.cycleLengths)
    (rooted : ∀ j, 1 ≤ j → j ≤ 2 → RootedPathTheorem (k-j))
    (r : V) (dr : 2 ≤ G.degree r) (high : ∀ v ≠ r, k ≤ G.degree v) (two : IsTwoConn G) :
    Admissible G.cycleLengths k := by
  apply triangle_free_odd_degree_two_cases hk oddExists triangleFree rooted r dr high two
    (fun a R => ⟨a,1,Or.inl rfl,R⟩)
  intro x p hp _ M N dis sm sn F H
  obtain ⟨s,d,step,R⟩ := component_path_sum (boundary_of_cycle hp) dis sm sn F H
  exact ⟨s,d,step,fun i hi => R i (by omega)⟩

end DeanShortest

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

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanProgressions Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem saturated_boundary_covers_pair {n : ℕ} {f : ℕ → V} (p : EarPolygon G 1 n f)
    (maximal : ∀ g, ¬ EarPolygon G 1 (n+1) g) {u : V} (fresh : u ∉ vertexSet f n)
    (full : 2*((range n).filter (fun i => G.Adj u (f i))).card=n) {i : ℕ} (hi : i+1<n) :
    G.Adj u (f i) ∨ G.Adj u (f (i+1)) := by
  classical
  let A := (range n).filter (fun i => G.Adj u (f i))
  let prev (j : ℕ) := if j=0 then n-1 else j-1
  have hn := p.boundary.size
  have form (j : ℕ) (hj : j<n) : (n-1+j)%n=prev j := by
    dsimp [prev]
    split_ifs with e
    · simp [e,Nat.mod_eq_of_lt (show n-1<n by omega)]
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  have inj : Set.InjOn prev (↑A : Set ℕ) := by
    intro a ha b hb eq
    have := mem_range.mp (mem_filter.mp ha).1
    have := mem_range.mp (mem_filter.mp hb).1
    unfold prev at eq
    split_ifs at eq <;> omega
  have sub : A.image prev ⊆ range n \ A := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    obtain ⟨h,e⟩ := mem_filter.mp hv
    have vlt := mem_range.mp h
    refine mem_sdiff.mpr ⟨mem_range.mpr (by dsimp [prev]; split <;> omega),fun h => ?_⟩
    obtain ⟨g,q⟩ := grow_on_edge p vlt fresh e.symm (form v vlt ▸ (mem_filter.mp h).2.symm)
    exact maximal g q
  have eq : A.image prev = range n \ A := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injOn inj,card_sdiff_of_subset (filter_subset ..),card_range]
    change 2*A.card=n at full
    change n-A.card ≤ A.card
    omega
  by_cases a : G.Adj u (f i)
  · exact Or.inl a
  have miss : i ∈ range n \ A := mem_sdiff.mpr ⟨mem_range.mpr (by omega),fun h => a (mem_filter.mp h).2⟩
  obtain ⟨j,hj,e⟩ := mem_image.mp (eq ▸ miss)
  have jt := mem_range.mp (mem_filter.mp hj).1
  have ji : j=i+1 := by dsimp [prev] at e; split_ifs at e <;> omega
  exact Or.inr (ji ▸ (mem_filter.mp hj).2)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem saturated_component_cycles {q : ℕ} (hq : 3 ≤ q) {f : ℕ → V}
    (p : EarPolygon G 1 (2*q) f) {M : Set V} (dis : Disjoint M (vertexSet f (2*q)))
    {u w : V} (hu : u ∈ M) (hw : w ∈ M) (ne : u ≠ w) (ew : G.Adj w (f 0))
    (eu : G.Adj u (f 1) ∨ (G.Adj u (f 0) ∧ G.Adj u (f 2)))
    (outer : Admissible (Through G u w M) q) : ∃ start, Run G.cycleLengths start 1 (2*q+1) := by
  let C := vertexSet f (2*q)
  have add {j l m : ℕ} (hj : j=1 ∨ j=2) (e : G.Adj u (f j)) (range : j ≤ l ∧ l ≤ 2*q-j)
      (ext : m ∈ Through G u w M) : m+(l+2) ∈ G.cycleLengths := by
    have hr : PairRange (2*q) 1 (j-0) l := by
      unfold PairRange
      rw [Nat.sub_zero]
      exact ⟨(min_le_left ..).trans range.1,range.2.trans (le_max_right ..),(Nat.mod_one _).trans (Nat.mod_one _).symm⟩
    have path := (p.pair_paths (Or.inl rfl) (by omega : 0<j) (by omega) hr).rev
    obtain ⟨t,ht,le,supp⟩ := with_attachments path e ew
      (Set.disjoint_left.mp dis hu) (Set.disjoint_left.mp dis hw) ne
    exact (sum_through ne dis ext ⟨t,ht,le,supp⟩).resolve_left (by change m+(l+2) ≠ 2; omega)
  obtain ⟨a,d,step,R⟩ := outer
  rcases eu with e|⟨e₀,e₂⟩
  · have run (i : ℕ) (hi : i<q) (j : ℕ) (hj : j<2*q-1) :=
      add (l := j+1) (Or.inl rfl) e ⟨by omega,by omega⟩ (R i hi)
    refine ⟨a+3,fun i hi => ?_⟩
    rcases step with rfl|rfl
    · let s := min i (q-1)
      have hs : s ≤ q-1 := Nat.min_le_right .. 
      have hsi : s ≤ i := Nat.min_le_left .. 
      convert run s (by omega) (i-s) (by dsimp [s]; omega) using 1; omega
    · let s := min (i/2) (q-1)
      have hs : s ≤ q-1 := Nat.min_le_right ..
      have hsi : s ≤ i/2 := Nat.min_le_left ..
      convert run s (by omega) (i-2*s) (by dsimp [s]; omega) using 1; omega
  · have run (i : ℕ) (hi : i<q) (j : ℕ) (hj : j<2*q-3) :=
      add (l := j+2) (Or.inr rfl) e₂ ⟨by omega,by omega⟩ (R i hi)
    rcases step with rfl|rfl
    · have short : 2 ∈ Through G u w C := by
        let t := e₀.toWalk.append ew.symm.toWalk
        refine ⟨t,?_,by simp [t,Adj.toWalk],?_⟩
        · simp [t,Adj.toWalk,Walk.cons_isPath_iff,ne,e₀.ne,ew.ne.symm]
        · intro v hv
          simp only [t,Adj.toWalk,Walk.cons_append,Walk.nil_append,Walk.support_cons,Walk.support_nil,
            List.mem_cons,List.not_mem_nil,or_false] at hv
          exact hv.elim Or.inl (fun h => h.elim (fun eq => Or.inr (Or.inr ⟨0,by omega,eq.symm⟩)) (fun eq => Or.inr (Or.inl eq)))
      refine ⟨a+2,fun i hi => ?_⟩
      by_cases early : i<2
      · have ext := R i (by omega)
        have pos : 0<a+1*i := by
          obtain ⟨t,_,hl,_⟩ := ext
          rw [← hl]
          exact Nat.pos_of_ne_zero (fun h => ne ((Walk.exists_length_eq_zero_iff).mp ⟨t,h⟩))
        convert (sum_through ne dis ext short).resolve_left (by change a+1*i+2 ≠ 2; omega) using 1; omega
      · let s := min (i-2) (q-1)
        have hs : s ≤ q-1 := Nat.min_le_right ..
        have hsi : s ≤ i-2 := Nat.min_le_left ..
        convert run s (by omega) (i-2-s) (by dsimp [s]; omega) using 1; omega
    · refine ⟨a+4,fun i hi => ?_⟩
      let s := min (i/2) (q-1)
      have hs : s ≤ q-1 := Nat.min_le_right ..
      have hsi : s ≤ i/2 := Nat.min_le_left ..
      convert run s (by omega) (i-2*s) (by dsimp [s]; omega) using 1; omega

private theorem rotate_saturated [Fintype V] {q : ℕ} (hq : 3 ≤ q) {f : ℕ → V}
    (p : EarPolygon G 1 (2*q) f) (maximal : ∀ g, ¬ EarPolygon G 1 (2*q+1) g)
    {M : Set V} (dis : Disjoint M (vertexSet f (2*q))) {u w : V} (hu : u ∈ M)
    {i : ℕ} (hi : i<2*q) (edge : G.Adj w (f i))
    (C : Finset V) (hc : ∀ v, v ∈ C ↔ v ∈ vertexSet f (2*q)) (cardC : C.card=2*q)
    (ct : (G.neighborFinset u ∩ C).card=q) :
    ∃ g, EarPolygon G 1 (2*q) g ∧ Disjoint M (vertexSet g (2*q)) ∧ G.Adj w (g 0) ∧
      (G.Adj u (g 1) ∨ (G.Adj u (g 0) ∧ G.Adj u (g 2))) := by
  classical
  let g := fun j => f ((j+i)%(2*q))
  have P : EarPolygon G 1 (2*q) g := .rotate p i hi (by intros; rfl)
  have subset : (range (2*q)).image g ⊆ C := by
    rintro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact (hc _).mpr ⟨_,Nat.mod_lt _ (by omega),rfl⟩
  have inj : Set.InjOn g (↑(range (2*q)) : Set ℕ) := fun a ha b hb =>
    P.boundary.inj _ (mem_range.mp ha) _ (mem_range.mp hb)
  have cover := eq_of_subset_of_card_le subset (by rw [card_image_of_injOn inj,card_range,cardC])
  have eq : ((range (2*q)).filter (fun j => G.Adj u (g j))).image g = G.neighborFinset u ∩ C := by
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
  have dis' : Disjoint M (vertexSet g (2*q)) := Set.disjoint_left.mpr (fun v vm h => by
    obtain ⟨j,hj,rfl⟩ := h
    exact Set.disjoint_left.mp dis vm ((hc _).mp (subset (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩))))
  have adjacent {i : ℕ} (h : i+1<2*q) := saturated_boundary_covers_pair P maximal (Set.disjoint_left.mp dis' hu) (by rw [full]) h
  have E : G.Adj w (g 0) := by simpa [g,Nat.mod_eq_of_lt hi] using edge
  have which : G.Adj u (g 1) ∨ (G.Adj u (g 0) ∧ G.Adj u (g 2)) := by
    by_cases e : G.Adj u (g 1)
    · exact Or.inl e
    · exact Or.inr ⟨(adjacent (i := 0) (by omega)).resolve_right e,
        (adjacent (i := 1) (by omega)).resolve_left e⟩
  exact ⟨g,P,dis',E,which⟩

theorem close_saturated_pivot [Fintype V] {k n : ℕ} {f : ℕ → V} (p : EarPolygon G 1 n f)
    (hn : 5 ≤ n) (ord : n<k) (odd : Odd k) (maximal : ∀ g, ¬ EarPolygon G 1 (n+1) g)
    {M : Set V} (dis : Disjoint M (vertexSet f n)) {u w : V} (hu : u ∈ M) (hw : w ∈ M)
    (ne : u ≠ w) {i : ℕ} (hi : i<n) (edge : G.Adj w (f i))
    (C : Finset V) (hc : ∀ v, v ∈ C ↔ v ∈ vertexSet f n) (cardC : C.card=n)
    (heavy : k-3 < 2*(G.neighborFinset u ∩ C).card)
    (bound : 2*(G.neighborFinset u ∩ C).card ≤ n)
    (F : Admissible (Through G u w M) (k-(G.neighborFinset u ∩ C).card-1)) :
    ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  obtain ⟨q,qk⟩ := odd
  have en : n=2*q := by omega
  have ct : (G.neighborFinset u ∩ C).card=q := by omega
  rcases en with rfl
  obtain ⟨g,P,dis',E,which⟩ := rotate_saturated (by omega) p maximal dis hu hi edge C hc cardC ct
  have count : k-(G.neighborFinset u ∩ C).card-1=q := by omega
  obtain ⟨s,R⟩ := saturated_component_cycles (by omega) P dis' hu hw ne E which (count ▸ F)
  exact divisible_of_consecutive (by omega : 0<k) (fun i hi => R i (by omega))

theorem six_short_exterior [Fintype V] {f : ℕ → V} (p : EarPolygon G 1 6 f)
    (maximal : ∀ g, ¬ EarPolygon G 1 7 g) (C : Finset V)
    (hc : ∀ v, v ∈ C ↔ v ∈ vertexSet f 6) (cardC : C.card=6) {u w : V}
    (hu : u ∉ C) (hw : w ∉ C) (ne : u ≠ w) (ct : (G.neighborFinset u ∩ C).card=3)
    {i : ℕ} (hi : i<6) (ew : G.Adj w (f i)) {l : ℕ} (hl : l=1 ∨ l=2)
    (route : l ∈ Through G u w (↑C : Set V)ᶜ) : 7 ∈ G.cycleLengths := by
  have dis : Disjoint (↑C : Set V)ᶜ (vertexSet f 6) :=
    Set.disjoint_left.mpr (fun v a b => a ((hc _).mpr b))
  obtain ⟨g,q,sep,E,which⟩ := rotate_saturated (q := 3) (by decide) p maximal dis hu hi ew C hc cardC ct
  have finish {j : ℕ} (jok : j=1 ∨ j=2) (adj : G.Adj u (g j)) : 7 ∈ G.cycleLengths := by
    have range : PairRange 6 1 (j-0) (5-l) := by
      rcases jok with rfl|rfl <;> rcases hl with rfl|rfl <;> unfold PairRange <;> decide
    have arc := (q.pair_paths (Or.inl rfl) (by omega : 0<j) (by omega) range).rev
    obtain ⟨t,ht,len,supp⟩ := with_attachments arc adj E (Set.disjoint_left.mp sep hu)
      (Set.disjoint_left.mp sep hw) ne
    have sum := sum_through ne sep route ⟨t,ht,len,supp⟩
    have eq : l+(5-l+2)=7 := by omega
    rw [eq] at sum
    exact sum.resolve_left (by decide)
  exact which.elim (fun h => finish (Or.inl rfl) h) (fun h => finish (Or.inr rfl) h.2)

end DeanReduction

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

theorem weak_trigonal_large_core {k n : ℕ} (hk : 7 ≤ k) {f : ℕ → V}
    (p : EarPolygon G 1 n f) (hn : 5 ≤ n) (nk : n < k)
    (maximal : ∀ g, ¬ EarPolygon G 1 (n+1) g)
    (rooted : ∀ j, 5 ≤ j → RootedPathTheorem j) (r : V)
    (high : ∀ v ≠ r, k ≤ G.degree v) (two : IsTwoConn G)
    (reduced : 5 ≤ k-n/2 ∨ ∀ w ∉ vertexSet f n, w ≠ r →
      (G.neighborFinset w ∩ (range n).image f).card ≤ k-5)
    (ho : Odd k) : ∃ m ∈ G.cycleLengths, k ∣ m := by
  apply weak_trigonal_large_core_by_components hk p hn nk maximal rooted r high two reduced
    (fun {_} dis {_ _} hu hw ne {_} hi e C hc card heavy bound F => close_saturated_pivot p hn nk ho maximal dis hu hw ne hi e C hc card heavy bound F)
  intro M N dis sm sn F H
  obtain ⟨s,d,step,R⟩ := component_path_sum p.boundary dis sm sn F H
  have := Nat.odd_iff.mp ho
  exact divisible_of_odd_admissible ho ⟨s,d,step,fun i hi => R i (by omega)⟩

private theorem six_finish_routes {f : ℕ → V} (p : EarPolygon G 1 6 f)
    (maximal : ∀ g, ¬ EarPolygon G 1 7 g) (C M : Finset V)
    (hc : ∀ v, v ∈ C ↔ v ∈ vertexSet f 6) (cardC : C.card=6) (dis : Disjoint M C)
    {s t a b : V} (sout : s ∉ C) (sM : s ∉ M) (tM : t ∉ M) (st : s ≠ t)
    (am : a ∈ M) (bm : b ∈ M) (sa : G.Adj s a) (bt : G.Adj b t)
    (sat : (G.neighborFinset s ∩ C).card=3)
    (endpt : t ∈ C ∨ (t ∉ C ∧ ∃ i<6, G.Adj t (f i)))
    (F : Admissible (Through G a b (M : Set V)) 3) : ∃ m ∈ G.cycleLengths, 7 ∣ m := by
  classical
  let T := (↑C : Set V)ᶜ
  have sep : Disjoint T (vertexSet f 6) := Set.disjoint_left.mpr (fun v h e => h ((hc v).mpr e))
  have sc : s ∈ T := sout
  have bound (v : V) (vm : v ∈ M) : v ∈ T := Finset.disjoint_left.mp dis vm
  obtain ⟨start,d,step,R⟩ := F
  have inside (i : ℕ) (hi : i<3) : PathIn G (M : Set V) a b (start+d*i) := by
    obtain ⟨w,hw,len,S⟩ := R i hi
    refine ⟨w,hw,len,fun v hv => ?_⟩
    rcases S v hv with h|h|h
    · exact h ▸ am
    · exact h ▸ bm
    · exact h
  have close {v : V} (vT : v ∈ T) (sv : s ≠ v) {j : ℕ} (hj : j<6) (e : G.Adj v (f j))
      (family : Admissible (Through G s v T) 3) := close_saturated_pivot (k := 7) p
        (by decide) (by decide) (by decide) maximal sep sc vT sv hj e C hc cardC
        (by omega) (by omega) (by simpa only [sat] using family)
  rcases endpt with tc|⟨tc,j,hj,e⟩
  · obtain ⟨j,hj,eq⟩ := (hc _).mp tc
    apply close (bound b bm) (fun h => sM (h ▸ bm)) hj (eq ▸ bt)
    refine ⟨start+1,d,step,fun i hi => ?_⟩
    obtain ⟨w,hw,len,S⟩ := inside i hi
    refine ⟨w.cons sa,hw.cons (fun h => sM (S _ h)),by simp [len]; omega,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (bound _ (S _ h)))
  · apply close tc st hj e
    refine ⟨start+2,d,step,fun i hi => ?_⟩
    obtain ⟨w,hw,len,S⟩ := with_attachments (inside i hi) sa bt.symm sM tM st
    refine ⟨w,hw,len.trans (by omega),fun v hv => ?_⟩
    exact (S v hv).imp_right (fun h => h.imp_right (fun h => bound _ h))

theorem weak_six_saturated {f : ℕ → V} (p : EarPolygon G 1 6 f)
    (maximal : ∀ g, ¬ EarPolygon G 1 7 g) (rooted : ∀ j, 5 ≤ j → RootedPathTheorem j)
    (r : V) (high : ∀ v ≠ r, 7 ≤ G.degree v) (two : IsTwoConn G)
    {s : V} (fresh : s ∉ vertexSet f 6) (sr : s ≠ r)
    (sat : (G.neighborFinset s ∩ (range 6).image f).card=3) :
    ∃ m ∈ G.cycleLengths, 7 ∣ m := by
  classical
  by_contra none
  have no7 : 7 ∉ G.cycleLengths := fun h => none ⟨7,h,dvd_refl _⟩
  let C := (range 6).image f
  let R := univ.filter (fun u => u ∉ C ∧ 3 ≤ (G.neighborFinset u ∩ C).card)
  let K := C ∪ R
  let W := univ \ K
  have hc (v : V) : v ∈ C ↔ v ∈ vertexSet f 6 := by simp [C,vertexSet]
  have inj : Set.InjOn f (↑(range 6) : Set ℕ) := fun i hi j hj => p.boundary.inj _ (mem_range.mp hi) _ (mem_range.mp hj)
  have cardC : C.card=6 := by simp [C,card_image_of_injOn inj]
  have hr (v : V) : v ∈ R ↔ v ∉ C ∧ 3 ≤ (G.neighborFinset v ∩ C).card := by simp [R]
  have bound {v : V} (vc : v ∉ C) : (G.neighborFinset v ∩ C).card ≤ 3 := by
    let A := (range 6).filter (fun i => G.Adj v (f i))
    have sub : G.neighborFinset v ∩ C ⊆ A.image f := by
      intro u hu
      obtain ⟨eu,uc⟩ := mem_inter.mp hu
      obtain ⟨i,hi,rfl⟩ := (hc u).mp uc
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,(G.mem_neighborFinset _ _).mp eu⟩,rfl⟩
    have h := (card_le_card sub).trans card_image_le
    have b := maximal_trigonal_neighbors p maximal (fun h => vc ((hc _).mpr h))
    change 2*A.card ≤ 6 at b
    omega
  have sR : s ∈ R := (hr _).mpr ⟨fun h => fresh ((hc _).mp h),sat.ge⟩
  have count {u : V} (ur : u ∈ R) : (G.neighborFinset u ∩ C).card=3 :=
    (bound ((hr _).mp ur).1).antisymm ((hr _).mp ur).2
  have neighbor {u : V} (ur : u ∈ R) : ∃ i<6, G.Adj u (f i) := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0<(G.neighborFinset u ∩ C).card by rw [count ur]; decide)
    obtain ⟨i,hi,eq⟩ := (hc _).mp (mem_inter.mp ha).2
    exact ⟨i,hi,eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp ha).1⟩
  have noDirect {u v : V} (ur : u ∈ R) (vc : v ∉ C) (uv : G.Adj u v)
      {t : V} (tc : t ∈ C) (e : G.Adj v t) : False := by
    obtain ⟨j,hj,eq⟩ := (hc _).mp tc
    apply no7 (six_short_exterior p maximal C hc cardC ((hr _).mp ur).1 vc uv.ne
      (count ur) hj (eq ▸ e) (l := 1) (Or.inl rfl) _)
    exact ⟨uv.toWalk,by simp [uv.ne],rfl,fun w hw => by simp [Adj.toWalk] at hw; tauto⟩
  have noPair {u v w : V} (ur : u ∈ R) (vr : v ∈ R) (vc : w ∉ C) (ne : u ≠ v)
      (uw : G.Adj u w) (vw : G.Adj v w) : False := by
    obtain ⟨j,hj,ev⟩ := neighbor vr
    apply no7 (six_short_exterior p maximal C hc cardC ((hr _).mp ur).1 ((hr _).mp vr).1 ne
      (count ur) hj ev (l := 2) (Or.inr rfl) _)
    refine ⟨.cons uw vw.symm.toWalk,?_,rfl,?_⟩
    · simp [Adj.toWalk,Walk.cons_isPath_iff,uw.ne,ne,vw.ne.symm]
    · intro x hx
      simp [Adj.toWalk] at hx
      rcases hx with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr (h ▸ vc))
      · exact Or.inr (Or.inl h)
  have wSpec (v : V) : v ∈ W ↔ v ∉ C ∧ v ∉ R := by simp [W,K]
  have onlyR {v t : V} (vW : v ∈ W) (tR : t ∈ R) (vt : G.Adj v t)
      {a : V} (ak : a ∈ K) (va : G.Adj v a) : a=t := by
    rcases mem_union.mp ak with ac|ar
    · exact (noDirect tR ((wSpec _).mp vW).1 vt.symm ac va).elim
    · by_contra ne
      exact noPair ar tR ((wSpec _).mp vW).1 ne va.symm vt.symm
  have loss {v : V} (vW : v ∈ W) : (G.neighborFinset v ∩ K).card ≤ 2 := by
    by_cases has : ∃ t ∈ R, G.Adj v t
    · obtain ⟨t,tR,vt⟩ := has
      have sub : G.neighborFinset v ∩ K ⊆ {t} := by
        intro a ha
        exact mem_singleton.mpr (onlyR vW tR vt (mem_inter.mp ha).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ha).1))
      have := card_le_card sub
      rw [card_singleton] at this
      exact this.trans (by decide)
    · have sub : G.neighborFinset v ∩ K ⊆ G.neighborFinset v ∩ C := by
        intro a ha
        obtain ⟨e,ak⟩ := mem_inter.mp ha
        exact mem_inter.mpr ⟨e,(mem_union.mp ak).resolve_right (fun ar => has ⟨a,ar,(G.mem_neighborFinset _ _).mp e⟩)⟩
      have h := card_le_card sub
      obtain ⟨vc,vr⟩ := (wSpec _).mp vW
      have small : ¬ 3 ≤ (G.neighborFinset v ∩ C).card := fun big => vr ((hr _).mpr ⟨vc,big⟩)
      omega
  have pick : ∃ w ∈ W, w ≠ r ∧ G.Adj s w := by
    by_contra! miss
    have sub : G.neighborFinset s ⊆ insert r (G.neighborFinset s ∩ C) := by
      intro v hv
      have e := (G.mem_neighborFinset _ _).mp hv
      by_cases vc : v ∈ C
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hv,vc⟩)
      by_cases vr : v ∈ R
      · obtain ⟨i,hi,et⟩ := neighbor vr
        exact (noDirect sR vc e ((hc _).mpr ⟨i,hi,rfl⟩) et).elim
      by_cases eq : v=r
      · simp [eq]
      · exact (miss v ((wSpec _).mpr ⟨vc,vr⟩) eq e).elim
    have le := (card_le_card sub).trans (card_insert_le ..)
    rw [card_neighborFinset_eq_degree,count sR] at le
    have := high s sr
    omega
  obtain ⟨w,wW,wr,sw⟩ := pick
  let M := compIn G W w
  have wm : w ∈ M := self_mem_compIn wW
  have sep : Disjoint (M : Set V) (K : Set V) := Set.disjoint_left.mpr
    (fun _ h => (mem_sdiff.mp (show _ ∈ W from compIn_subset h)).2)
  have dis : Disjoint M C := Finset.disjoint_left.mpr
    (fun _ h hc => Set.disjoint_left.mp sep h (mem_union_left _ hc))
  have boundary (x : V) (xm : x ∈ M) (y : V) (ym : y ∉ M) (e : G.Adj x y) : y ∈ K := by
    by_contra miss
    exact compIn_no_edge_out xm (mem_sdiff.mpr ⟨mem_univ _,miss⟩) ym e
  obtain ⟨u,um,pos,F⟩ := component_pivot_at_reduced_degree G K s (mem_union_right _ sR) two
    (k := 7) (L := 2) (by decide) r high M (connected_induce_compIn wW) sep boundary ⟨w,wm,wr⟩
    (fun _ h _ => loss (compIn_subset h)) (fun j _ hj => rooted _ (by omega))
  have fam (v : V) (vm : v ∈ M) (ne : u ≠ v) : Admissible (Through G u v (M : Set V)) 3 := by
    obtain ⟨a,d,step,H⟩ := F v vm ne
    have b := loss (compIn_subset um)
    exact ⟨a,d,step,fun i hi => H i (by omega)⟩
  have finish {h a b t : V} (hR : h ∈ R) (am : a ∈ M) (bm : b ∈ M) (tk : t ∈ K)
      (ne : h ≠ t) (ha : G.Adj h a) (bt : G.Adj b t) (paths : Admissible (Through G a b (M : Set V)) 3) :
      False := by
    apply none (six_finish_routes p maximal C M hc cardC dis ((hr _).mp hR).1
      (fun m => Set.disjoint_left.mp sep m (mem_union_right _ hR))
      (fun m => Set.disjoint_left.mp sep m tk) ne am bm ha bt (count hR) _ paths)
    rcases mem_union.mp tk with tc|tr
    · exact Or.inl tc
    · exact Or.inr ⟨((hr _).mp tr).1,neighbor tr⟩
  by_cases ru : ∃ h ∈ R, G.Adj u h
  · obtain ⟨h,hR,uh⟩ := ru
    have hm : h ∉ M := fun m => Set.disjoint_left.mp sep m (mem_union_right _ hR)
    have sz : 2 ≤ M.card := by
      by_contra! small
      have sub : G.neighborFinset w ⊆ {s} := by
        intro a ea
        have e := (G.mem_neighborFinset _ _).mp ea
        have out : a ∉ M := fun m => e.ne (card_le_one.mp (by omega) _ wm _ m)
        exact mem_singleton.mpr (onlyR wW sR sw.symm (boundary w wm a out e) e)
      have := card_le_card sub
      rw [card_neighborFinset_eq_degree,card_singleton] at this
      have := high w wr
      omega
    have outside : ∃ a ∉ M, a ≠ h := ⟨f 0,fun m => Finset.disjoint_left.mp dis m
      ((hc _).mpr ⟨0,by decide,rfl⟩),fun eq => ((hr _).mp hR).1 ((hc _).mpr ⟨0,by decide,eq⟩)⟩
    obtain ⟨v,vm,a,ao,b,bo,vu,ab,ua,vb⟩ := disjoint_attachment_edges two M um hm uh
      (exists_mem_ne sz u) outside
    have eq := onlyR (compIn_subset um) hR uh (boundary u um a ao ua) ua
    exact finish hR um vm (boundary v vm b bo vb) (eq ▸ ab) uh.symm vb (fam _ vm vu.symm)
  · obtain ⟨a,ha⟩ := card_pos.mp pos
    obtain ⟨ua,ak⟩ := mem_inter.mp ha
    have e := (G.mem_neighborFinset _ _).mp ua
    have ac := (mem_union.mp ak).resolve_right (fun ar => ru ⟨a,ar,e⟩)
    have ne : u ≠ w := fun eq => ru ⟨s,sR,eq ▸ sw.symm⟩
    obtain ⟨start,d,step,H⟩ := fam w wm ne
    apply finish sR wm um ak (fun eq => ((hr _).mp sR).1 (eq ▸ ac)) sw e
    refine ⟨start,d,step,fun i hi => ?_⟩
    obtain ⟨t,ht,len,S⟩ := H i hi
    exact ⟨t.reverse,ht.reverse,by simpa using len,fun z hz => by
      rcases S z (by simpa using hz) with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)⟩

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanWeak DeanBlocks DeanSeparations DeanProgressions Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem tetragonal_neighbor_bound {m : ℕ} {f : ℕ → V} (p : BoundaryOrder G (2*m) f)
    (color : G.Coloring Bool) (v : V) :
    (G.neighborFinset v ∩ (range (2*m)).image f).card ≤ m := by
  let A := (range (2*m)).filter (fun i => G.Adj v (f i))
  have sub : G.neighborFinset v ∩ (range (2*m)).image f ⊆ A.image f := by
    intro w h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_inter.mp h).2
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,(G.mem_neighborFinset _ _).mp (mem_inter.mp h).1⟩,rfl⟩
  have noPair (i : ℕ) (hi : i+1<2*m) (a : G.Adj v (f i)) (b : G.Adj v (f (i+1))) : False := by
    have c := color.valid (p.step i hi)
    have ac := color.valid a
    have bc := color.valid b
    cases h₁ : color v <;> cases h₂ : color (f i) <;> cases h₃ : color (f (i+1)) <;> simp_all
  have half : Set.InjOn (fun i : ℕ => i/2) (A : Set ℕ) := by
    intro i hi j hj eq
    obtain ⟨ir,ei⟩ := mem_filter.mp hi
    obtain ⟨jr,ej⟩ := mem_filter.mp hj
    have h₁ := mem_range.mp ir
    have h₂ := mem_range.mp jr
    change i/2=j/2 at eq
    rcases lt_trichotomy i j with lt|e|lt
    · have e : j=i+1 := by omega
      exact (noPair i (by omega) ei (e ▸ ej)).elim
    · exact e
    · have e : i=j+1 := by omega
      exact (noPair j (by omega) ej (e ▸ ei)).elim
  have h : A.image (fun i => i/2) ⊆ range m := by
    intro a h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have hi' := mem_range.mp (mem_filter.mp hi).1
    exact mem_range.mpr (by omega)
  have ct := card_le_card h
  rw [card_image_of_injOn half,card_range] at ct
  exact (card_le_card sub).trans (card_image_le.trans ct)

theorem tetragonal_pivot_closes {m k L : ℕ} (odd : Odd k) (hm : 3 ≤ m)
    (safe : 5 ≤ k-L) (balance : L+2 ≤ m) (color : G.Coloring Bool) {f : ℕ → V}
    (p : EarPolygon G 2 (2*m) f) (C : Finset V) (M : Set V) (r : V)
    (memC : ∀ v, v ∈ C ↔ v ∈ vertexSet f (2*m))
    (sep : Disjoint M (C : Set V)) (outside : ∀ v ≠ r, ∃ w ∈ M, G.Adj v w)
    {u : V} (um : u ∈ M) (pos : 1 ≤ (G.neighborFinset u ∩ C).card)
    (b : (G.neighborFinset u ∩ C).card ≤ L)
    (F : ∀ w ∈ M, u ≠ w → Admissible (Through G u w M) (k-(G.neighborFinset u ∩ C).card-1)) :
    ∃ z ∈ G.cycleLengths, k ∣ z := by
  classical
  have member {i : ℕ} (hi : i<2*m) : f i ∈ C := (memC _).mpr ⟨i,hi,rfl⟩
  obtain ⟨t,ht⟩ := card_pos.mp pos
  obtain ⟨ut,tc⟩ := mem_inter.mp ht
  obtain ⟨i,hi,e⟩ := (memC _).mp tc
  let g := fun j => f ((j+i)%(2*m))
  have Q : EarPolygon G 2 (2*m) g := .rotate p i hi (by intros; rfl)
  have sub (j : ℕ) : g j ∈ C := member (Nat.mod_lt _ (by omega))
  have eu : G.Adj u (g 0) := by simpa [g,Nat.mod_eq_of_lt hi,e] using (G.mem_neighborFinset _ _).mp ut
  have pick : ∃ j, (j=1 ∨ j=2*m-1) ∧ g j ≠ r := by
    by_cases h : g 1=r
    · exact ⟨2*m-1,Or.inr rfl,fun eq => by
        have := Q.boundary.inj 1 (by omega) (2*m-1) (by omega) (h.trans eq.symm)
        omega⟩
    · exact ⟨1,Or.inl rfl,h⟩
  obtain ⟨j,hj,jr⟩ := pick
  obtain ⟨w,wm,ew⟩ := outside _ jr
  have edge : G.Adj (g 0) (g j) := by
    rcases hj with eq|eq
    · exact eq ▸ Q.boundary.step 0 (by omega)
    · exact eq ▸ Q.boundary.close.symm
  have ne : u ≠ w := by
    intro eq
    have h := color.valid edge
    have h₁ := color.valid eu
    have h₂ := color.valid (eq ▸ ew.symm : G.Adj u (g j))
    cases a : color u <;> cases b : color (g 0) <;> cases c : color (g j) <;> simp_all
  have outer := F w wm ne
  let X := {z | z ∈ Through G u w (C : Set V) ∧ 3 ≤ z}
  have inner : Admissible X ((m-2)+2) := by
    refine ⟨3,2,Or.inr rfl,fun z hz => ?_⟩
    have allowed : PairRange (2*m) 2 (j-0) (2*z+1) := by
      unfold PairRange
      rcases hj with eq|eq <;> rw [eq,Nat.sub_zero] <;> omega
    have path := Q.pair_paths (Or.inr rfl) (by omega : 0<j) (by omega) allowed
    have inc : vertexSet g (2*m) ⊆ (C : Set V) := by
      rintro v ⟨i,_,rfl⟩
      exact sub i
    obtain ⟨t,ht,len,T⟩ := with_attachments (path.enlarge inc) eu ew.symm
      (Set.disjoint_left.mp sep um) (Set.disjoint_left.mp sep wm) ne
    exact ⟨⟨t,ht,len.trans (by omega),T⟩,by omega⟩
  have ext : Admissible (Through G u w M) ((k-L-3)+2) := by
    obtain ⟨s,d,step,R⟩ := outer
    exact ⟨s,d,step,fun i hi => R i (by change (G.neighborFinset u ∩ C).card ≤ L at b; omega)⟩
  obtain ⟨s,d,step,R⟩ := add_admissible ext inner (Z := G.cycleLengths) (fun a ha b hb =>
    (sum_through ne sep ha hb.1).resolve_left (by change a+b ≠ 2; have := hb.2; omega))
  exact divisible_of_odd_admissible odd ⟨s,d,step,fun i hi => R i (by omega)⟩

theorem bipartite_connected_tetragonal_core_except {m k L : ℕ} (odd : Odd k)
    (hm : 3 ≤ m) (mk : m < k) (paths : ∀ j, 5 ≤ j → RootedPathTheorem j)
    (safe : 5 ≤ k-L) (balance : L+2 ≤ m)
    (weak : IsWeak G k) (color : G.Coloring Bool) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f)
    (r : V) (high : ∀ v ≠ r, k ≤ G.degree v)
    (limited : ∀ v ∉ vertexSet f (2*m), v ≠ r → (G.neighborFinset v ∩ (range (2*m)).image f).card ≤ L)
    (connected : (G.induce (vertexSet f (2*m))ᶜ).Connected) :
    ∃ z ∈ G.cycleLengths, k ∣ z := by
  classical
  let C := (range (2*m)).image f
  let M := (vertexSet f (2*m))ᶜ
  have memC (v : V) : v ∈ C ↔ v ∈ vertexSet f (2*m) := by simp [C,vertexSet]
  have member {i : ℕ} (hi : i<2*m) : f i ∈ C := (memC _).mpr ⟨i,hi,rfl⟩
  have outside (v : V) (vr : v ≠ r) : ∃ w ∈ M, G.Adj v w := by
    by_contra! no
    have sub : G.neighborFinset v ⊆ G.neighborFinset v ∩ C := by
      intro w e
      exact mem_inter.mpr ⟨e,by by_contra h; exact no w (fun hv => h ((memC w).mpr hv)) ((G.mem_neighborFinset _ _).mp e)⟩
    have b := (card_le_card sub).trans (tetragonal_neighbor_bound p.boundary color v)
    rw [card_neighborFinset_eq_degree] at b
    have := high v vr
    omega
  have large : ∃ w ∈ M, w ≠ r := by
    by_cases hr : r ∈ M
    · have nr (i : ℕ) (hi : i<2*m) : f i ≠ r := fun e => hr ⟨i,hi,e⟩
      obtain ⟨a,ha,ea⟩ := outside (f 0) (nr 0 (by omega))
      obtain ⟨b,hb,eb⟩ := outside (f 1) (nr 1 (by omega))
      by_cases ar : a=r
      · refine ⟨b,hb,fun br => ?_⟩
        have h := color.valid (p.boundary.step 0 (by omega))
        have h₁ := color.valid (ar ▸ ea : G.Adj (f 0) r)
        have h₂ := color.valid (br ▸ eb : G.Adj (f 1) r)
        cases t : color r <;> cases x : color (f 0) <;> cases y : color (f 1) <;> simp_all
      · exact ⟨a,ha,ar⟩
    · obtain ⟨a⟩ := connected.nonempty
      exact ⟨a.val,a.property,fun e => hr (e ▸ a.property)⟩
  have sep : Disjoint M (C : Set V) := Set.disjoint_left.mpr (fun v vm vc => vm ((memC _).mp vc))
  obtain ⟨u,um,ur,pos,F⟩ := component_pivot_away_from_exception G C (f 0) (member (by omega))
    (two_connected G weak) (k := k) (L := L) (by omega) r high M connected sep
    (fun _ _ w hw _ => (memC _).mpr (by by_contra h; exact hw h)) large (fun v hv vr => limited v hv vr)
    (fun j _ hj => paths _ (by omega))
  exact tetragonal_pivot_closes odd hm safe balance color p C M r memC sep outside um pos
    (limited u um ur) F

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanWeak DeanBlocks DeanSeparations DeanProgressions Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem close_near_ports {m k L h j : ℕ} (odd : Odd k) (safe : 5 ≤ k-L)
    (balance : L+h+1 ≤ m) (near : h=1 ∨ h=2) (index : j=h ∨ j=2*m-h)
    {f : ℕ → V} (p : EarPolygon G 2 (2*m) f) {M : Set V}
    (dis : Disjoint M (vertexSet f (2*m))) {u w : V} (um : u ∈ M) (wm : w ∈ M)
    (ne : u ≠ w) (left : G.Adj u (f 0)) (right : G.Adj w (f j))
    (outer : Admissible (Through G u w M) (k-L-1)) : ∃ z ∈ G.cycleLengths, k ∣ z := by
  let X := {l | l ∈ Through G u w (vertexSet f (2*m)) ∧ 3 ≤ l}
  have inner : Admissible X ((m-h-1)+2) := by
    refine ⟨h+2,2,Or.inr rfl,fun i hi => ?_⟩
    have len : PairRange (2*m) 2 (j-0) (h+2*i) := by
      unfold PairRange
      rcases index with e|e <;> rw [e,Nat.sub_zero] <;> omega
    have q := p.pair_paths (Or.inr rfl) (by omega : 0<j) (by omega) len
    obtain ⟨t,ht,lt,T⟩ := with_attachments q left right (Set.disjoint_left.mp dis um)
      (Set.disjoint_left.mp dis wm) ne
    exact ⟨⟨t,ht,lt.trans (by omega),T⟩,by omega⟩
  have eq : k-L-1=(k-L-3)+2 := by omega
  rw [eq] at outer
  obtain ⟨a,d,step,F⟩ := add_admissible outer inner (Z := G.cycleLengths) (fun a ha b hb =>
    (sum_through ne dis ha hb.1).resolve_left (by change a+b ≠ 2; have := hb.2; omega))
  exact divisible_of_odd_admissible odd ⟨a,d,step,fun i hi => F i (by omega)⟩

theorem bipartite_tetragonal_last_component {m k : ℕ} (hk : 7 ≤ k) (odd : Odd k)
    (hm : 3 ≤ m) (mk : m<k) (paths : ∀ j, 5 ≤ j → RootedPathTheorem j)
    (two : IsTwoConn G) (color : G.Coloring Bool) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f)
    (r : V) (high : ∀ v ≠ r, k ≤ G.degree v) (ro : r ∉ vertexSet f (2*m))
    (M : Set V) [DecidablePred (· ∈ M)] (con : (G.induce M).Connected)
    (dis : Disjoint M (vertexSet f (2*m))) (rm : r ∉ M)
    (cover : ∀ v ∉ vertexSet f (2*m), v ≠ r → v ∈ M)
    (isolated : ∀ v ∈ M, ¬ G.Adj v r)
    (limited : ∀ v ∈ M, (G.neighborFinset v ∩ (range (2*m)).image f).card ≤ min 2 (m-2)) :
    ∃ z ∈ G.cycleLengths, k ∣ z := by
  classical
  let C := (range (2*m)).image f
  have memC (v : V) : v ∈ C ↔ v ∈ vertexSet f (2*m) := by simp [C,vertexSet]
  have sep : Disjoint M (C : Set V) := Set.disjoint_left.mpr
    (fun v vm vc => Set.disjoint_left.mp dis vm ((memC v).mp vc))
  have bd (v : V) (vm : v ∈ M) (w : V) (wo : w ∉ M) (e : G.Adj v w) : w ∈ C := by
    apply (memC w).mpr
    by_contra miss
    exact wo (cover w miss (fun eq => isolated v vm (eq ▸ e)))
  obtain ⟨v⟩ := con.nonempty
  obtain ⟨u,um,pos,F⟩ := component_pivot_at_reduced_degree G C (f 0)
    ((memC _).mpr ⟨0,by omega,rfl⟩) two (k := k) (L := min 2 (m-2)) (by omega) r high M con
    sep bd ⟨v.val,v.property,fun e => rm (e ▸ v.property)⟩ (fun w wm _ => limited w wm)
    (fun j _ hj => paths _ (by omega))
  have loss := limited u um
  change (G.neighborFinset u ∩ C).card ≤ min 2 (m-2) at loss
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨ez,zc⟩ := mem_inter.mp hz
  obtain ⟨i,hi,ei⟩ := (memC z).mp zc
  let g := fun j => f ((j+i)%(2*m))
  have q : EarPolygon G 2 (2*m) g := .rotate p i hi (by intros; rfl)
  have inc : vertexSet g (2*m) ⊆ vertexSet f (2*m) := by
    rintro _ ⟨a,_,rfl⟩
    exact ⟨_,Nat.mod_lt _ (by omega),rfl⟩
  have gc (j : ℕ) : g j ∈ C := (memC _).mpr ⟨_,Nat.mod_lt _ (by omega),rfl⟩
  have eu : G.Adj u (g 0) := by simpa [g,Nat.mod_eq_of_lt hi,ei] using (G.mem_neighborFinset _ _).mp ez
  have exterior (j : ℕ) (good : m+2 ≤ k ∨ color (g j)=color r) : ∃ w ∈ M, G.Adj w (g j) := by
    by_contra! no
    have jr : g j ≠ r := fun e => ro ((memC _).mp (e ▸ gc j))
    have d := high _ jr
    let N := G.neighborFinset (g j)
    have sub : N ⊆ insert r (N ∩ C) := by
      intro w hw
      by_cases e : w=r
      · simp [e]
      apply mem_insert_of_mem
      refine mem_inter.mpr ⟨hw,?_⟩
      by_contra off
      exact no w (cover w (fun h => off ((memC _).mpr h)) e) ((G.mem_neighborFinset _ _).mp hw).symm
    have b := tetragonal_neighbor_bound p.boundary color (g j)
    change (N ∩ C).card ≤ m at b
    change k ≤ N.card at d
    rcases good with small|same
    · have := (card_le_card sub).trans (card_insert_le ..)
      omega
    · have fresh : r ∉ N := fun h => color.valid ((G.mem_neighborFinset _ _).mp h) same
      have s : N ⊆ N ∩ C := fun w hw => (mem_insert.mp (sub hw)).resolve_left (fun e => fresh (e ▸ hw))
      have := card_le_card s
      omega
  have finish (h j : ℕ) (near : h=1 ∨ h=2) (index : j=h ∨ j=2*m-h)
      (bal : min 2 (m-2)+h+1 ≤ m) (w : V) (wm : w ∈ M) (ne : u ≠ w) (ew : G.Adj w (g j)) :
      ∃ z ∈ G.cycleLengths, k ∣ z := by
    apply close_near_ports (L := min 2 (m-2)) odd (by omega) bal near index q (dis.mono_right inc) um wm ne eu ew
    obtain ⟨a,d,step,R⟩ := F w wm ne
    exact ⟨a,d,step,fun n hn => R n (by omega)⟩
  have diff := color.valid (q.boundary.step 0 (by omega))
  have bool_same {a b c : Bool} (ab : a ≠ b) (bc : b ≠ c) : a=c := by
    cases a <;> cases b <;> cases c <;> simp_all
  by_cases good : m+2 ≤ k ∨ color (g 1)=color r
  · obtain ⟨w,wm,ew⟩ := exterior 1 good
    exact finish 1 1 (Or.inl rfl) (Or.inl rfl) (by omega) w wm (fun eq =>
      diff (bool_same (color.valid eu).symm (color.valid (eq ▸ ew : G.Adj u (g 1))))) ew
  have zero : color (g 0)=color r := bool_same diff (fun e => good (Or.inr e))
  have twoColor := bool_same diff (color.valid (q.boundary.step 1 (by omega)))
  have lastEdge : G.Adj (g (2*m-2)) (g (2*m-1)) := by
    simpa only [show 2*m-2+1=2*m-1 by omega] using q.boundary.step (2*m-2) (by omega)
  have lastColor := bool_same (color.valid lastEdge) (color.valid q.boundary.close)
  have pick : ∃ j, (j=2 ∨ j=2*m-2) ∧ ¬ G.Adj u (g j) := by
    by_contra! no
    let N := G.neighborFinset u ∩ C
    have mem (j : ℕ) (e : G.Adj u (g j)) : g j ∈ N := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,gc _⟩
    have sub : {g 0,g 2,g (2*m-2)} ⊆ N := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem 0 eu,mem 2 (no 2 (Or.inl rfl)),mem _ (no _ (Or.inr rfl))⟩
    have inj (a b : ℕ) (ha : a<2*m) (hb : b<2*m) (ne : a ≠ b) : g a ≠ g b :=
      fun eq => ne (q.boundary.inj _ ha _ hb eq)
    have bound := card_le_card sub
    simp [inj 0 2 (by omega) (by omega) (by omega),inj 0 (2*m-2) (by omega) (by omega) (by omega),
      inj 2 (2*m-2) (by omega) (by omega) (by omega)] at bound
    change N.card ≤ min 2 (m-2) at loss
    omega
  obtain ⟨j,hj,notAdj⟩ := pick
  have same : color (g j)=color r := hj.elim (fun e => e ▸ twoColor.symm.trans zero) (fun e => e ▸ lastColor.trans zero)
  obtain ⟨w,wm,ew⟩ := exterior j (Or.inr same)
  exact finish 2 j (Or.inr rfl) hj (by omega) w wm (fun e => notAdj (e ▸ ew)) ew

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanWeak DeanBlocks DeanSeparations DeanProgressions Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem bipartite_tetragonal_core_except {m k L : ℕ} (hk : 7 ≤ k ∨ m+2 ≤ k) (odd : Odd k) (hm : 3 ≤ m) (mk : m < k)
    (paths : ∀ j, 5 ≤ j → RootedPathTheorem j) (safe : 5 ≤ k-L) (balance : L+2 ≤ m)
    (twice : 2*L+3 ≤ k) (weak : IsWeak G k) (color : G.Coloring Bool)
    {f : ℕ → V} (p : EarPolygon G 2 (2*m) f)
    (r : V) (high : ∀ v ≠ r, k ≤ G.degree v) (gap : m+2 ≤ k ∨ L ≤ 2)
    (limited : ∀ v ∉ vertexSet f (2*m), v ≠ r → (G.neighborFinset v ∩ (range (2*m)).image f).card ≤ L) :
    ∃ z ∈ G.cycleLengths, k ∣ z := by
  classical
  let C := (range (2*m)).image f
  let U := univ \ C
  have memC (v : V) : v ∈ C ↔ v ∈ vertexSet f (2*m) := by simp [C,vertexSet]
  have member {i : ℕ} (hi : i<2*m) : f i ∈ C := (memC _).mpr ⟨i,hi,rfl⟩
  have memU (v : V) : v ∈ U ↔ v ∉ C := by simp [U]
  have external (margin : m+2 ≤ k) (v : V) (vr : v ≠ r) : ∃ w ∈ U, w ≠ r ∧ G.Adj v w := by
    by_contra! no
    have sub : G.neighborFinset v ⊆ insert r (G.neighborFinset v ∩ C) := by
      intro w hw
      by_cases wc : w ∈ C
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hw,wc⟩)
      by_cases wr : w=r
      · simp [wr]
      · exact (no w ((memU _).mpr wc) wr ((G.mem_neighborFinset _ _).mp hw)).elim
    have h := (card_le_card sub).trans (card_insert_le ..)
    rw [card_neighborFinset_eq_degree] at h
    have b := tetragonal_neighbor_bound p.boundary color v
    change (G.neighborFinset v ∩ C).card ≤ m at b
    have := high v vr
    omega
  have ex : ∃ w ∈ U, w ≠ r := by
    by_contra! no
    have pick : ∃ i<2*m, f i ≠ r ∧ color (f i)=color r := by
      have same {a b c : Bool} (ab : a ≠ b) (bc : b ≠ c) : a=c := by
        cases a <;> cases b <;> cases c <;> simp_all
      have e01 := color.valid (p.boundary.step 0 (by omega))
      have e12 := color.valid (p.boundary.step 1 (by omega))
      have e23 := color.valid (p.boundary.step 2 (by omega))
      have choose (i j : ℕ) (hi : i<2*m) (hj : j<2*m) (ne : i ≠ j) (h : color (f i)=color r)
          (h' : color (f j)=color r) : ∃ t<2*m, f t ≠ r ∧ color (f t)=color r := by
        by_cases eq : f i=r
        · exact ⟨j,hj,fun e => ne (p.boundary.inj _ hi _ hj (eq.trans e.symm)),h'⟩
        · exact ⟨i,hi,eq,h⟩
      by_cases h : color (f 0)=color r
      · exact choose 0 2 (by omega) (by omega) (by omega) h ((same e01 e12).symm.trans h)
      · have h' := same e01.symm h
        exact choose 1 3 (by omega) (by omega) (by omega) h' ((same e12 e23).symm.trans h')
    obtain ⟨i,_,ir,ci⟩ := pick
    have sub : G.neighborFinset (f i) ⊆ G.neighborFinset (f i) ∩ C := by
      intro v hv
      refine mem_inter.mpr ⟨hv,?_⟩
      by_contra vc
      exact color.valid ((G.mem_neighborFinset _ _).mp hv) ((no v ((memU _).mpr vc)) ▸ ci)
    have b := (card_le_card sub).trans (tetragonal_neighbor_bound p.boundary color _)
    rw [card_neighborFinset_eq_degree] at b
    have := high _ ir
    omega
  obtain ⟨w,wu,wr⟩ := ex
  let M := compIn G U w
  have sep (a : V) : Disjoint (compIn G U a : Set V) (C : Set V) :=
    Set.disjoint_left.mpr (fun _ h => (memU _).mp (compIn_subset h))
  have sp (a : V) : Disjoint (compIn G U a : Set V) (vertexSet f (2*m)) :=
    Set.disjoint_left.mpr (fun v h c => Set.disjoint_left.mp (sep a) h ((memC _).mpr c))
  have boundary (a x : V) (xm : x ∈ compIn G U a) (y : V) (ym : y ∉ compIn G U a) (e : G.Adj x y) :
      y ∈ C := by by_contra miss; exact compIn_no_edge_out xm ((memU _).mpr miss) ym e
  have loss (a x : V) (xm : x ∈ compIn G U a) (xr : x ≠ r) : (G.neighborFinset x ∩ C).card ≤ L :=
    limited x (fun h => Set.disjoint_left.mp (sp a) xm h) xr
  have pivot (a : V) (au : a ∈ U) (ar : a ≠ r) := component_pivot_away_from_exception G C (f 0)
    (member (by omega)) (two_connected G weak) (k := k) (L := L) (by omega) r high
    (compIn G U a : Set V) (connected_induce_compIn au) (sep a) (boundary a)
    ⟨a,self_mem_compIn au,ar⟩ (fun x xm xr => loss a x xm xr) (fun j _ hj => paths _ (by omega))
  by_cases extra : ∃ a ∈ U, a ≠ r ∧ a ∉ M
  · obtain ⟨b,bu,br,bm⟩ := extra
    have dis : Disjoint (M : Set V) (compIn G U b : Set V) := by
      apply Set.disjoint_left.mpr
      intro a am ab
      obtain ⟨_,t,H⟩ := mem_compIn_iff.mp ab
      exact bm (walk_in_U_stays_in_compIn am t.reverse (fun v hv => H v (by simpa using hv)) b t.reverse.end_mem_support)
    have make (a : V) (au : a ∈ U) (ar : a ≠ r) : ComponentPaths G (compIn G U a : Set V) (2*m) f ((k-L-3)+2) := by
      obtain ⟨u,um,ur,pos,F⟩ := pivot a au ar
      obtain ⟨v,hv⟩ := card_pos.mp pos
      obtain ⟨uv,vc⟩ := mem_inter.mp hv
      have am := self_mem_compIn (G := G) au
      have sz : 2 ≤ (compIn G U a).card := by
        by_contra! one
        have sub : G.neighborFinset a ⊆ G.neighborFinset a ∩ C := by
          intro y hy
          have e := (G.mem_neighborFinset _ _).mp hy
          exact mem_inter.mpr ⟨hy,boundary a a am y (fun ym => e.ne (card_le_one.mp (by omega) _ am _ ym)) e⟩
        have h := (card_le_card sub).trans (loss a a am ar)
        rw [card_neighborFinset_eq_degree] at h
        have := high a ar
        omega
      apply component_paths_from_pivot (two_connected G weak) p.boundary _ (sp a)
        (fun x xm y ym e => (memC _).mp (boundary a x xm y ym e)) sz um
        (fun h => Set.disjoint_left.mp (sep a) h vc) ((G.mem_neighborFinset _ _).mp uv)
      intro t tm ne
      obtain ⟨s,d,step,R⟩ := F t tm ne
      have b := loss a u um ur
      exact ⟨s,d,step,fun i hi => R i (by omega)⟩
    obtain ⟨s,d,step,R⟩ := component_path_sum p.boundary dis (sp w) (sp b) (make w wu wr) (make b bu br)
    exact divisible_of_odd_admissible odd ⟨s,d,step,fun i hi => R i (by omega)⟩
  have cover (v : V) (vo : v ∉ vertexSet f (2*m)) (vr : v ≠ r) : v ∈ M := by
    by_contra off
    exact extra ⟨v,(memU _).mpr (fun vc => vo ((memC _).mp vc)),vr,off⟩
  by_cases margin : m+2 ≤ k
  · obtain ⟨u,um,ur,pos,F⟩ := pivot w wu wr
    apply tetragonal_pivot_closes odd hm safe balance color p C (M : Set V) r memC (sep w) _
      um pos (loss w u um ur) F
    intro x xr
    obtain ⟨y,yu,yr,e⟩ := external margin x xr
    exact ⟨y,by by_contra off; exact extra ⟨y,yu,yr,off⟩,e⟩
  have hk7 := hk.resolve_right margin
  have light := gap.resolve_left margin
  by_cases outsideR : r ∈ U ∧ r ∉ M
  · exact bipartite_tetragonal_last_component hk7 odd hm mk paths (two_connected G weak) color p r high
      (fun c => (memU _).mp outsideR.1 ((memC _).mpr c)) M (connected_induce_compIn wu)
      (sp w) outsideR.2 cover (fun v vm e => (memU _).mp outsideR.1 (boundary w v vm r outsideR.2 e))
      (fun v vm => by have := loss w v vm (fun eq => outsideR.2 (eq ▸ vm)); change (G.neighborFinset v ∩ C).card ≤ min 2 (m-2); omega)
  · have eq : (M : Set V)=(vertexSet f (2*m))ᶜ := by
      ext v
      refine ⟨fun vm => Set.disjoint_left.mp (sp w) vm,fun vo => ?_⟩
      by_cases vr : v=r
      · subst v
        by_contra off
        exact outsideR ⟨(memU _).mpr (fun h => vo ((memC _).mp h)),off⟩
      · exact cover v vo vr
    apply bipartite_connected_tetragonal_core_except odd hm mk paths safe balance weak color p r high limited
    rw [← eq]
    exact connected_induce_compIn wu

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanSeparations DeanBlocks DeanProgressions Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

private abbrev Nodes (M : Finset V) := Bool ⊕ {v // v ∈ M}

private def groupAdj (G : SimpleGraph V) (M : Finset V) (side : V → Bool) : Nodes M → Nodes M → Prop
  | .inl _, .inl _ => False
  | .inr x, .inr y => G.Adj x.val y.val
  | .inl c, .inr y | .inr y, .inl c => ∃ t ∉ M, side t=c ∧ G.Adj t y.val

private def groups (G : SimpleGraph V) (M : Finset V) (side : V → Bool) : SimpleGraph (Nodes M) where
  Adj := groupAdj G M side
  symm := ⟨fun i j => by cases i <;> cases j <;> intro e <;> first | exact e | exact e.symm⟩
  loopless := ⟨fun i => by cases i <;> intro e <;> first | exact e | exact e.ne rfl⟩

private def project (M : Finset V) (side : V → Bool) (v : V) : Nodes M :=
  if h : v ∈ M then .inr ⟨v,h⟩ else .inl (side v)

private theorem lift_group_path {M : Finset V} {side : V → Bool}
    (p : (groups G M side).Walk (.inl false) (.inl true)) (hp : p.IsPath) :
    ∃ a ∉ M, ∃ b ∉ M, side a=false ∧ side b=true ∧ (∃ u ∈ M, G.Adj a u) ∧ (∃ v ∈ M, G.Adj b v) ∧
      p.length ∈ Through G a b (M : Set V) := by
  classical
  let H := groups G M side
  have notnil : ¬p.Nil := Walk.not_nil_of_ne (by simp : (Sum.inl false : Nodes M) ≠ .inl true)
  have arm {z : Nodes M} {s : Bool} (e : H.Adj (.inl s) z) :
      ∃ a ∉ M, side a=s ∧ ∃ t : {v // v ∈ M}, z=.inr t ∧ G.Adj a t.val := by
    cases z with
    | inl _ => exact e.elim
    | inr t =>
      obtain ⟨a,am,sa,et⟩ := e
      exact ⟨a,am,sa,t,rfl,et⟩
  obtain ⟨a,am,sa,u,he,au⟩ := arm (p.adj_snd notnil)
  obtain ⟨b,bm,sb,v,he',bv⟩ := arm (p.adj_penultimate notnil).symm
  let rep : Nodes M → V := Sum.elim (fun c => if c then b else a) Subtype.val
  have retract (i : Nodes M) : project M side (rep i)=i := by
    cases i with
    | inl c => cases c <;> simp [rep,project,am,bm,sa,sb]
    | inr t => simp [rep,project,t.property]
  have inject := Function.LeftInverse.injective retract
  let K := G.comap rep
  have root {c : Bool} {z : Nodes M} (mem : s(Sum.inl c,z) ∈ p.edges) : K.Adj (.inl c) z := by
    cases c
    · have eq := (hp.eq_snd_of_mem_edges mem).trans he
      exact eq ▸ au
    · have eq := (hp.eq_penultimate_of_mem_edges mem).trans he'
      exact eq ▸ bv
  have allowed (e : Sym2 (Nodes M)) (h : e ∈ p.edges) : e ∈ K.edgeSet := by
    induction e using Sym2.ind with | _ i j =>
      cases i with
      | inl c => exact root h
      | inr x =>
        cases j with
        | inl c => exact (root (Sym2.eq_swap ▸ h)).symm
        | inr y => exact (p.adj_of_mem_edges h : H.Adj (.inr x) (.inr y))
  let lift : K →g G := ⟨rep,fun h => h⟩
  let t := (p.transfer K allowed).map lift
  have ht : (p.transfer K allowed).IsPath := by
    rw [Walk.isPath_def,Walk.support_transfer]
    exact hp.support_nodup
  refine ⟨a,am,b,bm,sa,sb,⟨u.val,u.property,au⟩,⟨v.val,v.property,bv⟩,t,ht.map inject,(Walk.length_map (f := lift) (p := p.transfer K allowed)).trans (p.length_transfer allowed),?_⟩
  intro z hz
  change z ∈ ((p.transfer K allowed).map lift).support at hz
  rw [Walk.support_map,List.mem_map] at hz
  obtain ⟨w,_,rfl⟩ := hz
  cases w with
  | inl c => cases c <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
  | inr t => exact Or.inr (Or.inr t.property)

private theorem project_step {M : Finset V} {side : V → Bool} {u v : V} (e : G.Adj u v) :
    let H := addEdge (groups G M side) (.inl false) (.inl true)
    project M side u=project M side v ∨ H.Adj (project M side u) (project M side v) := by
  dsimp only
  by_cases hu : u ∈ M <;> by_cases hv : v ∈ M
  · exact Or.inr (Or.inl (by rw [project,dif_pos hu,project,dif_pos hv]; exact e))
  · simp only [project,dif_pos hu,dif_neg hv]
    exact Or.inr (Or.inl ⟨v,hv,rfl,e.symm⟩)
  · simp only [project,dif_neg hu,dif_pos hv]
    exact Or.inr (Or.inl ⟨u,hu,rfl,e⟩)
  · simp only [project,dif_neg hu,dif_neg hv]
    cases c : side u <;> cases d : side v
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨by simp,Or.inl ⟨rfl,rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨by simp,Or.inr ⟨rfl,rfl⟩⟩)
    · exact Or.inl rfl

private theorem follow_group {A B : Type} {H : SimpleGraph A} {D : SimpleGraph B}
    (f : A → B) (step : ∀ {a b}, H.Adj a b → f a=f b ∨ D.Adj (f a) (f b))
    {a b : A} (hr : H.Reachable a b) : D.Reachable (f a) (f b) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Reachable.refl _
  | cons e _ ih =>
    rcases step e with eq|h
    · exact eq ▸ ih
    · exact h.reachable.trans ih

private theorem grouped_two_connected {M : Finset V} (side : V → Bool)
    (two : IsTwoConn G) (conn : (G.induce (M : Set V)).Connected)
    (active : ∀ s, ∃ u ∈ M, ∃ v ∉ M, side v=s ∧ G.Adj v u) :
    IsTwoConn (addEdge (groups G M side) (.inl false) (.inl true)) := by
  classical
  let H := addEdge (groups G M side) (.inl false) (.inl true)
  let F := project M side
  have onto (s : Nodes M) : ∃ v, F v=s := by
    cases s with
    | inl s => obtain ⟨_,_,v,vm,sv,_⟩ := active s; exact ⟨v,by simp [F,project,vm,sv]⟩
    | inr u => exact ⟨u.val,by simp [F,project,u.property]⟩
  constructor
  · apply @Connected.mk _ H _ ⟨.inl false⟩
    intro x y
    obtain ⟨a,ha⟩ := onto x
    obtain ⟨b,hb⟩ := onto y
    exact ha ▸ hb ▸ follow_group F (fun e => project_step e) (two.1 a b)
  · intro r
    let D := H.induce {z | z ≠ r}
    cases r with
    | inl s =>
      let other : {z : Nodes M // z ≠ .inl s} := ⟨.inl (!s),by cases s <;> simp⟩
      let emb : (G.induce (M : Set V)) →g D :=
        ⟨fun v => ⟨.inr v,by simp⟩,fun e => Or.inl e⟩
      obtain ⟨a,am,b,bm,bs,e⟩ := active (!s)
      let A : {v // v ∈ M} := ⟨a,am⟩
      have link : D.Adj other (emb A) := Or.inl ⟨b,bm,bs,e⟩
      have reach (v : {z : Nodes M // z ≠ .inl s}) : D.Reachable other v := by
        obtain ⟨i,hi⟩ := v
        cases i with
        | inl b =>
          have eq : b=(!s) := by cases b <;> cases s <;> simp_all
          exact (show other=⟨.inl b,hi⟩ from Subtype.ext (congrArg Sum.inl eq.symm)) ▸ Reachable.refl other
        | inr x => exact link.reachable.trans ((conn A x).map emb)
      exact @Connected.mk _ D (fun a b => (reach a).symm.trans (reach b)) ⟨other⟩
    | inr r =>
      let f (v : {x : V // x ≠ r.val}) : {z : Nodes M // z ≠ .inr r} :=
        ⟨F v.val,by
          dsimp [F,project]
          split_ifs with vm
          · intro eq
            exact v.property (congrArg Subtype.val (Sum.inr.inj eq))
          · simp⟩
      have sur (w : {z : Nodes M // z ≠ .inr r}) : ∃ v, f v=w := by
        obtain ⟨a,eq⟩ := onto w.val
        have ar : a ≠ r.val := by
          rintro rfl
          exact w.property (eq.symm.trans (by simp [F,project,r.property]))
        exact ⟨⟨a,ar⟩,Subtype.ext eq⟩
      have step {u v : {x : V // x ≠ r.val}} (e : (G.induce {x | x ≠ r.val}).Adj u v) :
          f u=f v ∨ D.Adj (f u) (f v) := (project_step (M := M) (side := side) e).imp Subtype.ext id
      apply @Connected.mk _ D _ ⟨⟨.inl false,by simp⟩⟩
      intro x y
      obtain ⟨a,ha⟩ := sur x
      obtain ⟨b,hb⟩ := sur y
      exact ha ▸ hb ▸ follow_group f step ((two.2 r.val) a b)

theorem rooted_boundary_groups [Fintype V] [DecidableRel G.Adj] (M : Finset V) (side : V → Bool)
    (two : IsTwoConn G) (conn : (G.induce (M : Set V)).Connected) (size : 2 ≤ M.card)
    (active : ∀ s, ∃ u ∈ M, ∃ v ∉ M, side v=s ∧ G.Adj v u)
    (unique : ∀ u ∈ M, ∀ a ∉ M, ∀ b ∉ M, G.Adj u a → G.Adj u b → side a=side b → a=b)
    {k : ℕ} (rooted : RootedPathTheorem k) (r : V) (high : ∀ v ≠ r, k ≤ G.degree v) :
    ∃ a d, (d=1 ∨ d=2) ∧ ∀ i<k-1, ∃ x ∉ M, ∃ y ∉ M,
      side x=false ∧ side y=true ∧ (∃ u ∈ M, G.Adj x u) ∧ (∃ v ∈ M, G.Adj y v) ∧
      a+d*i ∈ Through G x y (M : Set V) := by
  classical
  let H := groups G M side
  have ht := grouped_two_connected side two conn active
  have lower (u : {v // v ∈ M}) : G.degree u.val ≤ H.degree (.inr u) := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    apply card_le_card_of_injOn (project M side)
    · intro w hw
      apply (H.mem_neighborFinset _ _).mpr
      have e := (G.mem_neighborFinset _ _).mp hw
      by_cases wm : w ∈ M
      · rw [project,dif_pos wm]; exact e
      · simp only [project,dif_neg wm]
        exact ⟨w,wm,rfl,e.symm⟩
    · intro a ha b hb eq
      by_cases am : a ∈ M <;> by_cases bm : b ∈ M
      · simp only [project,dif_pos am,dif_pos bm,Sum.inr.injEq] at eq
        exact congrArg Subtype.val eq
      · simp [project,am,bm] at eq
      · simp [project,am,bm] at eq
      · simp only [project,dif_neg am,dif_neg bm,Sum.inl.injEq] at eq
        exact unique _ u.property _ am _ bm ((G.mem_neighborFinset _ _).mp ha)
          ((G.mem_neighborFinset _ _).mp hb) eq
  have sz : 4 ≤ Fintype.card (Nodes M) := by simp [Nodes]; omega
  obtain ⟨start,d,step,F⟩ := rooted H (.inl false) (.inl true) (by simp) sz ht.1 ht.2 (by
    intro u v uf ut vf vt uv
    cases u with
    | inl c => cases c <;> contradiction
    | inr a =>
      cases v with
      | inl c => cases c <;> contradiction
      | inr b =>
        by_cases ar : a.val=r
        · exact Or.inr ((high _ (fun br => uv (congrArg Sum.inr (Subtype.ext (ar.trans br.symm))))).trans (lower b))
        · exact Or.inl ((high _ ar).trans (lower a)))
  refine ⟨start,d,step,fun i hi => ?_⟩
  obtain ⟨w,hp,len,_⟩ := F i hi
  simpa only [← len] using lift_group_path w hp

theorem odd_cycles_from_boundary_groups [Fintype V] [DecidableRel G.Adj]
    (M : Finset V) (side : V → Bool) (two : IsTwoConn G) (conn : (G.induce (M : Set V)).Connected)
    (size : 2 ≤ M.card) (active : ∀ s, ∃ u ∈ M, ∃ v ∉ M, side v=s ∧ G.Adj v u)
    (unique : ∀ u ∈ M, ∀ a ∉ M, ∀ b ∉ M, G.Adj u a → G.Adj u b → side a=side b → a=b)
    {k : ℕ} (hk : 5 ≤ k) (ho : Odd k) (rooted : RootedPathTheorem k) (r : V) (high : ∀ v ≠ r, k ≤ G.degree v)
    {C : Set V} (dis : Disjoint (M : Set V) C) (c : ℕ)
    (core : ∀ x ∉ M, ∀ y ∉ M, side x=false → side y=true →
      (∃ u ∈ M, G.Adj x u) → (∃ v ∈ M, G.Adj y v) →
      c ∈ Through G x y C ∧ c+2 ∈ Through G x y C) : ∃ z ∈ G.cycleLengths, k ∣ z := by
  obtain ⟨a,d,step,R⟩ := rooted_boundary_groups M side two conn size active unique rooted r high
  let Z := insert 2 G.cycleLengths
  have both (i : ℕ) (hi : i<k-1) : a+d*i+c ∈ Z ∧ a+d*i+(c+2) ∈ Z := by
    obtain ⟨x,xm,y,ym,sx,sy,ex,ey,P⟩ := R i hi
    have ne : x ≠ y := by rintro rfl; simp_all
    obtain ⟨s,t⟩ := core x xm y ym sx sy ex ey
    exact ⟨sum_through ne dis P s,sum_through ne dis P t⟩
  obtain ⟨z,hz,hkz⟩ := divisible_of_odd_admissible (S := Z) ho (by
    refine ⟨a+c,d,step,fun i hi => ?_⟩
    by_cases small : i<k-1
    · convert (both i small).1 using 1; omega
    · rcases step with rfl|rfl
      · convert (both (i-2) (by omega)).2 using 1; omega
      · convert (both (i-1) (by omega)).2 using 1; omega)
  refine ⟨z,hz.resolve_left (fun h => ?_),hkz⟩
  have := Nat.le_of_dvd (by decide : 0 < 2) (show k ∣ 2 from h ▸ hkz)
  omega

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanRootCores DeanSeparations DeanBlocks DeanWeak DeanProgressions Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem grouped_in_core {M K : Finset V} (two : IsTwoConn G)
    (conn : (G.induce (M : Set V)).Connected) (size : 2 ≤ M.card) (dis : Disjoint M K)
    (boundary : ∀ v ∈ M, ∀ w ∉ M, G.Adj v w → w ∈ K)
    (loss : ∀ v ∈ M, (G.neighborFinset v ∩ K).card ≤ 1)
    {B : Finset V} (active : ∀ s : Bool, ∃ u ∈ M, ∃ t ∈ K, decide (t ∈ B)=s ∧ G.Adj t u)
    {k : ℕ} (hk : 5 ≤ k) (ho : Odd k) (rooted : RootedPathTheorem k) (r : V) (high : ∀ v ≠ r, k ≤ G.degree v)
    {c : ℕ} (core : ∀ x ∈ K, ∀ y ∈ K, x ∉ B → y ∈ B →
      (∃ u ∈ M, G.Adj x u) → (∃ v ∈ M, G.Adj y v) →
      ∀ i<2, PathIn G (K : Set V) x y (c+2*i)) :
    ∃ z ∈ G.cycleLengths, k ∣ z := by
  classical
  refine odd_cycles_from_boundary_groups M (fun v => decide (v ∈ B)) two conn size ?_ ?_ hk ho
    rooted r high (Finset.disjoint_coe.mpr dis) c ?_
  · intro s
    obtain ⟨u,um,t,tk,h,e⟩ := active s
    exact ⟨u,um,t,fun tm => Finset.disjoint_left.mp dis tm tk,h,e⟩
  · intro u hu a ao b bo ua ub _
    exact card_le_one.mp (loss u hu) _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ua,boundary u hu a ao ua⟩)
      _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ub,boundary u hu b bo ub⟩)
  · intro x xm y ym sx sy ex ey
    obtain ⟨u,um,xu⟩ := ex
    obtain ⟨v,vm,yv⟩ := ey
    have P := core x (boundary u um x xm xu.symm) y (boundary v vm y ym yv.symm)
      (by simpa using sx) (by simpa using sy) ⟨u,um,xu⟩ ⟨v,vm,yv⟩
    have run (i : ℕ) (hi : i<2) : c+2*i ∈ Through G x y (K : Set V) := by
      obtain ⟨t,ht,len,S⟩ := P i hi
      exact ⟨t,ht,len,fun z hz => Or.inr (Or.inr (S z hz))⟩
    exact ⟨by simpa using run 0 (by decide),by simpa using run 1 (by decide)⟩

private theorem cut_at_pair {M K : Finset V} (two : IsTwoConn G)
    (dis : Disjoint M K) (large : 2 ≤ M.card) (big : 4 ≤ K.card) {x y : V}
    (xK : x ∈ K) (yK : y ∈ K) (ne : x ≠ y)
    (boundary : ∀ v ∈ M, ∀ a ∉ M, G.Adj v a → a=x ∨ a=y)
    {k : ℕ} (hk : 5 ≤ k) (ho : Odd k) (rooted : RootedPathTheorem k) (r : V)
    (high : ∀ v ≠ r, k ≤ G.degree v) : ∃ z ∈ G.cycleLengths, k ∣ z := by
  classical
  let S := insert x (insert y M)
  let T := univ \ M
  have xo : x ∉ M := fun h => Finset.disjoint_left.mp dis h xK
  have yo : y ∉ M := fun h => Finset.disjoint_left.mp dis h yK
  have hs : 4 ≤ S.card := by simp [S,card_insert_of_notMem,ne,xo,yo]; omega
  have ht := big.trans (card_le_card (show K ⊆ T from fun _ h => mem_sdiff.mpr
    ⟨mem_univ _,fun m => Finset.disjoint_left.mp dis m h⟩))
  have xm : x ∈ S := by simp [S]
  have ym : y ∈ S := by simp [S]
  have xt : x ∈ T := by simp [T,xo]
  have yt : y ∈ T := by simp [T,yo]
  apply odd_separator (by omega) ho rooted G two.1 two.2 r high (S := (S : Set V)) (T := (T : Set V))
    (by simpa using hs) (by simpa using ht) x y ne xm ym xt yt
  · intro a b e out
    have h := a.property
    change a.val ∈ insert x (insert y M) at h
    rcases mem_insert.mp h with h|h
    · exact Or.inl (Subtype.ext h)
    rcases mem_insert.mp h with h|h
    · exact Or.inr (Subtype.ext h)
    obtain h|h := boundary _ h b (fun m => out (mem_insert_of_mem (mem_insert_of_mem m))) e
    · exact (out (h ▸ xm)).elim
    · exact (out (h ▸ ym)).elim
  · intro a b e out
    have bm : b ∈ M := by by_contra h; exact out (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    exact (boundary b bm _ (mem_sdiff.mp a.property).2 e.symm).imp Subtype.ext Subtype.ext
  · intro a h t
    rcases mem_insert.mp h with h|h
    · exact Or.inl h
    rcases mem_insert.mp h with h|h
    · exact Or.inr h
    · exact ((mem_sdiff.mp t).2 h).elim

theorem odd_clean_biclique {X Y M : Finset V} (sides : Disjoint X Y) (sx : X.card=2) (sy : 2 ≤ Y.card)
    (join : ∀ a ∈ X, ∀ b ∈ Y, G.Adj a b) (two : IsTwoConn G)
    (conn : (G.induce (M : Set V)).Connected) (large : 2 ≤ M.card) (dis : Disjoint M (X ∪ Y))
    (bound : ∀ v ∈ M, ∀ w ∉ M, G.Adj v w → w ∈ X ∪ Y)
    (loss : ∀ v ∈ M, (G.neighborFinset v ∩ (X ∪ Y)).card ≤ 1)
    {k : ℕ} (hk : 5 ≤ k) (ho : Odd k) (rooted : RootedPathTheorem k) (r : V)
    (high : ∀ v ≠ r, k ≤ G.degree v) :
    ∃ z ∈ G.cycleLengths, k ∣ z := by
  classical
  let K := X ∪ Y
  have big : 4 ≤ K.card := by rw [card_union_of_disjoint sides,sx]; omega
  let attach (S : Finset V) := ∃ u ∈ M, ∃ t ∈ S, G.Adj t u
  have pairCut (S : Finset V) (sz : S.card=2) (sub : S ⊆ K)
      (only : ∀ v ∈ M, ∀ w ∉ M, G.Adj v w → w ∈ S) : ∃ z ∈ G.cycleLengths, k ∣ z := by
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp sz
    exact cut_at_pair two dis large big (sub (eq ▸ mem_insert_self ..))
      (sub (eq ▸ mem_insert_of_mem (mem_singleton_self y))) ne
      (fun v vm w wm e => by simpa only [eq,mem_insert,mem_singleton] using only v vm w wm e) hk ho rooted r high
  by_cases aY : attach Y
  · by_cases aX : attach X
    · refine grouped_in_core (B := Y) two conn large dis bound loss ?_ hk ho rooted r high (c := 1) ?_
      · intro s
        cases s
        · obtain ⟨u,um,t,tx,e⟩ := aX
          exact ⟨u,um,t,mem_union_left _ tx,by simp [Finset.disjoint_left.mp sides tx],e⟩
        · obtain ⟨u,um,t,ty,e⟩ := aY
          exact ⟨u,um,t,mem_union_right _ ty,by simp [ty],e⟩
      · intro x xk y _ xy yy _ _ i hi
        have xx := (mem_union.mp xk).resolve_right xy
        let P : BicliqueCore G x (X.erase x) Y := ⟨notMem_erase _ _,xy,sides.mono (erase_subset ..) (fun _ h => h),
          fun a ha b hb => join a (by simpa [insert_erase xx] using ha) b hb⟩
        have path := P.odd_paths yy (i := i) (by rw [card_erase_of_mem xx,sx]; omega) (by omega)
        have eq : insert x (X.erase x ∪ Y)=K := by rw [← insert_union,insert_erase xx]
        simpa only [eq,Nat.add_comm 1] using path
    · have only (v : V) (vm : v ∈ M) (w : V) (wm : w ∉ M) (e : G.Adj v w) : w ∈ Y :=
        (mem_union.mp (bound v vm w wm e)).resolve_left (fun wx => aX ⟨v,vm,w,wx,e.symm⟩)
      by_cases sz : Y.card=2
      · exact pairCut Y sz (subset_union_right) only
      obtain ⟨u,um,t,ty,tu⟩ := aY
      have tm : t ∉ M := fun m => Finset.disjoint_left.mp dis m (mem_union_right _ ty)
      obtain ⟨a,ha⟩ := exists_mem_ne large u
      obtain ⟨b,hb,bt⟩ := exists_mem_ne (by omega : 2 ≤ Y.card) t
      obtain ⟨v,vm,x,xm,y,ym,vu,xy,ux,vy⟩ := disjoint_attachment_edges two M um tm tu.symm
        ⟨a,ha⟩ ⟨b,fun m => Finset.disjoint_left.mp dis m (mem_union_right _ hb),bt⟩
      have xx := only u um x xm ux
      have yy := only v vm y ym vy
      refine grouped_in_core (B := {y}) two conn large dis bound loss ?_ hk ho rooted r high (c := 2) ?_
      · intro s
        cases s
        · exact ⟨u,um,x,mem_union_right _ xx,by simp [xy],ux.symm⟩
        · exact ⟨v,vm,y,mem_union_right _ yy,by simp,vy.symm⟩
      · intro a ak b bk ay by' ea eb i hi
        obtain ⟨w,wm,wa⟩ := ea
        have aa := only w wm a (fun h => Finset.disjoint_left.mp dis h ak) wa.symm
        obtain rfl := mem_singleton.mp by'
        have ba : b ≠ a := fun h => ay (mem_singleton.mpr h.symm)
        have ax : a ∉ X := Finset.disjoint_right.mp sides aa
        let P : BicliqueCore G a (Y.erase a) X := ⟨notMem_erase _ _,ax,
          sides.symm.mono (erase_subset ..) (fun _ h => h),fun s hs t ht =>
            (join t ht s (by simpa [insert_erase aa] using hs)).symm⟩
        have path := P.even_paths (mem_erase.mpr ⟨ba,yy⟩) (i := i)
          (by rw [card_erase_of_mem aa]; omega) (by omega)
        have eq : insert a (Y.erase a ∪ X)=K := by rw [← insert_union,insert_erase aa]; exact union_comm ..
        simpa only [eq,Nat.add_comm 2] using path
  · exact pairCut X sx subset_union_left (fun v vm w wm e =>
      (mem_union.mp (bound v vm w wm e)).resolve_right (fun wy => aY ⟨v,vm,w,wy,e.symm⟩))

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanWeak DeanBlocks DeanSeparations Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def Biclique (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  Disjoint X Y ∧ ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y

omit [Fintype V] [DecidableRel G.Adj] in
private theorem square_seed (sq : 4 ∈ G.cycleLengths) :
    ∃ X Y : Finset V, X.card=2 ∧ Y.card=2 ∧ Biclique G X Y := by
  obtain ⟨f,p⟩ := ear_of_cycle (d := 2) sq
  have ne (i j : ℕ) (hi : i<4) (hj : j<4) (h : i ≠ j) : f i ≠ f j := fun e => h (p.boundary.inj _ hi _ hj e)
  have h₀ := p.boundary.step 0 (by decide)
  have h₁ := p.boundary.step 1 (by decide)
  have h₂ := p.boundary.step 2 (by decide)
  have h₃ : G.Adj (f 3) (f 0) := p.boundary.close
  refine ⟨{f 0,f 2},{f 1,f 3},card_pair (ne _ _ (by decide) (by decide) (by decide)),
    card_pair (ne _ _ (by decide) (by decide) (by decide)),?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro v hv hw
    simp only [mem_insert,mem_singleton] at hv hw
    rcases hv with h|h <;> rcases hw with g|g <;> exact (ne _ _ (by decide) (by decide) (by decide)) (h.symm.trans g)
  · intro u hu v hv
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first | assumption | exact h₁.symm | exact h₃.symm

omit [Fintype V] [DecidableRel G.Adj] in
private theorem six_square_of_extra {X Y : Finset V} (B : Biclique G X Y)
    (sx : X.card=2) (sy : 3 ≤ Y.card) {z : V} (zo : z ∉ X ∪ Y)
    {u v : V} (uy : u ∈ Y) (vy : v ∈ Y) (uv : u ≠ v) (zu : G.Adj z u) (zv : G.Adj z v) :
    ∃ f, EarPolygon G 2 6 f := by
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp sx
  have ax : a ∈ X := eq ▸ mem_insert_self ..
  have bx : b ∈ X := eq ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨w,wy,wu⟩ := exists_mem_notMem_of_card_lt_card (s := {u,v}) (t := Y)
    (by rw [card_pair uv]; omega)
  simp only [mem_insert,mem_singleton,not_or] at wu
  let f : ℕ → V | 0 => a | 1 => v | 2 => z | 3 => u | 4 => b | _ => w
  have inj (i : ℕ) (hi : i<6) (j : ℕ) (hj : j<6) : f i=f j → i=j := by
    have zX (x : V) (hx : x ∈ X) : z ≠ x := fun e => zo (e ▸ mem_union_left _ hx)
    have zY (y : V) (hy : y ∈ Y) : z ≠ y := fun e => zo (e ▸ mem_union_right _ hy)
    have sep (x : V) (hx : x ∈ X) (y : V) (hy : y ∈ Y) : x ≠ y := fun e => Finset.disjoint_left.mp B.1 hx (e ▸ hy)
    have za := zX _ ax; have zb := zX _ bx; have zw := zY _ wy
    have au := sep _ ax _ uy; have av := sep _ ax _ vy; have aw := sep _ ax _ wy
    have bu := sep _ bx _ uy; have bv := sep _ bx _ vy; have bw := sep _ bx _ wy
    have haz := zu.ne; have hvz := zv.ne
    obtain ⟨wu,wv⟩ := wu
    interval_cases i <;> interval_cases j <;> simp_all [f,ne_comm]
  have av := B.2 _ ax _ vy
  have ub := (B.2 _ bx _ uy).symm
  have bw := B.2 _ bx _ wy
  have wa := (B.2 _ ax _ wy).symm
  have ua := (B.2 _ ax _ uy).symm
  have step (i : ℕ) (hi : i+1<6) : G.Adj (f i) (f (i+1)) := by
    have bound : i ≤ 4 := by omega
    interval_cases i <;> first | exact av | exact zv.symm | exact zu | exact ub | exact bw
  have base : BoundaryOrder G 2 f := ⟨by decide,fun i hi j hj => inj i (by omega) j (by omega),fun i hi => step i (by omega),av.symm⟩
  have square : BoundaryOrder G 4 f := ⟨by decide,fun i hi j hj => inj i (by omega) j (by omega),fun i hi => step i (by omega),ua⟩
  have hex : BoundaryOrder G 6 f := ⟨by decide,inj,step,wa⟩
  exact ⟨f,.grow (.grow (.edge base) square (fun _ _ => rfl)) hex (fun _ _ => rfl)⟩

theorem odd_weak_square_no_six {k : ℕ} (hk : 7 ≤ k) (ho : Odd k) (rooted : RootedPathTheorem k)
    (weak : IsWeak G k) (color : G.Coloring Bool) (square : 4 ∈ G.cycleLengths)
    (small : ∀ f, ¬ EarPolygon G 2 6 f) : ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  let P (n : ℕ) := ∃ X Y : Finset V, X.card=2 ∧ Y.card=n ∧ Biclique G X Y
  have seed : P 2 := square_seed square
  have base : 2 ≤ Fintype.card V := by
    obtain ⟨X,_,eq,_,_⟩ := seed
    exact eq ▸ card_le_univ X
  let n := Nat.findGreatest P (Fintype.card V)
  have sy' : 2 ≤ n := Nat.le_findGreatest base seed
  obtain ⟨X,Y,sx,sy,B⟩ := (Nat.findGreatest_spec base seed : P n)
  let K := X ∪ Y
  have maximum {S T : Finset V} (sz : S.card=2) (C : Biclique G S T) : T.card ≤ n :=
    Nat.le_findGreatest (card_le_univ T) (show P T.card from ⟨S,T,sz,rfl,C⟩)
  have noTri {x y z : V} (ex : G.Adj z x) (ey : G.Adj z y) : ¬ G.Adj x y := by
    intro xy
    have h := color.valid xy
    have hx := color.valid ex
    have hy := color.valid ey
    cases a : color x <;> cases b : color y <;> cases c : color z <;> simp_all
  have loss (z : V) (zo : z ∉ K) : (G.neighborFinset z ∩ K).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    by_contra uv
    obtain ⟨eu,uk⟩ := mem_inter.mp hu
    obtain ⟨ev,vk⟩ := mem_inter.mp hv
    have zu := (G.mem_neighborFinset _ _).mp eu
    have zv := (G.mem_neighborFinset _ _).mp ev
    rcases mem_union.mp uk with ux|uy <;> rcases mem_union.mp vk with vx|vy
    · have eq : ({u,v} : Finset V)=X := eq_of_subset_of_card_le
        (by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro ux vx) (by rw [card_pair uv,sx])
      have zx : z ∉ X := fun h => zo (mem_union_left _ h)
      have zy : z ∉ Y := fun h => zo (mem_union_right _ h)
      have C : Biclique G X (insert z Y) := by
        refine ⟨Finset.disjoint_left.mpr (fun a ha hb => (mem_insert.mp hb).elim
          (fun e => zx (e ▸ ha)) (Finset.disjoint_left.mp B.1 ha)),?_⟩
        intro a ha b hb
        rcases mem_insert.mp hb with rfl|by'
        · have hh := eq ▸ ha
          rw [mem_insert,mem_singleton] at hh
          exact hh.elim (fun e => e ▸ zu.symm) (fun e => e ▸ zv.symm)
        · exact B.2 _ ha _ by'
      have := maximum sx C
      rw [card_insert_of_notMem zy,sy] at this
      omega
    · exact noTri zu zv (B.2 _ ux _ vy)
    · exact noTri zv zu (B.2 _ vx _ uy)
    · by_cases big : 3 ≤ Y.card
      · obtain ⟨g,h⟩ := six_square_of_extra B sx big zo uy vy uv zu zv
        exact small g h
      have zx : z ∉ X := fun h => zo (mem_union_left _ h)
      have C : Biclique G {u,v} (insert z X) := by
        refine ⟨Finset.disjoint_left.mpr (fun a ha hb => ?_),?_⟩
        · have ay : a ∈ Y := (mem_insert.mp ha).elim (fun e => e ▸ uy) (fun e => (mem_singleton.mp e) ▸ vy)
          exact (mem_insert.mp hb).elim (fun e => zo (mem_union_right _ (e ▸ ay))) (fun h => Finset.disjoint_left.mp B.1 h ay)
        · intro a ha b hb
          simp only [mem_insert,mem_singleton] at ha
          rcases mem_insert.mp hb with rfl|bx
          · exact ha.elim (fun e => e ▸ zu.symm) (fun e => e ▸ zv.symm)
          · exact (B.2 _ bx _ (ha.elim (fun e => e ▸ uy) (fun e => e ▸ vy))).symm
      have h := maximum (card_pair uv) C
      rw [card_insert_of_notMem zx,sx] at h
      omega
  obtain ⟨r,high⟩ := second_degree G weak
  obtain ⟨x,xx⟩ := card_pos.mp (by omega : 0<X.card)
  obtain ⟨y,yy,yr⟩ := exists_mem_ne (by omega : 2 ≤ Y.card) r
  have pick : ∃ w ∉ K, w ≠ r := by
    by_contra! all
    have sub : G.neighborFinset y ⊆ insert r X := by
      intro w hw
      by_cases wk : w ∈ K
      · rcases mem_union.mp wk with wx|wy
        · exact mem_insert_of_mem wx
        · exact (noTri (B.2 _ xx _ yy) (B.2 _ xx _ wy) ((G.mem_neighborFinset _ _).mp hw)).elim
      · simp [all w wk]
    have := (card_le_card sub).trans (card_insert_le ..)
    rw [card_neighborFinset_eq_degree,sx] at this
    have := high y yr
    omega
  obtain ⟨w,wo,wr⟩ := pick
  let U := univ \ K
  have wu : w ∈ U := mem_sdiff.mpr ⟨mem_univ _,wo⟩
  let M := compIn G U w
  have wm : w ∈ M := self_mem_compIn wu
  have dis : Disjoint M K := Finset.disjoint_left.mpr (fun _ h => (mem_sdiff.mp (compIn_subset h)).2)
  have bd (v : V) (vm : v ∈ M) (a : V) (am : a ∉ M) (va : G.Adj v a) : a ∈ K := by
    by_contra miss
    exact compIn_no_edge_out vm (mem_sdiff.mpr ⟨mem_univ _,miss⟩) am va
  have lg : 2 ≤ M.card := by
    by_contra! one
    have sub : G.neighborFinset w ⊆ G.neighborFinset w ∩ K := by
      intro v hv
      have e := (G.mem_neighborFinset _ _).mp hv
      have vm : v ∉ M := fun h => e.ne (card_le_one.mp (by omega) _ wm _ h)
      exact mem_inter.mpr ⟨hv,bd w wm v vm e⟩
    have := (card_le_card sub).trans (loss w wo)
    rw [card_neighborFinset_eq_degree] at this
    have := high w wr
    omega
  exact odd_clean_biclique B.1 sx (by omega) B.2 (two_connected G weak) (connected_induce_compIn wu) lg
    dis bd (fun _ h => loss _ (Finset.disjoint_left.mp dis h)) (by omega) ho rooted r high

end DeanReduction

namespace DeanPolygons
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V}

theorem tetragonal_grow_last_spec {n f} (p : EarPolygon G 2 n f) {u v : V}
    (uo : u ∉ vertexSet f n) (vo : v ∉ vertexSet f n) (uv : G.Adj u v)
    (last : G.Adj (f (n-1)) u) (first : G.Adj v (f 0)) : ∃ g, EarPolygon G 2 (n+2) g ∧ (∀ i<n, g i=f i) ∧ g n=u ∧ g (n+1)=v := by
  let g := fun i => if i<n then f i else if i=n then u else v
  have hn := p.boundary.size
  have old (i : ℕ) (hi : i<n) : g i=f i := if_pos hi
  have gu : g n=u := by simp [g]
  have gv : g (n+1)=v := by simp [g]
  have fu (i : ℕ) (hi : i<n) : f i ≠ u := fun h => uo ⟨i,hi,h⟩
  have fv (i : ℕ) (hi : i<n) : f i ≠ v := fun h => vo ⟨i,hi,h⟩
  refine ⟨g,.grow p ⟨by omega,?_,?_,?_⟩ (fun i hi => (old i hi).symm),old,gu,gv⟩
  · intro i hi j hj h
    have cases (a : ℕ) (ha : a<n+2) : a<n ∨ a=n ∨ a=n+1 := by omega
    rcases cases i hi with il|rfl|rfl <;> rcases cases j hj with jl|rfl|rfl
    · exact p.boundary.inj _ il _ jl (by simpa only [old _ il,old _ jl] using h)
    · exact (fu _ il (by simpa [old _ il,gu] using h)).elim
    · exact (fv _ il (by simpa [old _ il,gv] using h)).elim
    · exact (fu _ jl (by simpa [old _ jl,gu] using h.symm)).elim
    · rfl
    · exact (uv.ne (by simpa only [gu,gv] using h)).elim
    · exact (fv _ jl (by simpa [old _ jl,gv] using h.symm)).elim
    · exact (uv.ne (by simpa only [gu,gv] using h.symm)).elim
    · rfl
  · intro i hi
    by_cases lt : i+1<n
    · rw [old _ (by omega),old _ lt]
      exact p.boundary.step _ lt
    by_cases eq : i=n
    · simpa only [eq,gu,gv] using uv
    have e : i+1=n := by omega
    rw [old _ (by omega),e,gu,show i=n-1 by omega]
    exact last
  · rw [show n+2-1=n+1 by omega,gv,old _ (by omega)]
    exact first

theorem tetragonal_grow_on_edge {n f} (p : EarPolygon G 2 n f) {i : ℕ} (hi : i<n)
    {u v : V} (uo : u ∉ vertexSet f n) (vo : v ∉ vertexSet f n) (uv : G.Adj u v)
    (prev : G.Adj (f ((n-1+i)%n)) u) (here : G.Adj v (f i)) : ∃ g, EarPolygon G 2 (n+2) g := by
  have hn := p.boundary.size
  let g := fun j => f ((j+i)%n)
  have q : EarPolygon G 2 n g := .rotate p i hi (by intros; rfl)
  have inc : vertexSet g n ⊆ vertexSet f n := by
    rintro w ⟨j,_,rfl⟩
    exact ⟨_,Nat.mod_lt _ (by omega),rfl⟩
  obtain ⟨t,Q,_,_,_⟩ := tetragonal_grow_last_spec q (fun h => uo (inc h)) (fun h => vo (inc h)) uv prev
    (by simpa [g,Nat.mod_eq_of_lt hi] using here)
  exact ⟨t,Q⟩

theorem no_core_neighbors_beside_heavy [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {m : ℕ} (hm : 3 ≤ m) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f) (color : G.Coloring Bool)
    (maximal : ∀ g, ¬ EarPolygon G 2 (2*m+2) g) {u v : V} (uo : u ∉ vertexSet f (2*m))
    (vo : v ∉ vertexSet f (2*m)) (uv : G.Adj u v)
    (heavy : m-1 ≤ (G.neighborFinset u ∩ (range (2*m)).image f).card) :
    ∀ j<2*m, ¬ G.Adj v (f j) := by
  classical
  intro j hj vj
  let r := if j=0 then 2*m-1 else j-1
  have rb : r<2*m := by dsimp [r]; split <;> omega
  let g := fun i => f ((i+r)%(2*m))
  have Q : EarPolygon G 2 (2*m) g := .rotate p r rb (by intros; rfl)
  have one : g 1=f j := by
    dsimp [g,r]
    split_ifs with e
    · simp [e,show 1+(2*m-1)=2*m by omega]
    · rw [show 1+(j-1)=j by omega,Nat.mod_eq_of_lt hj]
  have inc : vertexSet g (2*m) ⊆ vertexSet f (2*m) := by
    rintro w ⟨i,_,rfl⟩
    exact ⟨_,Nat.mod_lt _ (by omega),rfl⟩
  have freshU : u ∉ vertexSet g (2*m) := fun h => uo (inc h)
  have freshV : v ∉ vertexSet g (2*m) := fun h => vo (inc h)
  have ev : G.Adj v (g 1) := one ▸ vj
  have miss0 : ¬ G.Adj u (g 0) := by
    intro e
    obtain ⟨t,h⟩ := tetragonal_grow_on_edge Q (i := 1) (by omega) freshU freshV uv
      (by simpa only [show 2*m-1+1=2*m by omega,Nat.mod_self] using e.symm) ev
    exact maximal t h
  have miss2 : ¬ G.Adj u (g 2) := by
    intro e
    obtain ⟨t,h⟩ := tetragonal_grow_on_edge Q (i := 2) (by omega) freshV freshU uv.symm
      (by simpa only [show 2*m-1+2=1+2*m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : 1<2*m)] using ev.symm) e
    exact maximal t h
  have same {x y z : Bool} (xy : x ≠ y) (yz : y ≠ z) : x=z := by cases x <;> cases y <;> cases z <;> simp_all
  have eq1 := same (color.valid uv) (color.valid ev)
  have eq3 := eq1.trans (same (color.valid (Q.boundary.step 1 (by omega))) (color.valid (Q.boundary.step 2 (by omega))))
  let A := (range (2*m)).filter (fun i => G.Adj u (g i))
  have lower (i : ℕ) (hi : i ∈ A) : 4 ≤ i := by
    have e := (mem_filter.mp hi).2
    by_contra! small
    interval_cases i
    · exact miss0 e
    · exact color.valid e eq1
    · exact miss2 e
    · exact color.valid e eq3
  have inj : Set.InjOn (fun i : ℕ => i/2) (A : Set ℕ) := by
    intro i hi j hj eq
    have ib := mem_range.mp (mem_filter.mp hi).1
    have jb := mem_range.mp (mem_filter.mp hj).1
    have a := color.valid (mem_filter.mp hi).2
    have b := color.valid (mem_filter.mp hj).2
    have sameClr : color (g i)=color (g j) := same a.symm b
    change i/2=j/2 at eq
    rcases lt_trichotomy i j with h|h|h
    · have e : j=i+1 := by omega
      exact (color.valid (Q.boundary.step i (by omega)) (e ▸ sameClr)).elim
    · exact h
    · have e : i=j+1 := by omega
      exact (color.valid (Q.boundary.step j (by omega)) (e ▸ sameClr.symm)).elim
  have trim : A.image (fun i => i/2) ⊆ range m \ {0,1} := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    have ib := mem_range.mp (mem_filter.mp hi).1
    have il := lower i hi
    simp only [mem_sdiff,mem_range,mem_insert,mem_singleton,not_or]
    omega
  have ct := card_le_card trim
  have pair : ({0,1} : Finset ℕ) ⊆ range m := by simp only [insert_subset_iff,singleton_subset_iff,mem_range]; omega
  rw [card_image_of_injOn inj,card_sdiff_of_subset pair,card_range,card_pair (by decide : (0 : ℕ) ≠ 1)] at ct
  have imageSub : (range (2*m)).image g ⊆ (range (2*m)).image f := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨_,mem_range.mpr (Nat.mod_lt _ (by omega)),rfl⟩
  have cover : (range (2*m)).image g=(range (2*m)).image f := by
    apply eq_of_subset_of_card_le imageSub
    rw [card_image_of_injOn (fun a ha b hb => Q.boundary.inj _ (mem_range.mp ha) _ (mem_range.mp hb))]
    exact card_image_le
  have sub : G.neighborFinset u ∩ (range (2*m)).image f ⊆ A.image g := by
    intro a ha
    obtain ⟨e,ac⟩ := mem_inter.mp ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (cover ▸ ac)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,(G.mem_neighborFinset _ _).mp e⟩,rfl⟩
  have h := (card_le_card sub).trans card_image_le
  omega

theorem boundary_color_class_size [DecidableEq V] {m : ℕ} {f : ℕ → V}
    (p : BoundaryOrder G (2*m) f) (color : G.Coloring Bool) (b : Bool) :
    (((range (2*m)).image f).filter (fun x => color x=b)).card ≤ m := by
  let A := (range (2*m)).filter (fun i => color (f i)=b)
  have sub : ((range (2*m)).image f).filter (fun x => color x=b) ⊆ A.image f := by
    intro x hx
    obtain ⟨xf,xb⟩ := mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp xf
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,xb⟩,rfl⟩
  have inj : Set.InjOn (fun i : ℕ => i/2) (A : Set ℕ) := by
    intro i hi j hj h
    obtain ⟨ir,ci⟩ := mem_filter.mp hi
    obtain ⟨jr,cj⟩ := mem_filter.mp hj
    have ib := mem_range.mp ir
    have jb := mem_range.mp jr
    change i/2=j/2 at h
    rcases lt_trichotomy i j with lt|eq|lt
    · have eq : j=i+1 := by omega
      exact (color.valid (p.step i (by omega)) (eq ▸ ci.trans cj.symm)).elim
    · exact eq
    · have eq : i=j+1 := by omega
      exact (color.valid (p.step j (by omega)) (eq ▸ cj.trans ci.symm)).elim
  have rangeBound : A.image (fun i => i/2) ⊆ range m := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := mem_range.mp (mem_filter.mp hi).1
    exact mem_range.mpr (by omega)
  have h := card_le_card rangeBound
  rw [card_image_of_injOn inj,card_range] at h
  exact ((card_le_card sub).trans card_image_le).trans h

end DeanPolygons

namespace DeanPolygons
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

def RimEdge (f : ℕ → V) (n : ℕ) (x y : V) : Prop :=
  ∃ i<n, s(f i,f ((i+1)%n))=s(x,y)

theorem RimEdge.symm {f : ℕ → V} {n x y} (e : RimEdge f n x y) : RimEdge f n y x := by
  obtain ⟨i,hi,eq⟩ := e
  exact ⟨i,hi,eq.trans Sym2.eq_swap⟩

theorem rim_step {f : ℕ → V} {i n} (hi : i+1<n) : RimEdge f n (f i) (f (i+1)) :=
  ⟨i,by omega,by rw [Nat.mod_eq_of_lt hi]⟩

theorem rim_close {f : ℕ → V} {n} (hn : 0<n) : RimEdge f n (f (n-1)) (f 0) :=
  ⟨n-1,by omega,by simp only [show n-1+1=n by omega,Nat.mod_self]⟩

private theorem shift_rim {n r : ℕ} (hr : r<n) {f : ℕ → V} {x y : V} (edge : RimEdge f n x y) :
    RimEdge (fun i => f ((i+r)%n)) n x y := by
  obtain ⟨i,hi,e⟩ := edge
  let j := if r ≤ i then i-r else n-r+i
  have jb : j<n := by dsimp [j]; split <;> omega
  have pos : (j+r)%n=i := by
    dsimp [j]; split
    · rw [show i-r+r=i by omega,Nat.mod_eq_of_lt hi]
    · rw [show n-r+i+r=i+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
  refine ⟨j,jb,?_⟩
  dsimp only
  rw [pos,Nat.mod_add_mod,show j+1+r=j+r+1 by omega,← Nat.mod_add_mod (j+r) n 1,pos]
  exact e

theorem tetragonal_add_face {n : ℕ} {f : ℕ → V} (p : EarPolygon G 2 n f)
    {x y u v : V} (edge : RimEdge f n x y) (uo : u ∉ vertexSet f n) (vo : v ∉ vertexSet f n)
    (xu : G.Adj x u) (uv : G.Adj u v) (vy : G.Adj v y) :
    ∃ g, EarPolygon G 2 (n+2) g ∧ vertexSet g (n+2) = insert u (insert v (vertexSet f n)) ∧
      RimEdge g (n+2) x u ∧ RimEdge g (n+2) u v ∧ RimEdge g (n+2) v y ∧
      ∀ a b, RimEdge f n a b → s(a,b) ≠ s(x,y) → RimEdge g (n+2) a b := by
  have hn := p.boundary.size
  obtain ⟨i,hi,ord⟩ := edge
  let r := (i+1)%n
  have hr : r<n := Nat.mod_lt _ (by omega)
  let g := fun j => f ((j+r)%n)
  have q : EarPolygon G 2 n g := .rotate p r hr (by intros; rfl)
  have g0 : g 0=f ((i+1)%n) := by simp [g,r]
  have gl : g (n-1)=f i := by
    dsimp [g,r]
    rw [Nat.add_mod_mod,show n-1+(i+1)=i+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
  have cover : vertexSet g n=vertexSet f n := by
    ext w
    constructor
    · rintro ⟨j,_,rfl⟩
      exact ⟨_,Nat.mod_lt _ (by omega),rfl⟩
    · rintro ⟨j,hj,rfl⟩
      by_cases le : r ≤ j
      · exact ⟨j-r,by omega,by simp [g,Nat.sub_add_cancel le,Nat.mod_eq_of_lt hj]⟩
      · exact ⟨n-r+j,by omega,by simp [g,show n-r+j+r=j+n by omega,Nat.mod_eq_of_lt hj]⟩
  have make {u v : V} (uo : u ∉ vertexSet f n) (vo : v ∉ vertexSet f n)
      (eu : G.Adj (f i) u) (uv : G.Adj u v) (ev : G.Adj v (f ((i+1)%n))) :
      ∃ t, EarPolygon G 2 (n+2) t ∧ vertexSet t (n+2) = insert u (insert v (vertexSet f n)) ∧
      RimEdge t (n+2) (f i) u ∧ RimEdge t (n+2) u v ∧ RimEdge t (n+2) v (f ((i+1)%n)) ∧
      ∀ a b, RimEdge f n a b → s(a,b) ≠ s(x,y) → RimEdge t (n+2) a b := by
    obtain ⟨t,P,old,atU,atV⟩ := tetragonal_grow_last_spec q (cover ▸ uo) (cover ▸ vo) uv (gl ▸ eu) (g0 ▸ ev)
    have last : t (n-1)=f i := (old _ (by omega)).trans gl
    have first : t 0=f ((i+1)%n) := (old _ (by omega)).trans g0
    refine ⟨t,P,?_,?_,?_,?_,?_⟩
    · rw [← cover]
      ext w
      constructor
      · rintro ⟨j,hj,rfl⟩
        by_cases low : j<n
        · exact Or.inr (Or.inr ⟨j,low,(old j low).symm⟩)
        rcases (by omega : j=n ∨ j=n+1) with rfl|rfl
        · exact Or.inl atU
        · exact Or.inr (Or.inl atV)
      · rintro (e|e|⟨j,hj,e⟩)
        · exact ⟨n,by omega,atU.trans e.symm⟩
        · exact ⟨n+1,by omega,atV.trans e.symm⟩
        · exact ⟨j,by omega,(old j hj).trans e⟩
    · simpa only [last,show n-1+1=n by omega,atU] using
        (rim_step (f := t) (n := n+2) (i := n-1) (by omega))
    · simpa only [atU,atV] using (rim_step (f := t) (n := n+2) (i := n) (by omega))
    · simpa only [show n+2-1=n+1 by omega,atV,first] using (rim_close (f := t) (n := n+2) (by omega))
    · intro a b rim diff
      obtain ⟨j,hj,eq⟩ := shift_rim hr rim
      change s(g j,g ((j+1)%n))=s(a,b) at eq
      have jb : j+1<n := by
        by_contra! high
        have e : j=n-1 := by omega
        rw [e,show n-1+1=n by omega,Nat.mod_self,gl,g0] at eq
        exact diff (eq.symm.trans ord)
      rw [Nat.mod_eq_of_lt jb] at eq
      exact ⟨j,by omega,by rw [Nat.mod_eq_of_lt (by omega : j+1<n+2),old j hj,old _ jb]; exact eq⟩
  rcases Sym2.eq_iff.mp ord with ⟨ex,ey⟩|⟨ey,ex⟩
  · obtain ⟨t,P,S,A,B,D,keep⟩ := make uo vo (ex ▸ xu) uv (ey ▸ vy)
    exact ⟨t,P,S,ex ▸ A,B,ey ▸ D,keep⟩
  · obtain ⟨t,P,S,A,B,D,keep⟩ := make vo uo (ey ▸ vy.symm) uv.symm (ex ▸ xu.symm)
    exact ⟨t,P,S.trans (Set.insert_comm ..),ex ▸ D.symm,B.symm,ey ▸ A.symm,keep⟩

theorem tetragonal_fan {t : ℕ} (ht : 1 ≤ t) (f : ℕ → V) (u : V)
    (fresh : ∀ i<2*t-1, f i ≠ u)
    (inj : ∀ i<2*t-1, ∀ j<2*t-1, f i=f j → i=j)
    (step : ∀ i, i+1<2*t-1 → G.Adj (f i) (f (i+1)))
    (hub : ∀ i<2*t-1, i%2=0 → G.Adj u (f i)) :
    ∃ g, EarPolygon G 2 (2*t) g ∧
      (∀ w ∈ vertexSet g (2*t), w=u ∨ w ∈ vertexSet f (2*t-1)) ∧
      (∀ i, i+1<2*t-1 → RimEdge g (2*t) (f i) (f (i+1))) ∧
      RimEdge g (2*t) u (f 0) ∧ RimEdge g (2*t) u (f (2*t-2)) := by
  let g := fun i => if i=0 then u else f (i-1)
  have zero : g 0=u := by simp [g]
  have succ (i : ℕ) : g (i+1)=f i := by simp [g]
  have B (s : ℕ) (hs : 1 ≤ s) (st : s ≤ t) : BoundaryOrder G (2*s) g := by
    refine ⟨by omega,?_,?_,?_⟩
    · intro i hi j hj eq
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j => exact (fresh j (by omega) ((succ j) ▸ zero ▸ eq.symm)).elim
      | succ i =>
        cases j with
        | zero => exact (fresh i (by omega) ((succ i) ▸ zero ▸ eq)).elim
        | succ j => exact congrArg Nat.succ (inj i (by omega) j (by omega) ((succ i) ▸ (succ j) ▸ eq))
    · intro i hi
      cases i with
      | zero => simpa only [zero,succ] using hub 0 (by omega) rfl
      | succ i => simpa only [succ] using step i (by omega)
    · rw [show 2*s-1=(2*s-2)+1 by omega,succ,zero]
      exact (hub _ (by omega) (by omega)).symm
  have fan (s : ℕ) (hs : 1 ≤ s) (st : s ≤ t) : EarPolygon G 2 (2*s) g := by
    induction s with
    | zero => omega
    | succ s ih =>
      by_cases sz : s=0
      · subst s
        exact .edge (B 1 (by omega) st)
      have tail := ih (by omega) (by omega)
      rw [show 2*(s+1)=2*s+2 by omega]
      exact .grow tail (by simpa only [show 2*(s+1)=2*s+2 by omega] using B (s+1) hs st) (fun _ _ => rfl)
  refine ⟨g,fan t ht le_rfl,?_,?_,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    cases i with
    | zero => exact Or.inl zero
    | succ i => exact Or.inr ⟨i,by omega,(succ i).symm⟩
  · intro i hi
    simpa only [succ] using (rim_step (f := g) (i := i+1) (n := 2*t) (by omega))
  · simpa only [zero,succ] using (rim_step (f := g) (i := 0) (n := 2*t) (by omega))
  · simpa only [show 2*t-1=(2*t-2)+1 by omega,succ,zero] using (rim_close (f := g) (n := 2*t) (by omega)).symm

end DeanPolygons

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

theorem tetragonal_heavy_hits_pair {m : ℕ} {f : ℕ → V} (p : BoundaryOrder G (2*m) f)
    (color : G.Coloring Bool) {r x y : V} (heavy : m-1 ≤ (G.neighborFinset r ∩ (range (2*m)).image f).card)
    (xc : x ∈ vertexSet f (2*m)) (yc : y ∈ vertexSet f (2*m)) (ne : x ≠ y)
    (opp : color r ≠ color x) (eq : color x=color y) : G.Adj r x ∨ G.Adj r y := by
  classical
  by_contra! no
  let C := (range (2*m)).image f
  let N := G.neighborFinset r ∩ C
  let S := C.filter (fun w => color w=color x)
  have memC (z : V) : z ∈ C ↔ z ∈ vertexSet f (2*m) := by simp [C,vertexSet]
  have same {a b c : Bool} (ab : a ≠ b) (bc : b ≠ c) : a=c := by revert ab bc; decide +revert
  have sub : N ⊆ S := by
    intro w hw
    obtain ⟨e,c⟩ := mem_inter.mp hw
    exact mem_filter.mpr ⟨c,same (color.valid ((G.mem_neighborFinset _ _).mp e)).symm opp⟩
  have fresh (t : V) (h : ¬ G.Adj r t) : t ∉ N := fun z => h ((G.mem_neighborFinset _ _).mp (mem_inter.mp z).1)
  have sub' : insert x (insert y N) ⊆ S := insert_subset (mem_filter.mpr ⟨(memC _).mpr xc,rfl⟩)
    (insert_subset (mem_filter.mpr ⟨(memC _).mpr yc,eq.symm⟩) sub)
  have bound := (card_le_card sub').trans (boundary_color_class_size p color _)
  rw [card_insert_of_notMem (by simp [ne,fresh x no.1]),card_insert_of_notMem (fresh y no.2)] at bound
  change m-1 ≤ N.card at heavy
  omega

theorem tetragonal_heavy_port_paths {m : ℕ} (hm : 3 ≤ m) {f : ℕ → V}
    (p : EarPolygon G 2 (2*m) f) (color : G.Coloring Bool) {r a : V}
    (ro : r ∉ vertexSet f (2*m)) (ac : a ∈ vertexSet f (2*m))
    (heavy : m-1 ≤ (G.neighborFinset r ∩ (range (2*m)).image f).card) :
    ∃ s, ∀ i < m-1, PathIn G (insert r (vertexSet f (2*m))) a r (s+2*i) := by
  classical
  obtain ⟨i,hi,rfl⟩ := ac
  let g := fun j => f ((j+i)%(2*m))
  have q : EarPolygon G 2 (2*m) g := .rotate p i hi (by intros; rfl)
  have zero : g 0=f i := by simp [g,Nat.mod_eq_of_lt hi]
  have inc : vertexSet g (2*m) ⊆ vertexSet f (2*m) := by
    rintro _ ⟨a,_,rfl⟩
    exact ⟨_,Nat.mod_lt _ (by omega),rfl⟩
  have same {a b c : Bool} (ab : a ≠ b) (bc : b ≠ c) : a=c := by
    cases a <;> cases b <;> cases c <;> simp_all
  have one (j t : ℕ) (jb : j<2*m) (tb : t<2*m) (ne : j ≠ t)
      (opp : color r ≠ color (g j)) (eq : color (g j)=color (g t)) : G.Adj r (g j) ∨ G.Adj r (g t) :=
    tetragonal_heavy_hits_pair p.boundary color heavy (inc ⟨j,jb,rfl⟩) (inc ⟨t,tb,rfl⟩)
      (fun e => ne (q.boundary.inj _ jb _ tb e)) opp eq
  have e01 := color.valid (q.boundary.step 0 (by omega))
  have e12 := color.valid (q.boundary.step 1 (by omega))
  have last := color.valid q.boundary.close
  have pen : color (g (2*m-2)) ≠ color (g (2*m-1)) := by
    have e := color.valid (q.boundary.step (2*m-2) (by omega))
    rwa [show 2*m-2+1=2*m-1 by omega] at e
  have pick : ∃ h j, (h=1 ∨ h=2) ∧ (j=h ∨ j=2*m-h) ∧ G.Adj r (g j) := by
    by_cases eq : color r=color (g 0)
    · rcases one 1 (2*m-1) (by omega) (by omega) (by omega) (eq ▸ e01) (same e01.symm last.symm) with e|e
      · exact ⟨1,1,Or.inl rfl,Or.inl rfl,e⟩
      · exact ⟨1,_,Or.inl rfl,Or.inr rfl,e⟩
    · have e02 := same e01 e12
      rcases one 2 (2*m-2) (by omega) (by omega) (by omega) (e02 ▸ eq) (e02.symm.trans (same pen last).symm) with e|e
      · exact ⟨2,2,Or.inr rfl,Or.inl rfl,e⟩
      · exact ⟨2,_,Or.inr rfl,Or.inr rfl,e⟩
  obtain ⟨h,j,near,jh,er⟩ := pick
  refine ⟨h+1,fun t ht => ?_⟩
  have good : PairRange (2*m) 2 (j-0) (h+2*t) := by
    unfold PairRange
    rcases jh with e|e <;> rw [e,Nat.sub_zero] <;> omega
  have P := q.pair_paths (Or.inr rfl) (by omega : 0<j) (by omega) good
  have Q := (((P.enlarge inc).rev).prepend_fresh er ro).rev
  simpa only [zero,show h+2*t+1=h+1+2*t by omega] using Q

end DeanPolygons

namespace DeanPolygons
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V}

private theorem rotate_vertices {n r : ℕ} {f g : ℕ → V} (hr : r<n)
    (eq : ∀ i<n, g i=f ((i+r)%n)) : vertexSet g n=vertexSet f n := by
  ext v
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨_,Nat.mod_lt _ (by omega),(eq j hj).symm⟩
  · rintro ⟨j,hj,rfl⟩
    by_cases le : r ≤ j
    · exact ⟨j-r,by omega,by rw [eq _ (by omega),Nat.sub_add_cancel le,Nat.mod_eq_of_lt hj]⟩
    · exact ⟨n-r+j,by omega,by rw [eq _ (by omega),show n-r+j+r=j+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]⟩

private theorem peel_square {n : ℕ} {f : ℕ → V} (p : EarPolygon G 2 n f) (hn : 6 ≤ n) :
    ∃ g h, EarPolygon G 2 (n-2) g ∧ BoundaryOrder G n h ∧
      (∀ i<n-2, g i=h i) ∧ vertexSet h n=vertexSet f n := by
  induction p with
  | edge _ => omega
  | rotate P r hr eq ih =>
    obtain ⟨g,h,old,b,agree,S⟩ := ih hn
    exact ⟨g,h,old,b,agree,S.trans (rotate_vertices hr eq).symm⟩
  | @grow n f g old b eq ih =>
    simpa only [Nat.add_sub_cancel] using
      (show ∃ f' g', EarPolygon G 2 n f' ∧ BoundaryOrder G (n+2) g' ∧
        (∀ i<n, f' i=g' i) ∧ vertexSet g' (n+2)=vertexSet g (n+2) from ⟨f,g,old,b,eq,rfl⟩)

private theorem two_faces_at_corner {n : ℕ} {f : ℕ → V} (p : EarPolygon G 2 n f)
    {l z a u v w : V} (edge : RimEdge f n l z) (ao : a ∉ vertexSet f n)
    (uo : u ∉ vertexSet f n) (vo : v ∉ vertexSet f n) (wo : w ∉ vertexSet f n)
    (la : G.Adj l a) (ua : G.Adj u a) (uz : G.Adj u z) (uw : G.Adj u w)
    (vw : G.Adj v w) (ne : u ≠ v) (va : v ≠ a) (wa : w ≠ a) (seen : G.Adj v a ∨ G.Adj v z) :
    ∃ h, EarPolygon G 2 (n+4) h := by
  obtain ⟨g,Q,S,_,au,zr,_⟩ := tetragonal_add_face p edge ao uo la ua.symm uz
  have wg : w ∉ vertexSet g (n+2) := by rw [S]; exact fun h => h.elim wa (fun h => h.elim uw.ne.symm wo)
  have vg : v ∉ vertexSet g (n+2) := by rw [S]; exact fun h => h.elim va (fun h => h.elim (Ne.symm ne) vo)
  rcases seen with e|e
  · obtain ⟨h,P,_⟩ := tetragonal_add_face Q au.symm wg vg uw vw.symm e
    exact ⟨h,P⟩
  · obtain ⟨h,P,_⟩ := tetragonal_add_face Q zr wg vg uw vw.symm e
    exact ⟨h,P⟩

private theorem grow_around_leaf {t : ℕ} (ht : 2 ≤ t) {f : ℕ → V} (p : EarPolygon G 2 (2*t) f)
    (g : ℕ → V) (order : BoundaryOrder G (2*t) g) (vertices : vertexSet g (2*t)=vertexSet f (2*t))
    (close : RimEdge f (2*t) (g (2*t-1)) (g 0))
    (prev : RimEdge f (2*t) (g (2*t-1)) (g (2*t-2)))
    (color : G.Coloring Bool) {a b u v w : V}
    (ao : a ∉ vertexSet f (2*t)) (bo : b ∉ vertexSet f (2*t))
    (uo : u ∉ insert a (insert b (vertexSet f (2*t))))
    (vo : v ∉ insert a (insert b (vertexSet f (2*t))))
    (wo : w ∉ insert a (insert b (vertexSet f (2*t))))
    (la : G.Adj (g (2*t-1)) a) (ab : G.Adj a b) (bf : G.Adj b (g 0))
    (ne : u ≠ v) (uw : G.Adj u w) (vw : G.Adj v w)
    (hit : ∀ r, r=u ∨ r=v → ∀ x ∈ insert a (vertexSet f (2*t)), ∀ y ∈ insert a (vertexSet f (2*t)),
      x ≠ y → color x=color a → color y=color a → G.Adj r x ∨ G.Adj r y) :
    ∃ h, EarPolygon G 2 (2*t+4) h := by
  have mem (i : ℕ) (hi : i<2*t) : g i ∈ vertexSet f (2*t) := vertices ▸ (show g i ∈ vertexSet g (2*t) from ⟨i,hi,rfl⟩)
  have fresh {r : V} (h : r ∉ insert a (insert b (vertexSet f (2*t)))) : r ∉ vertexSet f (2*t) :=
    fun s => h (Or.inr (Or.inr s))
  have na {r : V} (h : r ∉ insert a (insert b (vertexSet f (2*t)))) : r ≠ a := fun e => h (Or.inl e)
  have same {x y z : Bool} (xy : x ≠ y) (yz : y ≠ z) : x=z := by revert xy yz; decide +revert
  have c0 := same (color.valid order.close).symm (color.valid la)
  have preEdge : G.Adj (g (2*t-2)) (g (2*t-1)) := by
    simpa only [show 2*t-2+1=2*t-1 by omega] using order.step (2*t-2) (by omega)
  have cp := same (color.valid preEdge) (color.valid la)
  have zeroPre : g 0 ≠ g (2*t-2) := fun e => by have := order.inj 0 (by omega) _ (by omega) e; omega
  have leaf {x y : V} (xo : x ∉ insert a (insert b (vertexSet f (2*t))))
      (yo : y ∉ insert a (insert b (vertexSet f (2*t)))) (xy : x ≠ y) (xw : G.Adj x w)
      (yw : G.Adj y w) (xuv : x=u ∨ x=v) (yuv : y=u ∨ y=v) (xa : G.Adj x a) :
      ∃ h, EarPolygon G 2 (2*t+4) h := by
    have some := hit x xuv _ (Or.inr (mem 0 (by omega))) _ (Or.inr (mem (2*t-2) (by omega))) zeroPre c0 cp
    have make (i : ℕ) (hi : i<2*t) (col : color (g i)=color a) (edge : RimEdge f (2*t) (g (2*t-1)) (g i))
        (xe : G.Adj x (g i)) : ∃ h, EarPolygon G 2 (2*t+4) h :=
      two_faces_at_corner p edge ao (fresh xo) (fresh yo) (fresh wo) la xa xe xw yw xy (na yo) (na wo)
        (hit y yuv a (Or.inl rfl) _ (Or.inr (mem i hi)) (fun e => ao (e ▸ mem i hi)) rfl col)
    exact some.elim (make 0 (by omega) c0 close) (make _ (by omega) cp prev)
  by_cases ua : G.Adj u a
  · exact leaf uo vo ne uw vw (Or.inl rfl) (Or.inr rfl) ua
  by_cases va : G.Adj v a
  · exact leaf vo uo (Ne.symm ne) vw uw (Or.inr rfl) (Or.inl rfl) va
  have position (i : ℕ) (hi : i<2*t) (ei : i%2=0) : color (g i)=color a := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases z : i=0
      · exact z ▸ c0
      have ib : 2 ≤ i := by omega
      have e := same (color.valid (order.step (i-2) (by omega))) (color.valid (order.step (i-2+1) (by omega)))
      rw [show i-2+1+1=i by omega] at e
      exact e.symm.trans (ih _ (by omega) (by omega) (by omega))
  let idx := fun j : ℕ => if j+2<2*t then j+2 else 0
  let path := fun j => g (idx j)
  have ib (j : ℕ) : idx j<2*t := by dsimp [idx]; split <;> omega
  have pathIn (j : ℕ) : path j ∈ vertexSet f (2*t) := mem _ (ib j)
  have zr (j : ℕ) (e : j%2=0) : color (path j)=color a := position _ (ib _) (by dsimp [idx]; split <;> omega)
  have edge (i : ℕ) (hi : i+1<2*t-1) : G.Adj (path i) (path (i+1)) := by
    dsimp [path,idx]
    split_ifs with h h'
    · exact order.step _ (by omega)
    · rw [show i+2=2*t-1 by omega]; exact order.close
    · omega
    · omega
  have sees (r : V) (rUV : r=u ∨ r=v) (no : ¬ G.Adj r a) (i : ℕ) (e : i%2=0) :
      G.Adj r (path i) :=
    (hit r rUV a (Or.inl rfl) _ (Or.inr (pathIn _)) (fun h => ao (h ▸ pathIn _)) rfl (zr i e)).resolve_left no
  obtain ⟨h,H,S,along,_,last⟩ := tetragonal_fan (by omega : 1 ≤ t) path u
    (fun j _ eq => fresh uo (eq ▸ pathIn j)) (fun i hi j hj eq => by
      have e := order.inj _ (ib i) _ (ib j) eq
      dsimp [idx] at e
      split_ifs at e <;> omega) edge (fun i _ e => sees u (Or.inl rfl) ua i e)
  have final : path (2*t-2)=g 0 := by simp [path,idx,show ¬ (2*t-2+2<2*t) by omega]
  have pen : path (2*t-3)=g (2*t-1) := by
    simp [path,idx,show 2*t-3+2=2*t-1 by omega,show 2*t-1<2*t by omega]
  have LF := along (2*t-3) (by omega)
  rw [show 2*t-3+1=2*t-2 by omega,pen,final] at LF
  rw [final] at last
  have contained {z : V} (zh : z ∈ vertexSet h (2*t)) : z=u ∨ z ∈ vertexSet f (2*t) := by
    rcases S z zh with eq|⟨i,_,rfl⟩
    · exact Or.inl eq
    · exact Or.inr (pathIn _)
  have bn : b ≠ u := fun e => uo (Or.inr (Or.inl e.symm))
  obtain ⟨h',H',S',_,_,_,keep⟩ := tetragonal_add_face H LF
    (fun z => (contained z).elim (Ne.symm (na uo)) ao) (fun z => (contained z).elim bn bo) la ab bf
  have distinct : s(u,g 0) ≠ s(g (2*t-1),g 0) := by
    intro eq
    rcases Sym2.eq_iff.mp eq with e|e
    · exact fresh uo (e.1 ▸ mem _ (by omega : 2*t-1<2*t))
    · exact fresh uo (e.1 ▸ mem 0 (by omega))
  have UF := keep _ _ last distinct
  have off {z : V} (zo : z ∉ insert a (insert b (vertexSet f (2*t)))) (zu : z ≠ u) : z ∉ vertexSet h' (2*t+2) := by
    rw [S']
    exact fun z' => z'.elim (na zo) (fun z' => z'.elim (fun eq => zo (Or.inr (Or.inl eq)))
      (fun zh => (contained zh).elim zu (fresh zo)))
  obtain ⟨g',P,_⟩ := tetragonal_add_face H' UF (off wo uw.ne.symm) (off vo (Ne.symm ne))
    uw vw.symm (final ▸ sees v (Or.inr rfl) va (2*t-2) (by omega))
  exact ⟨g',P⟩

private theorem reverse_boundary {n : ℕ} {g : ℕ → V} (p : BoundaryOrder G n g) :
    BoundaryOrder G n (fun i => g (n-1-i)) := by
  have hn := p.size
  refine ⟨hn,?_,?_,?_⟩
  · intro i hi j hj e
    have := p.inj (n-1-i) (by omega) (n-1-j) (by omega) e
    omega
  · intro i hi
    simpa only [show n-1-(i+1)+1=n-1-i by omega] using (p.step (n-1-(i+1)) (by omega)).symm
  · simpa using p.close.symm

theorem tetragonal_shared_heavy_grows [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {m : ℕ} (hm : 3 ≤ m) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f) (color : G.Coloring Bool)
    {u v w : V} (ne : u ≠ v) (uo : u ∉ vertexSet f (2*m)) (vo : v ∉ vertexSet f (2*m))
    (wo : w ∉ vertexSet f (2*m)) (uw : G.Adj u w) (vw : G.Adj v w)
    (hu : m-1 ≤ (G.neighborFinset u ∩ (range (2*m)).image f).card)
    (hv : m-1 ≤ (G.neighborFinset v ∩ (range (2*m)).image f).card) :
    ∃ h, EarPolygon G 2 (2*m+2) h := by
  let t := m-1
  have ht : 2 ≤ t := by dsimp [t]; omega
  have n : 2*t+2=2*m := by dsimp [t]; omega
  obtain ⟨g,h,P,B,eq,S⟩ := peel_square p (by omega)
  rw [show 2*m-2=2*t by omega] at P eq
  let C := vertexSet g (2*t)
  let T := vertexSet f (2*m)
  let a := h (2*t)
  let b := h (2*t+1)
  change vertexSet h (2*m) = T at S
  have sub : C ⊆ T := by
    rintro _ ⟨j,hj,rfl⟩
    exact S ▸ (show g j ∈ vertexSet h (2*m) from ⟨j,by omega,(eq j hj).symm⟩)
  have ac : a ∈ T := S ▸ (show a ∈ vertexSet h (2*m) from ⟨2*t,by omega,rfl⟩)
  have bc : b ∈ T := S ▸ (show b ∈ vertexSet h (2*m) from ⟨2*t+1,by omega,rfl⟩)
  have ao : a ∉ C := by
    rintro ⟨j,hj,e⟩
    have := B.inj j (by omega) (2*t) (by omega) ((eq j hj).symm.trans e)
    omega
  have bo : b ∉ C := by
    rintro ⟨j,hj,e⟩
    have := B.inj j (by omega) (2*t+1) (by omega) ((eq j hj).symm.trans e)
    omega
  have LA : G.Adj (g (2*t-1)) a := by
    simpa only [eq _ (by omega : 2*t-1<2*t),show 2*t-1+1=2*t by omega,a] using
      B.step (2*t-1) (by omega)
  have AB : G.Adj a b := B.step (2*t) (by omega)
  have BF : G.Adj b (g 0) := by
    simpa only [eq 0 (by omega),b,show 2*m-1=2*t+1 by omega] using B.close
  have same {x y z : Bool} (xy : x ≠ y) (yz : y ≠ z) : x=z := by revert xy yz; decide +revert
  have uvColor := same (color.valid uw) (color.valid vw).symm
  have run {a b : V} (ac : a ∈ T) (bc : b ∈ T) (ao : a ∉ C) (bo : b ∉ C)
      (col : color u ≠ color a) (h : ℕ → V) (Q : BoundaryOrder G (2*t) h)
      (vs : vertexSet h (2*t)=C) (e₁ : RimEdge g (2*t) (h (2*t-1)) (h 0))
      (e₂ : RimEdge g (2*t) (h (2*t-1)) (h (2*t-2))) (la : G.Adj (h (2*t-1)) a)
      (ab : G.Adj a b) (bf : G.Adj b (h 0)) : ∃ h, EarPolygon G 2 (2*m+2) h := by
    have small : insert a (insert b C) ⊆ T := Set.insert_subset ac (Set.insert_subset bc sub)
    have small' : insert a C ⊆ T := Set.insert_subset ac sub
    have grow := grow_around_leaf ht P h Q vs e₁ e₂ color ao bo (fun h => uo (small h))
      (fun h => vo (small h)) (fun h => wo (small h)) la ab bf ne uw vw (by
        intro r hr x xc y yc xy cx cy
        have opp : color r ≠ color x := by
          rcases hr with rfl|rfl
          · exact cx ▸ col
          · exact cx ▸ uvColor ▸ col
        apply tetragonal_heavy_hits_pair p.boundary color (r := r) _ (small' xc) (small' yc) xy opp (cx.trans cy.symm)
        exact hr.elim (fun e => e ▸ hu) (fun e => e ▸ hv))
    exact (show 2*t+4=2*m+2 by omega) ▸ grow
  by_cases ca : color u ≠ color a
  · exact run ac bc ao bo ca g P.boundary rfl (rim_close (by omega))
      (by simpa only [show 2*t-2+1=2*t-1 by omega] using
        (rim_step (f := g) (n := 2*t) (i := 2*t-2) (by omega)).symm) LA AB BF
  · have cb : color u ≠ color b := (not_not.mp ca) ▸ color.valid AB
    let s := fun i => g (2*t-1-i)
    have vs : vertexSet s (2*t)=C := by
      ext v
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ⟨2*t-1-i,by omega,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨2*t-1-i,by omega,by simp [s,show 2*t-1-(2*t-1-i)=i by omega]⟩
    have s0 : s 0=g (2*t-1) := by simp [s]
    have sl : s (2*t-1)=g 0 := by simp [s]
    have sp : s (2*t-2)=g 1 := by simp [s,show 2*t-1-(2*t-2)=1 by omega]
    exact run bc ac bo ao cb s (reverse_boundary P.boundary) vs
      (by rw [sl,s0]; exact (rim_close (by omega)).symm)
      (by rw [sl,sp]; exact rim_step (by omega)) (sl ▸ BF.symm) AB.symm (s0 ▸ LA.symm)

end DeanPolygons

namespace DeanPolygons
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem tetragonal_enlarged_core_bounds {m : ℕ} (hm : 3 ≤ m) {f : ℕ → V}
    (p : EarPolygon G 2 (2*m) f) (color : G.Coloring Bool)
    (maximum : ∀ g, ¬ EarPolygon G 2 (2*m+2) g) :
    let C := (range (2*m)).image f
    let R := (univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
    let X := C ∪ R
    (∀ a ∈ R, ∀ v ∉ C, G.Adj a v → (G.neighborFinset v ∩ X).card ≤ 1) ∧
      ∀ v ∉ X, (G.neighborFinset v ∩ X).card ≤ m-2 := by
  classical
  let C := (range (2*m)).image f
  let R := (univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
  let X := C ∪ R
  change (∀ a ∈ R, ∀ v ∉ C, G.Adj a v → (G.neighborFinset v ∩ X).card ≤ 1) ∧
    ∀ v ∉ X, (G.neighborFinset v ∩ X).card ≤ m-2
  have memC (v : V) : v ∈ C ↔ v ∈ vertexSet f (2*m) := by simp [C,vertexSet]
  have memR (v : V) : v ∈ R ↔ v ∉ C ∧ m-1 ≤ (G.neighborFinset v ∩ C).card := by simp [R]
  have fresh {z : V} (h : z ∉ C) : z ∉ vertexSet f (2*m) := fun t => h ((memC _).mpr t)
  have one (a : V) (ar : a ∈ R) (v : V) (vc : v ∉ C) (av : G.Adj a v) :
      (G.neighborFinset v ∩ X).card ≤ 1 := by
    have A := (memR _).mp ar
    have no := no_core_neighbors_beside_heavy hm p color maximum (fresh A.1) (fresh vc) av A.2
    have only (z : V) (h : z ∈ G.neighborFinset v ∩ X) : z=a := by
      obtain ⟨e,inside⟩ := mem_inter.mp h
      have vz := (G.mem_neighborFinset _ _).mp e
      rcases mem_union.mp inside with zc|zr
      · obtain ⟨i,hi,rfl⟩ := (memC _).mp zc
        exact (no i hi vz).elim
      · by_contra ne
        have Z := (memR _).mp zr
        obtain ⟨g,Q⟩ := tetragonal_shared_heavy_grows hm p color (Ne.symm ne)
          (fresh A.1) (fresh Z.1) (fresh vc) av vz.symm A.2 Z.2
        exact maximum g Q
    exact card_le_one.mpr (fun u hu w hw => (only u hu).trans (only w hw).symm)
  refine ⟨one,fun v vo => ?_⟩
  have vc : v ∉ C := fun h => vo (mem_union_left _ h)
  by_cases sees : ∃ a ∈ R, G.Adj a v
  · obtain ⟨a,ar,av⟩ := sees
    exact (one a ar v vc av).trans (by omega)
  · have sub : G.neighborFinset v ∩ X ⊆ G.neighborFinset v ∩ C := by
      intro a h
      obtain ⟨e,ax⟩ := mem_inter.mp h
      exact mem_inter.mpr ⟨e,(mem_union.mp ax).resolve_right (fun ar => sees ⟨a,ar,((G.mem_neighborFinset _ _).mp e).symm⟩)⟩
    have bound : ¬ m-1 ≤ (G.neighborFinset v ∩ C).card := fun h => vo (mem_union_right _ ((memR _).mpr ⟨vc,h⟩))
    exact (card_le_card sub).trans (by omega)

end DeanPolygons

namespace DeanPolygons
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

def LinkedIn (G : SimpleGraph V) (S : Set V) (a b c d : V) : Prop :=
  ∃ U W : Set V, U ⊆ S ∧ W ⊆ S ∧ Disjoint U W ∧
    (∃ l, PathIn G U a c l) ∧ ∃ l, PathIn G W b d l

def Pairable (G : SimpleGraph V) (S : Set V) (a b c d : V) : Prop :=
  LinkedIn G S a b c d ∨ LinkedIn G S a b d c

structure CoreLinkage (G : SimpleGraph V) (S : Set V) : Prop where
  connected : ∀ a ∈ S, ∀ b ∈ S, ∃ l, PathIn G S a b l
  pairs : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → c ≠ d → Pairable G S a b c d

private theorem LinkedIn.mono {S T : Set V} {a b c d} (h : LinkedIn G S a b c d) (st : S ⊆ T) :
    LinkedIn G T a b c d := by
  obtain ⟨U,W,us,ws,sep,P,Q⟩ := h
  exact ⟨U,W,us.trans st,ws.trans st,sep,P,Q⟩

private theorem LinkedIn.flip {S : Set V} {a b c d} (h : LinkedIn G S a b c d) :
    LinkedIn G S b a d c := by
  obtain ⟨U,W,us,ws,sep,P,Q⟩ := h
  exact ⟨W,U,ws,us,sep.symm,Q,P⟩

private theorem LinkedIn.rev {S : Set V} {a b c d} (h : LinkedIn G S a b c d) :
    LinkedIn G S c d a b := by
  obtain ⟨U,W,us,ws,sep,⟨l,P⟩,⟨t,Q⟩⟩ := h
  exact ⟨U,W,us,ws,sep,⟨l,P.rev⟩,t,Q.rev⟩

private theorem Pairable.rev {S : Set V} {a b c d} (h : Pairable G S a b c d) : Pairable G S c d a b :=
  h.imp LinkedIn.rev (fun p => p.rev.flip)

private theorem Pairable.flip {S : Set V} {a b c d} (h : Pairable G S a b c d) : Pairable G S b a c d :=
  h.elim (fun p => Or.inr p.flip) (fun p => Or.inl p.flip)

private theorem LinkedIn.prepend {S : Set V} {a b c d z} (h : LinkedIn G S a b c d)
    (zo : z ∉ S) (e : G.Adj z a) : LinkedIn G (insert z S) z b c d := by
  obtain ⟨U,W,us,ws,sep,⟨l,P⟩,Q⟩ := h
  refine ⟨insert z U,W,Set.insert_subset_insert us,ws.trans (Set.subset_insert ..),?_,
    ⟨_,P.prepend_fresh e (fun u => zo (us u))⟩,Q⟩
  exact Set.disjoint_left.mpr (fun x hx wx => hx.elim (fun eq => zo (eq ▸ ws wx)) (fun ux => Set.disjoint_left.mp sep ux wx))

private theorem point_path {S : Set V} {x : V} (hx : x ∈ S) : PathIn G S x x 0 :=
  ⟨.nil,Walk.IsPath.nil,rfl,fun _ h => (by simpa using h : _=x) ▸ hx⟩

theorem CoreLinkage.add_vertex {S : Set V} (H : CoreLinkage G S) {z p q : V} (zo : z ∉ S)
    (ps : p ∈ S) (qs : q ∈ S) (pq : p ≠ q) (zp : G.Adj z p) (zq : G.Adj z q) :
    CoreLinkage G (insert z S) := by
  have via (v : V) (vs : v ∈ S) : ∃ l, PathIn G (insert z S) z v l := by
    obtain ⟨l,P⟩ := H.connected p ps v vs
    exact ⟨_,P.prepend_fresh zp zo⟩
  refine ⟨?_,?_⟩
  · intro a ha b hb
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    · exact ⟨0,point_path (Or.inl rfl)⟩
    · exact via _ hb
    · obtain ⟨l,P⟩ := via _ ha
      exact ⟨l,P.rev⟩
    · obtain ⟨l,P⟩ := H.connected a ha b hb
      exact ⟨l,P.enlarge (Set.subset_insert ..)⟩
  · have new (b : V) (bs : b ∈ S) (c d : V) (cs : c ∈ insert z S) (ds : d ∈ insert z S) (cd : c ≠ d) :
        Pairable G (insert z S) z b c d := by
      have both (d : V) (ds : d ∈ S) : LinkedIn G (insert z S) z b z d := by
        refine ⟨{z},S,Set.singleton_subset_iff.mpr (Or.inl rfl),Set.subset_insert ..,?_,
          ⟨0,point_path rfl⟩,H.connected b bs d ds⟩
        exact Set.disjoint_left.mpr (fun v h vs => zo ((Set.mem_singleton_iff.mp h) ▸ vs))
      rcases cs with rfl|cs
      · exact Or.inl (both d (ds.resolve_left (Ne.symm cd)))
      rcases ds with rfl|ds
      · exact Or.inr (both c cs)
      obtain ⟨v,vs,vb,e⟩ : ∃ v ∈ S, v ≠ b ∧ G.Adj z v := by
        by_cases pb : p=b
        · exact ⟨q,qs,pb ▸ (Ne.symm pq),zq⟩
        · exact ⟨p,ps,pb,zp⟩
      exact (H.pairs v vs b bs c cs d ds vb cd).imp (fun h => h.prepend zo e) (fun h => h.prepend zo e)
    intro a ha b hb c hc d hd ab cd
    rcases ha with rfl|ha
    · exact new b (hb.resolve_left (Ne.symm ab)) c d hc hd cd
    rcases hb with rfl|hb
    · exact (new a ha c d hc hd cd).flip
    rcases hc with rfl|hc
    · exact (new d (hd.resolve_left (Ne.symm cd)) a b (Or.inr ha) (Or.inr hb) ab).rev
    rcases hd with rfl|hd
    · exact (new c hc a b (Or.inr ha) (Or.inr hb) ab).flip.rev
    exact (H.pairs a ha b hb c hc d hd ab cd).imp
      (fun p => p.mono (Set.subset_insert ..)) (fun p => p.mono (Set.subset_insert ..))

theorem boundary_core_linkage {n : ℕ} {f : ℕ → V} (p : BoundaryOrder G n f) : CoreLinkage G (vertexSet f n) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact ⟨_,(p.arcs lt hj).1⟩
    · exact ⟨0,point_path ⟨i,hi,rfl⟩⟩
    · exact ⟨_,(p.arcs gt hi).1.rev⟩
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩ ab cd
    let A := fun s : Bool => if s then b else a
    let B := fun s : Bool => if s then d else c
    have da : a ≠ b := fun e => ab (congrArg f e)
    have db : c ≠ d := fun e => cd (congrArg f e)
    obtain ⟨i,j,U,W,l,t,us,ws,dis,P,Q⟩ := disjoint_arcs p A B
      (by intro s; cases s <;> simp [A,ha,hb]) (by intro s; cases s <;> simp [B,hc,hd])
      (by intro s; cases s <;> simp [A,da,Ne.symm da]) (by intro s; cases s <;> simp [B,db,Ne.symm db])
    have h : LinkedIn G (vertexSet f n) (f (A i)) (f (A (!i))) (f (B j)) (f (B (!j))) :=
      ⟨U,W,us,ws,dis,⟨l,P⟩,t,Q⟩
    cases i <;> cases j
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr h.flip
    · exact Or.inl h.flip

theorem enlarged_core_linkage [DecidableEq V] {S : Set V} (H : CoreLinkage G S) (R : Finset V)
    (outside : ∀ z ∈ R, z ∉ S) (neighbors : ∀ z ∈ R, ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ G.Adj z p ∧ G.Adj z q) :
    CoreLinkage G (S ∪ (R : Set V)) := by
  induction R using Finset.induction_on with
  | empty => simpa using H
  | @insert z R fresh ih =>
    obtain ⟨a,as,b,bs,ab,za,zb⟩ := neighbors z (Finset.mem_insert_self ..)
    have old := ih (fun y yr => outside y (Finset.mem_insert_of_mem yr))
      (fun y yr => neighbors y (Finset.mem_insert_of_mem yr))
    have zo : z ∉ S ∪ (R : Set V) := fun h => h.elim (outside z (Finset.mem_insert_self ..)) fresh
    simpa only [Finset.coe_insert,Set.union_insert] using old.add_vertex zo (Or.inl as) (Or.inl bs) ab za zb

end DeanPolygons

namespace DeanShortest
open SimpleGraph DeanBlocks DeanPolygons DeanProgressions DeanSeparations Finset
variable {V : Type} {G : SimpleGraph V}

def PortFamily (G : SimpleGraph V) (M X : Set V) (k : ℕ) : Prop :=
  ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ ∃ s d, (d=1 ∨ d=2) ∧
    ∀ i < k, PathIn G (insert a (insert b M)) a b (s+d*i+2)

theorem exterior_port_family [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (M X : Finset V) (two : IsTwoConn G) (con : (G.induce (M : Set V)).Connected)
    (big : 2 ≤ M.card) (core : 2 ≤ X.card) (dis : Disjoint M X)
    (boundary : ∀ v ∈ M, ∀ w ∉ M, G.Adj v w → w ∈ X)
    {k : ℕ} (hk : 7 ≤ k) (r : V) (high : ∀ v ≠ r, k ≤ G.degree v)
    (paths : ∀ j, 5 ≤ j → RootedPathTheorem j)
    (bounded : ∀ v ∈ M, v ≠ r → (G.neighborFinset v ∩ X).card ≤ 2) :
    PortFamily G M X (k-3) := by
  obtain ⟨c,cX⟩ := card_pos.mp (by omega : 0<X.card)
  obtain ⟨w,wm,wr⟩ := exists_mem_ne big r
  obtain ⟨u,um,ur,pos,F⟩ := component_pivot_away_from_exception G X c cX two
    (k := k) (L := 2) (by omega) r high M con (Finset.disjoint_coe.mpr dis)
    boundary ⟨w,wm,wr⟩ bounded (fun _ _ _ => paths _ (by omega))
  obtain ⟨a,ha⟩ := card_pos.mp pos
  obtain ⟨ua,ax⟩ := mem_inter.mp ha
  obtain ⟨b,bx,ba⟩ := exists_mem_ne core a
  have fresh (x : V) (xx : x ∈ X) : x ∉ M := fun h => Finset.disjoint_left.mp dis h xx
  obtain ⟨v,vm,x,xm,y,ym,vu,xy,ux,vy⟩ := disjoint_attachment_edges two M um (fresh a ax)
    ((G.mem_neighborFinset _ _).mp ua) (exists_mem_ne big u) ⟨b,fresh b bx,ba⟩
  obtain ⟨s,d,step,F⟩ := F v vm vu.symm
  have b := bounded u um ur
  refine ⟨x,boundary u um x xm ux,y,boundary v vm y ym vy,xy,s,d,step,fun i hi => ?_⟩
  obtain ⟨q,hq,hl,S⟩ := F i (by omega)
  apply with_attachments (S := (M : Set V)) _ ux.symm vy.symm xm ym xy
  exact ⟨q,hq,hl,fun z hz => (S _ hz).elim (fun h => h ▸ um) (fun h => h.elim (fun e => e ▸ vm) id)⟩

theorem enlarged_component_path_sum {M N X : Set V} (links : CoreLinkage G X)
    (hd : Disjoint M N) (hm : Disjoint M X) (hn : Disjoint N X) {s t : ℕ}
    (left : PortFamily G M X (s+2)) (right : PortFamily G N X (t+2)) :
    Admissible G.cycleLengths (s+t+3) := by
  obtain ⟨a,ax,b,bx,ab,start,d,step,L⟩ := left
  obtain ⟨c,cx,e,ex,ce,other,g,gs,R⟩ := right
  have use {c e : V} (link : LinkedIn G X a b c e)
      (R : ∀ i < t+2, PathIn G (insert c (insert e N)) c e (other+g*i+2)) :
      Admissible G.cycleLengths (s+t+3) := by
    obtain ⟨U,W,us,ws,sep,⟨l,P⟩,⟨m,Q⟩⟩ := link
    have ends {S : Set V} {a b : V} {l} (p : PathIn G S a b l) : b ∈ S := by
      obtain ⟨w,_,_,su⟩ := p
      exact su b w.end_mem_support
    have cu := ends P
    have ew := ends Q
    let A := {z : ℕ | z ∈ Through G a b M ∧ 2 ≤ z}
    let B := {z : ℕ | z ∈ Through G a b (N ∪ X) ∧ 2 ≤ z}
    have LA : Admissible A (s+2) := by
      refine ⟨start+2,d,step,fun i hi => ?_⟩
      obtain ⟨p,hp,lp,T⟩ := L i hi
      exact ⟨⟨p,hp,lp.trans (by omega),T⟩,by omega⟩
    have RB : Admissible B (t+2) := by
      refine ⟨l+other+2+m,g,gs,fun i hi => ?_⟩
      let K := insert c (insert e N)
      have meet : JoinAt U K c := by
        intro v vu vk
        rcases vk with eq|eq|vn
        · exact eq
        · exact (Set.disjoint_left.mp sep vu (eq ▸ ew)).elim
        · exact (Set.disjoint_left.mp hn vn (us vu)).elim
      have meet' : JoinAt (U ∪ K) W e := by
        intro v hv vw
        rcases hv with vu|(eq|eq|vn)
        · exact (Set.disjoint_left.mp sep vu vw).elim
        · exact (Set.disjoint_left.mp sep (eq ▸ cu) vw).elim
        · exact eq
        · exact (Set.disjoint_left.mp hn vn (ws vw)).elim
      obtain ⟨p,hp,lp,S⟩ := join_paths (join_paths P (R i hi) meet) Q.rev meet'
      refine ⟨⟨p,hp,lp.trans (by omega),fun z hz => Or.inr (Or.inr ?_)⟩,by omega⟩
      rcases S z hz with (zu|(eq|eq|zn))|zw
      · exact Or.inr (us zu)
      · exact Or.inr (us (eq ▸ cu))
      · exact Or.inr (ws (eq ▸ ew))
      · exact Or.inl zn
      · exact Or.inr (ws zw)
    exact add_admissible LA RB (fun a ha b hb =>
      (sum_through ab (Set.disjoint_union_right.mpr ⟨hd,hm⟩) ha.1 hb.1).resolve_left
        (by change a+b ≠ 2; have := ha.2; have := hb.2; omega))
  rcases links.pairs a ax b bx c cx e ex ab ce with h|h
  · exact use h R
  · exact use h (fun i hi => Set.insert_comm e c N ▸ (R i hi).rev)

end DeanShortest

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanWeak DeanBlocks DeanSeparations DeanProgressions Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem small_ports_close {k m j : ℕ} (hk : 7 ≤ k) (hm : 3 ≤ m) (small : m ≤ 4)
    (ho : Odd k) {g : ℕ → V} (Q : EarPolygon G 2 (2*m) g) (side : j=1 ∨ j=2*m-1)
    {X M : Set V} (sub : vertexSet g (2*m) ⊆ X) (sep : Disjoint M X)
    {u v A B : V} (um : u ∈ M) (vm : v ∈ M) (ne : u ≠ v) (ab : A ≠ B)
    (uA : G.Adj u A) (vB : G.Adj v B) (ax : A ∈ X) (bx : B ∈ X)
    (left : A=g 0 ∨ (A ∉ vertexSet g (2*m) ∧ G.Adj A (g 0)))
    (right : B=g j ∨ (B ∉ vertexSet g (2*m) ∧ G.Adj B (g j)))
    (F : Admissible (Through G u v M) (k-(m-2)-1)) :
    ∃ l ∈ G.cycleLengths, k ∣ l := by
  have family (t : ℕ) (ht : t < m) : PathIn G (vertexSet g (2*m)) (g 0) (g j) (1+2*t) := by
    apply Q.pair_paths (Or.inr rfl) (by omega : 0<j) (by omega)
    unfold PairRange
    rcases side with eq|eq <;> rw [eq,Nat.sub_zero] <;> omega
  have I : ∃ s, ∀ t < m, PathIn G X A B (s+2*t) := by
    rcases left with rfl|⟨freshA,ea⟩ <;> rcases right with rfl|⟨freshB,eb⟩
    · exact ⟨1,fun t ht => (family t ht).enlarge sub⟩
    · refine ⟨2,fun t ht => ?_⟩
      have P := (((family t ht).rev.prepend_fresh eb freshB).rev).enlarge (Set.insert_subset bx sub)
      exact (show 1+2*t+1=2+2*t by omega) ▸ P
    · refine ⟨2,fun t ht => ?_⟩
      have P := ((family t ht).prepend_fresh ea freshA).enlarge (Set.insert_subset ax sub)
      exact (show 1+2*t+1=2+2*t by omega) ▸ P
    · refine ⟨3,fun t ht => ?_⟩
      have P := (with_attachments (family t ht) ea eb freshA freshB ab).enlarge
        (Set.insert_subset ax (Set.insert_subset bx sub))
      exact (show 1+2*t+2=3+2*t by omega) ▸ P
  obtain ⟨s,I⟩ := I
  let Y := {l | l ∈ Through G u v X ∧ 3 ≤ l}
  have inner : Admissible Y ((m-2)+2) := by
    refine ⟨s+2,2,Or.inr rfl,fun t ht => ?_⟩
    have P := I t (by omega)
    have pos : 0<s+2*t := by
      obtain ⟨w,_,lw,_⟩ := P
      by_contra! zero
      exact ab (Walk.exists_length_eq_zero_iff.mp ⟨w,by omega⟩)
    obtain ⟨p,hp,lp,S⟩ := with_attachments P uA vB (Set.disjoint_left.mp sep um) (Set.disjoint_left.mp sep vm) ne
    exact ⟨⟨p,hp,lp.trans (by omega),S⟩,by omega⟩
  rw [show k-(m-2)-1=(k-m-1)+2 by omega] at F
  obtain ⟨a,d,step,R⟩ := add_admissible F inner (Z := G.cycleLengths) (fun a ha b hb =>
    (sum_through ne sep ha hb.1).resolve_left (by change a+b ≠ 2; have := hb.2; omega))
  exact divisible_of_odd_admissible ho ⟨a,d,step,fun i hi => R i (by omega)⟩

theorem small_optimal_tetragonal_core {m k : ℕ} (hk : 7 ≤ k) (ho : Odd k) (hm : 3 ≤ m) (small : m ≤ 4)
    (paths : ∀ j, 5 ≤ j → RootedPathTheorem j) (weak : IsWeak G k) (color : G.Coloring Bool)
    {f : ℕ → V} (p : EarPolygon G 2 (2*m) f) (maximum : ∀ h, ¬ EarPolygon G 2 (2*m+2) h)
    {w z : V} :
    let C := (range (2*m)).image f
    let R := (univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
    z ∈ R → w ∉ C ∪ R → G.Adj z w → ∃ l ∈ G.cycleLengths, k ∣ l := by
  classical
  let C := (range (2*m)).image f
  let R := (univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
  let X := C ∪ R
  let U := univ \ X
  change z ∈ R → w ∉ X → G.Adj z w → _
  intro zr wo zw
  let M := compIn G U w
  have memU (v : V) : v ∈ U ↔ v ∉ X := by simp [U]
  have memC (v : V) : v ∈ C ↔ v ∈ vertexSet f (2*m) := by simp [C,vertexSet]
  have memR (v : V) : v ∈ R ↔ v ∉ C ∧ m-1 ≤ (G.neighborFinset v ∩ C).card := by simp [R]
  have cX : C ⊆ X := subset_union_left
  have rX : R ⊆ X := subset_union_right
  have fu (i : ℕ) (hi : i<2*m) : f i ∈ C := (memC _).mpr ⟨i,hi,rfl⟩
  have two := two_connected G weak
  obtain ⟨r,high⟩ := second_degree G weak
  have ord := p.order_le
  have minimum (v : V) := two_le_degree (by omega : 3 ≤ Fintype.card V) two v
  obtain ⟨one,cap⟩ := tetragonal_enlarged_core_bounds hm p color maximum
  have out {a v : V} (vm : v ∈ compIn G U a) : v ∉ X := (memU _).mp (compIn_subset vm)
  have sep (a : V) : Disjoint (compIn G U a) X := Finset.disjoint_left.mpr (fun _ h => out h)
  have bd (a v : V) (vm : v ∈ compIn G U a) (b : V) (bo : b ∉ compIn G U a) (e : G.Adj v b) : b ∈ X :=
    by by_contra miss; exact compIn_no_edge_out vm ((memU _).mpr miss) bo e
  have wu := (memU w).mpr wo
  have wm : w ∈ M := self_mem_compIn wu
  have size (a : V) (au : a ∈ U) (lt : (G.neighborFinset a ∩ X).card < G.degree a) : 2 ≤ (compIn G U a).card := by
    by_contra! tiny
    have am := self_mem_compIn (G := G) au
    have sub : G.neighborFinset a ⊆ G.neighborFinset a ∩ X := by
      intro b hb
      have e := (G.mem_neighborFinset _ _).mp hb
      exact mem_inter.mpr ⟨hb,bd a a am b (fun bm => e.ne (card_le_one.mp (by omega) _ am _ bm)) e⟩
    have h := card_le_card sub
    rw [card_neighborFinset_eq_degree] at h
    omega
  have big : 2 ≤ M.card := size w wu ((one z zr w (fun c => wo (cX c)) zw).trans_lt (minimum w))
  have sizeX : 2 ≤ X.card := by
    have s : {f 0,f 1} ⊆ X := insert_subset (cX (fu 0 (by omega))) (singleton_subset_iff.mpr (cX (fu 1 (by omega))))
    have h := card_le_card s
    rwa [card_pair (p.boundary.step 0 (by omega)).ne] at h
  by_cases extra : ∃ a ∈ U, a ≠ r ∧ a ∉ M
  · obtain ⟨a,au,ar,am⟩ := extra
    have lim : (G.neighborFinset a ∩ X).card ≤ m-2 := cap a ((memU _).mp au)
    have bigA := size a au (lt_of_lt_of_le (by omega) (high a ar))
    have make (b : V) (bu : b ∈ U) (lg : 2 ≤ (compIn G U b).card) :=
      exterior_port_family (compIn G U b) X two (connected_induce_compIn bu) lg sizeX
        (sep b) (bd b) hk r high paths (fun t tm _ => (cap t (out tm)).trans (by omega))
    have dis : Disjoint (M : Set V) (compIn G U a : Set V) := by
      apply Set.disjoint_left.mpr
      intro t tm ta
      obtain ⟨_,q,S⟩ := mem_compIn_iff.mp ta
      exact am (walk_in_U_stays_in_compIn tm q.reverse (fun v hv => S v (by simpa using hv)) a q.reverse.end_mem_support)
    have link : CoreLinkage G (X : Set V) := by
      have eq : (C : Set V)=vertexSet f (2*m) := Set.ext memC
      rw [show (X : Set V)=(C : Set V) ∪ (R : Set V) from Finset.coe_union ..,eq]
      apply enlarged_core_linkage (boundary_core_linkage p.boundary)
      · intro t ht tc
        exact ((memR _).mp ht).1 ((memC _).mpr tc)
      · intro t ht
        have bound := ((memR _).mp ht).2
        obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset t ∩ C).card)
        obtain ⟨d,hd,db⟩ := exists_mem_ne (by omega : 2 ≤ (G.neighborFinset t ∩ C).card) b
        exact ⟨b,(memC _).mp (mem_inter.mp hb).2,d,(memC _).mp (mem_inter.mp hd).2,db.symm,
          (G.mem_neighborFinset _ _).mp (mem_inter.mp hb).1,(G.mem_neighborFinset _ _).mp (mem_inter.mp hd).1⟩
    have count : k-3=(k-5)+2 := by omega
    have L := make w wu big
    have N := make a au bigA
    rw [count] at L N
    obtain ⟨s,d,step,F⟩ := enlarged_component_path_sum link dis (Finset.disjoint_coe.mpr (sep w))
      (Finset.disjoint_coe.mpr (sep a)) L N
    exact divisible_of_odd_admissible ho ⟨s,d,step,fun i hi => F i (by omega)⟩
  have cover (v : V) (vu : v ∈ U) (vr : v ≠ r) : v ∈ M := by
    by_contra miss
    exact extra ⟨v,vu,vr,miss⟩
  have inM (a : V) (ar : a ∈ R) (v : V) (vu : v ∈ U) (av : G.Adj a v) : v ∈ M := by
    by_cases vr : v=r
    · have outside := size v vu ((one a ar v (fun c => (memU _).mp vu (cX c)) av).trans_lt (minimum v))
      obtain ⟨y,ym,yv⟩ := exists_mem_ne outside v
      have yM := cover y (compIn_subset ym) (vr ▸ yv)
      obtain ⟨_,q,S⟩ := mem_compIn_iff.mp ym
      exact walk_in_U_stays_in_compIn yM q.reverse (fun t ht => S t (by simpa using ht)) v q.reverse.end_mem_support
    · exact cover v vu vr
  let active := fun a : V => ∃ v ∈ M, G.Adj v a
  have activeOr (a : V) (ar : a ∈ R) (nr : a ≠ r) : active a := by
    by_contra none
    have sub : G.neighborFinset a ⊆ G.neighborFinset a ∩ C := by
      intro v hv
      have av := (G.mem_neighborFinset _ _).mp hv
      refine mem_inter.mpr ⟨hv,?_⟩
      by_contra vc
      by_cases vr : v ∈ R
      · have lo := ((memR v).mp vr).2
        have b : (G.neighborFinset v ∩ X).card ≤ 1 := one a ar v vc av
        have le := Finset.card_le_card (Finset.inter_subset_inter_left (s := G.neighborFinset v) cX)
        omega
      · have vu : v ∈ U := (memU _).mpr (fun h => (mem_union.mp h).elim vc vr)
        exact none ⟨v,inM a ar v vu av,av.symm⟩
    have b := (card_le_card sub).trans (tetragonal_neighbor_bound p.boundary color a)
    rw [card_neighborFinset_eq_degree] at b
    have := high a nr
    omega
  obtain ⟨t,tm,tr⟩ := exists_mem_ne big r
  have dis := Finset.disjoint_coe.mpr (sep w)
  obtain ⟨u,um,_,pos,F⟩ := component_pivot_away_from_exception G X (f 0) (cX (fu 0 (by omega)))
    two (k := k) (L := m-2) (by omega) r high M (connected_induce_compIn wu) dis (bd w)
    ⟨t,tm,tr⟩ (fun v vm _ => cap v (out vm)) (fun j _ _ => paths (k-j) (by omega))
  obtain ⟨A,hA⟩ := card_pos.mp pos
  obtain ⟨eA,ax⟩ := mem_inter.mp hA
  have uA := (G.mem_neighborFinset _ _).mp eA
  have arm : ∃ i<2*m, A=f i ∨ (A ∈ R ∧ G.Adj A (f i)) := by
    rcases mem_union.mp ax with ac|ar
    · obtain ⟨i,hi,eq⟩ := (memC _).mp ac
      exact ⟨i,hi,Or.inl eq.symm⟩
    · have b := ((memR _).mp ar).2
      obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset A ∩ C).card)
      obtain ⟨i,hi,rfl⟩ := (memC _).mp (mem_inter.mp hx).2
      exact ⟨i,hi,Or.inr ⟨ar,(G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1⟩⟩
  obtain ⟨i,hi,arm⟩ := arm
  let g := fun j => f ((j+i)%(2*m))
  have Q : EarPolygon G 2 (2*m) g := .rotate p i hi (by intros; rfl)
  have zero : g 0=f i := by simp [g,Nat.mod_eq_of_lt hi]
  have gc (j : ℕ) : g j ∈ C := fu _ (Nat.mod_lt _ (by omega))
  have inc : vertexSet g (2*m) ⊆ (C : Set V) := by rintro _ ⟨j,_,rfl⟩; exact gc j
  have arm' : A=g 0 ∨ (A ∈ R ∧ G.Adj A (g 0)) := zero ▸ arm
  have same {a b c : Bool} (ab : a ≠ b) (bc : b ≠ c) : a=c := by revert ab bc; decide +revert
  have edge (j : ℕ) (side : j=1 ∨ j=2*m-1) : G.Adj (g 0) (g j) := side.elim
    (fun eq => eq ▸ Q.boundary.step 0 (by omega)) (fun eq => eq ▸ Q.boundary.close.symm)
  have noDouble (y : V) (yr : y ∈ R) (uy : G.Adj u y) (v : V) (vx : v ∈ X) (uv : G.Adj u v) : y=v :=
    card_le_one.mp (one y yr u (fun c => out um (cX c)) uy.symm) y
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr uy,rX yr⟩) v (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr uv,vx⟩)
  have finish (j : ℕ) (side : j=1 ∨ j=2*m-1) (v B : V) (vm : v ∈ M) (ne : u ≠ v)
      (ab : A ≠ B) (vB : G.Adj v B) (bx : B ∈ X) (right : B=g j ∨ (B ∈ R ∧ G.Adj B (g j))) :
      ∃ l ∈ G.cycleLengths, k ∣ l := by
    have fresh (b : V) (br : b ∈ R) : b ∉ vertexSet g (2*m) := fun c => ((memR _).mp br).1 (inc c)
    apply small_ports_close hk hm small ho Q side (inc.trans cX) dis um vm ne ab uA vB ax bx
      (arm'.imp_right (fun h => ⟨fresh _ h.1,h.2⟩)) (right.imp_right (fun h => ⟨fresh _ h.1,h.2⟩))
    obtain ⟨s,d,step,E⟩ := F v vm ne
    have bound : (G.neighborFinset u ∩ X).card ≤ m-2 := cap u (out um)
    exact ⟨s,d,step,fun i hi => E i (by omega)⟩
  by_cases heavy : ∃ b ∈ R, active b ∧ color b=color (g 0)
  · obtain ⟨b,br,⟨v,vm,vb⟩,col⟩ := heavy
    have e1 := color.valid (edge _ (Or.inl rfl))
    have el := color.valid (edge _ (Or.inr rfl))
    have choices := tetragonal_heavy_hits_pair p.boundary color ((memR _).mp br).2
      ((memC _).mp (gc 1)) ((memC _).mp (gc (2*m-1))) (fun eq => by have := Q.boundary.inj 1 (by omega) (2*m-1) (by omega) eq; omega)
      (col ▸ e1) (same e1.symm el)
    obtain ⟨j,side,bj⟩ : ∃ j, (j=1 ∨ j=2*m-1) ∧ G.Adj b (g j) :=
      choices.elim (fun e => ⟨1,Or.inl rfl,e⟩) (fun e => ⟨_,Or.inr rfl,e⟩)
    have ab : A ≠ b := by
      intro eq
      rcases arm' with h|⟨_,h⟩
      · exact ((memR _).mp br).1 (eq ▸ h ▸ gc 0)
      · exact color.valid h (eq ▸ col)
    exact finish j side v b vm (fun eq => ab (noDouble b br (eq ▸ vb) A ax uA).symm) ab vb (rX br) (Or.inr ⟨br,bj⟩)
  · obtain ⟨j,side,jr⟩ : ∃ j, (j=1 ∨ j=2*m-1) ∧ g j ≠ r := by
      by_cases e : g 1=r
      · exact ⟨_,Or.inr rfl,fun h => by have := Q.boundary.inj 1 (by omega) (2*m-1) (by omega) (e.trans h.symm); omega⟩
      · exact ⟨1,Or.inl rfl,e⟩
    have external : ∃ v ∈ M, G.Adj v (g j) := by
      by_contra! none
      have sub : G.neighborFinset (g j) ⊆ insert r (G.neighborFinset (g j) ∩ C) := by
        intro v hv
        by_cases vr : v=r
        · simp [vr]
        refine mem_insert_of_mem (mem_inter.mpr ⟨hv,?_⟩)
        have e := (G.mem_neighborFinset _ _).mp hv
        by_contra vc
        by_cases br : v ∈ R
        · exact heavy ⟨v,br,activeOr v br vr,same (color.valid e).symm (color.valid (edge j side)).symm⟩
        · exact none v (cover v ((memU _).mpr (fun h => (mem_union.mp h).elim vc br)) vr) e.symm
      have b := (card_le_card sub).trans (card_insert_le ..)
      rw [card_neighborFinset_eq_degree] at b
      have low := tetragonal_neighbor_bound p.boundary color (g j)
      change (G.neighborFinset (g j) ∩ C).card ≤ m at low
      have := high _ jr
      omega
    obtain ⟨v,vm,ve⟩ := external
    have ab : A ≠ g j := by
      rcases arm' with e|⟨ar,_⟩
      · exact e ▸ (edge j side).ne
      · exact fun eq => ((memR _).mp ar).1 (eq ▸ gc j)
    have ne : u ≠ v := by
      intro eq
      have uj : G.Adj u (g j) := eq ▸ ve
      rcases arm' with ag|⟨ar,_⟩
      · exact color.valid (edge j side) (same (color.valid (ag ▸ uA : G.Adj u (g 0))).symm (color.valid uj))
      · exact ab (noDouble A ar uA (g j) (cX (gc j)) uj)
    exact finish j side v (g j) vm ne ab ve (cX (gc _)) (Or.inl rfl)

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanWeak DeanBlocks DeanPolygons DeanShortest DeanProgressions DeanSeparations Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem bipartite_tetragonal_heavy_ends {m k : ℕ} (hm : 5 ≤ m) (hk : 7 ≤ k) (odd : Odd k)
    (color : G.Coloring Bool) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f)
    {M : Set V} {u v x y : V} (um : u ∈ M) (vm : v ∈ M) (ne : u ≠ v) (diff : x ≠ y)
    (ux : G.Adj u x) (vy : G.Adj v y) (family : Admissible (Through G u v M) (k-3)) :
    let C := (range (2*m)).image f
    let R := (univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
    Disjoint M (↑(C ∪ R) : Set V) → x ∈ C ∪ R → y ∈ C ∪ R → (x ∈ R ∨ y ∈ R) →
      ∃ z ∈ G.cycleLengths, k ∣ z := by
  classical
  let C := (range (2*m)).image f
  let R := (univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
  let X := C ∪ R
  change Disjoint M (X : Set V) → x ∈ X → y ∈ X → (x ∈ R ∨ y ∈ R) → _
  intro dis xx yx heavy
  have memC (v : V) : v ∈ C ↔ v ∈ vertexSet f (2*m) := by simp [C,vertexSet]
  have memR (v : V) : v ∈ R ↔ v ∉ C ∧ m-1 ≤ (G.neighborFinset v ∩ C).card := by simp [R]
  have sub (z : V) (zr : z ∈ R) : insert z (vertexSet f (2*m)) ⊆ (X : Set V) := by
    intro t ht
    rcases ht with eq|tc
    · exact eq ▸ mem_union_right _ zr
    · exact mem_union_left _ ((memC _).mpr tc)
  have core {x y : V} (xx : x ∈ X) (yr : y ∈ R) (ne : x ≠ y) :
      ∃ s, ∀ i < m-1, PathIn G (X : Set V) x y (s+2*i) := by
    have H := (memR _).mp yr
    have get {a : V} (ac : a ∈ C) := tetragonal_heavy_port_paths (by omega : 3 ≤ m) p color
      (fun c => H.1 ((memC _).mpr c)) ((memC _).mp ac) H.2
    rcases mem_union.mp xx with xc|xr
    · obtain ⟨s,F⟩ := get xc
      exact ⟨s,fun i hi => (F i hi).enlarge (sub y yr)⟩
    · have h := (memR _).mp xr
      obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset x ∩ C).card)
      obtain ⟨e,ac⟩ := mem_inter.mp ha
      obtain ⟨s,F⟩ := get ac
      have fresh : x ∉ insert y (vertexSet f (2*m)) := fun t => t.elim ne (fun c => h.1 ((memC _).mpr c))
      refine ⟨s+1,fun i hi => ?_⟩
      have P := (F i hi).prepend_fresh ((G.mem_neighborFinset _ _).mp e) fresh
      exact (show s+2*i+1=s+1+2*i by omega) ▸ P.enlarge (Set.insert_subset xx (sub y yr))
  have I : ∃ s, ∀ i < m-1, PathIn G (X : Set V) x y (s+2*i) := by
    rcases heavy with hr|hr
    · obtain ⟨s,I⟩ := core yx hr diff.symm
      exact ⟨s,fun i hi => (I i hi).rev⟩
    · exact core xx hr diff
  obtain ⟨s,I⟩ := I
  let Inner := {l | l ∈ Through G u v (X : Set V) ∧ 3 ≤ l}
  have inside : Admissible Inner ((m-3)+2) := by
    refine ⟨s+2,2,Or.inr rfl,fun i hi => ?_⟩
    obtain ⟨w,hw,hl,S⟩ := with_attachments (I i (by omega)) ux vy (Set.disjoint_left.mp dis um) (Set.disjoint_left.mp dis vm) ne
    have posL : 0 < s+2*i := by
      obtain ⟨q,_,lq,_⟩ := I i (by omega)
      by_contra! zero
      exact diff (Walk.exists_length_eq_zero_iff.mp ⟨q,by omega⟩)
    exact ⟨⟨w,hw,hl.trans (by omega),S⟩,by omega⟩
  have ext : Admissible (Through G u v M) ((k-5)+2) := by
    simpa only [show k-5+2=k-3 by omega] using family
  obtain ⟨a,d,step,P⟩ := add_admissible ext inside (Z := G.cycleLengths) (fun a ha b hb =>
    (sum_through ne dis ha hb.1).resolve_left (by change a+b ≠ 2; have := hb.2; omega))
  exact divisible_of_odd_admissible odd ⟨a,d,step,fun i hi => P i (by omega)⟩

theorem bipartite_tetragonal_component_meeting_heavy {m k : ℕ} (hm : 5 ≤ m) (hk : 7 ≤ k)
    (odd : Odd k) (paths : ∀ j, 5 ≤ j → RootedPathTheorem j) (weak : IsWeak G k) (color : G.Coloring Bool)
    {f : ℕ → V} (p : EarPolygon G 2 (2*m) f) (maximum : ∀ g, ¬ EarPolygon G 2 (2*m+2) g)
    (M : Finset V) (r : V) (high : ∀ v ≠ r, k ≤ G.degree v) (big : 2 ≤ M.card)
    (conn : (G.induce (M : Set V)).Connected) :
    let C := (range (2*m)).image f
    let R := (univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
    Disjoint M (C ∪ R) → (∀ u ∈ M, ∀ v ∉ M, G.Adj u v → v ∈ C ∪ R) →
    (∀ u ∈ M, u ≠ r → (G.neighborFinset u ∩ (C ∪ R)).card ≤ 2) →
    (∃ w ∈ M, ∃ z ∈ R, G.Adj w z) → ∃ z ∈ G.cycleLengths, k ∣ z := by
  classical
  let C := (range (2*m)).image f
  let R := (univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
  let X := C ∪ R
  change Disjoint M X → (∀ u ∈ M, ∀ v ∉ M, G.Adj u v → v ∈ X) →
    (∀ u ∈ M, u ≠ r → (G.neighborFinset u ∩ X).card ≤ 2) →
    (∃ w ∈ M, ∃ z ∈ R, G.Adj w z) → _
  intro sep boundary limited meets
  change Disjoint M X at sep
  have dis := Finset.disjoint_coe.mpr sep
  have memC (z : V) : z ∈ C ↔ z ∈ vertexSet f (2*m) := by simp [C,vertexSet]
  have memR (v : V) : v ∈ R ↔ v ∉ C ∧ m-1 ≤ (G.neighborFinset v ∩ C).card := by simp [R]
  have inC (j : ℕ) (hj : j<2*m) : f j ∈ X := mem_union_left _ ((memC _).mpr ⟨j,hj,rfl⟩)
  have two := two_connected G weak
  obtain ⟨t,tm,tr⟩ := exists_mem_ne big r
  obtain ⟨u,um,ur,pos,F⟩ := component_pivot_away_from_exception G X (f 0) (inC 0 (by omega))
    two (k := k) (L := 2) (by omega) r high M conn dis boundary ⟨t,tm,tr⟩ limited
    (fun j _ hj => paths _ (by omega))
  change 1 ≤ (G.neighborFinset u ∩ X).card at pos
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨eu,zx⟩ := mem_inter.mp hz
  have attach : G.Adj u z := (G.mem_neighborFinset _ _).mp eu
  have out (x : V) (xm : x ∈ M) : x ∉ X := Finset.disjoint_left.mp sep xm
  have finish (v : V) (vm : v ∈ M) (ne : u ≠ v) (x y : V) (xx : x ∈ X) (yx : y ∈ X)
      (diff : x ≠ y) (ux : G.Adj u x) (vy : G.Adj v y) (heavy : x ∈ R ∨ y ∈ R) :
      ∃ z ∈ G.cycleLengths, k ∣ z := by
    apply bipartite_tetragonal_heavy_ends hm hk odd color p um vm ne diff ux vy ?_ dis xx yx heavy
    obtain ⟨a,d,step,P⟩ := F v vm ne
    have b := limited u um ur
    change (G.neighborFinset u ∩ X).card ≤ 2 at b
    exact ⟨a,d,step,fun i hi => P i (by omega)⟩
  by_cases sees : ∃ a ∈ R, G.Adj u a
  · obtain ⟨a,ar,ua⟩ := sees
    have ha := (memR _).mp ar
    have axs : a ∈ X := mem_union_right _ ar
    have aout : a ∉ M := fun am => out _ am axs
    have pick : ∃ b ∉ M, b ≠ a :=
      ⟨f 0,fun h => out _ h (inC 0 (by omega)),fun eq => ha.1 ((memC _).mpr ⟨0,by omega,eq⟩)⟩
    obtain ⟨v,vm,x,xm,y,ym,vu,diff,ux,vy⟩ := disjoint_attachment_edges two M um aout ua (exists_mem_ne big u) pick
    have xx := boundary u um x xm ux
    have yx := boundary v vm y ym vy
    have no := no_core_neighbors_beside_heavy (by omega : 3 ≤ m) p color maximum
      (fun c => ha.1 ((memC _).mpr c)) (fun c => out _ um (mem_union_left _ ((memC _).mpr c))) ua.symm ha.2
    have xr : x ∈ R := (mem_union.mp xx).resolve_left (by
      intro xc
      obtain ⟨j,hj,rfl⟩ := (memC _).mp xc
      exact no j hj ux)
    exact finish v vm vu.symm x y xx yx diff ux vy (Or.inl xr)
  · obtain ⟨v,vm,y,yr,vy⟩ := meets
    have zc := (mem_union.mp zx).resolve_right (fun zr => sees ⟨z,zr,attach⟩)
    exact finish v vm (fun eq => sees ⟨y,yr,eq ▸ vy⟩) z y zx (mem_union_right _ yr)
      (fun eq => ((memR _).mp yr).1 (eq ▸ zc)) attach vy (Or.inr yr)

end DeanReduction

namespace DeanPolygons
open SimpleGraph Finset

theorem cyclic_window_meets {m : ℕ} [NeZero m] (A B : Finset (ZMod m))
    (ha : A.Nonempty) (hb : B.Nonempty) (off : ZMod m) {r : ℕ}
    (large : m < A.card+B.card+r) :
    ∃ x ∈ A, ∃ y ∈ B, ∃ j ≤ r, x = y+off+j := by
  classical
  let W := fun n : ℕ => univ.filter (fun x : ZMod m => ∃ y ∈ B, ∃ j ≤ n, x=y+off+j)
  have mem (n : ℕ) (x : ZMod m) : x ∈ W n ↔ ∃ y ∈ B, ∃ j ≤ n, x=y+off+j := by simp [W]
  have mono (n : ℕ) : W n ⊆ W (n+1) := by
    intro x hx
    obtain ⟨y,hy,j,hj,e⟩ := (mem _ _).mp hx
    exact (mem _ _).mpr ⟨y,hy,j,by omega,e⟩
  obtain ⟨b,bb⟩ := hb
  have base (n : ℕ) : b+off ∈ W n := (mem _ _).mpr ⟨b,bb,0,by omega,by simp⟩
  have bound (n : ℕ) : min m (B.card+n) ≤ (W n).card := by
    induction n with
    | zero =>
      have le : B.card ≤ (W 0).card := by
        apply card_le_card_of_injOn (fun y => y+off)
        · intro y hy
          exact (mem _ _).mpr ⟨y,hy,0,le_rfl,by simp⟩
        · intro u _ v _ eq
          exact add_right_cancel eq
      omega
    | succ n ih =>
      by_cases full : W n=univ
      · have h := card_le_card (mono n)
        rw [full,card_univ,ZMod.card] at h
        omega
      have grow : ∃ x ∈ W n, x+1 ∉ W n := by
        by_contra! closed
        apply full
        apply eq_univ_of_forall
        intro x
        have all (j : ℕ) : b+off+(j : ZMod m) ∈ W n := by
          induction j with
          | zero => simpa using base n
          | succ j hj => simpa only [Nat.cast_succ,← add_assoc] using closed _ hj
        simpa using all (x-(b+off)).val
      obtain ⟨x,hx,miss⟩ := grow
      obtain ⟨y,hy,j,hj,e⟩ := (mem _ _).mp hx
      have new : x+1 ∈ W (n+1) := (mem _ _).mpr ⟨y,hy,j+1,by omega,by simp [e,add_assoc]⟩
      have h := card_le_card (insert_subset new (mono n))
      rw [card_insert_of_notMem miss] at h
      omega
  by_contra! none
  have dis : Disjoint A (W r) := Finset.disjoint_left.mpr (by
    intro x ax wx
    obtain ⟨y,hy,j,hj,e⟩ := (mem _ _).mp wx
    exact none x ax y hy j hj e)
  have le := card_le_univ (A ∪ W r)
  rw [card_union_of_disjoint dis,ZMod.card] at le
  have := bound r
  have := card_pos.mpr ha
  omega

def circularGap (m a b : ℕ) : ℕ :=
  min (max a b - min a b) (2*m - (max a b - min a b))

private theorem wrap_once {x y m : ℕ} (hx : x<2*m) (hy : y<2*m) (eq : x%m=y%m) :
    x=y ∨ x=y+m ∨ y=x+m := by
  have modval (a : ℕ) (ha : a<2*m) : a%m = if a < m then a else a-m := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [modval x hx,modval y hy] at eq
  split_ifs at eq <;> omega

private theorem near_attachment_indices {m t p q : ℕ} [NeZero m] {A B : Finset (ZMod m)}
    (hp : p ≤ 1) (hq : q ≤ 1) (ht : 1 ≤ t) (room : t+2 ≤ m)
    (sa : t ≤ A.card) (sb : 3 ≤ B.card)
    :
    ∃ x ∈ A, ∃ y ∈ B, circularGap m (2*x.val+p) (2*y.val+q) ≤ m-t-1 := by
  let h := m-t-1
  let l := (h+p-q)/2
  have bh : 1 ≤ h := by dsimp [h]; omega
  have bl : 2*l ≤ h+p-q ∧ h+p-q < 2*l+2 := by dsimp [l]; omega
  obtain ⟨x,ax,y,by',j,hj,eq⟩ := cyclic_window_meets A B (card_pos.mp (by omega))
    (card_pos.mp (by omega)) (-(l : ZMod m)) (r := h-1) (by dsimp [h]; omega)
  have e : ((x.val+l : ℕ) : ZMod m) = ((y.val+j : ℕ) : ZMod m) := by
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,eq]
    abel
  have xm := x.val_lt
  have ym := y.val_lt
  have gap := wrap_once (x := x.val+l) (y := y.val+j) (m := m) (by dsimp [h] at *; omega)
    (by dsimp [h] at *; omega) ((ZMod.natCast_eq_natCast_iff' ..).mp e)
  refine ⟨x,ax,y,by',?_⟩
  unfold circularGap
  dsimp [h] at *
  omega

private theorem near_distinct_same_color {m t p : ℕ} [NeZero m] {A B : Finset (ZMod m)}
    (ht : 1 ≤ t) (room : t+2 ≤ m) (sa : t ≤ A.card) (sb : 3 ≤ B.card) :
    ∃ x ∈ A, ∃ y ∈ B, x ≠ y ∧ circularGap m (2*x.val+p) (2*y.val+p) ≤ 2*(m-t-1) := by
  obtain ⟨x,ax,y,by',j,hj,eq⟩ := cyclic_window_meets A B (card_pos.mp (by omega))
    (card_pos.mp (by omega)) 1 (r := m-t-2) (by omega)
  have e : (x.val : ZMod m) = ((y.val+1+j : ℕ) : ZMod m) := by
    simpa only [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] using eq
  have xm := x.val_lt
  have ym := y.val_lt
  have gap := wrap_once (x := x.val) (y := y.val+1+j) (m := m) (by omega) (by omega)
    ((ZMod.natCast_eq_natCast_iff' ..).mp e)
  refine ⟨x,ax,y,by',fun he => ?_,?_⟩
  · have := congrArg ZMod.val he
    omega
  · unfold circularGap
    omega

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem tetragonal_attachment_coordinates {m : ℕ} [NeZero m] {f : ℕ → V}
    (p : BoundaryOrder G (2*m) f) (color : G.Coloring Bool) (u : V) :
    ∃ e ≤ 1, (G.neighborFinset u ∩ (range (2*m)).image f) =
      (univ.filter (fun x : ZMod m => G.Adj u (f (2*x.val+e)))).image (fun x => f (2*x.val+e)) := by
  classical
  have hn := p.size
  have same {a b c : Bool} (ab : a ≠ b) (bc : b ≠ c) : a=c := by
    cases a <;> cases b <;> cases c <;> simp_all
  have rep (i : ℕ) (hi : i<2*m) : color (f i)=color (f (i%2)) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases low : i<2
      · rw [Nat.mod_eq_of_lt low]
      have step := same (color.valid (p.step (i-2) (by omega))) (color.valid (p.step (i-2+1) (by omega)))
      rw [show i-2+1+1=i by omega] at step
      exact step.symm.trans ((ih (i-2) (by omega) (by omega)).trans (by rw [show (i-2)%2=i%2 by omega]))
  let e := if color u=color (f 0) then 1 else 0
  have ep : e ≤ 1 := by dsimp [e]; split <;> omega
  have index (i : ℕ) (hi : i<2*m) (ui : G.Adj u (f i)) : i%2=e := by
    have a := color.valid ui
    rw [rep i hi] at a
    dsimp [e]
    split_ifs with eq
    · by_contra! no
      exact a (by rwa [show i%2=0 by omega])
    · by_contra! no
      rw [show i%2=1 by omega] at a
      exact a (same eq (color.valid (p.step 0 (by omega))))
  let A := univ.filter (fun x : ZMod m => G.Adj u (f (2*x.val+e)))
  have sub : G.neighborFinset u ∩ (range (2*m)).image f ⊆ A.image (fun x => f (2*x.val+e)) := by
    intro z hz
    obtain ⟨edge,c⟩ := mem_inter.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp c
    have ib := mem_range.mp hi
    have ui := (G.mem_neighborFinset _ _).mp edge
    have e' := index i ib ui
    let a : ZMod m := ((i/2 : ℕ) : ZMod m)
    have av : a.val=i/2 := ZMod.val_natCast_of_lt (a := i/2) (by omega)
    have eq : 2*a.val+e=i := by omega
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,eq ▸ ui⟩,congrArg f eq⟩
  refine ⟨e,ep,Finset.Subset.antisymm sub ?_⟩
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  have xm := x.val_lt
  exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2,
    mem_image.mpr ⟨_,mem_range.mpr (by omega),rfl⟩⟩

private theorem attachment_parity_class {m : ℕ} [NeZero m] {f : ℕ → V}
    (p : BoundaryOrder G (2*m) f) (color : G.Coloring Bool) (u : V) :
    ∃ e ≤ 1, (G.neighborFinset u ∩ (range (2*m)).image f).card ≤
      (univ.filter (fun x : ZMod m => G.Adj u (f (2*x.val+e)))).card := by
  obtain ⟨e,ep,E⟩ := tetragonal_attachment_coordinates p color u
  exact ⟨e,ep,E ▸ card_image_le⟩

theorem tetragonal_attachment_distances {m t : ℕ} (ht : 1 ≤ t) (room : t+2 ≤ m)
    {f : ℕ → V} (p : BoundaryOrder G (2*m) f) (color : G.Coloring Bool) {u v : V}
    (du : t ≤ (G.neighborFinset u ∩ (range (2*m)).image f).card)
    (dv : 3 ≤ (G.neighborFinset v ∩ (range (2*m)).image f).card) :
    ∃ i<2*m, ∃ j<2*m, i ≠ j ∧ G.Adj u (f i) ∧ G.Adj v (f j) ∧
      (circularGap m i j ≤ m-t-1 ∨
        ((∃ c<2*m, G.Adj u (f c) ∧ G.Adj v (f c)) ∧ circularGap m i j ≤ 2*(m-t-1))) := by
  classical
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨a,ha,sa⟩ := attachment_parity_class p color u
  obtain ⟨b,hb,sb⟩ := attachment_parity_class p color v
  let A := univ.filter (fun x : ZMod m => G.Adj u (f (2*x.val+a)))
  let B := univ.filter (fun x : ZMod m => G.Adj v (f (2*x.val+b)))
  have da : t ≤ A.card := du.trans sa
  have db : 3 ≤ B.card := dv.trans sb
  by_cases shared : ∃ x ∈ A, ∃ y ∈ B, 2*x.val+a=2*y.val+b
  · obtain ⟨x,hx,y,hy,eq⟩ := shared
    obtain rfl : a=b := by omega
    obtain ⟨z,hz,w,hw,ne,near⟩ := near_distinct_same_color (p := a) ht room da db
    have xv := x.val_lt
    have zv := z.val_lt
    have wv := w.val_lt
    refine ⟨_,by omega,_,by omega,fun h => ne ?_,(mem_filter.mp hz).2,(mem_filter.mp hw).2,
      Or.inr ⟨⟨_,by omega,(mem_filter.mp hx).2,eq ▸ (mem_filter.mp hy).2⟩,near⟩⟩
    have e : z.val=w.val := by omega
    exact (ZMod.natCast_zmod_val z).symm.trans ((congrArg (fun n : ℕ => (n : ZMod m)) e).trans (ZMod.natCast_zmod_val w))
  · obtain ⟨x,hx,y,hy,near⟩ := near_attachment_indices ha hb ht room da db
    have xv := x.val_lt
    have yv := y.val_lt
    exact ⟨2*x.val+a,by omega,2*y.val+b,by omega,fun h => shared ⟨x,hx,y,hy,h⟩,
      (mem_filter.mp hx).2,(mem_filter.mp hy).2,Or.inl near⟩

end DeanPolygons

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanProgressions Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem bipartite_tetragonal_high_pair {m k t : ℕ} (odd : Odd k) (mk : m<k)
    (ht : 1 ≤ t) (room : t+2 ≤ m) (color : G.Coloring Bool) {f : ℕ → V}
    (p : EarPolygon G 2 (2*m) f) {u v : V} (ne : u ≠ v) {M : Set V}
    (dis : Disjoint M (vertexSet f (2*m))) (um : u ∈ M) (vm : v ∈ M)
    (du : t ≤ (G.neighborFinset u ∩ (range (2*m)).image f).card)
    (dv : 3 ≤ (G.neighborFinset v ∩ (range (2*m)).image f).card)
    (outer : Admissible (Through G u v M) (k-t-1)) : ∃ l ∈ G.cycleLengths, k ∣ l := by
  obtain ⟨i,hi,j,hj,ij,ui,vj,alt⟩ := tetragonal_attachment_distances ht room p.boundary color du dv
  let h := circularGap m i j
  have hh : 1 ≤ h ∧ h ≤ m := by dsimp [h,circularGap]; omega
  let T := vertexSet f (2*m)
  have inside (z : ℕ) (hz : z ≤ m-h) : h+2+2*z ∈ Through G u v T := by
    have P : PathIn G T (f i) (f j) (h+2*z) := by
      rcases lt_or_gt_of_ne ij with lt|gt
      · apply p.pair_paths (Or.inr rfl) lt hj
        unfold PairRange
        dsimp [h,circularGap] at *
        omega
      · apply PathIn.rev
        apply p.pair_paths (Or.inr rfl) gt hi
        unfold PairRange
        dsimp [h,circularGap] at *
        omega
    obtain ⟨q,hq,lq,S⟩ := with_attachments P ui vj (Set.disjoint_left.mp dis um) (Set.disjoint_left.mp dis vm) ne
    exact ⟨q,hq,lq.trans (by omega),S⟩
  have parity {S S' : Set V} {a b : ℕ} (P : a ∈ Through G u v S) (Q : b ∈ Through G u v S') :
      a%2=b%2 := by
    obtain ⟨p,_,rfl,_⟩ := P
    obtain ⟨q,_,rfl,_⟩ := Q
    have e := (color.even_length_iff_congr p).trans (color.even_length_iff_congr q).symm
    rw [Nat.even_iff,Nat.even_iff] at e
    omega
  obtain ⟨a,d,step,F⟩ := outer
  have par := parity (F 0 (by omega)) (F 1 (by omega))
  simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at par
  obtain rfl : d=2 := by omega
  have add (x y : ℕ) (hx : x ∈ Through G u v M) (hy : y ∈ Through G u v T) (yl : 2 ≤ y) :
      x+y ∈ G.cycleLengths := by
    obtain ⟨p',hp,lp,S⟩ := hx
    have pos : 0 < x := by by_contra! z; exact ne (Walk.exists_length_eq_zero_iff.mp ⟨p',by omega⟩)
    exact (sum_through ne dis (show x ∈ Through G u v M from ⟨p',hp,lp,S⟩) hy).resolve_left
      (by change x+y ≠ 2; omega)
  have sums (z : ℕ) (hz : z < (k-t-2)+(m-h)+1) :
      a+(h+2)+2*z ∈ G.cycleLengths := by
    let b := min z (k-t-2)
    have b1 : b ≤ k-t-2 := Nat.min_le_right .. 
    have b2 : b ≤ z := Nat.min_le_left ..
    have rem : z-b ≤ m-h := by dsimp [b]; omega
    have len := add _ _ (F b (by omega)) (inside (z-b) rem) (by omega)
    convert len using 1
    omega
  rcases alt with small|⟨⟨c,hc,uc,vc⟩,bound⟩
  · change h ≤ m-t-1 at small
    exact divisible_of_odd_step_two odd (fun z hz => sums z (by omega))
  · change h ≤ 2*(m-t-1) at bound
    have short : 2 ∈ Through G u v T := by
      refine ⟨.cons uc vc.symm.toWalk,?_,rfl,?_⟩
      · simp [Adj.toWalk,Walk.cons_isPath_iff,uc.ne,ne,vc.ne.symm]
      · intro w hw
        simp [Adj.toWalk] at hw
        rcases hw with e|e|e
        · exact Or.inl e
        · exact Or.inr (Or.inr (e ▸ (show f c ∈ T from ⟨c,hc,rfl⟩)))
        · exact Or.inr (Or.inl e)
    have ph := parity (inside 0 (by omega)) short
    apply divisible_of_odd_step_two (a := a+2) odd
    intro z hz
    by_cases low : z<k-t-1
    · have len := add _ _ (F z low) short (by omega)
      convert len using 1
      omega
    · have len := sums (z-h/2) (by omega)
      convert len using 1
      omega

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations DeanBlocks Finset

private def portAdj {W : Type} (B : SimpleGraph W) (P : Bool → Finset W) :
    Bool ⊕ W → Bool ⊕ W → Prop
  | .inr v,.inr w => B.Adj v w
  | .inl c,.inr w | .inr w,.inl c => w ∈ P c
  | .inl _,.inl _ => False

private def portGraph {W : Type} (B : SimpleGraph W) (P : Bool → Finset W) : SimpleGraph (Bool ⊕ W) where
  Adj := portAdj B P
  symm := ⟨fun a b => by cases a <;> cases b <;> intro h <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun a => by cases a <;> intro h <;> first | exact h | exact h.ne rfl⟩

private theorem port_connected_cover {V W : Type} {H : SimpleGraph V} {B : SimpleGraph W}
    (con : B.Connected) (e : B →g H) (join : ∀ v, ∃ w, H.Reachable v (e w)) : H.Connected := by
  obtain ⟨b⟩ := con.nonempty
  apply @Connected.mk _ H _ ⟨e b⟩
  intro x y
  obtain ⟨a,hx⟩ := join x
  obtain ⟨b,hy⟩ := join y
  exact hx.trans (((con a b).map e).trans hy.symm)

private theorem port_two_connected {W : Type} {B : SimpleGraph W} (two : IsTwoConn B)
    {P : Bool → Finset W} (active : ∀ c, (P c).Nonempty)
    (survive : ∀ w, ∃ c, ∃ v ∈ P c, v ≠ w) :
    IsTwoConn (addEdge (portGraph B P) (.inl false) (.inl true)) := by
  let H := addEdge (portGraph B P) (.inl false) (.inl true)
  have lift {v w : W} (vw : B.Adj v w) : H.Adj (.inr v) (.inr w) := Or.inl vw
  have arm {c : Bool} {w : W} (wc : w ∈ P c) : H.Adj (.inl c) (.inr w) := Or.inl wc
  have roots : H.Adj (.inl false) (.inl true) := Or.inr ⟨by simp,Or.inl ⟨rfl,rfl⟩⟩
  constructor
  · apply port_connected_cover two.1 (show B →g H from ⟨Sum.inr,fun h => lift h⟩)
    intro x
    cases x with
    | inr w => exact ⟨w,Reachable.refl _⟩
    | inl c => obtain ⟨v,hv⟩ := active c; exact ⟨v,(arm hv).reachable⟩
  · intro r
    cases r with
    | inl c =>
      let D := H.induce {v | v ≠ .inl c}
      let e : B →g D := ⟨fun w => ⟨.inr w,by simp⟩,fun h => lift h⟩
      apply port_connected_cover two.1 e
      rintro ⟨x,hx⟩
      cases x with
      | inr w => exact ⟨w,Reachable.refl _⟩
      | inl t =>
        obtain ⟨v,hv⟩ := active t
        exact ⟨v,(show D.Adj ⟨.inl t,hx⟩ (e v) from arm hv).reachable⟩
    | inr w =>
      let D := H.induce {v | v ≠ .inr w}
      let F := B.induce {v | v ≠ w}
      let e : F →g D := ⟨fun a => ⟨.inr a.val,fun h => a.property (Sum.inr.inj h)⟩,fun h => lift h⟩
      apply port_connected_cover (two.2 w) e
      rintro ⟨x,hx⟩
      cases x with
      | inr v =>
        exact ⟨⟨v,fun h => hx (congrArg Sum.inr h)⟩,Reachable.refl _⟩
      | inl b =>
        obtain ⟨c,v,hv,ne⟩ := survive w
        let a : {v : W // v ≠ w} := ⟨v,ne⟩
        let node (b : Bool) : {v : Bool ⊕ W // v ≠ .inr w} := ⟨.inl b,by simp⟩
        have near : D.Adj (node c) (e a) := arm hv
        have cross : D.Adj (node false) (node true) := roots
        exact ⟨a,(show D.Reachable (node b) (node c) from by
          cases b <;> cases c <;> first | exact Reachable.refl _ | exact cross.reachable | exact cross.symm.reachable).trans near.reachable⟩

private theorem lift_port_middle {W : Type} {B : SimpleGraph W} {P : Bool → Finset W}
    (p : (portGraph B P).Walk (.inl false) (.inl true)) (hp : p.IsPath) :
    ∃ u ∈ P false, ∃ v ∈ P true, ∃ q : B.Walk u v, q.IsPath ∧ q.length+2=p.length := by
  classical
  have two : 2 ≤ p.length := by
    have zero : p.length ≠ 0 := fun h => by have := Walk.exists_length_eq_zero_iff.mp ⟨p,h⟩; simp_all
    have one : p.length ≠ 1 := fun h => Walk.adj_of_length_eq_one h
    omega
  obtain ⟨w,hw⟩ : ∃ w : W, p.getVert 1=.inr w := by
    cases eq : p.getVert 1 with
    | inr w => exact ⟨w,rfl⟩
    | inl c =>
      have e := p.adj_getVert_succ (i := 0) (by omega)
      rw [Walk.getVert_zero,show 0+1=1 by omega,eq] at e
      exact e.elim
  let g := fun i => (p.getVert (i+1)).elim (fun _ => w) id
  have atVert (i : ℕ) (hi : i ≤ p.length-2) : p.getVert (i+1)=.inr (g i) := by
    dsimp [g]
    cases eq : p.getVert (i+1) with
    | inr v => rfl
    | inl b =>
      cases b
      · have := hp.getVert_injOn (by change i+1 ≤ _; omega) (by change 0 ≤ _; omega)
          (eq.trans p.getVert_zero.symm)
        omega
      · have := hp.getVert_injOn (by change i+1 ≤ _; omega) (by change p.length ≤ _; omega)
          (eq.trans p.getVert_length.symm)
        omega
  have start : g 0 ∈ P false := by
    have e := p.adj_getVert_succ (i := 0) (by omega)
    rw [p.getVert_zero,atVert 0 (by omega)] at e
    exact e
  have stop : g (p.length-2) ∈ P true := by
    have e := p.adj_getVert_succ (i := p.length-2+1) (by omega)
    rw [atVert _ (by omega),show p.length-2+1+1=p.length by omega,p.getVert_length] at e
    exact e
  obtain ⟨q,hq,lq,_⟩ := interval_path (G := B) (f := g) (i := 0) (t := p.length-2)
    (fun a _ ha b _ hb eq => by
      have E := (atVert a (by omega)).trans ((congrArg Sum.inr eq).trans (atVert b (by omega)).symm)
      have := hp.getVert_injOn (by change a+1 ≤ _; omega) (by change b+1 ≤ _; omega) E
      omega)
    (fun a _ ha => by
      have E := p.adj_getVert_succ (i := a+1) (by omega)
      rw [atVert a (by omega),atVert (a+1) (by omega)] at E
      exact E)
  exact ⟨g 0,start,g (0+(p.length-2)),by simpa only [Nat.zero_add] using stop,q,hq,by omega⟩

theorem dense_port_paths {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W) [DecidableRel B.Adj]
    (two : IsTwoConn B) (size : 2 ≤ Fintype.card W) (P : Bool → Finset W)
    (active : ∀ c, (P c).Nonempty) (survive : ∀ w, ∃ c, ∃ v ∈ P c, v ≠ w)
    (r : W) (deg : ∀ w ≠ r, 5 ≤ B.degree w + (if w ∈ P false then 1 else 0) + (if w ∈ P true then 1 else 0))
    (rooted : RootedPathTheorem 5) :
    ∃ a d, (d=1 ∨ d=2) ∧ ∀ i<4, ∃ u ∈ P false, ∃ v ∈ P true,
      ∃ q : B.Walk u v, q.IsPath ∧ q.length=a+d*i := by
  classical
  let H := portGraph B P
  let emb : W ↪ Bool ⊕ W := ⟨Sum.inr,Sum.inr_injective⟩
  have degree (w : W) : B.degree w+(if w ∈ P false then 1 else 0)+(if w ∈ P true then 1 else 0) ≤ H.degree (.inr w) := by
    let N := (B.neighborFinset w).map emb
    have base : N ⊆ H.neighborFinset (.inr w) := by
      intro v hv
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
      exact (H.mem_neighborFinset _ _).mpr ((B.mem_neighborFinset _ _).mp ha)
    have card : N.card=B.degree w := by simp [N]
    have fresh (c : Bool) : Sum.inl c ∉ N := by simp [N,emb]
    have edge (c : Bool) (h : w ∈ P c) : .inl c ∈ H.neighborFinset (.inr w) := (H.mem_neighborFinset _ _).mpr h
    rw [← H.card_neighborFinset_eq_degree (.inr w)]
    split_ifs with l r r
    · have b := card_le_card (insert_subset (edge true r) (insert_subset (edge false l) base))
      rw [card_insert_of_notMem (by simp [fresh]),card_insert_of_notMem (fresh false),card] at b
      omega
    · have b := card_le_card (insert_subset (edge false l) base)
      rw [card_insert_of_notMem (fresh false),card] at b
      omega
    · have b := card_le_card (insert_subset (edge true r) base)
      rw [card_insert_of_notMem (fresh true),card] at b
      omega
    · have b := card_le_card base
      omega
  have con := port_two_connected two active survive
  obtain ⟨a,d,ds,F⟩ := rooted H (.inl false) (.inl true) (by simp) (by simp; omega) con.1 con.2 (by
    intro v w vf vt wf wt ne
    cases v with
    | inl c => cases c <;> contradiction
    | inr v =>
      cases w with
      | inl c => cases c <;> contradiction
      | inr w =>
        by_cases vr : v=r
        · exact Or.inr ((deg _ (fun e => ne (congrArg Sum.inr (vr.trans e.symm)))).trans (degree w))
        · exact Or.inl ((deg _ vr).trans (degree v)))
  have run (i : ℕ) (hi : i<4) := F i (by omega)
  obtain ⟨p,hp,lp,_⟩ := run 0 (by decide)
  obtain ⟨_,_,_,_,q,_,lq⟩ := lift_port_middle p hp
  simp only [Nat.mul_zero,Nat.add_zero] at lp
  refine ⟨a-2,d,ds,fun i hi => ?_⟩
  obtain ⟨p,hp,hl,_⟩ := run i hi
  obtain ⟨u,hu,v,hv,w,hw,lw⟩ := lift_port_middle p hp
  exact ⟨u,hu,v,hv,w,hw,by omega⟩

end DeanReduction

namespace DeanPolygons
open SimpleGraph Finset DeanShortest DeanProgressions

private theorem full_of_successor {m : ℕ} [NeZero m] {B : Finset (ZMod m)} {b : ZMod m}
    (bb : b ∈ B) (next : ∀ y ∈ B, y+1 ∈ B) : B=univ := by
  apply eq_univ_of_forall
  intro x
  have all (i : ℕ) : b+(i : ZMod m) ∈ B := by
    induction i with
    | zero => simpa using bb
    | succ i ih => simpa only [Nat.cast_succ,← add_assoc] using next _ ih
  simpa using all (x-b).val

private theorem full_shift {m : ℕ} [NeZero m] {A B : Finset (ZMod m)}
    (ha : m ≤ 2*A.card) (hb : m ≤ 2*B.card) (t : ZMod m)
    (no : ∀ y ∈ B, y+t ∉ A) : ∀ y, y ∈ B ↔ y+t ∉ A := by
  let f := fun x : ZMod m => x+t
  have inj : Function.Injective f := fun _ _ h => add_right_cancel h
  have sub : B.image f ⊆ Aᶜ := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact mem_compl.mpr (no y hy)
  have eq : B.image f=Aᶜ := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ inj,card_compl,ZMod.card]
    omega)
  intro y
  constructor
  · exact no y
  · intro off
    obtain ⟨x,hx,e⟩ := mem_image.mp (eq ▸ (show f y ∈ Aᶜ from mem_compl.mpr off))
    exact (inj e) ▸ hx

private theorem half_pair_same {m : ℕ} [NeZero m] {A B : Finset (ZMod m)}
    (ha : m ≤ 2*A.card) (hb : m ≤ 2*B.card) (different : A ≠ B ∨ m < A.card+B.card) :
    ∃ y ∈ B, y+1 ∈ A ∨ y-1 ∈ A := by
  by_contra! none
  have plus := full_shift ha hb 1 (fun y hy => (none y hy).1)
  have minus (y : ZMod m) : y ∈ B ↔ y-1 ∉ A := by
    simpa only [sub_eq_add_neg] using full_shift ha hb (-1) (fun y hy => by simpa only [sub_eq_add_neg] using (none y hy).2) y
  have two (y : ZMod m) : y ∈ B ↔ y+1+1 ∈ B := by
    rw [plus y,minus (y+1+1),add_sub_cancel_right]
  have positive := NeZero.pos m
  obtain ⟨x,ax⟩ := card_pos.mp (by omega : 0<A.card)
  have separate (y : ZMod m) (hy : y ∈ B) : y+1 ∉ B := by
    intro succ
    have all (j : ℕ) : y+(j : ZMod m) ∈ B ∧ y+(j : ZMod m)+1 ∈ B := by
      induction j with
      | zero => simpa using And.intro hy succ
      | succ j ih =>
        simp only [Nat.cast_succ,← add_assoc]
        exact ⟨ih.2,(two _).mp ih.1⟩
    have full : x-1 ∈ B := by simpa using (all (x-1-y).val).1
    exact (plus (x-1)).mp full (by simpa using ax)
  have sub : B ⊆ A := by
    intro y hy
    by_contra miss
    have previous : y-1 ∈ B := (plus _).mpr (by simpa using miss)
    exact separate _ previous (by simpa using hy)
  have dis : Disjoint A (B.image (fun y => y+1)) := Finset.disjoint_left.mpr (by
    intro x hx hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact (none y hy).1 hx)
  have le := card_le_univ (A ∪ B.image (fun y => y+1))
  rw [card_union_of_disjoint dis,card_image_of_injective _ (fun _ _ h => add_right_cancel h),ZMod.card] at le
  exact different.elim (fun h => h (eq_of_subset_of_card_le sub (by omega)).symm) (by omega)

private theorem half_pair_opposite {m : ℕ} [NeZero m] {A B : Finset (ZMod m)}
    (ha : m ≤ 2*A.card) (hb : m ≤ 2*B.card) :
    ∃ y ∈ B, y ∈ A ∨ y+1 ∈ A := by
  by_contra! none
  have zero (y : ZMod m) : y ∈ B ↔ y ∉ A := by
    simpa using full_shift ha hb 0 (fun y hy => by simpa using (none y hy).1) y
  have one := full_shift ha hb 1 (fun y hy => (none y hy).2)
  have pos := NeZero.pos m
  obtain ⟨b,bb⟩ := card_pos.mp (by omega : 0<B.card)
  obtain ⟨a,aa⟩ := card_pos.mp (by omega : 0<A.card)
  have full := full_of_successor bb (fun y hy => (zero (y+1)).mpr ((one y).mp hy))
  exact (zero a).mp (full ▸ mem_univ _) aa

private theorem gap_succ {m a b p q : ℕ} (hm : 3 ≤ m) (ab : a < m) (bb : b < m)
    (_hp : p ≤ 1) (_hq : q ≤ 1) (step : (a=b+1 ∨ a=0 ∧ b+1=m) ∨ (b=a+1 ∨ b=0 ∧ a+1=m)) :
    p=q → circularGap m (2*a+p) (2*b+q)=2 := by
  unfold circularGap
  omega

private theorem zsucc {m : ℕ} [NeZero m] (hm : 2 ≤ m) (y : ZMod m) :
    (y+1).val=y.val+1 ∨ (y+1).val=0 ∧ y.val+1=m := by
  let _ : Fact (1 < m) := ⟨hm⟩
  rw [ZMod.val_add,ZMod.val_one]
  have hy := y.val_lt
  by_cases h : y.val+1 < m
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · rw [show y.val+1=m by omega,Nat.mod_self]
    omega

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem dense_regular_ports {m : ℕ} (hm : 5 ≤ m) {f : ℕ → V} (p : BoundaryOrder G (2*m) f)
    (color : G.Coloring Bool) {u v : V} :
    let C := (range (2*m)).image f
    let N := fun z => G.neighborFinset z ∩ C
    m ≤ 2*(N u).card → m ≤ 2*(N v).card →
    (N u ≠ N v ∨ m < (N u).card+(N v).card) →
    ∃ i<2*m, ∃ j<2*m, i ≠ j ∧ G.Adj u (f i) ∧ G.Adj v (f j) ∧
      (circularGap m i j=1 ∨ circularGap m i j=2) := by
  classical
  let _ : NeZero m := ⟨by omega⟩
  let C := (range (2*m)).image f
  let N := fun z => G.neighborFinset z ∩ C
  change m ≤ 2*(N u).card → m ≤ 2*(N v).card → _ → _
  intro du dv different
  change N u ≠ N v ∨ m < (N u).card+(N v).card at different
  obtain ⟨a,pa,Aeq⟩ := tetragonal_attachment_coordinates p color u
  obtain ⟨b,pb,Beq⟩ := tetragonal_attachment_coordinates p color v
  let A := univ.filter (fun x : ZMod m => G.Adj u (f (2*x.val+a)))
  let B := univ.filter (fun x : ZMod m => G.Adj v (f (2*x.val+b)))
  change N u=A.image (fun x => f (2*x.val+a)) at Aeq
  change N v=B.image (fun x => f (2*x.val+b)) at Beq
  have ua : (N u).card ≤ A.card := Aeq ▸ card_image_le
  have vb : (N v).card ≤ B.card := Beq ▸ card_image_le
  have ha : m ≤ 2*A.card := by omega
  have hb : m ≤ 2*B.card := by omega
  have finish (x : ZMod m) (hx : x ∈ A) (y : ZMod m) (hy : y ∈ B)
      (gap : circularGap m (2*x.val+a) (2*y.val+b)=1 ∨ circularGap m (2*x.val+a) (2*y.val+b)=2) :
      ∃ i<2*m, ∃ j<2*m, i ≠ j ∧ G.Adj u (f i) ∧ G.Adj v (f j) ∧
        (circularGap m i j=1 ∨ circularGap m i j=2) := by
    have xi := x.val_lt
    have yi := y.val_lt
    exact ⟨_,by omega,_,by omega,fun e => by simp [e,circularGap] at gap,
      (mem_filter.mp hx).2,(mem_filter.mp hy).2,gap⟩
  by_cases parity : a=b
  · subst b
    have diff : A ≠ B ∨ m < A.card+B.card := different.imp
      (fun h e => h (Aeq.trans (e ▸ Beq.symm))) (fun _ => by omega)
    obtain ⟨y,hy,yes|yes⟩ := half_pair_same ha hb diff
    · exact finish _ yes y hy (Or.inr (gap_succ (by omega) (y+1).val_lt y.val_lt pa pa
        (Or.inl (zsucc (by omega) y)) rfl))
    · have z := zsucc (by omega : 2 ≤ m) (y-1)
      rw [sub_add_cancel] at z
      exact finish _ yes y hy (Or.inr (gap_succ (by omega) (y-1).val_lt y.val_lt pa pa (Or.inr z) rfl))
  · have split : (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by omega
    rcases split with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨y,hy,yes|yes⟩ := half_pair_opposite ha hb
      · exact finish y yes y hy (Or.inl (by unfold circularGap; omega))
      · have z := zsucc (by omega : 2 ≤ m) y
        have yl := y.val_lt
        exact finish _ yes y hy (Or.inl (by unfold circularGap; omega))
    · obtain ⟨x,hx,yes|yes⟩ := half_pair_opposite hb ha
      · exact finish x hx x yes (Or.inl (by unfold circularGap; omega))
      · have z := zsucc (by omega : 2 ≤ m) x
        have xl := x.val_lt
        exact finish x hx _ yes (Or.inl (by unfold circularGap; omega))

end DeanPolygons

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanProgressions Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem port_boundary_interval {m i j : ℕ} {f : ℕ → V} (p : EarPolygon G 2 (2*m) f)
    (hi : i<2*m) (hj : j<2*m) (ij : i ≠ j) {u v : V} (uv : u ≠ v)
    (uo : u ∉ vertexSet f (2*m)) (vo : v ∉ vertexSet f (2*m)) (ui : G.Adj u (f i)) (vj : G.Adj v (f j))
    {n : ℕ} (lo : circularGap m i j+2 ≤ n) (up : n ≤ 2*m-circularGap m i j+2)
    (par : n%2=circularGap m i j%2) : n ∈ Through G u v (vertexSet f (2*m)) := by
  have core : PathIn G (vertexSet f (2*m)) (f i) (f j) (n-2) := by
    rcases lt_or_gt_of_ne ij with lt|gt
    · apply p.pair_paths (Or.inr rfl) lt hj
      unfold PairRange
      dsimp [circularGap] at *
      omega
    · apply PathIn.rev
      apply p.pair_paths (Or.inr rfl) gt hi
      unfold PairRange
      dsimp [circularGap] at *
      omega
  obtain ⟨q,hq,lq,S⟩ := with_attachments core ui vj uo vo uv
  exact ⟨q,hq,lq.trans (by omega),S⟩

private theorem close_regular_port {W : Type} {B : SimpleGraph W} (e : B ↪g G)
    {m : ℕ} (hm : 5 ≤ m) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f) (color : G.Coloring Bool)
    (fresh : ∀ w, e w ∉ vertexSet f (2*m)) {u v : W} (q : B.Walk u v) (hq : q.IsPath) (pos : 0<q.length)
    (du : m ≤ 2*(G.neighborFinset (e u) ∩ (range (2*m)).image f).card)
    (dv : m ≤ 2*(G.neighborFinset (e v) ∩ (range (2*m)).image f).card)
    (regular : (G.neighborFinset (e u) ∩ (range (2*m)).image f) ≠ (G.neighborFinset (e v) ∩ (range (2*m)).image f) ∨
      m < (G.neighborFinset (e u) ∩ (range (2*m)).image f).card+(G.neighborFinset (e v) ∩ (range (2*m)).image f).card)
    {n : ℕ} (low : 4-q.length%2 ≤ n) (upper : n ≤ 2*m+q.length%2) (par : n%2=q.length%2) :
    q.length+n ∈ G.cycleLengths := by
  have ne : e u ≠ e v := fun eq => by have := (hq.nil_iff_eq.mpr (e.injective eq)).length_eq_zero; omega
  obtain ⟨i,hi,j,hj,ij,ui,vj,gap⟩ := dense_regular_ports hm p.boundary color du dv regular
  let g := circularGap m i j
  change g=1 ∨ g=2 at gap
  have get := fun {z} (lo : g+2 ≤ z) (up : z ≤ 2*m-g+2) (par : z%2=g%2) =>
    port_boundary_interval p hi hj ij ne (fresh u) (fresh v) ui vj lo up par
  obtain ⟨w,_,lw,_⟩ := get (z := g+2) le_rfl (by omega) (by omega)
  let ext := q.map e.toHom
  have eq := (color.even_length_iff_congr w).trans (color.even_length_iff_congr ext).symm
  rw [Nat.even_iff,Nat.even_iff,lw,Walk.length_map] at eq
  have inner := get (z := n) (by omega) (by omega) (by omega)
  have outer : q.length ∈ Through G (e u) (e v) (Set.range e) := by
    refine ⟨ext,hq.map e.injective,by simp [ext],?_⟩
    intro a ha
    change a ∈ (q.map e.toHom).support at ha
    rw [Walk.support_map,List.mem_map] at ha
    obtain ⟨b,_,rfl⟩ := ha
    exact Or.inr (Or.inr ⟨b,rfl⟩)
  have dis : Disjoint (Set.range e) (vertexSet f (2*m)) := Set.disjoint_left.mpr (by rintro _ ⟨b,rfl⟩; exact fresh b)
  exact (sum_through ne dis outer inner).resolve_left (by change q.length+n ≠ 2; omega)

theorem regular_port_run_cycles {W : Type} {B : SimpleGraph W} (e : B ↪g G)
    {m k : ℕ} (hm : 5 ≤ m) (near : k=m+1 ∨ k=m+2) (odd : Odd k) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f)
    (color : G.Coloring Bool) (fresh : ∀ w, e w ∉ vertexSet f (2*m))
    {L R : Finset W} {a d : ℕ} (ds : d=1 ∨ d=2) (enough : k=m+1 ∨ d=2)
    (F : ∀ i<4, ∃ u ∈ L, ∃ v ∈ R, ∃ q : B.Walk u v, q.IsPath ∧ q.length=a+d*i) :
    let N := fun w => G.neighborFinset (e w) ∩ (range (2*m)).image f
    (∀ u ∈ L, m ≤ 2*(N u).card) → (∀ v ∈ R, m ≤ 2*(N v).card) →
    (∀ u ∈ L, ∀ v ∈ R, u ≠ v → N u ≠ N v ∨ m < (N u).card+(N v).card) →
    ∃ l ∈ G.cycleLengths, k ∣ l := by
  let N := fun w => G.neighborFinset (e w) ∩ (range (2*m)).image f
  change (∀ u ∈ L, m ≤ 2*(N u).card) → (∀ v ∈ R, m ≤ 2*(N v).card) →
    (∀ u ∈ L, ∀ v ∈ R, u ≠ v → N u ≠ N v ∨ m < (N u).card+(N v).card) → _
  intro dl dr regular
  have close (i : ℕ) (hi : i<4) (pos : 0<a+d*i) (l : ℕ)
      (lo : 4-(a+d*i)%2 ≤ l) (up : l ≤ 2*m+(a+d*i)%2) (par : l%2=(a+d*i)%2) :
      a+d*i+l ∈ G.cycleLengths := by
    obtain ⟨u,ul,v,vr,q,hq,len⟩ := F i hi
    have ne : u ≠ v := fun eq => by have := (hq.nil_iff_eq.mpr eq).length_eq_zero; omega
    exact len ▸ close_regular_port e hm p color fresh q hq (by omega) (dl u ul) (dr v vr)
      (regular u ul v vr ne) (len ▸ lo) (len ▸ up) (len ▸ par)
  by_cases zero : a=0
  · have cyc := close 2 (by decide) (by rcases ds with rfl|rfl <;> omega) (2*k-2*d)
      (by rcases ds with rfl|rfl <;> omega) (by rcases ds with rfl|rfl <;> omega)
      (by rcases ds with rfl|rfl <;> omega)
    exact ⟨2*k,(show a+d*2+(2*k-2*d)=2*k by omega) ▸ cyc,by simp⟩
  let start := a+(4-a%2)
  apply divisible_of_odd_step_two (a := start) odd
  intro j hj
  by_cases early : start+2*j ≤ a+2*m+a%2
  · have h := close 0 (by decide) (by omega) (start+2*j-a)
      (by dsimp [start]; omega) (by omega) (by dsimp [start]; omega)
    exact (show a+d*0+(start+2*j-a)=start+2*j by dsimp [start]; omega) ▸ h
  · have h := close 3 (by decide) (by rcases ds with rfl|rfl <;> omega) (start+2*j-(a+3*d))
      (by dsimp [start] at *; rcases ds with rfl|rfl <;> omega)
      (by dsimp [start] at *; rcases ds with rfl|rfl <;> omega)
      (by dsimp [start] at *; rcases ds with rfl|rfl <;> omega)
    exact (show a+d*3+(start+2*j-(a+3*d))=start+2*j by dsimp [start] at *; rcases ds with rfl|rfl <;> omega) ▸ h

theorem equal_six_port_run_cycles {W : Type} {B : SimpleGraph W} (e : B ↪g G)
    {f : ℕ → V} (p : EarPolygon G 2 12 f) (color : G.Coloring Bool) (fresh : ∀ w, e w ∉ vertexSet f 12)
    {L R : Finset W} {a : ℕ}
    (F : ∀ i<4, ∃ u ∈ L, ∃ v ∈ R, ∃ q : B.Walk u v, q.IsPath ∧ q.length=a+2*i) :
    let N := fun w => G.neighborFinset (e w) ∩ (range 12).image f
    (∀ u ∈ L, 3 ≤ (N u).card) → (∀ u ∈ L, ∀ v ∈ R, N u=N v) →
    ∃ l ∈ G.cycleLengths, 7 ∣ l := by
  let N := fun w => G.neighborFinset (e w) ∩ (range 12).image f
  change (∀ u ∈ L, 3 ≤ (N u).card) → (∀ u ∈ L, ∀ v ∈ R, N u=N v) → _
  intro density same
  have close (i : ℕ) (hi : i<4) (pos : 0<a+2*i) (l : ℕ) (pick : l=2 ∨ l=6 ∨ l=8 ∨ l=10) :
      a+2*i+l ∈ G.cycleLengths := by
    obtain ⟨u,ul,v,vr,q,hq,len⟩ := F i hi
    have ne : e u ≠ e v := fun z => by have := (hq.nil_iff_eq.mpr (e.injective z)).length_eq_zero; omega
    have du := density u ul
    have eq := same u ul v vr
    have dv : 3 ≤ (N v).card := eq ▸ du
    obtain ⟨c,cu⟩ := card_pos.mp (by omega : 0 < (N u).card)
    have cv : c ∈ N v := eq ▸ cu
    have uc := (G.mem_neighborFinset _ _).mp (mem_inter.mp cu).1
    have vc := (G.mem_neighborFinset _ _).mp (mem_inter.mp cv).1
    obtain ⟨b,hb,bc⟩ := mem_image.mp (mem_inter.mp cu).2
    have short : 2 ∈ Through G (e u) (e v) (vertexSet f 12) := by
      refine ⟨.cons uc vc.symm.toWalk,?_,rfl,?_⟩
      · simp [Adj.toWalk,Walk.cons_isPath_iff,uc.ne,vc.ne.symm,ne]
      · intro z hz
        simp [Adj.toWalk] at hz
        rcases hz with h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨b,mem_range.mp hb,bc.trans h.symm⟩)
        · exact Or.inr (Or.inl h)
    have inner : l ∈ Through G (e u) (e v) (vertexSet f 12) := by
      rcases pick with rfl|reg
      · exact short
      obtain ⟨i,hi,j,hj,ij,ui,vj,A⟩ := tetragonal_attachment_distances (m := 6) (t := 3) (by decide)
        (by decide) p.boundary color du dv
      let h := circularGap 6 i j
      have bound : h ≤ 4 := A.elim (fun h => h.trans (by decide)) And.right
      have start := port_boundary_interval (m := 6) p hi hj ij ne (fresh u) (fresh v) ui vj
        (n := h+2) le_rfl (by change h+2 ≤ 12-h+2; omega) (by change (h+2)%2=h%2; omega)
      obtain ⟨w,_,lw,_⟩ := start
      obtain ⟨q',_,lq,_⟩ := short
      have samepar := (color.even_length_iff_congr w).trans (color.even_length_iff_congr q').symm
      rw [Nat.even_iff,Nat.even_iff,lw,lq] at samepar
      exact port_boundary_interval (m := 6) p hi hj ij ne (fresh u) (fresh v) ui vj
        (by change h+2 ≤ l; omega) (by change l ≤ 12-h+2; omega) (by change l%2=h%2; omega)
    have ext : a+2*i ∈ Through G (e u) (e v) (Set.range e) := by
      refine ⟨q.map e.toHom,hq.map e.injective,by simpa using len,?_⟩
      intro x hx
      rw [Walk.support_map,List.mem_map] at hx
      obtain ⟨b,_,rfl⟩ := hx
      exact Or.inr (Or.inr ⟨b,rfl⟩)
    have dis : Disjoint (Set.range e) (vertexSet f 12) := Set.disjoint_left.mpr (by rintro _ ⟨w,rfl⟩; exact fresh w)
    exact (sum_through ne dis ext inner).resolve_left (by change a+2*i+l ≠ 2; omega)
  by_cases zero : a=0
  · exact ⟨14,(show a+2*2+10=14 by omega) ▸ close 2 (by decide) (by omega) 10 (by simp),by decide⟩
  apply divisible_of_odd_step_two (k := 7) (a := a+2) (by decide)
  intro j hj
  by_cases low : j<4
  · exact (show a+2*j+2=a+2+2*j by omega) ▸ close j low (by omega) 2 (Or.inl rfl)
  by_cases mid : j<6
  · exact (show a+2*(j-2)+6=a+2+2*j by omega) ▸ close (j-2) (by omega) (by omega) 6 (by simp)
  exact (show a+2*3+8=a+2+2*j by omega) ▸ close 3 (by decide) (by omega) 8 (by simp)

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanBlocks DeanProgressions DeanSeparations Finset

private theorem port_partition {W A : Type} [DecidableEq W] (D : Finset W) (big : 2 ≤ D.card) (mark : W → A) :
    ∃ L R : Finset W, L.Nonempty ∧ R.Nonempty ∧ L ∪ R=D ∧
      ((∀ x ∈ L, ∀ y ∈ R, mark x ≠ mark y) ∨ (∀ x ∈ L, ∀ y ∈ R, mark x=mark y)) := by
  classical
  obtain ⟨a,ad⟩ := card_pos.mp (by omega : 0<D.card)
  by_cases all : ∀ y ∈ D, mark a=mark y
  · obtain ⟨y,yd,ya⟩ := exists_mem_ne big a
    refine ⟨{a},D.erase a,⟨a,mem_singleton_self _⟩,⟨y,mem_erase.mpr ⟨ya,yd⟩⟩,by simp [ad],Or.inr ?_⟩
    intro x hx y hy
    exact (mem_singleton.mp hx) ▸ all y (mem_erase.mp hy).2
  · push Not at all
    obtain ⟨b,bd,ne⟩ := all
    let L := D.filter (fun x => mark a=mark x)
    let R := D.filter (fun x => mark a ≠ mark x)
    refine ⟨L,R,⟨a,mem_filter.mpr ⟨ad,rfl⟩⟩,⟨b,mem_filter.mpr ⟨bd,ne⟩⟩,?_,Or.inl ?_⟩
    · ext x
      simp [L,R]
      tauto
    · intro x hx y hy e
      exact (mem_filter.mp hy).2 ((mem_filter.mp hx).2.trans e)

private theorem port_step_two {V W : Type} {G : SimpleGraph V} {B : SimpleGraph W} (e : B ↪g G)
    (color : G.Coloring Bool) {L R : Finset W} {a d : ℕ} (step : d=1 ∨ d=2)
    (F : ∀ i<4, ∃ u ∈ L, ∃ v ∈ R, ∃ q : B.Walk u v, q.IsPath ∧ q.length=a+d*i)
    (fixed : (∀ x ∈ L, ∀ y ∈ R, color (e x) ≠ color (e y)) ∨
      (∀ x ∈ L, ∀ y ∈ R, color (e x)=color (e y))) : d=2 := by
  obtain ⟨u,ul,v,vr,p,_,p0⟩ := F 0 (by decide)
  obtain ⟨x,xl,y,yr,q,_,q1⟩ := F 1 (by decide)
  have h := color.even_length_iff_congr (p.map e.toHom)
  have h' := color.even_length_iff_congr (q.map e.toHom)
  rw [Walk.length_map,← Bool.eq_iff_iff,Nat.even_iff,p0] at h
  rw [Walk.length_map,← Bool.eq_iff_iff,Nat.even_iff,q1] at h'
  simp only [Nat.mul_zero,Nat.add_zero] at h
  simp only [Nat.mul_one] at h'
  rcases fixed with off|on
  · have h₀ := h.not.mpr (off u ul v vr)
    have h₁ := h'.not.mpr (off x xl y yr)
    omega
  · have h₀ := h.mpr (on u ul v vr)
    have h₁ := h'.mpr (on x xl y yr)
    omega

theorem dense_end_block_cycles {V W : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [Fintype W] [DecidableEq W] (B : SimpleGraph W) [DecidableRel B.Adj] (e : B ↪g G)
    {k m : ℕ} (hk : 7 ≤ k) (hm : 5 ≤ m) (mk : m<k) (odd : Odd k) {f : ℕ → V}
    (p : EarPolygon G 2 (2*m) f) (color : G.Coloring Bool) (fresh : ∀ w, e w ∉ vertexSet f (2*m))
    (two : IsTwoConn B) (b : W) (loss : W → ℕ)
    (deg : ∀ w ≠ b, k ≤ B.degree w + loss w) (cap : ∀ w ≠ b, loss w ≤ m-2)
    (direct : ∀ w ≠ b, 2 ≤ loss w → loss w = (G.neighborFinset (e w) ∩ (range (2*m)).image f).card)
    {u v : W} (ub : u ≠ b) (vb : v ≠ b) (uv : u ≠ v) (du : k-4 ≤ loss u) (dv : k-4 ≤ loss v)
    (rooted : RootedPathTheorem 5) : ∃ l ∈ G.cycleLengths, k ∣ l := by
  classical
  let C := (range (2*m)).image f
  let N := fun w => G.neighborFinset (e w) ∩ C
  let D := univ.filter (fun w => w ≠ b ∧ k-4 ≤ loss w)
  let T := D.filter (fun w => k-3 ≤ loss w)
  have memD (w : W) : w ∈ D ↔ w ≠ b ∧ k-4 ≤ loss w := by simp [D]
  have ud := (memD u).mpr ⟨ub,du⟩
  have vd := (memD v).mpr ⟨vb,dv⟩
  have big : 2 ≤ D.card := by
    have h := card_le_card (insert_subset ud (singleton_subset_iff.mpr vd))
    rwa [card_pair uv] at h
  have size := big.trans (card_le_univ D)
  have near : k=m+1 ∨ k=m+2 := by have := cap u ub; omega
  have dl (w : W) (wd : w ∈ D) : k-4 ≤ (N w).card := by
    obtain ⟨wb,h⟩ := (memD _).mp wd
    exact direct w wb (by omega) ▸ h
  have half (w : W) (wd : w ∈ D) : m ≤ 2*(N w).card := by have := dl w wd; omega
  have make (L R : Finset W) (lne : L.Nonempty) (rne : R.Nonempty) (union : L ∪ R=D)
      (twice : ∀ w ∈ T, w ∈ L ∧ w ∈ R) :
      ∃ a d, (d=1 ∨ d=2) ∧ ∀ i<4, ∃ u ∈ L, ∃ v ∈ R, ∃ q : B.Walk u v, q.IsPath ∧ q.length=a+d*i := by
    let P := fun c : Bool => if c then R else L
    have survive (w : W) : ∃ c, ∃ z ∈ P c, z ≠ w := by
      obtain ⟨z,zd,zw⟩ := exists_mem_ne big w
      rcases mem_union.mp (union ▸ zd) with h|h
      · exact ⟨false,z,h,zw⟩
      · exact ⟨true,z,h,zw⟩
    apply dense_port_paths B two size P (fun c => by cases c <;> assumption) survive b _ rooted
    intro w wb
    have d := deg w wb
    have c := cap w wb
    change 5 ≤ B.degree w + (if w ∈ L then 1 else 0) + (if w ∈ R then 1 else 0)
    by_cases three : k-3 ≤ loss w
    · have wd := (memD _).mpr ⟨wb,by omega⟩
      obtain ⟨l,r⟩ := twice w (mem_filter.mpr ⟨wd,three⟩)
      rw [if_pos l,if_pos r]
      omega
    by_cases four : k-4 ≤ loss w
    · have wd := (memD _).mpr ⟨wb,four⟩
      have pick : w ∈ L ∨ w ∈ R := mem_union.mp (union ▸ wd)
      rcases pick with l|r
      · rw [if_pos l]
        split_ifs <;> omega
      · rw [if_pos r]
        split_ifs <;> omega
    · split_ifs <;> omega
  by_cases has : T.Nonempty
  · obtain ⟨z,zt⟩ := has
    have zbig := (mem_filter.mp zt).2
    have zcap := cap z ((memD _).mp (mem_filter.mp zt).1).1
    have terminal : k=m+1 := by omega
    have tsub : T ⊆ D := filter_subset ..
    obtain ⟨a,d,ds,F⟩ := make D T ⟨u,ud⟩ ⟨z,zt⟩ (union_eq_left.mpr tsub) (fun _ ht => ⟨tsub ht,ht⟩)
    apply regular_port_run_cycles e hm near odd p color fresh ds (Or.inl terminal) F half (fun y yt => half y (tsub yt))
    intro x xd y yt _
    right
    have xdeg := dl x xd
    obtain ⟨yd,ly⟩ := mem_filter.mp yt
    have eq := direct y ((memD _).mp yd).1 (by omega)
    change loss y=(N y).card at eq
    change m < (N x).card+(N y).card
    omega
  have empty (L R : Finset W) (w : W) (wt : w ∈ T) : w ∈ L ∧ w ∈ R := (has ⟨w,wt⟩).elim
  by_cases terminal : k=m+1
  · obtain ⟨L,R,ln,rn,union,marks⟩ := port_partition D big N
    have lsub : L ⊆ D := union ▸ subset_union_left
    have rsub : R ⊆ D := union ▸ subset_union_right
    obtain ⟨a,d,ds,F⟩ := make L R ln rn union (empty L R)
    by_cases strict : 6 < m
    · apply regular_port_run_cycles e hm near odd p color fresh ds (Or.inl terminal) F
        (fun x h => half x (lsub h)) (fun y h => half y (rsub h))
      intro x xl y yr _
      right
      have := dl x (lsub xl)
      have := dl y (rsub yr)
      change m < (N x).card+(N y).card
      omega
    rcases marks with diff|same
    · exact regular_port_run_cycles e hm near odd p color fresh ds (Or.inl terminal) F
        (fun x h => half x (lsub h)) (fun y h => half y (rsub h)) (fun x xl y yr _ => Or.inl (diff x xl y yr))
    · obtain rfl : m=6 := by omega
      obtain rfl : k=7 := by omega
      have fixed (x : W) (xl : x ∈ L) (y : W) (yr : y ∈ R) : color (e x)=color (e y) := by
        have h := dl x (lsub xl)
        obtain ⟨t,tx⟩ := card_pos.mp (by omega : 0 < (N x).card)
        have ty : t ∈ N y := same x xl y yr ▸ tx
        have a := color.valid ((G.mem_neighborFinset _ _).mp (mem_inter.mp tx).1)
        have b := color.valid ((G.mem_neighborFinset _ _).mp (mem_inter.mp ty).1)
        revert a b
        generalize color (e x)=i
        generalize color (e y)=j
        generalize color t=c
        decide +revert
      obtain rfl := port_step_two e color ds F (Or.inr fixed)
      exact equal_six_port_run_cycles e p color fresh F (fun x h => dl x (lsub h)) same
  · obtain ⟨L,R,ln,rn,union,labels⟩ := port_partition D big (fun w => color (e w))
    have lsub : L ⊆ D := union ▸ subset_union_left
    have rsub : R ⊆ D := union ▸ subset_union_right
    obtain ⟨a,d,ds,F⟩ := make L R ln rn union (empty L R)
    have step := port_step_two e color ds F labels
    apply regular_port_run_cycles e hm near odd p color fresh ds (Or.inr step) F
      (fun x h => half x (lsub h)) (fun y h => half y (rsub h))
    intro x xl y yr _
    right
    have := dl x (lsub xl)
    have := dl y (rsub yr)
    change m < (N x).card+(N y).card
    omega

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanProgressions DeanWeak DeanSeparations DeanBlocks Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem bipartite_tetragonal_high_component {m k : ℕ} (hm : 5 ≤ m) (mk : m<k) (hk : 7 ≤ k)
    (odd : Odd k) (weak : IsWeak G k) (color : G.Coloring Bool) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f)
    (M : Finset V) (big : 2 ≤ M.card) (conn : (G.induce (M : Set V)).Connected) (r : V)
    (high : ∀ v ≠ r, k ≤ G.degree v) (paths : ∀ j, 5 ≤ j → RootedPathTheorem j) :
    let C := (range (2*m)).image f
    let R := (univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
    let X := C ∪ R
    let d := fun v => (G.neighborFinset v ∩ X).card
    Disjoint M X → (∀ v ∈ M, ∀ w ∉ M, G.Adj v w → w ∈ X) →
    (∀ v ∈ M, d v ≤ m-2) →
    (∀ v ∈ M, (∃ a ∈ R, G.Adj v a) → d v ≤ 1) →
    (∃ z ∈ M, 3 ≤ d z) →
    (∃ l ∈ G.cycleLengths, k ∣ l) := by
  classical
  let C := (range (2*m)).image f
  let R := (univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
  let X := C ∪ R
  let d := fun v => (G.neighborFinset v ∩ X).card
  change Disjoint M X → (∀ v ∈ M, ∀ w ∉ M, G.Adj v w → w ∈ X) →
    (∀ v ∈ M, d v ≤ m-2) → (∀ v ∈ M, (∃ a ∈ R, G.Adj v a) → d v ≤ 1) →
    (∃ z ∈ M, 3 ≤ d z) → _
  intro sep boundary cap one large
  have dis := Finset.disjoint_coe.mpr sep
  have memC (v : V) : v ∈ C ↔ v ∈ vertexSet f (2*m) := by simp [C,vertexSet]
  have cX (j : ℕ) (hj : j<2*m) : f j ∈ X := mem_union_left _ ((memC _).mpr ⟨j,hj,rfl⟩)
  have sp : Disjoint (M : Set V) (vertexSet f (2*m)) := Set.disjoint_left.mpr
    (fun a am ac => Finset.disjoint_left.mp sep am (mem_union_left _ ((memC _).mpr ac)))
  have two := two_connected G weak
  obtain ⟨w,wm,wr⟩ := exists_mem_ne big r
  let sees := fun v : V => ∃ a ∈ R, G.Adj v a
  have only (v : V) (h : ¬ sees v) : (G.neighborFinset v ∩ C).card = d v := by
    apply congrArg Finset.card
    ext a
    simp only [X,mem_inter,mem_union]
    exact ⟨fun h => ⟨h.1,Or.inl h.2⟩,fun t => ⟨t.1,t.2.resolve_right
      (fun ar => h ⟨a,ar,(G.mem_neighborFinset _ _).mp t.1⟩)⟩⟩
  have outcome := component_pivot_or_dense_end_block G X (f 0) (cX 0 (by omega)) two
    (k := k) (L := m-2) (by omega) r high M conn dis boundary ⟨w,wm,wr⟩ (fun t tm _ => cap t tm)
    5 (by omega) (∃ z ∈ G.cycleLengths, k ∣ z) (by
      intro W _ _ B _ e b bt inside degree lim u v ub vb uv hu hv
      apply dense_end_block_cycles B e hk hm mk odd p color (fun w => Set.disjoint_left.mp sp (inside w))
        bt b (fun w => d (e w)) degree lim _ ub vb uv (by change k-5 < d (e u) at hu; omega)
          (by change k-5 < d (e v) at hv; omega) (paths 5 le_rfl)
      intro w _ density
      apply (only (e w) _).symm
      intro h
      have bound := one (e w) (inside w) h
      change 2 ≤ d (e w) at density
      omega)
  rcases outcome with doneCase|⟨u,um,_,du,F⟩
  · exact doneCase
  change 1 ≤ d u at du
  obtain ⟨w,wm,wu⟩ := exists_mem_ne big u
  obtain ⟨v,vs,maxv⟩ := exists_max_image (M.erase u) d ⟨w,mem_erase.mpr ⟨wu,wm⟩⟩
  obtain ⟨vu,vm⟩ := mem_erase.mp vs
  obtain ⟨a,ha⟩ := card_pos.mp du
  obtain ⟨ua,ax⟩ := mem_inter.mp ha
  have ao : a ∉ M := fun h => Finset.disjoint_left.mp sep h ax
  have twoOut : ∃ b ∉ M, b ≠ a := by
    by_cases e : f 0=a
    · exact ⟨f 1,fun h => Finset.disjoint_left.mp sep h (cX 1 (by omega)),fun h =>
        (p.boundary.step 0 (by omega)).ne (e.trans h.symm)⟩
    · exact ⟨f 0,fun h => Finset.disjoint_left.mp sep h (cX 0 (by omega)),e⟩
  obtain ⟨t,tm,_,_,b,bm,tu,_,_,tb⟩ := disjoint_attachment_edges two M um ao
    ((G.mem_neighborFinset _ _).mp ua) ⟨w,wm,wu⟩ twoOut
  have dv : 1 ≤ d v := (card_pos.mpr ⟨b,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr tb,boundary _ tm _ bm tb⟩⟩ :
    0 < d t).trans_le (maxv t (mem_erase.mpr ⟨tu,tm⟩))
  let s := min (d v) (d u)
  have pos : 1 ≤ s := le_min dv du
  have su : s ≤ d u := Nat.min_le_right .. 
  have sv : s ≤ d v := Nat.min_le_left ..
  have room : s+2 ≤ m := by have := cap u um; omega
  have top : 3 ≤ d u ∨ 3 ≤ d v := by
    obtain ⟨z,zm,dz⟩ := large
    by_cases eq : z=u
    · exact Or.inl (eq ▸ dz)
    · exact Or.inr (dz.trans (maxv z (mem_erase.mpr ⟨eq,zm⟩)))
  have ext : Admissible (Through G u v (M : Set V)) (k-s-1) :=
    F v vm vu.symm (d v) (fun w wm wu _ _ => maxv w (mem_erase.mpr ⟨wu,wm⟩)) (paths _ (Nat.le_max_left ..))
  have simple {w : V} (dm : 1 ≤ d w) (off : ¬ sees w) : ∃ x ∈ C, G.Adj w x := by
    obtain ⟨x,hx⟩ := card_pos.mp ((only w off) ▸ dm)
    exact ⟨x,(mem_inter.mp hx).2,(G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1⟩
  have short (b : s ≤ 2) : Admissible (Through G u v (M : Set V)) (k-3) := by
    obtain ⟨a,d,step,E⟩ := ext
    exact ⟨a,d,step,fun i hi => E i (by omega)⟩
  have rc {b : V} (br : b ∈ R) : b ∉ C := (mem_sdiff.mp (mem_filter.mp br).1).2
  by_cases ur : sees u
  · obtain ⟨b,br,ub⟩ := ur
    have d1 := one u um ⟨b,br,ub⟩
    have off : ¬ sees v := fun h => by have := one v vm h; omega
    obtain ⟨a,ac,va⟩ := simple dv off
    exact bipartite_tetragonal_heavy_ends hm hk odd color p (x := b) (y := a) um vm vu.symm
      (fun eq => rc br (eq ▸ ac)) ub va (short (by omega)) dis
      (mem_union_right _ br) (mem_union_left _ ac) (Or.inl br)
  by_cases vr : sees v
  · obtain ⟨b,br,vb⟩ := vr
    have d1 := one v vm ⟨b,br,vb⟩
    obtain ⟨a,ac,ua⟩ := simple du ur
    exact bipartite_tetragonal_heavy_ends hm hk odd color p (x := a) (y := b) um vm vu.symm
      (fun eq => rc br (eq ▸ ac)) ua vb (short (by omega)) dis
      (mem_union_left _ ac) (mem_union_right _ br) (Or.inr br)
  rcases top with bigU|bigV
  · have rev : Admissible (Through G v u (M : Set V)) (k-s-1) := by
      obtain ⟨a,d,step,E⟩ := ext
      refine ⟨a,d,step,fun i hi => ?_⟩
      obtain ⟨q,hq,lq,S⟩ := E i hi
      refine ⟨q.reverse,hq.reverse,by simpa using lq,fun w hw => ?_⟩
      rcases S w (by simpa using hw) with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    exact bipartite_tetragonal_high_pair odd mk pos room color p vu sp vm um
      ((only v vr) ▸ sv) ((only u ur) ▸ bigU) rev
  · exact bipartite_tetragonal_high_pair odd mk pos room color p vu.symm sp um vm
      ((only u ur) ▸ su) ((only v vr) ▸ bigV) ext

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations DeanWeak

theorem odd_bipartite_core_requires_attachment (rooted : ∀ j, 5 ≤ j → RootedPathTheorem j)
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k m : ℕ} (hk : 7 ≤ k) (ho : Odd k) (weak : IsWeak G k) (color : G.Coloring Bool)
    (hm : 3 ≤ m) (mk : m < k) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f)
    (miss : ¬ ∃ z ∈ G.cycleLengths, k ∣ z) :
    ∃ v ∉ vertexSet f (2*m), k ≤ G.degree v ∧ min 2 (m-2) <
      (G.neighborFinset v ∩ (Finset.range (2*m)).image f).card := by
  classical
  obtain ⟨r,high⟩ := second_degree G weak
  by_contra! limited
  apply miss
  apply bipartite_tetragonal_core_except (Or.inl hk) ho hm mk
    (fun j hj => rooted j hj) (L := min 2 (m-2))
    (by omega) (by omega) (by omega) weak color p r high (Or.inr (by omega))
  intro v vo vr
  exact limited v vo (high v vr)

theorem odd_optimal_core_exterior_alternatives (rooted : ∀ j, 5 ≤ j → RootedPathTheorem j)
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k m : ℕ} (hk : 7 ≤ k) (ho : Odd k) (weak : IsWeak G k) (color : G.Coloring Bool)
    (hm : 3 ≤ m) (mk : m<k) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f)
    (maximum : ∀ g, ¬ EarPolygon G 2 (2*m+2) g) (miss : ¬ ∃ z ∈ G.cycleLengths, k ∣ z) :
    let C := (Finset.range (2*m)).image f
    let R := (Finset.univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
    (∃ v ∉ C ∪ R, k ≤ G.degree v ∧ 3 ≤ (G.neighborFinset v ∩ C).card) ∨
    (∃ u ∈ R, k ≤ G.degree u ∧ ∃ w ∉ C ∪ R, G.Adj u w) := by
  classical
  let C := (Finset.range (2*m)).image f
  let R := (Finset.univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
  have memC (v : V) : v ∈ C ↔ v ∈ vertexSet f (2*m) := by simp [C,vertexSet]
  have memR (v : V) : v ∈ R ↔ v ∉ C ∧ m-1 ≤ (G.neighborFinset v ∩ C).card := by simp [R]
  change (∃ v ∉ C ∪ R, k ≤ G.degree v ∧ 3 ≤ (G.neighborFinset v ∩ C).card) ∨
    (∃ u ∈ R, k ≤ G.degree u ∧ ∃ w ∉ C ∪ R, G.Adj u w)
  obtain ⟨u,uo,deg,loss⟩ := odd_bipartite_core_requires_attachment rooted hk ho weak color hm mk p miss
  change min 2 (m-2) < (G.neighborFinset u ∩ C).card at loss
  have uc : u ∉ C := fun c => uo ((memC _).mp c)
  by_cases heavy : u ∈ R
  · right
    have outside : ∃ w ∉ C, G.Adj u w := by
      by_contra! none
      have sub : G.neighborFinset u ⊆ G.neighborFinset u ∩ C := by
        intro w hw
        exact Finset.mem_inter.mpr ⟨hw,by by_contra wo; exact none w wo ((G.mem_neighborFinset _ _).mp hw)⟩
      have b := (Finset.card_le_card sub).trans (tetragonal_neighbor_bound p.boundary color u)
      rw [card_neighborFinset_eq_degree] at b
      omega
    obtain ⟨w,wc,e⟩ := outside
    have no := no_core_neighbors_beside_heavy hm p color maximum uo (fun h => wc ((memC _).mpr h)) e ((memR _).mp heavy).2
    have wr : w ∉ R := by
      intro h
      have bound := ((memR _).mp h).2
      obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset w ∩ C).card)
      obtain ⟨edge,c⟩ := Finset.mem_inter.mp hz
      obtain ⟨i,hi,rfl⟩ := (memC _).mp c
      exact no _ hi ((G.mem_neighborFinset _ _).mp edge)
    exact ⟨u,heavy,deg,w,by simpa using And.intro wc wr,e⟩
  · left
    have b : ¬ m-1 ≤ (G.neighborFinset u ∩ C).card := fun h => heavy ((memR _).mpr ⟨uc,h⟩)
    exact ⟨u,by simpa using And.intro uc heavy,deg,by omega⟩

private theorem no_large_optimal_core_counterexample (rooted : ∀ j, 5 ≤ j → RootedPathTheorem j)
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k m : ℕ} (hk : 7 ≤ k) (ho : Odd k) (weak : IsWeak G k) (color : G.Coloring Bool)
    (hm : 5 ≤ m) (mk : m<k) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f)
    (maximum : ∀ g, ¬ EarPolygon G 2 (2*m+2) g) (miss : ¬ ∃ z ∈ G.cycleLengths, k ∣ z) :
    False := by
  classical
  let C := (Finset.range (2*m)).image f
  let R := (Finset.univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
  let X := C ∪ R
  let U := Finset.univ \ X
  have paths (j : ℕ) (hj : 5 ≤ j) : RootedPathTheorem j := rooted j hj
  have memU (v : V) : v ∈ U ↔ v ∉ X := by simp [U]
  obtain ⟨one,cap⟩ := tetragonal_enlarged_core_bounds (by omega : 3 ≤ m) p color maximum
  have ord := p.order_le
  have two := two_connected G weak
  have minimum (w : V) : 2 ≤ G.degree w := two_le_degree (by omega) two w
  have select : ∃ w ∉ X, (3 ≤ (G.neighborFinset w ∩ X).card ∧ k ≤ G.degree w) ∨
      (∃ a ∈ R, G.Adj a w) := by
    rcases odd_optimal_core_exterior_alternatives rooted hk ho weak color (by omega) mk p maximum miss with
      ⟨w,wo,d,loss⟩|⟨a,ar,_,w,wo,aw⟩
    · exact ⟨w,wo,Or.inl ⟨loss.trans (Finset.card_le_card (Finset.inter_subset_inter_left
        (show C ⊆ X from Finset.subset_union_left))),d⟩⟩
    · exact ⟨w,wo,Or.inr ⟨a,ar,aw⟩⟩
  obtain ⟨w,wo,kind⟩ := select
  have wu := (memU _).mpr wo
  let M := DeanBlocks.compIn G U w
  have wm : w ∈ M := DeanBlocks.self_mem_compIn wu
  have out (v : V) (vm : v ∈ M) : v ∉ X := (memU _).mp (DeanBlocks.compIn_subset vm)
  have bd (v : V) (vm : v ∈ M) (y : V) (ym : y ∉ M) (e : G.Adj v y) : y ∈ X :=
    by by_contra yo; exact DeanBlocks.compIn_no_edge_out vm ((memU _).mpr yo) ym e
  have big : 2 ≤ M.card := by
    by_contra! tiny
    have sub : G.neighborFinset w ⊆ G.neighborFinset w ∩ X := by
      intro y hy
      have e := (G.mem_neighborFinset _ _).mp hy
      exact Finset.mem_inter.mpr ⟨hy,bd w wm y (fun ym => e.ne (Finset.card_le_one.mp (by omega) _ wm _ ym)) e⟩
    have b := Finset.card_le_card sub
    rw [card_neighborFinset_eq_degree] at b
    rcases kind with ⟨_,deg⟩|⟨a,ar,aw⟩
    · have h : (G.neighborFinset w ∩ X).card ≤ m-2 := cap w wo
      omega
    · have h : (G.neighborFinset w ∩ X).card ≤ 1 := one a ar w (fun c => wo (Finset.mem_union_left _ c)) aw
      have := minimum w
      omega
  obtain ⟨r,high⟩ := second_degree G weak
  have con := DeanBlocks.connected_induce_compIn (G := G) wu
  have sep : Disjoint M X := Finset.disjoint_left.mpr out
  have highLoss : ∃ z ∈ M, 3 ≤ (G.neighborFinset z ∩ X).card := by
    by_contra! low
    rcases kind with ⟨h,_⟩|⟨a,ar,aw⟩
    · have := low w wm
      omega
    · apply miss (bipartite_tetragonal_component_meeting_heavy hm hk ho paths weak color p maximum M r high
        big con sep bd (fun v vm _ => by have := low v vm; change (G.neighborFinset v ∩ X).card ≤ 2; omega)
        ⟨w,wm,a,ar,aw.symm⟩)
  have result := bipartite_tetragonal_high_component hm mk hk ho weak color p M big con r high paths
    sep bd (fun v vm => cap v (out v vm)) (fun v vm ⟨a,ar,va⟩ =>
      one a ar v (fun c => out v vm (Finset.mem_union_left _ c)) va.symm) highLoss
  exact miss result

theorem bipartite_square_remainder_of_rooted
    (rooted : ∀ j, 5 ≤ j → RootedPathTheorem j) :
    ∀ k, 7 ≤ k → Odd k → ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsWeak G k → G.Coloring Bool → (∃ f, EarPolygon G 2 6 f) → ∃ n ∈ G.cycleLengths, k ∣ n := by
  intro k hk ho V _ _ G _ weak color six
  classical
  obtain ⟨seed,seedP⟩ := six
  let E (m : ℕ) := ∃ f, EarPolygon G 2 (2*m) f
  have base : E 3 := ⟨seed,seedP⟩
  let m := Nat.findGreatest E k
  have hm : 3 ≤ m := Nat.le_findGreatest (P := E) (by omega) base
  obtain ⟨f,p⟩ := (Nat.findGreatest_spec (P := E) (by omega : 3 ≤ k) base : E m)
  by_contra miss
  have mk : m<k := by
    by_contra! large
    exact miss ⟨2*k,p.contains_cycle (Or.inr rfl) (by omega) (by omega) (by omega),by simp⟩
  have maximum (g : ℕ → V) (q : EarPolygon G 2 (2*m+2) g) : False := by
    have larger : E (m+1) := ⟨g,(show 2*m+2=2*(m+1) by omega) ▸ q⟩
    have b : m+1 ≤ m := Nat.le_findGreatest (P := E) (by omega : m+1 ≤ k) larger
    omega
  by_cases big : 5 ≤ m
  · exact no_large_optimal_core_counterexample rooted hk ho weak color big mk p maximum miss
  rcases odd_optimal_core_exterior_alternatives rooted hk ho weak color hm mk p maximum miss with
    ⟨v,vo,_,degree⟩|⟨z,zr,_,w,wo,zw⟩
  · let C := (Finset.range (2*m)).image f
    have vc : v ∉ C := fun h => vo (Finset.mem_union_left _ h)
    have h : ¬ m-1 ≤ (G.neighborFinset v ∩ C).card := fun h =>
      vo (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,vc⟩,h⟩))
    change 3 ≤ (G.neighborFinset v ∩ C).card at degree
    omega
  · exact miss (small_optimal_tetragonal_core hk ho hm (by omega)
      (fun j hj => rooted j hj) weak color p maximum zr wo zw)

theorem odd_weak_triangle_of_rooted
    (rooted : ∀ j, 5 ≤ j → RootedPathTheorem j)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 7 ≤ k) (ho : Odd k) (weak : IsWeak G k)
    (triangle : 3 ∈ G.cycleLengths) : ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  have paths (j : ℕ) (hj : 5 ≤ j) : RootedPathTheorem j := rooted j hj
  have four : 4 ≤ Fintype.card V := by
    rcases weak with ⟨h,_⟩|⟨z,x,y,_,_,h,_⟩
    · exact h.1
    · exact h.1.trans (Fintype.card_le_of_injective (fun w : Without z => w.val) Subtype.val_injective)
  obtain ⟨r,high⟩ := second_degree G weak
  obtain ⟨v,_,vr⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {r}) (t := Finset.univ) (by simp; omega)
  have dg := high v (by simpa using vr)
  have size := G.degree_lt_card_verts v
  by_contra miss
  obtain ⟨n,f,p,hn,nk,maximum⟩ := trigonal_core_of_no_divisible (by omega : 3 ≤ k) triangle miss
  by_cases little : n<5
  · exact miss (weak_triangle_no_five hk paths weak (by omega) triangle
      (fun g h => by have := maximum _ g h; omega))
  have parity := Nat.odd_iff.mp ho
  by_cases reduced : 5 ≤ k-n/2 ∨ ∀ w ∉ vertexSet f n, w ≠ r →
    (G.neighborFinset w ∩ (Finset.range n).image f).card ≤ k-5
  · exact miss (weak_trigonal_large_core hk p (by omega) nk
      (fun g h => by have := maximum _ g h; omega) paths r high (two_connected G weak) reduced ho)
  · push Not at reduced
    obtain ⟨cut,w,fresh,wr,many⟩ := reduced
    obtain rfl : k=7 := by omega
    obtain rfl : n=6 := by omega
    have eq : ((Finset.range 6).filter (fun i => G.Adj w (f i))).image f =
        G.neighborFinset w ∩ (Finset.range 6).image f := by
      ext v
      simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_inter,mem_neighborFinset]
      constructor
      · rintro ⟨i,⟨hi,e⟩,rfl⟩
        exact ⟨e,i,hi,rfl⟩
      · rintro ⟨e,i,hi,rfl⟩
        exact ⟨i,⟨hi,e⟩,rfl⟩
    have b := maximal_trigonal_neighbors p (fun g h => by have := maximum _ g h; omega) fresh
    have le := Finset.card_image_le (f := f) (s := (Finset.range 6).filter (fun i => G.Adj w (f i)))
    rw [eq] at le
    exact miss (weak_six_saturated p (fun g h => by have := maximum _ g h; omega)
      paths r high (two_connected G weak) fresh wr (by omega))

theorem odd_nonbipartite_weak_of_rooted
    (rooted : ∀ j, 5 ≤ j → RootedPathTheorem j)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 7 ≤ k) (ho : Odd k) (weak : IsWeak G k) (nonbip : ¬ Nonempty (G.Coloring Bool)) :
    ∃ m ∈ G.cycleLengths, k ∣ m := by
  by_cases triangle : 3 ∈ G.cycleLengths
  · exact odd_weak_triangle_of_rooted rooted G hk ho weak triangle
  have two := two_connected G weak
  rcases coloring_or_odd_cycle two.1 with bip|⟨x,p,hp,odd⟩
  · exact (nonbip bip).elim
  obtain ⟨r,high⟩ := second_degree G weak
  have size : 3 ≤ Fintype.card V := by
    rcases weak with ⟨h,_⟩|⟨z,a,b,_,_,h,_⟩
    · exact (by decide : 3 ≤ 4).trans h.1
    · exact (by decide : 3 ≤ 4).trans (h.1.trans (Fintype.card_le_of_injective (fun w : Without z => w.val) Subtype.val_injective))
  apply divisible_of_odd_admissible ho
  exact DeanShortest.triangle_free_odd_degree_two hk ⟨p.length,⟨x,p,hp,rfl⟩,odd⟩ triangle
    (fun j _ hj => rooted (k-j) (by omega)) r (two_le_degree size two r) high two

theorem odd_weak_from_paths
    (paths : ∀ j, 5 ≤ j → RootedPathTheorem j)
    {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 7 ≤ k) (ho : Odd k)
    (G : SimpleGraph V) [DecidableRel G.Adj] (weak : IsWeak G k) :
    ∃ n ∈ G.cycleLengths, k ∣ n := by
  classical
  by_cases bip : Nonempty (G.Coloring Bool)
  · obtain ⟨color⟩ := bip
    by_cases square : 4 ∈ G.cycleLengths
    · by_cases six : ∃ f, EarPolygon G 2 6 f
      · exact bipartite_square_remainder_of_rooted paths k hk ho G weak color six
      · exact odd_weak_square_no_six hk ho (paths _ (by omega)) weak color square
          (fun f p => six ⟨f,p⟩)
    obtain ⟨r,high⟩ := second_degree G weak
    have two := two_connected G weak
    have four : 4 ≤ Fintype.card V := by
      rcases weak with ⟨h,_⟩|⟨z,x,y,_,_,h,_⟩
      · exact h.1
      · exact h.1.trans (Fintype.card_le_of_injective (fun w : Without z => w.val) Subtype.val_injective)
    exact divisible_of_odd_admissible ho (DeanShortest.admissible_square_free_degree_two G color
      square hk (paths _ (by omega)) r high (two_le_degree (by omega) two) two)
  · exact odd_nonbipartite_weak_of_rooted paths G hk ho weak bip

end DeanReduction

open SimpleGraph DeanSeparations DeanProgressions

private theorem edge_bridge {V : Type} (H : SimpleGraph V) {x y : V} (xy : x ≠ y) :
    H ⊔ SimpleGraph.fromEdgeSet {s(x, y)} = addEdge H x y := by
  ext a b
  change (H.Adj a b ∨ (SimpleGraph.edge x y).Adj a b) ↔
    H.Adj a b ∨ (x ≠ y ∧ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)))
  rw [SimpleGraph.edge_adj]
  grind

theorem OMA.solution : OMA.R_Arxiv_2605_02731_dean_conjecture_R1_H3_R1.H4 := by
  intro h
  have paths (k : ℕ) (hk : 5 ≤ k) : RootedPathTheorem k := by
    intro V _ _ H _ x y xy sz con cut high
    rw [← edge_bridge H xy] at con cut
    obtain ⟨a,d,hd,run⟩ := h k hk H x y xy sz con cut high
    refine ⟨a,d,hd,fun i hi => ?_⟩
    obtain ⟨p,hp,len⟩ := run i hi
    exact ⟨p,hp,len,by simp⟩
  apply DeanReduction.odd_target_of_weak (fun k hk _ => paths k (by omega))
  intro V _ _ k hk ho G _ hw
  exact DeanReduction.odd_weak_from_paths paths hk ho G hw
