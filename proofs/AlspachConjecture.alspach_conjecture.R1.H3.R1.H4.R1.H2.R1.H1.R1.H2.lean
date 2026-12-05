import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H2_R1_H1_R1

/-! Checked decompositions for orders 17 and 18. -/

/- CycleAssembly -/
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def liftCycle (f : G →g H) (hf : Function.Injective f) (c : Cycle G) : Cycle H where
  base := f c.base
  walk := c.walk.map f
  isCycle := (Walk.isCycle_map_iff_of_injective hf).mpr c.isCycle

theorem lengths_lift (f : G →g H) (hf : Function.Injective f) (C : Multiset (Cycle G)) :
    lengths (C.map (liftCycle f hf)) = lengths C := by
  unfold lengths
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun c _ => Walk.length_map f c.walk

open Classical in
noncomputable def coverage (C : Multiset (Cycle G)) (e : Sym2 V) : ℕ :=
  (C.filter fun c => e ∈ c.edges).card

theorem change_decomposition_instances {f₁ f₂ : Fintype V} {d₁ d₂ : DecidableEq V}
    {r₁ r₂ : DecidableRel G.Adj} {C : Multiset (Cycle G)}
    (h : @IsCycleDecomposition V f₁ d₁ G r₁ C) : @IsCycleDecomposition V f₂ d₂ G r₂ C := by
  have hf : f₂ = f₁ := Subsingleton.elim _ _
  have hd : d₂ = d₁ := Subsingleton.elim _ _
  have hr : r₂ = r₁ := Subsingleton.elim _ _
  subst f₂ d₂ r₂
  exact h

theorem decomposition_iff_coverage [Fintype V] [dv : DecidableEq V] [DecidableRel G.Adj]
    (C : Multiset (Cycle G)) : IsCycleDecomposition G C ↔
      ∀ e ∈ G.edgeFinset, coverage C e = 1 := by
  have h : dv = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst dv
  rfl

open Classical in
theorem coverage_cons (c : Cycle G) (C : Multiset (Cycle G)) (e : Sym2 V) :
    coverage (c ::ₘ C) e = (if e ∈ c.edges then 1 else 0) + coverage C e := by
  classical
  by_cases h : e ∈ c.edges <;> simp [coverage, h, Nat.add_comm]

theorem coverage_add (C D : Multiset (Cycle G)) (e : Sym2 V) :
    coverage (C+D) e = coverage C e + coverage D e := by
  classical simp [coverage]

theorem coverage_lift [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (f : G →g H) (hf : Function.Injective f) {C : Multiset (Cycle G)}
    (hC : IsCycleDecomposition G C) (e : Sym2 W) :
    coverage (C.map (liftCycle f hf)) e =
      (open Classical in if ∃ d ∈ G.edgeSet, d.map f = e then 1 else 0) := by
  classical
  rw [coverage, Multiset.filter_map, Multiset.card_map]
  split_ifs with he
  · obtain ⟨d, hd, rfl⟩ := he
    convert hC d (mem_edgeFinset.mpr hd) using 2
    apply Multiset.filter_congr
    intro c _
    simp [Cycle.edges, liftCycle, Walk.edges_map, Sym2.map.injective hf]
  · suffices h : (C.filter ((fun c => e ∈ c.edges) ∘ liftCycle f hf)) = 0 by rw [h]; rfl
    apply Multiset.filter_eq_nil.mpr
    intro c _ hc
    change e ∈ (c.walk.map f).edges at hc
    rw [Walk.edges_map, List.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    exact he ⟨d, c.walk.edges_subset_edgeSet hd, rfl⟩

open Classical in
noncomputable def indexedFamily {ι : Type*} [Fintype ι] (f : ι → Cycle G) :
    Multiset (Cycle G) := Finset.univ.val.map f

open Classical in
theorem coverage_indexed {ι : Type*} [Fintype ι] (f : ι → Cycle G) (e : Sym2 V) :
    coverage (indexedFamily f) e = (Finset.univ.filter (fun i => e ∈ (f i).edges)).card := by
  simp [coverage, indexedFamily, Multiset.filter_map, Finset.card]

theorem lengths_indexed {ι : Type*} [Fintype ι] (f : ι → Cycle G) {k : ℕ}
    (h : ∀ i, (f i).length = k) :
    lengths (indexedFamily f) = Multiset.replicate (Fintype.card ι) k := by
  classical
  simp [lengths, indexedFamily, Multiset.map_map, h]

open Classical in
theorem transport_decomposition [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] (r : V ≃ W)
    (hr : ∀ x y, G.Adj x y ↔ H.Adj (r x) (r y))
    {a : Multiset ℕ} {C : Multiset (Cycle G)} (hc : IsCycleDecomposition G C)
    (hl : lengths C = a) :
    ∃ D : Multiset (Cycle H), IsCycleDecomposition H D ∧ lengths D = a := by
  classical
  let f : G →g H := ⟨r, fun {x y} h => (hr x y).mp h⟩
  refine ⟨C.map (liftCycle f r.injective), ?_, (lengths_lift ..).trans hl⟩
  apply (decomposition_iff_coverage _).mpr
  intro e he
  rw [coverage_lift f r.injective hc, if_pos]
  induction e using Sym2.ind with
  | h x y =>
    refine ⟨s(r.symm x,r.symm y), (hr _ _).mpr ?_, ?_⟩
    · simpa using (mem_edgeFinset.mp he : H.Adj x y)
    · change s(r (r.symm x), r (r.symm y)) = _
      simp

end BHP
end

/- Certificates -/
section
namespace BHP.Certificate
open SimpleGraph AlspachConjecture
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def walkTo (base : V) : (u : V) → List V → Option (G.Walk u base)
  | u, [] => if h : G.Adj u base then some (.cons h .nil) else none
  | u, v :: vs => if h : G.Adj u v then (walkTo base v vs).map (.cons h) else none

def readCycle : List V → Option (Cycle G)
  | [] => none
  | u :: vs => do
    let w ← walkTo G u u vs
    if h : w.edges.Nodup ∧ 0 < w.length ∧ w.support.tail.Nodup then
      return ⟨u,w,(Walk.isCycle_def w).mpr ⟨⟨h.1⟩,fun eq => by simp [eq] at h,h.2.2⟩⟩
    else none

def family (rows : List (List V)) : Multiset (Cycle G) := ↑(rows.filterMap (readCycle G))

def Covers (C : Multiset (Cycle G)) : Prop :=
  ∀ x y : V, G.Adj x y → (C.filter fun c => s(x,y) ∈ c.edges).card = 1

instance [Fintype V] (C : Multiset (Cycle G)) : Decidable (Covers G C) :=
  inferInstanceAs (Decidable (∀ x y : V, G.Adj x y → (C.filter fun c => s(x,y) ∈ c.edges).card = 1))

theorem decompose [Fintype V] {C : Multiset (Cycle G)} (hc : Covers G C) :
    IsCycleDecomposition G C := by
  intro e
  induction e using Sym2.ind with
  | h x y => exact fun he => hc x y (mem_edgeFinset.mp he)

end BHP.Certificate
end

/- Ancestor -/
section
namespace BHP
open SimpleGraph AlspachConjecture

def edgeBudget (n : ℕ) := if Odd n then n.choose 2 else n.choose 2 - n / 2

open Classical in
def Realizes (n : ℕ) (a : Multiset ℕ) : Prop :=
  (Odd n → ∃ C : Multiset (Cycle (completeGraph (Fin n))),
    IsCycleDecomposition _ C ∧ lengths C = a) ∧
  (Even n → ∀ I : (completeGraph (Fin n)).Subgraph, I.IsPerfectMatching →
    ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      IsCycleDecomposition _ C ∧ lengths C = a)

def AlspachHolds (n : ℕ) : Prop :=
  ∀ a : Multiset ℕ, (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) → a.sum = edgeBudget n → Realizes n a

structure IsAncestorList (n : ℕ) (a : Multiset ℕ) : Prop where
  bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n
  total : a.sum = edgeBudget n
  middle : (a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1
  fives_fours : 3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n
  fives_threes : 2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n
  mixed : 1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n
  four_gap : 1 ≤ a.count 4 → ∀ x, n ≤ x + 2 → x < n → a.count x = 0
  five_gap : 1 ≤ a.count 5 → ∀ x, n ≤ x + 4 → x < n → a.count x = 0

def middleSum (n : ℕ) (a : Multiset ℕ) :=
  (a.filter (fun x => 6 ≤ x ∧ x < n)).sum

theorem sum_by_length {n : ℕ} (hn : 6 ≤ n) (a : Multiset ℕ)
    (hb : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n) :
    a.sum = 3*a.count 3 + 4*a.count 4 + 5*a.count 5 + middleSum n a + n*a.count n := by
  induction a using Multiset.induction_on with
  | empty => simp [middleSum]
  | cons x a ih =>
    have h := hb x (by simp)
    have hsum := ih (fun y hy => hb y (by simp [hy]))
    simp only [Multiset.sum_cons, middleSum, Multiset.filter_cons,
      Multiset.count_cons] at *
    split_ifs <;> simp_all only [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_zero, Nat.zero_add, Nat.mul_add, Nat.mul_one,
      Nat.add_zero] <;> omega

theorem middleSum_le {n : ℕ} {a : Multiset ℕ} (ha : IsAncestorList n a)
    {d : ℕ} (hd : ∀ x ∈ a, 6 ≤ x → x < n → x ≤ d) : middleSum n a ≤ d := by
  let s := a.filter (fun x => 6 ≤ x ∧ x < n)
  have hs : s.card ≤ 1 := ha.middle
  change s.sum ≤ d
  rcases Nat.eq_zero_or_pos s.card with h | h
  · simp [Multiset.card_eq_zero.mp h]
  · obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
    have hm : x ∈ s := by simp [hx]
    obtain ⟨hm, hl, hu⟩ := Multiset.mem_filter.mp hm
    simpa [hx] using hd x hm hl hu

end BHP
end

/- SmallishShape -/
section
namespace BHP

def shape (n t f p k : ℕ) : Multiset ℕ :=
  Multiset.replicate t 3 + Multiset.replicate f 4 + Multiset.replicate p 5 +
    (if k = 0 then 0 else {k}) + {n}

theorem one_ham_shape {n : ℕ} (hn : 15 ≤ n) {a : Multiset ℕ}
    (ha : IsAncestorList n a) (hh : a.count n = 1) :
    ∃ k, (k = 0 ∨ 6 ≤ k ∧ k < n ∧ k ∈ a) ∧
      a = shape n (a.count 3) (a.count 4) (a.count 5) k := by
  let s := a.filter (fun x => 6 ≤ x ∧ x < n)
  have hs : s.card ≤ 1 := ha.middle
  have hshape : a = Multiset.replicate (a.count 3) 3 + Multiset.replicate (a.count 4) 4 +
      Multiset.replicate (a.count 5) 5 + s + {n} := by
    ext x
    simp only [s, Multiset.count_add, Multiset.count_replicate, Multiset.count_filter,
      Multiset.count_singleton]
    have hb := ha.bounds x
    by_cases hm : x ∈ a
    · have h := hb hm
      split_ifs <;> simp_all <;> omega
    · have hz := Multiset.count_eq_zero.mpr hm
      split_ifs <;> simp_all
  rcases Nat.eq_zero_or_pos s.card with h | h
  · exact ⟨0,Or.inl rfl,by simpa [shape,Multiset.card_eq_zero.mp h] using hshape⟩
  · obtain ⟨k,hk⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
    have hmem : k ∈ s := by simp [hk]
    obtain ⟨hm,hl,hu⟩ := Multiset.mem_filter.mp hmem
    exact ⟨k,Or.inr ⟨hl,hu,hm⟩,by simpa [shape,hk,show k ≠ 0 by omega] using hshape⟩

theorem triangles_and_one_length {n : ℕ} (hn : 15 ≤ n) {a : Multiset ℕ}
    (ha : IsAncestorList n a) (hh : a.count n = 1) (ht : 2 ≤ a.count 3)
    (hf : a.count 4 = 0) (hp : a.count 5 = 0) :
    ∃ t k, 0 < t ∧ 3 ≤ k ∧ k < n ∧ a = Multiset.replicate t 3 + {k} + {n} := by
  obtain ⟨k,hk,he⟩ := one_ham_shape hn ha hh
  rcases hk with rfl|⟨hl,hu,_⟩
  · refine ⟨a.count 3 - 1,3,by omega,by decide,by omega,?_⟩
    have hc : Multiset.replicate (a.count 3) 3 = Multiset.replicate (a.count 3-1) 3 + {3} := by
      rw [← Multiset.replicate_one (a := 3), ← Multiset.replicate_add]
      congr 1
      omega
    simpa [shape,hf,hp,hc] using he
  · exact ⟨a.count 3,k,by omega,by omega,hu,by simpa [shape,hf,hp,show k ≠ 0 by omega] using he⟩

end BHP
end

/- MatchingCoordinates -/
section
namespace BHP
open SimpleGraph

def pairMatching {m k : ℕ} (q : Fin m ≃ Fin k × Bool) :
    (completeGraph (Fin m)).Subgraph where
  verts := Set.univ
  Adj x y := (q x).1 = (q y).1 ∧ (q x).2 ≠ (q y).2
  adj_sub := by intro x y h he; subst y; exact h.2 rfl
  edge_vert := by simp
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

theorem pairMatching_perfect {m k : ℕ} (q : Fin m ≃ Fin k × Bool) :
    (pairMatching q).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  refine ⟨q.symm ((q x).1, !(q x).2), ?_, ?_⟩
  · change (q x).1 = _ ∧ (q x).2 ≠ _
    simp
  · intro y hy
    change (q x).1 = (q y).1 ∧ (q x).2 ≠ (q y).2 at hy
    apply q.injective
    rw [q.apply_symm_apply]
    exact Prod.ext hy.1.symm (by cases h : (q x).2 <;> cases h' : (q y).2 <;> simp_all)

theorem matching_coordinates {n : ℕ} (I : (completeGraph (Fin n)).Subgraph)
    (hI : I.IsPerfectMatching) :
    ∃ e : Fin (n / 2) × Bool ≃ Fin n,
      ∀ p q, I.Adj (e p) (e q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by
  classical
  let mate (u : Fin n) := (Subgraph.isPerfectMatching_iff.mp hI u).choose
  have hm (u) : I.Adj u (mate u) := (Subgraph.isPerfectMatching_iff.mp hI u).choose_spec.1
  have hi (u) : mate (mate u) = u := hI.1.eq_of_adj_left (hm _) (hm u).symm
  have hn (u) : u ≠ mate u := I.adj_sub (hm u)
  let R := {u : Fin n // u < mate u}
  let label : R × Bool → Fin n := fun (u,b) => if b then mate u else u
  have inject : Function.Injective label := by
    rintro ⟨u, b⟩ ⟨v, c⟩ h
    have hu := u.property
    have hv := v.property
    cases b <;> cases c <;> simp [label] at h ⊢
    · exact Subtype.ext h
    · rw [h, hi] at hu
      exact (lt_asymm hu hv).elim
    · rw [← h, hi] at hv
      exact (lt_asymm hu hv).elim
    · exact Subtype.ext ((Function.LeftInverse.injective hi) h)
  have surject : Function.Surjective label := by
    intro u
    rcases lt_or_gt_of_ne (hn u) with h | h
    · exact ⟨(⟨u,h⟩, false), rfl⟩
    · exact ⟨(⟨mate u, by rwa [hi]⟩, true), hi u⟩
  let e := Equiv.ofBijective label ⟨inject,surject⟩
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
  let r : Fin (n/2) ≃ R := Fintype.equivOfCardEq (by simp only [Fintype.card_fin]; omega)
  refine ⟨(r.prodCongr (Equiv.refl Bool)).trans e, ?_⟩
  rintro ⟨i,b⟩ ⟨j,c⟩
  change I.Adj (label (r i,b)) (label (r j,c)) ↔ i = j ∧ b ≠ c
  have other : mate (label (r i,b)) = label (r i,!b) := by cases b <;> simp [label,hi]
  constructor
  · intro h
    have h' := hI.1.eq_of_adj_left (hm _) h
    rw [other] at h'
    have ha := @inject (r i,!b) (r j,c) h'
    exact ⟨r.injective (congrArg Prod.fst ha), by
      have := congrArg Prod.snd ha
      cases b <;> cases c <;> simp_all⟩
  · rintro ⟨rfl, h⟩
    have hb : c = !b := by cases b <;> cases c <;> simp_all
    rw [hb, ← other]
    exact hm _

end BHP
end

/- SmallishVerifier -/
section
namespace BHP.SmallishVerifier
open SimpleGraph AlspachConjecture

def graph (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (n % 2 = 1 ∨ x.val / 2 ≠ y.val / 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp id Ne.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) : DecidableRel (graph n).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ (n % 2 = 1 ∨ x.val/2 ≠ y.val/2)))

def code {n : ℕ} : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun a b => Nat.pair (min a.val b.val) (max a.val b.val),
    fun a b => by dsimp; rw [min_comm a.val, max_comm a.val]⟩

private theorem code_inj {n : ℕ} : Function.Injective (@code n) := by
  intro e d h
  induction e using Sym2.ind with
  | h a b =>
    induction d using Sym2.ind with
    | h c d =>
      change Nat.pair (min a.val b.val) (max a.val b.val) =
        Nat.pair (min c.val d.val) (max c.val d.val) at h
      rw [Nat.pair_eq_pair] at h
      rw [Sym2.eq_iff]
      simp only [Fin.ext_iff]
      omega

private def pathOK {n} (b : Fin n) : Fin n → List (Fin n) → Prop
  | u, [] => (graph n).Adj u b
  | u, v :: vs => (graph n).Adj u v ∧ pathOK b v vs

private instance {n} (b u : Fin n) (vs : List (Fin n)) : Decidable (pathOK b u vs) := by
  induction vs generalizing u with
  | nil => exact inferInstanceAs (Decidable ((graph n).Adj u b))
  | cons v vs ih =>
    letI := ih v
    exact inferInstanceAs (Decidable ((graph n).Adj u v ∧ pathOK b v vs))

private def path {n} (b : Fin n) : (u : Fin n) → (vs : List (Fin n)) →
    pathOK b u vs → (graph n).Walk u b
  | _, [], h => .cons h .nil
  | _, v::vs, h => .cons h.1 (path b v vs h.2)

private def edgeList {n} (b : Fin n) : Fin n → List (Fin n) → List (Sym2 (Fin n))
  | u, [] => [s(u,b)]
  | u, v::vs => s(u,v) :: edgeList b v vs

private theorem path_edges {n} (b u : Fin n) (vs) (h) :
    (path b u vs h).edges = edgeList b u vs := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih => exact congrArg _ (ih _ _)

private theorem path_support {n} (b u : Fin n) (vs) (h) :
    (path b u vs h).support = u :: (vs ++ [b]) := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih => exact congrArg _ (ih _ _)

def codes {n} : List (Fin n) → List ℕ
  | [] => []
  | u :: vs => (edgeList u u vs).map code

def valid {n} (row : List (Fin n)) : Bool :=
  match row with
  | [] => false
  | u :: vs => decide (pathOK u u vs ∧ (vs ++ [u]).Nodup ∧ (codes (u::vs)).Nodup)

private theorem row_cycle {n} (row : List (Fin n)) (h : valid row = true) :
    ∃ c : Cycle (graph n), c.length = row.length ∧ c.edges.map code = codes row := by
  cases row with
  | nil => contradiction
  | cons u vs =>
    obtain ⟨ha,hv,he⟩ := of_decide_eq_true h
    let w := path u u vs ha
    have hs : w.support = u :: (vs ++ [u]) := path_support ..
    have hw : w.edges = edgeList u u vs := path_edges ..
    have hl := w.length_support
    simp only [hs,List.length_cons,List.length_append,List.length_nil] at hl
    refine ⟨⟨u,w,Walk.isCycle_def w |>.mpr ⟨⟨?_⟩,?_,?_⟩⟩,?_,?_⟩
    · rw [hw]
      exact List.Nodup.of_map _ he
    · intro hn
      simp [hn] at hl
    · simpa only [hs,List.tail_cons] using hv
    · change w.length = vs.length + 1
      omega
    · exact congrArg _ hw

def expected (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun j =>
    ((List.range j).filter fun i => n % 2 == 1 || i/2 != j/2).map fun i => Nat.pair i j

private theorem expected_count {n} {u v : Fin n} (h : (graph n).Adj u v) :
    (expected n).count (code s(u,v)) = 1 := by
  have aux (x y : ℕ) (hy : y < n) (hxy : x < y) (ha : n%2 = 1 ∨ x/2 ≠ y/2) :
      (expected n).count (Nat.pair x y) = 1 := by
    rw [expected,List.count_flatMap]
    have step (j : ℕ) : List.count (Nat.pair x y)
        (((List.range j).filter fun i => n%2 == 1 || i/2 != j/2).map fun i => Nat.pair i j) =
          if j = y then 1 else 0 := by
      split_ifs with hj
      · subst j
        apply List.count_eq_one_of_mem
        · exact (List.nodup_range.filter _).map (fun _ _ eq => (Nat.pair_eq_pair.mp eq).1)
        · simp [List.mem_map,Nat.pair_eq_pair,hxy,ha]
      · apply List.count_eq_zero_of_not_mem
        simp [List.mem_map,Nat.pair_eq_pair,hj]
    simp only [Function.comp_def,step]
    have flags (xs : List ℕ) :
        (xs.map (fun j => (if j = y then 1 else 0 : ℕ))).sum = xs.count y := by
      induction xs with
      | nil => rfl
      | cons u us ih =>
        simp only [List.map_cons,List.sum_cons,ih,List.count_cons,beq_iff_eq]
        omega
    rw [flags]
    exact List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hy)
  change (expected n).count (Nat.pair (min u.val v.val) (max u.val v.val)) = 1
  rcases lt_trichotomy u.val v.val with hu|hu|hu
  · simpa [min_eq_left hu.le,max_eq_right hu.le] using aux _ _ v.isLt hu h.2
  · exact (h.1 (Fin.ext hu)).elim
  · simpa [min_eq_right hu.le,max_eq_left hu.le] using aux _ _ u.isLt hu (h.2.imp id Ne.symm)

private theorem family_of_rows {n} (rows : List (List (Fin n)))
    (h : ∀ r ∈ rows, valid r = true) :
    ∃ C : Multiset (Cycle (graph n)), lengths C = ↑(rows.map List.length) ∧
      ∀ e, coverage C e = (rows.flatMap codes).count (code e) := by
  classical
  induction rows with
  | nil => exact ⟨0, rfl, by simp [coverage]⟩
  | cons r rs ih =>
    obtain ⟨c,hl,he⟩ := row_cycle r (h _ (by simp))
    obtain ⟨D,hD,hc⟩ := ih (fun s hs => h s (by simp [hs]))
    refine ⟨c ::ₘ D, ?_, fun e => ?_⟩
    · simp only [lengths,Multiset.map_cons,List.map_cons,hl]
      exact congrArg (Multiset.cons r.length) hD
    · rw [coverage_cons,hc,List.flatMap_cons,List.count_append,← he,
        List.count_map_of_injective _ _ code_inj]
      split_ifs with hm
      · rw [List.count_eq_one_of_mem (l := c.edges) c.isCycle.edges_nodup hm]
      · rw [List.count_eq_zero_of_not_mem hm]

private def mask : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| mask xs

private theorem mem_mask (xs : List ℕ) (e : ℕ) :
    (mask xs).testBit e = true ↔ e ∈ xs := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    simp only [mask, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private def consume : ℕ → List ℕ → Bool
  | m, [] => m == 0
  | m, x :: xs => m.testBit x && consume (m ^^^ (1 <<< x)) xs

private theorem count_consume {xs : List ℕ} {m : ℕ} (h : consume m xs = true) (e : ℕ) :
    xs.count e = if m.testBit e then 1 else 0 := by
  induction xs generalizing m with
  | nil =>
    have hm : m = 0 := by simpa [consume] using h
    simp [hm]
  | cons x xs ih =>
    simp only [consume, Bool.and_eq_true] at h
    obtain ⟨hx, rest⟩ := h
    have hc := ih rest
    by_cases he : x = e
    · subst x
      simp [Nat.testBit_xor, Nat.one_shiftLeft, hx] at hc ⊢
      exact hc
    · simp [Nat.testBit_xor, Nat.one_shiftLeft, he] at hc ⊢
      exact hc

theorem certified {n} (rows : List (List (Fin n)))
    (hv : rows.all valid = true)
    (hc : consume (mask (expected n)) (rows.flatMap codes) = true) :
    ∃ C : Multiset (Cycle (graph n)), IsCycleDecomposition _ C ∧ lengths C = ↑(rows.map List.length) := by
  obtain ⟨C,hL,hE⟩ := family_of_rows rows (List.all_eq_true.mp hv)
  refine ⟨C,(decomposition_iff_coverage _).mpr ?_,hL⟩
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    have hm : (mask (expected n)).testBit (code s(u,v)) = true :=
      (mem_mask _ _).2 (List.count_pos_iff.mp (by rw [expected_count (mem_edgeFinset.mp he)]; decide))
    rw [hE, count_consume hc, hm]
    rfl

end BHP.SmallishVerifier
end

/- SmallishPacked -/
section
namespace BHP.SmallishVerifier
open SimpleGraph AlspachConjecture

private def pairCoordinates {n : ℕ} (h : Even n) : Fin n ≃ Fin (n/2) × Bool where
  toFun x := (⟨x.val / 2, by obtain ⟨k,hk⟩ := h; omega⟩, decide (x.val % 2 = 1))
  invFun := fun (i,b) => ⟨2*i.val + b.toNat, by cases b <;> simp <;> omega⟩
  left_inv := by
    intro x
    apply Fin.ext
    by_cases hx : x.val % 2 = 1 <;> simp [hx] <;> omega
  right_inv := by
    rintro ⟨i,b⟩
    cases b <;> simp [Fin.ext_iff]
    omega

private theorem transfer {n : ℕ} {a : Multiset ℕ} {C : Multiset (Cycle (graph n))}
    (hC : IsCycleDecomposition _ C) (hL : lengths C = a) : Realizes n a := by
  classical
  constructor
  · intro ho
    refine transport_decomposition (Equiv.refl _) ?_ hC hL
    intro u v
    change (u ≠ v ∧ (n%2 = 1 ∨ _)) ↔ u ≠ v
    simp [Nat.odd_iff.mp ho]
  · intro he I hI
    obtain ⟨r,hr⟩ := matching_coordinates I hI
    let q := pairCoordinates he
    let g := q.trans r
    refine transport_decomposition g ?_ hC hL
    intro u v
    change (u ≠ v ∧ (n%2 = 1 ∨ u.val/2 ≠ v.val/2)) ↔
      g u ≠ g v ∧ ¬ I.Adj (r (q u)) (r (q v))
    rw [hr,g.injective.ne_iff]
    have hp : (q u).1 = (q v).1 ↔ u.val/2 = v.val/2 := Fin.ext_iff
    have hn : n%2 ≠ 1 := by obtain ⟨k,hk⟩ := he; omega
    simp only [hn,false_or]
    constructor
    · exact fun h => ⟨h.1,fun hh => h.2 (hp.mp hh.1)⟩
    · rintro ⟨hne,hm⟩
      exact ⟨hne,fun h => hm ⟨hp.mpr h,fun hs => hne (q.injective (Prod.ext (hp.mpr h) hs))⟩⟩

structure Key where
  t : ℕ
  f : ℕ
  p : ℕ
  k : ℕ
  deriving DecidableEq, BEq, Repr

def Key.lengths (v : Key) (n : ℕ) : List ℕ :=
  List.replicate v.t 3 ++ List.replicate v.f 4 ++ List.replicate v.p 5 ++
    (if v.k = 0 then [] else [v.k]) ++ [n]

private theorem shape_eq (v : Key) (n : ℕ) :
    (v.lengths n : Multiset ℕ) = shape n v.t v.f v.p v.k := by
  by_cases h : v.k = 0 <;> simp only [Key.lengths,shape,h,if_true,if_false,← Multiset.coe_add,
    Multiset.coe_replicate,Multiset.coe_singleton]
  rfl

private def unpack (n : ℕ) [NeZero n] : ℕ → ℕ → List (Fin n)
  | 0, _ => []
  | l+1, w => Fin.ofNat n (w%32) :: unpack n l (w/32)

def verify (n : ℕ) [NeZero n] (v : Key) (words : List ℕ) : Bool :=
  let rows := (v.lengths n).zipWith (unpack n) words
  rows.all valid && consume (mask (expected n)) (rows.flatMap codes) &&
    rows.map List.length == v.lengths n

theorem verify_sound (n : ℕ) [NeZero n] (v : Key) (words : List ℕ)
    (h : verify n v words = true) : Realizes n (shape n v.t v.f v.p v.k) := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨C,hC,hL⟩ := certified _ h.1.1 h.1.2
  exact transfer hC (hL.trans ((congrArg (fun l : List ℕ => (l : Multiset ℕ)) h.2).trans (shape_eq v n)))

end BHP.SmallishVerifier
end

/- Thresholds -/
section
namespace BHP

private theorem tangent (n t : ℕ) : 2*t*n ≤ n*n + t*t := by
  have h : 2*(t:ℤ)*n ≤ (n:ℤ)*n + (t:ℤ)*t := by nlinarith [sq_nonneg ((n:ℤ)-t)]
  exact_mod_cast h

private theorem odd_budget {n : ℕ} (h : Odd n) :
    2 * edgeBudget n + n = n*n := by
  obtain ⟨k, rfl⟩ := h
  rw [edgeBudget, if_pos (show Odd (2*k+1) from ⟨k, rfl⟩), Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]
  rw [show (2*k+1)*(2*k) = ((2*k+1)*k)*2 by ring, Nat.mul_div_cancel _ (by decide)]
  ring

private theorem even_budget {n : ℕ} (hn : 1 ≤ n) (h : Even n) :
    2 * edgeBudget n + 2*n = n*n := by
  obtain ⟨k, rfl⟩ := h
  rw [edgeBudget, if_neg (show ¬ Odd (k+k) by grind), Nat.choose_two_right]
  rw [show (k+k)*(k+k-1) = (k*(k+k-1))*2 by ring, Nat.mul_div_cancel _ (by decide)]
  have h1 : 1 ≤ k+k-1 := by omega
  have h2 : k ≤ k*(k+k-1) := by simpa using Nat.mul_le_mul_left k h1
  have h3 : k*(k+k-1) + k = k*(k+k) := by
    rw [← Nat.mul_succ]; congr 1; omega
  have h4 : (k+k)*(k+k) = 2*(k*(k+k)) := by ring
  omega

private theorem middle_bounds {n : ℕ} {a : Multiset ℕ} (ha : IsAncestorList n a) :
    middleSum n a ≤ n-1 ∧
    (1 ≤ a.count 4 → middleSum n a ≤ n-3) ∧
    (1 ≤ a.count 5 → middleSum n a ≤ n-5) := by
  refine ⟨middleSum_le ha (by intros; omega), ?_, ?_⟩
  · intro h
    apply middleSum_le ha
    intro x hx _ hu
    have hp := Multiset.count_pos.mpr hx
    have := ha.four_gap h x
    omega
  · intro h
    apply middleSum_le ha
    intro x hx _ hu
    have hp := Multiset.count_pos.mpr hx
    have := ha.five_gap h x
    omega

theorem zero_odd_threshold {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (ho : Odd n) (ha : IsAncestorList n a) (hh : a.count n = 0) :
    (n-1)/2 ≤ a.count 3 ∨ (n+1)/2 ≤ a.count 4 ∨ (n-1)/2 ≤ a.count 5 := by
  have hs := sum_by_length (by omega : 6 ≤ n) a ha.bounds
  rw [hh, Nat.mul_zero, Nat.add_zero, ha.total] at hs
  have he := odd_budget ho
  have hk := (middle_bounds ha).1
  have ht := tangent n 15
  obtain ⟨k, hk'⟩ := ho
  omega

theorem zero_even_threshold {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (he : Even n) (ha : IsAncestorList n a) (hh : a.count n = 0) :
    (n-2)/2 ≤ a.count 3 ∨ (n-2)/2 ≤ a.count 4 ∨ n-2 ≤ a.count 5 := by
  have hs := sum_by_length (by omega : 6 ≤ n) a ha.bounds
  rw [hh, Nat.mul_zero, Nat.add_zero, ha.total] at hs
  have hb := even_budget (by omega) he
  obtain ⟨hk, _, hk5⟩ := middle_bounds ha
  have h4 := ha.fives_fours
  have h3 := ha.fives_threes
  have ht := tangent n 16
  obtain ⟨k, hk'⟩ := he
  omega

def Smallish (n fours fives : ℕ) : Prop :=
  (n ∈ ([15,16,17,18,19,20,22,24,26] : List ℕ)) ∧
    3 ≤ fives ∧ (n = 24 → 2 ≤ fours)

theorem one_odd_threshold {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (ho : Odd n) (ha : IsAncestorList n a) (hh : a.count n = 1) :
    Smallish n (a.count 4) (a.count 5) ∨
    (n-5)/2 ≤ a.count 3 ∨ (n-3)/2 ≤ a.count 4 ∨ (3*n-11)/2 ≤ a.count 5 := by
  have hs := sum_by_length (by omega : 6 ≤ n) a ha.bounds
  rw [hh, Nat.mul_one, ha.total] at hs
  have hb := odd_budget ho
  obtain ⟨hk, hk4, hk5⟩ := middle_bounds ha
  have h4 := ha.fives_fours
  have h3 := ha.fives_threes
  have ht := tangent n 15
  have ht' := tangent n 21
  obtain ⟨k, hk'⟩ := ho
  by_cases hsml : 3 ≤ a.count 5 ∧ n ≤ 19
  · left
    simp only [Smallish, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · right
    omega

theorem one_even_threshold {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (he : Even n) (ha : IsAncestorList n a) (hh : a.count n = 1) :
    Smallish n (a.count 4) (a.count 5) ∨
    (3*n-14)/2 ≤ a.count 3 ∨ (n-2)/2 ≤ a.count 4 ∨ 2*n-9 ≤ a.count 5 := by
  have hs := sum_by_length (by omega : 6 ≤ n) a ha.bounds
  rw [hh, Nat.mul_one, ha.total] at hs
  have hb := even_budget (by omega) he
  obtain ⟨hk, hk4, hk5⟩ := middle_bounds ha
  have h4 := ha.fives_fours
  have h3 := ha.fives_threes
  have ht := tangent n 16
  have ht' := tangent n 24
  have ht'' := tangent n 28
  obtain ⟨k, hk'⟩ := he
  by_cases hsml : 3 ≤ a.count 5 ∧ n ≤ 26 ∧ (n = 24 → 2 ≤ a.count 4)
  · left
    simp only [Smallish, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · right
    omega

end BHP
end

/- SmallishKeys -/
section
namespace BHP.SmallishVerifier

def keys (n : ℕ) : List Key :=
  (List.range ((n-10)/3 + 1)).flatMap fun t =>
  (List.range ((n-6)/2 + 1)).flatMap fun f =>
  (List.range (n-4)).flatMap fun k =>
  let p := (edgeBudget n - (n+3*t+4*f+k))/5
  if (k = 0 ∨ 6 ≤ k) ∧ (n = 24 → 2 ≤ f) ∧ 3 ≤ p ∧
      3*t + 4*f + 5*p + k + n = edgeBudget n then
    [⟨t,f,p,k⟩]
  else []

theorem smallish_key {n : ℕ} {a : Multiset ℕ} (hn : 17 ≤ n)
    (ha : IsAncestorList n a) (hh : a.count n = 1) (hs : Smallish n (a.count 4) (a.count 5)) :
    ∃ v ∈ keys n, a = shape n v.t v.f v.p v.k := by
  obtain ⟨k,hk,he⟩ := one_ham_shape (by omega) ha hh
  obtain ⟨_,hp,h24⟩ := hs
  have ht := ha.fives_threes (by omega : 2 ≤ a.count 5)
  have hf := ha.fives_fours hp
  have hkm : k ≤ n-5 := by
    rcases hk with rfl | ⟨_,hku,hkm⟩
    · omega
    · have := ha.five_gap (by omega) k
      have := Multiset.count_pos.mpr hkm
      omega
  have hsum := (congrArg Multiset.sum he).symm.trans ha.total
  simp only [shape,Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,Multiset.sum_singleton] at hsum
  have ht' : 3*a.count 3 + 4*a.count 4 + 5*a.count 5 + k + n = edgeBudget n := by
    split_ifs at hsum <;> simp only [Multiset.sum_zero,Multiset.sum_singleton] at hsum <;> omega
  have heq : (edgeBudget n - (n+3*a.count 3+4*a.count 4+k))/5 = a.count 5 := by omega
  refine ⟨⟨_,_,_,k⟩,?_,he⟩
  simp only [keys,List.mem_flatMap,List.mem_range]
  refine ⟨a.count 3,by omega,a.count 4,by omega,k,by omega,?_⟩
  rw [heq,if_pos ⟨hk.imp id (fun h => h.1),h24,hp,ht'⟩]
  exact List.mem_singleton_self _

end BHP.SmallishVerifier
end

/- SmallishOrder17 -/
section
namespace BHP.SmallishVerifier.Order17

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words0 : { ws : List ℕ // verify 17 ⟨0,0,22,9⟩ ws = true } :=
  ⟨[13797635,12039619,2195824,7539841,10944934,13110594,11745413,10859776,4195815,
   8720812,10524844,14755088,16986473,14918124,13676551,5509321,2533862,12696585,
   4492523,16824615,4260016,2458799,16803269090640,7272934741282910533826920], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case0 : Realizes 17 (shape 17 0 0 22 9) :=
  verify_sound 17 ⟨0,0,22,9⟩ words0.val words0.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words1 : { ws : List ℕ // verify 17 ⟨0,1,23,0⟩ ws = true } :=
  ⟨[207301,11675721,8696903,230698,11875330,1192139,1228006,15207776,3384706,
   1384451,3414153,11018629,7748910,6395184,16949389,16844043,5683328,2244623,
   3550639,45478,8459501,14892355,15776144,4435407,19396055221982740127691079], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case1 : Realizes 17 (shape 17 0 1 23 0) :=
  verify_sound 17 ⟨0,1,23,0⟩ words1.val words1.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words2 : { ws : List ℕ // verify 17 ⟨0,1,21,10⟩ ws = true } :=
  ⟨[309292,16944580,5279118,13701514,8689770,2100363,1354182,13867145,1380840,
   11711887,306576,2326950,1549837,3580423,34984,7683244,3415083,7798953,
   2605422,2636259,13998340,6459402,81920074689804,14520471299450506983192038], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case2 : Realizes 17 (shape 17 0 1 21 10) :=
  verify_sound 17 ⟨0,1,21,10⟩ words2.val words2.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words3 : { ws : List ℕ // verify 17 ⟨0,2,21,6⟩ ws = true } :=
  ⟨[493930,373953,107726,6655119,15209474,5610700,16158080,12919854,4267528,
   14853130,8822252,8749474,14167340,4662352,17274121,5449763,4599245,10657154,
   8883265,265729,7481761,7444750,1549445,134457862,17504781137617786020012355], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case3 : Realizes 17 (shape 17 0 2 21 6) :=
  verify_sound 17 ⟨0,2,21,6⟩ words3.val words3.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words4 : { ws : List ℕ // verify 17 ⟨0,2,20,11⟩ ws = true } :=
  ⟨[498026,398637,14756224,2538728,11961737,16260460,5474435,16092546,14101766,
   13811847,3375375,533645,11699204,6431045,8787973,14780938,2303461,2106817,
   17242445,7803361,4525313,6819105,12423392929397008,17492053920489078504566917], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case4 : Realizes 17 (shape 17 0 2 20 11) :=
  verify_sound 17 ⟨0,2,20,11⟩ words4.val words4.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words5 : { ws : List ℕ // verify 17 ⟨0,3,20,7⟩ ws = true } :=
  ⟨[341443,16866,171458,272869,16096353,13769031,11602957,16981057,1478026,
   8524905,16922946,12878148,6298667,9568720,1455304,15831273,8761863,16188620,
   13053032,11712713,14129224,1229129,398607,11947775408,5411096904458065140853761], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case5 : Realizes 17 (shape 17 0 3 20 7) :=
  verify_sound 17 ⟨0,3,20,7⟩ words5.val words5.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words6 : { ws : List ℕ // verify 17 ⟨0,3,19,12⟩ ws = true } :=
  ⟨[134603,146656,467277,180715,3424390,11933857,1323014,9712642,9772141,
   11841766,5323044,14887424,16161934,17172526,14167148,9474119,277674,3161130,
   2370723,5554220,13713637,11966954,518444269919570983,14901621392171936833865124], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case6 : Realizes 17 (shape 17 0 3 19 12) :=
  verify_sound 17 ⟨0,3,19,12⟩ words6.val words6.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words7 : { ws : List ℕ // verify 17 ⟨0,4,19,8⟩ ws = true } :=
  ⟨[373959,167244,137666,433200,307651,4208995,6790155,8628419,16261260,
   14131267,4556847,10795426,12690603,9798664,12596353,5746190,14033066,13934017,
   12781735,10502241,14820552,2112816,1321477,359778490532,5454417493774426186398823], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case7 : Realizes 17 (shape 17 0 4 19 8) :=
  verify_sound 17 ⟨0,4,19,8⟩ words7.val words7.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys0 : List Key := [⟨0,0,22,9⟩,⟨0,1,23,0⟩,⟨0,1,21,10⟩,⟨0,2,21,6⟩,⟨0,2,20,11⟩,⟨0,3,20,7⟩,⟨0,3,19,12⟩,⟨0,4,19,8⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group0 : ∀ v ∈ keys0, Realizes 17 (shape 17 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case0, (List.forall_mem_cons.mpr ⟨case1, (List.forall_mem_cons.mpr ⟨case2, (List.forall_mem_cons.mpr ⟨case3, (List.forall_mem_cons.mpr ⟨case4, (List.forall_mem_cons.mpr ⟨case5, (List.forall_mem_cons.mpr ⟨case6, (List.forall_mem_cons.mpr ⟨case7, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words8 : { ws : List ℕ // verify 17 ⟨0,5,18,9⟩ ws = true } :=
  ⟨[296112,435304,310402,368108,197098,8532490,7448646,11833506,15122661,
   3619885,12924261,5574767,16822468,5343264,7351497,8601102,2628039,2557024,
   8559015,1423751,11665706,3681548,15991181,2646036592936,7301369394240128551042403], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case8 : Realizes 17 (shape 17 0 5 18 9) :=
  verify_sound 17 ⟨0,5,18,9⟩ words8.val words8.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words9 : { ws : List ℕ // verify 17 ⟨1,0,22,6⟩ ws = true } :=
  ⟨[15493,8917381,13668681,6765642,2307310,17117381,503856,17072494,11731277,
   4634886,4199497,9671790,9710017,7834923,3391978,16989219,3349762,12071183,
   3159211,4259879,4470158,13738018,1421605,347156487,12134470499416690016911813], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case9 : Realizes 17 (shape 17 1 0 22 6) :=
  verify_sound 17 ⟨1,0,22,6⟩ words9.val words9.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words10 : { ws : List ℕ // verify 17 ⟨1,0,21,11⟩ ws = true } :=
  ⟨[1197,7641475,10495245,12823695,15188106,2264356,5744878,1256842,1546752,
   3484737,5488742,11964865,2629993,14687725,16814350,1310889,8599941,10554793,
   4196582,14032992,9832880,14761067,11447578339326982,11460016741736134740185198], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case10 : Realizes 17 (shape 17 1 0 21 11) :=
  verify_sound 17 ⟨1,0,21,11⟩ words10.val words10.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words11 : { ws : List ℕ // verify 17 ⟨1,1,21,7⟩ ws = true } :=
  ⟨[5584,75233,6331912,2364430,10590721,2467331,3620072,2436295,8729804,
   12730791,10626215,6467042,504971,9909420,11010149,8859757,12618895,1513773,
   16065573,12590187,10881166,16254982,273444,14335222048,15000786439395355332426096], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case11 : Realizes 17 (shape 17 1 1 21 7) :=
  verify_sound 17 ⟨1,1,21,7⟩ words11.val words11.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words12 : { ws : List ℕ // verify 17 ⟨1,1,20,12⟩ ws = true } :=
  ⟨[5222,145569,4597766,371111,9810096,1151305,13931010,14878976,7476297,
   15049004,15899754,15804589,7867777,1543232,298404,2236844,7552302,17051887,
   6569328,437452,14724328,11011150,217659505560224269,13467470305209294253140194], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case12 : Realizes 17 (shape 17 1 1 20 12) :=
  verify_sound 17 ⟨1,1,20,12⟩ words12.val words12.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words13 : { ws : List ℕ // verify 17 ⟨1,2,20,8⟩ ws = true } :=
  ⟨[16515,37256,173071,5486064,7387660,5677378,14030889,8859819,6602180,
   2235494,14746953,12006404,46603,15995179,10715535,2459111,4692426,3320201,
   8913347,6630640,3512481,13700106,7604745,2553714949,18220365854989300006961475], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case13 : Realizes 17 (shape 17 1 2 20 8) :=
  verify_sound 17 ⟨1,2,20,8⟩ words13.val words13.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words14 : { ws : List ℕ // verify 17 ⟨1,3,19,9⟩ ws = true } :=
  ⟨[5316,334087,4200,375943,5769571,5317771,14753283,12694758,15743203,
   10797420,13970690,5705793,16196802,1483878,7738689,8699053,11575782,78119,
   13091246,16778346,4727242,5256328,343084,12582116180365,11078059802174253382568971], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case14 : Realizes 17 (shape 17 1 3 19 9) :=
  verify_sound 17 ⟨1,3,19,9⟩ words14.val words14.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words15 : { ws : List ℕ // verify 17 ⟨1,4,20,0⟩ ws = true } :=
  ⟨[4297,360901,333006,166221,372838,16851393,13870243,9506817,1257957,
   17177613,3155434,8602061,7612772,406895,10494473,1456362,12660234,1194063,
   6296802,15041603,3423751,11801059,5514628,1481191,16921891,10131247080424237961646177], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case15 : Realizes 17 (shape 17 1 4 20 0) :=
  verify_sound 17 ⟨1,4,20,0⟩ words15.val words15.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys1 : List Key := [⟨0,5,18,9⟩,⟨1,0,22,6⟩,⟨1,0,21,11⟩,⟨1,1,21,7⟩,⟨1,1,20,12⟩,⟨1,2,20,8⟩,⟨1,3,19,9⟩,⟨1,4,20,0⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group1 : ∀ v ∈ keys1, Realizes 17 (shape 17 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case8, (List.forall_mem_cons.mpr ⟨case9, (List.forall_mem_cons.mpr ⟨case10, (List.forall_mem_cons.mpr ⟨case11, (List.forall_mem_cons.mpr ⟨case12, (List.forall_mem_cons.mpr ⟨case13, (List.forall_mem_cons.mpr ⟨case14, (List.forall_mem_cons.mpr ⟨case15, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words16 : { ws : List ℕ // verify 17 ⟨1,4,18,10⟩ ws = true } :=
  ⟨[453,7273,441381,241761,268586,16027982,16823555,12038209,364584,
   9971880,8851631,4468130,45507,12598504,14987618,13970631,10488001,12006800,
   6457582,9670765,10696194,539844,5774691,569661345535364,18249899373556988802957732], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case16 : Realizes 17 (shape 17 1 4 18 10) :=
  verify_sound 17 ⟨1,4,18,10⟩ words16.val words16.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words17 : { ws : List ℕ // verify 17 ⟨1,5,18,6⟩ ws = true } :=
  ⟨[10433,459109,49477,167296,504235,167983,10928580,11874512,7341132,
   14720169,9645159,10957319,16058472,15843586,15745092,8434884,4497643,1445993,
   5672962,14942407,2569702,13876514,11802734,9767949,414498984,5458398682911479916702791], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case17 : Realizes 17 (shape 17 1 5 18 6) :=
  verify_sound 17 ⟨1,5,18,6⟩ words17.val words17.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words18 : { ws : List ℕ // verify 17 ⟨1,5,17,11⟩ ws = true } :=
  ⟨[13603,3342,436399,401536,244080,459948,1575181,5254576,11569542,
   10980578,6432783,8917024,14795234,1455267,12820836,2307525,7356617,9605611,
   9505998,9582928,8717541,7547183,11930759,1667215116998921,354784472407766294836354], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case18 : Realizes 17 (shape 17 1 5 17 11) :=
  verify_sound 17 ⟨1,5,17,11⟩ words18.val words18.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words19 : { ws : List ℕ // verify 17 ⟨2,0,21,8⟩ ws = true } :=
  ⟨[7181,2316,16067977,7410150,14952652,9798113,7637315,14126280,10530960,
   16259074,4569251,140739,4631809,7606606,298384,11603457,7386282,5745900,
   8689701,6668452,14881793,2270541,13025728,84191493360,14885213087763589946905039], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case19 : Realizes 17 (shape 17 2 0 21 8) :=
  verify_sound 17 ⟨2,0,21,8⟩ words19.val words19.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words20 : { ws : List ℕ // verify 17 ⟨2,1,20,9⟩ ws = true } :=
  ⟨[428,10752,300096,10860840,11645127,10620417,12916866,13664623,11974800,
   15960588,15795429,6599854,9806031,2432291,15212714,6404333,4440235,3412005,
   9778316,13706280,5456352,15773064,1515523,16603687229444,14552380747303037460554885], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case20 : Realizes 17 (shape 17 2 1 20 9) :=
  verify_sound 17 ⟨2,1,20,9⟩ words20.val words20.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words21 : { ws : List ℕ // verify 17 ⟨2,2,21,0⟩ ws = true } :=
  ⟨[8257,11661,277515,177280,15106436,14975074,12038373,1382701,15831265,
   14951914,11572292,9576683,1445230,15941703,2441257,9545861,5348806,2602316,
   6733953,3344400,3408109,17012750,9977002,8925637,12855654,5072303938311523429027279], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case21 : Realizes 17 (shape 17 2 2 21 0) :=
  verify_sound 17 ⟨2,2,21,0⟩ words21.val words21.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words22 : { ws : List ℕ // verify 17 ⟨2,2,19,10⟩ ws = true } :=
  ⟨[9382,15648,307210,240068,10755472,7844013,12715171,2395501,2462947,
   17085835,1065098,15173958,8756229,6535464,13055082,11678761,3641536,16976264,
   2236912,11581696,14157290,4293701,6666415,578452680245319,19465684575094039922584901], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case22 : Realizes 17 (shape 17 2 2 19 10) :=
  verify_sound 17 ⟨2,2,19,10⟩ words22.val words22.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words23 : { ws : List ℕ // verify 17 ⟨2,3,19,6⟩ ws = true } :=
  ⟨[1125,463,136448,275655,460810,7737837,11797903,12795203,11774244,
   2462732,13933604,11932878,11832397,9511237,1485198,1344011,16810094,17086598,
   16954823,15994949,17045578,6620643,3588488,7422083,11740647,13430966028245403862998154], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case23 : Realizes 17 (shape 17 2 3 19 6) :=
  verify_sound 17 ⟨2,3,19,6⟩ words23.val words23.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys2 : List Key := [⟨1,4,18,10⟩,⟨1,5,18,6⟩,⟨1,5,17,11⟩,⟨2,0,21,8⟩,⟨2,1,20,9⟩,⟨2,2,21,0⟩,⟨2,2,19,10⟩,⟨2,3,19,6⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group2 : ∀ v ∈ keys2, Realizes 17 (shape 17 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case16, (List.forall_mem_cons.mpr ⟨case17, (List.forall_mem_cons.mpr ⟨case18, (List.forall_mem_cons.mpr ⟨case19, (List.forall_mem_cons.mpr ⟨case20, (List.forall_mem_cons.mpr ⟨case21, (List.forall_mem_cons.mpr ⟨case22, (List.forall_mem_cons.mpr ⟨case23, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words24 : { ws : List ℕ // verify 17 ⟨2,3,18,11⟩ ws = true } :=
  ⟨[4295,12550,111053,168359,73867,7804016,11809856,12659056,10584261,
   9811440,5287362,3390635,12746881,15204392,4724771,10494433,16819597,3651880,
   7407050,13975625,9648135,2588964,16126278,5922389845380301,10282116540867818081498151], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case24 : Realizes 17 (shape 17 2 3 18 11) :=
  verify_sound 17 ⟨2,3,18,11⟩ words24.val words24.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words25 : { ws : List ℕ // verify 17 ⟨2,4,18,7⟩ ws = true } :=
  ⟨[15651,7265,240110,9360,401839,404717,10665200,3609072,13801742,
   12689730,1579424,15049185,2235398,12627248,9674762,5646755,10586470,6523300,
   1119686,9830529,6390127,2102798,4602187,9864453,2457998704,12244337100364282444782753], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case25 : Realizes 17 (shape 17 2 4 18 7) :=
  verify_sound 17 ⟨2,4,18,7⟩ words25.val words25.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words26 : { ws : List ℕ // verify 17 ⟨2,4,17,12⟩ ws = true } :=
  ⟨[12778,1440,41392,398603,134656,305582,11744644,15892577,13697379,
   15971632,14718279,6693090,2490820,8468816,9936903,15209702,6827301,1416708,
   6556960,10623458,4361289,13053411,12886337,78149418992310603,17232187964224264410215781], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case26 : Realizes 17 (shape 17 2 4 17 12) :=
  verify_sound 17 ⟨2,4,17,12⟩ words26.val words26.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words27 : { ws : List ℕ // verify 17 ⟨2,5,17,8⟩ ws = true } :=
  ⟨[12334,7456,397632,1232,43234,276655,48232,14685258,8463408,
   15054147,4660640,9866470,8732809,2598349,11934981,17141929,12033155,12889094,
   11604170,14879120,10989669,6391816,5782669,8750508,179352122854,17491766883283086506040834], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case27 : Realizes 17 (shape 17 2 5 17 8) :=
  verify_sound 17 ⟨2,5,17,8⟩ words27.val words27.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys3 : List Key := [⟨2,3,18,11⟩,⟨2,4,18,7⟩,⟨2,4,17,12⟩,⟨2,5,17,8⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group3 : ∀ v ∈ keys3, Realizes 17 (shape 17 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case24, (List.forall_mem_cons.mpr ⟨case25, (List.forall_mem_cons.mpr ⟨case26, (List.forall_mem_cons.mpr ⟨case27, (by simp)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def catalogue : List Key := keys0 ++ (keys1 ++ (keys2 ++ (keys3)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive : keys 17 = catalogue := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem realize {v : Key} (h : v ∈ keys 17) : Realizes 17 (shape 17 v.t v.f v.p v.k) := by
  rw [exhaustive] at h
  simp only [catalogue,List.mem_append] at h
  rcases h with h | h | h | h
  · exact group0 _ h
  · exact group1 _ h
  · exact group2 _ h
  · exact group3 _ h

end BHP.SmallishVerifier.Order17
end

/- SmallishOrder18 -/
section
namespace BHP.SmallishVerifier.Order18

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words0 : { ws : List ℕ // verify 18 ⟨0,0,24,6⟩ ws = true } :=
  ⟨[18168327,13766097,5710029,6852654,15041865,1286502,15733869,17140198,17925291,
   10489349,7675918,12895394,4457898,2326822,4496492,66861,11547145,4666882,
   17052900,5747047,8565295,10981580,16025923,8471596,514955280,430397960777141200755243085], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case0 : Realizes 18 (shape 18 0 0 24 6) :=
  verify_sound 18 ⟨0,0,24,6⟩ words0.val words0.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words1 : { ws : List ℕ // verify 18 ⟨0,0,23,11⟩ ws = true } :=
  ⟨[1347970,4424974,14129447,4572463,2557254,13779019,4202673,2605477,6856080,
   4239366,12059169,12958982,17012104,309666,11831624,16882090,15247651,7706659,
   7350670,18324739,14695525,174189,3511596,2404030818071825,485281596740407125910560079], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case1 : Realizes 18 (shape 18 0 0 23 11) :=
  verify_sound 18 ⟨0,0,23,11⟩ words1.val words1.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words2 : { ws : List ℕ // verify 18 ⟨0,1,23,7⟩ ws = true } :=
  ⟨[368807,7608384,9899392,17089544,17868133,2658632,496835,3376529,8423663,
   2624684,10788273,16061904,10926284,4596162,10530274,1187150,5544461,13117454,
   17024352,15863084,5249168,13930850,16292205,3421377,3726021067,366543128523865814434579618], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case2 : Realizes 18 (shape 18 0 1 23 7) :=
  verify_sound 18 ⟨0,1,23,7⟩ words2.val words2.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words3 : { ws : List ℕ // verify 18 ⟨0,1,22,12⟩ ws = true } :=
  ⟨[80272,1583561,539972,16914789,9508234,8394154,3474855,17998854,17217703,
   13155496,3357841,13703552,10655778,3520720,1194504,12092871,6565001,9942275,
   11978048,15801475,18095584,12945959,12889123,262796763189031393,247949083649902993055613162], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case3 : Realizes 18 (shape 18 0 1 22 12) :=
  verify_sound 18 ⟨0,1,22,12⟩ words3.val words3.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words4 : { ws : List ℕ // verify 18 ⟨0,2,22,8⟩ ws = true } :=
  ⟨[470154,539750,1321189,17075211,8892868,1424717,3684421,7877792,12821713,
   529956,17903757,13840399,9569733,1160271,1445233,2140326,14918025,4390983,
   9781504,9863490,5752075,10890545,1253456,14785894,256761935313,483724225826554962928220421], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case4 : Realizes 18 (shape 18 0 2 22 8) :=
  verify_sound 18 ⟨0,2,22,8⟩ words4.val words4.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words5 : { ws : List ℕ // verify 18 ⟨0,2,21,13⟩ ws = true } :=
  ⟨[240105,42320,12855433,2278640,12100005,6791521,7703680,8619398,5572137,
   2331657,16785518,11933126,502929,14978385,5290054,3186863,4653388,7455204,
   14140816,3541133,13666574,6439277,18022477,2681029750123757967,156526838079709710893815304], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case5 : Realizes 18 (shape 18 0 2 21 13) :=
  verify_sound 18 ⟨0,2,21,13⟩ words5.val words5.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words6 : { ws : List ℕ // verify 18 ⟨0,3,21,9⟩ ws = true } :=
  ⟨[103815,369679,475200,15016322,15249893,5323976,15867985,1120811,3185000,
   13840906,17020387,278705,3489284,6399022,3710411,5603530,13707267,4523234,
   7510314,11965476,8889857,13777289,148775,537644,18974473594317,659439674889669984708398474], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case6 : Realizes 18 (shape 18 0 3 21 9) :=
  verify_sound 18 ⟨0,3,21,9⟩ words6.val words6.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words7 : { ws : List ℕ // verify 18 ⟨0,4,22,0⟩ ws = true } :=
  ⟨[9548,344224,300514,501192,18031968,13796872,12003495,17076431,10695175,
   4623883,4273649,3154469,3491265,6718819,1551786,11712712,138690,2294183,
   1446406,11608177,4665610,8564801,16131623,14191118,241775,7638145,280639986180381234026774979], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case7 : Realizes 18 (shape 18 0 4 22 0) :=
  verify_sound 18 ⟨0,4,22,0⟩ words7.val words7.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys0 : List Key := [⟨0,0,24,6⟩,⟨0,0,23,11⟩,⟨0,1,23,7⟩,⟨0,1,22,12⟩,⟨0,2,22,8⟩,⟨0,2,21,13⟩,⟨0,3,21,9⟩,⟨0,4,22,0⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group0 : ∀ v ∈ keys0, Realizes 18 (shape 18 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case0, (List.forall_mem_cons.mpr ⟨case1, (List.forall_mem_cons.mpr ⟨case2, (List.forall_mem_cons.mpr ⟨case3, (List.forall_mem_cons.mpr ⟨case4, (List.forall_mem_cons.mpr ⟨case5, (List.forall_mem_cons.mpr ⟨case6, (List.forall_mem_cons.mpr ⟨case7, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words8 : { ws : List ℕ // verify 18 ⟨0,4,20,10⟩ ws = true } :=
  ⟨[144494,139760,268459,329895,15079712,16789825,11024645,6850927,13673931,
   7342569,180465,2144585,11930881,2563460,15115409,5645423,7378027,18098607,
   6407554,6669728,345124,16987208,10632195,8621580,463221186299367,210592139397265677204073777], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case8 : Realizes 18 (shape 18 0 4 20 10) :=
  verify_sound 18 ⟨0,4,20,10⟩ words8.val words8.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words9 : { ws : List ℕ // verify 18 ⟨0,5,20,6⟩ ws = true } :=
  ⟨[333955,82405,10541,7472,174504,1576337,4492544,10949836,14683617,
   11844002,11771941,11732352,12861575,2501770,13842800,7685125,11964497,15808619,
   17244710,18122767,1384519,5358832,17972622,12760553,4462881,509707687,633645035689089589344313834], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case9 : Realizes 18 (shape 18 0 5 20 6) :=
  verify_sound 18 ⟨0,5,20,6⟩ words9.val words9.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words10 : { ws : List ℕ // verify 18 ⟨0,5,19,11⟩ ws = true } :=
  ⟨[430277,570433,440619,564239,401479,14853672,14912656,17180681,17839396,
   2228400,11993200,3610959,1583371,13080677,17008000,10796101,5735560,13672966,
   18189350,15963492,2470030,11733287,17936458,8628333,11733163669079489,247161734295004670629815400], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case10 : Realizes 18 (shape 18 0 5 19 11) :=
  verify_sound 18 ⟨0,5,19,11⟩ words10.val words10.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words11 : { ws : List ℕ // verify 18 ⟨0,6,19,7⟩ ws = true } :=
  ⟨[173457,343565,308711,306447,174126,202120,269769,4495375,12716199,
   3157167,7414275,9476561,11781328,14947755,5355536,137570,6407178,9781635,
   13840418,17861956,12102031,8829002,4424097,1315335,2590060,17265233038,129521796418838061239189032], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case11 : Realizes 18 (shape 18 0 6 19 7) :=
  verify_sound 18 ⟨0,6,19,7⟩ words11.val words11.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words12 : { ws : List ℕ // verify 18 ⟨0,6,18,12⟩ ws = true } :=
  ⟨[172482,231791,306733,539852,328879,12427,2588817,8883601,3478737,
   17049602,16958699,2237665,3388897,14783495,12662209,6328784,14697770,7741636,
   3155115,15873361,17204487,10888708,6759467,13896896,410326095303484488,202270999139101672789353964], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case12 : Realizes 18 (shape 18 0 6 18 12) :=
  verify_sound 18 ⟨0,6,18,12⟩ words12.val words12.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words13 : { ws : List ℕ // verify 18 ⟨1,0,23,8⟩ ws = true } :=
  ⟨[15497,5638637,565414,13666660,15057097,13738474,17111108,6426159,4458784,
   7741805,9779725,9541671,1520843,14885376,7700803,9976993,13151402,14199010,
   1186831,9999884,14823911,8864832,5705088,18060385,115294349392,436614007302794336767737967], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case13 : Realizes 18 (shape 18 1 0 23 8) :=
  verify_sound 18 ⟨1,0,23,8⟩ words13.val words13.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words14 : { ws : List ℕ // verify 18 ⟨1,0,22,13⟩ ws = true } :=
  ⟨[3214,8437070,14756393,11844835,399621,9483271,10700268,11616716,6402176,
   11810032,14855373,4239626,1129475,6591010,4456999,9543744,18256355,13936656,
   12817520,7618730,11962545,16815300,12032449,13915399955462734117,209269906762869339074217231], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case14 : Realizes 18 (shape 18 1 0 22 13) :=
  verify_sound 18 ⟨1,0,22,13⟩ words14.val words14.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words15 : { ws : List ℕ // verify 18 ⟨1,1,22,9⟩ ws = true } :=
  ⟨[15777,435217,3375468,2500107,8586400,5480785,11574661,10589664,12028105,
   13845957,16294057,15209799,17119304,526883,13141440,4537601,1118668,10685805,
   17008932,14162312,11777480,4689420,7482575,4623665,6738209187904,201224213205644201479504290], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case15 : Realizes 18 (shape 18 1 1 22 9) :=
  verify_sound 18 ⟨1,1,22,9⟩ words15.val words15.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys1 : List Key := [⟨0,4,20,10⟩,⟨0,5,20,6⟩,⟨0,5,19,11⟩,⟨0,6,19,7⟩,⟨0,6,18,12⟩,⟨1,0,23,8⟩,⟨1,0,22,13⟩,⟨1,1,22,9⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group1 : ∀ v ∈ keys1, Realizes 18 (shape 18 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case8, (List.forall_mem_cons.mpr ⟨case9, (List.forall_mem_cons.mpr ⟨case10, (List.forall_mem_cons.mpr ⟨case11, (List.forall_mem_cons.mpr ⟨case12, (List.forall_mem_cons.mpr ⟨case13, (List.forall_mem_cons.mpr ⟨case14, (List.forall_mem_cons.mpr ⟨case15, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words16 : { ws : List ℕ // verify 18 ⟨1,2,23,0⟩ ws = true } :=
  ⟨[10467,46540,146947,4534561,17866882,10929289,4629611,17086658,11804145,
   7799309,441603,6391025,4655116,6652457,13836613,1221026,8858914,5814594,
   7355728,16105921,3550287,4403360,5449776,16031077,7507500,17178630,250703616478005301134603617], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case16 : Realizes 18 (shape 18 1 2 23 0) :=
  verify_sound 18 ⟨1,2,23,0⟩ words16.val words16.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words17 : { ws : List ℕ // verify 18 ⟨1,2,21,10⟩ ws = true } :=
  ⟨[15780,458852,537927,11835503,13737509,3310894,12731496,11994530,9667971,
   12588482,6664362,5325135,8423717,2108682,4399531,5775815,15746441,16989737,
   15992967,4200490,1556945,7718093,305552,1158660,9049700087242,481385460317404134707829839], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case17 : Realizes 18 (shape 18 1 2 21 10) :=
  verify_sound 18 ⟨1,2,21,10⟩ words17.val words17.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words18 : { ws : List ℕ // verify 18 ⟨1,3,21,6⟩ ws = true } :=
  ⟨[1283,13602,103440,80141,16127181,7669134,1486281,18133254,3545225,
   15939691,15732041,15998384,4654315,6654080,13972014,9669125,9444752,5576817,
   6367713,4308040,1131760,5476747,14852416,18202753,5751949,353381648,636278054398510163913911590], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case18 : Realizes 18 (shape 18 1 3 21 6) :=
  verify_sound 18 ⟨1,3,21,6⟩ words18.val words18.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words19 : { ws : List ℕ // verify 18 ⟨1,3,20,11⟩ ws = true } :=
  ⟨[1513,333199,265732,345249,17839215,7615939,15074504,3452452,5684744,
   2100558,2360752,7834026,9897316,1620103,16003083,11944142,2424966,7874757,
   3325131,173606,1584354,4627842,8397905,9646218,19609977249572227,90983936431712175978358277], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case19 : Realizes 18 (shape 18 1 3 20 11) :=
  verify_sound 18 ⟨1,3,20,11⟩ words19.val words19.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words20 : { ws : List ℕ // verify 18 ⟨1,4,20,7⟩ ws = true } :=
  ⟨[16719,501120,570405,213250,40303,11739248,5708258,274916,18285632,
   2566695,13634600,3385732,18036033,13709360,18126987,4631847,14925993,16918818,
   467111,5647398,9974211,333925,8893611,17971619,9448516,16349728145,232735158392056385723741420], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case20 : Realizes 18 (shape 18 1 4 20 7) :=
  verify_sound 18 ⟨1,4,20,7⟩ words20.val words20.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words21 : { ws : List ℕ // verify 18 ⟨1,4,19,12⟩ ws = true } :=
  ⟨[11821,399681,278668,461356,524737,17022054,1282530,9601293,7605806,
   566636,5281933,6295822,4767049,2495815,9972846,9450732,5604623,4658730,
   364591,13705423,17117293,330019,2473477,6593637,519078892084112650,366777289413654981752562209], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case21 : Realizes 18 (shape 18 1 4 19 12) :=
  verify_sound 18 ⟨1,4,19,12⟩ words21.val words21.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words22 : { ws : List ℕ // verify 18 ⟨1,5,19,8⟩ ws = true } :=
  ⟨[13638,213440,305413,369038,8706,170379,10951200,5291395,7816557,
   9972740,17178080,16814183,10598572,7710114,18268650,6398091,9504099,17865868,
   18089412,12657056,7617605,16030723,2426161,1490467,5740688,324711813190,428498312878961009453282447], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case22 : Realizes 18 (shape 18 1 5 19 8) :=
  verify_sound 18 ⟨1,5,19,8⟩ words22.val words22.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words23 : { ws : List ℕ // verify 18 ⟨1,5,18,13⟩ ws = true } :=
  ⟨[10383,167368,465186,298209,279847,99409,17281067,8732847,13703171,
   6405476,13058050,2237451,11937965,14927041,8758434,13938922,13778991,13894830,
   17170919,3511498,18323716,14201104,11993223,11048160,15217773583286994464,208088025067859459575385344], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case23 : Realizes 18 (shape 18 1 5 18 13) :=
  verify_sound 18 ⟨1,5,18,13⟩ words23.val words23.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys2 : List Key := [⟨1,2,23,0⟩,⟨1,2,21,10⟩,⟨1,3,21,6⟩,⟨1,3,20,11⟩,⟨1,4,20,7⟩,⟨1,4,19,12⟩,⟨1,5,19,8⟩,⟨1,5,18,13⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group2 : ∀ v ∈ keys2, Realizes 18 (shape 18 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case16, (List.forall_mem_cons.mpr ⟨case17, (List.forall_mem_cons.mpr ⟨case18, (List.forall_mem_cons.mpr ⟨case19, (List.forall_mem_cons.mpr ⟨case20, (List.forall_mem_cons.mpr ⟨case21, (List.forall_mem_cons.mpr ⟨case22, (List.forall_mem_cons.mpr ⟨case23, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words24 : { ws : List ℕ // verify 18 ⟨1,6,18,9⟩ ws = true } :=
  ⟨[3217,242825,296288,229477,331976,396608,471313,16069923,208932,
   2590128,3678381,11803791,5577263,3618278,15213927,12101008,11043916,13697201,
   1254896,7419921,4557134,6816013,5774657,4266348,5317065,1356544289896,55843585085078385986154723], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case24 : Realizes 18 (shape 18 1 6 18 9) :=
  verify_sound 18 ⟨1,6,18,9⟩ words24.val words24.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words25 : { ws : List ℕ // verify 18 ⟨2,0,24,0⟩ ws = true } :=
  ⟨[6275,10344,374985,9670730,13120591,4763721,18194925,17273216,6848961,
   15937031,7807117,14811344,7907720,7342124,17937742,12747182,10660903,15771019,
   4558346,16849064,15894979,8598833,9618467,17087809,103464,2471079,625554593132070602113561636], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case25 : Realizes 18 (shape 18 2 0 24 0) :=
  verify_sound 18 ⟨2,0,24,0⟩ words25.val words25.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words26 : { ws : List ℕ // verify 18 ⟨2,0,22,10⟩ ws = true } :=
  ⟨[16864,16718,16069649,14990417,9870662,2370081,12654638,17211877,8783200,
   1476899,14790125,12585478,9812209,14689316,18193797,11937092,5249130,5472365,
   12912131,12721199,9585765,5443688,16910696,7608688,498155513230472,356764310393207235808609680], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case26 : Realizes 18 (shape 18 2 0 22 10) :=
  verify_sound 18 ⟨2,0,22,10⟩ words26.val words26.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words27 : { ws : List ℕ // verify 18 ⟨2,1,22,6⟩ ws = true } :=
  ⟨[15408,15917,147758,14886435,1127683,13840901,17140160,11639985,12587431,
   1314885,15800330,8568209,14948453,4239530,1518087,17243144,9798863,11735341,
   16103972,12721480,9552289,11704864,10788098,297347,15742275,246819362,59519834536476120834982090], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case27 : Realizes 18 (shape 18 2 1 22 6) :=
  verify_sound 18 ⟨2,1,22,6⟩ words27.val words27.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words28 : { ws : List ℕ // verify 18 ⟨2,1,21,11⟩ ws = true } :=
  ⟨[6512,5423,461005,8819232,8731170,17006700,4720650,8961380,10915042,
   5349760,10991113,15764676,9805292,4659747,7378476,11549893,9675264,18170311,
   9515334,11933741,1518698,16814309,8847781,9570353,15941176036437036,365228379909226089743915265], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case28 : Realizes 18 (shape 18 2 1 21 11) :=
  verify_sound 18 ⟨2,1,21,11⟩ words28.val words28.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words29 : { ws : List ℕ // verify 18 ⟨2,2,21,7⟩ ws = true } :=
  ⟨[173,10336,333032,534592,6401162,18192456,16818665,12665092,3324449,
   5508514,13930577,15021323,16926083,11929063,9897095,243912,9814400,16129061,
   16089229,14787789,15795409,1482057,6699023,18166053,18072035,2522355854,85952357335136844941296169], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case29 : Realizes 18 (shape 18 2 2 21 7) :=
  verify_sound 18 ⟨2,2,21,7⟩ words29.val words29.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words30 : { ws : List ℕ // verify 18 ⟨2,2,20,12⟩ ws = true } :=
  ⟨[10381,9232,244899,180460,16030760,4306127,8754466,14986481,1196386,
   373286,6685121,3543498,8531397,1617104,6560773,16261547,9831907,17249834,
   18100303,14752076,9764966,5308561,13875312,10524066,325499440611961325,504541814521619408474354144], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case30 : Realizes 18 (shape 18 2 2 20 12) :=
  verify_sound 18 ⟨2,2,20,12⟩ words30.val words30.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words31 : { ws : List ℕ // verify 18 ⟨2,3,20,8⟩ ws = true } :=
  ⟨[11680,11752,343144,268814,132269,6589899,11575728,9961551,5734791,
   3318000,18297313,4702370,12102025,10566054,14926853,9571537,1575214,4557834,
   3579178,18088229,1245418,2501857,14193098,4595783,16298150,143962181008,206822062381681505858626058], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case31 : Realizes 18 (shape 18 2 3 20 8) :=
  verify_sound 18 ⟨2,3,20,8⟩ words31.val words31.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys3 : List Key := [⟨1,6,18,9⟩,⟨2,0,24,0⟩,⟨2,0,22,10⟩,⟨2,1,22,6⟩,⟨2,1,21,11⟩,⟨2,2,21,7⟩,⟨2,2,20,12⟩,⟨2,3,20,8⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group3 : ∀ v ∈ keys3, Realizes 18 (shape 18 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case24, (List.forall_mem_cons.mpr ⟨case25, (List.forall_mem_cons.mpr ⟨case26, (List.forall_mem_cons.mpr ⟨case27, (List.forall_mem_cons.mpr ⟨case28, (List.forall_mem_cons.mpr ⟨case29, (List.forall_mem_cons.mpr ⟨case30, (List.forall_mem_cons.mpr ⟨case31, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words32 : { ws : List ℕ // verify 18 ⟨2,3,19,13⟩ ws = true } :=
  ⟨[4521,1478,42507,201987,494944,12725738,8403329,11012105,2572551,
   9634187,9846001,3379657,2407937,12826085,15014403,11046024,17831277,11733265,
   1542503,17963278,6688077,332836,5322247,17993121,6341325715176563118,42327946489676150455406666], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case32 : Realizes 18 (shape 18 2 3 19 13) :=
  verify_sound 18 ⟨2,3,19,13⟩ words32.val words32.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words33 : { ws : List ℕ // verify 18 ⟨2,4,19,9⟩ ws = true } :=
  ⟨[9542,10369,428555,105932,11305,146862,429318,7837796,4557133,
   2406735,5505414,5351694,4457922,16781607,12830160,8831467,2133542,7513601,
   9864395,11646993,13083169,12895402,2273639,15843665,7771616,2204935275912,469677395440592143522149922], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case33 : Realizes 18 (shape 18 2 4 19 9) :=
  verify_sound 18 ⟨2,4,19,9⟩ words33.val words33.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words34 : { ws : List ℕ // verify 18 ⟨2,5,20,0⟩ ws = true } :=
  ⟨[17668,17643,10699,462150,306560,307725,137615,15077485,2336076,
   16827467,7671887,16791586,8755373,14912784,15933827,3319328,12031428,13679938,
   15735976,1261738,9584737,2366501,18330819,13873195,6603089,4199981,8390958,
   485310741735634098969677157], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case34 : Realizes 18 (shape 18 2 5 20 0) :=
  verify_sound 18 ⟨2,5,20,0⟩ words34.val words34.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words35 : { ws : List ℕ // verify 18 ⟨2,5,18,10⟩ ws = true } :=
  ⟨[6216,5408,16431,45382,263589,102945,458953,3713549,9769201,
   14827628,14127377,3515621,1224772,14881159,10521125,15807944,2440711,12956680,
   12593391,6659331,12009536,6728133,7344419,12105839,12071201,319242219241741,511430009050253604383170916], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case35 : Realizes 18 (shape 18 2 5 18 10) :=
  verify_sound 18 ⟨2,5,18,10⟩ words35.val words35.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words36 : { ws : List ℕ // verify 18 ⟨2,6,18,6⟩ ws = true } :=
  ⟨[13361,11808,240040,207121,374215,403598,132487,300045,15767945,
   16919941,18223175,1348016,16850958,16295975,1519107,1220994,14850569,10489038,
   17965411,2592073,14763171,9544199,6569472,13087808,7355523,9647275,213362850,
   369260774421026590411954304], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case36 : Realizes 18 (shape 18 2 6 18 6) :=
  verify_sound 18 ⟨2,6,18,6⟩ words36.val words36.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words37 : { ws : List ℕ // verify 18 ⟨2,6,17,11⟩ ws = true } :=
  ⟨[2481,8335,105745,71720,274890,76944,13603,464192,11976999,
   10781057,12071040,14791138,14123534,4535502,8565038,8764582,1348719,12649639,
   18038944,15975785,7416353,10983559,15046753,3519012,1477904,18372841633517991,309766635690400593620282541], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case37 : Realizes 18 (shape 18 2 6 17 11) :=
  verify_sound 18 ⟨2,6,17,11⟩ words37.val words37.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys4 : List Key := [⟨2,3,19,13⟩,⟨2,4,19,9⟩,⟨2,5,20,0⟩,⟨2,5,18,10⟩,⟨2,6,18,6⟩,⟨2,6,17,11⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group4 : ∀ v ∈ keys4, Realizes 18 (shape 18 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case32, (List.forall_mem_cons.mpr ⟨case33, (List.forall_mem_cons.mpr ⟨case34, (List.forall_mem_cons.mpr ⟨case35, (List.forall_mem_cons.mpr ⟨case36, (List.forall_mem_cons.mpr ⟨case37, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def catalogue : List Key := keys0 ++ (keys1 ++ (keys2 ++ (keys3 ++ (keys4))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive : keys 18 = catalogue := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem realize {v : Key} (h : v ∈ keys 18) : Realizes 18 (shape 18 v.t v.f v.p v.k) := by
  rw [exhaustive] at h
  simp only [catalogue,List.mem_append] at h
  rcases h with h | h | h | h | h
  · exact group0 _ h
  · exact group1 _ h
  · exact group2 _ h
  · exact group3 _ h
  · exact group4 _ h

end BHP.SmallishVerifier.Order18
end

open BHP SimpleGraph AlspachConjecture
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2]
  rintro n hn h1 h2 h3 a hb ht hc ⟨u,v,w,x,y,z⟩ ⟨hh,hs⟩ upper cut
  have ha : IsAncestorList n a := ⟨hb,ht,u,v,w,x,y,z⟩
  obtain rfl | rfl : n = 17 ∨ n = 18 := by omega
  · obtain ⟨key,mem,e⟩ := SmallishVerifier.smallish_key (by decide : 17 ≤ 17) ha hh hs
    rw [e]
    exact SmallishVerifier.Order17.realize mem
  · obtain ⟨key,mem,e⟩ := SmallishVerifier.smallish_key (by decide : 17 ≤ 18) ha hh hs
    rw [e]
    exact SmallishVerifier.Order18.realize mem
