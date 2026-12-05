import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H2_R1_H1_R1

/-! Checked decompositions for orders 15 and 16. -/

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

theorem smallish_key {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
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

namespace BHP.SmallishVerifier.Order15

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item0 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨0,0,18,0⟩, verify_sound 15 ⟨0,0,18,0⟩ [462887,1486089,5320806,6654080,12594276,4403559,2136323,11832357,15080776,6588874,12911017,2341069,14026090,5480586,13744292,1516712,305224,13863941,14477752272285539018853] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item1 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨0,0,16,10⟩, verify_sound 15 ⟨0,0,16,10⟩ [6722912,7636171,11672750,10879431,1123456,2433060,4621482,9445771,7545197,2523243,7611841,10924166,167138,5508425,1390700,2568387,120336467407012,5032830052104623166670] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item2 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨0,1,16,6⟩, verify_sound 15 ⟨0,1,16,6⟩ [168390,1114374,341067,12760265,13869412,14985356,13632771,3189986,10598571,7538979,4489379,10528172,14954603,394375,6306219,8466628,1223111,72590602,13324616746466823842028] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item3 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨0,2,15,7⟩, verify_sound 15 ⟨0,2,15,7⟩ [459872,143431,9806026,6335618,9703585,12791105,2559144,8721774,6759488,14817509,15007980,10630178,5647593,7605581,12891296,432228,7381411,305542219,2552897009444835505507] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item4 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨0,3,14,8⟩, verify_sound 15 ⟨0,3,14,8⟩ [361638,99787,427304,3222823,3614021,5673198,8754316,6399402,6324391,13863084,2398218,371149,239716,15083776,12689547,2497793,14948420,10067515810,14171039220121294080454] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item5 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨0,4,13,9⟩, verify_sound 15 ⟨0,4,13,9⟩ [366861,77034,232808,229506,6594625,9449611,11996236,4632743,14918762,5249162,335918,2098285,7384390,14754980,5452046,1358245,12681642,4678400517505,12142686392378414472609] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item6 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨1,0,16,7⟩, verify_sound 15 ⟨1,0,16,7⟩ [7177,2561060,9808100,6694981,3579140,8399305,15108200,6762669,368834,1123661,7741475,5579179,12584259,14910667,460132,9540749,12946628,211159269,16639445084906588444996] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item7 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨1,1,15,8⟩, verify_sound 15 ⟨1,1,15,8⟩ [4263,402701,6467656,4240579,3549223,9507150,5669001,12952007,1412550,10851368,10489126,14006279,10586311,4391211,362728,15081634,1520704,413703245220,15718971486665932221673] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item8 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨1,2,14,9⟩, verify_sound 15 ⟨1,2,14,9⟩ [3532,332006,73898,5669956,10487020,3386792,1149226,5606734,6435235,8749449,4556237,6666304,9904461,1250409,5247239,12788962,1193992,12404114262188,15434528850907478921312] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item9 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨1,3,15,0⟩, verify_sound 15 ⟨1,3,15,0⟩ [3110,266663,333228,231561,14691589,12694983,5252481,1053031,2301099,2562217,10551399,8466624,3421227,10588201,13836587,11866510,5388386,9897286,10912136,16897474500315365935144] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item10 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨1,3,13,10⟩, verify_sound 15 ⟨1,3,13,10⟩ [12611,303562,111812,237998,11993185,11830284,10526861,1254562,4429162,13635745,13050950,2229484,7348582,14787972,9669805,11539714,14885186,187169413007788,15608368846756399555723] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item11 : {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  ⟨⟨1,4,13,6⟩, verify_sound 15 ⟨1,4,13,6⟩ [5322,45517,302086,366981,469122,6531074,1159179,1389704,6399336,9445482,11996236,3291405,12817421,6722606,4595777,8685930,13864105,7410827,134260167,7128808015556359041316] (by decide +kernel)⟩

private def checked : List {v : Key // Realizes 15 (shape 15 v.t v.f v.p v.k)} :=
  [item0, item1, item2, item3, item4, item5, item6, item7, item8, item9, item10, item11]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive : keys 15 = checked.map Subtype.val := by decide +kernel

theorem realize {v : Key} (h : v ∈ keys 15) : Realizes 15 (shape 15 v.t v.f v.p v.k) := by
  rw [exhaustive, List.mem_map] at h
  obtain ⟨w, _, rfl⟩ := h
  exact w.property

end BHP.SmallishVerifier.Order15

namespace BHP.SmallishVerifier.Order16

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item0 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨0,0,18,6⟩, verify_sound 16 ⟨0,0,18,6⟩ [16024898,13045861,8501575,8817666,6338799,1188877,1290255,11711688,4527399,13959627,6422794,13938050,12926088,15900715,11642048,12716259,12785097,1219938,204977602,420778308481957868577222] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item1 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨0,0,17,11⟩, verify_sound 16 ⟨0,0,17,11⟩ [14102735,11931655,10590656,7738785,10913800,3285359,4536385,13871300,4501774,6727138,1418572,499787,5352591,7415982,3390505,8627366,396325,6759153291072585,153937288011119551684775] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item2 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨0,1,17,7⟩, verify_sound 16 ⟨0,1,17,7⟩ [146849,7382504,275657,4265219,11642242,12812707,9804110,15905089,11679015,1422661,14811528,5348813,10629315,9608674,5704000,3147822,8461446,15926667,216375631,307297658910327139875937] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item3 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨0,2,16,8⟩, verify_sound 16 ⟨0,2,16,8⟩ [396577,4297,12846153,9803791,1147150,6753410,10665378,2337797,14917771,14004453,1414253,2601128,7775690,8728719,10492966,9780260,11648200,14102592,212001328461,162964634435089705667853] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item4 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨0,3,15,9⟩, verify_sound 16 ⟨0,3,15,9⟩ [437295,500939,407972,6327309,3578952,15904010,9583851,7616516,8397926,1128586,7517441,5443657,9475530,13077831,4569315,12850250,6302796,2109485,5613839137802,42813819253022872972398] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item5 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨0,4,16,0⟩, verify_sound 16 ⟨0,4,16,0⟩ [299011,132298,277539,145731,6404332,14685608,8567201,3641547,9635877,2462959,13871590,12589226,12852526,1356810,364975,11581516,7450914,8459652,13707531,241129,426577612196911884804302] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item6 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨0,4,14,10⟩, verify_sound 16 ⟨0,4,14,10⟩ [199083,500897,472161,176168,8526211,7767232,16064866,15016972,14685416,12851492,5308685,3478894,2403820,13933642,4197550,7831905,10522983,15935619,75296350122286,48528062669409174600962] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item7 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨0,5,14,6⟩, verify_sound 16 ⟨0,5,14,6⟩ [73868,170126,104878,466412,106700,5280073,14725288,7386594,2100516,5570703,11711712,13636714,11668961,7647240,15049129,7676395,2466822,14756326,12815402,438346955,238996566860146951958785] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item8 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨0,5,13,11⟩, verify_sound 16 ⟨0,5,13,11⟩ [268621,137600,467309,244997,262627,9767115,9669792,12756459,73866,1384841,7386222,15040620,1457282,4437068,14824742,5291213,5744866,15011169,2750264060710025,124479114354854064433318] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item9 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨1,0,17,8⟩, verify_sound 16 ⟨1,0,17,8⟩ [14379,15905899,14127374,12724297,6628491,1550343,13896745,298126,7808171,6295624,13698375,1254760,2309381,494987,16136359,2110668,7438728,13964324,83958540679,269400225160785154116073] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item10 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨1,1,16,9⟩, verify_sound 16 ⟨1,1,16,9⟩ [10436,244749,4299948,10784803,14093798,8754220,9507174,9867499,14910954,14949769,6563918,6326656,13992170,9439653,15088709,6368364,10652928,1358984,15396828790113,267126617875575547795561] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item11 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨1,2,17,0⟩, verify_sound 16 ⟨1,2,17,0⟩ [11332,394662,238688,9766124,4300236,9642061,2294894,11646086,1187177,11581773,10887620,7780712,10493986,5323904,6467695,15994029,6306986,16064679,9612302,16023628,453836175400138841425387] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item12 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨1,2,15,10⟩, verify_sound 16 ⟨1,2,15,10⟩ [5452,495723,15397,13866177,7736512,13842528,13993096,3576264,13941834,395310,302186,8886570,9541058,4401607,5312905,11809255,11830530,8393062,46700635305031,345110052915360299024750] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item13 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨1,3,15,6⟩, verify_sound 16 ⟨1,3,15,6⟩ [5230,396713,137639,238952,5441927,15776071,1212771,8392002,5552271,4593005,3447143,6757440,10880200,9450538,4209923,10916943,1125512,6693295,14750016,418678126,385001252476189076273413] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item14 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨1,3,14,11⟩, verify_sound 16 ⟨1,3,14,11⟩ [12491,441379,332870,367887,7641539,8751552,9798020,11965923,10957826,1325413,9503949,3153348,7383458,5350798,8720870,340228,4436013,9608682,5914688022941888,381558668272572318163367] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item15 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨1,4,14,7⟩, verify_sound 16 ⟨1,4,14,7⟩ [6306,98791,36102,208900,10341,16065636,7384172,277862,15111520,5516711,11608297,2330990,12727361,1490090,9582816,15016355,12664110,1349956,12859429,14263071206,393139468716081551815015] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item16 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨1,5,13,8⟩, verify_sound 16 ⟨1,5,13,8⟩ [8327,171010,334916,102888,399529,109606,5646542,3447040,3191820,2505131,5254349,5743658,9569357,7770497,13907983,15961538,6793220,12029257,5617704,287099528266,168028046770895102944491] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item17 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨2,0,18,0⟩, verify_sound 16 ⟨2,0,18,0⟩ [13538,1135,1413576,7637316,10590574,7517455,8460293,16094528,5444066,1392041,12622127,4307328,8793379,14693415,12924357,12788071,14757286,7676931,1187842,12723363,419594338287101558464736] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item18 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨2,0,16,10⟩, verify_sound 16 ⟨2,0,16,10⟩ [3462,5386,8630337,10557568,9873452,4304302,9583819,12756196,3572079,14719235,1157605,9769038,5250414,12948714,3158505,13697505,13837384,15801800,247539635263661,7469067015160794786857] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item19 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨2,1,16,6⟩, verify_sound 16 ⟨2,1,16,6⟩ [9258,4482,365030,14685379,13999584,8595941,307463,11613672,5473539,11569609,13870563,2273290,9503075,2336902,12685582,13930504,6761645,15765740,3487169,214251681,433360501392351254688812] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item20 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨2,1,15,11⟩, verify_sound 16 ⟨2,1,15,11⟩ [12298,15431,80293,13929738,12620231,8749285,11675759,441545,12720174,15042822,4501698,8787424,7376042,2506017,14845416,15014243,13863940,10532201,3841696082533636,230670815530166888216581] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item21 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨2,2,15,7⟩, verify_sound 16 ⟨2,2,15,7⟩ [3082,3372,212224,172096,10887369,10946733,11801068,1192010,12590177,6761603,15079779,7477294,5553574,7612901,13999586,13734952,306223,7410081,11712802,7856390569,13543673373102924956964] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item22 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨2,3,14,8⟩, verify_sound 16 ⟨2,3,14,8⟩ [13385,1352,376195,44175,204930,6301869,8564800,2268257,14132576,6399434,3318799,11615559,8627331,231877,463180,12948526,1259629,15959174,13906218,495234455912,87474619552092260603368] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item23 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨2,4,13,9⟩, verify_sound 16 ⟨2,4,13,9⟩ [9568,10286,273543,307279,434635,6287,16001125,2528490,15970563,15076393,1281164,11601315,2262375,13968512,5636358,14094374,9542082,9615367,6695403,2209936979430,130138652046398804339872] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item24 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨2,5,14,0⟩, verify_sound 16 ⟨2,5,14,0⟩ [196,12495,499883,143522,112103,268455,12514,9645443,15081827,7677389,13641897,3638730,14822818,1411364,14942310,13798438,1391751,7345193,11993577,8466765,1124488,463985457235161186931105] (by decide +kernel)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def item25 : {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  ⟨⟨2,5,12,10⟩, verify_sound 16 ⟨2,5,12,10⟩ [14370,7456,342406,112781,501154,174472,234504,205931,14943469,7713964,15994049,2463177,11833672,3474732,4297800,6667650,4238784,7844874,15929571,539213985878080,87702131269718655637959] (by decide +kernel)⟩

private def checked : List {v : Key // Realizes 16 (shape 16 v.t v.f v.p v.k)} :=
  [item0, item1, item2, item3, item4, item5, item6, item7, item8, item9, item10, item11, item12, item13, item14, item15, item16, item17, item18, item19, item20, item21, item22, item23, item24, item25]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive : keys 16 = checked.map Subtype.val := by decide +kernel

theorem realize {v : Key} (h : v ∈ keys 16) : Realizes 16 (shape 16 v.t v.f v.p v.k) := by
  rw [exhaustive, List.mem_map] at h
  obtain ⟨w, _, rfl⟩ := h
  exact w.property

end BHP.SmallishVerifier.Order16

open BHP SimpleGraph AlspachConjecture
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1]
  rintro n hn h1 h2 h3 a hb ht hc ⟨u,v,w,x,y,z⟩ ⟨hh,hs⟩ upper cut
  have ha : IsAncestorList n a := ⟨hb,ht,u,v,w,x,y,z⟩
  obtain rfl | rfl : n = 15 ∨ n = 16 := by omega
  · obtain ⟨key,mem,e⟩ := SmallishVerifier.smallish_key (by decide : 15 ≤ 15) ha hh hs
    rw [e]
    exact SmallishVerifier.Order15.realize mem
  · obtain ⟨key,mem,e⟩ := SmallishVerifier.smallish_key (by decide : 15 ≤ 16) ha hh hs
    rw [e]
    exact SmallishVerifier.Order16.realize mem
