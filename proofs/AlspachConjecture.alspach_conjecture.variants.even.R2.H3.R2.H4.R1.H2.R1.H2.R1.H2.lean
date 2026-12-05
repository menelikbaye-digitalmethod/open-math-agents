import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1_H2_R1

/-! The small-order construction at order 24. -/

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

/- SmallishOrder24 -/
section
namespace BHP.SmallishVerifier.Order24

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words0 : { ws : List ℕ // verify 24 ⟨0,2,45,7⟩ ws = true } :=
  ⟨[317872,262859,4698726,17942606,22160459,1147565,16791114,11056215,21277837,
   1199822,22499536,5261813,15011020,3621527,3460780,1445999,10690784,11787470,
   17280610,11150020,8969230,22092342,9487751,8793507,12066214,19935530,5684417,
   4201159,24263277,5473650,18437236,17193601,2433169,5820043,7970979,11181708,
   24609333,24756331,8454445,17368677,2514373,1810934,19114484,15902247,9914581,
   15798857,24292050,9150058561,69145751442606348233668930801220010], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case0 : Realizes 24 (shape 24 0 2 45 7) :=
  verify_sound 24 ⟨0,2,45,7⟩ words0.val words0.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words1 : { ws : List ℕ // verify 24 ⟨0,2,44,12⟩ ws = true } :=
  ⟨[272470,701575,15225574,19015918,11650519,23537322,87079,12766569,12924180,
   23714863,1629763,21142634,20260481,24545892,5965091,6588912,6006282,23315748,
   7034604,7423561,23167153,3775876,12698351,5843981,11601038,9457871,2294482,
   12045584,15316482,17844911,10958071,9145831,14690860,12849794,11803062,22168136,
   1314476,1263275,5734658,21076139,5789121,14133825,21568113,16332324,23744012,
   142576,240001901068386699,417359111580103596550523219432147078], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case1 : Realizes 24 (shape 24 0 2 44 12) :=
  verify_sound 24 ⟨0,2,44,12⟩ words1.val words1.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words2 : { ws : List ℕ // verify 24 ⟨0,2,43,17⟩ ws = true } :=
  ⟨[347152,8747,15904836,4620620,16994927,11716040,1807618,8018002,4434470,
   22024647,7714511,12782088,9110068,13182369,22453522,19236032,23692868,22549804,
   11951733,21351602,14396099,18461956,10127827,672204,1381029,24774148,13974832,
   5349430,24820745,108238,3387927,19602598,24717992,17504551,6667694,18418741,
   21304397,2723956,24677742,22128942,2857231,20135463,1608036,3688940,1364142,
   267159242050198456339959,585702367411429816952111472085833138], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case2 : Realizes 24 (shape 24 0 2 43 17) :=
  verify_sound 24 ⟨0,2,43,17⟩ words2.val words2.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words3 : { ws : List ℕ // verify 24 ⟨0,3,44,8⟩ ws = true } :=
  ⟨[447627,232791,107179,22518066,24576706,11056850,10687220,12894918,10673455,
   433420,13981838,9550976,9688261,6411828,19084385,20384791,13052419,22756738,
   2699817,604883,24315912,12092656,7356804,16095681,15049873,18598248,15997477,
   5327920,9059859,21569863,2654864,3786226,6348464,4268464,1366116,20231348,
   15378503,14259607,21435981,16361506,8540534,7512118,361866,21026198,22195443,
   5365216,12161442,565111561778,310768573564879161888997481584568466], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case3 : Realizes 24 (shape 24 0 3 44 8) :=
  verify_sound 24 ⟨0,3,44,8⟩ words3.val words3.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words4 : { ws : List ℕ // verify 24 ⟨0,3,43,13⟩ ws = true } :=
  ⟨[459461,732329,54478,24694032,17971525,4278935,22514030,12823823,3818699,
   3169703,13111539,22365452,15258871,10998061,24511699,14161579,9055776,21171937,
   671820,3191976,16024759,1791274,23300787,3464524,16332913,12160431,5751028,
   6738256,2304599,11836420,15355047,19159177,23184045,625350,20418666,11942322,
   2363825,19271728,13899938,17401312,19605568,13242950,11544833,6444041,19051047,
   9517777,26821866553368168565,527832024207733036707178979140157897], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case4 : Realizes 24 (shape 24 0 3 43 13) :=
  verify_sound 24 ⟨0,3,43,13⟩ words4.val words4.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words5 : { ws : List ℕ // verify 24 ⟨0,3,42,18⟩ ws = true } :=
  ⟨[70373,362963,144107,12950096,8639947,15106113,12898737,19252500,1652933,
   10574208,24203889,2721522,8893742,11132431,16898606,7659141,21212262,23336039,
   3824209,22774411,15732004,10059910,6825014,13782539,13680010,6333165,15807659,
   14156499,4316658,6984239,12855810,23382285,5985390,11245959,17512853,21125473,
   22103209,11064805,10780850,14929578,15974435,13878325,22286560,19287232,21302544,
   546813719504861068827633140,879450406280716348415620849665150386], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case5 : Realizes 24 (shape 24 0 3 42 18) :=
  verify_sound 24 ⟨0,3,42,18⟩ words5.val words5.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words6 : { ws : List ℕ // verify 24 ⟨0,4,43,9⟩ ws = true } :=
  ⟨[318593,559594,679377,533874,16095308,13255369,19541505,8608303,18981952,
   1126099,9653895,16865955,14164146,240011,16258601,11083470,19443319,16331493,
   9157860,4303021,20324777,7429547,21442273,3805719,4659382,313484,22068354,
   22517803,2761390,11222452,24446208,166509,3317293,7751344,5720339,19084533,
   21181093,14785075,2545768,23115080,105742,22036804,10706611,511121,11183744,
   9912709,20038695,13950259661870,379062398116039327142470155475044426], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case6 : Realizes 24 (shape 24 0 4 43 9) :=
  verify_sound 24 ⟨0,4,43,9⟩ words6.val words6.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words7 : { ws : List ℕ // verify 24 ⟨0,4,42,14⟩ ws = true } :=
  ⟨[40041,9803,706691,264387,18324916,1231556,1616085,10914179,9002133,
   19967248,21604535,8444275,3886272,2148791,4200148,5946886,21473004,22362326,
   15377975,11934178,17442213,626958,19109514,7997738,6733431,2109680,4751696,
   5813967,14813425,15316236,23629230,15871720,23309474,1162598,1491054,706127,
   4523401,21349064,8622481,10063214,16499082,22250050,11242664,23483808,17485202,
   6591956,671625515140881898516,983105039140865618005465014319827399], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case7 : Realizes 24 (shape 24 0 4 42 14) :=
  verify_sound 24 ⟨0,4,42,14⟩ words7.val words7.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys0 : List Key := [⟨0,2,45,7⟩,⟨0,2,44,12⟩,⟨0,2,43,17⟩,⟨0,3,44,8⟩,⟨0,3,43,13⟩,⟨0,3,42,18⟩,⟨0,4,43,9⟩,⟨0,4,42,14⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group0 : ∀ v ∈ keys0, Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case0, (List.forall_mem_cons.mpr ⟨case1, (List.forall_mem_cons.mpr ⟨case2, (List.forall_mem_cons.mpr ⟨case3, (List.forall_mem_cons.mpr ⟨case4, (List.forall_mem_cons.mpr ⟨case5, (List.forall_mem_cons.mpr ⟨case6, (List.forall_mem_cons.mpr ⟨case7, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words8 : { ws : List ℕ // verify 24 ⟨0,4,41,19⟩ ws = true } :=
  ⟨[98837,413747,722501,432706,15270281,11848166,3779724,16360785,22364353,
   14306023,16496297,17906797,14259528,3920395,4243624,23564819,22418891,23672332,
   13044427,22168791,21177416,317866,20629634,16386442,21077541,12131601,18979084,
   14898195,7816841,13348001,22599695,20995524,7700950,23419984,16159984,9969699,
   24283185,4424243,8036354,3870917,19160682,9484401,13636321,11152871,8857814,
   8172911904961850776001925356,545600951904652177775973305601907374], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case8 : Realizes 24 (shape 24 0 4 41 19) :=
  verify_sound 24 ⟨0,4,41,19⟩ words8.val words8.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words9 : { ws : List ℕ // verify 24 ⟨0,5,44,0⟩ ws = true } :=
  ⟨[530923,230871,239924,13768,137682,19552812,23613644,2477101,6622368,
   764404,14756416,5885999,11190454,21084877,24689761,19925303,4905577,1662091,
   24225483,9901414,13770224,20625640,4737281,18956021,3710636,8729314,4470351,
   22035729,14013489,5553770,1446992,6725189,16887027,24335661,17996870,6557270,
   8801844,23072354,5911048,21434378,20352708,13088418,17967625,7351881,2668932,
   8069484,5934273,10527761,17551726,606467552279407754421509527073166762], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case9 : Realizes 24 (shape 24 0 5 44 0) :=
  verify_sound 24 ⟨0,5,44,0⟩ words9.val words9.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words10 : { ws : List ℕ // verify 24 ⟨0,5,42,10⟩ ws = true } :=
  ⟨[444965,44307,462481,472074,637684,23496360,240271,10694386,3850662,
   4859393,15292744,11636750,18154690,24349325,17968621,4501071,5877972,2364534,
   20001327,17026420,8030724,18193833,15373380,1819922,8412368,12860599,5636790,
   16484358,6445673,1704487,309654,7520660,17151587,10164394,165584,20463268,
   22578438,4786602,3549809,11554476,19544137,12231926,16129603,8621367,13786216,
   1359171,5845038,517288361711174,797735860379566612025406920452396375], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case10 : Realizes 24 (shape 24 0 5 42 10) :=
  verify_sound 24 ⟨0,5,42,10⟩ words10.val words10.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words11 : { ws : List ℕ // verify 24 ⟨0,5,41,15⟩ ws = true } :=
  ⟨[81632,497232,501485,350225,664930,21417283,3316097,6897205,7414368,
   22447562,13273719,15271524,5872913,23756900,4554922,4438721,3351063,20426470,
   9487012,19306626,13084931,17086579,6836943,10169546,19021495,11946261,3874389,
   16395779,24290990,17206560,9129428,4605229,1427141,14688642,8822081,21119686,
   15106380,20590763,7733833,18586798,12009549,19218659,18025204,22070341,17965415,
   21144289,12305802271747833705154,44515459022817461465718762806393103], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case11 : Realizes 24 (shape 24 0 5 41 15) :=
  verify_sound 24 ⟨0,5,41,15⟩ words11.val words11.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words12 : { ws : List ℕ // verify 24 ⟨0,6,42,6⟩ ws = true } :=
  ⟨[401934,11432,66982,87795,697988,623976,16986423,6017607,11152999,
   8828975,14880178,6441643,16896555,3396817,23565934,18089142,476503,5317970,
   22363382,14309701,13697239,17501549,250032,18338003,6577554,8634420,23150898,
   10506860,4663335,17410132,9945216,2339852,18896439,1742038,22490703,17109100,
   16127275,20624077,7807569,24217154,6589706,11666823,15808813,15449091,23365355,
   2663560,20066848,15848868,157912241,138144807106396360093968857097852434], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case12 : Realizes 24 (shape 24 0 6 42 6) :=
  verify_sound 24 ⟨0,6,42,6⟩ words12.val words12.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words13 : { ws : List ℕ // verify 24 ⟨0,6,41,11⟩ ws = true } :=
  ⟨[47365,612785,695332,698479,109952,674865,14266656,16964052,24362642,
   16823018,21104931,7933128,17536482,16883404,10732687,1815874,17913451,20698120,
   22610635,12686065,19289258,6796517,9970349,11600110,17504676,17841541,16470088,
   23701763,18294838,21022797,5710987,17483251,15093779,8006185,22123814,16044400,
   24197254,9119476,374214,6376545,17211527,1558731,5872002,5253266,4937152,
   1334633,24594851,8277759408842060,916748608269025241108275806682140874], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case13 : Realizes 24 (shape 24 0 6 41 11) :=
  verify_sound 24 ⟨0,6,41,11⟩ words13.val words13.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words14 : { ws : List ℕ // verify 24 ⟨0,6,40,16⟩ ws = true } :=
  ⟨[762475,563907,166932,170089,460258,664982,7625121,14942339,18427957,
   10625381,10136166,2107684,17150419,17979117,187697,2281196,4787635,10568358,
   2765289,7940512,21552164,2458322,7683757,14932146,2740593,1625195,10768419,
   20645461,17016431,4426448,16789748,23636489,1391330,18225736,11754998,19183072,
   15252653,11147799,23548021,6787437,6570158,12768483,1678824,22395020,24132114,
   8460429,618949378686746042419853,230057408554440577135024346127974504], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case14 : Realizes 24 (shape 24 0 6 40 16) :=
  verify_sound 24 ⟨0,6,40,16⟩ words14.val words14.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words15 : { ws : List ℕ // verify 24 ⟨0,7,41,7⟩ ws = true } :=
  ⟨[435748,412359,16427,509590,201737,76292,513047,2367221,16097427,
   9517776,3159781,13128006,21053798,21367022,15444651,10989617,19147371,9678564,
   4896321,13211191,6566563,398916,16974371,3916051,19367185,15949396,8038090,
   20462881,4306630,22562897,13147242,2119853,9550219,9099319,9834830,20655662,
   2870501,3871176,10494113,5950543,21010856,8001037,15116885,20236736,23140977,
   21398756,16166528,10095973,7054265390,44586411891691938726713604739351765], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case15 : Realizes 24 (shape 24 0 7 41 7) :=
  verify_sound 24 ⟨0,7,41,7⟩ words15.val words15.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys1 : List Key := [⟨0,4,41,19⟩,⟨0,5,44,0⟩,⟨0,5,42,10⟩,⟨0,5,41,15⟩,⟨0,6,42,6⟩,⟨0,6,41,11⟩,⟨0,6,40,16⟩,⟨0,7,41,7⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group1 : ∀ v ∈ keys1, Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case8, (List.forall_mem_cons.mpr ⟨case9, (List.forall_mem_cons.mpr ⟨case10, (List.forall_mem_cons.mpr ⟨case11, (List.forall_mem_cons.mpr ⟨case12, (List.forall_mem_cons.mpr ⟨case13, (List.forall_mem_cons.mpr ⟨case14, (List.forall_mem_cons.mpr ⟨case15, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words16 : { ws : List ℕ // verify 24 ⟨0,7,40,12⟩ ws = true } :=
  ⟨[394871,469202,370384,282310,443779,212480,495108,15048757,11092593,
   10509967,23111843,6001229,4316693,18189655,373014,11981828,13979854,21089476,
   6361513,8081423,624914,19531203,11176391,9947380,10029230,17979762,99842,
   6988427,21606577,7785969,6326501,17193518,8948151,8108168,21135629,20253065,
   1411817,20066318,5545480,7353548,22260915,1281316,3704296,9777749,5834485,
   23574026,22395990,587215509819408102,650465155683454953024865363527279052], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case16 : Realizes 24 (shape 24 0 7 40 12) :=
  verify_sound 24 ⟨0,7,40,12⟩ words16.val words16.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words17 : { ws : List ℕ // verify 24 ⟨0,7,39,17⟩ ws = true } :=
  ⟨[435317,213443,47823,580235,368292,496948,433457,17445974,6965783,
   1606103,11706477,23115015,8427662,24527136,10169875,19582378,11212876,5835505,
   11158611,2441444,22380976,4722152,21740782,1123530,282054,12865679,8752310,
   19271208,15293100,3784234,18055846,1301924,16173104,6661267,16064128,22581637,
   7504018,23071379,3759712,2458798,12962278,9849909,2271701,16790149,16440578,
   10804324,8941913113838922055759027,755711359187861328794006110834283840], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case17 : Realizes 24 (shape 24 0 7 39 17) :=
  verify_sound 24 ⟨0,7,39,17⟩ words17.val words17.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words18 : { ws : List ℕ // verify 24 ⟨0,8,40,8⟩ ws = true } :=
  ⟨[143082,275939,741394,688749,557163,316130,544960,700499,12229319,
   19127782,17512619,13212018,24413682,5996962,19960041,1221104,23470210,18327652,
   13687111,24549523,2759850,19215089,1742306,1616306,14090724,14754342,23238699,
   4663606,5555651,8763431,8716594,14988400,18469037,15438482,18946389,24399349,
   9056416,8855152,9980021,9818147,20027909,12046882,8609301,2807911,18228373,
   11542028,20394006,12626436,608195162599,189743356856832497565465912741904448], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case18 : Realizes 24 (shape 24 0 8 40 8) :=
  verify_sound 24 ⟨0,8,40,8⟩ words18.val words18.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words19 : { ws : List ℕ // verify 24 ⟨0,8,39,13⟩ ws = true } :=
  ⟨[14664,37442,377442,411274,697350,133520,471188,219785,12598514,
   22630755,9683436,14170324,9901655,16374155,10638512,5688546,9126992,23377248,
   19607214,24822931,7802519,1376491,15928490,23311397,16165570,21011778,3292214,
   14327878,16035025,8520367,8951174,10782310,20093067,20481774,2802240,24192544,
   7734851,3494960,24682120,17537609,5481035,23532271,14398048,4494605,3586088,
   20269603,16400387,6507339088027463799,50003913526169082175946273626279203], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case19 : Realizes 24 (shape 24 0 8 39 13) :=
  verify_sound 24 ⟨0,8,39,13⟩ words19.val words19.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words20 : { ws : List ℕ // verify 24 ⟨0,8,38,18⟩ ws = true } :=
  ⟨[286098,466676,595188,315011,560274,760165,13766,437270,17126902,
   10986514,19115721,5949524,22286030,13966473,1641812,6556015,2429988,21191245,
   3163278,12304008,3194119,13271369,5323027,13672849,4704627,1388560,14730985,
   12761828,12071395,23728648,13881008,23780356,2797008,3693894,6927633,23125602,
   7636354,6591596,177831,10014091,2310321,6471265,11063702,18518350,20034624,
   23708135,787051205157931266101200112,807897878641632478731153538027296010], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case20 : Realizes 24 (shape 24 0 8 38 18) :=
  verify_sound 24 ⟨0,8,38,18⟩ words20.val words20.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words21 : { ws : List ℕ // verify 24 ⟨0,9,39,9⟩ ws = true } :=
  ⟨[638212,149858,469232,501862,478215,18730,497105,630836,38988,
   5839400,9535567,9493956,24790085,9656843,16131719,24813155,23108716,14330373,
   19443157,4632048,3835311,5646419,13107403,1510127,23530930,22289996,23387336,
   17864013,8475853,9878082,7789092,443055,5254787,9461301,699638,1694859,
   21695760,6759973,21486245,7526540,17079361,3688484,19544471,13216020,12790504,
   14397139,20480134,11083796,3697432727889,926870088822896506987634883744190882], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case21 : Realizes 24 (shape 24 0 9 39 9) :=
  verify_sound 24 ⟨0,9,39,9⟩ words21.val words21.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words22 : { ws : List ℕ // verify 24 ⟨0,9,38,14⟩ ws = true } :=
  ⟨[402851,767681,132406,415019,382029,122468,340131,376401,148564,
   19636576,351635,22746670,8884522,9059392,6984776,4737195,11044045,7483408,
   19540449,4460130,14262674,16890280,23281952,11119669,19616198,20122932,3757600,
   11029970,8965362,21177504,469188,16309603,15220132,7393833,7060866,7810711,
   23398923,1593571,19027561,22272471,11614375,15752278,7607338,16430246,1482284,
   6013364,17193237,559876371126851929161,220864405897686206479070038810085072], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case22 : Realizes 24 (shape 24 0 9 38 14) :=
  verify_sound 24 ⟨0,9,38,14⟩ words22.val words22.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words23 : { ws : List ℕ // verify 24 ⟨0,9,37,19⟩ ws = true } :=
  ⟨[327970,437781,562647,398056,369110,317697,410979,491621,728644,
   11699712,22263425,21206451,21432944,4855371,10895463,8994410,20119724,2243104,
   24740999,8627843,18563209,19352817,23413875,18094453,767086,14245521,10128427,
   13195271,23147969,1126893,5556437,6767331,13651080,17387725,24620674,5970666,
   22654336,4695498,22756402,9650509,22354468,5526608,10524751,3879567,17041647,
   24424645,21791289595000768764323445423,357176443589325167207360245558317263], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case23 : Realizes 24 (shape 24 0 9 37 19) :=
  verify_sound 24 ⟨0,9,37,19⟩ words23.val words23.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys2 : List Key := [⟨0,7,40,12⟩,⟨0,7,39,17⟩,⟨0,8,40,8⟩,⟨0,8,39,13⟩,⟨0,8,38,18⟩,⟨0,9,39,9⟩,⟨0,9,38,14⟩,⟨0,9,37,19⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group2 : ∀ v ∈ keys2, Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case16, (List.forall_mem_cons.mpr ⟨case17, (List.forall_mem_cons.mpr ⟨case18, (List.forall_mem_cons.mpr ⟨case19, (List.forall_mem_cons.mpr ⟨case20, (List.forall_mem_cons.mpr ⟨case21, (List.forall_mem_cons.mpr ⟨case22, (List.forall_mem_cons.mpr ⟨case23, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words24 : { ws : List ℕ // verify 24 ⟨1,2,44,9⟩ ws = true } :=
  ⟨[13003,736769,597411,4693713,9603267,22094199,11544037,8398999,5877174,
   10977345,7061125,22196525,15925356,20186790,6556910,11013842,22483168,14861601,
   4412096,3778821,1424934,10608081,18596552,14700040,8641868,1728113,13648993,
   4243028,21049803,4732553,19354000,10072082,23141427,11158949,7670501,8011980,
   4832525,24138349,20169013,24724841,16419970,19027461,15124560,8979861,10693782,
   6600781,22357067,23860803613223,273469099639855955646150519858502966], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case24 : Realizes 24 (shape 24 1 2 44 9) :=
  verify_sound 24 ⟨1,2,44,9⟩ words24.val words24.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words25 : { ws : List ℕ // verify 24 ⟨1,2,43,14⟩ ws = true } :=
  ⟨[9332,711949,433643,314636,18057236,18191616,19637767,14231747,23206516,
   15207913,15304258,8107308,19422705,12705381,13844179,5946983,17504290,9048530,
   18530307,8047976,9111086,3877930,11244145,18143693,4208801,24129186,18992204,
   13650565,24680737,8926929,13063755,2238641,6362644,21468167,11773059,20320746,
   12790863,17117231,21336746,19013718,5355766,1154376,16988801,6313367,14726218,
   19045033,320152252453176742319,646694633893936043233574600495710816], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case25 : Realizes 24 (shape 24 1 2 43 14) :=
  verify_sound 24 ⟨1,2,43,14⟩ words25.val words25.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words26 : { ws : List ℕ // verify 24 ⟨1,2,42,19⟩ ws = true } :=
  ⟨[226,644329,142903,21285037,15836597,15026379,15947891,17903267,24236392,
   23207649,6403345,9450134,5819530,4272328,13193252,10134220,6827498,3496519,
   13850187,13127690,14163502,201392,20157729,2865266,11845319,22418497,21533098,
   17517731,1313387,4658179,24525517,13653329,15208929,8740020,7849262,10783233,
   17384456,16502210,5512609,774230,20471373,16947855,19941868,22752657,3422401,
   22616135948334771999206612353,921216012086284144181480033677351985], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case26 : Realizes 24 (shape 24 1 2 42 19) :=
  verify_sound 24 ⟨1,2,42,19⟩ words26.val words26.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words27 : { ws : List ℕ // verify 24 ⟨1,3,45,0⟩ ws = true } :=
  ⟨[5235,217709,595029,56646,11944550,12825670,8562034,24261682,6750870,
   3871177,16951435,20235915,23246510,16394758,5934836,23596041,15219717,11963431,
   2694625,2504928,11080303,16341397,5639425,2576822,20185841,7973544,19976332,
   3282955,18064786,17030354,21045714,10096162,14722481,16111333,15114634,5627281,
   22272545,8522358,4761711,18099904,449616,694386,16122189,15058611,8594967,
   10764009,22742160,1593578,7421220,297524555962157631784215721418546627], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case27 : Realizes 24 (shape 24 1 3 45 0) :=
  verify_sound 24 ⟨1,3,45,0⟩ words27.val words27.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words28 : { ws : List ℕ // verify 24 ⟨1,3,43,10⟩ ws = true } :=
  ⟨[12644,376117,302502,53585,6979952,2338070,7976433,1688590,16862709,
   12603023,9545905,24155402,3409195,8818708,3911109,8539607,15841938,18910214,
   14818826,16063526,21541996,6653605,7820360,24612948,21126727,23289359,22589032,
   8032803,24417760,1129014,22432963,23298372,20678661,15404620,6570146,10041869,
   23770187,18102476,6867460,9455690,11081461,3778996,14392801,11227660,11966162,
   5907532,1451728,678555722396688,633488884431336134255605932533112354], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case28 : Realizes 24 (shape 24 1 3 43 10) :=
  verify_sound 24 ⟨1,3,43,10⟩ words28.val words28.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words29 : { ws : List ℕ // verify 24 ⟨1,3,42,15⟩ ws = true } :=
  ⟨[15894,674853,397792,284000,13796080,1649071,13308361,24383014,670218,
   10140224,9680971,15082071,7026850,3320311,5752406,1770103,17019558,14955622,
   21337314,9524324,3464628,22579347,22057511,24303010,1350257,21496257,19243529,
   20298280,9127298,20433296,6731873,13884971,10638932,2141290,2592374,21286216,
   10168869,4570375,13779616,8433830,11763830,14223377,21180791,21475943,7691410,
   16820434,3826161860369077161136,859854037096139537117627027859908913], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case29 : Realizes 24 (shape 24 1 3 42 15) :=
  verify_sound 24 ⟨1,3,42,15⟩ words29.val words29.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words30 : { ws : List ℕ // verify 24 ⟨1,4,43,6⟩ ws = true } :=
  ⟨[7511,589924,307786,7652,410663,20338032,11013519,13314736,548486,
   1121706,16332968,21485257,6407425,3886501,18173202,2772108,3410507,9813037,
   13045803,9526383,17274158,20980086,6015027,11698594,6686003,3384909,14914952,
   21089292,16963156,24433933,6633586,2626293,4446370,16987858,6872693,2727566,
   7918731,15800790,1810757,21543947,10630690,14146926,23337329,22498848,17502409,
   3441345,8639920,15241857,174817620,973559075817594176605515577705532748], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case30 : Realizes 24 (shape 24 1 4 43 6) :=
  verify_sound 24 ⟨1,4,43,6⟩ words30.val words30.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words31 : { ws : List ℕ // verify 24 ⟨1,4,42,11⟩ ws = true } :=
  ⟨[24042,459300,499849,416053,663968,7918611,1200335,11634388,22517010,
   3772631,8948291,9981322,20128215,16165108,17288868,3452996,12834926,7352036,
   3712080,6592113,16948481,23536689,7771339,5813356,23401936,13130991,22207873,
   3493589,11717128,14011426,20372041,19125687,2262602,17008845,21543122,16318678,
   493846,14757268,167568,10771502,23446852,22490154,20602536,12068873,14296302,
   400034,18429068,22613660559445185,441576048697547374431025919575840262], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case31 : Realizes 24 (shape 24 1 4 42 11) :=
  verify_sound 24 ⟨1,4,42,11⟩ words31.val words31.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys3 : List Key := [⟨1,2,44,9⟩,⟨1,2,43,14⟩,⟨1,2,42,19⟩,⟨1,3,45,0⟩,⟨1,3,43,10⟩,⟨1,3,42,15⟩,⟨1,4,43,6⟩,⟨1,4,42,11⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group3 : ∀ v ∈ keys3, Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case24, (List.forall_mem_cons.mpr ⟨case25, (List.forall_mem_cons.mpr ⟨case26, (List.forall_mem_cons.mpr ⟨case27, (List.forall_mem_cons.mpr ⟨case28, (List.forall_mem_cons.mpr ⟨case29, (List.forall_mem_cons.mpr ⟨case30, (List.forall_mem_cons.mpr ⟨case31, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words32 : { ws : List ℕ // verify 24 ⟨1,4,41,16⟩ ws = true } :=
  ⟨[7752,174338,668178,501993,603430,2592494,3736768,12755682,4232913,
   4807891,10166379,2393837,21452817,759401,18460166,4630935,8015235,18092142,
   14287247,6568620,7716112,2441940,5541390,6633517,6763094,23691403,22783377,
   14265003,23495020,12000648,11587234,24781967,1168625,12200517,19446837,9045525,
   17403092,17929901,16451600,7851469,9900369,16948292,23103684,11228640,24748039,
   17990210,443327260947378010138278,151192901564000497565424375849635062], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case32 : Realizes 24 (shape 24 1 4 41 16) :=
  verify_sound 24 ⟨1,4,41,16⟩ words32.val words32.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words33 : { ws : List ℕ // verify 24 ⟨1,5,42,7⟩ ws = true } :=
  ⟨[13035,85716,442497,216172,212272,499276,15860261,11064492,23085676,
   19054671,18961550,24200768,12731816,7620301,20064942,14386442,10557799,19141033,
   12098656,8037730,8860832,514183,22648054,5910978,21305042,1680390,10112258,
   5463491,14985712,1655118,14261696,10488513,9687462,17928774,17471958,18594921,
   1581428,22385964,12633696,24268906,22532850,23387816,19221859,11671664,23286219,
   9061091,1740203,1557895,1265909154,889925566557353398156386115182347904], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case33 : Realizes 24 (shape 24 1 5 42 7) :=
  verify_sound 24 ⟨1,5,42,7⟩ words33.val words33.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words34 : { ws : List ℕ // verify 24 ⟨1,5,41,12⟩ ws = true } :=
  ⟨[15477,85360,174610,663209,760532,400430,11589775,3713335,8784074,
   9867505,8964291,4741811,20253228,19243431,16953492,22162056,20448361,7653858,
   24360978,2862260,5456175,20187267,12957237,7459424,263782,15044642,16358561,
   5549079,13837458,13818228,23148202,24585616,14397558,9503041,18044481,10598988,
   7608726,15241973,24753610,22041072,1490487,5707829,2708011,21183500,5256707,
   23085512,8572623,108709200257170667,808215220375041587046015272906033329], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case34 : Realizes 24 (shape 24 1 5 41 12) :=
  verify_sound 24 ⟨1,5,41,12⟩ words34.val words34.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words35 : { ws : List ℕ // verify 24 ⟨1,5,40,17⟩ ws = true } :=
  ⟨[12904,611828,120081,42534,87784,346478,3559432,13142038,10673199,
   24715470,4507763,5520589,504003,11589132,7755080,13910255,21092934,22196374,
   6997584,15097171,7908874,23146822,16853556,20448837,24266224,7659149,18472438,
   3277227,23453221,1322212,14746957,13708964,201840,14986888,6927479,1227859,
   21046983,21706035,3623329,17881536,7934478,20288519,10802628,17072758,16089481,
   5474452,4028516921689763961968783,924405293203914660945994616841264138], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case35 : Realizes 24 (shape 24 1 5 40 17) :=
  verify_sound 24 ⟨1,5,40,17⟩ words35.val words35.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words36 : { ws : List ℕ // verify 24 ⟨1,6,41,8⟩ ws = true } :=
  ⟨[21039,213004,199300,43698,248212,577029,116022,9092710,10888397,
   4311115,21171595,17203657,298498,24519182,1547881,3789056,20187813,8527247,
   4950578,5724370,5494228,11705009,10738978,8755525,15113220,166517,24783378,
   24155560,494967,6751863,18583168,2600620,9683690,19151414,2540782,16832204,
   17151638,12626963,5355855,17468468,18223816,7448705,4261073,15316274,5977591,
   23415143,23564587,19375789,285639020961,708345695633887297315742740675767914], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case36 : Realizes 24 (shape 24 1 6 41 8) :=
  verify_sound 24 ⟨1,6,41,8⟩ words36.val words36.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words37 : { ws : List ℕ // verify 24 ⟨1,6,40,13⟩ ws = true } :=
  ⟨[15946,315653,658668,572928,4852,380998,527700,20436721,8042127,
   20220396,4457839,12100182,9483460,4756853,6576142,9637005,12065955,2439424,
   2561512,633991,15767174,2797889,15738317,19549904,13637239,24187282,13716746,
   7659021,20070709,8629719,3463822,14927489,23218481,2630027,2499909,3164375,
   3544595,23485805,18044493,18910629,1594486,24366282,6477142,4671713,6304289,
   8082442,11057552,25455596725397456623,750596374391512973065298407816824497], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case37 : Realizes 24 (shape 24 1 6 40 13) :=
  verify_sound 24 ⟨1,6,40,13⟩ words37.val words37.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words38 : { ws : List ℕ // verify 24 ⟨1,6,39,18⟩ ws = true } :=
  ⟨[19783,463490,396936,332183,153826,644417,721250,6465251,14867508,
   8566310,3721929,14716136,22204708,12621287,171312,1551782,17400366,20071790,
   23545962,1191184,14391630,15454790,14263504,12288500,3150568,3284011,22075906,
   14688693,18002242,18948715,11030921,595017,22551558,19018864,18921095,2608838,
   9803087,23772712,22137920,18069068,8903306,19574871,13223663,10143437,17273035,
   17184869,452592095528427307446589159,44681027000454721455701935149154641], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case38 : Realizes 24 (shape 24 1 6 39 18) :=
  verify_sound 24 ⟨1,6,39,18⟩ words38.val words38.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words39 : { ws : List ℕ // verify 24 ⟨1,7,40,9⟩ ws = true } :=
  ⟨[20961,366704,334536,122149,295370,697582,37302,375318,23728876,
   17544233,1379057,5855850,18909579,22300812,13836325,5258581,3555668,20589711,
   16027090,17400181,11043527,3586355,24781153,22517472,10886756,21279985,20324770,
   7493922,14761233,6771204,24383563,14958807,341606,13080622,18341106,2828392,
   5324839,16779909,22250050,4308689,4658901,20489815,11835971,18520453,11780527,
   8007683,22457953,19285109,5722425917715,5572636235256862796535052264086157], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case39 : Realizes 24 (shape 24 1 7 40 9) :=
  verify_sound 24 ⟨1,7,40,9⟩ words39.val words39.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys4 : List Key := [⟨1,4,41,16⟩,⟨1,5,42,7⟩,⟨1,5,41,12⟩,⟨1,5,40,17⟩,⟨1,6,41,8⟩,⟨1,6,40,13⟩,⟨1,6,39,18⟩,⟨1,7,40,9⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group4 : ∀ v ∈ keys4, Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case32, (List.forall_mem_cons.mpr ⟨case33, (List.forall_mem_cons.mpr ⟨case34, (List.forall_mem_cons.mpr ⟨case35, (List.forall_mem_cons.mpr ⟨case36, (List.forall_mem_cons.mpr ⟨case37, (List.forall_mem_cons.mpr ⟨case38, (List.forall_mem_cons.mpr ⟨case39, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words40 : { ws : List ℕ // verify 24 ⟨1,7,39,14⟩ ws = true } :=
  ⟨[20588,605552,285354,590978,115925,428054,262385,774602,1326211,
   17832534,16029237,14139795,8796363,2622901,19150359,9451639,18317641,22186728,
   1714310,7783874,16984694,3868112,2141640,22780083,700915,20587905,15375863,
   21530919,13748398,2480339,16928936,7683734,7869452,1282767,5966156,7450007,
   4794060,11029605,4492563,21350125,11835826,4568401,19108906,20983472,3350656,
   24262899,19432757,687370987373877120302,552331306916565876234232580861036196], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case40 : Realizes 24 (shape 24 1 7 39 14) :=
  verify_sound 24 ⟨1,7,39,14⟩ words40.val words40.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words41 : { ws : List ℕ // verify 24 ⟨1,7,38,19⟩ ws = true } :=
  ⟨[9239,298658,72974,247205,284259,702831,49423,39363,7835756,
   23371093,12846798,9784756,8979042,9482837,12933679,5260880,2495936,4644297,
   24657077,8609014,1677685,18595243,9801427,18172652,20107659,4726411,15281159,
   12737001,13960738,21028168,11616918,6361773,10589924,15795366,15122628,20697422,
   3679828,18025971,19006146,18012579,11029888,8815236,24485480,19071510,11574853,
   22592134,8803964803663122770069500437,872456808478909227165188827487967948], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case41 : Realizes 24 (shape 24 1 7 38 19) :=
  verify_sound 24 ⟨1,7,38,19⟩ words41.val words41.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words42 : { ws : List ℕ // verify 24 ⟨1,8,41,0⟩ ws = true } :=
  ⟨[21545,656774,548522,755411,629475,297427,210574,614020,604453,
   5971379,22451440,18449643,11556972,17928802,12011173,12268082,10490248,6304233,
   11747733,8900961,3689166,7735799,4719241,4689064,9811527,18099309,18499786,
   20285488,16264330,20325952,18076367,22093839,758833,6871460,1187314,10926230,
   5748010,7618722,24581772,13041898,3185312,11078932,20421333,24203785,7972981,
   9112078,298181,24397898,24678477,22480296,718748264192610799197179543443655045], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case42 : Realizes 24 (shape 24 1 8 41 0) :=
  verify_sound 24 ⟨1,8,41,0⟩ words42.val words42.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words43 : { ws : List ℕ // verify 24 ⟨1,8,39,10⟩ ws = true } :=
  ⟨[16629,186935,89316,689233,502515,79379,563523,262356,414416,
   11944975,5636715,18204708,9616770,14238351,3788946,20219148,11573783,23435690,
   14694001,5329640,22745362,17286314,18274753,2472170,2366575,8838282,24336501,
   16040407,18109511,1396165,7657523,5345778,15958113,4666677,11799748,6586956,
   3672084,19631498,7385810,10100067,9033206,5454215,6901939,529828,22042702,
   14013780,24520032,21440081,150991998202928,13682666077697409880184530945585829], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case43 : Realizes 24 (shape 24 1 8 39 10) :=
  verify_sound 24 ⟨1,8,39,10⟩ words43.val words43.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words44 : { ws : List ℕ // verify 24 ⟨1,8,38,15⟩ ws = true } :=
  ⟨[420,399695,431696,217794,547883,109844,87794,153006,330197,
   17292898,21154858,24682572,20208081,3883328,1593423,3421257,15840885,18199862,
   10066484,18000487,17466958,5521414,6010977,9084486,10137280,23233074,12697769,
   13114710,4500194,7525399,12013957,16330793,14982291,18157167,2138119,11754759,
   12190927,3387940,18126977,8009423,17400169,24562308,15021544,23278817,19575232,
   3740023,8989060,16753739295880576085061,583384294895063130593795177937784519], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case44 : Realizes 24 (shape 24 1 8 38 15) :=
  verify_sound 24 ⟨1,8,38,15⟩ words44.val words44.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words45 : { ws : List ℕ // verify 24 ⟨1,9,39,6⟩ ws = true } :=
  ⟨[21015,721122,153827,145933,121285,691405,498989,35559,633380,
   703566,8833075,3152362,22791436,10963063,20686412,4489826,2793706,75311,
   21042475,24563346,1156817,11192836,23713325,18230695,6925473,16482945,16994464,
   19600903,14965933,21081828,14985382,14698711,21534090,8899812,374892,2697425,
   21278760,15351297,4604614,8467498,12665454,11752484,8051179,17836747,8750374,
   8984240,13745556,18458115,13312167,716782720,317624728257901223186518009040751150], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case45 : Realizes 24 (shape 24 1 9 39 6) :=
  verify_sound 24 ⟨1,9,39,6⟩ words45.val words45.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words46 : { ws : List ℕ // verify 24 ⟨1,9,38,11⟩ ws = true } :=
  ⟨[3429,273442,529107,656855,537190,229841,112114,208489,729513,
   235021,22109590,22624599,10129028,21412017,22186113,2476271,3409446,14404224,
   9845347,21181000,525508,12769354,269423,1287343,20191653,21510415,6628928,
   9093706,16062193,9964064,23436909,16109734,3560599,12002861,22352241,14829173,
   19944674,16460012,21692755,7997828,10584449,10912880,9814295,1651859,19021478,
   7060770,19612933,23535329,15833370653214100,319587516941975805869831263110286832], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case46 : Realizes 24 (shape 24 1 9 38 11) :=
  verify_sound 24 ⟨1,9,38,11⟩ words46.val words46.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words47 : { ws : List ℕ // verify 24 ⟨1,9,37,16⟩ ws = true } :=
  ⟨[12648,48325,328177,601809,279858,701740,510405,329960,577739,
   264557,4706640,17831253,3513393,2823790,10588398,20647552,12225140,18078341,
   22544613,21443664,23123401,17404108,3842098,5347944,24360594,22617376,12763379,
   14133286,14834103,427531,6872425,19968333,11996687,17373257,4197762,407766,
   14234148,15840439,23616526,9128015,10193459,7749226,21250497,1134729,24256609,
   24761642,22780228,770581829998514139536503,682196657572009127104012874739255302], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case47 : Realizes 24 (shape 24 1 9 37 16) :=
  verify_sound 24 ⟨1,9,37,16⟩ words47.val words47.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys5 : List Key := [⟨1,7,39,14⟩,⟨1,7,38,19⟩,⟨1,8,41,0⟩,⟨1,8,39,10⟩,⟨1,8,38,15⟩,⟨1,9,39,6⟩,⟨1,9,38,11⟩,⟨1,9,37,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group5 : ∀ v ∈ keys5, Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case40, (List.forall_mem_cons.mpr ⟨case41, (List.forall_mem_cons.mpr ⟨case42, (List.forall_mem_cons.mpr ⟨case43, (List.forall_mem_cons.mpr ⟨case44, (List.forall_mem_cons.mpr ⟨case45, (List.forall_mem_cons.mpr ⟨case46, (List.forall_mem_cons.mpr ⟨case47, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words48 : { ws : List ℕ // verify 24 ⟨2,2,44,6⟩ ws = true } :=
  ⟨[1680,18667,21187,150918,15312616,8766960,5329173,16864614,21151971,
   19937514,22653991,17877703,20110407,5592785,13746890,315532,15433957,6567287,
   24549459,23443759,15028774,21177774,1820229,9783559,20493000,1692002,11930192,
   15383569,4260195,3347817,22217229,13713127,19640975,5652800,15915046,13772499,
   3318824,12828259,23142726,17958378,4740202,14210644,14131350,13182504,10566167,
   10126796,692813,4951616,472953316,605170703360770490584934415691063318], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case48 : Realizes 24 (shape 24 2 2 44 6) :=
  verify_sound 24 ⟨2,2,44,6⟩ words48.val words48.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words49 : { ws : List ℕ // verify 24 ⟨2,2,43,11⟩ ws = true } :=
  ⟨[19719,9312,379368,572493,12622245,1497175,7053365,9519468,17177781,
   5708384,17273271,9054757,14982152,13313382,5347594,18423430,13284674,2146740,
   23256529,21288385,4439089,3758314,10040592,9475274,3376720,21530981,4675861,
   12682963,17433127,23728640,8031851,437738,6902249,7023266,708110,2240142,
   5878895,21728819,24258603,20231626,15292099,769220,513580,8792818,15043731,
   4458514,18947820,26506700082262515,678331347830921530577902326448303110], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case49 : Realizes 24 (shape 24 2 2 43 11) :=
  verify_sound 24 ⟨2,2,43,11⟩ words49.val words49.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words50 : { ws : List ℕ // verify 24 ⟨2,2,42,16⟩ ws = true } :=
  ⟨[709,22850,427281,527015,18983414,23527907,12264006,18580724,13946995,
   525395,10497491,21506178,12817481,14746004,23380420,23268784,22547473,6574417,
   1751346,7703958,8571628,1530900,4798569,24327891,6958352,12766753,6983950,
   14342690,22136399,16047425,5580017,24387147,17142419,216452,8825056,11851027,
   12932114,4625443,13994484,22430181,5999188,18328612,16498854,3423479,6438505,
   15113292,512752673371674381790903,425857572383202683951326971292724782], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case50 : Realizes 24 (shape 24 2 2 42 16) :=
  verify_sound 24 ⟨2,2,42,16⟩ words50.val words50.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words51 : { ws : List ℕ // verify 24 ⟨2,3,43,7⟩ ws = true } :=
  ⟨[20783,12545,636962,658163,498979,4479210,6829522,19219940,22284513,
   20234412,22217262,19410605,6701133,23649475,611052,7487508,7756448,9603530,
   5670419,22152298,11109922,5489931,16106807,23409798,5360849,18994732,383118,
   11685289,22192871,1661574,13064725,24825106,21087813,7623107,24229412,24461547,
   11618598,15060677,9902562,1412233,23577325,272869,15731378,8815215,12931119,
   24282816,13875732,21344324,6714434570,957092923653259455259237178555875598], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case51 : Realizes 24 (shape 24 2 3 43 7) :=
  verify_sound 24 ⟨2,3,43,7⟩ words51.val words51.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words52 : { ws : List ℕ // verify 24 ⟨2,3,42,12⟩ ws = true } :=
  ⟨[1219,23696,477901,315954,729440,4924850,6431372,132429,8891447,
   22284721,19081858,3577288,3622026,24778446,8801345,8736397,20613126,15732370,
   1231534,5353962,2657967,11083984,14388452,9455201,14750740,21693926,6724949,
   15900329,19647619,7348841,15096307,539788,18568587,18124874,6003765,12071150,
   12162359,12272227,12889265,9982310,24135919,2623031,5638384,18045039,7976456,
   11209006,12141229,23796992199449806,256066994165367674141029638257497442], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case52 : Realizes 24 (shape 24 2 3 42 12) :=
  verify_sound 24 ⟨2,3,42,12⟩ words52.val words52.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words53 : { ws : List ℕ // verify 24 ⟨2,3,41,17⟩ ws = true } :=
  ⟨[7639,2244,513104,538322,305842,1529383,19631822,19015744,24195429,
   16112914,15805652,24610100,22027536,10915301,12815041,3422580,12265717,9652403,
   13356490,9967717,16136211,5293159,345733,4964392,6554017,14233815,21249230,
   12142061,2658957,18002208,7870163,23593612,14275781,9127221,4302183,13905422,
   3152427,4628097,3491923,14827209,11129409,10767760,20503556,24414389,22747745,
   3189900,4236752819044671493283918,348740276252307622267892664635934149], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case53 : Realizes 24 (shape 24 2 3 41 17) :=
  verify_sound 24 ⟨2,3,41,17⟩ words53.val words53.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words54 : { ws : List ℕ // verify 24 ⟨2,4,42,8⟩ ws = true } :=
  ⟨[15085,20808,764328,376932,219505,199218,24222379,16387778,183496,
   24131283,12715363,22076947,591267,10698146,17211030,16076321,16424995,24434191,
   4831921,22428970,23529482,1258791,6432407,4458798,3621170,12208366,14961729,
   16458759,3426801,3847785,1348684,10667716,3311251,502996,15026708,8761519,
   23086725,8069687,19649604,13114516,19045934,13810066,8629260,2855339,12785001,
   10734993,6821536,1671312,86248213159,528529805031270073172998891931478119], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case54 : Realizes 24 (shape 24 2 4 42 8) :=
  verify_sound 24 ⟨2,4,42,8⟩ words54.val words54.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words55 : { ws : List ℕ // verify 24 ⟨2,4,41,13⟩ ws = true } :=
  ⟨[17907,6603,268707,448708,543110,142615,23482090,3199155,10914483,
   4592723,2840306,16893996,13897739,23568432,22200035,22331624,10656292,20591335,
   18189461,2505409,2575407,16931074,17153461,7819844,7635025,346387,19062422,
   16950664,1609095,5286289,178743,9649687,10076594,3461194,11851794,16143826,
   9899181,14295584,15125857,10796040,22027681,18175348,23174315,7412047,7724490,
   3342868,7046292,508987630233540084,318780442937993690346551556597825876], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case55 : Realizes 24 (shape 24 2 4 41 13) :=
  verify_sound 24 ⟨2,4,41,13⟩ words55.val words55.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys6 : List Key := [⟨2,2,44,6⟩,⟨2,2,43,11⟩,⟨2,2,42,16⟩,⟨2,3,43,7⟩,⟨2,3,42,12⟩,⟨2,3,41,17⟩,⟨2,4,42,8⟩,⟨2,4,41,13⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group6 : ∀ v ∈ keys6, Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case48, (List.forall_mem_cons.mpr ⟨case49, (List.forall_mem_cons.mpr ⟨case50, (List.forall_mem_cons.mpr ⟨case51, (List.forall_mem_cons.mpr ⟨case52, (List.forall_mem_cons.mpr ⟨case53, (List.forall_mem_cons.mpr ⟨case54, (List.forall_mem_cons.mpr ⟨case55, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words56 : { ws : List ℕ // verify 24 ⟨2,4,40,18⟩ ws = true } :=
  ⟨[14892,1480,299659,249960,23150,49740,24220007,22654702,3198602,
   21058573,23412336,11619590,17256495,4829549,23301297,22137072,13926534,16158069,
   14990413,4469239,21185551,5612118,15280519,14257168,2429381,7641602,12729520,
   18321101,22236904,24513217,10801424,23724204,19309090,21570673,759850,23430724,
   2861281,22361271,24417936,17138281,16013766,7473457,6886656,22587559,3560614,
   4770465,823738988351632286098599414,93875480246017862792546389429731438], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case56 : Realizes 24 (shape 24 2 4 40 18) :=
  verify_sound 24 ⟨2,4,40,18⟩ words56.val words56.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words57 : { ws : List ℕ // verify 24 ⟨2,5,41,9⟩ ws = true } :=
  ⟨[17812,3276,655664,540327,115879,504517,108779,6435857,18909440,
   13676211,11537064,11710692,3820008,6012018,4463022,21420550,21702099,6600202,
   20260232,10125492,18598312,11932290,23647570,1815625,16942798,10914856,153007,
   16300775,14918155,4523663,1197363,23345487,12094071,19082673,10558508,10658548,
   20340228,14760998,3165397,19124684,4798582,24205632,2237810,16848545,9540823,
   6802656,20487883,22556686,24935624418483,277808920905526644531570847114679682], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case57 : Realizes 24 (shape 24 2 5 41 9) :=
  verify_sound 24 ⟨2,5,41,9⟩ words57.val words57.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words58 : { ws : List ℕ // verify 24 ⟨2,5,40,14⟩ ws = true } :=
  ⟨[10851,3665,71275,692883,673975,144041,272908,15958765,11551433,
   11259175,4269451,4200947,18208487,18339916,13174410,9932993,8556162,1615022,
   9113099,3583628,11080224,15239219,22499504,23110117,1225421,3166443,16122530,
   14898279,21503665,8603363,4656176,7757174,5476768,16986578,4539671,2708749,
   19157293,23669813,20165954,9645536,9976562,17287373,14260549,20455574,18448854,
   21464806,23071178,370349519359173174383,523449148867686690187141075400068225], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case58 : Realizes 24 (shape 24 2 5 40 14) :=
  verify_sound 24 ⟨2,5,40,14⟩ words58.val words58.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words59 : { ws : List ℕ // verify 24 ⟨2,5,39,19⟩ ws = true } :=
  ⟨[7339,2561,462405,40618,533870,762888,512324,1650980,6376560,
   3900036,22175049,12294420,17194420,12732837,21201079,15970913,17937089,22630801,
   16950831,17904311,19081931,13047978,3514529,23199847,17504267,6345165,17993124,
   21695219,20166929,14994692,22203840,20289839,22061451,23691598,2702663,22525486,
   15800003,22454594,18064064,16919978,16007782,9542326,21547266,9516050,7953933,
   24577423,24900975395010586555673424937,102008529745687930388028644075550308], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case59 : Realizes 24 (shape 24 2 5 39 19) :=
  verify_sound 24 ⟨2,5,39,19⟩ words59.val words59.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words60 : { ws : List ℕ // verify 24 ⟨2,6,42,0⟩ ws = true } :=
  ⟨[16533,1508,426130,498345,704081,435203,312326,75155,7903306,
   12758723,16944435,22483595,8498791,11159665,24653045,12026094,6445377,13720875,
   6959659,17052105,13847050,394312,696784,5751208,7455369,19174478,21475459,
   15977171,1680103,23595144,14881811,24750755,24529222,21536813,16291415,4534989,
   21730734,14698577,20994227,24453476,11621953,16996641,10663971,2107894,8081484,
   6569075,17964467,23551025,5492789,24490669,356119480510897065804911733961852084], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case60 : Realizes 24 (shape 24 2 6 42 0) :=
  verify_sound 24 ⟨2,6,42,0⟩ words60.val words60.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words61 : { ws : List ℕ // verify 24 ⟨2,6,40,10⟩ ws = true } :=
  ⟨[1603,7479,459122,166414,515219,561673,13416,217193,22095973,
   23319120,24292417,9576005,6883949,15026676,3148531,8916211,6445664,22520257,
   18323083,7620226,12032086,7910125,21610816,4708513,16122538,22166123,4531875,
   2534089,13262032,7013768,1629542,733511,22415506,21277814,11048147,13059267,
   22266294,16819671,18267442,21307533,19971081,20334609,5577392,13916619,12734731,
   14094066,1480071,775429,621713142678786,391596492335887266879769605124995276], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case61 : Realizes 24 (shape 24 2 6 40 10) :=
  verify_sound 24 ⟨2,6,40,10⟩ words61.val words61.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words62 : { ws : List ℕ // verify 24 ⟨2,6,39,15⟩ ws = true } :=
  ⟨[15078,18497,467350,398371,560329,87078,278161,704100,13679857,
   1783402,21305601,3513604,3691943,19935543,12174502,13187361,7667990,13243460,
   11225093,18191969,21504678,2100684,17211979,6838417,2481257,19568132,23256755,
   375319,9608941,2441719,12816401,13654699,1298788,3654994,2379055,13280390,
   24696266,8765123,10603919,23727526,2641364,22268416,315822,14832353,10050698,
   19433893,20134919,16035132215573688334511,56333448267730163285045804084700400], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case62 : Realizes 24 (shape 24 2 6 39 15) :=
  verify_sound 24 ⟨2,6,39,15⟩ words62.val words62.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words63 : { ws : List ℕ // verify 24 ⟨2,7,40,6⟩ ws = true } :=
  ⟨[15408,8682,313346,266640,217442,344227,760235,567682,576902,
   21117160,15044301,2606196,18004011,16419078,6422853,1162596,5839187,18920462,
   24597699,10076234,22389458,21594326,17833463,22775025,3681685,5688555,19440052,
   14320945,10633409,3540238,9817776,21530231,9449972,21322286,23219401,7887020,
   23154124,7410358,21496487,7775716,15894144,10915095,10204740,3747539,772488,
   5323061,10720530,17219278,4292791,253844873,722547258513270646999230521005869476], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case63 : Realizes 24 (shape 24 2 7 40 6) :=
  verify_sound 24 ⟨2,7,40,6⟩ words63.val words63.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys7 : List Key := [⟨2,4,40,18⟩,⟨2,5,41,9⟩,⟨2,5,40,14⟩,⟨2,5,39,19⟩,⟨2,6,42,0⟩,⟨2,6,40,10⟩,⟨2,6,39,15⟩,⟨2,7,40,6⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group7 : ∀ v ∈ keys7, Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case56, (List.forall_mem_cons.mpr ⟨case57, (List.forall_mem_cons.mpr ⟨case58, (List.forall_mem_cons.mpr ⟨case59, (List.forall_mem_cons.mpr ⟨case60, (List.forall_mem_cons.mpr ⟨case61, (List.forall_mem_cons.mpr ⟨case62, (List.forall_mem_cons.mpr ⟨case63, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words64 : { ws : List ℕ // verify 24 ⟨2,7,39,11⟩ ws = true } :=
  ⟨[12008,12930,166386,723499,285255,4354,231620,565450,537635,
   9088048,7349873,4920721,9514423,380246,5463433,2148644,19434644,13866485,
   14296738,6891574,17174163,11157956,23476559,14238414,2708599,22592806,22560135,
   11255040,6857835,624006,692592,21026120,17095303,20031734,6015123,18271988,
   13763823,5355600,12846549,5610952,11016229,14892683,13737574,15785427,9777739,
   431572,3884192,22654999,3673793213119506,605251280072242603358455267557934624], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case64 : Realizes 24 (shape 24 2 7 39 11) :=
  verify_sound 24 ⟨2,7,39,11⟩ words64.val words64.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words65 : { ws : List ℕ // verify 24 ⟨2,7,38,16⟩ ws = true } :=
  ⟨[6282,19470,82601,580261,199856,467683,688456,17764,394480,
   8993484,6861875,15082855,9621005,11623566,4838633,6990959,3195187,19537283,
   23561421,2103697,3491284,12125350,12667588,665123,7527031,9449793,2141941,
   8749797,23417992,19184909,7064104,7605935,21235138,22627009,12073381,20583746,
   4248048,14265994,14403175,13288947,8916192,5843694,19283015,2543830,24613428,
   23374315,594351,386204961862522417653488,312906096024893439372064148391404662], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case65 : Realizes 24 (shape 24 2 7 38 16) :=
  verify_sound 24 ⟨2,7,38,16⟩ words65.val words65.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words66 : { ws : List ℕ // verify 24 ⟨2,8,39,7⟩ ws = true } :=
  ⟨[1521,22703,363145,9732,566891,83268,416166,230505,360517,
   509992,2364719,15259010,8767699,22282989,14959859,22325879,7691344,11643600,
   20593910,6306199,20460996,9112778,6834436,12630120,22234852,2141897,17063028,
   10050182,5591415,15008279,13802953,410772,19217413,14207105,22549974,1268275,
   22656224,3164911,3544721,12951284,4916387,13900882,1356272,13737642,1711701,
   15927716,10897520,11999413,12045700,21911669422,379337488091986468007002669555198007], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case66 : Realizes 24 (shape 24 2 8 39 7) :=
  verify_sound 24 ⟨2,8,39,7⟩ words66.val words66.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words67 : { ws : List ℕ // verify 24 ⟨2,8,38,12⟩ ws = true } :=
  ⟨[16819,6403,147759,286004,655526,772098,83561,564803,79336,
   729414,1558935,13095138,13940913,24358352,17022145,15292899,18556586,198699,
   154124,10566322,18420964,22384332,18034191,15011336,5755990,13875203,13684426,
   13064868,20160933,5283156,21349668,5538507,2473296,21575345,4281025,15745719,
   21421523,19931714,7055507,11679784,24490211,238645,10044035,12687016,24686644,
   9023813,19019206,22220915,15045413654800433,103331299664698228631398090935802373], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case67 : Realizes 24 (shape 24 2 8 38 12) :=
  verify_sound 24 ⟨2,8,38,12⟩ words67.val words67.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words68 : { ws : List ℕ // verify 24 ⟨2,8,37,17⟩ ws = true } :=
  ⟨[7466,15507,134448,308726,215095,692300,416358,306897,478951,
   599126,7019524,3824978,19012881,24304082,2624518,20258933,467092,1498598,
   5279174,24808011,21214667,4770988,15837618,8562731,23337493,5251728,18522727,
   16276937,11613379,13151754,10949713,3396627,6990315,1540452,9491941,22463534,
   12158023,2606260,17019149,5849709,13173460,3871180,13083137,13648340,18490775,
   1313108,24418848,23746684001642869275635369,415754431477955519619136716602064518], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case68 : Realizes 24 (shape 24 2 8 37 17) :=
  verify_sound 24 ⟨2,8,37,17⟩ words68.val words68.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words69 : { ws : List ℕ // verify 24 ⟨2,9,38,8⟩ ws = true } :=
  ⟨[1362,8194,274094,564301,504119,211268,75316,164429,238208,
   334336,308427,19123881,4562321,12695604,23238756,23274051,24297607,21104975,
   14165134,22414690,15909991,10100394,5901351,14373331,639214,20097539,17838158,
   24467724,13209861,19443406,24163339,14982583,17151093,9487846,22152273,2590386,
   5939691,3169546,19978767,7047796,18174472,19005750,18035287,6938130,3421847,
   4599375,16451797,23770451,10071493,551000965836,49354357415705736426444527052211816], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case69 : Realizes 24 (shape 24 2 9 38 8) :=
  verify_sound 24 ⟨2,9,38,8⟩ words69.val words69.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words70 : { ws : List ℕ // verify 24 ⟨2,9,37,13⟩ ws = true } :=
  ⟨[3232,4495,133675,565934,364226,350370,594153,634894,276663,
   701778,499401,8408308,16781346,13674615,20238854,6799607,5915977,14897783,
   5612565,8924900,23725618,10988936,17476050,10685925,13828841,23283983,1528182,
   14201064,9114150,18076809,5291762,19300431,9524321,2306388,22754451,14978582,
   20094024,13879694,17223205,22222217,15041156,8437891,593551,11029543,17943925,
   20001514,1422423,16158101,20451491528866995222,818299407557535802916948454026838575], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case70 : Realizes 24 (shape 24 2 9 37 13) :=
  verify_sound 24 ⟨2,9,37,13⟩ words70.val words70.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words71 : { ws : List ℕ // verify 24 ⟨2,9,36,18⟩ ws = true } :=
  ⟨[14645,10917,245250,575891,384435,528653,732371,172623,401527,
   315823,44499,13241038,24795685,17532457,18323466,563310,2231648,12208808,
   8884270,11248172,5622004,21530664,10804430,1561746,13650033,23398791,21317840,
   5678128,22036935,5557575,18959461,11944649,7868104,14110773,3479975,24621218,
   3853321,7363721,24760462,397526,22387857,11613508,8392070,494629,2807846,
   14866914,20067920,603568636715690021078050004,277004633094829256246296710034988645], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case71 : Realizes 24 (shape 24 2 9 36 18) :=
  verify_sound 24 ⟨2,9,36,18⟩ words71.val words71.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys8 : List Key := [⟨2,7,39,11⟩,⟨2,7,38,16⟩,⟨2,8,39,7⟩,⟨2,8,38,12⟩,⟨2,8,37,17⟩,⟨2,9,38,8⟩,⟨2,9,37,13⟩,⟨2,9,36,18⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group8 : ∀ v ∈ keys8, Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case64, (List.forall_mem_cons.mpr ⟨case65, (List.forall_mem_cons.mpr ⟨case66, (List.forall_mem_cons.mpr ⟨case67, (List.forall_mem_cons.mpr ⟨case68, (List.forall_mem_cons.mpr ⟨case69, (List.forall_mem_cons.mpr ⟨case70, (List.forall_mem_cons.mpr ⟨case71, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words72 : { ws : List ℕ // verify 24 ⟨3,2,43,8⟩ ws = true } :=
  ⟨[9396,2408,7444,500778,612810,20298026,2276064,19370029,17182447,
   12910710,22791283,2528801,16886318,8106037,9878134,19019797,21465219,20337192,
   5838919,10771975,22317612,21027954,13849751,10193479,24792581,18546823,660073,
   378477,175696,4524747,21354006,6914647,12784914,1159251,22194830,11018342,
   514257,3655341,23772580,12826816,8586412,16102643,4765190,3325163,3842185,
   1516231,9964166,23409921,517018536396,269026162540047327257600849033611307], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case72 : Realizes 24 (shape 24 3 2 43 8) :=
  verify_sound 24 ⟨3,2,43,8⟩ words72.val words72.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words73 : { ws : List ℕ // verify 24 ⟨3,2,42,13⟩ ws = true } :=
  ⟨[18634,10633,22214,398994,52354,15742188,9899329,15028277,8925556,
   7883125,18548746,8740453,23114836,22548802,5332640,8996130,20359335,13731407,
   8632899,4963499,8019297,17944998,14757928,148979,15077867,4901097,17846465,
   24128813,6443531,5980661,18585043,11649485,9017815,16833843,19995798,15257984,
   23346825,2298927,14165590,3155431,3643797,3867205,18088453,14245064,13161811,
   23431719,4302509,12337761150319054183,380885084092128980287782635498609670], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case73 : Realizes 24 (shape 24 3 2 42 13) :=
  verify_sound 24 ⟨3,2,42,13⟩ words73.val words73.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words74 : { ws : List ℕ // verify 24 ⟨3,2,41,18⟩ ws = true } :=
  ⟨[5776,21038,23911,597320,266286,3288630,21312659,3913793,19532170,
   1815814,3384499,20265168,16156204,3497551,13278827,2606341,16832654,22282353,
   148211,23254351,10507569,14223627,12598888,1644268,16884807,5291694,12242117,
   2119987,14212181,16392293,17470102,24824358,23514155,679058,9649682,19249254,
   14995702,16784524,1290442,6379844,442449,6727028,7768389,19353292,9157921,
   9448556,208706302993265303276233873,874419786401792078986732462278838630], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case74 : Realizes 24 (shape 24 3 2 41 18) :=
  verify_sound 24 ⟨3,2,41,18⟩ words74.val words74.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words75 : { ws : List ℕ // verify 24 ⟨3,3,42,9⟩ ws = true } :=
  ⟨[2223,5588,4488,216577,503462,273071,9806060,5876135,11550966,
   4399842,1523860,9535958,13324879,13655438,17156357,20682326,7462574,20188813,
   2408141,20385809,6761553,22206788,3181010,20296244,1226327,24316583,22414691,
   24619659,24773104,11743332,1629327,9444678,2822568,8959086,20333248,7912865,
   16977608,78472,19273024,19204705,24555050,10522926,21181735,4443825,6455990,
   17108521,17466674,19436853,21221944658435,15994876762409062310886742920106566], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case75 : Realizes 24 (shape 24 3 3 42 9) :=
  verify_sound 24 ⟨3,3,42,9⟩ words75.val words75.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words76 : { ws : List ℕ // verify 24 ⟨3,3,41,14⟩ ws = true } :=
  ⟨[1590,5345,20936,646740,47462,411842,14108945,10919470,14817591,
   6693896,3166422,16422635,21405764,19240374,689427,13222376,18143855,1190607,
   11656711,18949575,8096435,17140196,23307628,13279335,12910831,6806917,9591251,
   4772192,10149507,22154578,9488901,18453568,593349,8620586,22270256,17939878,
   24447396,7002624,15379088,11820469,4818440,5850486,13145729,1133770,3202060,
   13735248,16076192,593417352780834027715,227541030402204456580866093087130312], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case76 : Realizes 24 (shape 24 3 3 41 14) :=
  verify_sound 24 ⟨3,3,41,14⟩ words76.val words76.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words77 : { ws : List ℕ // verify 24 ⟨3,3,40,19⟩ ws = true } :=
  ⟨[4812,14053,518,183623,674295,380967,4794635,19180997,19408259,
   6631798,22780480,8469716,11157942,21441014,23666293,24663185,1344141,12863558,
   6871083,24219660,9948679,22394444,21156967,13738212,3464806,8102094,9589294,
   3160495,12059778,5780099,2626157,20223688,17992417,1461698,22265102,2104876,
   16404011,24448704,20660481,1524053,4400202,2802803,18317581,1561861,10013142,
   13642922,6672240388172797399834790432,25139493480501209709880742089204266], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case77 : Realizes 24 (shape 24 3 3 40 19) :=
  verify_sound 24 ⟨3,3,40,19⟩ words77.val words77.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words78 : { ws : List ℕ // verify 24 ⟨3,4,43,0⟩ ws = true } :=
  ⟨[2194,9708,9860,475201,198067,340334,134400,6735968,7352515,
   7973426,15293677,7512554,21420576,9461173,19367429,22128716,17274272,9047758,
   14914051,14855776,2367123,17128917,6013196,23431908,23286290,1815114,8594774,
   23572135,4630229,22201704,15814816,3910693,15872465,18515555,21466414,22228631,
   2785606,11781507,12145997,18140653,2658656,20383926,23736560,5456275,20203729,
   2399286,8431117,8736804,10208306,20692164,679264637521599645276099628675350195], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case78 : Realizes 24 (shape 24 3 4 43 0) :=
  verify_sound 24 ⟨3,4,43,0⟩ words78.val words78.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words79 : { ws : List ℕ // verify 24 ⟨3,4,41,10⟩ ws = true } :=
  ⟨[23718,6625,15904,415060,441504,447684,241751,16363031,13731123,
   1587469,9769680,2415014,1187406,22252176,9584661,10570447,6572172,7966063,
   2279616,12685961,7706926,24490596,17377827,7869985,6934698,2721040,15083795,
   3911941,24787369,14832997,1390219,22206543,10509366,23447840,18194534,17957110,
   22482418,8531247,6761078,15250786,24548753,23338275,14221712,1659372,24576277,
   8966178,21206624,7899811,686464156981937,209866816929762148499286160776251945], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case79 : Realizes 24 (shape 24 3 4 41 10) :=
  verify_sound 24 ⟨3,4,41,10⟩ words79.val words79.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys9 : List Key := [⟨3,2,43,8⟩,⟨3,2,42,13⟩,⟨3,2,41,18⟩,⟨3,3,42,9⟩,⟨3,3,41,14⟩,⟨3,3,40,19⟩,⟨3,4,43,0⟩,⟨3,4,41,10⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group9 : ∀ v ∈ keys9, Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case72, (List.forall_mem_cons.mpr ⟨case73, (List.forall_mem_cons.mpr ⟨case74, (List.forall_mem_cons.mpr ⟨case75, (List.forall_mem_cons.mpr ⟨case76, (List.forall_mem_cons.mpr ⟨case77, (List.forall_mem_cons.mpr ⟨case78, (List.forall_mem_cons.mpr ⟨case79, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words80 : { ws : List ℕ // verify 24 ⟨3,4,40,15⟩ ws = true } :=
  ⟨[19830,9830,22017,118912,331854,702583,734732,23200960,16960552,
   13879631,12883016,11672201,13214054,14942801,15981857,16391848,20175394,2491026,
   18275776,3560176,7651787,19282061,24744325,11193847,335411,13831521,3757480,
   17966412,4800583,18581813,19085544,10009970,6367409,23740421,2135158,10585745,
   3582997,24127176,9897359,5906765,17150639,19632613,20404426,5953575,4725219,
   24483078,21607426,16099002377678469236302,767171238295865552361105454825328150], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case80 : Realizes 24 (shape 24 3 4 40 15) :=
  verify_sound 24 ⟨3,4,40,15⟩ words80.val words80.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words81 : { ws : List ℕ // verify 24 ⟨3,5,41,6⟩ ws = true } :=
  ⟨[12597,3703,8651,233523,340146,728524,426211,145504,6997135,
   18337034,3420693,6897357,21182637,1222122,13219488,14389838,18190849,18109484,
   13772513,11700960,23248262,3331440,3455628,7673908,1638678,13872169,21303986,
   18074112,17443942,18260451,13176523,8619511,2730709,23202257,7874639,2112877,
   7737602,21122519,737738,22779918,21548342,5580134,18128613,18439522,23667347,
   24467056,9503860,183497,14139474,184817748,339108563409879822095343360986405313], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case81 : Realizes 24 (shape 24 3 5 41 6) :=
  verify_sound 24 ⟨3,5,41,6⟩ words81.val words81.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words82 : { ws : List ℕ // verify 24 ⟨3,5,40,11⟩ ws = true } :=
  ⟨[20591,3108,17999,239665,180942,740788,429767,722410,2415718,
   16110192,23672297,8501668,11255861,3852551,6857097,11112451,14361190,5656662,
   2545188,22741067,22643936,19044609,5940820,7740107,24396096,1409332,4599302,
   9586917,4654283,24751393,7886210,13941376,18591141,13344224,10893922,10966244,
   5350643,20332623,15880520,13677047,22794756,6308439,11810339,6752842,24283406,
   5262890,22103688,13187638,4018136636474672,218099743037724466569026252797271105], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case82 : Realizes 24 (shape 24 3 5 40 11) :=
  verify_sound 24 ⟨3,5,40,11⟩ words82.val words82.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words83 : { ws : List ℕ // verify 24 ⟨3,5,39,16⟩ ws = true } :=
  ⟨[16613,6251,22643,383520,525026,660740,578051,88288,10572050,
   15241920,117301,13704782,7979439,8009867,3293548,9588103,1638737,10014359,
   15867306,14897868,12128645,20628174,12900512,12781066,24727605,5557682,3919189,
   8721824,22185036,5362007,9633941,20006054,8628683,11575831,6883797,23775750,
   13765097,24577741,23333039,2800902,12107156,1818185,14954535,3451087,12045321,
   24687652,7451925,615608563956434021882412,683013990013000880366533953515212815], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case83 : Realizes 24 (shape 24 3 5 39 16) :=
  verify_sound 24 ⟨3,5,39,16⟩ words83.val words83.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words84 : { ws : List ℕ // verify 24 ⟨3,6,40,7⟩ ws = true } :=
  ⟨[14453,1233,19084,80457,760112,212363,86258,605270,535272,
   13688042,531083,13929685,12893409,22559874,16460375,18505395,18064036,242888,
   12047748,9587893,17433700,11112165,18981201,12115378,15834419,15063434,23381379,
   19972550,4242445,20688110,398998,11817289,12672014,21610670,16171400,5355104,
   10495620,669382,2115283,15906257,5488715,4396302,3494955,23348295,22616455,
   8467827,2426149,24577284,19421221,19331077828,65245389240604674100846619573856450], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case84 : Realizes 24 (shape 24 3 6 40 7) :=
  verify_sound 24 ⟨3,6,40,7⟩ words84.val words84.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words85 : { ws : List ℕ // verify 24 ⟨3,6,39,12⟩ ws = true } :=
  ⟨[14536,14036,8704,297136,209033,40270,410678,497745,248238,
   7479875,18042088,23530088,6669621,22104719,10060340,4795926,1135119,22198919,
   3432044,3614443,11553474,17943693,17022709,754826,16843459,10033573,1429517,
   10997384,20462154,19580055,11061740,14269154,10668439,22023364,23363979,1458388,
   1676649,7027873,22395446,12035463,2231463,22128941,10535661,23256615,15995908,
   13281352,5656902,3187119,778388825604594702,279219353287068775893081686909782496], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case85 : Realizes 24 (shape 24 3 6 39 12) :=
  verify_sound 24 ⟨3,6,39,12⟩ words85.val words85.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words86 : { ws : List ℕ // verify 24 ⟨3,6,38,17⟩ ws = true } :=
  ⟨[23887,13897,8268,613798,741899,564643,180967,166926,565260,
   10650688,662023,15208788,22463810,22483151,9120269,22362532,5604019,9558021,
   15453622,17965222,5818644,12165575,205874,20480310,2557670,5942738,1591783,
   6631478,22614320,4563170,12113089,3810668,13085778,15905844,12721811,23200501,
   1629299,8588769,7940131,21355597,18131566,8078988,3423541,3292240,13126967,
   9853090,20428134,23071675440210089751433956,506828560866977335106247274142540517], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case86 : Realizes 24 (shape 24 3 6 38 17) :=
  verify_sound 24 ⟨3,6,38,17⟩ words86.val words86.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words87 : { ws : List ℕ // verify 24 ⟨3,7,39,8⟩ ws = true } :=
  ⟨[21936,11938,1136,147946,7504,266674,605290,496247,362034,
   461027,16047565,15271953,15774067,21552649,9851460,10665203,18271427,21300471,
   2281837,24198709,16978277,17376886,8740000,15025447,15335926,6333608,24525067,
   14288616,20398338,23234217,11556561,16096428,23103882,24323090,7883821,9520259,
   5462435,11998806,18452038,6727694,23465987,16010645,8069676,22126982,2236074,
   3512404,24140420,21508102,20586069,323386344590,919906214638161597308165826556505602], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case87 : Realizes 24 (shape 24 3 7 39 8) :=
  verify_sound 24 ⟨3,7,39,8⟩ words87.val words87.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys10 : List Key := [⟨3,4,40,15⟩,⟨3,5,41,6⟩,⟨3,5,40,11⟩,⟨3,5,39,16⟩,⟨3,6,40,7⟩,⟨3,6,39,12⟩,⟨3,6,38,17⟩,⟨3,7,39,8⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group10 : ∀ v ∈ keys10, Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case80, (List.forall_mem_cons.mpr ⟨case81, (List.forall_mem_cons.mpr ⟨case82, (List.forall_mem_cons.mpr ⟨case83, (List.forall_mem_cons.mpr ⟨case84, (List.forall_mem_cons.mpr ⟨case85, (List.forall_mem_cons.mpr ⟨case86, (List.forall_mem_cons.mpr ⟨case87, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words88 : { ws : List ℕ // verify 24 ⟨3,7,38,13⟩ ws = true } :=
  ⟨[22031,14572,9223,112723,277943,37127,267670,180320,299030,
   280684,2241189,11638252,21585065,20485783,9478798,15436115,13655521,1223139,
   1715443,217234,20467812,18225857,10125837,15870697,23628133,21299759,4742389,
   22616237,15813067,4408429,17051346,6825354,6661237,13717907,12069105,14097137,
   72883,23712802,6397442,9998794,417448,10044691,21407862,23414407,6805960,
   11979251,10537333,12289472,9698555078428051842,724551459760808290717863772431787093], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case88 : Realizes 24 (shape 24 3 7 38 13) :=
  verify_sound 24 ⟨3,7,38,13⟩ words88.val words88.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words89 : { ws : List ℕ // verify 24 ⟨3,7,37,18⟩ ws = true } :=
  ⟨[10978,12864,20805,464949,737869,297458,564642,85270,106506,
   699624,16391881,24695368,18165877,22234473,19114019,3359085,24773925,15291529,
   24162448,8803754,3159344,17043567,4818274,15418807,15970848,21172776,14752176,
   3332683,14799571,8848453,15997252,20328128,6886892,670032,22654442,19436996,
   24498476,18339347,773346,20029158,5462497,21599906,22249622,20241901,1585319,
   11666856,7641102,659707846561082178841692899,558873069618294271332360421465267732], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case89 : Realizes 24 (shape 24 3 7 37 18) :=
  verify_sound 24 ⟨3,7,37,18⟩ words89.val words89.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words90 : { ws : List ℕ // verify 24 ⟨3,8,38,9⟩ ws = true } :=
  ⟨[6742,22090,19525,430738,405219,182804,296173,496840,167468,
   311750,118422,24616614,10209355,19385704,14768420,2136565,16910582,4762024,
   16384080,14736992,1450096,20634753,15382119,3807375,9546259,12735766,10733665,
   1491314,6926634,9033780,5675081,10572243,24525901,758833,5975232,21415655,
   11780480,4441547,22130161,8570209,15080727,24647114,9939348,11207333,607427,
   3287047,14942701,154281,11983412,13827967099413,753675656206350882614115571865064681], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case90 : Realizes 24 (shape 24 3 8 38 9) :=
  verify_sound 24 ⟨3,8,38,9⟩ words90.val words90.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words91 : { ws : List ℕ // verify 24 ⟨3,8,37,14⟩ ws = true } :=
  ⟨[11814,14770,10902,183573,502454,152074,467140,384194,140448,
   115307,769610,20031500,9871604,1721506,22326848,18515431,24711219,7946733,
   1361997,12690452,19278129,9517574,15044691,16435913,7378579,23247185,6309494,
   3809793,14196838,19142068,7701829,22491347,23221472,16953429,4730573,3605221,
   10914824,2832424,22424742,13129777,23189223,14886999,12822248,13075044,21053451,
   24788333,18319598,15995619,131666796162441790599,227329725721312757320366102275561522], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case91 : Realizes 24 (shape 24 3 8 37 14) :=
  verify_sound 24 ⟨3,8,37,14⟩ words91.val words91.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words92 : { ws : List ℕ // verify 24 ⟨3,8,36,19⟩ ws = true } :=
  ⟨[11945,22962,4115,414131,319028,70321,513549,568038,598022,
   272881,132468,9841764,23444673,5493077,11744819,12636256,23370895,22773838,
   1135221,23143620,9442672,13688334,16489939,604374,22131021,9014757,6565317,
   23551121,2708490,21499296,11965009,20654242,5844055,17177256,1608873,3492486,
   3614247,5976208,14388264,5651969,13714119,8469550,22432263,8789007,10067535,
   24787283,3451112,5493986051426736419464467144,603618625423326384345322241643913964], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case92 : Realizes 24 (shape 24 3 8 36 19) :=
  verify_sound 24 ⟨3,8,36,19⟩ words92.val words92.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words93 : { ws : List ℕ // verify 24 ⟨3,9,39,0⟩ ws = true } :=
  ⟨[5783,10322,2416,426379,252426,300612,88111,44581,72232,
   527639,466327,570484,12934627,7840779,15318438,13215893,480756,13893806,
   3200709,9996942,22224938,13969025,19303011,1806801,14745928,5321287,18581654,
   21335244,7491240,6607876,11686406,8047056,8535762,5625388,7415219,18924128,
   23478859,3839601,9130195,3169641,21304840,24713539,17969632,17279689,1183180,
   6331830,20698548,6794501,15420705,8107520,16293170,8733330844293157790801550773984374], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case93 : Realizes 24 (shape 24 3 9 39 0) :=
  verify_sound 24 ⟨3,9,39,0⟩ words93.val words93.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words94 : { ws : List ℕ // verify 24 ⟨3,9,37,10⟩ ws = true } :=
  ⟨[14643,14609,9408,758154,470570,36936,724290,75343,114280,
   285163,139754,110180,19322571,23679526,1261059,10175915,1610442,20125111,
   13273833,13116896,23119987,5788066,10497061,532002,602677,24368323,13914468,
   21484999,13081939,14146928,3850855,3442272,14274766,5867720,8627541,1706220,
   6718935,17381559,5625588,21372950,17505706,6438450,17063310,7513632,429605,
   11097236,10106884,1132725,3627180,394040168766503,314471412549558640580312334237796804], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case94 : Realizes 24 (shape 24 3 9 37 10) :=
  verify_sound 24 ⟨3,9,37,10⟩ words94.val words94.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words95 : { ws : List ℕ // verify 24 ⟨3,9,36,15⟩ ws = true } :=
  ⟨[1459,18730,13315,563914,87794,569652,417299,283794,626180,
   755752,66128,362166,9635406,9448655,13179316,18275458,20976119,13932011,
   6431106,16156851,10558470,22030443,16830920,23337408,9818722,13285925,17119862,
   1220209,24581233,4773197,12691050,1183180,22615399,11802316,8006128,7461298,
   1548718,18144875,23146215,16129494,16433795,580175,5676180,4924942,16294215,
   9050624,22141957,3188902,13590793704586180037266,376061824305866197554756514847246887], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case95 : Realizes 24 (shape 24 3 9 36 15) :=
  verify_sound 24 ⟨3,9,36,15⟩ words95.val words95.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys11 : List Key := [⟨3,7,38,13⟩,⟨3,7,37,18⟩,⟨3,8,38,9⟩,⟨3,8,37,14⟩,⟨3,8,36,19⟩,⟨3,9,39,0⟩,⟨3,9,37,10⟩,⟨3,9,36,15⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group11 : ∀ v ∈ keys11, Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case88, (List.forall_mem_cons.mpr ⟨case89, (List.forall_mem_cons.mpr ⟨case90, (List.forall_mem_cons.mpr ⟨case91, (List.forall_mem_cons.mpr ⟨case92, (List.forall_mem_cons.mpr ⟨case93, (List.forall_mem_cons.mpr ⟨case94, (List.forall_mem_cons.mpr ⟨case95, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words96 : { ws : List ℕ // verify 24 ⟨4,2,44,0⟩ ws = true } :=
  ⟨[23682,18436,3829,6191,700685,296271,2148653,3807913,12065191,
   10603913,22108498,6701509,8898788,23315168,24772808,9636436,1431080,4305072,
   3705454,1286256,5348033,10913510,20187369,16261843,14685739,18272495,20589738,
   10002094,9622038,5839319,14962724,13184420,8992821,375989,23514799,5683591,
   13354452,3196043,3881287,17417557,23464235,5870210,21710223,3595488,9439607,
   16173600,15866487,12962826,16785730,11029188,178501698887154426953567793705129685], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case96 : Realizes 24 (shape 24 4 2 44 0) :=
  verify_sound 24 ⟨4,2,44,0⟩ words96.val words96.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words97 : { ws : List ℕ // verify 24 ⟨4,2,42,10⟩ ws = true } :=
  ⟨[1718,20869,23818,20131,141899,530699,7835095,21602311,5720774,
   14689811,11226272,10521876,21547268,18008588,1181995,2501171,24645011,23381012,
   19315072,22151243,10956483,17060942,24675412,8821804,6340305,12815076,23219392,
   16358948,17476002,23345296,7484592,11708621,18324203,13634868,10997811,17218634,
   3390086,14196791,8075829,13673653,19082633,7934059,757392,6602133,5966401,
   18986293,7658981,24821324,12757602735375,643903955033223988155301758326524555], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case97 : Realizes 24 (shape 24 4 2 42 10) :=
  verify_sound 24 ⟨4,2,42,10⟩ words97.val words97.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words98 : { ws : List ℕ // verify 24 ⟨4,2,41,15⟩ ws = true } :=
  ⟨[1303,170,14530,11266,696768,331271,564684,15219972,15904150,
   515272,148560,17478118,21366925,23405987,18591378,3817068,3510982,20676801,
   9550511,18963599,6981867,8032589,11055154,18195528,9484869,20093268,19404521,
   11817165,16927948,1127444,21441585,3739955,17095329,14100752,14270785,5283438,
   24795693,12081426,21288679,20011189,15784555,7652520,4595171,19305568,5644391,
   9460294,11191415,3103942180081055024746,690781448648645345818889176476556887], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case98 : Realizes 24 (shape 24 4 2 41 15) :=
  verify_sound 24 ⟨4,2,41,15⟩ words98.val words98.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words99 : { ws : List ℕ // verify 24 ⟨4,3,42,6⟩ ws = true } :=
  ⟨[207,18580,24234,5826,233033,329864,643628,7481966,11618567,
   21224961,8071218,3490245,15849876,23268366,2404679,13837348,21087597,3560621,
   17828359,529909,11848980,14397107,3841193,4766988,11675343,14884913,15766724,
   2371183,741896,19345911,11719404,19946561,13916784,10132087,18885836,3191307,
   15376503,22583009,15345668,19382421,19073485,2546257,10095217,183532,7353647,
   10933769,14783169,19249477,9148753,756450512,190959612447509992410905322826897975], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case99 : Realizes 24 (shape 24 4 3 42 6) :=
  verify_sound 24 ⟨4,3,42,6⟩ words99.val words99.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words100 : { ws : List ℕ // verify 24 ⟨4,3,41,11⟩ ws = true } :=
  ⟨[19810,1508,2217,144,155179,624199,628749,19282033,20596853,
   8038900,4850961,22587474,6603202,18142629,16175446,18563552,10629815,14850545,
   20974246,9128965,10880370,3299727,9586883,22520544,14730857,23138510,18071885,
   19309238,6565521,24743246,2498288,8503982,11116934,19640328,12748521,5964916,
   12959312,2326856,20456076,370094,9952449,13839873,10032224,4434101,5610928,
   23747939,2545889,9681270,8001304446196911,604930730609013225909654591877848324], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case100 : Realizes 24 (shape 24 4 3 41 11) :=
  verify_sound 24 ⟨4,3,41,11⟩ words100.val words100.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words101 : { ws : List ℕ // verify 24 ⟨4,3,40,16⟩ ws = true } :=
  ⟨[9836,12771,23137,402,334290,381222,185650,16172640,3321348,
   5442577,18431191,20993412,5671223,8069312,16373096,9546193,15980241,21367406,
   13927776,10762369,17105031,2818795,17185524,2251278,1450101,20600999,10884369,
   6869153,11212884,6928112,9588455,18200610,10986658,6739698,2795762,19530859,
   16850949,14230151,8914517,20102832,18064108,23448909,24256931,11843687,21088783,
   11682861,16464548,528986957246085187639437,226164533317137756757098457389025418], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case101 : Realizes 24 (shape 24 4 3 40 16) :=
  verify_sound 24 ⟨4,3,40,16⟩ words101.val words101.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words102 : { ws : List ℕ // verify 24 ⟨4,4,41,7⟩ ws = true } :=
  ⟨[14416,8530,16579,24201,379072,721476,597001,19525,12822638,
   23766058,1190356,21257643,10706548,14177543,5719383,16111794,22434339,3916980,
   16076137,8785488,12635407,572660,21585350,22623937,21102978,20037129,6656467,
   19439809,18556077,4762703,14690699,20097095,22028714,6858197,4497094,13220880,
   16470533,14113299,12758532,1152240,4838819,14931026,17874338,12226977,7375555,
   12301000,24810753,2851238,8522019,18513107244,851112802461941035826631545667987757], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case102 : Realizes 24 (shape 24 4 4 41 7) :=
  verify_sound 24 ⟨4,4,41,7⟩ words102.val words102.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words103 : { ws : List ℕ // verify 24 ⟨4,4,40,12⟩ ws = true } :=
  ⟨[11457,11923,23973,1454,55567,704106,180230,379029,8914667,
   4762643,15259044,23247116,12682544,1753585,18415882,14201158,10095842,19635362,
   21740199,147822,12768873,1289509,7835049,15078099,24463568,3286738,11668005,
   18131379,23510371,12821057,7477632,8063341,5591240,17437709,15814807,1127700,
   9142997,10566294,19565063,13214263,23267345,15948896,3412457,20027847,19409396,
   2512627,10961505,19190885,720931673510461004,513652160098716101255279940795059375], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case103 : Realizes 24 (shape 24 4 4 40 12) :=
  verify_sound 24 ⟨4,4,40,12⟩ words103.val words103.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys12 : List Key := [⟨4,2,44,0⟩,⟨4,2,42,10⟩,⟨4,2,41,15⟩,⟨4,3,42,6⟩,⟨4,3,41,11⟩,⟨4,3,40,16⟩,⟨4,4,41,7⟩,⟨4,4,40,12⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group12 : ∀ v ∈ keys12, Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case96, (List.forall_mem_cons.mpr ⟨case97, (List.forall_mem_cons.mpr ⟨case98, (List.forall_mem_cons.mpr ⟨case99, (List.forall_mem_cons.mpr ⟨case100, (List.forall_mem_cons.mpr ⟨case101, (List.forall_mem_cons.mpr ⟨case102, (List.forall_mem_cons.mpr ⟨case103, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words104 : { ws : List ℕ // verify 24 ⟨4,4,39,17⟩ ws = true } :=
  ⟨[3084,21741,753,21015,210582,414053,468646,395783,4629218,
   2462337,23382707,23243503,315947,2305322,21321256,11209284,22027632,8731040,
   9081966,19044367,23662254,23212355,24296716,17075845,18009827,7474610,23593045,
   7684502,4825678,8559723,1255154,12624399,15447411,18254442,18056722,20235348,
   21446866,722258,1686677,12035310,11942049,14129889,2363685,17862675,18320588,
   15981941,16915053,9218445691124932427859144,188788883149299696733234377818452663], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case104 : Realizes 24 (shape 24 4 4 39 17) :=
  verify_sound 24 ⟨4,4,39,17⟩ words104.val words104.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words105 : { ws : List ℕ // verify 24 ⟨4,5,40,8⟩ ws = true } :=
  ⟨[10785,3691,20150,14358,539168,376544,269809,347789,396974,
   14754435,701637,16422162,11198022,21538401,5747955,8817892,10574307,23251078,
   17518675,9473542,7059628,19404074,4278391,8040513,11731254,19113324,10772101,
   9930324,1814800,17550543,7505364,20491840,3459510,7414929,9846103,14953510,
   15801000,340680,20414564,8071627,13943428,7818679,4207242,2643301,24482481,
   4672054,22066722,428404,7868460,111888712101,290879128919641039882833747526462986], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case105 : Realizes 24 (shape 24 4 5 40 8) :=
  verify_sound 24 ⟨4,5,40,8⟩ words105.val words105.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words106 : { ws : List ℕ // verify 24 ⟨4,5,39,13⟩ ws = true } :=
  ⟨[4329,9760,2423,11886,530580,141795,218533,514327,436227,
   14796424,10717683,11257868,13899154,11577617,4675696,20076560,5943663,23303526,
   4621810,13129250,12192464,4278732,3901068,7708721,13864288,19928180,5282130,
   7382464,18168012,22257742,5587234,24132753,14013591,7804562,6897847,14364980,
   23775593,20200973,7964879,1596723,20980119,3743945,2796225,24808659,2445773,
   1166894,20649269,16407121,4918190803346719393,232844054486255018887505332897197777], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case106 : Realizes 24 (shape 24 4 5 39 13) :=
  verify_sound 24 ⟨4,5,39,13⟩ words106.val words106.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words107 : { ws : List ℕ // verify 24 ⟨4,5,38,18⟩ ws = true } :=
  ⟨[9730,7680,10819,4214,276525,672495,772168,493069,252170,
   9848971,18240708,14320806,5620430,17254611,24451187,2803115,8012978,7803187,
   24303084,5783245,5591148,4954836,15117001,15811627,11934771,22550823,10879281,
   4477671,3910677,3430129,8768204,20584128,13110722,18463360,22665582,2101684,
   1653922,15969832,9024583,9948481,5506784,19303732,12232707,6686417,15872646,
   199406,10633801,674976114978717725971883698,23710536320006677898915886725768941], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case107 : Realizes 24 (shape 24 4 5 38 18) :=
  verify_sound 24 ⟨4,5,38,18⟩ words107.val words107.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words108 : { ws : List ℕ // verify 24 ⟨4,6,39,9⟩ ws = true } :=
  ⟨[19476,15701,17505,6263,571599,48496,417383,625804,375303,
   72305,18982498,9109940,6331732,15391329,756364,13965579,3682614,5457141,
   4710034,245045,7029493,22414641,8638833,5353811,23142545,14237203,20422827,
   6816108,4404691,12656069,1415476,9504330,9983351,15794499,11687331,11031077,
   7488086,2229669,8847948,12148182,10617334,5556480,22096131,5496240,24381124,
   16140005,8832597,19335591,9917133,118448377993,874550287489726127696745375764398355], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case108 : Realizes 24 (shape 24 4 6 39 9) :=
  verify_sound 24 ⟨4,6,39,9⟩ words108.val words108.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words109 : { ws : List ℕ // verify 24 ⟨4,6,38,14⟩ ws = true } :=
  ⟨[23888,16032,15622,13846,114411,646280,153091,109101,502957,
   215797,10567381,7686284,21156919,14012736,17006689,6916654,2310294,20650277,
   24415872,15769138,12699893,18879888,3780040,5976135,3905573,9517746,1334836,
   24531202,24366414,378924,13968993,20328128,79504,14800161,23730193,14094899,
   13149902,2631076,8011304,5579110,9948843,7491209,10700129,1119716,13178383,
   21103058,8788402,14932240,794496129429339020642,689870770815430112380423019856763019], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case109 : Realizes 24 (shape 24 4 6 38 14) :=
  verify_sound 24 ⟨4,6,38,14⟩ words109.val words109.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words110 : { ws : List ℕ // verify 24 ⟨4,6,37,19⟩ ws = true } :=
  ⟨[5792,23668,11985,4141,478242,470764,144083,466662,245349,
   268590,22627342,22317482,3485864,1286703,7014060,18536676,5963907,20372768,
   3587713,20006315,9686341,22466820,15279715,3643744,21204521,5785869,17006926,
   10527241,16466312,440486,24391169,10687170,23548274,10994292,9548420,17531362,
   18025044,9845921,24265346,18886893,2279029,9799958,17209923,19387626,4560623,
   1267052,24708650,5662684414844943687673552430,359716666942518193880925591098853514], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case110 : Realizes 24 (shape 24 4 6 37 19) :=
  verify_sound 24 ⟨4,6,37,19⟩ words110.val words110.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words111 : { ws : List ℕ // verify 24 ⟨4,7,40,0⟩ ws = true } :=
  ⟨[2350,19151,14923,2452,244032,144885,98726,149510,340567,
   538153,298368,11156069,23698830,5282092,22589157,23215156,21211856,1409160,
   10040938,10129121,16886308,8945751,5677070,16824533,23437781,2728277,502291,
   6458859,15117955,2530404,18453143,6358417,11633892,5616239,5557460,9874004,
   5970320,2362806,8608790,18326757,7888278,7899720,23629409,9819172,6897935,
   21255407,14332055,12074739,21547680,8108546,5834050,918477948871837404446192487944017641], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case111 : Realizes 24 (shape 24 4 7 40 0) :=
  verify_sound 24 ⟨4,7,40,0⟩ words111.val words111.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys13 : List Key := [⟨4,4,39,17⟩,⟨4,5,40,8⟩,⟨4,5,39,13⟩,⟨4,5,38,18⟩,⟨4,6,39,9⟩,⟨4,6,38,14⟩,⟨4,6,37,19⟩,⟨4,7,40,0⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group13 : ∀ v ∈ keys13, Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case104, (List.forall_mem_cons.mpr ⟨case105, (List.forall_mem_cons.mpr ⟨case106, (List.forall_mem_cons.mpr ⟨case107, (List.forall_mem_cons.mpr ⟨case108, (List.forall_mem_cons.mpr ⟨case109, (List.forall_mem_cons.mpr ⟨case110, (List.forall_mem_cons.mpr ⟨case111, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words112 : { ws : List ℕ // verify 24 ⟨4,7,38,10⟩ ws = true } :=
  ⟨[16722,5481,10535,19560,36211,214263,208291,739333,662006,
   731529,525460,19009191,7486091,24398293,4554831,13635266,6422981,18514675,
   1813974,16433443,9459857,19633583,537204,4628688,5872689,22235179,19270385,
   7603589,21480551,19540425,20615914,15993413,19237421,16062931,21417249,24661076,
   24579721,17150691,10666421,8573483,10130500,6693313,12593582,7034112,10770819,
   8958448,2426345,2786727,23313425,77436754992654,551949024724087203401619495101083127], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case112 : Realizes 24 (shape 24 4 7 38 10) :=
  verify_sound 24 ⟨4,7,38,10⟩ words112.val words112.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words113 : { ws : List ℕ // verify 24 ⟨4,7,37,15⟩ ws = true } :=
  ⟨[23714,19755,20751,21544,395779,80264,704070,201837,440449,
   65845,590065,19154030,2406675,24529229,12638884,4956399,8048020,6757750,
   5625409,19971242,23697961,17062337,14287364,268337,17489108,2669578,18514315,
   5491350,24369651,11547716,4545571,15210039,6628512,10724404,17270826,20366727,
   19312099,24237488,10888296,18563652,20105582,3351680,21611854,24622802,21081282,
   21110281,23083180,12195240,17949138349372589813481,860647937153843087630227065981294033], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case113 : Realizes 24 (shape 24 4 7 37 15) :=
  verify_sound 24 ⟨4,7,37,15⟩ words113.val words113.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words114 : { ws : List ℕ // verify 24 ⟨4,8,38,6⟩ ws = true } :=
  ⟨[22737,10242,21814,15474,111955,313808,185744,544823,678934,
   340135,106913,502304,17111446,9050123,22588897,18122253,23333166,17157251,
   19248757,21338727,22371458,2819397,9831892,2464788,16440391,14790349,21612101,
   5341459,4438356,21368557,14852672,4922960,10196173,5627151,23245970,10062375,
   20683055,20340214,15929708,24588433,2509455,17468610,18331310,17989923,14959659,
   2562098,19300870,10591908,8634977,4234632,279220245,761568532541281424434998017143158007], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case114 : Realizes 24 (shape 24 4 8 38 6) :=
  verify_sound 24 ⟨4,8,38,6⟩ words114.val words114.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words115 : { ws : List ℕ // verify 24 ⟨4,8,37,11⟩ ws = true } :=
  ⟨[24192,15637,19524,16392,599210,738894,495274,668267,106017,
   626080,242743,234700,3441802,22454593,6736129,21220041,16375106,14846529,
   4869589,6633572,16908969,23416367,20164069,6960311,20207757,18140363,13177963,
   7649634,2107949,14096502,15336983,23464199,19963568,17218572,14389482,369198,
   15767046,2633301,2404017,3715568,16322839,21506440,11679830,17966580,19092660,
   12638903,18597984,5645334,23265520,22637235198993602,310418064673706249499460085165869582], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case115 : Realizes 24 (shape 24 4 8 37 11) :=
  verify_sound 24 ⟨4,8,37,11⟩ words115.val words115.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words116 : { ws : List ℕ // verify 24 ⟨4,8,36,16⟩ ws = true } :=
  ⟨[2573,5379,5198,5618,532967,83218,643216,572065,145423,
   282859,115734,757769,3152457,22304951,4936117,14996726,5899337,6652243,
   13770479,12724331,24654410,1645837,4822338,23614833,6379945,20152706,1789418,
   15290657,20349582,18037844,14953094,20297155,22632940,12764458,24752225,24383532,
   13158408,6636963,22753009,1287685,6736225,15219831,3834612,89296,6995236,
   5490155,13982087,9814067,154918372941085508315666,208484328143346488005372620746902253], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case116 : Realizes 24 (shape 24 4 8 36 16) :=
  verify_sound 24 ⟨4,8,36,16⟩ words116.val words116.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words117 : { ws : List ℕ // verify 24 ⟨4,9,37,7⟩ ws = true } :=
  ⟨[22259,10254,8854,20625,660839,144876,628448,431592,313875,
   570007,493712,579954,756007,3758478,5319177,5657703,16393329,1297623,
   24464016,22252229,22382794,13226176,19027232,17153046,7480369,10913255,4537928,
   16355049,16788933,12204083,3888580,9777233,435396,13716803,3815073,12784897,
   23512385,18104398,8487562,6341078,3682571,4831542,3354149,23306447,14400651,
   14966349,14895511,18940065,13879974,22302240,7930415792,67591139233310433250272420749946596], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case117 : Realizes 24 (shape 24 4 9 37 7) :=
  verify_sound 24 ⟨4,9,37,7⟩ words117.val words117.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words118 : { ws : List ℕ // verify 24 ⟨4,9,36,12⟩ ws = true } :=
  ⟨[23140,6321,5423,1202,512241,597623,449105,463372,272588,
   281894,366284,141397,315473,21341290,10521840,3295724,8503719,17972737,
   19239566,19193040,21743040,6997103,5775436,24190453,111670,15996322,14964801,
   10671373,22481248,18223307,12082606,23416259,19307107,22061699,7494816,11043209,
   20005588,11081847,22389302,20324075,768713,7656833,21142992,13764820,20089408,
   10502773,9863374,12926004,14142507,566372870845537654,376460976682232337507508957086332592], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case118 : Realizes 24 (shape 24 4 9 36 12) :=
  verify_sound 24 ⟨4,9,36,12⟩ words118.val words118.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words119 : { ws : List ℕ // verify 24 ⟨4,9,35,17⟩ ws = true } :=
  ⟨[16705,11810,18740,8778,656872,247108,508291,533190,546135,
   183375,754830,140648,544116,4266548,20438691,14161122,1316547,5692978,
   513587,21437463,5616898,6406741,13666627,21711279,13862579,9933194,22030823,
   20255758,9033772,21087238,9853477,6339083,8070700,20075956,16294130,13644262,
   1680581,19635526,9669985,24204644,7056844,14881193,3162423,23545867,21060268,
   23217610,13175237,21138688,4312119375642532872126537,143121050186404753378001677815817220], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case119 : Realizes 24 (shape 24 4 9 35 17) :=
  verify_sound 24 ⟨4,9,35,17⟩ words119.val words119.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys14 : List Key := [⟨4,7,38,10⟩,⟨4,7,37,15⟩,⟨4,8,38,6⟩,⟨4,8,37,11⟩,⟨4,8,36,16⟩,⟨4,9,37,7⟩,⟨4,9,36,12⟩,⟨4,9,35,17⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group14 : ∀ v ∈ keys14, Realizes 24 (shape 24 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case112, (List.forall_mem_cons.mpr ⟨case113, (List.forall_mem_cons.mpr ⟨case114, (List.forall_mem_cons.mpr ⟨case115, (List.forall_mem_cons.mpr ⟨case116, (List.forall_mem_cons.mpr ⟨case117, (List.forall_mem_cons.mpr ⟨case118, (List.forall_mem_cons.mpr ⟨case119, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def catalogue : List Key := keys0 ++ (keys1 ++ (keys2 ++ (keys3 ++ (keys4 ++ (keys5 ++ (keys6 ++ (keys7 ++ (keys8 ++ (keys9 ++ (keys10 ++ (keys11 ++ (keys12 ++ (keys13 ++ (keys14))))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive : keys 24 = catalogue := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem realize {v : Key} (h : v ∈ keys 24) : Realizes 24 (shape 24 v.t v.f v.p v.k) := by
  rw [exhaustive] at h
  simp only [catalogue,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact group0 _ h
  · exact group1 _ h
  · exact group2 _ h
  · exact group3 _ h
  · exact group4 _ h
  · exact group5 _ h
  · exact group6 _ h
  · exact group7 _ h
  · exact group8 _ h
  · exact group9 _ h
  · exact group10 _ h
  · exact group11 _ h
  · exact group12 _ h
  · exact group13 _ h
  · exact group14 _ h

end BHP.SmallishVerifier.Order24
end

open BHP SimpleGraph AlspachConjecture
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1_H2_R1.H2]
  rintro n hn h1 h2 h3 a hb ht hc ⟨u,v,w,x,y,z⟩ ⟨hh,hs⟩ cut rfl
  have ha : IsAncestorList 24 a := ⟨hb,ht,u,v,w,x,y,z⟩
  obtain ⟨v,hv,e⟩ := SmallishVerifier.smallish_key (by decide : 17 ≤ 24) ha hh hs
  rw [e]
  exact SmallishVerifier.Order24.realize hv
