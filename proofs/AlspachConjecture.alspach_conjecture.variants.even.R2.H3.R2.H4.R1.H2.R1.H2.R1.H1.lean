import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1_H2_R1

/-! The small-order construction at order 22. -/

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

/- SmallishOrder22 -/
section
namespace BHP.SmallishVerifier.Order22

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words0 : { ws : List ℕ // verify 22 ⟨0,0,38,8⟩ ws = true } :=
  ⟨[11836003,3312260,13636930,22185267,6982257,15869254,11147649,11796977,11618414,
   19374221,15833365,22040977,21337513,14331976,1160562,22497552,4570338,16351476,
   8849953,7607489,13076690,12058919,14266602,7450933,1180112,13839982,17367597,
   7884429,1549780,9971715,1524915,20268615,16060816,12223552,3485876,3711632,
   5837353,6437040,363633817992,186666089727136441468807941792848], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case0 : Realizes 22 (shape 22 0 0 38 8) :=
  verify_sound 22 ⟨0,0,38,8⟩ words0.val words0.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words1 : { ws : List ℕ // verify 22 ⟨0,0,37,13⟩ ws = true } :=
  ⟨[14930955,4542697,17022574,17438387,21251264,2462197,1356910,15778193,4400531,
   11085442,18056366,14132742,6695026,16858373,407810,11750947,6620547,12036275,
   12848357,7777970,1253745,494899,13642000,4308999,20589858,10917070,3816000,
   13779540,1745517,11052720,2691077,19283115,1120932,4277900,7687211,19386504,
   472753,9489826639481452621,616872021113718610087475890172272], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case1 : Realizes 22 (shape 22 0 0 37 13) :=
  verify_sound 22 ⟨0,0,37,13⟩ words1.val words1.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words2 : { ws : List ℕ // verify 22 ⟨0,1,37,9⟩ ws = true } :=
  ⟨[51561,18449524,3440813,13674626,1293713,20355657,8475027,269744,5541905,
   8560272,6439013,9778850,110122,18044018,18327811,4242638,10664163,11683246,
   19408260,15073521,19375776,22495475,9996615,18940522,13915316,8882561,17182197,
   8999982,14753139,21240110,6362499,22424196,8039844,21184864,14126546,12205669,
   508230,2141395,21037171999920,835506126572088835099967265112489], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case2 : Realizes 22 (shape 22 0 1 37 9) :=
  verify_sound 22 ⟨0,1,37,9⟩ words2.val words2.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words3 : { ws : List ℕ // verify 22 ⟨0,1,36,14⟩ ws = true } :=
  ⟨[239757,17370248,22029491,11050657,6338154,14010932,22233196,17911174,66670,
   11832494,6886628,15250633,2405868,20066609,17836117,19184910,22612175,21562675,
   5605876,14924906,19115652,16954643,8003756,19144202,13713706,502162,10129479,
   21069985,536934,16818196,4241931,8475093,17930415,19927521,3523765,20395691,
   10765716,230982166251103043726,8934379649726800907044924082667], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case3 : Realizes 22 (shape 22 0 1 36 14) :=
  verify_sound 22 ⟨0,1,36,14⟩ words3.val words3.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words4 : { ws : List ℕ // verify 22 ⟨0,2,38,0⟩ ws = true } :=
  ⟨[593218,313395,13977255,22123776,4500659,2302350,9048650,9033163,9932885,
   6831373,7517538,8966564,19105136,18273458,14897232,4236529,10526825,20427884,
   10007053,12637447,13245442,4406613,2730433,16815317,12878191,19271919,5263724,
   21447777,3291723,18889830,6854154,7671827,20035600,12596821,17438152,2609477,
   21269043,6295049,15125863,6669793,304409048452332427747567023180419], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case4 : Realizes 22 (shape 22 0 2 38 0) :=
  verify_sound 22 ⟨0,2,38,0⟩ words4.val words4.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words5 : { ws : List ℕ // verify 22 ⟨0,2,36,10⟩ ws = true } :=
  ⟨[238773,590004,8896834,5756108,10031732,19335816,3615211,9078083,9949585,
   12193075,9459118,2111120,3342689,1708048,672815,7968163,13766183,17020964,
   17214028,2662867,15839495,2464934,14271659,2149637,10127952,6852687,11935313,
   20263376,19080237,9765131,4457706,233772,20625542,19579073,14854790,11993205,
   19251363,2506285,621375047246026,181993332993674882873639940961483], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case5 : Realizes 22 (shape 22 0 2 36 10) :=
  verify_sound 22 ⟨0,2,36,10⟩ words5.val words5.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words6 : { ws : List ℕ // verify 22 ⟨0,2,35,15⟩ ws = true } :=
  ⟨[53392,703721,17409154,104900,22645158,312976,2608690,14231662,1557739,
   22393024,13666705,3278224,21600781,3316051,5844084,1356968,10729068,5710215,
   22428834,15840624,20288520,21269906,10933698,4554822,22585554,3410145,14931113,
   8535691,5294218,21205376,7977608,1616405,18032133,18885288,10041679,16091782,
   20071872,11084234932394447670827,102698593096148908000101795254601], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case6 : Realizes 22 (shape 22 0 2 35 15) :=
  verify_sound 22 ⟨0,2,35,15⟩ words6.val words6.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words7 : { ws : List ℕ // verify 22 ⟨0,3,36,6⟩ ws = true } :=
  ⟨[545318,427123,138766,5770707,6466212,6605075,11120814,20057428,14210663,
   6993217,4459009,2413010,19412263,21170853,16028234,12814805,13179204,19369184,
   15894097,17957515,379310,7713034,3579953,22386696,21367335,15998412,6794531,
   18099657,1515636,22516233,11605264,111141,428657,2768384,3507445,22615329,
   10880624,21402980,399791,83460394,145314603264266478340904700656869], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case7 : Realizes 22 (shape 22 0 3 36 6) :=
  verify_sound 22 ⟨0,3,36,6⟩ words7.val words7.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys0 : List Key := [⟨0,0,38,8⟩,⟨0,0,37,13⟩,⟨0,1,37,9⟩,⟨0,1,36,14⟩,⟨0,2,38,0⟩,⟨0,2,36,10⟩,⟨0,2,35,15⟩,⟨0,3,36,6⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group0 : ∀ v ∈ keys0, Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case0, (List.forall_mem_cons.mpr ⟨case1, (List.forall_mem_cons.mpr ⟨case2, (List.forall_mem_cons.mpr ⟨case3, (List.forall_mem_cons.mpr ⟨case4, (List.forall_mem_cons.mpr ⟨case5, (List.forall_mem_cons.mpr ⟨case6, (List.forall_mem_cons.mpr ⟨case7, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words8 : { ws : List ℕ // verify 22 ⟨0,3,35,11⟩ ws = true } :=
  ⟨[639662,442449,15531,17956940,3675530,5815623,22132359,20351016,632234,
   12241159,1653381,2598259,10002439,8498596,10144812,15880295,3717412,19120497,
   2568806,8588301,9449680,13081127,14320774,5687779,19057993,7388802,14958090,
   2803013,10628498,18985090,6985153,6312229,21182707,21510162,4834320,8802658,
   8736811,14144833,20668779851713830,27116540077803229564529087664389], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case8 : Realizes 22 (shape 22 0 3 35 11) :=
  verify_sound 22 ⟨0,3,35,11⟩ words8.val words8.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words9 : { ws : List ℕ // verify 22 ⟨0,3,34,16⟩ ws = true } :=
  ⟨[230792,3246,630862,3277099,9513614,3850407,6440330,2524651,1426691,
   4696487,15801357,21147015,267666,6362720,5734957,17158252,10731729,4522060,
   11089166,14332355,18923540,22293634,13932196,3361232,9059634,6757684,1717461,
   19242549,19026543,10061347,16424547,16909513,15379051,21531216,5278321,16131408,
   17406440,663688533810617781333422,16007200117055297884363339508933], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case9 : Realizes 22 (shape 22 0 3 34 16) :=
  verify_sound 22 ⟨0,3,34,16⟩ words9.val words9.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words10 : { ws : List ℕ // verify 22 ⟨0,4,35,7⟩ ws = true } :=
  ⟨[78024,280965,79366,699020,1283571,13074608,10098244,20234829,1423011,
   243923,12034500,17025227,5887425,13864532,10695843,1753554,434410,14990929,
   13062339,12861761,20493442,12951657,10556722,6465679,2769511,7917589,10129792,
   2139349,16254087,15769731,18001516,12239890,11538641,21210660,9878122,13741514,
   2609201,14762080,11058856,20523091976,220711426050789962931484862220885], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case10 : Realizes 22 (shape 22 0 4 35 7) :=
  verify_sound 22 ⟨0,4,35,7⟩ words10.val words10.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words11 : { ws : List ℕ // verify 22 ⟨0,4,34,12⟩ ws = true } :=
  ⟨[201074,334856,199720,333999,6859055,13963944,12945012,15971907,15339637,
   19543232,2636021,378163,17083496,7884258,7637635,8537102,3674609,165520,
   15773709,12728904,1656429,13272398,16416840,21530984,18953767,13189314,5322955,
   13093157,12229255,3444972,22460517,19572740,16817772,5721197,20129418,15242891,
   14161515,10888226,587905126507389967,346551466443724293586915222177959], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case11 : Realizes 22 (shape 22 0 4 34 12) :=
  verify_sound 22 ⟨0,4,34,12⟩ words11.val words11.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words12 : { ws : List ℕ // verify 22 ⟨0,4,33,17⟩ ws = true } :=
  ⟨[513424,133332,379024,301523,4396309,18465229,10571820,16103018,3278122,
   7869859,15841638,2728037,12961349,19172400,672876,18174439,14339088,12787945,
   20431876,2326864,5491370,17972514,9063661,120264,19338600,19546304,15773324,
   4502606,11608544,1222003,22253969,18913954,15009184,7676302,9916528,14234214,
   5801632,6613719623532593335947573,659235925899277365588059772850549], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case12 : Realizes 22 (shape 22 0 4 33 17) :=
  verify_sound 22 ⟨0,4,33,17⟩ words12.val words12.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words13 : { ws : List ℕ // verify 22 ⟨0,5,34,8⟩ ws = true } :=
  ⟨[83621,394406,337422,211300,672784,19414371,19080587,8819237,17940882,
   3774538,4242602,8400403,5835117,18289963,11747604,2240967,8536149,22367648,
   19140228,7849280,6857807,13222964,502022,3586729,22557761,19970306,11573671,
   16003299,20383753,22250788,21399047,18915562,22461746,10930676,13096293,4662515,
   134835,661836,3329678,430811269123,223504008510834435904135753877952], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case13 : Realizes 22 (shape 22 0 5 34 8) :=
  verify_sound 22 ⟨0,5,34,8⟩ words13.val words13.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words14 : { ws : List ℕ // verify 22 ⟨0,5,33,13⟩ ws = true } :=
  ⟨[589999,36463,444706,234709,542978,2279626,20260229,15975509,22062283,
   14795437,12096628,12173697,536044,18924748,4404562,16003424,17937427,13671761,
   6329768,1586542,3654662,20000036,7448752,8923157,15927764,7657068,9444709,
   1314836,13051522,2690191,7485651,22630958,22585802,20398733,22167843,21595274,
   12725514,3559656,4684047265117420849,407004278141825529277667869334031], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case14 : Realizes 22 (shape 22 0 5 33 13) :=
  verify_sound 22 ⟨0,5,33,13⟩ words14.val words14.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words15 : { ws : List ℕ // verify 22 ⟨0,6,33,9⟩ ws = true } :=
  ⟨[173394,54825,539051,622754,413318,674082,72361,15307175,4573703,
   12589232,5746837,11710805,13940943,2674734,9847939,2244808,15381060,15768739,
   99911,611588,17057909,14302880,8423663,7747601,3353873,7655435,10956068,
   3492912,11577903,10567974,3784212,3559598,12200369,20457735,18003219,4696308,
   8784352,14259238,20624966,1548708231761,821648058592334728362005934250542], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case15 : Realizes 22 (shape 22 0 6 33 9) :=
  verify_sound 22 ⟨0,6,33,9⟩ words15.val words15.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys1 : List Key := [⟨0,3,35,11⟩,⟨0,3,34,16⟩,⟨0,4,35,7⟩,⟨0,4,34,12⟩,⟨0,4,33,17⟩,⟨0,5,34,8⟩,⟨0,5,33,13⟩,⟨0,6,33,9⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group1 : ∀ v ∈ keys1, Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case8, (List.forall_mem_cons.mpr ⟨case9, (List.forall_mem_cons.mpr ⟨case10, (List.forall_mem_cons.mpr ⟨case11, (List.forall_mem_cons.mpr ⟨case12, (List.forall_mem_cons.mpr ⟨case13, (List.forall_mem_cons.mpr ⟨case14, (List.forall_mem_cons.mpr ⟨case15, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words16 : { ws : List ℕ // verify 22 ⟨0,6,32,14⟩ ws = true } :=
  ⟨[113973,309600,493778,106545,283853,625025,13288675,15996324,10040659,
   6404325,2804177,17027503,3682867,2271456,7376207,4665963,21119308,17222889,
   22362771,16351915,6854031,13937219,6688811,21051567,1394320,10702272,4456881,
   9634370,661060,14734470,20203748,8915082,1356052,10006147,16975019,9810516,
   539301,7613858,644486692919538254920,431249349678897787258467746188642], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case16 : Realizes 22 (shape 22 0 6 32 14) :=
  verify_sound 22 ⟨0,6,32,14⟩ words16.val words16.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words17 : { ws : List ℕ // verify 22 ⟨0,7,34,0⟩ ws = true } :=
  ⟨[462883,664647,149876,674250,284167,184942,692781,1114282,15799411,
   5750993,12766753,21539888,13962926,13253779,6456756,6692178,3670319,22656015,
   10572806,7918958,22226482,17382761,11816132,2695179,18927877,14690576,19174624,
   4502728,13278696,18165838,8441357,2755942,22367521,12721760,9542702,14129266,
   4197922,13050415,2631821,12948899,12071207,424710558595767072841617598060201], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case17 : Realizes 22 (shape 22 0 7 34 0) :=
  verify_sound 22 ⟨0,7,34,0⟩ words17.val words17.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words18 : { ws : List ℕ // verify 22 ⟨0,7,32,10⟩ ws = true } :=
  ⟨[267492,337475,265871,315397,116085,509379,504874,6604110,4605089,
   6660499,11974945,6994445,591394,3355300,22551624,18465412,10766901,11649287,
   4795913,19373606,2531980,2708916,2576432,14725445,15315972,2133621,12833970,
   10728595,10703440,21312683,20419979,19930213,492752,1736999,9945250,13078889,
   565708,6573135,2234379,648974500793354,747344602485800364678336836011623], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case18 : Realizes 22 (shape 22 0 7 32 10) :=
  verify_sound 22 ⟨0,7,32,10⟩ words18.val words18.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words19 : { ws : List ℕ // verify 22 ⟨0,7,31,15⟩ ws = true } :=
  ⟨[65959,67059,598229,86477,412803,105760,198281,13942276,9050603,
   4276678,11111845,10493380,6405139,674150,19285284,693872,10045059,19317006,
   595048,1585605,16065708,14789705,18330890,12106055,4883860,20403721,5317095,
   21605898,18262595,6472944,14332257,1286825,16400962,17837224,6882626,3845249,
   22360207,12832290,16587375042240717396395,472105342547054254121413677982089], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case19 : Realizes 22 (shape 22 0 7 31 15) :=
  verify_sound 22 ⟨0,7,31,15⟩ words19.val words19.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words20 : { ws : List ℕ // verify 22 ⟨0,8,32,6⟩ ws = true } :=
  ⟨[198053,229460,361044,300355,659017,578835,310862,83541,6829704,
   4856241,5812272,6668896,2559535,1645748,5352673,20982067,15115507,2544787,
   15243873,5849359,9848902,3781280,7685390,2635788,4528611,13899435,263721,
   7874632,9585121,4706696,20263445,3388545,12694533,16897504,11577797,12172514,
   6988868,22490378,4665554,7482860,357084749,227443418520723562026320480424994], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case20 : Realizes 22 (shape 22 0 8 32 6) :=
  verify_sound 22 ⟨0,8,32,6⟩ words20.val words20.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words21 : { ws : List ℕ // verify 22 ⟨0,8,31,11⟩ ws = true } :=
  ⟨[247908,602662,250952,655440,432448,624676,217193,361033,3191471,
   10529896,1649165,2576655,6799363,20389355,8953171,13074724,6769313,5713129,
   14995619,3705479,1512105,4640306,7771404,4265457,13746859,8441045,19057672,
   12919878,12139557,2478700,5472938,180529,16985633,20231733,21303308,11931248,
   16070228,7416272,4471215,19339804483461556,18433069123450334973511955951782], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case21 : Realizes 22 (shape 22 0 8 31 11) :=
  verify_sound 22 ⟨0,8,31,11⟩ words21.val words21.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words22 : { ws : List ℕ // verify 22 ⟨0,8,30,16⟩ ws = true } :=
  ⟨[208041,395568,491819,11367,373224,446083,171154,116179,18260501,
   19285251,8596065,3681408,5673482,21431813,22461505,21112428,12696910,4898033,
   12162306,21300722,14092800,20617700,17832097,13667490,18165971,9949610,12130773,
   10727445,10598536,606440,6361473,18199858,5245518,22422153,2443943,14699753,
   7815380,6424209,98308582599976368178548,790423058110447071271818025566864], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case22 : Realizes 22 (shape 22 0 8 30 16) :=
  verify_sound 22 ⟨0,8,30,16⟩ words22.val words22.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words23 : { ws : List ℕ // verify 22 ⟨1,0,39,0⟩ ws = true } :=
  ⟨[19911,5525006,22620389,8824192,22401537,12949665,21209536,6571586,13159846,
   1609350,15059364,4603146,16943523,20324879,22157607,9908815,21111914,3182670,
   11970947,3357924,13287429,691782,14190868,1294479,19048033,17845351,5917194,
   2108458,18884270,4457777,21044239,2497897,8768658,9786996,17153574,21539265,
   13806672,3659168,6982250,15242733,100540706938623444977976463662497], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case23 : Realizes 22 (shape 22 1 0 39 0) :=
  verify_sound 22 ⟨1,0,39,0⟩ words23.val words23.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys2 : List Key := [⟨0,6,32,14⟩,⟨0,7,34,0⟩,⟨0,7,32,10⟩,⟨0,7,31,15⟩,⟨0,8,32,6⟩,⟨0,8,31,11⟩,⟨0,8,30,16⟩,⟨1,0,39,0⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group2 : ∀ v ∈ keys2, Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case16, (List.forall_mem_cons.mpr ⟨case17, (List.forall_mem_cons.mpr ⟨case18, (List.forall_mem_cons.mpr ⟨case19, (List.forall_mem_cons.mpr ⟨case20, (List.forall_mem_cons.mpr ⟨case21, (List.forall_mem_cons.mpr ⟨case22, (List.forall_mem_cons.mpr ⟨case23, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words24 : { ws : List ℕ // verify 22 ⟨1,0,37,10⟩ ws = true } :=
  ⟨[8644,5570836,14127688,6803506,2369926,21077356,18186889,2758828,539203,
   9520321,3512752,18494499,6914340,12731040,20594920,4563059,7753041,11963792,
   3841028,19571946,21436522,8007329,18228590,8574288,2608481,18463154,599557,
   4900001,3648686,22529070,20105293,15963434,15013890,14328288,14912105,19968583,
   17281281,13772869,229333316178005,791107540725021106828193385429397], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case24 : Realizes 22 (shape 22 1 0 37 10) :=
  verify_sound 22 ⟨1,0,37,10⟩ words24.val words24.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words25 : { ws : List ℕ // verify 22 ⟨1,0,36,15⟩ ws = true } :=
  ⟨[15751,6891040,22038669,9095699,3613839,13277642,8959599,6821537,6398131,
   21214280,8767053,21452288,22335537,2236800,11686095,2698406,5250735,12728739,
   21472266,20386916,16330957,15242320,1349191,20009065,11019345,7455123,14694034,
   3709226,18458887,4238944,3737003,1550576,11610158,2138572,7420939,5592199,
   9814668,10050382158750079374694,249112594309377107555124453057098], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case25 : Realizes 22 (shape 22 1 0 36 15) :=
  verify_sound 22 ⟨1,0,36,15⟩ words25.val words25.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words26 : { ws : List ℕ // verify 22 ⟨1,1,37,6⟩ ws = true } :=
  ⟨[15523,233667,14825139,16041281,19005973,9087475,15026530,19081456,22511841,
   8573475,19310985,8473030,21606537,10603522,6732465,1483077,4888968,21515620,
   12013776,3278185,7766418,20172810,18076680,205893,6462543,18240800,14208203,
   2526724,14800224,18993583,12964176,5554226,16286800,18285842,5678315,20099714,
   13050915,7804424,4818575,572931339,350584749056074605854946670261774], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case26 : Realizes 22 (shape 22 1 1 37 6) :=
  verify_sound 22 ⟨1,1,37,6⟩ words26.val words26.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words27 : { ws : List ℕ // verify 22 ⟨1,1,36,11⟩ ws = true } :=
  ⟨[18677,166305,21281826,15303920,3519976,7752977,9536106,3293361,2595157,
   16429168,22125161,3329679,9838663,12600454,21083748,14199184,2464384,4789633,
   5556591,11706417,5708941,7612555,16061447,14749707,496070,21348942,2396838,
   6818354,9635149,3193523,15091368,21299661,20165904,21544524,1361515,11077296,
   13836946,16798900,12666698565011532,410027024438492295677737343270498], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case27 : Realizes 22 (shape 22 1 1 36 11) :=
  verify_sound 22 ⟨1,1,36,11⟩ words27.val words27.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words28 : { ws : List ℕ // verify 22 ⟨1,1,35,16⟩ ws = true } :=
  ⟨[340,275108,10895537,9836965,19090698,8488103,9865670,10699341,7443904,
   18416141,1528912,21463457,10956291,14986659,12681387,697378,15259245,20075041,
   1396260,18059552,20451719,20337218,17928514,2340998,17046063,12125667,6659397,
   20418996,5506447,11615540,19377164,22127951,7885266,22300976,21222760,20389957,
   218692,652246943573440847914060,86657411840184422526506237496532], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case28 : Realizes 22 (shape 22 1 1 35 16) :=
  verify_sound 22 ⟨1,1,35,16⟩ words28.val words28.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words29 : { ws : List ℕ // verify 22 ⟨1,2,36,7⟩ ws = true } :=
  ⟨[8309,78441,567925,12728896,4858470,14716551,21573899,1750515,699825,
   1718789,18188488,5591445,6476192,6671444,17968419,4787215,13938898,1625510,
   8560228,9618817,10619477,4898448,9936292,12959786,664898,6793635,14696657,
   10748208,15837425,11766322,9909333,2134117,6987022,342405,17186375,17052851,
   7388515,8440335,16895426,12286764256,413632464073494532476254348085522], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case29 : Realizes 22 (shape 22 1 2 36 7) :=
  verify_sound 22 ⟨1,2,36,7⟩ words29.val words29.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words30 : { ws : List ℕ // verify 22 ⟨1,2,35,12⟩ ws = true } :=
  ⟨[20555,262465,74192,12601387,13642886,1710447,1525350,15024546,21399212,
   5557634,22294119,2438513,22547458,1348197,6641122,19144236,18419076,11843182,
   14829923,16354962,707911,3645637,5776974,18330113,13866531,21251273,14096911,
   22615309,9917632,10008138,14684263,1691778,4693365,9013840,3447944,16036084,
   176468,21145744,439634951937212641,367918491339215506612720077591093], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case30 : Realizes 22 (shape 22 1 2 35 12) :=
  verify_sound 22 ⟨1,2,35,12⟩ words30.val words30.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words31 : { ws : List ℕ // verify 22 ⟨1,2,34,17⟩ ws = true } :=
  ⟨[16972,692549,363566,11674055,16291267,6857197,17963010,15741190,134453,
   4432916,13866570,18954772,10015818,16884297,12125794,10716372,2396647,10076660,
   21541203,4724332,5451177,1707563,6409706,17212074,14262321,11797013,5639853,
   1390733,12782069,9655343,5753376,9472171,3396050,20494752,12820564,22649874,
   13048331,9069748871130694392548786,128092465902118943410388508853568], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case31 : Realizes 22 (shape 22 1 2 34 17) :=
  verify_sound 22 ⟨1,2,34,17⟩ words31.val words31.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys3 : List Key := [⟨1,0,37,10⟩,⟨1,0,36,15⟩,⟨1,1,37,6⟩,⟨1,1,36,11⟩,⟨1,1,35,16⟩,⟨1,2,36,7⟩,⟨1,2,35,12⟩,⟨1,2,34,17⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group3 : ∀ v ∈ keys3, Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case24, (List.forall_mem_cons.mpr ⟨case25, (List.forall_mem_cons.mpr ⟨case26, (List.forall_mem_cons.mpr ⟨case27, (List.forall_mem_cons.mpr ⟨case28, (List.forall_mem_cons.mpr ⟨case29, (List.forall_mem_cons.mpr ⟨case30, (List.forall_mem_cons.mpr ⟨case31, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words32 : { ws : List ℕ // verify 22 ⟨1,3,35,8⟩ ws = true } :=
  ⟨[21731,575790,603182,137890,17142026,545317,7801104,8983053,21299489,
   12240482,441617,2101349,4505806,7491781,11799881,22302959,1421798,21365933,
   10558721,13742404,16813644,21600335,20465839,5873077,18202178,19071434,11178543,
   408242,267779,19104852,20384972,9930285,20197505,14853808,7655883,10001427,
   10914193,9556326,6638957,656559936917,186877269835217431755062363064847], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case32 : Realizes 22 (shape 22 1 3 35 8) :=
  verify_sound 22 ⟨1,3,35,8⟩ words32.val words32.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words33 : { ws : List ℕ // verify 22 ⟨1,3,34,13⟩ ws = true } :=
  ⟨[341,282284,103818,611476,20435271,20254976,12063177,18453066,13210881,
   22520263,22484560,21441762,20301926,1159472,6665522,6753524,13649188,9946208,
   17177250,7519297,3292564,8502804,18226469,17118291,1614255,16978277,18911246,
   6724874,70863,3507817,9766082,7473424,363060,248358,5683584,9094578,
   21137069,16071211,23757659739590314379,339301185400352737859911020499238], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case33 : Realizes 22 (shape 22 1 3 34 13) :=
  verify_sound 22 ⟨1,3,34,13⟩ words33.val words33.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words34 : { ws : List ℕ // verify 22 ⟨1,4,34,9⟩ ws = true } :=
  ⟨[12629,623137,71727,229544,377924,22320163,14011015,6922752,19080748,
   8959110,20436340,20390485,3319952,22228368,8723842,9846131,22102337,22492679,
   2560581,7386217,15348323,20462698,5915078,14988929,342197,19215433,5867857,
   6783274,15906404,3807648,4771904,9048171,15286476,16818187,7703121,18522499,
   11571429,21270799,16173159,9942868408879,341835329815604682710605482280131], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case34 : Realizes 22 (shape 22 1 4 34 9) :=
  verify_sound 22 ⟨1,4,34,9⟩ words34.val words34.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words35 : { ws : List ℕ // verify 22 ⟨1,4,33,14⟩ ws = true } :=
  ⟨[21574,115946,576130,201379,629803,4665355,22190689,8897987,15381712,
   3297321,5656999,4270337,20623560,12113392,562594,13669856,11638226,7864523,
   8751712,7424046,1581442,10144234,9813638,19108361,12964868,13177313,18452749,
   16044371,3812783,5263891,12821584,14263690,16875858,10630598,5317065,22258218,
   19058915,18121172,671554858028459540648,217325914425320605384229108602378], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case35 : Realizes 22 (shape 22 1 4 33 14) :=
  verify_sound 22 ⟨1,4,33,14⟩ words35.val words35.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words36 : { ws : List ℕ // verify 22 ⟨1,5,35,0⟩ ws = true } :=
  ⟨[5326,443470,152685,262244,658640,341230,3377825,1655123,16339300,
   7522387,17041589,4266382,2145900,1609036,3559759,16255392,5282129,6848660,
   16102985,361734,12229191,4509042,8820883,21279232,20611536,19578414,14257423,
   3520786,12100226,9612679,19933230,8010017,14292080,9653421,10731556,22265489,
   13280804,2594313,18224135,22357352,8734732,510293276971755091666547969109199], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case36 : Realizes 22 (shape 22 1 5 35 0) :=
  verify_sound 22 ⟨1,5,35,0⟩ words36.val words36.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words37 : { ws : List ℕ // verify 22 ⟨1,5,33,10⟩ ws = true } :=
  ⟨[6731,209928,434820,345124,395826,166528,9031920,15914058,3587425,
   12764628,8803562,10599648,4662768,18496585,1489063,16292001,10059892,20625029,
   307686,11684910,6836268,6930485,2535086,10040646,17474914,7945475,19216400,
   8620050,6407438,10882512,18959681,12951620,12070929,3849362,16949379,22160562,
   14914099,20366572,11711779,387761062323443,608638250982658057306828396893299], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case37 : Realizes 22 (shape 22 1 5 33 10) :=
  verify_sound 22 ⟨1,5,33,10⟩ words37.val words37.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words38 : { ws : List ℕ // verify 22 ⟨1,5,32,15⟩ ws = true } :=
  ⟨[586,72329,597666,633045,601518,300399,20105255,11614380,12174436,
   9449619,691397,7489836,8505986,5912880,21250733,9864263,22157738,20989415,
   15216963,15767920,18037876,1752675,18432324,18125450,16856227,22585545,12624049,
   1685833,6693344,14896139,21499983,14156943,18254862,12654258,11645384,11577585,
   12209415,13861124,3080864142700650449312,787554368676955465246524530263692], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case38 : Realizes 22 (shape 22 1 5 32 15) :=
  verify_sound 22 ⟨1,5,32,15⟩ words38.val words38.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words39 : { ws : List ℕ // verify 22 ⟨1,6,33,6⟩ ws = true } :=
  ⟨[7202,241802,18470,640004,658914,264481,305840,8602956,697474,
   7605620,9842196,2479571,18425269,407923,10753266,14171443,661667,9444779,
   8816128,16889381,2444785,5584083,18070702,15208724,8946834,8920431,9645187,
   1161359,6892706,21384865,3474887,19335589,20597121,16389130,12768848,16158924,
   9906833,22168684,15106408,6801493,122932742,609034719176825942471016353746197], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case39 : Realizes 22 (shape 22 1 6 33 6) :=
  verify_sound 22 ⟨1,6,33,6⟩ words39.val words39.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys4 : List Key := [⟨1,3,35,8⟩,⟨1,3,34,13⟩,⟨1,4,34,9⟩,⟨1,4,33,14⟩,⟨1,5,35,0⟩,⟨1,5,33,10⟩,⟨1,5,32,15⟩,⟨1,6,33,6⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group4 : ∀ v ∈ keys4, Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case32, (List.forall_mem_cons.mpr ⟨case33, (List.forall_mem_cons.mpr ⟨case34, (List.forall_mem_cons.mpr ⟨case35, (List.forall_mem_cons.mpr ⟨case36, (List.forall_mem_cons.mpr ⟨case37, (List.forall_mem_cons.mpr ⟨case38, (List.forall_mem_cons.mpr ⟨case39, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words40 : { ws : List ℕ // verify 22 ⟨1,6,32,11⟩ ws = true } :=
  ⟨[11304,571599,395947,313610,139426,631269,177632,11751951,10958373,
   475275,2409840,1642921,13875253,7704115,18876660,16401618,15381011,11177004,
   1134605,7688809,3383700,4758537,10098062,19060331,11032035,19206389,5293315,
   1559978,18979074,5553542,14942818,17078944,14228656,15974500,15282475,14798212,
   21345473,345475,4863046,7110049134595200,350432781039726120937212200264813], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case40 : Realizes 22 (shape 22 1 6 32 11) :=
  verify_sound 22 ⟨1,6,32,11⟩ words40.val words40.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words41 : { ws : List ℕ // verify 22 ⟨1,6,31,16⟩ ws = true } :=
  ⟨[13414,5191,526671,528395,471234,306849,170606,13677156,14944836,
   15224498,8638922,8425088,22226159,14192752,6955439,16092844,1219690,7736785,
   6817387,5586957,2413747,11093056,22035502,21472396,22299844,20238663,9620112,
   10014349,6326638,18482752,5775857,12758434,3318351,11938481,12191880,14257450,
   7883108,19118092,463994957429702158493896,742146575647503287027644016888838], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case41 : Realizes 22 (shape 22 1 6 31 16) :=
  verify_sound 22 ⟨1,6,31,16⟩ words41.val words41.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words42 : { ws : List ℕ // verify 22 ⟨1,7,32,7⟩ ws = true } :=
  ⟨[4787,212596,113744,507912,315782,630273,362931,99398,9681461,
   7438961,20190730,13682884,14864388,12667299,12134471,4501168,12071469,21441736,
   19006819,22073667,5538477,8042799,16101701,17239188,10625600,19182821,18039395,
   20394274,13915728,8866439,19452335,16386188,6302901,3460485,2664672,13273345,
   17831105,7741796,1230090,1550542,11220827689,329128067507895908947333027693872], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case42 : Realizes 22 (shape 22 1 7 32 7) :=
  verify_sound 22 ⟨1,7,32,7⟩ words42.val words42.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words43 : { ws : List ℕ // verify 22 ⟨1,7,31,12⟩ ws = true } :=
  ⟨[13653,575501,428370,530439,37108,115924,81097,146016,20482732,
   20469101,4261203,19375336,11752593,3287347,5840336,2278704,367939,8572108,
   9812050,266672,21112269,1314021,15281196,14700870,12697954,17289576,15354049,
   13108914,13682345,7411809,5550095,10112355,11030798,18075304,11058848,21045740,
   11710703,4699302,13904035,164437980828828204,654558724930623076565564493707378], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case43 : Realizes 22 (shape 22 1 7 31 12) :=
  verify_sound 22 ⟨1,7,31,12⟩ words43.val words43.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words44 : { ws : List ℕ // verify 22 ⟨1,7,30,17⟩ ws = true } :=
  ⟨[12738,40405,698891,532839,235059,444875,669171,174290,8631476,
   9457710,5722667,7656852,14684467,11678002,247885,15892580,6825073,605233,
   2242895,22091027,13077841,3558408,20062800,13915302,11831628,18098210,16894511,
   364198,6555660,6915444,11113508,9478605,1458595,18059790,18256469,22517863,
   19211764,6341250,16528369699948517342204019,454377438635328029211130409229395], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case44 : Realizes 22 (shape 22 1 7 30 17) :=
  verify_sound 22 ⟨1,7,30,17⟩ words44.val words44.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words45 : { ws : List ℕ // verify 22 ⟨1,8,31,8⟩ ws = true } :=
  ⟨[16619,265525,533549,40108,229932,181902,431305,627792,470211,
   17190120,19075459,12034656,16421396,8442444,4232685,2658674,6557812,14094407,
   19971082,8563153,10540102,9669666,11032007,20296166,18075786,10761865,18189997,
   10600652,21154274,18520498,12227586,1245582,3164465,15980106,13749930,2564109,
   2740584,16028273,15209760,19353072,619927982084,408684878390300397493379930507540], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case45 : Realizes 22 (shape 22 1 8 31 8) :=
  verify_sound 22 ⟨1,8,31,8⟩ words45.val words45.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words46 : { ws : List ℕ // verify 22 ⟨1,8,30,13⟩ ws = true } :=
  ⟨[14696,509000,380418,427184,184770,79445,306702,494980,348742,
   210256,6702356,21470796,20611651,15075556,14123475,20581415,17185958,19339755,
   22073638,20094376,17446575,17017864,21046688,21210801,2295375,15238407,20070993,
   17072675,19930444,1430698,13751685,3451019,3617928,336067,19181829,20425257,
   4199793,4490709,1182035,7065216792416814475,697962988324979652658338319192429], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case46 : Realizes 22 (shape 22 1 8 30 13) :=
  verify_sound 22 ⟨1,8,30,13⟩ words46.val words46.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words47 : { ws : List ℕ // verify 22 ⟨2,0,37,7⟩ ws = true } :=
  ⟨[16018,1483,15926567,19050154,15244460,7413778,2701556,16044236,3724339,
   10700161,2631937,9507285,15765156,16823531,3158536,12693026,4537708,16995571,
   15833264,16435565,8959079,239716,7477840,10500301,5324046,3452517,17968148,
   9899588,8835397,21517572,15313200,22655277,22086117,12864042,21338190,16787053,
   2719917,13782560,5911105,1753848113,867351721287933662248749691674816], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case47 : Realizes 22 (shape 22 2 0 37 7) :=
  verify_sound 22 ⟨2,0,37,7⟩ words47.val words47.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys5 : List Key := [⟨1,6,32,11⟩,⟨1,6,31,16⟩,⟨1,7,32,7⟩,⟨1,7,31,12⟩,⟨1,7,30,17⟩,⟨1,8,31,8⟩,⟨1,8,30,13⟩,⟨2,0,37,7⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group5 : ∀ v ∈ keys5, Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case40, (List.forall_mem_cons.mpr ⟨case41, (List.forall_mem_cons.mpr ⟨case42, (List.forall_mem_cons.mpr ⟨case43, (List.forall_mem_cons.mpr ⟨case44, (List.forall_mem_cons.mpr ⟨case45, (List.forall_mem_cons.mpr ⟨case46, (List.forall_mem_cons.mpr ⟨case47, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words48 : { ws : List ℕ // verify 22 ⟨2,0,36,12⟩ ws = true } :=
  ⟨[11524,12367,22446695,14177459,10994736,6729153,21008396,20494532,18426917,
   5645645,109858,170055,1545523,4433552,2477332,376070,22103427,8869153,
   11174194,11752007,18168436,17042862,4793009,3287123,10506469,3688655,535944,
   2376801,15970517,9870787,9969190,5702210,18136205,14143938,20332746,10718796,
   18919573,4855374,724314728389132459,747450912016322293268128036406287], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case48 : Realizes 22 (shape 22 2 0 36 12) :=
  verify_sound 22 ⟨2,0,36,12⟩ words48.val words48.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words49 : { ws : List ℕ // verify 22 ⟨2,0,35,17⟩ ws = true } :=
  ⟨[2451,21506,12134448,20224013,17174600,3187239,14833217,19441140,17905999,
   9049124,10698978,2141733,16129028,17275557,6738152,7807649,3750534,4831753,
   11996672,8040805,21347596,20122033,17975502,11158117,6869036,19139977,9819690,
   674922,22447727,17929792,13979310,5450825,12914784,10141837,19113007,8762602,
   5258349,18634657110527629431778439,324900001244894501565228905508083], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case49 : Realizes 22 (shape 22 2 0 35 17) :=
  verify_sound 22 ⟨2,0,35,17⟩ words49.val words49.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words50 : { ws : List ℕ // verify 22 ⟨2,1,36,8⟩ ws = true } :=
  ⟨[14594,17730,152877,11676065,9939207,3295616,12689604,7522513,284167,
   15938219,8833580,20628911,7425198,20589127,16830886,17110316,9516192,5623041,
   16894994,2278694,15053301,1743982,16844179,1391140,2707467,15209581,3745382,
   21348613,6313044,17933651,4436288,13647403,15304164,3844331,17842484,15343974,
   2245263,15093897,19151969,735749281266,489331172829930215129575339661989], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case50 : Realizes 22 (shape 22 2 1 36 8) :=
  verify_sound 22 ⟨2,1,36,8⟩ words50.val words50.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words51 : { ws : List ℕ // verify 22 ⟨2,1,35,13⟩ ws = true } :=
  ⟨[14737,292,330281,9871563,3393197,9915727,10129900,21597389,200757,
   15278480,1130024,20062535,3617810,7379469,529036,11970690,16954931,16897194,
   12725767,5742834,4313170,5442215,512520,7819808,18189362,12133440,20141416,
   13286635,14844554,2496807,16363142,11577550,20002853,21018217,5324849,12631141,
   22623374,9062723,6107429084226693800,568318591993504616186150703838280], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case51 : Realizes 22 (shape 22 2 1 35 13) :=
  verify_sound 22 ⟨2,1,35,13⟩ words51.val words51.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words52 : { ws : List ℕ // verify 22 ⟨2,2,35,9⟩ ws = true } :=
  ⟨[8436,17066,382152,165936,13731076,18072210,5887089,12160145,14699556,
   16295943,19156261,11982211,13109831,398792,12658100,6831502,19285633,4280486,
   12630340,15905794,309681,9095377,15373330,2533671,22158497,19185803,12800459,
   18287273,21339823,3344741,4211122,6718698,16044370,3624576,20263183,3641968,
   8732016,20155661,1349647,19351020539202,213068525144309919965687942136874], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case52 : Realizes 22 (shape 22 2 2 35 9) :=
  verify_sound 22 ⟨2,2,35,9⟩ words52.val words52.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words53 : { ws : List ℕ // verify 22 ⟨2,2,34,14⟩ ws = true } :=
  ⟨[19568,21665,688332,305762,20122985,6818196,18092419,19218726,15814898,
   1625766,505104,13739600,14261771,5755314,13092206,7702540,16919724,3812613,
   22549585,14100132,4537601,22400654,21122529,8403079,8848725,18024685,4215377,
   5906759,4401570,3743950,19940590,3646474,5261386,9848148,13194344,22447343,
   18122341,2574689,236361717220321234063,780978265558498583083317113436492], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case53 : Realizes 22 (shape 22 2 2 34 14) :=
  verify_sound 22 ⟨2,2,34,14⟩ words53.val words53.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words54 : { ws : List ℕ // verify 22 ⟨2,3,36,0⟩ ws = true } :=
  ⟨[19618,2732,409641,701929,476352,13799015,12800011,4704771,6634576,
   10915123,9049642,9768427,7472396,1512083,13096146,6398099,10662352,13941329,
   21019815,22643271,428324,19022184,4575313,3386016,342288,19241993,2141864,
   15967398,13222129,279660,10104870,3757217,3624500,5789216,19049666,17277364,
   20363496,14890338,11077028,22063172,16297428,2814506865772032294550305353327], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case54 : Realizes 22 (shape 22 2 3 36 0) :=
  verify_sound 22 ⟨2,3,36,0⟩ words54.val words54.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words55 : { ws : List ℕ // verify 22 ⟨2,3,34,10⟩ ws = true } :=
  ⟨[4135,13319,610671,265604,114347,15237604,14194699,20387115,14914979,
   10039456,4766946,16259219,13080115,9949795,15764134,1673521,19054688,14301266,
   6885043,477450,9011280,10894002,6368387,15011457,6732297,6477355,12892433,
   8032554,13272226,17931540,1381638,11584103,11045357,1491186,2757992,21273984,
   8836385,6635924,10635796,461803888334163,381655028981357345623923451006131], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case55 : Realizes 22 (shape 22 2 3 34 10) :=
  verify_sound 22 ⟨2,3,34,10⟩ words55.val words55.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys6 : List Key := [⟨2,0,36,12⟩,⟨2,0,35,17⟩,⟨2,1,36,8⟩,⟨2,1,35,13⟩,⟨2,2,35,9⟩,⟨2,2,34,14⟩,⟨2,3,36,0⟩,⟨2,3,34,10⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group6 : ∀ v ∈ keys6, Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case48, (List.forall_mem_cons.mpr ⟨case49, (List.forall_mem_cons.mpr ⟨case50, (List.forall_mem_cons.mpr ⟨case51, (List.forall_mem_cons.mpr ⟨case52, (List.forall_mem_cons.mpr ⟨case53, (List.forall_mem_cons.mpr ⟨case54, (List.forall_mem_cons.mpr ⟨case55, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words56 : { ws : List ℕ // verify 22 ⟨2,3,33,15⟩ ws = true } :=
  ⟨[15652,18469,172683,534984,185578,12715541,21081584,7801457,19021833,
   16356754,213452,22138145,6857957,14326034,17188498,17869960,20391014,4882986,
   16128579,10786944,2641322,3290762,11608496,8488143,499080,2413900,13938242,
   19339687,4765799,2610752,3157612,10093989,13258411,18528269,2346241,7612897,
   2261236,18201221,5478011050403084897826,138734200112292808532752643737061], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case56 : Realizes 22 (shape 22 2 3 33 15) :=
  verify_sound 22 ⟨2,3,33,15⟩ words56.val words56.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words57 : { ws : List ℕ // verify 22 ⟨2,4,34,6⟩ ws = true } :=
  ⟨[10291,18991,336237,278915,513312,688274,2693169,2365557,9884018,
   369714,21505473,10572364,13830674,3194286,7737768,8983951,9851334,20141568,
   21306852,16073840,22064211,7450082,3312051,12227598,15277203,8530117,9948327,
   4269681,3286671,18076814,21150086,4574448,17114285,7389387,1229837,11182723,
   18022644,13222338,5615626,8959072,421181697,655977155204835967166606708155947], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case57 : Realizes 22 (shape 22 2 4 34 6) :=
  verify_sound 22 ⟨2,4,34,6⟩ words57.val words57.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words58 : { ws : List ℕ // verify 22 ⟨2,4,33,11⟩ ws = true } :=
  ⟨[13838,15571,404996,408646,70857,606695,21156942,9669187,20626699,
   11121282,18034164,6903240,3158259,6824513,4412457,1524848,21341202,19242031,
   15040836,11148457,502227,11712177,10099121,21102867,15895693,3356685,22286576,
   22365668,5285996,7452981,8815732,4834706,9874476,17123635,12665877,8729093,
   2530320,21407904,8949794,9061331484903779,148755904490688324166640970907951], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case58 : Realizes 22 (shape 22 2 4 33 11) :=
  verify_sound 22 ⟨2,4,33,11⟩ words58.val words58.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words59 : { ws : List ℕ // verify 22 ⟨2,4,32,16⟩ ws = true } :=
  ⟨[9325,1196,463373,495146,604847,436295,9653707,10504564,14123154,
   20486667,21578977,6474990,3414066,14332243,10685799,207923,13042961,22612106,
   7520740,8523282,10133122,7439439,2494112,578723,17896884,9916807,20233864,
   17415348,5618898,11543729,7875016,17039810,17978881,11671970,11799148,4588169,
   13673800,13076136,250407829786825140376181,46451357691483451548231336468042], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case59 : Realizes 22 (shape 22 2 4 32 16) :=
  verify_sound 22 ⟨2,4,32,16⟩ words59.val words59.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words60 : { ws : List ℕ // verify 22 ⟨2,5,33,7⟩ ws = true } :=
  ⟨[21760,9319,208484,427157,142722,495621,312460,8503597,441972,
   22421097,13812113,7913035,16818805,16796296,12782112,7392576,21189860,8792178,
   17241668,1560748,7505586,20392224,13187203,1528102,7834786,2760210,1358196,
   2642478,6792781,20033030,11806769,17281485,6852234,7785640,99682,22394193,
   5819465,467435,2795661,5447754,6916062546,217130061848539766318728692964821], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case60 : Realizes 22 (shape 22 2 5 33 7) :=
  verify_sound 22 ⟨2,5,33,7⟩ words60.val words60.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words61 : { ws : List ℕ // verify 22 ⟨2,5,32,12⟩ ws = true } :=
  ⟨[7445,2060,362977,105510,5169,83305,631177,16074187,15282728,
   5723248,2639885,15995437,11944404,19240169,4794433,21043747,7739716,13863595,
   14299603,11671976,3277057,12762133,8729650,9950757,21280837,6753780,15124704,
   532106,7680051,18321863,16368294,3751435,20063243,5572102,6294931,2249906,
   9490573,11129104,9786979,331671431225656976,409665931777564607110739481908270], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case61 : Realizes 22 (shape 22 2 5 32 12) :=
  verify_sound 22 ⟨2,5,32,12⟩ words61.val words61.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words62 : { ws : List ℕ // verify 22 ⟨2,5,31,17⟩ ws = true } :=
  ⟨[21062,16965,501971,5394,657644,379330,460263,22139499,13287716,
   20162625,14200014,6604456,18222432,18322626,21144640,16133634,7355501,7385251,
   18462374,8858925,22349159,4898055,635469,4311360,19184833,15210644,21414217,
   4663458,21021163,1480309,20230416,10636401,17958062,3613702,9022097,4623026,
   17170691,9051714,19346401408108833221719524,415961981163441295523515816510755], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case62 : Realizes 22 (shape 22 2 5 31 17) :=
  verify_sound 22 ⟨2,5,31,17⟩ words62.val words62.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words63 : { ws : List ℕ // verify 22 ⟨2,6,32,8⟩ ws = true } :=
  ⟨[20005,11879,498091,295233,78405,148140,165549,279108,9781253,
   8009920,9929810,16984495,12856433,16821319,12635398,9833521,19333741,3658126,
   9507028,5636692,7844196,22037861,9879943,2755750,7676402,5518448,11995700,
   8996276,4686101,10567284,20613550,3489320,22318698,18520650,4826570,14851108,
   22124594,6916107,4627552,17966606,263453279688,528140021324221456380563073534209], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case63 : Realizes 22 (shape 22 2 6 32 8) :=
  verify_sound 22 ⟨2,6,32,8⟩ words63.val words63.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys7 : List Key := [⟨2,3,33,15⟩,⟨2,4,34,6⟩,⟨2,4,33,11⟩,⟨2,4,32,16⟩,⟨2,5,33,7⟩,⟨2,5,32,12⟩,⟨2,5,31,17⟩,⟨2,6,32,8⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group7 : ∀ v ∈ keys7, Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case56, (List.forall_mem_cons.mpr ⟨case57, (List.forall_mem_cons.mpr ⟨case58, (List.forall_mem_cons.mpr ⟨case59, (List.forall_mem_cons.mpr ⟨case60, (List.forall_mem_cons.mpr ⟨case61, (List.forall_mem_cons.mpr ⟨case62, (List.forall_mem_cons.mpr ⟨case63, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words64 : { ws : List ℕ // verify 22 ⟨2,6,31,13⟩ ws = true } :=
  ⟨[12363,3474,9263,16805,316851,376244,145683,444866,11061267,
   17176020,18948144,1248625,8716757,6439150,3853385,11683118,6621682,22618124,
   9687301,21472627,13634186,11772101,8919057,18336877,10632718,12125429,13081700,
   3642890,21177490,10532053,1216011,20331047,14091399,11080775,19976369,3715296,
   21105312,3423905,12782089,23694760570494660937,290706950108125794962637524841778], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case64 : Realizes 22 (shape 22 2 6 31 13) :=
  verify_sound 22 ⟨2,6,31,13⟩ words64.val words64.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words65 : { ws : List ℕ // verify 22 ⟨2,7,31,9⟩ ws = true } :=
  ⟨[6773,16562,44325,17491,110738,497703,8266,566913,563532,
   11634252,2505259,19180017,21574725,2134496,4628651,21306659,19106827,4478240,
   12788277,21052716,1679472,18458900,20035908,5492742,22625931,18170245,604245,
   14177382,9976051,14696929,13085928,14817645,4269475,14959238,15319177,20291629,
   19087586,14193317,5584096,8044140,3486897361962,663542810122586039178501145273538], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case65 : Realizes 22 (shape 22 2 7 31 9) :=
  verify_sound 22 ⟨2,7,31,9⟩ words65.val words65.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words66 : { ws : List ℕ // verify 22 ⟨2,7,30,14⟩ ws = true } :=
  ⟨[21873,4145,113811,630187,200104,298543,494122,410850,576820,
   13809892,5357972,21073934,19124234,7623280,12602536,3482994,17223332,7672012,
   435782,16402689,13844852,2378804,18909324,8487413,12031363,10558117,4489451,
   2564435,17073570,5327302,15371307,15226282,18286088,18266258,8038607,14996524,
   5849105,9634983,15991148,465188803563522052618,668589135523054936547943614914917], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case66 : Realizes 22 (shape 22 2 7 30 14) :=
  verify_sound 22 ⟨2,7,30,14⟩ words66.val words66.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words67 : { ws : List ℕ // verify 22 ⟨2,8,32,0⟩ ws = true } :=
  ⟨[1573,11442,632998,144935,668326,495189,81041,297636,311341,
   396655,5783116,20980302,20415057,22583312,6606945,14851650,14888227,2101290,
   16073300,232586,11783336,22659147,6424815,18489792,8000013,18206120,377293,
   10603656,12813619,21023141,19968532,10923465,16882056,312780,9087558,4598830,
   21045741,10736753,1318191,20403362,13709638,697507,328862526605594828690509994103827], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case67 : Realizes 22 (shape 22 2 8 32 0) :=
  verify_sound 22 ⟨2,8,32,0⟩ words67.val words67.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words68 : { ws : List ℕ // verify 22 ⟨2,8,30,10⟩ ws = true } :=
  ⟨[21071,14960,576865,114355,172080,469170,197970,374831,575552,
   249906,4899181,17972738,22125645,22097961,238258,9846886,18065795,12855973,
   13848849,11048548,367914,21509348,9018763,2563571,20354057,4576450,10112197,
   14845536,399925,12132837,6299754,12204137,16173578,20988035,13285812,6437263,
   8865126,9507954,4229609,8825474,264210688783457,449168460303448625876389289573379], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case68 : Realizes 22 (shape 22 2 8 30 10) :=
  verify_sound 22 ⟨2,8,30,10⟩ words68.val words68.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words69 : { ws : List ℕ // verify 22 ⟨2,8,29,15⟩ ws = true } :=
  ⟨[7253,3665,539875,76460,427369,525514,302629,402759,151591,
   16550,14691603,11746638,13881461,5918066,1543778,1365516,11970723,4670476,
   16307236,4507697,21431633,20976237,15995092,2308488,13900064,21509611,19964224,
   21375554,8568209,12766531,15277685,4307467,17409126,22530304,10007631,6881461,
   2247339,21269000,8623534,15514374027728086272003,579958834050955680599253610568226], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case69 : Realizes 22 (shape 22 2 8 29 15) :=
  verify_sound 22 ⟨2,8,29,15⟩ words69.val words69.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words70 : { ws : List ℕ // verify 22 ⟨3,0,36,9⟩ ws = true } :=
  ⟨[16532,2611,8261,4621685,2687402,6657360,10110317,466193,4478025,
   15082081,9489024,18067073,5449968,7379401,9647570,14142627,2244142,19025295,
   3150194,19402278,20121827,2772271,17276512,6569004,5821778,10989057,7938388,
   17051091,7786752,12662435,22489094,9799715,12894629,22557011,4313489,4525542,
   15900053,13194400,4232846,9280720381485,247510838660943644384366652621300], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case70 : Realizes 22 (shape 22 3 0 36 9) :=
  verify_sound 22 ⟨3,0,36,9⟩ words70.val words70.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words71 : { ws : List ℕ // verify 22 ⟨3,0,35,14⟩ ws = true } :=
  ⟨[4419,5603,14673,13682163,22350030,18432128,17125635,19210708,1572936,
   13188356,14339147,182732,10497513,13879569,17243618,11801635,4662381,2501685,
   14688677,22316367,21044486,21353648,2673893,3548757,20092931,9588103,8928908,
   18126150,9646251,18954656,7477867,22269990,19252353,3740305,7385760,15881734,
   9981581,11117645,717170557550545047168,658322238259714273218950057794125], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case71 : Realizes 22 (shape 22 3 0 35 14) :=
  verify_sound 22 ⟨3,0,35,14⟩ words71.val words71.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys8 : List Key := [⟨2,6,31,13⟩,⟨2,7,31,9⟩,⟨2,7,30,14⟩,⟨2,8,32,0⟩,⟨2,8,30,10⟩,⟨2,8,29,15⟩,⟨3,0,36,9⟩,⟨3,0,35,14⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group8 : ∀ v ∈ keys8, Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case64, (List.forall_mem_cons.mpr ⟨case65, (List.forall_mem_cons.mpr ⟨case66, (List.forall_mem_cons.mpr ⟨case67, (List.forall_mem_cons.mpr ⟨case68, (List.forall_mem_cons.mpr ⟨case69, (List.forall_mem_cons.mpr ⟨case70, (List.forall_mem_cons.mpr ⟨case71, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words72 : { ws : List ℕ // verify 22 ⟨3,1,37,0⟩ ws = true } :=
  ⟨[19816,18798,11456,625873,2523538,10597927,22118638,22096015,7870733,
   15205856,12893300,6344783,1332589,13095426,10139114,11936080,2562705,20094342,
   2338086,18222255,4396040,1229059,340578,9474578,3289262,20272144,314802,
   20591950,9554062,6638133,13116481,14177326,18127979,17978977,13813988,11666031,
   8898599,2378372,8006837,5814921,18108586,448956843328115071388399698989377], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case72 : Realizes 22 (shape 22 3 1 37 0) :=
  verify_sound 22 ⟨3,1,37,0⟩ words72.val words72.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words73 : { ws : List ℕ // verify 22 ⟨3,1,35,10⟩ ws = true } :=
  ⟨[5571,1162,1614,238986,1586355,1427631,2151690,9508053,12170375,
   13282311,16843250,14223808,16994485,19926500,21381380,2597252,14925830,18037989,
   18463060,6718867,19184148,13059299,3852525,4767360,6604131,21245421,8825447,
   11708516,6702337,21086515,11188498,20426928,2359884,8561798,11997766,22029677,
   22270001,18170210,20030882,317880204252244,204371765646953938594188787068288], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case73 : Realizes 22 (shape 22 3 1 35 10) :=
  verify_sound 22 ⟨3,1,35,10⟩ words73.val words73.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words74 : { ws : List ℕ // verify 22 ⟨3,1,34,15⟩ ws = true } :=
  ⟨[17737,18791,11366,571603,20352491,15926818,11947524,5685653,14698923,
   21431597,17432713,12242416,705671,10929260,10631335,14960963,19564005,6685826,
   11147778,5308820,9063882,2467282,8424624,19431585,8037454,7413773,10667233,
   22222223,16158912,22119010,3772807,9552211,307755,17382695,8816267,4793512,
   4853013,21567759,16974050642818289543373,54730862402476735186785576375714], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case74 : Realizes 22 (shape 22 3 1 34 15) :=
  verify_sound 22 ⟨3,1,34,15⟩ words74.val words74.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words75 : { ws : List ℕ // verify 22 ⟨3,2,35,6⟩ ws = true } :=
  ⟨[4587,8256,9326,561571,108960,13290546,19115093,19074728,5612737,
   5653954,1612457,7640076,22203943,10720849,7841155,19310219,18947683,4537734,
   9453130,16297409,3428432,6914506,17053290,8425553,6835693,18137261,4212355,
   12649710,14847021,9583250,11931888,16397845,211210,702994,11587987,2302189,
   2605715,660683,22389348,10665228,151049556,868780718172093441906685620920497], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case75 : Realizes 22 (shape 22 3 2 35 6) :=
  verify_sound 22 ⟨3,2,35,6⟩ words75.val words75.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words76 : { ws : List ℕ // verify 22 ⟨3,2,34,11⟩ ws = true } :=
  ⟨[13387,3684,7220,343412,698472,1323314,10104939,21500197,7411146,
   2438761,13680017,13804064,17149993,8028451,7852243,4758797,1224298,11569550,
   19420549,7782418,16045666,16960998,2363412,17242787,19256739,2632068,22616388,
   13932719,18957610,14920896,18298452,20200558,16261572,21595822,11061632,104839,
   3703956,6853860,8992832,6808847613329768,374606343262907057817405599419438], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case76 : Realizes 22 (shape 22 3 2 34 11) :=
  verify_sound 22 ⟨3,2,34,11⟩ words76.val words76.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words77 : { ws : List ℕ // verify 22 ⟨3,2,33,16⟩ ws = true } :=
  ⟨[17778,18628,618,4592,393633,11028753,7810249,21203243,18527591,
   7834913,2373924,2526740,8734816,18298067,21146638,2734770,10899653,11818466,
   19547429,15935724,8924851,9439692,22219812,18922668,501255,5679747,13207078,
   5813761,5511699,3835338,1131915,15995499,5706128,8501837,2642949,10096885,
   17931684,10800783,582770195459061063159923,107957788110728183510885080518698], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case77 : Realizes 22 (shape 22 3 2 33 16) :=
  verify_sound 22 ⟨3,2,33,16⟩ words77.val words77.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words78 : { ws : List ℕ // verify 22 ⟨3,3,34,7⟩ ws = true } :=
  ⟨[15507,18761,18641,184462,72044,705158,14295146,5320195,6695597,
   6831201,16394757,2631025,16109191,18124174,14796277,7775850,1606252,22657280,
   9929812,22626441,19009121,21070177,468197,5810312,19143758,18465013,3845581,
   19051648,15347120,13644433,22063172,10495142,13906498,8914210,2728128,7945633,
   16002272,12831951,18224456,4394571,5417177493,424768486845179648599733723079886], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case78 : Realizes 22 (shape 22 3 3 34 7) :=
  verify_sound 22 ⟨3,3,34,7⟩ words78.val words78.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words79 : { ws : List ℕ // verify 22 ⟨3,3,33,12⟩ ws = true } :=
  ⟨[1427,20618,16524,131437,308277,328200,8815238,6391241,22383027,
   15109732,18169894,2735221,6690372,11719116,1348261,15746498,7906836,8503380,
   20230824,698821,4562447,20089419,9768519,22249926,19221513,20458612,2304169,
   7442995,21012841,5801318,21562859,8854850,10879567,5353965,8619072,16433588,
   14197318,16304551,18237891,294394803847762156,512818464009161021806138205148386], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case79 : Realizes 22 (shape 22 3 3 33 12) :=
  verify_sound 22 ⟨3,3,33,12⟩ words79.val words79.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys9 : List Key := [⟨3,1,37,0⟩,⟨3,1,35,10⟩,⟨3,1,34,15⟩,⟨3,2,35,6⟩,⟨3,2,34,11⟩,⟨3,2,33,16⟩,⟨3,3,34,7⟩,⟨3,3,33,12⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group9 : ∀ v ∈ keys9, Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case72, (List.forall_mem_cons.mpr ⟨case73, (List.forall_mem_cons.mpr ⟨case74, (List.forall_mem_cons.mpr ⟨case75, (List.forall_mem_cons.mpr ⟨case76, (List.forall_mem_cons.mpr ⟨case77, (List.forall_mem_cons.mpr ⟨case78, (List.forall_mem_cons.mpr ⟨case79, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words80 : { ws : List ℕ // verify 22 ⟨3,3,32,17⟩ ws = true } :=
  ⟨[20973,18900,112,465990,70319,607241,7624114,22128907,4796006,
   8568102,21202476,16306379,16986345,21517316,10794498,5254446,16125376,3453067,
   16272522,2363825,13845857,13226088,14728307,13278322,1245424,2531937,8869455,
   15212580,20097666,5899650,11075857,20251821,2692480,3582468,20235399,3364389,
   11967822,21288107,17391891552457637214403825,455292648989874388817471340557762], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case80 : Realizes 22 (shape 22 3 3 32 17) :=
  verify_sound 22 ⟨3,3,32,17⟩ words80.val words80.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words81 : { ws : List ℕ // verify 22 ⟨3,4,33,8⟩ ws = true } :=
  ⟨[15669,18094,5134,177703,673831,134357,565458,12596435,2311214,
   6640876,17401908,8988173,19289198,87312,5515755,10507873,22401093,12925441,
   16340492,205987,18133130,5743060,7485871,3377291,18317572,13927907,19404928,
   6671685,15052979,17288836,16855690,18227316,1265963,17901683,17942752,20186535,
   4638799,14295394,14975335,10073415,147204522354,92957131961501299895793554145512], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case81 : Realizes 22 (shape 22 3 4 33 8) :=
  verify_sound 22 ⟨3,4,33,8⟩ words81.val words81.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words82 : { ws : List ℕ // verify 22 ⟨3,4,32,13⟩ ws = true } :=
  ⟨[20020,8801,434,148738,73324,508165,667202,22235265,9933491,
   13150503,1619308,13908324,3834158,21569199,8629283,529649,15348770,18126446,
   14269678,11609190,22413490,16138920,12096899,8001802,2632885,13182086,659848,
   21503114,1713519,2103855,15732842,6608243,14723493,3680263,116398,19350122,
   6621616,6762821,9488493,22036290552434504898,262528804813459544189460409922785], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case82 : Realizes 22 (shape 22 3 4 32 13) :=
  verify_sound 22 ⟨3,4,32,13⟩ words82.val words82.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words83 : { ws : List ℕ // verify 22 ⟨3,5,32,9⟩ ws = true } :=
  ⟨[4179,8656,16418,409972,479538,576713,674129,442021,15016995,
   11579857,19571940,16259331,14994661,16001106,18881153,8521037,331411,19256774,
   7909633,14817767,17413354,1744973,4623983,4528480,5330124,14163349,12648683,
   4590953,695888,5550415,19306664,9442351,8403019,3741028,3359888,17899136,
   3853489,18329613,2395316,21319023,22451995297456,245352775885614090913008623649250], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case83 : Realizes 22 (shape 22 3 5 32 9) :=
  verify_sound 22 ⟨3,5,32,9⟩ words83.val words83.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words84 : { ws : List ℕ // verify 22 ⟨3,5,31,14⟩ ws = true } :=
  ⟨[15882,173,4683,120436,233576,52496,602221,563636,17414466,
   10929511,15380486,12009640,7788067,21252556,4822381,15794821,21443873,7739540,
   12730786,230478,3638528,17008908,2727078,17144393,3743401,9619505,11176081,
   5705994,6800835,5327171,12229225,11125844,20317312,6575114,1752419,9584212,
   18002407,16983520,9448490,613764400118416819797,342554193482164451334795553886701], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case84 : Realizes 22 (shape 22 3 5 31 14) :=
  verify_sound 22 ⟨3,5,31,14⟩ words84.val words84.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words85 : { ws : List ℕ // verify 22 ⟨3,6,33,0⟩ ws = true } :=
  ⟨[4683,11335,20576,395952,503814,657697,361740,262227,110901,
   20618833,17441191,9588367,7851369,22164774,7801900,16057000,3320115,4662819,
   8588615,13218852,1583669,19288610,6915301,13737098,11976995,15091040,19315781,
   12077702,22199342,16796994,11189396,5538344,16299472,19208264,6334929,8764995,
   250213,428498,17963461,5294764,16916947,16961958,742385665346276287569633181182342], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case85 : Realizes 22 (shape 22 3 6 33 0) :=
  verify_sound 22 ⟨3,6,33,0⟩ words85.val words85.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words86 : { ws : List ℕ // verify 22 ⟨3,6,31,10⟩ ws = true } :=
  ⟨[10883,5507,17525,381184,365232,600358,565573,77869,566692,
   132546,11752497,347171,19990159,6702099,2465450,19189003,15801362,15971692,
   14168675,19339697,22420517,15994213,14788236,2371604,1332240,6633092,5442221,
   15060625,2397796,21204176,4308018,18031050,4658703,5487282,20451655,18956557,
   9575950,11829679,10140865,17375465,709200688163218,653562438432440170504739314379818], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case86 : Realizes 22 (shape 22 3 6 31 10) :=
  verify_sound 22 ⟨3,6,31,10⟩ words86.val words86.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words87 : { ws : List ℕ // verify 22 ⟨3,6,30,15⟩ ws = true } :=
  ⟨[17012,392,9665,181641,306400,209009,603759,35043,542983,
   19116517,11536867,15381738,19284117,19938594,15972454,6755595,17902759,21529153,
   10628501,3835432,22548038,17114789,18301355,6331533,14208163,5573645,9871506,
   18954634,4239540,2369584,12652755,8014291,17076712,13676194,21351566,16295124,
   21089613,17279616,10691232,223848720873670825508,427925549492975084893027093852802], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case87 : Realizes 22 (shape 22 3 6 30 15) :=
  verify_sound 22 ⟨3,6,30,15⟩ words87.val words87.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys10 : List Key := [⟨3,3,32,17⟩,⟨3,4,33,8⟩,⟨3,4,32,13⟩,⟨3,5,32,9⟩,⟨3,5,31,14⟩,⟨3,6,33,0⟩,⟨3,6,31,10⟩,⟨3,6,30,15⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group10 : ∀ v ∈ keys10, Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case80, (List.forall_mem_cons.mpr ⟨case81, (List.forall_mem_cons.mpr ⟨case82, (List.forall_mem_cons.mpr ⟨case83, (List.forall_mem_cons.mpr ⟨case84, (List.forall_mem_cons.mpr ⟨case85, (List.forall_mem_cons.mpr ⟨case86, (List.forall_mem_cons.mpr ⟨case87, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words88 : { ws : List ℕ // verify 22 ⟨3,7,31,6⟩ ws = true } :=
  ⟨[21615,8256,18050,179248,196749,394898,459249,598485,625673,
   662055,20469034,10100933,7605707,6687150,10618093,7963721,1359282,8559716,
   14846625,2330832,9800146,18003041,17153092,18109676,16133322,21509733,15874452,
   443531,18896486,22171980,19219811,13674601,20332564,6402229,17246215,13904043,
   10729776,9831012,12239988,19372069,19451147,523323912,653038798289230461563178976430319], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case88 : Realizes 22 (shape 22 3 7 31 6) :=
  verify_sound 22 ⟨3,7,31,6⟩ words88.val words88.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words89 : { ws : List ℕ // verify 22 ⟨3,7,30,11⟩ ws = true } :=
  ⟨[4209,14645,13935,212235,179495,263458,444688,464450,701510,
   631172,13210886,8630368,13117505,13838983,12012179,12047681,3580033,11681333,
   568850,9618675,14292320,15350855,16862885,18923654,4265386,7942448,7444527,
   1224788,15073578,8865076,17902996,6857376,13995345,14684833,6830196,9653586,
   16274656,19020401,10980864,5583523,4046894595612018,202930035888491992088884221720006], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case89 : Realizes 22 (shape 22 3 7 30 11) :=
  verify_sound 22 ⟨3,7,30,11⟩ words89.val words89.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words90 : { ws : List ℕ // verify 22 ⟨3,7,29,16⟩ ws = true } :=
  ⟨[17700,2478,2600,34996,41106,111817,704077,634922,496644,
   575955,8597813,10109106,20100227,3678700,1673703,10898061,106950,18074112,
   20137440,11650471,11014801,11188468,9022988,4269473,14682469,6830418,6429781,
   2709036,6622859,18896267,20349191,232489,12002837,8758501,9602538,12029105,
   1512053,1266160,9056394,203344349085093089220682,734214389371130707888542319951272], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case90 : Realizes 22 (shape 22 3 7 29 16) :=
  verify_sound 22 ⟨3,7,29,16⟩ words90.val words90.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words91 : { ws : List ℕ // verify 22 ⟨3,8,30,7⟩ ws = true } :=
  ⟨[2057,3381,2516,15466,666023,343464,247850,532610,462345,
   563879,340201,1749453,16941492,12893396,22285316,5590471,20121636,18953411,
   15773906,22096461,16109188,4759715,14190949,18457806,4607658,7721249,22037547,
   20983365,8637537,16124083,6473003,6299112,3715597,19537932,13774099,11029550,
   5709903,7477296,604528,22528593,12961411,19476796585,497658627812109497858939296403493], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case91 : Realizes 22 (shape 22 3 8 30 7) :=
  verify_sound 22 ⟨3,8,30,7⟩ words91.val words91.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words92 : { ws : List ℕ // verify 22 ⟨3,8,29,12⟩ ws = true } :=
  ⟨[13680,11808,16777,508533,143424,460843,306817,166497,132653,
   334483,627200,9941230,3492007,18485333,14100773,12162069,18981104,6738212,
   11684111,3839457,15339009,509165,17440366,19247727,2541574,10620111,16163143,
   21465312,5804483,2425104,10000659,12761770,1287846,19341985,2764905,11749923,
   18454696,21246506,22159442,12586401,452870330878698702,223359866437771777986049884563028], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case92 : Realizes 22 (shape 22 3 8 29 12) :=
  verify_sound 22 ⟨3,8,29,12⟩ words92.val words92.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words93 : { ws : List ℕ // verify 22 ⟨3,8,28,17⟩ ws = true } :=
  ⟨[2376,12392,13588,381234,673836,367015,185967,524468,404115,
   138507,229586,2537799,16417409,12715535,22125740,1615334,20068561,14716034,
   15975083,9884883,2143755,11706371,5355082,16848329,15054001,8850768,17943594,
   18528772,1317033,2662976,6436169,16304804,445516,19285007,22268938,7638220,
   15845460,4867433,5847664,2994756684377077967962505,549171463113020734456344079309135], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case93 : Realizes 22 (shape 22 3 8 28 17) :=
  verify_sound 22 ⟨3,8,28,17⟩ words93.val words93.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words94 : { ws : List ℕ // verify 22 ⟨4,0,36,6⟩ ws = true } :=
  ⟨[6829,10290,3405,3367,5525639,6634596,4542924,10067442,1248845,
   208392,13815273,12797217,1744273,7706080,8606215,20986377,22029482,4638024,
   18090304,6819858,2248012,19283221,14299744,18465455,5441836,21008866,13280616,
   16391760,8508558,22482097,15778187,11649442,19434498,12159136,9025901,18056548,
   7809538,6601139,5917121,20022357,390641842,487418671829412435169635221950083], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case94 : Realizes 22 (shape 22 4 0 36 6) :=
  verify_sound 22 ⟨4,0,36,6⟩ words94.val words94.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words95 : { ws : List ℕ // verify 22 ⟨4,0,35,11⟩ ws = true } :=
  ⟨[14755,12515,3636,5521,16141611,8814817,1671534,18267362,14992528,
   16321876,8628419,1114633,20351556,11731250,10977555,2727212,15275298,22385901,
   21345857,10630353,15238324,6336655,18896084,17110133,9086434,170595,7492683,
   11181569,16976045,12851342,17270120,8725652,1752164,21499244,20389461,22485580,
   18203008,10921602,16949811,4526248544519656,258997415228292920234088239367273], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case95 : Realizes 22 (shape 22 4 0 35 11) :=
  verify_sound 22 ⟨4,0,35,11⟩ words95.val words95.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys11 : List Key := [⟨3,7,31,6⟩,⟨3,7,30,11⟩,⟨3,7,29,16⟩,⟨3,8,30,7⟩,⟨3,8,29,12⟩,⟨3,8,28,17⟩,⟨4,0,36,6⟩,⟨4,0,35,11⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group11 : ∀ v ∈ keys11, Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case88, (List.forall_mem_cons.mpr ⟨case89, (List.forall_mem_cons.mpr ⟨case90, (List.forall_mem_cons.mpr ⟨case91, (List.forall_mem_cons.mpr ⟨case92, (List.forall_mem_cons.mpr ⟨case93, (List.forall_mem_cons.mpr ⟨case94, (List.forall_mem_cons.mpr ⟨case95, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words96 : { ws : List ℕ // verify 22 ⟨4,0,34,16⟩ ws = true } :=
  ⟨[14758,12431,10464,14707,22253132,21210154,4305969,7776939,1756235,
   22598214,20433064,20580842,10886756,14191656,16045137,20102569,15975445,6423792,
   5261346,5687852,9983082,18092110,4492818,12630179,5910057,3648820,8896838,
   15206728,6472044,15281344,19932237,21408872,8914560,5481045,365069,20134924,
   14832908,15341639,230744063164867114796209,91713195939818990190989281759474], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case96 : Realizes 22 (shape 22 4 0 34 16) :=
  verify_sound 22 ⟨4,0,34,16⟩ words96.val words96.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words97 : { ws : List ℕ // verify 22 ⟨4,1,35,7⟩ ws = true } :=
  ⟨[16852,101,3372,20838,145767,82095,4831521,19206416,17175745,
   3590216,18208010,2756705,19434092,16420481,21544361,5573012,9644450,7378602,
   7748917,7770323,7412398,17992164,9983397,20031541,11554440,1638795,14255377,
   18140428,22427716,16356592,3390832,8898662,13681908,15941642,12174797,313553,
   14166656,8410693,14684515,10792526,19571087748,654472909784169008873057005121875], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case97 : Realizes 22 (shape 22 4 1 35 7) :=
  verify_sound 22 ⟨4,1,35,7⟩ words97.val words97.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words98 : { ws : List ℕ // verify 22 ⟨4,1,34,12⟩ ws = true } :=
  ⟨[20708,15025,3720,21104,599717,20486637,1215855,12815890,460134,
   12664321,20101410,13931794,22134304,10985057,13219974,8393973,19014882,301679,
   4695363,17024140,11154468,3186035,20219080,2470344,14879056,21440905,21142191,
   3361229,1656226,5679106,7770632,13244832,11048296,19103883,3615762,18100898,
   12094480,11185810,17224834,192095136988045804,814395342785156099317348263268960], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case98 : Realizes 22 (shape 22 4 1 34 12) :=
  verify_sound 22 ⟨4,1,34,12⟩ words98.val words98.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words99 : { ws : List ℕ // verify 22 ⟨4,1,33,17⟩ ws = true } :=
  ⟨[19496,11651,14995,2632,119017,19023200,1364043,12039246,5741224,
   1477968,689314,15084070,15959362,3354241,8402246,18922031,4706861,5559698,
   11146803,4568257,5255302,9974306,3605045,7520515,11082340,9803443,20325859,
   8949332,19929159,17279659,14163400,12849217,242986,19567118,19305863,7480789,
   20005551,21184608,16486344383990506096951438,108289448239883153648780227650764], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case99 : Realizes 22 (shape 22 4 1 33 17) :=
  verify_sound 22 ⟨4,1,33,17⟩ words99.val words99.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words100 : { ws : List ℕ // verify 22 ⟨4,2,34,8⟩ ws = true } :=
  ⟨[3688,7586,14410,12962,340081,36139,17025569,20369477,5476652,
   20074960,12727848,1743108,698795,11735603,16942560,22461810,568996,19545197,
   1642835,21616169,15249989,22565187,10033154,13048115,15903847,10133088,9980239,
   21070219,16923723,6824257,7808168,15114308,6726690,13652165,21201345,16005232,
   18978478,6800467,8399083,17191082,219565786353,451410281580523512236942453030510], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case100 : Realizes 22 (shape 22 4 2 34 8) :=
  verify_sound 22 ⟨4,2,34,8⟩ words100.val words100.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words101 : { ws : List ℕ // verify 22 ⟨4,2,33,13⟩ ws = true } :=
  ⟨[14472,5328,13863,16403,493107,688777,19060143,9586150,22164785,
   18974306,5517459,22094379,6737013,3592263,5347665,14232736,9897648,12593191,
   7524914,6438227,3637708,307688,8764656,9783330,15282819,8007285,12781706,
   361734,9092402,15107458,4719915,19538032,10566829,11024739,9686469,6885393,
   15339633,1214996,12950869,13152770694408981904,348964178185008645224129442233869], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case101 : Realizes 22 (shape 22 4 2 33 13) :=
  verify_sound 22 ⟨4,2,33,13⟩ words101.val words101.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words102 : { ws : List ℕ // verify 22 ⟨4,3,33,9⟩ ws = true } :=
  ⟨[19626,9453,13329,18919,610764,39268,263855,1613826,656489,
   4730984,20300910,20485127,14333971,6799469,5458260,2431246,22166576,13209248,
   5835061,4866658,12833862,17021065,6441321,10066610,18984112,18022882,13963508,
   16298027,336304,22284652,14897232,21074313,13084101,21535795,11185420,11537901,
   18169444,19350817,5483016,5683523,2452032664613,826603668175223250799048042816687], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case102 : Realizes 22 (shape 22 4 3 33 9) :=
  verify_sound 22 ⟨4,3,33,9⟩ words102.val words102.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words103 : { ws : List ℕ // verify 22 ⟨4,3,32,14⟩ ws = true } :=
  ⟨[488,18929,17546,9805,577697,146473,638184,10131824,22496335,
   11768386,13114958,20035724,9636453,17249411,12649929,1579112,8946053,1449635,
   15838890,18926720,7782563,10489478,22457349,6868480,9553322,2761735,6702756,
   671829,21351437,8761941,5493229,12132425,2542830,22063376,6328389,13083882,
   12003505,19222981,13848200,452107899309123915075,332725289326984044548196233709582], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case103 : Realizes 22 (shape 22 4 3 32 14) :=
  verify_sound 22 ⟨4,3,32,14⟩ words103.val words103.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys12 : List Key := [⟨4,0,34,16⟩,⟨4,1,35,7⟩,⟨4,1,34,12⟩,⟨4,1,33,17⟩,⟨4,2,34,8⟩,⟨4,2,33,13⟩,⟨4,3,33,9⟩,⟨4,3,32,14⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group12 : ∀ v ∈ keys12, Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case96, (List.forall_mem_cons.mpr ⟨case97, (List.forall_mem_cons.mpr ⟨case98, (List.forall_mem_cons.mpr ⟨case99, (List.forall_mem_cons.mpr ⟨case100, (List.forall_mem_cons.mpr ⟨case101, (List.forall_mem_cons.mpr ⟨case102, (List.forall_mem_cons.mpr ⟨case103, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words104 : { ws : List ℕ // verify 22 ⟨4,4,34,0⟩ ws = true } :=
  ⟨[8843,9667,8419,18799,103986,242245,295525,415059,17107488,
   12694822,17061286,2510995,11845153,21306882,10800225,22512016,14850197,15775298,
   6344942,18031076,22614086,4555329,19535344,2118189,7474689,16163148,20424820,
   11781509,13043369,5588642,6295083,15209485,17079731,18088270,17151300,2348193,
   8867058,6891151,22400195,9012514,4664712,4641216,303101048027035992969798009540256], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case104 : Realizes 22 (shape 22 4 4 34 0) :=
  verify_sound 22 ⟨4,4,34,0⟩ words104.val words104.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words105 : { ws : List ℕ // verify 22 ⟨4,4,32,10⟩ ws = true } :=
  ⟨[176,12529,1300,7317,665860,432389,75328,107649,9896048,
   1134960,6335604,18449869,10014881,4728877,8791728,9639584,5835177,3638662,
   19543144,13047412,3748181,18419723,15056487,5586307,17273170,8638477,20460900,
   16864462,19386667,15308817,3626033,7506531,15968805,20305384,6828721,6361483,
   9095403,15936096,342087,13219138,159706724415054,325000540953904121002895000978062], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case105 : Realizes 22 (shape 22 4 4 32 10) :=
  verify_sound 22 ⟨4,4,32,10⟩ words105.val words105.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words106 : { ws : List ℕ // verify 22 ⟨4,4,31,15⟩ ws = true } :=
  ⟨[19722,7844,7653,1579,131760,706949,218482,306561,13666705,
   9449735,3705072,14000147,5347694,7915617,8009803,2793618,6472720,21113971,
   12702025,14921857,12206415,13977648,1549843,13046310,182723,18093492,16848491,
   9045314,13718002,20338150,598446,16296392,22354225,15318133,7442738,664685,
   17269061,10064078,6739554,10699378933550117067397,792856750311795217278156547558727], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case106 : Realizes 22 (shape 22 4 4 31 15) :=
  verify_sound 22 ⟨4,4,31,15⟩ words106.val words106.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words107 : { ws : List ℕ // verify 22 ⟨4,5,32,6⟩ ws = true } :=
  ⟨[7700,9665,5554,12513,17071,234787,73745,510403,329231,
   15025380,5521038,10064199,3187076,20614410,19444035,19962439,17139716,2630291,
   4621864,15958377,22032485,212361,11979956,2408774,22487277,15217969,14296259,
   7406731,2756204,3708299,14134946,20395563,21544096,19942056,6752432,13182990,
   11704466,4856431,22333702,2446884,13272656,215306283,611745873719757159840161703700641], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case107 : Realizes 22 (shape 22 4 5 32 6) :=
  verify_sound 22 ⟨4,5,32,6⟩ words107.val words107.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words108 : { ws : List ℕ // verify 22 ⟨4,5,31,11⟩ ws = true } :=
  ⟨[17420,15592,4771,6565,594543,176596,361897,598697,578789,
   4394624,8476003,16400710,9963712,12202022,10633385,10883507,11943027,6888469,
   18879853,18072139,1507650,11680176,17965103,14797205,3186284,19582218,2472553,
   17878194,21210566,3678663,2229548,7689698,16991328,18259304,16163460,22073413,
   18124110,16815372,15748297,2675021,15950048888108690,666885778243575971130197580877237], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case108 : Realizes 22 (shape 22 4 5 31 11) :=
  verify_sound 22 ⟨4,5,31,11⟩ words108.val words108.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words109 : { ws : List ℕ // verify 22 ⟨4,5,30,16⟩ ws = true } :=
  ⟨[11840,15011,15753,21709,545934,334197,437523,568422,209264,
   12046387,21366306,5881384,19440774,1519785,15992485,6599695,2118916,17829461,
   3768463,12928224,17110665,19335591,10132563,20167092,3805617,9767970,3422224,
   6954304,10914945,11998441,2497675,17990867,4799920,19414356,15344017,20613644,
   19144033,15799809,10761394,6133626234724399816212,184615433532277773425066905977450], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case109 : Realizes 22 (shape 22 4 5 30 16) :=
  verify_sound 22 ⟨4,5,30,16⟩ words109.val words109.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words110 : { ws : List ℕ // verify 22 ⟨4,6,31,7⟩ ws = true } :=
  ⟨[11268,18703,17868,21863,49546,505075,244229,232588,174755,
   596270,535861,22196334,8922538,13076818,14859283,19414661,10799744,1715605,
   273830,4241072,20318353,11651631,21502289,20586022,20454485,14818347,113714,
   1120712,6998164,7687305,444494,6555937,8552739,21071306,5555309,2109489,
   4693269,10065103,9013425,16885901,20286093,6866351659,425515900919198803677202876937296], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case110 : Realizes 22 (shape 22 4 6 31 7) :=
  verify_sound 22 ⟨4,6,31,7⟩ words110.val words110.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words111 : { ws : List ℕ // verify 22 ⟨4,6,30,12⟩ ws = true } :=
  ⟨[4496,4554,10787,9359,284193,346664,183681,250448,697775,
   181620,8519750,16856675,6402637,10567237,2729508,12060326,2337893,4869653,
   5690729,18456999,644683,598516,12598598,8637899,5260779,15375650,21433612,
   16361861,13996238,1720777,22200812,7474858,21282819,12944962,19086563,2149588,
   4791745,10912992,264749,14850336,39886237491208710,741713063872739780545992584240526], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case111 : Realizes 22 (shape 22 4 6 30 12) :=
  verify_sound 22 ⟨4,6,30,12⟩ words111.val words111.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys13 : List Key := [⟨4,4,34,0⟩,⟨4,4,32,10⟩,⟨4,4,31,15⟩,⟨4,5,32,6⟩,⟨4,5,31,11⟩,⟨4,5,30,16⟩,⟨4,6,31,7⟩,⟨4,6,30,12⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group13 : ∀ v ∈ keys13, Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case104, (List.forall_mem_cons.mpr ⟨case105, (List.forall_mem_cons.mpr ⟨case106, (List.forall_mem_cons.mpr ⟨case107, (List.forall_mem_cons.mpr ⟨case108, (List.forall_mem_cons.mpr ⟨case109, (List.forall_mem_cons.mpr ⟨case110, (List.forall_mem_cons.mpr ⟨case111, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words112 : { ws : List ℕ // verify 22 ⟨4,6,29,17⟩ ws = true } :=
  ⟨[12809,18724,9571,19556,275829,430288,51588,366068,394598,
   623022,12145832,20463178,16418211,4901922,7899600,8399506,21415246,13717607,
   12702949,20977768,4660880,15073797,6966441,9773521,12823695,14239114,2798803,
   165135,5320977,6768741,4524295,8586483,10093909,1550545,22022630,247881,
   2471984,17482755,18458091,14030893918279736088789584,709385795802192398270128785148084], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case112 : Realizes 22 (shape 22 4 6 29 17) :=
  verify_sound 22 ⟨4,6,29,17⟩ words112.val words112.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words113 : { ws : List ℕ // verify 22 ⟨4,7,30,8⟩ ws = true } :=
  ⟨[9900,20911,6304,8801,510630,184329,561739,69973,597456,
   596074,205870,18488501,4694604,22118672,7978049,381380,9515374,20229314,
   21111250,12916326,18124842,3817644,15966860,11585090,20493356,17225322,20358640,
   3582256,2269396,4308336,18038799,2338061,3622280,3525767,15111658,1714194,
   2663086,9536690,5702059,17178273,20038880,2490800277,788954706152391334471394847628596], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case113 : Realizes 22 (shape 22 4 7 30 8) :=
  verify_sound 22 ⟨4,7,30,8⟩ words113.val words113.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words114 : { ws : List ℕ // verify 22 ⟨4,7,29,13⟩ ws = true } :=
  ⟨[18897,21875,14442,2603,593973,35436,511217,15626,82261,
   629189,231722,8496587,19539562,17014926,11043460,11769332,21301523,18043315,
   15933483,16921899,19055744,15079789,1282435,22302823,3318927,12602836,16330922,
   5786720,6723232,21020034,7781888,8573452,17480786,364653,14201136,17053766,
   1615086,1219241,19154605,6401601,8514104642595083378,869618730527552659189079866414444], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case114 : Realizes 22 (shape 22 4 7 29 13) :=
  verify_sound 22 ⟨4,7,29,13⟩ words114.val words114.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words115 : { ws : List ℕ // verify 22 ⟨4,8,29,9⟩ ws = true } :=
  ⟨[6796,4711,592,16553,465418,164499,40405,431179,42383,
   637964,599266,336324,5486187,8004751,3739915,7618059,21499373,4305410,
   1228460,1594738,17957542,18100814,5443985,10668595,19215567,12912654,573064,
   22266323,11739552,5902702,18157001,248010,19540648,8428131,18266155,13703265,
   1201265,12816002,9930794,9549474,639401,21212459341058,654645799200089865293264065267304], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case115 : Realizes 22 (shape 22 4 8 29 9) :=
  verify_sound 22 ⟨4,8,29,9⟩ words115.val words115.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words116 : { ws : List ℕ // verify 22 ⟨4,8,28,14⟩ ws = true } :=
  ⟨[16526,9858,4395,3400,173639,332910,381477,305671,172620,
   65909,229860,268674,13927626,1507914,11648078,5249493,10136204,2526224,
   6954660,19574788,3294260,18909422,19412134,18136107,2309745,17452463,17039910,
   8520884,696365,15114860,18259052,22556819,8887340,18158222,16058955,8751719,
   3361840,20102819,18990765,6606189,451422410014986685963,270053273454856139424188922734827], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case116 : Realizes 22 (shape 22 4 8 28 14) :=
  verify_sound 22 ⟨4,8,28,14⟩ words116.val words116.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys14 : List Key := [⟨4,6,29,17⟩,⟨4,7,30,8⟩,⟨4,7,29,13⟩,⟨4,8,29,9⟩,⟨4,8,28,14⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group14 : ∀ v ∈ keys14, Realizes 22 (shape 22 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case112, (List.forall_mem_cons.mpr ⟨case113, (List.forall_mem_cons.mpr ⟨case114, (List.forall_mem_cons.mpr ⟨case115, (List.forall_mem_cons.mpr ⟨case116, (by simp)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def catalogue : List Key := keys0 ++ (keys1 ++ (keys2 ++ (keys3 ++ (keys4 ++ (keys5 ++ (keys6 ++ (keys7 ++ (keys8 ++ (keys9 ++ (keys10 ++ (keys11 ++ (keys12 ++ (keys13 ++ (keys14))))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive : keys 22 = catalogue := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem realize {v : Key} (h : v ∈ keys 22) : Realizes 22 (shape 22 v.t v.f v.p v.k) := by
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

end BHP.SmallishVerifier.Order22
end

open BHP SimpleGraph AlspachConjecture
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1_H2_R1.H1]
  rintro n hn h1 h2 h3 a hb ht hc ⟨u,v,w,x,y,z⟩ ⟨hh,hs⟩ cut rfl
  have ha : IsAncestorList 22 a := ⟨hb,ht,u,v,w,x,y,z⟩
  obtain ⟨v,hv,e⟩ := SmallishVerifier.smallish_key (by decide : 17 ≤ 22) ha hh hs
  rw [e]
  exact SmallishVerifier.Order22.realize hv
