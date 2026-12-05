import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H2_R1_H1_R1

/-! Checked decompositions for orders 19 and 20. -/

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
open Classical in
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

def Covers (C : Multiset (Cycle G)) : Prop :=
  ∀ x y : V, G.Adj x y → (C.filter fun c => s(x,y) ∈ c.edges).card = 1

instance [Fintype V] (C : Multiset (Cycle G)) : Decidable (Covers G C) :=
  inferInstanceAs (Decidable (∀ x y : V, G.Adj x y → (C.filter fun c => s(x,y) ∈ c.edges).card = 1))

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

structure IsAncestorList (n : ℕ) (a : Multiset ℕ) : Prop where
  bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n
  total : a.sum = edgeBudget n
  middle : (a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1
  fives_fours : 3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n
  fives_threes : 2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n
  mixed : 1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n
  four_gap : 1 ≤ a.count 4 → ∀ x, n ≤ x + 2 → x < n → a.count x = 0
  five_gap : 1 ≤ a.count 5 → ∀ x, n ≤ x + 4 → x < n → a.count x = 0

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

end BHP
end

/- MatchingCoordinates -/
section
namespace BHP
open SimpleGraph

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

def Smallish (n fours fives : ℕ) : Prop :=
  (n ∈ ([15,16,17,18,19,20,22,24,26] : List ℕ)) ∧
    3 ≤ fives ∧ (n = 24 → 2 ≤ fours)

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

/- SmallishOrder19 -/
section
namespace BHP.SmallishVerifier.Order19

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words0 : { ws : List ℕ // verify 19 ⟨0,0,29,7⟩ ws = true } :=
  ⟨[13771942,15900778,2505923,16164882,1557805,19153004,18972868,1409457,7703840,
   17084583,5255306,12918830,8691019,14826568,11962418,17973447,13107655,2434528,
   10527825,19303463,1263684,18295936,2340363,6569482,19439749,5786061,16822478,
   12852337,11700681,3696793967,7525009987629058641270090313], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case0 : Realizes 19 (shape 19 0 0 29 7) :=
  verify_sound 19 ⟨0,0,29,7⟩ words0.val words0.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words1 : { ws : List ℕ // verify 19 ⟨0,0,28,12⟩ ws = true } :=
  ⟨[16917554,9881058,19374148,2273328,18005362,11017317,3484928,13763041,19038662,
   15023204,8501606,17898768,13711634,7640590,7674340,11666441,2426403,436775,
   9941550,5441931,1416614,337474,14162156,4604209,12097920,16188685,12059203,
   3547297,188672145450274222,9265331903169529675326598209], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case1 : Realizes 19 (shape 19 0 0 28 12) :=
  verify_sound 19 ⟨0,0,28,12⟩ words1.val words1.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words2 : { ws : List ℕ // verify 19 ⟨0,1,28,8⟩ ws = true } :=
  ⟨[529766,15926409,13708675,13806033,2562442,3197201,198894,9912647,11058248,
   266826,11846029,13838446,2130309,18425153,19110188,3215584,4661647,1326540,
   17367336,5448114,5812456,10846701,1361415,17155074,11582691,19382403,13768809,
   4562080,3311024,393596145839,15022682768770110388490933538], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case2 : Realizes 19 (shape 19 0 1 28 8) :=
  verify_sound 19 ⟨0,1,28,8⟩ words2.val words2.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words3 : { ws : List ℕ // verify 19 ⟨0,1,27,13⟩ ws = true } :=
  ⟨[341385,3481769,19407057,15799328,12730440,16060462,9453665,1426822,6535567,
   10859621,5712998,12764208,18139232,18057610,17088077,14826723,14881069,13839650,
   5842989,4562179,11027726,215435,16259153,133170,8428975,11698498,7875840,
   18303204,514795861528977986,11456474628937652654320033094], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case3 : Realizes 19 (shape 19 0 1 27 13) :=
  verify_sound 19 ⟨0,1,27,13⟩ words3.val words3.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words4 : { ws : List ℕ // verify 19 ⟨0,2,27,9⟩ ws = true } :=
  ⟨[233579,559152,1614411,19120461,84299,1460519,8766894,15057030,3572881,
   6399153,14685410,14134560,6885803,9980458,18877711,8532161,12682560,6828194,
   14718066,537672,13149326,17045925,12914146,2635946,4560362,10689928,13942215,
   15865024,7844136,2523879473379,11202105477790548326149636582], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case4 : Realizes 19 (shape 19 0 2 27 9) :=
  verify_sound 19 ⟨0,2,27,9⟩ words4.val words4.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words5 : { ws : List ℕ // verify 19 ⟨0,2,26,14⟩ ws = true } :=
  ⟨[179338,572434,308289,4789667,1322569,15810945,6620527,12780041,8800302,
   6851152,4760834,6467906,12719215,11548962,14888263,6338055,16916040,8505766,
   10919400,9574506,3446225,564610,1180035,5323072,7646632,17866096,15285763,
   12006949,164267113331153028493,2752781290405318082344498179], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case5 : Realizes 19 (shape 19 0 2 26 14) :=
  verify_sound 19 ⟨0,2,26,14⟩ words5.val words5.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words6 : { ws : List ℕ // verify 19 ⟨0,3,28,0⟩ ws = true } :=
  ⟨[368817,376132,165074,7876718,3292456,3716546,4751469,7738822,11548233,
   17268902,13872584,12894290,18088015,9767309,19022151,4490798,1421805,7381065,
   4244012,8595920,17897481,7613007,5356740,2148356,15899662,5675362,11875858,
   12619336,11643056,10533248,18058534,21758593235665404212826708362], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case6 : Realizes 19 (shape 19 0 3 28 0) :=
  verify_sound 19 ⟨0,3,28,0⟩ words6.val words6.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words7 : { ws : List ℕ // verify 19 ⟨0,3,26,10⟩ ws = true } :=
  ⟨[8587,46664,364646,5291374,1588519,6327818,14730722,7676325,14685769,
   6438348,9605542,5439530,18166000,12097778,4661489,3584296,16861645,2409923,
   11650471,17075524,2376033,7343490,8600593,2465920,9765252,2440772,16165452,
   12750417,5742032,318377878951277,13966005188744794396674300362], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case7 : Realizes 19 (shape 19 0 3 26 10) :=
  verify_sound 19 ⟨0,3,26,10⟩ words7.val words7.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys0 : List Key := [⟨0,0,29,7⟩,⟨0,0,28,12⟩,⟨0,1,28,8⟩,⟨0,1,27,13⟩,⟨0,2,27,9⟩,⟨0,2,26,14⟩,⟨0,3,28,0⟩,⟨0,3,26,10⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group0 : ∀ v ∈ keys0, Realizes 19 (shape 19 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case0, (List.forall_mem_cons.mpr ⟨case1, (List.forall_mem_cons.mpr ⟨case2, (List.forall_mem_cons.mpr ⟨case3, (List.forall_mem_cons.mpr ⟨case4, (List.forall_mem_cons.mpr ⟨case5, (List.forall_mem_cons.mpr ⟨case6, (List.forall_mem_cons.mpr ⟨case7, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words8 : { ws : List ℕ // verify 19 ⟨0,4,26,6⟩ ws = true } :=
  ⟨[597357,77837,305234,38472,15746410,8602754,5604425,14851497,6338639,
   8788201,13734094,17083968,17112131,9848230,4201039,8621424,15774225,6660202,
   13664720,1624583,16026821,11683948,18059299,10917377,8947882,8857989,10633280,
   14823855,13082066,3155502,514856072,285848466280927996536983976], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case8 : Realizes 19 (shape 19 0 4 26 6) :=
  verify_sound 19 ⟨0,4,26,6⟩ words8.val words8.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words9 : { ws : List ℕ // verify 19 ⟨0,4,25,11⟩ ws = true } :=
  ⟨[77006,401479,247823,334994,19285441,16848113,9880615,16196930,10993969,
   6630572,13083908,2698752,14926403,10759652,11579726,18421995,5442561,3187213,
   3541129,14090410,7442624,1480202,12587369,301325,3709346,14131660,2134185,
   3426768,3654917,6277490415245359,4154475113038550888130781194], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case9 : Realizes 19 (shape 19 0 4 25 11) :=
  verify_sound 19 ⟨0,4,25,11⟩ words9.val words9.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words10 : { ws : List ℕ // verify 19 ⟨0,5,25,7⟩ ws = true } :=
  ⟨[66058,83435,200874,408720,236018,1456208,17048625,10534188,3753325,
   5505390,4561426,14226736,2687461,17991015,433265,16157063,9671787,1288646,
   14823597,18089097,305574,401828,4475242,11806832,4307234,7604718,3197248,
   15833264,8866182,6589841,488014919,1799151433744152466413726880], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case10 : Realizes 19 (shape 19 0 5 25 7) :=
  verify_sound 19 ⟨0,5,25,7⟩ words10.val words10.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words11 : { ws : List ℕ // verify 19 ⟨0,5,24,12⟩ ws = true } :=
  ⟨[501829,564237,466953,492738,200206,12063105,205347,11642418,17900715,
   372943,7836078,13177031,9941330,2524626,11800682,4663554,7439920,406832,
   18159790,17372710,7784936,11612685,9804353,10726529,141829,18884903,18227311,
   5356013,2138279,123022240761680172,11389674298142683007765515848], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case11 : Realizes 19 (shape 19 0 5 24 12) :=
  verify_sound 19 ⟨0,5,24,12⟩ words11.val words11.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words12 : { ws : List ℕ // verify 19 ⟨0,6,24,8⟩ ws = true } :=
  ⟨[524850,163986,275467,335313,180674,570563,13014208,7710285,13700267,
   19250438,15107240,16884779,15774022,16843206,8525874,7473408,16139783,1517095,
   8730113,19345703,9521488,1125521,9780328,6690018,18199055,5744036,11862051,
   15870048,16191602,7737638,484669163845,14171071558596264658846651942], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case12 : Realizes 19 (shape 19 0 6 24 8) :=
  verify_sound 19 ⟨0,6,24,8⟩ words12.val words12.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words13 : { ws : List ℕ // verify 19 ⟨0,6,23,13⟩ ws = true } :=
  ⟨[503122,495657,561584,262729,231845,471210,9637995,2133262,3541472,
   1286640,15215858,12877992,10991046,3328194,7897446,18004082,15775756,17180736,
   7681219,1459560,11675138,17369635,10008714,12961830,17016232,4792640,13876433,
   11972741,10593441,4880196701859874992,18701567949795013819419148485], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case13 : Realizes 19 (shape 19 0 6 23 13) :=
  verify_sound 19 ⟨0,6,23,13⟩ words13.val words13.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words14 : { ws : List ℕ // verify 19 ⟨1,0,28,9⟩ ws = true } :=
  ⟨[10404,15078951,17344584,10958224,6703153,2703595,1188329,1130952,6431850,
   15797643,16132678,3644992,6404453,1491136,5472814,19016965,1578407,17080523,
   11829411,13711561,18317827,2276809,8620589,9834994,8398892,6335501,3194183,
   15281572,2101804,9154271157379,6550396045003866443013816769], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case14 : Realizes 19 (shape 19 1 0 28 9) :=
  verify_sound 19 ⟨1,0,28,9⟩ words14.val words14.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words15 : { ws : List ℕ // verify 19 ⟨1,0,27,14⟩ ws = true } :=
  ⟨[1449,10650883,15219714,2441444,16792131,5717572,1427751,3159206,19053994,
   10726673,8597646,3550217,10983948,5485033,1067280,8523207,3189197,562568,
   14986668,5771682,18029580,11615779,13864017,17368619,19440834,11675854,14157862,
   9569768,566273962015930261028,2801769966003352482358016044], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case15 : Realizes 19 (shape 19 1 0 27 14) :=
  verify_sound 19 ⟨1,0,27,14⟩ words15.val words15.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys1 : List Key := [⟨0,4,26,6⟩,⟨0,4,25,11⟩,⟨0,5,25,7⟩,⟨0,5,24,12⟩,⟨0,6,24,8⟩,⟨0,6,23,13⟩,⟨1,0,28,9⟩,⟨1,0,27,14⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group1 : ∀ v ∈ keys1, Realizes 19 (shape 19 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case8, (List.forall_mem_cons.mpr ⟨case9, (List.forall_mem_cons.mpr ⟨case10, (List.forall_mem_cons.mpr ⟨case11, (List.forall_mem_cons.mpr ⟨case12, (List.forall_mem_cons.mpr ⟨case13, (List.forall_mem_cons.mpr ⟨case14, (List.forall_mem_cons.mpr ⟨case15, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words16 : { ws : List ℕ // verify 19 ⟨1,1,29,0⟩ ws = true } :=
  ⟨[16939,71922,19435531,12814696,6851090,239662,4703277,12762528,2243085,
   503944,3680832,341225,11999756,13057226,16009505,18981380,9546001,2098376,
   11871693,5442993,2403566,1318384,14028265,4307521,17831212,6594733,18294851,
   5473666,5574859,5848420,7439536,4140664587709728088528429509], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case16 : Realizes 19 (shape 19 1 1 29 0) :=
  verify_sound 19 ⟨1,1,29,0⟩ words16.val words16.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words17 : { ws : List ℕ // verify 19 ⟨1,1,27,10⟩ ws = true } :=
  ⟨[3277,438862,16812305,499234,9769486,182825,16255140,6456546,1507531,
   45123,10528165,11674121,1475119,14232100,8751555,5489071,9518354,5545296,
   18982016,19075175,1260067,10494187,10570214,5622275,12960967,4598017,12692913,
   14856682,375052,576469910926598,15405361032057148385378083110], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case17 : Realizes 19 (shape 19 1 1 27 10) :=
  verify_sound 19 ⟨1,1,27,10⟩ words17.val words17.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words18 : { ws : List ℕ // verify 19 ⟨1,2,27,6⟩ ws = true } :=
  ⟨[12390,44143,204335,12654960,4793809,17868098,10984710,5713161,4230701,
   8562700,19398789,9802850,2564615,16812175,6825394,11539500,8894506,8822336,
   4665776,19431464,15905867,3748007,14141763,17118210,14786642,10629355,9848164,
   5810640,13837537,18136070,7805059,2676621215528897729295264143], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case18 : Realizes 19 (shape 19 1 2 27 6) :=
  verify_sound 19 ⟨1,2,27,6⟩ words18.val words18.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words19 : { ws : List ℕ // verify 19 ⟨1,2,26,11⟩ ws = true } :=
  ⟨[7179,393389,500845,8946151,6369416,2661584,12816481,19215880,17188210,
   103566,13909446,13079878,11731362,6456625,2573449,15771875,18891209,11806113,
   1195537,11676207,8459489,8855107,11975244,5545394,8785354,4203888,6424905,
   19437057,11013199,3608666966463947,5475350591627737723800951282], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case19 : Realizes 19 (shape 19 1 2 26 11) :=
  verify_sound 19 ⟨1,2,26,11⟩ words19.val words19.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words20 : { ws : List ℕ // verify 19 ⟨1,3,26,7⟩ ws = true } :=
  ⟨[16708,496167,464402,181284,16196803,7388710,7352626,11942211,11777350,
   14690566,9874754,15057282,15995116,16073824,8860880,430290,68897,13795890,
   3279346,7519530,14718980,8571249,5583105,18352489,17014793,1160594,19147938,
   6358543,14170216,3544359,1447445581,22671446514468290693067514148], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case20 : Realizes 19 (shape 19 1 3 26 7) :=
  verify_sound 19 ⟨1,3,26,7⟩ words20.val words20.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words21 : { ws : List ℕ // verify 19 ⟨1,3,25,12⟩ ws = true } :=
  ⟨[17516,7473,148897,166281,527564,16818602,35077,4408850,4725224,
   2110704,7387432,16321870,11716622,12943684,5779491,14794096,1381807,10558607,
   3385545,8797419,17083944,199012,13733961,9583146,15910473,14032322,7938245,
   13046834,10859730,540546800104441378,6666319534404068872616919460], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case21 : Realizes 19 (shape 19 1 3 25 12) :=
  verify_sound 19 ⟨1,3,25,12⟩ words21.val words21.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words22 : { ws : List ℕ // verify 19 ⟨1,4,25,8⟩ ws = true } :=
  ⟨[5194,201152,504064,494738,306241,2240681,9782376,18296871,7617680,
   9569824,18418896,8820978,11539722,4462912,5846416,10000559,14197102,10952173,
   5702983,7704073,1415744,13929936,10888655,3478060,12657170,12126704,7423341,
   1146960,5381229,12780960,483401241650,9960988086064289504853304526], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case22 : Realizes 19 (shape 19 1 4 25 8) :=
  verify_sound 19 ⟨1,4,25,8⟩ words22.val words22.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words23 : { ws : List ℕ // verify 19 ⟨1,4,24,13⟩ ws = true } :=
  ⟨[13356,75886,140305,328036,462929,143528,17048995,14990891,7479393,
   34990,15906311,7776620,8946987,3352133,2458828,3649991,15873490,16074320,
   10788396,1518084,19139040,7412298,11960528,8781985,2213385,6735018,5480902,
   2690064,14232783,12794946960697373255,10292270443225702361993543757], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case23 : Realizes 19 (shape 19 1 4 24 13) :=
  verify_sound 19 ⟨1,4,24,13⟩ words23.val words23.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys2 : List Key := [⟨1,1,29,0⟩,⟨1,1,27,10⟩,⟨1,2,27,6⟩,⟨1,2,26,11⟩,⟨1,3,26,7⟩,⟨1,3,25,12⟩,⟨1,4,25,8⟩,⟨1,4,24,13⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group2 : ∀ v ∈ keys2, Realizes 19 (shape 19 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case16, (List.forall_mem_cons.mpr ⟨case17, (List.forall_mem_cons.mpr ⟨case18, (List.forall_mem_cons.mpr ⟨case19, (List.forall_mem_cons.mpr ⟨case20, (List.forall_mem_cons.mpr ⟨case21, (List.forall_mem_cons.mpr ⟨case22, (List.forall_mem_cons.mpr ⟨case23, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words24 : { ws : List ℕ // verify 19 ⟨1,5,24,9⟩ ws = true } :=
  ⟨[5571,230897,558157,601510,82473,229674,7479858,4685933,1223080,
   16057635,5318855,6466946,6700612,206288,4671873,2196896,11777192,4761707,
   17109010,6654190,13151749,8857984,14713009,11549161,10860936,8458755,3286194,
   8602031,2596146,13108813,16717199941936,6359305688678323949386532207], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case24 : Realizes 19 (shape 19 1 5 24 9) :=
  verify_sound 19 ⟨1,5,24,9⟩ words24.val words24.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words25 : { ws : List ℕ // verify 19 ⟨1,5,23,14⟩ ws = true } :=
  ⟨[13905,111697,48263,243919,231784,540069,4204070,12892289,1063401,
   3647721,5583368,3520552,17076651,5753358,1580237,6296722,16979492,10855587,
   3539521,7913539,17118464,10620105,19235244,2501810,15993035,15007986,10521032,
   10556817,8961414,488123034324348192878,13894229697339451060267528657], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case25 : Realizes 19 (shape 19 1 5 23 14) :=
  verify_sound 19 ⟨1,5,23,14⟩ words25.val words25.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words26 : { ws : List ℕ // verify 19 ⟨1,6,25,0⟩ ws = true } :=
  ⟨[16673,163980,362819,71208,477583,460897,343462,18233446,8980901,
   5713234,3685682,17832466,13879435,11705798,8750090,3409103,2504209,1478769,
   9675243,8863974,7473674,4506863,15794469,2148777,3555687,12601545,4456945,
   15247524,6423884,12943784,15109418,5767393,6306296919231073558763805766], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case26 : Realizes 19 (shape 19 1 6 25 0) :=
  verify_sound 19 ⟨1,6,25,0⟩ words26.val words26.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words27 : { ws : List ℕ // verify 19 ⟨1,6,23,10⟩ ws = true } :=
  ⟨[16721,474212,281133,437765,181734,368832,241838,17209426,5322947,
   1618130,10895651,15968552,2195624,17270114,8428039,19239079,15877413,14108961,
   2532577,231922,11080200,9447558,1164748,11841646,15204489,13646159,4430146,
   14036195,17891720,12091429,439086590503346,591254613588225767239058888], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case27 : Realizes 19 (shape 19 1 6 23 10) :=
  verify_sound 19 ⟨1,6,23,10⟩ words27.val words27.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words28 : { ws : List ℕ // verify 19 ⟨2,0,28,6⟩ ws = true } :=
  ⟨[17730,417,18190380,2572518,13045763,4272650,3581316,7604714,9447783,
   4632133,14158407,6569105,5814858,6458721,368786,17834290,17086660,18917667,
   16098477,8782026,18101315,5616208,1327655,13027814,18127375,15893959,7505955,
   15021251,2474025,15184096,5709935,1829264219312910757578258865], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case28 : Realizes 19 (shape 19 2 0 28 6) :=
  verify_sound 19 ⟨2,0,28,6⟩ words28.val words28.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words29 : { ws : List ℕ // verify 19 ⟨2,0,27,11⟩ ws = true } :=
  ⟨[17763,8678,14193988,460048,6424081,7548973,3736868,13926659,16058924,
   14818866,14753125,3649104,17172518,10951856,16262497,19041312,7743016,4568520,
   82053,3225164,11608384,7850112,13839752,2601990,10917353,1224849,10731980,
   2395333,11085251,17388303183882784,22365714946688626674221917352], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case29 : Realizes 19 (shape 19 2 0 27 11) :=
  verify_sound 19 ⟨2,0,27,11⟩ words29.val words29.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words30 : { ws : List ℕ // verify 19 ⟨2,1,27,7⟩ ws = true } :=
  ⟨[17576,15497,46374,14746145,4459693,468068,5442602,7805328,15047813,
   3475872,11877609,19310736,17341867,3608651,17908050,19281163,7351457,4793729,
   8863111,9977265,10961318,509992,297074,5327308,15800840,8793222,11054121,
   527910,7676485,12588529,2553518561,5626835998696711291171537228], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case30 : Realizes 19 (shape 19 2 1 27 7) :=
  verify_sound 19 ⟨2,1,27,7⟩ words30.val words30.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words31 : { ws : List ℕ // verify 19 ⟨2,1,26,12⟩ ws = true } :=
  ⟨[1187,17633,214541,3354641,4233586,7438790,2108552,1352172,6626754,
   19185834,16056497,18089028,7775400,6588580,3618274,13149412,7832992,11845128,
   7944715,3516496,1411472,6816325,11014577,3753417,10897677,5752903,4308160,
   12003596,13020654,324544364822968458,1628917206385995724794139104], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case31 : Realizes 19 (shape 19 2 1 26 12) :=
  verify_sound 19 ⟨2,1,26,12⟩ words31.val words31.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys3 : List Key := [⟨1,5,24,9⟩,⟨1,5,23,14⟩,⟨1,6,25,0⟩,⟨1,6,23,10⟩,⟨2,0,28,6⟩,⟨2,0,27,11⟩,⟨2,1,27,7⟩,⟨2,1,26,12⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group3 : ∀ v ∈ keys3, Realizes 19 (shape 19 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case24, (List.forall_mem_cons.mpr ⟨case25, (List.forall_mem_cons.mpr ⟨case26, (List.forall_mem_cons.mpr ⟨case27, (List.forall_mem_cons.mpr ⟨case28, (List.forall_mem_cons.mpr ⟨case29, (List.forall_mem_cons.mpr ⟨case30, (List.forall_mem_cons.mpr ⟨case31, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words32 : { ws : List ℕ // verify 19 ⟨2,2,26,8⟩ ws = true } :=
  ⟨[7363,17614,374150,233516,13671694,9455729,3647728,15042947,6827234,
   19318154,16094225,1117327,14746031,1617296,5324942,10953969,9865712,19041583,
   19267842,18364658,3426497,5573647,5472617,17991012,4270501,10854537,19407169,
   14156102,8695949,6554628,628345814414,14318914284910178776111357347], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case32 : Realizes 19 (shape 19 2 2 26 8) :=
  verify_sound 19 ⟨2,2,26,8⟩ words32.val words32.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words33 : { ws : List ℕ // verify 19 ⟨2,2,25,13⟩ ws = true } :=
  ⟨[5611,7273,366755,536108,14040288,2331984,17018949,2311400,4473377,
   17287328,19446052,1053224,3359016,7482638,1114601,2404462,19169602,18319786,
   13810145,10864846,18923662,19211821,3479853,8830284,1260677,18975072,268718,
   12717099,15047724,13842079822300843557,17382215651027593730266968656], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case33 : Realizes 19 (shape 19 2 2 25 13) :=
  verify_sound 19 ⟨2,2,25,13⟩ words33.val words33.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words34 : { ws : List ℕ // verify 19 ⟨2,3,25,9⟩ ws = true } :=
  ⟨[13826,16676,274625,525864,14632,3459208,6367720,14953968,13912128,
   15827273,9485861,11609485,1158604,5652498,7783536,7550097,14717162,1226178,
   19112975,1651815,17156197,13154500,18027786,4275403,6309394,10853380,7508460,
   12588099,14137450,9644075,16030266372167,17489775785554150068767170021], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case34 : Realizes 19 (shape 19 2 3 25 9) :=
  verify_sound 19 ⟨2,3,25,9⟩ words34.val words34.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words35 : { ws : List ℕ // verify 19 ⟨2,3,24,14⟩ ws = true } :=
  ⟨[4110,4433,467329,530472,508485,11867538,4631105,16171172,5540241,
   1557517,7815240,18101419,4499464,19342536,16880721,19085421,7444877,16131115,
   7638156,239881,15011077,16057411,17925138,17181792,4275435,16328038,6849762,
   12065997,2458094,643774371688250673577,18892428671279210014261282313], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case35 : Realizes 19 (shape 19 2 3 24 14) :=
  verify_sound 19 ⟨2,3,24,14⟩ words35.val words35.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words36 : { ws : List ℕ // verify 19 ⟨2,4,26,0⟩ ws = true } :=
  ⟨[16837,8643,329763,269793,407632,410691,15895970,17933318,7864389,
   1486417,7739499,4787688,466340,9942593,19203278,11797071,11544740,6654344,
   1278446,10787952,16910918,165009,12104705,18003343,12918341,10629419,10962440,
   17212559,9607310,8690001,2372807,19279369,5243453890268835759421173763], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case36 : Realizes 19 (shape 19 2 4 26 0) :=
  verify_sound 19 ⟨2,4,26,0⟩ words36.val words36.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words37 : { ws : List ℕ // verify 19 ⟨2,4,24,10⟩ ws = true } :=
  ⟨[8356,12648,246220,535785,66830,247905,17170504,10695791,13909220,
   4588905,18336165,12038477,17959342,15044128,14166095,16827712,5291302,11603153,
   16975299,176338,13184329,235876,2279465,11085063,3479008,12664995,16270916,
   18069673,8389766,14988294,636116033349774,19965750333170026049046988050], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case37 : Realizes 19 (shape 19 2 4 24 10) :=
  verify_sound 19 ⟨2,4,24,10⟩ words37.val words37.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words38 : { ws : List ℕ // verify 19 ⟨2,5,24,6⟩ ws = true } :=
  ⟨[11814,17893,173450,343427,263747,296112,238736,5249422,17935628,
   9813442,13700263,17965520,1058896,6728776,1156522,1121646,7620906,16264194,
   19333232,18944207,6521378,7486513,14032337,8556557,398546,14099939,4656353,
   13177168,19051659,10683787,16173384,218112553,21750351446520648107636660682], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case38 : Realizes 19 (shape 19 2 5 24 6) :=
  verify_sound 19 ⟨2,5,24,6⟩ words38.val words38.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words39 : { ws : List ℕ // verify 19 ⟨2,5,23,11⟩ ws = true } :=
  ⟨[139,17505,339213,375202,180593,604423,113836,1193170,8956428,
   3621002,7480582,397514,10521103,2378127,7409221,5245059,13796547,7387435,
   13638017,18351122,2571820,18064706,5550314,14850528,16328237,246051,19013648,
   9874594,12950062,10949096,18235923714376963,16722056181450571950472644940], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case39 : Realizes 19 (shape 19 2 5 23 11) :=
  verify_sound 19 ⟨2,5,23,11⟩ words39.val words39.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys4 : List Key := [⟨2,2,26,8⟩,⟨2,2,25,13⟩,⟨2,3,25,9⟩,⟨2,3,24,14⟩,⟨2,4,26,0⟩,⟨2,4,24,10⟩,⟨2,5,24,6⟩,⟨2,5,23,11⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group4 : ∀ v ∈ keys4, Realizes 19 (shape 19 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case32, (List.forall_mem_cons.mpr ⟨case33, (List.forall_mem_cons.mpr ⟨case34, (List.forall_mem_cons.mpr ⟨case35, (List.forall_mem_cons.mpr ⟨case36, (List.forall_mem_cons.mpr ⟨case37, (List.forall_mem_cons.mpr ⟨case38, (List.forall_mem_cons.mpr ⟨case39, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words40 : { ws : List ℕ // verify 19 ⟨2,6,23,7⟩ ws = true } :=
  ⟨[3528,3373,105762,17473,182758,149836,528434,177536,14158859,
   5588418,7783682,7716008,15058022,9802186,7476684,12652553,16843239,3650098,
   11735458,10849423,8701099,6601282,10625613,12629000,5292396,8717805,599216,
   1257993,15179975,17286378,19105318,6453036496,4200225360395310632827027685], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case40 : Realizes 19 (shape 19 2 6 23 7) :=
  verify_sound 19 ⟨2,6,23,7⟩ words40.val words40.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words41 : { ws : List ℕ // verify 19 ⟨2,6,22,12⟩ ws = true } :=
  ⟨[6240,18848,48466,213538,594284,528416,366818,265737,10501185,
   3195115,4751528,13777001,4495939,10765700,5553552,17107087,14758121,2208165,
   15113344,5612110,2633289,263595,1286603,16204038,15961425,18065586,12031529,
   10929193,12747982,8792269,92865973403687296,17731964475142979822470309249], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case41 : Realizes 19 (shape 19 2 6 22 12) :=
  verify_sound 19 ⟨2,6,22,12⟩ words41.val words41.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words42 : { ws : List ℕ // verify 19 ⟨3,0,27,8⟩ ws = true } :=
  ⟨[16818,5553,10448,2660577,18352459,4752775,10786883,16073729,14924971,
   9586947,19083687,13049866,15827177,15008882,18328995,205292,307758,10038504,
   5516417,4458990,14977200,18916879,17011915,9810501,14782469,2244000,19206656,
   3671462,13911266,4630700,420947102051,587695086139051571280263211], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case42 : Realizes 19 (shape 19 3 0 27 8) :=
  verify_sound 19 ⟨3,0,27,8⟩ words42.val words42.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words43 : { ws : List ℕ // verify 19 ⟨3,0,26,13⟩ ws = true } :=
  ⟨[8288,9231,17995,3687563,14106666,10009665,12953041,2635110,15051304,
   16948234,3481668,8554055,4375788,1284109,2466092,16062504,15902219,19380240,
   17929538,12594223,1189454,19020170,9680454,5671366,13172771,7672335,7456930,
   3360169,14030984,75935723456831877,17538170651625823786544728362], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case43 : Realizes 19 (shape 19 3 0 26 13) :=
  verify_sound 19 ⟨3,0,26,13⟩ words43.val words43.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words44 : { ws : List ℕ // verify 19 ⟨3,1,26,9⟩ ws = true } :=
  ⟨[2241,14861,2568,309507,1348672,15179911,10718765,19345921,1189969,
   1455683,8789037,13799904,4500753,4305262,5784771,16987207,11028547,7912488,
   10789030,14861894,13091106,16166441,11646980,6790432,4789580,17834572,3579232,
   10852576,16094250,12762688,17972771497156,13673605370107708161998722290], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case44 : Realizes 19 (shape 19 3 1 26 9) :=
  verify_sound 19 ⟨3,1,26,9⟩ words44.val words44.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words45 : { ws : List ℕ // verify 19 ⟨3,1,25,14⟩ ws = true } :=
  ⟨[5137,4304,9312,558290,18032939,8795470,13942021,7706121,1152141,
   1283656,15183113,11962755,10626626,7675968,11051151,15253741,3229165,2594985,
   12616167,18886083,4303218,1381456,3684423,19382541,11679756,15775948,1120484,
   17189184,13153481,130424534874298335590,21338076081358477276135631913], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case45 : Realizes 19 (shape 19 3 1 25 14) :=
  verify_sound 19 ⟨3,1,25,14⟩ words45.val words45.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words46 : { ws : List ℕ // verify 19 ⟨3,2,27,0⟩ ws = true } :=
  ⟨[1033,3241,8590,402890,564562,14191116,6375459,16991268,11928743,
   9961642,8926433,19402112,1412518,17153070,5753126,7357826,6892684,7938222,
   17975759,4208719,7617732,5845232,2425253,15837440,17278506,13928586,1478754,
   11877806,6556683,9802888,12099661,3717319,17469479072419897298584575268], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case46 : Realizes 19 (shape 19 3 2 27 0) :=
  verify_sound 19 ⟨3,2,27,0⟩ words46.val words46.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words47 : { ws : List ℕ // verify 19 ⟨3,2,25,10⟩ ws = true } :=
  ⟨[12352,14663,5224,470598,475232,6732265,13975843,3227022,14812561,
   7615493,6435137,2622030,17048646,2425383,7784619,16074824,12110307,17280204,
   19173857,8722674,202119,5800969,6564899,5292452,7489923,7652769,18092386,
   2539044,9814186,17337668,192426757522733,22910927614174405764484169859], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case47 : Realizes 19 (shape 19 3 2 25 10) :=
  verify_sound 19 ⟨3,2,25,10⟩ words47.val words47.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys5 : List Key := [⟨2,6,23,7⟩,⟨2,6,22,12⟩,⟨3,0,27,8⟩,⟨3,0,26,13⟩,⟨3,1,26,9⟩,⟨3,1,25,14⟩,⟨3,2,27,0⟩,⟨3,2,25,10⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group5 : ∀ v ∈ keys5, Realizes 19 (shape 19 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case40, (List.forall_mem_cons.mpr ⟨case41, (List.forall_mem_cons.mpr ⟨case42, (List.forall_mem_cons.mpr ⟨case43, (List.forall_mem_cons.mpr ⟨case44, (List.forall_mem_cons.mpr ⟨case45, (List.forall_mem_cons.mpr ⟨case46, (List.forall_mem_cons.mpr ⟨case47, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words48 : { ws : List ℕ // verify 19 ⟨3,3,25,6⟩ ws = true } :=
  ⟨[1570,17888,9457,561678,599377,434345,1638831,3311985,10981384,
   9962723,7550098,213541,11015662,14975046,8855024,18099500,1190062,17380588,
   11731978,4270281,5616961,4468846,367939,13736514,2501767,472236,19143054,
   1412684,15810988,17012299,9478255,70392296,11459426845914118786617159106], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case48 : Realizes 19 (shape 19 3 3 25 6) :=
  verify_sound 19 ⟨3,3,25,6⟩ words48.val words48.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words49 : { ws : List ℕ // verify 19 ⟨3,3,24,11⟩ ws = true } :=
  ⟨[7216,10531,16466,430664,173323,274944,12067281,10728017,6432171,
   6588465,5704721,1196521,3549265,12959268,15969349,19343779,12139905,6724738,
   7454917,13798766,13644226,3291336,5572068,17236554,1220736,9836875,2335759,
   182310,18103751,14042416,368784253197570,13626047408766838555457659204], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case49 : Realizes 19 (shape 19 3 3 24 11) :=
  verify_sound 19 ⟨3,3,24,11⟩ words49.val words49.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words50 : { ws : List ℕ // verify 19 ⟨3,4,24,7⟩ ws = true } :=
  ⟨[7629,15886,12772,342089,38179,435586,406570,19153191,7389603,
   13967377,5449828,2366853,6755440,4409376,18165234,15058312,181356,2595376,
   17864975,3156207,2699622,11678729,16916907,14686449,1540683,7869794,18126946,
   1517124,12617870,10991184,8687941,5976108039,21356032522439168654819044580], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case50 : Realizes 19 (shape 19 3 4 24 7) :=
  verify_sound 19 ⟨3,4,24,7⟩ words50.val words50.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words51 : { ws : List ℕ // verify 19 ⟨3,4,23,12⟩ ws = true } :=
  ⟨[17537,458,3428,571875,235790,339235,70951,4639056,18103698,
   16790914,11567281,13149664,2304493,9715822,4692487,13931088,13866438,2661961,
   15773905,4457026,19249576,12059906,5508146,16952718,7742467,9645552,12686762,
   4654314,2136192,5286156,363075610707347653,10174550003836223983794292139], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case51 : Realizes 19 (shape 19 3 4 23 12) :=
  verify_sound 19 ⟨3,4,23,12⟩ words51.val words51.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words52 : { ws : List ℕ // verify 19 ⟨3,5,23,8⟩ ws = true } :=
  ⟨[9601,1472,15552,595456,201289,563713,104523,4273,15058024,
   11710790,12850415,373831,13968452,12816941,7866537,16023874,11846186,7617958,
   16329866,2110988,10750064,1191944,10655779,3323140,17373647,14826533,2569793,
   9866737,18106476,18428359,7944715,118454529289,16367653141244426923786979649], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case52 : Realizes 19 (shape 19 3 5 23 8) :=
  verify_sound 19 ⟨3,5,23,8⟩ words52.val words52.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words53 : { ws : List ℕ // verify 19 ⟨3,5,22,13⟩ ws = true } :=
  ⟨[8203,108,8713,239137,561168,47171,366989,403535,1482895,
   7916008,7805091,19412070,9575584,10917223,343234,17175586,17138819,499089,
   1353906,9616910,13773154,8585458,19252482,15115377,11085283,4272718,8556899,
   6332753,5713968,16161102,13124704728917362702,4425878993837052193931407630], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case53 : Realizes 19 (shape 19 3 5 22 13) :=
  verify_sound 19 ⟨3,5,22,13⟩ words53.val words53.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words54 : { ws : List ℕ // verify 19 ⟨3,6,22,9⟩ ws = true } :=
  ⟨[14883,12558,11591,277575,397322,370257,437257,5324,299365,
   16139593,2303373,3557857,7864900,12125411,1490026,1588777,15122697,18948656,
   2661776,4401615,3342565,45410,8815141,10918256,2556170,19072174,12033473,
   4311277,5317741,14819536,19042344,7185551070543,10346222452638679027228523523], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case54 : Realizes 19 (shape 19 3 6 22 9) :=
  verify_sound 19 ⟨3,6,22,9⟩ words54.val words54.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words55 : { ws : List ℕ // verify 19 ⟨3,6,21,14⟩ ws = true } :=
  ⟨[10246,1347,9796,508353,74319,79041,308358,148782,331890,
   13148196,12633669,7809536,18057424,10882479,5683554,14222705,13180064,17901861,
   7373228,82027,15841288,15243624,9936289,2239980,17013196,19248400,4461664,
   12949001,8600746,9706594,270198121061426874377,15168745518647297301852654150], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case55 : Realizes 19 (shape 19 3 6 21 14) :=
  verify_sound 19 ⟨3,6,21,14⟩ words55.val words55.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys6 : List Key := [⟨3,3,25,6⟩,⟨3,3,24,11⟩,⟨3,4,24,7⟩,⟨3,4,23,12⟩,⟨3,5,23,8⟩,⟨3,5,22,13⟩,⟨3,6,22,9⟩,⟨3,6,21,14⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group6 : ∀ v ∈ keys6, Realizes 19 (shape 19 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case48, (List.forall_mem_cons.mpr ⟨case49, (List.forall_mem_cons.mpr ⟨case50, (List.forall_mem_cons.mpr ⟨case51, (List.forall_mem_cons.mpr ⟨case52, (List.forall_mem_cons.mpr ⟨case53, (List.forall_mem_cons.mpr ⟨case54, (List.forall_mem_cons.mpr ⟨case55, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def catalogue : List Key := keys0 ++ (keys1 ++ (keys2 ++ (keys3 ++ (keys4 ++ (keys5 ++ (keys6))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive : keys 19 = catalogue := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem realize {v : Key} (h : v ∈ keys 19) : Realizes 19 (shape 19 v.t v.f v.p v.k) := by
  rw [exhaustive] at h
  simp only [catalogue,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h
  · exact group0 _ h
  · exact group1 _ h
  · exact group2 _ h
  · exact group3 _ h
  · exact group4 _ h
  · exact group5 _ h
  · exact group6 _ h

end BHP.SmallishVerifier.Order19
end

/- SmallishOrder20 -/
section
namespace BHP.SmallishVerifier.Order20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words0 : { ws : List ℕ // verify 20 ⟨0,0,32,0⟩ ws = true } :=
  ⟨[7504964,9027941,20498787,5670259,14978092,2569802,4759885,18911438,19048032,
   3150322,11607055,18267361,3423280,3383665,5812802,7706640,563593,15943921,
   13215944,9797901,398530,7800429,20002308,478693,10952784,13084962,19185924,
   6828397,11057260,4490435,14821552,3646698,292322424893960110936638923987], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case0 : Realizes 20 (shape 20 0 0 32 0) :=
  verify_sound 20 ⟨0,0,32,0⟩ words0.val words0.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words1 : { ws : List ℕ // verify 20 ⟨0,0,30,10⟩ ws = true } :=
  ⟨[12035153,20298057,13929924,6830700,6390242,20031526,8819726,10618381,2501732,
   19104869,3745229,8791206,7454789,7910409,20256770,17957385,12624110,12763729,
   19236008,11715780,1616462,18950636,8467690,17177619,333297,20423021,11746880,
   13673615,17026308,4439148,55196851380787,81066121725847749582493263207], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case1 : Realizes 20 (shape 20 0 0 30 10) :=
  verify_sound 20 ⟨0,0,30,10⟩ words1.val words1.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words2 : { ws : List ℕ // verify 20 ⟨0,0,29,15⟩ ws = true } :=
  ⟨[8566819,7876878,16097414,17207666,10794085,10919409,20322765,18189619,15302732,
   428335,15041712,10008688,4825321,17123874,6598883,15894728,19090504,10733619,
   20428135,9802944,2331169,16785446,19333251,18230792,19270991,7350661,1182192,
   3151281,4797482,14725620470636063246625,719608646143534450631887946082], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case2 : Realizes 20 (shape 20 0 0 29 15) :=
  verify_sound 20 ⟨0,0,29,15⟩ words2.val words2.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words3 : { ws : List ℕ // verify 20 ⟨0,1,30,6⟩ ws = true } :=
  ⟨[172653,601282,17141036,11964423,7518728,5587553,7880259,4469074,4506018,
   11844753,14197070,10004705,17372356,1607954,20250918,3193075,6557138,2601072,
   8817856,2562473,10629353,6332906,12668210,2339882,2280907,5815660,7943183,
   4243467,4829742,3163343,20288625,46596271,682263724640945317267326207058], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case3 : Realizes 20 (shape 20 0 1 30 6) :=
  verify_sound 20 ⟨0,1,30,6⟩ words3.val words3.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words4 : { ws : List ℕ // verify 20 ⟨0,1,29,11⟩ ws = true } :=
  ⟨[82341,11715810,11945000,10893513,11024679,9865264,6931872,19971246,15733097,
   15047825,3415051,9831570,6736258,4490607,16923208,5354738,5279104,3685766,
   3390890,20062210,2409960,1261938,14796362,10569925,17895816,7974318,3446163,
   6801418,20195469,15827475,18211226398533671,11889146073390770273830181233], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case4 : Realizes 20 (shape 20 0 1 29 11) :=
  verify_sound 20 ⟨0,1,29,11⟩ words4.val words4.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words5 : { ws : List ℕ // verify 20 ⟨0,2,29,7⟩ ws = true } :=
  ⟨[243722,634958,8785040,13705680,8820231,19044864,13973554,12590570,7375404,
   15810854,13075568,11121666,9678085,6343854,13941931,16368843,10064066,16297552,
   20284752,9483378,2237451,13773382,5576961,17871428,18157032,3412211,19350695,
   2695187,11941993,3354763,18135168,14462127345,648000222361440829493328034945], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case5 : Realizes 20 (shape 20 0 2 29 7) :=
  verify_sound 20 ⟨0,2,29,7⟩ words5.val words5.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words6 : { ws : List ℕ // verify 20 ⟨0,2,28,12⟩ ws = true } :=
  ⟨[146819,460391,2327886,471376,7713379,13146160,5575239,2654322,12068228,
   607401,19252649,12587302,3707120,1129801,347595,6307248,6769139,12829970,
   5604482,2117162,8572207,10724808,13901283,180845,20298946,8498594,4457968,
   6719045,10916035,17051822,183840929955101217,732952423461756642241012870346], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case6 : Realizes 20 (shape 20 0 2 28 12) :=
  verify_sound 20 ⟨0,2,28,12⟩ words6.val words6.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words7 : { ws : List ℕ // verify 20 ⟨0,3,28,8⟩ ws = true } :=
  ⟨[144975,526344,196915,5702024,3447240,4731435,11699788,1248871,12138631,
   20423856,19147781,6368357,19183658,5642727,17107207,17253857,15894988,6555245,
   5802378,9875052,17139245,14131328,17833427,11836495,4240721,15840490,626896,
   18944112,3543338,8817258,18980390,618825614641,570907078245023010905976350923], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case7 : Realizes 20 (shape 20 0 3 28 8) :=
  verify_sound 20 ⟨0,3,28,8⟩ words7.val words7.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys0 : List Key := [⟨0,0,32,0⟩,⟨0,0,30,10⟩,⟨0,0,29,15⟩,⟨0,1,30,6⟩,⟨0,1,29,11⟩,⟨0,2,29,7⟩,⟨0,2,28,12⟩,⟨0,3,28,8⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group0 : ∀ v ∈ keys0, Realizes 20 (shape 20 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case0, (List.forall_mem_cons.mpr ⟨case1, (List.forall_mem_cons.mpr ⟨case2, (List.forall_mem_cons.mpr ⟨case3, (List.forall_mem_cons.mpr ⟨case4, (List.forall_mem_cons.mpr ⟨case5, (List.forall_mem_cons.mpr ⟨case6, (List.forall_mem_cons.mpr ⟨case7, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words8 : { ws : List ℕ // verify 20 ⟨0,3,27,13⟩ ws = true } :=
  ⟨[565410,575661,49485,12621296,20456526,11927780,19240234,6666643,18318947,
   16894027,3383812,4500749,16787494,20416768,10989669,7510409,14007302,14229539,
   10557998,12164672,1127881,14861606,73197,13944979,564579,15282435,5874128,
   4752966,10883560,14720324,8649304147304468012,685946439584551335022962151467], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case8 : Realizes 20 (shape 20 0 3 27 13) :=
  verify_sound 20 ⟨0,3,27,13⟩ words8.val words8.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words9 : { ws : List ℕ // verify 20 ⟨0,4,27,9⟩ ws = true } :=
  ⟨[460210,299215,38984,602151,13121802,11121095,1127652,18163059,11816368,
   18950149,431304,6653037,12685894,17403973,12110087,17943055,18092038,2471369,
   17868162,8782373,15961413,5618803,4766060,11649074,16165331,18256393,534671,
   3605097,301671,7406153,1552613,17870467836386,126897973111751563203228143968], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case9 : Realizes 20 (shape 20 0 4 27 9) :=
  verify_sound 20 ⟨0,4,27,9⟩ words9.val words9.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words10 : { ws : List ℕ // verify 20 ⟨0,4,26,14⟩ ws = true } :=
  ⟨[529505,563586,139379,305604,9877746,5743726,5554315,8793134,9519686,
   8407399,5639661,2426344,7483859,6457824,13206666,11960713,11545072,1483271,
   79059,14893681,2731201,3684938,314791,14764192,12096067,16299108,1608937,
   8560107,10698129,10765901,316334158582839787859,119511321720082786947404727558], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case10 : Realizes 20 (shape 20 0 4 26 14) :=
  verify_sound 20 ⟨0,4,26,14⟩ words10.val words10.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words11 : { ws : List ℕ // verify 20 ⟨0,5,28,0⟩ ws = true } :=
  ⟨[170450,2290,134451,509088,495042,16063507,8736175,6407497,7964164,
   15026257,12624000,15319117,12686859,17868224,18199655,2241089,19079339,17384870,
   4501706,14829680,13811047,8859244,8487213,17207503,2375691,11666601,7653857,
   8634769,6655601,12912069,12658151,5570835,13961409,399906940461378321336690165040], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case11 : Realizes 20 (shape 20 0 5 28 0) :=
  verify_sound 20 ⟨0,5,28,0⟩ words11.val words11.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words12 : { ws : List ℕ // verify 20 ⟨0,5,26,10⟩ ws = true } :=
  ⟨[537707,605186,214273,314721,173504,2663564,11114919,17254535,14196321,
   3354060,15801648,2573409,369778,4391457,7391567,20485444,9644556,10524232,
   4761616,2231625,13186336,13155687,19248582,8587435,10914060,19406951,4471854,
   20199587,16365797,639144,5684614,400889030872578,119123210836115023230913841486], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case12 : Realizes 20 (shape 20 0 5 26 10) :=
  verify_sound 20 ⟨0,5,26,10⟩ words12.val words12.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words13 : { ws : List ℕ // verify 20 ⟨0,5,25,15⟩ ws = true } :=
  ⟨[606696,237643,82257,397579,149728,12172361,20136113,13734373,19221545,
   8587584,3782889,5708274,18100841,10624047,3650608,3391845,17842596,14961905,
   14813234,8730925,19311618,14778571,18041219,15082701,18326849,11671666,12916000,
   13111333,10727459,13702163,15608954178101446116721,645144670288168728010104025166], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case13 : Realizes 20 (shape 20 0 5 25 15) :=
  verify_sound 20 ⟨0,5,25,15⟩ words13.val words13.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words14 : { ws : List ℕ // verify 20 ⟨0,6,26,6⟩ ws = true } :=
  ⟨[9292,470437,508946,565609,402568,6755,11550316,14718346,10980915,
   19038818,13708326,3354663,2240038,17086053,20160848,10033671,4722253,1330474,
   19282346,12132527,2101802,3289317,14958080,5620166,18432078,6796394,15304167,
   17861991,18253093,2134216,17211500,10635488,83146887,177510286709770680600020425075], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case14 : Realizes 20 (shape 20 0 6 26 6) :=
  verify_sound 20 ⟨0,6,26,6⟩ words14.val words14.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words15 : { ws : List ℕ // verify 20 ⟨0,6,25,11⟩ ws = true } :=
  ⟨[576550,46607,340231,78000,331185,593071,11798738,2602241,173298,
   7377440,4523174,472435,16923657,11744869,444460,2692430,16069779,17408128,
   15246471,12831854,1164361,14988371,16885126,17384616,13177200,6768969,10551507,
   7874819,8600942,8392049,11931111,17217302107954732,574463992397445756869648915877], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case15 : Realizes 20 (shape 20 0 6 25 11) :=
  verify_sound 20 ⟨0,6,25,11⟩ words15.val words15.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys1 : List Key := [⟨0,3,27,13⟩,⟨0,4,27,9⟩,⟨0,4,26,14⟩,⟨0,5,28,0⟩,⟨0,5,26,10⟩,⟨0,5,25,15⟩,⟨0,6,26,6⟩,⟨0,6,25,11⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group1 : ∀ v ∈ keys1, Realizes 20 (shape 20 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case8, (List.forall_mem_cons.mpr ⟨case9, (List.forall_mem_cons.mpr ⟨case10, (List.forall_mem_cons.mpr ⟨case11, (List.forall_mem_cons.mpr ⟨case12, (List.forall_mem_cons.mpr ⟨case13, (List.forall_mem_cons.mpr ⟨case14, (List.forall_mem_cons.mpr ⟨case15, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words16 : { ws : List ℕ // verify 20 ⟨0,7,25,7⟩ ws = true } :=
  ⟨[143872,637231,214436,280970,334223,341251,366638,8948294,2602218,
   4468816,10655857,19057934,17051201,2269190,4751474,1191305,12633575,2326899,
   9681026,6791219,6831465,10949744,12100610,9588133,13946081,15834629,1220175,
   5639793,337427,17248269,19303562,14789666,19342470385,420146989042222643031671645281], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case16 : Realizes 20 (shape 20 0 7 25 7) :=
  verify_sound 20 ⟨0,7,25,7⟩ words16.val words16.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words17 : { ws : List ℕ // verify 20 ⟨0,7,24,12⟩ ws = true } :=
  ⟨[492034,600075,77874,179790,569517,66081,83113,16924006,4823466,
   17282346,4637123,1396014,12601478,17965571,5356833,20495408,470183,8428850,
   13702471,3558890,2475274,20105774,18124358,9636080,14921986,6553729,3781895,
   10883526,7840115,5256560,13186155,154686171166377319,84616348486459338309065970963], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case17 : Realizes 20 (shape 20 0 7 24 12) :=
  verify_sound 20 ⟨0,7,24,12⟩ words17.val words17.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words18 : { ws : List ℕ // verify 20 ⟨1,0,30,7⟩ ws = true } :=
  ⟨[18627,8932391,6914372,11649253,9937451,1260098,10014023,8860161,540258,
   1228018,4789699,14749963,10533091,5453100,16854601,13900167,15311968,13158922,
   17249605,20298861,14127457,11042958,167463,7420964,8471731,11929888,11087976,
   16326668,20063276,2523338,6800811,17621621284,606956358402644372829780457024], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case18 : Realizes 20 (shape 20 1 0 30 7) :=
  verify_sound 20 ⟨1,0,30,7⟩ words18.val words18.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words19 : { ws : List ℕ // verify 20 ⟨1,0,29,12⟩ ws = true } :=
  ⟨[4526,8567814,17143975,18334123,5544331,20060494,3358881,16895538,12029090,
   20087337,409651,20320264,18955400,2506163,1314378,15249447,3705099,16790756,
   6893837,10593863,9678288,460841,11049007,19015981,13678786,8866279,2437216,
   4306097,20457483,20423751,271634539138393548,99363071529315067918282007908], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case19 : Realizes 20 (shape 20 1 0 29 12) :=
  verify_sound 20 ⟨1,0,29,12⟩ words19.val words19.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words20 : { ws : List ℕ // verify 20 ⟨1,1,29,8⟩ ws = true } :=
  ⟨[15401,111208,3344737,20221252,13829568,17110515,16093734,8957383,11057677,
   14226699,20259975,8716658,7902285,2104489,4232622,6664682,11779173,12717424,
   4458834,2575399,12831178,5773614,17829441,12602481,8597569,14881288,2696432,
   9831936,20003845,14141993,16256433,420911434962,213471188612357583038156654598], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case20 : Realizes 20 (shape 20 1 1 29 8) :=
  verify_sound 20 ⟨1,1,29,8⟩ words20.val words20.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words21 : { ws : List ℕ // verify 20 ⟨1,1,28,13⟩ ws = true } :=
  ⟨[3424,177612,4671563,3654054,1478923,9619694,10799108,6801454,8634578,
   18980177,12664131,2276752,9482827,401866,5439907,6659560,12174640,7383661,
   7971328,4687394,5584145,20414928,5771819,15315075,9635428,2311661,5508403,
   12957258,9510432,4229734,6027383589027546368,89526254425969767445723385440], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case21 : Realizes 20 (shape 20 1 1 28 13) :=
  verify_sound 20 ⟨1,1,28,13⟩ words21.val words21.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words22 : { ws : List ℕ // verify 20 ⟨1,2,28,9⟩ ws = true } :=
  ⟨[15952,440433,631206,132387,4822026,5441995,8865994,20492481,7781576,
   8922592,8952897,11581958,15804931,11048044,11612179,11548868,8500386,10792334,
   17866308,7977097,15963539,2729169,1484335,17141057,3197319,3741011,7342224,
   8569231,11768082,13775136,2635337,14687897420362,476811761143950113196749702504], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case22 : Realizes 20 (shape 20 1 2 28 9) :=
  verify_sound 20 ⟨1,2,28,9⟩ words22.val words22.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words23 : { ws : List ℕ // verify 20 ⟨1,2,27,14⟩ ws = true } :=
  ⟨[20003,501319,525634,19402126,14850059,12165346,3642980,11573353,18031943,
   3579051,19443212,2264307,11929060,3742186,16159784,5808649,15313030,4761874,
   13698672,20414765,5584960,9488743,8406092,4725120,18226313,19050816,2406824,
   8864235,13776945,13648198,259896509287681494464,494612939818120504410700350057], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case23 : Realizes 20 (shape 20 1 2 27 14) :=
  verify_sound 20 ⟨1,2,27,14⟩ words23.val words23.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys2 : List Key := [⟨0,7,25,7⟩,⟨0,7,24,12⟩,⟨1,0,30,7⟩,⟨1,0,29,12⟩,⟨1,1,29,8⟩,⟨1,1,28,13⟩,⟨1,2,28,9⟩,⟨1,2,27,14⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group2 : ∀ v ∈ keys2, Realizes 20 (shape 20 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case16, (List.forall_mem_cons.mpr ⟨case17, (List.forall_mem_cons.mpr ⟨case18, (List.forall_mem_cons.mpr ⟨case19, (List.forall_mem_cons.mpr ⟨case20, (List.forall_mem_cons.mpr ⟨case21, (List.forall_mem_cons.mpr ⟨case22, (List.forall_mem_cons.mpr ⟨case23, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words24 : { ws : List ℕ // verify 20 ⟨1,3,29,0⟩ ws = true } :=
  ⟨[6479,7664,202348,14866,12720738,3743146,11061705,4672880,11571491,
   14223891,16368653,1323014,15010150,10532007,181508,9805996,1644847,17024037,
   2366565,79048,2600401,14204004,12635279,19279076,9967729,16884298,10664211,
   2137705,14918659,2568516,18222507,8823856,19053579,731944160029271029647565532329], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case24 : Realizes 20 (shape 20 1 3 29 0) :=
  verify_sound 20 ⟨1,3,29,0⟩ words24.val words24.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words25 : { ws : List ℕ // verify 20 ⟨1,3,27,10⟩ ws = true } :=
  ⟨[9793,365090,464486,241139,15240199,19376679,15122642,9981066,6369824,
   5686888,10893394,5348678,10956289,1542443,10559971,8826028,1287789,12160044,
   5313031,17872904,18894224,14139712,146725,14794835,3357705,8630401,4630798,
   2342049,4463154,19306883,6669604,563372373680709,249387195406007431010809195105], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case25 : Realizes 20 (shape 20 1 3 27 10) :=
  verify_sound 20 ⟨1,3,27,10⟩ words25.val words25.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words26 : { ws : List ℕ // verify 20 ⟨1,3,26,15⟩ ws = true } :=
  ⟨[7727,493004,559680,46346,14235750,4474465,3547314,8898595,20260396,
   19276808,16887170,17090894,7705890,5318670,6295851,11816000,6793740,20354439,
   13764974,5441962,1318313,17371347,5806383,3478029,7504355,17025579,20284494,
   17273057,12586596,17971393,8640300179843622223456,334526214076794467413571679714], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case26 : Realizes 20 (shape 20 1 3 26 15) :=
  verify_sound 20 ⟨1,3,26,15⟩ words26.val words26.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words27 : { ws : List ℕ // verify 20 ⟨1,4,27,6⟩ ws = true } :=
  ⟨[8677,131297,213033,360908,526563,19015149,75152,19115529,15122599,
   5808486,8821057,7608465,13093122,2306063,4476460,9904133,17022052,14894195,
   5353522,427466,19072078,635203,4572207,10570117,5322347,15044017,13963497,
   8505898,2670180,19418400,6919619,14001479,547980655,438974726684598575926717136210], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case27 : Realizes 20 (shape 20 1 4 27 6) :=
  verify_sound 20 ⟨1,4,27,6⟩ words27.val words27.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words28 : { ws : List ℕ // verify 20 ⟨1,4,26,11⟩ ws = true } :=
  ⟨[12358,16772,313359,102707,231726,12961999,2529288,5483055,8429157,
   13741106,13964481,18951632,12094757,15114592,6603374,20201674,13050435,20005291,
   2236817,5637586,1392036,18252110,18068640,4432371,18419923,3492231,17113185,
   6405265,624103,307522,9814193,2429138480075119,475491607916384960804121028019], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case28 : Realizes 20 (shape 20 1 4 26 11) :=
  verify_sound 20 ⟨1,4,26,11⟩ words28.val words28.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words29 : { ws : List ℕ // verify 20 ⟨1,5,26,7⟩ ws = true } :=
  ⟨[11746,200161,377257,402629,592010,18890,8853922,4720049,17269106,
   16976035,9614958,12963362,17176842,13140487,14845297,5850336,4630592,17073235,
   4666945,5506375,20025935,14785952,19115112,18042031,16166022,1679907,16074023,
   12860723,20262951,8401360,108102,7480398,13027874115,287709323779198618484625413634], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case29 : Realizes 20 (shape 20 1 5 26 7) :=
  verify_sound 20 ⟨1,5,26,7⟩ words29.val words29.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words30 : { ws : List ℕ // verify 20 ⟨1,5,25,12⟩ ws = true } :=
  ⟨[14576,264385,465472,2499,405102,306764,2628201,2261217,399793,
   433446,18990148,9977029,10669325,4568111,18156594,16329157,12690863,9481290,
   20067399,5685511,15995283,19169424,8752736,19337543,8564963,4503825,1673706,
   18328737,12069265,3278224,8602802,125240365021151853,532372437994726415546915762258], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case30 : Realizes 20 (shape 20 1 5 25 12) :=
  verify_sound 20 ⟨1,5,25,12⟩ words30.val words30.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words31 : { ws : List ℕ // verify 20 ⟨1,6,25,8⟩ ws = true } :=
  ⟨[7535,6473,476162,460128,530594,106897,296529,2655371,10599844,
   18972900,7939594,3523760,640144,8432175,11111660,15768644,8407114,6734222,
   10665262,13188179,7978377,6666852,14923024,2411681,15278253,7606661,3350604,
   16264582,1474723,341284,8758483,1685072,465150776771,220758331353366158259058577513], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case31 : Realizes 20 (shape 20 1 6 25 8) :=
  verify_sound 20 ⟨1,6,25,8⟩ words31.val words31.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys3 : List Key := [⟨1,3,29,0⟩,⟨1,3,27,10⟩,⟨1,3,26,15⟩,⟨1,4,27,6⟩,⟨1,4,26,11⟩,⟨1,5,26,7⟩,⟨1,5,25,12⟩,⟨1,6,25,8⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group3 : ∀ v ∈ keys3, Realizes 20 (shape 20 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case24, (List.forall_mem_cons.mpr ⟨case25, (List.forall_mem_cons.mpr ⟨case26, (List.forall_mem_cons.mpr ⟨case27, (List.forall_mem_cons.mpr ⟨case28, (List.forall_mem_cons.mpr ⟨case29, (List.forall_mem_cons.mpr ⟨case30, (List.forall_mem_cons.mpr ⟨case31, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words32 : { ws : List ℕ // verify 20 ⟨1,6,24,13⟩ ws = true } :=
  ⟨[3218,634927,273711,468556,538659,410667,79987,6665794,311439,
   6472942,12138929,3318829,2457775,20222184,142867,20357579,18098643,12681634,
   16942285,2111655,9634385,16260451,3485832,14141962,12760303,2271729,11081984,
   7672352,2229577,2431496,1677703,7083232303518096497,174901587747106700337025231406], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case32 : Realizes 20 (shape 20 1 6 24 13) :=
  verify_sound 20 ⟨1,6,24,13⟩ words32.val words32.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words33 : { ws : List ℕ // verify 20 ⟨1,7,24,9⟩ ws = true } :=
  ⟨[12297,297139,234920,494080,138766,364864,531044,209449,19997067,
   2312205,18418017,10990189,8924453,1382755,14174351,15109363,18168047,12748082,
   7734861,15257091,8866291,6799661,6755811,10551404,14979499,3711315,7377282,
   3426474,11800583,16824325,12096626,4261073,10247288856623,63145193272129870940428765741], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case33 : Realizes 20 (shape 20 1 7 24 9) :=
  verify_sound 20 ⟨1,7,24,9⟩ words33.val words33.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words34 : { ws : List ℕ // verify 20 ⟨1,7,23,14⟩ ws = true } :=
  ⟨[11667,243907,470244,196776,590118,361808,469392,397929,16158052,
   7748690,6358637,1327397,4540457,8536179,1155152,18071566,14955890,3716274,
   14763276,18195556,12035525,11115810,12796497,3655278,20130336,13644361,4396577,
   13679618,103912,7784938,10755141,612278348543868409071,259089855695562424827952764527], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case34 : Realizes 20 (shape 20 1 7 23 14) :=
  verify_sound 20 ⟨1,7,23,14⟩ words34.val words34.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words35 : { ws : List ℕ // verify 20 ⟨2,0,29,9⟩ ws = true } :=
  ⟨[458,11681,14788813,1458481,9817262,13730976,19079249,1540627,13897002,
   3718727,16362027,7686579,6654127,13146629,10659312,6463937,2629010,11931726,
   12692746,19136713,17220771,16141315,7705041,1186818,4826186,6394131,19340545,
   2734284,19045424,11551890,9878656,8018989298767,169649137044454995558999170118], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case35 : Realizes 20 (shape 20 2 0 29 9) :=
  verify_sound 20 ⟨2,0,29,9⟩ words35.val words35.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words36 : { ws : List ℕ // verify 20 ⟨2,0,28,14⟩ ws = true } :=
  ⟨[13384,14656,1485008,2721253,2501227,10994706,3785899,2592993,18985449,
   4572396,6463938,10617095,12779753,6661581,13993161,10601608,9503141,373253,
   8756684,14258642,629200,2244945,15840786,18947558,17288483,8982961,10008618,
   1215500,3427495,17025065,670355214841817866731,241563948695197179454102783016], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case36 : Realizes 20 (shape 20 2 0 28 14) :=
  verify_sound 20 ⟨2,0,28,14⟩ words36.val words36.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words37 : { ws : List ℕ // verify 20 ⟨2,1,30,0⟩ ws = true } :=
  ⟨[16866,19597,143886,14893229,12928419,7909544,639565,20292616,18914722,
   20316705,8949072,18431145,7423187,10694946,5586530,11780227,1450317,15733101,
   1363056,13897929,13049899,6334607,4503554,3745007,19012710,15763656,10497545,
   5250499,5814347,5278726,7523794,13184559,11084142,405273344335659125634035126835], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case37 : Realizes 20 (shape 20 2 1 30 0) :=
  verify_sound 20 ⟨2,1,30,0⟩ words37.val words37.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words38 : { ws : List ℕ // verify 20 ⟨2,1,28,10⟩ ws = true } :=
  ⟨[14914,74,179755,14001704,2148840,102702,19055817,5349993,11010209,
   3454497,3546544,5509127,16064064,19016102,6795554,17244204,11743240,13714899,
   2274795,7873547,6328714,1591667,14101059,7608943,4571746,5707920,16031171,
   13186195,16977224,19940487,18233383,357756248100403,55714766767501428186071778633], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case38 : Realizes 20 (shape 20 2 1 28 10) :=
  verify_sound 20 ⟨2,1,28,10⟩ words38.val words38.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words39 : { ws : List ℕ // verify 20 ⟨2,1,27,15⟩ ws = true } :=
  ⟨[6315,18793,589954,5684618,1355888,8594922,4458861,17877164,1232291,
   20133388,15996353,12000367,9904229,20382120,14798050,2298474,19218919,17400357,
   6896769,11651328,2668684,207395,15739187,1130860,16784809,8955115,8635745,
   19413196,4535335,19997841,8859168694300943913996,126898995977885668703563319305], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case39 : Realizes 20 (shape 20 2 1 27 15) :=
  verify_sound 20 ⟨2,1,27,15⟩ words39.val words39.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys4 : List Key := [⟨1,6,24,13⟩,⟨1,7,24,9⟩,⟨1,7,23,14⟩,⟨2,0,29,9⟩,⟨2,0,28,14⟩,⟨2,1,30,0⟩,⟨2,1,28,10⟩,⟨2,1,27,15⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group4 : ∀ v ∈ keys4, Realizes 20 (shape 20 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case32, (List.forall_mem_cons.mpr ⟨case33, (List.forall_mem_cons.mpr ⟨case34, (List.forall_mem_cons.mpr ⟨case35, (List.forall_mem_cons.mpr ⟨case36, (List.forall_mem_cons.mpr ⟨case37, (List.forall_mem_cons.mpr ⟨case38, (List.forall_mem_cons.mpr ⟨case39, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words40 : { ws : List ℕ // verify 20 ⟨2,2,28,6⟩ ws = true } :=
  ⟨[7552,15941,216587,624942,19404809,4196941,1161639,19108294,3350573,
   7720425,18426951,275635,3287471,19967112,1578284,12733552,8865937,17011970,
   10979488,11966792,4509071,1360325,3521733,7685224,2295242,7810051,17895949,
   8928274,18198976,13183281,12796962,10667489,316254595,485861980663067966052445136229], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case40 : Realizes 20 (shape 20 2 2 28 6) :=
  verify_sound 20 ⟨2,2,28,6⟩ words40.val words40.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words41 : { ws : List ℕ // verify 20 ⟨2,2,27,11⟩ ws = true } :=
  ⟨[618,16397,345441,497767,16292208,19341478,7978085,4432459,5683825,
   17241480,10061252,7932075,13176239,11842754,9837603,16328130,4261254,20033896,
   18891876,1221647,19998928,4622577,17082791,180551,12161539,18296904,112964,
   10761829,9936898,19440685,197772,20634927917745552,714913448534820055612390642149], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case41 : Realizes 20 (shape 20 2 2 27 11) :=
  verify_sound 20 ⟨2,2,27,11⟩ words41.val words41.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words42 : { ws : List ℕ // verify 20 ⟨2,3,27,7⟩ ws = true } :=
  ⟨[11408,15464,306640,430177,16424,14811347,11642191,16959939,10500484,
   10072135,10734636,16130658,14746981,20253041,4832465,16860399,233545,12827057,
   6890659,10911816,18432227,11813068,15245482,11549734,19941763,16325669,1186129,
   13740610,20099597,14946598,1357170,5687559,18571761824,248099822080141475938126251170], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case42 : Realizes 20 (shape 20 2 3 27 7) :=
  verify_sound 20 ⟨2,3,27,7⟩ words42.val words42.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words43 : { ws : List ℕ // verify 20 ⟨2,3,26,12⟩ ws = true } :=
  ⟨[7587,14756,305775,117263,98465,19140209,20391344,10658854,19251439,
   4204998,2725412,10723491,11052612,7976012,6850732,14859272,11833825,2624871,
   9015681,3622310,4733315,7943185,19925478,8890402,8800715,13680837,6305842,
   6571362,17866028,534123,10890376,449635747575635120,130229326226176066302240896497], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case43 : Realizes 20 (shape 20 2 3 26 12) :=
  verify_sound 20 ⟨2,3,26,12⟩ words43.val words43.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words44 : { ws : List ℕ // verify 20 ⟨2,4,26,8⟩ ws = true } :=
  ⟨[3689,19461,394411,346533,299627,145967,14260680,19374116,14922050,
   19996204,17874276,15021586,19445222,6310147,10982500,2245068,10522048,11813991,
   11044880,4439110,17073395,9945260,12722691,14975213,10694931,6823489,11633058,
   19252236,2369829,9864706,6653553,8571175,486620118027,452003166510908540786762694032], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case44 : Realizes 20 (shape 20 2 4 26 8) :=
  verify_sound 20 ⟨2,4,26,8⟩ words44.val words44.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words45 : { ws : List ℕ // verify 20 ⟨2,4,25,13⟩ ws = true } :=
  ⟨[9650,17543,105960,42220,112944,215091,11018415,15308288,5252577,
   4494880,10881582,18257352,13706624,16133414,7770510,14094954,3320051,2433600,
   7947755,11582021,13108547,15795346,12136643,2334917,511495,12064813,2304563,
   17933931,3157261,18956426,6656256,17769564319717132752,213238021941596240118179742759], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case45 : Realizes 20 (shape 20 2 4 25 13) :=
  verify_sound 20 ⟨2,4,25,13⟩ words45.val words45.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words46 : { ws : List ℕ // verify 20 ⟨2,5,25,9⟩ ws = true } :=
  ⟨[4289,8516,71794,504362,477491,269474,275648,5589254,9651780,
   13782095,20363791,3161316,1121805,17137954,7677292,7636083,12631200,13127205,
   7942478,15937681,16795049,11645970,11714611,17903075,12892200,12092653,5846337,
   3676773,13053155,467562,8931531,14813507,15462032512273,336179721736929822013229614371], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case46 : Realizes 20 (shape 20 2 5 25 9) :=
  verify_sound 20 ⟨2,5,25,9⟩ words46.val words46.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words47 : { ws : List ℕ // verify 20 ⟨2,5,24,14⟩ ws = true } :=
  ⟨[2063,14496,368866,177297,74163,337031,52556,2628644,15939688,
   17282284,6395378,6666658,4564556,6623731,10067975,18191634,12171584,12893742,
   15976513,8856684,12946978,11075781,20458023,3573002,14158890,5293072,19407885,
   635076,12756177,15273572,12059853,566136331015272600803,295256259989432322606044055115], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case47 : Realizes 20 (shape 20 2 5 24 14) :=
  verify_sound 20 ⟨2,5,24,14⟩ words47.val words47.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys5 : List Key := [⟨2,2,28,6⟩,⟨2,2,27,11⟩,⟨2,3,27,7⟩,⟨2,3,26,12⟩,⟨2,4,26,8⟩,⟨2,4,25,13⟩,⟨2,5,25,9⟩,⟨2,5,24,14⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group5 : ∀ v ∈ keys5, Realizes 20 (shape 20 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case40, (List.forall_mem_cons.mpr ⟨case41, (List.forall_mem_cons.mpr ⟨case42, (List.forall_mem_cons.mpr ⟨case43, (List.forall_mem_cons.mpr ⟨case44, (List.forall_mem_cons.mpr ⟨case45, (List.forall_mem_cons.mpr ⟨case46, (List.forall_mem_cons.mpr ⟨case47, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words48 : { ws : List ℕ // verify 20 ⟨2,6,26,0⟩ ws = true } :=
  ⟨[12395,13650,596998,461376,577001,598224,364878,70118,13775137,
   1133998,17414411,4203859,20197379,7418017,11750785,18288896,3481829,16261293,
   18261362,2660751,6334862,11046373,3457426,8961059,11960655,15734055,16911565,
   18068555,15214819,20104321,5448850,8459777,10041587,7866379,242922198297476476818284815434], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case48 : Realizes 20 (shape 20 2 6 26 0) :=
  verify_sound 20 ⟨2,6,26,0⟩ words48.val words48.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words49 : { ws : List ℕ // verify 20 ⟨2,6,24,10⟩ ws = true } :=
  ⟨[17412,14504,597283,66121,50631,397894,263628,395623,10653185,
   13871651,4698635,14790122,20061261,18199109,19366097,3782790,3395116,20321807,
   432169,11024678,20231616,8735153,3197188,11800045,7519432,2262448,8919490,
   16909395,12930400,11736673,8405295,11839570,468400055849253,525628953084095530175162223940], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case49 : Realizes 20 (shape 20 2 6 24 10) :=
  verify_sound 20 ⟨2,6,24,10⟩ words49.val words49.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words50 : { ws : List ℕ // verify 20 ⟨2,6,23,15⟩ ws = true } :=
  ⟨[7461,563,206433,41413,492996,107941,462345,148070,11746862,
   11570447,2297416,19210445,1452274,364834,7738704,504426,16979499,8554963,
   13142512,19432772,11810252,529993,4456561,20028546,3548196,14142699,18100365,
   17367458,244038,19376427,16812269,450164138109258091877,17960068100574708877909005924], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case50 : Realizes 20 (shape 20 2 6 23 15) :=
  verify_sound 20 ⟨2,6,23,15⟩ words50.val words50.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words51 : { ws : List ℕ // verify 20 ⟨2,7,24,6⟩ ws = true } :=
  ⟨[14883,6161,592431,145921,197999,297420,467015,534120,299439,
   11088073,12852330,15764904,11616838,7880299,17878084,7836868,1213005,10005102,
   20485632,14101799,5840898,17142163,15738282,4732099,1652903,12755138,20133901,
   3156009,1449282,16895146,11806848,18073736,12686763,622214251,128801760150389598540080190770], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case51 : Realizes 20 (shape 20 2 7 24 6) :=
  verify_sound 20 ⟨2,7,24,6⟩ words51.val words51.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words52 : { ws : List ℕ // verify 20 ⟨2,7,23,11⟩ ws = true } :=
  ⟨[13323,11721,174672,171091,10503,5193,362532,305777,401907,
   13048114,8408529,18059789,16992736,16132193,8565811,2566336,2441828,1616114,
   5450991,16261707,12781063,1445390,3587208,14697573,16035974,15272484,3389860,
   18415723,8588770,10919204,11576755,9618832,14720648259112550,718019932369360582920591489293], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case52 : Realizes 20 (shape 20 2 7 23 11) :=
  verify_sound 20 ⟨2,7,23,11⟩ words52.val words52.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words53 : { ws : List ℕ // verify 20 ⟨3,0,29,6⟩ ws = true } :=
  ⟨[1284,11847,5696,19967245,9014757,11946319,4401583,17056971,17015170,
   1592524,15963174,12597552,8599107,18186857,4527185,7736685,9614866,3155440,
   17873170,14785875,7471425,11713028,16363650,18920450,4492851,12752969,3291530,
   9817153,18057487,570823,9779277,14877170,575773194,20023713670397105213289105736], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case53 : Realizes 20 (shape 20 3 0 29 6) :=
  verify_sound 20 ⟨3,0,29,6⟩ words53.val words53.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words54 : { ws : List ℕ // verify 20 ⟨3,0,28,11⟩ ws = true } :=
  ⟨[5519,13545,3693,4725358,2599339,3415185,14887048,10067523,18123077,
   18093058,11543017,1676818,12858865,12602727,20003057,19147919,19437572,6893602,
   4829261,5675054,1278064,502890,20252144,6466595,17176713,2279440,3613863,
   17221066,15968643,11739218,13673486,20772112470230345,602001969533555318113844144403], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case54 : Realizes 20 (shape 20 3 0 28 11) :=
  verify_sound 20 ⟨3,0,28,11⟩ words54.val words54.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words55 : { ws : List ℕ // verify 20 ⟨3,1,28,7⟩ ws = true } :=
  ⟨[7761,1220,329,493159,12096998,445608,4727118,3779653,19370382,
   12690658,18320585,8820747,16820451,10986947,18102797,499923,11110693,5604434,
   3705170,12746987,11968015,7810572,1226193,16947650,4564544,4424813,2306628,
   10072324,3162436,1313193,1459214,20203729,14580039050,287332125875253801788822932933], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case55 : Realizes 20 (shape 20 3 1 28 7) :=
  verify_sound 20 ⟨3,1,28,7⟩ words55.val words55.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys6 : List Key := [⟨2,6,26,0⟩,⟨2,6,24,10⟩,⟨2,6,23,15⟩,⟨2,7,24,6⟩,⟨2,7,23,11⟩,⟨3,0,29,6⟩,⟨3,0,28,11⟩,⟨3,1,28,7⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group6 : ∀ v ∈ keys6, Realizes 20 (shape 20 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case48, (List.forall_mem_cons.mpr ⟨case49, (List.forall_mem_cons.mpr ⟨case50, (List.forall_mem_cons.mpr ⟨case51, (List.forall_mem_cons.mpr ⟨case52, (List.forall_mem_cons.mpr ⟨case53, (List.forall_mem_cons.mpr ⟨case54, (List.forall_mem_cons.mpr ⟨case55, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words56 : { ws : List ℕ // verify 20 ⟨3,1,27,12⟩ ws = true } :=
  ⟨[17581,2224,1218,468579,8834183,4490595,6787596,9850304,17370543,
   19156460,18162784,5351873,12134816,8764422,11935305,10650113,12859968,247272,
   5838987,5640527,18093675,2398771,17940738,3644744,629828,14764455,16985162,
   1549831,18221473,4766081,6734277,219807127005890154,255523700473948903223485246995], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case56 : Realizes 20 (shape 20 3 1 27 12) :=
  verify_sound 20 ⟨3,1,27,12⟩ words56.val words56.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words57 : { ws : List ℕ // verify 20 ⟨3,2,27,8⟩ ws = true } :=
  ⟨[11278,1170,8618,363526,114824,1165744,19378310,11075654,17177739,
   3710474,12911784,2665875,9817507,9482445,4627763,3653934,18153742,1688866,
   7608787,20255269,13672005,5556495,6339600,6396947,16097811,13711520,1618510,
   7849218,11618861,2228522,16061641,12686862,418062471650,476034466846339054070986804361], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case57 : Realizes 20 (shape 20 3 2 27 8) :=
  verify_sound 20 ⟨3,2,27,8⟩ words57.val words57.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words58 : { ws : List ℕ // verify 20 ⟨3,2,26,13⟩ ws = true } :=
  ⟨[17711,9392,8549,47428,376911,20032913,17836557,1451015,4605958,
   15080800,15730956,16812484,6768194,6332527,7471267,7771536,9022880,4696177,
   8636782,3612260,12658950,1617033,8825040,9772206,10075570,2719849,11749473,
   17371571,12915763,2532549,18106853,12194062687855002835,370226599233123470921342954023], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case58 : Realizes 20 (shape 20 3 2 26 13) :=
  verify_sound 20 ⟨3,2,26,13⟩ words58.val words58.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words59 : { ws : List ℕ // verify 20 ⟨3,3,26,9⟩ ws = true } :=
  ⟨[16522,3489,16395,364846,112723,263299,5752266,8725568,16094796,
   8852722,16256160,395785,16037313,9548049,10037323,18003271,3714090,12167651,
   16161862,1132741,17378565,20398289,20187692,6304910,12625099,19385393,7883969,
   20155981,7350472,13701137,7739535,8532493,21075714310724,714920613334553605610721028494], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case59 : Realizes 20 (shape 20 3 3 26 9) :=
  verify_sound 20 ⟨3,3,26,9⟩ words59.val words59.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words60 : { ws : List ℕ // verify 20 ⟨3,3,25,14⟩ ws = true } :=
  ⟨[6690,7314,19810,335266,238131,458992,496900,636485,4687278,
   18320685,20393456,19342575,10027121,19216428,6767843,20070831,17108389,6793228,
   3777608,8979635,9967940,13050059,15798633,2698496,17963434,1254792,11765248,
   3289262,19959308,5801315,5315978,425862679032302312016,261603127877652799919661107744], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case60 : Realizes 20 (shape 20 3 3 25 14) :=
  verify_sound 20 ⟨3,3,25,14⟩ words60.val words60.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words61 : { ws : List ℕ // verify 20 ⟨3,4,27,0⟩ ws = true } :=
  ⟨[19659,10856,2320,331814,311873,139753,70131,17123712,1131843,
   3554880,11997289,9517101,14879077,16101671,11683122,5472873,19315301,4818096,
   5583117,17248303,18945521,11540993,6853736,12788753,2424972,17214579,8402254,
   8985649,14195846,15841862,11780209,20352236,13871586,8632325,407845149569199859803313679617], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case61 : Realizes 20 (shape 20 3 4 27 0) :=
  verify_sound 20 ⟨3,4,27,0⟩ words61.val words61.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words62 : { ws : List ℕ // verify 20 ⟨3,4,25,10⟩ ws = true } :=
  ⟨[4513,12531,8643,52584,528645,11378,116015,17174848,19039526,
   18303245,14127690,4303072,18334150,282022,5810575,18428257,4399650,14828769,
   11114569,20416880,4572179,11779110,7604813,16883273,7799216,5455170,398627,
   3577153,2142515,5713191,17113478,13926478,438261863926274,403699681653652258042371346734], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case62 : Realizes 20 (shape 20 3 4 25 10) :=
  verify_sound 20 ⟨3,4,25,10⟩ words62.val words62.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words63 : { ws : List ℕ // verify 20 ⟨3,4,24,15⟩ ws = true } :=
  ⟨[7748,12775,3113,110032,436387,76071,327822,18091340,8566240,
   14920723,6665354,5752905,249250,14790834,198089,6752644,11698609,20465873,
   17972418,5818662,10063053,7687344,13049921,17270027,13220944,17942889,16295979,
   8833063,8732684,4725345,11946244,10148162595624196292911,418440849923664249543389125743], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case63 : Realizes 20 (shape 20 3 4 24 15) :=
  verify_sound 20 ⟨3,4,24,15⟩ words63.val words63.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys7 : List Key := [⟨3,1,27,12⟩,⟨3,2,27,8⟩,⟨3,2,26,13⟩,⟨3,3,26,9⟩,⟨3,3,25,14⟩,⟨3,4,27,0⟩,⟨3,4,25,10⟩,⟨3,4,24,15⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group7 : ∀ v ∈ keys7, Realizes 20 (shape 20 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case56, (List.forall_mem_cons.mpr ⟨case57, (List.forall_mem_cons.mpr ⟨case58, (List.forall_mem_cons.mpr ⟨case59, (List.forall_mem_cons.mpr ⟨case60, (List.forall_mem_cons.mpr ⟨case61, (List.forall_mem_cons.mpr ⟨case62, (List.forall_mem_cons.mpr ⟨case63, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words64 : { ws : List ℕ // verify 20 ⟨3,5,25,6⟩ ws = true } :=
  ⟨[6752,19499,302,543118,4652,242948,467522,234882,20036165,
   238667,4305153,11782696,11677742,6466866,12045744,15742154,11943939,16922083,
   6831273,5313137,3418537,18922699,567912,3712513,6370884,1133961,335346,
   5507395,12927591,9933258,5571790,7390627,8602703,544782757,636307278374388659715749558504], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case64 : Realizes 20 (shape 20 3 5 25 6) :=
  verify_sound 20 ⟨3,5,25,6⟩ words64.val words64.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words65 : { ws : List ℕ // verify 20 ⟨3,5,24,11⟩ ws = true } :=
  ⟨[7682,12494,3655,14467,9681,206194,299205,433313,10788097,
   12691585,12058860,11960488,13836433,15285857,18071052,20231275,10504744,19005648,
   1131691,8488418,4825613,2697451,16093577,633231,14128206,9476432,15307888,
   12653032,14796101,14929451,19171949,20121612,19193266382912614,756750660552010195615212412048], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case65 : Realizes 20 (shape 20 3 5 24 11) :=
  verify_sound 20 ⟨3,5,24,11⟩ words65.val words65.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words66 : { ws : List ℕ // verify 20 ⟨3,6,24,7⟩ ws = true } :=
  ⟨[4332,13390,13568,37157,630182,177486,306223,327906,174219,
   13215982,12131854,16290304,12794449,20285700,6835279,19054179,1450499,208261,
   18201863,5801538,4654594,4203855,1114662,3522985,11057409,6426002,599603,
   20350254,7850501,11022819,7447145,3590406,10691660,3397956960,240822179403431019875031811685], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case66 : Realizes 20 (shape 20 3 6 24 7) :=
  verify_sound 20 ⟨3,6,24,7⟩ words66.val words66.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words67 : { ws : List ℕ // verify 20 ⟨3,6,23,12⟩ ws = true } :=
  ⟨[6448,15915,12392,365891,263632,504850,281605,379091,470278,
   2311179,6422831,19143722,13044297,12715554,15743528,199816,18163139,13782059,
   1478124,17008690,17209728,20451689,10921199,11025550,18452036,13706417,18224169,
   5676162,5768295,13180522,15305189,10568071,489945687763788242,221019989669607658275287448614], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case67 : Realizes 20 (shape 20 3 6 23 12) :=
  verify_sound 20 ⟨3,6,23,12⟩ words67.val words67.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words68 : { ws : List ℕ // verify 20 ⟨3,7,23,8⟩ ws = true } :=
  ⟨[11337,6227,1134,566784,407631,411728,234499,143536,594287,
   630176,3546150,7871026,16058913,5819819,12134688,9674883,19175854,1655051,
   13674514,9932865,13768866,20326511,15308103,12590635,6563982,18984552,2507904,
   15207685,9904685,8897984,5354753,6635564,20463018,522215116069,8130536574837356559100807407], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case68 : Realizes 20 (shape 20 3 7 23 8) :=
  verify_sound 20 ⟨3,7,23,8⟩ words68.val words68.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def words69 : { ws : List ℕ // verify 20 ⟨3,7,22,13⟩ ws = true } :=
  ⟨[11749,11305,13360,230512,395402,71731,200256,265543,35118,
   139856,11605088,19431598,9652401,8753570,18104938,15810729,16265384,329262,
   6825547,1540242,15014435,15879532,18330731,20100679,7783822,5579143,16360675,
   6793516,3286451,2105550,628876,14818669,12122120137663038546,568833792067816705006570194536], by decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case69 : Realizes 20 (shape 20 3 7 22 13) :=
  verify_sound 20 ⟨3,7,22,13⟩ words69.val words69.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def keys8 : List Key := [⟨3,5,25,6⟩,⟨3,5,24,11⟩,⟨3,6,24,7⟩,⟨3,6,23,12⟩,⟨3,7,23,8⟩,⟨3,7,22,13⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem group8 : ∀ v ∈ keys8, Realizes 20 (shape 20 v.t v.f v.p v.k) :=
  (List.forall_mem_cons.mpr ⟨case64, (List.forall_mem_cons.mpr ⟨case65, (List.forall_mem_cons.mpr ⟨case66, (List.forall_mem_cons.mpr ⟨case67, (List.forall_mem_cons.mpr ⟨case68, (List.forall_mem_cons.mpr ⟨case69, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def catalogue : List Key := keys0 ++ (keys1 ++ (keys2 ++ (keys3 ++ (keys4 ++ (keys5 ++ (keys6 ++ (keys7 ++ (keys8))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exhaustive : keys 20 = catalogue := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem realize {v : Key} (h : v ∈ keys 20) : Realizes 20 (shape 20 v.t v.f v.p v.k) := by
  rw [exhaustive] at h
  simp only [catalogue,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h
  · exact group0 _ h
  · exact group1 _ h
  · exact group2 _ h
  · exact group3 _ h
  · exact group4 _ h
  · exact group5 _ h
  · exact group6 _ h
  · exact group7 _ h
  · exact group8 _ h

end BHP.SmallishVerifier.Order20
end

open BHP SimpleGraph AlspachConjecture
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3]
  rintro n hn h1 h2 h3 a hb ht hc ⟨u,v,w,x,y,z⟩ ⟨hh,hs⟩ upper cut
  have ha : IsAncestorList n a := ⟨hb,ht,u,v,w,x,y,z⟩
  obtain rfl | rfl : n = 19 ∨ n = 20 := by omega
  · obtain ⟨key,mem,e⟩ := SmallishVerifier.smallish_key (by decide : 17 ≤ 19) ha hh hs
    rw [e]
    exact SmallishVerifier.Order19.realize mem
  · obtain ⟨key,mem,e⟩ := SmallishVerifier.smallish_key (by decide : 17 ≤ 20) ha hh hs
    rw [e]
    exact SmallishVerifier.Order20.realize mem
