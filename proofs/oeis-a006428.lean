import OMAStatements.S_oeis_a006428

-- Problem: oeis-a006428
-- Credit: @bdolan02
/-!
# Counting loopless bridgeless tree-rooted planar maps with three vertices

Sean A. Irvine proposed this formula in OEIS A006428 in 2017, and Andrew Howroyd
confirmed it in 2021. Walsh and Lehman studied the underlying enumeration of
tree-rooted maps. Robertboy18 formalized the registered dart model.

The proof classifies the rotations by the three edge multiplicities after the
vertices are labelled. Expanding a simple path or triangle realizes each
admissible triple. Labelling the endpoints of the root dart canonically then
gives a bijection with the registered quotient. If the bundles 01, 12 and 20
have sizes u, v and w, the root has u choices and its spanning tree has
uv + vw + wu choices. Summing this product over the admissible triples gives
the formula.

* OEIS A006428, https://oeis.org/A006428
* T. R. S. Walsh and A. B. Lehman, https://doi.org/10.1016/0095-8956(75)90050-7
* Registered statement, https://github.com/lefttosolve2/open-math-agents/pull/52031
-/

noncomputable section

namespace ThreeVertexMaps

open OMA.S_oeis_a006428 Finset

/-- Closed form for the registered count of maps with at least two faces. -/
abbrev Formula : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (a n : ℚ) = (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ)^3 + 6*(n : ℚ)^2 + 11*(n : ℚ) - 42) / 24

/-- For a pair of specified bundles of total size s, mark one edge in each. -/
def pairWeight (s : ℕ) : ℚ :=
  ∑ i ∈ range (s+1), (i : ℚ) * ((s : ℚ) - i)

private theorem first_sum (n : ℕ) :
    (∑ i ∈ range (n+1), (i : ℚ)) = (n : ℚ) * (n+1) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem pairWeight_eq (s : ℕ) :
    pairWeight s = ((s : ℚ)-1)*s*(s+1)/6 := by
  induction s with
  | zero => norm_num [pairWeight]
  | succ s ih =>
    unfold pairWeight at *
    rw [sum_range_succ]
    push_cast
    have expand (i : ℕ) :
        (i : ℚ) * ((s : ℚ) + 1 - i) = i * ((s : ℚ)-i) + i := by ring
    simp_rw [expand]
    rw [sum_add_distrib, ih, first_sum]
    ring

theorem marked_pairs (E : ℕ) :
    (∑ s ∈ range (E+1), pairWeight s) =
      ((E : ℚ)-1)*E*(E+1)*(E+2)/24 := by
  induction E with
  | zero => norm_num [pairWeight]
  | succ E ih =>
    rw [sum_range_succ, ih, pairWeight_eq]
    push_cast
    ring

/-- The remaining input counts rooted, tree-marked rotations after labelling the three vertices. -/
theorem from_rotation_count
    (h : ∀ n : ℕ, 2 ≤ n → 6*(a n : ℚ) =
      2*((n : ℚ)+1)*(3*(∑ s ∈ range (n+1+1), pairWeight s) - 6*n)) :
    ThreeVertexMaps.Formula := by
  intro n hn
  have H := h n hn
  rw [marked_pairs] at H
  push_cast at H
  linear_combination H / 6

end ThreeVertexMaps

/-! Labelled three-vertex planar rotation systems.  Darts carry no root or tree marking here. -/
namespace ThreeVertexMaps.Classification

open Equiv OMA.S_oeis_a006428 Finset
open scoped Classical

abbrev Dart (E : ℕ) := Fin (2 * E)
abbrev V := Fin 3
abbrev Pair := V × V

/-- Vertex labels identify precisely the cycles of the rotation permutation. -/
structure Map (E : ℕ) where
  rot : Perm (Dart E)
  flip : Perm (Dart E)
  vertex : Dart E → V
  onto : Function.Surjective vertex
  orbit : ∀ x y, vertex x = vertex y ↔ rot.SameCycle x y
  invol : ∀ x, flip (flip x) = x
  loopless : ∀ x, vertex x ≠ vertex (flip x)
  conn : (dartGraph rot flip Set.univ).Connected
  euler : numCycles (rot * flip) + 1 = E

namespace Map
variable {E : ℕ} (M : Map E)

def pair (x : Dart E) : Pair := (M.vertex x, M.vertex (M.flip x))

def face := M.rot * M.flip

/-- Rotating past this corner does not bound a two-sided face. -/
def Break (x : Dart E) : Prop := M.rot (M.flip (M.rot x)) ≠ M.flip x

def ends : Finset (Dart E) := univ.filter M.Break

def support : Finset Pair := univ.image M.pair

def mult (i j : V) : ℕ := (univ.filter (fun d => M.pair d = (i,j))).card

@[simp] theorem vertex_rot (x : Dart E) : M.vertex (M.rot x) = M.vertex x :=
  (M.orbit _ _).mpr (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl _ _))

@[simp] theorem vertex_prev (x : Dart E) : M.vertex (M.rot.symm x) = M.vertex x := by
  simpa only [Equiv.apply_symm_apply] using (M.vertex_rot (M.rot.symm x)).symm

@[simp] theorem pair_flip (x : Dart E) : M.pair (M.flip x) = (M.pair x).swap := by
  simp only [pair, M.invol, Prod.swap_prod_mk]

theorem good_pair {x : Dart E} (h : ¬M.Break x) : M.pair (M.rot x) = M.pair x := by
  have hx : M.rot (M.flip (M.rot x)) = M.flip x := not_ne_iff.mp h
  have htarget := congrArg M.vertex hx
  simp only [vertex_rot] at htarget
  exact Prod.ext (M.vertex_rot x) htarget

theorem break_reverse (x : Dart E) : M.Break (M.flip (M.rot x)) ↔ M.Break x := by
  unfold Break
  simp only [M.invol]
  have h : M.rot (M.flip (M.rot (M.flip (M.rot x)))) = M.rot x ↔
      M.rot (M.flip (M.rot x)) = M.flip x := by
    rw [M.rot.injective.eq_iff]
    constructor
    · intro h
      simpa only [M.invol] using congrArg M.flip h
    · intro h
      rw [h, M.invol]
  exact not_congr h

theorem break_predecessor (x : Dart E) : M.Break (M.rot.symm x) ↔ M.Break (M.flip x) := by
  simpa only [Equiv.apply_symm_apply] using (M.break_reverse (M.rot.symm x)).symm

private theorem invariant_iff {D : Type*} [Finite D] (r : Perm D) (P : D → Prop)
    (h : ∀ x, P x → P (r x)) (x : D) : P (r x) ↔ P x := by
  refine ⟨fun hx => ?_, h x⟩
  let f : Subtype P → Subtype P := fun y => ⟨r y, h _ y.2⟩
  have inj : Function.Injective f := fun _ _ eq => Subtype.ext (r.injective (congrArg Subtype.val eq))
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective inj ⟨r x,hx⟩
  have eq : r y = r x := congrArg Subtype.val hy
  exact (r.injective eq) ▸ y.property

/-- Every nonempty oriented bundle has an end. Otherwise its two vertex fibres
would form a closed component of the dart graph. -/
theorem exists_end (x : Dart E) : ∃ e, M.pair e = M.pair x ∧ M.Break e := by
  by_contra! hall
  let p := M.pair x
  let P (y : Dart E) := M.pair y = p
  let Q (y : Dart E) := M.pair y = p.swap
  have fwd (y) (h : P y) : P (M.rot y) := (M.good_pair (hall y h)).trans h
  have rev (y) (h : Q y) : Q (M.rot.symm y) := by
    have hp : P (M.flip y) := by simpa [P,Q,pair_flip] using congrArg Prod.swap h
    have good : ¬M.Break (M.rot.symm y) := fun b => hall _ hp ((M.break_predecessor y).mp b)
    have eq := (M.good_pair good).symm
    rw [Equiv.apply_symm_apply] at eq
    exact eq.trans h
  have qr (y) : Q (M.rot y) ↔ Q y := by
    simpa only [Equiv.symm_apply_apply] using (invariant_iff M.rot.symm Q rev (M.rot y)).symm
  let I (y : Dart E) := P y ∨ Q y
  have rot (y) : I (M.rot y) ↔ I y := or_congr (invariant_iff M.rot P fwd y) (qr y)
  have flip (y) : I (M.flip y) ↔ I y := by
    change M.pair (M.flip y) = p ∨ M.pair (M.flip y) = p.swap ↔ M.pair y = p ∨ M.pair y = p.swap
    rw [pair_flip]
    constructor
    · rintro (h | h)
      · right; simpa using congrArg Prod.swap h
      · left; simpa using congrArg Prod.swap h
    · rintro (h | h)
      · right; rw [h]
      · left; rw [h, Prod.swap_swap]
  have all (y : Dart E) : I y := by
    have path := (SimpleGraph.reachable_iff_reflTransGen ..).mp (M.conn x y)
    induction path with
    | refl => exact Or.inl rfl
    | tail _ edge ih =>
      rcases edge.2 with (h | ⟨_,h⟩) | (h | ⟨_,h⟩)
      · exact h ▸ (rot _).mpr ih
      · exact h ▸ (flip _).mpr ih
      · exact (rot _).mp (h ▸ ih)
      · exact (flip _).mp (h ▸ ih)
  have sub : (univ : Finset V) ⊆ {p.1,p.2} := by
    intro k _
    obtain ⟨y,rfl⟩ := M.onto k
    rcases all y with h | h
    · exact mem_insert.mpr (Or.inl (congrArg Prod.fst h))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg Prod.fst h)))
  have le := card_le_card sub
  have two : ({p.1,p.2} : Finset V).card ≤ 2 := card_le_two
  simp only [card_univ, Fintype.card_fin] at le
  omega

@[simp] theorem face_apply (x : Dart E) : M.face x = M.rot (M.flip x) := rfl

theorem face_moves (x : Dart E) : M.face x ≠ x := by
  intro h
  have eq := congrArg M.vertex h
  rw [face_apply, vertex_rot] at eq
  exact M.loopless x eq.symm

/-- With face excess two, at most six darts lie outside digons. If there is
no triangular face, at most four do. The factor is three or two respectively. -/
theorem bound_ends (c : ℕ) (hc : c = 2 ∨ c = 3)
    (no3 : c = 2 → ∀ x, M.face (M.face (M.face x)) ≠ x) : M.ends.card ≤ 2*c := by
  classical
  let p := M.face
  let Q := Quot p.SameCycle
  let _ := Fintype.ofFinite Q
  let f : Dart E → Q := Quot.mk _
  let B := univ.filter (fun x => p (p x) ≠ x)
  have next (x : Dart E) : f (p x) = f x := Quot.sound
    (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl p x))
  let F (q : Q) := univ.filter fun x => f x = q
  let G (q : Q) := B.filter fun x => f x = q
  have inF (x : Dart E) (q : Q) : x ∈ F q ↔ f x = q := by simp [F]
  have htwo (q : Q) : 2 ≤ (F q).card := by
    induction q using Quot.inductionOn with
    | h x =>
      have sub : {p x,x} ⊆ F (f x) := by
        intro y hy
        simp only [mem_insert,mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact (inF _ _).mpr (next x)
        · exact (inF _ _).mpr rfl
      have ne : p x ≠ x := M.face_moves x
      have count : ({p x,x} : Finset (Dart E)).card = 2 := by simp [ne]
      exact count ▸ card_le_card sub
  have hs (q : Q) : (G q).card + c*2 ≤ c*(F q).card := by
    have two := htwo q
    by_cases empty : G q = ∅
    · have h := Nat.mul_le_mul_left c two
      simpa only [empty,card_empty,zero_add] using h
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨hxB,hxq⟩ := mem_filter.mp hx
    have h2 : p (p x) ≠ x := (mem_filter.mp hxB).2
    have h1 : p x ≠ x := M.face_moves x
    have h21 : p (p x) ≠ p x := M.face_moves (p x)
    have sub : {p (p x),p x,x} ⊆ F q := by
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> apply (inF _ _).mpr <;> simpa only [next] using hxq
    have three : 3 ≤ (F q).card := by simpa [h1,h21,h2] using card_le_card sub
    have gsub : G q ⊆ F q := fun y hy => (inF _ _).mpr (mem_filter.mp hy).2
    have gle := card_le_card gsub
    rcases hc with rfl | rfl
    · have h3 := no3 rfl x
      change p (p (p x)) ≠ x at h3
      have h31 : p (p (p x)) ≠ p x := fun e => h2 (p.injective e)
      have h32 : p (p (p x)) ≠ p (p x) := M.face_moves _
      have sub4 : insert (p (p (p x))) {p (p x),p x,x} ⊆ F q := by
        apply insert_subset _ sub
        apply (inF _ _).mpr
        simpa only [next] using hxq
      have four : 4 ≤ (F q).card := by simpa [h1,h2,h21,h3,h31,h32] using card_le_card sub4
      omega
    · omega
  have full : ∑ q, (F q).card = 2*E := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_eq_sum_card_fiberwise (s := (univ : Finset (Dart E))) (t := (univ : Finset Q))
        (f := f) (fun _ _ => mem_univ _)).symm
  have bad : ∑ q, (G q).card = B.card :=
    (card_eq_sum_card_fiberwise (s := B) (t := (univ : Finset Q)) (f := f) (fun _ _ => mem_univ _)).symm
  have euler : Fintype.card Q + 1 = E := by
    rw [← Nat.card_eq_fintype_card]
    exact M.euler
  have total := sum_le_sum (s := (univ : Finset Q)) (fun q _ => hs q)
  rw [sum_add_distrib,bad,sum_const,card_univ,nsmul_eq_mul,← mul_sum,full] at total
  have img : M.ends.image M.flip = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _,by simpa only [Break,p,face_apply,M.invol] using (mem_filter.mp hy).2⟩
    · intro hx
      refine mem_image.mpr ⟨M.flip x,mem_filter.mpr ⟨mem_univ _,?_⟩,M.invol _⟩
      simpa only [Break,p,face_apply,M.invol] using (mem_filter.mp hx).2
  rw [← img,card_image_of_injective _ M.flip.injective] at total
  simp only [Nat.cast_id] at total
  rcases hc with rfl | rfl <;> omega

private theorem third (a b : V) : ∃ c : V, c ≠ a ∧ c ≠ b := by decide +revert

private theorem four_pairs (a b c d : V) (h₁ : a ≠ b) (h₂ : c ≠ a)
    (h₃ : c ≠ b) (h₄ : c ≠ d) : ({(a,b),(b,a),(c,d),(d,c)} : Finset Pair).card = 4 := by
  decide +revert

private theorem six_pairs (a b c : V) (h₁ : a ≠ b) (h₂ : b ≠ c) (h₃ : c ≠ a) :
    ({(a,b),(b,a),(b,c),(c,b),(c,a),(a,c)} : Finset Pair).card = 6 := by decide +revert

theorem pair_mem (x : Dart E) : M.pair x ∈ M.support := mem_image_of_mem _ (mem_univ _)

theorem swap_mem {p : Pair} (h : p ∈ M.support) : p.swap ∈ M.support := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact M.pair_flip x ▸ M.pair_mem (M.flip x)

theorem support_four : 4 ≤ M.support.card := by
  obtain ⟨x,_⟩ := M.onto 0
  let a := M.vertex x
  let b := M.vertex (M.flip x)
  obtain ⟨c,ca,cb⟩ := third a b
  obtain ⟨y,hy⟩ := M.onto c
  let d := M.vertex (M.flip y)
  have ab : (a,b) ∈ M.support := M.pair_mem x
  have cd : (c,d) ∈ M.support := hy ▸ M.pair_mem y
  have hsub : ({(a,b),(b,a),(c,d),(d,c)} : Finset Pair) ⊆ M.support := by
    exact insert_subset ab (insert_subset (M.swap_mem ab) (insert_subset cd (singleton_subset_iff.mpr (M.swap_mem cd))))
  rw [← four_pairs a b c d (M.loopless _) ca cb (hy ▸ M.loopless y)]
  exact card_le_card hsub

theorem support_six (x : Dart E) (tri : M.face (M.face (M.face x)) = x) :
    6 ≤ M.support.card := by
  let a := M.vertex x
  let b := M.vertex (M.face x)
  let c := M.vertex (M.face (M.face x))
  have edge (d : Dart E) : (M.vertex d, M.vertex (M.face d)) ∈ M.support := by
    simpa only [pair,face_apply,vertex_rot] using M.pair_mem d
  have neq (d : Dart E) : M.vertex d ≠ M.vertex (M.face d) := by
    simpa only [face_apply,vertex_rot] using M.loopless d
  have ab : (a,b) ∈ M.support := edge x
  have bc : (b,c) ∈ M.support := edge (M.face x)
  have ca : (c,a) ∈ M.support := by simpa only [tri] using edge (M.face (M.face x))
  have ca' : c ≠ a := by simpa only [tri] using neq (M.face (M.face x))
  have sub : ({(a,b),(b,a),(b,c),(c,b),(c,a),(a,c)} : Finset Pair) ⊆ M.support :=
    insert_subset ab (insert_subset (M.swap_mem ab) (insert_subset bc (insert_subset
      (M.swap_mem bc) (insert_subset ca (singleton_subset_iff.mpr (M.swap_mem ca))))))
  rw [← six_pairs a b c (neq x) (neq (M.face x)) ca']
  exact card_le_card sub

/-- There is exactly one end in each nonempty oriented bundle. -/
theorem ends_injective : Set.InjOn M.pair (M.ends : Set (Dart E)) := by
  have img : M.ends.image M.pair = M.support := by
    apply Subset.antisymm
    · exact image_subset_image (filter_subset _ _)
    · intro p hp
      obtain ⟨x,_,rfl⟩ := mem_image.mp hp
      obtain ⟨y,hy,by'⟩ := M.exists_end x
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,by'⟩,hy⟩
  have le : M.ends.card ≤ M.support.card := by
    by_cases h : ∃ x, M.face (M.face (M.face x)) = x
    · obtain ⟨x,ht⟩ := h
      exact (M.bound_ends 3 (Or.inr rfl) (by omega)).trans (M.support_six x ht)
    · exact (M.bound_ends 2 (Or.inl rfl) (fun _ x e => h ⟨x,e⟩)).trans M.support_four
  apply card_image_iff.mp
  exact le_antisymm card_image_le (img.symm ▸ le)

@[simp] theorem mem_ends (d : Dart E) : d ∈ M.ends ↔ M.Break d := by simp [ends]

theorem end_eq {x y : Dart E} (hx : M.Break x) (hy : M.Break y) (hp : M.pair x = M.pair y) :
    x = y := M.ends_injective ((M.mem_ends _).mpr hx) ((M.mem_ends _).mpr hy) hp

private theorem pow_next (n : ℕ) (x : Dart E) :
    (M.rot ^ (n+1)) x = (M.rot ^ n) (M.rot x) := by rw [pow_succ,Perm.mul_apply]

private theorem eventually_end (x : Dart E) : ∃ n : ℕ, M.Break ((M.rot ^ n) x) := by
  obtain ⟨y,hp,hy⟩ := M.exists_end x
  have hsame := (M.orbit x y).mp (congrArg Prod.fst hp.symm)
  obtain ⟨i,hi⟩ := hsame.exists_nat_pow_eq
  exact ⟨i,hi ▸ hy⟩

/-- Number of forward rotation steps until the end of the current parallel bundle. -/
def rank (x : Dart E) : ℕ := Nat.find (M.eventually_end x)

theorem rank_spec (x : Dart E) : M.Break ((M.rot ^ M.rank x) x) :=
  Nat.find_spec (M.eventually_end x)

theorem rank_zero (x : Dart E) : M.rank x = 0 ↔ M.Break x := by
  simpa only [rank, pow_zero,Perm.one_apply] using Nat.find_eq_zero (M.eventually_end x)

theorem rank_step {x : Dart E} (h : ¬M.Break x) : M.rank x = M.rank (M.rot x) + 1 := by
  apply le_antisymm
  · apply Nat.find_min' (M.eventually_end x)
    rw [pow_next]
    exact M.rank_spec _
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (fun hz => h ((M.rank_zero x).mp hz))
    have he := M.rank_spec x
    rw [hk,pow_next] at he
    have le := Nat.find_min' (M.eventually_end (M.rot x)) he
    change M.rank (M.rot x) ≤ k at le
    omega

private theorem end_induction (P : Dart E → Prop)
    (base : ∀ x, M.Break x → P x)
    (step : ∀ x, ¬M.Break x → P (M.rot x) → P x) (x : Dart E) : P x := by
  generalize hr : M.rank x = k
  induction k generalizing x with
  | zero => exact base _ ((M.rank_zero _).mp hr)
  | succ k ih =>
    have h : ¬M.Break x := fun e => by have := (M.rank_zero _).mpr e; omega
    have next := M.rank_step h
    exact step x h (ih _ (by omega))

theorem pair_at_end (x : Dart E) : M.pair ((M.rot ^ M.rank x) x) = M.pair x := by
  apply M.end_induction (fun x => M.pair ((M.rot ^ M.rank x) x) = M.pair x) _ _ x
  · intro d hd
    simp only [(M.rank_zero _).mpr hd,pow_zero,Perm.one_apply]
  · intro d hd ih
    rw [M.rank_step hd,pow_next,ih,M.good_pair hd]

theorem code_injective {x y : Dart E} (hp : M.pair x = M.pair y) (hr : M.rank x = M.rank y) :
    x = y := by
  have he := M.end_eq (M.rank_spec x) (M.rank_spec y)
    ((M.pair_at_end x).trans (hp.trans (M.pair_at_end y).symm))
  rw [hr] at he
  exact (M.rot ^ M.rank y).injective he

def span (x : Dart E) := M.rank x + M.rank (M.flip x) + 1

@[simp] theorem span_flip (x : Dart E) : M.span (M.flip x) = M.span x := by
  simp only [span,M.invol]
  omega

theorem span_step {x : Dart E} (h : ¬M.Break x) : M.span (M.rot x) = M.span x := by
  have hrev : ¬ M.Break (M.flip (M.rot x)) := fun e => h ((M.break_reverse x).mp e)
  have hf := M.rank_step hrev
  have good : M.rot (M.flip (M.rot x)) = M.flip x := not_ne_iff.mp h
  rw [good] at hf
  have hr := M.rank_step h
  unfold span
  omega

theorem span_at_end (x : Dart E) : M.span ((M.rot ^ M.rank x) x) = M.span x := by
  apply M.end_induction (fun x => M.span ((M.rot ^ M.rank x) x) = M.span x) _ _ x
  · intro d hd
    simp only [(M.rank_zero _).mpr hd,pow_zero,Perm.one_apply]
  · intro d hd ih
    rw [M.rank_step hd,pow_next,ih,M.span_step hd]

theorem span_eq_of_pair {x y : Dart E} (hp : M.pair x = M.pair y) : M.span x = M.span y := by
  have eq := M.end_eq (M.rank_spec x) (M.rank_spec y)
    ((M.pair_at_end x).trans (hp.trans (M.pair_at_end y).symm))
  rw [← M.span_at_end x,eq,M.span_at_end y]

private theorem attain_below (x : Dart E) (k : ℕ) (hk : k ≤ M.rank x) :
    ∃ y, M.pair y = M.pair x ∧ M.rank y = k := by
  revert hk
  apply M.end_induction (fun x => k ≤ M.rank x → ∃ y, M.pair y = M.pair x ∧ M.rank y = k) _ _ x
  · intro d hd hk
    exact ⟨d,rfl,by have := (M.rank_zero _).mpr hd; omega⟩
  · intro d hd ih hk
    by_cases he : M.rank d = k
    · exact ⟨d,rfl,he⟩
    · have hr := M.rank_step hd
      obtain ⟨y,hy,hk⟩ := ih (by omega)
      exact ⟨y,hy.trans (M.good_pair hd),hk⟩

theorem attain (x : Dart E) (k : ℕ) (hk : k < M.span x) :
    ∃ y, M.pair y = M.pair x ∧ M.rank y = k := by
  let t := (M.rot ^ M.rank (M.flip x)) (M.flip x)
  have hp : M.pair (M.flip t) = M.pair x := by
    rw [pair_flip,show M.pair t = M.pair (M.flip x) from M.pair_at_end _,pair_flip,Prod.swap_swap]
  have hspan := M.span_eq_of_pair hp
  have zero : M.rank t = 0 := (M.rank_zero t).mpr (M.rank_spec (M.flip x))
  change M.rank (M.flip t) + M.rank (M.flip (M.flip t)) + 1 = M.span x at hspan
  rw [M.invol,zero] at hspan
  obtain ⟨y,hy,hr⟩ := M.attain_below (M.flip t) k (by omega)
  exact ⟨y,hy.trans hp,hr⟩

def bundle (p : Pair) : Finset (Dart E) := univ.filter (fun d => M.pair d = p)

@[simp] theorem mem_bundle (x : Dart E) (p : Pair) : x ∈ M.bundle p ↔ M.pair x = p := by
  simp [bundle]

theorem span_card (x : Dart E) : M.span x = (M.bundle (M.pair x)).card := by
  have img : (M.bundle (M.pair x)).image M.rank = range (M.span x) := by
    ext k
    constructor
    · intro hk
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
      have eq := M.span_eq_of_pair ((M.mem_bundle ..).mp hy)
      apply mem_range.mpr
      rw [← eq]
      unfold span
      omega
    · intro hk
      obtain ⟨y,hy,hr⟩ := M.attain x k (mem_range.mp hk)
      exact mem_image.mpr ⟨y,(M.mem_bundle ..).mpr hy,hr⟩
  have inj : Set.InjOn M.rank (M.bundle (M.pair x) : Set (Dart E)) :=
    fun _ ha _ hb eq => M.code_injective (((M.mem_bundle ..).mp ha).trans ((M.mem_bundle ..).mp hb).symm) eq
  simpa only [card_image_of_injOn inj,card_range] using (congrArg Finset.card img).symm

@[simp] theorem mult_diag (i : V) : M.mult i i = 0 := by
  change (M.bundle (i,i)).card = 0
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h := (M.mem_bundle ..).mp hx
  exact M.loopless x ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)

theorem mult_swap (i j : V) : M.mult i j = M.mult j i := by
  change (M.bundle (i,j)).card = (M.bundle (j,i)).card
  apply card_equiv M.flip
  intro x
  rw [mem_bundle,mem_bundle,pair_flip]
  constructor
  · intro h; rw [h]; rfl
  · intro h; simpa using congrArg Prod.swap h

/-- The physical edge of a dart is its unordered pair with the reverse dart. -/
def edge (x : Dart E) : Finset (Dart E) := {x,M.flip x}

@[simp] theorem edge_flip (x : Dart E) : M.edge (M.flip x) = M.edge x := by
  simp only [edge,M.invol,Finset.pair_comm (M.flip x) x]

/-- The edge set between two vertices, allowing darts of either orientation as representatives. -/
def edgesBetween (i j : V) : Finset (Finset (Dart E)) :=
  ((M.bundle (i,j)) ∪ (M.bundle (j,i))).image M.edge

theorem card_edgesBetween (i j : V) (distinct : i ≠ j) : (M.edgesBetween i j).card = M.mult i j := by
  let s := M.bundle (i,j)
  have im : M.edgesBetween i j = s.image M.edge := by
    apply Subset.antisymm
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      rcases mem_union.mp hx with hx | hx
      · exact mem_image.mpr ⟨x,hx,rfl⟩
      · refine mem_image.mpr ⟨M.flip x,(M.mem_bundle ..).mpr ?_, M.edge_flip _⟩
        rw [M.pair_flip,(M.mem_bundle ..).mp hx]; rfl
    · exact image_subset_image subset_union_left
  have injects : Set.InjOn M.edge (s : Set (Dart E)) := by
    intro x hx y hy same
    have own : x ∈ M.edge x := mem_insert_self x {M.flip x}
    have inEdge : x ∈ M.edge y := same ▸ own
    rcases mem_insert.mp inEdge with h | h
    · exact h
    · have he := mem_singleton.mp h
      have orig : M.vertex x = i := congrArg Prod.fst ((M.mem_bundle ..).mp hx)
      have dest : M.vertex (M.flip y) = j := congrArg Prod.snd ((M.mem_bundle ..).mp hy)
      exact (distinct (orig.symm.trans ((congrArg M.vertex he).trans dest))).elim
  rw [im,card_image_of_injOn injects]
  rfl

variable {F : ℕ} (N : Map F)

theorem all_multiplicities (h01 : M.mult 0 1 = N.mult 0 1)
    (h12 : M.mult 1 2 = N.mult 1 2) (h20 : M.mult 2 0 = N.mult 2 0) :
    ∀ p, (M.bundle p).card = (N.bundle p).card := by
  have h10 := (M.mult_swap 1 0).trans (h01.trans (N.mult_swap 1 0).symm)
  have h21 := (M.mult_swap 2 1).trans (h12.trans (N.mult_swap 2 1).symm)
  have h02 := (M.mult_swap 0 2).trans (h20.trans (N.mult_swap 0 2).symm)
  rintro ⟨i,j⟩
  change M.mult i j = N.mult i j
  fin_cases i <;> fin_cases j <;> first
    | exact h01 | exact h12 | exact h20 | exact h10 | exact h21 | exact h02 | simp only [mult_diag]

private theorem match_exists (h : ∀ p, (M.bundle p).card = (N.bundle p).card) (x : Dart E) :
    ∃ y, N.pair y = M.pair x ∧ N.rank y = M.rank x := by
  have pos : 0 < (M.bundle (M.pair x)).card := card_pos.mpr ⟨x,(M.mem_bundle ..).mpr rfl⟩
  rw [h] at pos
  obtain ⟨z,hz⟩ := card_pos.mp pos
  have pz := (N.mem_bundle ..).mp hz
  have spans : M.span x = N.span z := by rw [M.span_card,N.span_card,pz,h]
  have lt : M.rank x < N.span z := by rw [← spans]; unfold span; omega
  obtain ⟨y,py,ky⟩ := N.attain z _ lt
  exact ⟨y,py.trans pz,ky⟩

private theorem coordinate_equiv (h : ∀ p, (M.bundle p).card = (N.bundle p).card) :
    ∃ e : Dart E ≃ Dart F, ∀ x, N.pair (e x) = M.pair x ∧ N.rank (e x) = M.rank x := by
  choose f hf using M.match_exists N h
  have inj : Function.Injective f := by
    intro x y eq
    exact M.code_injective ((hf x).1.symm.trans ((congrArg N.pair eq).trans (hf y).1))
      ((hf x).2.symm.trans ((congrArg N.rank eq).trans (hf y).2))
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x,px,kx⟩ := N.match_exists M (fun p => (h p).symm) y
    exact ⟨x,N.code_injective ((hf x).1.trans px) ((hf x).2.trans kx)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,hf⟩

/-- If the rotation at a bundle end keeps the same neighbour, the whole
vertex has only that neighbour. -/
private theorem only_neighbour {x : Dart E} (hx : M.Break x)
    (same : M.pair (M.rot x) = M.pair x) (y : Dart E) (v : M.vertex y = M.vertex x) :
    M.pair y = M.pair x := by
  have closed (d : Dart E) (hd : M.pair d = M.pair x) : M.pair (M.rot d) = M.pair x := by
    by_cases b : M.Break d
    · obtain rfl := M.end_eq b hx hd
      exact same
    · exact (M.good_pair b).trans hd
  obtain ⟨k,hk⟩ := ((M.orbit x y).mp v.symm).exists_nat_pow_eq
  rw [← hk]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',Perm.mul_apply]; exact closed _ ih

private theorem transfer_only {x : Dart E} {y : Dart F} (hx : M.Break x)
    (eq : N.pair y = M.pair x) (same : M.pair (M.rot x) = M.pair x)
    (cover : ∀ b, ∃ a, M.pair a = N.pair b) : N.pair (N.rot y) = N.pair y := by
  obtain ⟨a,ha⟩ := cover (N.rot y)
  have va : M.vertex a = N.vertex (N.rot y) := congrArg Prod.fst ha
  have vy : N.vertex y = M.vertex x := congrArg Prod.fst eq
  have v : M.vertex a = M.vertex x := va.trans ((N.vertex_rot y).trans vy)
  exact ha.symm.trans ((M.only_neighbour hx same _ v).trans eq.symm)

private theorem unique_neighbour (a b c d : V) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (same : c = b ↔ d = b) : c = d := by decide +revert

private theorem next_pair {x : Dart E} {y : Dart F} (hx : M.Break x) (hy : N.Break y)
    (eq : N.pair y = M.pair x) (cMN : ∀ b, ∃ a, M.pair a = N.pair b)
    (cNM : ∀ a, ∃ b, N.pair b = M.pair a) : N.pair (N.rot y) = M.pair (M.rot x) := by
  let a := M.vertex x
  let b := M.vertex (M.flip x)
  let c := M.vertex (M.flip (M.rot x))
  let d := N.vertex (N.flip (N.rot y))
  have va : N.vertex y = a := congrArg Prod.fst eq
  have rx : M.pair (M.rot x) = (a,c) := Prod.ext (M.vertex_rot x) rfl
  have ry : N.pair (N.rot y) = (a,d) := Prod.ext ((N.vertex_rot y).trans va) rfl
  have ab : M.pair x = (a,b) := rfl
  have iff' : M.pair (M.rot x) = M.pair x ↔ N.pair (N.rot y) = N.pair y :=
    ⟨fun same => M.transfer_only N hx eq same cMN, fun same => N.transfer_only M hy eq.symm same cNM⟩
  rw [rx,ry,eq,ab] at iff'
  have same : c = b ↔ d = b := by simpa only [Prod.mk.injEq,true_and] using iff'
  have ac : a ≠ c := by simpa only [vertex_rot] using M.loopless (M.rot x)
  have ad : a ≠ d := by simpa only [vertex_rot,va] using N.loopless (N.rot y)
  rw [rx,ry,unique_neighbour a b c d (M.loopless x) ac ad same]

/-- An isomorphism of the underlying labelled maps preserves each vertex,
the oriented cyclic orders, and the pairing of the two darts of each edge. -/
structure IsIso (e : Dart E ≃ Dart F) : Prop where
  labels : ∀ x, N.vertex (e x) = M.vertex x
  rotation : ∀ x, e (M.rot x) = N.rot (e x)
  reversal : ∀ x, e (M.flip x) = N.flip (e x)

/-- Equality of the three unordered edge multiplicities produces an actual
label-preserving dart relabelling for planar maps of any size. -/
theorem iso_of_three_multiplicities (h01 : M.mult 0 1 = N.mult 0 1)
    (h12 : M.mult 1 2 = N.mult 1 2) (h20 : M.mult 2 0 = N.mult 2 0) :
    ∃ e : Dart E ≃ Dart F, M.IsIso N e := by
  have counts := M.all_multiplicities N h01 h12 h20
  obtain ⟨e,he⟩ := M.coordinate_equiv N counts
  have hp (x) := (he x).1
  have hr (x) := (he x).2
  have hs (x) : N.span (e x) = M.span x := by rw [N.span_card,M.span_card,hp,counts]
  have be (x) : N.Break (e x) ↔ M.Break x := by rw [← N.rank_zero,← M.rank_zero,hr]
  have cMN (b) : ∃ a, M.pair a = N.pair b := by
    refine ⟨e.symm b,?_⟩
    simpa only [Equiv.apply_symm_apply] using (hp (e.symm b)).symm
  have cNM (a) : ∃ b, N.pair b = M.pair a := ⟨e a,hp a⟩
  refine ⟨e,⟨fun x => congrArg Prod.fst (hp x),?_,?_⟩⟩
  · intro x
    apply N.code_injective
    · rw [hp]
      by_cases bx : M.Break x
      · exact (M.next_pair N bx ((be x).mpr bx) (hp x) cMN cNM).symm
      · rw [M.good_pair bx,N.good_pair (fun b => bx ((be x).mp b)),hp]
    · rw [hr]
      by_cases bx : M.Break x
      · have by' := (be x).mpr bx
        have z := (M.rank_zero _).mpr ((M.break_reverse x).mpr bx)
        have z' := (N.rank_zero _).mpr ((N.break_reverse (e x)).mpr by')
        have ep := M.next_pair N bx by' (hp x) cMN cNM
        have s : N.span (N.rot (e x)) = M.span (M.rot x) := by
          rw [N.span_card,M.span_card,ep,counts]
        unfold span at s
        omega
      · have a := M.rank_step bx
        have b := N.rank_step (fun z => bx ((be x).mp z))
        rw [hr] at b
        omega
  · intro x
    apply N.code_injective
    · rw [hp,M.pair_flip,N.pair_flip,hp]
    · rw [hr]
      have s := hs x
      unfold span at s
      rw [hr] at s
      omega

theorem IsIso.pair {e : Dart E ≃ Dart F} (he : M.IsIso N e) (x : Dart E) :
    N.pair (e x) = M.pair x := by
  unfold Map.pair
  rw [← he.reversal,he.labels,he.labels]

theorem IsIso.multiplicity {e : Dart E ≃ Dart F} (he : M.IsIso N e) (i j : V) :
    M.mult i j = N.mult i j := by
  change (M.bundle (i,j)).card = (N.bundle (i,j)).card
  apply card_equiv e
  intro x
  rw [mem_bundle,mem_bundle,IsIso.pair M N he]

theorem IsIso.break_iff {e : Dart E ≃ Dart F} (he : M.IsIso N e) (x : Dart E) :
    N.Break (e x) ↔ M.Break x := by
  unfold Break
  rw [← he.rotation,← he.reversal,← he.rotation,← he.reversal,e.injective.ne_iff]

theorem IsIso.pow_rotation {e : Dart E ≃ Dart F} (he : M.IsIso N e) (n : ℕ) (x : Dart E) :
    e ((M.rot^n) x) = (N.rot^n) (e x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',pow_succ' N.rot,Perm.mul_apply,Perm.mul_apply,he.rotation,ih]

/-- With all three vertices labelled, the dart relabelling is unique. -/
theorem iso_unique {e f : Dart E ≃ Dart F} (he : M.IsIso N e) (hf : M.IsIso N f) : e = f := by
  apply Equiv.ext
  intro x
  let t := (M.rot^M.rank x) x
  have bt : M.Break t := M.rank_spec _
  have agree : e t = f t := N.end_eq ((IsIso.break_iff M N he t).mpr bt)
    ((IsIso.break_iff M N hf t).mpr bt) ((IsIso.pair M N he t).trans (IsIso.pair M N hf t).symm)
  change e ((M.rot^M.rank x) x) = f ((M.rot^M.rank x) x) at agree
  rw [IsIso.pow_rotation M N he,IsIso.pow_rotation M N hf] at agree
  exact (N.rot ^ M.rank x).injective agree

/-- The unordered multiplicities classify the labelled planar maps in both directions. -/
theorem labelled_classification :
    (M.mult 0 1 = N.mult 0 1 ∧ M.mult 1 2 = N.mult 1 2 ∧ M.mult 2 0 = N.mult 2 0) ↔
    ∃! e : Dart E ≃ Dart F, M.IsIso N e := by
  constructor
  · rintro ⟨ab,bc,ca⟩
    obtain ⟨e,he⟩ := M.iso_of_three_multiplicities N ab bc ca
    exact ⟨e,he,fun f hf => M.iso_unique N hf he⟩
  · rintro ⟨e,he,_⟩
    exact ⟨IsIso.multiplicity M N he 0 1,IsIso.multiplicity M N he 1 2,IsIso.multiplicity M N he 2 0⟩

end Map

/-- The exact three-cycle count provides a labelling. The classification accepts every labelling. -/
def chooseLabels {n : ℕ} {σ α : Perm (Dart (n+1))} {T}
    (h : IsTreeRootedMap n σ α T) : Quot σ.SameCycle ≃ V :=
  Finite.equivFinOfCardEq h.2.2.1

def lab {D : Type*} {σ : Perm D} (L : Quot σ.SameCycle ≃ V) (x : D) : V :=
  L (Quot.mk σ.SameCycle x)

/-- Forget the root and the spanning tree and label the vertices of a registered map. -/
def ofRegistered {n : ℕ} {σ α : Perm (Dart (n+1))} {T}
    (h : IsTreeRootedMap n σ α T) (L : Quot σ.SameCycle ≃ V) : Map (n+1) where
  rot := σ
  flip := α
  vertex := lab L
  onto k := by
    obtain ⟨q,rfl⟩ := L.surjective k
    induction q using Quot.inductionOn with
    | h x => exact ⟨x,rfl⟩
  orbit x y := by
    change L (Quot.mk _ x) = L (Quot.mk _ y) ↔ _
    rw [L.injective.eq_iff]
    exact ⟨fun eq => (Perm.SameCycle.equivalence σ).eqvGen_iff.mp (Quot.eqvGen_exact eq), Quot.sound⟩
  invol x := (h.1 x).1
  loopless x eq := h.2.2.2.2.1 x ((Perm.SameCycle.equivalence σ).eqvGen_iff.mp
    (Quot.eqvGen_exact (L.injective eq)))
  conn := h.2.1
  euler := congrArg (· + 1) h.2.2.2.1

/-- For distinct labels, each edge between i and j contributes its unique dart oriented i to j. -/
def edgeMultiplicity {D : Type*} [Fintype D] {σ : Perm D} (α : Perm D)
    (L : Quot σ.SameCycle ≃ V) (i j : V) : ℕ :=
  (univ.filter (fun x => (lab L x,lab L (α x)) = (i,j))).card

/-- On the literal registered inputs, with any labellings of their vertex cycles,
the three edge multiplicities agree iff exactly one dart equivalence intertwines
both permutations and preserves each vertex label. -/
theorem registered_classification {n m : ℕ} {σ α : Perm (Dart (n+1))} {T}
    {τ β : Perm (Dart (m+1))} {U} (h : IsTreeRootedMap n σ α T) (g : IsTreeRootedMap m τ β U)
    (L : Quot σ.SameCycle ≃ V) (K : Quot τ.SameCycle ≃ V) :
    (edgeMultiplicity α L 0 1 = edgeMultiplicity β K 0 1 ∧
     edgeMultiplicity α L 1 2 = edgeMultiplicity β K 1 2 ∧
     edgeMultiplicity α L 2 0 = edgeMultiplicity β K 2 0) ↔
    ∃! e : Dart (n+1) ≃ Dart (m+1),
      (∀ d,lab K (e d) = lab L d) ∧ (∀ d,e (σ d) = τ (e d)) ∧ (∀ d,e (α d) = β (e d)) := by
  let M := ofRegistered h L
  let N := ofRegistered g K
  change (M.mult 0 1 = N.mult 0 1 ∧ M.mult 1 2 = N.mult 1 2 ∧ M.mult 2 0 = N.mult 2 0) ↔ _
  rw [M.labelled_classification N]
  constructor
  · rintro ⟨e,he,uniq⟩
    exact ⟨e,⟨he.labels,he.rotation,he.reversal⟩,fun f hf => uniq f ⟨hf.1,hf.2.1,hf.2.2⟩⟩
  · rintro ⟨e,he,uniq⟩
    exact ⟨e,⟨he.1,he.2.1,he.2.2⟩,fun f hf => uniq f ⟨hf.labels,hf.rotation,hf.reversal⟩⟩

end ThreeVertexMaps.Classification

/-! Connectivity, bridges and spanning trees for the three labelled vertices. -/
namespace ThreeVertexMaps.Classification

open Equiv OMA.S_oeis_a006428 Finset
open scoped Classical

private theorem cross (a b c d : V) (ab : a ≠ b) (cd : c ≠ d) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by decide +revert

theorem rotation_reachable {m : ℕ} (σ α : Perm (Fin m)) (S : Set (Fin m))
    {x y : Fin m} (h : σ.SameCycle x y) : (dartGraph σ α S).Reachable x y := by
  have step (d : Fin m) : (dartGraph σ α S).Reachable d (σ d) := by
    by_cases eq : d = σ d
    · rw [← eq]
    · exact SimpleGraph.Adj.reachable (G := dartGraph σ α S) ⟨eq,Or.inl (Or.inl rfl)⟩
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact SimpleGraph.Reachable.rfl
  | succ k ih => rw [pow_succ',Perm.mul_apply]; exact ih.trans (step _)

/-- For three loopless vertices a reversal-closed edge selection connects the map exactly
when every vertex is incident to a selected edge. -/
theorem connected_iff_touches {m : ℕ} (σ α : Perm (Fin m)) (v : Fin m → V)
    (onto : Function.Surjective v) (orb : ∀ x y, v x = v y ↔ σ.SameCycle x y)
    (loopless : ∀ x, v x ≠ v (α x)) (S : Set (Fin m)) (closed : ∀ x ∈ S, α x ∈ S) :
    (dartGraph σ α S).Connected ↔ ∀ i, ∃ d ∈ S, v d = i := by
  have vr (x) : v (σ x) = v x := (orb ..).mpr
    (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl σ x))
  constructor
  · intro conn i
    by_contra! none
    obtain ⟨a,ha⟩ := onto i
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨b,hb⟩ := onto j
    have path := (SimpleGraph.reachable_iff_reflTransGen ..).mp (conn a b)
    have same : v b = i := by
      clear hb
      induction path with
      | refl => exact ha
      | tail _ edge ih =>
        rcases edge.2 with (h | ⟨hs,h⟩) | (h | ⟨hs,h⟩)
        · exact h ▸ (vr _).trans ih
        · exact (none _ hs ih).elim
        · exact (vr _).symm.trans (h ▸ ih)
        · exact (none _ (closed _ hs) (h ▸ ih)).elim
    exact hj (hb.symm.trans same)
  · intro all
    obtain ⟨z,hz⟩ := onto 0
    let _ : Nonempty (Fin m) := ⟨z⟩
    constructor
    intro x y
    obtain ⟨u,hu,ux⟩ := all (v x)
    obtain ⟨w,hw,wy⟩ := all (v y)
    have same {p q : Fin m} (h : v p = v q) := rotation_reachable σ α S ((orb _ _).mp h)
    have flip {p : Fin m} (hp : p ∈ S) : (dartGraph σ α S).Reachable p (α p) :=
      SimpleGraph.Adj.reachable (G := dartGraph σ α S)
        ⟨fun eq => loopless _ (congrArg v eq),Or.inl (Or.inr ⟨hp,rfl⟩)⟩
    have mid : (dartGraph σ α S).Reachable u w := by
      rcases cross _ _ _ _ (loopless u) (loopless w) with h | h | h | h
      · exact same h
      · exact (same h).trans (flip hw).symm
      · exact (flip hu).trans (same h)
      · exact (flip hu).trans ((same h).trans (flip hw).symm)
    exact (same ux.symm).trans (mid.trans (same wy))

namespace Map
variable {E : ℕ} (M : Map E)
def degree (i : V) : ℕ := (univ.filter (fun x => M.vertex x = i)).card

def Bridgeless : Prop := ∀ d, (dartGraph M.rot M.flip {x | x ≠ d ∧ x ≠ M.flip d}).Connected

def Tree (T : Finset (Dart E)) : Prop :=
  (∀ x ∈ T, M.flip x ∈ T) ∧ T.card = 4 ∧ (dartGraph M.rot M.flip (T : Set (Dart E))).Connected

theorem flip_ne (d : Dart E) : M.flip d ≠ d := fun h => M.loopless d (congrArg M.vertex h.symm)

theorem distinct_removed (d : Dart E) (x : Dart E) (h : x ≠ d ∧ x ≠ M.flip d) :
    M.flip x ≠ d ∧ M.flip x ≠ M.flip d :=
  ⟨fun e => h.2 (by simpa only [M.invol] using congrArg M.flip e),fun e => h.1 (M.flip.injective e)⟩

theorem bridgeless_iff_degree : M.Bridgeless ↔ ∀ i, 2 ≤ M.degree i := by
  constructor
  · intro bridge i
    obtain ⟨x,hx⟩ := M.onto i
    obtain ⟨y,hy,vy⟩ := (connected_iff_touches _ _ _ M.onto M.orbit M.loopless _
      (M.distinct_removed x)).mp (bridge x) i
    have sub : ({y,x} : Finset (Dart E)) ⊆ univ.filter (fun d => M.vertex d = i) := by
      intro d hd
      simp only [mem_insert,mem_singleton] at hd
      rcases hd with rfl | rfl <;> simp_all
    have ne : y ≠ x := hy.1
    simpa [ne,degree] using card_le_card sub
  · intro deg d
    apply (connected_iff_touches _ _ _ M.onto M.orbit M.loopless _ (M.distinct_removed d)).mpr
    intro i
    let s := univ.filter (fun x => M.vertex x = i)
    have hi : 1 < s.card := deg i
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp hi
    have vx : M.vertex x = i := (mem_filter.mp hx).2
    have vy : M.vertex y = i := (mem_filter.mp hy).2
    by_cases a : x = d ∨ x = M.flip d
    · refine ⟨y,?_,vy⟩
      change y ≠ d ∧ y ≠ M.flip d
      rcases a with rfl | rfl
      · exact ⟨ne.symm,fun h => M.loopless _ (vx.trans ((h ▸ vy).symm))⟩
      · exact ⟨fun h => M.loopless _ ((h ▸ vy).trans vx.symm),ne.symm⟩
    · exact ⟨x,not_or.mp a,vx⟩

/-- The cyclic order on vertex labels orients each of the three unordered edge types. -/
def succV : V → V := ![1,2,0]
def predV : V → V := ![2,0,1]

theorem succ_ne (i : V) : succV i ≠ i := by decide +revert
theorem succ_twice_ne (i : V) : succV (succV i) ≠ i := by decide +revert
theorem pred_next (i : V) : succV (predV i) = i := by decide +revert
theorem succ_pred_ne (i : V) : succV i ≠ predV i := by decide +revert
theorem neighbours (i j : V) (ij : i ≠ j) : j = succV i ∨ j = predV i := by decide +revert
theorem cyclic_cases (i j : V) (ij : i ≠ j) : j = succV i ∨ i = succV j := by decide +revert
theorem three_vertices (i j : V) : j = i ∨ j = succV i ∨ j = succV (succV i) := by decide +revert

def weight (i : V) := M.mult i (succV i)
def Forward (x : Dart E) : Prop := M.vertex (M.flip x) = succV (M.vertex x)
def chosen (T : Finset (Dart E)) := T.filter M.Forward
def expand (P : Finset (Dart E)) := P ∪ P.image M.flip

theorem forward_flip (x : Dart E) : M.Forward (M.flip x) ↔ ¬M.Forward x := by
  simp only [Forward,M.invol]
  constructor
  · intro h k
    exact succ_twice_ne _ ((congrArg succV k.symm).trans h.symm)
  · intro h
    exact (cyclic_cases _ _ (M.loopless x)).resolve_left h

theorem expand_closed (P : Finset (Dart E)) (x : Dart E) (hx : x ∈ M.expand P) :
    M.flip x ∈ M.expand P := by
  rcases mem_union.mp hx with h | h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    rw [M.invol]
    exact mem_union_left _ hy

theorem chosen_expand (P : Finset (Dart E)) (forward : ∀ x ∈ P, M.Forward x) :
    M.chosen (M.expand P) = P := by
  ext x
  constructor
  · intro hx
    obtain ⟨h,fx⟩ := mem_filter.mp hx
    rcases mem_union.mp h with h | h
    · exact h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact ((M.forward_flip y).mp fx (forward y hy)).elim
  · intro hx
    exact mem_filter.mpr ⟨mem_union_left _ hx,forward x hx⟩

theorem expand_chosen (T : Finset (Dart E)) (closed : ∀ x ∈ T, M.flip x ∈ T) :
    M.expand (M.chosen T) = T := by
  ext x
  constructor
  · intro hx
    rcases mem_union.mp hx with h | h
    · exact (mem_filter.mp h).1
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact closed y (mem_filter.mp hy).1
  · intro hx
    by_cases fx : M.Forward x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,fx⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨M.flip x,mem_filter.mpr
        ⟨closed _ hx,(M.forward_flip x).mpr fx⟩,M.invol _⟩)

theorem card_expand (P : Finset (Dart E)) (forward : ∀ x ∈ P, M.Forward x) :
    (M.expand P).card = 2 * P.card := by
  have dis : Disjoint P (P.image M.flip) := by
    apply disjoint_left.mpr
    intro x hx h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact (M.forward_flip _).mp (forward _ hx) (forward _ hy)
  rw [expand,card_union_of_disjoint dis,card_image_of_injective _ M.flip.injective]
  omega

theorem degree_weight (i : V) : M.degree i = M.weight i + M.weight (predV i) := by
  let a := M.bundle (i,succV i)
  let b := M.bundle (i,predV i)
  have same : (univ.filter fun x => M.vertex x = i) = a ∪ b := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_union,a,b,mem_bundle,pair,Prod.mk.injEq]
    constructor
    · rintro rfl
      exact (neighbours _ _ (M.loopless x)).imp (fun h => ⟨rfl,h⟩) (fun h => ⟨rfl,h⟩)
    · rintro (h|h) <;> exact h.1
  have dis : Disjoint a b := by
    apply disjoint_left.mpr
    intro x ha hb
    exact succ_pred_ne i (congrArg Prod.snd (((M.mem_bundle ..).mp ha).symm.trans ((M.mem_bundle ..).mp hb)))
  rw [degree,same,card_union_of_disjoint dis]
  change M.mult i (succV i) + M.mult i (predV i) = M.mult i (succV i) + M.mult (predV i) (succV (predV i))
  rw [pred_next,M.mult_swap i (predV i)]

theorem weight_sum : M.weight 0 + M.weight 1 + M.weight 2 = E := by
  have count : 2*E = ∑ i, M.degree i := by
    simpa only [card_univ,Fintype.card_fin,degree] using
      (card_eq_sum_card_fiberwise (s := (univ : Finset (Dart E))) (t := (univ : Finset V))
        (f := M.vertex) (fun _ _ => mem_univ _))
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero] at count
  change 2*E = M.degree 0 + (M.degree 1 + M.degree 2) at count
  simp only [degree_weight] at count
  change 2*E = (M.weight 0 + M.weight 2) + ((M.weight 1 + M.weight 0) + (M.weight 2 + M.weight 1)) at count
  omega

def TreeChoice := {q : Dart E × Dart E // M.Forward q.1 ∧ M.Forward q.2 ∧
  M.vertex q.2 = succV (M.vertex q.1)}

def markTree (q : M.TreeChoice) : Finset (Dart E) := M.expand {q.val.1,q.val.2}

private theorem pair_forward {d e : Dart E} (fd : M.Forward d) (fe : M.Forward e) :
    ∀ x ∈ ({d,e} : Finset (Dart E)), M.Forward x := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact fd
  · exact mem_singleton.mp hx ▸ fe

theorem markTree_valid (q : M.TreeChoice) : M.Tree (M.markTree q) := by
  rcases q with ⟨⟨d,e⟩,fd,fe,ve⟩
  change M.Tree (M.expand {d,e})
  have neq : d ≠ e := by
    rintro rfl
    exact succ_ne _ ve.symm
  refine ⟨M.expand_closed _,?_,?_⟩
  · rw [M.card_expand _ (M.pair_forward fd fe)]
    simp [neq]
  · apply (connected_iff_touches _ _ _ M.onto M.orbit M.loopless _ (M.expand_closed _)).mpr
    intro i
    have hd : d ∈ M.expand {d,e} := mem_union_left _ (by simp)
    have he : e ∈ M.expand {d,e} := mem_union_left _ (by simp)
    rcases three_vertices (M.vertex d) i with rfl | h | h
    · exact ⟨d,hd,rfl⟩
    · exact ⟨e,he,ve.trans h.symm⟩
    · exact ⟨M.flip e,M.expand_closed _ _ he,fe.trans ((congrArg succV ve).trans h.symm)⟩

theorem markTree_injective : Function.Injective M.markTree := by
  rintro ⟨⟨d,e⟩,fd,fe,ve⟩ ⟨⟨x,y⟩,fx,fy,vy⟩ eq
  have h := congrArg M.chosen eq
  change M.chosen (M.expand {d,e}) = M.chosen (M.expand {x,y}) at h
  rw [M.chosen_expand _ (M.pair_forward fd fe),M.chosen_expand _ (M.pair_forward fx fy)] at h
  have sh : ({d,e} : Set (Dart E)) = {x,y} := by simpa using congrArg (fun p : Finset (Dart E) => (p : Set (Dart E))) h
  rcases Set.pair_eq_pair_iff.mp sh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact (succ_twice_ne _ ((congrArg succV ve.symm).trans vy.symm)).elim

theorem tree_rep {T : Finset (Dart E)} (tree : M.Tree T) : ∃ q, M.markTree q = T := by
  obtain ⟨closed,card,conn⟩ := tree
  let P := M.chosen T
  have fw (x) (hx : x ∈ P) : M.Forward x := (mem_filter.mp hx).2
  have ex : M.expand P = T := M.expand_chosen _ closed
  have cs := M.card_expand P fw
  rw [ex,card] at cs
  have two : P.card = 2 := by omega
  obtain ⟨d,e,ne,hp⟩ := Finset.card_eq_two.mp two
  have fd := fw d (hp ▸ (by simp : d ∈ ({d,e} : Finset _)))
  have fe := fw e (hp ▸ (by simp : e ∈ ({d,e} : Finset _)))
  have unequal : M.vertex d ≠ M.vertex e := by
    intro same
    let i := predV (M.vertex d)
    obtain ⟨z,hz,vz⟩ := (connected_iff_touches _ _ _ M.onto M.orbit M.loopless _ closed).mp conn i
    rw [← ex,hp,expand] at hz
    have a : M.vertex d ≠ i := by
      intro h
      have k := congrArg succV h
      rw [pred_next] at k
      exact succ_ne _ k
    have b : succV (M.vertex d) ≠ i := succ_pred_ne _
    rcases mem_union.mp hz with base | flip
    · rcases mem_insert.mp base with rfl | zEq
      · exact a vz
      · exact a (same.trans ((mem_singleton.mp zEq) ▸ vz))
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp flip
      rcases mem_insert.mp hy with rfl | ey
      · exact b (fd.symm.trans vz)
      · obtain rfl := mem_singleton.mp ey
        exact b ((congrArg succV same).trans (fe.symm.trans vz))
  rcases cyclic_cases _ _ unequal with first | second
  · exact ⟨⟨(d,e),fd,fe,first⟩,by change M.expand {d,e} = T; rw [← hp,ex]⟩
  · exact ⟨⟨(e,d),fe,fd,second⟩,by change M.expand {e,d} = T; rw [Finset.pair_comm e d,← hp,ex]⟩

def treeEquiv : M.TreeChoice ≃ {T // M.Tree T} := Equiv.ofBijective
  (fun q => ⟨M.markTree q,M.markTree_valid q⟩)
  ⟨fun _ _ h => M.markTree_injective (congrArg Subtype.val h),fun ⟨T,hT⟩ => by
    obtain ⟨q,h⟩ := M.tree_rep hT
    exact ⟨q,Subtype.ext h⟩⟩

abbrev B (i : V) := ↥(M.bundle (i,succV i))

def treeComponents : M.TreeChoice ≃ (i : V) × (M.B i × M.B (succV i)) where
  toFun q := ⟨M.vertex q.val.1,
    ⟨q.val.1,(M.mem_bundle ..).mpr (Prod.ext rfl q.property.1)⟩,
    ⟨q.val.2,(M.mem_bundle ..).mpr (Prod.ext q.property.2.2
      (q.property.2.1.trans (congrArg succV q.property.2.2)))⟩⟩
  invFun p := ⟨(p.2.1.val,p.2.2.val),by
    obtain ⟨i,⟨d,hd⟩,⟨e,he⟩⟩ := p
    have d' := (M.mem_bundle ..).mp hd
    have e' := (M.mem_bundle ..).mp he
    change (M.vertex d,M.vertex (M.flip d)) = (i,succV i) at d'
    change (M.vertex e,M.vertex (M.flip e)) = (succV i,succV (succV i)) at e'
    obtain ⟨vd,ve⟩ := Prod.mk.inj d'
    obtain ⟨wd,we⟩ := Prod.mk.inj e'
    exact ⟨by simpa only [Forward,vd] using ve,by simpa only [Forward,wd] using we,
      wd.trans (congrArg succV vd.symm)⟩⟩
  left_inv _ := rfl
  right_inv p := by
    obtain ⟨i,⟨d,hd⟩,⟨e,he⟩⟩ := p
    obtain rfl : M.vertex d = i := congrArg Prod.fst ((M.mem_bundle ..).mp hd)
    rfl

theorem card_trees : Nat.card {T // M.Tree T} =
    M.weight 0*M.weight 1 + M.weight 1*M.weight 2 + M.weight 2*M.weight 0 := by
  rw [← Nat.card_congr M.treeEquiv,Nat.card_congr M.treeComponents,Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp only [Fintype.card_prod,Fintype.card_coe,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,Nat.add_zero]
  change M.weight 0*M.weight 1 + (M.weight 1*M.weight 2 + M.weight 2*M.weight 0) = _
  exact (Nat.add_assoc ..).symm


end Map
end ThreeVertexMaps.Classification

/-! Expand the edges of a simple three-vertex path or triangle to parallel bundles. -/
namespace ThreeVertexMaps.Bundles
open Equiv Finset ThreeVertexMaps.Classification
open scoped Classical

abbrev Mask := Bool × Bool × Bool
abbrev Id := Fin 6
def kind : Id → V := ![0,0,1,1,2,2]
def src : Id → V := ![0,1,1,2,2,0]
def opp : Id → Id := ![1,0,3,2,5,4]
def alt : Id → Id := ![5,2,1,4,3,0]
def forward : Id → Bool := ![true,false,true,false,true,false]
def active (p : Mask) (i : V) : Bool := ![p.1,p.2.1,p.2.2] i
def valid (p : Mask) (b : Id) := active p (kind b)
def turn (p : Mask) (b : Id) := if valid p b && valid p (alt b) then alt b else b
def outer (p : Mask) (b : Id) := turn p (opp b)
def full (p : Mask) := p.1 && p.2.1 && p.2.2
def covers (p : Mask) := (p.1 && p.2.1) || (p.2.1 && p.2.2) || (p.2.2 && p.1)
def side (p : Mask) (b : Id) := full p && forward b

@[simp] theorem opp_opp (b : Id) : opp (opp b) = b := by decide +revert
@[simp] theorem kind_opp (b : Id) : kind (opp b) = kind b := by decide +revert
theorem src_ne (b : Id) : src b ≠ src (opp b) := by decide +revert
@[simp] theorem turn_turn (p : Mask) (b : Id) : turn p (turn p b) = b := by decide +revert
@[simp] theorem valid_turn (p : Mask) (b : Id) : valid p (turn p b) = valid p b := by decide +revert
@[simp] theorem src_turn (p : Mask) (b : Id) : src (turn p b) = src b := by decide +revert
@[simp] theorem face_side (p : Mask) (b : Id) (hb : valid p b = true) : side p (outer p b) = side p b := by decide +revert
@[simp] theorem forward_opp (b : Id) : forward (opp b) = !forward b := by decide +revert
theorem id_of_kind_sign (b c : Id) (k : kind b = kind c) (f : forward b = forward c) : b = c := by decide +revert
theorem same_vertex (p : Mask) (b c : Id) (vb : valid p b = true) (vc : valid p c = true)
    (v : src b = src c) : b = c ∨ turn p b = c := by decide +revert
theorem vertex_exists (p : Mask) (cover : covers p = true) (v : V) :
    ∃ b : Id, valid p b = true ∧ src b = v := by decide +revert
theorem outside_exists (p : Mask) (cover : covers p = true) (q : Bool) (hq : q = true → full p = true) :
    ∃ b : Id, valid p b = true ∧ side p b = q := by decide +revert
theorem positive_id (i : V) : ∃ b : Id, kind b = i ∧ forward b = true := by decide +revert

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem outside_cycle (p : Mask) (cover : covers p = true) (b c : Id)
    (vb : valid p b = true) (vc : valid p c = true) (eq : side p b = side p c) :
    ∃ k : Fin 6, (outer p)^[k.val] b = c := by decide +revert

variable (w : V → ℕ)
def mask : Mask := (decide (0 < w 0),decide (0 < w 1),decide (0 < w 2))
theorem active_mask (i : V) : active (mask w) i = decide (0 < w i) := by fin_cases i <;> rfl
theorem valid_iff (b : Id) : valid (mask w) b = true ↔ 0 < w (kind b) := by
  simp only [valid,active_mask,decide_eq_true_eq]

structure Slot (w : V → ℕ) where
  base : Id
  pos : ℕ
  lt : pos < w (kind base)
deriving DecidableEq

theorem Slot.ext' {x y : Slot w} (b : x.base = y.base) (i : x.pos = y.pos) : x = y := by
  cases x; cases y; simp_all

def slotSigma : Slot w ≃ (b : Id) × Fin (w (kind b)) where
  toFun x := ⟨x.base,⟨x.pos,x.lt⟩⟩
  invFun x := ⟨x.1,x.2.val,x.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype (Slot w) := Fintype.ofEquiv _ (slotSigma w).symm

theorem valid_slot (x : Slot w) : valid (mask w) x.base = true := (valid_iff ..).mpr (Nat.zero_lt_of_lt x.lt)
theorem turn_pos (x : Slot w) : 0 < w (kind (turn (mask w) x.base)) :=
  (valid_iff ..).mp ((valid_turn ..).trans (valid_slot w x))

def next (x : Slot w) : Slot w :=
  if h : x.pos + 1 < w (kind x.base) then ⟨x.base,x.pos+1,h⟩ else ⟨turn (mask w) x.base,0,turn_pos w x⟩
def prev (x : Slot w) : Slot w :=
  if h : 0 < x.pos then ⟨x.base,x.pos-1,by have := x.lt; omega⟩ else
    ⟨turn (mask w) x.base,w (kind (turn (mask w) x.base))-1,by have := turn_pos w x; omega⟩

theorem prev_next (x : Slot w) : prev w (next w x) = x := by
  by_cases h : x.pos+1 < w (kind x.base)
  · simp only [next,dif_pos h,prev,Nat.zero_lt_succ,dif_pos,Nat.add_sub_cancel]
  · have eq : w (kind x.base) - 1 = x.pos := by have := x.lt; omega
    apply Slot.ext' <;> simp [next,h,prev,eq]
theorem next_prev (x : Slot w) : next w (prev w x) = x := by
  by_cases h : 0 < x.pos
  · have eq : x.pos-1+1=x.pos := by omega
    have small : x.pos-1+1 < w (kind x.base) := eq ▸ x.lt
    apply Slot.ext' <;> simp [prev,h,next,small,eq,x.lt]
  · have big : ¬ w (kind (turn (mask w) x.base))-1+1 < w (kind (turn (mask w) x.base)) := by omega
    have k : x.pos = 0 := by omega
    apply Slot.ext' <;> simp [prev,h,next,big,k]

def rot : Perm (Slot w) := ⟨next w,prev w,prev_next w,next_prev w⟩
def reverse (x : Slot w) : Slot w :=
  ⟨opp x.base,w (kind x.base)-1-x.pos,by rw [kind_opp]; have := x.lt; omega⟩
def flip : Perm (Slot w) := Function.Involutive.toPerm (f := reverse w) (by
  intro x; apply Slot.ext' <;> simp [reverse]; have := x.lt; omega)

def face := rot w * flip w
@[simp] theorem rotate (x : Slot w) : rot w x = next w x := rfl
@[simp] theorem reverse_dart (x : Slot w) : flip w x = reverse w x := rfl

theorem face_zero (x : Slot w) (h : x.pos = 0) :
    ((face w) x).base = outer (mask w) x.base ∧ ((face w) x).pos = 0 := by
  have big : ¬ w (kind x.base)-1+1 < w (kind x.base) := by omega
  simp [face,Perm.mul_apply,reverse,next,outer,h,big]

theorem face_inner (x : Slot w) (h : 0 < x.pos) :
    ((face w) x).base = opp x.base ∧ ((face w) x).pos = w (kind x.base)-x.pos := by
  have small : w (kind x.base)-1-x.pos+1 < w (kind x.base) := by have := x.lt; omega
  have eq : w (kind x.base)-1-x.pos+1 = w (kind x.base)-x.pos := by have := x.lt; omega
  simp [face,Perm.mul_apply,reverse,next,small,eq,show w (kind x.base)-x.pos < w (kind x.base) by omega]

theorem same_next {D : Type*} (p : Perm D) (x : D) : p.SameCycle x (p x) :=
  Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)

theorem invariant {D K : Type*} [Finite D] (p : Perm D) (v : D → K) (step : ∀ d,v (p d) = v d)
    {x y : D} (h : p.SameCycle x y) : v x = v y := by
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',Perm.mul_apply,step,← ih]

def quotientLabels {D K : Type*} (p : Perm D) (v : D → K)
    (sur : Function.Surjective v) (iff' : ∀ x y, v x = v y ↔ p.SameCycle x y) :
    Quot p.SameCycle ≃ K := Equiv.ofBijective
      (Quot.lift v (fun x y h => (iff' x y).mpr h))
      ⟨fun x y => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b h => Quot.sound ((iff' a b).mp h))),
       fun k => by obtain ⟨d,rfl⟩ := sur k; exact ⟨Quot.mk _ d,rfl⟩⟩

def start (b : Id) (h : 0 < w (kind b)) : Slot w := ⟨b,0,h⟩
def vertex (x : Slot w) := src x.base
theorem vertex_rot (x : Slot w) : vertex w (rot w x) = vertex w x := by
  unfold vertex
  rw [rotate,next]
  split <;> simp
theorem vertex_cover (h : covers (mask w) = true) : Function.Surjective (vertex w) := by
  intro i
  obtain ⟨b,vb,bi⟩ := vertex_exists _ h i
  exact ⟨start w b ((valid_iff ..).mp vb),bi⟩

theorem from_start (x : Slot w) :
    (rot w).SameCycle (start w x.base (Nat.zero_lt_of_lt x.lt)) x := by
  obtain ⟨b,k,h⟩ := x
  induction k with
  | zero => exact Perm.SameCycle.refl _ _
  | succ k ih =>
    have hk : k < w (kind b) := by omega
    let y : Slot w := ⟨b,k,hk⟩
    have eq : rot w y = ⟨b,k+1,h⟩ := by simp [rotate,next,y,h]
    exact (ih hk).trans (eq ▸ same_next (rot w) y)

theorem vertex_orbit (x y : Slot w) : vertex w x = vertex w y ↔ (rot w).SameCycle x y := by
  refine ⟨?_,invariant _ _ (vertex_rot w)⟩
  intro h
  rcases same_vertex _ _ _ (valid_slot w x) (valid_slot w y) h with b | b
  · have eq : start w x.base (Nat.zero_lt_of_lt x.lt) = start w y.base (Nat.zero_lt_of_lt y.lt) :=
      Slot.ext' _ b rfl
    exact (from_start w x).symm.trans (eq ▸ from_start w y)
  · let last : Slot w := ⟨x.base,w (kind x.base)-1,by have := x.lt; omega⟩
    have eq : rot w last = start w y.base (Nat.zero_lt_of_lt y.lt) := by
      have big : ¬ w (kind x.base)-1+1 < w (kind x.base) := by omega
      apply Slot.ext' <;> simp [rotate,next,last,start,b,big]
    have link : (rot w).SameCycle x last := (from_start w x).symm.trans (from_start w last)
    exact link.trans ((same_next (rot w) last).trans (eq ▸ from_start w y))

structure Gap (w : V → ℕ) where
  edge : V
  index : ℕ
  lt : index+1 < w edge
deriving DecidableEq

theorem Gap.ext' {p q : Gap w} (e : p.edge=q.edge) (k : p.index=q.index) : p=q := by
  cases p; cases q; simp_all

def gapSigma : Gap w ≃ (i : V) × Fin (w i - 1) where
  toFun p := ⟨p.edge,⟨p.index,by have := p.lt; omega⟩⟩
  invFun p := ⟨p.1,p.2.val,by have := p.2.isLt; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype (Gap w) := Fintype.ofEquiv _ (gapSigma w).symm
abbrev Outside := {b : Bool // b = true → full (mask w) = true}
abbrev Faces := Outside w ⊕ Gap w

def gapIndex (x : Slot w) : ℕ := if forward x.base then x.pos-1 else w (kind x.base)-1-x.pos

def faceLabel (x : Slot w) : Faces w :=
  if h : x.pos = 0 then Sum.inl ⟨side (mask w) x.base,fun ht => (Bool.and_eq_true_iff.mp ht).1⟩
  else Sum.inr ⟨kind x.base,gapIndex w x,by
    unfold gapIndex; split <;> have := x.lt <;> omega⟩

theorem gap_next (x : Slot w) (h : 0 < x.pos) : gapIndex w (face w x) = gapIndex w x := by
  obtain ⟨b,k⟩ := face_inner w x h
  simp only [gapIndex,b,k,forward_opp,kind_opp]
  cases forward x.base <;> simp <;> have := x.lt <;> omega

theorem label_next (x : Slot w) : faceLabel w (face w x) = faceLabel w x := by
  by_cases h : x.pos = 0
  · obtain ⟨base,k⟩ := face_zero w x h
    simp only [faceLabel,k,h,dif_pos,Sum.inl.injEq,Subtype.mk.injEq,base,
      face_side _ _ (valid_slot w x)]
  · have pos : 0 < x.pos := by omega
    obtain ⟨base,k⟩ := face_inner w x pos
    have nn : (face w x).pos ≠ 0 := by have := x.lt; omega
    rw [faceLabel,dif_neg nn,faceLabel,dif_neg h,Sum.inr.injEq]
    apply Gap.ext'
    · exact (congrArg kind base).trans (kind_opp _)
    · exact gap_next w x pos

theorem label_onto (cover : covers (mask w) = true) : Function.Surjective (faceLabel w) := by
  rintro (q | q)
  · obtain ⟨b,hb,hs⟩ := outside_exists _ cover q.val q.property
    refine ⟨start w b ((valid_iff ..).mp hb),?_⟩
    simp [faceLabel,start,hs]
  · obtain ⟨b,bi,hb⟩ := positive_id q.edge
    let x : Slot w := ⟨b,q.index+1,bi.symm ▸ q.lt⟩
    refine ⟨x,?_⟩
    rw [faceLabel,dif_neg (show x.pos ≠ 0 by simp [x]),Sum.inr.injEq]
    apply Gap.ext'
    · exact bi
    · simp [gapIndex,x,hb]

theorem power_boundary (x : Slot w) (h : x.pos = 0) (k : ℕ) :
    (((face w)^k) x).base = (outer (mask w))^[k] x.base ∧ (((face w)^k) x).pos = 0 := by
  induction k with
  | zero => exact ⟨rfl,h⟩
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply,Function.iterate_succ_apply']
    have step := face_zero w (((face w)^k) x) ih.2
    exact ⟨step.1.trans (congrArg _ ih.1),step.2⟩

private theorem inner_eq {x y : Slot w} (k : kind x.base = kind y.base)
    (eq : gapIndex w x = gapIndex w y) (sg : forward x.base = forward y.base)
    (hx : 0 < x.pos) (hy : 0 < y.pos) : x=y := by
  have base := id_of_kind_sign _ _ k sg
  apply Slot.ext' _ base
  have xlt := x.lt
  have ylt := y.lt
  rw [k] at xlt
  simp only [gapIndex,base] at eq
  cases flag : forward y.base <;> simp only [flag,Bool.false_eq_true,if_false,if_true] at eq <;> omega

theorem face_orbit (cover : covers (mask w) = true) (x y : Slot w) :
    faceLabel w x = faceLabel w y ↔ (face w).SameCycle x y := by
  refine ⟨?_, invariant _ _ (label_next w)⟩
  intro h
  by_cases hx : x.pos=0 <;> by_cases hy : y.pos=0
  · simp only [faceLabel,hx,hy,dif_pos,Sum.inl.injEq,Subtype.mk.injEq] at h
    obtain ⟨k,hk⟩ := outside_cycle _ cover _ _ (valid_slot w x) (valid_slot w y) h
    have step := power_boundary w x hx k
    have eq : ((face w)^k.val) x = y := Slot.ext' _ (step.1.trans hk) (step.2.trans hy.symm)
    exact ⟨k.val,by simpa only [zpow_natCast] using eq⟩
  · simp [faceLabel,hx,hy] at h
  · simp [faceLabel,hx,hy] at h
  · rw [faceLabel,dif_neg hx,faceLabel,dif_neg hy,Sum.inr.injEq] at h
    have k := congrArg Gap.edge h
    have eq := congrArg Gap.index h
    change kind x.base = kind y.base at k
    change gapIndex w x = gapIndex w y at eq
    by_cases sg : forward x.base = forward y.base
    · exact (inner_eq w k eq sg (by omega) (by omega)).sameCycle _
    · have pos : 0 < x.pos := by omega
      obtain ⟨b,pk⟩ := face_inner w x pos
      have sign : forward (face w x).base = forward y.base := by
        rw [b,forward_opp]
        cases sx : forward x.base <;> cases sy : forward y.base <;> simp_all
      have match' : face w x = y := inner_eq w (by rw [b,kind_opp,k])
        ((gap_next w x pos).trans eq) sign (by have := x.lt; omega) (by omega)
      exact match' ▸ same_next (face w) x

def total := w 0 + w 1 + w 2
theorem slot_card : Fintype.card (Slot w) = 2*total w := by
  rw [Fintype.card_congr (slotSigma w), Fintype.card_sigma]
  simp only [Fintype.card_fin,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero]
  change w 0 + (w 0 + (w 1 + (w 1 + (w 2 + w 2)))) = 2*(w 0 + w 1 + w 2)
  omega

def enumerate : Slot w ≃ Dart (total w) := Fintype.equivFinOfCardEq (slot_card w)

private theorem outside_card (p : Bool) : Fintype.card {b : Bool // b = true → p = true} =
    if p then 2 else 1 := by cases p <;> decide

theorem face_count (h : covers (mask w) = true) : Nat.card (Quot (face w).SameCycle) + 1 = total w := by
  rw [Nat.card_congr (quotientLabels _ _ (label_onto w h) (face_orbit w h)),Nat.card_sum,
    Nat.card_congr (gapSigma w),Nat.card_eq_fintype_card (α := Outside w),
    outside_card,Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [Fintype.card_fin,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero]
  change (if full (mask w) then 2 else 1) +
    ((w 0 - 1) + ((w 1 - 1) + (w 2 - 1))) + 1 = w 0 + w 1 + w 2
  unfold mask at h ⊢
  generalize w 0 = a at h ⊢
  generalize w 1 = b at h ⊢
  generalize w 2 = c at h ⊢
  cases a <;> cases b <;> cases c <;> simp_all [covers,full] <;> omega


end ThreeVertexMaps.Bundles

namespace ThreeVertexMaps.Classification

open Equiv Finset OMA.S_oeis_a006428 ThreeVertexMaps.Bundles
open scoped Classical

theorem registers {n : ℕ} (M : Map (n+1)) (hb : M.Bridgeless) {T : Finset (Dart (n+1))}
    (ht : M.Tree T) : IsTreeRootedMap n M.rot M.flip T := by
  have vert : numCycles M.rot = 3 := (Nat.card_congr (quotientLabels _ _ M.onto M.orbit)).trans (Nat.card_fin 3)
  have f := M.euler
  refine ⟨fun x=> ⟨M.invol x,M.flip_ne x⟩,M.conn,vert,by omega,fun d h =>
    M.loopless _ ((M.orbit ..).mpr h),hb,ht⟩

theorem inter_same {D K : Type*} [Finite D] [Finite K] (e : D ≃ K) (p : Perm D) (q : Perm K)
    (comm : ∀ x, e (p x) = q (e x)) (x y : D) : p.SameCycle x y ↔ q.SameCycle (e x) (e y) := by
  have pow (k : ℕ) (d : D) : e ((p^k) d) = (q^k) (e d) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',pow_succ' q,Perm.mul_apply,Perm.mul_apply,comm,ih]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    exact ⟨(k:ℤ),by rw [zpow_natCast,← pow,hk]⟩
  · intro h
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    exact ⟨(k:ℤ),by rw [zpow_natCast]; exact e.injective ((pow k x).trans hk)⟩

theorem reindex_cycle {D K : Type*} [Finite D] [Finite K] (e : D ≃ K) (p : Perm D) (x y : K) :
    (e.permCongr p).SameCycle x y ↔ p.SameCycle (e.symm x) (e.symm y) := by
  simpa only [Equiv.apply_symm_apply] using (inter_same e p (e.permCongr p)
    (fun d => by simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply]) (e.symm x) (e.symm y)).symm

theorem reindex_count {D K : Type*} [Finite D] [Finite K] (e : D ≃ K) (p : Perm D) :
    Nat.card (Quot (e.permCongr p).SameCycle) = Nat.card (Quot p.SameCycle) := by
  let v (x : K) := Quot.mk p.SameCycle (e.symm x)
  have onto : Function.Surjective v := by
    intro q
    induction q using Quot.inductionOn with
    | h x => exact ⟨e x,by simp [v]⟩
  apply Nat.card_congr (quotientLabels _ v onto _)
  intro x y
  rw [reindex_cycle]
  exact ⟨fun h => (Perm.SameCycle.equivalence p).eqvGen_iff.mp (Quot.eqvGen_exact h), Quot.sound⟩

/-- Move a rotation system on an explicit finite dart type into the catalogue's exact Fin type. -/
def reindex {D : Type*} [Finite D] {E : ℕ} (e : D ≃ Dart E)
    (p q : Perm D) (v : D → V) (sur : Function.Surjective v)
    (orbit : ∀ x y, v x = v y ↔ p.SameCycle x y) (inv : ∀ x,q (q x) = x)
    (loop : ∀ x,v x ≠ v (q x)) (euler : Nat.card (Quot (p*q).SameCycle)+1=E) : Map E := by
  let σ := e.permCongr p
  let α := e.permCongr q
  let g := v ∘ e.symm
  have onto : Function.Surjective g := sur.comp e.symm.surjective
  have o (x y) : g x = g y ↔ σ.SameCycle x y := (orbit ..).trans (reindex_cycle e p x y).symm
  have l (x) : g x ≠ g (α x) := by simpa only [g,Function.comp_apply,α,Equiv.permCongr_apply,Equiv.symm_apply_apply] using loop (e.symm x)
  refine ⟨σ,α,g,onto,o,?_,l,?_,?_⟩
  · intro x
    simp [α,Equiv.permCongr_apply,inv]
  · apply (connected_iff_touches _ _ _ onto o l Set.univ (fun _ _ => Set.mem_univ _)).mpr
    intro i
    obtain ⟨x,hx⟩ := onto i
    exact ⟨x,Set.mem_univ _,hx⟩
  · change Nat.card (Quot (e.permCongr p * e.permCongr q).SameCycle)+1 = E
    rw [← Equiv.permCongr_mul,reindex_count,euler]

def admissible (w : V → ℕ) : Prop := ∀ i, 2 ≤ w i + w (Map.predV i)

theorem cover_of_admissible {w : V → ℕ} (adm : admissible w) : covers (mask w) = true := by
  have h0 := adm 0
  have h1 := adm 1
  have h2 := adm 2
  change 2 ≤ w 0 + w 2 at h0
  change 2 ≤ w 1 + w 0 at h1
  change 2 ≤ w 2 + w 1 at h2
  by_cases a : w 0 = 0 <;> by_cases b : w 1 = 0 <;> by_cases c : w 2 = 0 <;>
    simp [covers,mask,Nat.pos_iff_ne_zero,a,b,c] <;> omega

def realize (w : V → ℕ) (cover : covers (mask w) = true) : Map (total w) :=
  reindex (enumerate w) (rot w) (flip w) (vertex w) (vertex_cover _ cover) (vertex_orbit w)
    (fun x => by change (flip w).symm (flip w x) = x; exact Equiv.symm_apply_apply _ _)
    (fun x => src_ne x.base) (face_count w cover)

private def direct : V → Id := ![0,2,4]
private theorem direct_kind (i : V) : kind (direct i) = i := by decide +revert
private theorem direct_pair (b : Id) (i : V) : (src b,src (opp b)) = (i,Map.succV i) ↔ b = direct i := by
  decide +revert

theorem realize_weight (w : V → ℕ) (cover : covers (mask w) = true) (i : V) :
    (realize w cover).weight i = w i := by
  let M := realize w cover
  let e := enumerate w
  have pair (d : Slot w) : M.pair (e d) = (src d.base,src (opp d.base)) := by
    change (vertex w (e.symm (e d)), vertex w (e.symm ((e.permCongr (flip w)) (e d)))) = _
    simp only [Equiv.symm_apply_apply,Equiv.permCongr_apply,vertex,reverse_dart,reverse]
  let mk (k : Fin (w i)) : Slot w := ⟨direct i,k.val,(direct_kind i).symm ▸ k.isLt⟩
  let make (k : Fin (w i)) : M.B i := ⟨e (mk k),(M.mem_bundle ..).mpr
    ((pair _).trans ((direct_pair _ i).mpr rfl))⟩
  have inj : Function.Injective make := by
    intro x y h
    exact Fin.ext (congrArg Slot.pos (e.injective (congrArg Subtype.val h)))
  have onto : Function.Surjective make := by
    intro ⟨d,hd⟩
    let x := e.symm d
    have p := (M.mem_bundle ..).mp hd
    have pd : M.pair (e x) = (i,Map.succV i) := by
      simpa only [x,Equiv.apply_symm_apply] using p
    have b : x.base = direct i := (direct_pair _ i).mp ((pair x).symm.trans pd)
    let k : Fin (w i) := ⟨x.pos,by have h := x.lt; rw [b,direct_kind] at h; exact h⟩
    refine ⟨k,Subtype.ext ?_⟩
    change e (mk k) = d
    rw [← e.apply_symm_apply d]
    exact congrArg e (Slot.ext' _ b.symm rfl)
  have hc := Fintype.card_of_bijective (f := make) ⟨inj,onto⟩
  change (M.bundle (i,Map.succV i)).card = w i
  simpa only [Fintype.card_fin,Fintype.card_coe] using hc.symm

theorem realize_admissible {E : ℕ} (w : V → ℕ) (sum : total w = E) (adm : admissible w) :
    ∃ M : Map E, (∀ i,M.weight i = w i) ∧ M.Bridgeless := by
  subst E
  let M := realize w (cover_of_admissible adm)
  have weights (i) : M.weight i = w i := realize_weight ..
  refine ⟨M,weights,M.bridgeless_iff_degree.mpr ?_⟩
  intro i
  rw [M.degree_weight,weights,weights]
  exact adm i

namespace Map
variable {E F : ℕ} {M : Map E} {N : Map F} {e : Dart E ≃ Dart F}

theorem IsIso.tree_image (he : M.IsIso N e) {T : Finset (Dart E)} (ht : M.Tree T) :
    N.Tree (T.image e) := by
  obtain ⟨closed,card,conn⟩ := ht
  have cl (x) (hx : x ∈ T.image e) : N.flip x ∈ T.image e := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [← he.reversal]
    exact mem_image_of_mem _ (closed _ hy)
  refine ⟨cl,by rw [card_image_of_injective _ e.injective,card],?_⟩
  apply (connected_iff_touches _ _ _ N.onto N.orbit N.loopless _ cl).mpr
  intro i
  obtain ⟨d,hd,v⟩ := (connected_iff_touches _ _ _ M.onto M.orbit M.loopless _ closed).mp conn i
  exact ⟨e d,mem_image_of_mem _ hd,(he.labels d).trans v⟩

theorem IsIso.bridges (he : M.IsIso N e) (hb : M.Bridgeless) : N.Bridgeless := by
  apply N.bridgeless_iff_degree.mpr
  intro i
  have h := M.bridgeless_iff_degree.mp hb i
  rw [M.degree_weight] at h
  rw [N.degree_weight]
  simpa only [weight,IsIso.multiplicity M N he] using h

def move (M : Map E) (p : Perm (Dart E)) : Map E :=
  reindex p M.rot M.flip M.vertex M.onto M.orbit M.invol M.loopless M.euler

theorem move_iso (M : Map E) (p : Perm (Dart E)) : M.IsIso (M.move p) p := by
  constructor
  · intro d
    change M.vertex (p.symm (p d)) = _
    simp
  · intro d
    change p (M.rot d) = p.permCongr M.rot (p d)
    simp
  · intro d
    change p (M.flip d) = p.permCongr M.flip (p d)
    simp

theorem labels_forced (M : Map E) (N : Map F) (e : Dart E ≃ Dart F)
    (rot : ∀ d,e (M.rot d) = N.rot (e d)) (flip : ∀ d,e (M.flip d) = N.flip (e d))
    (r : Dart E) (h0 : M.vertex r=0) (h1 : M.vertex (M.flip r)=1)
    (k0 : N.vertex (e r)=0) (k1 : N.vertex (N.flip (e r))=1) : M.IsIso N e := by
  refine ⟨?_,rot,flip⟩
  intro d
  have h (x : Dart E) :
      N.vertex (e d) = N.vertex (e x) ↔ M.vertex d = M.vertex x := by
    rw [N.orbit,M.orbit]
    exact (inter_same e _ _ rot d x).symm
  have at0 := h r
  have at1 := h (M.flip r)
  rw [k0,h0] at at0
  rw [flip,k1,h1] at at1
  have ident (a b : V) (z : a=0 ↔ b=0) (o : a=1 ↔ b=1) : a=b := by decide +revert
  exact ident _ _ at0 at1
end Map

abbrev Raw (n : ℕ) := {x : Structure n // IsTreeRootedMap n x.1 x.2.1 x.2.2}
def root (n : ℕ) : Dart (n+1) := ⟨0,by omega⟩

structure Carries {n : ℕ} (X Y : Structure n) (e : Perm (Dart (n+1))) : Prop where
  rot : ∀ x,e (X.1 x) = Y.1 (e x)
  flip : ∀ x,e (X.2.1 x) = Y.2.1 (e x)
  tree : Y.2.2 = X.2.2.image e

namespace Carries
variable {n : ℕ} {X Y Z : Structure n} {e f : Perm (Dart (n+1))}
theorem identity (X : Structure n) : Carries X X (Equiv.refl _) :=
  ⟨fun _=>rfl,fun _=>rfl,by simp⟩
theorem comp (he : Carries X Y e) (hf : Carries Y Z f) : Carries X Z (e.trans f) := by
  refine ⟨fun x => ?_,fun x => ?_,?_⟩
  · simp only [Equiv.trans_apply,he.rot,hf.rot]
  · simp only [Equiv.trans_apply,he.flip,hf.flip]
  · rw [hf.tree,he.tree,image_image]
    rfl
theorem inverse (he : Carries X Y e) : Carries Y X e.symm := by
  refine ⟨fun x => e.injective ?_,fun x => e.injective ?_,?_⟩
  · simp only [Equiv.apply_symm_apply,he.rot]
  · simp only [Equiv.apply_symm_apply,he.flip]
  · rw [he.tree,image_image]
    simp
end Carries

theorem rooted_iff {n} (X Y : Structure n) :
    RootedIso n X Y ↔ ∃ e, Carries X Y e ∧ e (root n) = root n := by
  constructor
  · rintro ⟨e,hr,h,ht⟩
    exact ⟨e,⟨fun x => (h x).1.symm,fun x => (h x).2.symm,ht⟩,hr⟩
  · rintro ⟨e,h,hr⟩
    exact ⟨e,hr,fun x => ⟨(h.rot x).symm,(h.flip x).symm⟩,h.tree⟩

theorem rooted_equivalence (n : ℕ) : Equivalence (fun x y : Raw n => RootedIso n x.val y.val) where
  refl x := (rooted_iff ..).mpr ⟨Equiv.refl _,Carries.identity _,rfl⟩
  symm := by
    intro x y h
    obtain ⟨e,c,hr⟩ := (rooted_iff ..).mp h
    exact (rooted_iff ..).mpr ⟨e.symm,c.inverse, e.symm_apply_eq.mpr hr.symm⟩
  trans := by
    intro x y z h g
    obtain ⟨e,c,hr⟩ := (rooted_iff ..).mp h
    obtain ⟨f,d,hs⟩ := (rooted_iff ..).mp g
    exact (rooted_iff ..).mpr ⟨e.trans f,c.comp d,(congrArg f hr).trans hs⟩

def dataOf {n} (M : Map (n+1)) (T : Finset (Dart (n+1))) : Structure n := (M.rot,M.flip,T)
def normalize {n} (M : Map (n+1)) (bridge : M.Bridgeless) (r : Dart (n+1))
    (T : Finset (Dart (n+1))) (tree : M.Tree T) : Raw n :=
  let p := Equiv.swap r (root n)
  let N := M.move p
  let h := M.move_iso p
  ⟨dataOf N (T.image p),registers N (h.bridges bridge) (h.tree_image tree)⟩

theorem normalize_carries {n} (M : Map (n+1)) (hb : M.Bridgeless) (r : Dart (n+1)) {T}
    (ht : M.Tree T) : Carries (dataOf M T) (normalize M hb r T ht).val (Equiv.swap r (root n)) :=
  ⟨(M.move_iso _).rotation,(M.move_iso _).reversal,rfl⟩

theorem root_labelling {n} (x : Raw n) :
    ∃ L : Quot x.val.1.SameCycle ≃ V, lab L (root n)=0 ∧ lab L (x.val.2.1 (root n))=1 := by
  let L := chooseLabels x.property
  let M := ofRegistered x.property L
  let r := root n
  let a := M.vertex r
  let b := M.vertex (M.flip r)
  let s := Equiv.swap a 0
  have ab : a≠b := M.loopless _
  have neq : s b ≠ 0 := by
    have hz : s a = 0 := Equiv.swap_apply_left ..
    exact fun h => ab (s.injective (hz.trans h.symm))
  let t := Equiv.swap (s b) 1
  refine ⟨(L.trans s).trans t,?_,?_⟩
  · change t (s a) = 0
    rw [show s a = 0 from Equiv.swap_apply_left ..]
    exact Equiv.swap_apply_of_ne_of_ne neq.symm (by decide)
  · change t (s b) = 1
    exact Equiv.swap_apply_left ..


end ThreeVertexMaps.Classification

/-! Finite summation over ordered triples, including the six bridge corrections. -/
namespace ThreeVertexMaps.Triples
open Finset
open scoped Classical

structure Triple (E : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  total : a+b+c=E
deriving DecidableEq

theorem Triple.ext' {E} {s t : Triple E} (ha : s.a=t.a) (hb : s.b=t.b) (hc : s.c=t.c) : s=t := by
  cases s; cases t; simp_all

def triangle (E : ℕ) : Triple E ≃ (s : Fin (E+1)) × Fin (s.val+1) where
  toFun t := ⟨⟨t.a+t.b,by have := t.total; omega⟩,⟨t.a,by change t.a < t.a+t.b+1; omega⟩⟩
  invFun z := ⟨z.2.val,z.1.val-z.2.val,E-z.1.val,by have := z.2.isLt; have := z.1.isLt; omega⟩
  left_inv t := by apply Triple.ext' <;> simp <;> have := t.total <;> omega
  right_inv z := by
    obtain ⟨⟨k,hk⟩,⟨a,ha⟩⟩ := z
    dsimp
    change a < k+1 at ha
    have eq : a+(k-a)=k := by omega
    apply Sigma.ext (Fin.ext eq)
    exact (Fin.heq_ext_iff (congrArg (·+1) eq)).mpr rfl
instance (E : ℕ) : Fintype (Triple E) := Fintype.ofEquiv _ (triangle E).symm

variable {E : ℕ}
def cycle (E : ℕ) : Equiv.Perm (Triple E) where
  toFun t := ⟨t.b,t.c,t.a,by have := t.total; omega⟩
  invFun t := ⟨t.c,t.a,t.b,by have := t.total; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Good (t : Triple E) : Prop := 2 ≤ t.a+t.b ∧ 2 ≤ t.b+t.c ∧ 2 ≤ t.c+t.a
def trees (t : Triple E) : ℕ := t.a*t.b+t.b*t.c+t.c*t.a
def marked (t : Triple E) : ℕ := if Good t then trees t else 0
def count (E : ℕ) := ∑ t : Triple E, t.a * marked t

theorem good_cycle (t : Triple E) : Good (cycle E t) ↔ Good t := by
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  simp only [Good,cycle,Equiv.coe_fn_mk]
  tauto

theorem marked_cycle (t : Triple E) : marked (cycle E t)=marked t := by
  unfold marked
  rw [good_cycle]
  by_cases h : Good t
  · simp only [if_pos h,trees,cycle,Equiv.coe_fn_mk]; omega
  · simp only [if_neg h]

theorem root_sum (E : ℕ) : 3*count E = E * ∑ t : Triple E, marked t := by
  have ab : (∑ t : Triple E,t.b*marked t) = ∑ t : Triple E,t.a*marked t := by
    have h := Equiv.sum_comp (cycle E) (fun t : Triple E => t.a*marked t)
    change (∑ t : Triple E,t.b*marked (cycle E t)) = _ at h
    simpa only [marked_cycle] using h
  have bc : (∑ t : Triple E,t.c*marked t) = ∑ t : Triple E,t.b*marked t := by
    have h := Equiv.sum_comp (cycle E) (fun t : Triple E => t.b*marked t)
    change (∑ t : Triple E,t.c*marked (cycle E t)) = _ at h
    simpa only [marked_cycle] using h
  have total : (∑ t : Triple E,(t.a*marked t+t.b*marked t+t.c*marked t)) =
      E * ∑ t : Triple E,marked t := by
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    rw [← Nat.add_mul,← Nat.add_mul,t.total]
  rw [sum_add_distrib,sum_add_distrib,bc,ab] at total
  unfold count
  omega

theorem all_pairs (E : ℕ) : ∑ t : Triple E, ((t.a*t.b : ℕ):ℚ) =
    ∑ s ∈ range (E+1), ThreeVertexMaps.pairWeight s := by
  rw [← (triangle E).symm.sum_comp (fun t : Triple E => ((t.a*t.b : ℕ):ℚ)),Fintype.sum_sigma]
  have at_s (s : Fin (E+1)) : (∑ i : Fin (s.val+1), ((i.val*(s.val-i.val):ℕ):ℚ)) =
      ThreeVertexMaps.pairWeight s.val := by
    have reduce (i : Fin (s.val+1)) : ((i.val*(s.val-i.val):ℕ):ℚ) =
        (i.val:ℚ)*((s.val:ℚ)-i.val) := by
      rw [Nat.cast_mul,Nat.cast_sub (by have := i.isLt; omega)]
    simp_rw [reduce]
    exact Fin.sum_univ_eq_sum_range (fun i => (i:ℚ)*((s.val:ℚ)-i)) _
  change (∑ s : Fin (E+1), ∑ i : Fin (s.val+1), ((i.val*(s.val-i.val):ℕ):ℚ)) = _
  simp_rw [at_s]
  exact Fin.sum_univ_eq_sum_range ThreeVertexMaps.pairWeight _

theorem unrestricted (E : ℕ) : (∑ t : Triple E, (trees t : ℚ)) =
    3 * ∑ s ∈ range (E+1), ThreeVertexMaps.pairWeight s := by
  have a := Equiv.sum_comp (cycle E) (fun t : Triple E => ((t.a*t.b:ℕ):ℚ))
  have b := Equiv.sum_comp (cycle E) (fun t : Triple E => ((t.b*t.c:ℕ):ℚ))
  change (∑ t : Triple E, ((t.b*t.c:ℕ):ℚ)) = ∑ t : Triple E, ((t.a*t.b:ℕ):ℚ) at a
  change (∑ t : Triple E, ((t.c*t.a:ℕ):ℚ)) = ∑ t : Triple E, ((t.b*t.c:ℕ):ℚ) at b
  simp only [trees,Nat.cast_add,sum_add_distrib]
  rw [b,a,all_pairs]
  ring

def exception (E : ℕ) (h : 3 ≤ E) : Fin 6 → Triple E :=
  ![⟨0,1,E-1,by omega⟩,⟨1,E-1,0,by omega⟩,⟨E-1,0,1,by omega⟩,
    ⟨1,0,E-1,by omega⟩,⟨0,E-1,1,by omega⟩,⟨E-1,1,0,by omega⟩]

theorem exception_inj (h : 3 ≤ E) : Function.Injective (exception E h) := by
  let index (t : Triple E) : Fin 6 :=
    if t.a=0 then (if t.b=1 then 0 else 4) else
    if t.a=1 then (if t.b=0 then 3 else 1) else (if t.b=0 then 2 else 5)
  have inv : Function.LeftInverse index (exception E h) := by
    intro i
    have nz : E-1 ≠ 0 := by omega
    have no : E-1 ≠ 1 := by omega
    fin_cases i <;> simp [index,exception,nz,no]
  exact inv.injective

theorem exception_value (h : 3 ≤ E) (i : Fin 6) :
    ¬Good (exception E h i) ∧ trees (exception E h i) = E-1 := by
  fin_cases i <;> simp [exception,Good,trees] <;> omega

theorem identify_bad (h : 3 ≤ E) (t : Triple E) (hg : ¬Good t) (v : trees t ≠ 0) :
    ∃ i, exception E h i=t := by
  have tot := t.total
  have nz1 : t.a ≠ 0 ∨ t.b ≠ 0 := by by_contra! hz; exact v (by simp [trees,hz.1,hz.2])
  have nz2 : t.b ≠ 0 ∨ t.c ≠ 0 := by by_contra! hz; exact v (by simp [trees,hz.1,hz.2])
  have nz3 : t.c ≠ 0 ∨ t.a ≠ 0 := by by_contra! hz; exact v (by simp [trees,hz.1,hz.2])
  unfold Good at hg
  have options : (t.a=0 ∧ t.b=1) ∨ (t.b=0 ∧ t.a=1) ∨ (t.b=0 ∧ t.c=1) ∨
      (t.c=0 ∧ t.b=1) ∨ (t.c=0 ∧ t.a=1) ∨ (t.a=0 ∧ t.c=1) := by omega
  rcases options with hx|hx|hx|hx|hx|hx
  all_goals obtain ⟨ha,hb⟩ := hx
  · exact ⟨0,by apply Triple.ext' <;> simp [exception] <;> omega⟩
  · exact ⟨3,by apply Triple.ext' <;> simp [exception] <;> omega⟩
  · exact ⟨2,by apply Triple.ext' <;> simp [exception] <;> omega⟩
  · exact ⟨5,by apply Triple.ext' <;> simp [exception] <;> omega⟩
  · exact ⟨1,by apply Triple.ext' <;> simp [exception] <;> omega⟩
  · exact ⟨4,by apply Triple.ext' <;> simp [exception] <;> omega⟩

theorem correction (h : 3 ≤ E) : (∑ t : Triple E,marked t) + 6*(E-1) = ∑ t : Triple E, trees t := by
  let D := univ.image (exception E h)
  have card : D.card=6 := by simp [D,card_image_of_injective _ (exception_inj h)]
  have point (t : Triple E) : marked t + (if t ∈ D then E-1 else 0) = trees t := by
    by_cases mem : t ∈ D
    · obtain ⟨i,_,rfl⟩ := mem_image.mp mem
      obtain ⟨bad,val⟩ := exception_value h i
      simp only [marked,if_neg bad,if_pos mem,zero_add,val]
    · rw [if_neg mem,Nat.add_zero,marked]
      by_cases g : Good t
      · rw [if_pos g]
      · rw [if_neg g]; by_contra ne
        obtain ⟨i,eq⟩ := identify_bad h t g (Ne.symm ne)
        exact mem (mem_image.mpr ⟨i,mem_univ _,eq⟩)
  have sum := Finset.sum_congr (s₁:=univ) rfl (fun t _ => point t)
  rw [sum_add_distrib] at sum
  have ind : (∑ t : Triple E, if t ∈ D then E-1 else 0) = 6*(E-1) := by
    rw [← sum_filter]; simp [card]
  rwa [ind] at sum

theorem final_formula : (∀ n : ℕ, 2 ≤ n → OMA.S_oeis_a006428.a n = count (n+1)) →
    ThreeVertexMaps.Formula := by
  intro h
  apply ThreeVertexMaps.from_rotation_count
  intro n hn
  have root := root_sum (n+1)
  have corr := correction (E:=n+1) (by omega)
  have hroot := congrArg (fun k : ℕ => (k:ℚ)) root
  have hcorr := congrArg (fun k : ℕ => (k:ℚ)) corr
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Nat.cast_sum,Nat.add_sub_cancel] at hroot hcorr
  rw [unrestricted] at hcorr
  rw [h n hn]
  linear_combination 2 * hroot + 2 * ((n:ℚ)+1) * hcorr

end ThreeVertexMaps.Triples

/-! Code an isomorphism class by its root-normalized vertex labels, root dart and tree. -/
namespace ThreeVertexMaps.Enumeration
open Equiv Finset OMA.S_oeis_a006428 ThreeVertexMaps.Classification ThreeVertexMaps.Triples
open scoped Classical

variable {E n : ℕ}
def weights (t : Triple E) : V → ℕ := ![t.a,t.b,t.c]
def triple (M : Map E) : Triple E := ⟨M.weight 0,M.weight 1,M.weight 2,M.weight_sum⟩

theorem weights_triple (M : Map E) (i : V) : weights (triple M) i = M.weight i := by fin_cases i <;> rfl
theorem weights_good {t : Triple E} : Good t ↔ admissible (weights t) := by
  constructor
  · rintro ⟨ab,bc,ca⟩ i
    fin_cases i
    · change 2 ≤ t.a+t.c; omega
    · change 2 ≤ t.b+t.a; omega
    · change 2 ≤ t.c+t.b; omega
  · intro h
    have a := h 0; have b := h 1; have c := h 2
    change 2 ≤ t.a+t.c at a
    change 2 ≤ t.b+t.a at b
    change 2 ≤ t.c+t.b at c
    exact ⟨by omega,by omega,by omega⟩

abbrev GoodTriple (E : ℕ) := {t : Triple E // Good t}
private theorem model_exists (t : GoodTriple E) :
    ∃ M : Map E, (∀ i,M.weight i = weights t.val i) ∧ M.Bridgeless :=
  realize_admissible (weights t.val) t.val.total (weights_good.mp t.property)

def model (t : GoodTriple E) := Classical.choose (model_exists t)
theorem model_weight (t : GoodTriple E) (i) : (model t).weight i = weights t.val i :=
  (Classical.choose_spec (model_exists t)).1 i
theorem model_bridge (t : GoodTriple E) : (model t).Bridgeless := (Classical.choose_spec (model_exists t)).2

abbrev Codes (n : ℕ) := (t : GoodTriple (n+1)) × ((model t).B 0 × {T // (model t).Tree T})
abbrev Classes (n : ℕ) := Quot (fun X Y : Raw n => RootedIso n X.val Y.val)

def representative (c : Codes n) : Raw n :=
  normalize (model c.1) (model_bridge _) c.2.1.val c.2.2.val c.2.2.property
def decode (c : Codes n) : Classes n := Quot.mk _ (representative c)

private theorem liftIso (c d : Codes n) (h : decode c = decode d) :
    ∃ e : Perm (Dart (n+1)), Carries (dataOf (model c.1) c.2.2.val) (dataOf (model d.1) d.2.2.val) e ∧
      e c.2.1.val = d.2.1.val := by
  have rel := (rooted_equivalence n).eqvGen_iff.mp (Quot.eqvGen_exact h)
  obtain ⟨π,ch,zero⟩ := (rooted_iff _ _).mp rel
  let p := Equiv.swap c.2.1.val (root n)
  let q := Equiv.swap d.2.1.val (root n)
  have first := normalize_carries (model c.1) (model_bridge _) c.2.1.val c.2.2.property
  have last := normalize_carries (model d.1) (model_bridge _) d.2.1.val d.2.2.property
  refine ⟨p.trans (π.trans q.symm),first.comp (ch.comp last.inverse),?_⟩
  change q.symm (π (p c.2.1.val)) = _
  rw [show p c.2.1.val = root n from Equiv.swap_apply_left ..,zero]
  exact q.symm_apply_eq.mpr (Equiv.swap_apply_left ..).symm

theorem decode_injective (n) : Function.Injective (decode (n:=n)) := by
  rintro ⟨t,r,T⟩ ⟨u,s,U⟩ eq
  obtain ⟨e,carry,er⟩ := liftIso _ _ eq
  have pair1 := ((model t).mem_bundle ..).mp r.property
  have pair2 := ((model u).mem_bundle ..).mp s.property
  change (model t).pair r.val = (0,1) at pair1
  change (model u).pair s.val = (0,1) at pair2
  change e r.val = s.val at er
  have he : (model t).IsIso (model u) e :=
    Map.labels_forced _ _ e carry.rot carry.flip r.val (congrArg Prod.fst pair1) (congrArg Prod.snd pair1)
      (er.symm ▸ congrArg Prod.fst pair2) (er.symm ▸ congrArg Prod.snd pair2)
  have hw (i : V) : weights t.val i = weights u.val i := by
    rw [← model_weight,← model_weight]
    exact Map.IsIso.multiplicity _ _ he _ _
  have tu : t=u := Subtype.ext (Triple.ext' (hw 0) (hw 1) (hw 2))
  subst u
  have id : e = Equiv.refl _ := (model t).iso_unique (model t) he ⟨fun _=>rfl,fun _=>rfl,fun _=>rfl⟩
  have roots : r=s := Subtype.ext (by simpa only [id,Equiv.refl_apply] using er)
  have trees : T=U := by
    apply Subtype.ext
    have eq' := carry.tree
    change U.val = T.val.image e at eq'
    simpa [id] using eq'.symm
  rw [roots,trees]

theorem decode_surjective (n) : Function.Surjective (decode (n:=n)) := by
  intro C
  induction C using Quot.inductionOn with
  | h X =>
    obtain ⟨L,l0,l1⟩ := root_labelling X
    let M := ofRegistered X.property L
    have br : M.Bridgeless := X.property.2.2.2.2.2.1
    have ht : M.Tree X.val.2.2 := X.property.2.2.2.2.2.2
    have good : Good (triple M) := by
      apply weights_good.mpr
      intro i
      rw [weights_triple,weights_triple,← M.degree_weight]
      exact M.bridgeless_iff_degree.mp br i
    let t : GoodTriple (n+1) := ⟨triple M,good⟩
    have hw (i) : M.weight i = (model t).weight i := by rw [model_weight]; exact (weights_triple ..).symm
    obtain ⟨e,he⟩ := M.iso_of_three_multiplicities (model t) (hw 0) (hw 1) (hw 2)
    let r : (model t).B 0 := ⟨e (root n),((model t).mem_bundle ..).mpr
      ((Map.IsIso.pair M _ he _).trans (Prod.ext l0 l1))⟩
    let T : {T // (model t).Tree T} := ⟨X.val.2.2.image e,he.tree_image ht⟩
    let code : Codes n := ⟨t,r,T⟩
    refine ⟨code,Eq.symm (Quot.sound ((rooted_iff ..).mpr ?_))⟩
    have c : Carries X.val (dataOf (model t) T.val) e := ⟨he.rotation,he.reversal,rfl⟩
    let p := Equiv.swap r.val (root n)
    refine ⟨e.trans p,c.comp (normalize_carries (model t) (model_bridge _) r.val T.property),?_⟩
    exact Equiv.swap_apply_left ..

theorem card_codes (n : ℕ) : Nat.card (Codes n) = count (n+1) := by
  classical
  rw [Nat.card_sigma]
  have term (t : GoodTriple (n+1)) : Nat.card ((model t).B 0 × {T // (model t).Tree T}) =
      t.val.a * trees t.val := by
    rw [Nat.card_prod,(model t).card_trees,Nat.card_eq_fintype_card,Fintype.card_coe]
    change (model t).weight 0 * _ = _
    simp only [model_weight]
    rfl
  simp_rw [term]
  unfold count
  let S := univ.filter (Good (E:=n+1))
  have left : (∑ t : GoodTriple (n+1), t.val.a*trees t.val) =
      ∑ t ∈ S, t.a*trees t := by
    change (∑ t : {t // Good t}, (t.val : Triple (n+1)).a * trees t.val) = _
    exact Finset.sum_bij (fun t _ => t.val)
      (fun t _ => mem_filter.mpr ⟨mem_univ _,t.property⟩)
      (fun _ _ _ _ eq => Subtype.ext eq)
      (fun t ht => ⟨⟨t,(mem_filter.mp ht).2⟩,mem_univ _,rfl⟩)
      (fun _ _ => rfl)
  rw [left,show S = univ.filter (Good (E:=n+1)) from rfl,sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases h : Good t <;> simp [marked,h]

theorem enumerates (n : ℕ) : a n = count (n+1) := by
  change Nat.card (Classes n) = _
  rw [← Nat.card_congr (Equiv.ofBijective decode ⟨decode_injective n,decode_surjective n⟩),card_codes]

theorem full_proof : ThreeVertexMaps.Formula :=
  final_formula (fun n _ => enumerates n)


end ThreeVertexMaps.Enumeration

theorem OMA.solution : type_of% @OMA.S_oeis_a006428.main :=
  ThreeVertexMaps.Enumeration.full_proof
