import OMAReductions.R_oeis_a194435_R1
import Mathlib


-- Credit: @JohannesDav
namespace ToothpickPascal
open scoped symmDiff

def advance (r : ℤ) (A : Finset ℤ) : Finset ℤ :=
  A.image (· + r) ∆ A.image (· - r)

def S (s : ℕ) : Finset ℤ := (advance 1)^[s] {0}

theorem S_zero : S 0 = {0} := rfl

theorem S_succ (s : ℕ) : S (s+1) = advance 1 (S s) :=
  Function.iterate_succ_apply' ..

theorem mem_advance (x r : ℤ) (A : Finset ℤ) :
    x ∈ advance r A ↔ (x-r ∈ A ∧ x+r ∉ A) ∨ (x+r ∈ A ∧ x-r ∉ A) := by
  have plus : x ∈ A.image (· + r) ↔ x-r ∈ A := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨a,ha,e⟩ => by rwa [← e, add_sub_cancel_right],
      fun h => ⟨_,h,sub_add_cancel ..⟩⟩
  have minus : x ∈ A.image (· - r) ↔ x+r ∈ A := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨a,ha,e⟩ => by rwa [← e, sub_add_cancel],
      fun h => ⟨_,h,add_sub_cancel_right ..⟩⟩
  simp only [advance,Finset.mem_symmDiff,plus,minus]

theorem advance_twice (r : ℤ) (A : Finset ℤ) :
    advance r (advance r A) = advance (2*r) A := by
  ext x
  simp only [mem_advance,sub_add_cancel,add_sub_cancel_right,
    show x-r-r=x-2*r by ring, show x+r+r=x+2*r by ring]
  tauto

theorem iterate_pow_two (k : ℕ) (A : Finset ℤ) :
    (advance 1)^[2^k] A = advance (2^k) A := by
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, Function.iterate_add_apply, ih, ih, advance_twice, pow_succ, mul_comm]

theorem S_pow_two (k : ℕ) : S (2^k) = {-(2^k),2^k} := by
  rw [S,iterate_pow_two]
  ext x
  have hr : (0:ℤ) < 2^k := by positivity
  simp only [mem_advance,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem parity {n : ℕ} {x : ℤ} (hx : x ∈ S n) : x % 2 = (n:ℤ) % 2 := by
  induction n generalizing x with
  | zero =>
    simp [S] at hx
    simp [hx]
  | succ n ih =>
    rw [S_succ, mem_advance] at hx
    rcases hx with h|h
    · have := ih h.1; omega
    · have := ih h.1; omega


end ToothpickPascal


namespace ToothpickFrontier
open OMA.S_oeis_a194435

def Inside (t : ℤ) (v : Point) : Prop :=
  -t ≤ v.1 ∧ v.1 ≤ t ∧ -t ≤ v.2 ∧ v.2 ≤ t

def UnitDelta (v : Point) : Prop := Inside 1 v

def UnitEdge (e : Edge) : Prop :=
  UnitDelta (e.2.1-e.1.1,e.2.2-e.1.2)

/-- Extract the source, predecessor, and forward turn of any accepted proposal. -/
theorem raw_witness {S : Finset Edge} {e : Edge} (hr : e ∈ rawCandidates S) :
    ∃ v ∈ vertices S, (neighbors S v).card = 1 ∧
    ∃ u ∈ neighbors S v, ∃ d ∈ branchDirs (v.1-u.1,v.2-u.2),
      e = mkEdge v (v.1+d.1,v.2+d.2) := by
  obtain ⟨v,hv,hp⟩ := Finset.mem_biUnion.mp hr
  by_cases hn : (neighbors S v).card = 1
  · simp only [hn,if_true,Finset.mem_biUnion,Finset.mem_image,List.mem_toFinset] at hp
    obtain ⟨u,hu,d,hd,hde⟩ := hp
    exact ⟨v,hv,hn,u,hu,d,hd,hde.symm⟩
  · simp [hn] at hp

theorem added_raw {S : Finset Edge} {e : Edge} (he : e ∈ addedEdges S) :
    e ∈ rawCandidates S := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1

private theorem delta_reverse {u v : Point} (h : UnitDelta (u.1-v.1,u.2-v.2)) :
    UnitDelta (v.1-u.1,v.2-u.2) := by
  simp only [UnitDelta,Inside] at *
  omega

theorem neighbor_unit {S : Finset Edge} (hS : ∀ e ∈ S, UnitEdge e)
    {v u : Point} (hu : u ∈ neighbors S v) : UnitDelta (v.1-u.1,v.2-u.2) := by
  obtain ⟨e,he,heu⟩ := Finset.mem_image.mp hu
  obtain ⟨he,hv⟩ := Finset.mem_filter.mp he
  have h := hS e he
  split at heu
  · rename_i hv'
    rw [← heu, ← hv']
    exact delta_reverse h
  · rename_i hv'
    rw [← heu, ← hv.resolve_left hv']
    exact h

theorem branch_unit {w d : Point} (hw : UnitDelta w) (hd : d ∈ branchDirs w) :
    UnitDelta d := by
  unfold branchDirs at hd
  split at hd
  · simp at hd
    rcases hd with rfl | rfl <;> simp_all [UnitDelta, Inside]
  · split at hd <;> simp at hd <;>
      rcases hd with rfl | rfl <;> simp_all [UnitDelta,Inside]

private theorem unit_mk (v d : Point) (h : UnitDelta d) :
    UnitEdge (mkEdge v (v.1+d.1,v.2+d.2)) := by
  unfold mkEdge
  split <;> simp [UnitEdge,UnitDelta,Inside] at * <;> omega

def Good (t : ℤ) (S : Finset Edge) : Prop :=
  ∀ e ∈ S, Inside t e.1 ∧ Inside t e.2 ∧ UnitEdge e

theorem vertex_inside {t : ℤ} {S : Finset Edge} (hs : Good t S)
    {v : Point} (hv : v ∈ vertices S) : Inside t v := by
  obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact (hs e he).1
  · exact (hs e he).2.1

theorem step_good {t : ℤ} {S : Finset Edge} (hs : Good t S) : Good (t+1) (step S) := by
  intro e he
  have widen {v : Point} (h : Inside t v) : Inside (t+1) v := by
    unfold Inside at *; omega
  rcases Finset.mem_union.mp he with old | new
  · exact ⟨widen (hs e old).1, widen (hs e old).2.1, (hs e old).2.2⟩
  · obtain ⟨v,hv,_,u,hu,d,hd,rfl⟩ := raw_witness (added_raw new)
    have hi := vertex_inside hs hv
    have h := branch_unit (neighbor_unit (fun f hf => (hs f hf).2.2) hu) hd
    have hj : Inside (t+1) (v.1+d.1,v.2+d.2) := by
      simp only [Inside, UnitDelta] at *; omega
    refine ⟨?_, ?_, unit_mk _ _ h⟩ <;> unfold mkEdge <;> split <;> first | exact hj | exact widen hi

theorem structure_good (t : ℕ) : Good (t:ℤ) (structureAt t) := by
  cases t with
  | zero => simp [Good,structureAt]
  | succ n =>
    induction n with
    | zero => unfold Good UnitEdge UnitDelta Inside; decide
    | succ n ih => exact_mod_cast step_good ih

theorem speed (t : ℕ) {v : Point} (hv : v ∈ vertices (structureAt t)) :
    Inside (t:ℤ) v := vertex_inside (structure_good t) hv

theorem rightmost_source {t : ℕ} {e : Edge} (he : e ∈ rawCandidates (structureAt t))
    (hx : e.1.1 = (t:ℤ)+1 ∨ e.2.1 = (t:ℤ)+1) :
    ∃ v ∈ vertices (structureAt t), v.1 = (t:ℤ) ∧ (neighbors (structureAt t) v).card = 1 ∧
      ∃ u ∈ neighbors (structureAt t) v, ∃ d ∈ branchDirs (v.1-u.1,v.2-u.2),
        d.1 = 1 ∧ e = mkEdge v (v.1+d.1,v.2+d.2) := by
  obtain ⟨v,hv,hn,u,hu,d,hd,heq⟩ := raw_witness he
  have hi := speed t hv
  have h := branch_unit (neighbor_unit (fun f hf => (structure_good t f hf).2.2) hu) hd
  have hh : v.1+d.1 = (t:ℤ)+1 := by
    rw [heq] at hx
    unfold mkEdge at hx
    split at hx <;> simp only at hx <;> unfold Inside at hi <;> omega
  refine ⟨v,hv,?_,hn,u,hu,d,hd,?_,heq⟩ <;> simp only [Inside, UnitDelta] at * <;> omega

theorem raw_rightmost_source {t : ℕ} {e : Edge} (he : e ∈ rawCandidates (structureAt t))
    (hx : e.1.1 = (t:ℤ)+1 ∨ e.2.1 = (t:ℤ)+1) :
    ∃ z y : ℤ, e = (((t:ℤ),z),((t:ℤ)+1,y)) ∧ ((t:ℤ),z) ∈ vertices (structureAt t) ∧
      (neighbors (structureAt t) ((t:ℤ),z)).card = 1 ∧
      ∃ u ∈ neighbors (structureAt t) ((t:ℤ),z), (1,y-z) ∈ branchDirs ((t:ℤ)-u.1,z-u.2) := by
  obtain ⟨⟨vx,z⟩,hv,rfl,hn,u,hu,⟨dx,dy⟩,hd,hdx,heq⟩ := rightmost_source he hx
  change dx = 1 at hdx
  subst dx
  exact ⟨z,z+dy, by simpa [mkEdge,ptLe] using heq, hv, hn, u, hu, by simpa using hd⟩

theorem neighbor_mem_iff {S : Finset Edge} {u v : Point} :
    u ∈ neighbors S v ↔ (v,u) ∈ S ∨ (u,v) ∈ S := by
  constructor
  · intro hu
    obtain ⟨⟨a,b⟩,he,hh⟩ := Finset.mem_image.mp hu
    obtain ⟨he,hab⟩ := Finset.mem_filter.mp he
    change a = v ∨ b = v at hab
    change (if a = v then b else a) = u at hh
    by_cases ha : a = v
    · simp only [ha, if_true] at hh
      simpa [ha,hh] using Or.inl (b := (u,v) ∈ S) he
    · simp only [ha, if_false] at hh
      exact Or.inr (by simpa [hh, hab.resolve_left ha] using he)
  · rintro (h|h)
    · apply Finset.mem_image.mpr
      exact ⟨(v,u), Finset.mem_filter.mpr ⟨h, Or.inl rfl⟩, by simp⟩
    · apply Finset.mem_image.mpr
      exact ⟨(u,v), Finset.mem_filter.mpr ⟨h, Or.inr rfl⟩, by dsimp; split <;> simp_all⟩

/-- There are no pre-existing incident edges at the new right boundary. Every neighbor
is one column to its left and corresponds to one accepted oriented proposal. -/
theorem right_neighbor_step {t : ℕ} {u : Point} {y : ℤ} :
    u ∈ neighbors (step (structureAt t)) ((t:ℤ)+1,y) ↔
      u.1 = (t:ℤ) ∧ (u,((t:ℤ)+1,y)) ∈ addedEdges (structureAt t) := by
  rw [neighbor_mem_iff]
  constructor
  · rintro (h|h)
    · obtain ho|hn := Finset.mem_union.mp h
      · have hi := (structure_good t _ ho).1.2.1
        simp at hi
      · obtain ⟨z,w,he,_⟩ := raw_rightmost_source (added_raw hn) (Or.inl rfl)
        have hbad := congrArg (fun e : Edge => e.1.1) he
        simp at hbad
    · obtain ho|hn := Finset.mem_union.mp h
      · have hi := (structure_good t _ ho).2.1.2.1
        simp at hi
      · obtain ⟨z,w,he,_⟩ := raw_rightmost_source (added_raw hn) (Or.inr rfl)
        exact ⟨congrArg (fun e : Edge => e.1.1) he,hn⟩
  · exact fun h => Or.inr (Finset.mem_union_right _ h.2)

theorem right_neighbor_next {t : ℕ} (ht : 1 ≤ t) {u : Point} {y : ℤ} :
    u ∈ neighbors (structureAt (t+1)) ((t:ℤ)+1,y) ↔
      u.1 = (t:ℤ) ∧ (u,((t:ℤ)+1,y)) ∈ addedEdges (structureAt t) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  exact right_neighbor_step

end ToothpickFrontier


namespace ToothpickBoundary
open OMA.S_oeis_a194435

def edgeR (t z y : ℤ) : Edge := ((t,z),(t+1,y))

private theorem vertex_of_neighbor {S : Finset Edge} {v u : Point}
    (hu : u ∈ neighbors S v) : v ∈ vertices S := by
  obtain ⟨e,he,_⟩ := Finset.mem_image.mp hu
  obtain ⟨he,hv⟩ := Finset.mem_filter.mp he
  apply Finset.mem_biUnion.mpr
  exact ⟨e,he,by rcases hv with h|h <;> simp [← h]⟩

private theorem no_edge {S : Finset Edge} {t : ℤ} (bound : ∀ v ∈ vertices S, v.1 ≤ t)
    (z y : ℤ) : edgeR t z y ∉ S := by
  intro h
  have h' : (t+1,y) ∈ vertices S := Finset.mem_biUnion.mpr ⟨_,h,by simp [edgeR]⟩
  have := bound _ h'
  dsimp at this
  omega

private theorem raw_at {S : Finset Edge} {t : ℤ} (bound : ∀ v ∈ vertices S, v.1 ≤ t)
    (z y : ℤ) :
    edgeR t z y ∈ rawCandidates S ↔
      (neighbors S (t,z)).card = 1 ∧ ∃ u ∈ neighbors S (t,z),
        ((1:ℤ),y-z) ∈ branchDirs (t-u.1,z-u.2) := by
  constructor
  · intro h
    obtain ⟨v,hv,he⟩ := Finset.mem_biUnion.mp h
    change edgeR t z y ∈ (if (neighbors S v).card = 1 then _ else ∅) at he
    split at he
    next hh =>
      obtain ⟨u,hu,he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp he
      have bx := bound v hv
      unfold mkEdge at eq
      split at eq
      next _ =>
        have e1 := congrArg Prod.fst eq
        have e2 := congrArg Prod.snd eq
        change v = (t,z) at e1
        subst v
        change (t+d.1,z+d.2) = (t+1,y) at e2
        have h1 := congrArg Prod.fst e2
        have h2 := congrArg Prod.snd e2
        dsimp at h1 h2
        have de : d = ((1:ℤ),y-z) := Prod.ext (by omega) (by omega)
        exact ⟨hh,u,hu,by simpa [de] using hd⟩
      next _ =>
        have e2 := congrArg Prod.snd eq
        change v = (t+1,y) at e2
        rw [e2] at bx
        dsimp at bx
        omega
    next => simp at he
  · rintro ⟨hh,u,hu,hd⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨(t,z),vertex_of_neighbor hu,?_⟩
    simp only [hh,if_true]
    apply Finset.mem_biUnion.mpr
    refine ⟨u,hu,Finset.mem_image.mpr ⟨(1,y-z),by simpa using hd,?_⟩⟩
    simp [mkEdge,ptLe,edgeR]

private theorem added_at {S : Finset Edge} {t : ℤ} (bound : ∀ v ∈ vertices S, v.1 ≤ t)
    (z y : ℤ) :
    edgeR t z y ∈ addedEdges S ↔ edgeR t z y ∈ rawCandidates S ∧
      (z = y ∨ edgeR t y z ∉ rawCandidates S) := by
  have op (a b : ℤ) : oppDiag (edgeR t a b) = edgeR t b a := by simp [oppDiag,edgeR,mkEdge,ptLe]
  have dg (a b : ℤ) : isDiag (edgeR t a b) = true ↔ a ≠ b := by simp [edgeR,isDiag]
  have free (a b : ℤ) : edgeR t a b ∈ freeCandidates S ↔ edgeR t a b ∈ rawCandidates S := by
    simp [freeCandidates,op,no_edge bound]
  simp only [addedEdges,Finset.mem_filter,free,op,dg]
  tauto

def evenRow (S : Finset Edge) (t : ℤ) (A : Finset ℤ) : Prop :=
  ∀ z, neighbors S (t,z) = if z ∈ A then {(t-1,z)} else ∅

theorem diag_from_even {S : Finset Edge} {t : ℤ} {A : Finset ℤ}
    (bound : ∀ v ∈ vertices S, v.1 ≤ t) (row : evenRow S t A)
    (sep : ∀ z ∈ A, z+1 ∉ A) (z y : ℤ) :
    edgeR t z y ∈ addedEdges S ↔ z ∈ A ∧ (y=z+1 ∨ y=z-1) := by
  have raw (a b : ℤ) : edgeR t a b ∈ rawCandidates S ↔ a ∈ A ∧ (b=a+1 ∨ b=a-1) := by
    rw [raw_at bound,row]
    by_cases h : a ∈ A
    · simp [h,branchDirs]
      omega
    · simp [h]
  rw [added_at bound,raw,raw]
  constructor
  · exact And.left
  · rintro ⟨hz, hy⟩
    refine ⟨⟨hz,hy⟩, Or.inr (fun hh => ?_)⟩
    rcases hy with h1|h2
    · exact sep z hz (by simpa [h1] using hh.1)
    · exact sep y hh.1 (by rwa [show y+1=z by omega])


def parents (t y : ℤ) (A : Finset ℤ) : Finset Point :=
  (if y-1 ∈ A then {(t,y-1)} else ∅) ∪ (if y+1 ∈ A then {(t,y+1)} else ∅)

theorem axis_from_odd {S : Finset Edge} {t : ℤ} {A : Finset ℤ}
    (bound : ∀ v ∈ vertices S, v.1 ≤ t)
    (row : ∀ z, neighbors S (t,z) = parents (t-1) z A) (z y : ℤ) :
    edgeR t z y ∈ addedEdges S ↔
      y=z ∧ ((z-1 ∈ A ∧ z+1 ∉ A) ∨ (z-1 ∉ A ∧ z+1 ∈ A)) := by
  have raw (a b : ℤ) : edgeR t a b ∈ rawCandidates S ↔
      b=a ∧ ((a-1 ∈ A ∧ a+1 ∉ A) ∨ (a-1 ∉ A ∧ a+1 ∈ A)) := by
    rw [raw_at bound,row]
    have hn : a-1 ≠ a+1 := by omega
    by_cases h : a-1 ∈ A <;> by_cases j : a+1 ∈ A <;>
      simp [parents,h,j,hn,branchDirs] <;> omega
  rw [added_at bound,raw,raw]
  tauto

end ToothpickBoundary

namespace ToothpickBoundary
open OMA.S_oeis_a194435 ToothpickFrontier ToothpickPascal

private theorem boundAt (t : ℕ) : ∀ v ∈ vertices (structureAt t), v.1 ≤ (t:ℤ) :=
  fun _ hv => (vertex_inside (structure_good t) hv).2.1

private theorem row_two : evenRow (structureAt 2) 2 (S 1) := by
  intro z
  have hS : S 1 = {(-1:ℤ),1} := by simpa using S_pow_two 0
  rw [hS]
  by_cases h : -2 ≤ z ∧ z ≤ 2
  · obtain ⟨hl,hh⟩ := h
    interval_cases z <;> decide
  · have eq : neighbors (structureAt 2) (2,z) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hv := vertex_inside (structure_good 2) (vertex_of_neighbor hu)
      simp [Inside] at hv
      omega
    rw [eq]
    simp
    omega

private theorem separated (s : ℕ) : ∀ z ∈ S s, z+1 ∉ S s := by
  intro z hz h
  have h0 := parity hz
  have h1 := parity h
  omega

private theorem odd_row {t : ℕ} (ht : 1 ≤ t) {A : Finset ℤ}
    (hr : evenRow (structureAt t) (t:ℤ) A) (hsep : ∀ z ∈ A, z+1 ∉ A) (y : ℤ) :
    neighbors (structureAt (t+1)) ((t:ℤ)+1,y) = parents t y A := by
  ext u
  obtain ⟨x,z⟩ := u
  rw [right_neighbor_next ht]
  by_cases hx : x = (t:ℤ)
  · subst x
    change (_ = _ ∧ edgeR t z y ∈ _) ↔ _
    rw [diag_from_even (boundAt _) hr hsep]
    by_cases hl : y-1 ∈ A <;> by_cases hh : y+1 ∈ A <;>
      simp [parents,hl,hh] <;> grind
  · by_cases hl : y-1 ∈ A <;> by_cases hh : y+1 ∈ A <;> simp [parents,hx,hl,hh]

private theorem next_even {t : ℕ} (ht : 1 ≤ t) {A : Finset ℤ}
    (hr : ∀ z, neighbors (structureAt t) ((t:ℤ),z) = parents ((t:ℤ)-1) z A) :
    evenRow (structureAt (t+1)) ((t:ℤ)+1) (advance 1 A) := by
  intro y
  ext u
  obtain ⟨x,z⟩ := u
  rw [right_neighbor_next ht]
  by_cases hx : x = (t:ℤ)
  · subst x
    change (_ = _ ∧ edgeR t z y ∈ _) ↔ _
    rw [axis_from_odd (boundAt _) hr]
    have hmem := mem_advance y 1 A
    split <;> simp_all only [true_and,Finset.mem_singleton,Finset.notMem_empty,
      add_sub_cancel_right,Prod.mk.injEq] <;> grind
  · split <;> simp [hx]

theorem right_even (s : ℕ) (hs : 1 ≤ s) :
    evenRow (structureAt (2*s)) (2*(s:ℤ)) (S s) := by
  induction s, hs using Nat.le_induction with
  | base => simpa using row_two
  | succ s hs ih =>
    have hr : evenRow (structureAt (2*s)) ((2*s:ℕ):ℤ) (S s) := by simpa using ih
    have hodd := odd_row (by omega : 1 ≤ 2*s) hr (separated s)
    have hh : ∀ z, neighbors (structureAt (2*s+1)) (((2*s+1:ℕ):ℤ),z) =
        parents (((2*s+1:ℕ):ℤ)-1) z (S s) := by
      intro z
      simpa using hodd z
    have result := next_even (by omega : 1 ≤ 2*s+1) hh
    rw [S_succ]
    convert result using 1 <;> push_cast <;> ring_nf

theorem dyadic_east (k : ℕ) (z y : ℤ) :
    edgeR ((2:ℤ)^(k+1)) z y ∈ addedEdges (structureAt (2^(k+1))) ↔
    (z= -(2:ℤ)^k ∨ z=2^k) ∧ (y=z+1 ∨ y=z-1) := by
  have hr := right_even (2^k) (Nat.one_le_pow _ _ (by decide))
  have hh : evenRow (structureAt (2^(k+1))) ((2^(k+1):ℕ):ℤ) (S (2^k)) := by
    simpa only [pow_succ',Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hr
  have h := diag_from_even (boundAt _) hh (separated _) z y
  simpa only [S_pow_two, Finset.mem_insert, Finset.mem_singleton, Nat.cast_pow,
    Nat.cast_ofNat] using h
end ToothpickBoundary


namespace ToothpickRot
open OMA.S_oeis_a194435

def rot (p : Point) : Point := (-p.2,p.1)
def rotE (e : Edge) := mkEdge (rot e.1) (rot e.2)
private def Can (e : Edge) := mkEdge e.1 e.2 = e
private def Closed (S : Finset Edge) := ∀ e ∈ S, rotE e ∈ S

private theorem rot4 (v : Point) : rot (rot (rot (rot v))) = v := by simp [rot]
private theorem inj_rot : Function.Injective rot := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  simpa [rot, and_comm] using h

private theorem mk_swap (u v : Point) : mkEdge u v = mkEdge v u := by
  rcases u with ⟨x,y⟩
  rcases v with ⟨a,b⟩
  simp only [mkEdge, ptLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  split <;> split <;> simp_all <;> omega

private theorem mk_options (u v : Point) : mkEdge u v = (u,v) ∨ mkEdge u v = (v,u) := by
  unfold mkEdge
  split <;> simp_all

private theorem mk_can (u v : Point) : Can (mkEdge u v) := by
  rcases mk_options u v with h|h <;> simp only [Can,h, mk_swap v u]

theorem rot_mk (u v : Point) : rotE (mkEdge u v) = mkEdge (rot u) (rot v) := by
  rcases mk_options u v with h|h <;> simp only [h,rotE,mk_swap (rot v) (rot u)]

theorem rotE4 (e : Edge) (hc : mkEdge e.1 e.2 = e) : rotE (rotE (rotE (rotE e))) = e := by
  rw [show rotE e = mkEdge (rot e.1) (rot e.2) from rfl]
  simpa only [rot_mk,rot4] using hc

private theorem mem_rotate {S : Finset Edge} (hs : Closed S) (e : Edge) (he : Can e) :
    rotE e ∈ S ↔ e ∈ S := by
  exact ⟨fun h => rotE4 e he ▸ hs _ (hs _ (hs _ h)), hs _⟩

private theorem neighbors_iff {S : Finset Edge} (hs : ∀ e ∈ S, Can e) (u v : Point) :
    u ∈ neighbors S v ↔ mkEdge u v ∈ S := by
  constructor
  · intro h
    obtain ⟨e,he,hu⟩ := Finset.mem_image.mp h
    obtain ⟨he,hv⟩ := Finset.mem_filter.mp he
    have hc := hs e he
    unfold Can at hc
    split at hu
    · rename_i h₁
      rw [← hu,← h₁,mk_swap,hc]
      exact he
    · rename_i h₁
      rw [← hu,← hv.resolve_left h₁,hc]
      exact he
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨mkEdge u v, Finset.mem_filter.mpr ⟨h,?_⟩,?_⟩
    · rcases mk_options u v with he|he <;> simp [he]
    · rcases mk_options u v with he|he <;> simp [he]
      aesop

private theorem rot_neighbors {S : Finset Edge} (can : ∀ e ∈ S, Can e) (hs : Closed S) (v : Point) :
    (neighbors S v).image rot = neighbors S (rot v) := by
  ext x
  obtain ⟨u,rfl⟩ : ∃ u, rot u = x := ⟨_,rot4 x⟩
  simp [Finset.mem_image, inj_rot.eq_iff]
  rw [neighbors_iff can,neighbors_iff can,← rot_mk,mem_rotate hs _ (mk_can u v)]

private theorem mk_distinct {u v : Point} (h : u ≠ v) :
    (mkEdge u v).1 ≠ (mkEdge u v).2 := by
  rcases mk_options u v with he|he <;> simp [he,h,h.symm]

private theorem dirs_rot (d w : Point) (hn : d ≠ (0,0)) (hw : w ∈ branchDirs d) :
    rot w ∈ branchDirs (rot d) := by
  rcases d with ⟨a,b⟩
  by_cases ha : a=0 <;> by_cases hb : b=0 <;>
    simp_all [branchDirs,rot] <;> rcases hw with rfl | rfl <;> simp_all

private theorem dirs_ne (d w : Point) (hw : w ∈ branchDirs d) : w ≠ (0,0) := by
  rcases d with ⟨a,b⟩
  by_cases ha : a=0 <;> by_cases hb : b=0 <;>
    simp_all [branchDirs] <;> rcases hw with rfl | rfl <;> simp_all

private theorem raw_iff (S : Finset Edge) (e : Edge) : e ∈ rawCandidates S ↔
    ∃ v ∈ vertices S, (neighbors S v).card = 1 ∧
      ∃ u ∈ neighbors S v, ∃ d ∈ branchDirs (v.1-u.1,v.2-u.2),
      mkEdge v (v.1+d.1,v.2+d.2) = e := by
  simp only [rawCandidates, Finset.mem_biUnion]
  congr! 3 with v hv
  split <;> simp_all

private theorem vertex_neighbor {S : Finset Edge} {u v : Point} (hu : u ∈ neighbors S v) :
    v ∈ vertices S := by
  obtain ⟨e,he,_⟩ := Finset.mem_image.mp hu
  obtain ⟨he,hv⟩ := Finset.mem_filter.mp he
  exact Finset.mem_biUnion.mpr ⟨e,he,by simpa [eq_comm] using hv⟩

private theorem raw_closed {S : Finset Edge} (can : ∀ e ∈ S, Can e)
    (simple : ∀ e ∈ S, e.1 ≠ e.2) (hs : Closed S) : Closed (rawCandidates S) := by
  intro e he
  obtain ⟨v,_,hn,u,hu,d,hd,rfl⟩ := (raw_iff S _).mp he
  have huv : u ≠ v := by
    intro hEq
    subst u
    have h := simple _ ((neighbors_iff can v v).mp hu)
    rcases mk_options v v with h'|h' <;> simp [h'] at h
  have hrot : rot u ∈ neighbors S (rot v) := by
    rw [← rot_neighbors can hs]
    exact Finset.mem_image_of_mem _ hu
  apply (raw_iff S _).mpr
  refine ⟨rot v,vertex_neighbor hrot,?_,rot u,hrot,rot d,?_,?_⟩
  · rwa [← rot_neighbors can hs,Finset.card_image_of_injective _ inj_rot]
  · convert dirs_rot (v.1-u.1,v.2-u.2) d (by
        intro h; apply huv; simp only [Prod.mk.injEq] at h; apply Prod.ext <;> omega) hd using 2
    simp [rot]
    ring
  · rw [rot_mk]
    simp [rot,add_comm]


private theorem rot_diag (e : Edge) : isDiag (rotE e) = isDiag e := by
  rcases e with ⟨⟨x,y⟩,⟨a,b⟩⟩
  change isDiag (mkEdge (-y,x) (-b,a)) = isDiag ((x,y),(a,b))
  rcases mk_options (-y,x) (-b,a) with h|h <;> rw [h] <;>
    apply Bool.eq_iff_iff.mpr <;> simp [isDiag, and_comm,ne_comm]

private theorem opp_rot (e : Edge) : oppDiag (rotE e) = rotE (oppDiag e) := by
  rcases e with ⟨⟨x,y⟩,⟨a,b⟩⟩
  change oppDiag (mkEdge (-y,x) (-b,a)) = rotE (mkEdge (x,b) (a,y))
  rw [rot_mk]
  rcases mk_options (-y,x) (-b,a) with h|h <;> rw [h] <;> first | rfl | apply mk_swap

private theorem raw_legal (S : Finset Edge) (e : Edge) (he : e ∈ rawCandidates S) :
    Can e ∧ e.1 ≠ e.2 := by
  obtain ⟨v,_,_,u,_,d,hd,rfl⟩ := (raw_iff S _).mp he
  refine ⟨mk_can .., mk_distinct ?_⟩
  intro h
  apply dirs_ne _ _ hd
  apply Prod.ext <;> simp [Prod.ext_iff] at h ⊢ <;> omega

private theorem free_closed {S : Finset Edge} (can : ∀ e ∈ S, Can e)
    (simple : ∀ e ∈ S, e.1 ≠ e.2) (hs : Closed S) : Closed (freeCandidates S) := by
  intro e he
  obtain ⟨hr,he,ho⟩ := Finset.mem_filter.mp he
  apply Finset.mem_filter.mpr
  refine ⟨raw_closed can simple hs _ hr, fun hh => he ((mem_rotate hs _ (raw_legal S e hr).1).mp hh),?_⟩
  rintro ⟨hd,hh⟩
  apply ho
  exact ⟨(rot_diag e) ▸ hd, (mem_rotate hs _ (mk_can ..)).mp (opp_rot e ▸ hh)⟩

private theorem added_closed {S : Finset Edge} (can : ∀ e ∈ S, Can e)
    (simple : ∀ e ∈ S, e.1 ≠ e.2) (hs : Closed S) : Closed (addedEdges S) := by
  intro e he
  obtain ⟨hf,ho⟩ := Finset.mem_filter.mp he
  apply Finset.mem_filter.mpr
  refine ⟨free_closed can simple hs _ hf,?_⟩
  rintro ⟨hd,hh⟩
  apply ho
  exact ⟨(rot_diag e) ▸ hd, (mem_rotate (free_closed can simple hs) _ (mk_can ..)).mp (opp_rot e ▸ hh)⟩

private theorem invariant (n : ℕ) : (∀ e ∈ structureAt n, Can e ∧ e.1 ≠ e.2) ∧ Closed (structureAt n) := by
  match n with
  | 0 => simp [structureAt,Closed]
  | 1 =>
    constructor
    · intro e he
      simp only [structureAt,initialCross,Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl|rfl|rfl <;> exact ⟨mk_can ..,by decide⟩
    · intro e he
      simp only [structureAt,initialCross,Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl|rfl|rfl|rfl <;> decide
  | n+2 =>
    obtain ⟨legal,closed⟩ := invariant (n+1)
    constructor
    · intro e he
      rcases Finset.mem_union.mp he with h|h
      · exact legal e h
      · exact raw_legal _ _ (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
    · intro e he
      rcases Finset.mem_union.mp he with h|h
      · exact Finset.mem_union_left _ (closed e h)
      · exact Finset.mem_union_right _ (added_closed (fun e h => (legal e h).1)
          (fun e h => (legal e h).2) closed e h)

private theorem image_eq {S : Finset Edge} (can : ∀ e ∈ S, Can e) (h : Closed S) : S.image rotE = S := by
  ext e
  constructor
  · rintro he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    exact h a ha
  · intro he
    exact Finset.mem_image.mpr ⟨_,h _ (h _ (h _ he)), rotE4 e (can e he)⟩


theorem added_canonical {S : Finset Edge} {e : Edge} (he : e ∈ addedEdges S) :
    mkEdge e.1 e.2 = e :=
  (raw_legal S e (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).1

theorem rot_added (n : ℕ) : (addedEdges (structureAt n)).image rotE = addedEdges (structureAt n) :=
  image_eq (fun _ h => added_canonical h)
    (added_closed (fun e h => ((invariant n).1 e h).1) (fun e h => ((invariant n).1 e h).2) (invariant n).2)

end ToothpickRot


namespace ToothpickBoundary
open OMA.S_oeis_a194435 ToothpickRot ToothpickFrontier

def eastSet (t s : ℤ) : Finset Edge :=
  {mkEdge (t,s) (t+1,s+1), mkEdge (t,s) (t+1,s-1),
   mkEdge (t,-s) (t+1,-s+1), mkEdge (t,-s) (t+1,-s-1)}

def fourSides (E : Finset Edge) : Finset Edge :=
  E ∪ E.image rotE ∪ E.image (fun e => rotE (rotE e)) ∪ E.image (fun e => rotE (rotE (rotE e)))

theorem fourSides_card (t s : ℤ) (hs : 0 < s) (hst : s < t) :
    (fourSides (eastSet t s)).card = 16 := by
  simp only [fourSides,eastSet,Finset.image_insert,Finset.image_singleton,rot_mk,
    Finset.insert_union,Finset.singleton_union,rot]
  simp [mkEdge, ptLe, show ¬s < s-1 by omega]
  repeat rw [Finset.card_insert_of_notMem (by
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    omega)]
  rfl


def TouchEast (t : ℤ) (e : Edge) : Prop := e.1.1 = t+1 ∨ e.2.1 = t+1

private theorem touchEast_mk (t : ℤ) (u v : Point) :
    TouchEast t (mkEdge u v) ↔ u.1 = t+1 ∨ v.1 = t+1 := by
  unfold mkEdge
  split <;> simp [TouchEast,or_comm]

private theorem side_of_outside {e : Edge} {t : ℤ}
    (hbound : Inside (t+1) e.1 ∧ Inside (t+1) e.2)
    (hout : ¬ (Inside t e.1 ∧ Inside t e.2)) :
    TouchEast t e ∨ TouchEast t (rotE e) ∨ TouchEast t (rotE (rotE e)) ∨
      TouchEast t (rotE (rotE (rotE e))) := by
  rw [show rotE e = mkEdge (rot e.1) (rot e.2) from rfl]
  simp only [rot_mk,touchEast_mk]
  simp only [TouchEast,rot]
  unfold Inside at *
  omega

theorem fourSides_subset {E A : Finset Edge} (he : E ⊆ A) (hr : ∀ e ∈ A, rotE e ∈ A) :
    fourSides E ⊆ A := by
  intro e h
  simp only [fourSides,Finset.mem_union,Finset.mem_image] at h
  rcases h with ((h|⟨f,hf,rfl⟩)|⟨f,hf,rfl⟩)|⟨f,hf,rfl⟩
  · exact he h
  · exact hr _ (he hf)
  · exact hr _ (hr _ (he hf))
  · exact hr _ (hr _ (hr _ (he hf)))

theorem fourSides_eq_of_exterior {A E : Finset Edge} {t : ℤ}
    (hr : ∀ e ∈ A, rotE e ∈ A) (hcan : ∀ e ∈ A, mkEdge e.1 e.2 = e)
    (hbound : ∀ e ∈ A, Inside (t+1) e.1 ∧ Inside (t+1) e.2)
    (hout : ∀ e ∈ A, ¬ (Inside t e.1 ∧ Inside t e.2))
    (heast : ∀ e, e ∈ E ↔ e ∈ A ∧ TouchEast t e) : A = fourSides E := by
  apply Finset.Subset.antisymm _ (fourSides_subset (fun e he => ((heast e).mp he).1) hr)
  intro e he
  have h4 := rotE4 e (hcan _ he)
  simp only [fourSides,Finset.mem_union,Finset.mem_image]
  rcases side_of_outside (hbound _ he) (hout _ he) with east|south|west|north
  · exact Or.inl (Or.inl (Or.inl ((heast _).mpr ⟨he,east⟩)))
  · exact Or.inr ⟨_,(heast _).mpr ⟨hr _ he,south⟩,h4⟩
  · exact Or.inl (Or.inr ⟨_,(heast _).mpr ⟨hr _ (hr _ he),west⟩,h4⟩)
  · exact Or.inl (Or.inl (Or.inr ⟨_,(heast _).mpr ⟨hr _ (hr _ (hr _ he)),north⟩,h4⟩))

theorem card_of_exterior {A : Finset Edge} {t s : ℤ} (hs : 0<s) (hst : s<t)
    (hr : ∀ e ∈ A, rotE e ∈ A) (hcan : ∀ e ∈ A, mkEdge e.1 e.2 = e)
    (hbound : ∀ e ∈ A, Inside (t+1) e.1 ∧ Inside (t+1) e.2)
    (hout : ∀ e ∈ A, ¬ (Inside t e.1 ∧ Inside t e.2))
    (heast : ∀ e, e ∈ eastSet t s ↔ e ∈ A ∧ TouchEast t e) : A.card = 16 := by
  rw [fourSides_eq_of_exterior hr hcan hbound hout heast, fourSides_card t s hs hst]

end ToothpickBoundary

namespace ToothpickBoundary
open scoped Classical
open OMA.S_oeis_a194435 ToothpickFrontier ToothpickRot

private theorem inside_rot (t : ℤ) (v : Point) : Inside t (rot v) ↔ Inside t v := by
  simp only [Inside,rot]
  omega

private theorem rotated_inside (t : ℤ) (e : Edge) :
    (Inside t (rotE e).1 ∧ Inside t (rotE e).2) ↔ (Inside t e.1 ∧ Inside t e.2) := by
  unfold rotE mkEdge
  split <;> simp [inside_rot,and_comm]

theorem outside_card (k : ℕ) :
    let t : ℕ := 2^(k+1)
    ((addedEdges (structureAt t)).filter fun (e : Edge) => ¬ (Inside t e.1 ∧ Inside t e.2)).card = 16 := by
  let t : ℕ := 2^(k+1)
  let s : ℤ := 2^k
  let C := addedEdges (structureAt t)
  let A := C.filter fun (e : Edge) => ¬ (Inside t e.1 ∧ Inside t e.2)
  change A.card = 16
  have ht : (t:ℤ)=(2:ℤ)^(k+1) := by simp [t]
  have es (z y : ℤ) : edgeR (t:ℤ) z y ∈ C ↔
      (z = -s ∨ z=s) ∧ (y=z+1 ∨ y=z-1) := by
    rw [ht]
    exact dyadic_east k z y
  have sp (e : Edge) : e ∈ eastSet (t:ℤ) s ↔
      ∃ z y : ℤ, e = edgeR (t:ℤ) z y ∧ (z = -s ∨ z=s) ∧ (y=z+1 ∨ y=z-1) := by
    simp only [eastSet,Finset.mem_insert,Finset.mem_singleton]
    simp [mkEdge,ptLe,edgeR]
    grind
  apply card_of_exterior (s := s) (t := (t:ℤ)) (by dsimp [s]; positivity)
    (by rw [ht]; exact pow_lt_pow_right₀ (by norm_num) (by omega))
  · intro e he
    obtain ⟨hc,ho⟩ := Finset.mem_filter.mp he
    apply Finset.mem_filter.mpr
    refine ⟨?_,fun H => ho ((rotated_inside _ _).mp H)⟩
    change rotE e ∈ addedEdges (structureAt t)
    rw [← rot_added t]
    exact Finset.mem_image_of_mem _ hc
  · exact fun _ he => added_canonical (Finset.mem_filter.mp he).1
  · intro e he
    have g := step_good (structure_good t) e (Finset.mem_union_right _ (Finset.mem_filter.mp he).1)
    exact ⟨g.1,g.2.1⟩
  · exact fun _ he => (Finset.mem_filter.mp he).2
  · intro e
    rw [sp]
    constructor
    · rintro ⟨z,y,rfl,hz⟩
      refine ⟨Finset.mem_filter.mpr ⟨(es z y).mpr hz, ?_⟩, Or.inr rfl⟩
      intro h
      have hb := h.2.2.1
      change (t:ℤ)+1 ≤ t at hb
      omega
    · rintro ⟨he,hx⟩
      have hc := (Finset.mem_filter.mp he).1
      obtain ⟨z,y,eq,_⟩ := raw_rightmost_source (added_raw hc) hx
      change e = edgeR (t:ℤ) z y at eq
      exact ⟨z,y,eq,(es z y).mp (eq ▸ hc)⟩
end ToothpickBoundary

theorem OMA.solution : OMA.R_oeis_a194435_R1.H1 := by
  intro k
  simpa only [ToothpickFrontier.Inside, abs_le, and_assoc] using ToothpickBoundary.outside_card k
