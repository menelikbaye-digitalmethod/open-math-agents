import OMAReductions.R_opg_seymours_self_minor_conjecture_R2

/-!
A ray whose late nonconsecutive attachments all meet one finite vertex set admits a
proper self-minor. Encode the attachments by their finite adjacency traces and contract
consecutive intervals to recover an arbitrary, possibly nonperiodic, sequence of traces.

In a counterexample every induced ray therefore supports disjoint exterior edges at
strictly increasing positions. In the absence of an induced ray, every ray has infinitely
many pairwise separated chord intervals. A shift along a vicinal chain rules out
infinite strict ascent after any finite vertex deletion in either case.

The definitions and the connected ray case are those of the imported reduction by
@rautej1. The elementary shift and singleton construction also occur in @csjune's
earlier contribution https://github.com/lefttosolve2/open-math-agents/pull/113939.
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R1

open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

/-- Shift an embedded sequence one place and fix the remainder of its ambient set. -/
theorem shift_along {V : Type*} (r : ℕ ↪ V) :
    ∃ s : V ↪ V, (∀ n, s (r n)=r (n+1)) ∧
      (∀ x ∉ Set.range r, s x=x) ∧ r 0 ∉ Set.range s := by
  classical
  let g (x : V) := if hx : x ∈ Set.range r then r (hx.choose+1) else x
  have ins (n : ℕ) : g (r n)=r (n+1) := by
    have h : r n ∈ Set.range r := ⟨n,rfl⟩
    change (if hx : r n ∈ Set.range r then r (hx.choose+1) else r n)=r (n+1)
    rw [dif_pos h,r.injective h.choose_spec]
  have out {x : V} (h : x ∉ Set.range r) : g x=x := dif_neg h
  have inj : Function.Injective g := by
    intro x y eq
    by_cases hx : x ∈ Set.range r
    · obtain ⟨i,rfl⟩ := hx
      by_cases hy : y ∈ Set.range r
      · obtain ⟨j,rfl⟩ := hy
        rw [ins,ins] at eq
        exact congrArg r (Nat.add_right_cancel (r.injective eq))
      · rw [ins,out hy] at eq
        exact (hy ⟨_,eq⟩).elim
    · by_cases hy : y ∈ Set.range r
      · obtain ⟨j,rfl⟩ := hy
        rw [out hx,ins] at eq
        exact (hx ⟨_,eq.symm⟩).elim
      · simpa only [out hx,out hy] using eq
  refine ⟨⟨g,inj⟩,ins,fun _ h => out h,?_⟩
  rintro ⟨x,hx⟩
  change g x=r 0 at hx
  by_cases h : x ∈ Set.range r
  · obtain ⟨i,rfl⟩ := h
    rw [ins] at hx
    have := r.injective hx
    omega
  · rw [out h] at hx
    exact h ⟨0,hx.symm⟩

/-- An injective homomorphism missing a vertex gives a proper singleton model. -/
theorem singleton_model {V : Type*} (G : SimpleGraph V) (s : V ↪ V)
    (edges : ∀ u v, G.Adj u v → G.Adj (s u) (s v)) {z : V} (miss : z ∉ Set.range s) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  refine ⟨fun v => {s v},⟨fun _ => Connected.of_subsingleton,?_,?_⟩,Or.inl ⟨z,?_⟩⟩
  · intro u v ne
    exact Set.disjoint_singleton.mpr (fun h => ne (s.injective h))
  · intro u v edge
    exact ⟨s u,rfl,s v,rfl,edges u v edge⟩
  · intro v h
    exact miss ⟨v,h.symm⟩

theorem forward_shift {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (step : ∀ i x, x ≠ r (i+1) → G.Adj (r i) x → G.Adj (r (i+1)) x) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  obtain ⟨f, on_seq, fixed, omitted⟩ := shift_along r
  apply singleton_model G f _ omitted
  have internal {i j : ℕ} (h : i < j) (edge : G.Adj (r i) (r j)) :
      G.Adj (r (i+1)) (r (j+1)) := by
    have first := step j (r i) (fun he => by have := r.injective he; omega) edge.symm
    exact step i (r (j+1)) (fun he => by have := r.injective he; omega) first.symm
  intro a b edge
  by_cases ha : a ∈ Set.range r
  · obtain ⟨i, rfl⟩ := ha
    by_cases hb : b ∈ Set.range r
    · obtain ⟨j, rfl⟩ := hb
      rw [on_seq, on_seq]
      rcases lt_trichotomy i j with less | equal | greater
      · exact internal less edge
      · subst j
        exact (G.loopless.irrefl _ edge).elim
      · exact (internal greater edge.symm).symm
    · rw [on_seq, fixed _ hb]
      exact step i b (fun he => hb ⟨_,he.symm⟩) edge
  · by_cases hb : b ∈ Set.range r
    · obtain ⟨j,rfl⟩ := hb
      rw [fixed _ ha, on_seq]
      exact (step j a (fun he => ha ⟨_,he.symm⟩) edge.symm).symm
    · rwa [fixed _ ha, fixed _ hb]

/-- Transitivity on a vertex-deleted graph. When the neighbour is the intermediate vertex,
use symmetry twice to avoid introducing a loop. -/
theorem trans_off {V : Type*} (G : SimpleGraph V) (F : Set V) {a b c : V}
    (ha : a ∉ F) (hc : c ∉ F)
    (ab : ∀ x ∉ F, x ≠ b → G.Adj a x → G.Adj b x)
    (bc : ∀ x ∉ F, x ≠ c → G.Adj b x → G.Adj c x) :
    ∀ x ∉ F, x ≠ c → G.Adj a x → G.Adj c x := by
  intro x hxF hxc ax
  by_cases hxb : x = b
  · subst x
    by_cases hac : a = c
    · rwa [←hac]
    have ca := bc a ha hac ax.symm
    exact (ab c hc hxc.symm ca.symm).symm
  · exact bc x hxF hxc (ab x hxF hxb ax)

/-- For any finite boundary, pass to an increasing subsequence with a constant adjacency
trace on that boundary. The injection misses a vertex and fixes every off-sequence vertex. -/
theorem finite_boundary {V : Type*} (G : SimpleGraph V) (F : Finset V) (r : ℕ ↪ V)
    (outside : ∀ i, r i ∉ F)
    (step : ∀ i x, x ∉ F → x ≠ r (i+1) → G.Adj (r i) x → G.Adj (r (i+1)) x) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  let trace (n : ℕ) : Finset F := Finset.univ.filter (fun v : F => G.Adj (r n) v.1)
  obtain ⟨c, inf⟩ := Finite.exists_infinite_fiber trace
  have unbounded (n : ℕ) : ∃ m > n, trace m = c := by
    obtain ⟨m, hm, hnm⟩ := (Set.infinite_coe_iff.mp inf).exists_gt n
    exact ⟨m, hnm, hm⟩
  obtain ⟨p, mono, colour⟩ := Nat.exists_strictMono_subsequence unbounded
  let chain : ℕ ↪ V := ⟨fun i => r (p i),r.injective.comp mono.injective⟩
  have later (i j : ℕ) (le : i ≤ j) :
      ∀ x ∉ F, x ≠ r j → G.Adj (r i) x → G.Adj (r j) x := by
    induction j, le using Nat.le_induction with
    | base => exact fun _ _ _ h => h
    | succ j _ ih => exact trans_off G (↑F) (outside i) (outside (j+1)) ih (step j)
  apply forward_shift G chain
  intro i x ne edge
  change G.Adj (r (p (i+1))) x
  by_cases hF : x ∈ F
  · let v : F := ⟨x,hF⟩
    have hmem : v ∈ trace (p i) := by simpa [trace,v,chain] using edge
    have hi : trace (p i) = c := colour i
    have hj : trace (p (i+1)) = c := colour (i+1)
    rw [hi,←hj] at hmem
    simpa [trace,v] using hmem
  · exact later (p i) (p (i+1)) (mono.monotone (Nat.le_succ i)) x hF ne edge

theorem no_strict_ascent {V : Type*} (G : SimpleGraph V)
    (bad : ¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B) (F : Finset V) :
    let D (u v : V) := ∀ x ∉ F, x ≠ v → G.Adj u x → G.Adj v x
    WellFounded (fun b a : {x : V // x ∉ F} => D a b ∧ ¬ D b a) := by
  classical
  let D (u v : V) := ∀ x ∉ F, x ≠ v → G.Adj u x → G.Adj v x
  let T := {x : V // x ∉ F}
  change WellFounded (fun b a : T => D a b ∧ ¬ D b a)
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨?_⟩
  rintro ⟨f, step⟩
  have transD (a b c : T) (hab : D a b) (hbc : D b c) : D a c :=
    trans_off G (↑F) a.2 c.2 hab hbc
  have later (i j : ℕ) (ij : i < j) : D (f i) (f j) ∧ ¬ D (f j) (f i) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases equal : i = j
      · subst i
        exact step j
      · obtain ⟨old,_⟩ := ih (by omega)
        refine ⟨transD _ _ _ old (step j).1, ?_⟩
        exact fun back => (step j).2 (transD _ _ _ back old)
  have diff {i j : ℕ} (h : i < j) : (f i).1 ≠ (f j).1 := by
    intro he
    apply (later i j h).2
    rw [he]
    exact fun _ _ _ adj => adj
  have inj : Function.Injective (fun i => (f i).1) := by
    intro i j h
    rcases lt_trichotomy i j with less | equal | greater
    · exact (diff less h).elim
    · exact equal
    · exact (diff greater h.symm).elim
  apply bad
  exact finite_boundary G F ⟨fun i => (f i).1,inj⟩ (fun i => (f i).2) (fun i => (step i).1)

/-- After a cutoff every letter of a word over a finite alphabet recurs arbitrarily late. -/
theorem recurrent_tail {C : Type*} [Finite C] (c : ℕ → C) :
    ∃ k, ∀ i ≥ k, ∀ n, ∃ j > n, c j = c i := by
  classical
  let bounded (a : C) := BddAbove {n : ℕ | c n = a}
  let bound (a : C) := if h : bounded a then h.choose else 0
  obtain ⟨M,hM⟩ := (Set.finite_range bound).bddAbove
  refine ⟨M+1, ?_⟩
  intro i hi n
  by_contra empty
  have bd : bounded (c i) := by
    refine ⟨n, ?_⟩
    intro j hj
    by_contra h
    exact empty ⟨j,by omega,hj⟩
  have small : i ≤ bound (c i) := by
    simp only [bound,dif_pos bd]
    exact bd.choose_spec (show i ∈ {j : ℕ | c j = c i} from rfl)
  have high : bound (c i) ≤ M := hM (Set.mem_range_self (c i))
  omega

/-- Each consecutive interval contains a representative for its source position. -/
theorem matching_intervals {C : Type*} (c : ℕ → C)
    (recurs : ∀ i n, ∃ j > n, c j = c i) :
    ∃ b : ℕ → ℕ, b 0 = 0 ∧ (∀ i, b i + 2 ≤ b (i+1)) ∧
      ∀ i, ∃ j, b i ≤ j ∧ j < b (i+1) ∧ c j = c i := by
  classical
  choose pick after colour using recurs
  let b : ℕ → ℕ := Nat.rec 0 (fun i prior => pick i prior + 1)
  have defn (i : ℕ) : b (i+1) = pick i (b i) + 1 := rfl
  refine ⟨b,rfl,?_,?_⟩
  · intro i
    rw [defn]
    have := after i (b i)
    omega
  · intro i
    exact ⟨pick i (b i), (after i (b i)).le, by rw [defn]; omega, colour i (b i)⟩

/-- A nonempty finite interval of a ray induces a connected subgraph, including when
there are other edges between its vertices. -/
theorem connected_interval {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (ray : ∀ i, G.Adj (r i) (r (i+1))) (a b : ℕ) (lt : a < b) :
    (G.induce (r '' Set.Ico a b)).Connected := by
  let S := r '' Set.Ico a b
  let vertex (j : ℕ) (lo : a ≤ j) (hi : j < b) : S := ⟨r j,⟨j,⟨lo,hi⟩,rfl⟩⟩
  have reach (j : ℕ) (lo : a ≤ j) (hi : j < b) :
      (G.induce S).Reachable (vertex a le_rfl lt) (vertex j lo hi) := by
    induction j, lo using Nat.le_induction with
    | base => exact .rfl
    | succ j lower ih =>
      have hi' : j < b := by omega
      have edge : (G.induce S).Adj (vertex j lower hi') (vertex (j+1) (by omega) hi) := ray j
      exact (ih hi').trans edge.reachable
  apply (G.induce S).connected_iff_exists_forall_reachable.mpr
  refine ⟨vertex a le_rfl lt, ?_⟩
  rintro ⟨_,j,⟨lo,hi⟩,rfl⟩
  exact reach j lo hi

/-- Contract consecutive blocks and fix off-ray vertices. The first vertex may have arbitrary
exterior neighbours. Every other exterior edge can be recovered from an adjacency trace. -/
theorem ray_interval_model {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V) (F : Finset V)
    (ray : ∀ i, G.Adj (r i) (r (i+1))) (away : ∀ i, r i ∉ F)
    (thin : ∀ i x, G.Adj (r (i+1)) x → x=r i ∨ x=r (i+2) ∨ x∈F)
    (b : ℕ → ℕ) (zero : b 0 = 0) (grow : ∀ i, b i+2 ≤ b (i+1))
    (rep : ∀ i, ∃ j, b i ≤ j ∧ j < b (i+1) ∧
      ∀ x ∈ F, G.Adj (r i) x → G.Adj (r j) x) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  let S (i : ℕ) := r '' Set.Ico (b i) (b (i+1))
  let B (v : V) : Set V := if hv : v ∈ Set.range r then S hv.choose else {v}
  have onRay (i : ℕ) : B (r i) = S i := by
    have h : r i ∈ Set.range r := ⟨i,rfl⟩
    simp only [B, dif_pos h, r.injective h.choose_spec]
  have offRay {v : V} (h : v ∉ Set.range r) : B v = {v} := dif_neg h
  have mem {i j : ℕ} (lo : b i ≤ j) (hi : j < b (i+1)) : r j ∈ S i :=
    ⟨j,⟨lo,hi⟩,rfl⟩
  have inRange {v : V} {i : ℕ} (h : v ∈ S i) : v ∈ Set.range r := by
    obtain ⟨j,_,hj⟩ := h
    exact ⟨j,hj⟩
  have mono : StrictMono b := strictMono_nat_of_lt_succ (fun i => by have := grow i; omega)
  have dis {i j : ℕ} (ij : i < j) : Disjoint (S i) (S j) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨u,⟨_,uu⟩,rfl⟩ ⟨v,⟨vv,_⟩,eq⟩
    have same := r.injective eq
    have bound := mono.monotone (show i+1 ≤ j by omega)
    omega
  have consecutive (i : ℕ) : ∃ x ∈ S i, ∃ y ∈ S (i+1), G.Adj x y := by
    let t := b (i+1)-1
    have hi := grow i
    have hj := grow (i+1)
    have next : t+1 = b (i+1) := by dsimp [t]; omega
    exact ⟨r t,mem (by omega) (by omega),r (b (i+1)),mem le_rfl (by omega),
      by simpa only [next] using ray t⟩
  have indices {i j : ℕ} (ij : i < j) (edge : G.Adj (r i) (r j)) : j=i+1 := by
    cases j with
    | zero => omega
    | succ j =>
      rcases thin j (r i) edge.symm with prev | next | boundary
      · have := r.injective prev
        omega
      · have := r.injective next
        omega
      · exact (away i boundary).elim
  have ext (i : ℕ) {v : V} (off : v ∉ Set.range r) (edge : G.Adj (r i) v) :
      ∃ x ∈ S i, G.Adj x v := by
    cases i with
    | zero =>
      exact ⟨r 0,mem (by omega) (by have := grow 0; omega),edge⟩
    | succ i =>
      rcases thin i v edge with prev | next | boundary
      · exact (off ⟨_,prev.symm⟩).elim
      · exact (off ⟨_,next.symm⟩).elim
      · obtain ⟨j,lo,hi,hj⟩ := rep (i+1)
        exact ⟨r j,mem lo hi,hj v boundary edge⟩
  refine ⟨B,⟨?_,?_,?_⟩,?_⟩
  · intro v
    by_cases hv : v ∈ Set.range r
    · obtain ⟨i,rfl⟩ := hv
      rw [onRay]
      exact connected_interval G r ray _ _ (mono (Nat.lt_succ_self i))
    · rw [offRay hv]
      exact Connected.of_subsingleton
  · intro v w ne
    by_cases hv : v ∈ Set.range r <;> by_cases hw : w ∈ Set.range r
    · obtain ⟨i,rfl⟩ := hv
      obtain ⟨j,rfl⟩ := hw
      rw [onRay,onRay]
      rcases lt_trichotomy i j with less|equal|greater
      · exact dis less
      · exact (ne (congrArg r equal)).elim
      · exact (dis greater).symm
    · obtain ⟨i,rfl⟩ := hv
      rw [onRay,offRay hw]
      exact Set.disjoint_singleton_right.mpr (fun h => hw (inRange h))
    · obtain ⟨j,rfl⟩ := hw
      rw [offRay hv,onRay]
      exact Set.disjoint_singleton_left.mpr (fun h => hv (inRange h))
    · rw [offRay hv,offRay hw]
      exact Set.disjoint_singleton.mpr ne
  · intro v w edge
    by_cases hv : v ∈ Set.range r <;> by_cases hw : w ∈ Set.range r
    · obtain ⟨i,rfl⟩ := hv
      obtain ⟨j,rfl⟩ := hw
      rw [onRay,onRay]
      rcases lt_trichotomy i j with less|equal|greater
      · rw [indices less edge]
        exact consecutive i
      · subst j
        exact (G.loopless.irrefl _ edge).elim
      · rw [indices greater edge.symm]
        obtain ⟨x,hx,y,hy,e⟩ := consecutive j
        exact ⟨y,hy,x,hx,e.symm⟩
    · obtain ⟨i,rfl⟩ := hv
      obtain ⟨x,hx,e⟩ := ext i hw edge
      rw [onRay,offRay hw]
      exact ⟨x,hx,w,rfl,e⟩
    · obtain ⟨j,rfl⟩ := hw
      obtain ⟨y,hy,e⟩ := ext j hv edge.symm
      rw [offRay hv,onRay]
      exact ⟨v,rfl,y,hy,e.symm⟩
    · rw [offRay hv,offRay hw]
      exact ⟨v,rfl,w,rfl,edge⟩
  · right; left
    refine ⟨r 0,r 0,?_,r 1,?_, fun h => by have := r.injective h; omega⟩
    · rw [onRay]
      exact mem (by omega) (by have := grow 0; omega)
    · rw [onRay]
      exact mem (by omega) (by have := grow 0; omega)

/-- Unrestricted finite-boundary attachments need not be periodic. Choose a tail on which
every trace recurs and use one occurrence in each new branch interval. -/
theorem finite_boundary_ray {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (ray : ∀ i, G.Adj (r i) (r (i+1))) (F : Finset V) (N : ℕ)
    (thin : ∀ i ≥ N, ∀ x, G.Adj (r (i+1)) x → x=r i ∨ x=r (i+2) ∨ x∈F) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  let trace (n : ℕ) : Finset F := Finset.univ.filter (fun x : F => G.Adj (r n) x.1)
  obtain ⟨cut,recurs⟩ := recurrent_tail trace
  have fin : (r ⁻¹' (↑F : Set V)).Finite := F.finite_toSet.preimage_embedding r
  obtain ⟨bound,upper⟩ := fin.bddAbove
  let start := max (bound+1) (max cut N)
  let t : ℕ ↪ V := ⟨fun i => r (start+i),fun _ _ h => Nat.add_left_cancel (r.injective h)⟩
  have replay (i n : ℕ) : ∃ j > n, trace (start+j) = trace (start+i) := by
    obtain ⟨j,lower,hj⟩ := recurs (start+i) (by dsimp [start]; omega) (start+n)
    refine ⟨j-start,by omega,?_⟩
    rwa [show start+(j-start)=j by omega]
  obtain ⟨b,zero,grow,represent⟩ := matching_intervals (fun i => trace (start+i)) replay
  refine ray_interval_model G t F (fun i => ray (start+i)) ?_ ?_ b zero grow ?_
  · intro i x
    have small : start+i ≤ bound := upper x
    dsimp [start] at small
    omega
  · intro i x edge
    exact thin (start+i) (by dsimp [start]; omega) x edge
  · intro i
    obtain ⟨j,lo,hi,hj⟩ := represent i
    refine ⟨j,lo,hi,?_⟩
    intro x hx edge
    let u : F := ⟨x,hx⟩
    change G.Adj (r (start+i)) x at edge
    change G.Adj (r (start+j)) x
    have mem : u ∈ trace (start+i) := by simpa [trace,u] using edge
    change trace (start+j) = trace (start+i) at hj
    rw [←hj] at mem
    simpa [trace,u] using mem

/-- On an induced ray in a counterexample, for each finite forbidden set there is
another exterior neighbour arbitrarily far along the ray. -/
theorem outer_neighbour {V : Type*} (G : SimpleGraph V)
    (bad : ¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B) (r : ℕ ↪ V)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (induced : ∀ i j, i+1 < j → ¬ G.Adj (r i) (r j)) (F : Finset V) (N : ℕ) :
    ∃ i ≥ N, ∃ x ∉ F, x ∉ Set.range r ∧ G.Adj (r (i+1)) x := by
  by_contra none
  apply bad
  apply finite_boundary_ray G r ray F N
  intro i lower x edge
  by_cases hx : x ∈ Set.range r
  · obtain ⟨j,rfl⟩ := hx
    by_cases prev : j=i
    · exact Or.inl (congrArg r prev)
    by_cases next : j=i+2
    · exact Or.inr (Or.inl (congrArg r next))
    rcases lt_trichotomy j (i+1) with earlier | equal | later
    · exact (induced j (i+1) (by omega) edge.symm).elim
    · rw [equal] at edge
      exact (G.loopless.irrefl _ edge).elim
    · exact (induced (i+1) j (by omega) edge).elim
  · right; right
    by_contra hF
    exact none ⟨i,lower,x,hF,hx,edge⟩

/-- The spine is an induced ray. Its exterior neighbours can be chosen injectively at
strictly increasing positions. Edges between the teeth are allowed. -/
theorem exterior_comb {V : Type*} (G : SimpleGraph V)
    (bad : ¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B) (r : ℕ ↪ V)
    (ray : ∀ n, G.Adj (r n) (r (n+1)))
    (induced : ∀ i j, i+1 < j → ¬ G.Adj (r i) (r j)) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ tooth : ℕ ↪ V,
      ∀ n, tooth n ∉ Set.range r ∧ G.Adj (r (p n)) (tooth n) := by
  classical
  choose pos after dest fresh exterior edge using outer_neighbour G bad r ray induced
  let state : ℕ → ℕ × Finset V := Nat.rec (0,∅) fun _ s =>
    (pos s.2 s.1 + 1, insert (dest s.2 s.1) s.2)
  let p (n : ℕ) := pos (state n).2 (state n).1 + 1
  let tooth (n : ℕ) := dest (state n).2 (state n).1
  have sn (n : ℕ) : (state (n+1)).1 = p n := rfl
  have snF (n : ℕ) : (state (n+1)).2 = insert (tooth n) (state n).2 := rfl
  have mono : StrictMono p := by
    apply strictMono_nat_of_lt_succ
    intro n
    have h := after (state (n+1)).2 (state (n+1)).1
    rw [sn] at h
    exact Nat.lt_succ_of_le h
  have used (i j : ℕ) (h : i < j) : tooth i ∈ (state j).2 := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [snF]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt|eq
      · exact Finset.mem_insert_of_mem (ih lt)
      · exact eq ▸ Finset.mem_insert_self _ _
  have ne {i j : ℕ} (ij : i < j) : tooth i ≠ tooth j := by
    intro he
    have member := used i j ij
    rw [he] at member
    exact fresh (state j).2 (state j).1 member
  have inj : Function.Injective tooth := by
    intro i j he
    rcases lt_trichotomy i j with less | equal | greater
    · exact (ne less he).elim
    · exact equal
    · exact (ne greater he.symm).elim
  exact ⟨p,mono,⟨tooth,inj⟩,fun n =>
    ⟨exterior (state n).2 (state n).1,edge (state n).2 (state n).1⟩⟩

/-- If a graph contains no induced ray, every ray contains an infinite sequence of chords
whose index intervals are pairwise separated. -/
theorem separated_chords {V : Type*} (G : SimpleGraph V)
    (none : ¬ ∃ r : ℕ ↪ V, (∀ n, G.Adj (r n) (r (n+1))) ∧
      (∀ i j, i+1 < j → ¬ G.Adj (r i) (r j)))
    (r : ℕ ↪ V) (ray : ∀ n, G.Adj (r n) (r (n+1))) :
    ∃ a b : ℕ → ℕ, (∀ n, a n+1 < b n) ∧ (∀ n, b n < a (n+1)) ∧
      ∀ n, G.Adj (r (a n)) (r (b n)) := by
  classical
  have chord (N : ℕ) : ∃ i ≥ N, ∃ j, i+1 < j ∧ G.Adj (r i) (r j) := by
    by_contra empty
    let t : ℕ ↪ V := ⟨fun i => r (N+i),fun _ _ h => Nat.add_left_cancel (r.injective h)⟩
    apply none
    refine ⟨t,fun i => ray (N+i),?_⟩
    intro i j dist edge
    exact empty ⟨N+i,by omega,N+j,by omega,edge⟩
  choose left lower right gap edge using chord
  let start : ℕ → ℕ := Nat.rec 0 (fun _ k => right k + 1)
  refine ⟨fun n => left (start n),fun n => right (start n),
    fun n => gap _,?_,fun n => edge _⟩
  intro n
  have bound := lower (start (n+1))
  change right (start n)+1 ≤ left (start (n+1)) at bound
  exact bound

/-- A graph containing an induced ray with a comb of disjoint exterior edges. Strict
vicinal domination admits no infinite ascent after any finite vertex deletion. -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∀ F : Finset V, let D (u v : V) := ∀ x ∉ F, x ≠ v → G.Adj u x → G.Adj v x
      WellFounded (fun b a : {x : V // x ∉ F} => D a b ∧ ¬ D b a)) →
    (∃ r : ℕ ↪ V, (∀ n, G.Adj (r n) (r (n+1))) ∧
      (∀ i j, i+1 < j → ¬ G.Adj (r i) (r j)) ∧
      ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ tooth : ℕ ↪ V,
        ∀ n, tooth n ∉ Set.range r ∧ G.Adj (r (p n)) (tooth n)) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

/-- A graph containing a ray where every ray carries infinitely many mutually
separated chord intervals, under the same finite-deletion ascending chain condition. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∀ F : Finset V, let D (u v : V) := ∀ x ∉ F, x ≠ v → G.Adj u x → G.Adj v x
      WellFounded (fun b a : {x : V // x ∉ F} => D a b ∧ ¬ D b a)) →
    (∃ r : ℕ ↪ V, ∀ n, G.Adj (r n) (r (n+1))) →
    (∀ r : ℕ ↪ V, (∀ n, G.Adj (r n) (r (n+1))) →
      ∃ a b : ℕ → ℕ, (∀ n, a n+1 < b n) ∧ (∀ n, b n < a (n+1)) ∧
        ∀ n, G.Adj (r (a n)) (r (b n))) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R2.H2 := by
  classical
  intro comb chords V _ _ G conn ray
  by_contra bad
  apply bad
  by_cases path : ∃ r : ℕ ↪ V, (∀ n, G.Adj (r n) (r (n+1))) ∧
      (∀ i j, i+1 < j → ¬ G.Adj (r i) (r j))
  · obtain ⟨r,edges,induced⟩ := path
    exact comb V G conn (no_strict_ascent G bad)
      ⟨r,edges,induced,exterior_comb G bad r edges induced⟩
  · exact chords V G conn (no_strict_ascent G bad) ray (separated_chords G path)

/-- The two structural residuals together are equivalent to the original ray case. -/
theorem equivalent_residuals : OMA.R_opg_seymours_self_minor_conjecture_R2.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro full
    constructor
    · intro V _ _ G hc _ h
      obtain ⟨r,ray,_⟩ := h
      exact full V G hc ⟨r,ray⟩
    · intro V _ _ G hc _ ray _
      exact full V G hc ray
  · rintro ⟨comb,chords⟩
    exact main comb chords

end OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R1
