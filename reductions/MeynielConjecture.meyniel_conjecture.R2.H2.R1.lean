import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R2
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Hamiltonian pursuit with half the high-degree vertices as guards

Each stationary cop controls its closed neighborhood. The graph induced
by the vertices of degree above two has no isolated vertices because
each of those vertices is incident to a chord. A largest independent
set and its complement both dominate these vertices. The smaller set
requires at most half as many stationary cops as there are high-degree
vertices. One additional cop sweeps the remaining path.
-/

namespace OMA.R_MeynielConjecture_meyniel_conjecture_R2_H2_R1

open MeynielConjecture SimpleGraph

private theorem already_caught {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (m : ℕ) {c : Fin k → V} {r : V} (h : ∃ i, c i = r) : CopsCatchWithin G k m c r := by
  cases m with
  | zero => exact h
  | succ _ => exact Or.inl h

private theorem catch_in_one_step {V : Type*} (G : SimpleGraph V) {k m : ℕ}
    {c : Fin k → V} {r : V} (h : ∃ i, Step G (c i) r) :
    CopsCatchWithin G k (m+1) c r := by
  obtain ⟨i, hi⟩ := h
  let next := Function.update c i r
  refine Or.inr ⟨next, ?_, Or.inl ⟨i,by simp [next]⟩⟩
  intro j
  by_cases he : j=i
  · subst j
    simpa [next] using hi
  · simp [next, he, Step]

/-- An induced-subgraph strategy works in the whole graph with a stationary cop at distance at most one from each
possible destination of an escape from the induced subgraph. -/
private theorem catch_with_stationary_guards {V : Type*} {G : SimpleGraph V}
    (U : Set V) {b k : ℕ} (guards : Fin b → V)
    (block : ∀ x ∈ U, ∀ y ∉ U, G.Adj x y → ∃ i, Step G (guards i) y) :
    ∀ (m : ℕ) (c : Fin k → U) (r : U), CopsCatchWithin (G.induce U) k m c r →
      CopsCatchWithin G (b+k) (m+1) (Fin.addCases guards fun i => (c i).val) r.val := by
  intro m
  induction m with
  | zero =>
    rintro c r ⟨i, hi⟩
    exact already_caught G _ ⟨Fin.natAdd b i, by simpa using congrArg Subtype.val hi⟩
  | succ m ih =>
    intro c r h
    change (∃ i, c i = r) ∨ ∃ c' : Fin k → U, (∀ i, Step (G.induce U) (c i) (c' i)) ∧
      ((∃ i, c' i = r) ∨ ∀ r', Step (G.induce U) r r' →
        CopsCatchWithin (G.induce U) k m c' r') at h
    rcases h with ⟨i, hi⟩ | ⟨c', hmove, hnext⟩
    · exact already_caught G _ ⟨Fin.natAdd b i, by simpa using congrArg Subtype.val hi⟩
    · apply Or.inr
      refine ⟨Fin.addCases guards (fun i => (c' i).val), ?_, ?_⟩
      · refine Fin.addCases (fun i => ?_) (fun i => ?_)
        · simp [Step]
        · rcases hmove i with h | h
          · simp [Step, h]
          · exact Or.inr (by simpa using h)
      · rcases hnext with ⟨i, hi⟩ | hu
        · exact Or.inl ⟨Fin.natAdd b i, by simpa using congrArg Subtype.val hi⟩
        · right
          intro r' hr'
          by_cases hmem : r' ∈ U
          · let y : U := ⟨r', hmem⟩
            have hm : Step (G.induce U) r y := by
              rcases hr' with he | hadj
              · exact Or.inl (Subtype.ext he)
              · exact Or.inr hadj
            exact ih c' y (hu y hm)
          · have hadj : G.Adj r.val r' :=
              hr'.resolve_left (fun he => hmem (he ▸ r.property))
            obtain ⟨i, hi⟩ := block r.val r.property r' hmem hadj
            exact catch_in_one_step G ⟨Fin.castAdd k i, by simpa using hi⟩


/-- A reserve cop can walk to a chosen position while all boundary guards remain fixed. -/
private theorem march_with_stationary_guards {V : Type*} {G : SimpleGraph V}
    (U : Set V) {b : ℕ} (guards : Fin b → V)
    (block : ∀ x ∈ U, ∀ y ∉ U, G.Adj x y → ∃ i, Step G (guards i) y)
    (budget steps : ℕ) (p : Fin (steps+1) → V)
    (moves : ∀ i : Fin steps, Step G (p i.castSucc) (p i.succ))
    (ready : ∀ r : U, CopsCatchWithin G (b+1) (budget+1)
      (Fin.addCases guards (fun _ => p (Fin.last steps))) r.val) :
    ∀ r : U, CopsCatchWithin G (b+1) (budget+steps+1)
      (Fin.addCases guards (fun _ => p 0)) r.val := by
  induction steps with
  | zero => simpa using ready
  | succ steps ih =>
    let tail : Fin (steps+1) → V := fun i => p i.succ
    have ht : ∀ i : Fin steps, Step G (tail i.castSucc) (tail i.succ) := by
      intro i
      have he : i.castSucc.succ = i.succ.castSucc := Fin.ext (by rfl)
      simpa only [tail, he] using moves i.succ
    have htail := ih tail ht (by simpa [tail] using ready)
    intro r
    let c' : Fin (b+1) → V := Fin.addCases guards
      (fun _ => p (0 : Fin (steps+1)).succ)
    apply Or.inr
    refine ⟨c', ?_, Or.inr ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_)
      · simp [c', Step]
      · simpa [c'] using moves 0
    · intro y hy
      by_cases hm : y ∈ U
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htail ⟨y,hm⟩
      · have ha : G.Adj r.val y := hy.resolve_left (fun h => hm (h ▸ r.property))
        obtain ⟨i,hi⟩ := block r.val r.property y hm ha
        have hc : CopsCatchWithin G (b+1) (budget+steps+1) c' y :=
          catch_in_one_step G ⟨Fin.castAdd 1 i, by simpa [c'] using hi⟩
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc


/-- The one-cop sweep of a path, using the index of each vertex as the invariant. -/
private theorem catch_on_ordered_path {V : Type*} (G : SimpleGraph V) (n : ℕ)
    (e : Fin (n+1) ≃ V)
    (adjacent : ∀ i : Fin n, G.Adj (e i.castSucc) (e i.succ))
    (local_edge : ∀ i j : Fin (n+1), G.Adj (e i) (e j) → Nat.dist i.val j.val ≤ 1) :
    ∀ r, CopsCatchWithin G 1 n (fun _ => e 0) r := by
  have sweep : ∀ (rem : ℕ) (i j : Fin (n+1)), i.val+rem = n → i.val ≤ j.val →
      CopsCatchWithin G 1 rem (fun _ => e i) (e j) := by
    intro rem
    induction rem with
    | zero =>
      intro i j hsum horder
      have h : i = j := Fin.ext (by have := j.isLt; omega)
      exact ⟨0, by rw [h]⟩
    | succ rem ih =>
      intro i j hsum horder
      by_cases he : i = j
      · exact already_caught G _ ⟨0, by rw [he]⟩
      have hi : i.val < n := by omega
      let k : Fin n := ⟨i.val, hi⟩
      let next := k.succ
      have hpre : k.castSucc = i := Fin.ext rfl
      have hwalk : Step G (e i) (e next) := Or.inr (hpre ▸ adjacent k)
      apply Or.inr
      refine ⟨(fun _ => e next), fun _ => hwalk, ?_⟩
      by_cases hhit : next = j
      · exact Or.inl ⟨0, by rw [hhit]⟩
      right
      intro r' hr'
      let j' := e.symm r'
      have hval : e j' = r' := e.apply_symm_apply r'
      have hd : Nat.dist j.val j'.val ≤ 1 := by
        rcases hr' with hh | hh
        · have jeq : j = j' := e.injective (hh.trans hval.symm)
          simp [jeq]
        · apply local_edge
          simpa [hval] using hh
      have hij : i.val + 2 ≤ j.val := by
        have hn : i.val ≠ j.val := fun h => he (Fin.ext h)
        have hj : i.val+1 ≠ j.val := fun h => hhit (Fin.ext h)
        omega
      have hstep : next.val ≤ j'.val := by
        change i.val+1 ≤ j'.val
        unfold Nat.dist at hd
        omega
      rw [← hval]
      exact ih next j' (by change i.val+1+rem = n; omega) hstep
  intro r
  rw [← e.apply_symm_apply r]
  exact sweep n 0 (e.symm r) (by simp) (by simp)


/-- Local path certificates for each unguarded start give a global strategy with one reserve
cop and the fixed guards. -/
private theorem copsWin_of_guarded_paths {V : Type*} {G : SimpleGraph V}
    {b : ℕ} (guards : Fin b → V) (start : V)
    (cover : ∀ r : V, (¬ ∃ i, Step G (guards i) r) →
      ∃ (U : Set V) (_hr : r ∈ U) (n : ℕ) (e : Fin (n+1) ≃ U)
        (steps : ℕ) (p : Fin (steps+1) → V),
      (∀ x ∈ U, ∀ y ∉ U, G.Adj x y → ∃ i, Step G (guards i) y) ∧
      (∀ i : Fin n, G.Adj (e i.castSucc).val (e i.succ).val) ∧
      (∀ i j : Fin (n+1), G.Adj (e i).val (e j).val → Nat.dist i.val j.val ≤ 1) ∧
      p 0 = start ∧ p (Fin.last steps) = (e 0).val ∧
      (∀ i : Fin steps, Step G (p i.castSucc) (p i.succ))) :
    CopsWin G (b+1) := by
  classical
  refine ⟨Fin.addCases guards (fun _ => start), ?_⟩
  intro r
  by_cases hg : ∃ i, Step G (guards i) r
  · obtain ⟨i,hi⟩ := hg
    exact ⟨1, catch_in_one_step G ⟨Fin.castAdd 1 i, by simpa using hi⟩⟩
  obtain ⟨U, hr, n, e, steps, p, block, hadj, hlocal, hstart, hlast, moves⟩ := cover r hg
  have ready (r' : U) : CopsCatchWithin G (b+1) (n+1)
      (Fin.addCases guards (fun _ => p (Fin.last steps))) r'.val := by
    rw [hlast]
    exact catch_with_stationary_guards U guards block n (fun _ => e 0) r'
      (catch_on_ordered_path (G.induce U) n e hadj hlocal r')
  have h := march_with_stationary_guards U guards block n steps p moves ready ⟨r,hr⟩
  exact ⟨n+steps+1, by simpa [hstart] using h⟩


private theorem hamiltonian_cycle_layout {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (hn : 2 < Fintype.card W) (hG : G.IsHamiltonian) :
    ∃ e : Fin (Fintype.card W) ≃ W,
      ∀ (i j : Fin (Fintype.card W)), (cycleGraph (Fintype.card W)).Adj i j → G.Adj (e i) (e j) := by
  obtain ⟨v,p,hp⟩ := hG (by omega)
  have hcont := (cycleGraph_isContained_iff hn).2 ⟨v,p,hp.isCycle,hp.length_eq⟩
  obtain ⟨f⟩ := hcont
  let e := Equiv.ofBijective f ⟨f.injective,
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨f.injective, by simp⟩ |>.surjective⟩
  exact ⟨e,fun _ _ h => f.toHom.map_adj h⟩


/-- At a vertex of degree at most two, a spanning cycle accounts for every incident edge. -/
private theorem hamiltonian_layout_no_chord_at_low_degree {n : ℕ} {W : Type*} [Fintype W]
    [DecidableEq W] {G : SimpleGraph W} (hn : 2 < n) (e : Fin n ≃ W)
    (hedge : ∀ i j, (cycleGraph n).Adj i j → G.Adj (e i) (e j))
    {i j : Fin n} (hlow : (G.neighborSet (e i)).ncard ≤ 2) :
    G.Adj (e i) (e j) ↔ (cycleGraph n).Adj i j := by
  classical
  refine ⟨?_, hedge i j⟩
  intro hadj
  let C := (cycleGraph n).neighborFinset i
  let S := C.image e
  have hc : C.card = 2 := by
    dsimp [C]
    obtain ⟨m, hm⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
    subst n
    exact cycleGraph_degree_three_le
  have hs : S.card = 2 := by
    rw [Finset.card_image_of_injective _ e.injective, hc]
  have hsub : S ⊆ G.neighborFinset (e i) := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
    exact (G.mem_neighborFinset (e i) (e k)).mpr (hedge i k (((cycleGraph n).mem_neighborFinset i k).mp hk))
  have hcard : (G.neighborFinset (e i)).card ≤ S.card := by
    rw [hs, ← Set.ncard_coe_finset, coe_neighborFinset]
    exact hlow
  have he := Finset.eq_of_subset_of_card_le hsub hcard
  have hmem : e j ∈ S := by rw [he]; exact (G.mem_neighborFinset (e i) (e j)).mpr hadj
  obtain ⟨k,hk,hkj⟩ := Finset.mem_image.mp hmem
  exact ((cycleGraph n).mem_neighborFinset i j).mp (e.injective hkj ▸ hk)


/-- Ordinary consecutive indices and the two wrap-around orientations are the only cycle edges. -/
private theorem cycle_layout_adj_order {n : ℕ} (hn : 2 < n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ i.val+1=j.val ∨ j.val+1=i.val ∨
      (i.val=0 ∧ j.val+1=n) ∨ (j.val=0 ∧ i.val+1=n) := by
  have unit (a b : Fin n) : (a-b).val=1 ↔ b.val+1=a.val ∨
      (a.val=0 ∧ b.val+1=n) := by
    rw [← Int.ofNat_inj, Fin.intCast_val_sub_eq_sub_add_ite]
    have ha := a.isLt
    have hb := b.isLt
    split
    · rename_i hh
      change b.val ≤ a.val at hh
      omega
    · rename_i hh
      change ¬ b.val ≤ a.val at hh
      omega
  rw [cycleGraph_adj', unit i j, unit j i]
  tauto


/-- Around an unmarked index, the nearest marked indices bound an unmarked interval.
The right boundary can be the end of the linear indexing. -/
private theorem finite_marked_interval {n : ℕ} (marked : ℕ → Prop) (hmark : marked 0)
    {r : ℕ} (hr : r < n) (hun : ¬ marked r) :
    ∃ a b : ℕ, a < r ∧ r < b ∧ b ≤ n ∧ marked a ∧
      (b = n ∨ marked b) ∧ ∀ i, a < i → i < b → ¬ marked i := by
  classical
  let left (d : ℕ) := d ≤ r ∧ marked (r-d)
  let right (d : ℕ) := r+d=n ∨ (r+d<n ∧ marked (r+d))
  have hl : ∃ d, left d := ⟨r, le_rfl, by simpa using hmark⟩
  have hh : ∃ d, right d := ⟨n-r, Or.inl (by omega)⟩
  let dl := Nat.find hl
  let dr := Nat.find hh
  have hsL := Nat.find_spec hl
  have hsR := Nat.find_spec hh
  change dl ≤ r ∧ marked (r-dl) at hsL
  change r+dr=n ∨ (r+dr<n ∧ marked (r+dr)) at hsR
  have hdl : 0 < dl := by
    by_contra! he
    have hz : dl=0 := by omega
    exact hun (by simpa [hz] using hsL.2)
  have hdr : 0 < dr := by
    by_contra! he
    have hz : dr=0 := by omega
    rcases hsR with h | ⟨_,hm⟩
    · omega
    · exact hun (by simpa [hz] using hm)
  refine ⟨r-dl, r+dr, by omega, by omega, ?_, hsL.2, ?_, ?_⟩
  · rcases hsR with h | ⟨h,_⟩ <;> omega
  · exact hsR.elim Or.inl (fun h => Or.inr h.2)
  · intro i hiL hiR hmarki
    by_cases hir : i ≤ r
    · have hleft : left (r-i) := by
        refine ⟨by omega, ?_⟩
        simpa [show r-(r-i)=i by omega] using hmarki
      have hdist : dl ≤ r-i := Nat.find_min' hl hleft
      omega
    · have hright : right (i-r) := by
        right
        have hbound : r+dr ≤ n := by rcases hsR with h | ⟨h,_⟩ <;> omega
        exact ⟨by omega, by simpa [show r+(i-r)=i by omega] using hmarki⟩
      have hdist : dr ≤ i-r := Nat.find_min' hh hright
      omega


open MeynielConjecture

/-- A cyclic vertex indexing with all junctions and index zero guarded gives a
certified path and a route from index zero for every unguarded robber start. -/
private theorem guarded_intervals_from_cycle {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (hn : 2 < n) (e : Fin n ≃ W)
    (hedge : ∀ i j, (cycleGraph n).Adj i j → G.Adj (e i) (e j))
    {b : ℕ} (guards : Fin b → W)
    (hstart : ∃ i, Step G (guards i) (e ⟨0,by omega⟩))
    (hlow : ∀ v, (¬ ∃ i, Step G (guards i) v) → (G.neighborSet v).ncard ≤ 2)
    (r : W) (hr : ¬ ∃ i, Step G (guards i) r) :
    ∃ (U : Set W) (_hr : r ∈ U) (length : ℕ) (p : Fin (length+1) ≃ U)
      (steps : ℕ) (route : Fin (steps+1) → W),
      (∀ x ∈ U, ∀ y ∉ U, G.Adj x y → ∃ i, Step G (guards i) y) ∧
      (∀ i : Fin length, G.Adj (p i.castSucc).val (p i.succ).val) ∧
      (∀ i j : Fin (length+1), G.Adj (p i).val (p j).val → Nat.dist i.val j.val ≤ 1) ∧
      route 0 = e ⟨0,by omega⟩ ∧ route (Fin.last steps) = (p 0).val ∧
      (∀ i : Fin steps, Step G (route i.castSucc) (route i.succ)) := by
  classical
  let rIndex := e.symm r
  let marked (i : ℕ) := ∃ h : i<n, ∃ k, Step G (guards k) (e ⟨i,h⟩)
  have hm0 : marked 0 := ⟨by omega,hstart⟩
  have notMarkedR : ¬ marked rIndex.val := by
    rintro ⟨_,i,hi⟩
    exact hr ⟨i, by simpa [rIndex] using hi⟩
  obtain ⟨a,z,ha,hz,hzn,hma,hmz,hun⟩ :=
    finite_marked_interval marked hm0 rIndex.isLt notMarkedR
  let U : Set W := {v | a < (e.symm v).val ∧ (e.symm v).val < z}
  let length := z-a-2
  have hlength : length+1=z-a-1 := by dsimp [length]; omega
  let node (i : Fin (length+1)) : Fin n := ⟨a+1+i.val, by
    have := i.isLt
    omega⟩
  let toU (i : Fin (length+1)) : U := ⟨e (node i), by
    change a < (e.symm (e (node i))).val ∧ (e.symm (e (node i))).val < z
    rw [e.symm_apply_apply]
    have := i.isLt
    change a < a+1+i.val ∧ a+1+i.val < z
    omega⟩
  have hbij : Function.Bijective toU := by
    constructor
    · intro i j h
      have he := congrArg Subtype.val h
      have hn := e.injective he
      have hv := congrArg Fin.val hn
      apply Fin.ext
      change a+1+i.val=a+1+j.val at hv
      omega
    · intro v
      let j := e.symm v.val
      have hb : a < j.val ∧ j.val < z := v.property
      let i : Fin (length+1) := ⟨j.val-(a+1), by omega⟩
      refine ⟨i,Subtype.ext ?_⟩
      change e (node i)=v.val
      have he : node i=j := by
        apply Fin.ext
        change a+1+(j.val-(a+1))=j.val
        omega
      rw [he]
      exact e.apply_symm_apply v.val
  let p := Equiv.ofBijective toU hbij
  have pval (i : Fin (length+1)) : (p i).val = e (node i) := rfl
  let steps := a+1
  let route (i : Fin (steps+1)) : W := e ⟨i.val,by have := i.isLt; dsimp [steps] at *; omega⟩
  have hpr : r ∈ U := ⟨ha,hz⟩
  have guard_of_mark (j : Fin n) (hm : marked j.val) : ∃ i, Step G (guards i) (e j) := by
    obtain ⟨_,i,hi⟩ := hm
    exact ⟨i,hi⟩
  have degree_le (i : Fin n) (ha' : a < i.val) (hz' : i.val < z) :
      (G.neighborSet (e i)).ncard ≤ 2 :=
    hlow _ (fun h => hun i.val ha' hz' ⟨i.isLt,h⟩)
  refine ⟨U,hpr,length,p,steps,route,?_,?_,?_,rfl,?_,?_⟩
  · intro x hx y hy hxy
    let i := e.symm x
    let j := e.symm y
    have hi : a < i.val ∧ i.val < z := hx
    have hj : ¬ (a < j.val ∧ j.val < z) := hy
    have hG : G.Adj (e i) (e j) := by simpa [i,j] using hxy
    have hC := (hamiltonian_layout_no_chord_at_low_degree hn e hedge (degree_le i hi.1 hi.2)).mp hG
    apply (show (∃ k, Step G (guards k) (e j)) → ∃ k, Step G (guards k) y by simpa [j])
    apply guard_of_mark
    rcases (cycle_layout_adj_order hn i j).mp hC with h | h | h | h
    · have hval : j.val=z := by omega
      rw [hval]
      exact hmz.resolve_left (by have := j.isLt; omega)
    · have hval : j.val=a := by omega
      rwa [hval]
    · omega
    · rw [h.1]
      exact hm0
  · intro i
    rw [pval,pval]
    apply hedge
    exact (cycle_layout_adj_order hn _ _).2 (Or.inl (by rfl))
  · intro i j hij
    rw [pval,pval] at hij
    have hi0 : a < (node i).val := by change a<a+1+i.val; omega
    have hiz : (node i).val < z := by have := i.isLt; change a+1+i.val<z; omega
    obtain h | h | h | h := (cycle_layout_adj_order hn (node i) (node j)).mp
      ((hamiltonian_layout_no_chord_at_low_degree hn e hedge (degree_le _ hi0 hiz)).mp hij)
    · change a+1+i.val+1=a+1+j.val at h
      unfold Nat.dist
      omega
    · change a+1+j.val+1=a+1+i.val at h
      unfold Nat.dist
      omega
    · omega
    · have hj0 : a < (node j).val := by change a<a+1+j.val; omega
      omega
  · rw [pval]
    apply congrArg e
    apply Fin.ext
    simp [steps,node]
  · intro i
    apply Or.inr
    apply hedge
    exact (cycle_layout_adj_order hn _ _).2 (Or.inl (by rfl))



/-- Stationary cops need only dominate the junctions of a Hamiltonian graph.
One additional cop sweeps the path containing the robber. -/
theorem ham_cops_le_of_junction_domination {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (hh : G.IsHamiltonian) (hn : 2 < Fintype.card W)
    {b : ℕ} (hb : 0 < b) (guards : Fin b → W)
    (dom : ∀ v : W, 2 < (G.neighborSet v).ncard → ∃ i, Step G (guards i) v) :
    copNumber G ≤ b+1 := by
  classical
  let v := guards ⟨0,hb⟩
  let : NeZero (Fintype.card W) := ⟨by omega⟩
  obtain ⟨e,he⟩ := hamiltonian_cycle_layout hn hh
  let rot := Equiv.addRight (e.symm v)
  let cyc := rot.trans e
  have hzero : cyc ⟨0,by omega⟩ = v := by
    have ho : (⟨0,by omega⟩ : Fin (Fintype.card W)) = 0 := rfl
    simp [cyc,rot,ho]
  have hedge (i j : Fin (Fintype.card W)) (h : (cycleGraph _).Adj i j) :
      G.Adj (cyc i) (cyc j) := by
    apply he
    rw [cycleGraph_adj'] at h ⊢
    simpa [rot, add_sub_add_right_eq_sub] using h
  have hstart : ∃ i, Step G (guards i) (cyc ⟨0,by omega⟩) :=
    ⟨⟨0,hb⟩, Or.inl hzero.symm⟩
  have hlow (x : W) (hun : ¬ ∃ i, Step G (guards i) x) :
      (G.neighborSet x).ncard ≤ 2 :=
    Nat.le_of_not_gt fun h => hun (dom x h)
  exact Nat.sInf_le (copsWin_of_guarded_paths guards (cyc ⟨0,by omega⟩)
    (fun r hr => guarded_intervals_from_cycle hn cyc hedge guards hstart hlow r hr))


private theorem no_isolated_junctions {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (hh : G.IsHamiltonian) (hn : 2 < Fintype.card W)
    (x : W) (hx : 2 < (G.neighborSet x).ncard) :
    ∃ y : W, G.Adj x y ∧ 2 < (G.neighborSet y).ncard := by
  classical
  let : NeZero (Fintype.card W) := ⟨by omega⟩
  obtain ⟨e,he⟩ := hamiltonian_cycle_layout hn hh
  let i := e.symm x
  let S := ((cycleGraph (Fintype.card W)).neighborFinset i).image e
  have hcard : S.card = 2 := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ e.injective]
    have deg (n : ℕ) (hn : 2 < n) (i : Fin n) : ((cycleGraph n).neighborFinset i).card = 2 := by
      obtain ⟨j,hj⟩ : ∃ j : ℕ, n=j+3 := ⟨n-3,by omega⟩
      subst n
      exact cycleGraph_degree_three_le
    exact deg _ hn i
  by_contra! h
  have hsub : G.neighborFinset x ⊆ S := by
    intro y hy
    have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
    let j := e.symm y
    have hG : G.Adj (e j) (e i) := by simpa [i,j] using hxy.symm
    have hlow : (G.neighborSet (e j)).ncard ≤ 2 := by simpa [j] using h y hxy
    have hC := (hamiltonian_layout_no_chord_at_low_degree hn e he hlow).mp hG
    have hj := ((cycleGraph _).mem_neighborFinset i j).mpr hC.symm
    exact Finset.mem_image.mpr ⟨j,hj,e.apply_symm_apply y⟩
  have hle := Finset.card_le_card hsub
  rw [hcard,← Set.ncard_coe_finset,G.coe_neighborFinset] at hle
  omega

private theorem small_dominating_set {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (B : Finset W) (hB : B.Nonempty)
    (hN : ∀ x ∈ B, ∃ y ∈ B, G.Adj x y) :
    ∃ S : Finset W, S.Nonempty ∧ 2*S.card ≤ B.card ∧
      ∀ x ∈ B, ∃ y ∈ S, Step G y x := by
  classical
  let ind (S : Finset W) : Prop := ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y
  let candidates := B.powerset.filter ind
  have hnon : candidates.Nonempty := ⟨∅, by simp [candidates,ind]⟩
  obtain ⟨I,hI,hmax⟩ := Finset.exists_max_image candidates Finset.card hnon
  have hIB := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
  have hi := (Finset.mem_filter.mp hI).2
  let J := B \ I
  have hdomI (x : W) (hx : x ∈ B) : ∃ y ∈ I, Step G y x := by
    by_cases hxi : x ∈ I
    · exact ⟨x,hxi,Or.inl rfl⟩
    by_contra! h
    have hin : insert x I ∈ candidates := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hIB),?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl|haI
      · rcases Finset.mem_insert.mp hb with rfl|hbI
        · exact G.irrefl hab
        · exact h b hbI (Or.inr hab.symm)
      · rcases Finset.mem_insert.mp hb with rfl|hbI
        · exact h a haI (Or.inr hab)
        · exact hi a haI b hbI hab
    have hle := hmax _ hin
    rw [Finset.card_insert_of_notMem hxi] at hle
    omega
  have hdomJ (x : W) (hx : x ∈ B) : ∃ y ∈ J, Step G y x := by
    by_cases hxi : x ∈ I
    · obtain ⟨y,hy,hadj⟩ := hN x hx
      have hyn : y ∉ I := fun h => hi x hxi y h hadj
      exact ⟨y,Finset.mem_sdiff.mpr ⟨hy,hyn⟩,Or.inr hadj.symm⟩
    · exact ⟨x,Finset.mem_sdiff.mpr ⟨hx,hxi⟩,Or.inl rfl⟩
  obtain ⟨v,hv⟩ := hB
  have hnI : I.Nonempty := by obtain ⟨y,hy,_⟩ := hdomI v hv; exact ⟨y,hy⟩
  have hnJ : J.Nonempty := by obtain ⟨y,hy,_⟩ := hdomJ v hv; exact ⟨y,hy⟩
  have hc : J.card + I.card = B.card := by
    dsimp [J]
    exact Finset.card_sdiff_add_card_eq_card hIB
  by_cases h : I.card ≤ J.card
  · exact ⟨I,hnI,by omega,hdomI⟩
  · exact ⟨J,hnJ,by omega,hdomJ⟩

/-- A positive number of junctions in a Hamiltonian graph can be handled
with at most half as many stationary cops and one reserve. -/
theorem ham_cops_le_half_junctions_add_one {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (hh : G.IsHamiltonian)
    (hb : 0 < ({x | 2 < (G.neighborSet x).ncard} : Set W).ncard) :
    copNumber G ≤ ({x | 2 < (G.neighborSet x).ncard} : Set W).ncard / 2 + 1 := by
  classical
  let B : Finset W := Finset.univ.filter (fun x => 2 < (G.neighborSet x).ncard)
  have hB : B.card = ({x | 2 < (G.neighborSet x).ncard} : Set W).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [B]
  have hnon : B.Nonempty := Finset.card_pos.mp (hB ▸ hb)
  obtain ⟨x,hx⟩ := hnon
  have hxdeg := (Finset.mem_filter.mp hx).2
  have hn : 2 < Fintype.card W := by
    refine hxdeg.trans_le ?_
    rw [← G.coe_neighborFinset x, Set.ncard_coe_finset]
    exact Finset.card_le_univ _
  have hN (x : W) (hx : x ∈ B) : ∃ y ∈ B, G.Adj x y := by
    obtain ⟨y,hadj,hy⟩ := no_isolated_junctions G hh hn x (Finset.mem_filter.mp hx).2
    exact ⟨y,by simp [B,hy],hadj⟩
  obtain ⟨S,hnS,hs,hdom⟩ := small_dominating_set G B ⟨x,hx⟩ hN
  let b := S.card
  let list : Fin b ≃ {x // x ∈ S} := (Fintype.equivFinOfCardEq (by simp [b])).symm
  let guards (i : Fin b) : W := (list i).val
  have hd (v : W) (hv : 2 < (G.neighborSet v).ncard) : ∃ i, Step G (guards i) v := by
    obtain ⟨y,hy,hstep⟩ := hdom v (by simp [B,hv])
    exact ⟨list.symm ⟨y,hy⟩,by simpa [guards] using hstep⟩
  have hwin := ham_cops_le_of_junction_domination G hh hn (Finset.card_pos.mpr hnS) guards hd
  rw [← hB]
  change copNumber G ≤ S.card+1 at hwin
  omega


/-- The stationary bound also covers the cycle and singleton cases. -/
private theorem ham_cops_le_max_half {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (hh : G.IsHamiltonian) :
    copNumber G ≤ max 2 (({x | 2 < (G.neighborSet x).ncard} : Set W).ncard/2+1) := by
  classical
  let B : Set W := {x | 2 < (G.neighborSet x).ncard}
  change copNumber G ≤ max 2 (B.ncard/2+1)
  by_cases hB : 0 < B.ncard
  · exact (ham_cops_le_half_junctions_add_one G hh hB).trans (le_max_right _ _)
  · have hzero : B = ∅ := (Set.ncard_eq_zero (Set.toFinite B)).mp (by omega)
    have hne : Nonempty W := hh.connected.nonempty
    let v := Classical.choice hne
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr hne
    by_cases hsmall : Fintype.card W = 1
    · let : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hsmall.le
      have hwin : CopsWin G 1 := ⟨fun _ => v,fun r => ⟨0,⟨0,Subsingleton.elim _ _⟩⟩⟩
      exact (Nat.sInf_le hwin).trans (by omega)
    · have htwo : Fintype.card W ≠ 2 := fun h => not_isHamiltonian_of_card_eq_two h hh
      have hn : 2 < Fintype.card W := by omega
      have hwin : copNumber G ≤ 1+1 :=
        ham_cops_le_of_junction_domination G hh hn (b:=1) (by decide) (fun _ => v)
          (fun x hx => False.elim (show x ∈ (∅ : Set W) from hzero ▸ (show x ∈ B from hx)))
      exact hwin.trans (le_max_left _ _)

private noncomputable def junctions {W : Type} (G : SimpleGraph W) : ℕ :=
  ({x | 2 < (G.neighborSet x).ncard} : Set W).ncard

private def Remaining (regime : ℕ → ℕ → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W),
      G.IsBipartite → G.IsHamiltonian →
      2 * junctions G ≤ Fintype.card W + 4 →
      2 * Real.sqrt (Fintype.card W) < ((max 2 (junctions G/2+1) : ℕ) : ℝ) →
      regime (junctions G) (Fintype.card W) →
      (copNumber G : ℝ) ≤ C * Real.sqrt (Fintype.card W)

/-- The outstanding graphs with at most one junction per four vertices. -/
def H1 : Prop := Remaining (fun b n => 4*b ≤ n)

/-- The outstanding graphs with more than one junction per four vertices. -/
def H2 : Prop := Remaining (fun b n => n < 4*b)

theorem main : H1 → H2 → OMA.R_MeynielConjecture_meyniel_conjecture_R2.H2 := by
  rintro ⟨C,hC,hCbound⟩ ⟨D,hD,hDbound⟩
  let E := max 2 (max C D)
  have hE : 0 < E := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨E,hE,?_⟩
  intro W _ _ G hb hh hcount
  by_cases hs : ((max 2 (junctions G/2+1) : ℕ) : ℝ) ≤ 2 * Real.sqrt (Fintype.card W)
  · have hle : copNumber G ≤ max 2 (junctions G/2+1) := ham_cops_le_max_half G hh
    exact (Nat.cast_le.mpr hle).trans
      (hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
  · by_cases hquarter : 4 * junctions G ≤ Fintype.card W
    · exact (hCbound W G hb hh hcount (lt_of_not_ge hs) hquarter).trans
        (mul_le_mul_of_nonneg_right ((le_max_left C D).trans (le_max_right _ _)) (Real.sqrt_nonneg _))
    · exact (hDbound W G hb hh hcount (lt_of_not_ge hs) (lt_of_not_ge hquarter)).trans
        (mul_le_mul_of_nonneg_right ((le_max_right C D).trans (le_max_right _ _)) (Real.sqrt_nonneg _))

end OMA.R_MeynielConjecture_meyniel_conjecture_R2_H2_R1
