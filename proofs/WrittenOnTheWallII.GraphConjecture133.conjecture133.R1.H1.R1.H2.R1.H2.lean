import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

section OMA133_Partial133

namespace Graffiti133

open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
def FourCycleFree (G : SimpleGraph V) : Prop :=
  ∀ a b x y, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y

private lemma take_length {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i ≤ p.length) :
    (p.take i).length = i := by
  induction p generalizing i with
  | nil =>
    have ei : i = 0 := by simpa using hi
    subst i
    rfl
  | cons h q ih =>
    cases i with
    | zero => rfl
    | succ i =>
        change (q.take i).length + 1 = i + 1
        rw [ih i (by simp only [Walk.length_cons] at hi; omega)]

private lemma drop_length {u v : V} (p : G.Walk u v) (i : ℕ) :
    (p.drop i).length = p.length - i := by
  induction p generalizing i with
  | nil => cases i <;> simp [Walk.drop]
  | cons h q ih =>
    cases i with
    | zero => simp [Walk.drop]
    | succ i =>
        change (q.drop i).length = (q.length + 1) - (i + 1)
        rw [ih i, Nat.add_sub_add_right]

private lemma prefix_level (hc : G.Connected) {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i := by
  have h₁ := G.dist_le (p.take i)
  rw [take_length p i hi] at h₁
  have h₂ := G.dist_le (p.drop i)
  rw [drop_length] at h₂
  have h₃ := hc.dist_triangle (u := u) (v := p.getVert i) (w := v)
  omega

/-- The vertices of a geodesic form an induced path, with no repetitions. -/
theorem geodesic_induced (hc : G.Connected) {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) :
    ∃ f : Fin (p.length + 1) → V, Function.Injective f ∧
      ∀ i j : Fin (p.length + 1), i < j → (G.Adj (f i) (f j) ↔ (i : ℕ) + 1 = j) := by
  let f (i : Fin (p.length + 1)) := p.getVert i
  have levels (i : Fin (p.length + 1)) : G.dist u (f i) = i :=
    prefix_level hc p hp (by omega)
  refine ⟨f, ?_, ?_⟩
  · intro i j hh
    apply Fin.ext
    rw [← levels i, ← levels j, hh]
  · intro i j hij
    constructor
    · intro h
      have h₀ := hc.dist_triangle (u := u) (v := f i) (w := f j)
      rw [levels i, levels j, dist_eq_one_iff_adj.mpr h] at h₀
      change i.val < j.val at hij
      omega
    · intro h
      have hi : i.val < p.length := by omega
      have h₀ := p.adj_getVert_succ hi
      change G.Adj (p.getVert i) (p.getVert j)
      rw [← h]
      exact h₀

/-- Absence of four-cycles, expressed as uniqueness of common neighbours. -/
theorem extend_geodesic (hc : G.Connected) (hc4 : FourCycleFree G)
    {u v w : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hlen : 0 < p.length) (hw : G.Adj v w)
    (hwpen : w ≠ p.getVert (p.length - 1))
    (hwtri : ¬ G.Adj (p.getVert (p.length - 1)) w) :
    ∃ f : Fin (p.length + 2) → V, Function.Injective f ∧
      ∀ i j : Fin (p.length + 2), i < j → (G.Adj (f i) (f j) ↔ (i : ℕ) + 1 = j) := by
  let d := p.length
  have dpos : 0 < d := hlen
  have hdp : d = G.dist u v := hp
  have last : p.getVert d = v := p.getVert_length
  have lvl (i : ℕ) (hi : i ≤ d) : G.dist u (p.getVert i) = i := prefix_level hc p hp hi
  have adj_old (i j : ℕ) (hi : i < j) (hj : j ≤ d) :
      G.Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j := by
    constructor
    · intro ha
      have h := hc.dist_triangle (u := u) (v := p.getVert i) (w := p.getVert j)
      rw [lvl i (by omega), lvl j hj, dist_eq_one_iff_adj.mpr ha] at h
      omega
    · rintro rfl
      exact p.adj_getVert_succ (by omega)
  have pred_adj : G.Adj (p.getVert (d - 1)) v := by
    have e : d - 1 + 1 = d := by omega
    exact Eq.mp (congrArg (fun x => G.Adj (p.getVert (d - 1)) x) last)
      ((adj_old (d - 1) d (by omega) (by omega)).mpr e)
  have avoid (i : ℕ) (hi : i < d) : ¬ G.Adj (p.getVert i) w := by
    intro hiw
    have hdist := hc.dist_triangle (u := u) (v := w) (w := v)
    have hdist' := hc.dist_triangle (u := u) (v := p.getVert i) (w := w)
    rw [dist_eq_one_iff_adj.mpr hw.symm, ← hdp] at hdist
    rw [lvl i (by omega), dist_eq_one_iff_adj.mpr hiw] at hdist'
    by_cases hi' : i = d - 1
    · exact hwtri (hi' ▸ hiw)
    have e : i + 1 = d - 1 := by omega
    have he : p.getVert i ≠ v := by
      intro hh
      have h := lvl i (by omega)
      rw [hh, ← hdp] at h
      omega
    apply hwpen
    exact hc4 _ _ _ _ he hiw hw ((adj_old i (d - 1) (by omega) (by omega)).mpr e) pred_adj.symm
  have separate (i : ℕ) (hi : i ≤ d) : p.getVert i ≠ w := by
    intro he
    by_cases h : i = d
    · subst i
      exact hw.ne (last.symm.trans he)
    · have hp' : G.Adj (p.getVert i) (p.getVert d) := by rw [he, last]; exact hw.symm
      have eq := (adj_old i d (by omega) (by omega)).mp hp'
      have e : i = d - 1 := by omega
      exact hwpen (he.symm.trans (congrArg p.getVert e))
  let f (i : Fin (d + 2)) : V :=
    if i.val ≤ d then p.getVert i else w
  have f_old (i : Fin (d + 2)) (hi : i.val ≤ d) : f i = p.getVert i :=
    if_pos hi
  have f_new (i : Fin (d + 2)) (hi : ¬ i.val ≤ d) : f i = w := if_neg hi
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    apply Fin.ext
    by_cases hi : i.val ≤ d <;> by_cases hj : j.val ≤ d
    · rw [f_old _ hi, f_old _ hj] at h
      rw [← lvl i hi, ← lvl j hj, h]
    · rw [f_old _ hi, f_new _ hj] at h
      exact (separate i hi h).elim
    · rw [f_new _ hi, f_old _ hj] at h
      exact (separate j hj h.symm).elim
    · omega
  · intro i j hij
    change i.val < j.val at hij
    by_cases hj : j.val ≤ d
    · have hi : i.val ≤ d := by omega
      rw [f_old _ hi, f_old _ hj]
      exact adj_old i j hij hj
    · have hi : i.val ≤ d := by omega
      rw [f_old _ hi, f_new _ hj]
      by_cases he : i.val = d
      · rw [he, last]
        exact iff_of_true hw (by omega)
      · exact iff_of_false (avoid i (by omega)) (by omega)

/-- Three distinct neighbours at the end of a positive-length geodesic
guarantee a one-vertex induced extension in a graph with no four-cycle. -/
theorem extend_geodesic_end_three (hc : G.Connected) (hc4 : FourCycleFree G)
    {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hlen : 0 < p.length)
    (hthree : ∃ a b c, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ∃ f : Fin (p.length + 2) → V, Function.Injective f ∧
      ∀ i j : Fin (p.length + 2), i < j → (G.Adj (f i) (f j) ↔ (i : ℕ) + 1 = j) := by
  classical
  let z := p.getVert (p.length - 1)
  have zv : G.Adj z v := by
    have ht := p.adj_getVert_succ (i := p.length - 1) (by omega)
    rwa [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at ht
  have exists_pair : ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ z ∧ b ≠ z ∧ a ≠ b := by
    obtain ⟨a, b, c, ha, hb, hcc, hab, hac, hbc⟩ := hthree
    by_cases e : a = z
    · subst a
      exact ⟨b,c,hb,hcc,Ne.symm hab,Ne.symm hac,hbc⟩
    by_cases e₂ : b = z
    · subst b
      exact ⟨a,c,ha,hcc,e,Ne.symm hbc,hac⟩
    exact ⟨a,b,ha,hb,e,e₂,hab⟩
  obtain ⟨a,b,ha,hb,haz,hbz,hab⟩ := exists_pair
  by_cases hza : G.Adj z a
  · apply extend_geodesic hc hc4 p hp hlen hb hbz
    exact fun hzb => hab (hc4 z v a b zv.ne hza ha hzb hb)
  · exact extend_geodesic hc hc4 p hp hlen ha haz hza


variable [Fintype V]

/-- The minimum, over all vertices, of the maximum distance to another vertex. -/
noncomputable def catalogueRadiusNat (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.image (fun u => Finset.univ.sup (G.dist u))).min.getD 0

private lemma radius_le_ecc (G : SimpleGraph V) (u : V) :
    catalogueRadiusNat G ≤ Finset.univ.sup (G.dist u) := by
  classical
  unfold catalogueRadiusNat
  have hm : Finset.univ.sup (G.dist u) ∈
      Finset.univ.image (fun u => Finset.univ.sup (G.dist u)) :=
    Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
  have hl := Finset.min_le hm
  cases hmin : (Finset.univ.image (fun u => Finset.univ.sup (G.dist u))).min with
  | top => exact Nat.zero_le _
  | coe d => simpa [hmin, Option.getD] using hl

/-- The order is at least catalogueRadiusNat plus two for connected four-cycle-free
graphs that are not complete. This gives the real-average ≤ 2 band except
for the complete graphs (whose local independence is at most one). -/
theorem path_at_least_radius_add_two (G : SimpleGraph V) (hc : G.Connected)
    (hc4 : FourCycleFree G) (hnotcomplete : ∃ x y, x ≠ y ∧ ¬ G.Adj x y) :
    ∃ k, catalogueRadiusNat G + 2 ≤ k ∧ ∃ f : Fin k → V, Function.Injective f ∧
      ∀ i j : Fin k, i < j → (G.Adj (f i) (f j) ↔ (i : ℕ) + 1 = j) := by
  classical
  let r := catalogueRadiusNat G
  by_cases hfar : ∃ x y, r < G.dist x y
  · obtain ⟨x, y, hd⟩ := hfar
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
    exact ⟨p.length + 1, by omega, geodesic_induced hc p hp⟩
  push Not at hfar
  have hr : 2 ≤ r := by
    obtain ⟨x,y,hne,hnadj⟩ := hnotcomplete
    have hd := hc.one_lt_dist_of_ne_of_not_adj hne hnadj
    exact hd.trans_le (hfar x y)
  have exact_ecc (x : V) : ∃ y, G.dist x y = r := by
    obtain ⟨y, _, hy⟩ := Finset.exists_max_image Finset.univ (G.dist x)
      ⟨x, Finset.mem_univ _⟩
    have he : Finset.univ.sup (G.dist x) ≤ G.dist x y := Finset.sup_le_iff.mpr hy
    exact ⟨y, le_antisymm (hfar x y) ((radius_le_ecc G x).trans he)⟩
  by_cases hd3 : ∃ v a b c : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c
  · obtain ⟨v,a,b,c,ha,hb,hc',hab,hac,hbc⟩ := hd3
    obtain ⟨u, hu⟩ := exact_ecc v
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
    have hplen : p.length = r := by rw [hp, SimpleGraph.dist_comm, hu]
    exact ⟨p.length + 2, by omega, extend_geodesic_end_three hc hc4 p hp
      (by omega) ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩⟩
  letI : Nonempty V := hc.nonempty
  let u : V := Classical.choice ‹Nonempty V›
  obtain ⟨v, hv⟩ := exact_ecc u
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
  have hplen : p.length = r := hp.trans hv
  let z := p.getVert (p.length - 1)
  have zv : G.Adj z v := by
    have ht := p.adj_getVert_succ (i := p.length - 1) (by omega)
    rwa [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at ht
  have other_neighbor : ∃ w, G.Adj v w ∧ w ≠ z := by
    by_contra! hh
    obtain ⟨a, ha⟩ := exact_ecc z
    have hne : a ≠ v := by
      intro e
      have H : G.dist z v = 1 := dist_eq_one_iff_adj.mpr zv
      rw [e, H] at ha
      omega
    obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist v a
    have qpos : 0 < q.length := by
      cases q with
      | nil => exact (hne rfl).elim
      | cons e q => simp
    have qadj : G.Adj v (q.getVert 1) := by
      simpa using q.adj_getVert_succ (i := 0) qpos
    have eq := hh _ qadj
    have hqle := G.dist_le (q.drop 1)
    rw [drop_length, eq, ha, hq] at hqle
    have := hfar v a
    omega
  obtain ⟨w, hw, hwz⟩ := other_neighbor
  have hwtri : ¬ G.Adj z w := by
    intro hzw
    let b := p.getVert (p.length - 2)
    have bz : G.Adj b z := by
      have ht := p.adj_getVert_succ (i := p.length - 2) (by omega)
      rwa [show p.length - 2 + 1 = p.length - 1 by omega] at ht
    have hb : G.dist u b = p.length - 2 := prefix_level hc p hp (by omega)
    have hbv : b ≠ v := by
      intro e
      rw [e, ← hp] at hb
      omega
    have hbw : b ≠ w := by
      intro e
      have hd := hc.dist_triangle (u := u) (v := w) (w := v)
      rw [dist_eq_one_iff_adj.mpr hw.symm, ← hp, ← e, hb] at hd
      omega
    exact hd3 ⟨z,b,v,w,bz.symm,zv,hzw,hbv,hbw,hw.ne⟩
  exact ⟨p.length + 2, by omega,
    extend_geodesic hc hc4 p hp (by omega) hw hwz hwtri⟩


open scoped BigOperators

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
noncomputable def localIndependentSets (G : SimpleGraph V) (v : V) : Finset (Finset V) := by
  classical
  exact ((Finset.univ.filter (G.Adj v)).powerset.filter
    (fun A => ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
noncomputable def localIndependence (G : SimpleGraph V) (v : V) : ℕ :=
  (localIndependentSets G v).sup Finset.card

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
noncomputable def averageLocal (G : SimpleGraph V) : ℚ :=
  (∑ v, (localIndependence G v : ℚ)) / Fintype.card V

open Finset

universe u

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
def InducedPath {W : Type*} (H : SimpleGraph W) {k : ℕ} (f : Fin k → W) : Prop :=
  Function.Injective f ∧
    ∀ i j : Fin k, i < j → (H.Adj (f i) (f j) ↔ (i : ℕ) + 1 = j)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
omit [Fintype V] in
theorem fourCycleFree_iff (G : SimpleGraph V) :
    FourCycleFree G ↔ ¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧
      b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  constructor
  · rintro h ⟨a,b,c,d,_,hac,_,_,hbd,_,hab,hbc,hcd,hda⟩
    exact hbd (h a c b d hac hab hbc.symm hda.symm hcd)
  · intro h a c b d hac hab hcb had hcd
    by_contra hbd
    exact h ⟨a,b,c,d,hab.ne,hac,had.ne,hcb.ne.symm,hbd,hcd.ne,hab,hcb.symm,hcd,had.symm⟩

section Bipartite

end Bipartite

section Density

end Density

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
def NoSimpleFive133 (G : SimpleGraph V) : Prop :=
  ∀ a b c d e, [a,b,c,d,e].Nodup →
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a → False

end Graffiti133

end OMA133_Partial133

section OMA133_PentagonRead133

namespace Graffiti133Pentagon
open SimpleGraph Graffiti133 Finset
open scoped BigOperators

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 1000000 in
def pent (i j : Fin 5) : Prop := i + 1 = j ∨ j + 1 = i
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 1000000 in
private instance : DecidableRel pent := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 1000000 in
private def oma133_PentagonRead133_reserved (b : Fin 5 → Bool) (i j : Fin 6) : Prop :=
  if hi : i.val < 5 then
    if hj : j.val < 5 then pent ⟨i.val,hi⟩ ⟨j.val,hj⟩
    else b ⟨i.val,hi⟩ = true
  else if hj : j.val < 5 then b ⟨j.val,hj⟩ = true else False
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 1000000 in
private instance (b : Fin 5 → Bool) : DecidableRel (oma133_PentagonRead133_reserved b) := by
  intro i j
  unfold oma133_PentagonRead133_reserved
  split <;> split <;> infer_instance

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

end Graffiti133Pentagon

end OMA133_PentagonRead133

section OMA133_LocalDensity133

namespace Graffiti133Revisit
open SimpleGraph Graffiti133 Finset
open scoped BigOperators
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

end Graffiti133Revisit

end OMA133_LocalDensity133

section OMA133_FiveCycle133

namespace Graffiti133Revisit
open SimpleGraph Graffiti133 Finset
open scoped BigOperators

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 1000000 in
private def oma133_FiveCycle133_pent (i j : Fin 5) : Prop := i + 1 = j ∨ j + 1 = i
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 1000000 in
private instance : DecidableRel oma133_FiveCycle133_pent := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 1000000 in
private def oma133_FiveCycle133_reserved (b : Fin 5 → Bool) (i j : Fin 6) : Prop :=
  if hi : i.val < 5 then
    if hj : j.val < 5 then oma133_FiveCycle133_pent ⟨i.val,hi⟩ ⟨j.val,hj⟩
    else b ⟨i.val,hi⟩ = true
  else if hj : j.val < 5 then b ⟨j.val,hj⟩ = true else False
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 1000000 in
private instance (b : Fin 5 → Bool) : DecidableRel (oma133_FiveCycle133_reserved b) := by
  intro i j
  unfold oma133_FiveCycle133_reserved
  split <;> split <;> infer_instance

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

end Graffiti133Revisit

end OMA133_FiveCycle133

section OMA133_RoundedBand133

namespace Graffiti133Revisit
open SimpleGraph Graffiti133 Finset
open scoped BigOperators
variable {V : Type*} [Fintype V]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
theorem nat_density_of_le_average (G : SimpleGraph V) [Nonempty V] (d : ℕ)
    (h : (d : ℚ) ≤ averageLocal G) :
    d * Fintype.card V ≤ ∑ x, localIndependence G x := by
  classical
  unfold averageLocal at h
  have hn : (0 : ℚ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos (α := V)
  have hu := (le_div_iff₀ hn).mp h
  rw [← Nat.cast_sum, ← Nat.cast_mul] at hu
  exact_mod_cast hu

end Graffiti133Revisit

end OMA133_RoundedBand133

section OMA133_SixCycle133

namespace Graffiti133RevisitSix
open SimpleGraph Graffiti133 Graffiti133Revisit Finset
open scoped BigOperators

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
private def hex (i j : Fin 6) : Prop := i + 1 = j ∨ j + 1 = i
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
private instance : DecidableRel hex := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
private def oma133_SixCycle133_reserved (b : Fin 6 → Bool) (i j : Fin 7) : Prop :=
  if hi : i.val < 6 then
    if hj : j.val < 6 then hex ⟨i.val,hi⟩ ⟨j.val,hj⟩
    else b ⟨i.val,hi⟩ = true
  else if hj : j.val < 6 then b ⟨j.val,hj⟩ = true else False
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
private instance (b : Fin 6 → Bool) : DecidableRel (oma133_SixCycle133_reserved b) := by
  intro i j
  unfold oma133_SixCycle133_reserved
  split <;> split <;> infer_instance

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
theorem prepend_induced_with_positions {k : ℕ} (hk : 0 < k) {f : Fin k → V}
    (hf : InducedPath G f) (w : V) (hnew : ∀ i, w ≠ f i)
    (h₀ : G.Adj w (f ⟨0,hk⟩)) (h₁ : ∀ i : Fin k, 0 < i.val → ¬ G.Adj w (f i)) :
    ∃ ff : Fin (k+1) → V, InducedPath G ff ∧ ff ⟨0,by omega⟩ = w ∧
      ∀ i : Fin (k+1), ∀ hi : 0 < i.val, ff i = f ⟨i.val-1,by have := i.isLt; omega⟩ := by
  let F (i : Fin (k+1)) : V :=
    if h : i.val = 0 then w else f ⟨i.val-1,by omega⟩
  have head (i : Fin (k+1)) (hi : i.val = 0) : F i = w := dif_pos hi
  have tail (i : Fin (k+1)) (hi : i.val ≠ 0) :
      F i = f ⟨i.val-1,by have := i.isLt; omega⟩ := dif_neg hi
  refine ⟨F,⟨?_,?_⟩,head _ rfl, fun i hi => tail i (by omega)⟩
  · intro i j h
    apply Fin.ext
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · omega
    · rw [head _ hi,tail _ hj] at h
      exact (hnew _ h).elim
    · rw [tail _ hi,head _ hj] at h
      exact (hnew _ h.symm).elim
    · rw [tail _ hi,tail _ hj] at h
      have hh := congrArg Fin.val (hf.1 h)
      change i.val-1 = j.val-1 at hh
      omega
  · intro i j hij
    change i.val < j.val at hij
    have hji := j.isLt
    have hj : j.val ≠ 0 := by omega
    rw [tail _ hj]
    by_cases hi : i.val = 0
    · rw [head _ hi]
      by_cases h : j.val = 1
      · have hindex : (⟨j.val-1,by omega⟩ : Fin k) = ⟨0,hk⟩ :=
          Fin.ext (by change j.val-1=0; omega)
        rw [hindex]
        exact iff_of_true h₀ (by omega)
      · exact iff_of_false (h₁ _ (by change 0 < j.val-1; omega)) (by omega)
    · rw [tail _ hi,hf.2 _ _ (by change i.val-1 < j.val-1; omega)]
      change (i.val-1+1 = j.val-1) ↔ (i.val+1 = j.val)
      omega

end Graffiti133RevisitSix

end OMA133_SixCycle133

section OMA133_PentagonStructure133

namespace Graffiti133Pentagon
open SimpleGraph Graffiti133 Graffiti133Revisit Graffiti133RevisitSix Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
def Outside (c : Fin 5 → V) (x : V) : Prop := ∀ i, x ≠ c i
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
def One (G : SimpleGraph V) (c : Fin 5 → V) (x : V) (i : Fin 5) : Prop :=
  Outside c x ∧ ∀ j, G.Adj x (c j) ↔ j = i
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
def Two (G : SimpleGraph V) (c : Fin 5 → V) (x : V) (i : Fin 5) : Prop :=
  Outside c x ∧ ∀ j, G.Adj x (c j) ↔ j = i ∨ j = i+1

structure PentagonFrame (G : SimpleGraph V) where
  c : Fin 5 → V
  inj : Function.Injective c
  adj : ∀ i j, G.Adj (c i) (c j) ↔ pent i j
  h4 : FourCycleFree G
  noP6 : ¬ ∃ f : Fin 6 → V, InducedPath G f
  dom : ∀ x, Outside c x → ∃ i, G.Adj x (c i)

namespace PentagonFrame
variable (F : PentagonFrame G)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
private lemma oma133_PentagonStructure133_finite_contact : ∀ b : Fin 5 → Bool,
    (∀ i, b i = true → b (i+2) = false) → (∃ i, b i = true) →
    (∃ i, ∀ j, b j = true ↔ j = i) ∨ (∃ i, ∀ j, b j = true ↔ j = i ∨ j = i+1) := by
  decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
lemma contact_sep2 {x : V} (hx : Outside F.c x) (i : Fin 5)
    (h : G.Adj x (F.c i)) : ¬G.Adj x (F.c (i+2)) := by
  intro e
  have eq := F.h4 (F.c i) (F.c (i+2)) x (F.c (i+1))
    (fun w => (show i ≠ i+2 by fin_cases i <;> decide) (F.inj w)) h.symm e.symm
    ((F.adj _ _).mpr (Or.inl rfl))
    ((F.adj _ _).mpr (Or.inr (by fin_cases i <;> decide)))
  exact hx _ eq

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
theorem classify_contact (x : V) (hx : Outside F.c x) :
    (∃ i, One G F.c x i) ∨ (∃ i, Two G F.c x i) := by
  classical
  let b : Fin 5 → Bool := fun i => decide (G.Adj x (F.c i))
  have btrue (i : Fin 5) : b i = true ↔ G.Adj x (F.c i) := by simp [b]
  have sep (i : Fin 5) (h : b i = true) : b (i+2) = false := by
    cases he : b (i+2)
    · rfl
    · exact (F.contact_sep2 hx i ((btrue _).mp h) ((btrue _).mp he)).elim
  obtain ⟨i,hi⟩ := F.dom x hx
  rcases oma133_PentagonStructure133_finite_contact b sep ⟨i,(btrue _).mpr hi⟩ with ⟨j,hj⟩ | ⟨j,hj⟩
  · exact Or.inl ⟨j,hx,fun w => (btrue _).symm.trans (hj w)⟩
  · exact Or.inr ⟨j,hx,fun w => (btrue _).symm.trans (hj w)⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
theorem memLocalSet {v : V} {A : Finset V} :
    A ∈ localIndependentSets G v ↔ (∀ x ∈ A, G.Adj v x) ∧
      (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) := by
  classical
  simp only [localIndependentSets, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_iff, Finset.mem_univ, true_and]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
theorem maxLocalSet (v : V) :
    ∃ A ∈ localIndependentSets G v, A.card = localIndependence G v := by
  classical
  obtain ⟨A,hA,hM⟩ := Finset.exists_max_image (localIndependentSets G v) Finset.card
    ⟨∅, memLocalSet.mpr (by simp)⟩
  exact ⟨A,hA,le_antisymm (Finset.le_sup (f := Finset.card) hA)
    (Finset.sup_le_iff.mpr hM)⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
private def oma133_PentagonStructure133_Stamp (y : V) (j : Fin 5) : Prop :=
  y = F.c j ∨ (Outside F.c y ∧ G.Adj y (F.c j))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
private theorem oma133_PentagonStructure133_stamp_exists (y : V) : ∃ j, F.oma133_PentagonStructure133_Stamp y j := by
  by_cases hi : Outside F.c y
  · obtain ⟨j,h⟩ := F.dom y hi
    exact ⟨j,Or.inr ⟨hi,h⟩⟩
  · apply Classical.byContradiction
    intro bad
    exact hi (fun j e => bad ⟨j,Or.inl e⟩)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
noncomputable def label (y : V) : Fin 5 := Classical.choose (F.oma133_PentagonStructure133_stamp_exists y)
end PentagonFrame
end Graffiti133Pentagon

end OMA133_PentagonStructure133

section OMA133_PentagonBudget133

namespace Graffiti133Pentagon
namespace PentagonFrame
open SimpleGraph Graffiti133 Graffiti133Revisit Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (F : PentagonFrame G)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
noncomputable def singleSite (i : Fin 5) : Finset V := by
  classical
  exact univ.filter (fun x => One G F.c x i)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
private lemma oma133_PentagonBudget133_site_mem {i : Fin 5} {x : V} :
    x ∈ F.singleSite i ↔ One G F.c x i := by
  classical
  simp [singleSite]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
private lemma pent_neighbors : ∀ i j : Fin 5, pent i j ↔ j = i+1 ∨ j = i+4 := by decide
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
private lemma pent_ne : ∀ i j : Fin 5, pent i j → i ≠ j := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
private def CSeat (y : V) (j : Fin 5) : Prop :=
  y = F.c j ∨ (Outside F.c y ∧ G.Adj y (F.c j))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
private theorem seat_for_non_single {i : Fin 5} {y : V} (ha : G.Adj (F.c i) y)
    (no : y ∉ F.singleSite i) : ∃ j, pent i j ∧ F.CSeat y j := by
  classical
  by_cases h : Outside F.c y
  · rcases F.classify_contact y h with ⟨j,hj⟩ | ⟨j,hj⟩
    · have e := (hj.2 i).mp ha.symm
      exact (no ((F.oma133_PentagonBudget133_site_mem).mpr (e.symm ▸ hj))).elim
    · rcases (hj.2 i).mp ha.symm with eq | eq
      · exact ⟨j+1,Or.inl (by rw [eq]),Or.inr ⟨h,(hj.2 _).mpr (Or.inr rfl)⟩⟩
      · exact ⟨j,Or.inr eq.symm,Or.inr ⟨h,(hj.2 _).mpr (Or.inl rfl)⟩⟩
  · obtain ⟨j,hj⟩ : ∃ j, y = F.c j := by
      apply Classical.byContradiction
      intro hh
      exact h fun j e => hh ⟨j,e⟩
    exact ⟨j,(F.adj _ _).mp (hj ▸ ha),Or.inl hj⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
private theorem cSeat_inj {i j : Fin 5} {y z : V}
    (hij : pent i j) (hy : G.Adj (F.c i) y) (hz : G.Adj (F.c i) z)
    (e : ¬G.Adj y z) (sy : F.CSeat y j) (sz : F.CSeat z j) :
    y = z := by
  rcases sy with sy | ⟨hoy,hyt⟩ <;> rcases sz with sz | ⟨hoz,hzt⟩
  · exact sy.trans sz.symm
  · exact (e (sy.symm ▸ hzt.symm)).elim
  · exact (e (sz.symm ▸ hyt)).elim
  · exact F.h4 (F.c i) (F.c j) y z (fun h => pent_ne i j hij (F.inj h))
      hy hyt.symm hz hzt.symm

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2000000 in
theorem local_cycle_bound (i : Fin 5) :
    localIndependence G (F.c i) ≤ 2 + (F.singleSite i).card := by
  classical
  apply Finset.sup_le_iff.mpr
  intro A hA
  obtain ⟨hN,hI⟩ := memLocalSet.mp hA
  let B := A \ F.singleSite i
  have haveLabel (y : V) (hy : y ∈ B) : ∃ j, pent i j ∧ F.CSeat y j :=
    F.seat_for_non_single (hN y (Finset.mem_sdiff.mp hy).1) (Finset.mem_sdiff.mp hy).2
  let rho (y : V) : Fin 5 := if hy : y ∈ B then Classical.choose (haveLabel y hy) else i
  have labels (y : V) (hy : y ∈ B) : pent i (rho y) ∧ F.CSeat y (rho y) := by
    rw [show rho y = Classical.choose (haveLabel y hy) from dif_pos hy]
    exact Classical.choose_spec (haveLabel y hy)
  have hinj : Set.InjOn rho (↑B : Set V) := by
    intro y hy z hz he
    exact F.cSeat_inj (labels y hy).1
      (hN _ (Finset.mem_sdiff.mp hy).1) (hN _ (Finset.mem_sdiff.mp hz).1)
      (hI _ (Finset.mem_sdiff.mp hy).1 _ (Finset.mem_sdiff.mp hz).1)
      (labels y hy).2 (he.symm ▸ (labels z hz).2)
  have hcard : B.card ≤ 2 := by
    let T : Finset (Fin 5) := {i+1,i+4}
    have c : B.card ≤ T.card := Finset.card_le_card_of_injOn rho
      (fun y hy => by simpa [T] using (pent_neighbors _ _).mp (labels y hy).1) hinj
    exact c.trans ((Finset.card_insert_le _ _).trans (by simp))
  have hB : B.card + (A ∩ F.singleSite i).card = A.card := Finset.card_sdiff_add_card_inter A (F.singleSite i)
  have hI := Finset.card_le_card (show A ∩ F.singleSite i ⊆ F.singleSite i from Finset.inter_subset_right)
  omega

end PentagonFrame
end Graffiti133Pentagon

end OMA133_PentagonBudget133

section OMA133_ThirdBand133

namespace Graffiti133Revisit
open SimpleGraph Graffiti133 Graffiti133RevisitSix Graffiti133Pentagon Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

end Graffiti133Revisit

end OMA133_ThirdBand133

section OMA133_MoreBands133

namespace Graffiti133Revisit
open SimpleGraph Graffiti133 Graffiti133RevisitSix Graffiti133Pentagon Finset
open scoped BigOperators
variable {V : Type*} [Fintype V]

end Graffiti133Revisit

end OMA133_MoreBands133

section OMA133_PentagonEar133

namespace Graffiti133Pentagon
namespace PentagonFrame
open SimpleGraph Graffiti133 Graffiti133Revisit Finset

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
private def oma133_PentagonEar133_TypeContact (t : Fin 10) (i : Fin 5) : Prop :=
  if h : t.val < 5 then i = (⟨t.val,h⟩ : Fin 5)
  else i = (⟨t.val-5,by have := t.isLt; omega⟩ : Fin 5) ∨
    i = (⟨t.val-5,by have := t.isLt; omega⟩ : Fin 5) + 1
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
private noncomputable instance (t : Fin 10) : DecidablePred (oma133_PentagonEar133_TypeContact t) := by
  intro i
  unfold oma133_PentagonEar133_TypeContact
  split <;> infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
private def oma133_PentagonEar133_RootContact (t : Fin 10) (d : Bool) (q : Fin 8) (i : Fin 5) : Prop :=
  if q = 5 then i = 0 else if q = 6 then i = 2 ∨ (d = true ∧ i = 3)
  else oma133_PentagonEar133_TypeContact t i
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
private noncomputable instance (t : Fin 10) (d : Bool) (q : Fin 8) :
    DecidablePred (oma133_PentagonEar133_RootContact t d q) := by
  intro i
  unfold oma133_PentagonEar133_RootContact
  split
  · infer_instance
  · split <;> infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
private def earRel (t : Fin 10) (d a b : Bool) (x y : Fin 8) : Prop :=
  if hx : x.val < 5 then
    if hy : y.val < 5 then pent ⟨x.val,hx⟩ ⟨y.val,hy⟩
    else oma133_PentagonEar133_RootContact t d y ⟨x.val,hx⟩
  else if hy : y.val < 5 then oma133_PentagonEar133_RootContact t d x ⟨y.val,hy⟩
  else ((x = 5 ∧ y = 6) ∨ (x = 6 ∧ y = 5)) ∨
    (a = true ∧ ((x = 5 ∧ y = 7) ∨ (x = 7 ∧ y = 5))) ∨
    (b = true ∧ ((x = 6 ∧ y = 7) ∨ (x = 7 ∧ y = 6)))
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
private noncomputable instance (t : Fin 10) (d a b : Bool) : DecidableRel (earRel t d a b) := by
  intro i j
  unfold earRel
  split <;> split <;> infer_instance

private inductive EarCert
| near
| via (i : Fin 8)
| four (i j a b : Fin 8)
| path (p : Fin 6 → Fin 8)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
private def oma133_PentagonEar133_certTrue (R : Fin 8 → Fin 8 → Prop) : EarCert → Prop
| .near => R 0 7
| .via i => R 0 i ∧ R i 7
| .four i j a b => i ≠ j ∧ a ≠ b ∧ R i a ∧ R j a ∧ R i b ∧ R j b
| .path p => (∀ i j, p i = p j → i = j) ∧ ∀ i j, i < j → (R (p i) (p j) ↔ i.val+1=j.val)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
private noncomputable instance (R : Fin 8 → Fin 8 → Prop) [DecidableRel R] :
    DecidablePred (oma133_PentagonEar133_certTrue R) := by
  intro e
  cases e <;> unfold oma133_PentagonEar133_certTrue <;> infer_instance

variable {V : Type*} [Fintype V] {G : SimpleGraph V} (F : PentagonFrame G)

end PentagonFrame
end Graffiti133Pentagon

end OMA133_PentagonEar133

section OMA133_PentagonSparse133

namespace Graffiti133Pentagon
namespace PentagonFrame
open SimpleGraph Graffiti133 Graffiti133Revisit Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V} (F : PentagonFrame G)

end PentagonFrame
end Graffiti133Pentagon

end OMA133_PentagonSparse133

section OMA133_StrictDensity133

namespace Graffiti133Revisit
open SimpleGraph Graffiti133 Graffiti133RevisitSix Finset
open scoped BigOperators

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

end Graffiti133Revisit

end OMA133_StrictDensity133

section OMA133_UnroundedBand133

namespace Graffiti133Pentagon
namespace PentagonFrame
open SimpleGraph Graffiti133 Graffiti133Revisit Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V} (F : PentagonFrame G)

end PentagonFrame
end Graffiti133Pentagon

namespace Graffiti133Revisit
open SimpleGraph Graffiti133 Graffiti133Pentagon
variable {V : Type*} [Fintype V]

end Graffiti133Revisit

end OMA133_UnroundedBand133

section OMA133_Remaining133

namespace Graffiti133Revisit
open SimpleGraph Graffiti133

variable {V : Type*} [Fintype V]

end Graffiti133Revisit

end OMA133_Remaining133

section OMA133_SeventhNoFive133

namespace Graffiti133Revisit
open SimpleGraph Graffiti133
variable {V : Type*} [Fintype V]

end Graffiti133Revisit

end OMA133_SeventhNoFive133

section OMA133_NoFiveHoles133

namespace Graffiti133NoFive
open SimpleGraph Graffiti133 Graffiti133Revisit Finset

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def Cyclic {n : ℕ} (i j : Fin n) : Prop :=
  i.val+1=j.val ∨ j.val+1=i.val ∨
    (i.val=0 ∧ j.val+1=n) ∨ (j.val=0 ∧ i.val+1=n)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
instance {n : ℕ} : DecidableRel (@Cyclic n) := by
  intro i j
  unfold Cyclic
  infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem cyclic_symm {n : ℕ} (i j : Fin n) : Cyclic i j ↔ Cyclic j i := by
  unfold Cyclic
  tauto

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def Outside {n : ℕ} (c : Fin n → V) (x : V) : Prop := ∀ i, x ≠ c i

structure Hole (G : SimpleGraph V) (n : ℕ) where
  c : Fin n → V
  inj : Function.Injective c
  adj : ∀ i j, G.Adj (c i) (c j) ↔ Cyclic i j

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def SpokeRel {n : ℕ} (b : Fin n → Bool) (i j : Fin (n+1)) : Prop :=
  if hi : i.val < n then
    if hj : j.val < n then Cyclic ⟨i.val,hi⟩ ⟨j.val,hj⟩ else b ⟨i.val,hi⟩=true
  else if hj : j.val < n then b ⟨j.val,hj⟩=true else False

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
instance {n : ℕ} (b : Fin n → Bool) : DecidableRel (SpokeRel b) := by
  intro i j
  unfold SpokeRel
  split <;> split <;> infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma chain6 : ∀ i : Fin 6, Cyclic i (i+1) ∧
    Cyclic (i+1) (i+2) ∧ Cyclic (i+2) (i+3) := by decide
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma chain7 : ∀ i : Fin 7, Cyclic i (i+1) ∧
    Cyclic (i+1) (i+2) ∧ Cyclic (i+2) (i+3) := by decide
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma inds6 : ∀ i : Fin 6, i≠i+2 ∧ [i,i+1,i+2,i+3].Nodup := by decide
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma inds7 : ∀ i : Fin 7, i≠i+2 ∧ [i,i+1,i+2,i+3].Nodup := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem no_spoke_offset {n : ℕ} [NeZero n]
    (hn : n = 6 ∨ n = 7) (H : Hole G n) (h4 : FourCycleFree G) (h5 : NoSimpleFive133 G)
    (x : V) (hx : Outside H.c x) (i : Fin n) (hi : G.Adj x (H.c i)) :
    ¬G.Adj x (H.c (i+2)) ∧ ¬G.Adj x (H.c (i+3)) := by
  have chain (i : Fin n) : Cyclic i (i+1) ∧ Cyclic (i+1) (i+2) ∧ Cyclic (i+2) (i+3) := by
    rcases hn with rfl | rfl
    · exact chain6 i
    · exact chain7 i
  have steps : i ≠ i+2 ∧ [i,i+1,i+2,i+3].Nodup := by
    rcases hn with rfl | rfl
    · exact inds6 i
    · exact inds7 i
  obtain ⟨e1,e2,e3⟩ := chain i
  constructor
  · intro e
    exact hx _ (h4 (H.c i) (H.c (i+2)) x (H.c (i+1))
      (fun eq => steps.1 (H.inj eq)) hi.symm e.symm
      ((H.adj _ _).mpr e1) ((H.adj _ _).mpr e2).symm)
  · intro e
    have nod : [x,H.c i,H.c (i+1),H.c (i+2),H.c (i+3)].Nodup := by
      apply List.nodup_cons.mpr
      exact ⟨by simp [hx i,hx (i+1),hx (i+2),hx (i+3)],by simpa using steps.2.map H.inj⟩
    exact h5 _ _ _ _ _ nod hi ((H.adj _ _).mpr e1) ((H.adj _ _).mpr e2)
      ((H.adj _ _).mpr e3) e.symm

end Graffiti133NoFive

end OMA133_NoFiveHoles133

section OMA133_NoFiveHexDensity133

namespace Graffiti133NoFive
open SimpleGraph Graffiti133 Graffiti133Revisit Graffiti133RevisitSix Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private def Front {n : ℕ} (H : Hole G n) (x : V) : Prop :=
  Outside H.c x → ∃ i, G.Adj x (H.c i)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private lemma oma133_NoFiveHexDensity133_cyc6_sites : ∀ i j : Fin 6, Cyclic i j ↔ j=i+1 ∨ j=i+5 := by decide
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private lemma oma133_NoFiveHexDensity133_cyc6_ne : ∀ i j : Fin 6, Cyclic i j → i≠j := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private def oma133_NoFiveHexDensity133_One (H : Hole G 6) (x : V) (i : Fin 6) : Prop :=
  Outside H.c x ∧ ∀ j, G.Adj x (H.c j) ↔ j = i
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private def oma133_NoFiveHexDensity133_Two (H : Hole G 6) (x : V) (i : Fin 6) : Prop :=
  Outside H.c x ∧ ∀ j, G.Adj x (H.c j) ↔ j = i ∨ j=i+1

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private lemma classifyMask : ∀ b : Fin 6 → Bool,
    (∀ i, b i = true → b (i+2)=false ∧ b (i+3)=false) → (∃ i,b i=true) →
    (∃ i, ∀ j, b j=true ↔ j=i) ∨ (∃ i, ∀ j, b j=true ↔ j=i ∨ j=i+1) := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private theorem classify_hex (H : Hole G 6) (h4 : FourCycleFree G) (h5 : NoSimpleFive133 G)
    (dom : ∀ x, Front H x) (x : V) (hx : Outside H.c x) :
    (∃ i, oma133_NoFiveHexDensity133_One H x i) ∨ (∃ i, oma133_NoFiveHexDensity133_Two H x i) := by
  classical
  let b : Fin 6 → Bool := fun i => decide (G.Adj x (H.c i))
  have bt (i : Fin 6) : b i=true ↔ G.Adj x (H.c i) := by simp [b]
  have sep (i : Fin 6) (h : b i=true) : b (i+2)=false ∧ b (i+3)=false := by
    have hN := no_spoke_offset (Or.inl rfl) H h4 h5 x hx i ((bt i).mp h)
    constructor
    · cases eq : b (i+2)
      · rfl
      · exact (hN.1 ((bt _).mp eq)).elim
    · cases eq : b (i+3)
      · rfl
      · exact (hN.2 ((bt _).mp eq)).elim
  obtain ⟨i,hi⟩ := dom x hx
  rcases classifyMask b sep ⟨i,(bt i).mpr hi⟩ with ⟨j,hj⟩ | ⟨j,hj⟩
  · exact Or.inl ⟨j,hx,fun k => (bt k).symm.trans (hj k)⟩
  · exact Or.inr ⟨j,hx,fun k => (bt k).symm.trans (hj k)⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private def cycNear2 (i j : Fin 6) : Prop := j = i+2 ∨ i = j+2
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private instance : DecidableRel cycNear2 := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private lemma mid6 : ∀ i j : Fin 6, cycNear2 i j →
    ∃ k, k≠i ∧ k≠j ∧ i≠j ∧ Cyclic i k ∧ Cyclic k j := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private theorem forbidAdjacentSite (H : Hole G 6) (h4 : FourCycleFree G) {x y : V}
    (hx : Outside H.c x) (hy : Outside H.c y) (e : G.Adj x y)
    {i j : Fin 6} (xi : G.Adj x (H.c i)) (yj : G.Adj y (H.c j)) :
    ¬Cyclic i j := by
  intro h
  exact hy i (h4 x (H.c j) y (H.c i) (hx j) e yj.symm xi ((H.adj _ _).mpr h).symm)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private theorem forbidNear2Site (H : Hole G 6) (h5 : NoSimpleFive133 G) {x y : V}
    (hx : Outside H.c x) (hy : Outside H.c y) (e : G.Adj x y)
    {i j : Fin 6} (xi : G.Adj x (H.c i)) (yj : G.Adj y (H.c j)) :
    ¬cycNear2 i j := by
  intro h
  obtain ⟨k,ki,kj,ij,e1,e2⟩ := mid6 i j h
  have hN : [x,y,H.c j,H.c k,H.c i].Nodup := by
    simp [e.ne,hx j,hx k,hx i,hy j,hy k,hy i,H.inj.ne kj.symm,H.inj.ne ij.symm,H.inj.ne ki]
  exact h5 _ _ _ _ _ hN e yj ((H.adj _ _).mpr e2).symm ((H.adj _ _).mpr e1).symm xi.symm

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private lemma remainingContact : ∀ i j : Fin 6, ¬Cyclic i j → ¬cycNear2 i j →
    j=i ∨ j=i+3 := by decide
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private lemma impossibleDouble : ∀ i j : Fin 6,
    (j=i ∨ j=i+3) → (j=i+1 ∨ j=(i+1)+3) → False := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private theorem seat_available (H : Hole G 6) (h4 : FourCycleFree G)
    (h5 : NoSimpleFive133 G) {x y : V} (hx : Outside H.c x) (hy : Outside H.c y)
    (e : G.Adj x y) {i j : Fin 6} (xi : G.Adj x (H.c i)) (yj : G.Adj y (H.c j)) :
    j=i ∨ j=i+3 :=
  remainingContact i j (forbidAdjacentSite H h4 hx hy e xi yj)
    (forbidNear2Site H h5 hx hy e xi yj)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private def oma133_NoFiveHexDensity133_Stamp (H : Hole G 6) (y : V) (j : Fin 6) : Prop :=
  y = H.c j ∨ (Outside H.c y ∧ G.Adj y (H.c j))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private theorem oma133_NoFiveHexDensity133_stamp_exists (H : Hole G 6) (dom : ∀ x, Front H x) (y : V) :
    ∃ j, oma133_NoFiveHexDensity133_Stamp H y j := by
  by_cases h : Outside H.c y
  · obtain ⟨j,hj⟩ := dom y h
    exact ⟨j,Or.inr ⟨h,hj⟩⟩
  · apply Classical.byContradiction
    intro no
    exact h (fun j eq => no ⟨j,Or.inl eq⟩)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private theorem stamp_single (H : Hole G 6) (h4 : FourCycleFree G)
    {x y z : V} {j : Fin 6} (hne : x ≠ H.c j)
    (ey : G.Adj x y) (ez : G.Adj x z) (no : ¬G.Adj y z)
    (sy : oma133_NoFiveHexDensity133_Stamp H y j) (sz : oma133_NoFiveHexDensity133_Stamp H z j) : y = z := by
  rcases sy with sy | ⟨hy,e1⟩ <;> rcases sz with sz | ⟨hz,e2⟩
  · exact sy.trans sz.symm
  · exact (no (sy.symm ▸ e2.symm)).elim
  · exact (no (sz.symm ▸ e1)).elim
  · exact h4 x (H.c j) y z hne ey e1.symm ez e2.symm

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private theorem local_single_bound (H : Hole G 6) (h4 : FourCycleFree G)
    (h5 : NoSimpleFive133 G) (dom : ∀ x, Front H x) {x : V} {i : Fin 6}
    (hx : oma133_NoFiveHexDensity133_One H x i) : localIndependence G x ≤ 2 := by
  classical
  apply Finset.sup_le_iff.mpr
  intro A hA
  obtain ⟨hN,hI⟩ := Graffiti133Pentagon.PentagonFrame.memLocalSet.mp hA
  let f (w : V) := Classical.choose (oma133_NoFiveHexDensity133_stamp_exists H dom w)
  have spec (w : V) : oma133_NoFiveHexDensity133_Stamp H w (f w) := Classical.choose_spec (oma133_NoFiveHexDensity133_stamp_exists H dom w)
  let seats : Finset (Fin 6) := {i,i+3}
  have hf (w : V) (hw : w ∈ A) : f w ∈ seats := by
    rcases spec w with eq | ⟨hw',hW⟩
    · have : f w = i := (hx.2 _).mp (eq ▸ hN w hw)
      simp [seats,this]
    · have := seat_available H h4 h5 hx.1 hw' (hN w hw) ((hx.2 i).mpr rfl) hW
      simpa [seats] using this
  have inj : Set.InjOn f (↑A : Set V) := by
    intro a ha b hb he
    exact stamp_single H h4 (hx.1 (f a)) (hN _ ha) (hN _ hb) (hI _ ha _ hb)
      (spec a) (he.symm ▸ spec b)
  exact (Finset.card_le_card_of_injOn f hf inj).trans ((Finset.card_insert_le _ _).trans (by simp))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private theorem oma133_NoFiveHexDensity133_local_double_bound (H : Hole G 6) (h4 : FourCycleFree G)
    (h5 : NoSimpleFive133 G) (dom : ∀ x, Front H x) {x : V} {i : Fin 6}
    (hx : oma133_NoFiveHexDensity133_Two H x i) : localIndependence G x ≤ 1 := by
  classical
  have hh (y : V) (e : G.Adj x y) : y = H.c i ∨ y = H.c (i+1) := by
    by_cases out : Outside H.c y
    · obtain ⟨j,hj⟩ := dom y out
      have e1 := seat_available H h4 h5 hx.1 out e ((hx.2 _).mpr (Or.inl rfl)) hj
      have e2 := seat_available H h4 h5 hx.1 out e ((hx.2 _).mpr (Or.inr rfl)) hj
      exact (impossibleDouble i j e1 e2).elim
    · obtain ⟨j,hj⟩ : ∃ j, y = H.c j := by
        apply Classical.byContradiction
        intro no
        exact out fun j eq => no ⟨j,eq⟩
      rcases (hx.2 _).mp (hj ▸ e) with a | b
      · exact Or.inl (hj.trans (congrArg H.c a))
      · exact Or.inr (hj.trans (congrArg H.c b))
  have adj : G.Adj (H.c i) (H.c (i+1)) :=
    (H.adj _ _).mpr ((oma133_NoFiveHexDensity133_cyc6_sites _ _).mpr (Or.inl rfl))
  apply Finset.sup_le_iff.mpr
  intro A hA
  apply Finset.card_le_one.mpr
  obtain ⟨hN,hI⟩ := Graffiti133Pentagon.PentagonFrame.memLocalSet.mp hA
  intro y hy z hz
  rcases hh y (hN _ hy) with e | e <;> rcases hh z (hN _ hz) with f | f
  · exact e.trans f.symm
  · exact (hI _ hy _ hz (e.symm ▸ f.symm ▸ adj)).elim
  · exact (hI _ hy _ hz (e.symm ▸ f.symm ▸ adj.symm)).elim
  · exact e.trans f.symm

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private noncomputable def oma133_NoFiveHexDensity133_singleSite (H : Hole G 6) (i : Fin 6) : Finset V := by
  classical exact Finset.univ.filter (fun x => oma133_NoFiveHexDensity133_One H x i)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private lemma oma133_NoFiveHexDensity133_site_mem (H : Hole G 6) {i : Fin 6} {x : V} :
    x ∈ oma133_NoFiveHexDensity133_singleSite H i ↔ oma133_NoFiveHexDensity133_One H x i := by
  classical simp [oma133_NoFiveHexDensity133_singleSite]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private theorem oma133_NoFiveHexDensity133_local_cycle_bound (H : Hole G 6) (h4 : FourCycleFree G)
    (h5 : NoSimpleFive133 G) (dom : ∀ x, Front H x) (i : Fin 6) :
    localIndependence G (H.c i) ≤ 2 + (oma133_NoFiveHexDensity133_singleSite H i).card := by
  classical
  apply Finset.sup_le_iff.mpr
  intro A hA
  obtain ⟨hN,hI⟩ := Graffiti133Pentagon.PentagonFrame.memLocalSet.mp hA
  let B := A \ oma133_NoFiveHexDensity133_singleSite H i
  let seats : Finset (Fin 6) := {i+1,i+5}
  have label (w : V) (hw : w ∈ B) : ∃ j, Cyclic i j ∧ oma133_NoFiveHexDensity133_Stamp H w j := by
    have e := hN w (Finset.mem_sdiff.mp hw).1
    by_cases out : Outside H.c w
    · rcases classify_hex H h4 h5 dom w out with ⟨j,hj⟩ | ⟨j,hj⟩
      · have he := (hj.2 i).mp e.symm
        exact ((Finset.mem_sdiff.mp hw).2 ((oma133_NoFiveHexDensity133_site_mem H).mpr (he.symm ▸ hj))).elim
      · rcases (hj.2 i).mp e.symm with he | he
        · have m : Cyclic i (j+1) := (oma133_NoFiveHexDensity133_cyc6_sites _ _).mpr (Or.inl (by rw [he]))
          exact ⟨j+1,m,Or.inr ⟨out,(hj.2 _).mpr (Or.inr rfl)⟩⟩
        · have m : Cyclic i j := (cyclic_symm _ _).mpr ((oma133_NoFiveHexDensity133_cyc6_sites _ _).mpr (Or.inl he))
          exact ⟨j,m,Or.inr ⟨out,(hj.2 _).mpr (Or.inl rfl)⟩⟩
    · obtain ⟨j,hj⟩ : ∃ j, w = H.c j := by
        apply Classical.byContradiction
        intro no
        exact out (fun j eq => no ⟨j,eq⟩)
      exact ⟨j,(H.adj _ _).mp (hj ▸ e),Or.inl hj⟩
  let f (w : V) := if hw : w ∈ B then Classical.choose (label w hw) else i
  have fs (w : V) (hw : w ∈ B) : Cyclic i (f w) ∧ oma133_NoFiveHexDensity133_Stamp H w (f w) := by
    simpa only [f,dif_pos hw] using Classical.choose_spec (label w hw)
  have hf (w : V) (hw : w ∈ B) : f w ∈ seats := by
    simpa [seats] using (oma133_NoFiveHexDensity133_cyc6_sites _ _).mp (fs w hw).1
  have inj : Set.InjOn f (↑B : Set V) := by
    intro y hy z hz e
    have hyA := (Finset.mem_sdiff.mp hy).1
    have hzA := (Finset.mem_sdiff.mp hz).1
    have ne : H.c i ≠ H.c (f y) := H.inj.ne (oma133_NoFiveHexDensity133_cyc6_ne _ _ (fs y hy).1)
    exact stamp_single H h4 ne (hN _ hyA) (hN _ hzA) (hI _ hyA _ hzA)
      (fs y hy).2 (e.symm ▸ (fs z hz).2)
  have cb : B.card ≤ 2 := (Finset.card_le_card_of_injOn f hf inj).trans
    ((Finset.card_insert_le _ _).trans (by simp))
  have hInt := Finset.card_le_card (show A ∩ oma133_NoFiveHexDensity133_singleSite H i ⊆ oma133_NoFiveHexDensity133_singleSite H i from Finset.inter_subset_right)
  have hC : B.card + (A ∩ oma133_NoFiveHexDensity133_singleSite H i).card = A.card := Finset.card_sdiff_add_card_inter A _
  omega

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private noncomputable def oma133_NoFiveHexDensity133_singles (H : Hole G 6) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ∃ i, oma133_NoFiveHexDensity133_One H x i)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private lemma oma133_NoFiveHexDensity133_singles_iff (H : Hole G 6) (x : V) :
    x ∈ oma133_NoFiveHexDensity133_singles H ↔ ∃ i, oma133_NoFiveHexDensity133_One H x i := by classical simp [oma133_NoFiveHexDensity133_singles]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private noncomputable def oma133_NoFiveHexDensity133_core (H : Hole G 6) : Finset V := by
  classical
  exact (Finset.univ : Finset (Fin 6)).image H.c

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private noncomputable def oma133_NoFiveHexDensity133_fSite (H : Hole G 6) (x : V) : Fin 6 := by
  classical exact if h : ∃ i, oma133_NoFiveHexDensity133_One H x i then Classical.choose h else 0

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private theorem oma133_NoFiveHexDensity133_sum_sites (H : Hole G 6) : (∑ i, (oma133_NoFiveHexDensity133_singleSite H i).card) = (oma133_NoFiveHexDensity133_singles H).card := by
  classical
  have fiber (i : Fin 6) : oma133_NoFiveHexDensity133_singleSite H i = (oma133_NoFiveHexDensity133_singles H).filter (fun x => oma133_NoFiveHexDensity133_fSite H x = i) := by
    ext x
    rw [oma133_NoFiveHexDensity133_site_mem,Finset.mem_filter]
    have fvalid (h : x ∈ oma133_NoFiveHexDensity133_singles H) : oma133_NoFiveHexDensity133_One H x (oma133_NoFiveHexDensity133_fSite H x) := by
      have q := (oma133_NoFiveHexDensity133_singles_iff H x).mp h
      unfold oma133_NoFiveHexDensity133_fSite
      rw [dif_pos q]
      exact Classical.choose_spec q
    refine ⟨?_,fun ⟨h,he⟩ => he ▸ fvalid h⟩
    intro h
    have hS := (oma133_NoFiveHexDensity133_singles_iff H x).mpr ⟨i,h⟩
    exact ⟨hS,(h.2 _).mp (((fvalid hS).2 _).mpr rfl)⟩
  simpa only [fiber] using
    (Finset.card_eq_sum_card_fiberwise (s:=oma133_NoFiveHexDensity133_singles H) (t:=Finset.univ)
      (f:=oma133_NoFiveHexDensity133_fSite H) (fun _ _ => Finset.mem_univ _)).symm

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private noncomputable def oma133_NoFiveHexDensity133_charge (H : Hole G 6) (x : V) : ℕ := by
  classical exact ∑ i : Fin 6, if x = H.c i then (oma133_NoFiveHexDensity133_singleSite H i).card else 0

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private noncomputable def fee (H : Hole G 6) (x : V) : ℕ := by
  classical exact if x ∈ oma133_NoFiveHexDensity133_core H ∪ oma133_NoFiveHexDensity133_singles H then 1 else 0

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
theorem hex_budget (H : Hole G 6) (h4 : FourCycleFree G) (h5 : NoSimpleFive133 G)
    (dom : ∀ x, Front H x) :
    (∑ x, localIndependence G x) + 6 ≤ 3 * Fintype.card V := by
  classical
  have pointwise (x : V) : localIndependence G x + fee H x ≤ 3 + oma133_NoFiveHexDensity133_charge H x := by
    by_cases out : Outside H.c x
    · have b : fee H x ≤ 1 := by
        unfold fee
        split <;> omega
      rcases classify_hex H h4 h5 dom x out with ⟨i,h⟩ | ⟨i,h⟩
      · have l := local_single_bound H h4 h5 dom h
        omega
      · have l := oma133_NoFiveHexDensity133_local_double_bound H h4 h5 dom h
        omega
    · obtain ⟨i,e⟩ : ∃ i, x = H.c i := by
        apply Classical.byContradiction
        intro no
        exact out fun j e => no ⟨j,e⟩
      have hL := oma133_NoFiveHexDensity133_local_cycle_bound H h4 h5 dom i
      rw [← e] at hL
      have hl : (oma133_NoFiveHexDensity133_singleSite H i).card ≤ oma133_NoFiveHexDensity133_charge H x := by
        have hh := Finset.single_le_sum (f := fun j : Fin 6 =>
          if x = H.c j then (oma133_NoFiveHexDensity133_singleSite H j).card else 0) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
        simpa [oma133_NoFiveHexDensity133_charge,e] using hh
      have b : fee H x ≤ 1 := by
        unfold fee
        split <;> omega
      omega
  have disj : Disjoint (oma133_NoFiveHexDensity133_core H) (oma133_NoFiveHexDensity133_singles H) := by
    apply Finset.disjoint_left.mpr
    intro x hx hs
    obtain ⟨a,_,e⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi⟩ := (oma133_NoFiveHexDensity133_singles_iff H x).mp hs
    exact hi.1 a e.symm
  have hc : (oma133_NoFiveHexDensity133_core H).card = 6 := by
    unfold oma133_NoFiveHexDensity133_core
    rw [Finset.card_image_of_injective _ H.inj]
    simp
  have hfee : (∑ x, fee H x) = 6+(oma133_NoFiveHexDensity133_singles H).card := by
    have hF : (Finset.univ : Finset V).filter (fun x => x ∈ oma133_NoFiveHexDensity133_core H ∪ oma133_NoFiveHexDensity133_singles H) = oma133_NoFiveHexDensity133_core H ∪ oma133_NoFiveHexDensity133_singles H := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    simp only [fee,Finset.sum_ite,Finset.sum_const,Finset.sum_const_zero,nsmul_eq_mul,
      Nat.cast_id,mul_one,mul_zero,add_zero,hF,Finset.card_union_of_disjoint disj,hc]
  have hcharge : (∑ x, oma133_NoFiveHexDensity133_charge H x) = (oma133_NoFiveHexDensity133_singles H).card := by
    unfold oma133_NoFiveHexDensity133_charge
    rw [Finset.sum_comm]
    simp [oma133_NoFiveHexDensity133_sum_sites H]
  have h := Finset.sum_le_sum (s:=(Finset.univ : Finset V)) (fun x _ => pointwise x)
  have hu : (∑ x, localIndependence G x) + (6+(oma133_NoFiveHexDensity133_singles H).card) ≤
      3*Fintype.card V + (oma133_NoFiveHexDensity133_singles H).card := by
    simpa [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hfee,hcharge,
      Nat.mul_comm] using h
  omega

end Graffiti133NoFive

end OMA133_NoFiveHexDensity133

section OMA133_NoFivePeel133

namespace Graffiti133NoFive
open SimpleGraph Graffiti133 Graffiti133Revisit Graffiti133RevisitSix Finset
open scoped BigOperators
universe u

variable {V : Type u} [Fintype V]

end Graffiti133NoFive

end OMA133_NoFivePeel133

section OMA133_NoFiveSeventh133

namespace Graffiti133NoFive
open SimpleGraph Graffiti133 Graffiti133Revisit Graffiti133RevisitSix Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

end Graffiti133NoFive

end OMA133_NoFiveSeventh133

section OMA133_FarPentagon133

namespace Graffiti133FarPentagon
open SimpleGraph Graffiti133 Graffiti133RevisitSix Graffiti133Pentagon Graffiti133NoFive Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

structure Frame (G : SimpleGraph V) where
  c : Fin 5 → V
  inj : Function.Injective c
  adj : ∀ i j, G.Adj (c i) (c j) ↔ pent i j
  h4 : FourCycleFree G

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def MakeOne (F : Frame G) (x : V) (i : Fin 5) : Prop :=
  (∀ j, x ≠ F.c j) ∧ ∀ j, G.Adj x (F.c j) ↔ j = i

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def MakeTwo (F : Frame G) (x : V) (i : Fin 5) : Prop :=
  (∀ j, x ≠ F.c j) ∧ ∀ j, G.Adj x (F.c j) ↔ j = i ∨ j = i+1

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def Near (F : Frame G) (x : V) : Prop := (∀ i, x ≠ F.c i) ∧ ∃ i, G.Adj x (F.c i)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def Far (F : Frame G) (x : V) : Prop := (∀ i, x ≠ F.c i) ∧ ∀ i, ¬G.Adj x (F.c i)

namespace Frame
variable (F : Frame G)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma oma133_FarPentagon133_finite_contact : ∀ b : Fin 5 → Bool,
    (∀ i, b i = true → b (i+2) = false) → (∃ i, b i = true) →
    (∃ i, ∀ j, b j = true ↔ j = i) ∨ (∃ i, ∀ j, b j = true ↔ j = i ∨ j = i+1) := by
  decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma forbid2 {x : V} (hx : ∀ i, x ≠ F.c i) (i : Fin 5)
    (h : G.Adj x (F.c i)) : ¬G.Adj x (F.c (i+2)) := by
  intro e
  have eq := F.h4 (F.c i) (F.c (i+2)) x (F.c (i+1))
    (fun w => (show i ≠ i+2 by fin_cases i <;> decide) (F.inj w)) h.symm e.symm
    ((F.adj _ _).mpr (Or.inl rfl))
    ((F.adj _ _).mpr (Or.inr (by fin_cases i <;> decide)))
  exact hx _ eq

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem classify {x : V} (hx : Near F x) :
    (∃ i, MakeOne F x i) ∨ (∃ i, MakeTwo F x i) := by
  classical
  let b : Fin 5 → Bool := fun i => decide (G.Adj x (F.c i))
  have btrue (i : Fin 5) : b i = true ↔ G.Adj x (F.c i) := by simp [b]
  have sep (i : Fin 5) (h : b i = true) : b (i+2) = false := by
    cases he : b (i+2)
    · rfl
    · exact (F.forbid2 hx.1 i ((btrue _).mp h) ((btrue _).mp he)).elim
  obtain ⟨i,hi⟩ := hx.2
  rcases oma133_FarPentagon133_finite_contact b sep ⟨i,(btrue _).mpr hi⟩ with ⟨j,hj⟩ | ⟨j,hj⟩
  · exact Or.inl ⟨j,hx.1,fun w => (btrue _).symm.trans (hj w)⟩
  · exact Or.inr ⟨j,hx.1,fun w => (btrue _).symm.trans (hj w)⟩

end Frame
end Graffiti133FarPentagon

end OMA133_FarPentagon133

section OMA133_FarPair133

namespace Graffiti133FarPentagon
namespace Frame
open SimpleGraph Graffiti133 Graffiti133Pentagon Graffiti133NoFive

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private def oma133_FarPair133_TypeContact (t : Fin 10) (i : Fin 5) : Prop :=
  if h : t.val < 5 then i = (⟨t.val,h⟩ : Fin 5)
  else i = (⟨t.val-5,by have := t.isLt; omega⟩ : Fin 5) ∨
    i = (⟨t.val-5,by have := t.isLt; omega⟩ : Fin 5) + 1
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private noncomputable instance (t : Fin 10) : DecidablePred (oma133_FarPair133_TypeContact t) := by
  intro i
  unfold oma133_FarPair133_TypeContact
  split <;> infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private def oma133_FarPair133_RootContact (t u : Fin 10) (q : Fin 8) (i : Fin 5) : Prop :=
  if q = 5 then oma133_FarPair133_TypeContact t i else if q = 6 then oma133_FarPair133_TypeContact u i else False
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private noncomputable instance (t u : Fin 10) (q : Fin 8) :
    DecidablePred (oma133_FarPair133_RootContact t u q) := by
  intro i
  unfold oma133_FarPair133_RootContact
  split
  · infer_instance
  · split <;> infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private def farRel (t u : Fin 10) (x y : Fin 8) : Prop :=
  if hx : x.val < 5 then
    if hy : y.val < 5 then pent ⟨x.val,hx⟩ ⟨y.val,hy⟩
    else oma133_FarPair133_RootContact t u y ⟨x.val,hx⟩
  else if hy : y.val < 5 then oma133_FarPair133_RootContact t u x ⟨y.val,hy⟩
  else (x = 7 ∧ (y = 5 ∨ y = 6)) ∨ (y = 7 ∧ (x = 5 ∨ x = 6))
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private noncomputable instance (t u : Fin 10) : DecidableRel (farRel t u) := by
  intro i j
  unfold farRel
  split <;> split <;> infer_instance

private inductive Cert
| four (i j a b : Fin 8)
| path (p : Fin 7 → Fin 8)
| hole6 (c : Fin 6 → Fin 8)
| hole7 (c : Fin 7 → Fin 8)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private def oma133_FarPair133_certTrue (R : Fin 8 → Fin 8 → Prop) : Cert → Prop
| .four i j a b => i ≠ j ∧ a ≠ b ∧ R i a ∧ R j a ∧ R i b ∧ R j b
| .path p => (∀ i j, p i = p j → i = j) ∧ ∀ i j, i < j → (R (p i) (p j) ↔ i.val+1=j.val)
| .hole6 c => (∀ i j, c i = c j → i = j) ∧ ∀ i j, R (c i) (c j) ↔ Cyclic i j
| .hole7 c => (∀ i j, c i = c j → i = j) ∧ ∀ i j, R (c i) (c j) ↔ Cyclic i j

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private noncomputable instance (R : Fin 8 → Fin 8 → Prop) [DecidableRel R] :
    DecidablePred (oma133_FarPair133_certTrue R) := by
  intro e
  cases e <;> unfold oma133_FarPair133_certTrue <;> infer_instance

variable {V : Type*} [Fintype V] {G : SimpleGraph V} (F : Frame G)

end Frame
end Graffiti133FarPentagon

end OMA133_FarPair133

section OMA133_DominatingPentagon133

namespace Graffiti133FarPentagon
namespace Frame
open SimpleGraph Graffiti133 Graffiti133Pentagon Graffiti133NoFive Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V} (F : Frame G)

end Frame
end Graffiti133FarPentagon

end OMA133_DominatingPentagon133

section OMA133_P7OrHole133

namespace Graffiti133FarPentagon
open SimpleGraph Graffiti133 Graffiti133Revisit Graffiti133NoFive Finset
open scoped BigOperators
universe u

variable {V : Type u} [Fintype V]

end Graffiti133FarPentagon

end OMA133_P7OrHole133

section OMA133_HexFrameGeneral133

namespace Graffiti133Hex
open SimpleGraph Graffiti133 Graffiti133RevisitSix Graffiti133NoFive Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem lift_spoke_any {m n : ℕ} (hm : 0 < m) (H : Hole G n)
    (x : V) (hx : Outside H.c x) {b : Fin n → Bool}
    (hb : ∀ i, b i = true ↔ G.Adj x (H.c i))
    (path : Fin m → Fin (n+1)) (inj : Function.Injective path)
    (hs : ∀ i j : Fin m, i < j → (SpokeRel b (path i) (path j) ↔ i.val+1=j.val))
    (head : path ⟨0,hm⟩ = Fin.last n)
    (tail : ∀ i, 0 < i.val → (path i).val < n) :
    ∃ p : Fin m → V, InducedPath G p ∧ p ⟨0,hm⟩ = x ∧
      ∀ i, 0 < i.val → ∃ j, p i = H.c j := by
  let g (r : Fin (n+1)) : V := if hr : r.val < n then H.c ⟨r.val,hr⟩ else x
  have gLast : g (Fin.last n) = x := by simp [g]
  have ginj : Function.Injective g := by
    intro a b eq
    by_cases hA : a.val < n <;> by_cases hB : b.val < n
    · have he := H.inj (show H.c ⟨a.val,hA⟩ = H.c ⟨b.val,hB⟩ by
        simpa only [g,dif_pos hA,dif_pos hB] using eq)
      exact Fin.ext (congrArg (fun z : Fin n => z.val) he)
    · exact False.elim (hx ⟨a.val,hA⟩ (by simpa only [g,dif_pos hA,dif_neg hB] using eq.symm))
    · exact False.elim (hx ⟨b.val,hB⟩ (by simpa only [g,dif_neg hA,dif_pos hB] using eq))
    · apply Fin.ext
      have := a.isLt
      have := b.isLt
      omega
  have hrel (a q : Fin (n+1)) : G.Adj (g a) (g q) ↔ SpokeRel b a q := by
    by_cases hA : a.val < n <;> by_cases hQ : q.val < n
    · simpa only [g,SpokeRel,dif_pos hA,dif_pos hQ] using H.adj ⟨a.val,hA⟩ ⟨q.val,hQ⟩
    · simpa only [g,SpokeRel,dif_pos hA,dif_neg hQ,G.adj_comm] using (hb ⟨a.val,hA⟩).symm
    · simpa only [g,SpokeRel,dif_neg hA,dif_pos hQ] using (hb ⟨q.val,hQ⟩).symm
    · simp [g,SpokeRel,hA,hQ,G.loopless.irrefl]
  refine ⟨g ∘ path,⟨ginj.comp inj,fun a q he => (hrel _ _).trans (hs a q he)⟩,
    ?_,?_⟩
  · change g (path ⟨0,hm⟩) = x
    rw [head,gLast]
  · intro i hi
    exact ⟨⟨_,tail i hi⟩,dif_pos (tail i hi)⟩

structure Frame (G : SimpleGraph V) extends Hole G 6 where
  h4 : FourCycleFree G
  no7 : ¬∃ p : Fin 7 → V, InducedPath G p

namespace Frame
variable (F : Frame G)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def Single (x : V) (i : Fin 6) : Prop :=
  Outside F.c x ∧ ∀ j, G.Adj x (F.c j) ↔ j=i
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def Double (x : V) (i : Fin 6) : Prop :=
  Outside F.c x ∧ ∀ j, G.Adj x (F.c j) ↔ j=i ∨ j=i+1

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def frontInd (i : Fin 3) : Fin 6 := i.castLE (by decide)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def Opp (x : V) (i : Fin 3) : Prop :=
  Outside F.c x ∧ ∀ j, G.Adj x (F.c j) ↔ j=frontInd i ∨ j=frontInd i+3

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def Near (x : V) : Prop := Outside F.c x ∧ ∃ i, G.Adj x (F.c i)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def Far (x : V) : Prop := Outside F.c x ∧ ∀ i, ¬G.Adj x (F.c i)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma allowed6 : ∀ b : Fin 6 → Bool,
    (∀ i, b i = true → b (i+2) = false) → (∃ i, b i = true) →
    (∃ i, ∀ j, b j=true ↔ j=i) ∨ (∃ i, ∀ j, b j=true ↔ j=i ∨ j=i+1) ∨
      (∃ i : Fin 3, ∀ j, b j=true ↔ j=frontInd i ∨ j=frontInd i+3) := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma step6 : ∀ i : Fin 6, Cyclic i (i+1) ∧ Cyclic (i+1) (i+2) ∧ i≠i+2 := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem classify {x : V} (hx : F.Near x) :
    (∃ i, F.Single x i) ∨ (∃ i, F.Double x i) ∨ ∃ i, F.Opp x i := by
  classical
  let b : Fin 6 → Bool := fun i => decide (G.Adj x (F.c i))
  have bt (i : Fin 6) : b i=true ↔ G.Adj x (F.c i) := by simp [b]
  have sep (i : Fin 6) (h : b i=true) : b (i+2)=false := by
    cases he : b (i+2)
    · rfl
    · have t := step6 i
      have eq := F.h4 (F.c i) (F.c (i+2)) x (F.c (i+1))
        (fun e => t.2.2 (F.inj e)) ((bt _).mp h).symm ((bt _).mp he).symm
        ((F.adj _ _).mpr t.1) ((F.adj _ _).mpr t.2.1).symm
      exact (hx.1 _ eq).elim
  obtain ⟨i,hi⟩ := hx.2
  rcases allowed6 b sep ⟨i,(bt _).mpr hi⟩ with a | a | a
  · obtain ⟨j,hj⟩ := a
    exact Or.inl ⟨j,hx.1,fun k => (bt k).symm.trans (hj k)⟩
  · obtain ⟨j,hj⟩ := a
    exact Or.inr (Or.inl ⟨j,hx.1,fun k => (bt k).symm.trans (hj k)⟩)
  · obtain ⟨j,hj⟩ := a
    exact Or.inr (Or.inr ⟨j,hx.1,fun k => (bt k).symm.trans (hj k)⟩)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem contact_forbid {x y : V} (hx : Outside F.c x) (hy : Outside F.c y)
    (e : G.Adj x y) {i j : Fin 6} (ex : G.Adj x (F.c i)) (ey : G.Adj y (F.c j)) :
    ¬Cyclic i j := by
  intro ed
  have h := F.h4 x (F.c j) y (F.c i) (hx j) e ey.symm ex ((F.adj _ _).mpr ed).symm
  exact hy _ h

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem stamp_uniq {x y z : V} {i : Fin 6} (hx : x ≠ F.c i)
    (ex : G.Adj x y) (ez : G.Adj x z) (no : ¬G.Adj y z)
    (hy : y = F.c i ∨ G.Adj y (F.c i)) (hz : z = F.c i ∨ G.Adj z (F.c i)) :
    y=z := by
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact hy.trans hz.symm
  · exact (no (hy.symm ▸ hz.symm)).elim
  · exact (no (hz.symm ▸ hy)).elim
  · exact F.h4 x (F.c i) y z hx ex hy.symm ez hz.symm

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private def path6 (i : Fin 6) (positive : Bool) : Fin 6 → Fin 7 :=
  ![6,i.castSucc,(i+(if positive then 1 else 5)).castSucc,
    (i+(if positive then 2 else 4)).castSucc,(i+3).castSucc,
    (i+(if positive then 4 else 2)).castSucc]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma normal6 : ∀ b : Fin 6 → Bool,
    ((∃ i, ∀ j,b j=true ↔ j=i) ∨ (∃ i, ∀ j,b j=true ↔ j=i ∨ j=i+1)) →
    ∃ i pos,
      (∀ a c : Fin 6,path6 i pos a=path6 i pos c → a=c) ∧
      (∀ a c : Fin 6,a<c → (SpokeRel b (path6 i pos a) (path6 i pos c) ↔ a.val+1=c.val)) ∧
      (∀ a : Fin 6,0 < a.val → (path6 i pos a).val < 6) := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem rooted6 {x : V} (hx : Outside F.c x)
    (kind : (∃ i, F.Single x i) ∨ ∃ i, F.Double x i) :
    ∃ p : Fin 6 → V, InducedPath G p ∧ p 0=x ∧
      ∀ j, 0 < j.val → ∃ i, p j=F.c i := by
  classical
  let b : Fin 6 → Bool := fun i => decide (G.Adj x (F.c i))
  have bt (i : Fin 6) : b i=true ↔ G.Adj x (F.c i) := by simp [b]
  have shape : (∃ i, ∀ j,b j=true ↔ j=i) ∨ (∃ i, ∀ j,b j=true ↔ j=i ∨ j=i+1) := by
    rcases kind with ⟨i,hi⟩ | ⟨i,hi⟩
    · exact Or.inl ⟨i,fun j => (bt j).trans (hi.2 j)⟩
    · exact Or.inr ⟨i,fun j => (bt j).trans (hi.2 j)⟩
  obtain ⟨i,pos,hi,he,ht⟩ := normal6 b shape
  exact lift_spoke_any (by decide) F.toHole x hx bt (path6 i pos) hi he rfl ht

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private def antiPath4 (i : Fin 3) : Fin 4 → Fin 7 :=
  ![6,(frontInd i).castSucc,(frontInd i+1).castSucc,(frontInd i+2).castSucc]
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma anti4_ok : ∀ i : Fin 3, ∀ b : Fin 6 → Bool,
    (∀ j,b j=true ↔ j=frontInd i ∨ j=frontInd i+3) →
    (∀ a c : Fin 4,antiPath4 i a=antiPath4 i c → a=c) ∧
      (∀ a c : Fin 4,a<c → (SpokeRel b (antiPath4 i a) (antiPath4 i c) ↔ a.val+1=c.val)) ∧
      (∀ a : Fin 4,0 < a.val → (antiPath4 i a).val < 6) := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem rooted4 {x : V} {i : Fin 3} (hx : F.Opp x i) :
    ∃ p : Fin 4 → V, InducedPath G p ∧ p 0=x ∧
      ∀ j, 0 < j.val → ∃ i, p j=F.c i := by
  classical
  let b : Fin 6 → Bool := fun i => decide (G.Adj x (F.c i))
  have bt (i : Fin 6) : b i=true ↔ G.Adj x (F.c i) := by simp [b]
  obtain ⟨a,c,tail⟩ := anti4_ok i b (fun j => (bt j).trans (hx.2 j))
  exact lift_spoke_any (by decide) F.toHole x hx.1 bt (antiPath4 i) a c rfl tail

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem far_edge_opposite {x y : V} (hx : F.Near x) (hy : F.Far y)
    (e : G.Adj x y) : ∃ i, F.Opp x i := by
  classical
  rcases F.classify hx with single | double | opp
  · obtain ⟨p,hp,h0,ht⟩ := F.rooted6 hx.1 (Or.inl single)
    apply False.elim
    apply F.no7
    have off (i : Fin 6) : y ≠ p i := by
      intro eq
      by_cases h : i.val=0
      · have h' : i=0 := Fin.ext h
        rw [h',h0] at eq
        exact e.ne eq.symm
      · obtain ⟨j,hj⟩ := ht i (Nat.pos_of_ne_zero h)
        exact hy.1 j (eq.trans hj)
    have adj : G.Adj y (p 0) := h0.symm ▸ e.symm
    have no (i : Fin 6) (hi : 0 < i.val) : ¬ G.Adj y (p i) := by
      obtain ⟨j,hj⟩ := ht i hi
      exact fun eq => hy.2 j (hj ▸ eq)
    obtain ⟨q,hq,_,_⟩ := prepend_induced_with_positions (by decide) hp y off adj no
    exact ⟨q,hq⟩
  · obtain ⟨p,hp,h0,ht⟩ := F.rooted6 hx.1 (Or.inr double)
    apply False.elim
    apply F.no7
    have off (i : Fin 6) : y ≠ p i := by
      intro eq
      by_cases h : i.val=0
      · have h' : i=0 := Fin.ext h
        rw [h',h0] at eq
        exact e.ne eq.symm
      · obtain ⟨j,hj⟩ := ht i (Nat.pos_of_ne_zero h)
        exact hy.1 j (eq.trans hj)
    have adj : G.Adj y (p 0) := h0.symm ▸ e.symm
    have no (i : Fin 6) (hi : 0 < i.val) : ¬ G.Adj y (p i) := by
      obtain ⟨j,hj⟩ := ht i hi
      exact fun eq => hy.2 j (hj ▸ eq)
    obtain ⟨q,hq,_,_⟩ := prepend_induced_with_positions (by decide) hp y off adj no
    exact ⟨q,hq⟩
  · exact opp

end Frame
end Graffiti133Hex

end OMA133_HexFrameGeneral133

section OMA133_C7OnlyCert

namespace Graffiti133C7Only
open SimpleGraph Graffiti133 Graffiti133NoFive Finset

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
def Profile (i j : Fin 7) : Prop := j=i ∨ j=i+3 ∨ j=i+4
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
instance : DecidableRel Profile := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
def Mask (m : Fin 128) (i : Fin 7) : Prop := m.val.testBit i.val = true
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
instance : DecidableRel Mask := fun _ _ => inferInstanceAs (Decidable (_ = _))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private def profileMask (b : Fin 7 → Bool) : Fin 128 :=
  ⟨(if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0) +
   (if b 3 then 8 else 0) + (if b 4 then 16 else 0) + (if b 5 then 32 else 0) +
   (if b 6 then 64 else 0), by
     have h0 : (if b 0 then 1 else 0) ≤ (1:ℕ) := by split <;> decide
     have h1 : (if b 1 then 2 else 0) ≤ (2:ℕ) := by split <;> decide
     have h2 : (if b 2 then 4 else 0) ≤ (4:ℕ) := by split <;> decide
     have h3 : (if b 3 then 8 else 0) ≤ (8:ℕ) := by split <;> decide
     have h4 : (if b 4 then 16 else 0) ≤ (16:ℕ) := by split <;> decide
     have h5 : (if b 5 then 32 else 0) ≤ (32:ℕ) := by split <;> decide
     have h6 : (if b 6 then 64 else 0) ≤ (64:ℕ) := by split <;> decide
     omega⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma mask_cover : ∀ b : Fin 7 → Bool, ∀ i, Mask (profileMask b) i ↔ b i = true := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
def Rel8 (m : Fin 128) (i j : Fin 8) : Prop :=
  if hi : i.val < 7 then
    if hj : j.val < 7 then Cyclic ⟨_,hi⟩ ⟨_,hj⟩ else Mask m ⟨_,hi⟩
  else if hj : j.val < 7 then Mask m ⟨_,hj⟩ else False
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
instance (m : Fin 128) : DecidableRel (Rel8 m) := by
  intro i j
  unfold Rel8
  split <;> split <;> infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
def Rel9 (a b : Fin 7) (edge : Bool) (i j : Fin 9) : Prop :=
  if hi : i.val < 7 then
    if hj : j.val < 7 then Cyclic ⟨_,hi⟩ ⟨_,hj⟩ else Profile (if j=7 then a else b) ⟨_,hi⟩
  else if hj : j.val < 7 then Profile (if i=7 then a else b) ⟨_,hj⟩ else i ≠ j ∧ edge=true
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
noncomputable instance (a b : Fin 7) (e : Bool) : DecidableRel (Rel9 a b e) := by
  intro i j
  unfold Rel9
  split <;> split <;> infer_instance

inductive Cert (n : ℕ)
| pass
| four (i j a b : Fin n)
| path (p : Fin 7 → Fin n)
| hole (p : Fin 6 → Fin n)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
def Cert.Valid {n : ℕ} (R : Fin n → Fin n → Prop) (s : Prop) : Cert n → Prop
| .pass => s
| .four i j a b => i≠j ∧ a≠b ∧ R i a ∧ R j a ∧ R i b ∧ R j b
| .path p => (∀ i j, p i=p j → i=j) ∧ ∀ i j, i<j → (R (p i) (p j) ↔ i.val+1=j.val)
| .hole p => (∀ i j, p i=p j → i=j) ∧ ∀ i j, R (p i) (p j) ↔ Cyclic i j
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
instance {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (s : Prop) [Decidable s] :
    DecidablePred (Cert.Valid R s) := by
  intro c
  cases c <;> unfold Cert.Valid <;> infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private def table8 (m : Fin 128) : Cert 8 :=
  match m.val with
  | 1 => .path ![2,3,4,5,6,0,7]
  | 2 => .path ![3,4,5,6,0,1,7]
  | 3 => .path ![2,3,4,5,6,0,7]
  | 4 => .path ![0,6,5,4,3,2,7]
  | 5 => .four 0 2 1 7
  | 6 => .path ![0,6,5,4,3,2,7]
  | 7 => .four 0 2 1 7
  | 8 => .path ![1,0,6,5,4,3,7]
  | 9 => .hole ![0,6,5,4,3,7]
  | 10 => .four 1 3 2 7
  | 11 => .four 1 3 2 7
  | 12 => .path ![1,0,6,5,4,3,7]
  | 13 => .four 0 2 1 7
  | 14 => .four 1 3 2 7
  | 15 => .four 0 2 1 7
  | 16 => .path ![2,1,0,6,5,4,7]
  | 17 => .hole ![0,1,2,3,4,7]
  | 18 => .hole ![0,1,7,4,5,6]
  | 20 => .four 2 4 3 7
  | 21 => .four 0 2 1 7
  | 22 => .four 2 4 3 7
  | 23 => .four 0 2 1 7
  | 24 => .path ![2,1,0,6,5,4,7]
  | 26 => .four 1 3 2 7
  | 27 => .four 1 3 2 7
  | 28 => .four 2 4 3 7
  | 29 => .four 0 2 1 7
  | 30 => .four 1 3 2 7
  | 31 => .four 0 2 1 7
  | 32 => .path ![0,1,2,3,4,5,7]
  | 33 => .four 0 5 6 7
  | 34 => .hole ![1,2,3,4,5,7]
  | 35 => .four 0 5 6 7
  | 36 => .hole ![0,1,2,7,5,6]
  | 37 => .four 0 2 1 7
  | 39 => .four 0 2 1 7
  | 40 => .four 3 5 4 7
  | 41 => .four 0 5 6 7
  | 42 => .four 1 3 2 7
  | 43 => .four 0 5 6 7
  | 44 => .four 3 5 4 7
  | 45 => .four 0 2 1 7
  | 46 => .four 1 3 2 7
  | 47 => .four 0 2 1 7
  | 48 => .path ![3,2,1,0,6,5,7]
  | 49 => .four 0 5 6 7
  | 51 => .four 0 5 6 7
  | 52 => .four 2 4 3 7
  | 53 => .four 0 2 1 7
  | 54 => .four 2 4 3 7
  | 55 => .four 0 2 1 7
  | 56 => .four 3 5 4 7
  | 57 => .four 0 5 6 7
  | 58 => .four 1 3 2 7
  | 59 => .four 0 5 6 7
  | 60 => .four 2 4 3 7
  | 61 => .four 0 2 1 7
  | 62 => .four 1 3 2 7
  | 63 => .four 0 2 1 7
  | 64 => .path ![1,2,3,4,5,6,7]
  | 65 => .path ![1,2,3,4,5,6,7]
  | 66 => .four 0 7 1 6
  | 67 => .four 0 7 1 6
  | 68 => .hole ![2,3,4,5,6,7]
  | 69 => .four 0 2 1 7
  | 70 => .four 0 7 1 6
  | 71 => .four 0 2 1 7
  | 72 => .hole ![0,1,2,3,7,6]
  | 74 => .four 0 7 1 6
  | 75 => .four 0 7 1 6
  | 77 => .four 0 2 1 7
  | 78 => .four 0 7 1 6
  | 79 => .four 0 2 1 7
  | 80 => .four 4 6 5 7
  | 81 => .four 4 6 5 7
  | 82 => .four 0 7 1 6
  | 83 => .four 0 7 1 6
  | 84 => .four 2 4 3 7
  | 85 => .four 0 2 1 7
  | 86 => .four 0 7 1 6
  | 87 => .four 0 2 1 7
  | 88 => .four 4 6 5 7
  | 89 => .four 4 6 5 7
  | 90 => .four 0 7 1 6
  | 91 => .four 0 7 1 6
  | 92 => .four 2 4 3 7
  | 93 => .four 0 2 1 7
  | 94 => .four 0 7 1 6
  | 95 => .four 0 2 1 7
  | 96 => .path ![0,1,2,3,4,5,7]
  | 97 => .four 0 5 6 7
  | 98 => .four 0 7 1 6
  | 99 => .four 0 5 6 7
  | 101 => .four 0 2 1 7
  | 102 => .four 0 7 1 6
  | 103 => .four 0 2 1 7
  | 104 => .four 3 5 4 7
  | 105 => .four 0 5 6 7
  | 106 => .four 0 7 1 6
  | 107 => .four 0 5 6 7
  | 108 => .four 3 5 4 7
  | 109 => .four 0 2 1 7
  | 110 => .four 0 7 1 6
  | 111 => .four 0 2 1 7
  | 112 => .four 4 6 5 7
  | 113 => .four 0 5 6 7
  | 114 => .four 0 7 1 6
  | 115 => .four 0 5 6 7
  | 116 => .four 2 4 3 7
  | 117 => .four 0 2 1 7
  | 118 => .four 0 7 1 6
  | 119 => .four 0 2 1 7
  | 120 => .four 3 5 4 7
  | 121 => .four 0 5 6 7
  | 122 => .four 0 7 1 6
  | 123 => .four 0 5 6 7
  | 124 => .four 2 4 3 7
  | 125 => .four 0 2 1 7
  | 126 => .four 0 7 1 6
  | 127 => .four 0 2 1 7
  | _ => .pass
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma check_single : ∀ m : Fin 128, (∃ i, Mask m i) →
    (table8 m).Valid (Rel8 m) (∃ i, ∀ j, Mask m j ↔ Profile i j) := by decide
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
def RootPath (i : Fin 7) : Fin 4 → Fin 8 :=
  ![7,i.castSucc,(i+1).castSucc,(i+2).castSucc]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
def Spoke (a : Fin 7) : Fin 7 → Bool := fun i => decide (Profile a i)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma rooted_check : ∀ i : Fin 7,
  (∀ a b, RootPath i a = RootPath i b → a=b) ∧
  (∀ a b, a<b → (SpokeRel (Spoke i) (RootPath i a) (RootPath i b) ↔ a.val+1=b.val)) ∧
  (∀ a, 0 < a.val → (RootPath i a).val < 7) := by decide

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma sound {n} {R : Fin n → Fin n → Prop} {s : Prop}
    (g : Fin n → V) (gi : Function.Injective g)
    (gr : ∀ i j, G.Adj (g i) (g j) ↔ R i j)
    (c : Cert n) (ok : c.Valid R s)
    (h4 : FourCycleFree G) (h7 : ¬∃ p : Fin 7 → V, InducedPath G p)
    (h6 : ¬Nonempty (Hole G 6)) : s := by
  cases c with
  | pass => exact ok
  | four i j x y =>
    obtain ⟨ij,xy,a,b,c,d⟩ := ok
    exact (xy (gi (h4 _ _ _ _ (fun e => ij (gi e)) ((gr ..).mpr a) ((gr ..).mpr b)
      ((gr ..).mpr c) ((gr ..).mpr d)))).elim
  | path p =>
    exact (h7 ⟨g ∘ p,gi.comp ok.1,fun i j h => (gr ..).trans (ok.2 i j h)⟩).elim
  | hole p =>
    exact (h6 ⟨⟨g ∘ p,gi.comp ok.1,fun i j => (gr ..).trans (ok.2 i j)⟩⟩).elim

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
def IsProfile (H : Hole G 7) (x : V) (i : Fin 7) : Prop :=
  Outside H.c x ∧ ∀ j, G.Adj x (H.c j) ↔ Profile i j

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem model8 (H : Hole G 7) {x : V} (hx : Outside H.c x)
    (m : Fin 128) (hm : ∀ j, G.Adj x (H.c j) ↔ Mask m j) :
    ∃ g : Fin 8 → V, Function.Injective g ∧ (∀ j : Fin 7, g j.castSucc = H.c j) ∧
      g 7=x ∧ ∀ i j, G.Adj (g i) (g j) ↔ Rel8 m i j := by
  let g (i : Fin 8) := if h : i.val < 7 then H.c ⟨i.val,h⟩ else x
  have cg (i : Fin 7) : g i.castSucc = H.c i := by simp [g,i.isLt]
  have gx : g 7 = x := rfl
  have cases8 (i : Fin 8) : (∃ j : Fin 7, i = j.castSucc) ∨ i=7 := by
    by_cases hi : i.val < 7
    · exact Or.inl ⟨⟨_,hi⟩,Fin.ext rfl⟩
    · exact Or.inr (Fin.ext (by have := i.isLt; change i.val = 7; omega))
  refine ⟨g,?_,cg,gx,?_⟩
  · intro a b h
    rcases cases8 a with ⟨i,rfl⟩|rfl <;> rcases cases8 b with ⟨j,rfl⟩|rfl
    · rw [cg,cg] at h
      exact congrArg Fin.castSucc (H.inj h)
    · rw [cg,gx] at h
      exact (hx i h.symm).elim
    · rw [gx,cg] at h
      exact (hx j h).elim
    · rfl
  · intro a b
    rcases cases8 a with ⟨i,rfl⟩|rfl <;> rcases cases8 b with ⟨j,rfl⟩|rfl
    · simpa [cg,Rel8,i.isLt,j.isLt] using H.adj i j
    · rw [cg,gx,G.adj_comm]
      simpa [Rel8,i.isLt,show ¬(7 : Fin 8).val < 7 by decide] using hm i
    · rw [cg,gx]
      simpa [Rel8,j.isLt,show ¬(7 : Fin 8).val < 7 by decide] using hm j
    · rw [gx]
      change G.Adj x x ↔ False
      simp [G.loopless.irrefl]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem classify (H : Hole G 7) (h4 : FourCycleFree G)
    (h7 : ¬∃ p : Fin 7 → V, InducedPath G p) (h6 : ¬Nonempty (Hole G 6))
    {x : V} (hx : Outside H.c x) (adj : ∃ i, G.Adj x (H.c i)) :
    ∃ i, IsProfile H x i := by
  classical
  let b (i : Fin 7) := decide (G.Adj x (H.c i))
  let m := profileMask b
  have hm (i : Fin 7) : G.Adj x (H.c i) ↔ Mask m i := by
    rw [mask_cover b]
    simp [b]
  obtain ⟨i,hi⟩ := adj
  obtain ⟨g,ginj,_,_,gr⟩ := model8 H hx m hm
  obtain ⟨j,hj⟩ := sound g ginj gr _ (check_single m ⟨i,(hm _).mp hi⟩) h4 h7 h6
  exact ⟨j,hx,fun k => (hm k).trans (hj k)⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem rooted4 (H : Hole G 7) {x : V} {i : Fin 7} (hx : IsProfile H x i) :
    ∃ p : Fin 4 → V, InducedPath G p ∧ p 0=x ∧ ∀ j, 0<j.val → ∃ k, p j = H.c k := by
  let m := profileMask (Spoke i)
  have hm (j) : G.Adj x (H.c j) ↔ Mask m j := by
    rw [mask_cover (Spoke i)]
    simpa [Spoke] using hx.2 j
  obtain ⟨g,gi,cg,gx,gr⟩ := model8 H hx.1 m hm
  have er (a b : Fin 8) : Rel8 m a b ↔ SpokeRel (Spoke i) a b := by
    unfold Rel8 SpokeRel
    split <;> split <;> simp [m,mask_cover]
  obtain ⟨ri,rr,rt⟩ := rooted_check i
  refine ⟨g ∘ RootPath i,⟨gi.comp ri,fun a b h => (gr ..).trans ((er ..).trans (rr a b h))⟩,gx,?_⟩
  intro j hj
  let k : Fin 7 := ⟨_,rt j hj⟩
  exact ⟨k,(congrArg g (show RootPath i j=k.castSucc from Fin.ext rfl)).trans (cg k)⟩

end Graffiti133C7Only

end OMA133_C7OnlyCert

section OMA133_C7OnlyMain

namespace Graffiti133C7Only
open SimpleGraph Graffiti133 Graffiti133Revisit Graffiti133RevisitSix Graffiti133NoFive Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
private theorem extension {n : ℕ} (hn : 0 < n) {p : Fin n → V} {x y : V}
    {U : V → Prop} (hp : InducedPath G p) (head : p ⟨0,hn⟩=x)
    (tail : ∀ i : Fin n, 0 < i.val → U (p i))
    (ex : G.Adj y x) (off : ∀ v, U v → y≠v ∧ ¬G.Adj y v) :
    ∃ q : Fin (n+1) → V, InducedPath G q ∧ q ⟨0,by omega⟩=y ∧
      ∀ i : Fin (n+1), 0 < i.val → q i=x ∨ U (q i) := by
  have no (i : Fin n) : y ≠ p i := by
    by_cases h : 0 < i.val
    · exact (off _ (tail _ h)).1
    · have eq : i=⟨0,hn⟩ := Fin.ext (by change i.val = 0; omega)
      rw [eq,head]
      exact ex.ne
  obtain ⟨q,hq,h0,hqt⟩ := prepend_induced_with_positions hn hp y no (head.symm ▸ ex)
    (fun i hi => (off _ (tail _ hi)).2)
  refine ⟨q,hq,h0,?_⟩
  intro i hi
  rw [hqt i hi]
  let j : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
  change p j=x ∨ U (p j)
  by_cases hj : 0 < j.val
  · exact Or.inr (tail _ hj)
  · exact Or.inl ((congrArg p (Fin.ext (by change j.val = 0; omega) : j=⟨0,hn⟩)).trans head)

end Graffiti133C7Only

end OMA133_C7OnlyMain

section OMA133_HexFlattened133

namespace Graffiti133Hex
namespace Frame
open SimpleGraph Graffiti133 Graffiti133RevisitSix Graffiti133NoFive Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V} (F : Frame G)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private theorem prepend_keep {k : ℕ} (hk : 0 < k) {p : Fin k → V} (hp : InducedPath G p)
    (x : V) (off : ∀ i, x ≠ p i) (h0 : G.Adj x (p ⟨0,hk⟩))
    (tail : ∀ i : Fin k, 0 < i.val → ¬G.Adj x (p i)) :
    ∃ q : Fin (k+1) → V, InducedPath G q ∧ q ⟨0,by omega⟩=x ∧
      (∀ i : Fin (k+1), 0 < i.val → ∃ j, q i=p j) := by
  obtain ⟨q,hq,h0,ht⟩ := prepend_induced_with_positions hk hp x off h0 tail
  exact ⟨q,hq,h0,fun i hi => ⟨_,ht i hi⟩⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private theorem tail_union {k : ℕ} (hk : 0 < k) {p : Fin k → V} {x : V}
    (head : p ⟨0,hk⟩=x) (Q : V → Prop) (rest : ∀ i, 0 < i.val → Q (p i)) :
    ∀ i, p i=x ∨ Q (p i) := by
  intro i
  by_cases h : i.val = 0
  · have eq : i = ⟨0,hk⟩ := Fin.ext h
    exact Or.inl (eq.symm ▸ head)
  · exact Or.inr (rest i (Nat.pos_of_ne_zero h))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private theorem far_not_opp {x y : V} {i : Fin 3} (hx : F.Opp x i) (hy : F.Far y) :
    y ≠ x := by
  intro eq
  exact hy.2 (frontInd i) (eq.symm ▸ (hx.2 _).mpr (Or.inl rfl))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
theorem far_P3_middle {x a b c : V} {i : Fin 3} (hx : F.Opp x i)
    (ha : F.Far a) (hb : F.Far b) (hc : F.Far c)
    (xa : G.Adj x a) (ab : G.Adj a b) (bc : G.Adj b c)
    (ac : ¬G.Adj a c) (acne : a ≠ c) : G.Adj x b := by
  classical
  apply Classical.byContradiction
  intro nxb
  have nxc : ¬G.Adj x c := by
    intro xc
    exact acne (F.h4 x b a c (F.far_not_opp hx hb).symm xa ab.symm xc bc)
  obtain ⟨p,hp,h0,ht⟩ := F.rooted4 hx
  change p (0:Fin 4)=x at h0
  have hpAll (i : Fin 4) : p i = x ∨ ∃ j, p i = F.c j :=
    tail_union (by decide) h0 (fun v => ∃ j, v=F.c j) ht i
  have offA (i : Fin 4) : a ≠ p i := by
    intro eq
    rcases hpAll i with ex | ⟨j,ej⟩
    · exact (F.far_not_opp hx ha) (eq.trans ex)
    · exact ha.1 j (eq.trans ej)
  have aTail (i : Fin 4) (hi : 0 < i.val) : ¬G.Adj a (p i) := by
    obtain ⟨j,hj⟩ := ht i hi
    exact fun e => ha.2 j (hj ▸ e)
  obtain ⟨q,hq,q0,qt⟩ := prepend_keep (by decide) hp a offA (h0.symm ▸ xa.symm) aTail
  change q (0:Fin 5)=a at q0
  have qAll := tail_union (by decide) q0 (fun v => ∃ j, v=p j) qt
  have offB (i : Fin 5) : b ≠ q i := by
    intro eq
    rcases qAll i with ea | ⟨j,ej⟩
    · exact ab.ne (eq.trans ea).symm
    · have h := eq.trans ej
      rcases hpAll j with ex | ⟨k,ek⟩
      · exact (F.far_not_opp hx hb) (h.trans ex)
      · exact hb.1 k (h.trans ek)
  have bTail (i : Fin 5) (hi : 0 < i.val) : ¬G.Adj b (q i) := by
    intro h
    obtain ⟨j,hj⟩ := qt i hi
    have h' : G.Adj b (p j) := hj ▸ h
    rcases hpAll j with ex | ⟨k,ek⟩
    · exact nxb (ex ▸ h'.symm)
    · exact hb.2 k (ek ▸ h')
  obtain ⟨r,hr,r0,rt⟩ := prepend_keep (by decide) hq b offB (q0.symm ▸ ab.symm) bTail
  change r (0:Fin 6)=b at r0
  have rAll := tail_union (by decide) r0 (fun v => ∃ j, v=q j) rt
  have offC (i : Fin 6) : c ≠ r i := by
    intro eq
    rcases rAll i with eb | ⟨j,ej⟩
    · exact bc.ne (eq.trans eb).symm
    · have h := eq.trans ej
      rcases qAll j with ea | ⟨k,ek⟩
      · exact acne (h.trans ea).symm
      · have h' := h.trans ek
        rcases hpAll k with ex | ⟨l,el⟩
        · exact (F.far_not_opp hx hc) (h'.trans ex)
        · exact hc.1 l (h'.trans el)
  have cTail (i : Fin 6) (hi : 0 < i.val) : ¬G.Adj c (r i) := by
    intro h
    obtain ⟨j,hj⟩ := rt i hi
    have h' : G.Adj c (q j) := hj ▸ h
    rcases qAll j with ea | ⟨k,ek⟩
    · exact ac (ea ▸ h'.symm)
    · have h'' : G.Adj c (p k) := ek ▸ h'
      rcases hpAll k with ex | ⟨l,el⟩
      · exact nxc (ex ▸ h''.symm)
      · exact hc.2 l (el ▸ h'')
  obtain ⟨s,hs,_,_⟩ := prepend_keep (by decide) hr c offC (r0.symm ▸ bc.symm) cTail
  exact F.no7 ⟨s,hs⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private theorem independent_pair (x : V) (h : 2 ≤ localIndependence G x) :
    ∃ y z, y ≠ z ∧ G.Adj x y ∧ G.Adj x z ∧ ¬G.Adj y z := by
  classical
  obtain ⟨A,hA,hc⟩ := Graffiti133Pentagon.PentagonFrame.maxLocalSet (G:=G) x
  obtain ⟨y,hy,z,hz,hD⟩ := Finset.one_lt_card.mp (show 1 < A.card by omega)
  obtain ⟨hN,hI⟩ := Graffiti133Pentagon.PentagonFrame.memLocalSet.mp hA
  exact ⟨y,z,hD,hN _ hy,hN _ hz,hI _ hy _ hz⟩

include F in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private theorem oma133_HexFlattened133_side_neighbor {x y : V} (e : G.Adj x y) (h : 2 ≤ localIndependence G x) :
    ∃ z, G.Adj x z ∧ y ≠ z ∧ ¬G.Adj y z := by
  obtain ⟨a,b,ab,ha,hb,nab⟩ := independent_pair x h
  by_cases ay : a=y
  · exact ⟨b,hb,ay ▸ ab,ay ▸ nab⟩
  by_cases by' : b=y
  · exact ⟨a,ha,(by' ▸ ab).symm,fun e => nab (by' ▸ e.symm)⟩
  by_cases ey : G.Adj y a
  · have hB : ¬G.Adj y b := fun e' => ab (F.h4 x y a b e.ne ha ey hb e')
    exact ⟨b,hb,fun e => by' e.symm,hB⟩
  · exact ⟨a,ha,fun e => ay e.symm,ey⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
theorem far_neighbor_opp {x y : V} (hy : F.Far y) (ey : G.Adj x y)
    (hx : ¬ F.Far x) : ∃ i, F.Opp x i := by
  classical
  have out : Outside F.c x := fun i e => hy.2 i ((e ▸ ey).symm)
  have nh : ∃ i, G.Adj x (F.c i) := by
    apply Classical.byContradiction
    intro no
    exact hx ⟨out,fun i e => no ⟨i,e⟩⟩
  exact F.far_edge_opposite ⟨out,nh⟩ hy ey

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
theorem far_has_opp (hc : G.Connected) (hmin : ∀ v, 2 ≤ localIndependence G v) :
    ∀ v, F.Far v → ∃ x i, F.Opp x i ∧ G.Adj x v := by
  classical
  let prop (v : V) : Prop := F.Far v → ∃ x i, F.Opp x i ∧ G.Adj x v
  have step (a b : V) (e : G.Adj a b) (hA : prop a) : prop b := by
    intro hb
    by_cases ha : F.Far a
    · obtain ⟨x,i,hx,xa⟩ := hA ha
      by_cases got : G.Adj x b
      · exact ⟨x,i,hx,got⟩
      · obtain ⟨c,bc,ane,nac⟩ := F.oma133_HexFlattened133_side_neighbor e.symm (hmin b)
        by_cases hh : F.Far c
        · exact (got (F.far_P3_middle hx ha hb hh xa e bc nac ane)).elim
        · obtain ⟨j,hj⟩ := F.far_neighbor_opp hb bc.symm hh
          exact ⟨c,j,hj,bc.symm⟩
    · obtain ⟨i,hi⟩ := F.far_neighbor_opp hb e ha
      exact ⟨a,i,hi,e⟩
  intro v
  obtain ⟨p⟩ := hc (F.c 0) v
  have hwalk {a b : V} (p : G.Walk a b) (ha : prop a) : prop b := by
    induction p with
    | nil => exact ha
    | cons e p ih => exact ih (step _ _ e ha)
  exact hwalk p (fun h => (h.1 0 rfl).elim)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private lemma anti_ne : ∀ i : Fin 3, frontInd i ≠ frontInd i+3 := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
theorem opp_unique {x y : V} {i : Fin 3} (hx : F.Opp x i) (hy : F.Opp y i) : x=y := by
  exact F.h4 (F.c (frontInd i)) (F.c (frontInd i+3)) x y
    (F.inj.ne (anti_ne i)) ((hx.2 _).mpr (Or.inl rfl)).symm ((hx.2 _).mpr (Or.inr rfl)).symm
    ((hy.2 _).mpr (Or.inl rfl)).symm ((hy.2 _).mpr (Or.inr rfl)).symm

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
private lemma opp_adj_site : ∀ i j : Fin 3, i ≠ j →
    ∃ a b : Fin 6, (a=frontInd i ∨ a=frontInd i+3) ∧
      (b=frontInd j ∨ b=frontInd j+3) ∧ Cyclic a b := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
theorem opp_independent {x y : V} {i j : Fin 3} (hx : F.Opp x i) (hy : F.Opp y j) :
    ¬ G.Adj x y := by
  by_cases he : i=j
  · have e := F.opp_unique hx (he.symm ▸ hy)
    exact fun h => h.ne e
  · obtain ⟨a,b,ha,hb,ee⟩ := opp_adj_site i j he
    exact fun e => F.contact_forbid hx.1 hy.1 e ((hx.2 _).mpr ha) ((hy.2 _).mpr hb) ee

end Frame
end Graffiti133Hex

namespace Graffiti133Hex
open SimpleGraph Graffiti133 Graffiti133NoFive

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def SmallRel {k : ℕ} (B : Fin k → Fin 6 → Bool) (E : Fin k → Fin k → Bool)
    (x y : Fin (6+k)) : Prop :=
  if hx : x.val < 6 then
    if hy : y.val < 6 then Cyclic ⟨x.val,hx⟩ ⟨y.val,hy⟩
    else B ⟨y.val-6,by omega⟩ ⟨x.val,hx⟩ = true
  else if hy : y.val < 6 then B ⟨x.val-6,by omega⟩ ⟨y.val,hy⟩ = true
  else E ⟨x.val-6,by omega⟩ ⟨y.val-6,by omega⟩ = true

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
noncomputable instance {k : ℕ} (B : Fin k → Fin 6 → Bool) (E : Fin k → Fin k → Bool) :
    DecidableRel (SmallRel B E) := by
  intro i j
  unfold SmallRel
  split <;> split <;> infer_instance

inductive SmallCert (n : ℕ)
| four (i j a b : Fin n)
| path (p : Fin 7 → Fin n)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def CertTrue {n : ℕ} (R : Fin n → Fin n → Prop) : SmallCert n → Prop
| .four i j a b => i ≠ j ∧ a ≠ b ∧ R i a ∧ R j a ∧ R i b ∧ R j b
| .path p => (∀ i j, p i = p j → i = j) ∧ ∀ i j, i < j → (R (p i) (p j) ↔ i.val+1=j.val)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
noncomputable instance {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] :
    DecidablePred (CertTrue R) := by
  intro e
  cases e <;> unfold CertTrue <;> infer_instance

namespace Frame
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (F : Frame G)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem reject_small {k : ℕ} {B : Fin k → Fin 6 → Bool} {E : Fin k → Fin k → Bool}
    (e : Fin k → V) (inj : Function.Injective e) (off : ∀ i, Outside F.c (e i))
    (hB : ∀ u j, B u j=true ↔ G.Adj (e u) (F.c j))
    (hE : ∀ u v, E u v=true ↔ G.Adj (e u) (e v))
    (cert : SmallCert (6+k)) (checked : CertTrue (SmallRel B E) cert) : False := by
  let g (i : Fin (6+k)) : V :=
    if hi : i.val < 6 then F.c ⟨i.val,hi⟩ else e ⟨i.val-6,by omega⟩
  have ginj : Function.Injective g := by
    intro a b eq
    by_cases hA : a.val < 6 <;> by_cases hB : b.val < 6
    · have he := F.inj (show F.c ⟨a.val,hA⟩ = F.c ⟨b.val,hB⟩ by
        simpa only [g,dif_pos hA,dif_pos hB] using eq)
      exact Fin.ext (congrArg (fun z : Fin 6 => z.val) he)
    · exact (off ⟨b.val-6,by omega⟩ ⟨a.val,hA⟩
        (by simpa only [g,dif_pos hA,dif_neg hB] using eq.symm)).elim
    · exact (off ⟨a.val-6,by omega⟩ ⟨b.val,hB⟩
        (by simpa only [g,dif_neg hA,dif_pos hB] using eq)).elim
    · have he := inj (show e ⟨a.val-6,by omega⟩ = e ⟨b.val-6,by omega⟩ by
        simpa only [g,dif_neg hA,dif_neg hB] using eq)
      apply Fin.ext
      have hh := congrArg (fun z : Fin k => z.val) he
      change a.val-6=b.val-6 at hh
      omega
  have lift (a b : Fin (6+k)) : G.Adj (g a) (g b) ↔ SmallRel B E a b := by
    by_cases hA : a.val < 6 <;> by_cases hD : b.val < 6
    · simpa only [g,SmallRel,dif_pos hA,dif_pos hD] using F.adj ⟨a.val,hA⟩ ⟨b.val,hD⟩
    · simpa only [g,SmallRel,dif_pos hA,dif_neg hD,G.adj_comm] using (hB ⟨b.val-6,by omega⟩ ⟨a.val,hA⟩).symm
    · simpa only [g,SmallRel,dif_neg hA,dif_pos hD] using (hB ⟨a.val-6,by omega⟩ ⟨b.val,hD⟩).symm
    · simpa only [g,SmallRel,dif_neg hA,dif_neg hD] using (hE ⟨a.val-6,by omega⟩ ⟨b.val-6,by omega⟩).symm
  cases cert with
  | four i j a b =>
    obtain ⟨ne,nb,ia,ja,ib,jb⟩ := checked
    exact nb (ginj (F.h4 _ _ _ _ (fun h => ne (ginj h)) ((lift _ _).mpr ia)
      ((lift _ _).mpr ja) ((lift _ _).mpr ib) ((lift _ _).mpr jb)))
  | path p =>
    obtain ⟨hi,he⟩ := checked
    exact F.no7 ⟨g ∘ p,ginj.comp hi,fun i j ht => (lift _ _).trans (he i j ht)⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def contact (t : Fin 15) (i : Fin 6) : Prop :=
  if h : t.val < 6 then i = (⟨t.val,h⟩ : Fin 6)
  else if h' : t.val < 12 then i = (⟨t.val-6,by omega⟩ : Fin 6) ∨
    i = (⟨t.val-6,by omega⟩ : Fin 6)+1
  else i = (⟨t.val-12,by have := t.isLt; omega⟩ : Fin 6) ∨
    i = (⟨t.val-12,by have := t.isLt; omega⟩ : Fin 6)+3

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
noncomputable instance (t : Fin 15) : DecidablePred (contact t) := by
  intro i
  unfold contact
  split
  · infer_instance
  · split <;> infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
noncomputable def contactsB (t : Fin 15) (i : Fin 6) : Bool := decide (contact t i)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem profile_exists {x : V} (h : F.Near x) :
    ∃ t, ∀ i, contactsB t i=true ↔ G.Adj x (F.c i) := by
  classical
  rcases F.classify h with a | b | c
  · obtain ⟨i,hi⟩ := a
    use ⟨i.val,by have := i.isLt; omega⟩
    intro j
    have he := i.isLt
    simp [contactsB,contact,he,hi.2]
  · obtain ⟨i,hi⟩ := b
    use ⟨i.val+6,by have := i.isLt; omega⟩
    intro j
    have hL : ¬i.val+6<6 := by omega
    have hU : i.val+6<12 := by have := i.isLt; omega
    have hi' : (⟨i.val+6-6,by omega⟩ : Fin 6)=i := Fin.ext (by simp)
    simp [contactsB,contact,hL,hU,hi',hi.2]
  · obtain ⟨i,hi⟩ := c
    use ⟨i.val+12,by have := i.isLt; omega⟩
    intro j
    have hL : ¬i.val+12<6 := by omega
    have hU : ¬i.val+12<12 := by omega
    have hi' : (⟨i.val+12-12,by have := i.isLt; omega⟩ : Fin 6)=frontInd i := Fin.ext (by simp [frontInd])
    rw [contactsB,decide_eq_true_eq,contact,dif_neg hL,dif_neg hU,hi']
    exact (hi.2 j).symm

end Frame
end Graffiti133Hex

namespace Graffiti133Hex
namespace Frame
open SimpleGraph Graffiti133 Graffiti133NoFive Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (F : Frame G)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private noncomputable def oppB (i : Fin 4) : Fin 6 → Bool :=
  if h : i.val<3 then contactsB ⟨12+i.val,by omega⟩ else fun _ => false

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private def oppE (k : Fin 3) (i j : Fin 4) : Bool :=
  decide ((i=3 ∧ j.val<3 ∧ j.val≠k.val) ∨ (j=3 ∧ i.val<3 ∧ i.val≠k.val))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private def pathThree (k : Fin 3) : Fin 7 → Fin 10 := match k.val with
| 0 => ![0,6,3,2,8,9,7]
| 1 => ![1,7,4,3,6,9,8]
| _ => ![2,8,5,0,6,9,7]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private lemma checkedThree : ∀ k : Fin 3, CertTrue (SmallRel oppB (oppE k)) (.path (pathThree k)) := by
  decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private lemma oppB_spec : ∀ a : Fin 3, ∀ j : Fin 6,
    oppB (a.castLE (by decide)) j=true ↔ j=frontInd a ∨ j=frontInd a+3 := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem far_forbid_two_of_three {x : V} (hx : F.Far x)
    (o : Fin 3 → V) (ho : ∀ i, F.Opp (o i) i)
    (k : Fin 3) (hA : ∀ i, G.Adj x (o i) ↔ i ≠ k) :
    False := by
  classical
  let e (i : Fin 4) := if h : i.val<3 then o ⟨i.val,h⟩ else x
  have eo (i : Fin 3) : e (i.castLE (by decide)) = o i := by simp [e,i.isLt]
  have ex : e 3=x := rfl
  have decomp : ∀ i : Fin 4, (∃ a : Fin 3, i=a.castLE (by decide)) ∨ i=3 := by decide
  have oinj : Function.Injective o := by
    intro i j eq
    have hh : G.Adj (o j) (F.c (frontInd i)) := eq ▸ ((ho i).2 _).mpr (Or.inl rfl)
    have key : ∀ i j : Fin 3, frontInd i=frontInd j ∨ frontInd i=frontInd j+3 → i=j := by decide
    exact key i j ((ho j).2 _ |>.mp hh)
  have noX (i : Fin 3) : x ≠ o i := by
    intro eq
    exact hx.2 (frontInd i) (eq.symm ▸ ((ho i).2 _ |>.mpr (Or.inl rfl)))
  have einj : Function.Injective e := by
    intro a b eq
    rcases decomp a with ⟨i,rfl⟩ | rfl <;> rcases decomp b with ⟨j,rfl⟩ | rfl
    · rw [eo,eo] at eq
      exact congrArg (Fin.castLE (by decide : 3≤4)) (oinj eq)
    · rw [eo,ex] at eq
      exact (noX _ eq.symm).elim
    · rw [ex,eo] at eq
      exact (noX _ eq).elim
    · rfl
  have off (i : Fin 4) : Outside F.c (e i) := by
    rcases decomp i with ⟨j,rfl⟩ | rfl
    · rw [eo]
      exact (ho j).1
    · rw [ex]
      exact hx.1
  have hB (i : Fin 4) (j : Fin 6) : oppB i j=true ↔ G.Adj (e i) (F.c j) := by
    rcases decomp i with ⟨a,rfl⟩ | rfl
    · rw [eo]
      exact (oppB_spec _ _).trans ((ho a).2 _).symm
    · rw [ex]
      change false = true ↔ G.Adj x (F.c j)
      simp [hx.2 j]
  have hE (u v : Fin 4) : oppE k u v=true ↔ G.Adj (e u) (e v) := by
    rcases decomp u with ⟨a,rfl⟩ | rfl <;> rcases decomp v with ⟨b,rfl⟩ | rfl
    · rw [eo,eo]
      have n : ¬G.Adj (o a) (o b) := F.opp_independent (ho a) (ho b)
      have ne : ∀ a : Fin 3, a.castLE (of_decide_eq_true rfl : 3≤4) ≠ (3 : Fin 4) := by decide
      simp [oppE,ne,n]
    · rw [eo,ex,G.adj_comm,hA]
      have ht (a : Fin 3) : a.castLE (of_decide_eq_true rfl : 3≤4) ≠ (3 : Fin 4) :=
        (by decide : ∀ a : Fin 3, a.castLE (of_decide_eq_true rfl : 3≤4) ≠ (3 : Fin 4)) a
      simp [oppE,ht,a.isLt,Fin.ext_iff]
    · rw [ex,eo,hA]
      have ht (a : Fin 3) : a.castLE (of_decide_eq_true rfl : 3≤4) ≠ (3 : Fin 4) :=
        (by decide : ∀ a : Fin 3, a.castLE (of_decide_eq_true rfl : 3≤4) ≠ (3 : Fin 4)) a
      simp [oppE,ht,b.isLt,Fin.ext_iff]
    · rw [ex]
      have n : ¬((3 : Fin 4).val<3) := by decide
      simp [oppE,n,G.loopless.irrefl]
  exact F.reject_small e einj off hB hE (.path (pathThree k)) (checkedThree k)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
noncomputable def oppSet : Finset V := by
  classical exact Finset.univ.filter (fun x => ∃ i, F.Opp x i)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem mem_oppSet (v : V) : v ∈ F.oppSet ↔ ∃ i, F.Opp v i := by
  classical simp [oppSet]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
noncomputable def oppNeighbors (v : V) : Finset V := by
  classical exact F.oppSet.filter (G.Adj v)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem mem_oppNeighbors (v x : V) : x ∈ F.oppNeighbors v ↔ x ∈ F.oppSet ∧ G.Adj v x := by
  classical simp [oppNeighbors]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private noncomputable def oppIndex (v : V) : Fin 3 := by
  classical exact if h : ∃ i, F.Opp v i then Classical.choose h else 0

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private theorem oppIndex_valid {v : V} (hv : v ∈ F.oppSet) : F.Opp v (F.oppIndex v) := by
  classical
  have h := (F.mem_oppSet v).mp hv
  unfold oppIndex
  rw [dif_pos h]
  exact Classical.choose_spec h

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private theorem oppIndex_inj : Set.InjOn F.oppIndex (↑F.oppSet : Set V) := by
  intro x hx y hy he
  exact F.opp_unique (F.oppIndex_valid hx) (he.symm ▸ F.oppIndex_valid hy)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem card_oppSet : F.oppSet.card ≤ 3 := by
  classical
  have h := Finset.card_le_card_of_injOn F.oppIndex
    (t:=(Finset.univ : Finset (Fin 3))) (fun _ _ => Finset.mem_univ _) F.oppIndex_inj
  simpa using h

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private theorem all_opp_present (hC : F.oppSet.card=3) :
    ∃ o : Fin 3 → V, (∀ i, F.Opp (o i) i) ∧ ∀ x, x∈F.oppSet → ∃ i, o i=x := by
  classical
  have hc : (F.oppSet.image F.oppIndex).card=3 := by
    rw [Finset.card_image_of_injOn F.oppIndex_inj,hC]
  have eq : F.oppSet.image F.oppIndex = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hc])
  have choices (i : Fin 3) : ∃ x, F.Opp x i := by
    obtain ⟨x,hx,hi⟩ := Finset.mem_image.mp (show i ∈ F.oppSet.image F.oppIndex by simp [eq])
    exact ⟨x,hi ▸ F.oppIndex_valid hx⟩
  let o (i : Fin 3) := Classical.choose (choices i)
  have ho (i : Fin 3) : F.Opp (o i) i := Classical.choose_spec (choices i)
  refine ⟨o,ho,?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := (F.mem_oppSet x).mp hx
  exact ⟨j,F.opp_unique (ho j) hj⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
theorem far_one_or_all (hc : G.Connected) (hmin : ∀ v, 2 ≤ localIndependence G v)
    {v : V} (hv : F.Far v) :
    (F.oppNeighbors v).card=1 ∨ F.oppNeighbors v=F.oppSet := by
  classical
  let N := F.oppNeighbors v
  have sub : N ⊆ F.oppSet := Finset.filter_subset _ _
  have cb := Finset.card_le_card sub
  have cf := F.card_oppSet
  obtain ⟨x,i,hi,e⟩ := F.far_has_opp hc hmin v hv
  have pos : 0 < N.card := Finset.card_pos.mpr
    ⟨x,(F.mem_oppNeighbors v x).mpr ⟨(F.mem_oppSet x).mpr ⟨i,hi⟩,e.symm⟩⟩
  by_cases hl : N.card = 1
  · exact Or.inl hl
  by_cases he : N=F.oppSet
  · exact Or.inr he
  have hlt : N.card < F.oppSet.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,he⟩)
  have h2 : N.card=2 := by omega
  have h3 : F.oppSet.card=3 := by omega
  obtain ⟨o,ho,cover⟩ := F.all_opp_present h3
  have hole : ∃ y, y∈F.oppSet ∧ y∉N := by
    apply Classical.byContradiction
    intro no
    exact he (Finset.Subset.antisymm sub (fun y hy => Classical.byContradiction
      (fun no' => no ⟨y,hy,no'⟩)))
  obtain ⟨y,hy,hyn⟩ := hole
  obtain ⟨k,ey⟩ := cover y hy
  have hNotK : ¬G.Adj v (o k) := by
    rw [ey]
    exact fun e' => hyn ((F.mem_oppNeighbors v y).mpr ⟨hy,e'⟩)
  have hAll (i : Fin 3) : G.Adj v (o i) ↔ i≠k := by
    refine ⟨fun e h => hNotK (h ▸ e),?_⟩
    intro hik
    apply Classical.byContradiction
    intro hNotI
    have oI : o i ∈ F.oppSet := (F.mem_oppSet _).mpr ⟨i,ho i⟩
    have ni : o i ∉ N := fun h => hNotI ((F.mem_oppNeighbors _ _).mp h).2
    have oK : o k ∈ F.oppSet := (F.mem_oppSet _).mpr ⟨k,ho k⟩
    have nk : o k ∉ N := fun h => hNotK ((F.mem_oppNeighbors _ _).mp h).2
    have oNe : o i ≠ o k := by
      intro he'
      have hh := (ho k).2 (frontInd i) |>.mp (he' ▸ (ho i).2 _ |>.mpr (Or.inl rfl))
      exact hik ((by decide : ∀ i k : Fin 3, frontInd i=frontInd k ∨ frontInd i=frontInd k+3 → i=k) i k hh)
    have addSub : insert (o i) (insert (o k) N) ⊆ F.oppSet :=
      Finset.insert_subset oI (Finset.insert_subset oK sub)
    have cc := Finset.card_le_card addSub
    rw [Finset.card_insert_of_notMem (by simp [oNe,ni]),Finset.card_insert_of_notMem nk] at cc
    omega
  exact (F.far_forbid_two_of_three hv o ho k hAll).elim

end Frame
end Graffiti133Hex

namespace Graffiti133Hex
namespace Frame
open SimpleGraph Graffiti133 Graffiti133NoFive Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (F : Frame G)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem far_seat_bound (hc : G.Connected) (hm : ∀ r, 2 ≤ localIndependence G r)
    {v : V} (hv : F.Far v) :
    localIndependence G v ≤ max 2 (F.oppNeighbors v).card := by
  classical
  obtain ⟨A,hA,hcard⟩ := Graffiti133Pentagon.PentagonFrame.maxLocalSet (G:=G) v
  obtain ⟨hN,hI⟩ := Graffiti133Pentagon.PentagonFrame.memLocalSet.mp hA
  have farOr (a : V) (ha : a ∈ A) :
      F.Far a ∨ a ∈ F.oppNeighbors v := by
    by_cases ht : F.Far a
    · exact Or.inl ht
    · obtain ⟨i,hi⟩ := F.far_neighbor_opp hv (hN _ ha).symm ht
      exact Or.inr ((F.mem_oppNeighbors _ _).mpr ⟨(F.mem_oppSet _).mpr ⟨i,hi⟩,hN _ ha⟩)
  rcases F.far_one_or_all hc hm hv with hOne | hAll
  · let B := A.filter F.Far
    have hb : B.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      obtain ⟨haA,haf⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbA,hbf⟩ := Finset.mem_filter.mp hb
      by_contra hne
      obtain ⟨o,i,hoi,hoa⟩ := F.far_has_opp hc hm a haf
      obtain ⟨p,j,hpj,hpb⟩ := F.far_has_opp hc hm b hbf
      have ov := F.far_P3_middle hoi haf hv hbf hoa (hN _ haA).symm (hN _ hbA) (hI _ haA _ hbA) hne
      have pv := F.far_P3_middle hpj hbf hv haf hpb (hN _ hbA).symm (hN _ haA)
        (hI _ hbA _ haA) (fun q => hne q.symm)
      have ho := (F.mem_oppNeighbors v o).mpr ⟨(F.mem_oppSet o).mpr ⟨i,hoi⟩,ov.symm⟩
      have hp := (F.mem_oppNeighbors v p).mpr ⟨(F.mem_oppSet p).mpr ⟨j,hpj⟩,pv.symm⟩
      have eq := Finset.card_le_one.mp (show (F.oppNeighbors v).card ≤ 1 by omega) o ho p hp
      have ne : v ≠ o := fun e => hv.2 (frontInd i) (e.symm ▸ (hoi.2 _).mpr (Or.inl rfl))
      exact hne (F.h4 v o a b ne (hN _ haA) hoa (hN _ hbA) (eq.symm ▸ hpb))
    have sub : A ⊆ B ∪ F.oppNeighbors v := by
      intro a ha
      exact Finset.mem_union.mpr ((farOr a ha).imp (fun h => Finset.mem_filter.mpr ⟨ha,h⟩) id)
    have hh := (Finset.card_le_card sub).trans (Finset.card_union_le B (F.oppNeighbors v))
    omega
  · have chooseSeat (a : V) (ha : a ∈ A) :
        ∃ o ∈ F.oppNeighbors v, a = o ∨ G.Adj a o := by
      rcases farOr a ha with hf | hn
      · obtain ⟨o,i,hoi,hoa⟩ := F.far_has_opp hc hm a hf
        exact ⟨o, hAll.symm ▸ (F.mem_oppSet o).mpr ⟨i,hoi⟩, Or.inr hoa.symm⟩
      · exact ⟨a,hn,Or.inl rfl⟩
    let seat (a : V) := if h : a∈A then Classical.choose (chooseSeat a h) else v
    have hs {a : V} (ha : a∈A) :
        seat a ∈ F.oppNeighbors v ∧ (a=seat a ∨ G.Adj a (seat a)) := by
      simp only [seat,dif_pos ha]
      exact Classical.choose_spec (chooseSeat a ha)
    have hinj : Set.InjOn seat (↑A : Set V) := by
      intro a ha b hb e
      rcases (hs ha).2 with ha' | ha' <;> rcases (hs hb).2 with hb' | hb'
      · exact ha'.trans (e.trans hb'.symm)
      · exfalso
        exact hI _ ha _ hb ((ha'.trans e).symm ▸ hb'.symm)
      · exfalso
        exact hI _ ha _ hb ((hb'.trans e.symm).symm ▸ ha')
      · have hsv : G.Adj v (seat a) := ((F.mem_oppNeighbors _ _).mp (hs ha).1).2
        exact F.h4 v (seat a) a b hsv.ne (hN _ ha) ha'.symm (hN _ hb) (e.symm ▸ hb'.symm)
    exact hcard ▸ (Finset.card_le_card_of_injOn seat (fun _ ha => (hs ha).1) hinj).trans (le_max_right _ _)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
noncomputable def farSet : Finset V := by
  classical exact Finset.univ.filter F.Far

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem mem_farSet (v : V) : v ∈ F.farSet ↔ F.Far v := by
  classical simp [farSet]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem far_global_budget (hc : G.Connected) (hm : ∀ r, 2 ≤ localIndependence G r) :
    (∑ r ∈ F.farSet, (localIndependence G r + (F.oppNeighbors r).card))
      ≤ 3 * F.farSet.card + 3 := by
  classical
  let K (r : V) := (F.oppNeighbors r).offDiag
  have hsub : F.farSet.biUnion K ⊆ F.oppSet.offDiag := by
    intro p hp
    obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨ha,hb,hn⟩ := Finset.mem_offDiag.mp hr
    exact Finset.mem_offDiag.mpr ⟨((F.mem_oppNeighbors _ _).mp ha).1,
      ((F.mem_oppNeighbors _ _).mp hb).1,hn⟩
  have hd : (↑F.farSet : Set V).PairwiseDisjoint K := by
    intro r _ s _ rs
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨ha,hb,hn⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨ha',hb',_⟩ := Finset.mem_offDiag.mp hq
    exact rs (F.h4 p.1 p.2 r s hn ((F.mem_oppNeighbors _ _).mp ha).2.symm
      ((F.mem_oppNeighbors _ _).mp hb).2.symm ((F.mem_oppNeighbors _ _).mp ha').2.symm
      ((F.mem_oppNeighbors _ _).mp hb').2.symm)
  have h6 : F.oppSet.offDiag.card ≤ 6 := by
    rw [Finset.offDiag_card]
    have h := F.card_oppSet
    have cases : F.oppSet.card=0 ∨ F.oppSet.card=1 ∨ F.oppSet.card=2 ∨ F.oppSet.card=3 := by omega
    rcases cases with z | z | z | z <;> rw [z] <;> decide
  have hK : (∑ r ∈ F.farSet, (K r).card) ≤ 6 := by
    rw [← Finset.card_biUnion hd]
    exact (Finset.card_le_card hsub).trans h6
  have step (r : V) (hr : r∈F.farSet) :
      2 * (localIndependence G r + (F.oppNeighbors r).card) ≤ 6 + (K r).card := by
    have hv := (F.mem_farSet r).mp hr
    have hs := F.far_seat_bound hc hm hv
    obtain ⟨x,i,hi,e⟩ := F.far_has_opp hc hm r hv
    have hp : 0 < (F.oppNeighbors r).card := Finset.card_pos.mpr
      ⟨x,(F.mem_oppNeighbors r x).mpr ⟨(F.mem_oppSet x).mpr ⟨i,hi⟩,e.symm⟩⟩
    have ht := (Finset.card_le_card (Finset.filter_subset (G.Adj r) F.oppSet)).trans F.card_oppSet
    change (F.oppNeighbors r).card ≤ 3 at ht
    dsimp [K]
    rw [Finset.offDiag_card]
    have cases : (F.oppNeighbors r).card=1 ∨ (F.oppNeighbors r).card=2 ∨
      (F.oppNeighbors r).card=3 := by omega
    rcases cases with z | z | z <;> rw [z] at hs ⊢ <;> norm_num at hs ⊢ <;> omega
  have hsum := Finset.sum_le_sum step
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul] at hsum ⊢
  omega

end Frame
end Graffiti133Hex

namespace Graffiti133Hex
namespace Frame
open SimpleGraph Graffiti133 Graffiti133NoFive Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (F : Frame G)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem exists_cycle {x : V} (hx : ¬Outside F.c x) : ∃ i, x=F.c i := by
  by_contra! h
  exact hx h

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem find_near {y : V} (hy : Outside F.c y) (hn : ¬ F.Far y) : F.Near y := by
  refine ⟨hy,?_⟩
  by_contra! h
  exact hn ⟨hy,h⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma double_seats : ∀ i j : Fin 6, ¬Cyclic i j → ¬Cyclic (i+1) j →
    j=i+3 ∨ j=i+4 := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma opp_seats : ∀ i : Fin 3, ∀ j : Fin 6,
    ¬Cyclic (frontInd i) j → ¬Cyclic (frontInd i+3) j →
    j=frontInd i ∨ j=frontInd i+3 := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma rooted_edge : ∀ i : Fin 6, Cyclic i (i+1) := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem local_double_bound {x : V} {i : Fin 6} (hx : F.Double x i) :
    localIndependence G x ≤ 3 := by
  classical
  obtain ⟨A,hA,eq⟩ := Graffiti133Pentagon.PentagonFrame.maxLocalSet (G:=G) x
  obtain ⟨hN,hI⟩ := Graffiti133Pentagon.PentagonFrame.memLocalSet.mp hA
  let T : Finset (Fin 6) := {i,i+3,i+4}
  have seat (y : V) (hy : y∈A) : ∃ j ∈ T, y=F.c j ∨ G.Adj y (F.c j) := by
    have e := hN _ hy
    by_cases out : Outside F.c y
    · have near : F.Near y := F.find_near out (fun hf => by
        obtain ⟨a,ha⟩ := F.far_edge_opposite ⟨hx.1,⟨i,(hx.2 _).mpr (Or.inl rfl)⟩⟩ hf e
        have neq : ∀ o : Fin 3, ∀ j : Fin 6,
            (j=frontInd o ∨ j=frontInd o+3) →
            ¬(j+1=frontInd o ∨ j+1=frontInd o+3) := by decide
        exact neq a i ((ha.2 _).mp ((hx.2 _).mpr (Or.inl rfl)))
          ((ha.2 _).mp ((hx.2 _).mpr (Or.inr rfl))))
      obtain ⟨j,hj⟩ := near.2
      have hj1 := fun c => F.contact_forbid hx.1 out e ((hx.2 _).mpr (Or.inl rfl)) hj c
      have hj2 := fun c => F.contact_forbid hx.1 out e ((hx.2 _).mpr (Or.inr rfl)) hj c
      rcases double_seats i j hj1 hj2 with rfl | rfl
      · exact ⟨i+3,by simp [T],Or.inr hj⟩
      · exact ⟨i+4,by simp [T],Or.inr hj⟩
    · obtain ⟨j,rfl⟩ := F.exists_cycle out
      refine ⟨i,by simp [T],?_⟩
      rcases (hx.2 j).mp e with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ((F.adj _ _).mpr (rooted_edge i)).symm
  let f (y : V) := if h : y∈A then Classical.choose (seat y h) else i
  have hs {y : V} (h : y∈A) : f y∈T ∧ (y=F.c (f y) ∨ G.Adj y (F.c (f y))) := by
    simpa only [f,dif_pos h] using Classical.choose_spec (seat y h)
  have inj : Set.InjOn f (↑A : Set V) := by
    intro y hy z hz he
    exact F.stamp_uniq (hx.1 (f y)) (hN _ hy) (hN _ hz) (hI _ hy _ hz)
      (hs hy).2 (he.symm ▸ (hs hz).2)
  have hT : T.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  exact eq ▸ (Finset.card_le_card_of_injOn f (fun _ h => (hs h).1) inj).trans hT

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
noncomputable def farNeighbors (x : V) : Finset V := by
  classical exact F.farSet.filter (G.Adj x)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem local_opp_bound {x : V} {i : Fin 3} (hx : F.Opp x i) :
    localIndependence G x ≤ 2 + (F.farNeighbors x).card := by
  classical
  obtain ⟨A,hA,eq⟩ := Graffiti133Pentagon.PentagonFrame.maxLocalSet (G:=G) x
  obtain ⟨hN,hI⟩ := Graffiti133Pentagon.PentagonFrame.memLocalSet.mp hA
  let R := F.farNeighbors x
  let B := A \ R
  let T : Finset (Fin 6) := {frontInd i,frontInd i+3}
  have seat (y : V) (hy : y∈B) : ∃ j ∈ T, y=F.c j ∨ G.Adj y (F.c j) := by
    obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hy
    have e := hN _ hy
    by_cases out : Outside F.c y
    · have near := F.find_near out (fun hf => hn (Finset.mem_filter.mpr ⟨(F.mem_farSet y).mpr hf,e⟩))
      obtain ⟨j,hj⟩ := near.2
      have hj1 := fun c => F.contact_forbid hx.1 out e ((hx.2 _).mpr (Or.inl rfl)) hj c
      have hj2 := fun c => F.contact_forbid hx.1 out e ((hx.2 _).mpr (Or.inr rfl)) hj c
      have ha := opp_seats i j hj1 hj2
      exact ⟨j,by simpa [T] using ha,Or.inr hj⟩
    · obtain ⟨j,rfl⟩ := F.exists_cycle out
      exact ⟨j,by simpa [T] using (hx.2 j).mp e,Or.inl rfl⟩
  let f (y : V) := if h : y∈B then Classical.choose (seat y h) else frontInd i
  have hs {y : V} (h : y∈B) : f y∈T ∧ (y=F.c (f y) ∨ G.Adj y (F.c (f y))) := by
    simpa only [f,dif_pos h] using Classical.choose_spec (seat y h)
  have inj : Set.InjOn f (↑B : Set V) := by
    intro y hy z hz he
    have hy' := (Finset.mem_sdiff.mp hy).1
    have hz' := (Finset.mem_sdiff.mp hz).1
    exact F.stamp_uniq (hx.1 _) (hN _ hy') (hN _ hz') (hI _ hy' _ hz')
      (hs hy).2 (he.symm ▸ (hs hz).2)
  have hT : T.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hB := (Finset.card_le_card_of_injOn f (fun _ h => (hs h).1) inj).trans hT
  have hInt := Finset.card_le_card (show A ∩ R ⊆ R from Finset.inter_subset_right)
  have hC := Finset.card_sdiff_add_card_inter A R
  change B.card + (A ∩ R).card = A.card at hC
  change localIndependence G x ≤ 2 + R.card
  omega

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
noncomputable def singleSite (i : Fin 6) : Finset V := by
  classical exact Finset.univ.filter (fun v => F.Single v i)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
noncomputable def oppSite (i : Fin 6) : Finset V := by
  classical exact F.oppSet.filter (fun v => G.Adj v (F.c i))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma oma133_HexFlattened133_cyc6_ne : ∀ i j : Fin 6, Cyclic i j → i ≠ j := by decide
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma oma133_HexFlattened133_cyc6_sites : ∀ i j : Fin 6, Cyclic i j ↔ j=i+1 ∨ j=i+5 := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem local_cycle_bound (i : Fin 6) :
    localIndependence G (F.c i) ≤ 2 + (F.singleSite i).card + (F.oppSite i).card := by
  classical
  obtain ⟨A,hA,eq⟩ := Graffiti133Pentagon.PentagonFrame.maxLocalSet (G:=G) (F.c i)
  obtain ⟨hN,hI⟩ := Graffiti133Pentagon.PentagonFrame.memLocalSet.mp hA
  let U := F.singleSite i ∪ F.oppSite i
  let B := A \ U
  let T : Finset (Fin 6) := {i+1,i+5}
  have seat (y : V) (hy : y∈B) : ∃ j, Cyclic i j ∧ (y=F.c j ∨ G.Adj y (F.c j)) := by
    obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hy
    have e := hN _ hy
    by_cases out : Outside F.c y
    · rcases F.classify (x:=y) ⟨out,i,e.symm⟩ with ⟨j,hj⟩ | ⟨j,hj⟩ | ⟨j,hj⟩
      · have h := (hj.2 i).mp e.symm
        exact (hn (Finset.mem_union_left _ (by simpa [singleSite,h] using hj))).elim
      · rcases (hj.2 i).mp e.symm with h | h
        · exact ⟨j+1,by simpa [h] using rooted_edge j,Or.inr ((hj.2 _).mpr (Or.inr rfl))⟩
        · exact ⟨j,(cyclic_symm _ _).mpr (by simpa [h] using rooted_edge j),
            Or.inr ((hj.2 _).mpr (Or.inl rfl))⟩
      · have hw := (F.mem_oppSet y).mpr ⟨j,hj⟩
        exact (hn (Finset.mem_union_right _ (by simp [oppSite,hw,e.symm]))).elim
    · obtain ⟨j,rfl⟩ := F.exists_cycle out
      exact ⟨j,(F.adj _ _).mp e,Or.inl rfl⟩
  let f (y : V) := if h : y∈B then Classical.choose (seat y h) else i
  have hs {y : V} (h : y∈B) : Cyclic i (f y) ∧ (y=F.c (f y) ∨ G.Adj y (F.c (f y))) := by
    simpa only [f,dif_pos h] using Classical.choose_spec (seat y h)
  have inT {y : V} (hy : y∈B) : f y∈T := by
    simpa [T] using (oma133_HexFlattened133_cyc6_sites _ _).mp (hs hy).1
  have inj : Set.InjOn f (↑B : Set V) := by
    intro y hy z hz he
    have hy' := (Finset.mem_sdiff.mp hy).1
    have hz' := (Finset.mem_sdiff.mp hz).1
    exact F.stamp_uniq (F.inj.ne (oma133_HexFlattened133_cyc6_ne _ _ (hs hy).1)) (hN _ hy') (hN _ hz') (hI _ hy' _ hz')
      (hs hy).2 (he.symm ▸ (hs hz).2)
  have hT : T.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hB := (Finset.card_le_card_of_injOn f (fun _ h => inT h) inj).trans hT
  have hInt := (Finset.card_le_card (show A ∩ U ⊆ U from Finset.inter_subset_right)).trans
    (Finset.card_union_le (F.singleSite i) (F.oppSite i))
  have hC := Finset.card_sdiff_add_card_inter A U
  change B.card + (A ∩ U).card = A.card at hC
  omega

end Frame
end Graffiti133Hex

namespace Graffiti133Hex
namespace Frame
open SimpleGraph Graffiti133 Graffiti133NoFive Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (F : Frame G)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
noncomputable def singleSet : Finset V := by
  classical exact Finset.univ.filter (fun x => ∃ i, F.Single x i)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
noncomputable def cycleSet : Finset V := by
  classical exact Finset.univ.image F.c

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem single_site_sum : (∑ i, (F.singleSite i).card) = F.singleSet.card := by
  classical
  have ht : ((Finset.univ : Finset (Fin 6)).biUnion F.singleSite) = F.singleSet := by
    ext x
    simp [singleSet,singleSite]
  have hd : (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint F.singleSite := by
    intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro x ha hb
    have sa : F.Single x a := by simpa [singleSite] using ha
    have sb : F.Single x b := by simpa [singleSite] using hb
    exact ne ((sb.2 a).mp ((sa.2 a).mpr rfl))
  rw [← Finset.card_biUnion hd, ht]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem opp_site_sum : (∑ i, (F.oppSite i).card) = 2 * F.oppSet.card := by
  classical
  simp only [oppSite,Finset.card_filter]
  rw [Finset.sum_comm]
  have step (x : V) (hx : x∈F.oppSet) : (∑ j : Fin 6, if G.Adj x (F.c j) then 1 else 0) = 2 := by
    obtain ⟨i,hi⟩ := (F.mem_oppSet x).mp hx
    simp_rw [hi.2]
    have aux : ∀ i : Fin 3, (∑ j : Fin 6, if j=frontInd i ∨ j=frontInd i+3 then (1:ℕ) else 0) = 2 := by decide
    exact aux i
  calc
    (∑ x ∈ F.oppSet, ∑ i : Fin 6, if G.Adj x (F.c i) then 1 else 0)
        = ∑ _x ∈ F.oppSet, 2 := Finset.sum_congr rfl step
    _ = 2 * F.oppSet.card := by simp [Nat.mul_comm]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem inc_symm :
    (∑ x ∈ F.oppSet, (F.farNeighbors x).card) =
      ∑ r ∈ F.farSet, (F.oppNeighbors r).card := by
  classical
  simp only [farNeighbors,oppNeighbors,Finset.card_filter]
  rw [Finset.sum_comm]
  simp only [G.adj_comm]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem low_hex_budget (hc : G.Connected) (hm : ∀ r, 2 ≤ localIndependence G r)
    (low : ∀ x i, F.Single x i → localIndependence G x ≤ 2) :
    (∑ x, localIndependence G x) ≤ 3 * Fintype.card V := by
  classical
  let A := F.cycleSet
  let S := F.singleSet
  let O := F.oppSet
  let R := F.farSet
  let D := Finset.univ \ (A ∪ S ∪ O ∪ R)
  have cyc (x : V) : x ∈ A ↔ ∃ i, x = F.c i := by
    constructor
    · intro h
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      exact ⟨i,hi.symm⟩
    · rintro ⟨i,rfl⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have sm (x : V) : x∈S ↔ ∃ i, F.Single x i := by simp [S,singleSet]
  have so : Disjoint S O := by
    apply Finset.disjoint_left.mpr
    intro x hs ho
    obtain ⟨i,hi⟩ := (sm x).mp hs
    obtain ⟨j,hj⟩ := (F.mem_oppSet x).mp ho
    have h1 := (hi.2 _).mp ((hj.2 _).mpr (Or.inl rfl))
    have h2 := (hi.2 _).mp ((hj.2 _).mpr (Or.inr rfl))
    exact (by decide : ∀ j : Fin 3, frontInd j ≠ frontInd j+3) j (h1.trans h2.symm)
  have aS : Disjoint A S := by
    apply Finset.disjoint_left.mpr
    intro x ha hs
    obtain ⟨i,hi⟩ := (cyc x).mp ha
    obtain ⟨j,hj⟩ := (sm x).mp hs
    exact hj.1 i hi
  have aO : Disjoint A O := by
    apply Finset.disjoint_left.mpr
    intro x ha hs
    obtain ⟨i,hi⟩ := (cyc x).mp ha
    obtain ⟨j,hj⟩ := (F.mem_oppSet x).mp hs
    exact hj.1 i hi
  have aR : Disjoint A R := by
    apply Finset.disjoint_left.mpr
    intro x ha hr
    obtain ⟨i,hi⟩ := (cyc x).mp ha
    exact ((F.mem_farSet x).mp hr).1 i hi
  have sR : Disjoint S R := by
    apply Finset.disjoint_left.mpr
    intro x hs hr
    obtain ⟨i,hi⟩ := (sm x).mp hs
    exact ((F.mem_farSet x).mp hr).2 i ((hi.2 i).mpr rfl)
  have oR : Disjoint O R := by
    apply Finset.disjoint_left.mpr
    intro x ho hr
    obtain ⟨i,hi⟩ := (F.mem_oppSet x).mp ho
    exact ((F.mem_farSet x).mp hr).2 (frontInd i) ((hi.2 _).mpr (Or.inl rfl))
  have d1 : Disjoint (A ∪ S) O := Finset.disjoint_union_left.mpr ⟨aO,so⟩
  have d2 : Disjoint (A ∪ S ∪ O) R := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨aR,sR⟩,oR⟩
  have d3 : Disjoint (A ∪ S ∪ O ∪ R) D := by
    apply Finset.disjoint_left.mpr
    exact fun x hx hd => (Finset.mem_sdiff.mp hd).2 hx
  have u : A ∪ S ∪ O ∪ R ∪ D = Finset.univ := by
    ext x
    by_cases h : x ∈ A ∪ S ∪ O ∪ R <;> simp [D,h]
  have ca : A.card=6 := by simp [A,cycleSet,Finset.card_image_of_injective _ F.inj]
  have co := F.card_oppSet
  change O.card ≤ 3 at co
  have ns : Fintype.card V = 6+S.card+O.card+R.card+D.card := by
    rw [← Finset.card_univ,←u,Finset.card_union_of_disjoint d3,Finset.card_union_of_disjoint d2,
      Finset.card_union_of_disjoint d1,Finset.card_union_of_disjoint aS,ca]
  let f := localIndependence G
  have splits : (∑ x, f x) =
      (∑ x ∈ A,f x)+(∑ x ∈ S,f x)+(∑ x ∈ O,f x)+(∑ x ∈ R,f x)+(∑ x ∈ D,f x) := by
    rw [←u,Finset.sum_union d3,Finset.sum_union d2,Finset.sum_union d1,Finset.sum_union aS]
  have bA : (∑ x∈A,f x) ≤ 12+S.card+2*O.card := by
    change (∑ x∈Finset.univ.image F.c,f x) ≤ _
    rw [Finset.sum_image (fun _ _ _ _ e => F.inj e)]
    apply (Finset.sum_le_sum (fun i _ => F.local_cycle_bound i)).trans
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      Nat.nsmul_eq_mul,single_site_sum,opp_site_sum,S,O]
    omega
  have bS : (∑ x∈S,f x) ≤ 2*S.card := by
    calc
      (∑ x ∈ S, f x) ≤ ∑ _x ∈ S, (2 : ℕ) := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨i,hi⟩ := (sm x).mp hx
        exact low x i hi
      _ = 2*S.card := by simp [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  let inc := ∑ r∈R,(F.oppNeighbors r).card
  have bO : (∑ x∈O,f x) ≤ 2*O.card+inc := by
    have h := Finset.sum_le_sum (s:=O) (fun x hx => by
      obtain ⟨i,hi⟩ := (F.mem_oppSet x).mp hx
      exact F.local_opp_bound hi)
    simpa [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm,
      inc,O,R,F.inc_symm] using h
  have bR : (∑ x∈R,f x)+inc ≤ 3*R.card+3 := by
    simpa only [Finset.sum_add_distrib] using F.far_global_budget hc hm
  have bD : (∑ x∈D,f x) ≤ 3*D.card := by
    have step (x : V) (hx : x∈D) : f x ≤ 3 := by
      have hn := (Finset.mem_sdiff.mp hx).2
      have out : Outside F.c x := fun i h => hn (by simp [(cyc x).mpr ⟨i,h⟩])
      have hf : ¬F.Far x := fun h => hn (Finset.mem_union_right _ ((F.mem_farSet x).mpr h))
      have hnear : F.Near x := by
        refine ⟨out,?_⟩
        apply Classical.byContradiction
        intro h
        exact hf ⟨out,fun i e => h ⟨i,e⟩⟩
      rcases F.classify hnear with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
      · exact (hn (by simp [(sm x).mpr ⟨i,hi⟩])).elim
      · exact F.local_double_bound hi
      · exact (hn (by simp [show x∈O from (F.mem_oppSet x).mpr ⟨i,hi⟩])).elim
    calc
      (∑ x ∈ D, f x) ≤ ∑ _x ∈ D, (3 : ℕ) := Finset.sum_le_sum step
      _ = 3*D.card := by simp [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  rw [splits,ns]
  omega

end Frame
end Graffiti133Hex

namespace Graffiti133Hex
open Frame
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private def anchorTable (a b : Fin 15) : Option (SmallCert 9) :=
  match a.val, b.val with
  | 1, 1 => some (.four 0 7 1 6)
  | 1, 2 => some (.four 0 7 1 6)
  | 1, 3 => some (.four 0 7 1 6)
  | 1, 4 => some (.four 0 7 1 6)
  | 1, 5 => some (.four 0 7 1 6)
  | 1, 7 => some (.four 0 7 1 6)
  | 1, 8 => some (.four 0 7 1 6)
  | 1, 9 => some (.four 0 7 1 6)
  | 1, 10 => some (.four 0 7 1 6)
  | 1, 13 => some (.four 0 7 1 6)
  | 1, 14 => some (.four 0 7 1 6)
  | 2, 1 => some (.four 0 8 1 6)
  | 2, 2 => some (.four 2 6 7 8)
  | 2, 4 => some (.path ![1,2,7,6,8,4,5])
  | 2, 5 => some (.four 0 8 5 6)
  | 2, 7 => some (.four 0 8 1 6)
  | 2, 8 => some (.four 2 6 7 8)
  | 2, 9 => some (.path ![1,2,7,6,8,4,5])
  | 2, 10 => some (.four 0 8 5 6)
  | 2, 13 => some (.four 0 8 1 6)
  | 2, 14 => some (.four 0 8 5 6)
  | 3, 1 => some (.four 0 8 1 6)
  | 3, 3 => some (.four 3 6 7 8)
  | 3, 5 => some (.four 0 8 5 6)
  | 3, 7 => some (.four 0 8 1 6)
  | 3, 8 => some (.four 3 6 7 8)
  | 3, 9 => some (.four 3 6 7 8)
  | 3, 10 => some (.four 0 8 5 6)
  | 3, 13 => some (.four 0 8 1 6)
  | 3, 14 => some (.four 0 8 5 6)
  | 4, 1 => some (.four 0 8 1 6)
  | 4, 2 => some (.path ![1,2,8,6,7,4,5])
  | 4, 4 => some (.four 4 6 7 8)
  | 4, 5 => some (.four 0 8 5 6)
  | 4, 7 => some (.four 0 8 1 6)
  | 4, 8 => some (.path ![1,2,8,6,7,4,5])
  | 4, 9 => some (.four 4 6 7 8)
  | 4, 10 => some (.four 0 8 5 6)
  | 4, 13 => some (.four 0 8 1 6)
  | 4, 14 => some (.four 0 8 5 6)
  | 5, 1 => some (.four 0 7 5 6)
  | 5, 2 => some (.four 0 7 5 6)
  | 5, 3 => some (.four 0 7 5 6)
  | 5, 4 => some (.four 0 7 5 6)
  | 5, 5 => some (.four 0 7 5 6)
  | 5, 7 => some (.four 0 7 5 6)
  | 5, 8 => some (.four 0 7 5 6)
  | 5, 9 => some (.four 0 7 5 6)
  | 5, 10 => some (.four 0 7 5 6)
  | 5, 13 => some (.four 0 7 5 6)
  | 5, 14 => some (.four 0 7 5 6)
  | 7, 1 => some (.four 0 7 1 6)
  | 7, 2 => some (.four 0 7 1 6)
  | 7, 3 => some (.four 0 7 1 6)
  | 7, 4 => some (.four 0 7 1 6)
  | 7, 5 => some (.four 0 7 1 6)
  | 7, 7 => some (.four 0 7 1 6)
  | 7, 8 => some (.four 0 7 1 6)
  | 7, 9 => some (.four 0 7 1 6)
  | 7, 10 => some (.four 0 7 1 6)
  | 7, 13 => some (.four 0 7 1 6)
  | 7, 14 => some (.four 0 7 1 6)
  | 8, 1 => some (.four 0 8 1 6)
  | 8, 2 => some (.four 2 6 7 8)
  | 8, 3 => some (.four 3 6 7 8)
  | 8, 4 => some (.path ![1,2,7,6,8,4,5])
  | 8, 5 => some (.four 0 8 5 6)
  | 8, 7 => some (.four 0 8 1 6)
  | 8, 8 => some (.four 2 3 7 8)
  | 8, 9 => some (.four 3 6 7 8)
  | 8, 10 => some (.four 0 8 5 6)
  | 8, 13 => some (.four 0 8 1 6)
  | 8, 14 => some (.four 0 8 5 6)
  | 9, 1 => some (.four 0 8 1 6)
  | 9, 2 => some (.path ![1,2,8,6,7,4,5])
  | 9, 3 => some (.four 3 6 7 8)
  | 9, 4 => some (.four 4 6 7 8)
  | 9, 5 => some (.four 0 8 5 6)
  | 9, 7 => some (.four 0 8 1 6)
  | 9, 8 => some (.four 3 6 7 8)
  | 9, 9 => some (.four 3 4 7 8)
  | 9, 10 => some (.four 0 8 5 6)
  | 9, 13 => some (.four 0 8 1 6)
  | 9, 14 => some (.four 0 8 5 6)
  | 10, 1 => some (.four 0 7 5 6)
  | 10, 2 => some (.four 0 7 5 6)
  | 10, 3 => some (.four 0 7 5 6)
  | 10, 4 => some (.four 0 7 5 6)
  | 10, 5 => some (.four 0 7 5 6)
  | 10, 7 => some (.four 0 7 5 6)
  | 10, 8 => some (.four 0 7 5 6)
  | 10, 9 => some (.four 0 7 5 6)
  | 10, 10 => some (.four 0 7 5 6)
  | 10, 13 => some (.four 0 7 5 6)
  | 10, 14 => some (.four 0 7 5 6)
  | 13, 1 => some (.four 0 7 1 6)
  | 13, 2 => some (.four 0 7 1 6)
  | 13, 3 => some (.four 0 7 1 6)
  | 13, 4 => some (.four 0 7 1 6)
  | 13, 5 => some (.four 0 7 1 6)
  | 13, 7 => some (.four 0 7 1 6)
  | 13, 8 => some (.four 0 7 1 6)
  | 13, 9 => some (.four 0 7 1 6)
  | 13, 10 => some (.four 0 7 1 6)
  | 13, 13 => some (.four 0 7 1 6)
  | 13, 14 => some (.four 0 7 1 6)
  | 14, 1 => some (.four 0 7 5 6)
  | 14, 2 => some (.four 0 7 5 6)
  | 14, 3 => some (.four 0 7 5 6)
  | 14, 4 => some (.four 0 7 5 6)
  | 14, 5 => some (.four 0 7 5 6)
  | 14, 7 => some (.four 0 7 5 6)
  | 14, 8 => some (.four 0 7 5 6)
  | 14, 9 => some (.four 0 7 5 6)
  | 14, 10 => some (.four 0 7 5 6)
  | 14, 13 => some (.four 0 7 5 6)
  | 14, 14 => some (.four 0 7 5 6)
  | _, _ => none
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private def extraTable (a : Fin 15) (b : Fin 8) : Option (SmallCert 10) :=
  match a.val, b.val with
  | 0, 0 => some (.path ![4,3,2,7,6,0,9])
  | 0, 1 => some (.path ![5,4,3,2,7,6,9])
  | 0, 2 => some (.four 0 7 6 9)
  | 0, 3 => some (.four 0 7 6 9)
  | 0, 4 => some (.four 0 8 6 9)
  | 0, 5 => some (.four 0 8 6 9)
  | 0, 6 => some (.four 0 7 6 9)
  | 0, 7 => some (.four 0 7 6 9)
  | 1, 0 => some (.path ![4,3,8,6,0,1,9])
  | 1, 1 => some (.four 0 9 1 6)
  | 1, 2 => some (.four 1 7 2 9)
  | 1, 3 => some (.four 0 9 1 6)
  | 1, 5 => some (.four 0 9 1 6)
  | 1, 6 => some (.four 1 7 2 9)
  | 1, 7 => some (.four 0 9 1 6)
  | 2, 0 => some (.path ![4,5,0,6,7,2,9])
  | 2, 1 => some (.four 2 6 7 9)
  | 2, 2 => some (.path ![3,4,5,0,6,7,9])
  | 2, 3 => some (.four 2 6 7 9)
  | 2, 4 => some (.four 2 8 3 9)
  | 2, 5 => some (.four 2 6 7 9)
  | 2, 6 => some (.four 2 8 3 9)
  | 2, 7 => some (.four 2 6 7 9)
  | 3, 0 => some (.path ![5,0,6,7,2,3,9])
  | 3, 1 => some (.four 3 6 8 9)
  | 3, 2 => some (.four 2 9 3 7)
  | 3, 3 => some (.four 2 9 3 7)
  | 3, 4 => some (.path ![5,0,6,7,2,3,9])
  | 3, 5 => some (.four 3 6 8 9)
  | 3, 6 => some (.four 2 9 3 7)
  | 3, 7 => some (.four 2 9 3 7)
  | 4, 0 => some (.path ![0,6,7,2,3,4,9])
  | 4, 1 => some (.path ![1,2,7,6,9,4,5])
  | 4, 2 => some (.path ![1,0,6,7,9,4,3])
  | 4, 4 => some (.four 3 9 4 8)
  | 4, 5 => some (.four 3 9 4 8)
  | 4, 6 => some (.four 3 9 4 8)
  | 4, 7 => some (.four 3 9 4 8)
  | 5, 0 => some (.path ![2,3,8,6,0,5,9])
  | 5, 1 => some (.four 0 9 5 6)
  | 5, 2 => some (.path ![0,5,9,7,2,3,8])
  | 5, 3 => some (.four 0 9 5 6)
  | 5, 4 => some (.path ![0,5,9,8,3,2,7])
  | 5, 5 => some (.four 0 9 5 6)
  | 5, 6 => some (.four 6 9 7 8)
  | 5, 7 => some (.four 0 9 5 6)
  | 6, 0 => some (.path ![4,3,2,7,6,0,9])
  | 6, 1 => some (.four 0 9 1 6)
  | 6, 2 => some (.four 0 7 6 9)
  | 6, 3 => some (.four 0 7 6 9)
  | 6, 4 => some (.four 0 8 6 9)
  | 6, 5 => some (.four 0 8 6 9)
  | 6, 6 => some (.four 0 7 6 9)
  | 6, 7 => some (.four 0 7 6 9)
  | 7, 0 => some (.path ![4,3,8,6,0,1,9])
  | 7, 1 => some (.four 0 9 1 6)
  | 7, 2 => some (.four 1 7 2 9)
  | 7, 3 => some (.four 0 9 1 6)
  | 7, 4 => some (.four 2 8 3 9)
  | 7, 5 => some (.four 0 9 1 6)
  | 7, 6 => some (.four 1 7 2 9)
  | 7, 7 => some (.four 0 9 1 6)
  | 8, 0 => some (.path ![4,5,0,6,7,2,9])
  | 8, 1 => some (.four 2 6 7 9)
  | 8, 2 => some (.four 2 9 3 7)
  | 8, 3 => some (.four 2 6 7 9)
  | 8, 4 => some (.four 2 8 3 9)
  | 8, 5 => some (.four 2 6 7 9)
  | 8, 6 => some (.four 2 8 3 9)
  | 8, 7 => some (.four 2 6 7 9)
  | 9, 0 => some (.path ![2,7,6,0,5,4,9])
  | 9, 1 => some (.four 3 6 8 9)
  | 9, 2 => some (.four 2 9 3 7)
  | 9, 3 => some (.four 2 9 3 7)
  | 9, 4 => some (.four 3 9 4 8)
  | 9, 5 => some (.four 3 6 8 9)
  | 9, 6 => some (.four 2 9 3 7)
  | 9, 7 => some (.four 2 9 3 7)
  | 10, 0 => some (.path ![0,6,7,2,3,4,9])
  | 10, 1 => some (.four 0 9 5 6)
  | 10, 2 => some (.path ![0,5,9,7,2,3,8])
  | 10, 3 => some (.four 0 9 5 6)
  | 10, 4 => some (.four 3 9 4 8)
  | 10, 5 => some (.four 0 9 5 6)
  | 10, 6 => some (.four 3 9 4 8)
  | 10, 7 => some (.four 0 9 5 6)
  | 11, 0 => some (.path ![4,3,2,7,6,0,9])
  | 11, 1 => some (.four 0 9 5 6)
  | 11, 2 => some (.four 0 7 6 9)
  | 11, 3 => some (.four 0 7 6 9)
  | 11, 4 => some (.four 0 8 6 9)
  | 11, 5 => some (.four 0 8 6 9)
  | 11, 6 => some (.four 0 7 6 9)
  | 11, 7 => some (.four 0 7 6 9)
  | 12, 1 => some (.four 3 6 8 9)
  | 12, 2 => some (.four 0 7 6 9)
  | 12, 3 => some (.four 0 7 6 9)
  | 12, 4 => some (.four 0 8 6 9)
  | 12, 5 => some (.four 0 8 6 9)
  | 12, 6 => some (.four 0 7 6 9)
  | 12, 7 => some (.four 0 7 6 9)
  | 13, 0 => some (.path ![0,6,7,2,3,4,9])
  | 13, 1 => some (.four 0 9 1 6)
  | 13, 2 => some (.four 1 7 2 9)
  | 13, 3 => some (.four 0 9 1 6)
  | 13, 4 => some (.four 3 9 4 8)
  | 13, 5 => some (.four 0 9 1 6)
  | 13, 6 => some (.four 1 7 2 9)
  | 13, 7 => some (.four 0 9 1 6)
  | 14, 0 => some (.path ![4,5,9,2,7,6,8])
  | 14, 1 => some (.four 0 9 5 6)
  | 14, 3 => some (.four 0 9 5 6)
  | 14, 4 => some (.four 2 8 3 9)
  | 14, 5 => some (.four 0 9 5 6)
  | 14, 6 => some (.four 2 8 3 9)
  | 14, 7 => some (.four 0 9 5 6)
  | _, _ => none
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def CertCheck {n : ℕ} (R : Fin n → Fin n → Prop) : Option (SmallCert n) → Prop
| none => False
| some c => CertTrue R c

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
noncomputable instance {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (c : Option (SmallCert n)) :
    Decidable (CertCheck R c) := by
  cases c <;> unfold CertCheck <;> infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem certCheck_elim {n : ℕ} {R : Fin n → Fin n → Prop} {C : Option (SmallCert n)}
    (h : CertCheck R C) : ∃ c, CertTrue R c := by
  cases C with
  | none => exact h.elim
  | some c => exact ⟨c,h⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
noncomputable def anchorB (a b : Fin 15) : Fin 3 → Fin 6 → Bool :=
  fun i => contactsB (![0,a,b] i)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def anchorE (i j : Fin 3) : Bool := decide
  ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem anchor_cert (a b : Fin 15) :
    contactsB a 0 = false → contactsB b 0 = false →
    ((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)) ∨
      CertCheck (SmallRel (anchorB a b) anchorE) (anchorTable a b) := by
  revert a b
  decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
noncomputable def extraB (a : Fin 15) : Fin 4 → Fin 6 → Bool :=
  fun i => contactsB (![0,2,3,a] i)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def extraE (mask : Fin 8) (i j : Fin 4) : Bool :=
  if i.val < 3 then
    if j.val < 3 then decide ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0))
    else mask.val.testBit i.val
  else if j.val < 3 then mask.val.testBit j.val else false

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem extra_cert (a : Fin 15) (b : Fin 8) :
    ((a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 3) ∨ (a = 12 ∧ b = 0) ∨ (a = 14 ∧ b = 2)) ∨
      CertCheck (SmallRel (extraB a) (extraE b)) (extraTable a b) := by
  revert a b
  decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def optionProfiles (i : Fin 4) : Fin 15 := ![1,4,12,14] i
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def optionMasks (i : Fin 4) : Fin 8 := ![4,3,0,2] i

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
noncomputable def doubleExtraB (a b : Fin 4) : Fin 5 → Fin 6 → Bool :=
  fun i => contactsB (![0,2,3,optionProfiles a,optionProfiles b] i)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def doubleExtraE (a b : Fin 4) (edge : Bool) (i j : Fin 5) : Bool :=
  if i.val < 3 then
    if j.val < 3 then decide ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0))
    else (optionMasks (if j.val = 3 then a else b)).val.testBit i.val
  else if j.val < 3 then (optionMasks (if i.val = 3 then a else b)).val.testBit j.val
  else if i=j then false else edge

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private def doubleTable (a b : Fin 4) (e : Bool) : Option (SmallCert 11) :=
  match a.val, b.val, e with
  | 0, 1, false => some (.path ![0,1,9,8,3,4,10])
  | 0, 1, true => some (.four 6 9 8 10)
  | 0, 2, true => some (.four 0 9 1 10)
  | 0, 3, false => some (.path ![0,5,10,2,3,8,9])
  | 0, 3, true => some (.four 1 10 2 9)
  | 1, 2, false => some (.path ![1,0,10,3,4,9,7])
  | 1, 2, true => some (.four 0 9 6 10)
  | 1, 3, false => some (.path ![0,6,9,4,3,2,10])
  | 1, 3, true => some (.four 2 9 7 10)
  | 2, 3, false => some (.path ![4,3,9,0,6,7,10])
  | 2, 3, true => some (.four 0 10 5 9)
  | _, _, _ => none

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem double_extra_cert (a b : Fin 4) (e : Bool) : a < b →
    (a = 0 ∧ b = 2 ∧ e = false) ∨
    CertCheck (SmallRel (doubleExtraB a b) (doubleExtraE a b e)) (doubleTable a b e) := by
  revert a b e
  decide
end Graffiti133Hex

namespace Graffiti133Hex
namespace Frame
open SimpleGraph Graffiti133 Graffiti133NoFive Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (F : Frame G)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private def relabelIndex (a : Fin 6) (rev : Bool) (j : Fin 6) :=
  if rev then a-j else a+j

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private lemma relabelIndex_inj (a : Fin 6) (rev : Bool) : Function.Injective (relabelIndex a rev) := by
  intro i j
  have h : ∀ a rev (i j : Fin 6), relabelIndex a rev i = relabelIndex a rev j → i=j := by decide
  exact h a rev i j

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private lemma relabelIndex_adj : ∀ a rev (i j : Fin 6),
    Cyclic (relabelIndex a rev i) (relabelIndex a rev j) ↔ Cyclic i j := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
def relabel (a : Fin 6) (rev : Bool) : Frame G where
  c := F.c ∘ relabelIndex a rev
  inj := F.inj.comp (relabelIndex_inj a rev)
  adj i j := (F.adj _ _).trans (relabelIndex_adj a rev i j)
  h4 := F.h4
  no7 := F.no7

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private lemma stay_out {x : V} (hx : Outside F.c x) (a : Fin 6) (rev : Bool) :
    Outside (F.relabel a rev).c x := fun _ => hx _

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private lemma change_single {x : V} {i : Fin 6} (hx : F.Single x (relabelIndex a rev i)) :
    (F.relabel a rev).Single x i := by
  refine ⟨F.stay_out hx.1 a rev,fun j => ?_⟩
  change G.Adj x (F.c (relabelIndex a rev j)) ↔ _
  rw [hx.2]
  exact ⟨fun e => relabelIndex_inj a rev e,congrArg _⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private lemma profile_one (a : Fin 6) :
    ∀ j : Fin 6, contactsB ⟨a.val,by omega⟩ j=true ↔ j=a := by
  intro j
  simp [contactsB,contact,a.isLt]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private lemma anchor_patterns {x y z : V} (hx : F.Single x 0)
    (hy : F.Near y) (hz : F.Near z)
    (exy : G.Adj x y) (exz : G.Adj x z) (eyz : ¬G.Adj y z) (nyz : y ≠ z)
    (cy : ¬G.Adj y (F.c 0)) (cz : ¬G.Adj z (F.c 0)) :
    (F.Single y 2 ∧ F.Single z 3) ∨ (F.Single y 3 ∧ F.Single z 2) ∨
    (F.Single y 3 ∧ F.Single z 4) ∨ (F.Single y 4 ∧ F.Single z 3) := by
  classical
  obtain ⟨a,ha⟩ := F.profile_exists hy
  obtain ⟨b,hb⟩ := F.profile_exists hz
  have ac : contactsB a 0=false := Bool.eq_false_iff.mpr (fun e => cy ((ha _).mp e))
  have bc : contactsB b 0=false := Bool.eq_false_iff.mpr (fun e => cz ((hb _).mp e))
  rcases anchor_cert a b ac bc with ok | bad
  · have H (a : Fin 15) (u : V) (hu : Outside F.c u)
        (h : ∀ j, contactsB a j=true ↔ G.Adj u (F.c j)) (i : Fin 6) (eq : a.val=i.val) :
        F.Single u i := by
      refine ⟨hu,fun j => (h j).symm.trans ?_⟩
      have tt : a = ⟨i.val,by omega⟩ := Fin.ext eq
      exact tt.symm ▸ profile_one i j
    rcases ok with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨H 2 y hy.1 ha 2 rfl,H 3 z hz.1 hb 3 rfl⟩
    · exact Or.inr (Or.inl ⟨H 3 y hy.1 ha 3 rfl,H 2 z hz.1 hb 2 rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨H 3 y hy.1 ha 3 rfl,H 4 z hz.1 hb 4 rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨H 4 y hy.1 ha 4 rfl,H 3 z hz.1 hb 3 rfl⟩))
  · obtain ⟨cert,hcert⟩ := certCheck_elim bad
    let e : Fin 3 → V := ![x,y,z]
    have ei : Function.Injective e := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [e,exy.ne,Ne.symm exy.ne,exz.ne,Ne.symm exz.ne,nyz,Ne.symm nyz] at h ⊢
    have off (i : Fin 3) : Outside F.c (e i) := by
      fin_cases i
      · exact hx.1
      · exact hy.1
      · exact hz.1
    have hB (i : Fin 3) (j : Fin 6) : anchorB a b i j=true ↔ G.Adj (e i) (F.c j) := by
      fin_cases i
      · simpa [anchorB,e] using (profile_one 0 j).trans ((hx.2 j).symm)
      · simpa [anchorB,e] using ha j
      · simpa [anchorB,e] using hb j
    have hE (i j : Fin 3) : anchorE i j=true ↔ G.Adj (e i) (e j) := by
      fin_cases i <;> fin_cases j <;>
        simp [anchorE,e,G.loopless.irrefl,exy,exy.symm,exz,exz.symm,eyz,show ¬G.Adj z y from fun h => eyz h.symm]
    exact (F.reject_small e ei off hB hE cert hcert).elim

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private theorem high_neighbors {x : V} (high : 3 ≤ localIndependence G x)
    {i : Fin 6} (hx : F.Single x i) :
    ∃ y z, y ≠ z ∧ G.Adj x y ∧ G.Adj x z ∧ ¬G.Adj y z ∧
      F.Near y ∧ F.Near z ∧ ¬G.Adj y (F.c i) ∧ ¬G.Adj z (F.c i) := by
  classical
  obtain ⟨A,hA,eq⟩ := Graffiti133Pentagon.PentagonFrame.maxLocalSet (G:=G) x
  obtain ⟨hN,hI⟩ := Graffiti133Pentagon.PentagonFrame.memLocalSet.mp hA
  let B := A.filter (fun w => w=F.c i ∨ G.Adj w (F.c i))
  have cb : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,ha'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
    exact F.stamp_uniq (hx.1 i) (hN _ ha) (hN _ hb) (hI _ ha _ hb) ha' hb'
  let C := A \ B
  have Bsub : B ⊆ A := Finset.filter_subset _ _
  have sum := Finset.card_sdiff_add_card_eq_card Bsub
  have c2 : 1 < C.card := by
    change C.card+B.card=A.card at sum
    omega
  obtain ⟨y,hy,z,hz,yz⟩ := Finset.one_lt_card.mp c2
  have eY := hN y (Finset.mem_sdiff.mp hy).1
  have eZ := hN z (Finset.mem_sdiff.mp hz).1
  have nch (u : V) (hu : u∈C) : u ≠ F.c i ∧ ¬G.Adj u (F.c i) := by
    obtain ⟨hu,hb⟩ := Finset.mem_sdiff.mp hu
    exact ⟨fun h => hb (Finset.mem_filter.mpr ⟨hu,Or.inl h⟩),
      fun h => hb (Finset.mem_filter.mpr ⟨hu,Or.inr h⟩)⟩
  have near (u : V) (hu : u∈C) : F.Near u := by
    have e := hN u (Finset.mem_sdiff.mp hu).1
    have out : Outside F.c u := by
      intro j he
      have h := (hx.2 j).mp (he ▸ e)
      exact (nch u hu).1 (he.trans (congrArg F.c h))
    refine ⟨out,?_⟩
    apply Classical.byContradiction
    intro bad
    have fu : F.Far u := ⟨out,fun j h => bad ⟨j,h⟩⟩
    obtain ⟨j,hj⟩ := F.far_edge_opposite ⟨hx.1,⟨i,(hx.2 _).mpr rfl⟩⟩ fu e
    have e1 := (hx.2 _).mp ((hj.2 (frontInd j)).mpr (Or.inl rfl))
    have e2 := (hx.2 _).mp ((hj.2 (frontInd j+3)).mpr (Or.inr rfl))
    exact (by decide : ∀ j : Fin 3, frontInd j ≠ frontInd j+3) j (e1.trans e2.symm)
  exact ⟨y,z,yz,eY,eZ,hI _ (Finset.mem_sdiff.mp hy).1 _ (Finset.mem_sdiff.mp hz).1,
    near y hy,near z hz,(nch y hy).2,(nch z hz).2⟩

structure Anchor (F : Frame G) where
  x : V
  y : V
  z : V
  sx : F.Single x 0
  sy : F.Single y 2
  sz : F.Single z 3
  xy : G.Adj x y
  xz : G.Adj x z
  yz : ¬G.Adj y z
  nd : y ≠ z

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem high_has_anchor {x : V} {i : Fin 6} (hx : F.Single x i)
    (hhigh : 3 ≤ localIndependence G x) : ∃ H : Frame G, Nonempty (Anchor H) := by
  let H := F.relabel i false
  have h0 : relabelIndex i false 0=i := by simp [relabelIndex]
  have hx' : H.Single x 0 := F.change_single (h0.symm ▸ hx)
  obtain ⟨y,z,nes,ex,ez,eyz,hy,hz,cy,cz⟩ := H.high_neighbors hhigh hx'
  rcases H.anchor_patterns hx' hy hz ex ez eyz nes cy cz with t | t | t | t
  · exact ⟨H,⟨⟨x,y,z,hx',t.1,t.2,ex,ez,eyz,nes⟩⟩⟩
  · exact ⟨H,⟨⟨x,z,y,hx',t.2,t.1,ez,ex,fun e => eyz e.symm,nes.symm⟩⟩⟩
  · exact ⟨H.relabel 0 true,⟨⟨x,z,y,H.change_single hx',H.change_single t.2,
      H.change_single t.1,ez,ex,fun e => eyz e.symm,nes.symm⟩⟩⟩
  · exact ⟨H.relabel 0 true,⟨⟨x,y,z,H.change_single hx',H.change_single t.1,
      H.change_single t.2,ex,ez,eyz,nes⟩⟩⟩

end Frame
end Graffiti133Hex

namespace Graffiti133Hex
namespace Frame
open SimpleGraph Graffiti133 Graffiti133NoFive Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {F : Frame G}

namespace Anchor
variable (A : Anchor F)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
def station (i : Fin 3) : V := ![A.x,A.y,A.z] i

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
lemma station_inj : Function.Injective A.station := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp [station,A.xy.ne,Ne.symm A.xy.ne,A.xz.ne,Ne.symm A.xz.ne,A.nd,Ne.symm A.nd] at h ⊢

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
lemma station_out (i : Fin 3) : Outside F.c (A.station i) := by
  fin_cases i
  · exact A.sx.1
  · exact A.sy.1
  · exact A.sz.1

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
lemma station_profile (i : Fin 3) (j : Fin 6) :
    anchorB 2 3 i j=true ↔ G.Adj (A.station i) (F.c j) := by
  fin_cases i
  · exact (by
      simp [station,anchorB,contactsB,contact,A.sx.2,show (0:Fin 15).val<6 by decide])
  · exact (by
      simp [station,anchorB,contactsB,contact,A.sy.2,show (2:Fin 15).val<6 by decide])
  · exact (by
      simp [station,anchorB,contactsB,contact,A.sz.2,show (3:Fin 15).val<6 by decide])

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
lemma station_edges (i j : Fin 3) :
    anchorE i j=true ↔ G.Adj (A.station i) (A.station j) := by
  fin_cases i <;> fin_cases j <;>
    simp [station,anchorE,G.loopless.irrefl,A.xy,A.xy.symm,A.xz,A.xz.symm,A.yz,
      show ¬G.Adj A.z A.y from fun h => A.yz h.symm]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
def Extra (v : V) (i : Fin 4) : Prop :=
  (∀ j, contactsB (optionProfiles i) j=true ↔ G.Adj v (F.c j)) ∧
  (∀ j : Fin 3, (optionMasks i).val.testBit j.val=true ↔ G.Adj v (A.station j))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private def mask3 (c : Fin 3 → Bool) : Fin 8 :=
  ⟨(if c 0 then 1 else 0)+(if c 1 then 2 else 0)+(if c 2 then 4 else 0),by split <;> split <;> split <;> decide⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private lemma mask3_spec : ∀ (c : Fin 3 → Bool) (i : Fin 3),
    (mask3 c).val.testBit i.val = c i := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem extra_classify {v : V} (hv : F.Near v) (nv : ∀ i, v ≠ A.station i) :
    ∃ i, A.Extra v i := by
  classical
  obtain ⟨t,ht⟩ := F.profile_exists hv
  let c : Fin 3 → Bool := fun i => decide (G.Adj v (A.station i))
  let b := mask3 c
  have bm (i : Fin 3) : b.val.testBit i.val=true ↔ G.Adj v (A.station i) := by
    rw [mask3_spec c i]
    simp [c]
  rcases extra_cert t b with ok | bad
  · have form (i : Fin 4) (hp : optionProfiles i=t) (hm : optionMasks i=b) : A.Extra v i :=
      ⟨fun j => hp.symm ▸ ht j,fun j => hm.symm ▸ bm j⟩
    rcases ok with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨0,form 0 h1.symm h2.symm⟩
    · exact ⟨1,form 1 h1.symm h2.symm⟩
    · exact ⟨2,form 2 h1.symm h2.symm⟩
    · exact ⟨3,form 3 h1.symm h2.symm⟩
  · obtain ⟨cert,hcert⟩ := certCheck_elim bad
    let e : Fin 4 → V := ![A.x,A.y,A.z,v]
    have nX : v ≠ A.x := nv 0
    have nY : v ≠ A.y := nv 1
    have nZ : v ≠ A.z := nv 2
    have ei : Function.Injective e := by
      intro i j h
      fin_cases i <;> fin_cases j <;>
        simp [e,A.xy.ne,Ne.symm A.xy.ne,A.xz.ne,Ne.symm A.xz.ne,A.nd,Ne.symm A.nd,
          nX,Ne.symm nX,nY,Ne.symm nY,nZ,Ne.symm nZ] at h ⊢
    have hO (i : Fin 4) : Outside F.c (e i) := by
      fin_cases i
      · exact A.sx.1
      · exact A.sy.1
      · exact A.sz.1
      · exact hv.1
    have hB (i : Fin 4) (j : Fin 6) : extraB t i j=true ↔ G.Adj (e i) (F.c j) := by
      fin_cases i
      · exact A.station_profile 0 j
      · exact A.station_profile 1 j
      · exact A.station_profile 2 j
      · simpa [extraB,e] using ht j
    have hE (i j : Fin 4) : extraE b i j=true ↔ G.Adj (e i) (e j) := by
      have mb (i : Fin 3) := bm i
      fin_cases i <;> fin_cases j <;>
        first | exact mb 0 | exact mb 1 | exact mb 2 |
          (first | exact (mb 0).trans ⟨fun h => h.symm, fun h => h.symm⟩ | exact (mb 1).trans ⟨fun h => h.symm, fun h => h.symm⟩ |
            exact (mb 2).trans ⟨fun h => h.symm, fun h => h.symm⟩) |
          (simp [extraE,e,G.loopless.irrefl,A.xy,A.xy.symm,A.xz,A.xz.symm,A.yz,
            show ¬G.Adj A.z A.y from fun h => A.yz h.symm])
    exact (F.reject_small e ei hO hB hE cert hcert).elim

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem extra_unique {v w : V} (i : Fin 4) (hv : A.Extra v i) (hw : A.Extra w i) : v=w := by
  have hs : ∀ i : Fin 4,
      (∃ j k : Fin 6, j≠k ∧ contactsB (optionProfiles i) j=true ∧ contactsB (optionProfiles i) k=true) ∨
      ∃ j : Fin 6, ∃ a : Fin 3, contactsB (optionProfiles i) j=true ∧
        (optionMasks i).val.testBit a.val=true := by decide
  rcases hs i with ⟨j,k,n,hj,hk⟩ | ⟨j,a,hj,ha⟩
  · exact F.h4 (F.c j) (F.c k) v w (F.inj.ne n) ((hv.1 _).mp hj).symm
      ((hv.1 _).mp hk).symm ((hw.1 _).mp hj).symm ((hw.1 _).mp hk).symm
  · exact F.h4 (F.c j) (A.station a) v w (Ne.symm (A.station_out a j))
      ((hv.1 _).mp hj).symm ((hv.2 _).mp ha).symm
      ((hw.1 _).mp hj).symm ((hw.2 _).mp ha).symm

end Anchor
end Frame
end Graffiti133Hex

namespace Graffiti133Hex
namespace Frame
open SimpleGraph Graffiti133 Graffiti133NoFive Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {F : Frame G}

namespace Anchor
variable (A : Anchor F)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem extra_pair {v w : V} {a b : Fin 4}
    (ha : A.Extra v a) (hb : A.Extra w b) (hab : a < b)
    (hv : Outside F.c v) (hw : Outside F.c w)
    (nv : ∀ i, v ≠ A.station i) (nw : ∀ i, w ≠ A.station i) :
    a = 0 ∧ b = 2 ∧ ¬ G.Adj v w := by
  classical
  let p : Bool := decide (G.Adj v w)
  have hp : p=true ↔ G.Adj v w := by simp [p]
  rcases double_extra_cert a b p hab with approved | bad
  · exact ⟨approved.1,approved.2.1,fun e => by simp [approved.2.2] at hp; exact hp e⟩
  · obtain ⟨cert,hcert⟩ := certCheck_elim bad
    have nV : v ≠ w := by
      intro eq
      have h : ∀ j, contactsB (optionProfiles a) j = contactsB (optionProfiles b) j := by
        intro j
        exact Bool.eq_iff_iff.mpr ((ha.1 j).trans (eq.symm ▸ (hb.1 j).symm))
      have distinct : ∀ a b : Fin 4, a < b →
          ¬(∀ j, contactsB (optionProfiles a) j = contactsB (optionProfiles b) j) := by decide
      exact distinct a b hab h
    let e : Fin 5 → V := ![A.x,A.y,A.z,v,w]
    have nX : v ≠ A.x := nv 0
    have nY : v ≠ A.y := nv 1
    have nZ : v ≠ A.z := nv 2
    have nX' : w ≠ A.x := nw 0
    have nY' : w ≠ A.y := nw 1
    have nZ' : w ≠ A.z := nw 2
    have hI : Function.Injective e := by
      intro i j h
      fin_cases i <;> fin_cases j <;>
        simp [e,A.xy.ne,Ne.symm A.xy.ne,A.xz.ne,Ne.symm A.xz.ne,A.nd,Ne.symm A.nd,
          nX,Ne.symm nX,nY,Ne.symm nY,nZ,Ne.symm nZ,
          nX',Ne.symm nX',nY',Ne.symm nY',nZ',Ne.symm nZ',nV,Ne.symm nV] at h ⊢
    have hO (i : Fin 5) : Outside F.c (e i) := by
      fin_cases i
      · exact A.sx.1
      · exact A.sy.1
      · exact A.sz.1
      · exact hv
      · exact hw
    have hB (i : Fin 5) (j : Fin 6) : doubleExtraB a b i j=true ↔ G.Adj (e i) (F.c j) := by
      fin_cases i
      · simpa [doubleExtraB,e,anchorB,station] using A.station_profile 0 j
      · simpa [doubleExtraB,e,anchorB,station] using A.station_profile 1 j
      · simpa [doubleExtraB,e,anchorB,station] using A.station_profile 2 j
      · simpa [doubleExtraB,e] using ha.1 j
      · simpa [doubleExtraB,e] using hb.1 j
    have hE (i j : Fin 5) : doubleExtraE a b p i j=true ↔ G.Adj (e i) (e j) := by
      have pb (i : Fin 3) := hb.2 i
      have pa (i : Fin 3) := ha.2 i
      fin_cases i <;> fin_cases j <;>
        first | exact pa 0 | exact pa 1 | exact pa 2 |
          exact pb 0 | exact pb 1 | exact pb 2 | exact hp | exact (show p = true ↔ G.Adj w v from ⟨fun h => (hp.mp h).symm,fun h => hp.mpr h.symm⟩) |
          (first | exact (pa 0).trans ⟨fun h => h.symm, fun h => h.symm⟩ | exact (pa 1).trans ⟨fun h => h.symm, fun h => h.symm⟩ |
            exact (pa 2).trans ⟨fun h => h.symm, fun h => h.symm⟩ | exact (pb 0).trans ⟨fun h => h.symm, fun h => h.symm⟩ |
            exact (pb 1).trans ⟨fun h => h.symm, fun h => h.symm⟩ | exact (pb 2).trans ⟨fun h => h.symm, fun h => h.symm⟩ |
            exact (hp).trans ⟨fun h => h.symm, fun h => h.symm⟩) |
          (simp [doubleExtraE,e,G.loopless.irrefl,A.xy,A.xy.symm,A.xz,A.xz.symm,A.yz,
            show ¬G.Adj A.z A.y from fun h => A.yz h.symm])
    exact (F.reject_small e hI hO hB hE cert hcert).elim

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private noncomputable def farModelB (i : Fin 5) : Fin 6 → Bool :=
  if i=4 then fun _ => false else contactsB (![0,2,3,14,0] i)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private def farModelE (i j : Fin 5) : Bool := decide
  ((i=0 ∧ (j=1 ∨ j=2)) ∨ (j=0 ∧ (i=1 ∨ i=2)) ∨
   (i=1 ∧ j=3) ∨ (i=3 ∧ j=1) ∨ (i=3 ∧ j=4) ∨ (i=4 ∧ j=3))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
private lemma far_model_cert :
    CertTrue (SmallRel farModelB farModelE) (.path ![0,6,8,3,2,9,10]) := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem no_far_extra_three {v r : V} (hv : A.Extra v 3) (ho : Outside F.c v)
    (nv : ∀ i, v ≠ A.station i) (hr : F.Far r) (ev : G.Adj v r) : False := by
  classical
  let e : Fin 5 → V := ![A.x,A.y,A.z,v,r]
  have nX : v ≠ A.x := nv 0
  have nY : v ≠ A.y := nv 1
  have nZ : v ≠ A.z := nv 2
  have rX : r ≠ A.x := fun he => hr.2 0 (he.symm ▸ (A.sx.2 0).mpr rfl)
  have rY : r ≠ A.y := fun he => hr.2 2 (he.symm ▸ (A.sy.2 2).mpr rfl)
  have rZ : r ≠ A.z := fun he => hr.2 3 (he.symm ▸ (A.sz.2 3).mpr rfl)
  have rx : ¬G.Adj A.x r := by
    intro he
    obtain ⟨k,hk⟩ := F.far_edge_opposite ⟨A.sx.1,⟨0,(A.sx.2 0).mpr rfl⟩⟩ hr he
    have h := ((A.sx.2 _).mp ((hk.2 _).mpr (Or.inl rfl))).trans
      ((A.sx.2 _).mp ((hk.2 _).mpr (Or.inr rfl))).symm
    exact (by decide : ∀ k : Fin 3, frontInd k ≠ frontInd k+3) k h
  have ry : ¬G.Adj A.y r := by
    intro he
    obtain ⟨k,hk⟩ := F.far_edge_opposite ⟨A.sy.1,⟨2,(A.sy.2 2).mpr rfl⟩⟩ hr he
    have h := ((A.sy.2 _).mp ((hk.2 _).mpr (Or.inl rfl))).trans
      ((A.sy.2 _).mp ((hk.2 _).mpr (Or.inr rfl))).symm
    exact (by decide : ∀ k : Fin 3, frontInd k ≠ frontInd k+3) k h
  have rz : ¬G.Adj A.z r := by
    intro he
    obtain ⟨k,hk⟩ := F.far_edge_opposite ⟨A.sz.1,⟨3,(A.sz.2 3).mpr rfl⟩⟩ hr he
    have h := ((A.sz.2 _).mp ((hk.2 _).mpr (Or.inl rfl))).trans
      ((A.sz.2 _).mp ((hk.2 _).mpr (Or.inr rfl))).symm
    exact (by decide : ∀ k : Fin 3, frontInd k ≠ frontInd k+3) k h
  have hI : Function.Injective e := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [e,A.xy.ne,Ne.symm A.xy.ne,A.xz.ne,Ne.symm A.xz.ne,A.nd,Ne.symm A.nd,
        nX,Ne.symm nX,nY,Ne.symm nY,nZ,Ne.symm nZ,rX,Ne.symm rX,rY,Ne.symm rY,rZ,Ne.symm rZ,
        ev.ne,Ne.symm ev.ne] at h ⊢
  have hO (i : Fin 5) : Outside F.c (e i) := by
    fin_cases i
    · exact A.sx.1
    · exact A.sy.1
    · exact A.sz.1
    · exact ho
    · exact hr.1
  have hB (i : Fin 5) (j : Fin 6) : farModelB i j=true ↔ G.Adj (e i) (F.c j) := by
    fin_cases i
    · simpa [farModelB,e,anchorB,station] using A.station_profile 0 j
    · simpa [farModelB,e,anchorB,station] using A.station_profile 1 j
    · simpa [farModelB,e,anchorB,station] using A.station_profile 2 j
    · exact hv.1 j
    · simp [farModelB,e,hr.2 j]
  have hE (i j : Fin 5) : farModelE i j=true ↔ G.Adj (e i) (e j) := by
    have pe (i : Fin 3) := hv.2 i
    fin_cases i <;> fin_cases j <;>
      first |
        exact pe 0 | exact pe 1 | exact pe 2 |
        (first | exact (pe 0).trans ⟨fun h => h.symm, fun h => h.symm⟩ | exact (pe 1).trans ⟨fun h => h.symm, fun h => h.symm⟩ |
          exact (pe 2).trans ⟨fun h => h.symm, fun h => h.symm⟩) |
        (simp [farModelE,e,G.loopless.irrefl,A.xy,A.xy.symm,A.xz,A.xz.symm,A.yz,ev,ev.symm,rx,ry,rz,
          show ¬G.Adj A.z A.y from fun h => A.yz h.symm,
          show ¬G.Adj r A.x from fun h => rx h.symm,
          show ¬G.Adj r A.y from fun h => ry h.symm,
          show ¬G.Adj r A.z from fun h => rz h.symm])
  exact F.reject_small e hI hO hB hE _ far_model_cert

end Anchor
end Frame
end Graffiti133Hex

namespace Graffiti133Hex
namespace Frame
open SimpleGraph Graffiti133 Graffiti133NoFive Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {F : Frame G}

namespace Anchor
variable (A : Anchor F)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem opp_not_station {x : V} {i : Fin 3} (hi : F.Opp x i) :
    ∀ s, x ≠ A.station s := by
  have ns {j : Fin 6} (h : F.Single x j) : False := by
    have h1 := (h.2 _).mp ((hi.2 _).mpr (Or.inl rfl))
    have h2 := (h.2 _).mp ((hi.2 _).mpr (Or.inr rfl))
    exact (by decide : ∀ i : Fin 3, frontInd i ≠ frontInd i+3) i (h1.trans h2.symm)
  intro s eq
  fin_cases s
  · change x=A.x at eq
    exact ns (eq.symm ▸ A.sx)
  · change x=A.y at eq
    exact ns (eq.symm ▸ A.sy)
  · change x=A.z at eq
    exact ns (eq.symm ▸ A.sz)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem any_far_opp_is_two {o r : V} {j : Fin 3} (ho : F.Opp o j)
    (hr : F.Far r) (e : G.Adj o r) : A.Extra o 2 := by
  have nv := A.opp_not_station ho
  obtain ⟨k,hk⟩ := A.extra_classify ⟨ho.1,frontInd j,(ho.2 _).mpr (Or.inl rfl)⟩ nv
  have check : ∀ a : Fin 4, ∀ i : Fin 3,
      (∀ l, contactsB (optionProfiles a) l=true ↔ l=frontInd i ∨ l=frontInd i+3) →
      a=2 ∨ a=3 := by decide
  rcases check k j (fun l => (hk.1 l).trans (ho.2 l)) with rfl | rfl
  · exact hk
  · exact (A.no_far_extra_three hk ho.1 nv hr e).elim

include A in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 24000 in
theorem high_no_far (hc : G.Connected) (hm : ∀ r, 2 ≤ localIndependence G r) :
    ∀ r, ¬F.Far r := by
  classical
  intro r hr
  obtain ⟨o,i,hoi,hor⟩ := F.far_has_opp hc hm r hr
  have hO := A.any_far_opp_is_two hoi hr hor
  have allSides (a : V) (ha : G.Adj r a) : F.Far a ∨ a=o := by
    by_cases f : F.Far a
    · exact Or.inl f
    · obtain ⟨j,hj⟩ := F.far_neighbor_opp hr ha.symm f
      exact Or.inr (A.extra_unique 2 (A.any_far_opp_is_two hj hr ha.symm) hO)
  have allFar (a : V) (ha : F.Far a) : G.Adj o a := by
    obtain ⟨w,j,hw,ewa⟩ := F.far_has_opp hc hm a ha
    exact A.extra_unique 2 (A.any_far_opp_is_two hw ha ewa) hO ▸ ewa
  obtain ⟨S,hS,eq⟩ := Graffiti133Pentagon.PentagonFrame.maxLocalSet (G:=G) r
  obtain ⟨nh,ih⟩ := Graffiti133Pentagon.PentagonFrame.memLocalSet.mp hS
  have least := hm r
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1<S.card by omega)
  have ra := nh a ha
  have rb := nh b hb
  rcases allSides a ra with fA | rfl <;> rcases allSides b rb with fB | rfl
  · exact ab (F.h4 r o a b hor.ne.symm ra (allFar _ fA) rb (allFar _ fB))
  · exact ih a ha _ hb (allFar _ fA).symm
  · exact ih _ ha b hb (allFar _ fB)
  · exact ab rfl

end Anchor
end Frame
end Graffiti133Hex

namespace Graffiti133Hex
open Frame
open Graffiti133NoFive Finset
open scoped BigOperators

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
abbrev HighSlot := Fin 6 ⊕ (Fin 3 ⊕ Fin 4)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
def cSlot (i : Fin 6) : HighSlot := .inl i
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
def sSlot (i : Fin 3) : HighSlot := .inr (.inl i)
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
def eSlot (i : Fin 4) : HighSlot := .inr (.inr i)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
def SlotAdj : HighSlot → HighSlot → Prop
| .inl i, .inl j => Cyclic i j
| .inl j, .inr (.inl i) => anchorB 2 3 i j = true
| .inr (.inl i), .inl j => anchorB 2 3 i j = true
| .inl j, .inr (.inr i) => contactsB (optionProfiles i) j = true
| .inr (.inr i), .inl j => contactsB (optionProfiles i) j = true
| .inr (.inl i), .inr (.inl j) => anchorE i j = true
| .inr (.inr i), .inr (.inl j) => (optionMasks i).val.testBit j.val = true
| .inr (.inl j), .inr (.inr i) => (optionMasks i).val.testBit j.val = true
| .inr (.inr _), .inr (.inr _) => False

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
noncomputable instance : DecidableRel SlotAdj := by
  intro i j
  cases i with
  | inl i => cases j with
      | inl j => unfold SlotAdj; infer_instance
      | inr j => cases j <;> unfold SlotAdj <;> infer_instance
  | inr i =>
    cases i <;> cases j
    all_goals first | (unfold SlotAdj; infer_instance) | (rename_i q; cases q <;> unfold SlotAdj <;> infer_instance)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
def SlotActive (b : Fin 4 → Bool) : HighSlot → Bool
| .inl _ | .inr (.inl _) => true
| .inr (.inr i) => b i

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
def activeSlots (b : Fin 4 → Bool) : Finset HighSlot :=
  Finset.univ.filter (fun i => SlotActive b i=true)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
noncomputable def slotDegree (S : Finset HighSlot) (i : HighSlot) : ℕ :=
  (S.filter (SlotAdj i)).card

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
def Legal (b : Fin 4 → Bool) : Prop :=
  ∀ i j : Fin 4, i<j → b i = true → b j = true → i=0 ∧ j=2

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
instance (b : Fin 4 → Bool) : Decidable (Legal b) := by
  unfold Legal
  infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
theorem model_budget (b : Fin 4 → Bool) (hb : Legal b) :
    (∑ i∈activeSlots b, slotDegree (activeSlots b) i) ≤ 3*(activeSlots b).card := by
  revert b
  decide

end Graffiti133Hex

namespace Graffiti133Hex
namespace Frame
open SimpleGraph Graffiti133 Graffiti133NoFive Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {F : Frame G}

namespace Anchor
variable (A : Anchor F)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
private def Label (v : V) : HighSlot → Prop
| .inl i => v=F.c i
| .inr (.inl i) => v=A.station i
| .inr (.inr i) => Outside F.c v ∧ (∀ j, v ≠ A.station j) ∧ A.Extra v i

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
private theorem label_exists (noFar : ∀ v, ¬F.Far v) (v : V) : ∃ i, A.Label v i := by
  classical
  by_cases out : Outside F.c v
  · by_cases station : ∃ i, v=A.station i
    · obtain ⟨i,hi⟩ := station
      exact ⟨sSlot i,hi⟩
    · have no (i : Fin 3) : v ≠ A.station i := fun h => station ⟨i,h⟩
      have near : F.Near v := by
        refine ⟨out,?_⟩
        apply Classical.byContradiction
        intro h
        exact noFar v ⟨out,fun i e => h ⟨i,e⟩⟩
      obtain ⟨i,hi⟩ := A.extra_classify near no
      exact ⟨eSlot i,out,no,hi⟩
  · obtain ⟨i,hi⟩ := F.exists_cycle out
    exact ⟨cSlot i,hi⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
private theorem oma133_HexFlattened133_label_inj {v w : V} {i : HighSlot} (h : A.Label v i) (hw : A.Label w i) : v=w := by
  rcases i with i | i
  · exact h.trans hw.symm
  · rcases i with i | i
    · exact h.trans hw.symm
    · exact A.extra_unique i h.2.2 hw.2.2

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
private theorem label_functional {v : V} {i j : HighSlot}
    (h : A.Label v i) (hj : A.Label v j) : i=j := by
  have cp : ∀ a b : Fin 4,
      (∀ i, (contactsB (optionProfiles a) i=true ↔ contactsB (optionProfiles b) i=true)) →
      a=b := by decide
  cases i with
  | inl a =>
    cases j with
    | inl b => exact congrArg cSlot (F.inj (h.symm.trans hj))
    | inr j =>
      cases j with
      | inl b => exact (A.station_out b a (hj.symm.trans h)).elim
      | inr b => exact (hj.1 a h).elim
  | inr i =>
    cases i with
    | inl a =>
      cases j with
      | inl b => exact (A.station_out a b (h.symm.trans hj)).elim
      | inr j =>
        cases j with
        | inl b => exact congrArg sSlot (A.station_inj (h.symm.trans hj))
        | inr b => exact (hj.2.1 a h).elim
    | inr a =>
      cases j with
      | inl b => exact (h.1 b hj).elim
      | inr j =>
        cases j with
        | inl b => exact (h.2.1 b hj).elim
        | inr b =>
          exact congrArg eSlot (cp a b (fun l => (h.2.2.1 l).trans (hj.2.2.1 l).symm))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
private theorem label_adjacency {v w : V} {i j : HighSlot}
    (hi : A.Label v i) (hj : A.Label w j) : G.Adj v w ↔ SlotAdj i j := by
  rcases i with a | a
  · rcases j with b | b
    · change v=F.c a at hi
      change w=F.c b at hj
      simpa only [hi,hj,SlotAdj] using F.adj a b
    · rcases b with b | b
      · change v=F.c a at hi
        change w=A.station b at hj
        rw [hi,hj,G.adj_comm]
        exact (A.station_profile b a).symm
      · change v=F.c a at hi
        rw [hi,G.adj_comm]
        exact (hj.2.2.1 a).symm
  · rcases a with a | a
    · rcases j with b | b
      · change v=A.station a at hi
        change w=F.c b at hj
        rw [hi,hj]
        exact (A.station_profile a b).symm
      · rcases b with b | b
        · change v=A.station a at hi
          change w=A.station b at hj
          rw [hi,hj]
          exact (A.station_edges a b).symm
        · change v=A.station a at hi
          rw [hi,G.adj_comm]
          exact (hj.2.2.2 a).symm
    · rcases j with b | b
      · change w=F.c b at hj
        rw [hj]
        exact (hi.2.2.1 b).symm
      · rcases b with b | b
        · change w=A.station b at hj
          rw [hj]
          exact (hi.2.2.2 b).symm
        · refine ⟨fun h => ?_,False.elim⟩
          rcases lt_trichotomy a b with lt | eq | gt
          · exact (A.extra_pair hi.2.2 hj.2.2 lt hi.1 hj.1 hi.2.1 hj.2.1).2.2 h
          · subst b
            exact h.ne (A.oma133_HexFlattened133_label_inj hi hj)
          · exact (A.extra_pair hj.2.2 hi.2.2 gt hj.1 hi.1 hj.2.1 hi.2.1).2.2 h.symm

include A in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem high_hex_budget (hc : G.Connected) (hm : ∀ r, 2 ≤ localIndependence G r) :
    (∑ x, localIndependence G x) ≤ 3 * Fintype.card V := by
  classical
  let f (v : V) : HighSlot := Classical.choose (A.label_exists (A.high_no_far hc hm) v)
  have hf (v : V) : A.Label v (f v) := Classical.choose_spec (A.label_exists (A.high_no_far hc hm) v)
  have inj : Function.Injective f := by
    intro v w h
    exact A.oma133_HexFlattened133_label_inj (hf v) (h.symm ▸ hf w)
  let S := (Finset.univ : Finset V).image f
  have cover (i : HighSlot) : i∈S ↔ ∃ v, A.Label v i := by
    constructor
    · intro h
      obtain ⟨v,_,hv⟩ := Finset.mem_image.mp h
      exact ⟨v,hv ▸ hf v⟩
    · rintro ⟨v,hv⟩
      exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,A.label_functional (hf v) hv⟩
  let b (i : Fin 4) := decide (eSlot i∈S)
  have hb (i : Fin 4) : b i=true ↔ eSlot i ∈ S := by simp [b]
  have isActive : activeSlots b = S := by
    ext i
    rcases i with i | i
    · have hs := (cover (cSlot i)).mpr ⟨F.c i,rfl⟩
      rw [activeSlots, Finset.mem_filter]
      exact ⟨fun _ => hs, fun _ => ⟨Finset.mem_univ _, rfl⟩⟩
    · rcases i with i | i
      · have hs := (cover (sSlot i)).mpr ⟨A.station i,rfl⟩
        rw [activeSlots, Finset.mem_filter]
        exact ⟨fun _ => hs, fun _ => ⟨Finset.mem_univ _, rfl⟩⟩
      · rw [activeSlots, Finset.mem_filter]
        exact ⟨fun h => (hb i).mp h.2, fun h => ⟨Finset.mem_univ _, (hb i).mpr h⟩⟩
  have legal : Legal b := by
    intro i j hij hi hj
    obtain ⟨v,hv⟩ := (cover _).mp ((hb i).mp hi)
    obtain ⟨w,hw⟩ := (cover _).mp ((hb j).mp hj)
    exact ⟨(A.extra_pair hv.2.2 hw.2.2 hij hv.1 hw.1 hv.2.1 hw.2.1).1,
      (A.extra_pair hv.2.2 hw.2.2 hij hv.1 hw.1 hv.2.1 hw.2.1).2.1⟩
  have bound (v : V) : localIndependence G v ≤ slotDegree S (f v) := by
    obtain ⟨T,hT,eq⟩ := Graffiti133Pentagon.PentagonFrame.maxLocalSet (G:=G) v
    have near := (Graffiti133Pentagon.PentagonFrame.memLocalSet.mp hT).1
    have sub (w : V) (hw : w∈T) : f w∈S.filter (SlotAdj (f v)) := by
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩,
        (A.label_adjacency (hf v) (hf w)).mp (near w hw)⟩
    rw [←eq]
    exact Finset.card_le_card_of_injOn f sub inj.injOn
  have bd := model_budget b legal
  rw [isActive] at bd
  calc
    (∑ v, localIndependence G v) ≤ ∑ v, slotDegree S (f v) :=
      Finset.sum_le_sum (fun v _ => bound v)
    _ = ∑ j∈S,slotDegree S j := by
      symm
      exact Finset.sum_image (fun _ _ _ _ h => inj h)
    _ ≤ 3*S.card := bd
    _ = 3*Fintype.card V := by simp [S,Finset.card_image_of_injective _ inj]

end Anchor

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem hex_budget (F : Frame G) (hc : G.Connected) (hm : ∀ r, 2 ≤ localIndependence G r) :
    (∑ x, localIndependence G x) ≤ 3 * Fintype.card V := by
  by_cases low : ∀ x i, F.Single x i → localIndependence G x ≤ 2
  · exact F.low_hex_budget hc hm low
  · push Not at low
    obtain ⟨x,i,hx,hhigh⟩ := low
    obtain ⟨H,⟨anchor⟩⟩ := F.high_has_anchor hx (by omega)
    exact anchor.high_hex_budget hc hm

end Frame
end Graffiti133Hex

namespace Graffiti133FarPentagon
open SimpleGraph Graffiti133 Graffiti133Revisit Graffiti133NoFive Finset
open scoped BigOperators
universe u

variable {V : Type u} [Fintype V]

end Graffiti133FarPentagon

namespace Graffiti133Revisit
open Graffiti133 Graffiti133FarPentagon SimpleGraph Finset
universe u
variable {V : Type u} [Fintype V]

end Graffiti133Revisit

end OMA133_HexFlattened133

namespace OMA133Port
open SimpleGraph Finset
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]

def inducedList (G : SimpleGraph V) (p : List V) : Prop :=
  p.Nodup ∧ ∀ i j : Fin p.length, G.Adj (p.get i) (p.get j) ↔
    i.val+1=j.val ∨ j.val+1=i.val

theorem inducedList_ofFn (G : SimpleGraph V) {n : ℕ} (f : Fin n→V)
    (hf : Graffiti133.InducedPath G f) : inducedList G (List.ofFn f) := by
  refine ⟨List.nodup_ofFn.mpr hf.1,?_⟩
  intro i j
  have hi : i.val<n := by simpa using i.isLt
  have hj : j.val<n := by simpa using j.isLt
  let a : Fin n := ⟨i.val,hi⟩
  let b : Fin n := ⟨j.val,hj⟩
  have ha : (List.ofFn f).get i=f a := by simp [a,List.get_eq_getElem]
  have hb : (List.ofFn f).get j=f b := by simp [b,List.get_eq_getElem]
  rw [ha,hb]
  rcases lt_trichotomy a b with ab|same|ba
  · rw [hf.2 _ _ ab]
    have ab' : i.val < j.val := ab
    change i.val+1=j.val ↔ _
    omega
  · have eq : i.val=j.val := congrArg (fun t : Fin n => t.val) same
    rw [same]
    simp [show i.val+1≠j.val by omega,show j.val+1≠i.val by omega]
  · rw [SimpleGraph.adj_comm,hf.2 _ _ ba]
    have ba' : j.val < i.val := ba
    change j.val+1=i.val ↔ _
    omega

theorem neighborhood_indepNum_eq (G : SimpleGraph V) (v : V) :
    (G.induce (G.neighborSet v)).indepNum = Graffiti133.localIndependence G v := by
  classical
  let H := G.induce (G.neighborSet v)
  have setMem (T : Finset V) : T∈Graffiti133.localIndependentSets G v ↔
      (∀ x∈T,G.Adj v x) ∧ ∀ x∈T,∀ y∈T,¬ G.Adj x y := by
    simp only [Graffiti133.localIndependentSets, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_iff, Finset.mem_univ, true_and]
  apply le_antisymm
  · obtain ⟨s, hs⟩ := H.exists_isNIndepSet_indepNum
    let T := s.map (Function.Embedding.subtype _)
    have Tm : T ∈ Graffiti133.localIndependentSets G v := (setMem T).mpr (by
      constructor
      · intro x hx
        obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
        exact y.2
      · intro x hx y hy ad
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
        have ane : a≠b := fun eq=>ad.ne (congrArg Subtype.val eq)
        exact hs.isIndepSet ha hb ane ad)
    have tl : T.card ≤ Graffiti133.localIndependence G v := Finset.le_sup (f := Finset.card) Tm
    rwa [Finset.card_map, hs.card_eq] at tl
  · apply Finset.sup_le_iff.mpr
    intro T Tm
    obtain ⟨tb,ti⟩ := (setMem T).mp Tm
    let U : Finset (G.neighborSet v) := T.subtype (fun x=>x∈G.neighborSet v)
    have eq : U.card=T.card := by
      rw [Finset.card_subtype]
      congr 1
      exact Finset.filter_true_of_mem (fun x hx=>tb x hx)
    rw [←eq]
    apply SimpleGraph.IsIndepSet.card_le_indepNum
    intro a ha b hb _
    exact ti _ (Finset.mem_subtype.mp ha) _ (Finset.mem_subtype.mp hb)

noncomputable def meanReal (G : SimpleGraph V) : ℝ :=
  (∑ v, ((G.induce (G.neighborSet v)).indepNum : ℝ))/Fintype.card V

theorem meanReal_eq (G : SimpleGraph V) : meanReal G=(Graffiti133.averageLocal G : ℝ) := by
  unfold meanReal Graffiti133.averageLocal
  have hs := map_sum (Rat.castHom ℝ)
    (fun v : V => (Graffiti133.localIndependence G v : ℚ)) (Finset.univ : Finset V)
  simp only [Rat.castHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hs
  rw [Rat.cast_div, hs, Rat.cast_natCast]
  simp only [neighborhood_indepNum_eq, Rat.cast_natCast]

end OMA133Port

namespace Graffiti133Revisit
open Graffiti133
theorem trim_path {V : Type*} {G : SimpleGraph V} {k m : ℕ} (bound : k ≤ m)
    {f : Fin m → V} (h : InducedPath G f) : ∃ g : Fin k → V, InducedPath G g := by
  refine ⟨f ∘ Fin.castLE bound,h.1.comp (Fin.castLE_injective bound),?_⟩
  intro i j hlt
  exact h.2 (Fin.castLE bound i) (Fin.castLE bound j) hlt

end Graffiti133Revisit

section OMA133_CambyDomBase133
/-! Finite connected domination, following Camby–Schaudt (arXiv:1402.7213). -/
namespace Graffiti133Camby
open SimpleGraph Graffiti133 Graffiti133RevisitSix Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

set_option maxHeartbeats 4000000 in
def CD (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (S : Set V)).Connected ∧ ∀ x, x ∈ S ∨ ∃ y ∈ S, G.Adj x y

set_option maxHeartbeats 4000000 in
def MinimalSize (G : SimpleGraph V) (S : Finset V) : Prop :=
  CD G S ∧ ∀ T, CD G T → S.card ≤ T.card

set_option maxHeartbeats 4000000 in
theorem exists_minimalSize (hc : G.Connected) : ∃ S : Finset V, MinimalSize G S := by
  classical
  have hU : CD G (Finset.univ : Finset V) := by
    refine ⟨?_,by intro x; exact Or.inl (Finset.mem_univ _)⟩
    rw [connected_iff_exists_forall_reachable]
    obtain ⟨x⟩ := hc.nonempty
    refine ⟨⟨x,Finset.mem_univ _⟩,?_⟩
    let F : G →g G.induce ((Finset.univ : Finset V) : Set V) :=
      ⟨fun x => ⟨x,Finset.mem_univ _⟩,fun h => h⟩
    intro v
    obtain ⟨w⟩ := hc x v.val
    exact ⟨w.map F⟩
  let Q := Finset.univ.filter (CD G)
  have mem : ∀ T : Finset V, T∈Q ↔ CD G T := by intro T; simp [Q]
  obtain ⟨S,hS,lower⟩ := Finset.exists_min_image Q Finset.card ⟨_,(mem _).mpr hU⟩
  exact ⟨S,(mem _).mp hS,fun T h => lower T ((mem _).mpr h)⟩

set_option maxHeartbeats 4000000 in
def Inside (S : Finset V) {n : ℕ} (f : Fin n → V) : Prop := ∀ i, f i ∈ S
set_option maxHeartbeats 4000000 in
def NoPath (G : SimpleGraph V) (n : ℕ) : Prop := ¬∃ f : Fin n → V, InducedPath G f
set_option maxHeartbeats 4000000 in
def NoPathIn (G : SimpleGraph V) (S : Finset V) (n : ℕ) : Prop :=
  ¬∃ f : Fin n → V, InducedPath G f ∧ Inside S f
set_option maxHeartbeats 4000000 in
def PrivateAt (G : SimpleGraph V) (S : Finset V) (x y : V) : Prop :=
  y ∉ S ∧ G.Adj y x ∧ ∀ z ∈ S, z≠x → ¬G.Adj y z

set_option maxHeartbeats 4000000 in
theorem private_of_noncut {S : Finset V} (hS : MinimalSize G S)
    {x y : V} (hx : x∈S) (hy : y∈S.erase x) (e : G.Adj x y)
    (conn : (G.induce (↑(S.erase x) : Set V)).Connected) : ∃ z, PrivateAt G S x z := by
  classical
  have small := Finset.card_erase_add_one hx
  have fail : ¬(∀ z, z∈S.erase x ∨ ∃ w ∈ S.erase x, G.Adj z w) := by
    intro h
    have hh := hS.2 (S.erase x) ⟨conn,h⟩
    omega
  push Not at fail
  obtain ⟨z,hz,hn⟩ := fail
  have zne : z ≠ x := fun eq => hn y hy (eq.symm ▸ e)
  have off : z∉S := fun h => hz (Finset.mem_erase.mpr ⟨zne,h⟩)
  obtain hit | ⟨w,hw,edge⟩ := hS.1.2 z
  · exact (off hit).elim
  · have ex : w=x := by
      by_contra no
      exact hn w (Finset.mem_erase.mpr ⟨no,hw⟩) edge
    exact ⟨z,off,ex ▸ edge,fun w hw hne => hn w (Finset.mem_erase.mpr ⟨hne,hw⟩)⟩

set_option maxHeartbeats 4000000 in
theorem cut_tip_witness {n : ℕ} (hn : 2 ≤ n) {f : Fin n → V}
    (hf : InducedPath G f) {S : Finset V} (hin : Inside S f)
    (conn : (G.induce (S : Set V)).Connected)
    (hcut : ¬(G.induce (↑(S.erase (f ⟨0,by omega⟩)) : Set V)).Connected) :
    ∃ y∈S, (∀ i, y≠f i) ∧ G.Adj y (f ⟨0,by omega⟩) ∧
      ∀ i : Fin n, 0 < i.val → ¬G.Adj y (f i) := by
  classical
  let i₀ : Fin n := ⟨0,by omega⟩
  let i₁ : Fin n := ⟨1,by omega⟩
  let a := f i₀
  let U := S.erase a
  let J := G.induce (U : Set V)
  have inU (i : Fin n) (hi : 0 < i.val) : f i∈U := by
    apply Finset.mem_erase.mpr
    refine ⟨fun e => ?_,hin i⟩
    have q := congrArg Fin.val (hf.1 e)
    change i.val=0 at q
    omega
  let p : (U : Set V) := ⟨f i₁,inU _ (by change 0 < 1; decide)⟩
  let R (x : V) : Prop := ∃ h : x∈U, J.Reachable p ⟨x,h⟩
  have move {x y : V} (hx : R x) (hy : y∈U) (e : G.Adj x y) : R y := by
    obtain ⟨hh,⟨w⟩⟩ := hx
    exact ⟨hy,⟨w.append (Walk.cons (show J.Adj ⟨x,hh⟩ ⟨y,hy⟩ from e) Walk.nil)⟩⟩
  have fR (j : ℕ) : ∀ (hj : j+1 < n), R (f ⟨j+1,hj⟩) := by
    induction j with
    | zero => intro hj; exact ⟨inU _ (by change 0 < 1; decide),⟨Walk.nil⟩⟩
    | succ j ih =>
      intro hj
      have pj : j+1 < n := by omega
      apply move (ih pj) (inU ⟨j+1+1,hj⟩ (by change 0 < j+1+1; omega))
      exact (hf.2 ⟨j+1,pj⟩ ⟨j+1+1,hj⟩ (by change j+1 < j+1+1; omega)).mpr rfl
  have pathR (i : Fin n) (hi : 0 < i.val) : R (f i) := by
    have h := fR (i.val-1) (by have := i.isLt; omega)
    have eq : (⟨i.val-1+1,by have := i.isLt; omega⟩ : Fin n)=i :=
      Fin.ext (by change i.val-1+1=i.val; omega)
    exact eq ▸ h
  apply Classical.byContradiction
  intro no
  have adj_a (y : V) (hy : y∈S) (e : G.Adj y a) : R y := by
    apply Classical.byContradiction
    intro nr
    have iny : y∈U := Finset.mem_erase.mpr ⟨e.ne,hy⟩
    have off (i : Fin n) : y≠f i := by
      intro eq
      by_cases he : i.val=0
      · exact e.ne (eq.trans (congrArg f (Fin.ext he)))
      · exact nr (eq.symm ▸ pathR i (by omega))
    exact no ⟨y,hy,off,e,fun i hi hit => nr (move (pathR i hi) iny hit.symm)⟩
  have step {x y : (S : Set V)} (e : (G.induce (S : Set V)).Adj x y)
      (rx : x.val=a ∨ R x.val) : y.val=a ∨ R y.val := by
    have edge : G.Adj x.val y.val := e
    by_cases h : y.val=a
    · exact Or.inl h
    have hy : y.val∈U := Finset.mem_erase.mpr ⟨h,y.property⟩
    rcases rx with eq | hh
    · exact Or.inr (adj_a y.val y.property (eq ▸ edge.symm))
    · exact Or.inr (move hh hy edge)
  have walk {x y : (S : Set V)} (w : (G.induce (S : Set V)).Walk x y)
      (hh : x.val=a ∨ R x.val) : y.val=a ∨ R y.val := by
    induction w with
    | nil => exact hh
    | cons e w ih => exact ih (step e hh)
  apply hcut
  rw [connected_iff_exists_forall_reachable]
  refine ⟨p,?_⟩
  intro q
  let x : (S : Set V) := ⟨a,hin i₀⟩
  let y : (S : Set V) := ⟨q.val,Finset.erase_subset _ _ q.property⟩
  obtain ⟨w⟩ := conn x y
  have hh := walk w (Or.inl rfl)
  change q.val=a ∨ R q.val at hh
  rcases hh with eq | ⟨h,reach⟩
  · exact ((Finset.mem_erase.mp q.property).1 eq).elim
  · exact reach

end Graffiti133Camby
end OMA133_CambyDomBase133

section OMA133_CambyPathEnds133
namespace Graffiti133Camby
open SimpleGraph Graffiti133 Graffiti133RevisitSix Graffiti133NoFive Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

set_option maxHeartbeats 3500000 in
theorem reverse_path {n : ℕ} {f : Fin n → V} (hf : InducedPath G f) :
    InducedPath G (f ∘ Fin.rev) := by
  refine ⟨hf.1.comp Fin.rev_involutive.injective,?_⟩
  intro i j h
  have ht : Fin.rev j < Fin.rev i := by
    change i.val < j.val at h
    simp only [Fin.lt_def,Fin.val_rev]
    have hi := i.isLt
    have hj := j.isLt
    omega
  change G.Adj (f (Fin.rev i)) (f (Fin.rev j)) ↔ _
  rw [G.adj_comm,hf.2 _ _ ht]
  simp only [Fin.val_rev]
  have hi := i.isLt
  have hj := j.isLt
  omega

set_option maxHeartbeats 3500000 in
theorem no_shorter_inside {n : ℕ} (hn : 2 ≤ n) {S : Finset V}
    (hS : MinimalSize G S) (hNo : NoPath G (n+1)) :
    NoPathIn G S n := by
  rintro ⟨f,hf,hin⟩
  let i₀ : Fin n := ⟨0,by omega⟩
  let i₁ : Fin n := ⟨1,by omega⟩
  have ne : f i₁ ≠ f i₀ := hf.1.ne (by intro e; have hh := congrArg Fin.val e; simp [i₀,i₁] at hh)
  have e : G.Adj (f i₀) (f i₁) := (hf.2 _ _ (by change 0 < 1; decide)).mpr rfl
  by_cases conn : (G.induce (↑(S.erase (f i₀)) : Set V)).Connected
  · obtain ⟨z,off,ez,nz⟩ := private_of_noncut hS (hin i₀)
      (Finset.mem_erase.mpr ⟨ne,hin i₁⟩) e conn
    have fresh (i : Fin n) : z≠f i := fun eq => off (eq.symm ▸ hin i)
    have no (i : Fin n) (hi : 0 < i.val) : ¬G.Adj z (f i) :=
      nz _ (hin _) (hf.1.ne (fun eq => (Nat.ne_of_gt hi) (congrArg Fin.val eq)))
    obtain ⟨p,hp,_,_⟩ := prepend_induced_with_positions (by omega) hf z fresh ez no
    exact hNo ⟨p,hp⟩
  · obtain ⟨z,_,off,ez,nz⟩ := cut_tip_witness hn hf hin hS.1.1 conn
    obtain ⟨p,hp,_,_⟩ := prepend_induced_with_positions (by omega) hf z off ez nz
    exact hNo ⟨p,hp⟩

set_option maxHeartbeats 3500000 in
theorem noncut_first {n : ℕ} (hn : 2 ≤ n) {S : Finset V} {f : Fin n → V}
    (hS : CD G S) (hf : InducedPath G f) (hin : Inside S f)
    (no : NoPathIn G S (n+1)) :
    (G.induce (↑(S.erase (f ⟨0,by omega⟩)) : Set V)).Connected := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨z,hz,off,ez,nt⟩ := cut_tip_witness hn hf hin hS.1 fail
  obtain ⟨p,hp,hhead,htail⟩ := prepend_induced_with_positions (by omega) hf z off ez nt
  apply no ⟨p,hp,?_⟩
  intro i
  by_cases h : i.val=0
  · have eq : i=⟨0,by omega⟩ := Fin.ext h
    rw [eq,hhead]
    exact hz
  · rw [htail i (Nat.pos_of_ne_zero h)]
    exact hin _

set_option maxHeartbeats 3500000 in
theorem noncut_last {n : ℕ} (hn : 2 ≤ n) {S : Finset V} {f : Fin n → V}
    (hS : CD G S) (hf : InducedPath G f) (hin : Inside S f)
    (no : NoPathIn G S (n+1)) :
    (G.induce (↑(S.erase (f ⟨n-1,by omega⟩)) : Set V)).Connected := by
  have h := noncut_first hn hS (reverse_path hf) (fun i => hin (Fin.rev i)) no
  exact h

set_option maxHeartbeats 3500000 in
theorem private_first {n : ℕ} (hn : 2 ≤ n) {S : Finset V} {f : Fin n → V}
    (hS : MinimalSize G S) (hf : InducedPath G f) (hin : Inside S f)
    (no : NoPathIn G S (n+1)) : ∃ y, PrivateAt G S (f ⟨0,by omega⟩) y := by
  let i₀ : Fin n := ⟨0,by omega⟩
  let i₁ : Fin n := ⟨1,by omega⟩
  have ne : f i₁ ≠ f i₀ := hf.1.ne (by intro h; have q := congrArg Fin.val h; simp [i₀,i₁] at q)
  exact private_of_noncut hS (hin i₀) (Finset.mem_erase.mpr ⟨ne,hin i₁⟩)
    ((hf.2 _ _ (by change 0 < 1; decide)).mpr rfl) (noncut_first hn hS.1 hf hin no)

set_option maxHeartbeats 3500000 in
theorem private_last {n : ℕ} (hn : 2 ≤ n) {S : Finset V} {f : Fin n → V}
    (hS : MinimalSize G S) (hf : InducedPath G f) (hin : Inside S f)
    (no : NoPathIn G S (n+1)) : ∃ y, PrivateAt G S (f ⟨n-1,by omega⟩) y := by
  exact private_first hn hS (reverse_path hf) (fun i => hin (Fin.rev i)) no

set_option maxHeartbeats 3500000 in
theorem append_induced {n : ℕ} (hn : 0 < n) {f : Fin n → V} (hf : InducedPath G f)
    (z : V) (off : ∀ i,z≠f i) (adj : G.Adj z (f ⟨n-1,by omega⟩))
    (none : ∀ i : Fin n, i.val+1 < n → ¬G.Adj z (f i)) :
    InducedPath G (Fin.lastCases z f) := by
  constructor
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _; rfl
    · intro e; exact (off _ (by simpa only [Fin.lastCases_castSucc,Fin.lastCases_last] using e)).elim
    · intro e; exact (off _ (by simpa only [Fin.lastCases_castSucc,Fin.lastCases_last] using e.symm)).elim
    · intro e
      exact congrArg Fin.castSucc (hf.1 (by simpa only [Fin.lastCases_castSucc] using e))
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · intro h; exact (lt_irrefl _ h).elim
    · intro h
      have q := Fin.castSucc_lt_last j
      exact ((lt_asymm q) h).elim
    · intro _
      simp only [Fin.lastCases_castSucc,Fin.lastCases_last]
      change G.Adj (f i) z ↔ i.val+1=n
      by_cases h : i.val+1=n
      · have eq : i=⟨n-1,by omega⟩ := Fin.ext (by change i.val=n-1; omega)
        exact ⟨fun _ => h,fun _ => eq.symm ▸ adj.symm⟩
      · exact iff_of_false (fun e => none i (by have := i.isLt; omega) e.symm) h
    · intro h
      simpa only [Fin.lastCases_castSucc, Fin.val_castSucc] using hf.2 i j h

set_option maxHeartbeats 3500000 in
theorem connected_insert_of_edge {S : Finset V} (h : (G.induce (S:Set V)).Connected)
    {a b : V} (ha : a∈S) (e : G.Adj b a) :
    (G.induce (↑(insert b S):Set V)).Connected := by
  classical
  rw [connected_iff_exists_forall_reachable]
  let sub : (S : Set V) ≤ (↑(insert b S):Set V) := fun _ x => Finset.mem_insert_of_mem x
  let emb := (G.induceHomOfLE sub).toHom
  refine ⟨emb ⟨a,ha⟩,?_⟩
  intro v
  rcases Finset.mem_insert.mp v.property with hit | hit
  · have ee : (G.induce (↑(insert b S):Set V)).Adj (emb ⟨a,ha⟩) v := by
      change G.Adj a v.val
      rw [hit]
      exact e.symm
    exact ⟨Walk.cons ee Walk.nil⟩
  · obtain ⟨p⟩ := h ⟨a,ha⟩ ⟨v.val,hit⟩
    exact ⟨p.map emb⟩

end Graffiti133Camby
end OMA133_CambyPathEnds133

section OMA133_CambySwap133
namespace Graffiti133Camby
open SimpleGraph Graffiti133 Graffiti133RevisitSix Graffiti133NoFive Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

set_option maxHeartbeats 3500000 in
private theorem tip_data {n : ℕ} (hn : 2≤n) {S : Finset V} {f : Fin n → V}
    (hf : InducedPath G f) (hin : Inside S f) {y z : V}
    (hy : PrivateAt G S (f ⟨0,by omega⟩) y) (hz : PrivateAt G S (f ⟨n-1,by omega⟩) z) :
    ∃ p : Fin (n+1) → V, InducedPath G p ∧ p ⟨0,by omega⟩=y ∧
      (∀ i, z≠p i) ∧ G.Adj z (p ⟨n,by omega⟩) ∧
      (∀ i : Fin (n+1), 0 < i.val → i.val < n → ¬G.Adj z (p i)) ∧
      (∀ i : Fin n, ∃ j, p j=f i) := by
  have offy (i : Fin n) : y≠f i := fun e => hy.1 (e.symm ▸ hin i)
  have offz (i : Fin n) : z≠f i := fun e => hz.1 (e.symm ▸ hin i)
  have ney (i : Fin n) (h : 0 < i.val) : ¬G.Adj y (f i) :=
    hy.2.2 _ (hin i) (hf.1.ne (fun e => (Nat.ne_of_gt h) (congrArg Fin.val e)))
  have neyZ : z≠y := by
    intro eq
    have ne : f (⟨0,by omega⟩ : Fin n) ≠ f ⟨n-1,by omega⟩ :=
      hf.1.ne (fun e => by have h := congrArg Fin.val e; change 0=n-1 at h; omega)
    exact hz.2.2 _ (hin _) ne (eq.symm ▸ hy.2.1)
  obtain ⟨p,hp,h0,ht⟩ := prepend_induced_with_positions (by omega) hf y offy hy.2.1 ney
  refine ⟨p,hp,h0,?_,?_,?_,?_⟩
  · intro i
    by_cases h : i.val=0
    · have q : i=⟨0,by omega⟩ := Fin.ext h
      rw [q,h0]
      exact neyZ
    · rw [ht i (Nat.pos_of_ne_zero h)]
      exact offz _
  · have q := ht ⟨n,by omega⟩ (by change 0 < n; omega)
    exact q.symm ▸ hz.2.1
  · intro i hi h
    rw [ht i hi]
    apply hz.2.2 _ (hin _)
    apply hf.1.ne
    intro q
    have hh := congrArg Fin.val q
    change i.val-1 = n-1 at hh
    omega
  · intro i
    let j : Fin (n+1) := ⟨i.val+1,by have := i.isLt; omega⟩
    refine ⟨j,?_⟩
    rw [ht j (by change 0 < i.val+1; omega)]
    exact congrArg f (Fin.ext (by change i.val+1-1=i.val; omega))

set_option maxHeartbeats 3500000 in
theorem either_adjacent_private_or_more_path {n : ℕ} (hn : 2≤n) {S : Finset V} {f : Fin n → V}
    (hf : InducedPath G f) (hin : Inside S f) {y z : V}
    (hy : PrivateAt G S (f ⟨0,by omega⟩) y) (hz : PrivateAt G S (f ⟨n-1,by omega⟩) z)
    (no : NoPath G (n+2)) : G.Adj z y := by
  by_contra ne
  obtain ⟨p,hp,h0,off,adj,nt,_⟩ := tip_data hn hf hin hy hz
  apply no
  refine ⟨Fin.lastCases z p,append_induced (by omega) hp z off adj ?_⟩
  intro i hi
  by_cases h : i.val=0
  · have q : i=⟨0,by omega⟩ := Fin.ext h
    rw [q,h0]
    exact ne
  · exact nt i (Nat.pos_of_ne_zero h) (by omega)

set_option maxHeartbeats 3500000 in
theorem cycle_of_private_tips {n : ℕ} (hn : 2≤n) {S : Finset V} {f : Fin n → V}
    (hf : InducedPath G f) (hin : Inside S f) {y z : V}
    (hy : PrivateAt G S (f ⟨0,by omega⟩) y) (hz : PrivateAt G S (f ⟨n-1,by omega⟩) z)
    (no : NoPath G (n+2)) :
    ∃ H : Hole G (n+2), ∀ i, ∃ j, H.c j = f i := by
  have ed := either_adjacent_private_or_more_path hn hf hin hy hz no
  obtain ⟨p,hp,h0,off,adj,nt,contain⟩ := tip_data hn hf hin hy hz
  let c (i : Fin ((n+1)+1)) : V :=
    if hi : i.val < n+1 then p ⟨i.val,hi⟩ else z
  have cP (i : Fin (n+1)) : c i.castSucc = p i := by simp [c,show ¬ n < i.val by omega]
  have cZ : c (Fin.last (n+1)) = z := by simp [c]
  have near (i : Fin (n+1)) : G.Adj z (p i) ↔ i.val=0 ∨ i.val=n := by
    constructor
    · intro e
      by_cases a : i.val=0
      · exact Or.inl a
      · by_cases b : i.val=n
        · exact Or.inr b
        · exact (nt i (Nat.pos_of_ne_zero a) (by have:=i.isLt; omega) e).elim
    · rintro (h|h)
      · have eq : i=⟨0,by omega⟩ := Fin.ext h
        rw [eq,h0]
        exact ed
      · have eq : i=⟨n,by omega⟩ := Fin.ext h
        exact eq.symm ▸ adj
  have ringOld (i j : Fin (n+1)) :
      Cyclic i.castSucc j.castSucc ↔ i.val+1=j.val ∨ j.val+1=i.val := by
    change (i.val+1=j.val ∨ j.val+1=i.val ∨
      (i.val=0 ∧ j.val+1=(n+1)+1) ∨ (j.val=0 ∧ i.val+1=(n+1)+1)) ↔ _
    have hi := i.isLt
    have hj := j.isLt
    omega
  have ringLast (i : Fin (n+1)) : Cyclic (Fin.last (n+1)) i.castSucc ↔ i.val=0 ∨ i.val=n := by
    change (n+1+1=i.val ∨ i.val+1=n+1 ∨
      (n+1=0 ∧ i.val+1=(n+1)+1) ∨ (i.val=0 ∧ (n+1)+1=(n+1)+1)) ↔ _
    have hi := i.isLt
    omega
  have inj : Function.Injective c := by
    intro i j
    refine Fin.lastCases ?_ (fun i=>?_) i <;> refine Fin.lastCases ?_ (fun j=>?_) j
    · intro _; rfl
    · rw [cP,cZ]; exact fun e => (off _ e).elim
    · rw [cP,cZ]; exact fun e => (off _ e.symm).elim
    · rw [cP,cP]; exact fun e => congrArg Fin.castSucc (hp.1 e)
  have hRel (i j : Fin ((n+1)+1)) : G.Adj (c i) (c j) ↔ Cyclic i j := by
    refine Fin.lastCases ?_ (fun i=>?_) i <;> refine Fin.lastCases ?_ (fun j=>?_) j
    · rw [cZ]
      refine iff_of_false (G.loopless.irrefl _) ?_
      unfold Cyclic
      simp only [Fin.val_last]
      omega
    · rw [cZ,cP,near,ringLast]
    · rw [cP,cZ,G.adj_comm,near,(cyclic_symm _ _),ringLast]
    · rw [cP,cP,ringOld]
      rcases lt_trichotomy i j with h|rfl|h
      · rw [hp.2 _ _ h]
        change i.val < j.val at h
        exact ⟨Or.inl,fun q => q.resolve_right (by omega)⟩
      · simp [G.loopless]
      · rw [G.adj_comm,hp.2 _ _ h]
        change j.val < i.val at h
        exact ⟨Or.inr,fun q => q.resolve_left (by omega)⟩
  refine ⟨⟨c,inj,hRel⟩,?_⟩
  intro i
  obtain ⟨j,h⟩ := contain i
  exact ⟨j.castSucc,(cP j).trans h⟩

set_option maxHeartbeats 3500000 in
theorem swap_tip {n : ℕ} (hn : 2≤n) {S : Finset V} (hm : MinimalSize G S)
    {f : Fin n → V} (hf : InducedPath G f) (hin : Inside S f) {y : V}
    (hy : PrivateAt G S (f ⟨0,by omega⟩) y) (no : NoPath G (n+2)) :
    MinimalSize G (insert y (S.erase (f ⟨n-1,by omega⟩))) := by
  classical
  let a := f (⟨0,by omega⟩ : Fin n)
  let b := f (⟨n-1,by omega⟩ : Fin n)
  let T := insert y (S.erase b)
  have n1 : a≠b := hf.1.ne (fun e => by have q := congrArg Fin.val e; change 0=n-1 at q; omega)
  have noInner : NoPathIn G S (n+1) := no_shorter_inside (by omega) hm no
  have c : (G.induce (T : Set V)).Connected :=
    connected_insert_of_edge (noncut_last hn hm.1 hf hin noInner)
      (Finset.mem_erase.mpr ⟨n1,hin _⟩) hy.2.1
  have card : T.card = S.card := by
    rw [Finset.card_insert_of_notMem (show y∉S.erase b from fun h => hy.1 (Finset.erase_subset _ _ h)),
      Finset.card_erase_add_one (hin (⟨n-1,by omega⟩ : Fin n))]
  refine ⟨⟨c,?_⟩,fun U h => card ▸ hm.2 U h⟩
  intro z
  by_contra fail
  have noMem : z∉T := fun h => fail (Or.inl h)
  have noEdge (w : V) (hw : w∈T) : ¬G.Adj z w := fun e => fail (Or.inr ⟨w,hw,e⟩)
  let j : Fin n := ⟨n-2,by omega⟩
  have e : G.Adj b (f j) := ((hf.2 j ⟨n-1,by omega⟩ (by change n-2 < n-1; omega)).mpr (by change n-2+1=n-1; omega)).symm
  have znb : z≠b := fun eq => noEdge (f j)
    (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e.ne.symm,hin j⟩)) (eq.symm ▸ e)
  have out : z∉S := fun h => noMem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨znb,h⟩))
  obtain hz | ⟨w,hw,ew⟩ := hm.1.2 z
  · exact out hz
  have wb : w=b := by
    by_contra wn
    exact noEdge w (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨wn,hw⟩)) ew
  have priv : PrivateAt G S b z :=
    ⟨out,wb ▸ ew,fun w hw ne => noEdge w (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,hw⟩))⟩
  exact noEdge y (Finset.mem_insert_self _ _) (either_adjacent_private_or_more_path hn hf hin hy priv no)

end Graffiti133Camby
end OMA133_CambySwap133

section OMA133_CambyCycleDecomp133
namespace Graffiti133Camby
open SimpleGraph Graffiti133 Graffiti133NoFive Graffiti133RevisitSix Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

set_option maxHeartbeats 4000000 in
private def Window (S K : Finset V) {n : ℕ} (f : Fin n → V) : Prop :=
  (∀ x, x∈S ↔ x∈K ∨ ∃ i, f i=x) ∧ ∀ i, f i∉K

set_option maxHeartbeats 4000000 in
private def Gap (G : SimpleGraph V) (K : Finset V) {n : ℕ} (f : Fin n → V) (k : ℕ) : Prop :=
  ∀ i : Fin n, i.val<k → ∀ x∈K, ¬ G.Adj (f i) x

set_option maxHeartbeats 4000000 in
private theorem slide {n k : ℕ} (hn : 2≤n) {S K : Finset V} {f : Fin n → V}
    (hm : MinimalSize G S) (hf : InducedPath G f) (hw : Window S K f)
    (hg : Gap G K f k) (no : NoPath G (n+2)) :
    ∃ (T : Finset V) (q : Fin n → V), MinimalSize G T ∧ InducedPath G q ∧ Window T K q ∧ Gap G K q (k+1) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨n-1,by omega⟩
  have hi : Inside S f := fun i => (hw.1 _).2 (Or.inr ⟨i,rfl⟩)
  have no' : NoPath G ((n+1)+1) := no
  obtain ⟨y,hy⟩ := private_first hn hm hf hi (no_shorter_inside (n := n+1) (by omega) hm no')
  change PrivateAt G S (f a) y at hy
  obtain ⟨p,hp,hhead,htail⟩ := prepend_induced_with_positions (by omega) hf y
    (fun i e => hy.1 (e.symm ▸ hi i)) hy.2.1
    (fun i hi0 => hy.2.2 _ (hi i) (hf.1.ne (fun eq => by
      have ee := congrArg Fin.val eq
      change i.val=0 at ee
      omega)))
  let q : Fin n → V := fun i => p i.castSucc
  have hq : InducedPath G q := ⟨fun i j e => Fin.ext (congrArg (fun x : Fin (n+1) => x.val) (hp.1 e)),fun i j h => hp.2 i.castSucc j.castSucc h⟩
  have qzero : q a=y := hhead
  have qtail (i : Fin n) (h : 0 < i.val) : q i=f ⟨i.val-1,by omega⟩ :=
    htail i.castSucc h
  let T := insert y (S.erase (f b))
  refine ⟨T,q,swap_tip hn hm hf hi hy no,hq,⟨?_,?_⟩,?_⟩
  · intro x
    have keep : ∀ i : Fin n, i≠b → ∃ j : Fin n, q j=f i := by
      intro i ne
      have hn' : i.val+1<n := by
        by_contra! hh
        apply ne
        apply Fin.ext
        change i.val=n-1
        omega
      let j : Fin n := ⟨i.val+1,hn'⟩
      refine ⟨j,?_⟩
      rw [qtail j (by change 0 < i.val+1; omega)]
      congr 1
    have inT : ∀ j : Fin n, q j∈T := by
      intro j
      by_cases h : j.val=0
      · have e : j=a := Fin.ext h
        rw [e,qzero]
        exact Finset.mem_insert_self _ _
      · have hpos : 0 < j.val := by omega
        rw [qtail j hpos]
        apply Finset.mem_insert_of_mem
        apply Finset.mem_erase.mpr
        refine ⟨hf.1.ne (fun e => ?_),hi _⟩
        have ee := congrArg Fin.val e
        change j.val-1=n-1 at ee
        omega
    constructor
    · intro h
      rcases Finset.mem_insert.mp h with e|e
      · exact Or.inr ⟨a,qzero.trans e.symm⟩
      · have ge := Finset.mem_erase.mp e
        rcases (hw.1 x).mp ge.2 with hK|⟨i,eq⟩
        · exact Or.inl hK
        · have ne : i≠b := fun e => ge.1 (eq.symm.trans (congrArg f e))
          obtain ⟨j,ej⟩ := keep i ne
          exact Or.inr ⟨j,ej.trans eq⟩
    · rintro (hh|⟨j,rfl⟩)
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun e => hw.2 b (e ▸ hh), (hw.1 x).mpr (Or.inl hh)⟩)
      · exact inT j
  · intro i hmem
    by_cases hi0 : i.val=0
    · have e : i=a := Fin.ext hi0
      rw [e,qzero] at hmem
      exact hy.1 ((hw.1 y).mpr (Or.inl hmem))
    · rw [qtail i (by omega)] at hmem
      exact hw.2 _ hmem
  · intro i hiK x hx
    by_cases hi0 : i.val=0
    · have e : i=a := Fin.ext hi0
      rw [e,qzero]
      exact hy.2.2 _ ((hw.1 x).mpr (Or.inl hx)) (fun e => hw.2 a (e ▸ hx))
    · rw [qtail i (by omega)]
      exact hg _ (by simp; omega) x hx

set_option maxHeartbeats 4000000 in
private theorem run_slides {n : ℕ} (hn : 2≤n) {S K : Finset V} {f : Fin n → V}
    (hm : MinimalSize G S) (hf : InducedPath G f) (hw : Window S K f)
    (no : NoPath G (n+2)) (k : ℕ) (hk : k≤n) :
    ∃ (T : Finset V) (q : Fin n → V),
      MinimalSize G T ∧ InducedPath G q ∧ Window T K q ∧ Gap G K q k := by
  induction k with
  | zero => exact ⟨S,f,hm,hf,hw,fun i hi => (Nat.not_lt_zero i.val hi).elim⟩
  | succ k ih =>
    obtain ⟨T,q,hT,hq,hW,hG⟩ := ih (by omega)
    exact slide hn hT hq hW hG no

set_option maxHeartbeats 4000000 in
private theorem all_gap {n : ℕ} (hn : 2≤n) {T K : Finset V} {q : Fin n → V}
    (hT : CD G T) (hw : Window T K q) (hg : Gap G K q n) : K=∅ := by
  let a : Fin n := ⟨0,by omega⟩
  let u : (T : Set V) := ⟨q a,(hw.1 _).mpr (Or.inr ⟨a,rfl⟩)⟩
  have prop : ∀ {s t : (T : Set V)}, (G.induce (T : Set V)).Walk s t →
      (∃ i,q i=s.val) → ∃ i,q i=t.val := by
    intro s t p
    induction p with
    | nil => exact id
    | @cons s t r e p ih =>
      rintro ⟨i,eq⟩
      apply ih
      rcases (hw.1 _).mp t.property with hv|hv
      · have edge : G.Adj s.val t.val := e
        exact (hg i i.isLt _ hv (eq.symm ▸ edge)).elim
      · exact hv
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  let v : (T : Set V) := ⟨x,(hw.1 _).mpr (Or.inl hx)⟩
  obtain ⟨p⟩ := hT.1 u v
  obtain ⟨i,eq⟩ := prop p ⟨a,rfl⟩
  exact hw.2 i (eq.symm ▸ hx)

set_option maxHeartbeats 4000000 in
theorem connected_domination_decomposition (G : SimpleGraph V) (hc : G.Connected)
    (n : ℕ) (hn : 2≤n) (no : NoPath G (n+2)) :
    (∃ S, CD G S ∧ NoPathIn G S n) ∨
      ∃ H : Hole G (n+2), ∀ x, Outside H.c x → ∃ i, G.Adj x (H.c i) := by
  classical
  obtain ⟨S,hm⟩ := exists_minimalSize hc
  by_cases hs : NoPathIn G S n
  · exact Or.inl ⟨S,hm.1,hs⟩
  · obtain ⟨f,hf,hi⟩ := Classical.not_not.mp hs
    let K := S.filter (fun x => ¬∃ i, f i=x)
    have hw : Window S K f := by
      refine ⟨?_,?_⟩
      · intro x
        constructor
        · intro hx
          by_cases h : ∃ i,f i=x
          · exact Or.inr h
          · exact Or.inl (Finset.mem_filter.mpr ⟨hx,h⟩)
        · rintro (h|⟨i,rfl⟩)
          · exact (Finset.mem_filter.mp h).1
          · exact hi i
      · exact fun i h => (Finset.mem_filter.mp h).2 ⟨i,rfl⟩
    obtain ⟨T,q,hT,_,hW,hG⟩ := run_slides hn hm hf hw no n (le_refl _)
    have empty := all_gap hn hT.1 hW hG
    have spans : ∀ x∈S, ∃ i,f i=x := by
      intro x hx
      simpa [empty] using (hw.1 x).mp hx
    have no' := no_shorter_inside (n := n+1) (by omega) hm no
    obtain ⟨y,hy⟩ := private_first hn hm hf hi no'
    obtain ⟨z,hz⟩ := private_last hn hm hf hi no'
    obtain ⟨H,hcarry⟩ := cycle_of_private_tips hn hf hi hy hz no
    have carry : ∀ x∈S, ∃ j,H.c j=x := fun x hx => by
      obtain ⟨i,ei⟩ := spans x hx
      obtain ⟨j,ej⟩ := hcarry i
      exact ⟨j,ej.trans ei⟩
    refine Or.inr ⟨H,fun x hx => ?_⟩
    rcases hm.1.2 x with h|⟨v,hv,e⟩
    · obtain ⟨j,hj⟩ := carry x h
      exact (hx j hj.symm).elim
    · obtain ⟨j,hj⟩ := carry v hv
      exact ⟨j,hj.symm ▸ e⟩

end Graffiti133Camby
end OMA133_CambyCycleDecomp133



section OMA133_P8HeawoodCertBase
namespace Graffiti133P8Heawood
open Graffiti133NoFive

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def edgeRel {n : ℕ} (es : List (ℕ × ℕ)) (i j : Fin n) : Prop :=
  (i.val,j.val) ∈ es ∨ (j.val,i.val) ∈ es

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
instance {n : ℕ} (es : List (ℕ × ℕ)) : DecidableRel (edgeRel (n:=n) es) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def edgeAnchor : List (ℕ × ℕ) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(0,7),(4,7),(0,8),(6,8)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def edgeCore : List (ℕ × ℕ) :=
  edgeAnchor ++ [(1,9),(5,9),(2,10),(6,10),(7,11),(3,12),(8,12),(10,11)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def edgeHeawood : List (ℕ × ℕ) := edgeCore ++ [(9,13),(11,13),(12,13)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def Anchor : Fin 9 → Fin 9 → Prop := edgeRel edgeAnchor
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
instance : DecidableRel Anchor := inferInstanceAs (DecidableRel (edgeRel edgeAnchor))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def Core : Fin 13 → Fin 13 → Prop := edgeRel edgeCore
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
instance : DecidableRel Core := inferInstanceAs (DecidableRel (edgeRel edgeCore))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def Heawood : Fin 14 → Fin 14 → Prop := edgeRel edgeHeawood
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
instance : DecidableRel Heawood := inferInstanceAs (DecidableRel (edgeRel edgeHeawood))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def Profile (t : Fin 4) (i : Fin 9) : Bool :=
  decide (if t.val=0 then i.val=1 ∨ i.val=5 else
    if t.val=1 then i.val=2 ∨ i.val=6 else
    if t.val=2 then i.val=7 else i.val=3 ∨ i.val=8)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def ext {n : ℕ} (R : Fin n → Fin n → Prop) (b : Fin n → Bool)
    (i j : Fin (n+1)) : Prop :=
  if hi : i.val < n then
    if hj : j.val < n then R ⟨i.val,hi⟩ ⟨j.val,hj⟩ else b ⟨i.val,hi⟩=true
  else if hj : j.val < n then b ⟨j.val,hj⟩=true else False

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
instance {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (b : Fin n → Bool) :
    DecidableRel (ext R b) := by
  intro i j
  unfold ext
  split <;> split <;> infer_instance

@[simp] theorem ext_old {n : ℕ} (R : Fin n → Fin n → Prop) (b : Fin n → Bool)
    (i j : Fin n) : ext R b i.castSucc j.castSucc ↔ R i j := by
  simp [ext,i.isLt,j.isLt]

@[simp] theorem ext_from_old {n : ℕ} (R : Fin n → Fin n → Prop) (b : Fin n → Bool)
    (i : Fin n) : ext R b i.castSucc (Fin.last n) ↔ b i=true := by
  simp [ext,i.isLt]

@[simp] theorem ext_to_old {n : ℕ} (R : Fin n → Fin n → Prop) (b : Fin n → Bool)
    (i : Fin n) : ext R b (Fin.last n) i.castSucc ↔ b i=true := by
  simp [ext,i.isLt]

@[simp] theorem ext_last {n : ℕ} (R : Fin n → Fin n → Prop) (b : Fin n → Bool) :
    ¬ext R b (Fin.last n) (Fin.last n) := by simp [ext]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def pairMask (j : Fin 4) (e : Bool) : Fin 10 → Bool := fun k =>
  if h : k.val < 9 then Profile j ⟨k.val,h⟩ else e

@[simp] theorem pairMask_old (j : Fin 4) (e : Bool) (k : Fin 9) :
    pairMask j e k.castSucc = Profile j k := by simp [pairMask,k.isLt]

@[simp] theorem pairMask_new (j : Fin 4) (e : Bool) : pairMask j e (Fin.last 9) = e := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def AnchorPair (i j : Fin 4) (e : Bool) : Fin 11 → Fin 11 → Prop :=
  ext (ext Anchor (Profile i)) (pairMask j e)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
instance (i j : Fin 4) (e : Bool) : DecidableRel (AnchorPair i j e) :=
  inferInstanceAs (DecidableRel (ext (ext Anchor (Profile i)) (pairMask j e)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def AllowedPair (i j : Fin 4) (e : Bool) : Prop :=
  let a := min i.val j.val
  let b := max i.val j.val
  (a=0 ∧ 1≤b ∧ e=false) ∨
  (a=1 ∧ b=2 ∧ e=true) ∨
  (a=1 ∧ b=3 ∧ e=false) ∨
  (a=2 ∧ (b=2 ∨ b=3 ∧ e=false))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
instance (i j : Fin 4) (e : Bool) : Decidable (AllowedPair i j e) :=
  inferInstanceAs (Decidable (_ ∨ _))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def InjectiveFin {n m : ℕ} (p : Fin n → Fin m) : Prop :=
  ∀ i j, p i = p j → i=j
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
instance {n m : ℕ} (p : Fin n → Fin m) : Decidable (InjectiveFin p) :=
  inferInstanceAs (Decidable (∀ i j, p i=p j → i=j))

structure Good {n : ℕ} (R : Fin n → Fin n → Prop) : Prop where
  h4 : ∀ i j a b, i≠j → a≠b → R i a → R j a → R i b → R j b → False
  h5 : ∀ p : Fin 5 → Fin n, InjectiveFin p → (∀ i, R (p i) (p (i+1))) → False
  h8 : ∀ p : Fin 8 → Fin n, InjectiveFin p →
    (∀ i j, i < j → (R (p i) (p j) ↔ i.val+1=j.val)) → False

inductive Cert (n : ℕ)
| pass
| four (i j a b : Fin n)
| five (p : Fin 5 → Fin n)
| eight (p : Fin 8 → Fin n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def Cert.Valid {n : ℕ} (R : Fin n → Fin n → Prop) (s : Prop) : Cert n → Prop
| .pass => s
| .four i j a b => i≠j ∧ a≠b ∧ R i a ∧ R j a ∧ R i b ∧ R j b
| .five p => InjectiveFin p ∧ ∀ i, R (p i) (p (i+1))
| .eight p => InjectiveFin p ∧ ∀ i j, i < j → (R (p i) (p j) ↔ i.val+1=j.val)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
instance {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (s : Prop) [Decidable s] :
    DecidablePred (Cert.Valid R s) := by
  intro c
  cases c <;> unfold Cert.Valid <;> infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem Cert.sound {n : ℕ} {R : Fin n → Fin n → Prop} {s : Prop}
    (c : Cert n) (ok : c.Valid R s) (h : Good R) : s := by
  cases c with
  | pass => exact ok
  | four i j a b =>
    obtain ⟨ij,ab,e1,e2,e3,e4⟩ := ok
    exact (h.h4 i j a b ij ab e1 e2 e3 e4).elim
  | five p => exact (h.h5 p ok.1 ok.2).elim
  | eight p => exact (h.h8 p ok.1 ok.2).elim

end Graffiti133P8Heawood
end OMA133_P8HeawoodCertBase

section OMA133_P8ModelLift133
namespace Graffiti133Eighth
open SimpleGraph Graffiti133 Graffiti133P8Heawood Finset
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}

structure Model (G : SimpleGraph V) (R : Fin n → Fin n → Prop) where
  f : Fin n → V
  inj : Function.Injective f
  adj (i j) : R i j ↔ G.Adj (f i) (f j)

namespace Model
variable {R : Fin n → Fin n → Prop} (M : Model G R)

set_option maxHeartbeats 3000000 in
def Fresh (v : V) := ∀ i, v ≠ M.f i

set_option maxHeartbeats 3000000 in
noncomputable def contacts (v : V) (i : Fin n) : Bool :=
  @decide (G.Adj v (M.f i)) (Classical.propDecidable _)

@[simp] theorem contacts_true (v : V) (i : Fin n) :
    M.contacts v i = true ↔ G.Adj v (M.f i) := by simp [contacts]

set_option maxHeartbeats 3000000 in
def extend (v : V) (hn : M.Fresh v) {B : Fin n → Bool}
    (hB : ∀ i, B i = true ↔ G.Adj v (M.f i)) : Model G (ext R B) where
  f := Fin.lastCases v M.f
  inj := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _; rfl
    · intro h
      exact (hn _ (by simpa using h)).elim
    · intro h
      exact (hn _ (by simpa using h.symm)).elim
    · intro h
      exact congrArg Fin.castSucc (M.inj (by simpa using h))
  adj := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [G.loopless]
    · simpa using hB j
    · simpa only [ext_from_old,Fin.lastCases_castSucc,Fin.lastCases_last,G.adj_comm] using hB i
    · simpa using M.adj i j

@[simp] theorem extend_f_old (v : V) (hn : M.Fresh v) {B : Fin n → Bool}
    (hB : ∀ i, B i = true ↔ G.Adj v (M.f i)) (i : Fin n) :
    (M.extend v hn hB).f i.castSucc = M.f i := by simp [extend]

@[simp] theorem extend_f_new (v : V) (hn : M.Fresh v) {B : Fin n → Bool}
    (hB : ∀ i, B i = true ↔ G.Adj v (M.f i)) :
    (M.extend v hn hB).f (Fin.last n) = v := by simp [extend]

end Model

end Graffiti133Eighth
end OMA133_P8ModelLift133

section OMA133_DominatingHex133
namespace Graffiti133DominatingHex
open SimpleGraph Graffiti133 Graffiti133Revisit Graffiti133NoFive Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

structure Frame (G : SimpleGraph V) extends Hole G 6 where
  h4 : FourCycleFree G
  no8 : ¬∃ p : Fin 8 → V, InducedPath G p
  dom : ∀ x, Outside c x → ∃ i, G.Adj x (c i)

namespace Frame
variable (F : Frame G)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
def Single (x : V) (i : Fin 6) : Prop :=
  Outside F.c x ∧ ∀ j, G.Adj x (F.c j) ↔ j=i
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
def Double (x : V) (i : Fin 6) : Prop :=
  Outside F.c x ∧ ∀ j, G.Adj x (F.c j) ↔ j=i ∨ j=i+1

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
def frontInd (i : Fin 3) : Fin 6 := i.castLE (by decide)
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
def Opp (x : V) (i : Fin 3) : Prop :=
  Outside F.c x ∧ ∀ j, G.Adj x (F.c j) ↔ j=frontInd i ∨ j=frontInd i+3

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
def Near (x : V) : Prop := Outside F.c x ∧ ∃ i, G.Adj x (F.c i)
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
def Far (x : V) : Prop := Outside F.c x ∧ ∀ i, ¬G.Adj x (F.c i)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 800000 in
private lemma allowed6 : ∀ b : Fin 6 → Bool,
    (∀ i, b i = true → b (i+2) = false) → (∃ i, b i = true) →
    (∃ i, ∀ j, b j=true ↔ j=i) ∨ (∃ i, ∀ j, b j=true ↔ j=i ∨ j=i+1) ∨
      (∃ i : Fin 3, ∀ j, b j=true ↔ j=frontInd i ∨ j=frontInd i+3) := by decide

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma step6 : ∀ i : Fin 6, Cyclic i (i+1) ∧ Cyclic (i+1) (i+2) ∧ i≠i+2 := by decide

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem classify {x : V} (hx : F.Near x) :
    (∃ i, F.Single x i) ∨ (∃ i, F.Double x i) ∨ ∃ i, F.Opp x i := by
  classical
  let b : Fin 6 → Bool := fun i => decide (G.Adj x (F.c i))
  have bt (i : Fin 6) : b i=true ↔ G.Adj x (F.c i) := by simp [b]
  have sep (i : Fin 6) (h : b i=true) : b (i+2)=false := by
    cases he : b (i+2)
    · rfl
    · have t := step6 i
      have eq := F.h4 (F.c i) (F.c (i+2)) x (F.c (i+1))
        (fun e => t.2.2 (F.inj e)) ((bt _).mp h).symm ((bt _).mp he).symm
        ((F.adj _ _).mpr t.1) ((F.adj _ _).mpr t.2.1).symm
      exact (hx.1 _ eq).elim
  obtain ⟨i,hi⟩ := hx.2
  rcases allowed6 b sep ⟨i,(bt _).mpr hi⟩ with a | a | a
  · obtain ⟨j,hj⟩ := a
    exact Or.inl ⟨j,hx.1,fun k => (bt k).symm.trans (hj k)⟩
  · obtain ⟨j,hj⟩ := a
    exact Or.inr (Or.inl ⟨j,hx.1,fun k => (bt k).symm.trans (hj k)⟩)
  · obtain ⟨j,hj⟩ := a
    exact Or.inr (Or.inr ⟨j,hx.1,fun k => (bt k).symm.trans (hj k)⟩)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem contact_forbid {x y : V} (hx : Outside F.c x) (hy : Outside F.c y)
    (e : G.Adj x y) {i j : Fin 6} (ex : G.Adj x (F.c i)) (ey : G.Adj y (F.c j)) :
    ¬Cyclic i j := by
  intro ed
  have h := F.h4 x (F.c j) y (F.c i) (hx j) e ey.symm ex ((F.adj _ _).mpr ed).symm
  exact hy _ h

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem stamp_uniq {x y z : V} {i : Fin 6} (hx : x ≠ F.c i)
    (ex : G.Adj x y) (ez : G.Adj x z) (no : ¬G.Adj y z)
    (hy : y = F.c i ∨ G.Adj y (F.c i)) (hz : z = F.c i ∨ G.Adj z (F.c i)) :
    y=z := by
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact hy.trans hz.symm
  · exact (no (hy.symm ▸ hz.symm)).elim
  · exact (no (hz.symm ▸ hy)).elim
  · exact F.h4 x (F.c i) y z hx ex hy.symm ez hz.symm


set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem exists_cycle {x : V} (hx : ¬Outside F.c x) : ∃ i, x=F.c i := by
  apply Classical.byContradiction
  intro no
  exact hx (fun i e => no ⟨i,e⟩)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem cycle_adj (i j : Fin 6) (h : Cyclic i j) : G.Adj (F.c i) (F.c j) :=
  (F.adj _ _).mpr h

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma cycle_path_at_most_two : ∀ i j : Fin 6, j≠i+3 →
    i=j ∨ Cyclic i j ∨ ∃ k, Cyclic i k ∧ Cyclic k j := by decide
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma cycle_path_three : ∀ i : Fin 6,
    Cyclic i (i+1) ∧ Cyclic (i+1) (i+2) ∧ Cyclic (i+2) (i+3) := by decide
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma cycle_neighbors : ∀ i j : Fin 6, Cyclic i j ↔ j=i+1 ∨ j=i+5 := by decide
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma cycle_distinct : ∀ i j : Fin 6, Cyclic i j → i≠j := by decide
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma cycle_step : ∀ i : Fin 6, Cyclic i (i+1) := by decide

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem cycle_dist_two (hc : G.Connected) {i j : Fin 6} (h : j≠i+3) :
    G.dist (F.c i) (F.c j) ≤ 2 := by
  rcases cycle_path_at_most_two i j h with rfl | e | ⟨k,e1,e2⟩
  · simpa only [dist_self] using Nat.zero_le 2
  · rw [dist_eq_one_iff_adj.mpr (F.cycle_adj _ _ e)]
    decide
  · have L := hc.dist_triangle (u:=F.c i) (v:=F.c k) (w:=F.c j)
    rw [dist_eq_one_iff_adj.mpr (F.cycle_adj _ _ e1),
      dist_eq_one_iff_adj.mpr (F.cycle_adj _ _ e2)] at L
    exact L

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem cycle_dist_three (hc : G.Connected) (i j : Fin 6) :
    G.dist (F.c i) (F.c j) ≤ 3 := by
  by_cases h : j=i+3
  · subst j
    have eq : i+2 ≠ i+3 := (by decide : ∀ i : Fin 6, i+2≠i+3) i
    have L := F.cycle_dist_two hc eq
    have tri := hc.dist_triangle (u:=F.c i) (v:=F.c (i+2)) (w:=F.c (i+3))
    rw [dist_eq_one_iff_adj.mpr (F.cycle_adj _ _ (cycle_path_three i).2.2)] at tri
    omega
  · exact (F.cycle_dist_two hc h).trans (by decide)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private theorem radius_to (G : SimpleGraph V) (v : V) (k : ℕ) (h : ∀ w,G.dist v w≤k) :
    catalogueRadiusNat G ≤ k := by
  classical
  unfold catalogueRadiusNat
  have hm : Finset.univ.sup (G.dist v) ∈ Finset.univ.image (fun u => Finset.univ.sup (G.dist u)) :=
    Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
  have hl := Finset.min_le hm
  have hs : Finset.univ.sup (G.dist v) ≤ k := Finset.sup_le_iff.mpr (fun w _ => h w)
  cases eq : (Finset.univ.image (fun u => Finset.univ.sup (G.dist u))).min with
  | top => exact Nat.zero_le _
  | coe d =>
    have h' : d ≤ Finset.univ.sup (G.dist v) := by simpa [eq] using hl
    exact h'.trans hs

/- An opposite spoke supplies a catalogueRadiusNat-three center when C6 dominates. -/
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem radius_three_of_opp (hc : G.Connected) {x : V} {i : Fin 3} (hx : F.Opp x i) :
    catalogueRadiusNat G ≤ 3 := by
  have all (j : Fin 6) : G.dist (F.c (frontInd i)) (F.c j)≤2 := by
    by_cases eq : j=frontInd i+3
    · subst j
      have h := hc.dist_triangle (u:=F.c (frontInd i)) (v:=x) (w:=F.c (frontInd i+3))
      rw [dist_eq_one_iff_adj.mpr ((hx.2 _).mpr (Or.inl rfl)).symm,
        dist_eq_one_iff_adj.mpr ((hx.2 _).mpr (Or.inr rfl))] at h
      exact h
    · exact F.cycle_dist_two hc eq
  apply radius_to G (F.c (frontInd i)) 3
  intro y
  by_cases out : Outside F.c y
  · obtain ⟨j,e⟩ := F.dom y out
    have hh := all j
    have h := hc.dist_triangle (u:=F.c (frontInd i)) (v:=F.c j) (w:=y)
    rw [dist_eq_one_iff_adj.mpr e.symm] at h
    omega
  · obtain ⟨j,rfl⟩ := F.exists_cycle out
    exact (all j).trans (by decide)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem only_single_double (hc : G.Connected) (hr : 3 < catalogueRadiusNat G) {x : V}
    (out : Outside F.c x) : (∃ i,F.Single x i) ∨ (∃ i,F.Double x i) := by
  rcases F.classify ⟨out,F.dom x out⟩ with s | d | ⟨i,h⟩
  · exact Or.inl s
  · exact Or.inr d
  · exact (Nat.not_le_of_gt hr (F.radius_three_of_opp hc h)).elim

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
def Witness (x : V) (i : Fin 6) : Prop :=
  F.Single x i ∧ 3 < G.dist (F.c (i+3)) x

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem exists_witness (hc : G.Connected) (hr : 3 < catalogueRadiusNat G) (i : Fin 6) :
    ∃ x,F.Witness x i := by
  classical
  have wx : ∃ x, 3 < G.dist (F.c (i+3)) x := by
    apply Classical.byContradiction
    intro no
    exact Nat.not_le_of_gt hr (radius_to G (F.c (i+3)) 3
      (fun x => Nat.le_of_not_gt (fun h => no ⟨x,h⟩)))
  obtain ⟨x,dx⟩ := wx
  have off : Outside F.c x := by
    intro j e
    exact Nat.not_le_of_gt dx (e.symm ▸ F.cycle_dist_three hc (i+3) j)
  have root (j : Fin 6) (e : G.Adj x (F.c j)) : j=i := by
    by_contra ne
    have test : ∀ i j : Fin 6, j≠i → j≠(i+3)+3 := by decide
    have d := F.cycle_dist_two hc (test i j ne)
    have tri := hc.dist_triangle (u:=F.c (i+3)) (v:=F.c j) (w:=x)
    rw [dist_eq_one_iff_adj.mpr e.symm] at tri
    omega
  obtain ⟨j,e⟩ := F.dom x off
  refine ⟨x,⟨off,fun k => ?_⟩,dx⟩
  exact ⟨root k,fun h => h.symm ▸ (root j e ▸ e)⟩

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma near_or_same : ∀ i j : Fin 6, ¬Cyclic i j → (j≠i+3) →
    ¬Cyclic (i+3) j → j=i := by decide

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem witness_contact (hc : G.Connected) {x y : V} {i j : Fin 6}
    (wx : F.Witness x i) (oy : Outside F.c y) (a : G.Adj x y)
    (b : G.Adj y (F.c j)) : j=i := by
  have n1 := F.contact_forbid wx.1.1 oy a ((wx.1.2 i).mpr rfl) b
  have lo : G.dist (F.c (i+3)) (F.c j) ≤ 1 → False := by
    intro d
    have h := hc.dist_triangle (u:=F.c (i+3)) (v:=F.c j) (w:=y)
    have k := hc.dist_triangle (u:=F.c (i+3)) (v:=y) (w:=x)
    rw [dist_eq_one_iff_adj.mpr b.symm] at h
    rw [dist_eq_one_iff_adj.mpr a.symm] at k
    have far := wx.2
    omega
  have n2 : j≠i+3 := by
    intro e
    subst j
    exact lo (by simpa only [dist_self] using Nat.zero_le 1)
  have n3 : ¬Cyclic (i+3) j := fun e => lo (dist_eq_one_iff_adj.mpr (F.cycle_adj _ _ e)).le
  exact near_or_same i j n1 n2 n3

open Graffiti133P8Heawood
open Graffiti133Eighth

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private def baseEdges : List (ℕ × ℕ) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(1,7),(2,8),(3,9),(4,10),(5,11)]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private def Base : Fin 12 → Fin 12 → Prop := edgeRel baseEdges
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private instance : DecidableRel Base := inferInstanceAs (DecidableRel (edgeRel baseEdges))
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private def site (t : Fin 5) : Fin 6 := ![2,3,4,2,3] t
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private def siteMask (t : Fin 5) (j : Fin 6) : Bool :=
  decide (j=site t ∨ (3≤t.val ∧ j=site t+1))
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private def xMask (b : Bool) (i : Fin 12) : Bool :=
  if i.val=0 then true else if i.val=6 then b else false
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private def yMask (t : Fin 5) (b : Bool) (i : Fin 13) : Bool :=
  if hi : i.val < 6 then siteMask t ⟨i.val,hi⟩
  else if i.val=12 then true
  else if t.val < 3 ∧ i.val=6+(site t).val then b else false
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private def testModel (t : Fin 5) (a b : Bool) : Fin 14 → Fin 14 → Prop :=
  ext (ext Base (xMask a)) (yMask t b)
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private instance (t : Fin 5) (a b : Bool) : DecidableRel (testModel t a b) :=
  inferInstanceAs (DecidableRel (ext (ext Base (xMask a)) (yMask t b)))

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private def p8 (t : Fin 5) (a : Bool) : Fin 8 → Fin 14 :=
  match t.val with
  | 0 => if a then ![6,12,13,2,3,4,5,11] else ![6,0,12,13,2,3,4,10]
  | 1 => ![7,1,0,12,13,3,4,10]
  | 2 => if a then ![6,12,13,4,3,2,1,7] else ![6,0,12,13,4,3,2,8]
  | 3 => ![7,1,0,12,13,3,4,10]
  | _ => ![8,2,1,0,12,13,4,10]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma test_cert : ∀ (t : Fin 5) (a b : Bool),
    (Cert.eight (p8 t a)).Valid (testModel t a b) False := by decide

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma base_cc : ∀ i j : Fin 6, Base (i.castAdd 6) (j.castAdd 6) ↔ Cyclic i j := by decide
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma base_cw : ∀ i j : Fin 6, Base (i.castAdd 6) (j.natAdd 6) ↔ i=j := by decide
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma base_wc : ∀ i j : Fin 6, Base (i.natAdd 6) (j.castAdd 6) ↔ j=i := by decide
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma base_ww : ∀ i j : Fin 6, ¬Base (i.natAdd 6) (j.natAdd 6) := by decide

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private def baseModel (hc : G.Connected) (w : Fin 6 → V) (hw : ∀ i,F.Witness (w i) i) :
    Model G Base where
  f := fun i => @Fin.addCases 6 6 (fun _ => V) F.c w i
  inj := by
    intro i j
    refine Fin.addCases (m:=6) (n:=6) ?_ ?_ i
    · intro i
      refine Fin.addCases (m:=6) (n:=6) ?_ ?_ j
      · intro j e
        exact congrArg (Fin.castAdd 6) (F.inj (by simpa only [Fin.addCases_left] using e))
      · intro j e
        exact ((hw j).1.1 i (by simpa only [Fin.addCases_left,Fin.addCases_right] using e.symm)).elim
    · intro i
      refine Fin.addCases (m:=6) (n:=6) ?_ ?_ j
      · intro j e
        exact ((hw i).1.1 j (by simpa only [Fin.addCases_left,Fin.addCases_right] using e)).elim
      · intro j e
        have eq : w i=w j := by simpa only [Fin.addCases_right] using e
        exact congrArg (Fin.natAdd 6) ((hw j).1.2 i |>.mp (eq ▸ ((hw i).1.2 i).mpr rfl))
  adj := by
    intro i j
    refine Fin.addCases (m:=6) (n:=6) ?_ ?_ i
    · intro i
      refine Fin.addCases (m:=6) (n:=6) ?_ ?_ j
      · intro j
        simpa only [Fin.addCases_left] using (base_cc i j).trans (F.adj i j).symm
      · intro j
        simp only [Fin.addCases_left,Fin.addCases_right]
        rw [G.adj_comm]
        exact (base_cw i j).trans ((hw j).1.2 i).symm
    · intro i
      refine Fin.addCases (m:=6) (n:=6) ?_ ?_ j
      · intro j
        simpa only [Fin.addCases_left,Fin.addCases_right] using (base_wc i j).trans ((hw i).1.2 j).symm
      · intro j
        simp only [Fin.addCases_right]
        apply iff_of_false (base_ww i j)
        intro e
        have he : j=i := F.witness_contact hc (hw i) (hw j).1.1 e (((hw j).1.2 j).mpr rfl)
        subst j
        exact G.loopless.irrefl _ e

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma profile_case : ∀ b : Fin 6 → Bool,
    b 0=false → b 1=false → b 5=false →
    ((∃ i,∀ j,b j=true ↔ j=i) ∨ (∃ i,∀ j,b j=true ↔ j=i ∨ j=i+1)) →
    ∃ t : Fin 5, ∀ j,siteMask t j=b j := by decide

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private theorem exterior_profile (hc : G.Connected) (hr : 3 < catalogueRadiusNat G) {x y : V}
    (sx : F.Single x 0) (oy : Outside F.c y) (ed : G.Adj x y) (ny : ¬G.Adj y (F.c 0)) :
    ∃ t : Fin 5, ∀ j,siteMask t j=true ↔ G.Adj y (F.c j) := by
  classical
  let b (j : Fin 6) := decide (G.Adj y (F.c j))
  have bb (j : Fin 6) : b j=true ↔ G.Adj y (F.c j) := by simp [b]
  have np (j : Fin 6) (p : Cyclic 0 j) : b j=false := Bool.eq_false_iff.mpr (fun e =>
    F.contact_forbid sx.1 oy ed ((sx.2 _).mpr rfl) ((bb j).mp e) p)
  have sh : (∃ i,∀ j,b j=true ↔ j=i) ∨ (∃ i,∀ j,b j=true ↔ j=i ∨ j=i+1) := by
    rcases F.only_single_double hc hr oy with ⟨i,h⟩ | ⟨i,h⟩
    · exact Or.inl ⟨i,fun j => (bb j).trans (h.2 j)⟩
    · exact Or.inr ⟨i,fun j => (bb j).trans (h.2 j)⟩
  obtain ⟨t,h⟩ := profile_case b (Bool.eq_false_iff.mpr (fun e => ny ((bb _).mp e)))
    (np 1 (by decide)) (np 5 (by decide)) sh
  exact ⟨t,fun j => h j ▸ bb j⟩

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma profile_singleton_check : ∀ (t : Fin 5) (i : Fin 6),
    (∀ j,siteMask t j=true ↔ j=i) → t.val < 3 ∧ i=site t := by decide
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma mask_base_x : ∀ (a : Bool) (i : Fin 6), xMask a (i.castAdd 6)=decide (i=0) := by decide
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma mask_base_w : ∀ (a : Bool) (i : Fin 6), xMask a (i.natAdd 6)=(if i=0 then a else false) := by decide
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma mask_add_c : ∀ (t : Fin 5) (b : Bool) (i : Fin 6),
    yMask t b (i.castAdd 6).castSucc=siteMask t i := by decide
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma mask_add_w : ∀ (t : Fin 5) (b : Bool) (i : Fin 6),
    yMask t b (i.natAdd 6).castSucc=(if t.val < 3 ∧ i=site t then b else false) := by decide
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma mask_add_last : ∀ (t : Fin 5) (b : Bool), yMask t b (Fin.last 12)=true := by decide

/- A singleton in the catalogueRadiusNat-four geometry has no exterior edge to a
vertex that misses its anchor. The certificate is the 7 explicit P8s. -/
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem singleton_neighbors_zero (hc : G.Connected) (hr : 3 < catalogueRadiusNat G) {x y : V}
    (sx : F.Single x 0) (oy : Outside F.c y) (ed : G.Adj x y) : G.Adj y (F.c 0) := by
  classical
  apply Classical.byContradiction
  intro ny
  obtain ⟨t,ht⟩ := F.exterior_profile hc hr sx oy ed ny
  choose w hw using F.exists_witness hc hr
  let M := F.baseModel hc w hw
  have cMap (i : Fin 6) : M.f (i.castAdd 6)=F.c i := by simp only [M,baseModel,Fin.addCases_left]
  have wMap (i : Fin 6) : M.f (i.natAdd 6)=w i := by simp only [M,baseModel,Fin.addCases_right]
  have xoff (i : Fin 6) : x≠w i := by
    intro eq
    have ei : (0:Fin 6)=i := (hw i).1.2 0 |>.mp (eq ▸ ((sx.2 0).mpr rfl))
    obtain ⟨j,ej⟩ := F.dom y oy
    have eJ : j=i := F.witness_contact hc (eq.symm ▸ hw i) oy ed ej
    exact ny ((eJ.trans ei.symm) ▸ ej)
  have yoff (i : Fin 6) : y≠w i := by
    intro eq
    have ei : (0:Fin 6)=i := F.witness_contact hc (eq.symm ▸ hw i) sx.1 ed.symm ((sx.2 0).mpr rfl)
    exact ny (ei.symm ▸ (eq.symm ▸ ((hw i).1.2 i).mpr rfl))
  let a := decide (G.Adj x (w 0))
  let b := decide (G.Adj y (w (site t)))
  have xFresh : M.Fresh x := by
    intro i
    refine Fin.addCases (m:=6) (n:=6) ?_ ?_ i
    · intro j; rw [cMap]; exact sx.1 j
    · intro j; rw [wMap]; exact xoff j
  have xHit (i : Fin 12) : xMask a i=true ↔ G.Adj x (M.f i) := by
    refine Fin.addCases (m:=6) (n:=6) ?_ ?_ i
    · intro j; rw [cMap,mask_base_x,decide_eq_true_eq,sx.2]
    · intro j
      rw [wMap,mask_base_w]
      by_cases eq : j=0
      · subst j; simp [a]
      · have ee : ¬G.Adj x (w j) := fun e => eq
          (F.witness_contact hc (hw j) sx.1 e.symm ((sx.2 0).mpr rfl)).symm
        simp [eq,ee]
  let T := M.extend x xFresh xHit
  have yFresh : T.Fresh y := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [T,Model.extend_f_new] using ed.ne.symm
    · rw [show T.f j.castSucc=M.f j from M.extend_f_old x xFresh xHit j]
      refine Fin.addCases (m:=6) (n:=6) ?_ ?_ j
      · intro i; rw [cMap]; exact oy i
      · intro i; rw [wMap]; exact yoff i
  have yHit (i : Fin 13) : yMask t b i=true ↔ G.Adj y (T.f i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [mask_add_last,T,Model.extend_f_new,ed.symm,iff_true]
    · rw [show T.f j.castSucc=M.f j from M.extend_f_old x xFresh xHit j]
      refine Fin.addCases (m:=6) (n:=6) ?_ ?_ j
      · intro i; rw [cMap,mask_add_c]; exact ht i
      · intro i
        rw [wMap,mask_add_w]
        by_cases ok : t.val < 3 ∧ i=site t
        · have e := ok.2
          rw [if_pos ok,e]
          simp [b]
        · have no : ¬G.Adj y (w i) := by
            intro yW
            have loc (j : Fin 6) (ej : G.Adj y (F.c j)) : j=i :=
              F.witness_contact hc (hw i) oy yW.symm ej
            obtain ⟨j,e⟩ := F.dom y oy
            have snd : ∀ j,siteMask t j=true ↔ j=i :=
              fun j => ⟨fun h => loc j ((ht j).mp h),fun h => (ht j).mpr (h.symm ▸ (loc _ e ▸ e))⟩
            exact ok (profile_singleton_check t i snd)
          simp [ok,no]
  let U := T.extend y yFresh yHit
  have cv := test_cert t a b
  apply F.no8
  exact ⟨U.f ∘ p8 t a,U.inj.comp (fun {_ _} => cv.1 _ _),
    fun i j h => (U.adj _ _).symm.trans (cv.2 _ _ h)⟩

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma rotate_inj (a : Fin 6) : Function.Injective (fun j : Fin 6 => a+j) := by
  intro u v h
  have h' : ∀ a u v : Fin 6, a+u=a+v → u=v := by decide
  exact h' a u v h
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma rotate_rel : ∀ a i j : Fin 6, Cyclic (a+i) (a+j) ↔ Cyclic i j := by decide
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma rotate_surj : ∀ a j : Fin 6, ∃ i, a+i=j := by decide
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma rotate_center : ∀ a j : Fin 6, a+j=a ↔ j=0 := by decide

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private def rotated (a : Fin 6) : Frame G where
  c := fun j => F.c (a+j)
  inj := F.inj.comp (rotate_inj a)
  adj i j := (F.adj _ _).trans (rotate_rel _ _ _)
  h4 := F.h4
  no8 := F.no8
  dom := by
    intro x out
    have off (j : Fin 6) : x≠F.c j := by
      obtain ⟨i,hi⟩ := rotate_surj a j
      exact hi ▸ out i
    obtain ⟨j,e⟩ := F.dom x off
    obtain ⟨i,hi⟩ := rotate_surj a j
    exact ⟨i,hi.symm ▸ e⟩

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem singleton_neighbors (hc : G.Connected) (hr : 3 < catalogueRadiusNat G) {x y : V} {i : Fin 6}
    (sx : F.Single x i) (oy : Outside F.c y) (exy : G.Adj x y) : G.Adj y (F.c i) := by
  let H := F.rotated i
  have hs : H.Single x 0 := by
    refine ⟨fun j => sx.1 _,fun j => ?_⟩
    change G.Adj x (F.c (i+j)) ↔ j=0
    exact (sx.2 _).trans (rotate_center _ _)
  have hy : Outside H.c y := fun j => oy _
  have h := H.singleton_neighbors_zero hc hr hs hy exy
  change G.Adj y (F.c (i+0)) at h
  simpa using h

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem local_single_bound (hc : G.Connected) (hr : 3 < catalogueRadiusNat G) {x : V} {i : Fin 6}
    (hx : F.Single x i) : localIndependence G x≤1 := by
  classical
  apply Finset.sup_le_iff.mpr
  intro A hA
  obtain ⟨hN,hI⟩ := Graffiti133Pentagon.PentagonFrame.memLocalSet.mp hA
  have seat (u : V) (hu : u∈A) : u=F.c i ∨ G.Adj u (F.c i) := by
    by_cases off : Outside F.c u
    · exact Or.inr (F.singleton_neighbors hc hr hx off (hN _ hu))
    · obtain ⟨j,rfl⟩ := F.exists_cycle off
      exact Or.inl (congrArg F.c ((hx.2 j).mp (hN _ hu)))
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact F.stamp_uniq (hx.1 i) (hN _ ha) (hN _ hb) (hI _ ha _ hb) (seat _ ha) (seat _ hb)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma double_seats : ∀ i j : Fin 6, ¬Cyclic i j → ¬Cyclic (i+1) j →
    j=i+3 ∨ j=i+4 := by decide

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem local_double_bound {x : V} {i : Fin 6} (hx : F.Double x i) :
    localIndependence G x≤3 := by
  classical
  obtain ⟨A,hA,eq⟩ := Graffiti133Pentagon.PentagonFrame.maxLocalSet (G:=G) x
  obtain ⟨hN,hI⟩ := Graffiti133Pentagon.PentagonFrame.memLocalSet.mp hA
  let T : Finset (Fin 6) := {i,i+3,i+4}
  have seat (y : V) (hy : y∈A) : ∃ j ∈ T, y=F.c j ∨ G.Adj y (F.c j) := by
    have e := hN _ hy
    by_cases out : Outside F.c y
    · obtain ⟨j,hj⟩ := F.dom y out
      have hj1 := F.contact_forbid hx.1 out e ((hx.2 _).mpr (Or.inl rfl)) hj
      have hj2 := F.contact_forbid hx.1 out e ((hx.2 _).mpr (Or.inr rfl)) hj
      rcases double_seats i j hj1 hj2 with rfl | rfl
      · exact ⟨i+3,by simp [T],Or.inr hj⟩
      · exact ⟨i+4,by simp [T],Or.inr hj⟩
    · obtain ⟨j,rfl⟩ := F.exists_cycle out
      refine ⟨i,by simp [T],?_⟩
      rcases (hx.2 j).mp e with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ((F.adj _ _).mpr (cycle_step i)).symm
  let f (y : V) := if h : y∈A then Classical.choose (seat y h) else i
  have hs {y : V} (h : y∈A) : f y∈T ∧ (y=F.c (f y) ∨ G.Adj y (F.c (f y))) := by
    simpa only [f,dif_pos h] using Classical.choose_spec (seat y h)
  have inj : Set.InjOn f (↑A : Set V) := by
    intro y hy z hz he
    exact F.stamp_uniq (hx.1 (f y)) (hN _ hy) (hN _ hz) (hI _ hy _ hz)
      (hs hy).2 (he.symm ▸ (hs hz).2)
  have hT : T.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  exact eq ▸ (Finset.card_le_card_of_injOn f (fun _ h => (hs h).1) inj).trans hT

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private def Stamp (y : V) (j : Fin 6) : Prop :=
  y = F.c j ∨ (Outside F.c y ∧ G.Adj y (F.c j))

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private theorem stamp_single {x y z : V} {j : Fin 6} (hne : x ≠ F.c j)
    (ey : G.Adj x y) (ez : G.Adj x z) (no : ¬G.Adj y z)
    (sy : F.Stamp y j) (sz : F.Stamp z j) : y = z := by
  refine F.stamp_uniq hne ey ez no ?_ ?_
  · exact sy.imp id (fun h => h.2)
  · exact sz.imp id (fun h => h.2)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private noncomputable def singleSite (F : Frame G) (i : Fin 6) : Finset V := by
  classical exact Finset.univ.filter (fun x => F.Single x i)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma site_mem (F : Frame G) {i : Fin 6} {x : V} :
    x ∈ singleSite F i ↔ F.Single x i := by
  classical simp [singleSite]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private theorem local_cycle_bound (F : Frame G) (hc : G.Connected)
    (hr : 3 < catalogueRadiusNat G) (i : Fin 6) :
    localIndependence G (F.c i) ≤ 2 + (singleSite F i).card := by
  classical
  apply Finset.sup_le_iff.mpr
  intro A hA
  obtain ⟨hN,hI⟩ := Graffiti133Pentagon.PentagonFrame.memLocalSet.mp hA
  let B := A \ singleSite F i
  let seats : Finset (Fin 6) := {i+1,i+5}
  have label (w : V) (hw : w ∈ B) : ∃ j, Cyclic i j ∧ F.Stamp w j := by
    have e := hN w (Finset.mem_sdiff.mp hw).1
    by_cases out : Outside F.c w
    · rcases F.only_single_double hc hr out with ⟨j,hj⟩ | ⟨j,hj⟩
      · have he := (hj.2 i).mp e.symm
        exact ((Finset.mem_sdiff.mp hw).2 ((site_mem F).mpr (he.symm ▸ hj))).elim
      · rcases (hj.2 i).mp e.symm with he | he
        · have m : Cyclic i (j+1) := (cycle_neighbors _ _).mpr (Or.inl (by rw [he]))
          exact ⟨j+1,m,Or.inr ⟨out,(hj.2 _).mpr (Or.inr rfl)⟩⟩
        · have m : Cyclic i j := (cyclic_symm _ _).mpr ((cycle_neighbors _ _).mpr (Or.inl he))
          exact ⟨j,m,Or.inr ⟨out,(hj.2 _).mpr (Or.inl rfl)⟩⟩
    · obtain ⟨j,hj⟩ : ∃ j, w = F.c j := by
        apply Classical.byContradiction
        intro no
        exact out (fun j eq => no ⟨j,eq⟩)
      exact ⟨j,(F.adj _ _).mp (hj ▸ e),Or.inl hj⟩
  let f (w : V) := if hw : w ∈ B then Classical.choose (label w hw) else i
  have fs (w : V) (hw : w ∈ B) : Cyclic i (f w) ∧ F.Stamp w (f w) := by
    simpa only [f,dif_pos hw] using Classical.choose_spec (label w hw)
  have hf (w : V) (hw : w ∈ B) : f w ∈ seats := by
    simpa [seats] using (cycle_neighbors _ _).mp (fs w hw).1
  have inj : Set.InjOn f (↑B : Set V) := by
    intro y hy z hz e
    have hyA := (Finset.mem_sdiff.mp hy).1
    have hzA := (Finset.mem_sdiff.mp hz).1
    have ne : F.c i ≠ F.c (f y) := F.inj.ne (cycle_distinct _ _ (fs y hy).1)
    exact F.stamp_single ne (hN _ hyA) (hN _ hzA) (hI _ hyA _ hzA)
      (fs y hy).2 (e.symm ▸ (fs z hz).2)
  have cb : B.card ≤ 2 := (Finset.card_le_card_of_injOn f hf inj).trans
    ((Finset.card_insert_le _ _).trans (by simp))
  have hInt := Finset.card_le_card (show A ∩ singleSite F i ⊆ singleSite F i from Finset.inter_subset_right)
  have hC : B.card + (A ∩ singleSite F i).card = A.card := Finset.card_sdiff_add_card_inter A _
  omega


set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private noncomputable def singles (F : Frame G) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ∃ i, F.Single x i)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma singles_iff (F : Frame G) (x : V) :
    x ∈ singles F ↔ ∃ i, F.Single x i := by classical simp [singles]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private noncomputable def core (F : Frame G) : Finset V := by
  classical
  exact (Finset.univ : Finset (Fin 6)).image F.c

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private noncomputable def fSite (F : Frame G) (x : V) : Fin 6 := by
  classical exact if h : ∃ i, F.Single x i then Classical.choose h else 0

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private theorem sum_sites (F : Frame G) : (∑ i, (singleSite F i).card) = (singles F).card := by
  classical
  have fiber (i : Fin 6) : singleSite F i = (singles F).filter (fun x => fSite F x = i) := by
    ext x
    rw [site_mem,Finset.mem_filter]
    have fvalid (h : x ∈ singles F) : F.Single x (fSite F x) := by
      have q := (singles_iff F x).mp h
      unfold fSite
      rw [dif_pos q]
      exact Classical.choose_spec q
    refine ⟨?_,fun ⟨h,he⟩ => he ▸ fvalid h⟩
    intro h
    have hS := (singles_iff F x).mpr ⟨i,h⟩
    exact ⟨hS,(h.2 _).mp (((fvalid hS).2 _).mpr rfl)⟩
  simpa only [fiber] using
    (Finset.card_eq_sum_card_fiberwise (s:=singles F) (t:=Finset.univ)
      (f:=fSite F) (fun _ _ => Finset.mem_univ _)).symm

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private noncomputable def charge (F : Frame G) (x : V) : ℕ := by
  classical exact ∑ i : Fin 6, if x = F.c i then (singleSite F i).card else 0

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private noncomputable def fee (F : Frame G) (x : V) : ℕ := by
  classical exact if x ∈ core F ∪ singles F then 1 else 0

/- A dominating induced hexagon imposes a strict density bound in the
ordinary-C4-free induced-P8-free class at catalogueRadiusNat at least four: sum of local independence plus six is at
most three times the order. -/
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem hex_budget (F : Frame G) (conn : G.Connected) (hr : 3 < catalogueRadiusNat G) :
    (∑ x, localIndependence G x) + 6 ≤ 3 * Fintype.card V := by
  classical
  have pointwise (x : V) : localIndependence G x + fee F x ≤ 3 + charge F x := by
    by_cases out : Outside F.c x
    · have b : fee F x ≤ 1 := by
        unfold fee
        split <;> omega
      rcases F.only_single_double conn hr out with ⟨i,h⟩ | ⟨i,h⟩
      · have l := F.local_single_bound conn hr h
        omega
      · have l := F.local_double_bound h
        have zz : fee F x=0 := by
          unfold fee
          apply if_neg
          intro hmem
          rcases Finset.mem_union.mp hmem with cc | ss
          · obtain ⟨j,_,he⟩ := Finset.mem_image.mp cc
            exact out j he.symm
          · obtain ⟨j,hj⟩ := (singles_iff F x).mp ss
            have q : i=j := (hj.2 _).mp ((h.2 _).mpr (Or.inl rfl))
            have r : i+1=j := (hj.2 _).mp ((h.2 _).mpr (Or.inr rfl))
            exact (by decide : ∀ i : Fin 6, i≠i+1) i (q.trans r.symm)
        omega
    · obtain ⟨i,e⟩ : ∃ i, x = F.c i := by
        apply Classical.byContradiction
        intro no
        exact out fun j e => no ⟨j,e⟩
      have hL := local_cycle_bound F conn hr i
      rw [← e] at hL
      have hl : (singleSite F i).card ≤ charge F x := by
        have hh := Finset.single_le_sum (f := fun j : Fin 6 =>
          if x = F.c j then (singleSite F j).card else 0) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
        simpa [charge,e] using hh
      have b : fee F x ≤ 1 := by
        unfold fee
        split <;> omega
      omega
  have disj : Disjoint (core F) (singles F) := by
    apply Finset.disjoint_left.mpr
    intro x hx hs
    obtain ⟨a,_,e⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi⟩ := (singles_iff F x).mp hs
    exact hi.1 a e.symm
  have hc : (core F).card = 6 := by
    unfold core
    rw [Finset.card_image_of_injective _ F.inj]
    simp
  have hfee : (∑ x, fee F x) = 6+(singles F).card := by
    have hF : (Finset.univ : Finset V).filter (fun x => x ∈ core F ∪ singles F) = core F ∪ singles F := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    simp only [fee,Finset.sum_ite,Finset.sum_const,Finset.sum_const_zero,nsmul_eq_mul,
      Nat.cast_id,mul_one,mul_zero,add_zero,hF,Finset.card_union_of_disjoint disj,hc]
  have hcharge : (∑ x, charge F x) = (singles F).card := by
    unfold charge
    rw [Finset.sum_comm]
    simp [sum_sites F]
  have h := Finset.sum_le_sum (s:=(Finset.univ : Finset V)) (fun x _ => pointwise x)
  have hu : (∑ x, localIndependence G x) + (6+(singles F).card) ≤
      3*Fintype.card V + (singles F).card := by
    simpa [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hfee,hcharge,
      Nat.mul_comm] using h
  omega

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private def path6 (i : Fin 6) (positive : Bool) : Fin 6 → Fin 7 :=
  ![6,i.castSucc,(i+(if positive then 1 else 5)).castSucc,
    (i+(if positive then 2 else 4)).castSucc,(i+3).castSucc,
    (i+(if positive then 4 else 2)).castSucc]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma normal6 : ∀ b : Fin 6 → Bool,
    ((∃ i, ∀ j,b j=true ↔ j=i) ∨ (∃ i, ∀ j,b j=true ↔ j=i ∨ j=i+1)) →
    ∃ i pos,
      (∀ a c : Fin 6,path6 i pos a=path6 i pos c → a=c) ∧
      (∀ a c : Fin 6,a < c → (ext (@Cyclic 6) b (path6 i pos a) (path6 i pos c) ↔ a.val+1=c.val)) ∧
      (∀ a : Fin 6,0 < a.val → (path6 i pos a).val < 6) := by decide


set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem P6_of_single_or_double {x : V} (hx : Outside F.c x)
    (kind : (∃ i, F.Single x i) ∨ ∃ i, F.Double x i) :
    ∃ p : Fin 6 → V, InducedPath G p := by
  classical
  let b : Fin 6 → Bool := fun i => decide (G.Adj x (F.c i))
  have bt (i : Fin 6) : b i=true ↔ G.Adj x (F.c i) := by simp [b]
  have shape : (∃ i, ∀ j,b j=true ↔ j=i) ∨ (∃ i,∀ j,b j=true ↔ j=i ∨ j=i+1) := by
    rcases kind with ⟨i,hi⟩ | ⟨i,hi⟩
    · exact Or.inl ⟨i,fun j => (bt j).trans (hi.2 j)⟩
    · exact Or.inr ⟨i,fun j => (bt j).trans (hi.2 j)⟩
  obtain ⟨i,pos,hi,he,_⟩ := normal6 b shape
  let M : Model G (@Cyclic 6) := ⟨F.c,F.inj,fun i j => (F.adj i j).symm⟩
  let T := M.extend x hx bt
  exact ⟨T.f ∘ path6 i pos,T.inj.comp (fun {_ _} => hi _ _),
    fun i j h => (T.adj _ _).symm.trans (he _ _ h)⟩

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
private lemma opp_near_site : ∀ a : Fin 6, ∀ b : Fin 3,
    ∃ j : Fin 6, (j=frontInd b ∨ j=frontInd b+3) ∧ (a=j ∨ Cyclic a j) := by decide

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem radius_two_of_all_opp (hc : G.Connected)
    (every : ∀ x,Outside F.c x → ∃ i,F.Opp x i)
    {x : V} {i : Fin 3} (hx : F.Opp x i) : catalogueRadiusNat G≤2 := by
  let a := frontInd i
  have all (j : Fin 6) : G.dist (F.c a) (F.c j)≤2 := by
    by_cases eq : j=a+3
    · subst j
      have h := hc.dist_triangle (u:=F.c a) (v:=x) (w:=F.c (a+3))
      rw [dist_eq_one_iff_adj.mpr ((hx.2 _).mpr (Or.inl rfl)).symm,
        dist_eq_one_iff_adj.mpr ((hx.2 _).mpr (Or.inr rfl))] at h
      exact h
    · exact F.cycle_dist_two hc eq
  apply radius_to G (F.c a) 2
  intro y
  by_cases out : Outside F.c y
  · obtain ⟨i,ho⟩ := every y out
    obtain ⟨j,site,near⟩ := opp_near_site a i
    have hit := (ho.2 j).mpr site
    have nearDist : G.dist (F.c a) (F.c j)≤1 := by
      rcases near with eq | e
      · rw [eq,dist_self]
        exact Nat.zero_le _
      · exact (dist_eq_one_iff_adj.mpr (F.cycle_adj _ _ e)).le
    have tri := hc.dist_triangle (u:=F.c a) (v:=F.c j) (w:=y)
    rw [dist_eq_one_iff_adj.mpr hit.symm] at tri
    omega
  · obtain ⟨j,rfl⟩ := F.exists_cycle out
    exact all j

/- A dominating C6 in a P6-free C4-free connected graph either spans or
provides a center of catalogueRadiusNat at most two, even when C5 is permitted. -/
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem P6free_hex_radius_two_or_spans (hc : G.Connected)
    (no6 : ¬∃ p : Fin 6 → V, InducedPath G p) :
    catalogueRadiusNat G≤2 ∨ Function.Surjective F.c := by
  classical
  by_cases sur : Function.Surjective F.c
  · exact Or.inr sur
  · have out : ∃ x,Outside F.c x := by
      apply Classical.byContradiction
      intro no
      apply sur
      intro x
      have e : ¬Outside F.c x := fun h => no ⟨x,h⟩
      obtain ⟨i,he⟩ := F.exists_cycle e
      exact ⟨i,he.symm⟩
    have every (x : V) (h : Outside F.c x) : ∃ i,F.Opp x i := by
      rcases F.classify ⟨h,F.dom x h⟩ with s | d | opp
      · exact (no6 (F.P6_of_single_or_double h (Or.inl s))).elim
      · exact (no6 (F.P6_of_single_or_double h (Or.inr d))).elim
      · exact opp
    obtain ⟨x,hx⟩ := out
    obtain ⟨i,hi⟩ := every x hx
    exact Or.inl (F.radius_two_of_all_opp hc every hi)



end Frame

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem dominating_hex_radius_or_strict_density (H : Hole G 6) (hc : G.Connected)
    (h4 : FourCycleFree G) (h8 : ¬∃ p : Fin 8 → V, InducedPath G p)
    (dom : ∀ x, Outside H.c x → ∃ i, G.Adj x (H.c i)) :
    catalogueRadiusNat G ≤ 3 ∨ (∑ x, localIndependence G x) + 6 ≤ 3 * Fintype.card V := by
  by_cases hr : catalogueRadiusNat G≤3
  · exact Or.inl hr
  · let F : Frame G := ⟨H,h4,h8,dom⟩
    exact Or.inr (F.hex_budget hc (Nat.lt_of_not_ge hr))

end Graffiti133DominatingHex
end OMA133_DominatingHex133

section OMA133_DominatingOctagonAllowFive133
namespace Graffiti133Eighth
open SimpleGraph Graffiti133 Graffiti133NoFive Graffiti133P8Heawood Finset
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private abbrev Ring : Fin 8 → Fin 8 → Prop := Cyclic
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def OctWide (i j : Fin 8) : Prop := j=i+3 ∨ j=i+4 ∨ j=i+5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
instance : DecidableRel OctWide := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def One (i k : Fin 8) : Bool := decide (k=i)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def Two (i j k : Fin 8) : Bool := decide (k=i ∨ k=j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma common : ∀ i j : Fin 8, i≠j → ¬Ring i j → ¬OctWide i j →
    ∃ k,Ring i k ∧ Ring j k := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma noTri : ∀ i j k : Fin 8, Ring i j → Ring i k → Ring j k → False := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma sides : ∀ i j : Fin 8, Ring i j → j=i+1 ∨ j=i+7 := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def plus (i : Fin 8) : Fin 8 → Fin 9 :=
  ![Fin.last 8,i.castSucc,(i+1).castSucc,(i+2).castSucc,(i+3).castSucc,
    (i+4).castSucc,(i+5).castSucc,(i+6).castSucc]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def minus (i : Fin 8) : Fin 8 → Fin 9 :=
  ![Fin.last 8,i.castSucc,(i+7).castSucc,(i+6).castSucc,(i+5).castSucc,
    (i+4).castSucc,(i+3).castSucc,(i+2).castSucc]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma p1 : ∀ i, (Cert.eight (plus i)).Valid (ext Ring (One i)) False := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma p2 : ∀ i, (Cert.eight (minus i)).Valid (ext Ring (Two i (i+1))) False := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma p3 : ∀ i, (Cert.eight (plus i)).Valid (ext Ring (Two i (i+7))) False := by decide

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def wideModel (H : Hole G 8) : Model G (@Cyclic 8) :=
  ⟨H.c,H.inj,fun i j => (H.adj i j).symm⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem outside_octagon_wide_pair (H : Hole G 8) (h4 : FourCycleFree G)
    (h8 : ¬∃ p : Fin 8 → V, InducedPath G p)
    {x : V} (out : Outside H.c x) (contact : ∃ i, G.Adj x (H.c i)) :
    ∃ i j, OctWide i j ∧ G.Adj x (H.c i) ∧ G.Adj x (H.c j) := by
  classical
  apply Classical.byContradiction
  intro no
  let M := wideModel H
  let b := M.contacts x
  have tr (i) : b i=true ↔ G.Adj x (H.c i) := M.contacts_true x i
  have narrow (i j : Fin 8) (ij : i≠j) (ai : b i=true) (aj : b j=true) : Ring i j := by
    by_contra ni
    obtain ⟨k,ik,jk⟩ := common i j ij ni (fun w => no ⟨i,j,w,(tr _).mp ai,(tr _).mp aj⟩)
    exact out k (h4 _ _ _ _ (H.inj.ne ij) ((tr _).mp ai).symm ((tr _).mp aj).symm
      ((H.adj _ _).mpr ik) ((H.adj _ _).mpr jk))
  have rule (p : Fin 8 → Fin 9) (ok : (Cert.eight p).Valid (ext Ring b) False) : False := by
    let N := M.extend x out tr
    have inj : InjectiveFin p := ok.1
    exact h8 ⟨N.f ∘ p,N.inj.comp (fun {_ _} => inj _ _),
      fun i j lt => (N.adj _ _).symm.trans (ok.2 i j lt)⟩
  obtain ⟨i,ei⟩ := contact
  have bi := (tr i).mpr ei
  by_cases other : ∃ j, i≠j ∧ b j=true
  · obtain ⟨j,ij,bj⟩ := other
    have all (k) (hk : b k=true) : k=i ∨ k=j := by
      by_contra ne
      push Not at ne
      exact noTri i j k (narrow i j ij bi bj)
        (narrow i k ne.1.symm bi hk) (narrow j k ne.2.symm bj hk)
    have eq : b=Two i j := by
      funext k
      by_cases hk : k=i ∨ k=j
      · rw [show Two i j k=true by simp [Two,hk]]
        rcases hk with rfl | rfl <;> assumption
      · cases bk : b k
        · simp [Two,hk]
        · exact (hk (all _ bk)).elim
    rcases sides i j (narrow i j ij bi bj) with h | h
    · apply rule (minus i)
      rw [eq,h]
      exact p2 i
    · apply rule (plus i)
      rw [eq,h]
      exact p3 i
  · have eq : b=One i := by
      funext k
      by_cases h : k=i
      · simpa [One,h] using (h.symm ▸ bi : b k=true)
      · cases hk : b k
        · simp [One,h]
        · exact (other ⟨k,fun e => h e.symm,hk⟩).elim
    apply rule (plus i)
    rw [eq]
    exact p1 i

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private def Reach {n : ℕ} (R : Fin n → Fin n → Prop) : ℕ → Fin n → Fin n → Prop
| 0,i,j => i=j
| k+1,i,j => i=j ∨ ∃ u,R i u ∧ Reach R k u j
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private instance {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (k : ℕ) :
    DecidableRel (Reach R k) := by
  induction k with
  | zero => intro i j; exact inferInstanceAs (Decidable (i=j))
  | succ k ih =>
    intro i j
    letI : DecidableRel (Reach R k) := ih
    exact inferInstanceAs (Decidable (i=j ∨ ∃ u,R i u ∧ Reach R k u j))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma shortcut : ∀ i j : Fin 8, OctWide i j → ∀ k : Fin 8,
    Reach (ext Ring (Two i j)) 3 i.castSucc k.castSucc := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private lemma close_site : ∀ c i j : Fin 8, OctWide i j → Reach Ring 2 c i ∨ Reach Ring 2 c j := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem dist_le_reach {n : ℕ} {R : Fin n → Fin n → Prop} (f : Fin n → V)
    (edges : ∀ i j, R i j → G.Adj (f i) (f j)) (hc : G.Connected)
    {k : ℕ} {i j : Fin n} (p : Reach R k i j) : G.dist (f i) (f j) ≤ k := by
  induction k generalizing i j with
  | zero =>
    change i=j at p
    subst j
    simp
  | succ k ih =>
    change i=j ∨ ∃ u,R i u ∧ Reach R k u j at p
    rcases p with rfl | ⟨u,e,r⟩
    · simp [dist_self]
    · have old := ih r
      have tri := hc.dist_triangle (u:=f i) (v:=f u) (w:=f j)
      rw [dist_eq_one_iff_adj.mpr (edges _ _ e)] at tri
      omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem ext_subset {a b : Fin 8 → Bool}
    (sub : ∀ i,a i=true → b i=true) (i j : Fin 9) :
    ext Ring a i j → ext Ring b i j := by
  refine Fin.lastCases ?_ (fun k => ?_) i <;> refine Fin.lastCases ?_ (fun l => ?_) j
  · intro no
    exact (ext_last Ring a no).elim
  · simpa only [ext_to_old] using sub l
  · simpa only [ext_from_old] using sub k
  · simp

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem radius_bound (G : SimpleGraph V) (v : V) {k : ℕ} (h : ∀ w,G.dist v w ≤ k) :
    Graffiti133.catalogueRadiusNat G ≤ k := by
  classical
  unfold Graffiti133.catalogueRadiusNat
  have hm : Finset.univ.sup (G.dist v) ∈ Finset.univ.image (fun u => Finset.univ.sup (G.dist u)) :=
    Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
  have hl := Finset.min_le hm
  have ht : Finset.univ.sup (G.dist v) ≤ k := Finset.sup_le_iff.mpr (fun w _ => h w)
  cases hmin : (Finset.univ.image (fun u => Finset.univ.sup (G.dist u))).min with
  | top => exact Nat.zero_le _
  | coe d => exact (show d ≤ Finset.univ.sup (G.dist v) by simpa [hmin, Option.getD] using hl).trans ht

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem radius_le_three_or_spans_of_dominating_octagon_allow_five (H : Hole G 8) (hc : G.Connected)
    (h4 : FourCycleFree G) (h8 : ¬∃ p : Fin 8 → V, InducedPath G p)
    (dom : ∀ x, Outside H.c x → ∃ i, G.Adj x (H.c i)) :
    Graffiti133.catalogueRadiusNat G ≤ 3 ∨ Function.Surjective H.c := by
  classical
  by_cases sur : Function.Surjective H.c
  · exact Or.inr sur
  have fresh : ∃ x, Outside H.c x := by
    by_contra none
    apply sur
    intro x
    by_contra bad
    exact none ⟨x,fun i ei => bad ⟨i,ei.symm⟩⟩
  obtain ⟨x,out⟩ := fresh
  obtain ⟨i,j,wide,e1,e2⟩ := outside_octagon_wide_pair H h4 h8 out (dom x out)
  let M := wideModel H
  let N := M.extend x out (M.contacts_true x)
  have sub (k : Fin 8) (e : Two i j k=true) : M.contacts x k=true := by
    rcases (show k=i ∨ k=j by simpa [Two] using e) with rfl | rfl
    · exact (M.contacts_true _ _).mpr e1
    · exact (M.contacts_true _ _).mpr e2
  apply Or.inl
  apply radius_bound G (H.c i)
  intro v
  by_cases on : ∃ j, H.c j=v
  · obtain ⟨k,rfl⟩ := on
    have le := dist_le_reach N.f (fun a b e => (N.adj a b).mp (ext_subset sub a b e)) hc (shortcut i j wide k)
    simpa [N,M,wideModel] using le
  · have outv : Outside H.c v := fun j e => on ⟨j,e.symm⟩
    obtain ⟨a,b,ab,ea,eb⟩ := outside_octagon_wide_pair H h4 h8 outv (dom v outv)
    have close (t : Fin 8) (p : Reach Ring 2 i t) (e : G.Adj v (H.c t)) : G.dist (H.c i) v ≤ 3 := by
      have le := dist_le_reach H.c (fun a b => (H.adj a b).mpr) hc p
      have tri := hc.dist_triangle (u:=H.c i) (v:=H.c t) (w:=v)
      rw [dist_eq_one_iff_adj.mpr e.symm] at tri
      omega
    rcases close_site i a b ab with l | r
    · exact close a l ea
    · exact close b r eb

end Graffiti133Eighth
end OMA133_DominatingOctagonAllowFive133

section OMA133_FinalEight133
namespace Graffiti133FinalEight
open SimpleGraph Graffiti133 Graffiti133Camby Graffiti133NoFive Graffiti133Revisit Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem center_exists (G : SimpleGraph V) (hc : G.Connected) :
    ∃ v, ∀ x, G.dist v x ≤ catalogueRadiusNat G := by
  classical
  obtain ⟨v⟩ := hc.nonempty
  let E (x : V) := Finset.univ.sup (G.dist x)
  let A := Finset.univ.image E
  have hA : A.Nonempty := ⟨E v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩
  obtain ⟨c,_,he⟩ := Finset.mem_image.mp (Finset.min'_mem A hA)
  have hr : catalogueRadiusNat G = A.min' hA := by
    unfold catalogueRadiusNat
    change A.min.getD 0 = _
    rw [← Finset.coe_min' hA]
    rfl
  exact ⟨c,fun x => hr.symm ▸ he ▸ Finset.le_sup (f := G.dist c) (Finset.mem_univ x)⟩

private theorem radius_to (G : SimpleGraph V) (v : V) (k : ℕ) (h : ∀ w,G.dist v w≤k) :
    catalogueRadiusNat G ≤ k := by
  classical
  unfold catalogueRadiusNat
  have hm : Finset.univ.sup (G.dist v) ∈ Finset.univ.image (fun u => Finset.univ.sup (G.dist u)) :=
    Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
  have hl := Finset.min_le hm
  cases e : (Finset.univ.image (fun u => Finset.univ.sup (G.dist u))).min with
  | top => exact Nat.zero_le _
  | coe d =>
    have hu : d ≤ Finset.univ.sup (G.dist v) := by simpa [e, Option.getD] using hl
    exact hu.trans (Finset.sup_le_iff.mpr (fun w _ => h w))

private theorem radius_of_cd [DecidableEq V] (hc : G.Connected) {S : Finset V}
    (h : CD G S) : catalogueRadiusNat G ≤ catalogueRadiusNat (G.induce (S : Set V)) + 1 := by
  let J := G.induce (S : Set V)
  obtain ⟨v, hv⟩ := center_exists J h.1
  apply radius_to _ v.val
  have cast_dist (w : (S : Set V)) : G.dist v.val w.val ≤ J.dist v w := by
    let F : J →g G := ⟨Subtype.val,fun e => e⟩
    obtain ⟨p,hp⟩ := h.1.exists_walk_length_eq_dist v w
    calc G.dist v.val w.val ≤ (p.map F).length := G.dist_le _
      _ = J.dist v w := (Walk.length_map F p).trans hp
  intro x
  change G.dist v.val x ≤ catalogueRadiusNat J + 1
  rcases h.2 x with hit|⟨y,hy,e⟩
  · have near := (cast_dist ⟨x,hit⟩).trans (hv ⟨x,hit⟩)
    change G.dist v.val x ≤ catalogueRadiusNat J at near
    omega
  · have near := (cast_dist ⟨y,hy⟩).trans (hv ⟨y,hy⟩)
    change G.dist v.val y ≤ catalogueRadiusNat J at near
    have t : G.dist v.val x ≤ G.dist v.val y + G.dist y x := hc.dist_triangle
    rw [dist_eq_one_iff_adj.mpr e.symm] at t
    omega

private theorem four_induce {S : Set V} (h4 : FourCycleFree G) :
    FourCycleFree (G.induce S) := by
  intro a b c d ne ac bc ad bd
  exact Subtype.ext (h4 a.val b.val c.val d.val (fun e => ne (Subtype.ext e)) ac bc ad bd)

private theorem no_induce {S : Set V} {n : ℕ} (h : NoPath G n) : NoPath (G.induce S) n := by
  rintro ⟨p,hp⟩
  exact h ⟨Subtype.val ∘ p, Subtype.val_injective.comp hp.1, hp.2⟩

private theorem no_inside_to_no_induce {S : Finset V} {n : ℕ} (h : NoPathIn G S n) :
    NoPath (G.induce (S : Set V)) n := by
  rintro ⟨p,hp⟩
  exact h ⟨Subtype.val ∘ p, ⟨Subtype.val_injective.comp hp.1, hp.2⟩,fun i => (p i).property⟩

private theorem radius_of_no_four_path (hc : G.Connected) (h4 : FourCycleFree G)
    (h : NoPath G 4) : catalogueRadiusNat G ≤ 1 := by
  classical
  by_cases n : ∃ x y, x ≠ y ∧ ¬ G.Adj x y
  · by_contra! hi
    obtain ⟨k,hk,p,hp,hp'⟩ := path_at_least_radius_add_two G hc h4 n
    exact h (trim_path (by omega) ⟨hp,hp'⟩)
  · push Not at n
    obtain ⟨v⟩ := hc.nonempty
    apply radius_to _ v
    intro x
    by_cases e : v=x
    · subst x
      rw [SimpleGraph.dist_self]
      decide
    · exact le_of_eq (dist_eq_one_iff_adj.mpr (n _ _ e))

private theorem spanning_octagon_bound (H : Hole G 8) (sur : Function.Surjective H.c) :
    (∑ x, localIndependence G x) ≤ 2 * Fintype.card V := by
  classical
  have pt (v : V) : localIndependence G v ≤ 2 := by
    obtain ⟨i,rfl⟩ := sur v
    obtain ⟨A,hA,hc⟩ := Graffiti133Pentagon.PentagonFrame.maxLocalSet (G := G) (H.c i)
    rw [←hc]
    have neigh := (Graffiti133Pentagon.PentagonFrame.memLocalSet.mp hA).1
    let B := ({H.c (i+1), H.c (i-1)} : Finset V)
    have sub : A ⊆ B := by
      intro y hy
      obtain ⟨j,rfl⟩ := sur y
      have ed := (H.adj i j).mp (neigh _ hy)
      have ij : ∀ i j : Fin 8, Cyclic i j → j=i+1 ∨ j=i-1 := by decide
      rcases ij i j ed with ee|ee
      · simp [B,ee]
      · simp [B,ee]
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  calc (∑ x, localIndependence G x) ≤ ∑ _x : V, 2 := Finset.sum_le_sum (fun x _ => pt x)
    _ = 2 * Fintype.card V := by simp [Nat.mul_comm]

theorem induced_eight_or_radius_three (G : SimpleGraph V) (hc : G.Connected)
    (h4 : FourCycleFree G) (dense : 3 * Fintype.card V ≤ ∑ x, localIndependence G x) :
    (∃ p : Fin 8 → V, InducedPath G p) ∨ catalogueRadiusNat G ≤ 3 := by
  classical
  by_cases no : NoPath G 8
  · right
    have hx6 (H : Hole G 6) (dom : ∀ x, Outside H.c x → ∃ i, G.Adj x (H.c i)) : catalogueRadiusNat G ≤ 3 := by
      rcases Graffiti133DominatingHex.dominating_hex_radius_or_strict_density H hc h4 no dom with h|h
      · exact h
      · omega
    rcases connected_domination_decomposition G hc 6 (by decide) no with ⟨D,hD,noD⟩|⟨H,dom⟩
    · let J := G.induce (D : Set V)
      have noJ : NoPath J 6 := no_inside_to_no_induce noD
      have fourJ : FourCycleFree J := four_induce h4
      rcases connected_domination_decomposition J hD.1 4 (by decide) noJ with ⟨E,hE,noE⟩|⟨H,dom⟩
      · have noK := no_inside_to_no_induce noE
        have small := radius_of_no_four_path hE.1 (four_induce fourJ) noK
        have a := radius_of_cd hD.1 hE
        have b := radius_of_cd hc hD
        change catalogueRadiusNat J ≤ catalogueRadiusNat (J.induce (E : Set (D : Set V)))+1 at a
        change catalogueRadiusNat G ≤ catalogueRadiusNat J+1 at b
        omega
      · let F : Graffiti133DominatingHex.Frame J :=
          { toHole := H, h4 := fourJ, no8 := no_induce no, dom := dom }
        rcases F.P6free_hex_radius_two_or_spans hD.1 noJ with new|spans
        · have b := radius_of_cd hc hD
          change catalogueRadiusNat J ≤ 2 at new
          change catalogueRadiusNat G ≤ catalogueRadiusNat J+1 at b
          omega
        · let K : Hole G 6 := ⟨Subtype.val ∘ H.c, Subtype.val_injective.comp H.inj,H.adj⟩
          apply hx6 K
          intro x hx
          rcases hD.2 x with on|⟨y,hy,e⟩
          · obtain ⟨i,eq⟩ := spans (⟨x,on⟩ : (D : Set V))
            exact (hx i (congrArg Subtype.val eq).symm).elim
          · obtain ⟨i,eq⟩ := spans (⟨y,hy⟩ : (D : Set V))
            refine ⟨i,?_⟩
            change G.Adj x ((F.c i).val)
            rw [eq]
            exact e
    · rcases Graffiti133Eighth.radius_le_three_or_spans_of_dominating_octagon_allow_five H hc h4 no dom with hh|sur
      · exact hh
      · letI := hc.nonempty
        have pos : 0 < Fintype.card V := Fintype.card_pos
        have bd := spanning_octagon_bound H sur
        omega
  · exact Or.inl (Classical.not_not.mp no)

end Graffiti133FinalEight
end OMA133_FinalEight133

namespace OMA133RadiusFour
open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]

private theorem mathlib_radius_le (G : SimpleGraph V) (hc : G.Connected) {k : ℕ}
    (h : Graffiti133.catalogueRadiusNat G ≤ k) : G.radius.toNat ≤ k := by
  obtain ⟨v,hv⟩ := Graffiti133FinalEight.center_exists G hc
  have he : G.eccent v ≤ (k : ℕ∞) := (G.eccent_le_iff v k).mpr fun w => by
    rw [← (hc v w).coe_dist_eq_edist]
    exact_mod_cast (hv w).trans h
  simpa using ENat.toNat_le_toNat (G.radius_le_eccent.trans he) (ENat.natCast_ne_top k)

end OMA133RadiusFour

-- Credit: @vjdad4m
-- Port of induced_eight_or_radius_three from graffiti-133-full-four.
theorem OMA.solution :
    OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R1_H2_R1.H2 := by
  intro V _ _ _ G hc h4 hr hp _ _
  by_contra hn
  have hreal : (3 : ℝ) ≤ (Graffiti133.averageLocal G : ℝ) := by
    rw [← OMA133Port.meanReal_eq]
    exact le_of_lt (lt_of_not_ge hn)
  have hrat : (3 : ℚ) ≤ Graffiti133.averageLocal G := by exact_mod_cast hreal
  have dense := Graffiti133Revisit.nat_density_of_le_average G 3 hrat
  rcases Graffiti133FinalEight.induced_eight_or_radius_three G hc
      ((Graffiti133.fourCycleFree_iff G).mpr h4) dense with ⟨f,hf⟩ | small
  · have h := SimpleGraph.length_le_path_of_isInducedPath G (List.ofFn f)
        (OMA133Port.inducedList_ofFn G f hf)
    simp [hp] at h
  · have h := OMA133RadiusFour.mathlib_radius_le G hc small
    omega
