import OMAReductions.R_Erdos944_erdos_944_R1_H1_R1
import Mathlib

/-! Step H1 of reduction Erdos944.erdos_944.R1.H1.R1 (finite six- and eight-colour witnesses).
Everything below up to the final theorem is copied unchanged from the merged proof
`proofs/Erdos944.erdos_944.lean` on main (its final theorem omitted). Its
`Erdos944Proof.higher_ge_six_erdos944` gives, for every `k ≥ 6`, a witness on the finite type
`ZMod ((24 r + 12) * higherPeriod k (18 r + 3) + 1)`. -/

-- Credit: @MrSeizy
/-
Adapted from the Lean proof of Erdős Problem 944 by Liam Kruer and Jensen Kohlmeyer.
OpenAI Codex assisted with the original proof development and Lean formalization.
The higher-color construction formalizes work of Ema Skottová and Raphael Steiner.

Public verification and source:
https://conjectures.io/results/e7afff2c-bb07-4fa8-92b6-67a530aaad70
-/

namespace Erdos944Proof




/-- A discrete antiderivative, with value zero at the initial vertex. -/
def partialSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => partialSum f n + f n


/-- Sum of `s` consecutive increments starting at `v`. -/
def windowSum (f : Nat → Int) (v s : Nat) : Int :=
  partialSum (fun j => f (v + j)) s
theorem windowSum_succ (f : Nat → Int) (v s : Nat) :
    windowSum f v (s + 1) = windowSum f v s + f (v + s) := rfl

theorem windowSum_shift (f : Nat → Int) (v s : Nat) :
    windowSum f (v + 1) s - windowSum f v s = f (v + s) - f v := by
  induction s with
  | zero => simp [windowSum, partialSum]
  | succ s ih =>
    simp only [windowSum_succ]
    have hv : v + 1 + s = v + (s + 1) := by omega
    rw [hv]
    omega
theorem windowSum_period (f : Nat → Int) {n : Nat}
    (hf : ∀ v, f (v + n) = f v) (s : Nat) :
    windowSum f s n = partialSum f n := by
  induction s with
  | zero => simp [windowSum]
  | succ s ih =>
    have hs := windowSum_shift f s n
    rw [hf s, ih] at hs
    omega

theorem partialSum_mono (f g : Nat → Int) (n : Nat)
    (h : ∀ v < n, f v ≤ g v) : partialSum f n ≤ partialSum g n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    have h₁ := ih (fun v hv => h v (by omega))
    have h₂ := h n (by omega)
    simp only [partialSum]
    omega

/-- The undirected monochromatic edges of a vertex assignment. -/
def badEdges {V : Type*} (G : SimpleGraph V) {k : Nat} (c : V → Fin k) : Set (Sym2 V) :=
  {e | ∃ v w, e = s(v, w) ∧ G.Adj v w ∧ c v = c w}
theorem badEdges_eq_empty_iff {V : Type*} (G : SimpleGraph V) {k : Nat} (c : V → Fin k) :
    badEdges G c = ∅ ↔ ∀ v w, G.Adj v w → c v ≠ c w := by
  constructor
  · intro h v w hadj heq
    have he : s(v, w) ∈ badEdges G c := ⟨v, w, rfl, hadj, heq⟩
    rw [h] at he
    exact he
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro e ⟨v, w, rfl, hadj, heq⟩
    exact h v w hadj heq
theorem badEdges_subset_of_deleted {V : Type*} (G : SimpleGraph V) {k : Nat}
    (edges : Set (Sym2 V)) (c : (G.deleteEdges edges).Coloring (Fin k)) :
    badEdges G c ⊆ edges := by
  rintro e ⟨v, w, rfl, hadj, heq⟩
  by_contra hnot
  exact c.valid (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hnot⟩) heq
theorem not_colorable_of_badEdges_bound {V : Type*} (G : SimpleGraph V) {k r : Nat}
    (hbad : ∀ c : V → Fin k, r < (badEdges G c).ncard) : ¬ G.Colorable k := by
  rintro ⟨c⟩
  have hc := hbad c
  have he := (badEdges_eq_empty_iff G c).mpr (fun _ _ => c.valid)
  simp only [he, Set.ncard_empty, Nat.not_lt_zero] at hc
theorem colorable_succ_of_punctured {V : Type*} (G : SimpleGraph V) {k : Nat}
    (v : V) (c : V → Fin k)
    (hc : ∀ u w, u ≠ v → w ≠ v → G.Adj u w → c u ≠ c w) : G.Colorable (k + 1) := by
  classical
  refine ⟨SimpleGraph.Coloring.mk (fun u => if u = v then 0 else (c u).succ) ?_⟩
  intro u w hadj
  by_cases hu : u = v
  · subst u
    by_cases hw : w = v
    · subst w
      exact False.elim (G.ne_of_adj hadj rfl)
    · simpa only [if_pos rfl, if_neg hw, ite_true] using (Fin.succ_ne_zero (c w)).symm
  · by_cases hw : w = v
    · subst w
      simpa only [if_pos rfl, if_neg hu, ite_true] using Fin.succ_ne_zero (c u)
    · simp only [if_neg hu, if_neg hw]
      exact fun h => hc u w hu hw hadj (Fin.succ_inj.mp h)
theorem colorable_delete_vertex_of_punctured {V : Type*} (G : SimpleGraph V) {k : Nat}
    (v : V) (c : V → Fin k)
    (hc : ∀ u w, u ≠ v → w ≠ v → G.Adj u w → c u ≠ c w) :
    ((⊤ : G.Subgraph).deleteVerts {v}).coe.Colorable k := by
  refine ⟨SimpleGraph.Coloring.mk (fun u => c u.val) ?_⟩
  intro u w hadj
  exact hc u.val w.val (by simpa using u.property.2) (by simpa using w.property.2)
    (SimpleGraph.Subgraph.coe_adj_sub _ _ _ hadj)
/-- Punctured colorings and a lower bound on bad edges imply the exact graph-theoretic
conclusion needed by Erdős 944. -/
theorem critical_robust_of_punctured {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) {k r : Nat}
    (hholes : ∀ v, ∃ c : V → Fin k,
      ∀ u w, u ≠ v → w ≠ v → G.Adj u w → c u ≠ c w)
    (hbad : ∀ c : V → Fin k, r < (badEdges G c).ncard) :
    Erdos944.SimpleGraph.IsErdos944 G (k + 1) r := by
  change G.IsCritical (k + 1) ∧
    ∀ edges : Set (Sym2 V), G.IsCriticalEdges edges → r < edges.ncard
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨c, hc⟩ := hholes v
  have hfull := colorable_succ_of_punctured G v c hc
  have hnot := not_colorable_of_badEdges_bound G hbad
  have hχ : G.chromaticNumber = (k : ENat) + 1 :=
    SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨hfull, hnot⟩
  refine ⟨⟨by simpa using hχ, ?_⟩, ?_⟩
  · intro x
    obtain ⟨cx, hcx⟩ := hholes x
    have hcol := colorable_delete_vertex_of_punctured G x cx hcx
    change ((⊤ : G.Subgraph).deleteVerts {x}).coe.chromaticNumber <
      (⊤ : G.Subgraph).coe.chromaticNumber
    rw [SimpleGraph.chromaticNumber_congr SimpleGraph.Subgraph.topIso, hχ]
    exact lt_of_le_of_lt hcol.chromaticNumber_le (ENat.lt_natCast_add_one_iff.mpr le_rfl)
  · intro edges hcrit
    have hlt : (G.deleteEdges edges).chromaticNumber < (k : ENat) + 1 := by
      simpa only [SimpleGraph.IsCriticalEdges, hχ] using hcrit
    have hle := ENat.lt_natCast_add_one_iff.mp hlt
    obtain ⟨ce⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
    exact lt_of_lt_of_le (hbad ce) (Set.ncard_le_ncard (badEdges_subset_of_deleted G edges ce))





theorem partialSum_congr (f g : Nat → Int) (n : Nat)
    (h : ∀ j < n, f j = g j) : partialSum f n = partialSum g n :=
  le_antisymm (partialSum_mono f g n (fun j hj => (h j hj).le))
    (partialSum_mono g f n (fun j hj => (h j hj).ge))




/-- A proper connection is proper at every translate, not just at one selected edge. -/
def GoodDirection {A : Type*} [Add A] (c : A → Fin 3) (s : A) : Prop :=
  ∀ v, c v ≠ c (v + s)

def ThreeStepReachable {A : Type*} [Add A] (c : A → Fin 3) (s : A) : Prop :=
  ∃ a b d : A, a + b + d = s ∧ GoodDirection c a ∧ GoodDirection c b ∧ GoodDirection c d
def SignedDistinct {A : Type*} [Neg A] (a b : A) : Prop := a ≠ b ∧ a ≠ -b

theorem SignedDistinct.symm {A : Type*} [InvolutiveNeg A] {a b : A}
    (h : SignedDistinct a b) : SignedDistinct b a := by
  refine ⟨h.1.symm, ?_⟩
  intro he
  apply h.2
  simpa only [neg_neg] using (congrArg Neg.neg he).symm
theorem GoodDirection.neg {A : Type*} [AddCommGroup A] {c : A → Fin 3} {s : A}
    (hs : GoodDirection c s) : GoodDirection c (-s) := by
  intro v
  have h := hs (v + -s)
  simpa only [add_assoc, neg_add_cancel, add_zero] using h.symm


theorem partialSum_eq_sum_range (f : Nat → Int) (n : Nat) :
    partialSum f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => simp only [partialSum, ih, Finset.sum_range_succ]
theorem ThreeStepReachable.neg {A : Type*} [AddCommGroup A] {c : A → Fin 3} {s : A}
    (hs : ThreeStepReachable c s) : ThreeStepReachable c (-s) := by
  obtain ⟨a, b, d, rfl, ha, hb, hd⟩ := hs
  exact ⟨-a, -b, -d, by abel, ha.neg, hb.neg, hd.neg⟩



universe u


theorem badEdges_le_of_injective_map {V W : Type*} [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) (hf : Function.Injective f)
    (hadj : ∀ v w, G.Adj v w → H.Adj (f v) (f w)) {k : Nat} (c : W → Fin k) :
    (badEdges G (fun v => c (f v))).ncard ≤ (badEdges H c).ncard := by
  apply Set.ncard_le_ncard_of_injOn (Sym2.map f)
  · rintro e ⟨v, w, rfl, hvw, hc⟩
    exact ⟨f v, f w, Sym2.map_mk f v w, hadj v w hvw, hc⟩
  · exact (Sym2.map.injective hf).injOn
















/-
## Higher colors
The circulants and punctured colorings below follow Skottová and Steiner,
Critical edge sets in vertex-critical graphs, arXiv:2508.08703v1, Section 4
and Appendix A. Their local propagation argument is proved below.
-/

/-- The period in the higher-color construction. -/
def higherPeriod (k m : Nat) : Nat :=
  if k % 2 = 1 then (k - 1) * m else 2 * (k - 1) * m
/-- Positive connection distances, before taking their negatives. -/
def HigherDistance (k m q d : Nat) : Prop :=
  (0 < d ∧ d < 2 * m ∧ d % 2 = 1) ∨
  (∃ a : Nat, a < q / 2 ∧
    a * higherPeriod k m + 2 * m ≤ d ∧
    d ≤ a * higherPeriod k m +
      (if k % 2 = 1 then (k - 3) * m + 1 else (k - 4) * m + 2)) ∨
  (k % 2 ≠ 1 ∧ ∃ a : Nat, a < q / 2 ∧
    a * higherPeriod k m + (k + 2) * m - 1 ≤ d ∧
    d ≤ a * higherPeriod k m + (2 * k - 4) * m + 1)
/-- The circulant graph with the three prescribed families of distances. -/
def higherGraph (k m q : Nat) : SimpleGraph (ZMod (q * higherPeriod k m + 1)) where
  Adj u v := u ≠ v ∧
    (HigherDistance k m q (v - u).val ∨ HigherDistance k m q (u - v).val)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl
theorem higherGraph_translation (k m q : Nat)
    (u v a : ZMod (q * higherPeriod k m + 1)) :
    (higherGraph k m q).Adj (u - a) (v - a) ↔ (higherGraph k m q).Adj u v := by
  change ((u - a ≠ v - a) ∧ _) ↔ ((u ≠ v) ∧ _)
  simp only [sub_sub_sub_cancel_right]
  have heq : (u - a = v - a) ↔ u = v := by
    constructor
    · intro h
      calc
        u = (u - a) + a := by abel
        _ = (v - a) + a := by rw [h]
        _ = v := by abel
    · intro h
      rw [h]
  exact and_congr_left (fun _ => not_congr heq)
theorem higherPeriod_pos {k m : Nat} (hk : 5 ≤ k) (hm : 0 < m) :
    0 < higherPeriod k m := by
  have hkpos : 0 < k - 1 := by omega
  unfold higherPeriod
  split <;> positivity

theorem higherPeriod_even {k m : Nat} (hk : 5 ≤ k) : higherPeriod k m % 2 = 0 := by
  unfold higherPeriod
  split
  · have h : (k - 1) % 2 = 0 := by omega
    simp [Nat.mul_mod, h]
  · simp [Nat.mul_mod]
theorem higherPeriod_lower {k m : Nat} (hk : 5 ≤ k) :
    4 * m ≤ higherPeriod k m := by
  have hklow : 4 ≤ k - 1 := by omega
  unfold higherPeriod
  split <;> nlinarith

/-- Two alternating colors on each consecutive row of length `2*m`. -/
def higherRowCode (m x : Nat) : Nat :=
  2 * (x / (2 * m)) + (x % (2 * m)) % 2

/-- The value of the periodic coloring with its hole at zero. -/
def higherColorValue (k m x : Nat) : Nat :=
  higherRowCode m ((x - 1) % higherPeriod k m) % (k - 1)
/-- The coloring as an assignment to the `k-1` available colors. -/
def higherColor (k m q : Nat) (hk : 5 ≤ k)
    (v : ZMod (q * higherPeriod k m + 1)) : Fin (k - 1) :=
  ⟨higherColorValue k m v.val, Nat.mod_lt _ (by omega)⟩
theorem higher_row_decomposition {m x : Nat} (hm : 0 < m) :
    ∃ t s b : Nat, s < m ∧ b < 2 ∧
      x = 2 * m * t + 2 * s + b ∧ higherRowCode m x = 2 * t + b := by
  let t := x / (2 * m)
  let s := (x % (2 * m)) / 2
  let b := (x % (2 * m)) % 2
  have hx := Nat.mod_add_div x (2 * m)
  have hy := Nat.mod_add_div (x % (2 * m)) 2
  have hz := Nat.mod_lt x (show 0 < 2 * m by omega)
  refine ⟨t, s, b, ?_, Nat.mod_lt _ (by omega), ?_, rfl⟩
  · dsimp [s]
    omega
  · dsimp [t, s, b]
    nlinarith
theorem higher_rowCode_bound {k m x : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hx : x < higherPeriod k m) :
    higherRowCode m x < (if k % 2 = 1 then k - 1 else 2 * (k - 1)) := by
  obtain ⟨t, s, b, _, hb, he, hc⟩ := higher_row_decomposition (x := x) hm
  rw [hc]
  unfold higherPeriod at hx
  split_ifs at hx ⊢ with h
  · have hp : (k - 1) % 2 = 0 := by omega
    have ht : 2 * t < k - 1 := by nlinarith
    omega
  · have ht : t < k - 1 := by nlinarith
    omega
theorem higher_index_decomposition {k m q x : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hx : 0 < x) (hxn : x ≤ q * higherPeriod k m) :
    ∃ a t s b : Nat, a < q ∧ s < m ∧ b < 2 ∧
      x = a * higherPeriod k m + 2 * m * t + 2 * s + b + 1 ∧
      2 * t + b < (if k % 2 = 1 then k - 1 else 2 * (k - 1)) ∧
      higherColorValue k m x = (2 * t + b) % (k - 1) := by
  have hL := higherPeriod_pos hk hm
  let a := (x - 1) / higherPeriod k m
  let z := (x - 1) % higherPeriod k m
  obtain ⟨t, s, b, hs, hb, hz, hc⟩ := higher_row_decomposition (x := z) hm
  have hzlt : z < higherPeriod k m := Nat.mod_lt _ hL
  have hcode := higher_rowCode_bound hk hm hzlt
  rw [hc] at hcode
  refine ⟨a, t, s, b, ?_, hs, hb, ?_, hcode, ?_⟩
  · dsimp [a]
    apply (Nat.div_lt_iff_lt_mul hL).mpr
    omega
  · have hdiv := Nat.mod_add_div (x - 1) (higherPeriod k m)
    change z + higherPeriod k m * a = x - 1 at hdiv
    have hx' : x - 1 + 1 = x := by omega
    nlinarith
  · change higherRowCode m z % (k - 1) = _
    rw [hc]
theorem integer_periodic_intervals_disjoint {L lo hi x y a b : Int}
    (hL : 0 < L) (hx₁ : lo ≤ x) (hx₂ : x ≤ hi)
    (hy₁ : hi < y) (hy₂ : y < lo + L) : a * L + x ≠ b * L + y := by
  intro he
  by_cases hab : a ≤ b
  · have hmul : a * L ≤ b * L := mul_le_mul_of_nonneg_right hab (le_of_lt hL)
    omega
  · have hab' : b + 1 ≤ a := by omega
    have hmul := mul_le_mul_of_nonneg_right hab' (le_of_lt hL)
    nlinarith
theorem higher_odd_same_color_difference {k m q i j : Nat}
    (hk : 5 ≤ k) (hm : 0 < m) (hodd : k % 2 = 1)
    (hi : 0 < i) (hin : i ≤ q * higherPeriod k m)
    (hj : 0 < j) (hjn : j ≤ q * higherPeriod k m)
    (hc : higherColorValue k m i = higherColorValue k m j) :
    ∃ a b s t : Nat, a < q ∧ b < q ∧ s < m ∧ t < m ∧
      (j : Int) - i = ((b : Int) - a) * higherPeriod k m + 2 * ((t : Int) - s) := by
  obtain ⟨a, ti, s, bi, haq, hsm, hbi, hei, hci, hvi⟩ :=
    higher_index_decomposition hk hm hi hin
  obtain ⟨b, tj, t, bj, hbq, htm, hbj, hej, hcj, hvj⟩ :=
    higher_index_decomposition hk hm hj hjn
  simp only [hodd, if_true] at hci hcj
  rw [hvi, hvj, Nat.mod_eq_of_lt hci, Nat.mod_eq_of_lt hcj] at hc
  have hti : ti = tj := by omega
  have hbij : bi = bj := by omega
  refine ⟨a, b, s, t, haq, hbq, hsm, htm, ?_⟩
  rw [hti, hbij] at hei
  rw [hei, hej]
  push_cast
  ring
theorem higher_odd_long_distance_impossible {k m q d : Nat} {A x : Int}
    (hk : 5 ≤ k) (hm : 0 < m) (hodd : k % 2 = 1)
    (hx₁ : -(2 * (m : Int)) + 2 ≤ x) (hx₂ : x ≤ 2 * (m : Int) - 1)
    (hd : (d : Int) = A * higherPeriod k m + x) :
    ¬ (∃ a : Nat, a < q / 2 ∧ a * higherPeriod k m + 2 * m ≤ d ∧
      d ≤ a * higherPeriod k m + (k - 3) * m + 1) := by
  rintro ⟨a, _, hlo, hhi⟩
  have hL : (higherPeriod k m : Int) = ((k : Int) - 1) * m := by
    simp only [higherPeriod, hodd, if_true]
    rw [Int.natCast_mul, Int.natCast_sub (by omega)]
    norm_num
  have hlo' : (a : Int) * higherPeriod k m + 2 * m ≤ d := by exact_mod_cast hlo
  have hhi' : (d : Int) ≤ a * higherPeriod k m + ((k : Int) - 3) * m + 1 := by
    have hhi' : (d : Int) ≤ a * higherPeriod k m + (k - 3 : Nat) * m + 1 := by
      exact_mod_cast hhi
    have hks : ((k - 3 : Nat) : Int) = (k : Int) - 3 := by omega
    simpa only [hks] using hhi'
  have hpos : (0 : Int) < higherPeriod k m := by exact_mod_cast higherPeriod_pos hk hm
  apply integer_periodic_intervals_disjoint hpos hx₁ hx₂
    (y := (d : Int) - a * higherPeriod k m) (a := A) (b := a)
    (by linarith) (by rw [hL] at *; nlinarith)
  linarith
theorem higher_odd_gap_not_distance {k m q i j : Nat}
    (hk : 5 ≤ k) (hm : 0 < m) (hodd : k % 2 = 1)
    (hi : 0 < i) (hin : i ≤ q * higherPeriod k m)
    (hj : 0 < j) (hjn : j ≤ q * higherPeriod k m) (hij : i < j)
    (hc : higherColorValue k m i = higherColorValue k m j) :
    ¬ HigherDistance k m q (j - i) ∧
      ¬ HigherDistance k m q (q * higherPeriod k m + 1 - (j - i)) := by
  obtain ⟨a, b, s, t, haq, hbq, hsm, htm, he⟩ :=
    higher_odd_same_color_difference hk hm hodd hi hin hj hjn hc
  have hLpos : (0 : Int) < higherPeriod k m := by exact_mod_cast higherPeriod_pos hk hm
  have hLlow : 4 * (m : Int) ≤ higherPeriod k m := by exact_mod_cast higherPeriod_lower hk
  have hs : (0 : Int) ≤ s ∧ (s : Int) < m := by exact_mod_cast (And.intro (Nat.zero_le s) hsm)
  have ht : (0 : Int) ≤ t ∧ (t : Int) < m := by exact_mod_cast (And.intro (Nat.zero_le t) htm)
  have hfwd : ((j - i : Nat) : Int) =
      ((b : Int) - a) * higherPeriod k m + 2 * ((t : Int) - s) := by
    rw [Int.natCast_sub (Nat.le_of_lt hij)]
    exact he
  have hwrap : ((q * higherPeriod k m + 1 - (j - i) : Nat) : Int) =
      ((q : Int) - b + a) * higherPeriod k m + (1 - 2 * ((t : Int) - s)) := by
    rw [Int.natCast_sub (by omega), Int.natCast_add, Int.natCast_mul, hfwd]
    norm_num
    ring
  have hfwdlong := higher_odd_long_distance_impossible (q := q) hk hm hodd
    (by omega : -(2 * (m : Int)) + 2 ≤ 2 * ((t : Int) - s))
    (by omega : 2 * ((t : Int) - s) ≤ 2 * (m : Int) - 1) hfwd
  have hwraplong := higher_odd_long_distance_impossible (q := q) hk hm hodd
    (by omega : -(2 * (m : Int)) + 2 ≤ 1 - 2 * ((t : Int) - s))
    (by omega : 1 - 2 * ((t : Int) - s) ≤ 2 * (m : Int) - 1) hwrap
  constructor
  · intro hd
    rcases hd with hd | hd | hd
    · have hLtwo : (higherPeriod k m : Int) % 2 = 0 := by
        exact_mod_cast higherPeriod_even (m := m) hk
      have hemod := congrArg (fun z : Int => z % 2) hfwd
      simp [Int.add_emod, Int.mul_emod, hLtwo] at hemod
      have hdmod : ((j - i : Nat) : Int) % 2 = 1 := by exact_mod_cast hd.2.2
      omega
    · exact hfwdlong (by simpa only [hodd, if_true, Nat.add_assoc] using hd)
    · exact hd.1 hodd
  · intro hd
    rcases hd with hd | hd | hd
    · have hcoef : (1 : Int) ≤ q - b + a := by omega
      have hmul := mul_le_mul_of_nonneg_right hcoef (le_of_lt hLpos)
      have hshort : ((q * higherPeriod k m + 1 - (j - i) : Nat) : Int) < 2 * m := by
        exact_mod_cast hd.2.1
      nlinarith
    · exact hwraplong (by simpa only [hodd, if_true, Nat.add_assoc] using hd)
    · exact hd.1 hodd
/-- A single arithmetic gap check supplies colorings after deleting every vertex. -/
theorem higher_punctured_of_gap_avoidance {k m q : Nat} (hk : 5 ≤ k)
    (hgap : ∀ i j : Nat, 0 < i → i ≤ q * higherPeriod k m →
      0 < j → j ≤ q * higherPeriod k m → i < j →
      higherColorValue k m i = higherColorValue k m j →
      ¬ HigherDistance k m q (j - i) ∧
        ¬ HigherDistance k m q (q * higherPeriod k m + 1 - (j - i))) :
    ∀ v : ZMod (q * higherPeriod k m + 1),
      ∃ c : ZMod (q * higherPeriod k m + 1) → Fin (k - 1),
        ∀ u w, u ≠ v → w ≠ v → (higherGraph k m q).Adj u w → c u ≠ c w := by
  have hordered : ∀ u w : ZMod (q * higherPeriod k m + 1),
      u ≠ 0 → w ≠ 0 → u.val < w.val → (higherGraph k m q).Adj u w →
      higherColor k m q hk u ≠ higherColor k m q hk w := by
    intro u w hu hw huw hadj hc
    have hval := congrArg Fin.val hc
    change higherColorValue k m u.val = higherColorValue k m w.val at hval
    have hnot := hgap u.val w.val (ZMod.val_pos.mpr hu)
      (by have h := ZMod.val_lt u; omega) (ZMod.val_pos.mpr hw)
      (by have h := ZMod.val_lt w; omega) huw hval
    have hfwd : (w - u).val = w.val - u.val := ZMod.val_sub (Nat.le_of_lt huw)
    have hrev : (u - w).val = q * higherPeriod k m + 1 - (w.val - u.val) := by
      rw [show u - w = -(w - u) by abel, ZMod.neg_val,
        if_neg (sub_ne_zero.mpr hadj.1.symm), hfwd]
    rcases hadj.2 with h | h
    · exact hnot.1 (by simpa only [hfwd] using h)
    · exact hnot.2 (by simpa only [hrev] using h)
  have hzero : ∀ u w : ZMod (q * higherPeriod k m + 1),
      u ≠ 0 → w ≠ 0 → (higherGraph k m q).Adj u w →
      higherColor k m q hk u ≠ higherColor k m q hk w := by
    intro u w hu hw hadj
    have hne : u.val ≠ w.val := fun h => hadj.1 (ZMod.val_injective _ h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact hordered u w hu hw h hadj
    · exact (hordered w u hw hu h hadj.symm).symm
  intro v
  refine ⟨fun u => higherColor k m q hk (u - v), ?_⟩
  intro u w hu hw hadj
  exact hzero (u - v) (w - v) (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hw)
    ((higherGraph_translation k m q u w v).mpr hadj)
theorem higher_odd_punctured {k m q : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hodd : k % 2 = 1) :
    ∀ v : ZMod (q * higherPeriod k m + 1),
      ∃ c : ZMod (q * higherPeriod k m + 1) → Fin (k - 1),
        ∀ u w, u ≠ v → w ≠ v → (higherGraph k m q).Adj u w → c u ≠ c w := by
  apply higher_punctured_of_gap_avoidance hk
  intro i j hi hin hj hjn hij hc
  exact higher_odd_gap_not_distance hk hm hodd hi hin hj hjn hij hc
theorem mod_eq_cases_below_twice {c x y : Nat} (hx : x < 2 * c) (hy : y < 2 * c)
    (hxy : x % c = y % c) : x = y ∨ x + c = y ∨ y + c = x := by
  have hmod (z : Nat) (hz : z < 2 * c) : z % c = z ∨ z % c + c = z := by
    by_cases hzc : z < c
    · exact Or.inl (Nat.mod_eq_of_lt hzc)
    · right
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have hx' := hmod x hx
  have hy' := hmod y hy
  omega
theorem higher_even_start_differences {k m ti tj bi bj : Nat}
    (hk : 5 ≤ k) (heven : k % 2 ≠ 1)
    (hbi : bi < 2) (hbj : bj < 2)
    (hci : 2 * ti + bi < 2 * (k - 1)) (hcj : 2 * tj + bj < 2 * (k - 1))
    (hc : (2 * ti + bi) % (k - 1) = (2 * tj + bj) % (k - 1)) :
    let δ := 2 * (m : Int) * ((tj : Int) - ti) + ((bj : Int) - bi)
    δ = 0 ∨ δ = ((k : Int) - 2) * m + 1 ∨ δ = (k : Int) * m - 1 ∨
      δ = -(((k : Int) - 2) * m + 1) ∨ δ = -((k : Int) * m - 1) := by
  dsimp only
  have hk2 : k % 2 = 0 := by omega
  rcases mod_eq_cases_below_twice hci hcj hc with h | h | h
  · have hti : ti = tj := by omega
    have hb : bi = bj := by omega
    left
    rw [hti, hb]
    ring
  · have hb : (bi = 0 ∧ bj = 1) ∨ (bi = 1 ∧ bj = 0) := by omega
    have h' : 2 * (ti : Int) + bi + ((k : Int) - 1) = 2 * (tj : Int) + bj := by
      have hh : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
      have hh' : 2 * (ti : Int) + bi + (k - 1 : Nat) = 2 * (tj : Int) + bj := by
        exact_mod_cast h
      simpa only [hh] using hh'
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; left
      push_cast at h' ⊢
      nlinarith
    · right; right; left
      push_cast at h' ⊢
      nlinarith
  · have hb : (bi = 0 ∧ bj = 1) ∨ (bi = 1 ∧ bj = 0) := by omega
    have h' : 2 * (tj : Int) + bj + ((k : Int) - 1) = 2 * (ti : Int) + bi := by
      have hh : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
      have hh' : 2 * (tj : Int) + bj + (k - 1 : Nat) = 2 * (ti : Int) + bi := by
        exact_mod_cast h
      simpa only [hh] using hh'
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; right; right; right
      push_cast at h' ⊢
      nlinarith
    · right; right; right; left
      push_cast at h' ⊢
      nlinarith
theorem higher_even_same_color_difference {k m q i j : Nat}
    (hk : 5 ≤ k) (hm : 0 < m) (heven : k % 2 ≠ 1)
    (hi : 0 < i) (hin : i ≤ q * higherPeriod k m)
    (hj : 0 < j) (hjn : j ≤ q * higherPeriod k m)
    (hc : higherColorValue k m i = higherColorValue k m j) :
    ∃ a b s t : Nat, ∃ δ : Int, a < q ∧ b < q ∧ s < m ∧ t < m ∧
      (δ = 0 ∨ δ = ((k : Int) - 2) * m + 1 ∨ δ = (k : Int) * m - 1 ∨
        δ = -(((k : Int) - 2) * m + 1) ∨ δ = -((k : Int) * m - 1)) ∧
      (j : Int) - i = ((b : Int) - a) * higherPeriod k m + δ + 2 * ((t : Int) - s) := by
  obtain ⟨a, ti, s, bi, haq, hsm, hbi, hei, hci, hvi⟩ :=
    higher_index_decomposition hk hm hi hin
  obtain ⟨b, tj, t, bj, hbq, htm, hbj, hej, hcj, hvj⟩ :=
    higher_index_decomposition hk hm hj hjn
  simp only [heven, if_false] at hci hcj
  rw [hvi, hvj] at hc
  refine ⟨a, b, s, t, 2 * (m : Int) * ((tj : Int) - ti) + ((bj : Int) - bi),
    haq, hbq, hsm, htm, higher_even_start_differences hk heven hbi hbj hci hcj hc, ?_⟩
  rw [hei, hej]
  push_cast
  ring
theorem higher_even_period_int {k m : Nat} (hk : 5 ≤ k) (heven : k % 2 ≠ 1) :
    (higherPeriod k m : Int) = 2 * ((k : Int) - 1) * m := by
  simp only [higherPeriod, heven, if_false]
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_sub (by omega)]
  norm_num
theorem higher_even_normalize_start {k m : Nat} {a δ : Int}
    (hk : 5 ≤ k) (heven : k % 2 ≠ 1)
    (hδ : δ = 0 ∨ δ = ((k : Int) - 2) * m + 1 ∨ δ = (k : Int) * m - 1 ∨
      δ = -(((k : Int) - 2) * m + 1) ∨ δ = -((k : Int) * m - 1)) :
    ∃ b z : Int,
      (z = 0 ∨ z = ((k : Int) - 2) * m + 1 ∨ z = (k : Int) * m - 1) ∧
      a * higherPeriod k m + δ = b * higherPeriod k m + z := by
  rcases hδ with rfl | rfl | rfl | rfl | rfl
  · exact ⟨a, 0, Or.inl rfl, rfl⟩
  · exact ⟨a, ((k : Int) - 2) * m + 1, Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨a, (k : Int) * m - 1, Or.inr (Or.inr rfl), rfl⟩
  · refine ⟨a - 1, (k : Int) * m - 1, Or.inr (Or.inr rfl), ?_⟩
    rw [higher_even_period_int hk heven]
    ring
  · refine ⟨a - 1, ((k : Int) - 2) * m + 1, Or.inr (Or.inl rfl), ?_⟩
    rw [higher_even_period_int hk heven]
    ring
/-- The two long-distance bands in one period when `k` is even. -/
def HigherEvenBand (k m y : Int) : Prop :=
  (2 * m ≤ y ∧ y ≤ (k - 4) * m + 2) ∨
  ((k + 2) * m - 1 ≤ y ∧ y ≤ (2 * k - 4) * m + 1)
theorem higher_even_distance_int {k m q d : Nat} (hk : 5 ≤ k)
    (heven : k % 2 ≠ 1) (hd : HigherDistance k m q d) :
    ((0 : Int) < d ∧ (d : Int) < 2 * m ∧ (d : Int) % 2 = 1) ∨
    ∃ a y : Int, (d : Int) = a * higherPeriod k m + y ∧ HigherEvenBand k m y := by
  rcases hd with hd | ⟨a, _, hlo, hhi⟩ | ⟨_, a, _, hlo, hhi⟩
  · left
    exact_mod_cast hd
  · right
    refine ⟨a, (d : Int) - a * higherPeriod k m, by ring, Or.inl ⟨?_, ?_⟩⟩
    · have hh : (a : Int) * higherPeriod k m + 2 * m ≤ d := by exact_mod_cast hlo
      linarith
    · simp only [heven, if_false] at hhi
      have hh : (d : Int) ≤ a * higherPeriod k m + (k - 4 : Nat) * m + 2 := by
        exact_mod_cast hhi
      have hk4 : ((k - 4 : Nat) : Int) = (k : Int) - 4 := by omega
      rw [hk4] at hh
      linarith
  · right
    refine ⟨a, (d : Int) - a * higherPeriod k m, by ring, Or.inr ⟨?_, ?_⟩⟩
    · have hlo' : a * higherPeriod k m + (k + 2) * m ≤ d + 1 := by omega
      have hh : (a : Int) * higherPeriod k m + ((k : Int) + 2) * m ≤ d + 1 := by
        exact_mod_cast hlo'
      linarith
    · have hh : (d : Int) ≤ a * higherPeriod k m + (2 * k - 4 : Nat) * m + 1 := by
        exact_mod_cast hhi
      have hk4 : ((2 * k - 4 : Nat) : Int) = 2 * (k : Int) - 4 := by omega
      rw [hk4] at hh
      linarith
theorem integer_even_outer_interval_avoids {k m a b x y : Int}
    (hk : 6 ≤ k) (hm : 1 ≤ m)
    (hx₁ : -2 * m + 2 ≤ x) (hx₂ : x ≤ 2 * m - 1) (hy : HigherEvenBand k m y) :
    a * (2 * (k - 1) * m) + x ≠ b * (2 * (k - 1) * m) + y := by
  have hpos : 0 < 2 * (k - 1) * m := mul_pos (mul_pos (by norm_num) (by omega)) (by omega)
  have hy₁ : 2 * m ≤ y := by rcases hy with hy | hy <;> nlinarith
  have hy₂ : y ≤ 2 * (k - 1) * m - 2 * m + 1 := by
    rcases hy with hy | hy <;> nlinarith
  exact integer_periodic_intervals_disjoint hpos hx₁ hx₂ (by omega) (by linarith)
theorem integer_even_middle_interval_avoids {k m a b x y : Int}
    (hk : 6 ≤ k) (hm : 1 ≤ m)
    (hx₁ : (k - 4) * m + 3 ≤ x) (hx₂ : x ≤ (k + 2) * m - 2)
    (hy : HigherEvenBand k m y) :
    a * (2 * (k - 1) * m) + x ≠ b * (2 * (k - 1) * m) + y := by
  have hpos : 0 < 2 * (k - 1) * m := mul_pos (mul_pos (by norm_num) (by omega)) (by omega)
  rcases hy with ⟨hy₁, hy₂⟩ | ⟨hy₁, hy₂⟩
  · intro he
    have hne := integer_periodic_intervals_disjoint hpos hx₁ hx₂
      (y := y + 2 * (k - 1) * m) (a := a) (b := b - 1) (by nlinarith) (by linarith)
    apply hne
    nlinarith
  · exact integer_periodic_intervals_disjoint hpos hx₁ hx₂ (by linarith) (by nlinarith)
theorem integer_even_middle_interval_avoids_short {k m a b x y : Int}
    (hk : 6 ≤ k) (hm : 1 ≤ m)
    (hx₁ : (k - 4) * m + 3 ≤ x) (hx₂ : x ≤ (k + 2) * m - 2)
    (hy₁ : 0 < y) (hy₂ : y < 2 * m) :
    a * (2 * (k - 1) * m) + x ≠ b * (2 * (k - 1) * m) + y := by
  have hpos : 0 < 2 * (k - 1) * m := mul_pos (mul_pos (by norm_num) (by omega)) (by omega)
  exact (integer_periodic_intervals_disjoint hpos (lo := 0) (hi := 2 * m - 1)
    (le_of_lt hy₁) (by omega) (by nlinarith) (by nlinarith)).symm
theorem higher_even_normalized_avoids_long {k m : Nat} {a b z ε y : Int}
    (hk : 5 ≤ k) (hm : 0 < m) (heven : k % 2 ≠ 1)
    (hz : z = 0 ∨ z = ((k : Int) - 2) * m + 1 ∨ z = (k : Int) * m - 1)
    (hε₁ : -2 * (m : Int) + 2 ≤ ε) (hε₂ : ε ≤ 2 * (m : Int) - 1)
    (hy : HigherEvenBand k m y) :
    a * higherPeriod k m + z + ε ≠ b * higherPeriod k m + y := by
  have hk' : (6 : Int) ≤ k := by omega
  have hm' : (1 : Int) ≤ m := by omega
  rw [higher_even_period_int hk heven]
  rcases hz with rfl | rfl | rfl
  · simpa only [add_zero] using integer_even_outer_interval_avoids hk' hm' hε₁ hε₂ hy
  · have hne := integer_even_middle_interval_avoids (a := a) (b := b) hk' hm'
      (x := ((k : Int) - 2) * m + 1 + ε) (by linarith) (by nlinarith) hy
    simpa only [add_assoc] using hne
  · have hne := integer_even_middle_interval_avoids (a := a) (b := b) hk' hm'
      (x := (k : Int) * m - 1 + ε) (by nlinarith) (by linarith) hy
    simpa only [add_assoc] using hne
theorem higher_even_gap_not_distance {k m q i j : Nat}
    (hk : 5 ≤ k) (hm : 0 < m) (heven : k % 2 ≠ 1)
    (hi : 0 < i) (hin : i ≤ q * higherPeriod k m)
    (hj : 0 < j) (hjn : j ≤ q * higherPeriod k m) (hij : i < j)
    (hc : higherColorValue k m i = higherColorValue k m j) :
    ¬ HigherDistance k m q (j - i) ∧
      ¬ HigherDistance k m q (q * higherPeriod k m + 1 - (j - i)) := by
  obtain ⟨a, b, s, t, δ, haq, hbq, hsm, htm, hδ, he⟩ :=
    higher_even_same_color_difference hk hm heven hi hin hj hjn hc
  have hk' : (6 : Int) ≤ k := by omega
  have hm' : (1 : Int) ≤ m := by omega
  have hkm : 6 * (m : Int) ≤ (k : Int) * m :=
    mul_le_mul_of_nonneg_right hk' (by omega)
  have hs : (0 : Int) ≤ s ∧ (s : Int) < m := by exact_mod_cast (And.intro (Nat.zero_le s) hsm)
  have ht : (0 : Int) ≤ t ∧ (t : Int) < m := by exact_mod_cast (And.intro (Nat.zero_le t) htm)
  have hL := higher_even_period_int (m := m) hk heven
  have hLpos : (0 : Int) < higherPeriod k m := by exact_mod_cast higherPeriod_pos hk hm
  have hfwd : ((j - i : Nat) : Int) =
      ((b : Int) - a) * higherPeriod k m + δ + 2 * ((t : Int) - s) := by
    rw [Int.natCast_sub (Nat.le_of_lt hij)]
    exact he
  have hwrap : ((q * higherPeriod k m + 1 - (j - i) : Nat) : Int) =
      ((q : Int) - b + a) * higherPeriod k m - δ + (1 - 2 * ((t : Int) - s)) := by
    rw [Int.natCast_sub (by omega), Int.natCast_add, Int.natCast_mul, hfwd]
    norm_num
    ring
  obtain ⟨af, zf, hzf, hef⟩ := higher_even_normalize_start (a := (b : Int) - a) hk heven hδ
  rw [hef] at hfwd
  have hδneg : -δ = 0 ∨ -δ = ((k : Int) - 2) * m + 1 ∨ -δ = (k : Int) * m - 1 ∨
      -δ = -(((k : Int) - 2) * m + 1) ∨ -δ = -((k : Int) * m - 1) := by
    rcases hδ with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by ring)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
  obtain ⟨aw, zw, hzw, hew⟩ :=
    higher_even_normalize_start (a := (q : Int) - b + a) hk heven hδneg
  have hwrap' : ((q * higherPeriod k m + 1 - (j - i) : Nat) : Int) =
      aw * higherPeriod k m + zw + (1 - 2 * ((t : Int) - s)) := by
    rw [hwrap, sub_eq_add_neg, hew]
  constructor
  · intro hd
    rcases higher_even_distance_int hk heven hd with ⟨hdpos, hdshort, hdmod⟩ | ⟨b', y, hdy, hy⟩
    · by_cases hz0 : zf = 0
      · have hLtwo : (higherPeriod k m : Int) % 2 = 0 := by
          exact_mod_cast higherPeriod_even (m := m) hk
        have hemod := congrArg (fun z : Int => z % 2) hfwd
        simp [Int.add_emod, Int.mul_emod, hLtwo, hz0] at hemod
        omega
      · have hmid : ((k : Int) - 4) * m + 3 ≤ zf + 2 * ((t : Int) - s) ∧
            zf + 2 * ((t : Int) - s) ≤ ((k : Int) + 2) * m - 2 := by
          rcases hzf with h | rfl | rfl
          · exact False.elim (hz0 h)
          · constructor <;> nlinarith only [hm', hs.1, hs.2, ht.1, ht.2]
          · constructor <;> nlinarith only [hm', hs.1, hs.2, ht.1, ht.2]
        have hne := integer_even_middle_interval_avoids_short (a := af) (b := 0)
          hk' hm' hmid.1 hmid.2 hdpos hdshort
        apply hne
        rw [hL] at hfwd
        simpa only [zero_mul, zero_add, add_assoc] using hfwd.symm
    · have hne := higher_even_normalized_avoids_long (a := af) (b := b') hk hm heven hzf
        (by omega : -2 * (m : Int) + 2 ≤ 2 * ((t : Int) - s))
        (by omega : 2 * ((t : Int) - s) ≤ 2 * (m : Int) - 1) hy
      exact hne (hfwd.symm.trans hdy)
  · intro hd
    rcases higher_even_distance_int hk heven hd with ⟨_, hdshort, _⟩ | ⟨b', y, hdy, hy⟩
    · have hcoef : (1 : Int) ≤ q - b + a := by omega
      have hmul := mul_le_mul_of_nonneg_right hcoef (le_of_lt hLpos)
      have hδbound : δ ≤ (k : Int) * m - 1 := by
        rcases hδ with rfl | rfl | rfl | rfl | rfl <;> nlinarith only [hm', hkm]
      have hLδ : 4 * (m : Int) + 1 ≤ higherPeriod k m - δ := by
        rw [hL]
        nlinarith only [hδbound, hkm]
      linarith
    · have hne := higher_even_normalized_avoids_long (a := aw) (b := b') hk hm heven hzw
        (by omega : -2 * (m : Int) + 2 ≤ 1 - 2 * ((t : Int) - s))
        (by omega : 1 - 2 * ((t : Int) - s) ≤ 2 * (m : Int) - 1) hy
      exact hne (hwrap'.symm.trans hdy)
theorem higher_even_punctured {k m q : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (heven : k % 2 ≠ 1) :
    ∀ v : ZMod (q * higherPeriod k m + 1),
      ∃ c : ZMod (q * higherPeriod k m + 1) → Fin (k - 1),
        ∀ u w, u ≠ v → w ≠ v → (higherGraph k m q).Adj u w → c u ≠ c w := by
  apply higher_punctured_of_gap_avoidance hk
  intro i j hi hin hj hjn hij hc
  exact higher_even_gap_not_distance hk hm heven hi hin hj hjn hij hc
theorem higher_punctured {k m q : Nat} (hk : 5 ≤ k) (hm : 0 < m) :
    ∀ v : ZMod (q * higherPeriod k m + 1),
      ∃ c : ZMod (q * higherPeriod k m + 1) → Fin (k - 1),
        ∀ u w, u ≠ v → w ≠ v → (higherGraph k m q).Adj u w → c u ≠ c w := by
  by_cases hodd : k % 2 = 1
  · exact higher_odd_punctured hk hm hodd
  · exact higher_even_punctured hk hm hodd
/-- The remaining obligation for these explicit witnesses is an edge-robustness bound. -/
theorem higher_erdos944_of_badEdges {k m q r : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hbad : ∀ c : ZMod (q * higherPeriod k m + 1) → Fin (k - 1),
      r < (badEdges (higherGraph k m q) c).ncard) :
    Erdos944.SimpleGraph.IsErdos944 (higherGraph k m q) k r := by
  have hG := critical_robust_of_punctured (higherGraph k m q) (higher_punctured hk hm) hbad
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hG
theorem equal_window_color_counts_force_period {α : Type*} [DecidableEq α]
    (c : Nat → α) {i L : Nat}
    (hc : windowSum (fun j => if c j = c i then 1 else 0) i L =
      windowSum (fun j => if c j = c i then 1 else 0) (i + 1) L) :
    c (i + L) = c i := by
  have hs := windowSum_shift (fun j => if c j = c i then 1 else 0) i L
  by_contra hne
  simp only [hne, if_false, if_true] at hs
  omega
theorem cyclic_period_dividing_order_pred_is_constant {α : Type*} (q L : Nat)
    (c : ZMod (q * L + 1) → α)
    (hperiod : ∀ v, c (v + (L : ZMod (q * L + 1))) = c v) :
    ∀ v w, c v = c w := by
  have hmul : ∀ t : Nat, ∀ v : ZMod (q * L + 1), c (v + (t * L : Nat)) = c v := by
    intro t
    induction t with
    | zero => intro v; simp
    | succ t ih =>
      intro v
      rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, hperiod, ih]
  have hneg : ((q * L : Nat) : ZMod (q * L + 1)) = -1 := by
    have hz := ZMod.natCast_self (q * L + 1)
    rw [Nat.cast_add, Nat.cast_one] at hz
    exact eq_neg_iff_add_eq_zero.mpr hz
  have hone : ∀ v : ZMod (q * L + 1), c (v + 1) = c v := by
    intro v
    have h := hmul q (v + 1)
    rw [hneg] at h
    have he : v + 1 + -1 = v := by abel
    rw [he] at h
    exact h.symm
  have hnat : ∀ t : Nat, c (t : ZMod (q * L + 1)) = c 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simpa only [Nat.cast_add, Nat.cast_one, hone] using ih
  intro v w
  have hv := hnat v.val
  have hw := hnat w.val
  simpa only [ZMod.natCast_zmod_val] using hv.trans hw.symm
theorem higher_cycle_adj {k m q : Nat} (hk : 5 ≤ k) (hm : 0 < m) (hq : 0 < q)
    (v : ZMod (q * higherPeriod k m + 1)) : (higherGraph k m q).Adj v (v + 1) := by
  have hL := higherPeriod_lower (m := m) hk
  have hn : 1 < q * higherPeriod k m + 1 := by nlinarith
  let : Fact (1 < q * higherPeriod k m + 1) := ⟨hn⟩
  refine ⟨?_, Or.inl ?_⟩
  · intro he
    have hz : (1 : ZMod (q * higherPeriod k m + 1)) = 0 := by
      simpa only [add_eq_left] using he.symm
    exact one_ne_zero hz
  · rw [add_sub_cancel_left, ZMod.val_one]
    exact Or.inl ⟨by omega, by omega, by omega⟩
theorem higher_periodic_coloring_has_bad_cycle_edge {α : Type*} {k m q : Nat}
    (hk : 5 ≤ k) (hm : 0 < m) (hq : 0 < q)
    (c : ZMod (q * higherPeriod k m + 1) → α)
    (hperiod : ∀ v, c (v + (higherPeriod k m : ZMod (q * higherPeriod k m + 1))) = c v)
    (v : ZMod (q * higherPeriod k m + 1)) :
    (higherGraph k m q).Adj v (v + 1) ∧ c v = c (v + 1) := by
  exact ⟨higher_cycle_adj hk hm hq v,
    cyclic_period_dividing_order_pred_is_constant q (higherPeriod k m) c hperiod v (v + 1)⟩
/-- A vertex is affected when it is incident to a monochromatic edge. -/
def badVertices {V : Type*} (G : SimpleGraph V) {k : Nat} (c : V → Fin k) : Set V :=
  {v | ∃ w, G.Adj v w ∧ c v = c w}
theorem badVertices_ncard_le {V : Type*} [Finite V] (G : SimpleGraph V)
    {k : Nat} (c : V → Fin k) : (badVertices G c).ncard ≤ 2 * (badEdges G c).ncard := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let E := (badEdges G c).toFinset
  have hsub : (badVertices G c).toFinset ⊆ E.biUnion Sym2.toFinset := by
    intro v hv
    obtain ⟨w, hadj, heq⟩ := Set.mem_toFinset.mp hv
    apply Finset.mem_biUnion.mpr
    refine ⟨s(v, w), Set.mem_toFinset.mpr ⟨v, w, rfl, hadj, heq⟩, ?_⟩
    simp [Sym2.toFinset_mk_eq]
  have hcard : (E.biUnion Sym2.toFinset).card ≤ E.card * 2 := by
    apply Finset.card_biUnion_le_card_mul
    intro e _
    rw [Sym2.card_toFinset]
    split <;> omega
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  simpa only [E, Nat.mul_comm] using (Finset.card_le_card hsub).trans hcard
theorem edge_proper_at_unaffected_vertex {V : Type*} (G : SimpleGraph V) {k : Nat}
    (c : V → Fin k) {v w : V} (hv : v ∉ badVertices G c) (hvw : G.Adj v w) :
    c v ≠ c w := by
  exact fun heq => hv ⟨w, hvw, heq⟩
theorem exists_clean_finite_block {V I J : Type*} [Finite V] [Fintype I]
    (B : Set V) (f : I × J → V) (hf : Function.Injective f)
    (hcard : B.ncard < Fintype.card I) : ∃ i : I, ∀ j : J, f (i, j) ∉ B := by
  classical
  let : Fintype B := Fintype.ofFinite B
  by_contra hnone
  have hhit : ∀ i : I, ∃ j : J, f (i, j) ∈ B := by
    simpa only [not_exists, not_forall, not_not] using hnone
  choose j hj using hhit
  let g : I → B := fun i => ⟨f (i, j i), hj i⟩
  have hg : Function.Injective g := by
    intro i i' he
    have hpair := hf (congrArg Subtype.val he)
    exact congrArg Prod.fst hpair
  have hle := Fintype.card_le_of_injective g hg
  rw [Set.fintypeCard_eq_ncard] at hle
  omega
theorem exists_unaffected_finite_block {V I J : Type*} [Finite V] [Fintype I]
    (G : SimpleGraph V) {k r : Nat} (c : V → Fin k)
    (f : I × J → V) (hf : Function.Injective f)
    (hbad : (badEdges G c).ncard ≤ r) (hsize : 2 * r < Fintype.card I) :
    ∃ i : I, ∀ j : J, f (i, j) ∉ badVertices G c := by
  apply exists_clean_finite_block (badVertices G c) f hf
  have hbound := badVertices_ncard_le G c
  omega
theorem cyclic_block_index_injective {n C B : Nat} [NeZero n] (hsize : C * B ≤ n)
    (v : ZMod n) :
    Function.Injective (fun p : Fin C × Fin B => v + ((p.2.val + B * p.1.val : Nat) : ZMod n)) := by
  intro p p' hp
  have hz : (((finProdFinEquiv p).val : Nat) : ZMod n) =
      (((finProdFinEquiv p').val : Nat) : ZMod n) := by
    have he := congrArg (fun z : ZMod n => z - v) hp
    simpa [finProdFinEquiv] using he
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt ((finProdFinEquiv p).isLt.trans_le hsize),
    Nat.mod_eq_of_lt ((finProdFinEquiv p').isLt.trans_le hsize)] at hv
  exact finProdFinEquiv.injective (Fin.ext hv)
theorem exists_unaffected_cyclic_block {n B p r : Nat} [NeZero n]
    (G : SimpleGraph (ZMod n)) (c : ZMod n → Fin p)
    (hbad : (badEdges G c).ncard ≤ r) (hfit : (2 * r + 1) * B ≤ n) (v : ZMod n) :
    ∃ a : Fin (2 * r + 1), ∀ j : Fin B,
      v + ((j.val + B * a.val : Nat) : ZMod n) ∉ badVertices G c := by
  apply exists_unaffected_finite_block G c _ (cyclic_block_index_injective hfit v) hbad
  simp only [Fintype.card_fin]
  omega
theorem higher_exists_unaffected_block {k m p r : Nat}
    (c : ZMod ((24 * r + 12) * higherPeriod k m + 1) → Fin p)
    (hbad : (badEdges (higherGraph k m (24 * r + 12)) c).ncard ≤ r)
    (v : ZMod ((24 * r + 12) * higherPeriod k m + 1)) :
    ∃ a : Nat, a + 3 * higherPeriod k m ≤ (6 * r + 3) * higherPeriod k m ∧
      ∀ j : Nat, j < 3 * higherPeriod k m →
        v + ((a + j : Nat) : ZMod ((24 * r + 12) * higherPeriod k m + 1)) ∉
          badVertices (higherGraph k m (24 * r + 12)) c := by
  have hfit : (2 * r + 1) * (3 * higherPeriod k m) ≤
      (24 * r + 12) * higherPeriod k m + 1 := by nlinarith
  obtain ⟨a, ha⟩ := exists_unaffected_cyclic_block
    (higherGraph k m (24 * r + 12)) c hbad hfit v
  refine ⟨3 * higherPeriod k m * a.val, ?_, ?_⟩
  · have hle := Nat.mul_le_mul_left (3 * higherPeriod k m) a.isLt
    nlinarith
  · intro j hj
    simpa only [Nat.add_comm] using ha ⟨j, hj⟩
/-- A local color constraint sufficient for the robustness proof.
The window has `(6*r+3)*L` vertices and contains a clean block of length `3*L`.
The graph order is `(24*r+12)*L+1`. -/
def HigherLocalPropagation (k m r : Nat) : Prop :=
  ∀ c : ZMod ((24 * r + 12) * higherPeriod k m + 1) → Fin (k - 1),
    (badEdges (higherGraph k m (24 * r + 12)) c).ncard ≤ r →
    ∀ v : ZMod ((24 * r + 12) * higherPeriod k m + 1), ∀ a : Nat,
      a + 3 * higherPeriod k m ≤ (6 * r + 3) * higherPeriod k m →
      (∀ j : Nat, j < 3 * higherPeriod k m →
        v + ((a + j : Nat) : ZMod ((24 * r + 12) * higherPeriod k m + 1)) ∉
          badVertices (higherGraph k m (24 * r + 12)) c) →
      c (v + (higherPeriod k m : ZMod ((24 * r + 12) * higherPeriod k m + 1))) = c v
theorem higher_badEdges_bound_of_local_propagation {k m r : Nat}
    (hk : 5 ≤ k) (hm : 0 < m) (hlocal : HigherLocalPropagation k m r) :
    ∀ c : ZMod ((24 * r + 12) * higherPeriod k m + 1) → Fin (k - 1),
      r < (badEdges (higherGraph k m (24 * r + 12)) c).ncard := by
  intro c
  by_contra hnone
  have hbad : (badEdges (higherGraph k m (24 * r + 12)) c).ncard ≤ r := by omega
  have hperiod : ∀ v : ZMod ((24 * r + 12) * higherPeriod k m + 1),
      c (v + (higherPeriod k m : ZMod ((24 * r + 12) * higherPeriod k m + 1))) = c v := by
    intro v
    obtain ⟨a, ha, hclean⟩ := higher_exists_unaffected_block c hbad v
    exact hlocal c hbad v a ha hclean
  obtain ⟨a, _, hclean⟩ := higher_exists_unaffected_block c hbad 0
  have hL := higherPeriod_pos hk hm
  have ha := hclean 0 (by omega)
  simp only [Nat.add_zero, zero_add] at ha
  obtain ⟨hadj, heq⟩ := higher_periodic_coloring_has_bad_cycle_edge hk hm
    (by omega : 0 < 24 * r + 12) c hperiod (a : ZMod ((24 * r + 12) * higherPeriod k m + 1))
  exact ha ⟨_, hadj, heq⟩
theorem higher_erdos944_of_local_propagation {k m r : Nat}
    (hk : 5 ≤ k) (hm : 0 < m) (hlocal : HigherLocalPropagation k m r) :
    Erdos944.SimpleGraph.IsErdos944 (higherGraph k m (24 * r + 12)) k r := by
  exact higher_erdos944_of_badEdges hk hm (higher_badEdges_bound_of_local_propagation hk hm hlocal)

/-
## Local periodicity in the higher-color construction
The clique and ten-vertex counting arguments below formalize Claim 4.4
of Skottová and Steiner, arXiv:2508.08703v1. The two-color-option result
formalizes the odd case of Claim 4.8. The proof of Claim 4.9 here uses an
unaffected vertex in a color class of size greater than 2*r. The local
structure and the full propagation argument are proved below.
-/
theorem higher_distance_adj {k m q d : Nat} (hdpos : 0 < d)
    (hdlt : d < q * higherPeriod k m + 1) (hd : HigherDistance k m q d)
    (v : ZMod (q * higherPeriod k m + 1)) :
    (higherGraph k m q).Adj v (v + (d : ZMod (q * higherPeriod k m + 1))) := by
  have hval : (d : ZMod (q * higherPeriod k m + 1)).val = d := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdlt]
  refine ⟨?_, Or.inl ?_⟩
  · intro he
    have hz : (d : ZMod (q * higherPeriod k m + 1)) = 0 := by
      simpa only [add_eq_left] using he.symm
    have hv := congrArg ZMod.val hz
    rw [hval, ZMod.val_zero] at hv
    omega
  · simpa only [add_sub_cancel_left, hval] using hd
theorem higher_adj_nat_indices {k m q i j : Nat} (hij : i < j)
    (hjn : j < q * higherPeriod k m + 1) (hd : HigherDistance k m q (j - i))
    (v : ZMod (q * higherPeriod k m + 1)) :
    (higherGraph k m q).Adj (v + (i : ZMod (q * higherPeriod k m + 1)))
      (v + (j : ZMod (q * higherPeriod k m + 1))) := by
  have he : v + (j : ZMod (q * higherPeriod k m + 1)) =
      (v + (i : ZMod (q * higherPeriod k m + 1))) + (j - i : Nat) := by
    rw [Nat.cast_sub (Nat.le_of_lt hij)]
    abel
  rw [he]
  exact higher_distance_adj (by omega) (by omega) hd _
/-- The distance constraints on a finite interval, without choosing its cyclic origin. -/
def HigherProperOn {α : Type*} (k m q : Nat) (c : Nat → α) (len : Nat) : Prop :=
  ∀ i j : Nat, i < j → j < len → HigherDistance k m q (j - i) → c i ≠ c j
theorem higherProperOn_of_clean {k m q p len : Nat}
    (c : ZMod (q * higherPeriod k m + 1) → Fin p)
    (v : ZMod (q * higherPeriod k m + 1)) (hlen : len ≤ q * higherPeriod k m + 1)
    (hclean : ∀ j : Nat, j < len →
      v + (j : ZMod (q * higherPeriod k m + 1)) ∉ badVertices (higherGraph k m q) c) :
    HigherProperOn k m q (fun j => c (v + (j : ZMod (q * higherPeriod k m + 1)))) len := by
  intro i j hij hj hd
  exact edge_proper_at_unaffected_vertex (higherGraph k m q) c
    (hclean i (by omega)) (higher_adj_nat_indices hij (hj.trans_le hlen) hd v)
theorem higherProperOn_shift {α : Type*} {k m q a len len' : Nat} {c : Nat → α}
    (hc : HigherProperOn k m q c len) (ha : a + len' ≤ len) :
    HigherProperOn k m q (fun j => c (a + j)) len' := by
  intro i j hij hj hd
  apply hc (a + i) (a + j) (by omega) (by omega)
  simpa only [Nat.add_sub_add_left] using hd

/-- Fixing `s` gives one clique; fixing `a` gives a color class in the model coloring. -/
def higherPairedIndex (m s a : Nat) : Nat :=
  2 * m * (a / 2) + 2 * s + a % 2
theorem higherPairedIndex_strictMono {m s : Nat} (hm : 0 < m) :
    StrictMono (higherPairedIndex m s) := by
  intro a b hab
  have ha := Nat.mod_add_div a 2
  have hb := Nat.mod_add_div b 2
  have harem := Nat.mod_lt a (by omega : 0 < 2)
  have hbrem := Nat.mod_lt b (by omega : 0 < 2)
  by_cases hdiv : a / 2 = b / 2
  · have hbits : a % 2 < b % 2 := by omega
    unfold higherPairedIndex
    rw [hdiv]
    omega
  · have hrows : a / 2 + 1 ≤ b / 2 := by omega
    have hmul := Nat.mul_le_mul_left (2 * m) hrows
    unfold higherPairedIndex
    nlinarith only [hm, hmul, harem, hbrem, Nat.zero_le (a % 2), Nat.zero_le (b % 2)]
theorem higherPairedIndex_rowCode {m s a : Nat} (hm : 0 < m) (hs : s < m) :
    higherRowCode m (higherPairedIndex m s a) = a := by
  have hrem : 2 * s + a % 2 < 2 * m := by omega
  have hform : higherPairedIndex m s a = (2 * s + a % 2) + (2 * m) * (a / 2) := by
    unfold higherPairedIndex
    ring
  have hdiv : higherPairedIndex m s a / (2 * m) = a / 2 := by
    rw [hform, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hrem, zero_add]
  have hmod : higherPairedIndex m s a % (2 * m) = 2 * s + a % 2 := by
    have he := Nat.mod_add_div (higherPairedIndex m s a) (2 * m)
    rw [hdiv] at he
    nlinarith only [he, hform]
  unfold higherRowCode
  rw [hdiv, hmod]
  omega
theorem higherPairedIndex_lt_period {k m s a : Nat} (hk : 5 ≤ k) (_hm : 0 < m)
    (hodd : k % 2 = 1) (hs : s < m) (ha : a < k - 1) :
    higherPairedIndex m s a < higherPeriod k m := by
  have hc : (k - 1) % 2 = 0 := by omega
  have hrows : 2 * (a / 2) + 2 ≤ k - 1 := by omega
  have hmul := Nat.mul_le_mul_right m hrows
  have hrem : 2 * s + a % 2 < 2 * m := by omega
  simp only [higherPeriod, hodd, if_true]
  unfold higherPairedIndex
  nlinarith only [hmul, hrem]
theorem higherPairedIndex_injective {m c : Nat} (hm : 0 < m) :
    Function.Injective (fun p : Fin m × Fin c => higherPairedIndex m p.1.val p.2.val) := by
  intro p p' he
  have hc := congrArg (higherRowCode m) he
  rw [higherPairedIndex_rowCode hm p.1.isLt,
    higherPairedIndex_rowCode hm p'.1.isLt] at hc
  have hcolor : p.2 = p'.2 := Fin.ext hc
  have hs : p.1 = p'.1 := by
    apply Fin.ext
    dsimp only [higherPairedIndex] at he
    rw [hc] at he
    omega
  exact Prod.ext hs hcolor
theorem higherPairedIndex_surjective {k m : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hodd : k % 2 = 1) (x : Fin (higherPeriod k m)) :
    ∃ p : Fin m × Fin (k - 1), higherPairedIndex m p.1.val p.2.val = x.val := by
  obtain ⟨t, s, b, hs, hb, hx, hc⟩ := higher_row_decomposition (x := x.val) hm
  have ha := higher_rowCode_bound hk hm x.isLt
  rw [hc] at ha
  simp only [hodd, if_true] at ha
  refine ⟨(⟨s, hs⟩, ⟨2 * t + b, ha⟩), ?_⟩
  have hdiv : (2 * t + b) / 2 = t := by omega
  have hmod : (2 * t + b) % 2 = b := by omega
  change higherPairedIndex m s (2 * t + b) = _
  simp only [higherPairedIndex, hdiv, hmod]
  exact hx.symm
noncomputable def higherOddPeriodEquiv {k m : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hodd : k % 2 = 1) : Fin m × Fin (k - 1) ≃ Fin (higherPeriod k m) :=
  Equiv.ofBijective
    (fun p => ⟨higherPairedIndex m p.1.val p.2.val,
      higherPairedIndex_lt_period hk hm hodd p.1.isLt p.2.isLt⟩)
    ⟨fun _ _ h => higherPairedIndex_injective hm (congrArg Fin.val h),
      fun x => by
        obtain ⟨p, hp⟩ := higherPairedIndex_surjective hk hm hodd x
        exact ⟨p, Fin.ext hp⟩⟩
theorem higher_odd_clique_distance {k m q s a b : Nat}
    (hk : 5 ≤ k) (hm : 0 < m) (hq : 2 ≤ q) (hodd : k % 2 = 1)
    (hab : a < b) (hb : b < k - 1) :
    HigherDistance k m q (higherPairedIndex m s b - higherPairedIndex m s a) := by
  have hi := higherPairedIndex_strictMono (s := s) hm hab
  have hsub : higherPairedIndex m s b - higherPairedIndex m s a + higherPairedIndex m s a =
      higherPairedIndex m s b := Nat.sub_add_cancel (Nat.le_of_lt hi)
  have hba : a % 2 < 2 := Nat.mod_lt _ (by omega)
  have hbb : b % 2 < 2 := Nat.mod_lt _ (by omega)
  have hrows : a / 2 ≤ b / 2 := by omega
  have he : higherPairedIndex m s b + 2 * m * (a / 2) + a % 2 =
      higherPairedIndex m s a + 2 * m * (b / 2) + b % 2 := by
    unfold higherPairedIndex
    ring
  by_cases hroweq : a / 2 = b / 2
  · have hbits : a % 2 = 0 ∧ b % 2 = 1 := by omega
    have hd : higherPairedIndex m s b - higherPairedIndex m s a = 1 := by
      rw [hroweq, hbits.1, hbits.2] at he
      omega
    rw [hd]
    exact Or.inl ⟨by omega, by omega, by omega⟩
  · have hrows' : a / 2 + 1 ≤ b / 2 := by omega
    have hstep := Nat.mul_le_mul_left (2 * m) hrows'
    have hlow : 2 * m ≤ higherPairedIndex m s b - higherPairedIndex m s a + 1 := by
      nlinarith only [hsub, he, hstep, hba, Nat.zero_le (b % 2)]
    have hdiff : 2 * m - 1 ≤ higherPairedIndex m s b - higherPairedIndex m s a := by omega
    by_cases hshort : higherPairedIndex m s b - higherPairedIndex m s a < 2 * m
    · exact Or.inl ⟨by omega, hshort, by omega⟩
    · right; left
      refine ⟨0, by omega, by simpa using Nat.le_of_not_gt hshort, ?_⟩
      simp only [zero_mul, zero_add, hodd, if_true]
      have hbrows : 2 * (b / 2) ≤ k - 3 := by omega
      have hmax := Nat.mul_le_mul_right m hbrows
      have hamin : 0 ≤ 2 * m * (a / 2) := Nat.zero_le _
      nlinarith only [hsub, he, hmax, hamin, hbb, Nat.zero_le (a % 2)]
theorem higher_odd_clique_coloring_injective {k m q : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (hodd : k % 2 = 1) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (higherPeriod k m)) (s : Fin m) :
    Function.Injective (fun a : Fin (k - 1) => c (higherPairedIndex m s.val a.val)) := by
  intro a b he
  by_contra hab
  have hval : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hval with h | h
  · exact hc _ _ (higherPairedIndex_strictMono hm h)
      (higherPairedIndex_lt_period hk hm hodd s.isLt b.isLt)
      (higher_odd_clique_distance hk hm hq hodd h b.isLt) he
  · exact hc _ _ (higherPairedIndex_strictMono hm h)
      (higherPairedIndex_lt_period hk hm hodd s.isLt a.isLt)
      (higher_odd_clique_distance hk hm hq hodd h a.isLt) he.symm
theorem finite_injective_indicator_sum {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (hf : Function.Injective f) (a : α) :
    (∑ b : α, if f b = a then (1 : Int) else 0) = 1 := by
  have hbij : Function.Bijective f := ⟨hf, Finite.surjective_of_injective hf⟩
  rw [hbij.sum_comp (fun b => if b = a then (1 : Int) else 0)]
  simp
theorem higher_odd_period_color_sum {k m q : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (hodd : k % 2 = 1) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (higherPeriod k m)) (a : Fin (k - 1)) :
    (∑ j : Fin (higherPeriod k m), if c j.val = a then (1 : Int) else 0) = m := by
  have he := (higherOddPeriodEquiv hk hm hodd).sum_comp
    (fun j => if c j.val = a then (1 : Int) else 0)
  rw [← he, Fintype.sum_prod_type]
  change (∑ s : Fin m, ∑ b : Fin (k - 1),
    if c (higherPairedIndex m s.val b.val) = a then (1 : Int) else 0) = m
  have hsum (s : Fin m) : (∑ b : Fin (k - 1),
      if c (higherPairedIndex m s.val b.val) = a then (1 : Int) else 0) = 1 :=
    finite_injective_indicator_sum _ (higher_odd_clique_coloring_injective hk hm hq hodd hc s) a
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
theorem higher_odd_window_color_count {k m q len : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (hodd : k % 2 = 1) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c len) {i : Nat} (hi : i + higherPeriod k m ≤ len)
    (a : Fin (k - 1)) :
    windowSum (fun j => if c j = a then (1 : Int) else 0) i (higherPeriod k m) = m := by
  have hs := higher_odd_period_color_sum hk hm hq hodd (higherProperOn_shift hc hi) a
  unfold windowSum
  rw [partialSum_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  exact hs
theorem higher_odd_local_periodicity {k m q : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (hodd : k % 2 = 1) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) {i : Nat}
    (hi : i < 2 * higherPeriod k m) : c (i + higherPeriod k m) = c i := by
  have h₁ := higher_odd_window_color_count hk hm hq hodd hc
    (i := i) (by omega) (c i)
  have h₂ := higher_odd_window_color_count hk hm hq hodd hc
    (i := i + 1) (by omega) (c i)
  exact equal_window_color_counts_force_period c (h₁.trans h₂.symm)
/-- Replace every vertex of a five-cycle by an adjacent pair. -/
def FivePairAdjacent (a b : Fin 5 × Fin 2) : Prop :=
  a ≠ b ∧ (a.1 = b.1 ∨ Nat.dist a.1.val b.1.val = 1 ∨ Nat.dist a.1.val b.1.val = 4)

theorem five_pairs_three_have_edge : ∀ a b c : Fin 5 × Fin 2,
    a ≠ b → a ≠ c → b ≠ c →
      FivePairAdjacent a b ∨ FivePairAdjacent a c ∨ FivePairAdjacent b c := by
  simp only [Prod.forall, FivePairAdjacent]
  decide
theorem five_pair_color_class_card_le_two {α : Type*} [DecidableEq α]
    (φ : Fin 5 × Fin 2 → α)
    (hφ : ∀ a b, FivePairAdjacent a b → φ a ≠ φ b) (color : α) :
    (Finset.univ.filter (fun a => φ a = color)).card ≤ 2 := by
  by_contra hnone
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card_iff.mp (show 2 < (Finset.univ.filter (fun a => φ a = color)).card by omega)
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  have hc' := (Finset.mem_filter.mp hc).2
  rcases five_pairs_three_have_edge a b c hab hac hbc with h | h | h
  · exact hφ a b h (ha'.trans hb'.symm)
  · exact hφ a c h (ha'.trans hc'.symm)
  · exact hφ b c h (hb'.trans hc'.symm)
theorem five_pair_color_indicator_sum_le_two {α : Type*} [DecidableEq α]
    (φ : Fin 5 × Fin 2 → α)
    (hφ : ∀ a b, FivePairAdjacent a b → φ a ≠ φ b) (color : α) :
    (∑ a : Fin 5 × Fin 2, if φ a = color then (1 : Int) else 0) ≤ 2 := by
  rw [Finset.sum_boole]
  exact_mod_cast five_pair_color_class_card_le_two φ hφ color
/-- The five pair offsets, with `T=(k-4)*m` in the circulant application. -/
def fivePairBase (m T : Nat) (a : Fin 5) : Nat :=
  match a.val with
  | 0 => 0
  | 1 => T
  | 2 => T + 2 * m
  | 3 => T + 4 * m
  | _ => 2 * T + 4 * m

def fivePairIndex (m T s : Nat) (a : Fin 5 × Fin 2) : Nat :=
  fivePairBase m T a.1 + 2 * s + a.2.val
theorem fivePairIndex_gap_cases (m T s : Nat) (a b : Fin 5 × Fin 2)
    (hab : FivePairAdjacent a b) :
    let d := Nat.dist (fivePairIndex m T s a) (fivePairIndex m T s b)
    d = 1 ∨ (2 * m - 1 ≤ d ∧ d ≤ 2 * m + 1) ∨
      (T - 1 ≤ d ∧ d ≤ T + 1) ∨ (2 * T + 4 * m - 1 ≤ d ∧ d ≤ 2 * T + 4 * m + 1) := by
  rcases a with ⟨a, u⟩
  rcases b with ⟨b, v⟩
  fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases v <;>
    norm_num [FivePairAdjacent, Nat.dist] at hab
  all_goals
    simp only [fivePairIndex, fivePairBase, Nat.dist]
    omega
theorem fivePairIndex_lt {m s : Nat} (_hm : 0 < m) (hs : s < m) (T : Nat)
    (a : Fin 5 × Fin 2) : fivePairIndex m T s a < 2 * T + 6 * m := by
  rcases a with ⟨a, b⟩
  have hb := b.isLt
  fin_cases a <;> simp only [fivePairIndex, fivePairBase] <;> omega
theorem fivePairIndex_dist_pos {m T s : Nat} (hm : 0 < m) (hT : 2 * m ≤ T)
    {a b : Fin 5 × Fin 2} (hab : FivePairAdjacent a b) :
    0 < Nat.dist (fivePairIndex m T s a) (fivePairIndex m T s b) := by
  rcases fivePairIndex_gap_cases m T s a b hab with h | h | h | h <;> omega
theorem higher_even_width_identity {k m : Nat} (hk : 5 ≤ k) (heven : k % 2 ≠ 1) :
    2 * ((k - 4) * m) + 6 * m = higherPeriod k m := by
  have hK : 2 * (k - 4) + 6 = 2 * (k - 1) := by omega
  simp only [higherPeriod, heven, if_false]
  calc
    2 * ((k - 4) * m) + 6 * m = (2 * (k - 4) + 6) * m := by ring
    _ = 2 * (k - 1) * m := by rw [hK]
theorem higher_even_width_lower {k m : Nat} (hk : 5 ≤ k) (heven : k % 2 ≠ 1) :
    2 * m ≤ (k - 4) * m := by
  have hK : 2 ≤ k - 4 := by omega
  exact Nat.mul_le_mul_right m hK
theorem higher_even_first_distance_band {k m q d : Nat} (hm : 0 < m) (hq : 2 ≤ q)
    (heven : k % 2 ≠ 1) (hlo : 2 * m - 1 ≤ d) (hhi : d ≤ (k - 4) * m + 1) :
    HigherDistance k m q d := by
  by_cases hshort : d < 2 * m
  · exact Or.inl ⟨by omega, hshort, by omega⟩
  · refine Or.inr (Or.inl ⟨0, by omega, by simpa using Nat.le_of_not_gt hshort, ?_⟩)
    simp only [zero_mul, zero_add, heven, if_false]
    omega
theorem higher_even_aux_distance {k m q s : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (heven : k % 2 ≠ 1) {a b : Fin 5 × Fin 2}
    (hab : FivePairAdjacent a b) :
    HigherDistance k m q (Nat.dist (fivePairIndex m ((k - 4) * m) s a)
      (fivePairIndex m ((k - 4) * m) s b)) := by
  have hT := higher_even_width_lower (m := m) hk heven
  rcases fivePairIndex_gap_cases m ((k - 4) * m) s a b hab with h | h | h | h
  · rw [h]
    exact Or.inl ⟨by omega, by omega, by omega⟩
  · exact higher_even_first_distance_band hm hq heven h.1 (by omega)
  · exact higher_even_first_distance_band hm hq heven (by omega) h.2
  · refine Or.inr (Or.inr ⟨heven, 0, by omega, ?_, ?_⟩)
    · simp only [zero_mul, zero_add]
      have hK : k + 2 = (k - 4) + 6 := by omega
      rw [hK, Nat.add_mul]
      omega
    · simp only [zero_mul, zero_add]
      have hK : 2 * k - 4 = 2 * (k - 4) + 4 := by omega
      rw [hK, Nat.add_mul, Nat.mul_assoc]
      exact h.2
theorem higher_even_aux_color_proper {α : Type*} {k m q s : Nat}
    (hk : 5 ≤ k) (hm : 0 < m) (hq : 2 ≤ q) (heven : k % 2 ≠ 1)
    {c : Nat → α} (hc : HigherProperOn k m q c (higherPeriod k m)) (hs : s < m) :
    ∀ a b : Fin 5 × Fin 2, FivePairAdjacent a b →
      c (fivePairIndex m ((k - 4) * m) s a) ≠ c (fivePairIndex m ((k - 4) * m) s b) := by
  intro a b hab
  have hdist := higher_even_aux_distance (s := s) hk hm hq heven hab
  have hpos := fivePairIndex_dist_pos (s := s) hm (higher_even_width_lower (m := m) hk heven) hab
  have ha := fivePairIndex_lt hm hs ((k - 4) * m) a
  have hb := fivePairIndex_lt hm hs ((k - 4) * m) b
  rw [higher_even_width_identity hk heven] at ha hb
  rcases lt_trichotomy (fivePairIndex m ((k - 4) * m) s a)
      (fivePairIndex m ((k - 4) * m) s b) with h | h | h
  · rw [Nat.dist_eq_sub_of_le (Nat.le_of_lt h)] at hdist
    exact hc _ _ h hb hdist
  · rw [h, Nat.dist_self] at hpos
    omega
  · rw [Nat.dist_eq_sub_of_le_right (Nat.le_of_lt h)] at hdist
    exact (hc _ _ h ha hdist).symm
theorem higher_even_aux_color_sum_le_two {α : Type*} [DecidableEq α] {k m q s : Nat}
    (hk : 5 ≤ k) (hm : 0 < m) (hq : 2 ≤ q) (heven : k % 2 ≠ 1)
    {c : Nat → α} (hc : HigherProperOn k m q c (higherPeriod k m)) (hs : s < m) (color : α) :
    (∑ a : Fin 5 × Fin 2,
      if c (fivePairIndex m ((k - 4) * m) s a) = color then (1 : Int) else 0) ≤ 2 := by
  exact five_pair_color_indicator_sum_le_two _ (higher_even_aux_color_proper hk hm hq heven hc hs) color
theorem two_stride_interval_decomposition {m base j : Nat} (hlo : base ≤ j)
    (hhi : j < base + 2 * m) :
    ∃ s : Fin m, ∃ b : Fin 2, base + 2 * s.val + b.val = j := by
  refine ⟨⟨(j - base) / 2, by omega⟩, ⟨(j - base) % 2, Nat.mod_lt _ (by omega)⟩, ?_⟩
  dsimp only
  omega
theorem fivePairIndex_cover {m T j : Nat}
    (hj : j < 2 * m ∨ (T ≤ j ∧ j < T + 6 * m) ∨
      (2 * T + 4 * m ≤ j ∧ j < 2 * T + 6 * m)) :
    ∃ p : Fin m × (Fin 5 × Fin 2), fivePairIndex m T p.1.val p.2 = j := by
  have hcover (a : Fin 5) (hlo : fivePairBase m T a ≤ j)
      (hhi : j < fivePairBase m T a + 2 * m) :
      ∃ p : Fin m × (Fin 5 × Fin 2), fivePairIndex m T p.1.val p.2 = j := by
    obtain ⟨s, b, he⟩ := two_stride_interval_decomposition hlo hhi
    exact ⟨(s, (a, b)), he⟩
  rcases hj with hj | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · exact hcover 0 (by simp [fivePairBase]) (by simpa [fivePairBase] using hj)
  · by_cases h₁ : j < T + 2 * m
    · exact hcover 1 (by simpa [fivePairBase] using hlo) (by simpa [fivePairBase] using h₁)
    · by_cases h₂ : j < T + 4 * m
      · apply hcover 2
        · change T + 2 * m ≤ j
          omega
        · change j < T + 2 * m + 2 * m
          omega
      · apply hcover 3
        · change T + 4 * m ≤ j
          omega
        · change j < T + 4 * m + 2 * m
          omega
  · apply hcover 4
    · exact hlo
    · change j < 2 * T + 4 * m + 2 * m
      omega
theorem higher_even_anchored_color_cover {α : Type*} {k m q : Nat}
    (hk : 5 ≤ k) (hm : 0 < m) (hq : 2 ≤ q) (heven : k % 2 ≠ 1)
    {c : Nat → α} (hc : HigherProperOn k m q c (higherPeriod k m))
    {j : Nat} (hj : j < higherPeriod k m) (hcolor : c j = c 0) :
    ∃ p : Fin m × (Fin 5 × Fin 2), fivePairIndex m ((k - 4) * m) p.1.val p.2 = j := by
  let T := (k - 4) * m
  have hL : higherPeriod k m = 2 * T + 6 * m := (higher_even_width_identity hk heven).symm
  apply fivePairIndex_cover
  by_cases hsmall : j < 2 * m
  · exact Or.inl hsmall
  have hnot : ¬ HigherDistance k m q j := by
    intro hd
    exact hc 0 j (by omega) hj (by simpa only [Nat.sub_zero] using hd) hcolor.symm
  by_cases hlo : T ≤ j
  · by_cases hhi : j < T + 6 * m
    · exact Or.inr (Or.inl ⟨hlo, hhi⟩)
    · by_cases hhigh : 2 * T + 4 * m ≤ j
      · exact Or.inr (Or.inr ⟨hhigh, by omega⟩)
      · exfalso
        apply hnot
        refine Or.inr (Or.inr ⟨heven, 0, by omega, ?_, ?_⟩)
        · simp only [zero_mul, zero_add]
          have hK : k + 2 = (k - 4) + 6 := by omega
          rw [hK, Nat.add_mul]
          change T + 6 * m - 1 ≤ j
          omega
        · simp only [zero_mul, zero_add]
          have hK : 2 * k - 4 = 2 * (k - 4) + 4 := by omega
          rw [hK, Nat.add_mul, Nat.mul_assoc]
          change j ≤ 2 * T + 4 * m + 1
          omega
  · exact False.elim (hnot (higher_even_first_distance_band hm hq heven (by omega) (by omega)))
theorem higher_even_anchored_color_card_le {α : Type*} [DecidableEq α] {k m q : Nat}
    (hk : 5 ≤ k) (hm : 0 < m) (hq : 2 ≤ q) (heven : k % 2 ≠ 1)
    {c : Nat → α} (hc : HigherProperOn k m q c (higherPeriod k m)) :
    (Finset.univ.filter (fun j : Fin (higherPeriod k m) => c j.val = c 0)).card ≤ 2 * m := by
  classical
  let A := Finset.univ.filter (fun j : Fin (higherPeriod k m) => c j.val = c 0)
  let B := Finset.univ.filter (fun p : Fin m × (Fin 5 × Fin 2) =>
    c (fivePairIndex m ((k - 4) * m) p.1.val p.2) = c 0)
  let f : Fin m × (Fin 5 × Fin 2) → Fin (higherPeriod k m) := fun p =>
    ⟨fivePairIndex m ((k - 4) * m) p.1.val p.2,
      by simpa only [higher_even_width_identity hk heven] using
        fivePairIndex_lt hm p.1.isLt ((k - 4) * m) p.2⟩
  have hAB : A ⊆ B.image f := by
    intro j hj
    have hcolor := (Finset.mem_filter.mp hj).2
    obtain ⟨p, hp⟩ := higher_even_anchored_color_cover hk hm hq heven hc j.isLt hcolor
    apply Finset.mem_image.mpr
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext hp⟩
    rw [hp]
    exact hcolor
  have hsum : (∑ p : Fin m × (Fin 5 × Fin 2),
      if c (fivePairIndex m ((k - 4) * m) p.1.val p.2) = c 0 then (1 : Int) else 0) ≤ 2 * m := by
    rw [Fintype.sum_prod_type]
    have hle := Finset.sum_le_sum (s := Finset.univ) (fun s (_ : s ∈ (Finset.univ : Finset (Fin m))) =>
      higher_even_aux_color_sum_le_two hk hm hq heven hc s.isLt (c 0))
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hle
  have hcard : B.card ≤ 2 * m := by
    rw [Finset.sum_boole] at hsum
    exact_mod_cast hsum
  exact (Finset.card_le_card hAB).trans ((Finset.card_image_le).trans hcard)
theorem higherProperOn_reverse {α : Type*} {k m q last len span : Nat} {c : Nat → α}
    (hc : HigherProperOn k m q c len) (hlast : last < len) (hspan : span ≤ last + 1) :
    HigherProperOn k m q (fun j => c (last - j)) span := by
  intro i j hij hj hd
  have he : last - i - (last - j) = j - i := by omega
  exact (hc (last - j) (last - i) (by omega) (by omega) (he.symm ▸ hd)).symm
theorem finite_fiber_card_le_of_injOn {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [DecidableEq γ] (c : α → γ) (d : β → γ) (color : γ)
    (f : α → β) (B : Nat)
    (hbound : (Finset.univ.filter (fun b => d b = color)).card ≤ B)
    (hmap : ∀ a, c a = color → d (f a) = color)
    (hinj : Set.InjOn f {a | c a = color}) :
    (Finset.univ.filter (fun a => c a = color)).card ≤ B := by
  let A := Finset.univ.filter (fun a => c a = color)
  have hf : Set.InjOn f A := by
    intro a ha b hb he
    exact hinj (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 he
  have hsub : A.image f ⊆ Finset.univ.filter (fun b => d b = color) := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap a (Finset.mem_filter.mp ha).2⟩
  calc
    A.card = (A.image f).card := (Finset.card_image_of_injOn hf).symm
    _ ≤ (Finset.univ.filter (fun b => d b = color)).card := Finset.card_le_card hsub
    _ ≤ B := hbound
theorem interval_fiber_card_le_of_anchored {α : Type*} [DecidableEq α]
    (c : Nat → α) (L B : Nat)
    (hforward : ∀ a, a + L ≤ 3 * L →
      (Finset.univ.filter (fun j : Fin L => c (a + j.val) = c a)).card ≤ B)
    (hbackward : ∀ a, L ≤ a + 1 → a < 3 * L →
      (Finset.univ.filter (fun j : Fin L => c (a - j.val) = c a)).card ≤ B)
    {i : Nat} (hi : i + L ≤ 3 * L) (color : α) :
    (Finset.univ.filter (fun j : Fin L => c (i + j.val) = color)).card ≤ B := by
  let A := Finset.univ.filter (fun j : Fin L => c (i + j.val) = color)
  by_cases hA : A.Nonempty
  · let lo : Fin L := A.min' hA
    let up : Fin L := A.max' hA
    have hlocolor : c (i + lo.val) = color := (Finset.mem_filter.mp (A.min'_mem hA)).2
    have hupcolor : c (i + up.val) = color := (Finset.mem_filter.mp (A.max'_mem hA)).2
    have hlo : ∀ j : Fin L, c (i + j.val) = color → lo.val ≤ j.val := by
      intro j hj
      exact A.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    have hup : ∀ j : Fin L, c (i + j.val) = color → j.val ≤ up.val := by
      intro j hj
      exact A.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    by_cases hfit : i + lo.val + L ≤ 3 * L
    · let f : Fin L → Fin L := fun j => ⟨j.val - lo.val, by have := j.isLt; omega⟩
      apply finite_fiber_card_le_of_injOn (fun j : Fin L => c (i + j.val))
        (fun j : Fin L => c (i + lo.val + j.val)) color f B
      · simpa only [hlocolor] using hforward (i + lo.val) hfit
      · intro j hj
        have hle := hlo j hj
        have he : i + lo.val + (j.val - lo.val) = i + j.val := by omega
        change c (i + lo.val + (j.val - lo.val)) = color
        rw [he]
        exact hj
      · intro a ha b hb he
        have hla := hlo a ha
        have hlb := hlo b hb
        have hev : a.val - lo.val = b.val - lo.val := congrArg Fin.val he
        apply Fin.ext
        omega
    · have hupfit : i + up.val < 3 * L := by have := up.isLt; omega
      have hrev : L ≤ i + up.val + 1 := by
        have hle := hlo up hupcolor
        omega
      let f : Fin L → Fin L := fun j => ⟨up.val - j.val, by have := up.isLt; omega⟩
      apply finite_fiber_card_le_of_injOn (fun j : Fin L => c (i + j.val))
        (fun j : Fin L => c (i + up.val - j.val)) color f B
      · simpa only [hupcolor] using hbackward (i + up.val) hrev hupfit
      · intro j hj
        have hle := hup j hj
        have he : i + up.val - (up.val - j.val) = i + j.val := by omega
        change c (i + up.val - (up.val - j.val)) = color
        rw [he]
        exact hj
      · intro a ha b hb he
        have hua := hup a ha
        have hub := hup b hb
        have hev : up.val - a.val = up.val - b.val := congrArg Fin.val he
        apply Fin.ext
        omega
  · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    change A.card ≤ B
    rw [he, Finset.card_empty]
    exact Nat.zero_le _
theorem finite_fibers_eq_of_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (M : Nat) (hcard : Fintype.card α = Fintype.card β * M)
    (hupper : ∀ b, (Finset.univ.filter (fun a => f a = b)).card ≤ M) :
    ∀ b, (Finset.univ.filter (fun a => f a = b)).card = M := by
  have hsum : (∑ b : β, (Finset.univ.filter (fun a => f a = b)).card) = Fintype.card α := by
    calc
      _ = ∑ b : β, ∑ a : α, if f a = b then (1 : Nat) else 0 := by
        simp only [Finset.sum_boole, Nat.cast_id]
      _ = ∑ a : α, ∑ b : β, if f a = b then (1 : Nat) else 0 := Finset.sum_comm
      _ = Fintype.card α := by simp
  intro b
  by_contra hne
  have hlt : (Finset.univ.filter (fun a => f a = b)).card < M := lt_of_le_of_ne (hupper b) hne
  have hstrict := Finset.sum_lt_sum (fun b (_ : b ∈ (Finset.univ : Finset β)) => hupper b)
    ⟨b, Finset.mem_univ _, hlt⟩
  simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at hstrict
  omega
theorem higher_even_window_color_card_le {α : Type*} [DecidableEq α] {k m q : Nat}
    (hk : 5 ≤ k) (hm : 0 < m) (hq : 2 ≤ q) (heven : k % 2 ≠ 1)
    {c : Nat → α} (hc : HigherProperOn k m q c (3 * higherPeriod k m))
    {i : Nat} (hi : i + higherPeriod k m ≤ 3 * higherPeriod k m) (color : α) :
    (Finset.univ.filter (fun j : Fin (higherPeriod k m) => c (i + j.val) = color)).card ≤ 2 * m := by
  apply interval_fiber_card_le_of_anchored c (higherPeriod k m) (2 * m) ?_ ?_ hi color
  · intro a ha
    simpa only [Nat.add_zero] using
      higher_even_anchored_color_card_le hk hm hq heven (higherProperOn_shift hc ha)
  · intro a ha hb
    simpa only [Nat.sub_zero] using
      higher_even_anchored_color_card_le hk hm hq heven (higherProperOn_reverse hc hb ha)
theorem higher_even_window_color_card {k m q : Nat}
    (hk : 5 ≤ k) (hm : 0 < m) (hq : 2 ≤ q) (heven : k % 2 ≠ 1)
    {c : Nat → Fin (k - 1)} (hc : HigherProperOn k m q c (3 * higherPeriod k m))
    {i : Nat} (hi : i + higherPeriod k m ≤ 3 * higherPeriod k m) (color : Fin (k - 1)) :
    (Finset.univ.filter (fun j : Fin (higherPeriod k m) => c (i + j.val) = color)).card = 2 * m := by
  apply finite_fibers_eq_of_le (fun j : Fin (higherPeriod k m) => c (i + j.val)) (2 * m)
  · simp only [Fintype.card_fin, higherPeriod, heven, if_false]
    ring
  · exact fun a => higher_even_window_color_card_le hk hm hq heven hc hi a
theorem higher_even_window_color_count {k m q : Nat}
    (hk : 5 ≤ k) (hm : 0 < m) (hq : 2 ≤ q) (heven : k % 2 ≠ 1)
    {c : Nat → Fin (k - 1)} (hc : HigherProperOn k m q c (3 * higherPeriod k m))
    {i : Nat} (hi : i + higherPeriod k m ≤ 3 * higherPeriod k m) (color : Fin (k - 1)) :
    windowSum (fun j => if c j = color then (1 : Int) else 0) i (higherPeriod k m) = 2 * m := by
  unfold windowSum
  rw [partialSum_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.sum_boole]
  exact_mod_cast higher_even_window_color_card hk hm hq heven hc hi color
theorem higher_even_local_periodicity {k m q : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (heven : k % 2 ≠ 1) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) {i : Nat}
    (hi : i < 2 * higherPeriod k m) : c (i + higherPeriod k m) = c i := by
  have h₁ := higher_even_window_color_count hk hm hq heven hc (i := i) (by omega) (c i)
  have h₂ := higher_even_window_color_count hk hm hq heven hc (i := i + 1) (by omega) (c i)
  exact equal_window_color_counts_force_period c (h₁.trans h₂.symm)
theorem higher_local_periodicity {k m q : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) {i : Nat}
    (hi : i < 2 * higherPeriod k m) : c (i + higherPeriod k m) = c i := by
  by_cases hodd : k % 2 = 1
  · exact higher_odd_local_periodicity hk hm hq hodd hc hi
  · exact higher_even_local_periodicity hk hm hq hodd hc hi
theorem exists_unaffected_of_large_finset {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) {p r : Nat} (c : V → Fin p)
    (hbad : (badEdges G c).ncard ≤ r) (S : Finset V) (hS : 2 * r < S.card) :
    ∃ v ∈ S, v ∉ badVertices G c := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hb : (badVertices G c).toFinset.card ≤ 2 * r := by
    rw [← Set.ncard_eq_toFinset_card']
    exact (badVertices_ncard_le G c).trans (Nat.mul_le_mul_left 2 hbad)
  obtain ⟨v, hv, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (hb.trans_lt hS)
  exact ⟨v, hv, by simpa only [Set.mem_toFinset] using hnot⟩
theorem color_class_single_parity_of_many {V : Type*} [Finite V]
    (G : SimpleGraph V) {p r len : Nat} (c : V → Fin p)
    (f : Fin len → V) (hf : Function.Injective f)
    (hadj : ∀ a b : Fin len, a.val % 2 ≠ b.val % 2 → G.Adj (f a) (f b))
    (hbad : (badEdges G c).ncard ≤ r) (color : Fin p)
    (hcount : 2 * r < (Finset.univ.filter (fun j : Fin len => c (f j) = color)).card) :
    ∀ a b : Fin len, c (f a) = color → c (f b) = color → a.val % 2 = b.val % 2 := by
  classical
  let A := Finset.univ.filter (fun j : Fin len => c (f j) = color)
  have hA : 2 * r < (A.image f).card := by
    rw [Finset.card_image_of_injective A hf]
    exact hcount
  obtain ⟨v, hv, hclean⟩ := exists_unaffected_of_large_finset G c hbad (A.image f) hA
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
  have hcolor := (Finset.mem_filter.mp hj).2
  have hall : ∀ b : Fin len, c (f b) = color → j.val % 2 = b.val % 2 := by
    intro b hb
    by_contra he
    exact edge_proper_at_unaffected_vertex G c hclean (hadj j b he) (hcolor.trans hb.symm)
  intro a b ha hb
  exact (hall a ha).symm.trans (hall b hb)
theorem cyclic_interval_index_injective {n len : Nat} [NeZero n] (hfit : len ≤ n)
    (v : ZMod n) : Function.Injective (fun j : Fin len => v + (j.val : ZMod n)) := by
  intro a b he
  have hz : (a.val : ZMod n) = (b.val : ZMod n) := add_left_cancel he
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (a.isLt.trans_le hfit), Nat.mod_eq_of_lt (b.isLt.trans_le hfit)] at hv
  exact Fin.ext hv
theorem higher_short_opposite_parity_adj {k m q : Nat}
    (hfit : 2 * m ≤ q * higherPeriod k m + 1)
    (v : ZMod (q * higherPeriod k m + 1)) (a b : Fin (2 * m))
    (hpar : a.val % 2 ≠ b.val % 2) :
    (higherGraph k m q).Adj (v + (a.val : ZMod (q * higherPeriod k m + 1)))
      (v + (b.val : ZMod (q * higherPeriod k m + 1))) := by
  have ha := a.isLt
  have hb := b.isLt
  rcases lt_trichotomy a.val b.val with h | h | h
  · apply higher_adj_nat_indices h (hb.trans_le hfit)
    exact Or.inl ⟨by omega, by omega, by omega⟩
  · exact False.elim (hpar (congrArg (fun j : Nat => j % 2) h))
  · apply SimpleGraph.Adj.symm
    apply higher_adj_nat_indices h (ha.trans_le hfit)
    exact Or.inl ⟨by omega, by omega, by omega⟩
theorem higher_short_color_class_single_parity {k m q p r : Nat}
    (hfit : 2 * m ≤ q * higherPeriod k m + 1)
    (c : ZMod (q * higherPeriod k m + 1) → Fin p)
    (hbad : (badEdges (higherGraph k m q) c).ncard ≤ r)
    (v : ZMod (q * higherPeriod k m + 1)) (color : Fin p)
    (hcount : 2 * r < (Finset.univ.filter (fun j : Fin (2 * m) =>
      c (v + (j.val : ZMod (q * higherPeriod k m + 1))) = color)).card) :
    ∀ a b : Fin (2 * m),
      c (v + (a.val : ZMod (q * higherPeriod k m + 1))) = color →
      c (v + (b.val : ZMod (q * higherPeriod k m + 1))) = color → a.val % 2 = b.val % 2 := by
  apply color_class_single_parity_of_many (higherGraph k m q) c _
    (cyclic_interval_index_injective hfit v) ?_ hbad color hcount
  exact fun a b => higher_short_opposite_parity_adj hfit v a b
theorem local_period_eq_mod {α : Type*} {L len : Nat} (hL : 0 < L) (c : Nat → α)
    (hc : ∀ j, j + L < len → c (j + L) = c j) {i : Nat} (hi : i < len) :
    c i = c (i % L) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hsmall : i < L
    · rw [Nat.mod_eq_of_lt hsmall]
    · have hle : L ≤ i := by omega
      have hsub : i - L + L = i := by omega
      have hstep : c i = c (i - L) := by
        have hs := hc (i - L) (by omega)
        rwa [hsub] at hs
      rw [Nat.mod_eq_sub_mod hle]
      exact hstep.trans (ih (i - L) (by omega) (by omega))
def higherExpectedColor {α : Type*} (k m : Nat) (c : Nat → α) (i : Int) : α :=
  c ((i % (higherPeriod k m : Int)).toNat)

theorem higherExpectedColor_periodic {α : Type*} (k m : Nat) (c : Nat → α) (i : Int) :
    higherExpectedColor k m c (i + higherPeriod k m) = higherExpectedColor k m c i := by
  simp only [higherExpectedColor, Int.add_emod_right]
theorem higherExpectedColor_of_nat {α : Type*} (k m : Nat) (c : Nat → α) (i : Nat) :
    higherExpectedColor k m c i = c (i % higherPeriod k m) := by
  simp only [higherExpectedColor, ← Int.natCast_emod, Int.toNat_natCast]

theorem higherExpectedColor_eq_of_mod_eq {α : Type*} (k m : Nat) (c : Nat → α)
    {i j : Int} (hij : i % (higherPeriod k m : Int) = j % (higherPeriod k m : Int)) :
    higherExpectedColor k m c i = higherExpectedColor k m c j := by
  simp only [higherExpectedColor, hij]
theorem higherExpectedColor_agrees {k m q : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) {i : Nat}
    (hi : i < 3 * higherPeriod k m) : higherExpectedColor k m c i = c i := by
  rw [higherExpectedColor_of_nat]
  apply (local_period_eq_mod (higherPeriod_pos hk hm) c ?_ hi).symm
  intro j hj
  exact higher_local_periodicity hk hm hq hc (by omega)
theorem higherExpectedColor_nat_distance {k m q d : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m))
    (hdpos : 0 < d) (hdle : d ≤ 2 * higherPeriod k m) (hd : HigherDistance k m q d) (i : Nat) :
    higherExpectedColor k m c i ≠ higherExpectedColor k m c (i + d : Nat) := by
  let a := i % higherPeriod k m
  have ha : a < higherPeriod k m := Nat.mod_lt _ (higherPeriod_pos hk hm)
  have he : higherExpectedColor k m c i = higherExpectedColor k m c a := by
    simp only [higherExpectedColor_of_nat, a, Nat.mod_mod]
  have he' : higherExpectedColor k m c (i + d : Nat) = higherExpectedColor k m c (a + d : Nat) := by
    simp only [higherExpectedColor_of_nat, a, Nat.add_mod, Nat.mod_mod]
  rw [he, he', higherExpectedColor_agrees hk hm hq hc (by omega : a < 3 * higherPeriod k m),
    higherExpectedColor_agrees hk hm hq hc (by omega : a + d < 3 * higherPeriod k m)]
  exact hc a (a + d) (by omega) (by omega) (by simpa only [Nat.add_sub_cancel_left] using hd)
theorem higherExpectedColor_int_distance {k m q d : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m))
    (hdpos : 0 < d) (hdle : d ≤ 2 * higherPeriod k m) (hd : HigherDistance k m q d) (i : Int) :
    higherExpectedColor k m c i ≠ higherExpectedColor k m c (i + d) := by
  let a := (i % (higherPeriod k m : Int)).toNat
  have hL : (0 : Int) < higherPeriod k m := by exact_mod_cast higherPeriod_pos hk hm
  have ha : (a : Int) = i % (higherPeriod k m : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg i (ne_of_gt hL))
  have he : higherExpectedColor k m c i = higherExpectedColor k m c a := by
    apply higherExpectedColor_eq_of_mod_eq
    rw [ha, Int.emod_emod]
  have he' : higherExpectedColor k m c (i + d) = higherExpectedColor k m c (a + d : Nat) := by
    apply higherExpectedColor_eq_of_mod_eq
    simp only [Nat.cast_add, ha, Int.add_emod, Int.emod_emod]
  rw [he, he']
  exact higherExpectedColor_nat_distance hk hm hq hc hdpos hdle hd a
theorem higher_window_color_count {k m q : Nat} (hk : 5 ≤ k) (hm : 0 < m) (hq : 2 ≤ q)
    {c : Nat → Fin (k - 1)} (hc : HigherProperOn k m q c (3 * higherPeriod k m))
    {i : Nat} (hi : i + higherPeriod k m ≤ 3 * higherPeriod k m) (color : Fin (k - 1)) :
    windowSum (fun j => if c j = color then (1 : Int) else 0) i (higherPeriod k m) =
      (if k % 2 = 1 then (m : Int) else 2 * m) := by
  by_cases hodd : k % 2 = 1
  · simpa only [hodd, if_true] using higher_odd_window_color_count hk hm hq hodd hc hi color
  · simpa only [hodd, if_false] using higher_even_window_color_count hk hm hq hodd hc hi color
theorem higherExpectedColor_window_count {k m q : Nat} (hk : 5 ≤ k) (hm : 0 < m) (hq : 2 ≤ q)
    {c : Nat → Fin (k - 1)} (hc : HigherProperOn k m q c (3 * higherPeriod k m))
    (i : Nat) (color : Fin (k - 1)) :
    windowSum (fun j => if higherExpectedColor k m c j = color then (1 : Int) else 0)
      i (higherPeriod k m) = (if k % 2 = 1 then (m : Int) else 2 * m) := by
  have hp : ∀ j : Nat, higherExpectedColor k m c (j + higherPeriod k m : Nat) =
      higherExpectedColor k m c j := by
    intro j
    simpa only [Nat.cast_add] using higherExpectedColor_periodic k m c j
  have hw := windowSum_period (fun j => if higherExpectedColor k m c j = color then (1 : Int) else 0)
    (fun j => by rw [hp j]) i
  have hbase : partialSum (fun j => if higherExpectedColor k m c j = color then (1 : Int) else 0)
      (higherPeriod k m) = windowSum (fun j => if c j = color then (1 : Int) else 0) 0
        (higherPeriod k m) := by
    unfold windowSum
    apply partialSum_congr
    intro j hj
    rw [Nat.zero_add, higherExpectedColor_agrees hk hm hq hc (by omega)]
  exact hw.trans (hbase.trans (higher_window_color_count hk hm hq hc (i := 0) (by omega) color))
theorem higherPairedIndex_middle_band {k m a : Nat} (hk : 5 ≤ k) (hodd : k % 2 = 1)
    (ha : 2 ≤ a) (hak : a < k - 1) :
    2 * m ≤ higherPairedIndex m 0 a ∧ higherPairedIndex m 0 a ≤ (k - 3) * m + 1 := by
  have hrowlo : 1 ≤ a / 2 := by omega
  have hrowhi : 2 * (a / 2) ≤ k - 3 := by omega
  have hb : a % 2 < 2 := Nat.mod_lt _ (by omega)
  have hlo := Nat.mul_le_mul_left (2 * m) hrowlo
  have hhi := Nat.mul_le_mul_right m hrowhi
  simp only [higherPairedIndex, mul_zero, add_zero]
  constructor
  · nlinarith only [hlo, Nat.zero_le (a % 2)]
  · nlinarith only [hhi, hb]
theorem higher_odd_two_options_sequence {k m q : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (hodd : k % 2 = 1) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m))
    (hcross : ∀ j i : Nat, j < 3 * higherPeriod k m → i < (q / 2) * higherPeriod k m →
      j < i → HigherDistance k m q (i - j) → c j ≠ c i)
    {i : Nat} (hi : i < (q / 2) * higherPeriod k m) :
    c i = higherExpectedColor k m c i ∨ c i = higherExpectedColor k m c (i - 1 : Nat) := by
  let L := higherPeriod k m
  have hL : 0 < L := higherPeriod_pos hk hm
  by_cases hclean : i < 3 * L
  · exact Or.inl (higherExpectedColor_agrees hk hm hq hc hclean).symm
  let i₀ := L + i % L
  let b := i / L - 1
  have hmod : i % L < L := Nat.mod_lt _ hL
  have hi₀lo : L ≤ i₀ := by omega
  have hi₀hi : i₀ < 2 * L := by omega
  have hdiv : 1 ≤ i / L := (Nat.le_div_iff_mul_le hL).mpr (by omega)
  have hsum : b * L + i₀ = i := by
    have hd := Nat.mod_add_div i L
    have hb : b + 1 = i / L := by omega
    dsimp only [i₀]
    nlinarith only [hd, hb]
  have hbq : b < q / 2 := by
    have hd : i / L < q / 2 := (Nat.div_lt_iff_lt_mul hL).mpr hi
    omega
  have hr : HigherProperOn k m q (fun j => c (i₀ - j)) L :=
    higherProperOn_reverse hc (by omega) (by omega)
  have hinj := higher_odd_clique_coloring_injective hk hm hq hodd hr (⟨0, hm⟩ : Fin m)
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hinj (c i)
  change c (i₀ - higherPairedIndex m 0 a.val) = c i at ha
  have he₀ : higherExpectedColor k m c i = higherExpectedColor k m c i₀ := by
    simp only [higherExpectedColor_of_nat]
    change c (i % L) = c (i₀ % L)
    rw [← hsum]
    rw [Nat.mul_add_mod_self_right]
  have he₁ : higherExpectedColor k m c (i - 1 : Nat) =
      higherExpectedColor k m c (i₀ - 1 : Nat) := by
    simp only [higherExpectedColor_of_nat]
    change c ((i - 1) % L) = c ((i₀ - 1) % L)
    rw [← hsum, Nat.add_sub_assoc (by omega : 1 ≤ i₀)]
    rw [Nat.mul_add_mod_self_right]
  by_cases ha₀ : a.val = 0
  · left
    rw [ha₀] at ha
    simp only [higherPairedIndex, Nat.zero_div, Nat.zero_mod, mul_zero, add_zero, Nat.sub_zero] at ha
    rw [he₀, higherExpectedColor_agrees hk hm hq hc (by omega)]
    exact ha.symm
  · by_cases ha₁ : a.val = 1
    · right
      rw [ha₁] at ha
      norm_num [higherPairedIndex] at ha
      rw [he₁, higherExpectedColor_agrees hk hm hq hc (by omega)]
      exact ha.symm
    · have hadim : 2 ≤ a.val := by omega
      have haband := higherPairedIndex_middle_band (m := m) hk hodd hadim a.isLt
      have halt : higherPairedIndex m 0 a.val < L :=
        higherPairedIndex_lt_period hk hm hodd hm a.isLt
      let j := i₀ - higherPairedIndex m 0 a.val
      have hdiff : i - j = b * L + higherPairedIndex m 0 a.val := by omega
      have hd : HigherDistance k m q (i - j) := by
        rw [hdiff]
        refine Or.inr (Or.inl ⟨b, hbq, ?_, ?_⟩)
        · exact Nat.add_le_add_left haband.1 _
        · simpa only [hodd, if_true, Nat.add_assoc] using Nat.add_le_add_left haband.2 (b * L)
      exact False.elim (hcross j i (by omega) hi (by omega) hd ha)
theorem higher_odd_clean_prefix_two_options {k m q : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hq : 3 ≤ q) (hodd : k % 2 = 1)
    (c : ZMod (q * higherPeriod k m + 1) → Fin (k - 1))
    (v : ZMod (q * higherPeriod k m + 1))
    (hclean : ∀ j : Nat, j < 3 * higherPeriod k m →
      v + (j : ZMod (q * higherPeriod k m + 1)) ∉ badVertices (higherGraph k m q) c)
    {i : Nat} (hi : i < (q / 2) * higherPeriod k m) :
    c (v + (i : ZMod (q * higherPeriod k m + 1))) =
      higherExpectedColor k m (fun j => c (v + (j : ZMod (q * higherPeriod k m + 1)))) i ∨
    c (v + (i : ZMod (q * higherPeriod k m + 1))) =
      higherExpectedColor k m (fun j => c (v + (j : ZMod (q * higherPeriod k m + 1)))) (i - 1 : Nat) := by
  have hlen : 3 * higherPeriod k m ≤ q * higherPeriod k m + 1 :=
    (Nat.mul_le_mul_right (higherPeriod k m) hq).trans (Nat.le_succ _)
  apply higher_odd_two_options_sequence hk hm (by omega) hodd
    (higherProperOn_of_clean c v hlen hclean) ?_ hi
  intro j i hj hi hji hd
  have hhalf : (q / 2) * higherPeriod k m ≤ q * higherPeriod k m :=
    Nat.mul_le_mul_right (higherPeriod k m) (Nat.div_le_self q 2)
  exact edge_proper_at_unaffected_vertex (higherGraph k m q) c (hclean j hj)
    (higher_adj_nat_indices hji (by omega) hd v)
/-
## Local color structure, including the exceptional cases

The following development formalizes Claims 4.6 and 4.7 and Appendix B
of Skottova and Steiner, arXiv:2508.08703v1. For k=6 and k=8, finite ring
certificates give the two local color options. Ringwise periodicity of
changes and injectivity of the ring coloring then reduce the argument to
an exact count of changes along one parity. This completes local color
structure for every k >= 6. Robust propagation is proved in the final sections.
-/
def evenProgression (t m : Nat) : Finset Nat :=
  (Finset.range m).image (fun s => t + 2 * s)

theorem evenProgression_card (t m : Nat) : (evenProgression t m).card = m := by
  unfold evenProgression
  have hinj : Function.Injective (fun s : Nat => t + 2 * s) := by
    intro a b h
    dsimp only at h
    omega
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
theorem mem_evenProgression {t m x : Nat} :
    x ∈ evenProgression t m ↔ ∃ s < m, t + 2 * s = x := by
  simp only [evenProgression, Finset.mem_image, Finset.mem_range]

theorem finset_subset_evenProgression {S : Finset Nat} {t m : Nat}
    (hlo : ∀ x ∈ S, t ≤ x)
    (hgap : ∀ x ∈ S, x - t < 2 * m ∧ (x - t) % 2 = 0) :
    S ⊆ evenProgression t m := by
  intro x hx
  have h₁ := hlo x hx
  have h₂ := hgap x hx
  apply mem_evenProgression.mpr
  refine ⟨(x - t) / 2, by omega, by omega⟩
theorem finset_eq_evenProgression_of_card {S : Finset Nat} {t m : Nat}
    (hcard : S.card = m) (hlo : ∀ x ∈ S, t ≤ x)
    (hgap : ∀ x ∈ S, x - t < 2 * m ∧ (x - t) % 2 = 0) :
    S = evenProgression t m := by
  apply Finset.eq_of_subset_of_card_le (finset_subset_evenProgression hlo hgap)
  rw [evenProgression_card, hcard]
theorem finset_evenProgression_of_differences {S : Finset Nat} {m : Nat} (hm : 0 < m)
    (hcard : S.card = m)
    (hdiff : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → y - x < 2 * m ∧ (y - x) % 2 = 0) :
    ∃ t ∈ S, S = evenProgression t m := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨S.min' hS, S.min'_mem hS, ?_⟩
  apply finset_eq_evenProgression_of_card hcard
  · exact fun x hx => S.min'_le x hx
  · exact fun x hx => hdiff _ (S.min'_mem hS) x hx (S.min'_le x hx)
def higherFirstBandUpper (k m : Nat) : Nat :=
  if k % 2 = 1 then (k - 3) * m + 1 else (k - 4) * m + 2

theorem higher_first_band_distance {k m q d : Nat} (hq : 2 ≤ q)
    (hlo : 2 * m ≤ d) (hhi : d ≤ higherFirstBandUpper k m) : HigherDistance k m q d := by
  refine Or.inr (Or.inl ⟨0, by omega, ?_, ?_⟩)
  · simpa only [zero_mul, zero_add] using hlo
  · simpa only [zero_mul, zero_add, higherFirstBandUpper] using hhi
theorem higherExpectedColor_gap_constraints {k m q d : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m))
    (hdle : d ≤ 2 * higherPeriod k m) (hband : d ≤ higherFirstBandUpper k m) (i : Int)
    (he : higherExpectedColor k m c i = higherExpectedColor k m c (i + d)) :
    d < 2 * m ∧ d % 2 = 0 := by
  have hshort : d < 2 * m := by
    by_contra hnot
    have hlo : 2 * m ≤ d := by omega
    exact higherExpectedColor_int_distance hk hm hq hc (by omega) hdle
      (higher_first_band_distance hq hlo hband) i he
  refine ⟨hshort, ?_⟩
  by_contra hnot
  have hodd : d % 2 = 1 := by omega
  exact higherExpectedColor_int_distance hk hm hq hc (by omega) hdle
    (Or.inl ⟨by omega, hshort, hodd⟩) i he
theorem higherExpectedColor_odd_small_gap {k m q d : Nat} (hk : 7 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (hodd : k % 2 = 1) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) (hd : d < 4 * m) (i : Int)
    (he : higherExpectedColor k m c i = higherExpectedColor k m c (i + d)) :
    d < 2 * m ∧ d % 2 = 0 := by
  have hL := higherPeriod_lower (m := m) (by omega : 5 ≤ k)
  apply higherExpectedColor_gap_constraints (by omega) hm hq hc (by omega) ?_ i he
  have hbase := Nat.mul_le_mul_right m (by omega : 4 ≤ k - 3)
  simp only [higherFirstBandUpper, hodd, if_true]
  omega
theorem higherExpectedColor_even_small_gap {k m q d : Nat} (hk : 10 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (heven : k % 2 ≠ 1) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) (hd : d < 6 * m) (i : Int)
    (he : higherExpectedColor k m c i = higherExpectedColor k m c (i + d)) :
    d < 2 * m ∧ d % 2 = 0 := by
  have hL := higherPeriod_lower (m := m) (by omega : 5 ≤ k)
  apply higherExpectedColor_gap_constraints (by omega) hm hq hc (by omega) ?_ i he
  have hbase := Nat.mul_le_mul_right m (by omega : 6 ≤ k - 4)
  simp only [higherFirstBandUpper, heven, if_false]
  omega
def expectedColorOffsets (k m : Nat) (c : Nat → Fin (k - 1)) (start : Nat)
    (color : Fin (k - 1)) : Finset Nat :=
  (Finset.range (higherPeriod k m)).filter
    (fun j => higherExpectedColor k m c (start + j : Nat) = color)

def expectedColorWindow (k m : Nat) (c : Nat → Fin (k - 1)) (start : Nat)
    (color : Fin (k - 1)) : Finset Nat :=
  (expectedColorOffsets k m c start color).image (fun j => start + j)
theorem mem_expectedColorOffsets {k m start j : Nat} {c : Nat → Fin (k - 1)}
    {color : Fin (k - 1)} : j ∈ expectedColorOffsets k m c start color ↔
    j < higherPeriod k m ∧ higherExpectedColor k m c (start + j : Nat) = color := by
  simp only [expectedColorOffsets, Finset.mem_filter, Finset.mem_range]
theorem mem_expectedColorWindow {k m start x : Nat} {c : Nat → Fin (k - 1)}
    {color : Fin (k - 1)} : x ∈ expectedColorWindow k m c start color ↔
    start ≤ x ∧ x < start + higherPeriod k m ∧ higherExpectedColor k m c x = color := by
  constructor
  · intro hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hj, he⟩ := mem_expectedColorOffsets.mp hj
    exact ⟨by omega, by omega, he⟩
  · rintro ⟨hlo, hhi, he⟩
    have hx : start + (x - start) = x := by omega
    refine Finset.mem_image.mpr ⟨x - start, ?_, hx⟩
    apply mem_expectedColorOffsets.mpr
    refine ⟨by omega, ?_⟩
    rwa [hx]
theorem expectedColorWindow_card {k m q : Nat} (hk : 5 ≤ k) (hm : 0 < m) (hq : 2 ≤ q)
    {c : Nat → Fin (k - 1)} (hc : HigherProperOn k m q c (3 * higherPeriod k m))
    (start : Nat) (color : Fin (k - 1)) :
    (expectedColorWindow k m c start color).card = (if k % 2 = 1 then m else 2 * m) := by
  unfold expectedColorWindow
  have hinj : Function.Injective (fun j : Nat => start + j) := by
    intro a b h
    dsimp only at h
    omega
  rw [Finset.card_image_of_injective _ hinj]
  have hw := higherExpectedColor_window_count hk hm hq hc start color
  unfold windowSum at hw
  rw [partialSum_eq_sum_range, Finset.sum_boole] at hw
  unfold expectedColorOffsets
  by_cases hodd : k % 2 = 1
  · simp only [hodd, if_true] at hw ⊢
    exact_mod_cast hw
  · simp only [hodd, if_false] at hw ⊢
    exact_mod_cast hw
theorem expectedColorWindow_nonempty {k m q : Nat} (hk : 5 ≤ k) (hm : 0 < m) (hq : 2 ≤ q)
    {c : Nat → Fin (k - 1)} (hc : HigherProperOn k m q c (3 * higherPeriod k m))
    (start : Nat) (color : Fin (k - 1)) : (expectedColorWindow k m c start color).Nonempty := by
  apply Finset.card_pos.mp
  rw [expectedColorWindow_card hk hm hq hc]
  split <;> omega
theorem higherExpectedColor_exists_nat {k m q : Nat} (hk : 5 ≤ k) (hm : 0 < m) (hq : 2 ≤ q)
    {c : Nat → Fin (k - 1)} (hc : HigherProperOn k m q c (3 * higherPeriod k m))
    (color : Fin (k - 1)) :
    ∃ j < higherPeriod k m, higherExpectedColor k m c j = color := by
  obtain ⟨j, hj⟩ := expectedColorWindow_nonempty hk hm hq hc 0 color
  have hj' := mem_expectedColorWindow.mp hj
  exact ⟨j, by simpa only [Nat.zero_add] using hj'.2.1, hj'.2.2⟩
theorem int_residue_in_nat_window (L start : Nat) (hL : 0 < L) (i : Int) :
    ∃ x : Nat, start ≤ x ∧ x < start + L ∧ (x : Int) % L = i % L := by
  let a := ((i - start) % (L : Int)).toNat
  have hL' : (0 : Int) < L := by exact_mod_cast hL
  have hnonneg := Int.emod_nonneg (i - start) (ne_of_gt hL')
  have hlt := Int.emod_lt_of_pos (i - start) hL'
  have ha : (a : Int) = (i - start) % (L : Int) := Int.toNat_of_nonneg hnonneg
  have hal : a < L := by omega
  refine ⟨start + a, by omega, by omega, ?_⟩
  rw [Nat.cast_add, ha]
  calc
    ((start : Int) + (i - start) % L) % L = ((start : Int) + (i - start)) % L := by
      simp only [Int.add_emod, Int.emod_emod]
    _ = i % L := by congr 1; omega
theorem expectedColorWindow_full_class {k m : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (c : Nat → Fin (k - 1)) (start : Nat) (color : Fin (k - 1)) (i : Int) :
    higherExpectedColor k m c i = color ↔
      ∃ x ∈ expectedColorWindow k m c start color,
        i % (higherPeriod k m : Int) = (x : Int) % (higherPeriod k m : Int) := by
  constructor
  · intro he
    obtain ⟨x, hxlo, hxhi, hxmod⟩ := int_residue_in_nat_window (higherPeriod k m) start
      (higherPeriod_pos hk hm) i
    refine ⟨x, mem_expectedColorWindow.mpr ⟨hxlo, hxhi, ?_⟩, hxmod.symm⟩
    exact (higherExpectedColor_eq_of_mod_eq k m c hxmod).trans he
  · rintro ⟨x, hx, hxmod⟩
    exact (higherExpectedColor_eq_of_mod_eq k m c hxmod).trans (mem_expectedColorWindow.mp hx).2.2
theorem higher_odd_anchor_window_lower {k m q j x : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (hodd : k % 2 = 1) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m))
    (hlo : j + 2 * m ≤ x) (hhi : x < j + 2 * m + higherPeriod k m)
    (he : higherExpectedColor k m c x = higherExpectedColor k m c j) :
    j + (k - 3) * m + 2 ≤ x := by
  have hL := higherPeriod_lower (m := m) hk
  have hx : j + (x - j) = x := by omega
  by_contra hnot
  have hd : HigherDistance k m q (x - j) := by
    apply higher_first_band_distance hq (by omega)
    simp only [higherFirstBandUpper, hodd, if_true]
    omega
  have hne := higherExpectedColor_nat_distance hk hm hq hc (by omega : 0 < x - j)
    (by omega : x - j ≤ 2 * higherPeriod k m) hd j
  rw [hx] at hne
  exact hne he.symm
theorem higher_odd_window_evenProgression {k m q j : Nat} (hk : 7 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (hodd : k % 2 = 1) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) (color : Fin (k - 1))
    (hj : higherExpectedColor k m c j = color) :
    ∃ t ∈ expectedColorWindow k m c (j + 2 * m) color,
      expectedColorWindow k m c (j + 2 * m) color = evenProgression t m := by
  have hk5 : 5 ≤ k := by omega
  have hcard : (expectedColorWindow k m c (j + 2 * m) color).card = m := by
    simpa only [hodd, if_true] using expectedColorWindow_card hk5 hm hq hc (j + 2 * m) color
  apply finset_evenProgression_of_differences hm hcard
  intro x hx y hy hxy
  have hx' := mem_expectedColorWindow.mp hx
  have hy' := mem_expectedColorWindow.mp hy
  have hxlo := higher_odd_anchor_window_lower hk5 hm hq hodd hc hx'.1 hx'.2.1
    (hx'.2.2.trans hj.symm)
  have hL : higherPeriod k m = (k - 3) * m + 2 * m := by
    simp only [higherPeriod, hodd, if_true]
    have hK : k - 1 = (k - 3) + 2 := by omega
    rw [hK, Nat.add_mul]
  have hsmall : y - x < 4 * m := by omega
  have heq : (x : Int) + (y - x : Nat) = y := by omega
  apply higherExpectedColor_odd_small_gap hk hm hq hodd hc hsmall x
  rw [heq]
  exact hx'.2.2.trans hy'.2.2.symm
theorem higher_odd_expected_color_class {k m q : Nat} (hk : 7 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (hodd : k % 2 = 1) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) (color : Fin (k - 1)) :
    ∃ t : Nat, ∀ i : Int, higherExpectedColor k m c i = color ↔
      ∃ s < m, i % (higherPeriod k m : Int) = ((t + 2 * s : Nat) : Int) % (higherPeriod k m : Int) := by
  obtain ⟨j, _, hj⟩ := higherExpectedColor_exists_nat (by omega : 5 ≤ k) hm hq hc color
  obtain ⟨t, _, ht⟩ := higher_odd_window_evenProgression hk hm hq hodd hc color hj
  refine ⟨t, ?_⟩
  intro i
  rw [expectedColorWindow_full_class (by omega : 5 ≤ k) hm c (j + 2 * m) color i, ht]
  constructor
  · rintro ⟨x, hx, hmod⟩
    obtain ⟨s, hs, hxs⟩ := mem_evenProgression.mp hx
    exact ⟨s, hs, by rwa [hxs]⟩
  · rintro ⟨s, hs, hmod⟩
    exact ⟨t + 2 * s, mem_evenProgression.mpr ⟨s, hs, rfl⟩, hmod⟩
theorem finset_card_le_of_even_differences {S : Finset Nat} {m : Nat}
    (hdiff : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → y - x < 2 * m ∧ (y - x) % 2 = 0) :
    S.card ≤ m := by
  by_cases hS : S.Nonempty
  · have hsub : S ⊆ evenProgression (S.min' hS) m :=
      finset_subset_evenProgression (fun x hx => S.min'_le x hx)
        (fun x hx => hdiff _ (S.min'_mem hS) x hx (S.min'_le x hx))
    have hcard := Finset.card_le_card hsub
    rwa [evenProgression_card] at hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _
theorem finset_two_evenProgressions {S : Finset Nat} {m : Nat} (hm : 0 < m)
    (hcard : S.card = 2 * m) (P : Nat → Prop) [DecidablePred P]
    (hleft : ∀ x ∈ S, ∀ y ∈ S, P x → P y → x ≤ y →
      y - x < 2 * m ∧ (y - x) % 2 = 0)
    (hright : ∀ x ∈ S, ∀ y ∈ S, ¬ P x → ¬ P y → x ≤ y →
      y - x < 2 * m ∧ (y - x) % 2 = 0) :
    ∃ t t' : Nat, t ≠ t' ∧ S = evenProgression t m ∪ evenProgression t' m := by
  let A := S.filter P
  let B := S.filter (fun x => ¬ P x)
  have hA : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → y - x < 2 * m ∧ (y - x) % 2 = 0 := by
    intro x hx y hy hxy
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    exact hleft x hx'.1 y hy'.1 hx'.2 hy'.2 hxy
  have hB : ∀ x ∈ B, ∀ y ∈ B, x ≤ y → y - x < 2 * m ∧ (y - x) % 2 = 0 := by
    intro x hx y hy hxy
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    exact hright x hx'.1 y hy'.1 hx'.2 hy'.2 hxy
  have hAle := finset_card_le_of_even_differences hA
  have hBle := finset_card_le_of_even_differences hB
  have hsum : A.card + B.card = S.card := Finset.card_filter_add_card_filter_not (s := S) P
  obtain ⟨t, ht, heA⟩ := finset_evenProgression_of_differences hm (by omega : A.card = m) hA
  obtain ⟨t', ht', heB⟩ := finset_evenProgression_of_differences hm (by omega : B.card = m) hB
  refine ⟨t, t', ?_, ?_⟩
  · intro he
    have hp : P t := (Finset.mem_filter.mp ht).2
    have hnp : ¬ P t' := (Finset.mem_filter.mp ht').2
    exact hnp (he ▸ hp)
  · have hcover : A ∪ B = S := by
      ext x
      simp only [Finset.mem_union, A, B, Finset.mem_filter]
      tauto
    rw [heA, heB] at hcover
    exact hcover.symm
theorem higher_even_anchor_window_bands {k m q j x : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (heven : k % 2 ≠ 1) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m))
    (hlo : j + 2 * m ≤ x) (hhi : x < j + 2 * m + higherPeriod k m)
    (he : higherExpectedColor k m c x = higherExpectedColor k m c j) :
    (j + (k - 4) * m + 3 ≤ x ∧ x + 1 < j + (k + 2) * m) ∨
    (j + (2 * k - 4) * m + 2 ≤ x ∧ x < j + 2 * k * m) := by
  have hL := higherPeriod_lower (m := m) hk
  have hx : j + (x - j) = x := by omega
  have hnot : ¬ HigherDistance k m q (x - j) := by
    intro hd
    have hne := higherExpectedColor_nat_distance hk hm hq hc (by omega : 0 < x - j)
      (by omega : x - j ≤ 2 * higherPeriod k m) hd j
    rw [hx] at hne
    exact hne he.symm
  have hlow : j + (k - 4) * m + 3 ≤ x := by
    by_contra hbad
    apply hnot
    apply higher_first_band_distance hq (by omega)
    simp only [higherFirstBandUpper, heven, if_false]
    omega
  by_cases hfirst : x + 1 < j + (k + 2) * m
  · exact Or.inl ⟨hlow, hfirst⟩
  · right
    constructor
    · by_contra hbad
      apply hnot
      refine Or.inr (Or.inr ⟨heven, 0, by omega, ?_, ?_⟩)
      · simp only [zero_mul, zero_add]
        omega
      · simp only [zero_mul, zero_add]
        omega
    · have hLen : 2 * m + higherPeriod k m = 2 * k * m := by
        simp only [higherPeriod, heven, if_false]
        have hK : 2 * (k - 1) + 2 = 2 * k := by omega
        nlinarith only [hK]
      omega
theorem higher_even_window_two_evenProgressions {k m q j : Nat} (hk : 10 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (heven : k % 2 ≠ 1) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) (color : Fin (k - 1))
    (hj : higherExpectedColor k m c j = color) :
    ∃ t t' : Nat, t ≠ t' ∧ expectedColorWindow k m c (j + 2 * m) color =
      evenProgression t m ∪ evenProgression t' m := by
  have hk5 : 5 ≤ k := by omega
  have hcard : (expectedColorWindow k m c (j + 2 * m) color).card = 2 * m := by
    simpa only [heven, if_false] using expectedColorWindow_card hk5 hm hq hc (j + 2 * m) color
  have hbands (x : Nat) (hx : x ∈ expectedColorWindow k m c (j + 2 * m) color) :=
    higher_even_anchor_window_bands hk5 hm hq heven hc (mem_expectedColorWindow.mp hx).1
      (mem_expectedColorWindow.mp hx).2.1 ((mem_expectedColorWindow.mp hx).2.2.trans hj.symm)
  have hmid : (k + 2) * m ≤ (2 * k - 4) * m :=
    Nat.mul_le_mul_right m (by omega)
  have hfirstLen : (k + 2) * m = (k - 4) * m + 6 * m := by
    have hK : k + 2 = (k - 4) + 6 := by omega
    rw [hK, Nat.add_mul]
  have hlastLen : 2 * k * m = (2 * k - 4) * m + 4 * m := by
    have hK : 2 * k = (2 * k - 4) + 4 := by omega
    calc
      2 * k * m = ((2 * k - 4) + 4) * m := congrArg (fun a : Nat => a * m) hK
      _ = (2 * k - 4) * m + 4 * m := by ring
  apply finset_two_evenProgressions hm hcard (fun x => x < j + (k + 2) * m)
  · intro x hx y hy hxp hyp hxy
    have hbx := hbands x hx
    have hby := hbands y hy
    have hxlo : j + (k - 4) * m + 3 ≤ x := by rcases hbx with h | h <;> omega
    have hyhi : y + 1 < j + (k + 2) * m := by rcases hby with h | h <;> omega
    have hsmall : y - x < 6 * m := by omega
    have heq : (x : Int) + (y - x : Nat) = y := by omega
    apply higherExpectedColor_even_small_gap hk hm hq heven hc hsmall x
    rw [heq]
    exact (mem_expectedColorWindow.mp hx).2.2.trans (mem_expectedColorWindow.mp hy).2.2.symm
  · intro x hx y hy hxp hyp hxy
    have hbx := hbands x hx
    have hby := hbands y hy
    have hxlo : j + (2 * k - 4) * m + 2 ≤ x := by rcases hbx with h | h <;> omega
    have hyhi : y < j + 2 * k * m := by rcases hby with h | h <;> omega
    have hsmall : y - x < 6 * m := by omega
    have heq : (x : Int) + (y - x : Nat) = y := by omega
    apply higherExpectedColor_even_small_gap hk hm hq heven hc hsmall x
    rw [heq]
    exact (mem_expectedColorWindow.mp hx).2.2.trans (mem_expectedColorWindow.mp hy).2.2.symm
theorem higher_even_expected_color_class {k m q : Nat} (hk : 10 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (heven : k % 2 ≠ 1) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) (color : Fin (k - 1)) :
    ∃ t t' : Nat, t ≠ t' ∧ ∀ i : Int, higherExpectedColor k m c i = color ↔
      (∃ s < m, i % (higherPeriod k m : Int) = ((t + 2 * s : Nat) : Int) % (higherPeriod k m : Int)) ∨
      (∃ s < m, i % (higherPeriod k m : Int) = ((t' + 2 * s : Nat) : Int) % (higherPeriod k m : Int)) := by
  obtain ⟨j, _, hj⟩ := higherExpectedColor_exists_nat (by omega : 5 ≤ k) hm hq hc color
  obtain ⟨t, t', hne, ht⟩ := higher_even_window_two_evenProgressions hk hm hq heven hc color hj
  refine ⟨t, t', hne, ?_⟩
  intro i
  rw [expectedColorWindow_full_class (by omega : 5 ≤ k) hm c (j + 2 * m) color i, ht]
  constructor
  · rintro ⟨x, hx, hmod⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨s, hs, hxs⟩ := mem_evenProgression.mp hx
      exact Or.inl ⟨s, hs, by rwa [hxs]⟩
    · obtain ⟨s, hs, hxs⟩ := mem_evenProgression.mp hx
      exact Or.inr ⟨s, hs, by rwa [hxs]⟩
  · rintro (⟨s, hs, hmod⟩ | ⟨s, hs, hmod⟩)
    · exact ⟨t + 2 * s, Finset.mem_union.mpr (Or.inl (mem_evenProgression.mpr ⟨s, hs, rfl⟩)), hmod⟩
    · exact ⟨t' + 2 * s, Finset.mem_union.mpr (Or.inr (mem_evenProgression.mpr ⟨s, hs, rfl⟩)), hmod⟩
abbrev ColorChange {α : Type*} (f : Int → α) (i : Int) : Prop := f i ≠ f (i - 2)

def EvenRunProperty {α : Type*} (m : Nat) (f : Int → α) : Prop :=
  ∀ i : Int, ColorChange f i → ∀ s : Nat, s < m → f (i + 2 * s) = f i
theorem evenRunProperty_of_block_classes {α : Type*} {L m : Nat} (f : Int → α)
    (hclasses : ∀ color : α, ∃ T : Set Int, ∀ i : Int, f i = color ↔
      ∃ t ∈ T, ∃ s < m, i % (L : Int) = (t + 2 * s) % (L : Int)) :
    EvenRunProperty m f := by
  intro i hi
  obtain ⟨T, hT⟩ := hclasses (f i)
  obtain ⟨t, ht, s, hs, hmod⟩ := (hT i).mp rfl
  have hs0 : s = 0 := by
    by_contra hsnot
    have hprev : (i - 2) % (L : Int) = (t + 2 * (s - 1 : Nat)) % (L : Int) := by
      have he : t + 2 * (s - 1 : Nat) = t + 2 * (s : Int) - 2 := by omega
      rw [he]
      simp only [Int.sub_emod, Int.emod_emod, hmod]
    have hcolor := (hT (i - 2)).mpr ⟨t, ht, s - 1, by omega, hprev⟩
    exact hi hcolor.symm
  have htmod : i % (L : Int) = t % (L : Int) := by simpa only [hs0, Nat.cast_zero, mul_zero, add_zero] using hmod
  intro u hu
  apply (hT (i + 2 * u)).mpr
  refine ⟨t, ht, u, hu, ?_⟩
  simp only [Int.add_emod, Int.emod_emod, htmod]
theorem color_change_exists {α : Type*} (f : Int → α) (m : Nat) (x : Int)
    (hne : f (x + 2 * m) ≠ f x) :
    ∃ s < m, ColorChange f (x + 2 * (s + 1 : Nat)) := by
  by_contra hnone
  have hnot (s : Nat) (hs : s < m) :
      f (x + 2 * (s + 1 : Nat)) = f (x + 2 * (s + 1 : Nat) - 2) := by
    by_contra h
    exact hnone ⟨s, hs, h⟩
  have hflat : ∀ n : Nat, n ≤ m → f (x + 2 * n) = f x := by
    intro n
    induction n with
    | zero => intro _; simp only [Nat.cast_zero, mul_zero, add_zero]
    | succ n ih =>
      intro hn
      have hs := hnot n (by omega)
      have he : x + 2 * (n + 1 : Nat) - 2 = x + 2 * (n : Int) := by omega
      rw [he] at hs
      exact hs.trans (ih (by omega))
  exact hne (hflat m (Nat.le_refl _))
theorem even_run_no_change_inside {α : Type*} {m : Nat} {f : Int → α}
    (hrun : EvenRunProperty m f) {i : Int} (hi : ColorChange f i)
    {s : Nat} (hs0 : 0 < s) (hsm : s < m) : ¬ ColorChange f (i + 2 * s) := by
  intro hchange
  have hsame := hrun i hi s hsm
  have hprev := hrun i hi (s - 1) (by omega)
  have he : i + 2 * (s : Int) - 2 = i + 2 * (s - 1 : Nat) := by omega
  apply hchange
  rw [he]
  exact hsame.trans hprev.symm
theorem even_run_change_spacing {α : Type*} {m : Nat} {f : Int → α}
    (hrun : EvenRunProperty m f) {i j : Int} (hi : ColorChange f i) (hj : ColorChange f j)
    (hij : i < j) (hpar : i % 2 = j % 2) : 2 * (m : Int) ≤ j - i := by
  by_contra hnot
  let s := (j - i).toNat / 2
  have hs0 : 0 < s := by omega
  have hsm : s < m := by omega
  have he : j = i + 2 * s := by omega
  rw [he] at hj
  exact even_run_no_change_inside hrun hi hs0 hsm hj
theorem even_run_change_backward {α : Type*} {m : Nat} {f : Int → α}
    (hrun : EvenRunProperty m f) (havoid : ∀ i : Int, f (i + 2 * m) ≠ f i)
    {i : Int} (hi : ColorChange f i) : ColorChange f (i - 2 * m) := by
  obtain ⟨s, hs, ht⟩ := color_change_exists f m (i - 2 * m - 2) (havoid _)
  have hlt : i - 2 * (m : Int) - 2 + 2 * (s + 1 : Nat) < i := by omega
  have hpar : (i - 2 * (m : Int) - 2 + 2 * (s + 1 : Nat)) % 2 = i % 2 := by omega
  have hgap := even_run_change_spacing hrun ht hi hlt hpar
  have he : i - 2 * (m : Int) - 2 + 2 * (s + 1 : Nat) = i - 2 * m := by omega
  rwa [he] at ht
theorem higher_distance_two_m {k m q : Nat} (hk : 5 ≤ k) (hq : 2 ≤ q) :
    HigherDistance k m q (2 * m) := by
  apply higher_first_band_distance hq (Nat.le_refl _)
  unfold higherFirstBandUpper
  split
  · have h := Nat.mul_le_mul_right m (by omega : 2 ≤ k - 3)
    omega
  · have h := Nat.mul_le_mul_right m (by omega : 2 ≤ k - 4)
    omega
theorem higherExpectedColor_ne_two_m {k m q : Nat} (hk : 5 ≤ k) (hm : 0 < m) (hq : 2 ≤ q)
    {c : Nat → Fin (k - 1)} (hc : HigherProperOn k m q c (3 * higherPeriod k m)) (i : Int) :
    higherExpectedColor k m c (i + 2 * m) ≠ higherExpectedColor k m c i := by
  have hL := higherPeriod_lower (m := m) hk
  have hne := higherExpectedColor_int_distance hk hm hq hc (by omega : 0 < 2 * m)
    (by omega : 2 * m ≤ 2 * higherPeriod k m) (higher_distance_two_m hk hq) i
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hne.symm
theorem evenRunProperty_of_one_block {α : Type*} {L m : Nat} (f : Int → α)
    (hclasses : ∀ color : α, ∃ t : Nat, ∀ i : Int, f i = color ↔
      ∃ s < m, i % (L : Int) = ((t + 2 * s : Nat) : Int) % (L : Int)) :
    EvenRunProperty m f := by
  apply evenRunProperty_of_block_classes (L := L) f
  intro color
  obtain ⟨t, ht⟩ := hclasses color
  refine ⟨{(t : Int)}, ?_⟩
  intro i
  constructor
  · intro hi
    obtain ⟨s, hs, hmod⟩ := (ht i).mp hi
    refine ⟨t, by simp, s, hs, ?_⟩
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hmod
  · rintro ⟨t₀, ht₀, s, hs, hmod⟩
    have he : t₀ = (t : Int) := Set.mem_singleton_iff.mp ht₀
    subst t₀
    apply (ht i).mpr
    exact ⟨s, hs, by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hmod⟩
theorem evenRunProperty_of_two_blocks {α : Type*} {L m : Nat} (f : Int → α)
    (hclasses : ∀ color : α, ∃ t t' : Nat, ∀ i : Int, f i = color ↔
      (∃ s < m, i % (L : Int) = ((t + 2 * s : Nat) : Int) % (L : Int)) ∨
      (∃ s < m, i % (L : Int) = ((t' + 2 * s : Nat) : Int) % (L : Int))) :
    EvenRunProperty m f := by
  apply evenRunProperty_of_block_classes (L := L) f
  intro color
  obtain ⟨t, t', ht⟩ := hclasses color
  refine ⟨{(t : Int), (t' : Int)}, ?_⟩
  intro i
  constructor
  · intro hi
    rcases (ht i).mp hi with ⟨s, hs, hmod⟩ | ⟨s, hs, hmod⟩
    · refine ⟨t, by simp, s, hs, ?_⟩
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hmod
    · refine ⟨t', by simp, s, hs, ?_⟩
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hmod
  · rintro ⟨t₀, ht₀, s, hs, hmod⟩
    apply (ht i).mpr
    rcases Set.mem_insert_iff.mp ht₀ with h | h
    · subst t₀
      exact Or.inl ⟨s, hs, by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hmod⟩
    · have he : t₀ = (t' : Int) := Set.mem_singleton_iff.mp h
      subst t₀
      exact Or.inr ⟨s, hs, by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hmod⟩
theorem higher_odd_expected_even_runs {k m q : Nat} (hk : 7 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (hodd : k % 2 = 1) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) :
    EvenRunProperty m (higherExpectedColor k m c) := by
  exact evenRunProperty_of_one_block _ (higher_odd_expected_color_class hk hm hq hodd hc)
theorem higher_even_expected_even_runs {k m q : Nat} (hk : 10 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (heven : k % 2 ≠ 1) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) :
    EvenRunProperty m (higherExpectedColor k m c) := by
  apply evenRunProperty_of_two_blocks (L := higherPeriod k m) _
  intro color
  obtain ⟨t, t', _, ht⟩ := higher_even_expected_color_class hk hm hq heven hc color
  exact ⟨t, t', ht⟩
theorem higher_expected_even_runs {k m q : Nat} (hk : 7 ≤ k) (hk8 : k ≠ 8) (hm : 0 < m)
    (hq : 2 ≤ q) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) :
    EvenRunProperty m (higherExpectedColor k m c) := by
  by_cases hodd : k % 2 = 1
  · exact higher_odd_expected_even_runs hk hm hq hodd hc
  · exact higher_even_expected_even_runs (by omega) hm hq hodd hc
theorem even_run_change_exists_parity {α : Type*} {m : Nat} {f : Int → α}
    (havoid : ∀ i : Int, f (i + 2 * m) ≠ f i) {b : Nat} (hb : b < 2) :
    ∃ t : Nat, t < 2 * m ∧ t % 2 = b ∧ ColorChange f t := by
  obtain ⟨s, hs, ht⟩ := color_change_exists f m ((b : Int) - 2) (havoid _)
  have he : (b : Int) - 2 + 2 * (s + 1 : Nat) = (2 * s + b : Nat) := by omega
  refine ⟨2 * s + b, by omega, by omega, ?_⟩
  rwa [he] at ht
abbrev SmallRingAdjacent (n : Nat) (a b : Fin n × Fin 3) : Prop :=
  (a.1 = b.1 ∧ Nat.dist a.2.val b.2.val = 1) ∨
  ((b.1.val + n - a.1.val) % n = 1 ∧ a.2.val ≤ b.2.val + 1) ∨
  ((a.1.val + n - b.1.val) % n = 1 ∧ b.2.val ≤ a.2.val + 1) ∨
  (n = 7 ∧ ((b.1.val + n - a.1.val) % n = 2 ∨
    (a.1.val + n - b.1.val) % n = 2))

def smallRingLift {n : Nat} (a : Fin n × Fin 2) : Fin n × Fin 3 :=
  (a.1, ⟨a.2.val, by have := a.2.isLt; omega⟩)
abbrev SmallRingBaseOption {n : Nat} (a : Fin n × Fin 2) : Prop :=
  a.2.val = 0 ∧ a.1.val ≤ 1

theorem small_rings_three_have_edge {n : Nat} (hn : n = 5 ∨ n = 7) :
    ∀ a b c : Fin n × Fin 2, a ≠ b → a ≠ c → b ≠ c →
      SmallRingAdjacent n (smallRingLift a) (smallRingLift b) ∨
      SmallRingAdjacent n (smallRingLift a) (smallRingLift c) ∨
      SmallRingAdjacent n (smallRingLift b) (smallRingLift c) := by
  rcases hn with rfl | rfl <;> decide +kernel
theorem small_ring_two_options_five :
    ∀ a b : Fin 5 × Fin 2, a ≠ b →
      ¬ SmallRingAdjacent 5 (smallRingLift a) (smallRingLift b) →
      ¬ SmallRingAdjacent 5 (0, 2) (smallRingLift a) →
      ¬ SmallRingAdjacent 5 (0, 2) (smallRingLift b) →
      SmallRingBaseOption a ∨ SmallRingBaseOption b := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel
theorem small_ring_two_options_seven :
    ∀ a b : Fin 7 × Fin 2, a ≠ b →
      ¬ SmallRingAdjacent 7 (smallRingLift a) (smallRingLift b) →
      ¬ SmallRingAdjacent 7 (0, 2) (smallRingLift a) →
      ¬ SmallRingAdjacent 7 (0, 2) (smallRingLift b) →
      SmallRingBaseOption a ∨ SmallRingBaseOption b := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel
theorem small_ring_two_options_certificate {n : Nat} (hn : n = 5 ∨ n = 7)
    (hnpos : 0 < n) :
    ∀ a b : Fin n × Fin 2, a ≠ b →
      ¬ SmallRingAdjacent n (smallRingLift a) (smallRingLift b) →
      ¬ SmallRingAdjacent n (⟨0, hnpos⟩, 2) (smallRingLift a) →
      ¬ SmallRingAdjacent n (⟨0, hnpos⟩, 2) (smallRingLift b) →
      SmallRingBaseOption a ∨ SmallRingBaseOption b := by
  rcases hn with rfl | rfl
  · exact small_ring_two_options_five
  · exact small_ring_two_options_seven
theorem small_ring_color_class_card_le_two {n : Nat} (hn : n = 5 ∨ n = 7)
    {α : Type*} [DecidableEq α] (f : Fin n × Fin 2 → α)
    (hf : ∀ a b, SmallRingAdjacent n (smallRingLift a) (smallRingLift b) → f a ≠ f b)
    (color : α) : (Finset.univ.filter (fun a => f a = color)).card ≤ 2 := by
  by_contra hnone
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card_iff.mp (show 2 < (Finset.univ.filter (fun a => f a = color)).card by omega)
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  have hc' := (Finset.mem_filter.mp hc).2
  rcases small_rings_three_have_edge hn a b c hab hac hbc with h | h | h
  · exact hf a b h (ha'.trans hb'.symm)
  · exact hf a c h (ha'.trans hc'.symm)
  · exact hf b c h (hb'.trans hc'.symm)
theorem small_ring_color_class_card {n : Nat} (hn : n = 5 ∨ n = 7)
    (f : Fin n × Fin 2 → Fin n)
    (hf : ∀ a b, SmallRingAdjacent n (smallRingLift a) (smallRingLift b) → f a ≠ f b)
    (color : Fin n) : (Finset.univ.filter (fun a => f a = color)).card = 2 := by
  apply finite_fibers_eq_of_le f 2 (by simp)
  exact small_ring_color_class_card_le_two hn f hf
theorem small_ring_coloring_two_options {n : Nat} (hn : n = 5 ∨ n = 7) (hnpos : 0 < n)
    (f : Fin n × Fin 3 → Fin n)
    (hf : ∀ a b, SmallRingAdjacent n a b → f a ≠ f b) :
    ∃ a : Fin n × Fin 2, SmallRingBaseOption a ∧ f (smallRingLift a) = f (⟨0, hnpos⟩, 2) := by
  have hcard := small_ring_color_class_card hn (fun a => f (smallRingLift a))
    (fun a b => hf _ _) (f (⟨0, hnpos⟩, 2))
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 <
      (Finset.univ.filter (fun a : Fin n × Fin 2 =>
        f (smallRingLift a) = f (⟨0, hnpos⟩, 2))).card by omega)
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  have hop := small_ring_two_options_certificate hn hnpos a b hab
    (fun h => hf _ _ h (ha'.trans hb'.symm))
    (fun h => hf _ _ h ha'.symm) (fun h => hf _ _ h hb'.symm)
  rcases hop with hop | hop
  · exact ⟨a, hop, ha'⟩
  · exact ⟨b, hop, hb'⟩
def smallRingIndex {n : Nat} (m : Nat) (a : Fin n × Fin 3) : Int :=
  2 * m * a.1.val + a.2.val
theorem higherExpectedColor_int_difference {k m q : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) {i j : Int}
    (hpos : 0 < j - i) (hle : j - i ≤ 2 * higherPeriod k m)
    (hd : HigherDistance k m q (j - i).toNat) :
    higherExpectedColor k m c i ≠ higherExpectedColor k m c j := by
  have he : i + ((j - i).toNat : Int) = j := by omega
  have h := higherExpectedColor_int_distance hk hm hq hc (by omega) (by omega) hd i
  rwa [he] at h
theorem higherExpectedColor_ne_one {k m q : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) (i : Int) :
    higherExpectedColor k m c i ≠ higherExpectedColor k m c (i + 1) := by
  exact higherExpectedColor_int_distance (d := 1) hk hm hq hc (by omega)
    (by have := higherPeriod_lower (m := m) hk; omega)
    (Or.inl ⟨by omega, by omega, by omega⟩) i
theorem higherExpectedColor_small_ring_step {k m q : Nat} (hk : 6 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (heven : k % 2 ≠ 1) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) (x : Int)
    (a b : Fin 3) (hab : a.val ≤ b.val + 1) :
    higherExpectedColor k m c (x + a.val) ≠ higherExpectedColor k m c (x + 2 * m + b.val) := by
  let d : Int := 2 * m + b.val - a.val
  have ha := a.isLt
  have hb := b.isLt
  have hdlo : 2 * m - 1 ≤ d := by omega
  have hdhi : d ≤ 2 * m + 2 := by omega
  have hL := higherPeriod_lower (m := m) (by omega : 5 ≤ k)
  have hcast : (d.toNat : Int) = d := by omega
  apply higherExpectedColor_int_difference (by omega) hm hq hc (by omega) (by omega)
  have he : x + 2 * m + b.val - (x + a.val) = d := by dsimp only [d]; ring
  rw [he]
  by_cases hs : d.toNat < 2 * m
  · exact Or.inl ⟨by omega, hs, by omega⟩
  · apply higher_first_band_distance hq (by omega)
    have hmul := Nat.mul_le_mul_right m (by omega : 2 ≤ k - 4)
    simp only [higherFirstBandUpper, heven, if_false]
    omega
theorem higherExpectedColor_second_ring_step {m q : Nat} (hm : 0 < m) (hq : 2 ≤ q)
    {c : Nat → Fin (8 - 1)}
    (hc : HigherProperOn 8 m q c (3 * higherPeriod 8 m)) (x : Int) (a b : Fin 3) :
    higherExpectedColor 8 m c (x + a.val) ≠ higherExpectedColor 8 m c (x + 4 * m + b.val) := by
  have ha := a.isLt
  have hb := b.isLt
  have hL := higherPeriod_lower (m := m) (by omega : 5 ≤ 8)
  apply higherExpectedColor_int_difference (by omega) hm hq hc (by omega) (by omega)
  apply higher_first_band_distance hq (by omega)
  norm_num [higherFirstBandUpper]
  omega
theorem higherExpectedColor_ring_shift {α : Type*} {k m a b r : Nat}
    (heven : k % 2 ≠ 1) (c : Nat → α) (x : Int) (s : Nat)
    (hrow : Int.ModEq (k - 1 : Nat) (b : Int) ((a + r : Nat) : Int)) :
    higherExpectedColor k m c (x + 2 * m * b + s) =
      higherExpectedColor k m c (x + 2 * m * a + 2 * m * r + s) := by
  have hL : (higherPeriod k m : Int) = 2 * m * (k - 1 : Nat) := by
    simp only [higherPeriod, heven, if_false, Nat.cast_mul, Nat.cast_ofNat]
    ring
  apply higherExpectedColor_eq_of_mod_eq
  rw [hL]
  change Int.ModEq (2 * (m : Int) * (k - 1 : Nat))
    (x + 2 * m * b + s) (x + 2 * m * a + 2 * m * r + s)
  have h := (hrow.mul_left' (c := 2 * (m : Int))).add_left (x + s)
  convert h using 1 <;> push_cast <;> ring
theorem small_ring_rows_consecutive {n : Nat} (hn : n = 5 ∨ n = 7)
    (a b : Fin n) (hr : (b.val + n - a.val) % n = 1) :
    Int.ModEq (n : Int) (b : Int) ((a.val + 1 : Nat) : Int) := by
  have ha := a.isLt
  have hb := b.isLt
  change (b.val : Int) % n = ((a.val + 1 : Nat) : Int) % n
  rcases hn with rfl | rfl <;> omega
theorem small_ring_rows_second (a b : Fin 7) (hr : (b.val + 7 - a.val) % 7 = 2) :
    Int.ModEq (7 : Int) (b : Int) ((a.val + 2 : Nat) : Int) := by
  have ha := a.isLt
  have hb := b.isLt
  change (b.val : Int) % 7 = ((a.val + 2 : Nat) : Int) % 7
  omega
theorem small_ring_expected_adjacent {k m q : Nat} (hk : k = 6 ∨ k = 8) (hm : 0 < m)
    (hq : 2 ≤ q) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) (i : Int)
    (a b : Fin (k - 1) × Fin 3) (hab : SmallRingAdjacent (k - 1) a b) :
    higherExpectedColor k m c (i + smallRingIndex m a) ≠
      higherExpectedColor k m c (i + smallRingIndex m b) := by
  have hk6 : 6 ≤ k := by omega
  have heven : k % 2 ≠ 1 := by omega
  have hn : k - 1 = 5 ∨ k - 1 = 7 := by omega
  have hstep : ∀ u v : Fin (k - 1) × Fin 3,
      (v.1.val + (k - 1) - u.1.val) % (k - 1) = 1 → u.2.val ≤ v.2.val + 1 →
      higherExpectedColor k m c (i + smallRingIndex m u) ≠
        higherExpectedColor k m c (i + smallRingIndex m v) := by
    intro u v hr hb
    have hrow := small_ring_rows_consecutive hn u.1 v.1 hr
    have he := higherExpectedColor_ring_shift (m := m) heven c i v.2.val hrow
    have hne := higherExpectedColor_small_ring_step hk6 hm hq heven hc
      (i + 2 * m * u.1.val) u.2 v.2 hb
    simp only [Nat.cast_one, mul_one] at he
    simp only [smallRingIndex, ← add_assoc]
    rw [he]
    exact hne
  rcases hab with ⟨hr, hb⟩ | ⟨hr, hb⟩ | ⟨hr, hb⟩ | ⟨hn7, hr⟩
  · have hrow : a.1.val = b.1.val := congrArg Fin.val hr
    have hd : a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val := by
      simp only [Nat.dist] at hb
      omega
    rcases hd with hd | hd
    · have he : i + smallRingIndex m b = i + smallRingIndex m a + 1 := by
        simp only [smallRingIndex, hrow]
        omega
      rw [he]
      exact higherExpectedColor_ne_one (by omega) hm hq hc _
    · have he : i + smallRingIndex m a = i + smallRingIndex m b + 1 := by
        simp only [smallRingIndex, hrow]
        omega
      rw [he]
      exact (higherExpectedColor_ne_one (by omega) hm hq hc _).symm
  · exact hstep a b hr hb
  · exact (hstep b a hr hb).symm
  · have hk8 : k = 8 := by omega
    subst k
    have hsecond : ∀ u v : Fin 7 × Fin 3, (v.1.val + 7 - u.1.val) % 7 = 2 →
        higherExpectedColor 8 m c (i + smallRingIndex m u) ≠
          higherExpectedColor 8 m c (i + smallRingIndex m v) := by
      intro u v hr
      have hrow := small_ring_rows_second u.1 v.1 hr
      have he := higherExpectedColor_ring_shift (k := 8) (m := m) (by omega) c i v.2.val hrow
      have hne := higherExpectedColor_second_ring_step hm hq hc
        (i + 2 * m * u.1.val) u.2 v.2
      have hmul : 2 * (m : Int) * 2 = 4 * m := by ring
      simp only [Nat.cast_ofNat] at he
      rw [hmul] at he
      simp only [smallRingIndex, ← add_assoc]
      rw [he]
      exact hne
    rcases hr with hr | hr
    · exact hsecond a b hr
    · exact (hsecond b a hr).symm
def IntColorTwoOptions {α : Type*} (m : Nat) (f : Int → α) : Prop :=
  ∀ i : Int, f i = f (i - 2) ∨ f i = f (i + 2 * m - 2)

theorem color_change_forward_of_two_options {α : Type*} {m : Nat} {f : Int → α}
    (hop : IntColorTwoOptions m f) (hne : ∀ i : Int, f (i + 2 * m) ≠ f i)
    {i : Int} (hi : ColorChange f i) : ColorChange f (i + 2 * m) := by
  intro hsame
  rcases hop i with h | h
  · exact hi h
  · exact hne i (hsame.trans h.symm)
theorem color_change_iterate {α : Type*} {p : Int} {f : Int → α}
    (hforward : ∀ i, ColorChange f i → ColorChange f (i + p))
    (i : Int) (n : Nat) (hi : ColorChange f i) : ColorChange f (i + n * p) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using hi
  | succ n ih =>
    have h := hforward (i + n * p) ih
    convert h using 1
    push_cast
    ring
theorem color_change_periodic_of_periodic {α : Type*} {p : Int} {f : Int → α}
    (hp : Function.Periodic f p) : Function.Periodic (ColorChange f) p := by
  intro i
  apply propext
  have he : i + p - 2 = (i - 2) + p := by ring
  simp only [ColorChange, he, hp i, hp (i - 2)]
theorem color_change_periodic_of_forward {α : Type*} {p : Int} {n : Nat} {f : Int → α}
    (hn : 0 < n) (hp : Function.Periodic f (n * p))
    (hforward : ∀ i, ColorChange f i → ColorChange f (i + p)) :
    Function.Periodic (ColorChange f) p := by
  have hlong := color_change_periodic_of_periodic hp
  intro i
  apply propext
  constructor
  · intro hi
    have h := color_change_iterate hforward (i + p) (n - 1) hi
    have hncast : ((n - 1 : Nat) : Int) + 1 = n := by omega
    have he : i + p + (n - 1 : Nat) * p = i + n * p := by rw [← hncast]; ring
    rw [he, hlong i] at h
    exact h
  · exact hforward i
theorem color_change_periodic_of_two_options {α : Type*} {m n : Nat} {f : Int → α}
    (hn : 0 < n) (hp : Function.Periodic f (n * (2 * m : Int)))
    (hop : IntColorTwoOptions m f) (hne : ∀ i : Int, f (i + 2 * m) ≠ f i) :
    Function.Periodic (ColorChange f) (2 * m : Int) := by
  apply color_change_periodic_of_forward hn hp
  intro i hi
  exact color_change_forward_of_two_options hop hne hi
theorem higher_small_expected_two_options {k m q : Nat} (hk : k = 6 ∨ k = 8)
    (hm : 0 < m) (hq : 2 ≤ q) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) :
    IntColorTwoOptions m (higherExpectedColor k m c) := by
  intro i
  let f : Fin (k - 1) × Fin 3 → Fin (k - 1) := fun a =>
    higherExpectedColor k m c ((i - 2) + smallRingIndex m a)
  obtain ⟨a, ha, he⟩ := small_ring_coloring_two_options (by omega : k - 1 = 5 ∨ k - 1 = 7)
    (by omega : 0 < k - 1) f (small_ring_expected_adjacent hk hm hq hc (i - 2))
  have htop : f (⟨0, by omega⟩, 2) = higherExpectedColor k m c i := by
    dsimp only [f, smallRingIndex]
    congr 1
    norm_num
  rw [htop] at he
  have hzero : a.2.val = 0 := ha.1
  have hrow : a.1.val = 0 ∨ a.1.val = 1 := by have := ha.2; omega
  dsimp only [f, smallRingIndex, smallRingLift] at he
  rcases hrow with hr | hr
  · left
    simpa only [hr, hzero, Nat.cast_zero, mul_zero, add_zero] using he.symm
  · right
    have hx : (i - 2) + (2 * (m : Int) * 1 + 0) = i + 2 * m - 2 := by ring
    simpa only [hr, hzero, Nat.cast_one, Nat.cast_zero, hx] using he.symm
theorem higher_small_color_changes_periodic {k m q : Nat} (hk : k = 6 ∨ k = 8)
    (hm : 0 < m) (hq : 2 ≤ q) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) :
    Function.Periodic (ColorChange (higherExpectedColor k m c)) (2 * m : Int) := by
  have heven : k % 2 ≠ 1 := by omega
  have hL : (higherPeriod k m : Int) = (k - 1 : Nat) * (2 * m : Int) := by
    simp only [higherPeriod, heven, if_false, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hp : Function.Periodic (higherExpectedColor k m c) ((k - 1 : Nat) * (2 * m : Int)) := by
    rw [← hL]
    exact higherExpectedColor_periodic k m c
  exact color_change_periodic_of_two_options (by omega : 0 < k - 1) hp
    (higher_small_expected_two_options hk hm hq hc)
    (higherExpectedColor_ne_two_m (by omega) hm hq hc)
theorem periodic_color_change_multiple {α : Type*} {p A : Int} {f : Int → α}
    (hp : Function.Periodic (ColorChange f) p) (hA : ∃ t : Int, A = t * p) (i : Int) :
    ColorChange f (i + A) = ColorChange f i := by
  obtain ⟨t, rfl⟩ := hA
  simpa only [Int.cast_id] using hp.int_mul t i
theorem ring_duplicate_freezes {α : Type*} {m : Nat} {A : Int} {f : Int → α}
    (hop : IntColorTwoOptions m f)
    (hp : Function.Periodic (ColorChange f) (2 * m : Int))
    (hA : ∃ t : Int, A = t * (2 * m))
    (hcross : ∀ i : Int, f (i + A + 2 - 2 * m) ≠ f i)
    (i : Int) (hi : f (i + A) = f i) (s : Nat) :
    f (i + 2 * s) = f i ∧ f (i + A + 2 * s) = f i := by
  induction s with
  | zero =>
    simpa only [Nat.cast_zero, mul_zero, add_zero] using And.intro (rfl : f i = f i) hi
  | succ s ih =>
    let y : Int := i + A + 2 * (s + 1 : Nat) - 2 * m
    have hy : y + 2 * m - 2 = i + A + 2 * s := by dsimp only [y]; push_cast; ring
    have hx : y = (i + 2 * s) + A + 2 - 2 * m := by dsimp only [y]; push_cast; ring
    have hne : f y ≠ f (y + 2 * m - 2) := by
      rw [hy, hx, ih.2, ← ih.1]
      exact hcross (i + 2 * s)
    have hynot : ¬ ColorChange f y := by
      intro hchange
      rcases hop y with h | h
      · exact hchange h
      · exact hne h
    have hnext : y + 2 * m = i + A + 2 * (s + 1 : Nat) := by dsimp only [y]; ring
    have hright : ¬ ColorChange f (i + A + 2 * (s + 1 : Nat)) := by
      rw [← hnext, hp y]
      exact hynot
    have hleft : ¬ ColorChange f (i + 2 * (s + 1 : Nat)) := by
      have he : i + A + 2 * (s + 1 : Nat) = (i + 2 * (s + 1 : Nat)) + A := by ring
      rw [he, periodic_color_change_multiple hp hA] at hright
      exact hright
    simp only [ColorChange, not_not] at hleft hright
    have hlprev : i + 2 * (s + 1 : Nat) - 2 = i + 2 * s := by push_cast; ring
    have hrprev : i + A + 2 * (s + 1 : Nat) - 2 = i + A + 2 * s := by push_cast; ring
    rw [hlprev] at hleft
    rw [hrprev] at hright
    exact ⟨hleft.trans ih.1, hright.trans ih.2⟩
theorem ring_gap_color_ne {α : Type*} {m : Nat} {A : Int} {f : Int → α}
    (hop : IntColorTwoOptions m f)
    (hp : Function.Periodic (ColorChange f) (2 * m : Int))
    (hA : ∃ t : Int, A = t * (2 * m))
    (hcross : ∀ i : Int, f (i + A + 2 - 2 * m) ≠ f i)
    (hne : ∀ i : Int, f (i + 2 * m) ≠ f i) (i : Int) : f (i + A) ≠ f i := by
  intro hi
  exact hne i (ring_duplicate_freezes hop hp hA hcross i hi m).1
theorem small_ring_distinct_rows {n : Nat} (hn : n = 5 ∨ n = 7) :
    ∀ a b : Fin n, a ≠ b → SmallRingAdjacent n (a, 0) (b, 0) ∨
      (b.val + n - a.val) % n = (n - 1) / 2 ∨
      (a.val + n - b.val) % n = (n - 1) / 2 := by
  rcases hn with rfl | rfl <;> decide +kernel
theorem small_ring_rows_mod {n r : Nat} (hn : n = 5 ∨ n = 7)
    (a b : Fin n) (hr : (b.val + n - a.val) % n = r) :
    Int.ModEq (n : Int) (b : Int) ((a.val + r : Nat) : Int) := by
  have ha := a.isLt
  have hb := b.isLt
  change (b.val : Int) % n = ((a.val + r : Nat) : Int) % n
  rcases hn with rfl | rfl <;> omega
theorem higher_small_half_ring_ne {k m q : Nat} (hk : k = 6 ∨ k = 8)
    (hm : 0 < m) (hq : 2 ≤ q) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) (i : Int) :
    higherExpectedColor k m c (i + (k - 2 : Nat) * m) ≠ higherExpectedColor k m c i := by
  apply ring_gap_color_ne (higher_small_expected_two_options hk hm hq hc)
    (higher_small_color_changes_periodic hk hm hq hc) ?_ ?_
    (higherExpectedColor_ne_two_m (by omega) hm hq hc) i
  · rcases hk with rfl | rfl
    · exact ⟨2, by norm_num; ring⟩
    · exact ⟨3, by norm_num; ring⟩
  · intro x
    have heven : k % 2 ≠ 1 := by omega
    have hk6 : 6 ≤ k := by omega
    let d := (k - 4) * m + 2
    have hd : HigherDistance k m q d := by
      apply higher_first_band_distance hq
      · have hmul := Nat.mul_le_mul_right m (by omega : 2 ≤ k - 4)
        dsimp only [d]
        omega
      · simp only [higherFirstBandUpper, heven, if_false, d, le_refl]
    have hdpos : 0 < d := by dsimp only [d]; omega
    have hdle : d ≤ 2 * higherPeriod k m := by
      rcases hk with rfl | rfl <;> norm_num [higherPeriod, d] <;> omega
    have hne := (higherExpectedColor_int_distance (by omega : 5 ≤ k) hm hq hc hdpos hdle hd x).symm
    have he : x + (k - 2 : Nat) * m + 2 - 2 * m = x + d := by
      rcases hk with rfl | rfl <;> norm_num [d] <;> ring
    rwa [he]
theorem higher_small_ring_color_injective {k m q : Nat} (hk : k = 6 ∨ k = 8)
    (hm : 0 < m) (hq : 2 ≤ q) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) (i : Int) :
    Function.Injective (fun a : Fin (k - 1) => higherExpectedColor k m c (i + 2 * m * a.val)) := by
  have hn : k - 1 = 5 ∨ k - 1 = 7 := by omega
  have heven : k % 2 ≠ 1 := by omega
  have hhalf : ∀ a b : Fin (k - 1),
      (b.val + (k - 1) - a.val) % (k - 1) = ((k - 1) - 1) / 2 →
      higherExpectedColor k m c (i + 2 * m * b.val) ≠
        higherExpectedColor k m c (i + 2 * m * a.val) := by
    intro a b hr
    have hrow := small_ring_rows_mod hn a b hr
    have he := higherExpectedColor_ring_shift (m := m) heven c i 0 hrow
    simp only [Nat.cast_zero, add_zero] at he
    have hmul : 2 * (m : Int) * (((k - 1) - 1) / 2 : Nat) = (k - 2 : Nat) * m := by
      rcases hk with rfl | rfl <;> norm_num <;> ring
    rw [hmul] at he
    rw [he]
    exact higher_small_half_ring_ne hk hm hq hc (i + 2 * m * a.val)
  intro a b he
  by_contra hab
  rcases small_ring_distinct_rows hn a b hab with hd | hd | hd
  · have hne := small_ring_expected_adjacent hk hm hq hc i (a, 0) (b, 0) hd
    simp only [smallRingIndex, Fin.val_zero, Nat.cast_zero, add_zero] at hne
    exact hne he
  · exact hhalf a b hd he.symm
  · exact hhalf b a hd he
def parityChangeCount {α : Type*} [DecidableEq α] (f : Int → α) (x : Int) : Nat → Nat
  | 0 => 0
  | s + 1 => parityChangeCount f x s + if ColorChange f (x + 2 * (s + 1 : Nat)) then 1 else 0

theorem parityChangeCount_step {α : Type*} [DecidableEq α] (f : Int → α) (x : Int) (s : Nat) :
    parityChangeCount f x s ≤ parityChangeCount f x (s + 1) ∧
      parityChangeCount f x (s + 1) ≤ parityChangeCount f x s + 1 := by
  simp only [parityChangeCount]
  split_ifs <;> omega
theorem parityChangeCount_mono {α : Type*} [DecidableEq α] (f : Int → α) (x : Int) :
    Monotone (parityChangeCount f x) :=
  monotone_nat_of_le_succ (fun s => (parityChangeCount_step f x s).1)
theorem parityChangeCount_hits {α : Type*} [DecidableEq α] (f : Int → α) (x : Int)
    (t a : Nat) (ha : a ≤ parityChangeCount f x t) :
    ∃ s : Nat, s ≤ t ∧ parityChangeCount f x s = a := by
  induction t with
  | zero =>
    refine ⟨0, by omega, ?_⟩
    simp only [parityChangeCount] at ha ⊢
    omega
  | succ t ih =>
    by_cases hle : a ≤ parityChangeCount f x t
    · obtain ⟨s, hs, he⟩ := ih hle
      exact ⟨s, by omega, he⟩
    · have hstep := (parityChangeCount_step f x t).2
      exact ⟨t + 1, by omega, by omega⟩
theorem parity_color_from_count {α : Type*} [DecidableEq α] {m : Nat} {f : Int → α}
    (hop : IntColorTwoOptions m f)
    (hp : Function.Periodic (ColorChange f) (2 * m : Int)) (x : Int) (s : Nat) :
    ∀ j : Int, f (x + 2 * s + 2 * m * j) =
      f (x + 2 * m * (j + parityChangeCount f x s)) := by
  induction s with
  | zero => intro j; simp only [parityChangeCount, Nat.cast_zero, mul_zero, add_zero]
  | succ s ih =>
    intro j
    let y : Int := x + 2 * (s + 1 : Nat)
    have hperiod : ColorChange f (y + 2 * m * j) = ColorChange f y :=
      periodic_color_change_multiple hp ⟨j, by ring⟩ y
    by_cases hchange : ColorChange f y
    · have hnow : ColorChange f (y + 2 * m * j) := by rw [hperiod]; exact hchange
      have he := (hop (y + 2 * m * j)).resolve_left hnow
      have harg : y + 2 * m * j + 2 * m - 2 = x + 2 * s + 2 * m * (j + 1) := by
        dsimp only [y]
        push_cast
        ring
      rw [harg, ih (j + 1)] at he
      change f (y + 2 * m * j) = _
      rw [he]
      simp only [parityChangeCount,
        if_pos (show ColorChange f (x + 2 * (s + 1 : Nat)) from hchange)]
      congr 1
      push_cast
      ring
    · have hnow : ¬ ColorChange f (y + 2 * m * j) := by rw [hperiod]; exact hchange
      have he : f (y + 2 * m * j) = f (y + 2 * m * j - 2) := not_not.mp hnow
      have harg : y + 2 * m * j - 2 = x + 2 * s + 2 * m * j := by
        dsimp only [y]
        push_cast
        ring
      rw [harg, ih j] at he
      change f (y + 2 * m * j) = _
      rw [he]
      simp only [parityChangeCount,
        if_neg (show ¬ ColorChange f (x + 2 * (s + 1 : Nat)) from hchange), add_zero]
theorem int_periodic_mul_nat_mod {α : Type*} {p : Int} {n : Nat} {f : Int → α}
    (hp : Function.Periodic f (n * p)) (x : Int) (a : Nat) :
    f (x + p * a) = f (x + p * (a % n : Nat)) := by
  have h := hp.int_mul (a / n : Nat) (x + p * (a % n : Nat))
  simp only [Int.cast_id] at h
  have ha : (a % n : Nat) + (n : Int) * (a / n : Nat) = a := by
    exact_mod_cast Nat.mod_add_div a n
  have he : x + p * (a % n : Nat) + (a / n : Nat) * (n * p) = x + p * a := by
    rw [← ha]
    ring
  rwa [he] at h
theorem ring_color_equality_mod {n : Nat} {p : Int} {f : Int → Fin n}
    (hn : 0 < n) (hp : Function.Periodic f (n * p)) (x : Int)
    (hinj : Function.Injective (fun a : Fin n => f (x + p * a.val)))
    {a b : Nat} (he : f (x + p * a) = f (x + p * b)) : a % n = b % n := by
  rw [int_periodic_mul_nat_mod hp x a, int_periodic_mul_nat_mod hp x b] at he
  have h := hinj (a₁ := ⟨a % n, Nat.mod_lt _ hn⟩) (a₂ := ⟨b % n, Nat.mod_lt _ hn⟩) he
  exact congrArg Fin.val h
theorem parityChangeCount_eq_one {m n : Nat} (hn : 2 ≤ n) {f : Int → Fin n}
    (hop : IntColorTwoOptions m f)
    (hp : Function.Periodic (ColorChange f) (2 * m : Int))
    (hlong : Function.Periodic f (n * (2 * m : Int))) (x : Int)
    (hinj : Function.Injective (fun a : Fin n => f (x + 2 * m * a.val)))
    (havoid : ∀ s : Nat, s ≤ m → f (x + 2 * s) ≠ f (x + 1)) :
    parityChangeCount f x m = 1 := by
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hinj (f (x + 1))
  have hbound : parityChangeCount f x m < a.val := by
    by_contra hnot
    obtain ⟨s, hs, he⟩ := parityChangeCount_hits f x m a.val (by omega)
    have hcolor := parity_color_from_count hop hp x s 0
    simp only [mul_zero, add_zero, zero_add, he] at hcolor
    exact havoid s hs (hcolor.trans ha)
  have hcolor := parity_color_from_count hop hp x m 0
  simp only [mul_zero, add_zero, zero_add] at hcolor
  have he : f (x + 2 * m * (1 : Nat)) = f (x + 2 * m * parityChangeCount f x m) := by
    simpa only [Nat.cast_one, mul_one] using hcolor
  have hmod := ring_color_equality_mod (by omega : 0 < n) hlong x hinj he
  have halt := a.isLt
  rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega)] at hmod
  omega
theorem evenRunProperty_of_unit_change_counts {α : Type*} [DecidableEq α] {m : Nat}
    {f : Int → α} (hop : IntColorTwoOptions m f)
    (hp : Function.Periodic (ColorChange f) (2 * m : Int))
    (hcount : ∀ x : Int, parityChangeCount f x m = 1) : EvenRunProperty m f := by
  intro i hi s hs
  let x : Int := i - 2
  have hfirstarg : x + 2 * (0 + 1 : Nat) = i := by dsimp only [x]; norm_num
  have hfirst : parityChangeCount f x 1 = 1 := by
    simp only [parityChangeCount, hfirstarg, if_pos hi, zero_add]
  have hle := parityChangeCount_mono f x (by omega : 1 ≤ s + 1)
  have hup := parityChangeCount_mono f x (by omega : s + 1 ≤ m)
  have htotal := hcount x
  have hcs : parityChangeCount f x (s + 1) = 1 := by omega
  have hcolor := parity_color_from_count hop hp x (s + 1) 0
  have hbase := parity_color_from_count hop hp x 1 0
  simp only [mul_zero, add_zero, zero_add, hcs, hfirst] at hcolor hbase
  have hsarg : x + 2 * (s + 1 : Nat) = i + 2 * s := by dsimp only [x]; push_cast; ring
  have hiarg : x + 2 * (1 : Nat) = i := by dsimp only [x]; norm_num
  rw [hsarg] at hcolor
  rw [hiarg] at hbase
  exact hcolor.trans hbase.symm
theorem higherExpectedColor_avoids_intermediate_parity {k m q : Nat} (hk : 5 ≤ k)
    (hm : 0 < m) (hq : 2 ≤ q) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) (x : Int) {s : Nat} (hs : s ≤ m) :
    higherExpectedColor k m c (x + 2 * s) ≠ higherExpectedColor k m c (x + 1) := by
  by_cases hs0 : s = 0
  · subst s
    simpa only [Nat.cast_zero, mul_zero, add_zero] using higherExpectedColor_ne_one hk hm hq hc x
  · have hd : HigherDistance k m q (2 * s - 1) := Or.inl ⟨by omega, by omega, by omega⟩
    have hL := higherPeriod_lower (m := m) hk
    have hne := (higherExpectedColor_int_distance hk hm hq hc (by omega) (by omega) hd (x + 1)).symm
    have he : x + 1 + ((2 * s - 1 : Nat) : Int) = x + 2 * s := by omega
    rwa [he] at hne
theorem higher_small_parityChangeCount_one {k m q : Nat} (hk : k = 6 ∨ k = 8)
    (hm : 0 < m) (hq : 2 ≤ q) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) (x : Int) :
    parityChangeCount (higherExpectedColor k m c) x m = 1 := by
  have heven : k % 2 ≠ 1 := by omega
  have hL : (higherPeriod k m : Int) = (k - 1 : Nat) * (2 * m : Int) := by
    simp only [higherPeriod, heven, if_false, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hlong : Function.Periodic (higherExpectedColor k m c)
      ((k - 1 : Nat) * (2 * m : Int)) := by
    rw [← hL]
    exact higherExpectedColor_periodic k m c
  apply parityChangeCount_eq_one (by omega : 2 ≤ k - 1)
    (higher_small_expected_two_options hk hm hq hc)
    (higher_small_color_changes_periodic hk hm hq hc) hlong x
    (higher_small_ring_color_injective hk hm hq hc x)
  intro s hs
  exact higherExpectedColor_avoids_intermediate_parity (by omega) hm hq hc x hs
theorem higher_small_expected_even_runs {k m q : Nat} (hk : k = 6 ∨ k = 8)
    (hm : 0 < m) (hq : 2 ≤ q) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) :
    EvenRunProperty m (higherExpectedColor k m c) := by
  exact evenRunProperty_of_unit_change_counts (higher_small_expected_two_options hk hm hq hc)
    (higher_small_color_changes_periodic hk hm hq hc) (higher_small_parityChangeCount_one hk hm hq hc)
theorem higher_expected_even_runs_all {k m q : Nat} (hk : 6 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m)) :
    EvenRunProperty m (higherExpectedColor k m c) := by
  by_cases hsmall : k = 6 ∨ k = 8
  · exact higher_small_expected_even_runs hsmall hm hq hc
  · exact higher_expected_even_runs (by omega) (by omega) hm hq hc

/-
## Robust propagation and the complete target
The following lemmas finish propagation from an unaffected block. Two adjacent
rings establish the two available colors for every even k >= 6. The k = 5
case uses integer-valued color counts in overlapping intervals and chooses
m = 18*r + 20 to absorb boundary terms. These arguments complete the cited
higher-color construction and then combine it with the four-color theorem.
-/
def ShortColorParity {α : Type*} [DecidableEq α] (m r : Nat) (c : Nat → α) : Prop :=
  ∀ color : α,
    2 * r < (Finset.univ.filter (fun j : Fin (2 * m) => c j.val = color)).card →
    ∀ a b : Fin (2 * m), c a.val = color → c b.val = color → a.val % 2 = b.val % 2
theorem finite_window_color_card_le {α : Type*} [DecidableEq α]
    {start len span : Nat} (hfit : start + len ≤ span) (c : Nat → α) (color : α) :
    (Finset.univ.filter (fun j : Fin len => c (start + j.val) = color)).card ≤
      (Finset.univ.filter (fun j : Fin span => c j.val = color)).card := by
  let f : Fin len → Fin span := fun j => ⟨start + j.val, by have := j.isLt; omega⟩
  apply finite_fiber_card_le_of_injOn (fun j : Fin len => c (start + j.val))
    (fun j : Fin span => c j.val) color f _ (le_refl _)
  · intro j hj
    exact hj
  · intro a ha b hb he
    have hev : start + a.val = start + b.val := congrArg Fin.val he
    apply Fin.ext
    omega
theorem finite_window_color_card_le_half {α : Type*} [DecidableEq α]
    (c : Nat → α) (start len : Nat) (color : α)
    (hpar : ∀ a b : Fin len, c (start + a.val) = color → c (start + b.val) = color →
      (start + a.val) % 2 = (start + b.val) % 2) :
    (Finset.univ.filter (fun j : Fin len => c (start + j.val) = color)).card ≤ (len + 1) / 2 := by
  let f : Fin len → Fin ((len + 1) / 2) := fun j => ⟨j.val / 2, by have := j.isLt; omega⟩
  apply finite_fiber_card_le_of_injOn (fun j : Fin len => c (start + j.val))
    (fun _ : Fin ((len + 1) / 2) => color) color f ((len + 1) / 2)
  · simp
  · intro j hj
    rfl
  · intro a ha b hb he
    have hparity := hpar a b ha hb
    have hev : a.val / 2 = b.val / 2 := congrArg Fin.val he
    apply Fin.ext
    omega
theorem two_color_fibers_cover {α : Type*} [DecidableEq α] {n : Nat}
    (f : Fin n → α) (color other : α) (hcolors : ∀ j, f j = color ∨ f j = other) :
    n ≤ (Finset.univ.filter (fun j => f j = color)).card +
      (Finset.univ.filter (fun j => f j = other)).card := by
  let A := Finset.univ.filter (fun j => f j = color)
  let B := Finset.univ.filter (fun j => f j = other)
  have hcover : Finset.univ ⊆ A ∪ B := by
    intro j hj
    rcases hcolors j with h | h
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hj, h⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hj, h⟩))
  calc
    n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ (A ∪ B).card := Finset.card_le_card hcover
    _ ≤ A.card + B.card := Finset.card_union_le A B
theorem short_bicolor_obstruction {α : Type*} [DecidableEq α] {m r a start : Nat}
    (hm : 4 * r + 3 ≤ m) {c : Nat → α} (hpar : ShortColorParity m r c)
    (ha : a + 1 < 2 * m) (color other : α) (hca : c a = color) (hcb : c (a + 1) = color)
    (hfit : start + m ≤ 2 * m)
    (hcolors : ∀ j : Nat, j < m → c (start + j) = color ∨ c (start + j) = other) : False := by
  have hfull : (Finset.univ.filter (fun j : Fin (2 * m) => c j.val = color)).card ≤ 2 * r := by
    by_contra hnot
    have h := hpar color (by omega) ⟨a, by omega⟩ ⟨a + 1, ha⟩ hca hcb
    dsimp only at h
    omega
  have hfirst := (finite_window_color_card_le hfit c color).trans hfull
  have hsecond := finite_window_color_card_le hfit c other
  have hcover := two_color_fibers_cover (fun j : Fin m => c (start + j.val)) color other
    (fun j => hcolors j.val j.isLt)
  have hlarge : 2 * r < (Finset.univ.filter (fun j : Fin (2 * m) => c j.val = other)).card := by
    omega
  have hsmall := finite_window_color_card_le_half c start m other (by
    intro x y hx hy
    exact hpar other hlarge ⟨start + x.val, by have := x.isLt; omega⟩
      ⟨start + y.val, by have := y.isLt; omega⟩ hx hy)
  omega
theorem higher_shortColorParity {k m q p r : Nat}
    (hfit : 2 * m ≤ q * higherPeriod k m + 1)
    (c : ZMod (q * higherPeriod k m + 1) → Fin p)
    (hbad : (badEdges (higherGraph k m q) c).ncard ≤ r)
    (v : ZMod (q * higherPeriod k m + 1)) :
    ShortColorParity m r (fun j => c (v + (j : ZMod (q * higherPeriod k m + 1)))) := by
  intro color hcount a b ha hb
  exact higher_short_color_class_single_parity hfit c hbad v color hcount a b ha hb
theorem colorChange_shift {α : Type*} (f : Int → α) (t i : Int) :
    ColorChange (fun j => f (t + j)) i ↔ ColorChange f (t + i) := by
  unfold ColorChange
  dsimp only
  rw [show t + (i - 2) = t + i - 2 by ring]
theorem evenRunProperty_shift {α : Type*} {m : Nat} {f : Int → α}
    (hrun : EvenRunProperty m f) (t : Int) : EvenRunProperty m (fun i => f (t + i)) := by
  intro i hi s hs
  change f (t + (i + 2 * s)) = f (t + i)
  rw [show t + (i + 2 * s) = (t + i) + 2 * s by ring]
  exact hrun (t + i) ((colorChange_shift f t i).mp hi) s hs
theorem even_run_color_between {α : Type*} {m : Nat} {f : Int → α}
    (hrun : EvenRunProperty m f) {t i : Int} (ht : ColorChange f t)
    (hlo : t ≤ i) (hhi : i < t + 2 * m) (hpar : i % 2 = t % 2) : f i = f t := by
  have hp : (i - t) % 2 = 0 := by omega
  obtain ⟨s, hs, he⟩ : ∃ s : Nat, s < m ∧ t + 2 * s = i := by
    refine ⟨((i - t) / 2).toNat, ?_, ?_⟩ <;> omega
  rw [← he]
  exact hrun t ht s hs
theorem even_run_start_before {α : Type*} {m : Nat} {f : Int → α}
    (hrun : EvenRunProperty m f) (hne : ∀ i : Int, f (i + 2 * m) ≠ f i) (i : Int) :
    ∃ t : Int, t ≤ i ∧ i < t + 2 * m ∧ i % 2 = t % 2 ∧ ColorChange f t ∧ f i = f t := by
  obtain ⟨s, hs, ht⟩ := color_change_exists f m (i - 2 * m) (hne _)
  let t : Int := i - 2 * m + 2 * (s + 1 : Nat)
  have hlo : t ≤ i := by dsimp only [t]; omega
  have hhi : i < t + 2 * m := by dsimp only [t]; omega
  have hpar : i % 2 = t % 2 := by dsimp only [t]; omega
  exact ⟨t, hlo, hhi, hpar, ht, even_run_color_between hrun ht hlo hhi hpar⟩
theorem even_run_two_color_interval {α : Type*} {m : Nat} {f : Int → α} (hm : 0 < m)
    (hrun : EvenRunProperty m f) (hne : ∀ i : Int, f (i + 2 * m) ≠ f i)
    (hzero : ColorChange f 0) :
    ∃ start : Nat, 0 < start ∧ start + m ≤ 2 * m ∧ ∃ other : α,
      ∀ i : Int, (start : Int) - 1 ≤ i → i < start + m → f i = f 0 ∨ f i = other := by
  obtain ⟨t, ht, htpar, hchange⟩ := even_run_change_exists_parity hne (by omega : 1 < 2)
  have htp : (t : Int) % 2 = 1 := by exact_mod_cast htpar
  have htpos : 0 < t := by omega
  have hback := even_run_change_backward hrun hne hchange
  have heven : ∀ i : Int, 0 ≤ i → i < 2 * m → i % 2 = 0 → f i = f 0 := by
    intro i hi hbound hpar
    exact even_run_color_between hrun hzero hi (by omega) (by omega)
  by_cases hleft : m < t
  · refine ⟨1, by omega, by omega, f ((t : Int) - 2 * m), ?_⟩
    intro i hi hbound
    by_cases hpar : i % 2 = 0
    · exact Or.inl (heven i (by omega) (by omega) hpar)
    · apply Or.inr
      exact even_run_color_between hrun hback (by omega) (by omega) (by omega)
  · refine ⟨t, htpos, by omega, f t, ?_⟩
    intro i hi hbound
    by_cases hpar : i % 2 = 0
    · exact Or.inl (heven i (by omega) (by omega) hpar)
    · apply Or.inr
      exact even_run_color_between hrun hchange (by omega) (by omega) (by omega)
theorem two_options_on_even_run {α : Type*} {m : Nat} {f : Int → α} {c : Nat → α}
    (hm : 0 < m) (hrun : EvenRunProperty m f) (hne : ∀ i : Int, f (i + 2 * m) ≠ f i)
    (hzero : ColorChange f 0)
    (hop : ∀ j : Nat, j < 2 * m → c j = f j ∨ c j = f ((j : Int) - 1)) :
    ∃ start : Nat, start + m ≤ 2 * m ∧ ∃ other : α,
      ∀ j : Nat, j < m → c (start + j) = f 0 ∨ c (start + j) = other := by
  obtain ⟨start, hstart, hfit, other, hcolors⟩ := even_run_two_color_interval hm hrun hne hzero
  refine ⟨start, hfit, other, ?_⟩
  intro j hj
  rcases hop (start + j) (by omega) with h | h
  · exact (hcolors (start + j : Nat) (by omega) (by omega)).imp
      (fun he => h.trans he) (fun he => h.trans he)
  · exact (hcolors ((start + j : Nat) - 1 : Int) (by omega) (by omega)).imp
      (fun he => h.trans he) (fun he => h.trans he)
theorem even_run_bad_pair_impossible {α : Type*} [DecidableEq α] {m r a : Nat}
    {f : Int → α} {c : Nat → α} (hm : 4 * r + 3 ≤ m)
    (hrun : EvenRunProperty m f) (hne : ∀ i : Int, f (i + 2 * m) ≠ f i)
    (hzero : ColorChange f 0) (hpar : ShortColorParity m r c)
    (hop : ∀ j : Nat, j < 2 * m → c j = f j ∨ c j = f ((j : Int) - 1))
    (ha : a + 1 < 2 * m) (hca : c a = f 0) (hcb : c (a + 1) = f 0) : False := by
  obtain ⟨start, hfit, other, hcolors⟩ := two_options_on_even_run (by omega) hrun hne hzero hop
  exact short_bicolor_obstruction hm hpar ha (f 0) other hca hcb hfit hcolors
theorem expected_agreement_of_two_options {α : Type*} [DecidableEq α]
    {m r initial len span : Nat} {f : Int → α} {c : Nat → α}
    (hm : 4 * r + 3 ≤ m) (hinitial : 2 * m ≤ initial) (hmargin : len + 2 * m ≤ span)
    (hrun : EvenRunProperty m f) (hne : ∀ i : Int, f (i + 2 * m) ≠ f i)
    (hclean : ∀ i : Nat, i < initial → c i = f i)
    (hop : ∀ i : Nat, i < span → c i = f i ∨ c i = f ((i : Int) - 1))
    (hpar : ∀ start : Nat, start + 2 * m ≤ span →
      ShortColorParity m r (fun j => c (start + j))) :
    ∀ i : Nat, i < len → c i = f i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hic : i < initial
    · exact hclean i hic
    by_contra hwrong
    have hi0 : 0 < i := by omega
    have hother : c i = f ((i : Int) - 1) := (hop i (by omega)).resolve_left hwrong
    have hpredcast : ((i - 1 : Nat) : Int) = (i : Int) - 1 := by omega
    have hprev : c (i - 1) = f ((i : Int) - 1) := by
      simpa only [hpredcast] using ih (i - 1) (by omega) (by omega)
    obtain ⟨t, htlo, hthi, htpar, htchange, htcolor⟩ := even_run_start_before hrun hne ((i : Int) - 1)
    have ht0 : 0 ≤ t := by omega
    let start := t.toNat
    have hstart : (start : Int) = t := Int.toNat_of_nonneg ht0
    have hstartle : start ≤ i - 1 := by omega
    have hfit : start + 2 * m ≤ span := by omega
    let a := i - 1 - start
    have hapos : start + a = i - 1 := by dsimp only [a]; omega
    have haplus : start + (a + 1) = i := by omega
    have hbound : a + 1 < 2 * m := by omega
    have hzero : ColorChange (fun j => f (t + j)) 0 := by
      apply (colorChange_shift f t 0).mpr
      simpa only [add_zero] using htchange
    have hshiftne : ∀ j : Int, f (t + (j + 2 * m)) ≠ f (t + j) := by
      intro j
      simpa only [add_assoc] using hne (t + j)
    have hoptions : ∀ j : Nat, j < 2 * m →
        c (start + j) = f (t + j) ∨ c (start + j) = f (t + ((j : Int) - 1)) := by
      intro j hj
      have h := hop (start + j) (by omega)
      simpa only [Nat.cast_add, hstart, add_sub_assoc] using h
    have hca : c (start + a) = f (t + 0) := by
      rw [hapos, add_zero]
      exact hprev.trans htcolor
    have hcb : c (start + (a + 1)) = f (t + 0) := by
      rw [haplus, add_zero]
      exact hother.trans htcolor
    exact even_run_bad_pair_impossible (a := a) (f := fun j => f (t + j))
      (c := fun j => c (start + j)) hm (evenRunProperty_shift hrun t) hshiftne hzero
      (hpar start hfit) hoptions hbound hca hcb
def HigherPrefixAgreement (k m r : Nat) : Prop :=
  ∀ c : ZMod ((24 * r + 12) * higherPeriod k m + 1) → Fin (k - 1),
    (badEdges (higherGraph k m (24 * r + 12)) c).ncard ≤ r →
    ∀ v : ZMod ((24 * r + 12) * higherPeriod k m + 1),
      (∀ j : Nat, j < 3 * higherPeriod k m →
        v + (j : ZMod ((24 * r + 12) * higherPeriod k m + 1)) ∉
          badVertices (higherGraph k m (24 * r + 12)) c) →
      ∀ i : Nat, i < (6 * r + 3) * higherPeriod k m →
        c (v + (i : ZMod ((24 * r + 12) * higherPeriod k m + 1))) =
          higherExpectedColor k m
            (fun j => c (v + (j : ZMod ((24 * r + 12) * higherPeriod k m + 1)))) i
theorem higher_clean_prefix_agreement_of_two_options {k m r : Nat}
    (hk : 6 ≤ k) (hm : 4 * r + 3 ≤ m)
    (c : ZMod ((24 * r + 12) * higherPeriod k m + 1) → Fin (k - 1))
    (hbad : (badEdges (higherGraph k m (24 * r + 12)) c).ncard ≤ r)
    (v : ZMod ((24 * r + 12) * higherPeriod k m + 1))
    (hclean : ∀ j : Nat, j < 3 * higherPeriod k m →
      v + (j : ZMod ((24 * r + 12) * higherPeriod k m + 1)) ∉
        badVertices (higherGraph k m (24 * r + 12)) c)
    (hop : ∀ i : Nat, i < ((24 * r + 12) / 2) * higherPeriod k m →
      c (v + (i : ZMod ((24 * r + 12) * higherPeriod k m + 1))) =
        higherExpectedColor k m
          (fun j => c (v + (j : ZMod ((24 * r + 12) * higherPeriod k m + 1)))) i ∨
      c (v + (i : ZMod ((24 * r + 12) * higherPeriod k m + 1))) =
        higherExpectedColor k m
          (fun j => c (v + (j : ZMod ((24 * r + 12) * higherPeriod k m + 1)))) (i - 1 : Nat)) :
    ∀ i : Nat, i < (6 * r + 3) * higherPeriod k m →
      c (v + (i : ZMod ((24 * r + 12) * higherPeriod k m + 1))) =
        higherExpectedColor k m
          (fun j => c (v + (j : ZMod ((24 * r + 12) * higherPeriod k m + 1)))) i := by
  let L := higherPeriod k m
  let q := 24 * r + 12
  let B := (6 * r + 3) * L
  let d : Nat → Fin (k - 1) := fun j => c (v + (j : ZMod (q * L + 1)))
  have hmpos : 0 < m := by omega
  have hq : 3 ≤ q := by dsimp only [q]; omega
  have hLpos : 0 < L := higherPeriod_pos (by omega) hmpos
  have hLlower : 4 * m ≤ L := higherPeriod_lower (by omega)
  have hQL : 3 * L ≤ q * L := Nat.mul_le_mul_right L hq
  have hlen : 3 * L ≤ q * L + 1 := by omega
  have hproper : HigherProperOn k m q d (3 * L) := higherProperOn_of_clean c v hlen hclean
  have hLB : L ≤ B := by
    have h := Nat.mul_le_mul_right L (by omega : 1 ≤ 6 * r + 3)
    simpa only [one_mul] using h
  have hhalf : (q / 2) * L = 2 * B := by
    have hdiv : q / 2 = 12 * r + 6 := by dsimp only [q]; omega
    rw [hdiv]
    dsimp only [B]
    ring
  change ∀ i : Nat, i < B → d i = higherExpectedColor k m d i
  apply expected_agreement_of_two_options (initial := 3 * L) (len := B) (span := 2 * B) hm
    (by omega) (by omega) (higher_expected_even_runs_all hk hmpos (by omega) hproper)
    (higherExpectedColor_ne_two_m (by omega) hmpos (by omega) hproper)
  · intro i hi
    exact (higherExpectedColor_agrees (by omega) hmpos (by omega) hproper hi).symm
  · intro i hi
    by_cases hi0 : i = 0
    · subst i
      left
      exact (higherExpectedColor_agrees (by omega) hmpos (by omega) hproper (by omega)).symm
    · have hi' : i < (q / 2) * L := by rw [hhalf]; exact hi
      have hpred : ((i - 1 : Nat) : Int) = (i : Int) - 1 := by omega
      simpa only [hpred] using hop i hi'
  · intro start _hfit
    have h := higher_shortColorParity (by omega : 2 * m ≤ q * L + 1) c hbad
      (v + (start : ZMod (q * L + 1)))
    simpa only [ShortColorParity, d, Nat.cast_add, add_assoc] using h
theorem higher_odd_prefix_agreement {k m r : Nat} (hk : 7 ≤ k) (hodd : k % 2 = 1)
    (hm : 4 * r + 3 ≤ m) : HigherPrefixAgreement k m r := by
  intro c hbad v hclean
  apply higher_clean_prefix_agreement_of_two_options (by omega) hm c hbad v hclean
  intro i hi
  exact higher_odd_clean_prefix_two_options (by omega) (by omega) (by omega) hodd c v hclean hi
theorem higherGraph_neg (k m q : Nat) (u v : ZMod (q * higherPeriod k m + 1)) :
    (higherGraph k m q).Adj (-u) (-v) ↔ (higherGraph k m q).Adj u v := by
  change ((-u ≠ -v) ∧ _) ↔ ((u ≠ v) ∧ _)
  have h₁ : -v - -u = u - v := by abel
  have h₂ : -u - -v = v - u := by abel
  simp only [h₁, h₂, ne_eq, neg_inj, or_comm]
theorem not_badVertices_of_map {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hadj : ∀ v w, G.Adj v w → H.Adj (f v) (f w)) {p : Nat}
    (c : W → Fin p) {v : V} (hv : f v ∉ badVertices H c) :
    v ∉ badVertices G (fun x => c (f x)) := by
  rintro ⟨w, hw, he⟩
  exact hv ⟨f w, hadj v w hw, he⟩
theorem higher_badEdges_neg_le {k m q p : Nat}
    (c : ZMod (q * higherPeriod k m + 1) → Fin p) :
    (badEdges (higherGraph k m q) (fun x => c (-x))).ncard ≤
      (badEdges (higherGraph k m q) c).ncard := by
  apply badEdges_le_of_injective_map (higherGraph k m q) (higherGraph k m q)
    (fun x => -x) neg_injective
  intro v w h
  exact (higherGraph_neg k m q v w).mpr h
theorem higher_local_propagation_of_prefix {k m r : Nat} (hk : 5 ≤ k) (hm : 0 < m)
    (hprefix : HigherPrefixAgreement k m r) : HigherLocalPropagation k m r := by
  intro c hbad v a hafit hclean
  let L := higherPeriod k m
  let q := 24 * r + 12
  let N := q * L + 1
  let B := (6 * r + 3) * L
  let b := a + 3 * L - 1
  let z : ZMod N := v + (b : ZMod N)
  let d : ZMod N → Fin (k - 1) := fun x => c (-x)
  have hL : 0 < L := higherPeriod_pos hk hm
  have hb : b < B := by dsimp only [b, B, L]; omega
  have hbL : L ≤ b := by dsimp only [b]; omega
  have hdbad : (badEdges (higherGraph k m q) d).ncard ≤ r :=
    (higher_badEdges_neg_le c).trans hbad
  have hdclean : ∀ j : Nat, j < 3 * L →
      -z + (j : ZMod N) ∉ badVertices (higherGraph k m q) d := by
    intro j hj
    apply not_badVertices_of_map (higherGraph k m q) (higherGraph k m q) (fun x => -x)
      (fun x y h => (higherGraph_neg k m q x y).mpr h) c
    have hbj : b = j + (a + (3 * L - 1 - j)) := by dsimp only [b]; omega
    have he : -(-z + (j : ZMod N)) = v + ((a + (3 * L - 1 - j) : Nat) : ZMod N) := by
      dsimp only [z]
      rw [hbj, Nat.cast_add]
      ring
    rw [he]
    exact hclean (3 * L - 1 - j) (by omega)
  have hagree := hprefix d hdbad (-z) hdclean
  have hright := hagree b hb
  have hleft := hagree (b - L) (by omega)
  have heright : d (-z + (b : ZMod N)) = c v := by
    dsimp only [d, z]
    congr 1
    ring
  have heleft : d (-z + ((b - L : Nat) : ZMod N)) = c (v + (L : ZMod N)) := by
    dsimp only [d, z]
    rw [Nat.cast_sub hbL]
    congr 1
    ring
  rw [heright] at hright
  rw [heleft] at hleft
  have hperiod : higherExpectedColor k m (fun j => d (-z + (j : ZMod N))) (b - L : Nat) =
      higherExpectedColor k m (fun j => d (-z + (j : ZMod N))) b := by
    simp only [higherExpectedColor_of_nat]
    exact congrArg (fun j : Nat => d (-z + (j : ZMod N))) (Nat.mod_eq_sub_mod hbL).symm
  exact hleft.trans (hperiod.trans hright.symm)

universe uOdd
def PairedRingAdjacent (n : Nat) (a b : Fin n × Fin 2) : Prop :=
  a ≠ b ∧ Nat.dist a.1.val b.1.val ≠ n / 2 ∧ Nat.dist a.1.val b.1.val ≠ n / 2 + 1
theorem paired_ring_three_have_edge {n : Nat} (hn : 5 ≤ n) (a b c : Fin n × Fin 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    PairedRingAdjacent n a b ∨ PairedRingAdjacent n a c ∨ PairedRingAdjacent n b c := by
  by_contra hnot
  have h₁ : Nat.dist a.1.val b.1.val = n / 2 ∨ Nat.dist a.1.val b.1.val = n / 2 + 1 := by
    by_contra h
    push Not at h
    exact hnot (Or.inl ⟨hab, h.1, h.2⟩)
  have h₂ : Nat.dist a.1.val c.1.val = n / 2 ∨ Nat.dist a.1.val c.1.val = n / 2 + 1 := by
    by_contra h
    push Not at h
    exact hnot (Or.inr (Or.inl ⟨hac, h.1, h.2⟩))
  have h₃ : Nat.dist b.1.val c.1.val = n / 2 ∨ Nat.dist b.1.val c.1.val = n / 2 + 1 := by
    by_contra h
    push Not at h
    exact hnot (Or.inr (Or.inr ⟨hbc, h.1, h.2⟩))
  simp only [Nat.dist] at h₁ h₂ h₃
  omega
theorem paired_ring_color_class_card_le_two {n : Nat} (hn : 5 ≤ n)
    {α : Type*} [DecidableEq α] (f : Fin n × Fin 2 → α)
    (hf : ∀ a b, PairedRingAdjacent n a b → f a ≠ f b) (color : α) :
    (Finset.univ.filter (fun a => f a = color)).card ≤ 2 := by
  by_contra hnot
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp
    (show 2 < (Finset.univ.filter (fun a => f a = color)).card by omega)
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  have hc' := (Finset.mem_filter.mp hc).2
  rcases paired_ring_three_have_edge hn a b c hab hac hbc with h | h | h
  · exact hf a b h (ha'.trans hb'.symm)
  · exact hf a c h (ha'.trans hc'.symm)
  · exact hf b c h (hb'.trans hc'.symm)
theorem paired_ring_color_class_card {n : Nat} (hn : 5 ≤ n)
    (f : Fin n × Fin 2 → Fin n)
    (hf : ∀ a b, PairedRingAdjacent n a b → f a ≠ f b) (color : Fin n) :
    (Finset.univ.filter (fun a => f a = color)).card = 2 := by
  apply finite_fibers_eq_of_le f 2 (by simp)
  exact paired_ring_color_class_card_le_two hn f hf
theorem paired_ring_middle_adjacent {n : Nat} (hn : 5 ≤ n) {a b : Fin n × Fin 2}
    (hab : a ≠ b) (ha : a.1.val = n / 2 ∨ a.1.val = n / 2 + 1)
    (hb : b.1.val = n / 2 ∨ b.1.val = n / 2 + 1) : PairedRingAdjacent n a b := by
  refine ⟨hab, ?_, ?_⟩ <;> simp only [Nat.dist] <;> omega
theorem paired_ring_color_at_base {n : Nat} (hn : 5 ≤ n)
    (f : Fin n × Fin 2 → Fin n)
    (hf : ∀ a b, PairedRingAdjacent n a b → f a ≠ f b) (color : Fin n)
    (hexcluded : ∀ a : Fin n × Fin 2, a.1.val ≠ 0 → a.1.val ≠ n / 2 →
      a.1.val ≠ n / 2 + 1 → f a ≠ color) :
    ∃ a : Fin n × Fin 2, a.1.val = 0 ∧ f a = color := by
  have hcard := paired_ring_color_class_card hn f hf color
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
    (show 1 < (Finset.univ.filter (fun a => f a = color)).card by omega)
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  by_cases ha0 : a.1.val = 0
  · exact ⟨a, ha0, ha'⟩
  by_cases hb0 : b.1.val = 0
  · exact ⟨b, hb0, hb'⟩
  have hamid : a.1.val = n / 2 ∨ a.1.val = n / 2 + 1 := by
    by_contra h
    push Not at h
    exact hexcluded a ha0 h.1 h.2 ha'
  have hbmid : b.1.val = n / 2 ∨ b.1.val = n / 2 + 1 := by
    by_contra h
    push Not at h
    exact hexcluded b hb0 h.1 h.2 hb'
  exact False.elim (hf a b (paired_ring_middle_adjacent hn hab hamid hbmid) (ha'.trans hb'.symm))
def higherRingIndex {n : Nat} (m : Nat) (a : Fin n × Fin 2) : Nat := 2 * m * a.1.val + a.2.val

theorem higherRingIndex_row_mono {n m : Nat} (hm : 0 < m) {a b : Fin n × Fin 2}
    (hab : a.1.val < b.1.val) : higherRingIndex m a < higherRingIndex m b := by
  have hmul := Nat.mul_le_mul_left (2 * m) (by omega : a.1.val + 1 ≤ b.1.val)
  have ha := a.2.isLt
  have hb := b.2.isLt
  dsimp only [higherRingIndex]
  nlinarith
theorem higherRingIndex_injective {n m : Nat} (hm : 0 < m) :
    Function.Injective (higherRingIndex (n := n) m) := by
  intro a b he
  have hr : a.1.val = b.1.val := by
    rcases lt_trichotomy a.1.val b.1.val with h | h | h
    · have := higherRingIndex_row_mono hm h
      omega
    · exact h
    · have := higherRingIndex_row_mono hm h
      omega
  apply Prod.ext (Fin.ext hr)
  apply Fin.ext
  dsimp only [higherRingIndex] at he
  rw [hr] at he
  omega
theorem higherRingIndex_lt_period {k m : Nat} (hk : 6 ≤ k) (hm : 0 < m)
    (heven : k % 2 ≠ 1) (a : Fin (k - 1) × Fin 2) : higherRingIndex m a < higherPeriod k m := by
  have ha := a.1.isLt
  have hb := a.2.isLt
  have hmul := Nat.mul_le_mul_left (2 * m) (by omega : a.1.val ≤ k - 2)
  have hperiod : higherPeriod k m = 2 * m * (k - 2) + 2 * m := by
    simp only [higherPeriod, heven, if_false]
    have hpred : k - 1 = (k - 2) + 1 := by omega
    rw [hpred]
    ring
  rw [hperiod]
  dsimp only [higherRingIndex]
  nlinarith
theorem higher_even_row_gap_distance {k m q a d : Nat} (hk : 6 ≤ k) (_hm : 0 < m)
    (hq : 2 ≤ q) (heven : k % 2 ≠ 1) (ha : 1 ≤ a) (hak : a < k - 1)
    (ha₀ : a ≠ (k - 1) / 2) (ha₁ : a ≠ (k - 1) / 2 + 1)
    (hdlo : 2 * m * a ≤ d + 1) (hdhi : d ≤ 2 * m * a + 1) : HigherDistance k m q d := by
  by_cases hlow : a < (k - 1) / 2
  · have hmullo := Nat.mul_le_mul_left (2 * m) ha
    have hlo : 2 * m ≤ d + 1 := by nlinarith
    have hmulhi := Nat.mul_le_mul_right m (by omega : 2 * a ≤ k - 4)
    have hhi : d ≤ (k - 4) * m + 2 := by nlinarith
    by_cases hs : d < 2 * m
    · exact Or.inl ⟨by omega, hs, by omega⟩
    · apply higher_first_band_distance hq (by omega)
      simpa only [higherFirstBandUpper, heven, if_false] using hhi
  · have hmullo := Nat.mul_le_mul_right m (by omega : k + 2 ≤ 2 * a)
    have hlo' : (k + 2) * m ≤ d + 1 := by nlinarith
    have hlo : (k + 2) * m - 1 ≤ d := by omega
    have hmulhi := Nat.mul_le_mul_right m (by omega : 2 * a ≤ 2 * k - 4)
    have hhi : d ≤ (2 * k - 4) * m + 1 := by nlinarith
    refine Or.inr (Or.inr ⟨heven, 0, by omega, ?_, ?_⟩)
    · simpa only [zero_mul, zero_add] using hlo
    · simpa only [zero_mul, zero_add] using hhi
theorem higher_ring_pair_distance {k m q : Nat} (hk : 6 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (heven : k % 2 ≠ 1) {a b : Fin (k - 1) × Fin 2}
    (hab : PairedRingAdjacent (k - 1) a b) (hlt : higherRingIndex m a < higherRingIndex m b) :
    HigherDistance k m q (higherRingIndex m b - higherRingIndex m a) := by
  have hrow : a.1.val ≤ b.1.val := by
    by_contra h
    have hrev := higherRingIndex_row_mono hm (show b.1.val < a.1.val by omega)
    omega
  have ha := a.2.isLt
  have hb := b.2.isLt
  by_cases hr : a.1.val = b.1.val
  · have hd : higherRingIndex m b - higherRingIndex m a = 1 := by
      dsimp only [higherRingIndex] at hlt ⊢
      rw [hr] at hlt ⊢
      omega
    rw [hd]
    exact Or.inl ⟨by omega, by omega, by omega⟩
  · let d := higherRingIndex m b - higherRingIndex m a
    let t := b.1.val - a.1.val
    have hrows : a.1.val + t = b.1.val := by dsimp only [t]; omega
    have hrowmul := congrArg (fun x : Nat => 2 * m * x) hrows
    have hdiff : d + higherRingIndex m a = higherRingIndex m b := Nat.sub_add_cancel (Nat.le_of_lt hlt)
    have hd : d + a.2.val = 2 * m * t + b.2.val := by
      dsimp only [higherRingIndex] at hdiff
      nlinarith only [hdiff, hrowmul]
    have hdist : Nat.dist a.1.val b.1.val = t := by simp only [Nat.dist]; dsimp only [t]; omega
    apply higher_even_row_gap_distance (a := t) (d := d) hk hm hq heven (by omega)
      (by have := b.1.isLt; omega)
      (by simpa only [hdist] using hab.2.1) (by simpa only [hdist] using hab.2.2)
    · nlinarith
    · nlinarith
theorem higher_ring_pair_proper {k m q : Nat} (hk : 6 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (heven : k % 2 ≠ 1) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (higherPeriod k m)) (a b : Fin (k - 1) × Fin 2)
    (hab : PairedRingAdjacent (k - 1) a b) : c (higherRingIndex m a) ≠ c (higherRingIndex m b) := by
  rcases lt_trichotomy (higherRingIndex m a) (higherRingIndex m b) with h | h | h
  · exact hc _ _ h (higherRingIndex_lt_period hk hm heven b)
      (higher_ring_pair_distance hk hm hq heven hab h)
  · exact False.elim (hab.1 (higherRingIndex_injective hm h))
  · have hba : PairedRingAdjacent (k - 1) b a := by
      exact ⟨hab.1.symm, by simpa only [Nat.dist_comm] using hab.2.1,
        by simpa only [Nat.dist_comm] using hab.2.2⟩
    exact (hc _ _ h (higherRingIndex_lt_period hk hm heven a)
      (higher_ring_pair_distance hk hm hq heven hba h)).symm
theorem higherDistance_add_period_of_lt {k m q d b : Nat} (_hk : 5 ≤ k) (hm : 0 < m)
    (hd : HigherDistance k m q d) (hbig : 2 * m ≤ d) (hsmall : d < higherPeriod k m)
    (hb : b < q / 2) : HigherDistance k m q (b * higherPeriod k m + d) := by
  rcases hd with hd | ⟨a, ha, hlo, hhi⟩ | ⟨heven, a, ha, hlo, hhi⟩
  · omega
  · have ha0 : a = 0 := by
      by_contra h
      have hmul := Nat.mul_le_mul_right (higherPeriod k m) (by omega : 1 ≤ a)
      omega
    subst a
    simp only [zero_mul, zero_add] at hlo hhi
    exact Or.inr (Or.inl ⟨b, hb, by omega, by omega⟩)
  · have hpos : 1 ≤ (k + 2) * m := by nlinarith
    have ha0 : a = 0 := by
      by_contra h
      have hmul := Nat.mul_le_mul_right (higherPeriod k m) (by omega : 1 ≤ a)
      omega
    subst a
    simp only [zero_mul, zero_add] at hlo hhi
    exact Or.inr (Or.inr ⟨heven, b, hb, by omega, by omega⟩)
theorem higher_even_two_options_sequence {k m q : Nat} (hk : 6 ≤ k) (hm : 0 < m)
    (hq : 2 ≤ q) (heven : k % 2 ≠ 1) {c : Nat → Fin (k - 1)}
    (hc : HigherProperOn k m q c (3 * higherPeriod k m))
    (hcross : ∀ j i : Nat, j < 3 * higherPeriod k m → i < (q / 2) * higherPeriod k m →
      j < i → HigherDistance k m q (i - j) → c j ≠ c i)
    {i : Nat} (hi : i < (q / 2) * higherPeriod k m) :
    c i = higherExpectedColor k m c i ∨ c i = higherExpectedColor k m c (i - 1 : Nat) := by
  let L := higherPeriod k m
  have hL : 0 < L := higherPeriod_pos (by omega) hm
  by_cases hclean : i < 3 * L
  · exact Or.inl (higherExpectedColor_agrees (by omega) hm hq hc hclean).symm
  let i₀ := L + i % L
  let b := i / L - 1
  have hmod : i % L < L := Nat.mod_lt _ hL
  have hi₀lo : L ≤ i₀ := by omega
  have hi₀hi : i₀ < 2 * L := by omega
  have hdiv : 1 ≤ i / L := (Nat.le_div_iff_mul_le hL).mpr (by omega)
  have hsum : b * L + i₀ = i := by
    have hd := Nat.mod_add_div i L
    have hb : b + 1 = i / L := by omega
    dsimp only [i₀]
    nlinarith only [hd, hb]
  have hbq : b < q / 2 := by
    have hd : i / L < q / 2 := (Nat.div_lt_iff_lt_mul hL).mpr hi
    omega
  have hr : HigherProperOn k m q (fun j => c (i₀ - j)) L :=
    higherProperOn_reverse hc (by omega) (by omega)
  let φ : Fin (k - 1) × Fin 2 → Fin (k - 1) := fun a => c (i₀ - higherRingIndex m a)
  have hφ : ∀ a b, PairedRingAdjacent (k - 1) a b → φ a ≠ φ b :=
    higher_ring_pair_proper hk hm hq heven hr
  have hexcluded : ∀ a : Fin (k - 1) × Fin 2, a.1.val ≠ 0 → a.1.val ≠ (k - 1) / 2 →
      a.1.val ≠ (k - 1) / 2 + 1 → φ a ≠ c i := by
    intro a ha0 ha₀ ha₁
    have ha := a.2.isLt
    have hindex : 2 * m ≤ higherRingIndex m a := by
      have hmul := Nat.mul_le_mul_left (2 * m) (by omega : 1 ≤ a.1.val)
      dsimp only [higherRingIndex]
      nlinarith
    have hindexlt : higherRingIndex m a < L := higherRingIndex_lt_period hk hm heven a
    have hd : HigherDistance k m q (higherRingIndex m a) :=
      higher_even_row_gap_distance (a := a.1.val) hk hm hq heven (by omega) a.1.isLt ha₀ ha₁
        (by dsimp only [higherRingIndex]; omega) (by dsimp only [higherRingIndex]; omega)
    have hshift := higherDistance_add_period_of_lt (by omega) hm hd hindex hindexlt hbq
    have hdiff : i - (i₀ - higherRingIndex m a) = b * L + higherRingIndex m a := by omega
    apply hcross (i₀ - higherRingIndex m a) i (by omega) hi (by omega)
    rwa [hdiff]
  obtain ⟨a, ha0, ha⟩ := paired_ring_color_at_base (by omega : 5 ≤ k - 1) φ hφ (c i) hexcluded
  dsimp only [φ, higherRingIndex] at ha
  rw [ha0] at ha
  simp only [mul_zero, zero_add] at ha
  have he₀ : higherExpectedColor k m c i = higherExpectedColor k m c i₀ := by
    simp only [higherExpectedColor_of_nat]
    change c (i % L) = c (i₀ % L)
    rw [← hsum, Nat.mul_add_mod_self_right]
  have he₁ : higherExpectedColor k m c (i - 1 : Nat) =
      higherExpectedColor k m c (i₀ - 1 : Nat) := by
    simp only [higherExpectedColor_of_nat]
    change c ((i - 1) % L) = c ((i₀ - 1) % L)
    rw [← hsum, Nat.add_sub_assoc (by omega : 1 ≤ i₀), Nat.mul_add_mod_self_right]
  have hab : a.2.val = 0 ∨ a.2.val = 1 := by have := a.2.isLt; omega
  rcases hab with hab | hab
  · left
    rw [hab, Nat.sub_zero] at ha
    rw [he₀, higherExpectedColor_agrees (by omega) hm hq hc (by omega)]
    exact ha.symm
  · right
    rw [hab] at ha
    rw [he₁, higherExpectedColor_agrees (by omega) hm hq hc (by omega)]
    exact ha.symm
theorem higher_even_clean_prefix_two_options {k m q : Nat} (hk : 6 ≤ k) (hm : 0 < m)
    (hq : 3 ≤ q) (heven : k % 2 ≠ 1)
    (c : ZMod (q * higherPeriod k m + 1) → Fin (k - 1))
    (v : ZMod (q * higherPeriod k m + 1))
    (hclean : ∀ j : Nat, j < 3 * higherPeriod k m →
      v + (j : ZMod (q * higherPeriod k m + 1)) ∉ badVertices (higherGraph k m q) c)
    {i : Nat} (hi : i < (q / 2) * higherPeriod k m) :
    c (v + (i : ZMod (q * higherPeriod k m + 1))) =
      higherExpectedColor k m (fun j => c (v + (j : ZMod (q * higherPeriod k m + 1)))) i ∨
    c (v + (i : ZMod (q * higherPeriod k m + 1))) =
      higherExpectedColor k m (fun j => c (v + (j : ZMod (q * higherPeriod k m + 1)))) (i - 1 : Nat) := by
  have hlen : 3 * higherPeriod k m ≤ q * higherPeriod k m + 1 :=
    (Nat.mul_le_mul_right (higherPeriod k m) hq).trans (Nat.le_succ _)
  apply higher_even_two_options_sequence hk hm (by omega) heven
    (higherProperOn_of_clean c v hlen hclean) ?_ hi
  intro j i hj hi hji hd
  have hhalf : (q / 2) * higherPeriod k m ≤ q * higherPeriod k m :=
    Nat.mul_le_mul_right (higherPeriod k m) (Nat.div_le_self q 2)
  exact edge_proper_at_unaffected_vertex (higherGraph k m q) c (hclean j hj)
    (higher_adj_nat_indices hji (by omega) hd v)
theorem higher_even_prefix_agreement {k m r : Nat} (hk : 6 ≤ k) (heven : k % 2 ≠ 1)
    (hm : 4 * r + 3 ≤ m) : HigherPrefixAgreement k m r := by
  intro c hbad v hclean
  apply higher_clean_prefix_agreement_of_two_options hk hm c hbad v hclean
  intro i hi
  exact higher_even_clean_prefix_two_options hk (by omega) (by omega) heven c v hclean hi
theorem higher_prefix_agreement {k m r : Nat} (hk : 6 ≤ k) (hm : 4 * r + 3 ≤ m) :
    HigherPrefixAgreement k m r := by
  by_cases hodd : k % 2 = 1
  · exact higher_odd_prefix_agreement (by omega) hodd hm
  · exact higher_even_prefix_agreement hk hodd hm

theorem higher_ge_six_local_propagation {k m r : Nat} (hk : 6 ≤ k) (hm : 4 * r + 3 ≤ m) :
    HigherLocalPropagation k m r := by
  exact higher_local_propagation_of_prefix (by omega) (by omega) (higher_prefix_agreement hk hm)
theorem higher_ge_six_erdos944 {k r : Nat} (hk : 6 ≤ k) :
    Erdos944.SimpleGraph.IsErdos944 (higherGraph k (18 * r + 3) (24 * r + 12)) k r := by
  exact higher_erdos944_of_local_propagation (by omega) (by omega)
    (higher_ge_six_local_propagation hk (by omega))

universe uSix






universe uFive uAll

end Erdos944Proof


theorem OMA.solution : OMA.R_Erdos944_erdos_944_R1_H1_R1.H1 := by
  intro k hk r _
  have h6 : 6 ≤ k := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    omega
  refine ⟨_, _, ?_, Erdos944Proof.higher_ge_six_erdos944 (r := r) h6⟩
  infer_instance
