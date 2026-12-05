import OMAStatements.S_mo_126139
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open OMA.S_mo_126139
open scoped BigOperators ENNReal Topology
open Filter MeasureTheory

namespace OMA.LocalConcentration
noncomputable section
open Classical

private def ballFin {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (r : ℕ) :
    Finset V := Finset.univ.filter (· ∈ closedBall G v r)

private theorem walk_of_mem_ball {V : Type*} {G : SimpleGraph V} {v u : V} {r : ℕ}
    (h : u ∈ closedBall G v r) : ∃ p : G.Walk v u, p.length ≤ r := by
  have hle : G.edist v u ≤ (r : ℕ∞) := h
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_of_lt (hle.trans_lt (ENat.natCast_lt_top r)))
  exact ⟨p, by exact_mod_cast hp.trans_le hle⟩

private theorem mem_ball_of_walk {V : Type*} {G : SimpleGraph V} {v u : V}
    (p : G.Walk v u) {r : ℕ} (h : p.length ≤ r) : u ∈ closedBall G v r :=
  p.edist_le.trans (by exact_mod_cast h)

private theorem card_ball {V : Type*} [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (hD : ∀ v, G.degree v ≤ D) (r : ℕ) (v : V) :
    (ballFin G v r).card ≤ (D + 1) ^ r := by
  induction r generalizing v with
  | zero =>
    have : ballFin G v 0 = {v} := by
      ext u
      simp [ballFin, closedBall, nonpos_iff_eq_zero, eq_comm (a := u) (b := v)]
    simp [this]
  | succ r ih =>
    let S := insert v (G.neighborFinset v)
    have hS : S.card ≤ D + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hD v) 1)
    have hsub : ballFin G v (r + 1) ⊆ S.biUnion (fun w => ballFin G w r) := by
      intro u hu
      obtain ⟨p, hp⟩ := walk_of_mem_ball (Finset.mem_filter.mp hu).2
      cases p with
      | nil =>
        exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_insert_self _ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [closedBall]⟩⟩
      | cons e q =>
        exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_insert_of_mem (G.mem_neighborFinset _ _ |>.2 e),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_ball_of_walk q (by simpa using hp)⟩⟩
    calc
      _ ≤ (S.biUnion (fun w => ballFin G w r)).card := Finset.card_le_card hsub
      _ ≤ ∑ w ∈ S, (ballFin G w r).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ S, (D + 1) ^ r := Finset.sum_le_sum fun w _ => ih w
      _ ≤ (D + 1) ^ (r + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, pow_succ']
        exact Nat.mul_le_mul_right _ hS

private theorem transfer_walk {V : Type*} {G H : SimpleGraph V} {s t : V}
    (p : G.Walk s t)
    (h : ∀ u ∈ p.support, ∀ v ∈ p.support, G.Adj u v → H.Adj u v) :
    ∃ q : H.Walk s t, q.length = p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons s u t e p ih =>
    have he : H.Adj s u :=
      h s (by simp) u (by simp [p.start_mem_support]) e
    obtain ⟨q, hq⟩ := ih (fun a ha b hb h' => h a (by simp [ha]) b (by simp [hb]) h')
    exact ⟨.cons he q, by simp [hq]⟩

private theorem ball_subset_of_adj {V : Type*} {G H : SimpleGraph V} {v : V} {r : ℕ}
    (h : ∀ u ∈ closedBall G v r, ∀ w ∈ closedBall G v r, G.Adj u w → H.Adj u w) :
    closedBall G v r ⊆ closedBall H v r := by
  intro u hu
  obtain ⟨p, hp⟩ := walk_of_mem_ball hu
  have hs : ∀ w ∈ p.support, w ∈ closedBall G v r :=
    fun w hw => mem_ball_of_walk (p.takeUntil w hw) ((p.length_takeUntil_le_length hw).trans hp)
  obtain ⟨q, hq⟩ := transfer_walk p (fun a ha b hb hab => h a (hs a ha) b (hs b hb) hab)
  exact mem_ball_of_walk q (hq ▸ hp)

private theorem matches_congr {V W : Type*} {G H : SimpleGraph V} {v : V} {r : ℕ}
    {T : SimpleGraph W} {o : W} (hball : closedBall G v r = closedBall H v r)
    (hadj : ∀ u ∈ closedBall G v r, ∀ w ∈ closedBall G v r, G.Adj u w ↔ H.Adj u w) :
    matchesTree G v r T o ↔ matchesTree H v r T o := by
  let e : G.induce (closedBall G v r) ≃g H.induce (closedBall H v r) :=
    { toEquiv := Equiv.subtypeEquivRight fun u => by rw [hball]
      map_rel_iff' := fun {a b} => (hadj a a.property b b.property).symm }
  have he : e ⟨v, by simp [closedBall]⟩ = ⟨v, by simp [closedBall]⟩ := rfl
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨e.symm.trans f, ?_⟩
    change f (e.symm ⟨v, _⟩) = o
    rw [← he, RelIso.symm_apply_apply, hf]
  · rintro ⟨f, hf⟩
    refine ⟨e.trans f, ?_⟩
    change f (e ⟨v, _⟩) = o
    rw [he, hf]

private def good {n : ℕ} (D : ℕ) (x : Configuration n) : Prop :=
  ∀ v, (graph x).degree v ≤ D

private def rowDist {n : ℕ} (x y : Configuration n) : ℝ :=
  ∑ i : Fin n, if x i = y i then (0 : ℝ) else 1

private theorem rowDist_nonneg {n : ℕ} (x y : Configuration n) : 0 ≤ rowDist x y := by
  unfold rowDist
  exact Finset.sum_nonneg fun i _ => by split <;> norm_num

private theorem rowDist_triangle {n : ℕ} (x y z : Configuration n) :
    rowDist x z ≤ rowDist x y + rowDist y z := by
  unfold rowDist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with hxz hxy hyz <;> simp_all

private theorem rowDist_le_one {n : ℕ} {x y : Configuration n} {i : Fin n}
    (h : ∀ j, j ≠ i → x j = y j) : rowDist x y ≤ 1 := by
  unfold rowDist
  rw [Finset.sum_eq_single i]
  · split <;> norm_num
  · intro j _ hj
    simp [h j hj]
  · simp

private theorem graph_adj_congr {n : ℕ} {x y : Configuration n} {u v : Fin n}
    (hu : x u = y u) (hv : x v = y v) : (graph x).Adj u v ↔ (graph y).Adj u v := by
  simp [graph, hu, hv]

private theorem proportion_range {W : Type*} {n : ℕ} (x : Configuration n) (r : ℕ)
    (T : SimpleGraph W) (o : W) :
    0 ≤ proportion x r T o ∧ proportion x r T o ≤ 1 := by
  unfold proportion
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => by split <;> norm_num) (by positivity)
  · exact div_le_one_of_le₀ (by
      calc
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split <;> norm_num
        _ = _ := by simp) (by positivity)

/-- A row change can only affect roots near a changed row vertex in one of the two graphs. -/
private theorem proportion_bound {W : Type*} {n D r : ℕ} {T : SimpleGraph W}
    {o : W} {x y : Configuration n} (hx : good D x) (hy : good D y) :
    |proportion x r T o - proportion y r T o| ≤
      (2 * ((D + 1 : ℕ) : ℝ) ^ r / (n : ℝ)) * rowDist x y := by
  classical
  let X := graph x
  let Y := graph y
  let S := Finset.univ.filter fun i => x i ≠ y i
  let bad := S.biUnion fun i => ballFin X i r ∪ ballFin Y i r
  have hcount : bad.card ≤ S.card * (2 * (D + 1) ^ r) := by
    calc
      _ ≤ ∑ i ∈ S, (ballFin X i r ∪ ballFin Y i r).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ S, 2 * (D + 1) ^ r := by
        apply Finset.sum_le_sum
        intro i _
        rw [two_mul]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add
          (card_ball X D hx r i) (card_ball Y D hy r i))
      _ = _ := by simp
  have hagree (v : Fin n) (hv : v ∉ bad) :
      matchesTree X v r T o ↔ matchesTree Y v r T o := by
    have ex (u : Fin n) (hu : u ∈ closedBall X v r) : x u = y u := by
      by_contra! h
      apply hv
      exact Finset.mem_biUnion.mpr ⟨u, by simp [S, h], Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.edist_comm).trans_le hu⟩)⟩
    have ey (u : Fin n) (hu : u ∈ closedBall Y v r) : x u = y u := by
      by_contra! h
      apply hv
      exact Finset.mem_biUnion.mpr ⟨u, by simp [S, h], Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.edist_comm).trans_le hu⟩)⟩
    have ax u hu w hw := graph_adj_congr (ex u hu) (ex w hw)
    have ay u hu w hw := graph_adj_congr (ey u hu) (ey w hw)
    exact matches_congr (Set.Subset.antisymm (ball_subset_of_adj fun u hu w hw => (ax u hu w hw).1)
      (ball_subset_of_adj fun u hu w hw => (ay u hu w hw).2)) ax
  have hdist : rowDist x y = (S.card : ℝ) := by
    simp only [rowDist, S, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
      Nat.cast_one]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : x i = y i <;> simp [h]
  have hsum :
      |∑ v : Fin n, ((if matchesTree X v r T o then (1 : ℝ) else 0) -
        (if matchesTree Y v r T o then (1 : ℝ) else 0))| ≤ (bad.card : ℝ) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun v => v ∈ bad)]
    have hzero : ∑ v ∈ (Finset.univ.filter fun v => v ∉ bad),
        |(if matchesTree X v r T o then (1 : ℝ) else 0) -
          (if matchesTree Y v r T o then (1 : ℝ) else 0)| = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      simp [(hagree v (Finset.mem_filter.mp hv).2)]
    rw [hzero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    apply Finset.sum_le_sum
    intro v _
    split <;> split <;> norm_num
  unfold proportion
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
    ← Finset.sum_sub_distrib, hdist]
  calc
    _ ≤ (bad.card : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ ≤ ↑(S.card * (2 * (D + 1) ^ r)) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcount) (Nat.cast_nonneg _)
    _ = _ := by push_cast; ring

private theorem zero_good (n D : ℕ) : good D (fun _ _ => false : Configuration n) := by
  have h : graph (fun _ _ => false : Configuration n) = ⊥ := by
    ext a b
    simp [graph]
  intro v
  simp [h]

/-- Extend the bounded-degree statistic to all configurations and keep it in `[0, 1]`. -/
private def extension {W : Type*} {n : ℕ} (D r : ℕ) (T : SimpleGraph W) (o : W)
    (x : Configuration n) : ℝ :=
  min 1 ((Finset.univ.filter (good D)).inf' ⟨fun _ _ => false, by simp [zero_good]⟩
    fun y => proportion y r T o + (2 * ((D + 1 : ℕ) : ℝ) ^ r / (n : ℝ)) * rowDist x y)

private theorem extension_range {W : Type*} {n : ℕ} (D r : ℕ) (T : SimpleGraph W) (o : W)
    (x : Configuration n) : 0 ≤ extension D r T o x ∧ extension D r T o x ≤ 1 := by
  constructor
  · apply le_min (by norm_num)
    exact Finset.le_inf' _ _ fun y _ => add_nonneg (proportion_range y r T o).1
      (mul_nonneg (by positivity) (rowDist_nonneg x y))
  · exact min_le_left _ _

private theorem extension_eq {W : Type*} {n D r : ℕ} {T : SimpleGraph W}
    {o : W} {x : Configuration n} (hx : good D x) :
    extension D r T o x = proportion x r T o := by
  unfold extension
  apply le_antisymm
  · refine (min_le_right _ _).trans ?_
    have := Finset.inf'_le (f := fun y => proportion y r T o +
        (2 * ((D + 1 : ℕ) : ℝ) ^ r / (n : ℝ)) * rowDist x y)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
    simpa [rowDist] using this
  · apply le_min (proportion_range x r T o).2
    apply Finset.le_inf'
    intro y hy
    have h := (le_abs_self _).trans (proportion_bound (r := r) (T := T) (o := o) hx (Finset.mem_filter.mp hy).2)
    linarith

private theorem extension_lip {W : Type*} {n D r : ℕ} {T : SimpleGraph W}
    {o : W} {x y : Configuration n} {i : Fin n} (hi : ∀ j, j ≠ i → x j = y j) :
    |extension D r T o x - extension D r T o y| ≤
      2 * ((D + 1 : ℕ) : ℝ) ^ r / (n : ℝ) := by
  let L := 2 * ((D + 1 : ℕ) : ℝ) ^ r / (n : ℝ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have step (a b : Configuration n) (hab : rowDist a b ≤ 1) :
      extension D r T o a ≤ extension D r T o b + L := by
    unfold extension
    rw [← min_add_add_right]
    apply le_min
    · exact (min_le_left _ _).trans (by linarith)
    · obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ.filter (good D))
        ⟨fun _ _ => false, by simp [zero_good]⟩
        (fun z => proportion z r T o + L * rowDist b z)
      rw [he]
      refine (min_le_right _ _).trans ((Finset.inf'_le _ hz).trans ?_)
      have h := mul_le_mul_of_nonneg_left
        ((rowDist_triangle a b z).trans (add_le_add hab le_rfl)) hL
      linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := step y x (rowDist_le_one fun j hj => (hi j hj).symm)
    linarith
  · have := step x y (rowDist_le_one hi)
    linarith


private def avg {A : Type*} [Fintype A] (w f : A → ℝ) : ℝ :=
  ∑ a, w a * f a

private theorem avg_mono {A : Type*} [Fintype A] {w f g : A → ℝ}
    (hw : ∀ a, 0 ≤ w a) (h : ∀ a, f a ≤ g a) : avg w f ≤ avg w g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hw a)

private theorem avg_const {A : Type*} [Fintype A] {w : A → ℝ}
    (hw : ∑ a, w a = 1) (k : ℝ) : avg w (fun _ => k) = k := by
  simp [avg, ← Finset.sum_mul, hw]

private theorem avg_add {A : Type*} [Fintype A] (w f g : A → ℝ) :
    avg w (fun a => f a + g a) = avg w f + avg w g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

private theorem avg_sub {A : Type*} [Fintype A] (w f g : A → ℝ) :
    avg w (fun a => f a - g a) = avg w f - avg w g := by
  simp [avg, mul_sub, Finset.sum_sub_distrib]

private theorem avg_smul {A : Type*} [Fintype A] (w f : A → ℝ) (k : ℝ) :
    avg w (fun a => k * f a) = k * avg w f := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _

private theorem avg_abs {A : Type*} [Fintype A] {w : A → ℝ}
    (hw : ∀ a, 0 ≤ w a) (f : A → ℝ) : |avg w f| ≤ avg w (fun a => |f a|) := by
  unfold avg
  simpa only [abs_mul, abs_of_nonneg (hw _)] using Finset.abs_sum_le_sum_abs
    (fun a => w a * f a) Finset.univ

private def weight {ι : Type*} [Fintype ι] {A : ι → Type*}
    (w : (i : ι) → A i → ℝ) (x : ∀ i, A i) : ℝ := ∏ i, w i (x i)

private theorem weight_nonneg {ι : Type*} [Fintype ι] {A : ι → Type*}
    {w : (i : ι) → A i → ℝ} (hw : ∀ i a, 0 ≤ w i a) (x : ∀ i, A i) : 0 ≤ weight w x :=
  Finset.prod_nonneg fun i _ => hw i (x i)

private theorem weight_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    {w : (i : ι) → A i → ℝ} (hw : ∀ i, ∑ a, w i a = 1) :
    ∑ x, weight w x = 1 := by
  change (∑ x : (i : ι) → A i, ∏ i, w i (x i)) = 1
  rw [← Fintype.prod_sum]
  simp [hw]

private theorem avg_split {m : ℕ} {A : Fin (m + 1) → Type*} [∀ i, Fintype (A i)]
    (w : (i : Fin (m + 1)) → A i → ℝ) (f : (∀ i, A i) → ℝ)
    (i : Fin (m + 1)) :
    avg (weight w) f =
      avg (weight (fun j => w (i.succAbove j))) (fun y =>
        avg (w i) (fun a => f (i.insertNth a y))) := by
  unfold avg
  rw [← Fintype.sum_equiv (Fin.insertNthEquiv A i) (fun a =>
      weight w ((Fin.insertNthEquiv A i) a) * f ((Fin.insertNthEquiv A i) a)) _ (fun _ => rfl),
    Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change weight w (i.insertNth a y) * f (i.insertNth a y) = _
  simp only [weight]
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

/-- Average out one coordinate at a time. Each centered increment has conditional mean zero. -/
private theorem moment_bound (m : ℕ) {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (w : (i : Fin m) → A i → ℝ) (f : (∀ i, A i) → ℝ) (L : ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hs : ∀ i, ∑ a, w i a = 1) (hL : 0 ≤ L)
    (hlip : ∀ (i : Fin m) (x y : ∀ i, A i), (∀ j, j ≠ i → x j = y j) →
      |f x - f y| ≤ L) :
    avg (weight w) (fun x => (f x - avg (weight w) f)^2) ≤ (m : ℝ) * L^2 ∧
    avg (weight w) (fun x => (f x - avg (weight w) f)^4) ≤ 4 * (m : ℝ)^2 * L^4 := by
  induction m with
  | zero =>
    have h (x : ∀ i, A i) : avg (weight w) f = f x := by
      have : f = fun _ => f x := funext fun y => congrArg f (Subsingleton.elim y x)
      conv_lhs => rw [this]
      exact avg_const (weight_sum hs) _
    have hz (x : ∀ i, A i) : f x - avg (weight w) f = 0 := sub_eq_zero.mpr (h x).symm
    simp only [hz, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0)]
    simp [avg]
  | succ m ih =>
    let i : Fin (m + 1) := 0
    let w' := fun j => w (i.succAbove j)
    let F := fun y => avg (w i) (fun a => f (i.insertNth a y))
    have hf : avg (weight w) f = avg (weight w') F := avg_split _ _ _
    have hs' : ∑ a, weight w' a = 1 := weight_sum (w := w') fun j => hs (i.succAbove j)
    have hw' : ∀ y, 0 ≤ weight w' y := weight_nonneg (w := w') fun j => hw (i.succAbove j)
    have hF : ∀ j y z, (∀ k, k ≠ j → y k = z k) → |F y - F z| ≤ L := by
      intro j y z hj
      change |avg (w i) _ - avg (w i) _| ≤ L
      rw [← avg_sub]
      refine (avg_abs (hw i) _).trans ((avg_mono (hw i) ?_).trans_eq (avg_const (hs i) L))
      intro a
      apply hlip (i.succAbove j)
      intro k hk
      rcases i.eq_self_or_eq_succAbove k with h | ⟨l, h⟩
      · subst k
        simp
      · subst k
        simp only [Fin.insertNth_apply_succAbove]
        exact hj l (fun e => hk (congrArg _ e))
    obtain ⟨h2, h4⟩ := ih w' F (fun j => hw (i.succAbove j))
      (fun j => hs (i.succAbove j)) hF
    let C := avg (weight w') F
    have diff_bound (y : ∀ j, A (i.succAbove j)) (a : A i) :
        |f (i.insertNth a y) - F y| ≤ L := by
      change |_ - avg (w i) _| ≤ L
      rw [← avg_const (hs i) (f (i.insertNth a y)), ← avg_sub]
      refine (avg_abs (hw i) _).trans ((avg_mono (hw i) ?_).trans_eq (avg_const (hs i) L))
      intro b
      apply hlip i
      intro k hk
      rcases i.eq_self_or_eq_succAbove k with h | ⟨l, h⟩
      · exact (hk h).elim
      · subst k
        simp
    have step (y : ∀ j, A (i.succAbove j)) :
        avg (w i) (fun a => (f (i.insertNth a y) - C)^2) ≤ (F y - C)^2 + L^2 ∧
        avg (w i) (fun a => (f (i.insertNth a y) - C)^4) ≤
          (F y - C)^4 + 8 * L^2 * (F y - C)^2 + 3 * L^4 := by
      let z := F y - C
      let b := fun a => f (i.insertNth a y) - F y
      have hb : avg (w i) b = 0 := by
        dsimp [b]
        rw [avg_sub, avg_const (hs i), sub_self]
      have hcenter (k t : ℝ) : avg (w i) (fun a => k + t * b a) = k := by
        rw [avg_add, avg_const (hs i), avg_smul, hb, mul_zero, add_zero]
      have e (a : A i) : f (i.insertNth a y) - C = z + b a := by dsimp [z, b]; ring
      have hb2 (a : A i) : (b a)^2 ≤ L^2 := by
        simpa [sq_abs, abs_of_nonneg hL] using
          (pow_le_pow_left₀ (abs_nonneg (b a)) (diff_bound y a) 2)
      constructor
      · refine (avg_mono (hw i) (g := fun a => (z^2 + L^2) + (2*z)*b a) ?_).trans_eq
          (hcenter _ _)
        intro a
        rw [e]
        nlinarith only [hb2 a]
      · refine (avg_mono (hw i) (g := fun a => (z^4 + 8*L^2*z^2 + 3*L^4) + (4*z^3)*b a)
          ?_).trans_eq (hcenter _ _)
        intro a
        rw [e]
        have h4' : (b a)^4 ≤ L^4 := by
          calc
            _ = ((b a)^2)^2 := by ring
            _ ≤ (L^2)^2 := pow_le_pow_left₀ (sq_nonneg _) (hb2 a) 2
            _ = _ := by ring
        nlinarith only [h4', mul_nonneg (sq_nonneg (b a)) (sq_nonneg (z - b a)),
          mul_nonneg (sq_nonneg z) (sub_nonneg.mpr (hb2 a))]
    rw [hf]
    constructor
    · rw [avg_split _ _ i]
      refine (avg_mono hw' fun y => (step y).1).trans ?_
      rw [avg_add, avg_const hs']
      push_cast
      linarith
    · rw [avg_split _ _ i]
      refine (avg_mono hw' fun y => (step y).2).trans ?_
      rw [avg_add, avg_add, avg_smul, avg_const hs']
      push_cast
      have h := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 8 * L^2 by positivity)
      nlinarith only [h4, h, pow_nonneg hL 4]


private def rowWeight {n : ℕ} (p : ℝ) (i : Fin n) (a : Row n i) : ℝ :=
  ∏ j : Fin i.val, edgeWeight p (a j)

private theorem edgeWeight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (b : Bool) :
    0 ≤ edgeWeight p b := by
  cases b <;> simp [edgeWeight, hp, sub_nonneg.mpr hp']

private theorem rowWeight_nonneg {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (i : Fin n) (a : Row n i) : 0 ≤ rowWeight p i a :=
  Finset.prod_nonneg fun j _ => edgeWeight_nonneg hp hp' (a j)

private theorem rowWeight_sum {n : ℕ} (p : ℝ) (i : Fin n) : ∑ a, rowWeight p i a = 1 := by
  simp only [rowWeight, ← Fintype.prod_sum]
  have h : (∑ b : Bool, edgeWeight p b) = 1 := by simp [edgeWeight]
  simp only [h, Finset.prod_const_one]

private theorem avg_edges {n : ℕ} (p : ℝ)
    (f : (i : Fin n) → Fin i.val → Bool → ℝ) :
    avg (weight (rowWeight p))
      (fun x => ∏ i : Fin n, ∏ j : Fin i.val, f i j (x i j)) =
      ∏ i : Fin n, ∏ j : Fin i.val, ∑ b : Bool, edgeWeight p b * f i j b := by
  simp only [avg, weight, rowWeight, ← Finset.prod_mul_distrib]
  simp only [Fintype.prod_sum]

private abbrev Edge (n : ℕ) := Σ i : Fin n, Fin i.val

private def incident {n : ℕ} (v : Fin n) (e : Edge n) : Prop :=
  e.1 = v ∨ e.2.val = v.val

private def other {n : ℕ} (v : Fin n) (e : Edge n) : Fin n :=
  if e.1 = v then ⟨e.2.val, e.2.isLt.trans e.1.isLt⟩ else e.1

private theorem other_ne {n : ℕ} {v : Fin n} (e : Edge n) : other v e ≠ v := by
  intro h
  unfold other at h
  split at h
  · have hh := congrArg Fin.val h
    have hh' := e.2.isLt
    rename_i he
    have hval := congrArg (fun u : Fin n => u.val) he
    change e.2.val = v.val at hh
    omega
  · contradiction

private theorem other_inj {n : ℕ} {v : Fin n} {e f : Edge n}
    (he : incident v e) (hf : incident v f) (h : other v e = other v f) : e = f := by
  rcases e with ⟨i,j⟩
  rcases f with ⟨k,l⟩
  have hj := j.isLt
  have hl := l.isLt
  simp only [incident, other] at he hf h
  split_ifs at h with hi hk hk
  · subst i
    subst k
    exact congrArg (fun a : Fin v.val => (⟨v,a⟩ : Edge n))
      (Fin.ext (congrArg (fun u : Fin n => u.val) h))
  · have hval := congrArg Fin.val h
    rcases hf with h' | h'
    · contradiction
    · change j.val = k.val at hval
      subst i
      omega
  · have hval := congrArg Fin.val h
    rcases he with h' | h'
    · contradiction
    · change i.val = l.val at hval
      subst k
      omega
  · subst k
    rcases he with h' | h' <;> rcases hf with h'' | h'' <;> try contradiction
    exact congrArg (fun a : Fin i.val => (⟨i,a⟩ : Edge n)) (Fin.ext (h'.trans h''.symm))

private theorem other_surj {n : ℕ} {v u : Fin n} (hu : u ≠ v) :
    ∃ e, incident v e ∧ other v e = u := by
  rcases lt_or_gt_of_ne hu with h | h
  · exact ⟨⟨v, ⟨u.val,h⟩⟩, Or.inl rfl, by simp [other]⟩
  · exact ⟨⟨u, ⟨v.val,h⟩⟩, Or.inr rfl, by simp [other, hu]⟩

private theorem prod_incidence {n : ℕ} {M : Type*} [CommMonoid M]
    (v : Fin n) (f : Edge n → M) (g : Fin n → M)
    (h : ∀ e, incident v e → f e = g (other v e)) :
    ∏ e : Edge n, (if incident v e then f e else 1) =
      ∏ u : Fin n, (if u ≠ v then g u else 1) := by
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  apply Finset.prod_bij (fun e _ => other v e)
  · exact fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, other_ne e⟩
  · exact fun e he e' he' h' => other_inj (Finset.mem_filter.mp he).2
      (Finset.mem_filter.mp he').2 h'
  · intro u hu
    obtain ⟨e, he, rfl⟩ := other_surj (Finset.mem_filter.mp hu).2
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
  · exact fun e he => h e (Finset.mem_filter.mp he).2

private theorem toggle_adj {n : ℕ} (x : Configuration n) (v : Fin n) (e : Edge n)
    (h : incident v e) : (graph x).Adj v (other v e) ↔ x e.1 e.2 = true := by
  rcases e with ⟨i,j⟩
  rcases h with h | h
  · change i = v at h
    subst i
    have hlt : (⟨j.val, j.isLt.trans v.isLt⟩ : Fin n) < v := j.isLt
    simp [other, graph, hlt, not_lt_of_ge hlt.le]
  · by_cases hi : i = v
    · subst i
      have hj := j.isLt
      change j.val = v.val at h
      omega
    · have hlt : v < i := by
        change v.val < i.val
        change j.val = v.val at h
        exact h ▸ j.isLt
      simp only [other, hi, if_false, graph, hlt, dif_pos]
      change x i ⟨v.val, hlt⟩ = true ↔ x i j = true
      rw [show (⟨v.val, hlt⟩ : Fin i.val) = j by exact Fin.ext h.symm]

private theorem degree_prod {n : ℕ} (x : Configuration n) (v : Fin n) :
    (2 : ℝ) ^ (graph x).degree v =
      ∏ i : Fin n, ∏ j : Fin i.val, (if incident v (⟨i,j⟩ : Edge n) ∧ x i j = true
        then (2 : ℝ) else 1) := by
  rw [← Fintype.prod_sigma']
  calc
    _ = ∏ u : Fin n, (if (graph x).Adj v u then (2 : ℝ) else 1) := by
      rw [← Finset.prod_filter, Finset.prod_const]
      congr 1
      have : (graph x).neighborFinset v = Finset.univ.filter ((graph x).Adj v) := by
        ext u
        simp
      rw [SimpleGraph.degree, this]
    _ = ∏ u : Fin n, (if u ≠ v then (if (graph x).Adj v u then (2 : ℝ) else 1) else 1) := by
      apply Finset.prod_congr rfl
      intro u _
      by_cases h : u = v <;> simp [h]
    _ = _ := by
      rw [← prod_incidence v (fun e => if x e.1 e.2 = true then (2 : ℝ) else 1)
        (fun u => if (graph x).Adj v u then (2 : ℝ) else 1)
        (fun e h => by
          by_cases hb : x e.1 e.2 = true <;> simp [toggle_adj x v e h, hb])]
      apply Finset.prod_congr rfl
      intro e _
      by_cases h : incident v e <;> by_cases hb : x e.1 e.2 = true <;> simp [h, hb]

/-- The product law bounds the expectation of two raised to the degree of a fixed vertex. -/
private theorem degree_mgf {n : ℕ} (p : ℝ) (hp : 0 ≤ p) (v : Fin n) :
    avg (weight (rowWeight p)) (fun x => (2 : ℝ) ^ (graph x).degree v) ≤
      Real.exp ((n : ℝ) * p) := by
  simp only [degree_prod]
  rw [avg_edges p (fun i j b => if incident v (⟨i,j⟩ : Edge n) ∧ b = true then 2 else 1)]
  have hsum (i : Fin n) (j : Fin i.val) :
      (∑ b : Bool, edgeWeight p b * if incident v (⟨i,j⟩ : Edge n) ∧ b = true
        then (2 : ℝ) else 1) = if incident v (⟨i,j⟩ : Edge n) then 1 + p else 1 := by
    by_cases h : incident v (⟨i,j⟩ : Edge n)
    · simp [edgeWeight, h]; ring
    · simp [edgeWeight, h]
  simp only [hsum]
  rw [← Fintype.prod_sigma', prod_incidence v (fun _ => 1 + p) (fun _ => 1 + p)
    (fun _ _ => rfl)]
  calc
    _ ≤ ∏ _u : Fin n, (1 + p) := by
      apply Finset.prod_le_prod
      · intro u _
        split <;> linarith
      · intro u _
        split <;> linarith
    _ = (1 + p) ^ n := by simp
    _ ≤ (Real.exp p) ^ n :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp p]) _
    _ = _ := by rw [← Real.exp_nat_mul]


private theorem avg_sum {A B : Type*} [Fintype A] [Fintype B] (w : A → ℝ)
    (f : B → A → ℝ) : avg w (fun a => ∑ b, f b a) = ∑ b, avg w (f b) := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_comm

private theorem integral_eq_avg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (X : Ω → Configuration n)
    (hX : Measurable X) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hμ : ∀ x, μ {ω | X ω = x} = ENNReal.ofReal (weight (rowWeight p) x))
    (f : Configuration n → ℝ) :
    (∫ ω, f (X ω) ∂μ) = avg (weight (rowWeight p)) f := by
  have hm : AEStronglyMeasurable f (μ.map X) := (measurable_of_finite f).aestronglyMeasurable
  have hf : Integrable f (μ.map X) := by
    refine Integrable.of_bound hm (∑ x, ‖f x‖) ?_
    exact Eventually.of_forall fun x => Finset.single_le_sum
      (fun a _ => norm_nonneg (f a)) (Finset.mem_univ x)
  rw [← integral_map hX.aemeasurable hm, integral_fintype hf]
  apply Finset.sum_congr rfl
  intro x _
  rw [smul_eq_mul, measureReal_def, Measure.map_apply hX (measurableSet_singleton x)]
  change (μ {ω | X ω = x}).toReal * f x = _
  rw [hμ, ENNReal.toReal_ofReal (weight_nonneg (rowWeight_nonneg hp hp') x)]

private def eventIndicator {A : Type*} (P : A → Prop) (x : A) : ℝ :=
  @ite ℝ (P x) (Classical.propDecidable (P x)) 1 0

private theorem measure_eq_avg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (X : Ω → Configuration n)
    (hX : Measurable X) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hμ : ∀ x, μ {ω | X ω = x} = ENNReal.ofReal (weight (rowWeight p) x))
    (P : Configuration n → Prop) :
    μ.real {ω | P (X ω)} = avg (weight (rowWeight p)) (eventIndicator P) := by
  have hmeas : MeasurableSet {ω | P (X ω)} := hX (Set.toFinite {x | P x}).measurableSet
  rw [← integral_indicator_one (μ := μ) hmeas]
  simpa only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, eventIndicator] using
    integral_eq_avg μ X hX hp hp' hμ (eventIndicator P)

private theorem degree_tail {n : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (D : ℕ) :
    avg (weight (rowWeight (n := n) p)) (eventIndicator (fun x => ¬ good D x)) ≤
      (n : ℝ) * Real.exp ((n : ℝ) * p) / (2 : ℝ)^D := by
  let m := weight (rowWeight (n := n) p)
  have hm : ∀ x, 0 ≤ m x := weight_nonneg (rowWeight_nonneg hp hp')
  have hbound (x : Configuration n) :
      eventIndicator (fun y => ¬ good D y) x ≤
        ((2 : ℝ)^D)⁻¹ * ∑ v : Fin n, (2 : ℝ) ^ (graph x).degree v := by
    by_cases h : good D x
    · rw [eventIndicator, if_neg (not_not.mpr h)]
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) _))
        (Finset.sum_nonneg fun _ _ => pow_nonneg (by norm_num) _)
    · obtain ⟨v, hv⟩ : ∃ v, D < (graph x).degree v := by simpa [good, not_le] using h
      have hpow : (2 : ℝ)^D ≤ (2 : ℝ)^(graph x).degree v :=
        pow_le_pow_right₀ (by norm_num) hv.le
      have hsum : (2 : ℝ)^D ≤ ∑ v : Fin n, (2 : ℝ)^(graph x).degree v :=
        hpow.trans (Finset.single_le_sum (f := fun u => (2 : ℝ)^(graph x).degree u)
          (fun _ _ => by positivity) (Finset.mem_univ v))
      rw [eventIndicator, if_pos h]
      rwa [← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
  refine (avg_mono hm hbound).trans ?_
  rw [avg_smul, avg_sum]
  calc
    _ ≤ ((2 : ℝ)^D)⁻¹ * ∑ _v : Fin n, Real.exp ((n : ℝ) * p) := by
      gcongr with v
      exact degree_mgf p hp v
    _ = _ := by simp [div_eq_mul_inv]; ring

private theorem fourth_tail {A : Type*} [Fintype A] {w : A → ℝ} (hw : ∀ a, 0 ≤ w a)
    (f : A → ℝ) (t : ℝ) (ht : 0 < t) :
    avg w (eventIndicator (fun a => t ≤ |f a - avg w f|)) ≤
      (t^4)⁻¹ * avg w (fun a => (f a - avg w f)^4) := by
  rw [← avg_smul]
  apply avg_mono hw
  intro a
  unfold eventIndicator
  split_ifs with ha
  · have hh := pow_le_pow_left₀ ht.le ha 4
    rw [show |f a - avg w f| ^ 4 = (f a - avg w f)^4 by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]] at hh
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
    exact hh
  · positivity

/-- This slowly growing degree cutoff gives summable bounds for both exceptional events. -/
private def cutoffExponent (r : ℕ) : ℕ := 8 * (r + 1)
private def cutoff (r n : ℕ) : ℕ := Nat.nthRoot (cutoffExponent r) n

private theorem cutoff_pos (r : ℕ) {n : ℕ} (hn : 0 < n) : 1 ≤ cutoff r n :=
  (Nat.le_nthRoot_iff (by simp [cutoffExponent])).2 (by simpa using (show 1 ≤ n by omega))

private theorem cutoff_tendsto (r : ℕ) : Tendsto (cutoff r) atTop atTop := by
  apply tendsto_atTop.2
  intro d
  filter_upwards [eventually_ge_atTop (d^cutoffExponent r)] with n hn
  exact (Nat.le_nthRoot_iff (by simp [cutoffExponent])).2 hn

private theorem cutoff_tail (r : ℕ) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * Real.exp c / (2 : ℝ)^(cutoff r n) ≤
      2 * Real.exp c * (n : ℝ)^(-2 : ℝ) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hscale : Tendsto (fun n : ℕ => (↑(cutoff r n) : ℝ) + 1) atTop atTop :=
    Filter.tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp (cutoff_tendsto r))
  have hexp := (isLittleO_pow_exp_pos_mul_atTop (cutoffExponent r * 3) hlog).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hscale.eventually hexp, eventually_gt_atTop (0 : ℕ)] with n he hn
  let D := cutoff r n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (n : ℝ) ≤ ((D : ℝ) + 1)^cutoffExponent r := by
    exact_mod_cast (Nat.lt_pow_nthRoot_add_one (by simp [cutoffExponent]) n).le
  have hex : Real.exp (Real.log 2 * ((D : ℝ) + 1)) = 2 * (2 : ℝ)^D := by
    rw [mul_comm, ← Nat.cast_succ, Real.exp_nat_mul, Real.exp_log (by norm_num), pow_succ']
  have hpow : (n : ℝ)^3 ≤ 2 * (2 : ℝ)^D := by
    calc
      _ ≤ (((D : ℝ) + 1)^cutoffExponent r)^3 := pow_le_pow_left₀ hn'.le hp 3
      _ = ((D : ℝ) + 1)^(cutoffExponent r * 3) := by rw [pow_mul]
      _ ≤ Real.exp (Real.log 2 * ((D : ℝ) + 1)) := by
        simpa [D, Asymptotics.IsBigOWith, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ ↑(cutoff r n) + 1 by positivity),
          abs_of_pos (Real.exp_pos _)] using he
      _ = _ := hex
  calc
    _ ≤ (n : ℝ) * Real.exp c / ((n : ℝ)^3 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = _ := by
      rw [Real.rpow_neg hn'.le]
      norm_num [Real.rpow_natCast]
      field_simp

private theorem cutoff_moment (r : ℕ) {n : ℕ} (hn : 0 < n) :
    4 * (n : ℝ)^2 * (2 * ((cutoff r n + 1 : ℕ) : ℝ)^r / (n : ℝ))^4 ≤
      64 * (2 : ℝ)^(4*r) * (n : ℝ)^(-3/2 : ℝ) := by
  let D := cutoff r n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : 1 ≤ D := cutoff_pos r hn
  have hpow : D^(8*r) ≤ n :=
    (Nat.pow_le_pow_right (by omega) (by simp [cutoffExponent, Nat.mul_add])).trans
      (Nat.pow_nthRoot_le (.inl (by simp [cutoffExponent])))
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hsq : (((D : ℝ)^(4*r))^2) ≤ (n : ℝ) := by
    rw [← pow_mul, show 4*r*2 = 8*r by omega]
    exact_mod_cast hpow
  have hs : (D : ℝ)^(4*r) ≤ Real.sqrt (n : ℝ) :=
    (Real.le_sqrt (by positivity) hn'.le).2 hsq
  have h4 : ((D : ℝ) + 1)^(4*r) ≤ (2 : ℝ)^(4*r) * Real.sqrt (n : ℝ) := by
    calc
      _ ≤ (2 * (D : ℝ))^(4*r) := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = (2 : ℝ)^(4*r) * (D : ℝ)^(4*r) := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have hratio : Real.sqrt (n : ℝ) / (n : ℝ)^2 = (n : ℝ)^(-3/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub_natCast hn'.ne']
    norm_num
  change 4 * (n : ℝ)^2 * (2 * ((D + 1 : ℕ) : ℝ)^r / (n : ℝ))^4 ≤ _
  calc
    _ = 64 * ((D : ℝ) + 1)^(4*r) / (n : ℝ)^2 := by
      push_cast
      rw [show 4*r = r*4 by omega, pow_mul]
      field_simp
      ring
    _ ≤ 64 * ((2 : ℝ)^(4*r) * Real.sqrt (n : ℝ)) / (n : ℝ)^2 := by
      gcongr
    _ = _ := by rw [← hratio]; ring

private theorem ae_eventually_of_summable_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : ℕ → Set Ω} {g : ℕ → ℝ}
    (hg : Summable g) (hS : ∀ᶠ n in atTop, μ.real (S n) ≤ g n) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ S n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hS
  have hs : Summable (fun n => μ.real (S n)) := by
    apply (summable_nat_add_iff N).1
    exact Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
      (fun n => hN (n + N) (by omega)) ((summable_nat_add_iff N).2 hg)
  apply ae_eventually_notMem
  have he (n : ℕ) : μ (S n) = ENNReal.ofReal (μ.real (S n)) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  simp only [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun n => μ.real (S n)) (fun _ => ENNReal.toReal_nonneg) hs]
  exact ENNReal.ofReal_ne_top


end
end OMA.LocalConcentration

open OMA.LocalConcentration

theorem OMA.solution : type_of% @OMA.S_mo_126139.main := by
  classical
  intro Ω W _ _ μ _ c hc r T o _ _ X hX hμ
  let p := edgeProbability c
  let m (n : ℕ) := weight (rowWeight (n := n) (p n))
  let F (n : ℕ) (x : Configuration n) := proportion x r T o
  let E (n : ℕ) := extension (n := n) (cutoff r n) r T o
  let Bad (n : ℕ) : Set Ω := {ω | ¬ good (cutoff r n) (X n ω)}
  let t (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let Dev (k n : ℕ) : Set Ω := {ω | t k ≤ |E n (X n ω) - avg (m n) (E n)|}
  have hp (n : ℕ) : 0 ≤ p n := le_min (by norm_num) (div_nonneg hc (by positivity))
  have hp' (n : ℕ) : p n ≤ 1 := min_le_left _ _
  have hm (n : ℕ) : ∀ x, 0 ≤ m n x := weight_nonneg (rowWeight_nonneg (hp n) (hp' n))
  have law (n : ℕ) (x : Configuration n) :
      μ {ω | X n ω = x} = ENNReal.ofReal (m n x) := hμ n x
  have bad_bound : ∀ᶠ n in atTop, μ.real (Bad n) ≤
      2 * Real.exp c * (n : ℝ)^(-2 : ℝ) := by
    filter_upwards [cutoff_tail r c, eventually_gt_atTop (0 : ℕ)] with n hb hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hnp : (n : ℝ) * p n ≤ c := by
      have hnp' : p n ≤ c / (n : ℝ) := min_le_right _ _
      calc
        _ ≤ (n : ℝ) * (c / (n : ℝ)) := mul_le_mul_of_nonneg_left hnp' hn'.le
        _ = c := by field_simp
    change μ.real {ω | ¬ good (cutoff r n) (X n ω)} ≤ _
    rw [measure_eq_avg μ (X n) (hX n) (hp n) (hp' n) (law n)
      (fun x => ¬ good (cutoff r n) x)]
    refine (degree_tail (n := n) (p n) (hp n) (hp' n) (cutoff r n)).trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hnp) hn'.le) (by positivity)).trans hb
  have bad_summable : Summable (fun n : ℕ => 2 * Real.exp c * (n : ℝ)^(-2 : ℝ)) :=
    ((Real.summable_nat_rpow).2 (by norm_num)).mul_left _
  have hbad := ae_eventually_of_summable_bound μ bad_summable bad_bound
  have hdev : ∀ᵐ ω ∂μ, ∀ k, ∀ᶠ n in atTop, ω ∉ Dev k n := by
    refine ae_all_iff.2 fun k => ae_eventually_of_summable_bound μ
      (g := fun n => ((t k)^4)⁻¹ * (64 * (2 : ℝ)^(4*r)) * (n : ℝ)^(-3/2 : ℝ))
      (((Real.summable_nat_rpow).2 (by norm_num)).mul_left _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    let L := 2 * ((cutoff r n + 1 : ℕ) : ℝ)^r / (n : ℝ)
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have ht : 0 < t k := by dsimp [t]; positivity
    have hl : ∀ (i : Fin n) (x y : Configuration n), (∀ j, j ≠ i → x j = y j) →
        |E n x - E n y| ≤ L := fun _ _ _ hi => extension_lip hi
    have moment := (moment_bound n (rowWeight (p n)) (E n) L
      (rowWeight_nonneg (hp n) (hp' n)) (rowWeight_sum (p n)) hL hl).2
    change μ.real {ω | t k ≤ |E n (X n ω) - avg (m n) (E n)|} ≤ _
    rw [measure_eq_avg μ (X n) (hX n) (hp n) (hp' n) (law n)
      (fun x => t k ≤ |E n x - avg (m n) (E n)|)]
    refine (fourth_tail (hm n) (E n) (t k) ht).trans ?_
    calc
      _ ≤ ((t k)^4)⁻¹ * (4 * (n : ℝ)^2 * L^4) :=
        mul_le_mul_of_nonneg_left moment (by positivity)
      _ ≤ ((t k)^4)⁻¹ * (64 * (2 : ℝ)^(4*r) * (n : ℝ)^(-3/2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (cutoff_moment r hn) (by positivity)
      _ = _ := by ring
  have hmeans : Tendsto (fun n => avg (m n) (F n) - avg (m n) (E n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hlt : ∀ᶠ n : ℕ in atTop, 2 * Real.exp c * (n : ℝ)^(-2 : ℝ) < ε :=
      (tendsto_order.1 bad_summable.tendsto_atTop_zero).2 _ hε
    filter_upwards [bad_bound, hlt] with n hb hε'
    rw [Real.dist_eq, sub_zero, ← avg_sub]
    refine (avg_abs (hm n) _).trans_lt ?_
    have hcompare (x : Configuration n) :
        |F n x - E n x| ≤ eventIndicator (fun y => ¬ good (cutoff r n) y) x := by
      by_cases hx : good (cutoff r n) x
      · have he : E n x = F n x := extension_eq hx
        simp [eventIndicator, he, hx]
      · obtain ⟨hf₀, hf₁⟩ := proportion_range x r T o
        obtain ⟨he₀, he₁⟩ := extension_range (cutoff r n) r T o x
        change 0 ≤ F n x at hf₀
        change F n x ≤ 1 at hf₁
        change 0 ≤ E n x at he₀
        change E n x ≤ 1 at he₁
        rw [eventIndicator, if_pos hx]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    apply (avg_mono (hm n) hcompare).trans_lt
    have heq : μ.real (Bad n) = avg (m n) (eventIndicator (fun x => ¬ good (cutoff r n) x)) :=
      measure_eq_avg μ (X n) (hX n) (hp n) (hp' n) (law n)
        (fun x => ¬ good (cutoff r n) x)
    rw [← heq]
    exact hb.trans_lt hε'
  filter_upwards [hbad, hdev] with ω hω hω'
  have hpoint : Tendsto (fun n => F n (X n ω) - avg (m n) (E n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [hω, hω' k] with n hn hk'
    have he : E n (X n ω) = F n (X n ω) := extension_eq (not_not.mp hn)
    rw [Real.dist_eq, sub_zero, ← he]
    exact (lt_of_not_ge hk').trans hk
  have hend : Tendsto (fun n => |(F n (X n ω) - avg (m n) (E n)) -
      (avg (m n) (F n) - avg (m n) (E n))|) atTop (𝓝 0) := by
    simpa using (hpoint.sub hmeans).abs
  convert hend using 1
  funext n
  rw [integral_eq_avg μ (X n) (hX n) (hp n) (hp' n) (law n) (F n)]
  congr 1
  change F n (X n ω) - avg (m n) (F n) = _
  ring
