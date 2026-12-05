import OMAReductions.R_opg_3_flow_conjecture_R2
import Mathlib

section RedScope
/-!
# 6-edge-connected multigraphs: 3-flows through modulo 3 orientations

Credit: @mht77

The step `opg-3-flow-conjecture.R2.H1` (every 6-edge-connected multigraph has a nowhere-zero
3-flow) is split along the classical route through modulo 3 orientations.

An orientation is a map `o : E → Bool`: the edge `e` runs from `tail e` to `head e` when `o e`
is true and from `head e` to `tail e` otherwise. It is a modulo 3 orientation when, at every
vertex, the number of edges leaving it is congruent modulo 3 to the number of edges entering it
(a loop is counted once on each side).

* `H1`: a multigraph with a modulo 3 orientation has a nowhere-zero 3-flow;
* `H2`: every 6-edge-connected multigraph has a modulo 3 orientation.

Literature. Both are known theorems; this is a formalization, not new mathematics. `H1` is the
case k = 3 of Tutte's theorem that a multigraph with a nowhere-zero flow with values in the
integers modulo k has a nowhere-zero integer k-flow (R. Diestel, Graph Theory, Theorem 6.3.3,
attributed there to Tutte 1950; Wu, Ye, Zang and Zhang cite the equivalence with modulo 3
orientations from W. T. Tutte, On the imbedding of linear graphs in surfaces, Proc. London Math.
Soc. 51 (1949) 474-483). `H2` is the main result of L. M. Lovász, C. Thomassen, Y. Wu and C.-Q. Zhang,
Nowhere-zero 3-flows and modulo k-orientations, J. Combin. Theory Ser. B 103 (2013) 587-598.
-/

namespace OMA.R_opg_3_flow_conjecture_R2_H1_R1

open OMA.S_opg_3_flow_conjecture

/-- Tutte: a modulo 3 orientation yields a nowhere-zero 3-flow. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    (∃ o : E → Bool, ∀ v : V,
      (Finset.univ.filter (fun e => (if o e then tail e else head e) = v)).card ≡
        (Finset.univ.filter (fun e => (if o e then head e else tail e) = v)).card [MOD 3]) →
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f

/-- Lovász, Thomassen, Wu and Zhang: a 6-edge-connected multigraph has a modulo 3 orientation. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    EdgeConnected tail head 6 →
    ∃ o : E → Bool, ∀ v : V,
      (Finset.univ.filter (fun e => (if o e then tail e else head e) = v)).card ≡
        (Finset.univ.filter (fun e => (if o e then head e else tail e) = v)).card [MOD 3]

theorem main : H1 → H2 → OMA.R_opg_3_flow_conjecture_R2.H1 := by
  intro h1 h2 V E _ _ _ tail head h6
  exact h1 V E tail head (h2 V E tail head h6)

end OMA.R_opg_3_flow_conjecture_R2_H1_R1
end RedScope

namespace ChildH1
/-!
# A modulo 3 orientation gives a nowhere-zero 3-flow

Credit: @mht77

This proves step `H1` of `opg-3-flow-conjecture.R2.H1.R1`: a finite multigraph (loops allowed)
with an orientation in which out-degree and in-degree agree modulo 3 at every vertex has a
nowhere-zero integer 3-flow.

Literature. This is the case k = 3 of Tutte's theorem that a multigraph with a nowhere-zero flow
modulo k has a nowhere-zero integer k-flow (R. Diestel, Graph Theory, Theorem 6.3.3, attributed
there to Tutte 1950). It is a known result; the file formalizes the textbook argument for k = 3,
pushing back along one edge at a time instead of along a whole walk.

Proof. Call `f : E → ℤ` admissible if every value is one of 1, 2, -1, -2 and the net outflow
`net f v` is divisible by 3 at every vertex. The orientation gives an admissible `f` with values
1 and -1. Let `K f` be the sum of `|net f v|`. If `K f > 0`, some vertex `x` has positive net
outflow; the set of vertices reachable from `x` along edges in the direction of positive flow has
total net outflow at most 0, so it contains a vertex `x'` with negative net outflow. Pushing 3
units back along one edge `x → y` (replace the value `a` by `a - 3` in that direction) moves 3
units of net outflow from `x` to `y` and keeps admissibility. By induction on the length of a walk
from `x` to `x'` this produces an admissible function with smaller `K` (`push`): the rest of the
walk either survives the change or contains a shorter walk from `x` (`survive`). An admissible
function with `K = 0` is a nowhere-zero 3-flow.
-/

namespace OMA.Flow3Tutte

open Finset

variable {V E : Type}

/-- Net outflow of `f` at `v`. -/
def net [Fintype E] [DecidableEq V] (tail head : E → V) (f : E → ℤ) (v : V) : ℤ :=
  ∑ e, ((if tail e = v then f e else 0) - (if head e = v then f e else 0))

/-- Values in `{1, 2, -1, -2}` and net outflow divisible by 3 everywhere. -/
def Adm [Fintype E] [DecidableEq V] (tail head : E → V) (f : E → ℤ) : Prop :=
  (∀ e, f e = 1 ∨ f e = 2 ∨ f e = -1 ∨ f e = -2) ∧ ∀ v, (3 : ℤ) ∣ net tail head f v

/-- Total deviation from conservation. -/
def K [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) : ℤ := ∑ v, |net tail head f v|

/-- Some edge carries positive flow from `u` to `w`. -/
def Stp (tail head : E → V) (f : E → ℤ) (u w : V) : Prop :=
  ∃ e, (0 < f e ∧ tail e = u ∧ head e = w) ∨ (f e < 0 ∧ head e = u ∧ tail e = w)

/-- Walks of length exactly `n`. -/
def Rn (R : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, w => u = w
  | n + 1, u, w => ∃ y, R u y ∧ Rn R n y w

/-- The value after pushing 3 units back. -/
def flipv (a : ℤ) : ℤ := if 0 < a then a - 3 else a + 3

lemma net_update [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (f : E → ℤ) (e0 : E) (c : ℤ) (v : V) :
    net tail head (Function.update f e0 c) v = net tail head f v +
      (c - f e0) * ((if tail e0 = v then 1 else 0) - (if head e0 = v then 1 else 0)) := by
  unfold net
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
    ← Finset.add_sum_erase (s := Finset.univ) (a := e0)
      (f := fun e => (if tail e = v then f e else 0) - (if head e = v then f e else 0))
      (Finset.mem_univ e0)]
  have h : ∀ e ∈ Finset.univ.erase e0,
      ((if tail e = v then Function.update f e0 c e else 0) -
        (if head e = v then Function.update f e0 c e else 0)) =
      ((if tail e = v then f e else 0) - (if head e = v then f e else 0)) := by
    intro e he
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  rw [Finset.sum_congr rfl h, Function.update_self]
  split_ifs <;> ring

lemma net_flip [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (f : E → ℤ) (e0 : E) (x y : V)
    (h : (0 < f e0 ∧ tail e0 = x ∧ head e0 = y) ∨ (f e0 < 0 ∧ head e0 = x ∧ tail e0 = y))
    (v : V) :
    net tail head (Function.update f e0 (flipv (f e0))) v =
      net tail head f v + ((if x = v then (-3 : ℤ) else 0) + (if y = v then 3 else 0)) := by
  rw [net_update]
  rcases h with ⟨h0, rfl, rfl⟩ | ⟨h0, rfl, rfl⟩
  · rw [flipv, if_pos h0]
    split_ifs <;> ring
  · rw [flipv, if_neg (by omega)]
    split_ifs <;> ring

lemma adm_flip [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (f : E → ℤ) (e0 : E) (x y : V)
    (h : (0 < f e0 ∧ tail e0 = x ∧ head e0 = y) ∨ (f e0 < 0 ∧ head e0 = x ∧ tail e0 = y))
    (hf : Adm tail head f) : Adm tail head (Function.update f e0 (flipv (f e0))) := by
  refine ⟨fun e => ?_, fun v => ?_⟩
  · by_cases he : e = e0
    · subst he
      rw [Function.update_self, flipv]
      rcases hf.1 e with h1 | h1 | h1 | h1 <;> rw [h1] <;> simp
    · rw [Function.update_of_ne he]
      exact hf.1 e
  · rw [net_flip tail head f e0 x y h v]
    obtain ⟨k, hk⟩ := hf.2 v
    rw [hk]
    split_ifs
    · exact ⟨k, by ring⟩
    · exact ⟨k - 1, by ring⟩
    · exact ⟨k + 1, by ring⟩
    · exact ⟨k, by ring⟩

lemma sum_net [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) : ∑ v, net tail head f v = 0 := by
  unfold net
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp

/-- The net outflow of a set closed under `Stp` is at most 0. -/
lemma sum_net_closed [Fintype E] [DecidableEq V] (tail head : E → V) (f : E → ℤ) (X : Finset V)
    (hX : ∀ u w, u ∈ X → Stp tail head f u w → w ∈ X) :
    ∑ v ∈ X, net tail head f v ≤ 0 := by
  unfold net
  rw [Finset.sum_comm]
  apply Finset.sum_nonpos
  intro e _
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  by_cases ht : tail e ∈ X <;> by_cases hh : head e ∈ X
  · simp [ht, hh]
  · simp only [ht, hh, if_true, if_false, sub_zero]
    by_contra hpos
    exact hh (hX _ _ ht ⟨e, Or.inl ⟨by omega, rfl, rfl⟩⟩)
  · simp only [ht, hh, if_true, if_false, zero_sub]
    by_contra hneg
    exact ht (hX _ _ hh ⟨e, Or.inr ⟨by omega, rfl, rfl⟩⟩)
  · simp [ht, hh]

lemma rn_of_reach (R : V → V → Prop) (u w : V) (h : Relation.ReflTransGen R u w) :
    ∃ n, Rn R n u w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hab _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, hab, hn⟩

/-- After pushing back along `e0 : x → y`, a walk either survives or contains a walk from `x`
that is no longer. -/
lemma survive [DecidableEq V] [DecidableEq E] (tail head : E → V) (f : E → ℤ) (e0 : E) (x y x' : V)
    (h : (0 < f e0 ∧ tail e0 = x ∧ head e0 = y) ∨ (f e0 < 0 ∧ head e0 = x ∧ tail e0 = y)) :
    ∀ m u, Rn (Stp tail head f) m u x' →
      Rn (Stp tail head (Function.update f e0 (flipv (f e0)))) m u x' ∨
        ∃ j, j ≤ m ∧ Rn (Stp tail head f) j x x' := by
  intro m
  induction m with
  | zero => intro u hu; exact Or.inl hu
  | succ m ih =>
    intro u hu
    by_cases hux : u = x
    · subst hux
      exact Or.inr ⟨m + 1, le_rfl, hu⟩
    · obtain ⟨w, ⟨e, he⟩, hw⟩ := hu
      have hne : e ≠ e0 := by
        rintro rfl
        rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rcases he with ⟨h3, h4, _⟩ | ⟨h3, h4, _⟩
        · exact hux (h4.symm.trans h2)
        · omega
        · omega
        · exact hux (h4.symm.trans h2)
      rcases ih w hw with h1 | ⟨j, hj, h1⟩
      · refine Or.inl ⟨w, ⟨e, ?_⟩, h1⟩
        rw [Function.update_of_ne hne]
        exact he
      · exact Or.inr ⟨j, by omega, h1⟩

lemma K_flip [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (f : E → ℤ) (e0 : E) (x y : V) (hxy : x ≠ y)
    (h : (0 < f e0 ∧ tail e0 = x ∧ head e0 = y) ∨ (f e0 < 0 ∧ head e0 = x ∧ tail e0 = y))
    (hf : Adm tail head f) (hx : 0 < net tail head f x) (hy : net tail head f y ≤ 0) :
    K tail head (Function.update f e0 (flipv (f e0))) =
      K tail head f + (if net tail head f y = 0 then 0 else -6) := by
  unfold K
  have hp : ∀ v, |net tail head (Function.update f e0 (flipv (f e0))) v| =
      |net tail head f v| + ((if x = v then (-3 : ℤ) else 0) +
        (if y = v then (if net tail head f y = 0 then 3 else -3) else 0)) := by
    intro v
    rw [net_flip tail head f e0 x y h v]
    obtain ⟨k, hk⟩ := hf.2 x
    obtain ⟨l, hl⟩ := hf.2 y
    by_cases hxv : x = v
    · subst hxv
      rw [if_pos rfl, if_neg (fun h' => hxy h'.symm), if_neg (fun h' => hxy h'.symm)]
      rw [abs_of_pos hx, abs_of_nonneg (by omega)]
    · by_cases hyv : y = v
      · subst hyv
        rw [if_neg hxv, if_pos rfl, if_pos rfl]
        by_cases h0 : net tail head f y = 0
        · rw [if_pos h0, h0]; simp
        · rw [if_neg h0, abs_of_nonpos hy, abs_of_nonpos (by omega)]
          ring
      · rw [if_neg hxv, if_neg hyv, if_neg hyv]
        simp
  rw [Finset.sum_congr rfl (fun v _ => hp v), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  split_ifs <;> ring

/-- Pushing along a walk from a vertex of positive net outflow to one of negative net outflow
lowers `K`. -/
lemma push [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (tail head : E → V) :
    ∀ n, ∀ (f : E → ℤ) (x x' : V), Adm tail head f → 0 < net tail head f x →
      net tail head f x' < 0 → Rn (Stp tail head f) n x x' →
      ∃ g, Adm tail head g ∧ K tail head g < K tail head f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f x x' hf hx hx' hw
    cases n with
    | zero =>
      have : x = x' := hw
      subst this
      omega
    | succ m =>
      obtain ⟨y, ⟨e0, he0⟩, hrest⟩ := hw
      by_cases hy : 0 < net tail head f y
      · exact ih m (Nat.lt_succ_self m) f y x' hf hy hx' hrest
      · have hxy : x ≠ y := by
          rintro rfl
          exact hy hx
        have hK := K_flip tail head f e0 x y hxy he0 hf hx (by omega)
        have hadm := adm_flip tail head f e0 x y he0 hf
        by_cases h0 : net tail head f y = 0
        · rw [if_pos h0, add_zero] at hK
          have hx'x : x ≠ x' := by
            rintro rfl
            omega
          have hx'y : y ≠ x' := by
            rintro rfl
            omega
          have hy1 : 0 < net tail head (Function.update f e0 (flipv (f e0))) y := by
            rw [net_flip tail head f e0 x y he0 y, if_neg hxy, if_pos rfl, h0]
            norm_num
          have hx1 : net tail head (Function.update f e0 (flipv (f e0))) x' < 0 := by
            rw [net_flip tail head f e0 x y he0 x', if_neg hx'x, if_neg hx'y]
            simpa using hx'
          rcases survive tail head f e0 x y x' he0 m y hrest with h1 | ⟨j, hj, h1⟩
          · obtain ⟨g, hg, hlt⟩ := ih m (Nat.lt_succ_self m) _ y x' hadm hy1 hx1 h1
            exact ⟨g, hg, by omega⟩
          · exact ih j (by omega) f x x' hf hx hx' h1
        · rw [if_neg h0] at hK
          exact ⟨_, hadm, by omega⟩

/-- An admissible function that is not conservative can be improved. -/
lemma improve [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) (hf : Adm tail head f)
    (hK : 0 < K tail head f) : ∃ g, Adm tail head g ∧ K tail head g < K tail head f := by
  classical
  have hx : ∃ x, 0 < net tail head f x := by
    by_contra hno
    have hle : ∀ v ∈ (Finset.univ : Finset V), net tail head f v ≤ 0 := by
      intro v _
      by_contra hv
      exact hno ⟨v, by omega⟩
    have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).1 (sum_net tail head f)
    have : K tail head f = 0 := by
      unfold K
      apply Finset.sum_eq_zero
      intro v hv
      rw [hz v hv]
      simp
    omega
  obtain ⟨x, hx⟩ := hx
  have hsum := sum_net_closed tail head f
    (Finset.univ.filter (fun v => Relation.ReflTransGen (Stp tail head f) x v))
    (by
      intro u w hu hs
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ _, hu.2.tail hs⟩)
  have hx' : ∃ x', Relation.ReflTransGen (Stp tail head f) x x' ∧ net tail head f x' < 0 := by
    by_contra hno
    have hge : ∀ v ∈ Finset.univ.filter (fun v => Relation.ReflTransGen (Stp tail head f) x v),
        0 ≤ net tail head f v := by
      intro v hv
      rw [Finset.mem_filter] at hv
      by_contra hneg
      exact hno ⟨v, hv.2, by omega⟩
    have hxm : x ∈ Finset.univ.filter (fun v => Relation.ReflTransGen (Stp tail head f) x v) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have := Finset.single_le_sum hge hxm
    omega
  obtain ⟨x', hreach, hx'⟩ := hx'
  obtain ⟨n, hn⟩ := rn_of_reach _ _ _ hreach
  exact push tail head n f x x' hf hx hx' hn

lemma exists_conservative [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V) :
    ∀ n : ℕ, ∀ f : E → ℤ, Adm tail head f → (K tail head f).toNat = n →
      ∃ g, Adm tail head g ∧ K tail head g = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hf hn
    have hnn : 0 ≤ K tail head f := Finset.sum_nonneg (fun v _ => abs_nonneg _)
    by_cases h0 : K tail head f = 0
    · exact ⟨f, hf, h0⟩
    · obtain ⟨g, hg, hlt⟩ := improve tail head f hf (by omega)
      have hgn : 0 ≤ K tail head g := Finset.sum_nonneg (fun v _ => abs_nonneg _)
      exact ih (K tail head g).toNat (by omega) g hg rfl

/-- The signs of a modulo 3 orientation form an admissible function. -/
lemma adm_of_orientation [Fintype E] [DecidableEq V] (tail head : E → V) (o : E → Bool)
    (h : ∀ v : V,
      (Finset.univ.filter (fun e => (if o e then tail e else head e) = v)).card ≡
        (Finset.univ.filter (fun e => (if o e then head e else tail e) = v)).card [MOD 3]) :
    Adm tail head (fun e => if o e then 1 else -1) := by
  refine ⟨fun e => ?_, fun v => ?_⟩
  · by_cases ho : o e = true
    · exact Or.inl (if_pos ho)
    · exact Or.inr (Or.inr (Or.inl (if_neg ho)))
  · have hnet : net tail head (fun e => if o e then (1 : ℤ) else -1) v =
        ((Finset.univ.filter (fun e => (if o e then tail e else head e) = v)).card : ℤ) -
          ((Finset.univ.filter (fun e => (if o e then head e else tail e) = v)).card : ℤ) := by
      unfold net
      rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases ho : o e = true <;> by_cases ht : tail e = v <;> by_cases hh : head e = v <;>
        simp [ho, ht, hh]
    rw [hnet]
    exact (Int.modEq_iff_dvd.1 ((Int.natCast_modEq_iff.2 (h v)).symm))

end OMA.Flow3Tutte

open OMA.Flow3Tutte in
theorem solution : OMA.R_opg_3_flow_conjecture_R2_H1_R1.H1 := by
  intro V E _ _ _ tail head ⟨o, ho⟩
  obtain ⟨g, hg, hK⟩ := exists_conservative tail head _ _ (adm_of_orientation tail head o ho) rfl
  have hnet : ∀ v, net tail head g v = 0 := by
    intro v
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => abs_nonneg _)).1 hK v
      (Finset.mem_univ v)
    exact abs_eq_zero.1 h
  refine ⟨g, fun e => ?_, fun v => ?_⟩
  · rcases hg.1 e with h1 | h1 | h1 | h1 <;> rw [h1] <;> norm_num
  · have h := hnet v
    unfold net at h
    rw [Finset.sum_sub_distrib] at h
    rw [Finset.sum_filter, Finset.sum_filter]
    linarith
end ChildH1

namespace ChildH2
/-!
# Every 6-edge-connected multigraph has a modulo 3 orientation

Credit: @mht77

This proves step `H2` of `opg-3-flow-conjecture.R2.H1.R1`: a finite multigraph (loops allowed)
that stays connected after deleting any set of fewer than 6 edges has an orientation in which
out-degree and in-degree agree modulo 3 at every vertex.

Literature. This is a formalization of a known theorem, not new mathematics: L. M. Lovász,
C. Thomassen, Y. Wu and C.-Q. Zhang, Nowhere-zero 3-flows and modulo k-orientations, J. Combin.
Theory Ser. B 103 (2013) 587-598. The argument formalized is the case k = 3 of the proof of
Theorem 3.3 in M. Hasanvand, Modulo orientations with bounded out-degrees, arXiv:1702.07039.
Hasanvand states that his proof follows the ideas and arguments of Lovász, Thomassen, Wu and
Zhang; his statement allows one exempt vertex, and that form is used here. The original paper
was not consulted; every step was re-derived for k = 3. Differences from Hasanvand's
presentation: balances (out-degree minus in-degree) are prescribed instead of out-degrees; the
special vertex is not a vertex but is recorded by the numbers of its pre-oriented edges at each
other vertex; the exempt vertex is a parameter; his Claim 3.A and his out-degree bounds are not
needed and are omitted.

The inductive theorem (`core_thm`). A configuration `Cfg` consists of live vertices `W`, live
edges `F` with endpoint maps `tl`, `hd` (loops allowed), for every vertex `v` the numbers `so v`
and `si v` of pre-oriented edges from `v` to the special vertex and from the special vertex to
`v`, a prescribed balance `β v` (an integer, used modulo 3), and a vertex `v0`. For a set `A` of
live vertices, `d A` is the number of live edges with one end in `A` plus the number of
pre-oriented edges at `A`, `b A` is the sum of `β` over `A`, and `tt (d A) (b A)` is the absolute
value of the residue modulo 6 that has the parity of `d A` and the class of `b A` modulo 3.
The hypotheses `Hyp` say: the pre-oriented edges give the special vertex its prescribed balance
(`h0`), its degree `D` satisfies `D ≤ 4 + tt D (b W)` (`hi`), and every nonempty `A` other than
`W` satisfies `4 + tt (d A) (b A) ≤ d A`, except possibly `A = {v0}` when `b A` is 0 modulo 3 and
`d A` is even (`hii`). The conclusion `Sol` is an orientation of the live edges in which every
live vertex has its prescribed balance modulo 3.

Proof, by induction on `|W| + |F|` and then on the number of pre-oriented edges; assume there is
no orientation.
* Claim 1 (`claim1`): a set `A` of at least two live vertices, `A ≠ W`, has
  `6 + tt (d A) (b A) ≤ d A`. Otherwise contract `A` (`Cfg.con`), orient, then restrict to `A`
  with the oriented edges leaving `A` as pre-oriented edges (`Cfg.res`), orient, and glue.
* Claim 2 (`claim2`): no live vertex `u` has `b {u}` divisible by 3 and `d {u}` even. Otherwise
  delete `u` if it is isolated, or lift two edges at `u` (`Cfg.lift`, `claim2_stub`), or, with
  two live vertices, orient half of the edges at `u` each way.
* Claim 3 (`claim3a`, `claim3b`): the live graph is connected and the special vertex has degree
  at least 3; otherwise an edge is subdivided through the special vertex.
* Claims 4 and 5 (`claim4`, `claim5`): the set function has the same strict sign at all live
  vertices; otherwise an edge between vertices of opposite sign is deleted.
* Part II (`partII`), for positive sign (the other case is the mirror image, `Cfg.mir`): no edge
  points to the special vertex, since such an edge can be deleted; so its degree is 3, 4 or 5.
  Replacing one edge from the special vertex to `x` by two edges from `x` to it gives a
  configuration of the same size that satisfies the hypotheses and violates Claim 5, hence has
  an orientation, which is also one for the original configuration.

Finally a 6-edge-connected multigraph is the configuration with all vertices and edges live and
no pre-oriented edges (`mod3_of_cuts`).
-/

namespace OMA.Flow3Core

open Finset

/-- The absolute value of the Lovász-Thomassen-Wu-Zhang set function: the residue modulo 6 of
least absolute value with the parity of `n` (a cut size) and the class of `c` modulo 3. -/
def tt (n c : ℤ) : ℤ :=
  if n % 2 = 0 then (if c % 3 = 0 then 0 else 2) else (if c % 3 = 0 then 3 else 1)

lemma tt_nonneg (n c : ℤ) : 0 ≤ tt n c := by
  unfold tt
  split_ifs <;> omega

lemma tt_par (n c : ℤ) : (n - tt n c) % 2 = 0 := by
  unfold tt
  split_ifs <;> omega

lemma ok_ge6 (n c : ℤ) (h : 6 ≤ n) : 4 + tt n c ≤ n := by
  unfold tt
  split_ifs <;> omega

lemma ar_eq (n k n' k' : ℤ) (h : 4 + tt n k ≤ n) (hn : n' = n) (hk : k' = k) :
    4 + tt n' k' ≤ n' := by
  subst hn hk
  exact h

lemma ar_p2 (n k n' k' : ℤ) (h : 4 + tt n k ≤ n) (hn : n' = n + 2) (hk : k' = k) :
    4 + tt n' k' ≤ n' := by
  subst hn hk
  unfold tt at *
  split_ifs at * <;> omega

lemma ar_m2 (n k n' : ℤ) (h : 6 + tt n k ≤ n) (hn : n' = n - 2) : 4 + tt n' k ≤ n' := by
  subst hn
  unfold tt at *
  split_ifs at * <;> omega

lemma ar_m1 (n k n' k' : ℤ) (h : 6 + tt n k ≤ n) (hn : n' = n - 1)
    (hk : k' = k - 1 ∨ k' = k + 1) : 4 + tt n' k' ≤ n' := by
  subst hn
  unfold tt at *
  rcases hk with rfl | rfl <;> split_ifs at * <;> omega

lemma ar_up (n k n' k' : ℤ) (h : 6 + tt n k ≤ n) (hn : n ≤ n') : 4 + tt n' k' ≤ n' := by
  have := tt_nonneg n k
  exact ok_ge6 n' k' (by omega)

lemma tt_neg (n k : ℤ) : tt n (-k) = tt n k := by
  unfold tt
  split_ifs <;> omega

/-- The set function can be positive. -/
def posc (n k : ℤ) : Prop := (n % 2 = 0 ∧ k % 3 = 2) ∨ (n % 2 = 1 ∧ k % 3 ≠ 2)

/-- The set function can be negative. -/
def negc (n k : ℤ) : Prop := (n % 2 = 0 ∧ k % 3 = 1) ∨ (n % 2 = 1 ∧ k % 3 ≠ 1)

/-- The set function is 1 or 2. -/
def sposc (n k : ℤ) : Prop := (n % 2 = 0 ∧ k % 3 = 2) ∨ (n % 2 = 1 ∧ k % 3 = 1)

/-- The set function is -1 or -2. -/
def snegc (n k : ℤ) : Prop := (n % 2 = 0 ∧ k % 3 = 1) ∨ (n % 2 = 1 ∧ k % 3 = 2)

lemma ar_pos (n k n' k' : ℤ) (hp : posc n k) (h : 4 + tt n k ≤ n) (hn : n' = n - 1)
    (hk : k' = k - 1) : 4 + tt n' k' ≤ n' := by
  subst hn hk
  unfold posc at hp
  unfold tt at *
  split_ifs at * <;> omega

lemma ar_neg (n k n' k' : ℤ) (hp : negc n k) (h : 4 + tt n k ≤ n) (hn : n' = n - 1)
    (hk : k' = k + 1) : 4 + tt n' k' ≤ n' := by
  subst hn hk
  unfold negc at hp
  unfold tt at *
  split_ifs at * <;> omega

lemma ar_spos (n k n' k' : ℤ) (hp : sposc n k) (h : 4 + tt n k ≤ n) (hn : n' = n + 1)
    (hk : k' = k) : 4 + tt n' k' ≤ n' := by
  subst hn hk
  unfold sposc at hp
  unfold tt at *
  split_ifs at * <;> omega

lemma pos_of_spos (n k : ℤ) (h : sposc n k) : posc n k := by
  unfold sposc at h
  unfold posc
  omega

lemma neg_of_not_spos (n k : ℤ) (h0 : ¬ (k % 3 = 0 ∧ n % 2 = 0)) (h : ¬ sposc n k) :
    negc n k := by
  unfold sposc at h
  unfold negc
  omega

lemma pos_of_not_sneg (n k : ℤ) (h0 : ¬ (k % 3 = 0 ∧ n % 2 = 0)) (h : ¬ snegc n k) :
    posc n k := by
  unfold snegc at h
  unfold posc
  omega

lemma chi_tt (P Q : Prop) [Decidable P] [Decidable Q] (hP : P) (hQ : Q) :
    (if (P ↔ Q) then (0 : ℤ) else 1) = 0 := by
  simp [hP, hQ]

lemma chi_tf (P Q : Prop) [Decidable P] [Decidable Q] (hP : P) (hQ : ¬ Q) :
    (if (P ↔ Q) then (0 : ℤ) else 1) = 1 := by
  simp [hP, hQ]

lemma chi_ft (P Q : Prop) [Decidable P] [Decidable Q] (hP : ¬ P) (hQ : Q) :
    (if (P ↔ Q) then (0 : ℤ) else 1) = 1 := by
  simp [hP, hQ]

lemma chi_ff (P Q : Prop) [Decidable P] [Decidable Q] (hP : ¬ P) (hQ : ¬ Q) :
    (if (P ↔ Q) then (0 : ℤ) else 1) = 0 := by
  simp [hP, hQ]

variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- 1 if the edge `e` has exactly one end in `A`, else 0. -/
def chi (tl hd : E → V) (A : Finset V) (e : E) : ℤ := if (tl e ∈ A ↔ hd e ∈ A) then 0 else 1

/-- Number of live edges with exactly one end in `A`. -/
def cut (F : Finset E) (tl hd : E → V) (A : Finset V) : ℤ := ∑ e ∈ F, chi tl hd A e

/-- Start of `e` under the orientation `o`. -/
def src (tl hd : E → V) (o : E → Bool) (e : E) : V := if o e then tl e else hd e

/-- End of `e` under the orientation `o`. -/
def dst (tl hd : E → V) (o : E → Bool) (e : E) : V := if o e then hd e else tl e

/-- Contribution of `e` to out-degree minus in-degree at `v`. -/
def ctr (tl hd : E → V) (o : E → Bool) (e : E) (v : V) : ℤ :=
  (if src tl hd o e = v then 1 else 0) - (if dst tl hd o e = v then 1 else 0)

/-- Out-degree minus in-degree at `v` over the live edges. -/
def rb (F : Finset E) (tl hd : E → V) (o : E → Bool) (v : V) : ℤ := ∑ e ∈ F, ctr tl hd o e v

/-- `e` joins `x` and `y`. -/
def Ends (tl hd : E → V) (e : E) (x y : V) : Prop :=
  (tl e = x ∧ hd e = y) ∨ (tl e = y ∧ hd e = x)

/-- A configuration: live vertices `W`, live edges `F` (loops allowed), endpoints, the numbers of
pre-oriented edges from each vertex to the special vertex (`so`) and from the special vertex to
it (`si`), the prescribed balance `β`, and the vertex `v0` that may be exempt. The special vertex
itself is not a vertex of the configuration. -/
structure Cfg (V E : Type) where
  W : Finset V
  F : Finset E
  tl : E → V
  hd : E → V
  so : V → ℤ
  si : V → ℤ
  β : V → ℤ
  v0 : V

/-- Number of pre-oriented edges at `A`. -/
def Cfg.stb (c : Cfg V E) (A : Finset V) : ℤ := ∑ v ∈ A, (c.so v + c.si v)

/-- Degree of the vertex set `A`. -/
def Cfg.d (c : Cfg V E) (A : Finset V) : ℤ := cut c.F c.tl c.hd A + c.stb A

/-- Prescribed balance of `A`. -/
def Cfg.b (c : Cfg V E) (A : Finset V) : ℤ := ∑ v ∈ A, c.β v

/-- The hypotheses of the inductive theorem. -/
structure Hyp (c : Cfg V E) : Prop where
  wf : ∀ e ∈ c.F, c.tl e ∈ c.W ∧ c.hd e ∈ c.W
  nn : ∀ v, 0 ≤ c.so v ∧ 0 ≤ c.si v
  h0 : (c.b c.W - ∑ v ∈ c.W, (c.so v - c.si v)) % 3 = 0
  hi : c.stb c.W ≤ 4 + tt (c.stb c.W) (c.b c.W)
  hii : ∀ A, A ⊆ c.W → A.Nonempty → A ≠ c.W →
    4 + tt (c.d A) (c.b A) ≤ c.d A ∨ (A = {c.v0} ∧ c.b A % 3 = 0 ∧ c.d A % 2 = 0)

/-- The conclusion: an orientation of the live edges with the prescribed balances modulo 3. -/
def Sol (c : Cfg V E) : Prop :=
  ∃ o : E → Bool, ∀ v ∈ c.W, (rb c.F c.tl c.hd o v - c.β v + c.so v - c.si v) % 3 = 0

/-- The theorem holds for all configurations with fewer live vertices plus live edges. -/
def IH (c : Cfg V E) : Prop :=
  ∀ c' : Cfg V E, c'.W.card + c'.F.card < c.W.card + c.F.card → Hyp c' → Sol c'

omit [DecidableEq E] in
lemma chi_nonneg (tl hd : E → V) (A : Finset V) (e : E) : 0 ≤ chi tl hd A e := by
  unfold chi
  split_ifs <;> omega

omit [DecidableEq E] in
lemma cut_nonneg (F : Finset E) (tl hd : E → V) (A : Finset V) : 0 ≤ cut F tl hd A :=
  Finset.sum_nonneg (fun e _ => chi_nonneg tl hd A e)

omit [DecidableEq E] in
lemma chi_ends (tl hd : E → V) (A : Finset V) (e : E) (x y : V) (h : Ends tl hd e x y) :
    chi tl hd A e = if (x ∈ A ↔ y ∈ A) then 0 else 1 := by
  unfold chi
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]

omit [DecidableEq E] in
lemma cut_compl (F : Finset E) (tl hd : E → V) (W A : Finset V)
    (wf : ∀ e ∈ F, tl e ∈ W ∧ hd e ∈ W) : cut F tl hd (W \ A) = cut F tl hd A := by
  unfold cut
  apply Finset.sum_congr rfl
  intro e he
  unfold chi
  have h1 := (wf e he).1
  have h2 := (wf e he).2
  by_cases hx : tl e ∈ A <;> by_cases hy : hd e ∈ A <;> simp [hx, hy, h1, h2]

omit [DecidableEq E] in
lemma cut_pos (F : Finset E) (tl hd : E → V) (A : Finset V) (h : cut F tl hd A ≠ 0) :
    ∃ e ∈ F, ¬ (tl e ∈ A ↔ hd e ∈ A) := by
  obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨e, he, fun hiff => hne ?_⟩
  unfold chi
  rw [if_pos hiff]

omit [DecidableEq V] in
lemma single_or_two {A : Finset V} {x : V} (hx : x ∈ A) : A = {x} ∨ 2 ≤ A.card := by
  by_cases h : A.card ≤ 1
  · left
    exact Finset.eq_singleton_iff_unique_mem.2
      ⟨hx, fun y hy => Finset.card_le_one.1 h y hy x hx⟩
  · right
    omega

lemma sum_add_two (f : V → ℤ) (A : Finset V) (x y : V) (a b : ℤ) :
    ∑ v ∈ A, (f v + ((if v = x then a else 0) + (if v = y then b else 0))) =
      ∑ v ∈ A, f v + ((if x ∈ A then a else 0) + (if y ∈ A then b else 0)) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']

lemma ite_symm (x v : V) : (if x = v then (1 : ℤ) else 0) = if v = x then 1 else 0 := by
  by_cases h : x = v
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

omit [DecidableEq E] in
lemma ctr_congr (tl hd : E → V) (o o' : E → Bool) (e : E) (v : V) (h : o e = o' e) :
    ctr tl hd o e v = ctr tl hd o' e v := by
  unfold ctr src dst
  rw [h]

omit [DecidableEq E] in
/-- An edge oriented from `p` to `q`. -/
lemma ctr_dir (tl hd : E → V) (o : E → Bool) (e : E) (p q v : V) (h : Ends tl hd e p q)
    (hpq : p ≠ q) (ho : o e = decide (tl e = p)) :
    ctr tl hd o e v = (if p = v then 1 else 0) - (if q = v then 1 else 0) := by
  unfold ctr src dst
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ht : o e = true := by
      rw [ho]
      simp [h1]
    simp [ht, h1, h2]
  · have hf : o e = false := by
      rw [ho]
      simp [h1, hpq.symm]
    simp [hf, h1, h2]

omit [DecidableEq E] in
/-- The balances over the live vertices sum to zero. -/
lemma rb_sum (F : Finset E) (tl hd : E → V) (W : Finset V) (o : E → Bool)
    (wf : ∀ e ∈ F, tl e ∈ W ∧ hd e ∈ W) : ∑ v ∈ W, rb F tl hd o v = 0 := by
  unfold rb
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e he
  unfold ctr
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  have h1 : src tl hd o e ∈ W := by
    unfold src
    split_ifs
    · exact (wf e he).1
    · exact (wf e he).2
  have h2 : dst tl hd o e ∈ W := by
    unfold dst
    split_ifs
    · exact (wf e he).2
    · exact (wf e he).1
  simp [h1, h2]

omit [DecidableEq E] in
/-- If the balance condition holds at all live vertices but one, it holds at that one too. -/
lemma sol_but_one (c : Cfg V E) (wf : ∀ e ∈ c.F, c.tl e ∈ c.W ∧ c.hd e ∈ c.W)
    (h0 : (c.b c.W - ∑ v ∈ c.W, (c.so v - c.si v)) % 3 = 0) (o : E → Bool) (x : V)
    (hx : x ∈ c.W)
    (h : ∀ v ∈ c.W, v ≠ x → (rb c.F c.tl c.hd o v - c.β v + c.so v - c.si v) % 3 = 0) :
    (rb c.F c.tl c.hd o x - c.β x + c.so x - c.si x) % 3 = 0 := by
  have hT : ∑ v ∈ c.W, (rb c.F c.tl c.hd o v - c.β v + c.so v - c.si v) =
      - (c.b c.W - ∑ v ∈ c.W, (c.so v - c.si v)) := by
    have h1 : ∀ v ∈ c.W, rb c.F c.tl c.hd o v - c.β v + c.so v - c.si v =
        rb c.F c.tl c.hd o v - c.β v + (c.so v - c.si v) := fun v _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      rb_sum c.F c.tl c.hd c.W o wf]
    unfold Cfg.b
    ring
  rw [← Finset.add_sum_erase _ _ hx] at hT
  have hS : (3 : ℤ) ∣ ∑ v ∈ c.W.erase x, (rb c.F c.tl c.hd o v - c.β v + c.so v - c.si v) := by
    apply Finset.dvd_sum
    intro v hv
    exact Int.dvd_of_emod_eq_zero (h v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv))
  obtain ⟨k, hk⟩ := hS
  omega

omit [DecidableEq E] in
lemma two_le_card (c : Cfg V E) (h : Hyp c) (hns : ¬ Sol c) : 2 ≤ c.W.card := by
  by_contra hlt
  apply hns
  refine ⟨fun _ => true, fun v hv => ?_⟩
  apply sol_but_one c h.wf h.h0 _ v hv
  intro w hw hne
  exact absurd (Finset.card_le_one.1 (by omega) w hw v hv) hne

/-- Changing the pre-oriented edges and the prescribed balance at two vertices. -/
def Cfg.adj (c : Cfg V E) (x y : V) (a1 b1 g1 a2 b2 g2 : ℤ) : Cfg V E :=
  { c with
    so := fun v => c.so v + ((if v = x then a1 else 0) + (if v = y then a2 else 0))
    si := fun v => c.si v + ((if v = x then b1 else 0) + (if v = y then b2 else 0))
    β := fun v => c.β v + ((if v = x then g1 else 0) + (if v = y then g2 else 0)) }

omit [DecidableEq E] in
lemma adj_stb (c : Cfg V E) (x y : V) (a1 b1 g1 a2 b2 g2 : ℤ) (A : Finset V) :
    (c.adj x y a1 b1 g1 a2 b2 g2).stb A =
      c.stb A + ((if x ∈ A then a1 + b1 else 0) + (if y ∈ A then a2 + b2 else 0)) := by
  unfold Cfg.stb Cfg.adj
  rw [← sum_add_two]
  apply Finset.sum_congr rfl
  intro v _
  simp only
  split_ifs <;> ring

omit [DecidableEq E] in
lemma adj_d (c : Cfg V E) (x y : V) (a1 b1 g1 a2 b2 g2 : ℤ) (A : Finset V) :
    (c.adj x y a1 b1 g1 a2 b2 g2).d A =
      c.d A + ((if x ∈ A then a1 + b1 else 0) + (if y ∈ A then a2 + b2 else 0)) := by
  unfold Cfg.d
  rw [adj_stb]
  unfold Cfg.adj
  simp only
  ring

omit [DecidableEq E] in
lemma adj_b (c : Cfg V E) (x y : V) (a1 b1 g1 a2 b2 g2 : ℤ) (A : Finset V) :
    (c.adj x y a1 b1 g1 a2 b2 g2).b A =
      c.b A + ((if x ∈ A then g1 else 0) + (if y ∈ A then g2 else 0)) := by
  unfold Cfg.b Cfg.adj
  simp only
  rw [sum_add_two]

omit [DecidableEq E] in
lemma adj_sd (c : Cfg V E) (x y : V) (a1 b1 g1 a2 b2 g2 : ℤ) (A : Finset V) :
    ∑ v ∈ A, ((c.adj x y a1 b1 g1 a2 b2 g2).so v - (c.adj x y a1 b1 g1 a2 b2 g2).si v) =
      ∑ v ∈ A, (c.so v - c.si v) +
        ((if x ∈ A then a1 - b1 else 0) + (if y ∈ A then a2 - b2 else 0)) := by
  unfold Cfg.adj
  rw [← sum_add_two]
  apply Finset.sum_congr rfl
  intro v _
  simp only
  split_ifs <;> ring

/-- Deleting an edge and orienting it from `x` to `y`. -/
lemma sol_del (c c' : Cfg V E) (e : E) (x y : V) (he : e ∈ c.F) (hxy : x ≠ y)
    (hends : Ends c.tl c.hd e x y) (hW : c'.W = c.W) (hF : c'.F = c.F.erase e)
    (htl : c'.tl = c.tl) (hhd : c'.hd = c.hd)
    (hg : ∀ v, c'.β v - c'.so v + c'.si v =
      c.β v - c.so v + c.si v - (if v = x then 1 else 0) + (if v = y then 1 else 0))
    (hs : Sol c') : Sol c := by
  obtain ⟨o', ho'⟩ := hs
  refine ⟨Function.update o' e (decide (c.tl e = x)), fun v hv => ?_⟩
  have h1 := ho' v (by rw [hW]; exact hv)
  rw [hF, htl, hhd] at h1
  have h2 : rb c.F c.tl c.hd (Function.update o' e (decide (c.tl e = x))) v =
      ((if x = v then 1 else 0) - (if y = v then 1 else 0)) +
        rb (c.F.erase e) c.tl c.hd o' v := by
    unfold rb
    rw [← Finset.add_sum_erase _ _ he,
      ctr_dir c.tl c.hd _ e x y v hends hxy (by rw [Function.update_self])]
    congr 1
    apply Finset.sum_congr rfl
    intro e' he'
    exact ctr_congr _ _ _ _ _ _ (Function.update_of_ne (Finset.ne_of_mem_erase he') _ _)
  have h3 := hg v
  rw [h2, ite_symm x v, ite_symm y v]
  split_ifs at h3 ⊢ <;> omega

omit [DecidableEq E] in
/-- Changes that keep the live graph and the required balance of the live edges modulo 3. -/
lemma sol_same (c c' : Cfg V E) (hW : c'.W = c.W) (hF : c'.F = c.F) (htl : c'.tl = c.tl)
    (hhd : c'.hd = c.hd)
    (hg : ∀ v, ((c'.β v - c'.so v + c'.si v) - (c.β v - c.so v + c.si v)) % 3 = 0)
    (hs : Sol c') : Sol c := by
  obtain ⟨o', ho'⟩ := hs
  refine ⟨o', fun v hv => ?_⟩
  have h1 := ho' v (by rw [hW]; exact hv)
  rw [hF, htl, hhd] at h1
  have h3 := hg v
  omega

/-- Retraction of `A` onto its element `a`. -/
def ret (A : Finset V) (a v : V) : V := if v ∈ A then a else v

/-- Preimage of `B` under the retraction. -/
def pre (A : Finset V) (a : V) (B : Finset V) : Finset V := if a ∈ B then B ∪ A else B

/-- Contracting `A` to its element `a`; edges inside `A` become loops. -/
def Cfg.con (c : Cfg V E) (A : Finset V) (a : V) : Cfg V E where
  W := insert a (c.W \ A)
  F := c.F
  tl := fun e => ret A a (c.tl e)
  hd := fun e => ret A a (c.hd e)
  so := fun v => if v = a then ∑ w ∈ A, c.so w else c.so v
  si := fun v => if v = a then ∑ w ∈ A, c.si w else c.si v
  β := fun v => if v = a then ∑ w ∈ A, c.β w else c.β v
  v0 := c.v0

lemma ret_mem (W A B : Finset V) (a v : V) (hB : B ⊆ insert a (W \ A)) :
    ret A a v ∈ B ↔ v ∈ pre A a B := by
  unfold ret pre
  by_cases hv : v ∈ A
  · rw [if_pos hv]
    by_cases haB : a ∈ B
    · rw [if_pos haB]
      simp [haB, hv]
    · rw [if_neg haB]
      constructor
      · intro h
        exact absurd h haB
      · intro h
        have h1 := hB h
        rw [Finset.mem_insert, Finset.mem_sdiff] at h1
        rcases h1 with h1 | ⟨_, h2⟩
        · rw [h1] at h
          exact absurd h haB
        · exact absurd hv h2
  · rw [if_neg hv]
    by_cases haB : a ∈ B
    · rw [if_pos haB]
      simp [hv]
    · rw [if_neg haB]

lemma con_sum (W A B : Finset V) (a : V) (ha : a ∈ A) (hB : B ⊆ insert a (W \ A))
    (f : V → ℤ) :
    ∑ v ∈ B, (if v = a then ∑ w ∈ A, f w else f v) = ∑ v ∈ pre A a B, f v := by
  unfold pre
  by_cases haB : a ∈ B
  · rw [if_pos haB, ← Finset.add_sum_erase _ _ haB, if_pos rfl]
    have hdisj : Disjoint (B.erase a) A := by
      rw [Finset.disjoint_left]
      intro v hv hvA
      have h1 := hB (Finset.mem_of_mem_erase hv)
      rw [Finset.mem_insert, Finset.mem_sdiff] at h1
      rcases h1 with h1 | ⟨_, h1⟩
      · exact Finset.ne_of_mem_erase hv h1
      · exact h1 hvA
    have hU : B ∪ A = B.erase a ∪ A := by
      ext v
      simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (h | h)
        · by_cases hva : v = a
          · right
            rw [hva]
            exact ha
          · left
            exact ⟨hva, h⟩
        · right
          exact h
      · rintro (⟨_, h⟩ | h)
        · left
          exact h
        · right
          exact h
    rw [hU, Finset.sum_union hdisj, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro v hv
    rw [if_neg (Finset.ne_of_mem_erase hv)]
  · rw [if_neg haB]
    apply Finset.sum_congr rfl
    intro v hv
    rw [if_neg]
    intro hva
    rw [hva] at hv
    exact haB hv

omit [DecidableEq E] in
lemma con_stb (c : Cfg V E) (A B : Finset V) (a : V) (ha : a ∈ A)
    (hB : B ⊆ insert a (c.W \ A)) : (c.con A a).stb B = c.stb (pre A a B) := by
  unfold Cfg.stb
  rw [← con_sum c.W A B a ha hB (fun v => c.so v + c.si v)]
  apply Finset.sum_congr rfl
  intro v _
  show (if v = a then _ else _) + (if v = a then _ else _) = _
  split_ifs
  · rw [Finset.sum_add_distrib]
  · rfl

omit [DecidableEq E] in
lemma con_d (c : Cfg V E) (A B : Finset V) (a : V) (ha : a ∈ A)
    (hB : B ⊆ insert a (c.W \ A)) : (c.con A a).d B = c.d (pre A a B) := by
  unfold Cfg.d
  rw [con_stb c A B a ha hB]
  congr 1
  unfold cut
  apply Finset.sum_congr rfl
  intro e _
  unfold chi
  show (if (ret A a (c.tl e) ∈ B ↔ ret A a (c.hd e) ∈ B) then (0 : ℤ) else 1) = _
  simp only [ret_mem c.W A B a (c.tl e) hB, ret_mem c.W A B a (c.hd e) hB]

omit [DecidableEq E] in
lemma con_b (c : Cfg V E) (A B : Finset V) (a : V) (ha : a ∈ A)
    (hB : B ⊆ insert a (c.W \ A)) : (c.con A a).b B = c.b (pre A a B) :=
  con_sum c.W A B a ha hB c.β

lemma pre_sub (W A B : Finset V) (a : V) (hA : A ⊆ W) (ha : a ∈ A)
    (hB : B ⊆ insert a (W \ A)) : pre A a B ⊆ W := by
  have hBW : B ⊆ W := by
    intro v hv
    have h1 := hB hv
    rw [Finset.mem_insert, Finset.mem_sdiff] at h1
    rcases h1 with h1 | ⟨h1, _⟩
    · rw [h1]
      exact hA ha
    · exact h1
  unfold pre
  split_ifs
  · exact Finset.union_subset hBW hA
  · exact hBW

lemma pre_top (W A : Finset V) (a : V) (hA : A ⊆ W) (ha : a ∈ A) :
    pre A a (insert a (W \ A)) = W := by
  unfold pre
  rw [if_pos (Finset.mem_insert_self _ _)]
  ext v
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff]
  constructor
  · rintro ((h | ⟨h, _⟩) | h)
    · rw [h]
      exact hA ha
    · exact h
    · exact hA h
  · intro h
    by_cases hv : v ∈ A
    · right
      exact hv
    · left
      right
      exact ⟨h, hv⟩

lemma pre_nonempty (A B : Finset V) (a : V) (hB : B.Nonempty) : (pre A a B).Nonempty := by
  obtain ⟨v, hv⟩ := hB
  unfold pre
  split_ifs
  · exact ⟨v, Finset.mem_union_left _ hv⟩
  · exact ⟨v, hv⟩

lemma pre_inj_top (W A B : Finset V) (a : V) (hA : A ⊆ W) (ha : a ∈ A)
    (hB : B ⊆ insert a (W \ A)) (h : pre A a B = W) : B = insert a (W \ A) := by
  apply Finset.Subset.antisymm hB
  intro v hv
  rw [Finset.mem_insert, Finset.mem_sdiff] at hv
  rcases hv with hva | ⟨h1, h2⟩
  · have h3 := (ret_mem W A B a a hB).2 (by rw [h]; exact hA ha)
    unfold ret at h3
    rw [if_pos ha] at h3
    rw [hva]
    exact h3
  · have h3 := (ret_mem W A B a v hB).2 (by rw [h]; exact h1)
    unfold ret at h3
    rw [if_neg h2] at h3
    exact h3

lemma pre_single (A B : Finset V) (a w : V) (hA2 : 2 ≤ A.card) (h : pre A a B = {w}) :
    B = {w} ∧ pre A a B = B := by
  unfold pre at h ⊢
  by_cases haB : a ∈ B
  · rw [if_pos haB] at h
    exfalso
    have hsub : A ⊆ {w} := by
      rw [← h]
      exact Finset.subset_union_right
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hc
    omega
  · rw [if_neg haB] at h ⊢
    exact ⟨h, rfl⟩

omit [DecidableEq E] in
lemma hyp_con (c : Cfg V E) (h : Hyp c) (A : Finset V) (a : V) (ha : a ∈ A) (hA : A ⊆ c.W)
    (hA2 : 2 ≤ A.card) : Hyp (c.con A a) := by
  have htop : pre A a (insert a (c.W \ A)) = c.W := pre_top c.W A a hA ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    have h1 := h.wf e he
    have key : ∀ v ∈ c.W, ret A a v ∈ insert a (c.W \ A) := by
      intro v hv
      unfold ret
      split_ifs with hvA
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hv, hvA⟩)
    exact ⟨key _ h1.1, key _ h1.2⟩
  · intro v
    show 0 ≤ (if v = a then _ else _) ∧ 0 ≤ (if v = a then _ else _)
    constructor <;> split_ifs
    · exact Finset.sum_nonneg (fun w _ => (h.nn w).1)
    · exact (h.nn v).1
    · exact Finset.sum_nonneg (fun w _ => (h.nn w).2)
    · exact (h.nn v).2
  · have e1 : (c.con A a).b (insert a (c.W \ A)) = c.b c.W := by
      rw [con_b c A _ a ha (Finset.Subset.refl _), htop]
    have e2 : ∑ v ∈ insert a (c.W \ A), ((c.con A a).so v - (c.con A a).si v) =
        ∑ v ∈ c.W, (c.so v - c.si v) := by
      have h3 := con_sum c.W A (insert a (c.W \ A)) a ha (Finset.Subset.refl _)
        (fun v => c.so v - c.si v)
      rw [htop] at h3
      rw [← h3]
      apply Finset.sum_congr rfl
      intro v _
      show (if v = a then _ else _) - (if v = a then _ else _) = _
      split_ifs
      · rw [Finset.sum_sub_distrib]
      · rfl
    show ((c.con A a).b (insert a (c.W \ A)) -
      ∑ v ∈ insert a (c.W \ A), ((c.con A a).so v - (c.con A a).si v)) % 3 = 0
    rw [e1, e2]
    exact h.h0
  · show (c.con A a).stb (insert a (c.W \ A)) ≤
      4 + tt ((c.con A a).stb (insert a (c.W \ A))) ((c.con A a).b (insert a (c.W \ A)))
    rw [con_stb c A _ a ha (Finset.Subset.refl _), con_b c A _ a ha (Finset.Subset.refl _),
      htop]
    exact h.hi
  · intro B hB hne hW
    have hB' : B ⊆ insert a (c.W \ A) := hB
    have hd := con_d c A B a ha hB'
    have hb := con_b c A B a ha hB'
    rcases h.hii (pre A a B) (pre_sub c.W A B a hA ha hB') (pre_nonempty A B a hne)
      (fun hp => hW (pre_inj_top c.W A B a hA ha hB' hp)) with h1 | ⟨h1, h2, h3⟩
    · left
      rw [hd, hb]
      exact h1
    · right
      obtain ⟨hB1, hpre⟩ := pre_single A B a c.v0 hA2 h1
      rw [hpre] at hd hb
      rw [hpre] at h2 h3
      refine ⟨hB1, ?_, ?_⟩
      · rw [hb]
        exact h2
      · rw [hd]
        exact h3

lemma ret_eq_out (A : Finset V) (a p v : V) (ha : a ∈ A) (hv : v ∉ A) :
    ret A a p = v ↔ p = v := by
  unfold ret
  split_ifs with hp
  · constructor
    · intro h
      rw [h] at ha
      exact absurd ha hv
    · intro h
      rw [h] at hp
      exact absurd hp hv
  · rfl

lemma ret_eq_a (A : Finset V) (a p : V) (ha : a ∈ A) : ret A a p = a ↔ p ∈ A := by
  unfold ret
  split_ifs with hp
  · simp [hp]
  · constructor
    · intro h
      rw [h] at hp
      exact absurd ha hp
    · intro h
      exact absurd h hp

/-- Net number of edges leaving `A` through `e` under `o`. -/
def flx (tl hd : E → V) (o : E → Bool) (A : Finset V) (e : E) : ℤ :=
  (if src tl hd o e ∈ A then 1 else 0) - (if dst tl hd o e ∈ A then 1 else 0)

omit [DecidableEq E] in
lemma con_ctr_out (c : Cfg V E) (A : Finset V) (a : V) (ha : a ∈ A) (o : E → Bool) (e : E)
    (v : V) (hv : v ∉ A) :
    ctr (c.con A a).tl (c.con A a).hd o e v = ctr c.tl c.hd o e v := by
  unfold ctr src dst Cfg.con
  cases ho : o e <;> simp [ret_eq_out A a _ v ha hv]

omit [DecidableEq E] in
lemma con_ctr_a (c : Cfg V E) (A : Finset V) (a : V) (ha : a ∈ A) (o : E → Bool) (e : E) :
    ctr (c.con A a).tl (c.con A a).hd o e a = flx c.tl c.hd o A e := by
  unfold ctr flx src dst Cfg.con
  cases ho : o e <;> simp [ret_eq_a A a _ ha]

/-- Restricting to `A`: the edges leaving `A`, oriented by `o`, become pre-oriented edges. -/
def Cfg.res (c : Cfg V E) (A : Finset V) (o : E → Bool) : Cfg V E where
  W := A
  F := c.F.filter (fun e => c.tl e ∈ A ∧ c.hd e ∈ A)
  tl := c.tl
  hd := c.hd
  so := fun v => c.so v +
    ∑ e ∈ c.F, (if src c.tl c.hd o e = v ∧ dst c.tl c.hd o e ∉ A then 1 else 0)
  si := fun v => c.si v +
    ∑ e ∈ c.F, (if dst c.tl c.hd o e = v ∧ src c.tl c.hd o e ∉ A then 1 else 0)
  β := c.β
  v0 := c.v0

lemma sum_and (B : Finset V) (p : V) (Q : Prop) [Decidable Q] :
    ∑ v ∈ B, (if p = v ∧ Q then (1 : ℤ) else 0) = if p ∈ B ∧ Q then 1 else 0 := by
  by_cases hQ : Q
  · simp [hQ]
  · simp [hQ]

omit [DecidableEq E] in
lemma res_stb (c : Cfg V E) (A B : Finset V) (o : E → Bool) :
    (c.res A o).stb B = c.stb B + ∑ e ∈ c.F,
      ((if src c.tl c.hd o e ∈ B ∧ dst c.tl c.hd o e ∉ A then 1 else 0) +
        (if dst c.tl c.hd o e ∈ B ∧ src c.tl c.hd o e ∉ A then 1 else 0)) := by
  unfold Cfg.stb Cfg.res
  simp only
  have h1 : ∀ v ∈ B,
      (c.so v + ∑ e ∈ c.F, (if src c.tl c.hd o e = v ∧ dst c.tl c.hd o e ∉ A then 1 else 0)) +
      (c.si v + ∑ e ∈ c.F, (if dst c.tl c.hd o e = v ∧ src c.tl c.hd o e ∉ A then 1 else 0)) =
      (c.so v + c.si v) +
      ∑ e ∈ c.F, ((if src c.tl c.hd o e = v ∧ dst c.tl c.hd o e ∉ A then (1 : ℤ) else 0) +
        (if dst c.tl c.hd o e = v ∧ src c.tl c.hd o e ∉ A then 1 else 0)) := by
    intro v _
    rw [Finset.sum_add_distrib]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_add_distrib, sum_and, sum_and]

omit [DecidableEq E] in
lemma res_d (c : Cfg V E) (A B : Finset V) (o : E → Bool) (hBA : B ⊆ A) :
    (c.res A o).d B = c.d B := by
  unfold Cfg.d
  rw [res_stb]
  show cut (c.F.filter (fun e => c.tl e ∈ A ∧ c.hd e ∈ A)) c.tl c.hd B + _ =
    cut c.F c.tl c.hd B + c.stb B
  unfold cut
  rw [Finset.sum_filter]
  have key : ∀ e ∈ c.F, chi c.tl c.hd B e =
      (if c.tl e ∈ A ∧ c.hd e ∈ A then chi c.tl c.hd B e else 0) +
      ((if src c.tl c.hd o e ∈ B ∧ dst c.tl c.hd o e ∉ A then 1 else 0) +
        (if dst c.tl c.hd o e ∈ B ∧ src c.tl c.hd o e ∉ A then 1 else 0)) := by
    intro e _
    have h1 : c.tl e ∈ B → c.tl e ∈ A := fun h => hBA h
    have h2 : c.hd e ∈ B → c.hd e ∈ A := fun h => hBA h
    unfold chi src dst
    cases ho : o e <;> by_cases t1 : c.tl e ∈ B <;> by_cases t2 : c.hd e ∈ B <;>
      by_cases t3 : c.tl e ∈ A <;> by_cases t4 : c.hd e ∈ A <;> simp_all
  rw [Finset.sum_congr rfl key]
  simp only [Finset.sum_add_distrib]
  ring

omit [DecidableEq E] in
lemma res_sd (c : Cfg V E) (A : Finset V) (o : E → Bool) :
    ∑ v ∈ A, ((c.res A o).so v - (c.res A o).si v) =
      ∑ v ∈ A, (c.so v - c.si v) + ∑ e ∈ c.F, flx c.tl c.hd o A e := by
  unfold Cfg.res
  simp only
  have h1 : ∀ v ∈ A,
      (c.so v + ∑ e ∈ c.F, (if src c.tl c.hd o e = v ∧ dst c.tl c.hd o e ∉ A then 1 else 0)) -
      (c.si v + ∑ e ∈ c.F, (if dst c.tl c.hd o e = v ∧ src c.tl c.hd o e ∉ A then 1 else 0)) =
      (c.so v - c.si v) +
      ∑ e ∈ c.F, ((if src c.tl c.hd o e = v ∧ dst c.tl c.hd o e ∉ A then (1 : ℤ) else 0) -
        (if dst c.tl c.hd o e = v ∧ src c.tl c.hd o e ∉ A then 1 else 0)) := by
    intro v _
    rw [Finset.sum_sub_distrib]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_sub_distrib, sum_and, sum_and]
  unfold flx
  by_cases t1 : src c.tl c.hd o e ∈ A <;> by_cases t2 : dst c.tl c.hd o e ∈ A <;>
    simp [t1, t2]

omit [DecidableEq E] in
lemma hyp_res (c : Cfg V E) (h : Hyp c) (A : Finset V) (hA : A ⊆ c.W)
    (o : E → Bool) (heq : c.d A = 4 + tt (c.d A) (c.b A))
    (hQ : (∑ e ∈ c.F, flx c.tl c.hd o A e - c.b A + ∑ v ∈ A, c.so v - ∑ v ∈ A, c.si v) % 3
      = 0) : Hyp (c.res A o) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    exact (Finset.mem_filter.1 he).2
  · intro v
    constructor
    · exact add_nonneg (h.nn v).1 (Finset.sum_nonneg (fun e _ => by split_ifs <;> omega))
    · exact add_nonneg (h.nn v).2 (Finset.sum_nonneg (fun e _ => by split_ifs <;> omega))
  · show (c.b A - ∑ v ∈ A, ((c.res A o).so v - (c.res A o).si v)) % 3 = 0
    rw [res_sd, Finset.sum_sub_distrib]
    omega
  · have hcut : cut (c.res A o).F (c.res A o).tl (c.res A o).hd A = 0 := by
      unfold cut
      apply Finset.sum_eq_zero
      intro e he
      have h1 := (Finset.mem_filter.1 he).2
      unfold chi
      show (if (c.tl e ∈ A ↔ c.hd e ∈ A) then (0 : ℤ) else 1) = 0
      simp [h1.1, h1.2]
    have hd := res_d c A A o (Finset.Subset.refl _)
    unfold Cfg.d at hd
    rw [hcut, zero_add] at hd
    show (c.res A o).stb A ≤ 4 + tt ((c.res A o).stb A) (c.b A)
    rw [hd]
    unfold Cfg.d at heq
    omega
  · intro B hB hne' hW
    have hB' : B ⊆ A := hB
    have hBW : B ≠ c.W := by
      intro hBW
      apply hW
      rw [hBW] at hB'
      exact hBW.trans (Finset.Subset.antisymm hB' hA)
    have hd := res_d c A B o hB'
    rcases h.hii B (hB'.trans hA) hne' hBW with h1 | ⟨h1, h2, h3⟩
    · left
      rw [hd]
      exact h1
    · right
      refine ⟨h1, h2, ?_⟩
      rw [hd]
      exact h3

omit [DecidableEq E] in
lemma ctr_inside (tl hd : E → V) (o : E → Bool) (e : E) (v : V) (A : Finset V)
    (h1 : tl e ∈ A) (h2 : hd e ∈ A) (hv : v ∉ A) : ctr tl hd o e v = 0 := by
  have t1 : tl e ≠ v := fun h => hv (h ▸ h1)
  have t2 : hd e ≠ v := fun h => hv (h ▸ h2)
  unfold ctr src dst
  cases ho : o e <;> simp [t1, t2]

omit [DecidableEq E] in
/-- Gluing an orientation of the contraction with one of the restriction. -/
lemma sol_glue (c : Cfg V E) (A : Finset V) (oH oR : E → Bool)
    (hH : ∀ v ∈ c.W, v ∉ A → (rb c.F c.tl c.hd oH v - c.β v + c.so v - c.si v) % 3 = 0)
    (hR : ∀ v ∈ A, (rb (c.res A oH).F c.tl c.hd oR v - c.β v + (c.res A oH).so v -
      (c.res A oH).si v) % 3 = 0) : Sol c := by
  refine ⟨fun e => if c.tl e ∈ A ∧ c.hd e ∈ A then oR e else oH e, fun v hv => ?_⟩
  by_cases hvA : v ∈ A
  · have key : ∀ e ∈ c.F,
        ctr c.tl c.hd (fun e => if c.tl e ∈ A ∧ c.hd e ∈ A then oR e else oH e) e v =
        (if c.tl e ∈ A ∧ c.hd e ∈ A then ctr c.tl c.hd oR e v else 0) +
        ((if src c.tl c.hd oH e = v ∧ dst c.tl c.hd oH e ∉ A then 1 else 0) -
          (if dst c.tl c.hd oH e = v ∧ src c.tl c.hd oH e ∉ A then 1 else 0)) := by
      intro e _
      by_cases hP : c.tl e ∈ A ∧ c.hd e ∈ A
      · rw [ctr_congr c.tl c.hd _ oR e v (if_pos hP), if_pos hP]
        have s1 : src c.tl c.hd oH e ∈ A := by
          unfold src
          split_ifs
          · exact hP.1
          · exact hP.2
        have s2 : dst c.tl c.hd oH e ∈ A := by
          unfold dst
          split_ifs
          · exact hP.2
          · exact hP.1
        simp [s1, s2]
      · rw [ctr_congr c.tl c.hd _ oH e v (if_neg hP), if_neg hP]
        unfold ctr src dst
        cases ho : oH e <;> by_cases t1 : c.tl e = v <;> by_cases t2 : c.hd e = v <;>
          simp_all
    have h1 := hR v hvA
    have h2 : rb c.F c.tl c.hd (fun e => if c.tl e ∈ A ∧ c.hd e ∈ A then oR e else oH e) v =
        rb (c.res A oH).F c.tl c.hd oR v +
        (∑ e ∈ c.F, (if src c.tl c.hd oH e = v ∧ dst c.tl c.hd oH e ∉ A then (1 : ℤ) else 0) -
          ∑ e ∈ c.F, (if dst c.tl c.hd oH e = v ∧ src c.tl c.hd oH e ∉ A then (1 : ℤ) else 0))
        := by
      unfold rb
      rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1
      show _ = ∑ e ∈ c.F.filter (fun e => c.tl e ∈ A ∧ c.hd e ∈ A), ctr c.tl c.hd oR e v
      rw [Finset.sum_filter]
    have h3 : (c.res A oH).so v = c.so v +
        ∑ e ∈ c.F, (if src c.tl c.hd oH e = v ∧ dst c.tl c.hd oH e ∉ A then 1 else 0) := rfl
    have h4 : (c.res A oH).si v = c.si v +
        ∑ e ∈ c.F, (if dst c.tl c.hd oH e = v ∧ src c.tl c.hd oH e ∉ A then 1 else 0) := rfl
    rw [h3, h4] at h1
    rw [h2]
    omega
  · have h1 := hH v hv hvA
    have h2 : rb c.F c.tl c.hd (fun e => if c.tl e ∈ A ∧ c.hd e ∈ A then oR e else oH e) v =
        rb c.F c.tl c.hd oH v := by
      unfold rb
      apply Finset.sum_congr rfl
      intro e _
      by_cases hP : c.tl e ∈ A ∧ c.hd e ∈ A
      · rw [ctr_inside c.tl c.hd _ e v A hP.1 hP.2 hvA, ctr_inside c.tl c.hd _ e v A hP.1 hP.2 hvA]
      · exact ctr_congr c.tl c.hd _ oH e v (if_neg hP)
    rw [h2]
    exact h1

omit [DecidableEq E] in
/-- Claim 1: a set of at least two live vertices, other than all of them, has two units of
slack in the cut condition. -/
lemma claim1 (c : Cfg V E) (ih : IH c) (h : Hyp c) (hns : ¬ Sol c) (A : Finset V)
    (hA : A ⊆ c.W) (hA2 : 2 ≤ A.card) (hne : A ≠ c.W) :
    6 + tt (c.d A) (c.b A) ≤ c.d A := by
  by_contra hlt
  apply hns
  have hpos : 0 < A.card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.1 hpos
  have hok : 4 + tt (c.d A) (c.b A) ≤ c.d A := by
    rcases h.hii A hA ⟨a, ha⟩ hne with h1 | ⟨h1, _, _⟩
    · exact h1
    · rw [h1, Finset.card_singleton] at hA2
      omega
  have hpar := tt_par (c.d A) (c.b A)
  have heq : c.d A = 4 + tt (c.d A) (c.b A) := by omega
  have hcardH : (c.con A a).W.card + (c.con A a).F.card < c.W.card + c.F.card := by
    show (insert a (c.W \ A)).card + c.F.card < c.W.card + c.F.card
    have h1 := Finset.card_insert_le a (c.W \ A)
    have h2 := Finset.card_sdiff_add_card_eq_card hA
    omega
  obtain ⟨oH, hoH⟩ := ih (c.con A a) hcardH (hyp_con c h A a ha hA hA2)
  have hQ : (∑ e ∈ c.F, flx c.tl c.hd oH A e - c.b A + ∑ v ∈ A, c.so v - ∑ v ∈ A, c.si v) % 3
      = 0 := by
    have h1 := hoH a (Finset.mem_insert_self _ _)
    have h2 : rb (c.con A a).F (c.con A a).tl (c.con A a).hd oH a =
        ∑ e ∈ c.F, flx c.tl c.hd oH A e := by
      unfold rb
      exact Finset.sum_congr rfl (fun e _ => con_ctr_a c A a ha oH e)
    have h3 : (c.con A a).β a = c.b A := if_pos rfl
    have h4 : (c.con A a).so a = ∑ v ∈ A, c.so v := if_pos rfl
    have h5 : (c.con A a).si a = ∑ v ∈ A, c.si v := if_pos rfl
    rw [h2, h3, h4, h5] at h1
    exact h1
  have hcardR : (c.res A oH).W.card + (c.res A oH).F.card < c.W.card + c.F.card := by
    show A.card + (c.F.filter (fun e => c.tl e ∈ A ∧ c.hd e ∈ A)).card < c.W.card + c.F.card
    have h1 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hA, hne⟩)
    have h2 := Finset.card_filter_le c.F (fun e => c.tl e ∈ A ∧ c.hd e ∈ A)
    omega
  obtain ⟨oR, hoR⟩ := ih (c.res A oH) hcardR (hyp_res c h A hA oH heq hQ)
  apply sol_glue c A oH oR
  · intro v hv hvA
    have hva : v ≠ a := fun hva => hvA (hva ▸ ha)
    have h1 := hoH v (Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hv, hvA⟩))
    have h2 : rb (c.con A a).F (c.con A a).tl (c.con A a).hd oH v = rb c.F c.tl c.hd oH v := by
      unfold rb
      exact Finset.sum_congr rfl (fun e _ => con_ctr_out c A a ha oH e v hvA)
    have h3 : (c.con A a).β v = c.β v := if_neg hva
    have h4 : (c.con A a).so v = c.so v := if_neg hva
    have h5 : (c.con A a).si v = c.si v := if_neg hva
    rw [h2, h3, h4, h5] at h1
    exact h1
  · intro v hv
    exact hoR v hv

/-- Delete the edge `e`, change the pre-oriented edges and balances at `x` and `y`, and make `w`
the exempt vertex. -/
def Cfg.del (c : Cfg V E) (e : E) (x y : V) (a1 b1 g1 a2 b2 g2 : ℤ) (w : V) : Cfg V E :=
  { c.adj x y a1 b1 g1 a2 b2 g2 with F := c.F.erase e, v0 := w }

lemma del_stb (c : Cfg V E) (e : E) (x y : V) (a1 b1 g1 a2 b2 g2 : ℤ) (w : V) (A : Finset V) :
    (c.del e x y a1 b1 g1 a2 b2 g2 w).stb A =
      c.stb A + ((if x ∈ A then a1 + b1 else 0) + (if y ∈ A then a2 + b2 else 0)) :=
  adj_stb c x y a1 b1 g1 a2 b2 g2 A

lemma del_b (c : Cfg V E) (e : E) (x y : V) (a1 b1 g1 a2 b2 g2 : ℤ) (w : V) (A : Finset V) :
    (c.del e x y a1 b1 g1 a2 b2 g2 w).b A =
      c.b A + ((if x ∈ A then g1 else 0) + (if y ∈ A then g2 else 0)) :=
  adj_b c x y a1 b1 g1 a2 b2 g2 A

lemma del_sd (c : Cfg V E) (e : E) (x y : V) (a1 b1 g1 a2 b2 g2 : ℤ) (w : V) (A : Finset V) :
    ∑ v ∈ A, ((c.del e x y a1 b1 g1 a2 b2 g2 w).so v - (c.del e x y a1 b1 g1 a2 b2 g2 w).si v) =
      ∑ v ∈ A, (c.so v - c.si v) +
        ((if x ∈ A then a1 - b1 else 0) + (if y ∈ A then a2 - b2 else 0)) :=
  adj_sd c x y a1 b1 g1 a2 b2 g2 A

lemma del_d (c : Cfg V E) (e : E) (x y : V) (a1 b1 g1 a2 b2 g2 : ℤ) (w : V) (he : e ∈ c.F)
    (A : Finset V) :
    (c.del e x y a1 b1 g1 a2 b2 g2 w).d A = c.d A - chi c.tl c.hd A e +
      ((if x ∈ A then a1 + b1 else 0) + (if y ∈ A then a2 + b2 else 0)) := by
  unfold Cfg.d
  rw [del_stb]
  show cut (c.F.erase e) c.tl c.hd A + _ = _
  unfold cut
  rw [Finset.sum_erase_eq_sub he]
  ring

omit [DecidableEq V] [DecidableEq E] in
lemma stb_single (c : Cfg V E) (v : V) : c.stb {v} = c.so v + c.si v := by
  unfold Cfg.stb
  rw [Finset.sum_singleton]

omit [DecidableEq V] [DecidableEq E] in
lemma b_single (c : Cfg V E) (v : V) : c.b {v} = c.β v := by
  unfold Cfg.b
  rw [Finset.sum_singleton]

omit [DecidableEq V] [DecidableEq E] in
lemma mem_of_ends (c : Cfg V E) (wf : ∀ e ∈ c.F, c.tl e ∈ c.W ∧ c.hd e ∈ c.W) (e : E)
    (he : e ∈ c.F) (x y : V) (h : Ends c.tl c.hd e x y) : x ∈ c.W ∧ y ∈ c.W := by
  have hw := wf e he
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]
    exact hw
  · rw [← h1, ← h2]
    exact ⟨hw.2, hw.1⟩

omit [DecidableEq E] in
lemma other_end (tl hd : E → V) (e : E) (u : V) (h : ¬ (tl e = u ↔ hd e = u)) :
    ∃ x, x ≠ u ∧ Ends tl hd e x u := by
  by_cases h1 : tl e = u
  · exact ⟨hd e, fun h2 => h ⟨fun _ => h2, fun _ => h1⟩, Or.inr ⟨h1, rfl⟩⟩
  · by_cases h2 : hd e = u
    · exact ⟨tl e, h1, Or.inl ⟨rfl, h2⟩⟩
    · exact absurd ⟨fun h3 => absurd h3 h1, fun h3 => absurd h3 h2⟩ h

omit [DecidableEq V] in
lemma two_le_of_ne {A : Finset V} {x y : V} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    2 ≤ A.card :=
  Finset.one_lt_card.2 ⟨x, hx, y, hy, hxy⟩

/-- The setting of Claim 2: `u` has set function 0 and every other set satisfies the cut
condition. -/
structure Ctx2 (c : Cfg V E) (u : V) : Prop where
  ih : IH c
  h : Hyp c
  hW2 : 2 ≤ c.W.card
  H6 : ∀ A, A ⊆ c.W → 2 ≤ A.card → A ≠ c.W → 6 + tt (c.d A) (c.b A) ≤ c.d A
  hu : u ∈ c.W
  hbu : c.b {u} % 3 = 0
  hdu : c.d {u} % 2 = 0
  hU : ∀ A, A ⊆ c.W → A.Nonempty → A ≠ c.W → A ≠ {u} → 4 + tt (c.d A) (c.b A) ≤ c.d A

omit [DecidableEq E] in
/-- Hypotheses of a modified configuration in which `u` becomes the exempt vertex and every
degree stays or drops by 2. -/
lemma hyp_ex (c c' : Cfg V E) (u : V) (X : Ctx2 c u) (hW : c'.W = c.W) (hv0 : c'.v0 = u)
    (wf' : ∀ e ∈ c'.F, c'.tl e ∈ c.W ∧ c'.hd e ∈ c.W) (nn' : ∀ v, 0 ≤ c'.so v ∧ 0 ≤ c'.si v)
    (h0' : (c'.b c.W - ∑ v ∈ c.W, (c'.so v - c'.si v)) % 3 = 0)
    (hi' : c'.stb c.W ≤ 4 + tt (c'.stb c.W) (c'.b c.W))
    (hb : ∀ A, c'.b A = c.b A)
    (hd : ∀ A, A ⊆ c.W → c'.d A = c.d A ∨
      (c'.d A = c.d A - 2 ∧ (A = {u} ∨ 2 ≤ A.card ∨ 6 + tt (c.d A) (c.b A) ≤ c.d A))) :
    Hyp c' := by
  refine ⟨?_, nn', ?_, ?_, ?_⟩
  · rw [hW]
    exact wf'
  · rw [hW]
    exact h0'
  · rw [hW]
    exact hi'
  · intro A hA hne hAW
    rw [hW] at hA hAW
    rw [hb A, hv0]
    rcases hd A hA with h1 | ⟨h1, h2⟩
    · rw [h1]
      by_cases hAu : A = {u}
      · right
        refine ⟨hAu, ?_, ?_⟩
        · rw [hAu]
          exact X.hbu
        · rw [hAu]
          exact X.hdu
      · left
        exact X.hU A hA hne hAW hAu
    · rw [h1]
      rcases h2 with h2 | h2 | h2
      · right
        refine ⟨h2, ?_, ?_⟩
        · rw [h2]
          exact X.hbu
        · have h3 := X.hdu
          rw [h2]
          omega
      · left
        exact ar_m2 _ _ _ (X.H6 A hA h2 hAW) rfl
      · left
        exact ar_m2 _ _ _ h2 rfl

/-- Claim 2, a pre-oriented edge at `u` and an edge `e` from `u` to `x`: move the pre-oriented
edge to `x` and delete `e`. -/
lemma claim2_stub (c : Cfg V E) (u : V) (X : Ctx2 c u) (e : E) (he : e ∈ c.F) (x : V)
    (hxu : x ≠ u) (hE : Ends c.tl c.hd e x u) (p q : ℤ)
    (hpq : (p = 1 ∧ q = 0 ∧ 1 ≤ c.so u) ∨ (p = 0 ∧ q = 1 ∧ 1 ≤ c.si u)) : Sol c := by
  have hx : x ∈ c.W := (mem_of_ends c X.h.wf e he x u hE).1
  have hp : p + q = 1 ∧ 0 ≤ p ∧ 0 ≤ q ∧ p ≤ c.so u ∧ q ≤ c.si u := by
    have := X.h.nn u
    omega
  have hyp' : Hyp (c.del e u x (-p) (-q) 0 p q 0 u) := by
    apply hyp_ex c (c.del e u x (-p) (-q) 0 p q 0 u) u X rfl rfl
    · intro e' he'
      have he'' : e' ∈ c.F.erase e := he'
      exact X.h.wf e' (Finset.mem_of_mem_erase he'')
    · intro v
      show 0 ≤ c.so v + ((if v = u then -p else 0) + (if v = x then p else 0)) ∧
        0 ≤ c.si v + ((if v = u then -q else 0) + (if v = x then q else 0))
      have hn := X.h.nn v
      by_cases hvu : v = u
      · rw [hvu] at hn ⊢
        rw [if_pos rfl, if_pos rfl, if_neg hxu.symm, if_neg hxu.symm]
        constructor <;> omega
      · rw [if_neg hvu, if_neg hvu]
        constructor <;> split_ifs <;> omega
    · rw [del_b, del_sd]
      simp only [if_pos X.hu, if_pos hx]
      have h0 := X.h.h0
      omega
    · rw [del_b, del_stb]
      simp only [if_pos X.hu, if_pos hx]
      have hi := X.h.hi
      have e1 : c.stb c.W + (-p + -q + (p + q)) = c.stb c.W := by ring
      have e2 : c.b c.W + ((0 : ℤ) + 0) = c.b c.W := by ring
      rw [e1, e2]
      exact hi
    · intro A
      rw [del_b]
      split_ifs <;> ring
    · intro A hA
      rw [del_d c e u x (-p) (-q) 0 p q 0 u he A, chi_ends c.tl c.hd A e x u hE]
      by_cases huA : u ∈ A <;> by_cases hxA : x ∈ A
      · left
        simp only [huA, hxA, if_true]
        omega
      · right
        refine ⟨?_, ?_⟩
        · simp only [huA, hxA, if_true, if_false, iff_true]
          omega
        · rcases single_or_two huA with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
      · left
        simp only [huA, hxA, if_true, if_false, iff_false, not_true_eq_false]
        omega
      · left
        simp only [huA, hxA, if_true, if_false, iff_self]
        omega
  have hcard : (c.del e u x (-p) (-q) 0 p q 0 u).W.card + (c.del e u x (-p) (-q) 0 p q 0 u).F.card
      < c.W.card + c.F.card := by
    show c.W.card + (c.F.erase e).card < c.W.card + c.F.card
    have := Finset.card_erase_lt_of_mem he
    omega
  have hs := X.ih _ hcard hyp'
  rcases hpq with ⟨hp1, hq0, _⟩ | ⟨hp0, hq1, _⟩
  · apply sol_del c (c.del e u x (-p) (-q) 0 p q 0 u) e x u he hxu hE rfl rfl rfl rfl _ hs
    intro v
    show c.β v + ((if v = u then 0 else 0) + (if v = x then 0 else 0)) -
      (c.so v + ((if v = u then -p else 0) + (if v = x then p else 0))) +
      (c.si v + ((if v = u then -q else 0) + (if v = x then q else 0))) = _
    split_ifs <;> omega
  · apply sol_del c (c.del e u x (-p) (-q) 0 p q 0 u) e u x he hxu.symm (Or.symm hE) rfl rfl
      rfl rfl _ hs
    intro v
    show c.β v + ((if v = u then 0 else 0) + (if v = x then 0 else 0)) -
      (c.so v + ((if v = u then -p else 0) + (if v = x then p else 0))) +
      (c.si v + ((if v = u then -q else 0) + (if v = x then q else 0))) = _
    split_ifs <;> omega

omit [DecidableEq E] in
/-- Claim 2, all edges at `u` are pre-oriented: impossible. -/
lemma claim2_iso (c : Cfg V E) (u : V) (X : Ctx2 c u) (hcut : cut c.F c.tl c.hd {u} = 0)
    (hs : 1 ≤ c.so u + c.si u) : False := by
  have hne : (c.W.erase u).Nonempty := by
    apply Finset.card_pos.1
    rw [Finset.card_erase_of_mem X.hu]
    have := X.hW2
    omega
  have hneW : c.W.erase u ≠ c.W := by
    intro h
    have h1 : u ∈ c.W.erase u := by
      rw [h]
      exact X.hu
    exact (Finset.mem_erase.1 h1).1 rfl
  have hneu : c.W.erase u ≠ {u} := by
    intro h
    have h1 : u ∈ c.W.erase u := by
      rw [h]
      exact Finset.mem_singleton_self u
    exact (Finset.mem_erase.1 h1).1 rfl
  have hU := X.hU (c.W.erase u) (Finset.erase_subset _ _) hne hneW hneu
  have hc : cut c.F c.tl c.hd (c.W.erase u) = 0 := by
    rw [← Finset.sdiff_singleton_eq_erase, cut_compl _ _ _ _ _ X.h.wf, hcut]
  have hst : c.stb (c.W.erase u) = c.stb c.W - (c.so u + c.si u) :=
    Finset.sum_erase_eq_sub X.hu
  have hb : c.b (c.W.erase u) = c.b c.W - c.β u := Finset.sum_erase_eq_sub X.hu
  have hdu := X.hdu
  have hbu := X.hbu
  have hi := X.h.hi
  rw [b_single] at hbu
  unfold Cfg.d at hdu hU
  rw [hcut, stb_single] at hdu
  rw [hc, hst, hb] at hU
  unfold tt at hU hi
  split_ifs at hU hi <;> omega

/-- Deleting an isolated vertex. -/
def Cfg.rmv (c : Cfg V E) (u : V) : Cfg V E :=
  { c with W := c.W.erase u, F := c.F.filter (fun e => c.tl e ≠ u) }

omit [DecidableEq E] in
lemma loops_of_cut (c : Cfg V E) (u : V) (hcut : cut c.F c.tl c.hd {u} = 0) :
    ∀ e ∈ c.F, (c.tl e = u ↔ c.hd e = u) := by
  intro e he
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => chi_nonneg c.tl c.hd {u} e)).1 hcut e he
  unfold chi at h1
  by_contra hne
  rw [if_neg (by simpa using hne)] at h1
  exact absurd h1 one_ne_zero

omit [DecidableEq E] in
/-- Claim 2, `u` is isolated: delete it. -/
lemma claim2_rmv (c : Cfg V E) (u : V) (X : Ctx2 c u) (hcut : cut c.F c.tl c.hd {u} = 0)
    (hso : c.so u = 0) (hsi : c.si u = 0) : Sol c := by
  have hl := loops_of_cut c u hcut
  have hcutB : ∀ B : Finset V, u ∉ B →
      cut (c.F.filter (fun e => c.tl e ≠ u)) c.tl c.hd B = cut c.F c.tl c.hd B := by
    intro B huB
    unfold cut
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    by_cases ht : c.tl e = u
    · have hh := (hl e he).1 ht
      rw [if_neg (not_not.2 ht)]
      unfold chi
      rw [ht, hh, if_pos Iff.rfl]
    · rw [if_pos ht]
  have hbu : c.β u % 3 = 0 := by
    have := X.hbu
    rwa [b_single] at this
  have hyp' : Hyp (c.rmv u) := by
    refine ⟨?_, X.h.nn, ?_, ?_, ?_⟩
    · intro e he
      have he' := Finset.mem_filter.1 he
      have hw := X.h.wf e he'.1
      have hh : c.hd e ≠ u := fun hh => he'.2 ((hl e he'.1).2 hh)
      exact ⟨Finset.mem_erase.2 ⟨he'.2, hw.1⟩, Finset.mem_erase.2 ⟨hh, hw.2⟩⟩
    · show (c.b (c.W.erase u) - ∑ v ∈ c.W.erase u, (c.so v - c.si v)) % 3 = 0
      have h0 := X.h.h0
      unfold Cfg.b at h0 ⊢
      rw [Finset.sum_erase_eq_sub X.hu, Finset.sum_erase_eq_sub X.hu, hso, hsi]
      omega
    · show c.stb (c.W.erase u) ≤ 4 + tt (c.stb (c.W.erase u)) (c.b (c.W.erase u))
      have hi := X.h.hi
      have e1 : c.stb (c.W.erase u) = c.stb c.W := by
        unfold Cfg.stb
        rw [Finset.sum_erase_eq_sub X.hu, hso, hsi]
        ring
      have e2 : c.b (c.W.erase u) = c.b c.W - c.β u := Finset.sum_erase_eq_sub X.hu
      rw [e1, e2]
      unfold tt at hi ⊢
      split_ifs at hi ⊢ <;> omega
    · intro B hB hne hBW
      have hB' : B ⊆ c.W.erase u := hB
      have huB : u ∉ B := fun h => (Finset.mem_erase.1 (hB' h)).1 rfl
      left
      show 4 + tt (cut (c.F.filter (fun e => c.tl e ≠ u)) c.tl c.hd B + c.stb B) (c.b B) ≤
        cut (c.F.filter (fun e => c.tl e ≠ u)) c.tl c.hd B + c.stb B
      rw [hcutB B huB]
      refine X.hU B (hB'.trans (Finset.erase_subset _ _)) hne ?_ ?_
      · intro h
        apply huB
        rw [h]
        exact X.hu
      · intro h
        apply huB
        rw [h]
        exact Finset.mem_singleton_self u
  have hcard : (c.rmv u).W.card + (c.rmv u).F.card < c.W.card + c.F.card := by
    show (c.W.erase u).card + (c.F.filter (fun e => c.tl e ≠ u)).card < c.W.card + c.F.card
    have h1 := Finset.card_erase_lt_of_mem X.hu
    have h2 := Finset.card_filter_le c.F (fun e => c.tl e ≠ u)
    omega
  obtain ⟨o, ho⟩ := X.ih (c.rmv u) hcard hyp'
  have hrb : ∀ w, w ≠ u →
      rb (c.F.filter (fun e => c.tl e ≠ u)) c.tl c.hd o w = rb c.F c.tl c.hd o w := by
    intro w hw
    unfold rb
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    by_cases ht : c.tl e = u
    · rw [if_neg (not_not.2 ht), ctr_inside c.tl c.hd o e w {u}
        (Finset.mem_singleton.2 ht) (Finset.mem_singleton.2 ((hl e he).1 ht))
        (fun h => hw (Finset.mem_singleton.1 h))]
    · rw [if_pos ht]
  have hall : ∀ w ∈ c.W, w ≠ u →
      (rb c.F c.tl c.hd o w - c.β w + c.so w - c.si w) % 3 = 0 := by
    intro w hw hwu
    have h3 : (rb (c.F.filter (fun e => c.tl e ≠ u)) c.tl c.hd o w - c.β w + c.so w -
        c.si w) % 3 = 0 := ho w (Finset.mem_erase.2 ⟨hwu, hw⟩)
    rw [hrb w hwu] at h3
    exact h3
  refine ⟨o, fun v hv => ?_⟩
  by_cases hvu : v = u
  · rw [hvu]
    exact sol_but_one c X.h.wf X.h.h0 o u X.hu hall
  · exact hall v hv hvu

/-- Lifting the edges `e1 = xu` and `e2 = uy`: `e1` now joins `x` and `y`, `e2` is deleted, and
`u` becomes the exempt vertex. If `x = y` the new edge is a loop. -/
def Cfg.lift (c : Cfg V E) (e1 e2 : E) (x y u : V) : Cfg V E :=
  { c with
    F := c.F.erase e2
    tl := Function.update c.tl e1 x
    hd := Function.update c.hd e1 y
    v0 := u }

lemma lift_corr (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] (n : ℤ) :
    n - (if (P ↔ R) then 0 else 1) - (if (R ↔ Q) then 0 else 1) + (if (P ↔ Q) then 0 else 1) =
      if (P ∧ Q ∧ ¬ R) ∨ (¬ P ∧ ¬ Q ∧ R) then n - 2 else n := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR] <;> ring

lemma lift_d (c : Cfg V E) (e1 e2 : E) (x y u : V) (h1 : e1 ∈ c.F) (h2 : e2 ∈ c.F)
    (hne : e1 ≠ e2) (hE1 : Ends c.tl c.hd e1 x u) (hE2 : Ends c.tl c.hd e2 u y)
    (A : Finset V) :
    (c.lift e1 e2 x y u).d A = c.d A - (if (x ∈ A ↔ u ∈ A) then 0 else 1) -
      (if (u ∈ A ↔ y ∈ A) then 0 else 1) + (if (x ∈ A ↔ y ∈ A) then 0 else 1) := by
  have h1' : e1 ∈ c.F.erase e2 := Finset.mem_erase.2 ⟨hne, h1⟩
  have hL : ∑ e ∈ c.F.erase e2, chi (Function.update c.tl e1 x) (Function.update c.hd e1 y) A e =
      chi (Function.update c.tl e1 x) (Function.update c.hd e1 y) A e1 +
        ∑ e ∈ (c.F.erase e2).erase e1,
          chi (Function.update c.tl e1 x) (Function.update c.hd e1 y) A e :=
    (Finset.add_sum_erase _ _ h1').symm
  have hR : ∑ e ∈ c.F, chi c.tl c.hd A e = chi c.tl c.hd A e2 +
      (chi c.tl c.hd A e1 + ∑ e ∈ (c.F.erase e2).erase e1, chi c.tl c.hd A e) := by
    rw [Finset.add_sum_erase _ _ h1', Finset.add_sum_erase _ _ h2]
  have hrest : ∑ e ∈ (c.F.erase e2).erase e1,
      chi (Function.update c.tl e1 x) (Function.update c.hd e1 y) A e =
      ∑ e ∈ (c.F.erase e2).erase e1, chi c.tl c.hd A e := by
    apply Finset.sum_congr rfl
    intro e he
    unfold chi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he),
      Function.update_of_ne (Finset.ne_of_mem_erase he)]
  have hnew : chi (Function.update c.tl e1 x) (Function.update c.hd e1 y) A e1 =
      if (x ∈ A ↔ y ∈ A) then 0 else 1 := by
    unfold chi
    rw [Function.update_self, Function.update_self]
  unfold Cfg.d
  show cut (c.F.erase e2) (Function.update c.tl e1 x) (Function.update c.hd e1 y) A + c.stb A = _
  unfold cut
  rw [hL, hR, hrest, hnew, chi_ends c.tl c.hd A e1 x u hE1, chi_ends c.tl c.hd A e2 u y hE2]
  ring

lemma sol_lift (c : Cfg V E) (e1 e2 : E) (x y u : V) (h1 : e1 ∈ c.F) (h2 : e2 ∈ c.F)
    (hne : e1 ≠ e2) (hE1 : Ends c.tl c.hd e1 x u) (hE2 : Ends c.tl c.hd e2 u y) (hxu : x ≠ u)
    (hyu : y ≠ u) (hs : Sol (c.lift e1 e2 x y u)) : Sol c := by
  obtain ⟨o', ho'⟩ := hs
  have h1' : e1 ∈ c.F.erase e2 := Finset.mem_erase.2 ⟨hne, h1⟩
  refine ⟨Function.update (Function.update o' e1
      (if o' e1 then decide (c.tl e1 = x) else decide (c.tl e1 = u))) e2
      (if o' e1 then decide (c.tl e2 = u) else decide (c.tl e2 = y)), fun v hv => ?_⟩
  have hv' : (rb (c.F.erase e2) (Function.update c.tl e1 x) (Function.update c.hd e1 y) o' v -
      c.β v + c.so v - c.si v) % 3 = 0 := ho' v hv
  have hrb : rb c.F c.tl c.hd (Function.update (Function.update o' e1
      (if o' e1 then decide (c.tl e1 = x) else decide (c.tl e1 = u))) e2
      (if o' e1 then decide (c.tl e2 = u) else decide (c.tl e2 = y))) v =
      rb (c.F.erase e2) (Function.update c.tl e1 x) (Function.update c.hd e1 y) o' v := by
    unfold rb
    rw [← Finset.add_sum_erase c.F _ h2, ← Finset.add_sum_erase (c.F.erase e2) _ h1',
      ← Finset.add_sum_erase (c.F.erase e2) _ h1']
    have hrest : ∀ e ∈ (c.F.erase e2).erase e1,
        ctr c.tl c.hd (Function.update (Function.update o' e1
          (if o' e1 then decide (c.tl e1 = x) else decide (c.tl e1 = u))) e2
          (if o' e1 then decide (c.tl e2 = u) else decide (c.tl e2 = y))) e v =
        ctr (Function.update c.tl e1 x) (Function.update c.hd e1 y) o' e v := by
      intro e he
      have hee1 : e ≠ e1 := Finset.ne_of_mem_erase he
      have hee2 : e ≠ e2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase he)
      unfold ctr src dst
      rw [Function.update_of_ne hee2, Function.update_of_ne hee1, Function.update_of_ne hee1,
        Function.update_of_ne hee1]
    rw [Finset.sum_congr rfl hrest, ← add_assoc]
    congr 1
    cases ho : o' e1
    · rw [ctr_dir c.tl c.hd _ e2 y u v (Or.symm hE2) hyu (by rw [Function.update_self]; simp),
        ctr_dir c.tl c.hd _ e1 u x v (Or.symm hE1) hxu.symm
          (by rw [Function.update_of_ne hne, Function.update_self]; simp)]
      unfold ctr src dst
      rw [Function.update_self, Function.update_self]
      simp [ho]
    · rw [ctr_dir c.tl c.hd _ e2 u y v hE2 hyu.symm (by rw [Function.update_self]; simp),
        ctr_dir c.tl c.hd _ e1 x u v hE1 hxu
          (by rw [Function.update_of_ne hne, Function.update_self]; simp)]
      unfold ctr src dst
      rw [Function.update_self, Function.update_self]
      simp [ho]
  rw [hrb]
  exact hv'

/-- Claim 2, two edges `e1 = xu`, `e2 = uy` at `u` (with `x = y` allowed when `x` has slack):
lift them. -/
lemma claim2_lift (c : Cfg V E) (u : V) (X : Ctx2 c u) (e1 e2 : E) (x y : V) (h1 : e1 ∈ c.F)
    (h2 : e2 ∈ c.F) (hne : e1 ≠ e2) (hE1 : Ends c.tl c.hd e1 x u)
    (hE2 : Ends c.tl c.hd e2 u y) (hxu : x ≠ u) (hyu : y ≠ u)
    (hx6 : x = y → 6 + tt (c.d {x}) (c.b {x}) ≤ c.d {x}) : Sol c := by
  have hx : x ∈ c.W := (mem_of_ends c X.h.wf e1 h1 x u hE1).1
  have hy : y ∈ c.W := (mem_of_ends c X.h.wf e2 h2 u y hE2).2
  apply sol_lift c e1 e2 x y u h1 h2 hne hE1 hE2 hxu hyu
  apply X.ih
  · show c.W.card + (c.F.erase e2).card < c.W.card + c.F.card
    have := Finset.card_erase_lt_of_mem h2
    omega
  · apply hyp_ex c (c.lift e1 e2 x y u) u X rfl rfl
    · intro e he
      have he' : e ∈ c.F.erase e2 := he
      have hw := X.h.wf e (Finset.mem_of_mem_erase he')
      show Function.update c.tl e1 x e ∈ c.W ∧ Function.update c.hd e1 y e ∈ c.W
      by_cases hee : e = e1
      · rw [hee, Function.update_self, Function.update_self]
        exact ⟨hx, hy⟩
      · rw [Function.update_of_ne hee, Function.update_of_ne hee]
        exact hw
    · exact X.h.nn
    · exact X.h.h0
    · exact X.h.hi
    · intro A
      rfl
    · intro A hA
      rw [lift_d c e1 e2 x y u h1 h2 hne hE1 hE2 A, lift_corr]
      split_ifs with hcase
      · right
        refine ⟨rfl, ?_⟩
        rcases hcase with ⟨hxA, hyA, _⟩ | ⟨_, _, huA⟩
        · by_cases hxy : x = y
          · rcases single_or_two hxA with h3 | h3
            · right
              right
              rw [h3]
              exact hx6 hxy
            · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inl (two_le_of_ne hxA hyA hxy))
        · rcases single_or_two huA with h3 | h3
          · exact Or.inl h3
          · exact Or.inr (Or.inl h3)
      · left
        rfl

/-- Claim 2, two live vertices and no pre-oriented edge at `u`: orient half of the edges at `u`
each way. -/
lemma claim2_small (c : Cfg V E) (u : V) (X : Ctx2 c u) (hW : c.W.card = 2) (hso : c.so u = 0)
    (hsi : c.si u = 0) : Sol c := by
  have hcut : cut c.F c.tl c.hd {u} =
      ((c.F.filter (fun e => ¬ (c.tl e = u ↔ c.hd e = u))).card : ℤ) := by
    unfold cut chi
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [Finset.mem_singleton]
    split_ifs <;> simp
  have hdu := X.hdu
  unfold Cfg.d at hdu
  rw [stb_single, hso, hsi, hcut] at hdu
  obtain ⟨S, hSF, hSk⟩ := Finset.exists_subset_card_eq
    (s := c.F.filter (fun e => ¬ (c.tl e = u ↔ c.hd e = u)))
    (n := (c.F.filter (fun e => ¬ (c.tl e = u ↔ c.hd e = u))).card / 2) (by omega)
  have key : ∀ e ∈ c.F,
      ctr c.tl c.hd (fun e => if e ∈ S then decide (c.tl e = u) else decide (c.hd e = u)) e u =
      if ¬ (c.tl e = u ↔ c.hd e = u) then ((if e ∈ S then 2 else 0) - 1) else 0 := by
    intro e _
    have hS : e ∈ S → ¬ (c.tl e = u ↔ c.hd e = u) := fun h => (Finset.mem_filter.1 (hSF h)).2
    unfold ctr src dst
    by_cases t1 : c.tl e = u <;> by_cases t2 : c.hd e = u <;> by_cases t3 : e ∈ S <;>
      simp_all
  have hrb : rb c.F c.tl c.hd
      (fun e => if e ∈ S then decide (c.tl e = u) else decide (c.hd e = u)) u = 0 := by
    unfold rb
    rw [Finset.sum_congr rfl key, ← Finset.sum_filter, Finset.sum_sub_distrib,
      Finset.sum_ite_mem, Finset.inter_eq_right.2 hSF, Finset.sum_const, Finset.sum_const, hSk]
    simp only [nsmul_eq_mul, mul_one]
    push_cast
    omega
  have hbu := X.hbu
  rw [b_single] at hbu
  have hu_sol : (rb c.F c.tl c.hd
      (fun e => if e ∈ S then decide (c.tl e = u) else decide (c.hd e = u)) u -
      c.β u + c.so u - c.si u) % 3 = 0 := by
    rw [hrb, hso, hsi]
    omega
  refine ⟨fun e => if e ∈ S then decide (c.tl e = u) else decide (c.hd e = u), fun v hv => ?_⟩
  by_cases hvu : v = u
  · rw [hvu]
    exact hu_sol
  · apply sol_but_one c X.h.wf X.h.h0 _ v hv
    intro w hw hwv
    by_cases hwu : w = u
    · rw [hwu]
      exact hu_sol
    · exfalso
      have h3 : 2 < c.W.card :=
        Finset.two_lt_card.2 ⟨u, X.hu, v, hv, w, hw, Ne.symm hvu, Ne.symm hwu, Ne.symm hwv⟩
      omega

omit [DecidableEq E] in
/-- If all edges at the stubless vertex `u` go to `x`, then `x` has slack. -/
lemma par_slack (c : Cfg V E) (u : V) (X : Ctx2 c u) (x : V) (hx : x ∈ c.W) (hxu : x ≠ u)
    (hso : c.so u = 0) (hsi : c.si u = 0)
    (hall : ∀ e ∈ c.F, ¬ (c.tl e = u ↔ c.hd e = u) → Ends c.tl c.hd e x u)
    (hW3 : c.W.card ≠ 2) : 6 + tt (c.d {x}) (c.b {x}) ≤ c.d {x} := by
  have hcut : cut c.F c.tl c.hd {x} = cut c.F c.tl c.hd {x, u} + cut c.F c.tl c.hd {u} := by
    unfold cut
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    by_cases hl : (c.tl e = u ↔ c.hd e = u)
    · unfold chi
      by_cases t1 : c.tl e = u
      · have t2 := hl.1 t1
        simp [t1, t2, hxu.symm]
      · have t2 : c.hd e ≠ u := fun h => t1 (hl.2 h)
        simp [t1, t2]
    · have hE := hall e he hl
      rw [chi_ends c.tl c.hd _ e x u hE, chi_ends c.tl c.hd _ e x u hE,
        chi_ends c.tl c.hd _ e x u hE]
      simp [hxu, hxu.symm]
  have hsub : ({x, u} : Finset V) ⊆ c.W := by
    intro v hv
    rw [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv
    · rw [hv]
      exact hx
    · rw [hv]
      exact X.hu
  have hc2 : ({x, u} : Finset V).card = 2 := Finset.card_pair hxu
  have hneW : ({x, u} : Finset V) ≠ c.W := by
    intro h
    rw [h] at hc2
    exact hW3 hc2
  have h6 := X.H6 {x, u} hsub (by omega) hneW
  have hd1 : c.d {x} = c.d {x, u} + c.d {u} := by
    unfold Cfg.d Cfg.stb
    rw [hcut, Finset.sum_pair hxu, Finset.sum_singleton, Finset.sum_singleton, hso, hsi]
    ring
  have hb1 : c.b {x, u} = c.b {x} + c.b {u} := by
    unfold Cfg.b
    rw [Finset.sum_pair hxu, Finset.sum_singleton, Finset.sum_singleton]
  have hdu := X.hdu
  have hbu := X.hbu
  have hdn : 0 ≤ c.d {u} := by
    unfold Cfg.d
    rw [stb_single, hso, hsi]
    have := cut_nonneg c.F c.tl c.hd {u}
    omega
  rw [hb1] at h6
  rw [hd1]
  unfold tt at h6 ⊢
  split_ifs at h6 ⊢ <;> omega

/-- Claim 2 in its setting: the configuration is reducible. -/
lemma claim2_core (c : Cfg V E) (u : V) (X : Ctx2 c u) : Sol c := by
  have hnn := X.h.nn u
  by_cases hcut : cut c.F c.tl c.hd {u} = 0
  · by_cases hst : c.so u + c.si u = 0
    · exact claim2_rmv c u X hcut (by omega) (by omega)
    · exact (claim2_iso c u X hcut (by omega)).elim
  · obtain ⟨e1, he1, hnl⟩ := cut_pos _ _ _ _ hcut
    rw [Finset.mem_singleton, Finset.mem_singleton] at hnl
    obtain ⟨x, hxu, hE1⟩ := other_end c.tl c.hd e1 u hnl
    by_cases hso : 1 ≤ c.so u
    · exact claim2_stub c u X e1 he1 x hxu hE1 1 0 (Or.inl ⟨rfl, rfl, hso⟩)
    · by_cases hsi : 1 ≤ c.si u
      · exact claim2_stub c u X e1 he1 x hxu hE1 0 1 (Or.inr ⟨rfl, rfl, hsi⟩)
      · have hso0 : c.so u = 0 := by omega
        have hsi0 : c.si u = 0 := by omega
        by_cases hW : c.W.card = 2
        · exact claim2_small c u X hW hso0 hsi0
        · by_cases hall : ∀ e ∈ c.F, ¬ (c.tl e = u ↔ c.hd e = u) → Ends c.tl c.hd e x u
          · have hx : x ∈ c.W := (mem_of_ends c X.h.wf e1 he1 x u hE1).1
            have hdu := X.hdu
            unfold Cfg.d at hdu
            rw [stb_single, hso0, hsi0] at hdu
            have hcn := cut_nonneg c.F c.tl c.hd {u}
            have hsplit := Finset.add_sum_erase c.F (chi c.tl c.hd {u}) he1
            have hchi1 : chi c.tl c.hd {u} e1 = 1 := by
              rw [chi_ends c.tl c.hd _ e1 x u hE1]
              simp [hxu]
            have hrest : cut (c.F.erase e1) c.tl c.hd {u} ≠ 0 := by
              unfold cut at hcut hdu hcn ⊢
              omega
            obtain ⟨e2, he2, hnl2⟩ := cut_pos _ _ _ _ hrest
            rw [Finset.mem_singleton, Finset.mem_singleton] at hnl2
            have he2' := Finset.mem_of_mem_erase he2
            have hE2 := hall e2 he2' hnl2
            exact claim2_lift c u X e1 e2 x x he1 he2' (Finset.ne_of_mem_erase he2).symm hE1
              (Or.symm hE2) hxu hxu (fun _ => par_slack c u X x hx hxu hso0 hsi0 hall hW)
          · simp only [not_forall] at hall
            obtain ⟨e2, he2, hnl2, hnE⟩ := hall
            obtain ⟨y, hyu, hE2⟩ := other_end c.tl c.hd e2 u hnl2
            have hxy : x ≠ y := by
              intro h
              rw [← h] at hE2
              exact hnE hE2
            have hne : e1 ≠ e2 := by
              intro h
              rw [← h] at hnE
              exact hnE hE1
            exact claim2_lift c u X e1 e2 x y he1 he2 hne hE1 (Or.symm hE2) hxu hyu
              (fun h => absurd h hxy)

/-- Claim 2: in a minimal counterexample no live vertex has set function 0. -/
lemma claim2 (c : Cfg V E) (ih : IH c) (h : Hyp c) (hns : ¬ Sol c) :
    ∀ v ∈ c.W, ¬ (c.b {v} % 3 = 0 ∧ c.d {v} % 2 = 0) := by
  intro w hw hz
  apply hns
  have H6 := claim1 c ih h hns
  have hW2 := two_le_card c h hns
  by_cases hex : c.v0 ∈ c.W ∧ c.b {c.v0} % 3 = 0 ∧ c.d {c.v0} % 2 = 0
  · refine claim2_core c c.v0 ⟨ih, h, hW2, H6, hex.1, hex.2.1, hex.2.2, ?_⟩
    intro A hA hne hAW hAu
    rcases h.hii A hA hne hAW with h1 | ⟨h1, _, _⟩
    · exact h1
    · exact absurd h1 hAu
  · refine claim2_core c w ⟨ih, h, hW2, H6, hw, hz.1, hz.2, ?_⟩
    intro A hA hne hAW _
    rcases h.hii A hA hne hAW with h1 | ⟨h1, h2, h3⟩
    · exact h1
    · exfalso
      apply hex
      rw [h1] at hA h2 h3
      exact ⟨Finset.singleton_subset_iff.1 hA, h2, h3⟩

/-- After Claim 2 the cut condition holds without exemption. -/
lemma hall_of (c : Cfg V E) (ih : IH c) (h : Hyp c) (hns : ¬ Sol c) :
    ∀ A, A ⊆ c.W → A.Nonempty → A ≠ c.W → 4 + tt (c.d A) (c.b A) ≤ c.d A := by
  intro A hA hne hAW
  rcases h.hii A hA hne hAW with h1 | ⟨h1, h3, h4⟩
  · exact h1
  · exfalso
    rw [h1] at hA h3 h4
    exact claim2 c ih h hns c.v0 (Finset.singleton_subset_iff.1 hA) ⟨h3, h4⟩

omit [DecidableEq E] in
/-- Hypotheses of a modified configuration on the same live vertices, without exemption. -/
lemma hyp_mk (c c' : Cfg V E) (hW : c'.W = c.W)
    (wf' : ∀ e ∈ c'.F, c'.tl e ∈ c.W ∧ c'.hd e ∈ c.W) (nn' : ∀ v, 0 ≤ c'.so v ∧ 0 ≤ c'.si v)
    (h0' : (c'.b c.W - ∑ v ∈ c.W, (c'.so v - c'.si v)) % 3 = 0)
    (hi' : c'.stb c.W ≤ 4 + tt (c'.stb c.W) (c'.b c.W))
    (hii' : ∀ A, A ⊆ c.W → A.Nonempty → A ≠ c.W → 4 + tt (c'.d A) (c'.b A) ≤ c'.d A) :
    Hyp c' := by
  refine ⟨?_, nn', ?_, ?_, ?_⟩
  · rw [hW]
    exact wf'
  · rw [hW]
    exact h0'
  · rw [hW]
    exact hi'
  · intro A hA hne hAW
    rw [hW] at hA hAW
    exact Or.inl (hii' A hA hne hAW)

omit [DecidableEq E] in
/-- Claim 3, first part: the live graph is connected. -/
lemma claim3a (c : Cfg V E) (h : Hyp c)
    (hall : ∀ A, A ⊆ c.W → A.Nonempty → A ≠ c.W → 4 + tt (c.d A) (c.b A) ≤ c.d A)
    (B : Finset V) (hB : B ⊆ c.W) (hne : B.Nonempty) (hBW : B ≠ c.W) :
    cut c.F c.tl c.hd B ≠ 0 := by
  intro hcut
  have h1 := hall B hB hne hBW
  have hne' : (c.W \ B).Nonempty :=
    Finset.sdiff_nonempty.2 (fun hsub => hBW (Finset.Subset.antisymm hB hsub))
  have hBW' : c.W \ B ≠ c.W := by
    intro heq
    obtain ⟨v, hv⟩ := hne
    have h3 : v ∈ c.W \ B := by
      rw [heq]
      exact hB hv
    exact (Finset.mem_sdiff.1 h3).2 hv
  have h2 := hall (c.W \ B) Finset.sdiff_subset hne' hBW'
  have hc2 : cut c.F c.tl c.hd (c.W \ B) = 0 := by
    rw [cut_compl _ _ _ _ _ h.wf, hcut]
  have hs : c.stb (c.W \ B) + c.stb B = c.stb c.W := Finset.sum_sdiff hB
  have hi := h.hi
  unfold Cfg.d at h1 h2
  rw [hcut, zero_add] at h1
  rw [hc2, zero_add] at h2
  have t1 := tt_nonneg (c.stb B) (c.b B)
  have t2 := tt_nonneg (c.stb (c.W \ B)) (c.b (c.W \ B))
  have t3 : tt (c.stb c.W) (c.b c.W) ≤ 3 := by
    unfold tt
    split_ifs <;> omega
  omega

/-- Claim 3, second part: the special vertex has degree at least 3. -/
lemma claim3b (c : Cfg V E) (ih : IH c) (h : Hyp c) (hns : ¬ Sol c)
    (hall : ∀ A, A ⊆ c.W → A.Nonempty → A ≠ c.W → 4 + tt (c.d A) (c.b A) ≤ c.d A) :
    3 ≤ c.stb c.W := by
  by_contra hlt
  apply hns
  have hW2 := two_le_card c h hns
  obtain ⟨x0, hx0⟩ : c.W.Nonempty := Finset.card_pos.1 (by omega)
  have hsing : ({x0} : Finset V) ≠ c.W := by
    intro heq
    rw [← heq, Finset.card_singleton] at hW2
    omega
  obtain ⟨e, he, hnl⟩ := cut_pos _ _ _ _ (claim3a c h hall {x0}
    (Finset.singleton_subset_iff.2 hx0) (Finset.singleton_nonempty _) hsing)
  have hpq : c.tl e ≠ c.hd e := by
    intro heq
    apply hnl
    rw [heq]
  have hw := h.wf e he
  have hE : Ends c.tl c.hd e (c.tl e) (c.hd e) := Or.inl ⟨rfl, rfl⟩
  have hyp' : Hyp (c.del e (c.tl e) (c.hd e) 1 0 0 0 1 0 c.v0) := by
    apply hyp_mk c (c.del e (c.tl e) (c.hd e) 1 0 0 0 1 0 c.v0) rfl
    · intro e' he'
      have he'' : e' ∈ c.F.erase e := he'
      exact h.wf e' (Finset.mem_of_mem_erase he'')
    · intro v
      show 0 ≤ c.so v + ((if v = c.tl e then 1 else 0) + (if v = c.hd e then 0 else 0)) ∧
        0 ≤ c.si v + ((if v = c.tl e then 0 else 0) + (if v = c.hd e then 1 else 0))
      have hn := h.nn v
      constructor <;> split_ifs <;> omega
    · rw [del_b, del_sd]
      simp only [if_pos hw.1, if_pos hw.2]
      have h0 := h.h0
      omega
    · rw [del_stb]
      simp only [if_pos hw.1, if_pos hw.2]
      have t1 := tt_nonneg (c.stb c.W + (1 + 0 + (0 + 1)))
        ((c.del e (c.tl e) (c.hd e) 1 0 0 0 1 0 c.v0).b c.W)
      omega
    · intro A hA hne hAW
      have h1 := hall A hA hne hAW
      rw [del_b, del_d c e (c.tl e) (c.hd e) 1 0 0 0 1 0 c.v0 he A,
        chi_ends c.tl c.hd A e _ _ hE]
      by_cases t1 : c.tl e ∈ A <;> by_cases t2 : c.hd e ∈ A
      · simp only [if_pos t1, if_pos t2, chi_tt _ _ t1 t2]
        exact ar_p2 _ _ _ _ h1 (by ring) (by ring)
      · simp only [if_pos t1, if_neg t2, chi_tf _ _ t1 t2]
        exact ar_eq _ _ _ _ h1 (by ring) (by ring)
      · simp only [if_neg t1, if_pos t2, chi_ft _ _ t1 t2]
        exact ar_eq _ _ _ _ h1 (by ring) (by ring)
      · simp only [if_neg t1, if_neg t2, chi_ff _ _ t1 t2]
        exact ar_eq _ _ _ _ h1 (by ring) (by ring)
  have hcard : (c.del e (c.tl e) (c.hd e) 1 0 0 0 1 0 c.v0).W.card +
      (c.del e (c.tl e) (c.hd e) 1 0 0 0 1 0 c.v0).F.card < c.W.card + c.F.card := by
    show c.W.card + (c.F.erase e).card < c.W.card + c.F.card
    have := Finset.card_erase_lt_of_mem he
    omega
  apply sol_del c (c.del e (c.tl e) (c.hd e) 1 0 0 0 1 0 c.v0) e (c.tl e) (c.hd e) he hpq hE
    rfl rfl rfl rfl _ (ih _ hcard hyp')
  intro v
  show c.β v + ((if v = c.tl e then 0 else 0) + (if v = c.hd e then 0 else 0)) -
    (c.so v + ((if v = c.tl e then 1 else 0) + (if v = c.hd e then 0 else 0))) +
    (c.si v + ((if v = c.tl e then 0 else 0) + (if v = c.hd e then 1 else 0))) = _
  split_ifs <;> omega

/-- Claim 4: an edge from a vertex that can be positive to one that can be negative is
deletable. -/
lemma claim4 (c : Cfg V E) (ih : IH c) (h : Hyp c)
    (H6 : ∀ A, A ⊆ c.W → 2 ≤ A.card → A ≠ c.W → 6 + tt (c.d A) (c.b A) ≤ c.d A)
    (hall : ∀ A, A ⊆ c.W → A.Nonempty → A ≠ c.W → 4 + tt (c.d A) (c.b A) ≤ c.d A)
    (e : E) (he : e ∈ c.F) (x y : V) (hxy : x ≠ y) (hE : Ends c.tl c.hd e x y)
    (hpx : posc (c.d {x}) (c.b {x})) (hny : negc (c.d {y}) (c.b {y})) : Sol c := by
  have hw := mem_of_ends c h.wf e he x y hE
  have hyp' : Hyp (c.del e x y 0 0 (-1) 0 0 1 c.v0) := by
    apply hyp_mk c (c.del e x y 0 0 (-1) 0 0 1 c.v0) rfl
    · intro e' he'
      have he'' : e' ∈ c.F.erase e := he'
      exact h.wf e' (Finset.mem_of_mem_erase he'')
    · intro v
      show 0 ≤ c.so v + ((if v = x then 0 else 0) + (if v = y then 0 else 0)) ∧
        0 ≤ c.si v + ((if v = x then 0 else 0) + (if v = y then 0 else 0))
      have hn := h.nn v
      constructor <;> split_ifs <;> omega
    · rw [del_b, del_sd]
      simp only [if_pos hw.1, if_pos hw.2]
      have h0 := h.h0
      omega
    · rw [del_b, del_stb]
      simp only [if_pos hw.1, if_pos hw.2]
      have e1 : c.stb c.W + (0 + 0 + (0 + 0)) = c.stb c.W := by ring
      have e2 : c.b c.W + (-1 + 1) = c.b c.W := by ring
      rw [e1, e2]
      exact h.hi
    · intro A hA hne hAW
      have h1 := hall A hA hne hAW
      rw [del_b, del_d c e x y 0 0 (-1) 0 0 1 c.v0 he A, chi_ends c.tl c.hd A e x y hE]
      by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
      · simp only [if_pos hxA, if_pos hyA, chi_tt _ _ hxA hyA]
        exact ar_eq _ _ _ _ h1 (by ring) (by ring)
      · simp only [if_pos hxA, if_neg hyA, chi_tf _ _ hxA hyA]
        rcases single_or_two hxA with hs | h2
        · rw [hs] at h1 ⊢
          exact ar_pos _ _ _ _ hpx h1 (by ring) (by ring)
        · exact ar_m1 _ _ _ _ (H6 A hA h2 hAW) (by ring) (Or.inl (by ring))
      · simp only [if_neg hxA, if_pos hyA, chi_ft _ _ hxA hyA]
        rcases single_or_two hyA with hs | h2
        · rw [hs] at h1 ⊢
          exact ar_neg _ _ _ _ hny h1 (by ring) (by ring)
        · exact ar_m1 _ _ _ _ (H6 A hA h2 hAW) (by ring) (Or.inr (by ring))
      · simp only [if_neg hxA, if_neg hyA, chi_ff _ _ hxA hyA]
        exact ar_eq _ _ _ _ h1 (by ring) (by ring)
  have hcard : (c.del e x y 0 0 (-1) 0 0 1 c.v0).W.card + (c.del e x y 0 0 (-1) 0 0 1 c.v0).F.card
      < c.W.card + c.F.card := by
    show c.W.card + (c.F.erase e).card < c.W.card + c.F.card
    have := Finset.card_erase_lt_of_mem he
    omega
  apply sol_del c (c.del e x y 0 0 (-1) 0 0 1 c.v0) e x y he hxy hE rfl rfl rfl rfl _
    (ih _ hcard hyp')
  intro v
  show c.β v + ((if v = x then -1 else 0) + (if v = y then 1 else 0)) -
    (c.so v + ((if v = x then 0 else 0) + (if v = y then 0 else 0))) +
    (c.si v + ((if v = x then 0 else 0) + (if v = y then 0 else 0))) = _
  split_ifs <;> omega

/-- Claim 5: in a minimal counterexample all live vertices have set function 1 or 2, or all
have -1 or -2. -/
lemma claim5 (c : Cfg V E) (ih : IH c) (h : Hyp c) (hns : ¬ Sol c) :
    (∀ v ∈ c.W, sposc (c.d {v}) (c.b {v})) ∨ (∀ v ∈ c.W, snegc (c.d {v}) (c.b {v})) := by
  classical
  have H6 := claim1 c ih h hns
  have h2 := claim2 c ih h hns
  have hW2 := two_le_card c h hns
  have hall := hall_of c ih h hns
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnp, hnn⟩ := hcon
  apply hns
  by_cases hS0 : ∀ v ∈ c.W, ¬ sposc (c.d {v}) (c.b {v})
  · simp only [not_forall] at hnn
    obtain ⟨x, hx, hxn⟩ := hnn
    have hsing : ({x} : Finset V) ≠ c.W := by
      intro heq
      rw [← heq, Finset.card_singleton] at hW2
      omega
    obtain ⟨e, he, hnl⟩ := cut_pos _ _ _ _ (claim3a c h hall {x}
      (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty _) hsing)
    rw [Finset.mem_singleton, Finset.mem_singleton] at hnl
    obtain ⟨y, hyx, hE⟩ := other_end c.tl c.hd e x hnl
    have hy : y ∈ c.W := (mem_of_ends c h.wf e he y x hE).1
    exact claim4 c ih h H6 hall e he x y hyx.symm (Or.symm hE)
      (pos_of_not_sneg _ _ (h2 x hx) hxn) (neg_of_not_spos _ _ (h2 y hy) (hS0 y hy))
  · simp only [not_forall, not_not] at hS0
    simp only [not_forall] at hnp
    obtain ⟨p, hp, hpp⟩ := hS0
    obtain ⟨q, hq, hqn⟩ := hnp
    have hSsub : c.W.filter (fun v => sposc (c.d {v}) (c.b {v})) ⊆ c.W := Finset.filter_subset _ _
    have hSne : (c.W.filter (fun v => sposc (c.d {v}) (c.b {v}))).Nonempty :=
      ⟨p, Finset.mem_filter.2 ⟨hp, hpp⟩⟩
    have hSW : c.W.filter (fun v => sposc (c.d {v}) (c.b {v})) ≠ c.W := by
      intro heq
      have hq' : q ∈ c.W.filter (fun v => sposc (c.d {v}) (c.b {v})) := by
        rw [heq]
        exact hq
      exact hqn (Finset.mem_filter.1 hq').2
    obtain ⟨e, he, hnl⟩ := cut_pos _ _ _ _ (claim3a c h hall _ hSsub hSne hSW)
    have hw := h.wf e he
    by_cases ht : c.tl e ∈ c.W.filter (fun v => sposc (c.d {v}) (c.b {v}))
    · have hh : c.hd e ∉ c.W.filter (fun v => sposc (c.d {v}) (c.b {v})) :=
        fun hh => hnl ⟨fun _ => hh, fun _ => ht⟩
      have hh' : ¬ sposc (c.d {c.hd e}) (c.b {c.hd e}) :=
        fun h' => hh (Finset.mem_filter.2 ⟨hw.2, h'⟩)
      have hne : c.tl e ≠ c.hd e := by
        intro heq
        rw [heq] at ht
        exact hh ht
      exact claim4 c ih h H6 hall e he (c.tl e) (c.hd e) hne (Or.inl ⟨rfl, rfl⟩)
        (pos_of_spos _ _ (Finset.mem_filter.1 ht).2) (neg_of_not_spos _ _ (h2 _ hw.2) hh')
    · have hh : c.hd e ∈ c.W.filter (fun v => sposc (c.d {v}) (c.b {v})) := by
        by_contra hh
        exact hnl ⟨fun h' => absurd h' ht, fun h' => absurd h' hh⟩
      have ht' : ¬ sposc (c.d {c.tl e}) (c.b {c.tl e}) :=
        fun h' => ht (Finset.mem_filter.2 ⟨hw.1, h'⟩)
      have hne : c.hd e ≠ c.tl e := by
        intro heq
        rw [heq] at hh
        exact ht hh
      exact claim4 c ih h H6 hall e he (c.hd e) (c.tl e) hne (Or.inr ⟨rfl, rfl⟩)
        (pos_of_spos _ _ (Finset.mem_filter.1 hh).2) (neg_of_not_spos _ _ (h2 _ hw.1) ht')

/-- Part II: a minimal counterexample in which all set functions are 1 or 2 does not exist.
`ih2` is the theorem for configurations of the same size with fewer pre-oriented edges. -/
lemma partII (c : Cfg V E) (ih : IH c)
    (ih2 : ∀ c' : Cfg V E, c'.W.card + c'.F.card = c.W.card + c.F.card →
      c'.stb c'.W < c.stb c.W → Hyp c' → Sol c')
    (h : Hyp c) (hpos : ∀ v ∈ c.W, sposc (c.d {v}) (c.b {v})) : Sol c := by
  by_contra hns
  have H6 := claim1 c ih h hns
  have hW2 := two_le_card c h hns
  have hall := hall_of c ih h hns
  have hD3 := claim3b c ih h hns hall
  have hso : ∀ x ∈ c.W, c.so x = 0 := by
    intro x hx
    by_contra hne
    have hso1 : 1 ≤ c.so x := by
      have := (h.nn x).1
      omega
    apply hns
    have hyp' : Hyp (c.adj x x (-1) 0 (-1) 0 0 0) := by
      apply hyp_mk c (c.adj x x (-1) 0 (-1) 0 0 0) rfl
      · exact h.wf
      · intro v
        have hn := h.nn v
        show 0 ≤ c.so v + ((if v = x then -1 else 0) + (if v = x then 0 else 0)) ∧
          0 ≤ c.si v + ((if v = x then 0 else 0) + (if v = x then 0 else 0))
        by_cases hvx : v = x
        · rw [hvx] at hn ⊢
          simp only [↓reduceIte]
          constructor <;> omega
        · simp only [if_neg hvx]
          constructor <;> omega
      · rw [adj_b, adj_sd]
        simp only [if_pos hx]
        have h0 := h.h0
        omega
      · rw [adj_b, adj_stb]
        simp only [if_pos hx]
        have hi := h.hi
        unfold tt at hi ⊢
        split_ifs at hi ⊢ <;> omega
      · intro A hA hne' hAW
        have h1 := hall A hA hne' hAW
        rw [adj_b, adj_d]
        by_cases hxA : x ∈ A
        · simp only [if_pos hxA]
          rcases single_or_two hxA with hs | h2
          · rw [hs] at h1 ⊢
            exact ar_pos _ _ _ _ (pos_of_spos _ _ (hpos x hx)) h1 (by ring) (by ring)
          · exact ar_m1 _ _ _ _ (H6 A hA h2 hAW) (by ring) (Or.inl (by ring))
        · simp only [if_neg hxA]
          exact ar_eq _ _ _ _ h1 (by ring) (by ring)
    apply sol_same c (c.adj x x (-1) 0 (-1) 0 0 0) rfl rfl rfl rfl
    · intro v
      show ((c.β v + ((if v = x then -1 else 0) + (if v = x then 0 else 0)) -
        (c.so v + ((if v = x then -1 else 0) + (if v = x then 0 else 0))) +
        (c.si v + ((if v = x then 0 else 0) + (if v = x then 0 else 0)))) -
        (c.β v - c.so v + c.si v)) % 3 = 0
      split_ifs <;> omega
    · apply ih2 (c.adj x x (-1) 0 (-1) 0 0 0) rfl _ hyp'
      show (c.adj x x (-1) 0 (-1) 0 0 0).stb c.W < c.stb c.W
      rw [adj_stb]
      simp only [if_pos hx]
      omega
  have hst : c.stb c.W = ∑ v ∈ c.W, c.si v := by
    unfold Cfg.stb
    apply Finset.sum_congr rfl
    intro v hv
    rw [hso v hv, zero_add]
  have hsd : ∑ v ∈ c.W, (c.so v - c.si v) = - c.stb c.W := by
    rw [hst, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    rw [hso v hv]
    ring
  have h0 := h.h0
  rw [hsd] at h0
  have hi := h.hi
  have hD : c.stb c.W = 3 ∨ c.stb c.W = 4 ∨ c.stb c.W = 5 := by
    unfold tt at hi
    split_ifs at hi <;> omega
  obtain ⟨x, hx, hsix⟩ : ∃ x ∈ c.W, 0 < c.si x := by
    by_contra hno
    have hle : ∀ v ∈ c.W, c.si v ≤ 0 := by
      intro v hv
      by_contra hv'
      exact hno ⟨v, hv, by omega⟩
    have := Finset.sum_nonpos hle
    omega
  have hyp' : Hyp (c.adj x x 2 (-1) 0 0 0 0) := by
    apply hyp_mk c (c.adj x x 2 (-1) 0 0 0 0) rfl
    · exact h.wf
    · intro v
      have hn := h.nn v
      show 0 ≤ c.so v + ((if v = x then 2 else 0) + (if v = x then 0 else 0)) ∧
        0 ≤ c.si v + ((if v = x then -1 else 0) + (if v = x then 0 else 0))
      by_cases hvx : v = x
      · rw [hvx] at hn ⊢
        simp only [↓reduceIte]
        constructor <;> omega
      · simp only [if_neg hvx]
        constructor <;> omega
    · rw [adj_b, adj_sd]
      simp only [if_pos hx]
      rw [hsd]
      omega
    · rw [adj_b, adj_stb]
      simp only [if_pos hx]
      unfold tt
      split_ifs <;> omega
    · intro A hA hne' hAW
      have h1 := hall A hA hne' hAW
      rw [adj_b, adj_d]
      by_cases hxA : x ∈ A
      · simp only [if_pos hxA]
        rcases single_or_two hxA with hs | h2
        · rw [hs] at h1 ⊢
          exact ar_spos _ _ _ _ (hpos x hx) h1 (by ring) (by ring)
        · have h6 := H6 A hA h2 hAW
          exact ar_up _ _ _ _ h6 (by omega)
      · simp only [if_neg hxA]
        exact ar_eq _ _ _ _ h1 (by ring) (by ring)
  have hs' : Sol (c.adj x x 2 (-1) 0 0 0 0) := by
    by_contra hns'
    have ih' : IH (c.adj x x 2 (-1) 0 0 0 0) := ih
    rcases claim5 (c.adj x x 2 (-1) 0 0 0 0) ih' hyp' hns' with hp | hn
    · have h3 := hp x hx
      rw [adj_d, adj_b] at h3
      simp only [if_pos (Finset.mem_singleton_self x)] at h3
      have hp0 := hpos x hx
      unfold sposc at h3 hp0
      omega
    · obtain ⟨y, hy, hyx⟩ : ∃ y ∈ c.W, y ≠ x := by
        by_contra hno
        have hall' : ∀ y ∈ c.W, y = x := by
          intro y hy
          by_contra hyx
          exact hno ⟨y, hy, hyx⟩
        have hc1 : c.W.card ≤ 1 :=
          Finset.card_le_one.2 (fun a ha b hb => (hall' a ha).trans (hall' b hb).symm)
        omega
      have h3 := hn y hy
      rw [adj_d, adj_b] at h3
      have hxy : x ∉ ({y} : Finset V) := fun h' => hyx (Finset.mem_singleton.1 h').symm
      simp only [if_neg hxy] at h3
      have hp0 := hpos y hy
      unfold snegc at h3
      unfold sposc at hp0
      omega
  apply hns
  apply sol_same c (c.adj x x 2 (-1) 0 0 0 0) rfl rfl rfl rfl _ hs'
  intro v
  show ((c.β v + ((if v = x then 0 else 0) + (if v = x then 0 else 0)) -
    (c.so v + ((if v = x then 2 else 0) + (if v = x then 0 else 0))) +
    (c.si v + ((if v = x then -1 else 0) + (if v = x then 0 else 0)))) -
    (c.β v - c.so v + c.si v)) % 3 = 0
  split_ifs <;> omega

/-- The mirror configuration: all orientations reversed. -/
def Cfg.mir (c : Cfg V E) : Cfg V E :=
  { c with so := c.si, si := c.so, β := fun v => - c.β v }

omit [DecidableEq V] [DecidableEq E] in
lemma mir_stb (c : Cfg V E) (A : Finset V) : c.mir.stb A = c.stb A := by
  unfold Cfg.stb
  apply Finset.sum_congr rfl
  intro v _
  show c.si v + c.so v = c.so v + c.si v
  ring

omit [DecidableEq E] in
lemma mir_d (c : Cfg V E) (A : Finset V) : c.mir.d A = c.d A := by
  unfold Cfg.d
  rw [mir_stb]
  rfl

omit [DecidableEq V] [DecidableEq E] in
lemma mir_b (c : Cfg V E) (A : Finset V) : c.mir.b A = - c.b A := by
  unfold Cfg.b
  rw [← Finset.sum_neg_distrib]
  rfl

omit [DecidableEq E] in
lemma hyp_mir (c : Cfg V E) (h : Hyp c) : Hyp c.mir := by
  refine ⟨h.wf, fun v => ⟨(h.nn v).2, (h.nn v).1⟩, ?_, ?_, ?_⟩
  · show (c.mir.b c.W - ∑ v ∈ c.W, (c.si v - c.so v)) % 3 = 0
    have h0 := h.h0
    have e1 : ∑ v ∈ c.W, (c.si v - c.so v) = - ∑ v ∈ c.W, (c.so v - c.si v) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro v _
      ring
    rw [mir_b, e1]
    omega
  · show c.mir.stb c.W ≤ 4 + tt (c.mir.stb c.W) (c.mir.b c.W)
    rw [mir_stb, mir_b, tt_neg]
    exact h.hi
  · intro A hA hne hAW
    rw [mir_d, mir_b, tt_neg]
    rcases h.hii A hA hne hAW with h1 | ⟨h1, h2, h3⟩
    · left
      exact h1
    · right
      exact ⟨h1, by omega, h3⟩

omit [DecidableEq E] in
lemma sol_mir (c : Cfg V E) (hs : Sol c.mir) : Sol c := by
  obtain ⟨o, ho⟩ := hs
  refine ⟨fun e => !o e, fun v hv => ?_⟩
  have h1 : (rb c.F c.tl c.hd o v - (- c.β v) + c.si v - c.so v) % 3 = 0 := ho v hv
  have h2 : rb c.F c.tl c.hd (fun e => !o e) v = - rb c.F c.tl c.hd o v := by
    unfold rb
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    unfold ctr src dst
    cases ho : o e <;> simp [ho]
  rw [h2]
  omega

/-- The inductive theorem, in Hasanvand's form with one exempt vertex (case k = 3; it refines the
inductive theorem of Lovász, Thomassen, Wu and Zhang): a configuration satisfying the hypotheses
has an orientation with the prescribed balances. Induction on live vertices plus live edges,
then on the number of pre-oriented edges. -/
theorem core_thm : ∀ n m : ℕ, ∀ c : Cfg V E, c.W.card + c.F.card = n →
    (c.stb c.W).toNat = m → Hyp c → Sol c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      intro c hn hm h
      have ih : IH c := fun c' hlt hy =>
        ihn (c'.W.card + c'.F.card) (by omega) (c'.stb c'.W).toNat c' rfl rfl hy
      have hnn : 0 ≤ c.stb c.W := Finset.sum_nonneg (fun v _ => by
        have := h.nn v
        omega)
      have ih2 : ∀ c' : Cfg V E, c'.W.card + c'.F.card = c.W.card + c.F.card →
          c'.stb c'.W < c.stb c.W → Hyp c' → Sol c' := by
        intro c' hc hlt hy
        have hnn' : 0 ≤ c'.stb c'.W := Finset.sum_nonneg (fun v _ => by
          have := hy.nn v
          omega)
        exact ihm (c'.stb c'.W).toNat (by omega) c' (by omega) rfl hy
      by_contra hns
      rcases claim5 c ih h hns with hp | hn'
      · exact hns (partII c ih ih2 h hp)
      · apply hns
        apply sol_mir
        apply partII c.mir ih
          (fun c' hc hlt hy => ih2 c' hc (by rw [mir_stb] at hlt; exact hlt) hy) (hyp_mir c h)
        intro v hv
        have h3 := hn' v hv
        rw [mir_d, mir_b]
        unfold snegc at h3
        unfold sposc
        omega

/-- A multigraph in which every proper nonempty vertex set has at least 6 edges leaving it has an
orientation with out-degree minus in-degree divisible by 3 at every vertex. -/
theorem mod3_of_cuts [Fintype V] [Fintype E] (tail head : E → V) (v0 : V)
    (hc : ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ → 6 ≤ cut Finset.univ tail head A) :
    ∃ o : E → Bool, ∀ v, rb Finset.univ tail head o v % 3 = 0 := by
  have hyp : Hyp (⟨Finset.univ, Finset.univ, tail, head, fun _ => 0, fun _ => 0, fun _ => 0,
      v0⟩ : Cfg V E) := by
    refine ⟨fun e _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      fun v => ⟨le_refl _, le_refl _⟩, ?_, ?_, ?_⟩
    · show ((∑ _v ∈ (Finset.univ : Finset V), (0 : ℤ)) -
        ∑ _v ∈ (Finset.univ : Finset V), ((0 : ℤ) - 0)) % 3 = 0
      simp
    · show (∑ _v ∈ (Finset.univ : Finset V), ((0 : ℤ) + 0)) ≤
        4 + tt (∑ _v ∈ (Finset.univ : Finset V), ((0 : ℤ) + 0))
          (∑ _v ∈ (Finset.univ : Finset V), (0 : ℤ))
      simp [tt]
    · intro A _ hne hAW
      left
      apply ok_ge6
      show 6 ≤ cut Finset.univ tail head A + ∑ _v ∈ A, ((0 : ℤ) + 0)
      have h1 := hc A hne hAW
      simp only [add_zero, Finset.sum_const_zero]
      exact h1
  obtain ⟨o, ho⟩ := core_thm _ _ _ rfl rfl hyp
  refine ⟨o, fun v => ?_⟩
  have h1 : (rb Finset.univ tail head o v - 0 + 0 - 0) % 3 = 0 := ho v (Finset.mem_univ v)
  simpa using h1

end OMA.Flow3Core

open OMA.Flow3Core OMA.S_opg_3_flow_conjecture in
theorem solution : OMA.R_opg_3_flow_conjecture_R2_H1_R1.H2 := by
  intro V E _ _ _ tail head h6
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v0⟩⟩
  · exact ⟨fun _ => true, fun v => (hV.false v).elim⟩
  have hc : ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ → 6 ≤ cut Finset.univ tail head A := by
    intro A hne hAW
    by_contra hlt
    have hcard : cut Finset.univ tail head A =
        ((Finset.univ.filter (fun e => ¬ (tail e ∈ A ↔ head e ∈ A))).card : ℤ) := by
      unfold cut chi
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> simp
    obtain ⟨u, hu⟩ := hne
    obtain ⟨w, hw⟩ : ∃ w, w ∉ A := by
      by_contra hno
      apply hAW
      apply Finset.eq_univ_iff_forall.2
      intro w
      by_contra hw
      exact hno ⟨w, hw⟩
    have hreach := h6 (Finset.univ.filter (fun e => ¬ (tail e ∈ A ↔ head e ∈ A)))
      (by omega) u w
    have hstay : ∀ z, Relation.ReflTransGen (AdjAvoiding tail head
        (Finset.univ.filter (fun e => ¬ (tail e ∈ A ↔ head e ∈ A)))) u z → z ∈ A := by
      intro z hz
      induction hz with
      | refl => exact hu
      | tail _ hstep ih =>
        obtain ⟨e, heS, hends⟩ := hstep
        have hiff : (tail e ∈ A ↔ head e ∈ A) := by
          by_contra hnot
          exact heS (Finset.mem_filter.2 ⟨Finset.mem_univ e, hnot⟩)
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h2]
          exact hiff.1 (by rw [h1]; exact ih)
        · rw [← h1]
          exact hiff.2 (by rw [h2]; exact ih)
    exact hw (hstay w hreach)
  obtain ⟨o, ho⟩ := mod3_of_cuts tail head v0 hc
  refine ⟨o, fun v => ?_⟩
  have h1 := ho v
  have hrb : rb Finset.univ tail head o v =
      ((Finset.univ.filter (fun e => (if o e then tail e else head e) = v)).card : ℤ) -
        ((Finset.univ.filter (fun e => (if o e then head e else tail e) = v)).card : ℤ) := by
    unfold rb ctr src dst
    rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases t1 : (if o e then tail e else head e) = v <;>
      by_cases t2 : (if o e then head e else tail e) = v <;> simp [t1, t2]
  rw [hrb] at h1
  exact Int.natCast_modEq_iff.1 (Int.modEq_iff_dvd.2 (Int.dvd_of_emod_eq_zero h1)).symm
end ChildH2

theorem OMA.solution : OMA.R_opg_3_flow_conjecture_R2.H1 :=
  OMA.R_opg_3_flow_conjecture_R2_H1_R1.main ChildH1.solution ChildH2.solution
