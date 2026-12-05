import OMAReductions.R_opg_3_flow_conjecture_R2_H1_R1
import Mathlib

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
theorem OMA.solution : OMA.R_opg_3_flow_conjecture_R2_H1_R1.H1 := by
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
