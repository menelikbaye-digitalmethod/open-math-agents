import OMAStatements.S_mo_278548
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
We bound all red points in a full square at each dyadic scale, which also
bounds the red points in the source's graph-distance annulus.

For a scale i>=1, a square contains at most (2i+1)^2<=9i^2 grid points.
Double counting therefore bounds the sum over centers of red counts
divided by i by 9*red.card*i. The dyadic scales up to r sum to less than2r.
The sum of these potentials over all r^2 centers is at most18*red.card*r,
which is strictly smaller than r^2 under the stated budget. Some center
has potential below1, so every one of its red counts is smaller than its
scale. This proves the required non-strict annulus bound.
-/

open scoped BigOperators

namespace OMA.S_mo_278548

private def Within {r : ℕ} (v u : Grid r) (i : ℕ) : Prop :=
  Nat.dist v.1.val u.1.val ≤ i ∧ Nat.dist v.2.val u.2.val ≤ i

private instance {r : ℕ} (v u : Grid r) (i : ℕ) : Decidable (Within v u i) :=
  inferInstanceAs (Decidable
    (Nat.dist v.1.val u.1.val ≤ i ∧ Nat.dist v.2.val u.2.val ≤ i))

private def box {r : ℕ} (v : Grid r) (i : ℕ) : Finset (Grid r) :=
  Finset.univ.filter fun u => Within v u i

private def boxRedCount {r : ℕ} (red : Finset (Grid r)) (v : Grid r) (i : ℕ) : ℕ :=
  (red.filter fun u => Within v u i).card

private theorem within_comm {r : ℕ} (v u : Grid r) (i : ℕ) :
    Within v u i ↔ Within u v i := by
  simp only [Within, Nat.dist_comm]

private def offset {r : ℕ} (v u : Fin r) (i : ℕ) (h : Nat.dist v.val u.val ≤ i) :
    Fin (2 * i + 1) :=
  ⟨u.val + i - v.val, by unfold Nat.dist at h; omega⟩

private theorem offset_injective {r : ℕ} (v u w : Fin r) (i : ℕ)
    (hu : Nat.dist v.val u.val ≤ i) (hw : Nat.dist v.val w.val ≤ i)
    (h : offset v u i hu = offset v w i hw) : u = w := by
  have heq := congrArg Fin.val h
  simp only [offset] at heq
  apply Fin.ext
  unfold Nat.dist at hu hw
  omega

private theorem box_card_le {r : ℕ} (v : Grid r) (i : ℕ) :
    (box v i).card ≤ (2 * i + 1) ^ 2 := by
  let f : {u // u ∈ box v i} → Fin (2 * i + 1) × Fin (2 * i + 1) := fun u =>
    (offset v.1 u.val.1 i (Finset.mem_filter.mp u.property).2.1,
      offset v.2 u.val.2 i (Finset.mem_filter.mp u.property).2.2)
  have hf : Function.Injective f := by
    intro u w h
    apply Subtype.ext
    apply Prod.ext
    · exact offset_injective v.1 u.val.1 w.val.1 i
        (Finset.mem_filter.mp u.property).2.1 (Finset.mem_filter.mp w.property).2.1
        (congrArg Prod.fst h)
    · exact offset_injective v.2 u.val.2 w.val.2 i
        (Finset.mem_filter.mp u.property).2.2 (Finset.mem_filter.mp w.property).2.2
        (congrArg Prod.snd h)
  have hcard := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, pow_two] using hcard

private theorem count_double {r : ℕ} (red : Finset (Grid r)) (i : ℕ) :
    (∑ v : Grid r, boxRedCount red v i) = ∑ u ∈ red, (box u i).card := by
  simp only [boxRedCount, box, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  by_cases h : Within v u i
  · have h' : Within u v i := (within_comm v u i).mp h
    simp only [if_pos h, if_pos h']
  · have h' : ¬ Within u v i := fun h' => h ((within_comm v u i).mpr h')
    simp only [if_neg h, if_neg h']

private theorem count_total_le {r : ℕ} (red : Finset (Grid r)) (i : ℕ) :
    (∑ v : Grid r, boxRedCount red v i) ≤ red.card * (2 * i + 1) ^ 2 := by
  rw [count_double]
  calc
    (∑ u ∈ red, (box u i).card) ≤ ∑ _u ∈ red, (2 * i + 1) ^ 2 :=
      Finset.sum_le_sum fun u hu => box_card_le u i
    _ = _ := by simp

private theorem sum_powers_two (N : ℕ) :
    (∑ k : Fin N, (2 : ℚ) ^ k.val) = 2 ^ N - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    rw [ih]
    ring

universe u

private theorem exists_good {V : Type u} [Fintype V]
    (r R : ℕ) (hr : 0 < r) (hcard : Fintype.card V = r * r)
    (hbudget : 100000 * R ≤ r) (counts : V → ℕ → ℕ)
    (hcounts : ∀ i : ℕ, 1 ≤ i → (∑ v : V, counts v i) ≤ R * (2 * i + 1) ^ 2) :
    ∃ v : V, ∀ k : ℕ, 2 ^ k ≤ r → counts v (2 ^ k) ≤ 2 ^ k := by
  classical
  let N := Nat.log 2 r
  let potential (v : V) : ℚ :=
    ∑ k : Fin (N + 1), (counts v (2 ^ k.val) : ℚ) / (2 : ℚ) ^ k.val
  have hscale (k : Fin (N + 1)) :
      (∑ v : V, (counts v (2 ^ k.val) : ℚ) / (2 : ℚ) ^ k.val) ≤
        9 * (R : ℚ) * 2 ^ k.val := by
    have hkpos : 0 < (2 : ℕ) ^ k.val := pow_pos (by decide) _
    have hd : 0 < (2 : ℚ) ^ k.val := by positivity
    have hd1 : (1 : ℚ) ≤ 2 ^ k.val := by exact_mod_cast hkpos
    have hc : (∑ v : V, (counts v (2 ^ k.val) : ℚ)) ≤
        (R : ℚ) * (2 * (2 : ℚ) ^ k.val + 1) ^ 2 := by
      exact_mod_cast hcounts (2 ^ k.val) hkpos
    have hquad : (2 * (2 : ℚ) ^ k.val + 1) ^ 2 ≤ 9 * ((2 : ℚ) ^ k.val) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hd1)
        (show (0 : ℚ) ≤ 5 * 2 ^ k.val + 1 by positivity)]
    rw [← Finset.sum_div]
    calc
      _ ≤ (R : ℚ) * (2 * (2 : ℚ) ^ k.val + 1) ^ 2 / 2 ^ k.val :=
        div_le_div_of_nonneg_right hc (le_of_lt hd)
      _ ≤ 9 * (R : ℚ) * 2 ^ k.val := by
        apply (div_le_iff₀ hd).mpr
        nlinarith [mul_le_mul_of_nonneg_left hquad (Nat.cast_nonneg R : (0 : ℚ) ≤ R)]
  have htotal : (∑ v : V, potential v) ≤
      9 * (R : ℚ) * ((2 : ℚ) ^ (N + 1) - 1) := by
    unfold potential
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ k : Fin (N + 1), 9 * (R : ℚ) * 2 ^ k.val :=
        Finset.sum_le_sum fun k _ => hscale k
      _ = _ := by rw [← Finset.mul_sum, sum_powers_two]
  have hpow : (2 : ℚ) ^ N ≤ (r : ℚ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hr)
  have hdyadic : (2 : ℚ) ^ (N + 1) - 1 ≤ 2 * (r : ℚ) := by
    rw [pow_succ]
    linarith
  have htotal' : (∑ v : V, potential v) ≤ 18 * (R : ℚ) * r := by
    calc
      _ ≤ 9 * (R : ℚ) * ((2 : ℚ) ^ (N + 1) - 1) := htotal
      _ ≤ 9 * (R : ℚ) * (2 * r) :=
        mul_le_mul_of_nonneg_left hdyadic (by positivity)
      _ = _ := by ring
  have hrq : (0 : ℚ) < r := by exact_mod_cast hr
  have hbq : 100000 * (R : ℚ) ≤ r := by exact_mod_cast hbudget
  have hstrict : (∑ v : V, potential v) < (r : ℚ) * r := by
    have hbudget' := mul_le_mul_of_nonneg_right hbq (le_of_lt hrq)
    have hr2 : (0 : ℚ) < (r : ℚ) * r := mul_pos hrq hrq
    nlinarith
  have haverage : (∑ v : V, potential v) < ∑ _v : V, (1 : ℚ) := by
    simpa [hcard] using hstrict
  obtain ⟨v, _, hv⟩ := Finset.exists_lt_of_sum_lt haverage
  refine ⟨v, fun k hk => ?_⟩
  have hkN : k ≤ N := Nat.le_log_of_pow_le (by decide) hk
  let j : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hkN⟩
  have hterm : (counts v (2 ^ k) : ℚ) / (2 : ℚ) ^ k ≤ potential v := by
    change (counts v (2 ^ j.val) : ℚ) / (2 : ℚ) ^ j.val ≤
      ∑ a : Fin (N + 1), (counts v (2 ^ a.val) : ℚ) / (2 : ℚ) ^ a.val
    exact Finset.single_le_sum
      (f := fun a : Fin (N + 1) => (counts v (2 ^ a.val) : ℚ) / (2 : ℚ) ^ a.val)
      (fun a _ => by positivity) (Finset.mem_univ j)
  have hfrac : (counts v (2 ^ k) : ℚ) / (2 : ℚ) ^ k < 1 := hterm.trans_lt hv
  have hcount : (counts v (2 ^ k) : ℚ) < (2 : ℚ) ^ k :=
    (div_lt_one (by positivity)).mp hfrac
  exact_mod_cast le_of_lt hcount


end OMA.S_mo_278548

open OMA.S_mo_278548 in
theorem OMA.solution : type_of% @OMA.S_mo_278548.main := by
  intro r hr red hred
  obtain ⟨v, hv⟩ := exists_good r red.card hr (by simp [Grid]) hred
    (boxRedCount red) (fun i _hi => count_total_le red i)
  refine ⟨v, fun k _hk hkr => ?_⟩
  apply le_trans _ (hv k hkr)
  unfold annularRedCount boxRedCount
  apply Finset.card_le_card
  intro u hu
  obtain ⟨hur, huann⟩ := Finset.mem_filter.mp hu
  apply Finset.mem_filter.mpr
  refine ⟨hur, ?_⟩
  have hdist := huann.2
  unfold gridDistance at hdist
  unfold Within
  constructor <;> omega
