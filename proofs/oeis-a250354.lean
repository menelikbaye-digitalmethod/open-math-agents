import OMAStatements.S_oeis_a250354
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Original proof by @eliayousf.
namespace A250354

open OMA.S_oeis_a250354
open scoped Classical

private abbrev Block (r : ℕ) := {s : Finset (Fin 5) // s.card = r}

private def uniform {n : ℕ} (w : ArrayChoice n) (s : Finset (Fin 5)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, value w i = value w j

private theorem block_nonempty {r : ℕ} (h : 0 < r) (s : Block r) : s.val.Nonempty :=
  Finset.card_pos.mp (by rwa [s.property])

private def lower {r : ℕ} (h : 0 < r) (s : Block r) : Fin 5 :=
  s.val.min' (block_nonempty h s)

private def upper {r : ℕ} (h : 0 < r) (s : Block r) : Fin 5 :=
  s.val.max' (block_nonempty h s)

private theorem lower_mem {r : ℕ} (h : 0 < r) (s : Block r) : lower h s ∈ s.val :=
  Finset.min'_mem _ _

private theorem upper_mem {r : ℕ} (h : 0 < r) (s : Block r) : upper h s ∈ s.val :=
  Finset.max'_mem _ _

private theorem bounds {r : ℕ} (h : 0 < r) (s : Block r) {i : Fin 5} (hi : i ∈ s.val) :
    (lower h s).val ≤ i.val ∧ i.val ≤ (upper h s).val :=
  ⟨Finset.min'_le s.val i hi, Finset.le_max' s.val i hi⟩

private def gap {r : ℕ} (h : 0 < r) (s : Block r) : Fin 5 :=
  ⟨(upper h s).val - (lower h s).val,
    (Nat.sub_le _ _).trans_lt (upper h s).isLt⟩

private abbrev Outside {r : ℕ} (s : Block r) := {i : Fin 5 // i ∉ s.val}

private def encode {n r : ℕ} (h : 0 < r) (s : Block r)
    (w : {w : ArrayChoice n // uniform w s.val}) :
    Fin (n + 1 - (gap h s).val) × (Outside s → Fin (n + 1)) :=
  (⟨(w.val (upper h s)).val, by
    have e := w.property _ (lower_mem h s) _ (upper_mem h s)
    have hl := (w.val (lower h s)).isLt
    simp only [value, gap] at e ⊢
    omega⟩, fun i => w.val i.val)
private def decode {n r : ℕ} (h : 0 < r) (s : Block r)
    (b : Fin (n + 1 - (gap h s).val) × (Outside s → Fin (n + 1))) :
    {w : ArrayChoice n // uniform w s.val} :=
  ⟨fun i => if hi : i ∈ s.val then
    ⟨b.1.val + (upper h s).val - i.val, by
      have hb := b.1.isLt
      have hl := (bounds h s hi).1
      have hlu := (bounds h s (upper_mem h s)).1
      simp only [gap] at hb
      omega⟩ else b.2 ⟨i, hi⟩, by
    intro i hi j hj
    have hi' := (bounds h s hi).2
    have hj' := (bounds h s hj).2
    simp only [value, dif_pos hi, dif_pos hj]
    omega⟩

private def uniformEquiv {n r : ℕ} (h : 0 < r) (s : Block r) :
    {w : ArrayChoice n // uniform w s.val} ≃
      Fin (n + 1 - (gap h s).val) × (Outside s → Fin (n + 1)) where
  toFun := encode h s
  invFun := decode h s
  left_inv w := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s.val
    · apply Fin.ext
      have e := w.property _ (upper_mem h s) _ hi
      simp only [encode, decode, dif_pos hi, value] at *
      omega
    · simp [encode, decode, hi]
  right_inv b := by
    apply Prod.ext
    · apply Fin.ext
      simp [encode, decode, upper_mem]
    · funext i
      have hi := i.property
      simp [encode, decode, hi]

private theorem outside_card {r : ℕ} (s : Block r) :
    Fintype.card (Outside s) = 5 - r := by
  unfold Outside
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype]
  simpa using congrArg (5 - ·) s.property

private theorem uniform_card (n : ℕ) {r : ℕ} (h : 0 < r) (s : Block r) :
    Fintype.card {w : ArrayChoice n // uniform w s.val} =
      (n + 1 - (gap h s).val) * (n + 1) ^ (5 - r) := by
  rw [Fintype.card_congr (uniformEquiv (n := n) h s),
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, outside_card]

private def gapCount {r : ℕ} (h : 0 < r) (d : Fin 5) : ℕ :=
  (Finset.univ.filter fun s : Block r => gap h s = d).card

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem gap_counts : ∀ (r : Fin 3) (d : Fin 5),
    gapCount (r := r.val + 3) (by omega) d =
      (5 - d.val) * Nat.choose (d.val - 1) (r.val + 1) := by
  decide
private noncomputable def totalBlocks (n r : ℕ) : ℕ :=
  ∑ s : Block r, Fintype.card {w : ArrayChoice n // uniform w s.val}

private theorem total_by_gap (n : ℕ) {r : ℕ} (h : 0 < r) :
    totalBlocks n r = ∑ d : Fin 5, gapCount h d * ((n + 1 - d.val) * (n + 1)^(5 - r)) := by
  unfold totalBlocks
  simp only [uniform_card n h]
  simpa only [gapCount, Finset.sum_const, Nat.nsmul_eq_mul] using
    (Finset.sum_fiberwise' Finset.univ (gap h)
      (fun d => (n + 1 - d.val) * (n + 1)^(5 - r))).symm

private theorem gap_sub (n : ℕ) :
    n + 1 - 2 = n - 1 ∧ 1 + n - 2 = n - 1 ∧
    n + 1 - 3 = n - 2 ∧ 1 + n - 3 = n - 2 ∧
    n + 1 - 4 = n - 3 ∧ 1 + n - 4 = n - 3 := by
  omega

private theorem total_three (n : ℕ) :
    totalBlocks n 3 = (n + 1)^2 * (3 * (n - 1) + 4 * (n - 2) + 3 * (n - 3)) := by
  rw [total_by_gap n (by decide : 0 < 3)]
  norm_num [gap_counts (0 : Fin 3), Nat.choose, Fin.sum_univ_succ]
  ring_nf <;> simp only [gap_sub n] <;> ring

private theorem total_four (n : ℕ) :
    totalBlocks n 4 = (n + 1) * (2 * (n - 2) + 3 * (n - 3)) := by
  rw [total_by_gap n (by decide : 0 < 4)]
  norm_num [gap_counts (1 : Fin 3), Nat.choose, Fin.sum_univ_succ]
  ring_nf <;> simp only [gap_sub n] <;> ring

private theorem total_five (n : ℕ) : totalBlocks n 5 = n - 3 := by
  rw [total_by_gap n (by decide : 0 < 5)]
  norm_num [gap_counts (2 : Fin 3), Nat.choose, Fin.sum_univ_succ] <;> omega

private theorem pos_mem {n : ℕ} {w : ArrayChoice n} {t : ℕ} {i : Fin 5} :
    i ∈ positions w t ↔ value w i = t := by simp [positions]

private theorem unique_value {n : ℕ} (w : ArrayChoice n) {x y : ℕ}
    (hx : 3 ≤ (positions w x).card) (hy : 3 ≤ (positions w y).card) : x = y := by
  by_contra h
  have hd : Disjoint (positions w x) (positions w y) := by
    exact Finset.disjoint_left.mpr fun i hix hiy => h ((pos_mem.mp hix).symm.trans (pos_mem.mp hiy))
  have hsum : (positions w x ∪ positions w y).card ≤ 5 := by
    simpa using Finset.card_le_univ (positions w x ∪ positions w y)
  rw [Finset.card_union_of_disjoint hd] at hsum
  omega

private theorem uniform_positions {n r : ℕ} (hr : 3 ≤ r) (w : ArrayChoice n) (s : Block r)
    (hs : uniform w s.val) :
    ∃ t, s.val ⊆ positions w t ∧ 3 ≤ (positions w t).card := by
  let j := lower (by omega : 0 < r) s
  have hsub : s.val ⊆ positions w (value w j) := fun i hi =>
    pos_mem.mpr (hs i hi j (lower_mem _ s))
  exact ⟨_, hsub, hr.trans (s.property ▸ Finset.card_le_card hsub)⟩

private abbrev Witness {n : ℕ} (w : ArrayChoice n) (r : ℕ) :=
  {s : Block r // uniform w s.val}

private def witnessEquiv {n r : ℕ} (hr : 3 ≤ r) (w : ArrayChoice n) (t : ℕ)
    (ht : 3 ≤ (positions w t).card) :
    Witness w r ≃ {s : Finset (Fin 5) // s ∈ (positions w t).powersetCard r} where
  toFun s :=
    ⟨s.val.val, Finset.mem_powersetCard.mpr ⟨by
      obtain ⟨u, hu, hu'⟩ := uniform_positions hr w s.val s.property
      rwa [unique_value w hu' ht] at hu, s.val.property⟩⟩
  invFun s :=
    ⟨⟨s.val, (Finset.mem_powersetCard.mp s.property).2⟩, by
      intro i hi j hj
      have hsub := (Finset.mem_powersetCard.mp s.property).1
      exact (pos_mem.mp (hsub hi)).trans (pos_mem.mp (hsub hj)).symm⟩
  left_inv s := Subtype.ext (Subtype.ext rfl)
  right_inv s := Subtype.ext rfl

private theorem witness_card {n r : ℕ} (hr : 3 ≤ r) (w : ArrayChoice n) (t : ℕ)
    (ht : 3 ≤ (positions w t).card) :
    Fintype.card (Witness w r) = (positions w t).card.choose r := by
  rw [Fintype.card_congr (witnessEquiv hr w t ht),
    Fintype.card_coe, Finset.card_powersetCard]

private theorem witness_empty {n r : ℕ} (hr : 3 ≤ r) (w : ArrayChoice n) (hb : ¬bad w) :
    Fintype.card (Witness w r) = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun s => ?_⟩
  obtain ⟨t, _, ht⟩ := uniform_positions hr w s.val s.property
  exact hb ⟨t, ht⟩

private theorem witness_total {n : ℕ} (w : ArrayChoice n) :
    Fintype.card (Witness w 3) + 6 * Fintype.card (Witness w 5) =
      3 * Fintype.card (Witness w 4) + (if bad w then 1 else 0) := by
  by_cases hb : bad w
  · obtain ⟨t, ht⟩ := hb
    have hb' : bad w := ⟨t, ht⟩
    have h (r) (hr : 3 ≤ r) := witness_card hr w t ht
    simp (disch := decide) only [h, if_pos hb']
    have hu : (positions w t).card ≤ 5 := by
      simpa using Finset.card_le_univ (positions w t)
    generalize hm : (positions w t).card = m at *
    interval_cases m <;> decide
  · have h (r) (hr : 3 ≤ r) := witness_empty hr w hb
    simp (disch := decide) only [h, if_neg hb, mul_zero, add_zero]

private theorem total_as_witnesses (n r : ℕ) :
    totalBlocks n r = ∑ w : ArrayChoice n, Fintype.card (Witness w r) := by
  simp only [totalBlocks, Fintype.card_subtype, Finset.card_filter]
  exact Finset.sum_comm

private theorem indicator {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] [Fintype {a // p a}] :
    (∑ x : α, if p x then 1 else 0) = Fintype.card {x // p x} := by
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem bad_equation (n : ℕ) :
    totalBlocks n 3 + 6 * totalBlocks n 5 =
      3 * totalBlocks n 4 + Fintype.card {w : ArrayChoice n // bad w} := by
  simp only [total_as_witnesses, Finset.mul_sum, ← indicator bad, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => witness_total w

private def excluded (n : ℕ) : ℕ :=
  (n + 1)^2 * (3 * (n - 1) + 4 * (n - 2) + 3 * (n - 3)) + 6 * (n - 3)

private def possible (n : ℕ) : ℕ :=
  (n + 1)^5 + 3 * ((n + 1) * (2 * (n - 2) + 3 * (n - 3)))

private theorem count_eq (n : ℕ) (hn : 0 < n) :
    a n + excluded n = possible n := by
  have h0 := bad_equation n
  rw [total_three, total_four, total_five] at h0
  have h := Fintype.card_subtype_le (bad (n := n))
  rw [Fintype.card_pi_const, Fintype.card_fin] at h
  rw [a, if_neg (by omega), Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_pi_const, Fintype.card_fin]
  unfold excluded possible
  omega

private theorem count (n : ℕ) (hn : 0 < n) : a n = possible n - excluded n :=
  Nat.eq_sub_of_add_eq (count_eq n hn)
private theorem polynomial (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℤ) = (n : ℤ)^5 + 5 * n^4 + 25 * n^2 + 5 * n := by
  have h := congrArg (fun t : ℕ => (t : ℤ)) (count_eq n (by omega))
  unfold excluded possible at h
  push_cast at h
  simp (disch := omega) only [Int.ofNat_sub] at h
  norm_num at h
  linear_combination h

private theorem recurrence (n : ℕ) (hn : 9 ≤ n) :
    (a n : ℤ) - 6 * a (n - 1) + 15 * a (n - 2) - 20 * a (n - 3) +
      15 * a (n - 4) - 6 * a (n - 5) + a (n - 6) = 0 := by
  simp (disch := omega) only [polynomial, Int.ofNat_sub]
  ring

open PowerSeries in
set_option maxRecDepth 6000 in
private theorem series :
    (1 - X) ^ 6 * PowerSeries.mk (fun n => (a n : ℤ)) =
      2 * X * (16 + 12 * X + 36 * X ^ 2 - 2 * X ^ 3 + 18 * X ^ 4 -
        33 * X ^ 5 + 16 * X ^ 6 - 3 * X ^ 7) := by
  have hden : (1 - X : ℤ⟦X⟧) ^ 6 =
      1 - C 6 * X ^ 1 + C 15 * X ^ 2 - C 20 * X ^ 3 +
        C 15 * X ^ 4 - C 6 * X ^ 5 + X ^ 6 := by
    norm_num
    ring
  have hnum : (2 * X : ℤ⟦X⟧) * (16 + 12 * X + 36 * X ^ 2 - 2 * X ^ 3 + 18 * X ^ 4 -
        33 * X ^ 5 + 16 * X ^ 6 - 3 * X ^ 7) =
      C 32 * X ^ 1 + C 24 * X ^ 2 + C 72 * X ^ 3 - C 4 * X ^ 4 +
        C 36 * X ^ 5 - C 66 * X ^ 6 + C 32 * X ^ 7 - C 6 * X ^ 8 := by
    norm_num
    ring
  rw [hden, hnum]
  ext n
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow]
  by_cases hn : n < 9
  · have h0 : a 0 = 0 := by simp [a]
    interval_cases n <;> norm_num [h0, count, excluded, possible]
  simp (disch := omega) only [if_pos, if_neg, mul_zero, add_zero, sub_zero]
  exact recurrence n (by omega)

theorem solve : type_of% @main := by
  refine ⟨series, ?_⟩
  intro n hn
  have h := recurrence n (by omega)
  omega

end A250354

theorem OMA.solution : type_of% @OMA.S_oeis_a250354.main := A250354.solve
