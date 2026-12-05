import OMAStatements.S_mo_456035
import Mathlib

/-!
Equality of the two trimmed matching scores accounts for Alice's first-move advantage.
The score ties can be counted by a signed prefix walk, with an exception for walks
whose maximum occurs before the first card of the opposite color.

We bound the normalized generating function of the ordinary walks by a strip
calculation and show that the contribution of the exceptions tends to zero.
The conjectured coefficient would force a strictly larger lower bound.
-/

namespace OMA.P_mo_456035

-- Count walks confined to an interval, then sum by length.
private def stripCount (k : ℤ) (t : ℤ) : ℕ → ℤ → ℕ
  | 0, s => if 0 ≤ s ∧ s ≤ k ∧ s = t then 1 else 0
  | n + 1, s => if 0 ≤ s ∧ s ≤ k then
      stripCount k t n (s - 1) + stripCount k t n (s + 1)
    else 0

private theorem stripCount_le (k t s : ℤ) (n : ℕ) : stripCount k t n s ≤ 2 ^ n := by
  induction n generalizing s with
  | zero => simp [stripCount]; split <;> decide
  | succ n ih =>
      rw [stripCount, pow_succ]
      split
      · have h1 := ih (s - 1)
        have h2 := ih (s + 1)
        omega
      · omega

private noncomputable def weight (q : ℝ) := q / (1 + q ^ 2)

private theorem weight_pos {q : ℝ} (hq : 0 < q) : 0 < weight q := by
  unfold weight
  positivity

private theorem weight_lt_half {q : ℝ} (hq : q < 1) : 2 * weight q < 1 := by
  have hs : 0 < (1 - q) ^ 2 := pow_pos (by linarith) _
  rw [weight, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  linarith

private theorem stripCount_summable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k t s : ℤ) :
    Summable (fun n => (stripCount k t n s : ℝ) * weight q ^ n) := by
  have hq := (weight_pos hq0).le
  refine (summable_geometric_of_lt_one (show 0 ≤ 2 * weight q by positivity)
    (weight_lt_half hq1)).of_nonneg_of_le (fun n => by positivity) ?_
  intro n
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast stripCount_le k t s n)
    (pow_nonneg (weight_pos hq0).le _)

private noncomputable def stripGF (q : ℝ) (k t s : ℤ) : ℝ :=
  ∑' n, (stripCount k t n s : ℝ) * weight q ^ n

private theorem stripGF_outside (q : ℝ) {k t s : ℤ} (hs : ¬(0 ≤ s ∧ s ≤ k)) :
    stripGF q k t s = 0 := by
  unfold stripGF
  have hz : (fun n => (stripCount k t n s : ℝ) * weight q ^ n) = fun _ : ℕ => (0 : ℝ) := by
    funext n
    cases n
    · have : ¬ (0 ≤ s ∧ s ≤ k ∧ s = t) := by tauto
      simp [stripCount, this]
    · simp [stripCount, hs]
  rw [hz, tsum_zero]

private theorem stripGF_step {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {k t s : ℤ} (hs : 0 ≤ s ∧ s ≤ k) :
    stripGF q k t s = (if s = t then 1 else 0) +
      weight q * (stripGF q k t (s - 1) + stripGF q k t (s + 1)) := by
  rw [stripGF, (stripCount_summable hq0 hq1 k t s).tsum_eq_zero_add]
  simp only [stripCount, hs.1, hs.2, true_and, if_true, pow_zero, mul_one]
  simp only [Nat.cast_add, pow_succ, add_mul]
  simp only [← mul_assoc]
  rw [Summable.tsum_add, tsum_mul_right, tsum_mul_right]
  · unfold stripGF
    split <;> simp <;> ring
  · exact (stripCount_summable hq0 hq1 k t (s - 1)).mul_right _
  · exact (stripCount_summable hq0 hq1 k t (s + 1)).mul_right _

private noncomputable def kernel (q : ℝ) (k t s : ℤ) : ℝ :=
  if s ≤ t then
    (q ^ (t - s) - q ^ (t + s + 2)) * (1 - q ^ (2 * (k - t + 1)))
  else
    (q ^ (s - t) - q ^ (s + t + 2)) * (1 - q ^ (2 * (k - s + 1)))

private noncomputable def normalizer (q : ℝ) (k : ℤ) : ℝ :=
  (1 - q ^ (2 : ℕ)) / (1 + q ^ (2 : ℕ)) * (1 - q ^ (2 * (k + 2)))

private theorem normalizer_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℤ} (hk : 0 ≤ k) :
    0 < normalizer q k := by
  have hq2 : q ^ (2 : ℕ) < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hk2 : (0 : ℤ) < 2 * (k + 2) := by omega
  have hp : q ^ (2 * (k + 2)) < 1 := zpow_lt_one₀ hq0 hq1 hk2
  exact mul_pos (div_pos (sub_pos.mpr hq2) (by positivity)) (sub_pos.mpr hp)

private theorem kernel_lower {q : ℝ} {k t : ℤ} (ht : 0 ≤ t) :
    kernel q k t (-1) = 0 := by
  unfold kernel
  rw [if_pos (by omega)]
  have : t - (-1) = t + (-1) + 2 := by ring
  rw [this, sub_self, zero_mul]

private theorem kernel_upper {q : ℝ} {k t : ℤ} (ht : t ≤ k) :
    kernel q k t (k + 1) = 0 := by
  unfold kernel
  rw [if_neg (by omega)]
  have : 2 * (k - (k + 1) + 1) = 0 := by ring
  rw [this, zpow_zero, sub_self, mul_zero]

private theorem kernel_eq_rev {q : ℝ} (hq : q ≠ 0) (k t s : ℤ) :
    kernel q k (k - t) (k - s) = kernel q k t s := by
  by_cases hs : s < t
  · rw [kernel, if_neg (by omega), kernel, if_pos hs.le]
    rw [show (k - s) - (k - t) = t - s by ring,
      show (k - s) + (k - t) + 2 = (t - s) + 2 * (k - t + 1) by ring,
      show t + s + 2 = (t - s) + 2 * (k - (k - s) + 1) by ring]
    simp only [zpow_add₀ hq]
    ring
  · by_cases he : s = t
    · subst s
      simp only [kernel, le_refl, if_true, sub_self, zpow_zero]
      rw [show k - t + (k - t) + 2 = 2 * (k - t + 1) by ring,
        show 2 * (k - (k - t) + 1) = t + t + 2 by ring, mul_comm]
    · have hh : k - s < k - t := by omega
      rw [kernel, if_pos hh.le, kernel, if_neg (by omega)]
      rw [show (k - t) - (k - s) = s - t by ring,
        show (k - t) + (k - s) + 2 = (s - t) + 2 * (k - s + 1) by ring,
        show s + t + 2 = (s - t) + 2 * (k - (k - t) + 1) by ring]
      simp only [zpow_add₀ hq]
      ring

private theorem kernel_step_left {q : ℝ} (hq : q ≠ 0) (k : ℤ) {s t : ℤ} (h : s < t) :
    kernel q k t s = weight q * (kernel q k t (s - 1) + kernel q k t (s + 1)) := by
  rw [kernel, if_pos h.le, kernel, if_pos (by omega), kernel, if_pos (by omega)]
  rw [show t - (s - 1) = t - s + 1 by ring,
    show t + (s - 1) + 2 = t + s + 2 - 1 by ring,
    show t - (s + 1) = t - s - 1 by ring,
    show t + (s + 1) + 2 = t + s + 2 + 1 by ring]
  simp only [zpow_add₀ hq, zpow_sub₀ hq, zpow_one]
  unfold weight
  field_simp
  ring

private theorem kernel_step {q : ℝ} (hq : q ≠ 0) (k s t : ℤ) :
    kernel q k t s = (if s = t then normalizer q k else 0) +
      weight q * (kernel q k t (s - 1) + kernel q k t (s + 1)) := by
  rcases lt_trichotomy s t with h | rfl | h
  · simpa [h.ne] using kernel_step_left hq k h
  · simp only [kernel, le_refl, if_true, if_pos (by omega : s - 1 ≤ s),
      if_neg (by omega : ¬ s + 1 ≤ s)]
    unfold normalizer weight
    rw [show s - s = 0 by ring, show s - (s - 1) = 1 by ring,
      show s + 1 - s = 1 by ring,
      show s + (s - 1) + 2 = s + s + 2 - 1 by ring,
      show s + 1 + s + 2 = s + s + 2 + 1 by ring,
      show 2 * (k - (s + 1) + 1) = 2 * (k - s + 1) - 2 by ring,
      show 2 * (k + 2) = s + s + 2 + 2 * (k - s + 1) by ring]
    simp only [zpow_add₀ hq, zpow_sub₀ hq, zpow_one, zpow_zero]
    field_simp
    ring
  · have hv := kernel_step_left hq k (show k - s < k - t by omega)
    rw [show k - s - 1 = k - (s + 1) by ring,
      show k - s + 1 = k - (s - 1) by ring,
      kernel_eq_rev hq, kernel_eq_rev hq, kernel_eq_rev hq, add_comm] at hv
    simpa [h.ne'] using hv


private theorem stripGF_closed {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {k t s : ℤ} (ht : 0 ≤ t ∧ t ≤ k) (hs : 0 ≤ s ∧ s ≤ k) :
    stripGF q k t s = kernel q k t s / normalizer q k := by
  let I := Finset.Icc (0 : ℤ) k
  have hI : I.Nonempty := ⟨s, Finset.mem_Icc.mpr hs⟩
  let err (u : ℤ) := |stripGF q k t u - kernel q k t u / normalizer q k|
  let M := I.sup' hI err
  obtain ⟨j, hj, hM⟩ := Finset.exists_mem_eq_sup' hI err
  change M = err j at hM
  have hj' := Finset.mem_Icc.mp hj
  have hnon : 0 ≤ M := by rw [hM]; exact abs_nonneg _
  have hub (u : ℤ) (hu : -1 ≤ u ∧ u ≤ k + 1) : err u ≤ M := by
    by_cases hin : 0 ≤ u ∧ u ≤ k
    · exact Finset.le_sup' err (Finset.mem_Icc.mpr hin)
    · have hz := stripGF_outside q (t := t) hin
      have hkz : kernel q k t u = 0 := by
        have h : u = -1 ∨ u = k + 1 := by omega
        rcases h with rfl | rfl
        · exact kernel_lower ht.1
        · exact kernel_upper ht.2
      simpa [err, hz, hkz] using hnon
  have hbound : M ≤ 2 * weight q * M := by
    calc
      M = err j := hM
      _ ≤ 2 * weight q * M := ?_
    have hg := stripGF_step hq0 hq1 (t := t) hj'
    have hk := kernel_step hq0.ne' k j t
    have hn := (normalizer_pos hq0 hq1 (ht.1.trans ht.2)).ne'
    have he :
        stripGF q k t j - kernel q k t j / normalizer q k =
        weight q * ((stripGF q k t (j - 1) - kernel q k t (j - 1) / normalizer q k) +
          (stripGF q k t (j + 1) - kernel q k t (j + 1) / normalizer q k)) := by
      rw [hg, hk]
      split <;> simp_all <;> field_simp <;> ring
    change |stripGF q k t j - kernel q k t j / normalizer q k| ≤ _
    rw [he, abs_mul, abs_of_pos (weight_pos hq0)]
    have h1 := hub (j - 1) (by omega)
    have h2 := hub (j + 1) (by omega)
    have h3 := abs_add_le
      (stripGF q k t (j - 1) - kernel q k t (j - 1) / normalizer q k)
      (stripGF q k t (j + 1) - kernel q k t (j + 1) / normalizer q k)
    change _ ≤ err (j - 1) + err (j + 1) at h3
    calc
      _ ≤ weight q * (M + M) := mul_le_mul_of_nonneg_left (h3.trans (add_le_add h1 h2))
        (weight_pos hq0).le
      _ = _ := by ring
  have hz : M = 0 := by
    have hh := weight_lt_half (q := q) hq1
    nlinarith
  have he := hub s (by omega)
  rw [hz] at he
  exact sub_eq_zero.mp (abs_nonpos_iff.mp he)


private def signStep (c : Bool) : ℤ := if c then 1 else -1

private def altitude {n : ℕ} (s : ℤ) (w : Fin n → Bool) (i : ℕ) : ℤ :=
  s + ∑ j : Fin n, if j.val < i then signStep (w j) else 0

private theorem altitude_zero {n : ℕ} (s : ℤ) (w : Fin n → Bool) :
    altitude s w 0 = s := by simp [altitude]

private theorem altitude_cons {n : ℕ} (s : ℤ) (c : Bool) (w : Fin n → Bool) (i : ℕ) :
    altitude s (Fin.cons c w) (i + 1) = altitude (s + signStep c) w i := by
  simp [altitude, Fin.sum_univ_succ, ← add_assoc]

private def insideStrip {n : ℕ} (k t s : ℤ) (w : Fin n → Bool) : Prop :=
  altitude s w n = t ∧ ∀ i : Fin (n + 1), 0 ≤ altitude s w i ∧ altitude s w i ≤ k

private theorem insideStrip_cons {n : ℕ} (k t s : ℤ) (c : Bool) (w : Fin n → Bool) :
    insideStrip k t s (Fin.cons c w) ↔ (0 ≤ s ∧ s ≤ k) ∧
      insideStrip k t (s + signStep c) w := by
  unfold insideStrip
  rw [Fin.forall_fin_succ]
  simp only [Fin.val_zero, altitude_zero, Fin.val_succ, altitude_cons]
  tauto

private instance insideStripDecidable {n : ℕ} (k t s : ℤ) (w : Fin n → Bool) :
    Decidable (insideStrip k t s w) := by
  unfold insideStrip
  infer_instance

private theorem stripCount_counts (k t s : ℤ) (n : ℕ) :
    stripCount k t n s = (Finset.univ.filter (insideStrip (n := n) k t s)).card := by
  classical
  induction n generalizing s with
  | zero =>
    unfold stripCount
    have h0 (w : Fin 0 → Bool) : insideStrip k t s w ↔ 0 ≤ s ∧ s ≤ k ∧ s = t := by
      change (altitude s w 0 = t ∧ ∀ i : Fin 1, _) ↔ _
      simp only [altitude_zero, Fin.forall_fin_one, Fin.val_zero]
      tauto
    simp_rw [h0]
    by_cases h : 0 ≤ s ∧ s ≤ k ∧ s = t
    · rw [if_pos h, Finset.filter_true_of_mem (fun _ _ => h)]
      simp
    · simp [h]
  | succ n ih =>
    rw [stripCount]
    by_cases h : 0 ≤ s ∧ s ≤ k
    · rw [if_pos h, ih (s - 1), ih (s + 1)]
      let F := Finset.univ.filter (insideStrip (n := n) k t (s - 1))
      let T := Finset.univ.filter (insideStrip (n := n) k t (s + 1))
      let prepend (c : Bool) (w : Fin n → Bool) : Fin (n + 1) → Bool := Fin.cons c w
      have hpr (c : Bool) : Function.Injective (prepend c) := by
        intro x y hxy
        have z := congrArg (fun w : Fin (n + 1) → Bool => Fin.tail w) hxy
        simpa [prepend] using z
      have hf : F.card = (F.image (prepend false)).card :=
        (Finset.card_image_of_injective F (hpr false)).symm
      have ht : T.card = (T.image (prepend true)).card :=
        (Finset.card_image_of_injective T (hpr true)).symm
      change F.card + T.card = _
      rw [hf, ht, ← Finset.card_union_of_disjoint]
      · congr 1
        ext w
        have hrec : Fin.cons (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
        have hcons (c : Bool) (v : Fin n → Bool) :
            Fin.cons c v = w ↔ c = w 0 ∧ v = Fin.tail w := by
          constructor
          · intro e
            exact ⟨by simpa using congrFun e 0, by
              simpa using congrArg (fun p : Fin (n + 1) → Bool => Fin.tail p) e⟩
          · rintro ⟨rfl, rfl⟩
            exact hrec
        conv_rhs => rw [← hrec]
        cases hw : w 0
        · simp [prepend, F, T, hcons, hw, insideStrip_cons, h, signStep, sub_eq_add_neg]
        · simp [prepend, F, T, hcons, hw, insideStrip_cons, h, signStep]
      · apply Finset.disjoint_left.mpr
        intro w hwf hwt
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hwf
        obtain ⟨v, _, he⟩ := Finset.mem_image.mp hwt
        have e := congrFun he 0
        simp [prepend] at e
    · rw [if_neg h]
      symm
      apply Finset.card_eq_zero.mpr
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hS
      have hh := hS.2 0
      exact h (by simpa [altitude_zero] using hh)


private theorem altitude_shift {n : ℕ} (s d : ℤ) (w : Fin n → Bool) (i : ℕ) :
    altitude (s + d) w i = altitude s w i + d := by
  unfold altitude
  ring

private theorem stripCount_outside_target {k t : ℤ} (ht : ¬ (0 ≤ t ∧ t ≤ k)) (n : ℕ) (s : ℤ) :
    stripCount k t n s = 0 := by
  rw [stripCount_counts, Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have hh := (Finset.mem_filter.mp hw).2
  apply ht
  have hlast := hh.2 (Fin.last n)
  simpa [hh.1] using hlast

private theorem stripGF_outside_target (q : ℝ) {k t : ℤ} (ht : ¬(0 ≤ t ∧ t ≤ k)) (s : ℤ) :
    stripGF q k t s = 0 := by
  simp [stripGF, stripCount_outside_target ht]

-- Require a visit to both boundaries so that the strip width is unique.
private def exactStrip {n : ℕ} (k t s : ℤ) (w : Fin n → Bool) : Prop :=
  insideStrip k t s w ∧ (∃ i : Fin (n + 1), altitude s w i = 0) ∧
    (∃ i : Fin (n + 1), altitude s w i = k)

private instance exactStripDecidable {n : ℕ} (k t s : ℤ) (w : Fin n → Bool) :
    Decidable (exactStrip k t s w) := by
  unfold exactStrip
  infer_instance

private def exactStripCount (k t s : ℤ) (n : ℕ) : ℕ :=
  (Finset.univ.filter (exactStrip (n := n) k t s)).card

private theorem exactStripCount_le (k t s : ℤ) (n : ℕ) :
    exactStripCount k t s n ≤ stripCount k t n s := by
  rw [stripCount_counts]
  apply Finset.card_le_card
  intro w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩

private theorem exactStrip_inclusion_exclusion (k t s : ℤ) (n : ℕ) :
    exactStripCount k t s n + stripCount (k - 1) t n s +
        stripCount (k - 1) (t - 1) n (s - 1) =
      stripCount k t n s + stripCount (k - 2) (t - 1) n (s - 1) := by
  classical
  let X := Finset.univ.filter (exactStrip (n := n) k t s)
  let A := Finset.univ.filter (insideStrip (n := n) (k - 1) t s)
  let B := Finset.univ.filter (insideStrip (n := n) (k - 1) (t - 1) (s - 1))
  let C := Finset.univ.filter (insideStrip (n := n) k t s)
  let D := Finset.univ.filter (insideStrip (n := n) (k - 2) (t - 1) (s - 1))
  have hA (w : Fin n → Bool) :
      w ∈ A ↔ insideStrip k t s w ∧ ¬ (∃ i : Fin (n + 1), altitude s w i = k) := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, insideStrip, not_exists]
    constructor
    · rintro ⟨he, hh⟩
      exact ⟨⟨he, fun i => ⟨(hh i).1, by linarith [(hh i).2]⟩⟩,
        fun i hz => (by linarith [(hh i).2] : False)⟩
    · rintro ⟨⟨he, hh⟩, hk⟩
      exact ⟨he, fun i => ⟨(hh i).1, by have := hk i; have := (hh i).2; omega⟩⟩
  have hB (w : Fin n → Bool) :
      w ∈ B ↔ insideStrip k t s w ∧ ¬ (∃ i : Fin (n + 1), altitude s w i = 0) := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, insideStrip, not_exists]
    simp_rw [sub_eq_add_neg, altitude_shift]
    constructor
    · rintro ⟨he, hh⟩
      exact ⟨⟨by omega, fun i => ⟨by linarith [(hh i).1], by linarith [(hh i).2]⟩⟩,
        fun i hz => (by linarith [(hh i).1] : False)⟩
    · rintro ⟨⟨he, hh⟩, hk⟩
      exact ⟨by omega, fun i => ⟨by have := hk i; have := (hh i).1; omega,
        by linarith [(hh i).2]⟩⟩
  have hD (w : Fin n → Bool) :
      w ∈ D ↔ w ∈ A ∧ w ∈ B := by
    simp only [A, B, D, Finset.mem_filter, Finset.mem_univ, true_and, insideStrip]
    simp_rw [sub_eq_add_neg, altitude_shift]
    constructor
    · rintro ⟨he, hh⟩
      exact ⟨⟨by omega, fun i => ⟨by linarith [(hh i).1], by linarith [(hh i).2]⟩⟩,
        he, fun i => ⟨(hh i).1, by linarith [(hh i).2]⟩⟩
    · rintro ⟨⟨_, ha⟩, he, hb⟩
      exact ⟨he, fun i => ⟨(hb i).1, by linarith [(ha i).2]⟩⟩
  have hunion : X ∪ (A ∪ B) = C := by
    ext w
    simp only [X, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, exactStrip]
    rw [hA, hB]
    tauto
  have hd : Disjoint X (A ∪ B) := by
    apply Finset.disjoint_left.mpr
    intro w hw hab
    obtain ⟨_, h0, hk⟩ := (Finset.mem_filter.mp hw).2
    rcases Finset.mem_union.mp hab with hh | hh
    · exact ((hA w).mp hh).2 hk
    · exact ((hB w).mp hh).2 h0
  have hi : A ∩ B = D := by ext w; exact Finset.mem_inter.trans (hD w).symm
  have hc1 := Finset.card_union_of_disjoint hd
  rw [hunion] at hc1
  have hc2 := Finset.card_union_add_card_inter A B
  rw [hi] at hc2
  simp only [stripCount_counts]
  change X.card + A.card + B.card = C.card + D.card
  omega


private noncomputable def freeNumerator (q : ℝ) (k : ℕ) : ℝ :=
  if Even k then (1 + q ^ 2) / (1 - q ^ 2) else 2 * q / (1 - q ^ 2)

private noncomputable def absPowerSum (q : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), q ^ (|(k : ℤ) - 2 * (i : ℤ)|)

private theorem absPowerSum_step (q : ℝ) (k : ℕ) :
    absPowerSum q (k + 2) = absPowerSum q k + 2 * q ^ (k + 2) := by
  unfold absPowerSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, mul_zero, sub_zero]
  have h1 : |(k : ℤ) + 2| = (k : ℤ) + 2 := abs_of_nonneg (by omega)
  have h2 : |(k : ℤ) + 2 - 2 * ((k : ℤ) + 2)| = (k : ℤ) + 2 := by
    rw [abs_of_nonpos (by omega)]
    ring
  rw [h1, h2]
  simp_rw [show ∀ i : ℕ, (k : ℤ) + 2 - 2 * ((i : ℤ) + 1) = k - 2 * (i : ℤ) by intros; ring]
  rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_add, zpow_natCast]
  ring

private theorem absPowerSum_closed {q : ℝ} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (k : ℕ) :
    absPowerSum q k = freeNumerator q k - 2 * q ^ (k + 2) / (1 - q ^ 2) := by
  induction k using Nat.twoStepInduction with
  | zero =>
      unfold absPowerSum freeNumerator
      simp
      field_simp
      ring
  | one =>
      unfold absPowerSum freeNumerator
      simp [Finset.sum_range_succ]
      field_simp
      ring
  | more k ih _ =>
      rw [absPowerSum_step, ih]
      have hpar : Even (k + 2) ↔ Even k := by
        constructor <;> rintro ⟨v, hv⟩
        · exact ⟨v - 1, by omega⟩
        · exact ⟨v + 1, by omega⟩
      simp only [freeNumerator, hpar]
      rw [pow_add q (k + 2) 2]
      field_simp
      ring

private theorem absPowerSum_inverse {q : ℝ} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), q ^ (-|(k : ℤ) - 2 * (i : ℤ)|)) =
      -freeNumerator q k + 2 * q ^ (-(k : ℤ)) / (1 - q ^ 2) := by
  have hqin : (q⁻¹ : ℝ) ^ 2 ≠ 1 := by
    rw [inv_pow]
    intro h
    apply hq2
    simpa using congrArg (fun x : ℝ => x⁻¹) h
  simp_rw [zpow_neg, ← inv_zpow]
  change absPowerSum q⁻¹ k = _
  rw [absPowerSum_closed (inv_ne_zero hq) hqin]
  have hfn : freeNumerator q⁻¹ k = -freeNumerator q k := by
    unfold freeNumerator
    split <;> simp only [inv_pow] <;> field_simp <;> ring
  rw [hfn, inv_pow, inv_pow, zpow_natCast, inv_pow, pow_add q k 2]
  field_simp
  ring

private theorem kernel_reflected {q : ℝ} (hq : q ≠ 0) (k i : ℤ) :
    kernel q k (k - i) i =
      q ^ (|k - 2 * i|) - 2 * q ^ (k + 2) + q ^ (2 * (k + 2) - |k - 2 * i|) := by
  unfold kernel
  by_cases hi : i ≤ k - i
  · rw [if_pos hi, abs_of_nonneg (by omega)]
    have h1 : k - i - i = k - 2 * i := by ring
    have h2 : k - i + i + 2 = k + 2 := by ring
    have h3 : (k - 2 * i) + 2 * (k - (k - i) + 1) = k + 2 := by ring
    have h4 : (k + 2) + 2 * (k - (k - i) + 1) = 2 * (k + 2) - (k - 2 * i) := by ring
    have h5 := zpow_add₀ hq (k - 2 * i) (2 * (k - (k - i) + 1))
    rw [h3] at h5
    rw [h1, h2, ← h4, zpow_add₀ hq (k + 2), h5]
    ring
  · rw [if_neg hi, abs_of_nonpos (by omega)]
    have h1 : i - (k - i) = -(k - 2 * i) := by ring
    have h2 : i + (k - i) + 2 = k + 2 := by ring
    have h3 : -(k - 2 * i) + 2 * (k - i + 1) = k + 2 := by ring
    have h4 : (k + 2) + 2 * (k - i + 1) = 2 * (k + 2) - -(k - 2 * i) := by ring
    have h5 := zpow_add₀ hq (-(k - 2 * i)) (2 * (k - i + 1))
    rw [h3] at h5
    rw [h1, h2, ← h4, zpow_add₀ hq (k + 2), h5]
    ring

-- Sum over all starts with their endpoints reflected across the middle of the strip.
private noncomputable def reflectedTrace (q : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), stripGF q k ((k : ℤ) - i) i

private theorem trace_kernel_sum {q : ℝ} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), kernel q k ((k : ℤ) - i) i) =
      freeNumerator q k * (1 - q ^ (2 * (k + 2))) -
        2 * ((k : ℝ) + 2) * q ^ (k + 2) := by
  simp_rw [kernel_reflected hq, zpow_sub₀ hq, div_eq_mul_inv, ← zpow_neg]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [absPowerSum_inverse hq hq2]
  change absPowerSum q k - _ + _ = _
  rw [absPowerSum_closed hq hq2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h0 : q ^ ((k : ℤ) + 2) = q ^ k * q ^ 2 := by
    rw [zpow_add₀ hq, zpow_natCast]
    norm_num
  have h1 : q ^ (2 * ((k : ℤ) + 2)) = (q ^ k * q ^ 2) ^ 2 := by
    rw [mul_comm, zpow_mul, h0]
    norm_num
  rw [h0, h1, zpow_neg, zpow_natCast, pow_add q k 2, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private theorem reflectedTrace_closed {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    reflectedTrace q k = (freeNumerator q k * (1 - q ^ (2 * (k + 2))) -
      2 * ((k : ℝ) + 2) * q ^ (k + 2)) / normalizer q k := by
  unfold reflectedTrace
  have hq2 : q ^ 2 ≠ 1 := (pow_lt_one₀ hq0.le hq1 (by decide : (2 : ℕ) ≠ 0)).ne
  rw [← trace_kernel_sum hq0.ne' hq2, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := by simpa using Finset.mem_range.mp hi
  apply stripGF_closed hq0 hq1 <;> omega

private theorem kernel_comm (q : ℝ) (k s t : ℤ) :
    kernel q k t s = kernel q k s t := by
  rcases lt_trichotomy s t with h | rfl | h
  · simp only [kernel, if_pos h.le, if_neg (not_le_of_gt h)]
  · rfl
  · simp only [kernel, if_pos h.le, if_neg (not_le_of_gt h)]

private theorem stripGF_comm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k s t : ℤ) :
    stripGF q k t s = stripGF q k s t := by
  by_cases hs : 0 ≤ s ∧ s ≤ k
  · by_cases ht : 0 ≤ t ∧ t ≤ k
    · rw [stripGF_closed hq0 hq1 ht hs, stripGF_closed hq0 hq1 hs ht, kernel_comm]
    · rw [stripGF_outside_target q ht, stripGF_outside q ht]
  · rw [stripGF_outside q hs, stripGF_outside_target q hs]

private theorem stripGF_rev {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k s t : ℤ) :
    stripGF q k (k - t) (k - s) = stripGF q k t s := by
  by_cases hs : 0 ≤ s ∧ s ≤ k
  · by_cases ht : 0 ≤ t ∧ t ≤ k
    · rw [stripGF_closed hq0 hq1 ht hs,
        stripGF_closed hq0 hq1 (by omega) (by omega), kernel_eq_rev hq0.ne']
    · rw [stripGF_outside_target q ht, stripGF_outside_target q (by omega)]
  · rw [stripGF_outside q hs, stripGF_outside q (by omega)]

private noncomputable def shiftedTrace (q : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 2), stripGF q k ((k : ℤ) + 1 - i) i

private theorem trace_left_neighbor {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), stripGF q k ((k : ℤ) - i) ((i : ℤ) - 1)) =
      shiftedTrace q k := by
  unfold shiftedTrace
  conv_rhs => rw [Finset.sum_range_succ]
  have hZ : stripGF q k ((k : ℤ) + 1 - ((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) = 0 :=
    stripGF_outside q (by push_cast; omega)
  rw [hZ, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [← stripGF_rev hq0 hq1]
  rw [show (k : ℤ) - ((k : ℤ) - i) = i by ring,
    show (k : ℤ) - ((i : ℤ) - 1) = (k : ℤ) + 1 - i by ring,
    stripGF_comm hq0 hq1]

private theorem trace_right_neighbor (q : ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), stripGF q k ((k : ℤ) - i) ((i : ℤ) + 1)) =
      shiftedTrace q k := by
  unfold shiftedTrace
  conv_rhs => rw [Finset.sum_range_succ']
  have hZ : stripGF q k ((k : ℤ) + 1 - ((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = 0 :=
    stripGF_outside_target q (by push_cast; omega) _
  rw [hZ, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  congr 1
  ring

private theorem trace_diagonal (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), if (i : ℤ) = (k : ℤ) - i then (1 : ℝ) else 0) =
      if Even k then 1 else 0 := by
  by_cases h : Even k
  · obtain ⟨j, hj⟩ := h
    have hmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    rw [if_pos ⟨j, hj⟩, Finset.sum_eq_single_of_mem j hmem]
    · rw [if_pos (by omega)]
    · intro i hi hne
      rw [if_neg (by omega)]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg]
    intro hh
    exact h ⟨i, by omega⟩

private theorem trace_step {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    reflectedTrace q k = (if Even k then 1 else 0) + 2 * weight q * shiftedTrace q k := by
  unfold reflectedTrace
  calc
    _ = ∑ i ∈ Finset.range (k + 1),
      ((if (i : ℤ) = (k : ℤ) - i then (1 : ℝ) else 0) + weight q *
        (stripGF q k ((k : ℤ) - i) ((i : ℤ) - 1) + stripGF q k ((k : ℤ) - i) ((i : ℤ) + 1))) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hik : i ≤ k := by simpa using Finset.mem_range.mp hi
          exact stripGF_step hq0 hq1 (by omega)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [trace_diagonal, trace_left_neighbor hq0 hq1, trace_right_neighbor]
      ring

private noncomputable def exactGF (q : ℝ) (k t s : ℤ) : ℝ :=
  ∑' n, (exactStripCount k t s n : ℝ) * weight q ^ n

private theorem exactGF_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k t s : ℤ) :
    exactGF q k t s =
      stripGF q k t s - stripGF q (k - 1) t s - stripGF q (k - 1) (t - 1) (s - 1) +
        stripGF q (k - 2) (t - 1) (s - 1) := by
  unfold exactGF stripGF
  have hs := stripCount_summable hq0 hq1
  rw [← (hs k t s).tsum_sub (hs (k - 1) t s),
    ← ((hs k t s).sub (hs (k - 1) t s)).tsum_sub (hs (k - 1) (t - 1) (s - 1)),
    ← (((hs k t s).sub (hs (k - 1) t s)).sub (hs (k - 1) (t - 1) (s - 1))).tsum_add
      (hs (k - 2) (t - 1) (s - 1))]
  apply tsum_congr
  intro n
  have h := exactStrip_inclusion_exclusion k t s n
  have hh := congrArg (fun r : ℕ => (r : ℝ)) h
  push_cast at hh
  linear_combination weight q ^ n * hh

private noncomputable def exactTrace (q : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), exactGF q k ((k : ℤ) - i) i

private theorem exactTrace_succ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    exactTrace q (k + 1) = reflectedTrace q (k + 1) - 2 * shiftedTrace q k +
      (if k = 0 then 0 else reflectedTrace q (k - 1)) := by
  unfold exactTrace
  simp_rw [exactGF_eq hq0 hq1, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hBase : (∑ i ∈ Finset.range (k + 1 + 1), stripGF q ((k : ℤ) + 1) ((k : ℤ) + 1 - i) i) =
      reflectedTrace q (k + 1) := by simp [reflectedTrace]
  have hL : (∑ i ∈ Finset.range (k + 1 + 1),
      stripGF q k ((k : ℤ) + 1 - i - 1) ((i : ℤ) - 1)) = shiftedTrace q k := by
    rw [Finset.sum_range_succ]
    have hz : stripGF q k ((k : ℤ) + 1 - ((k + 1 : ℕ) : ℤ) - 1) (((k + 1 : ℕ) : ℤ) - 1) = 0 :=
      stripGF_outside_target q (by push_cast; omega) _
    rw [hz, add_zero, ← trace_left_neighbor hq0 hq1]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show (k : ℤ) + 1 - i - 1 = (k : ℤ) - i by ring]
  have hLast : (∑ i ∈ Finset.range (k + 1 + 1),
      stripGF q ((k : ℤ) + 1 - 2) ((k : ℤ) + 1 - i - 1) ((i : ℤ) - 1)) =
      (if k = 0 then 0 else reflectedTrace q (k - 1)) := by
    cases k with
    | zero =>
      rw [if_pos rfl]
      apply Finset.sum_eq_zero
      intro i _
      exact stripGF_outside q (by omega)
    | succ j =>
      rw [if_neg (Nat.succ_ne_zero j), Nat.succ_sub_one, Finset.sum_range_succ']
      have hz : stripGF q (((j + 1 : ℕ) : ℤ) + 1 - 2)
        (((j + 1 : ℕ) : ℤ) + 1 - ((0 : ℕ) : ℤ) - 1) (((0 : ℕ) : ℤ) - 1) = 0 :=
        stripGF_outside q (by omega)
      rw [hz, add_zero, Finset.sum_range_succ]
      have hz' : stripGF q (((j + 1 : ℕ) : ℤ) + 1 - 2)
        (((j + 1 : ℕ) : ℤ) + 1 - (((j + 1) + 1 : ℕ) : ℤ) - 1)
        ((((j + 1) + 1 : ℕ) : ℤ) - 1) = 0 := stripGF_outside q (by push_cast; omega)
      rw [hz', add_zero, reflectedTrace]
      apply Finset.sum_congr rfl
      intro i hi
      push_cast
      congr 1 <;> ring
  rw [hBase, hL, hLast]
  change reflectedTrace q (k + 1) - shiftedTrace q k - shiftedTrace q k + _ = _
  ring

private noncomputable def traceDeficit (q : ℝ) (k : ℕ) : ℝ :=
  2 * ((1 + q ^ 2) / (1 - q ^ 2)) * ((k : ℝ) + 2) * q ^ (k + 2) /
    (1 - q ^ (2 * (k + 2)))

private noncomputable def traceFree (q : ℝ) (k : ℕ) : ℝ :=
  if Even k then 1 / (1 - 4 * weight q ^ 2) else 2 * weight q / (1 - 4 * weight q ^ 2)

private theorem reflectedTrace_sub_deficit {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    reflectedTrace q k = traceFree q k - traceDeficit q k := by
  rw [reflectedTrace_closed hq0 hq1]
  unfold traceFree traceDeficit freeNumerator normalizer weight
  have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hq4 : q ^ (2 * (k + 2)) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hden : 1 - 4 * (q / (1 + q ^ 2)) ^ 2 = (1 - q ^ 2) ^ 2 / (1 + q ^ 2) ^ 2 := by
    have hp : 1 + q ^ 2 ≠ 0 := by positivity
    field_simp [hp]
    ring
  rw [hden]
  rw [show (2 : ℤ) * ((k : ℤ) + 2) = ((2 * (k + 2) : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast]
  split <;> field_simp [sub_ne_zero.mpr hq2.ne.symm, sub_ne_zero.mpr hq4.ne.symm]

private theorem exactTrace_ge_two {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    exactTrace q (k + 2) =
      traceDeficit q (k + 1) / weight q - traceDeficit q (k + 2) - traceDeficit q k := by
  have hq := (weight_pos hq0).ne'
  have hz := weight_lt_half (q := q) hq1
  have hpos := weight_pos hq0
  have hh := trace_step hq0 hq1 (k + 1)
  have hshift : 2 * shiftedTrace q (k + 1) =
      (reflectedTrace q (k + 1) - if Even (k + 1) then 1 else 0) / weight q := by
    apply (eq_div_iff hq).mpr
    linarith only [hh]
  rw [exactTrace_succ hq0 hq1 (k + 1), if_neg (by omega : k + 1 ≠ 0), Nat.add_sub_cancel,
    hshift, reflectedTrace_sub_deficit hq0 hq1, reflectedTrace_sub_deficit hq0 hq1,
    reflectedTrace_sub_deficit hq0 hq1]
  have he : Even (k + 2) ↔ Even k := by
    constructor <;> rintro ⟨v, hv⟩
    · exact ⟨v - 1, by omega⟩
    · exact ⟨v + 1, by omega⟩
  have he' : Even (k + 1) ↔ ¬ Even k := by simp only [even_iff_two_dvd]; omega
  have hne : 1 - 4 * weight q ^ 2 ≠ 0 := by
    intro e
    nlinarith
  unfold traceFree
  by_cases h : Even k
  · simp only [if_pos h, if_pos (he.mpr h), if_neg (fun hp => (he'.mp hp) h)]
    have hneN : 1 - weight q ^ 2 * 4 ≠ 0 := by simpa [mul_comm] using hne
    ring_nf
    field_simp [hq, hne, hneN]
    ring
  · simp only [if_neg h, if_neg (fun hp => h (he.mp hp)), if_pos (he'.mpr h)]
    have hneN : 1 - weight q ^ 2 * 4 ≠ 0 := by simpa [mul_comm] using hne
    ring_nf
    field_simp [hq, hne, hneN]
    ring

private theorem stripGF_origin (q : ℝ) : stripGF q 0 0 0 = 1 := by
  unfold stripGF
  have h1 : (fun n : ℕ => (stripCount 0 0 n 0 : ℝ) * weight q ^ n) =
      fun n => if n = 0 then 1 else 0 := by
    funext n
    cases n with
    | zero => simp [stripCount]
    | succ n =>
      have hzA : stripCount 0 0 n (-1) = 0 := by cases n <;> simp [stripCount]
      have hzB : stripCount 0 0 n 1 = 0 := by cases n <;> simp [stripCount]
      have hz : stripCount 0 0 (n + 1) 0 = 0 := by
        simp [stripCount, hzA, hzB]
      simp [hz]
  rw [h1, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

private theorem exactTrace_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    exactTrace q 0 = 1 := by
  simp only [exactTrace, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, sub_zero]
  rw [exactGF_eq hq0 hq1, stripGF_origin]
  have hA : stripGF q (0 - 1) 0 0 = 0 := stripGF_outside q (by omega)
  have hB : stripGF q (0 - 1) (0 - 1) (0 - 1) = 0 := stripGF_outside q (by omega)
  have hC : stripGF q (0 - 2) (0 - 1) (0 - 1) = 0 := stripGF_outside q (by omega)
  rw [hA, hB, hC]
  ring

private theorem reflectedTrace_zero (q : ℝ) : reflectedTrace q 0 = 1 := by
  simp [reflectedTrace, stripGF_origin]

private theorem exactTrace_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    exactTrace q 1 = reflectedTrace q 1 := by
  rw [exactTrace_succ hq0 hq1 0, if_pos rfl, add_zero]
  have h := trace_step hq0 hq1 0
  rw [reflectedTrace_zero, if_pos (by exact ⟨0, rfl⟩ : Even (0 : ℕ))] at h
  have hpos := weight_pos hq0
  nlinarith only [h, hpos]

private theorem exactTrace_summable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hD : Summable (traceDeficit q)) : Summable (exactTrace q) := by
  rw [← summable_nat_add_iff 2]
  simp_rw [exactTrace_ge_two hq0 hq1]
  exact ((((summable_nat_add_iff 1).mpr hD).div_const (weight q)).sub
    ((summable_nat_add_iff 2).mpr hD)).sub hD

private theorem exactTrace_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hD : Summable (traceDeficit q)) :
    (∑' k, exactTrace q k) =
      1 / (1 + 2 * weight q) + (1 / weight q - 2) * (∑' k, traceDeficit q k) := by
  have hq := (weight_pos hq0).ne'
  have hz := weight_lt_half (q := q) hq1
  have hpos := weight_pos hq0
  have hE := exactTrace_summable hq0 hq1 hD
  have hsum1 := ((summable_nat_add_iff 1).mpr hD).tsum_eq_zero_add
  have hsum2 := hD.tsum_eq_zero_add
  have htail : (∑' k, traceDeficit q (k + 2)) =
      (∑' k, traceDeficit q k) - traceDeficit q 0 - traceDeficit q 1 := by
    linarith only [hsum1, hsum2]
  have hcalc : (∑' k, exactTrace q (k + 2)) =
      ((∑' k, traceDeficit q k) - traceDeficit q 0) / weight q -
        ((∑' k, traceDeficit q k) - traceDeficit q 0 - traceDeficit q 1) -
        (∑' k, traceDeficit q k) := by
    simp_rw [exactTrace_ge_two hq0 hq1]
    have hS1 := (summable_nat_add_iff 1).mpr hD
    have hS2 := (summable_nat_add_iff 2).mpr hD
    rw [((hS1.div_const _).sub hS2).tsum_sub hD, (hS1.div_const _).tsum_sub hS2,
      tsum_div_const, htail]
    rw [show (∑' k, traceDeficit q (k + 1)) =
      (∑' k, traceDeficit q k) - traceDeficit q 0 by linarith only [hsum2]]
  have hsum := hE.tsum_eq_zero_add
  have hsum' := ((summable_nat_add_iff 1).mpr hE).tsum_eq_zero_add
  rw [hsum, hsum', hcalc, exactTrace_zero hq0 hq1, exactTrace_one hq0 hq1,
    reflectedTrace_sub_deficit hq0 hq1]
  have h0 := reflectedTrace_sub_deficit hq0 hq1 0
  rw [reflectedTrace_zero, traceFree, if_pos (by exact ⟨0, rfl⟩ : Even (0 : ℕ))] at h0
  have hf : traceDeficit q 0 = 1 / (1 - 4 * weight q ^ 2) - 1 := by linarith
  have hne : 1 - 4 * weight q ^ 2 ≠ 0 := by intro e; nlinarith
  have hne' : 1 + 2 * weight q ≠ 0 := by linarith
  rw [hf, traceFree, if_neg (by simp : ¬ Even (1 : ℕ))]
  have hneN : 1 - weight q ^ 2 * 4 ≠ 0 := by simpa [mul_comm] using hne
  have hneN' : 1 + weight q * 2 ≠ 0 := by simpa [mul_comm] using hne'
  ring_nf
  field_simp [hq, hneN, hneN']
  ring

private theorem geom_sum_sqrt_lower {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    (k : ℝ) * Real.sqrt (q ^ k) ≤ ∑ i ∈ Finset.range k, q ^ i := by
  have hs := Finset.sum_range_reflect (fun i => q ^ i) k
  have hpair (i : ℕ) (hi : i ∈ Finset.range k) :
      2 * Real.sqrt (q ^ k) ≤ q ^ i + q ^ (k - 1 - i) := by
    have hi' := Finset.mem_range.mp hi
    have hmul : q ^ k ≤ q ^ i * q ^ (k - 1 - i) := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    have hsq := Real.sq_sqrt (show 0 ≤ q ^ k by positivity)
    have hsum : 0 ≤ q ^ i + q ^ (k - 1 - i) := by positivity
    nlinarith [sq_nonneg (q ^ i - q ^ (k - 1 - i)), sq_nonneg (q ^ i + q ^ (k - 1 - i) -
      2 * Real.sqrt (q ^ k)), mul_nonneg hsum (Real.sqrt_nonneg (q ^ k))]
  have h := Finset.sum_le_sum hpair
  simp only [Finset.sum_add_distrib, hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith

private theorem geometric_lambert_term {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ}
    (hk : 0 < k) : (1 - q) ^ 2 * q ^ k / (1 - q ^ k) ^ 2 ≤ 1 / (k : ℝ) ^ 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs := mul_le_mul_of_nonneg_right (geom_sum_sqrt_lower hq0 hq1 k) (sub_nonneg.mpr hq1.le)
  rw [geom_sum_mul_neg] at hs
  have hl : 0 ≤ (k : ℝ) * Real.sqrt (q ^ k) * (1 - q) := by positivity
  have hr : 0 < 1 - q ^ k := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 hk.ne')
  have hh := pow_le_pow_left₀ hl hs 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ q ^ k)] at hh
  apply (div_le_div_iff₀ (sq_pos_of_pos hr) (sq_pos_of_pos hk')).mpr
  convert hh using 1 <;> ring

private theorem hasSum_odd_reciprocal_sq :
    HasSum (fun n : ℕ => (1 : ℝ) / (2 * n + 1) ^ 2) (Real.pi ^ 2 / 8) := by
  let f (n : ℕ) := (1 : ℝ) / (n : ℝ) ^ 2
  have hS : HasSum f (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hP := (Nat.divModEquiv 2).symm.hasSum_iff.mpr hS
  let g (n : ℕ) (i : Fin 2) := f ((Nat.divModEquiv 2).symm (n, i))
  change HasSum (fun p : ℕ × Fin 2 => g p.1 p.2) _ at hP
  have hE := hS.mul_left (1 / 4 : ℝ)
  have hg0 (n : ℕ) : g n 0 = (1 / 4 : ℝ) * f n := by
    unfold g f
    simp [Nat.divModEquiv]
    ring
  have hg1 (n : ℕ) : g n 1 = (1 : ℝ) / (2 * n + 1) ^ 2 := by
    simp [g, f, Nat.divModEquiv, mul_comm]
  have hpart := hP.prod_fiberwise fun n => hasSum_fintype (g n)
  simp only [Fin.sum_univ_two, hg0, hg1] at hpart
  convert hpart.sub hE using 1
  all_goals first | ring | (ext n; ring)

private theorem lambert_sum_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun k : ℕ => (1 - q) ^ 2 * q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) ^ 2) ∧
    (∑' k : ℕ, (1 - q) ^ 2 * q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) ^ 2) ≤ Real.pi ^ 2 / 8 := by
  have hnon (k : ℕ) : 0 ≤ (1 - q) ^ 2 * q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) ^ 2 :=
    by positivity
  have hle (k : ℕ) : (1 - q) ^ 2 * q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) ^ 2 ≤
      (1 : ℝ) / (2 * k + 1) ^ 2 := by
    convert geometric_lambert_term hq0 hq1 (k := 2 * k + 1) (by omega) using 1
    push_cast
    rfl
  have hS := hasSum_odd_reciprocal_sq.summable.of_nonneg_of_le hnon hle
  exact ⟨hS, (hS.tsum_le_tsum hle hasSum_odd_reciprocal_sq.summable).trans_eq
    hasSum_odd_reciprocal_sq.tsum_eq⟩


private noncomputable def lambertCoefficient (q : ℝ) (m : ℕ) : ℝ :=
  (1 - q) ^ 2 * (m : ℝ) * q ^ m / (1 - q ^ (2 * m))

private theorem lambert_coefficients_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (lambertCoefficient q) ∧ (∑' m, lambertCoefficient q m) ≤ Real.pi ^ 2 / 8 := by
  let F (k m : ℕ) : ℝ := (1 - q) ^ 2 * (m : ℝ) * (q ^ (2 * k + 1)) ^ m
  have hF : ∀ k m, 0 ≤ F k m := by
    intro k m
    unfold F
    positivity
  have hrow (k : ℕ) : HasSum (F k)
      ((1 - q) ^ 2 * q ^ (2 * k + 1) / (1 - q ^ (2 * k + 1)) ^ 2) := by
    have hr : ‖q ^ (2 * k + 1)‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_lt_one₀ hq0.le hq1 (by omega)
    simpa only [F, ← mul_assoc, ← mul_div_assoc] using
      (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left ((1 - q) ^ 2)
  have hcol (m : ℕ) : HasSum (fun k => F k m) (lambertCoefficient q m) := by
    by_cases hm : m = 0
    · subst m
      simp [F, lambertCoefficient]
    have hr : ‖q ^ (2 * m)‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_lt_one₀ hq0.le hq1 (by omega)
    have h := (hasSum_geometric_of_norm_lt_one hr).mul_left ((1 - q) ^ 2 * (m : ℝ) * q ^ m)
    have he : (fun k => F k m) = fun k => (1 - q) ^ 2 * (m : ℝ) * q ^ m * (q ^ (2 * m)) ^ k := by
      funext k
      unfold F
      rw [← pow_mul, show (2 * k + 1) * m = m + (2 * m) * k by ring, pow_add, pow_mul]
      ring
    rw [he]
    simpa only [lambertCoefficient, div_eq_mul_inv] using h
  have hS : Summable (fun p : ℕ × ℕ => F p.1 p.2) := by
    apply (summable_prod_of_nonneg (fun p => hF p.1 p.2)).mpr
    refine ⟨fun k => (hrow k).summable, ?_⟩
    simpa only [funext fun k => (hrow k).tsum_eq] using (lambert_sum_bound hq0 hq1).1
  have hS' : Summable (fun p : ℕ × ℕ => F p.2 p.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hS
  have hscol := ((summable_prod_of_nonneg (fun p => hF p.2 p.1)).mp hS').2
  refine ⟨by simpa only [funext fun m => (hcol m).tsum_eq] using hscol, ?_⟩
  have hr := hS.tsum_prod' (fun k => (hrow k).summable)
  have hc := hS'.tsum_prod' (fun m => (hcol m).summable)
  simp only [funext fun k => (hrow k).tsum_eq] at hr
  simp only [funext fun m => (hcol m).tsum_eq] at hc
  have he := (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => F p.1 p.2)
  change (∑' p : ℕ × ℕ, F p.2 p.1) = (∑' p : ℕ × ℕ, F p.1 p.2) at he
  rw [← hc, he, hr]
  exact (lambert_sum_bound hq0 hq1).2


open Filter Set
open scoped Topology

private theorem traceDeficit_summable_and_sum_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (traceDeficit q) ∧ (∑' k, traceDeficit q k) ≤
      (2 * ((1 + q ^ 2) / (1 - q ^ 2)) / (1 - q) ^ 2) * (Real.pi ^ 2 / 8) := by
  let c := 2 * ((1 + q ^ 2) / (1 - q ^ 2)) / (1 - q) ^ 2
  have hq : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have hq2 : 0 < 1 - q ^ 2 := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by decide))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  obtain ⟨hS, hsum⟩ := lambert_coefficients_bound hq0 hq1
  have hW : traceDeficit q = fun k => c * lambertCoefficient q (k + 2) := by
    funext k
    simp only [traceDeficit, lambertCoefficient, c, Nat.cast_add, Nat.cast_ofNat]
    field_simp [hq]
  have hf : ∀ k, 0 ≤ lambertCoefficient q k := by
    intro k
    by_cases hk : k = 0
    · simp [hk, lambertCoefficient]
    · have hp : 0 < 1 - q ^ (2 * k) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))
      unfold lambertCoefficient
      positivity
  have htail := (summable_nat_add_iff 2).mpr hS
  have hL : (∑' k, lambertCoefficient q (k + 2)) ≤ ∑' k, lambertCoefficient q k := by
    have h1 := hS.tsum_eq_zero_add
    have h2 := ((summable_nat_add_iff 1).mpr hS).tsum_eq_zero_add
    linarith only [h1, h2, hf 0, hf (0 + 1)]
  rw [hW, tsum_mul_left]
  exact ⟨htail.mul_left c, mul_le_mul_of_nonneg_left (hL.trans hsum) hc⟩

private theorem unadjusted_abel_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (1 - q) * (∑' k, exactTrace q k) ≤
      (1 - q) / (1 + 2 * weight q) +
        (2 * (1 + q ^ 2) / (q * (1 + q))) * (Real.pi ^ 2 / 8) := by
  obtain ⟨hS, hsum⟩ := traceDeficit_summable_and_sum_le hq0 hq1
  have hz := weight_pos hq0
  have hh : 0 ≤ 1 / weight q - 2 := by
    apply sub_nonneg.mpr
    exact (le_div_iff₀ hz).mpr (weight_lt_half (q := q) hq1).le
  rw [exactTrace_sum hq0 hq1 hS]
  have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hh) (sub_nonneg.mpr hq1.le)
  have hq2 : 1 - q ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by decide))).ne'
  have hq' : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have hrewrite : (1 - q) * ((1 / weight q - 2) *
      (2 * ((1 + q ^ 2) / (1 - q ^ 2)) / (1 - q) ^ 2) * (Real.pi ^ 2 / 8)) =
      (2 * (1 + q ^ 2) / (q * (1 + q))) * (Real.pi ^ 2 / 8) := by
    unfold weight
    field_simp [hq0.ne', hq', hq2]
    ring
  have hr : (1 - q) * (1 / (1 + 2 * weight q)) = (1 - q) / (1 + 2 * weight q) := by ring
  rw [mul_add, hr]
  apply add_le_add_right
  calc
    _ ≤ _ := hle
    _ = _ := by
      rw [← hrewrite]
      ring

private theorem unadjusted_eventually_bound :
    ∀ᶠ q in 𝓝[<] (1 : ℝ), (1 - q) * (∑' k, exactTrace q k) < 2469 / 1000 := by
  let g (q : ℝ) := (1 - q) / (1 + 2 * weight q) +
    (2 * (1 + q ^ 2) / (q * (1 + q))) * (Real.pi ^ 2 / 8)
  have hg : ContinuousAt g 1 := by
    unfold g weight
    fun_prop (disch := norm_num)
  have hg1 : g 1 < (2469 / 1000 : ℝ) := by
    dsimp [g]
    norm_num
    nlinarith [Real.pi_lt_d4, Real.pi_pos]
  have hE : ∀ᶠ q in 𝓝[<] (1 : ℝ), g q < (2469 / 1000 : ℝ) :=
    (hg.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hg1)
  have hP : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 < q :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hE, hP, self_mem_nhdsWithin] with q he hp hq
  exact (unadjusted_abel_bound hp hq).trans_lt he
-- Identify the exact-strip series with a walk event defined by its extrema.
private def walkMin {n : ℕ} (w : Fin n → Bool) : ℤ :=
  Finset.univ.inf' ⟨(0 : Fin (n + 1)), Finset.mem_univ _⟩ (fun i => altitude 0 w i.val)

private def walkMax {n : ℕ} (w : Fin n → Bool) : ℤ :=
  Finset.univ.sup' ⟨(0 : Fin (n + 1)), Finset.mem_univ _⟩ (fun i => altitude 0 w i.val)

private theorem walkMin_spec {n : ℕ} (w : Fin n → Bool) :
    IsLeast (Set.range fun i : Fin (n + 1) => altitude 0 w i.val) (walkMin w) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.univ) ⟨(0 : Fin (n + 1)), Finset.mem_univ _⟩ (fun i => altitude 0 w i.val)
  refine ⟨⟨i, hi.symm⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact Finset.inf'_le _ (Finset.mem_univ j)

private theorem walkMax_spec {n : ℕ} (w : Fin n → Bool) :
    IsGreatest (Set.range fun i : Fin (n + 1) => altitude 0 w i.val) (walkMax w) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.univ) ⟨(0 : Fin (n + 1)), Finset.mem_univ _⟩ (fun i => altitude 0 w i.val)
  refine ⟨⟨i, hi.symm⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact Finset.le_sup' (fun i : Fin (n + 1) => altitude 0 w i.val) (Finset.mem_univ j)

private theorem exactStrip_classifies {n : ℕ} (w : Fin n → Bool) (k s : ℤ) :
    exactStrip k (k - s) s w ↔
      s = -walkMin w ∧ k = walkMax w - walkMin w ∧ altitude 0 w n = walkMax w + walkMin w := by
  have hShift (t : ℕ) : altitude s w t = altitude 0 w t + s := by
    simpa using altitude_shift 0 s w t
  have hmin := walkMin_spec w
  have hmax := walkMax_spec w
  obtain ⟨ilo, hlo⟩ := hmin.1
  obtain ⟨ihi, hhi⟩ := hmax.1
  dsimp only at hlo hhi
  constructor
  · rintro ⟨⟨hend, hband⟩, ⟨i0, h0⟩, ⟨ik, hk⟩⟩
    have h1 := (hband ilo).1
    have h2 := (hband ihi).2
    have h3 : walkMin w ≤ altitude 0 w i0 := hmin.2 ⟨i0, rfl⟩
    have h4 : altitude 0 w ik ≤ walkMax w := hmax.2 ⟨ik, rfl⟩
    rw [hShift, hlo] at h1
    rw [hShift, hhi] at h2
    rw [hShift] at h0 hk hend
    omega
  · rintro ⟨rfl, rfl, h⟩
    refine ⟨⟨?_, ?_⟩, ⟨ilo, ?_⟩, ⟨ihi, ?_⟩⟩
    · rw [hShift, h]
      ring
    · intro i
      have hb1 : walkMin w ≤ altitude 0 w i := hmin.2 ⟨i, rfl⟩
      have hb2 : altitude 0 w i ≤ walkMax w := hmax.2 ⟨i, rfl⟩
      rw [hShift]
      omega
    · rw [hShift, hlo]
      ring
    · rw [hShift, hhi]
      ring

private theorem exactStrip_unique {n : ℕ} (w : Fin n → Bool) (k₁ s₁ k₂ s₂ : ℤ)
    (h₁ : exactStrip k₁ (k₁ - s₁) s₁ w) (h₂ : exactStrip k₂ (k₂ - s₂) s₂ w) :
    k₁ = k₂ ∧ s₁ = s₂ := by
  exact ⟨((exactStrip_classifies w k₁ s₁).mp h₁).2.1.trans
      ((exactStrip_classifies w k₂ s₂).mp h₂).2.1.symm,
    ((exactStrip_classifies w k₁ s₁).mp h₁).1.trans
      ((exactStrip_classifies w k₂ s₂).mp h₂).1.symm⟩

private theorem altitude_abs_le {n : ℕ} (w : Fin n → Bool) (i : ℕ) :
    |altitude 0 w i| ≤ (n : ℤ) := by
  unfold altitude
  rw [zero_add]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases h : j.val < i <;> cases e : w j <;> simp [h, signStep, e]
    _ = _ := by simp

private theorem exactStrip_width_le {n : ℕ} {w : Fin n → Bool} {k s : ℤ}
    (h : exactStrip k (k - s) s w) : k ≤ 2 * (n : ℤ) := by
  obtain ⟨_, hwidth, _⟩ := (exactStrip_classifies w k s).mp h
  obtain ⟨i, hi⟩ := (walkMin_spec w).1
  obtain ⟨j, hj⟩ := (walkMax_spec w).1
  dsimp only at hi hj
  have hl := (abs_le.mp (altitude_abs_le w (i : ℕ))).1
  have hu := (abs_le.mp (altitude_abs_le w (j : ℕ))).2
  omega

private def balancedWord {n : ℕ} (w : Fin n → Bool) : Prop :=
  altitude 0 w n = walkMax w + walkMin w

private instance balancedWordDecidable {n : ℕ} (w : Fin n → Bool) :
    Decidable (balancedWord w) := by unfold balancedWord; infer_instance

private def bareCount (n : ℕ) : ℕ :=
  (Finset.univ.filter (balancedWord (n := n))).card

private theorem bareCount_eq (n : ℕ) :
    bareCount n = ∑ k ∈ Finset.range (2 * n + 1), ∑ i ∈ Finset.range (k + 1),
      exactStripCount k ((k : ℤ) - i) i n := by
  let choices (k : ℕ) := (Finset.range (k + 1)).sigma
    (fun i => Finset.univ.filter (exactStrip (n := n) k ((k : ℤ) - i) i))
  let all := (Finset.range (2 * n + 1)).sigma choices
  have hc : all.card = bareCount n := by
    refine Finset.card_bij (fun p _ => p.2.2) ?_ ?_ ?_
    · intro p hp
      have H := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hp).2).2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (exactStrip_classifies _ _ _ |>.mp H).2.2⟩
    · rintro ⟨k, i, w⟩ hp ⟨l, j, u⟩ hq e
      change w = u at e
      subst u
      have H := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hp).2).2).2
      have H' := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hq).2).2).2
      obtain ⟨hk, hi⟩ := exactStrip_unique _ _ _ _ _ H H'
      norm_cast at hk hi
      change k = l at hk
      change i = j at hi
      subst l
      subst j
      rfl
    · intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      have hlo : walkMin w ≤ 0 :=
        (walkMin_spec w).2 ⟨0, by simp [altitude_zero]⟩
      have hhi : 0 ≤ walkMax w :=
        (walkMax_spec w).2 ⟨0, by simp [altitude_zero]⟩
      let k := (walkMax w - walkMin w).toNat
      let i := (-walkMin w).toNat
      have hk : (k : ℤ) = walkMax w - walkMin w := Int.toNat_of_nonneg (by omega)
      have hi : (i : ℤ) = -walkMin w := Int.toNat_of_nonneg (by omega)
      have H := (exactStrip_classifies w (k : ℤ) (i : ℤ)).mpr ⟨hi, hk, hw'⟩
      have hkb := exactStrip_width_le H
      refine ⟨⟨k, i, w⟩, ?_, rfl⟩
      have hkm : k ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
      have him : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      exact Finset.mem_sigma.mpr ⟨hkm,
        Finset.mem_sigma.mpr ⟨him,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, H⟩⟩⟩
  rw [← hc]
  simp [all, choices, exactStripCount, Finset.card_sigma]

private theorem bareCount_le (n : ℕ) : bareCount n ≤ 2 ^ n := by
  unfold bareCount
  simpa using Finset.card_le_card (Finset.filter_subset (balancedWord (n := n)) Finset.univ)

private theorem exactStripCount_eq_zero_of_width {k : ℕ} {s : ℤ} {n : ℕ} (h : 2 * n < k) :
    exactStripCount k ((k : ℤ) - s) s n = 0 := by
  unfold exactStripCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have hh := exactStrip_width_le (Finset.mem_filter.mp hw).2
  omega

set_option maxHeartbeats 1500000 in
private theorem exactTrace_counting {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∑' k, exactTrace q k) = ∑' n, (bareCount n : ℝ) * weight q ^ n := by
  let f (n k : ℕ) := ∑ i ∈ Finset.range (k + 1),
    (exactStripCount k ((k : ℤ) - i) i n : ℝ) * weight q ^ n
  have h0 (n k : ℕ) : 0 ≤ f n k := by
    unfold f
    have hq := (weight_pos hq0).le
    positivity
  have hz (n k : ℕ) (hk : k ∉ Finset.range (2 * n + 1)) : f n k = 0 := by
    unfold f
    apply Finset.sum_eq_zero
    intro i hi
    rw [exactStripCount_eq_zero_of_width (by simpa using hk), Nat.cast_zero, zero_mul]
  have hN (n : ℕ) : (∑' k, f n k) = (bareCount n : ℝ) * weight q ^ n := by
    rw [tsum_eq_sum (hz n), bareCount_eq]
    simp only [f, Nat.cast_sum, Finset.sum_mul]
  have hB : Summable (fun n => (bareCount n : ℝ) * weight q ^ n) := by
    have hq := (weight_pos hq0).le
    have hs := summable_geometric_of_lt_one (show 0 ≤ 2 * weight q by positivity) (weight_lt_half (q := q) hq1)
    apply hs.of_nonneg_of_le
    · intro n
      positivity
    · intro n
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast bareCount_le n) (by positivity)
  have hF : Summable (fun p : ℕ × ℕ => f p.1 p.2) := by
    apply (summable_prod_of_nonneg (fun p => h0 p.1 p.2)).mpr
    refine ⟨fun n => summable_of_ne_finset_zero (s := Finset.range (2 * n + 1)) (hz n), ?_⟩
    simpa only [funext hN] using hB
  have hF' : Summable (fun p : ℕ × ℕ => f p.2 p.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hF
  have hCol (k : ℕ) : HasSum (fun n => f n k) (exactTrace q k) := by
    unfold exactTrace
    apply hasSum_sum
    intro i hi
    have hn (n : ℕ) : 0 ≤ (exactStripCount k ((k : ℤ) - i) i n : ℝ) * weight q ^ n :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (weight_pos hq0).le _)
    have hl (n : ℕ) : (exactStripCount k ((k : ℤ) - i) i n : ℝ) * weight q ^ n ≤
        (stripCount k ((k : ℤ) - i) n i : ℝ) * weight q ^ n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast exactStripCount_le k ((k : ℤ) - i) i n)
        (pow_nonneg (weight_pos hq0).le _)
    exact ((stripCount_summable hq0 hq1 k ((k : ℤ) - i) i).of_nonneg_of_le hn hl).hasSum
  have hrow (n : ℕ) : Summable (f n) :=
    summable_of_ne_finset_zero (s := Finset.range (2 * n + 1)) (hz n)
  have hs := hF.tsum_prod' hrow
  have hs' := hF'.tsum_prod' (fun k => (hCol k).summable)
  simp only [funext hN] at hs
  simp only [funext fun k => (hCol k).tsum_eq] at hs'
  have he := (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => f p.1 p.2)
  change (∑' p : ℕ × ℕ, f p.2 p.1) = (∑' p : ℕ × ℕ, f p.1 p.2) at he
  rw [← hs', he, hs]

-- Use threshold cuts to express the size of a matching between the hands.
private def above (a : Finset ℕ) (t : ℕ) : ℕ := (a.filter (t < ·)).card
private def below (a : Finset ℕ) (t : ℕ) : ℕ := (a.filter (· < t)).card
private def capacity (a b : Finset ℕ) (t : ℕ) : ℕ := above a t + below b t
private noncomputable def score (a b : Finset ℕ) : ℕ := sInf (Set.range (capacity a b))

private theorem score_le_capacity (a b : Finset ℕ) (t : ℕ) :
    score a b ≤ capacity a b t :=
  Nat.sInf_le ⟨t, rfl⟩

private theorem le_score {a b : Finset ℕ} {k : ℕ} (h : ∀ t, k ≤ capacity a b t) :
    k ≤ score a b :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact h t)

private theorem score_mono_left {a a' b : Finset ℕ} (h : a ⊆ a') :
    score a b ≤ score a' b := by
  refine le_score fun t => (score_le_capacity a b t).trans ?_
  exact Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset_filter _ h)) _

private theorem above_le (a : Finset ℕ) (t : ℕ) : above a t ≤ a.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

private theorem below_le (a : Finset ℕ) (t : ℕ) : below a t ≤ a.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

private theorem score_le_left (a b : Finset ℕ) : score a b ≤ a.card := by
  simpa [capacity, below] using (score_le_capacity a b 0).trans
    (show above a 0 + below b 0 ≤ a.card from by
      simpa [below] using above_le a 0)

private theorem score_le_right (a b : Finset ℕ) : score a b ≤ b.card := by
  let t := a.sup id
  have habove : above a t = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hz, htz⟩ := Finset.mem_filter.mp hz
    exact (not_lt_of_ge (Finset.le_sup (f := id) hz)) htz
  exact (score_le_capacity a b t).trans (by simpa [capacity, habove] using below_le b t)

private theorem above_erase {a : Finset ℕ} {y : ℕ} (hy : y ∈ a) (t : ℕ) :
    above (a.erase y) t + (if t < y then 1 else 0) = above a t := by
  have h := congrArg (fun a => above a t) (Finset.insert_erase hy)
  by_cases hty : t < y <;> simpa [above, Finset.filter_insert, hty] using h

private theorem below_insert {b : Finset ℕ} {x : ℕ} (hx : x ∉ b) (t : ℕ) :
    below (insert x b) t = below b t + (if x < t then 1 else 0) := by
  by_cases h : x < t <;> simp [below, Finset.filter_insert, h, hx]

private theorem score_le_insert (a b : Finset ℕ) {x : ℕ} (hx : x ∉ b) :
    score a (insert x b) ≤ score a b + 1 := by
  have h : score a (insert x b) - 1 ≤ score a b := by
    apply le_score
    intro t
    have hh := score_le_capacity a (insert x b) t
    grind [capacity, below_insert]
  omega

private theorem score_succ_le_insert_zero {a b : Finset ℕ} (ha : 0 ∉ a) (hb : 0 ∉ b)
    (hk : score a b < a.card) : score a b + 1 ≤ score a (insert 0 b) := by
  apply le_score
  intro t
  by_cases ht : t = 0
  · subst t
    have : above a 0 = a.card := by
      unfold above
      rw [Finset.filter_true_of_mem]
      exact fun z hz => Nat.pos_of_ne_zero (fun h => ha (h ▸ hz))
    simpa [capacity, this, below] using Nat.succ_le_of_lt hk
  · have := score_le_capacity a b t
    grind [capacity, below_insert]

private theorem score_play_le {a b : Finset ℕ} {x y : ℕ} (hx : x ∉ b)
    (hy : y ∈ a) (hxy : x < y) : score (a.erase y) b + 1 ≤ score a (insert x b) := by
  apply le_score
  intro t
  have hh := score_le_capacity (a.erase y) b t
  have hd := above_erase hy t
  have hi := below_insert hx t
  by_cases hty : t < y <;> by_cases hxt : x < t <;>
    simp [capacity, hty, hxt] at hh hd hi ⊢ <;> omega

private theorem score_insert_inert {a b : Finset ℕ} {x : ℕ} (hx : x ∉ b)
    (h : ∀ y ∈ a, y ≤ x) : score a (insert x b) = score a b := by
  apply le_antisymm
  · apply le_score
    intro t
    by_cases ht : x < t
    · have habove (u) (hu : x ≤ u) : above a u = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨hy, huy⟩ := Finset.mem_filter.mp hy
        exact (not_lt_of_ge ((h y hy).trans hu)) huy
      have h1 := habove x le_rfl
      have h2 := habove t ht.le
      have hb : below b x ≤ below b t := Finset.card_le_card <|
        by
          intro i hi
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.trans ht⟩
      have hs := score_le_capacity a (insert x b) x
      rw [capacity, h1, below_insert hx] at hs
      simp only [lt_self_iff_false, if_false, Nat.add_zero, Nat.zero_add] at hs
      simpa [capacity, h2] using hs.trans hb
    · have hs := score_le_capacity a (insert x b) t
      simpa [capacity, below_insert hx, ht] using hs
  · apply le_score
    intro t
    have hs := score_le_capacity a b t
    grind [capacity, below_insert]

private theorem score_choose_min_legal {a b : Finset ℕ} {x y : ℕ} (hx : x ∉ b)
    (hy : y ∈ a) (hxy : x < y) (hmin : ∀ z ∈ a, x < z → y ≤ z) :
    score a (insert x b) ≤ score (a.erase y) b + 1 := by
  have h : score a (insert x b) - 1 ≤ score (a.erase y) b := by
    apply le_score
    intro t
    by_cases ht : x < t ∧ t < y
    · have hsame : above a x = above a t := by
        unfold above
        congr 1
        ext z
        simp only [Finset.mem_filter]
        exact and_congr_right fun hz => ⟨fun hxz => ht.2.trans_le (hmin z hz hxz),
          fun htz => ht.1.trans htz⟩
      have hb : below b x ≤ below b t := Finset.card_le_card <|
        by
          intro z hz
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans ht.1⟩
      have hs := score_le_capacity a (insert x b) x
      rw [capacity, hsame, below_insert hx] at hs
      simp only [lt_self_iff_false, if_false, Nat.add_zero] at hs
      have hh := above_erase hy t
      simp [ht.2] at hh
      unfold capacity
      omega
    · have hs := score_le_capacity a (insert x b) t
      have hh := above_erase hy t
      have hi := below_insert hx t
      unfold capacity at hs ⊢
      by_cases hty : t < y <;> by_cases hxt : x < t <;>
        simp [hty, hxt] at hh hi <;> omega
  omega

private theorem score_choose_second {a b : Finset ℕ} {x y z : ℕ} (hx : x ∉ b)
    (hy : y ∈ a)
    (hz : z ∈ a.erase y) (hsecond : ∀ i ∈ a.erase y, z ≤ i)
    (hcard : score a (insert x b) < a.card) :
    score a (insert x b) ≤ score (a.erase z) b + 1 := by
  have hza := Finset.mem_of_mem_erase hz
  have h : score a (insert x b) - 1 ≤ score (a.erase z) b := by
    apply le_score
    intro t
    by_cases ht : x < t ∧ t < z
    · have hf : a.erase y ⊆ a.filter (t < ·) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hi, ht.2.trans_le (hsecond i hi)⟩
      have hb : (a.erase y).card ≤ above a t := Finset.card_le_card hf
      have hcc := Finset.card_erase_add_one hy
      have hh := above_erase hza t
      simp [ht.2] at hh
      unfold capacity
      omega
    · have hs := score_le_capacity a (insert x b) t
      have hh := above_erase hza t
      have hi := below_insert hx t
      unfold capacity at hs ⊢
      by_cases htz : t < z <;> by_cases hxt : x < t <;>
        simp [htz, hxt] at hh hi <;> omega
  omega


private def trim (a : Finset ℕ) : Finset ℕ :=
  if h : a.Nonempty then a.erase (a.min' h) else ∅

private theorem trim_eq {a : Finset ℕ} (ha : a.Nonempty) :
    trim a = a.erase (a.min' ha) := dif_pos ha

private theorem trim_subset (a : Finset ℕ) : trim a ⊆ a := by
  unfold trim
  split
  · exact Finset.erase_subset _ _
  · simp

private theorem card_trim (a : Finset ℕ) : (trim a).card = a.card - 1 := by
  by_cases ha : a.Nonempty
  · rw [trim_eq ha, Finset.card_erase_of_mem (Finset.min'_mem _ _)]
  · simp [trim, Finset.not_nonempty_iff_eq_empty.mp ha]

private theorem below_erase {a : Finset ℕ} {y : ℕ} (hy : y ∈ a) (t : ℕ) :
    below (a.erase y) t + (if y < t then 1 else 0) = below a t := by
  have h := congrArg (fun a => below a t) (Finset.insert_erase hy)
  by_cases hty : y < t <;> simpa [below, Finset.filter_insert, hty] using h

private theorem insert_trim_erase {a : Finset ℕ} {y : ℕ} (hy : y ∈ a)
    (ha : (a.erase y).Nonempty) :
    insert y (trim (a.erase y)) = a.erase ((a.erase y).min' ha) := by
  have hm := Finset.min'_mem _ ha
  have hne := Finset.ne_of_mem_erase hm
  rw [trim_eq ha]
  ext z
  simp only [Finset.mem_insert, Finset.mem_erase]
  grind

private theorem insert_trim_erase_eq {a : Finset ℕ} {y : ℕ} (ha : a.Nonempty)
    (hy : y ∈ a) (hym : y ≠ a.min' ha) (he : (a.erase y).Nonempty) :
    insert y (trim (a.erase y)) = trim a := by
  rw [insert_trim_erase hy he, trim_eq ha]
  congr 1
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨Ne.symm hym, Finset.min'_mem _ _⟩)
  · exact Finset.min'_le _ _ (Finset.mem_of_mem_erase (Finset.min'_mem _ _))

private noncomputable def inactive (a b : Finset ℕ) : ℕ := score a (trim b)
private noncomputable def active (a b : Finset ℕ) (x : ℕ) : ℕ := score a (insert x (trim b))

private theorem inactive_le_active (a b : Finset ℕ) (x : ℕ) :
    inactive a b ≤ active a b x := by
  apply le_score
  intro t
  have hs := score_le_capacity a (trim b) t
  exact hs.trans (Nat.add_le_add_left (Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.subset_insert _ _))) _)

private theorem reply_score_ge {a b : Finset ℕ} {y : ℕ} (hy : y ∈ a)
    (he : (a.erase y).Nonempty) : inactive b a ≤ active b (a.erase y) y := by
  rw [active, inactive, insert_trim_erase hy he, trim_eq ⟨y, hy⟩]
  apply le_score
  intro t
  have h1 := below_erase (Finset.min'_mem a ⟨y, hy⟩) t
  have h2 := below_erase (Finset.mem_of_mem_erase (Finset.min'_mem _ he)) t
  have h3 : a.min' ⟨y, hy⟩ ≤ (a.erase y).min' he :=
    Finset.min'_le a _ (Finset.mem_of_mem_erase (Finset.min'_mem _ he))
  have hs := score_le_capacity b (a.erase (a.min' ⟨y, hy⟩)) t
  unfold capacity at hs ⊢
  split at h2 <;> split at h1 <;> omega

private theorem reply_score_le_card {a b : Finset ℕ} {y : ℕ} (hy : y ∈ a)
    (he : (a.erase y).Nonempty) : active b (a.erase y) y ≤ a.card - 1 := by
  rw [active, insert_trim_erase hy he]
  refine (score_le_right ..).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_of_mem_erase (Finset.min'_mem _ he))]

private theorem winning_play {a b : Finset ℕ} {x : ℕ} (hx : x ∉ b)
    (h : inactive b a < active a b x) (hl : (a.filter (x < ·)).Nonempty) :
    ∃ y ∈ a, x < y ∧ ∀ _ : (a.erase y).Nonempty,
      active b (a.erase y) y ≤ inactive (a.erase y) b := by
  let y := (a.filter (x < ·)).min' hl
  have hy := Finset.min'_mem _ hl
  have hya : y ∈ a := (Finset.mem_filter.mp hy).1
  have hxy : x < y := (Finset.mem_filter.mp hy).2
  have hmin : ∀ z ∈ a, x < z → y ≤ z :=
    fun z hz hxz => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hz, hxz⟩)
  have hx' := fun hh => hx (trim_subset b hh)
  have ha : a.Nonempty := ⟨y, hya⟩
  have hy_score : active a b x ≤ inactive (a.erase y) b + 1 :=
    score_choose_min_legal hx' hya hxy hmin
  by_cases hym : y ≠ a.min' ha
  · refine ⟨y, hya, hxy, fun he => ?_⟩
    have hre : active b (a.erase y) y = inactive b a := by
      rw [active, inactive, insert_trim_erase_eq ha (y := y) hya hym he]
    omega
  by_cases hsize : a.card ≤ active a b x
  · refine ⟨y, hya, hxy, fun he => ?_⟩
    have hre : active b (a.erase y) y ≤ a.card - 1 := reply_score_le_card hya he
    omega
  by_cases he : (a.erase y).Nonempty
  · let z := (a.erase y).min' he
    have hz := Finset.min'_mem _ he
    have hza := Finset.mem_of_mem_erase hz
    have hne := Finset.ne_of_mem_erase hz
    have hzmin : a.min' ha ≤ z := Finset.min'_le a z hza
    have hxz : x < z := hxy.trans_le (by rw [not_not.mp hym]; exact hzmin)
    refine ⟨z, hza, hxz, fun he' => ?_⟩
    have hs : active a b x ≤ inactive (a.erase z) b + 1 :=
      score_choose_second hx' hya hz (fun u hu => Finset.min'_le _ _ hu)
        (Nat.lt_of_not_ge hsize)
    have hre : active b (a.erase z) z = inactive b a := by
      rw [active, inactive, insert_trim_erase_eq ha (y := z) hza (by rwa [← not_not.mp hym]) he']
    omega
  · exact ⟨y, hya, hxy, fun hey => (he hey).elim⟩

private theorem winning_opening {a b : Finset ℕ} (ha : a.Nonempty) (h0a : 0 ∉ a)
    (h0b : 0 ∉ b) (h : inactive b a ≤ inactive a b) :
    ∃ y ∈ a, 0 < y ∧ ∀ _ : (a.erase y).Nonempty,
      active b (a.erase y) y ≤ inactive (a.erase y) b := by
  by_cases hsize : inactive a b < a.card
  · have hs : inactive a b + 1 ≤ active a b 0 :=
      score_succ_le_insert_zero h0a (fun hh => h0b (trim_subset b hh)) hsize
    have hl : (a.filter (0 < ·)).Nonempty := by
      obtain ⟨y, hy⟩ := ha
      exact ⟨y, Finset.mem_filter.mpr ⟨hy, Nat.pos_of_ne_zero (by rintro rfl; exact h0a hy)⟩⟩
    exact winning_play h0b (by omega) hl
  · let y := a.min' ha
    have hy : y ∈ a := Finset.min'_mem a ha
    have hx : 0 < y := Nat.pos_of_ne_zero (fun he => h0a (he ▸ hy))
    refine ⟨y, hy, hx, fun he => ?_⟩
    have hleft : inactive a b ≤ inactive (a.erase y) b + 1 := by
      have hh : inactive a b - 1 ≤ inactive (a.erase y) b := by
        apply le_score
        intro t
        have h1 : inactive a b ≤ capacity a (trim b) t := score_le_capacity a (trim b) t
        have h2 := above_erase hy t
        unfold capacity at h1 ⊢
        split at h2 <;> omega
      omega
    have hright : active b (a.erase y) y ≤ a.card - 1 := reply_score_le_card hy he
    omega

open OMA.S_mo_456035

private theorem wins_exclusive {a b : Finset ℕ} {x : ℕ} {turn : Bool}
    (h : AliceWins a b x turn) : ¬ AliceWins b a x (!turn) := by
  induction h with
  | finish hy hxy hempty =>
      intro hb
      cases hb with
      | bob hsafe _ _ => exact hsafe _ hy hxy hempty
  | play hy hxy _ ih =>
      intro hb
      cases hb with
      | bob _ hnext _ => exact ih (hnext _ hy hxy)
  | reset _ ih =>
      intro hb
      cases hb with
      | bob _ _ hnext => exact ih hnext
  | bob hsafe _ _ ihplay ihreset =>
      intro hb
      cases hb with
      | finish hy hxy hempty => exact hsafe _ hy hxy hempty
      | play hy hxy hnext => exact ihplay _ hy hxy hnext
      | reset hnext => exact ihreset hnext

-- Relate the scores to the inductively defined winning region.
private theorem wins_criterion_forward (n : ℕ) :
    ∀ (a b : Finset ℕ), a.card + b.card = n → a.Nonempty → b.Nonempty →
      Disjoint a b → 0 ∉ a → 0 ∉ b →
      (∀ x ∉ b, inactive b a < active a b x → AliceWins a b x true) ∧
      (∀ x ∉ a, active b a x ≤ inactive a b → AliceWins a b x false) ∧
      (inactive b a ≤ inactive a b → AliceWins a b 0 true) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hsize ha hb hab h0a h0b
    have hplay (x y : ℕ) (hy : y ∈ a) (hxy : x < y)
        (h : ∀ he : (a.erase y).Nonempty, active b (a.erase y) y ≤ inactive (a.erase y) b) :
        AliceWins a b x true := by
      by_cases he : (a.erase y).Nonempty
      · have hcard := Finset.card_erase_add_one hy
        have step := ih _ (by omega) (a.erase y) b rfl he hb
          (hab.mono_left (Finset.erase_subset _ _))
          (fun hh => h0a (Finset.mem_of_mem_erase hh)) h0b
        exact .play hy hxy (step.2.1 y (Finset.notMem_erase y a) (h he))
      · exact .finish hy hxy (Finset.not_nonempty_iff_eq_empty.mp he)
    have hopen (h : inactive b a ≤ inactive a b) : AliceWins a b 0 true := by
      obtain ⟨y, hy, hxy, hnext⟩ := winning_opening ha h0a h0b h
      exact hplay _ _ hy hxy hnext
    have hoff (x : ℕ) (hx : x ∉ a) (h : active b a x ≤ inactive a b) :
        AliceWins a b x false := by
      have hsafe (y : ℕ) (hy : y ∈ b) (hxy : x < y) : (b.erase y).Nonempty := by
        by_contra he
        have hcard := Finset.card_erase_add_one hy
        rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty] at hcard
        have h1 : inactive a b ≤ (trim b).card := score_le_right .. 
        rw [card_trim] at h1
        have h2 : score (b.erase y) (trim a) + 1 ≤ active b a x :=
          score_play_le (fun hh => hx (trim_subset a hh)) hy hxy
        omega
      refine .bob (fun y hy hxy => (hsafe y hy hxy).ne_empty) ?_
        (hopen ((inactive_le_active b a x).trans h))
      intro y hy hxy
      have he := hsafe y hy hxy
      have h1 := reply_score_ge (b := a) hy he
      have h2 : inactive (b.erase y) a + 1 ≤ active b a x :=
        score_play_le (fun hh => hx (trim_subset a hh)) hy hxy
      have hcard := Finset.card_erase_add_one hy
      have step := ih _ (by omega) a (b.erase y) rfl ha he
        (hab.mono_right (Finset.erase_subset _ _)) h0a
        (fun hh => h0b (Finset.mem_of_mem_erase hh))
      exact step.1 y (Finset.notMem_erase y b) (by omega)
    refine ⟨?_, hoff, hopen⟩
    intro x hx h
    by_cases hl : (a.filter (x < ·)).Nonempty
    · obtain ⟨y, hy, hxy, hnext⟩ := winning_play hx h hl
      exact hplay _ _ hy hxy hnext
    · have h1 : active a b x = inactive a b :=
        score_insert_inert (fun hh => hx (trim_subset b hh))
          (fun y hy => le_of_not_gt (fun hxy => hl ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩⟩))
      have h2 : active b a 0 ≤ inactive b a + 1 :=
        score_le_insert _ _ (fun hh => h0a (trim_subset a hh))
      exact .reset (hoff 0 h0a (by omega))

private theorem wins_at_zero_iff {a b : Finset ℕ} (ha : a.Nonempty) (hb : b.Nonempty)
    (hab : Disjoint a b) (h0a : 0 ∉ a) (h0b : 0 ∉ b) :
    AliceWins a b 0 true ↔ inactive b a ≤ inactive a b := by
  refine ⟨?_, (wins_criterion_forward _ a b rfl ha hb hab h0a h0b).2.2⟩
  intro h
  by_contra hn
  have h2 : active a b 0 ≤ inactive a b + 1 :=
    score_le_insert _ _ (fun hh => h0b (trim_subset b hh))
  exact wins_exclusive h ((wins_criterion_forward _ b a rfl hb ha hab.symm h0b h0a).2.1
    0 h0b (by omega))

private def deck (n : ℕ) := Finset.Icc 1 n

private def deals (n : ℕ) : Finset (Finset ℕ) :=
  ((deck n).powerset.erase ∅).erase (deck n)

private theorem mem_deals {n : ℕ} {a : Finset ℕ} :
    a ∈ deals n ↔ a ⊆ deck n ∧ a.Nonempty ∧ ((deck n) \ a).Nonempty := by
  simp only [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
  simp only [deals, Finset.mem_erase, Finset.mem_powerset]
  constructor
  · rintro ⟨hne, hne', hsub⟩
    exact ⟨hsub, hne', fun h => hne (Finset.Subset.antisymm hsub h)⟩
  · rintro ⟨sub, ne, h⟩
    exact ⟨fun e => h (e ▸ Finset.Subset.rfl), ne, sub⟩

private theorem card_deals {n : ℕ} (hn : 1 ≤ n) : (deals n).card = 2 ^ n - 2 := by
  have hcard : (deck n).card = n := by simp [deck]
  have hne : deck n ≠ ∅ := by
    intro h
    rw [h, Finset.card_empty] at hcard
    omega
  unfold deals
  rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem,
    Finset.card_powerset, hcard]
  · omega
  · exact Finset.mem_powerset.mpr (Finset.empty_subset _)
  · exact Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩

private theorem complement_complement {n : ℕ} {a : Finset ℕ} (ha : a ⊆ deck n) :
    deck n \ (deck n \ a) = a := by
  ext x
  simp only [Finset.mem_sdiff]
  grind

private theorem complement_mem_deals {n : ℕ} {a : Finset ℕ} (ha : a ∈ deals n) :
    deck n \ a ∈ deals n := by
  obtain ⟨hsub, hne, hne'⟩ := mem_deals.mp ha
  exact mem_deals.mpr ⟨Finset.sdiff_subset, hne', (complement_complement hsub).symm ▸ hne⟩

private noncomputable def forwardWins (n : ℕ) : Finset (Finset ℕ) :=
  (deals n).filter fun a => inactive (deck n \ a) a ≤ inactive a (deck n \ a)

private noncomputable def backwardWins (n : ℕ) : Finset (Finset ℕ) :=
  (deals n).filter fun a => inactive a (deck n \ a) ≤ inactive (deck n \ a) a

-- Counting each deal together with its color swap reduces the excess to ties.
private noncomputable def ties (n : ℕ) : Finset (Finset ℕ) :=
  (deals n).filter fun a => inactive a (deck n \ a) = inactive (deck n \ a) a

private theorem W_eq_card (n : ℕ) : W n = (forwardWins n).card := by
  unfold W
  rw [← Set.ncard_coe_finset (forwardWins n)]
  congr 1
  ext a
  change (a ⊆ deck n ∧ a.Nonempty ∧ (deck n \ a).Nonempty ∧ AliceWins a (deck n \ a) 0 true)
    ↔ a ∈ forwardWins n
  simp only [forwardWins, Finset.mem_filter, mem_deals]
  have h0 : 0 ∉ deck n := by simp [deck]
  have hw (hsub : a ⊆ deck n) (ha : a.Nonempty) (hb : (deck n \ a).Nonempty) :=
    wins_at_zero_iff ha hb (Finset.disjoint_left.mpr (fun _ hx hx' => (Finset.mem_sdiff.mp hx').2 hx))
      (fun hz => h0 (hsub hz))
      (fun hz => h0 (Finset.sdiff_subset hz))
  exact ⟨fun ⟨hs, ha, hb, h⟩ => ⟨⟨hs, ha, hb⟩, (hw hs ha hb).mp h⟩,
    fun ⟨⟨hs, ha, hb⟩, h⟩ => ⟨hs, ha, hb, (hw hs ha hb).mpr h⟩⟩

private theorem card_backwardWins (n : ℕ) : (backwardWins n).card = (forwardWins n).card := by
  refine Finset.card_bij (fun a _ => deck n \ a) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hm, h⟩ := Finset.mem_filter.mp ha
    rw [forwardWins, Finset.mem_filter, complement_complement (mem_deals.mp hm).1]
    exact ⟨complement_mem_deals hm, h⟩
  · intro a ha b hb heq
    obtain ⟨hma, _⟩ := Finset.mem_filter.mp ha
    obtain ⟨hmb, _⟩ := Finset.mem_filter.mp hb
    rw [← complement_complement (mem_deals.mp hma).1, heq,
      complement_complement (mem_deals.mp hmb).1]
  · intro a ha
    obtain ⟨hm, h⟩ := Finset.mem_filter.mp ha
    refine ⟨deck n \ a, ?_, complement_complement (mem_deals.mp hm).1⟩
    rw [backwardWins, Finset.mem_filter, complement_complement (mem_deals.mp hm).1]
    exact ⟨complement_mem_deals hm, h⟩

private theorem count_from_ties {n : ℕ} (hn : 1 ≤ n) :
    2 * W n = (2 ^ n - 2) + (ties n).card := by
  have hu : forwardWins n ∪ backwardWins n = deals n := by
    ext a
    simp only [forwardWins, backwardWins, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_total (inactive (deck n \ a) a) (inactive a (deck n \ a)) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  have hi : forwardWins n ∩ backwardWins n = ties n := by
    ext a
    simp only [forwardWins, backwardWins, ties, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨⟨h, hf⟩, _, hb⟩ => ⟨h, hb.antisymm hf⟩,
      fun ⟨h, he⟩ => ⟨⟨h, he.ge⟩, h, he.le⟩⟩
  have h := Finset.card_union_add_card_inter (forwardWins n) (backwardWins n)
  rw [hu, hi, card_backwardWins, ← W_eq_card, card_deals hn] at h
  omega

private def prefixBalance (a b : Finset ℕ) (t : ℕ) : ℤ :=
  (below a t : ℤ) - below b t

private theorem above_add_below {a : Finset ℕ} {t : ℕ} (ht : t ∉ a) :
    above a t + below a t = a.card := by
  have hcompl : a.filter (fun z => ¬ t < z) = a.filter (· < t) := by
    ext z
    simp only [Finset.mem_filter, not_lt]
    exact and_congr_right fun hz => ⟨fun h => lt_of_le_of_ne h (fun e => ht (e ▸ hz)), le_of_lt⟩
  have hh := a.card_filter_add_card_filter_not (fun z => t < z)
  rw [hcompl] at hh
  exact hh

private theorem above_eq_above_succ (a : Finset ℕ) (t : ℕ) :
    above a t = (a.filter (fun z => t + 1 ≤ z)).card := by
  simp only [above, Nat.succ_le_iff]

private theorem below_succ_eq (a : Finset ℕ) (t : ℕ) (ht : t ∉ a) :
    below a (t + 1) = below a t := by
  unfold below
  congr 1
  ext z
  simp only [Finset.mem_filter, Nat.lt_succ_iff]
  exact and_congr_right fun hz => ⟨fun h => lt_of_le_of_ne h (fun e => ht (e ▸ hz)), le_of_lt⟩

private theorem capacity_prefix_succ {a b : Finset ℕ} {t : ℕ} (ht : t ∉ b) :
    (capacity a b t : ℤ) = a.card - prefixBalance a b (t + 1) := by
  have hpart := a.card_filter_add_card_filter_not (fun z => t < z)
  have : a.filter (fun z => ¬ t < z) = a.filter (· < t + 1) := by
    ext z
    simp
  rw [this] at hpart
  change above a t + below a (t + 1) = a.card at hpart
  unfold capacity prefixBalance
  rw [below_succ_eq b t ht]
  omega

private theorem capacity_prefix {a b : Finset ℕ} {t : ℕ} (ht : t ∉ a) :
    (capacity a b t : ℤ) = a.card - prefixBalance a b t := by
  have := above_add_below ht
  unfold capacity prefixBalance
  omega

private theorem score_le_prefix (a b : Finset ℕ) (t : ℕ) :
    (score a b : ℤ) ≤ a.card - prefixBalance a b t := by
  have hd := score_le_capacity a b t
  have hs : above a t + below a t ≤ a.card := by
    have hpart := a.card_filter_add_card_filter_not (fun z => t < z)
    have hsub : a.filter (· < t) ⊆ a.filter (fun z => ¬ t < z) := by
      intro z hz
      obtain ⟨hz, hzt⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hz, not_lt_of_ge hzt.le⟩
    exact (Nat.add_le_add_left (Finset.card_le_card hsub) _).trans hpart.le
  unfold capacity prefixBalance at *
  omega

private theorem score_prefix_maximum {a b : Finset ℕ} (hab : Disjoint a b) :
    IsGreatest (Set.range (prefixBalance a b)) ((a.card : ℤ) - score a b) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht⟩ := show score a b ∈ Set.range (capacity a b) from
      Nat.sInf_mem (Set.range_nonempty _)
    by_cases h : t ∈ a
    · have htb : t ∉ b := fun hb => (Finset.disjoint_left.mp hab h) hb
      refine ⟨t + 1, ?_⟩
      have h := capacity_prefix_succ htb (a := a)
      rw [ht] at h
      omega
    · refine ⟨t, ?_⟩
      have h := capacity_prefix (b := b) h
      rw [ht] at h
      omega
  · rintro _ ⟨t, rfl⟩
    have := score_le_prefix a b t
    omega

private theorem balance_trim_right {a b : Finset ℕ} (hb : b.Nonempty) (t : ℕ) :
    prefixBalance a (trim b) t =
      prefixBalance a b t + if b.min' hb < t then 1 else 0 := by
  have he := below_erase (Finset.min'_mem b hb) t
  unfold prefixBalance
  rw [trim_eq hb]
  split at he <;> split <;> omega

private theorem balance_swap (a b : Finset ℕ) (t : ℕ) :
    prefixBalance b a t = - prefixBalance a b t := by
  unfold prefixBalance
  ring

private theorem balance_zero (a b : Finset ℕ) : prefixBalance a b 0 = 0 := by
  simp [prefixBalance, below]

open Filter Asymptotics

private noncomputable def tieProbability (n : ℕ) : ℝ := ((ties n).card : ℝ) / 2 ^ n

private theorem tieProbability_nonneg (n : ℕ) : 0 ≤ tieProbability n := by
  unfold tieProbability
  positivity

private theorem tieProbability_le_one (n : ℕ) : tieProbability n ≤ 1 := by
  have hh : ties n ⊆ (deck n).powerset := by
    intro a ha
    have hm := (Finset.mem_filter.mp ha).1
    exact Finset.mem_powerset.mpr (mem_deals.mp hm).1
  have h := Finset.card_le_card hh
  have hcard : (deck n).card = n := by simp [deck]
  rw [Finset.card_powerset, hcard] at h
  unfold tieProbability
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast h)

private theorem main_implies_tie_lower (h : type_of% @OMA.S_mo_456035.main) :
    ∀ᶠ n : ℕ in atTop, (99 / 100 : ℝ) / Real.sqrt (n : ℝ) ≤ tieProbability n := by
  obtain ⟨C, hC, hE⟩ := h.exists_pos
  have hE' := hE.bound
  have hn1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have hlarge : ∀ᶠ n : ℕ in atTop, (100 * C) ^ 2 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hn1, hlarge, hE'] with n hn hlarge herr
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs := Real.sqrt_pos.mpr hnR
  have hs2 := Real.sq_sqrt hnR.le
  have hCs : 100 * C ≤ Real.sqrt (n : ℝ) := by
    simpa [Real.sqrt_sq (by positivity : 0 ≤ 100 * C)] using Real.sqrt_le_sqrt hlarge
  have hcerr : C * (1 / (n : ℝ)) ≤ (1 / 100 : ℝ) / Real.sqrt (n : ℝ) := by
    rw [show C * (1 / (n : ℝ)) = C / n by ring]
    apply (div_le_div_iff₀ hnR hs).mpr
    rw [← hs2] at *
    simp only [Real.sqrt_sq hs.le] at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hCs) hs.le]
  have hpow : 2 ≤ (2 : ℕ) ^ n := by
    simpa using pow_le_pow_right' (by decide : (1 : ℕ) ≤ 2) hn
  have hcount := count_from_ties hn
  have hiden : (2 : ℝ) * W n = (2 : ℝ) ^ n - 2 + (ties n).card := by
    have hcast := congrArg (fun r : ℕ => (r : ℝ)) hcount
    push_cast [Nat.cast_sub hpow] at hcast
    exact hcast
  have hn' : n = n - 1 + 1 := by omega
  have hpow' : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    nth_rw 1 [hn']
    rw [pow_succ, mul_comm]
  have hW : (W n : ℝ) / 2 ^ (n - 1) - 1 ≤ tieProbability n := by
    unfold tieProbability
    rw [hpow']
    have hp : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    field_simp
    rw [hpow'] at hiden
    linarith
  simp only [Real.norm_eq_abs] at herr
  rw [abs_of_nonneg (one_div_nonneg.mpr hnR.le)] at herr
  have h := (abs_le.mp herr).1
  rw [show (99 / 100 : ℝ) / Real.sqrt n = 1 / Real.sqrt n - (1 / 100) / Real.sqrt n by ring]
  linarith only [hW, h, hcerr]


private noncomputable def peak (a b : Finset ℕ) : ℤ := (a.card : ℤ) - score a b

open Classical in
private theorem peak_trim_right_checked {a b : Finset ℕ} (hab : Disjoint a b) (hb : b.Nonempty) :
    peak a (trim b) = peak a b +
      if ∃ t, b.min' hb < t ∧ prefixBalance a b t = peak a b then 1 else 0 := by
  classical
  have horig : IsGreatest (Set.range (prefixBalance a b)) (peak a b) :=
    score_prefix_maximum hab
  have htrim : IsGreatest (Set.range (prefixBalance a (trim b))) (peak a (trim b)) :=
    score_prefix_maximum (hab.mono_right (trim_subset b))
  obtain ⟨u, hu⟩ := htrim.1
  obtain ⟨v, hv⟩ := horig.1
  have h_upper (t : ℕ) : prefixBalance a b t ≤ peak a b := horig.2 ⟨t, rfl⟩
  have h_upper' (t : ℕ) : prefixBalance a (trim b) t ≤ peak a (trim b) := htrim.2 ⟨t, rfl⟩
  have hu' := balance_trim_right (a := a) hb u
  have hv' := balance_trim_right (a := a) hb v
  split
  · rename_i h
    obtain ⟨t, ht, hmax⟩ := h
    have ht' := balance_trim_right (a := a) hb t
    have h2 := h_upper' t
    rw [ht', if_pos ht, hmax] at h2
    have h1 := h_upper u
    split at hu' <;> omega
  · rename_i h
    have h1 := h_upper u
    have h2 := h_upper' v
    have h3 : b.min' hb < u → prefixBalance a b u < peak a b := by
      intro hlt
      exact lt_of_le_of_ne h1 (fun he => h ⟨u, hlt, he⟩)
    split at hu' <;> split at hv' <;> omega

private theorem tie_iff_peak_difference {a b : Finset ℕ} :
    inactive a b = inactive b a ↔
      (a.card : ℤ) - b.card = peak a (trim b) - peak b (trim a) := by
  unfold inactive peak
  omega

private def fromWord {n : ℕ} (w : Fin n → Bool) : Finset ℕ :=
  (Finset.univ.filter fun i => w i).image (fun i => i.val + 1)

private theorem cardIndex_injective (n : ℕ) :
    Function.Injective (fun i : Fin n => i.val + 1) := by
  intro a b hab
  change a.val + 1 = b.val + 1 at hab
  exact Fin.ext (by omega)

private theorem fromWord_mem {n : ℕ} (w : Fin n → Bool) (i : Fin n) :
    i.val + 1 ∈ fromWord w ↔ w i = true := by
  unfold fromWord
  constructor
  · intro h
    obtain ⟨j, h, e⟩ := Finset.mem_image.mp h
    have he := cardIndex_injective n e
    subst j
    simpa using (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

private theorem fromWord_subset {n : ℕ} (w : Fin n → Bool) : fromWord w ⊆ deck n := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private theorem fromWord_complement {n : ℕ} (w : Fin n → Bool) :
    fromWord (fun i => !w i) = deck n \ fromWord w := by
  ext x
  by_cases hx : x ∈ deck n
  · have hx' := Finset.mem_Icc.mp hx
    have hi : x - 1 < n := by omega
    let i : Fin n := ⟨x - 1, hi⟩
    have he : i.val + 1 = x := by change x - 1 + 1 = x; omega
    rw [← he, Finset.mem_sdiff, fromWord_mem, fromWord_mem, he]
    simp [hx]
  · exact iff_of_false (fun h => hx (fromWord_subset _ h))
      (fun h => hx (Finset.mem_sdiff.mp h).1)

private theorem fromWord_injective {n : ℕ} : Function.Injective (@fromWord n) := by
  intro u v h
  funext i
  have hh : u i = true ↔ v i = true := by rw [← fromWord_mem, h, fromWord_mem]
  cases hu : u i <;> cases hv : v i <;> simp_all

private theorem fromWord_surjective_onto_deck {n : ℕ} {a : Finset ℕ} (ha : a ⊆ deck n) :
    ∃ w : Fin n → Bool, fromWord w = a := by
  refine ⟨fun i => decide (i.val + 1 ∈ a), ?_⟩
  ext x
  by_cases hx : x ∈ deck n
  · have hx' := Finset.mem_Icc.mp hx
    have hi : x - 1 < n := by omega
    let i : Fin n := ⟨x - 1, hi⟩
    have he : i.val + 1 = x := by change x - 1 + 1 = x; omega
    rw [← he, fromWord_mem]
    exact decide_eq_true_iff
  · exact iff_of_false (fun h => hx (fromWord_subset _ h)) (fun h => hx (ha h))

private theorem fromWord_below {n : ℕ} (w : Fin n → Bool) (t : ℕ) :
    below (fromWord w) (t + 1) = (Finset.univ.filter fun i : Fin n => w i = true ∧ i.val < t).card := by
  unfold below fromWord
  rw [Finset.filter_image, Finset.card_image_of_injective _ (cardIndex_injective n)]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_lt_add_iff_right]

private theorem altitude_prefix {n : ℕ} (w : Fin n → Bool) (t : ℕ) :
    altitude 0 w t = prefixBalance (fromWord w) (deck n \ fromWord w) (t + 1) := by
  rw [← fromWord_complement]
  unfold altitude prefixBalance
  rw [fromWord_below, fromWord_below, zero_add, Finset.natCast_card_filter, Finset.natCast_card_filter,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : i.val < t <;> cases hc : w i <;> simp [signStep, h, hc]

private theorem below_after_last {n : ℕ} {a : Finset ℕ} (ha : a ⊆ deck n) {t : ℕ} (ht : n < t) :
    below a t = a.card := by
  unfold below
  rw [Finset.filter_true_of_mem]
  intro i hi
  exact (Finset.mem_Icc.mp (ha hi)).2.trans_lt ht

private theorem altitude_end {n : ℕ} (w : Fin n → Bool) :
    altitude 0 w n = ((fromWord w).card : ℤ) - (deck n \ fromWord w).card := by
  rw [altitude_prefix, prefixBalance,
    below_after_last (fromWord_subset w) (by omega), below_after_last Finset.sdiff_subset (by omega)]

private theorem altitude_peak {n : ℕ} (w : Fin n → Bool) :
    IsGreatest (Set.range fun i : Fin (n + 1) => altitude 0 w i)
      (peak (fromWord w) (deck n \ fromWord w)) := by
  have hd : Disjoint (fromWord w) (deck n \ fromWord w) :=
    Finset.disjoint_left.mpr (fun _ h h' => (Finset.mem_sdiff.mp h').2 h)
  have hp := score_prefix_maximum hd
  have hRange : Set.range (fun i : Fin (n + 1) => altitude 0 w i) =
      Set.range (prefixBalance (fromWord w) (deck n \ fromWord w)) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val + 1, (altitude_prefix w i.val).symm⟩
    · rintro ⟨t, rfl⟩
      by_cases ht0 : t = 0
      · subst t
        exact ⟨0, by simp [altitude_zero, balance_zero]⟩
      by_cases ht : t ≤ n + 1
      · refine ⟨⟨t - 1, by omega⟩, ?_⟩
        dsimp only
        rw [altitude_prefix, show t - 1 + 1 = t by omega]
      · refine ⟨Fin.last n, ?_⟩
        dsimp only
        rw [Fin.val_last, altitude_end, prefixBalance,
          below_after_last (fromWord_subset w) (by omega), below_after_last Finset.sdiff_subset (by omega)]
  rw [hRange]
  exact hp

private theorem altitude_flip {n : ℕ} (w : Fin n → Bool) (i : ℕ) :
    altitude 0 (fun j => !w j) i = -altitude 0 w i := by
  simp only [altitude, zero_add, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : j.val < i <;> cases e : w j <;> simp [h, signStep, e]

private theorem walkMax_flip {n : ℕ} (w : Fin n → Bool) :
    walkMax (fun j => !w j) = -walkMin w := by
  apply (walkMax_spec _).unique
  have hlo := walkMin_spec w
  obtain ⟨i, hi⟩ := hlo.1
  refine ⟨⟨i, ?_⟩, ?_⟩
  · change altitude 0 (fun j => !w j) i.val = -walkMin w
    rw [altitude_flip]
    exact congrArg Neg.neg hi
  · rintro _ ⟨j, rfl⟩
    have h : walkMin w ≤ altitude 0 w j.val := hlo.2 ⟨j, rfl⟩
    simpa only [altitude_flip] using neg_le_neg h

private theorem peak_eq_walkMax {n : ℕ} (w : Fin n → Bool) :
    peak (fromWord w) (deck n \ fromWord w) = walkMax w :=
  (altitude_peak w).unique (walkMax_spec w)

-- A walk starting at the upper boundary has a simpler Green function.
private theorem boundary_kernel {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {k j : ℕ} (hj : j ≤ k) :
    stripGF q (k : ℤ) (j : ℤ) (k : ℤ) =
      (1 + q ^ 2) * q ^ (k - j) * (1 - q ^ (2 * (j + 1))) /
        (1 - q ^ (2 * (k + 2))) := by
  rw [stripGF_comm hq0 hq1, stripGF_closed hq0 hq1 (by omega) (by omega)]
  unfold kernel normalizer
  rw [if_pos (by omega : (j : ℤ) ≤ k)]
  have he : (k : ℤ) + (j : ℤ) + 2 =
      ((k - j : ℕ) : ℤ) + ((2 * (j + 1) : ℕ) : ℤ) := by push_cast [Nat.cast_sub hj]; ring
  have hkj : (k : ℤ) - j = ((k - j : ℕ) : ℤ) := by rw [Nat.cast_sub hj]
  rw [he, zpow_add₀ hq0.ne', hkj]
  norm_num only [sub_self, zero_add, zpow_natCast, zpow_ofNat]
  rw [show (2 : ℤ) * ((k : ℤ) + 2) = ((2 * (k + 2) : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast]
  have h2 : 1 - q ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by decide))).ne'
  have h3 : 1 - q ^ (2 * (k + 2)) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))).ne'
  field_simp [h2, h3]

private noncomputable def errorTerm (q : ℝ) (p : ℕ × ℕ) : ℝ :=
  weight q ^ (p.1 + 2) * ((1 - q) * stripGF q ((p.1 + p.2 : ℕ) : ℤ) p.1 (p.1 + p.2 : ℕ))

private noncomputable def errorMajorant (p : ℕ × ℕ) : ℝ :=
  (8 * ((p.1 : ℝ) + 1) * (1 / 2 : ℝ) ^ p.1) * (1 / ((p.2 : ℝ) + 1) ^ 2)

private theorem errorMajorant_summable : Summable errorMajorant := by
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) := by
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have harith : Summable (fun j : ℕ => (j : ℝ) * (1 / 2 : ℝ) ^ j) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).summable
  have h₁ : Summable (fun j : ℕ => 8 * ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j) := by
    have h := (harith.add hgeom).mul_left (8 : ℝ)
    rw [show (fun j : ℕ => 8 * ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j) =
      (fun j : ℕ => 8 * ((j : ℝ) * (1 / 2 : ℝ) ^ j + (1 / 2 : ℝ) ^ j)) by funext j; ring]
    exact h
  have h₂ : Summable (fun d : ℕ => (1 : ℝ) / ((d : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (hasSum_zeta_two.summable)
  exact h₁.mul_of_nonneg h₂ (fun _ => by positivity) (fun _ => by positivity)

private theorem errorTerm_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (p : ℕ × ℕ) :
    0 ≤ errorTerm q p := by
  unfold errorTerm stripGF
  have hw := (weight_pos hq0).le
  have he : 0 ≤ ∑' n, (stripCount ((p.1 + p.2 : ℕ) : ℤ) p.1 n (p.1 + p.2 : ℕ) : ℝ) *
      weight q ^ n := tsum_nonneg (fun _ => by positivity)
  positivity

private theorem one_sub_pow_le_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) :
    1 - q ^ m ≤ (m : ℝ) * (1 - q) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := pow_le_one₀ hq0 hq1 (n := m)
    have h := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hq1)
    rw [pow_succ, Nat.cast_succ]
    linarith only [h, ih]

private theorem errorTerm_le {q : ℝ} (hq : 1 / 2 ≤ q) (hq1 : q < 1) (p : ℕ × ℕ) :
    errorTerm q p ≤ errorMajorant p := by
  obtain ⟨j, d⟩ := p
  have hq0 : 0 < q := by linarith
  have hD : 0 < 1 - q ^ (d + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))
  have hK : 0 < 1 - q ^ (2 * (j + d + 2)) :=
    sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))
  have hden : (1 - q ^ (d + 1)) ^ 2 ≤ 1 - q ^ (2 * (j + d + 2)) := by
    have hpow : q ^ (2 * (j + d + 2)) ≤ q ^ (d + 1) :=
      pow_le_pow_of_le_one hq0.le hq1.le (by omega)
    have hsq := mul_le_mul_of_nonneg_right (show 1 - q ^ (d + 1) ≤ 1 by linarith [pow_nonneg hq0.le (d + 1)]) hD.le
    rw [← pow_two, one_mul] at hsq
    linarith
  have hA : 1 + q ^ 2 ≤ 2 := by
    linarith [pow_le_one₀ hq0.le hq1.le (n := 2)]
  have hB : 1 - q ^ (2 * (j + 1)) ≤ 2 * ((j : ℝ) + 1) * (1 - q) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
      one_sub_pow_le_mul hq0.le hq1.le (2 * (j + 1))
  have hC : q ^ d ≤ 2 * q ^ (d + 1) := by
    rw [pow_succ, show 2 * (q ^ d * q) = q ^ d * (2 * q) by ring]
    exact le_mul_of_one_le_right (pow_nonneg hq0.le _) (by linarith)
  have hE : (1 - q) * stripGF q ((j + d : ℕ) : ℤ) j (j + d : ℕ) ≤
      (8 * ((j : ℝ) + 1)) * (1 / ((d : ℝ) + 1) ^ 2) := by
    rw [boundary_kernel hq0 hq1 (j := j) (k := j + d) (by omega),
      show j + d - j = d by omega, ← mul_div_assoc]
    have hM := mul_le_mul hA hC (pow_nonneg hq0.le d) (by norm_num : (0 : ℝ) ≤ 2)
    have hN := mul_le_mul hM hB
      (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) (by positivity)
    have hnum : (1 - q) * ((1 + q ^ 2) * q ^ d * (1 - q ^ (2 * (j + 1)))) ≤
        (8 * ((j : ℝ) + 1)) * ((1 - q) ^ 2 * q ^ (d + 1)) := by
      calc
        _ ≤ (1 - q) * (2 * (2 * q ^ (d + 1)) * (2 * ((j : ℝ) + 1) * (1 - q))) :=
          mul_le_mul_of_nonneg_left hN (sub_nonneg.mpr hq1.le)
        _ = _ := by ring
    calc
      _ ≤ (8 * ((j : ℝ) + 1)) * ((1 - q) ^ 2 * q ^ (d + 1)) /
          (1 - q ^ (d + 1)) ^ 2 := by
        exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hD) hden
      _ ≤ _ := by
        rw [mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [Nat.cast_add, Nat.cast_one] using
          geometric_lambert_term hq0 hq1 (k := d + 1) (by omega)
  have hw := (weight_pos hq0).le
  have hwle : weight q ≤ 1 / 2 := by linarith [weight_lt_half (q := q) hq1]
  have hW : weight q ^ (j + 2) ≤ (1 / 2 : ℝ) ^ j :=
    (pow_le_pow_of_le_one hw (by linarith) (by omega : j ≤ j + 2)).trans
      (pow_le_pow_left₀ hw hwle _)
  have hnon : 0 ≤ (1 - q) * stripGF q ((j + d : ℕ) : ℤ) j (j + d : ℕ) := by
    unfold stripGF
    exact mul_nonneg (sub_nonneg.mpr hq1.le) (tsum_nonneg (fun _ => by positivity))
  unfold errorTerm errorMajorant
  dsimp only
  calc
    _ ≤ (1 / 2 : ℝ) ^ j * ((8 * ((j : ℝ) + 1)) * (1 / ((d : ℝ) + 1) ^ 2)) :=
      mul_le_mul hW hE hnon (by positivity)
    _ = _ := by ring

private theorem errorTerm_tendsto (p : ℕ × ℕ) :
    Tendsto (fun q => errorTerm q p) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨j, d⟩ := p
  have hq0 : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 < q :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds zero_lt_one)
  have ht : Tendsto (fun q : ℝ => 2 * (1 - q)) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun q : ℝ => 2 * (1 - q)) 1 := by fun_prop
    simpa using hc.mono_left nhdsWithin_le_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [hq0, self_mem_nhdsWithin] with q hq hq1
    exact errorTerm_nonneg hq hq1 (j, d)
  · filter_upwards [hq0, self_mem_nhdsWithin] with q hq hq1
    change q < 1 at hq1
    have hw := (weight_pos hq).le
    have hw1 : weight q ≤ 1 := by linarith [weight_lt_half (q := q) hq1]
    have hK : 0 < 1 - q ^ (2 * (j + d + 2)) :=
      sub_pos.mpr (pow_lt_one₀ hq.le hq1 (by omega))
    have hpow : q ^ (2 * (j + d + 2)) ≤ q ^ (2 * (j + 1)) :=
      pow_le_pow_of_le_one hq.le hq1.le (by omega)
    have hA : (1 + q ^ 2) * q ^ d ≤ 2 := by
      have hh := mul_le_mul_of_nonneg_left (pow_le_one₀ hq.le hq1.le (n := d))
        (show 0 ≤ 1 + q ^ 2 by positivity)
      linarith [pow_le_one₀ hq.le hq1.le (n := 2)]
    have hB : 0 ≤ 1 - q ^ (2 * (j + 1)) := sub_nonneg.mpr (pow_le_one₀ hq.le hq1.le)
    have hG : stripGF q ((j + d : ℕ) : ℤ) j (j + d : ℕ) ≤ 2 := by
      rw [boundary_kernel hq hq1 (j := j) (k := j + d) (by omega),
        show j + d - j = d by omega]
      apply (div_le_iff₀ hK).mpr
      linarith only [mul_le_mul_of_nonneg_right hA hB, hpow]
    unfold errorTerm
    calc
      _ ≤ weight q ^ (j + 2) * ((1 - q) * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG (by linarith)) (by positivity)
      _ ≤ _ := by
        rw [mul_comm 2 (1 - q)]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hw hw1)

private theorem errorTerm_eventually_small :
    ∀ᶠ q in 𝓝[<] (1 : ℝ), (∑' p, errorTerm q p) < 1 / 400 := by
  have hb : ∀ᶠ q : ℝ in 𝓝[<] 1, 1 / 2 < q :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (by norm_num))
  have h := tendsto_tsum_of_dominated_convergence errorMajorant_summable errorTerm_tendsto (by
    filter_upwards [hb, self_mem_nhdsWithin] with q hq hq1 p
    rw [Real.norm_of_nonneg (errorTerm_nonneg (by linarith) hq1 p)]
    exact errorTerm_le hq.le hq1 p)
  have ht : Tendsto (fun q => ∑' p, errorTerm q p) (𝓝[<] 1) (𝓝 0) := by simpa using h
  exact ht.eventually (Iio_mem_nhds (by norm_num))

open Set MeasureTheory Filter
open scoped Topology

-- Use the square-root profile to lower-bound the series if the conjecture holds.
private noncomputable def profile (s x : ℝ) : ℝ :=
  x ^ (- (1 / 2) : ℝ) * Real.exp (-s * x)

private theorem profile_antitone {s : ℝ} (hs : 0 < s) : AntitoneOn (profile s) (Ici 1) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy0 := hx0.trans_le hxy
  unfold profile
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hx0 hxy (by norm_num))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr hs.le)))
    (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _)

private theorem profile_integral {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), profile s x = Real.sqrt Real.pi / Real.sqrt s := by
  unfold profile
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (by norm_num) hs
  rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one] at h
  convert h using 1 <;> norm_num <;> ring

private theorem profile_integrable {s : ℝ} (hs : 0 < s) :
    IntegrableOn (profile s) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
    (s := -(1 / 2 : ℝ)) (by norm_num) (by norm_num) hs
  unfold profile
  simpa only [Real.rpow_one, neg_mul] using h

private theorem profile_loss {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioc (0 : ℝ) 1, profile s x ≤ 2 := by
  have hr : IntervalIntegrable (fun x : ℝ => x ^ (- (1 / 2) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hpow : ∫ x in Ioc (0 : ℝ) 1, x ^ (- (1 / 2) : ℝ) = 2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num))]
    norm_num
  rw [← hpow]
  exact setIntegral_mono_on
    ((profile_integrable hs).mono_set fun _ h => h.1)
    (hr.1) measurableSet_Ioc (by
      intro x hx
      have h1 : Real.exp (-s * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
      exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _) h1)

private theorem profile_nat {r : ℝ} (hr : 0 < r) (n : ℕ) :
    profile (-Real.log r) n = (1 / Real.sqrt n) * r ^ n := by
  unfold profile
  rw [Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow, one_div,
    neg_neg, mul_comm (Real.log r), Real.exp_nat_mul, Real.exp_log hr]

private theorem profile_sum_lower {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Real.sqrt Real.pi / Real.sqrt (-Real.log r) - 2 ≤
      ∑' n : ℕ, (1 / Real.sqrt n) * r ^ n := by
  let s := -Real.log r
  have hs : 0 < s := neg_pos.mpr (Real.log_neg hr hr1)
  have hsum : Summable fun n : ℕ => profile s n := by
    refine (summable_geometric_of_lt_one hr.le hr1).of_nonneg_of_le ?_ ?_
    · intro n
      simpa only [s, profile_nat hr] using
        mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg (n : ℝ))) (pow_nonneg hr.le n)
    · intro n
      change profile (-Real.log r) n ≤ _
      rw [profile_nat hr]
      by_cases hn : n = 0
      · simp [hn]
      · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
        have hs' : (1 : ℝ) ≤ Real.sqrt n := by
          simpa using Real.sqrt_le_sqrt hn'
        exact mul_le_of_le_one_left (pow_nonneg hr.le n) (one_div_le_one_div_of_le zero_lt_one hs'
          |>.trans_eq (by simp))
  have han : AntitoneOn (profile s) (Ici ((1 : ℕ) : ℝ)) := by
    simpa only [Nat.cast_one] using profile_antitone hs
  have h1 := han.integral_le_tsum_comp_add 1 hsum (by
    intro x hx
    exact mul_nonneg (Real.rpow_nonneg (by linarith [hx.out]) _) (Real.exp_pos _).le)
  have h2 := profile_loss hs
  have h3 := profile_integral hs
  have hj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := Set.disjoint_left.mpr
    fun x hx hy => (not_lt_of_ge hx.2) hy
  have hu : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (⟨h, _⟩ | h) <;> linarith
    · intro h
      rcases le_or_gt x 1 with hx | hx
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr hx
  have hi1 : IntegrableOn (profile s) (Ioc 0 1) := (profile_integrable hs).mono_set fun _ h => h.1
  have hi2 : IntegrableOn (profile s) (Ioi 1) := (profile_integrable hs).mono_set fun _ h => by
    exact zero_lt_one.trans h.out
  have hsplit := setIntegral_union hj measurableSet_Ioi hi1 hi2
  rw [hu, h3] at hsplit
  have hshift := hsum.tsum_eq_zero_add
  have hzero : profile s 0 = 0 := by
    simp [profile]
  rw [Nat.cast_zero, hzero, zero_add] at hshift
  have hmatch : (∑' n : ℕ, profile s n) = ∑' n : ℕ, (1 / Real.sqrt n) * r ^ n :=
    tsum_congr (profile_nat hr)
  rw [Nat.cast_one, ← hshift, hmatch] at h1
  linarith


private theorem invSqrt_le_one (n : ℕ) : 1 / Real.sqrt (n : ℝ) ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    have hs : (1 : ℝ) ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn'
    simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hs

private theorem tsum_coefficient_lower {a : ℕ → ℝ} {r c : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (h0 : ∀ n, 0 ≤ a n) (h1 : ∀ n, a n ≤ 1)
    (N : ℕ) (h : ∀ n ≥ N, c / Real.sqrt n ≤ a n) :
    c * (Real.sqrt Real.pi / Real.sqrt (-Real.log r) - 2) - N ≤
      ∑' n : ℕ, a n * r ^ n := by
  let f (n : ℕ) := (1 / Real.sqrt (n : ℝ)) * r ^ n
  let g (n : ℕ) := a n * r ^ n
  let u (n : ℕ) : ℝ := if n < N then 1 else 0
  have hf (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  have hf' (n : ℕ) : f n ≤ r ^ n := mul_le_of_le_one_left (pow_nonneg hr.le _) (invSqrt_le_one n)
  have hg' (n : ℕ) : g n ≤ r ^ n := mul_le_of_le_one_left (pow_nonneg hr.le _) (h1 n)
  have hg (n : ℕ) : 0 ≤ g n := mul_nonneg (h0 n) (pow_nonneg hr.le _)
  have hS := summable_geometric_of_lt_one hr.le hr1
  have hfS := hS.of_nonneg_of_le hf hf'
  have hgS := hS.of_nonneg_of_le hg hg'
  have huZ (n : ℕ) (hn : n ∉ Finset.range N) : u n = 0 := by
    simp only [Finset.mem_range] at hn
    simp [u, hn]
  have huS : Summable u := summable_of_ne_finset_zero (s := Finset.range N) huZ
  have hu : ∑' n, u n = N := by
    rw [tsum_eq_sum huZ]
    simp only [u, Finset.sum_boole]
    rw [Finset.filter_true_of_mem (fun _ h => Finset.mem_range.mp h), Finset.card_range]
  have hle (n : ℕ) : c * f n ≤ g n + u n := by
    by_cases hn : n < N
    · have hf1 := (hf' n).trans (pow_le_one₀ hr.le hr1.le)
      have hh : c * f n ≤ 1 := (mul_le_of_le_one_left (hf n) hc1).trans hf1
      change c * f n ≤ g n + (if n < N then 1 else 0)
      rw [if_pos hn]
      linarith [hg n]
    · have hh := h n (le_of_not_gt hn)
      simpa [u, hn, f, g, ← mul_assoc, div_eq_mul_inv] using
        mul_le_mul_of_nonneg_right hh (pow_nonneg hr.le n)
  have hh := (hfS.mul_left c).tsum_le_tsum hle (hgS.add huS)
  rw [tsum_mul_left, hgS.tsum_add huS, hu] at hh
  have hL := mul_le_mul_of_nonneg_left (profile_sum_lower hr hr1) hc
  change c * _ ≤ c * (∑' n, f n) at hL
  exact sub_le_iff_le_add.mpr (hL.trans hh)

private noncomputable def abel (a : ℕ → ℝ) (q : ℝ) : ℝ :=
  (1 - q) * ∑' n : ℕ, a n * (2 * weight q) ^ n

private theorem abel_coefficient_lower {a : ℕ → ℝ} {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (h0 : ∀ n, 0 ≤ a n) (h1 : ∀ n, a n ≤ 1)
    (N : ℕ) (h : ∀ n ≥ N, c / Real.sqrt n ≤ a n) :
    c * Real.sqrt (2 * Real.pi * q) - (1 - q) * (2 * c + N) ≤ abel a q := by
  let r := 2 * weight q
  have hr : 0 < r := mul_pos (by norm_num) (weight_pos hq0)
  have hr1 : r < 1 := weight_lt_half hq1
  have hs : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr hr1)
  have hlog : -Real.log r ≤ (1 - q) ^ 2 / (2 * q) := by
    have hx := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [Real.log_inv] at hx
    convert hx using 1
    dsimp [r, weight]
    field_simp
    ring
  have hsqrt := Real.sqrt_le_sqrt hlog
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by linarith)] at hsqrt
  have hprod : Real.sqrt (-Real.log r) * Real.sqrt (2 * q) ≤ 1 - q :=
    (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp hsqrt
  have hh : Real.sqrt (2 * Real.pi * q) ≤
      (1 - q) * (Real.sqrt Real.pi / Real.sqrt (-Real.log r)) := by
    have hp := Real.sqrt_nonneg Real.pi
    rw [show 2 * Real.pi * q = (2 * q) * Real.pi by ring, Real.sqrt_mul (by positivity)]
    have hsp := mul_le_mul_of_nonneg_right hprod hp
    have hsz := Real.sqrt_pos.mpr hs
    conv_rhs => rw [← mul_div_assoc]
    apply (le_div_iff₀ hsz).mpr
    convert hsp using 1 <;> ring
  have hL := tsum_coefficient_lower hr hr1 hc hc1 h0 h1 N h
  have hM := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hq1.le)
  have hT := mul_le_mul_of_nonneg_left hh hc
  unfold abel
  change c * _ - _ ≤ (1 - q) * ∑' n : ℕ, a n * r ^ n
  nlinarith only [hM, hT]

private theorem abel_eventually_gt {a : ℕ → ℝ} (h0 : ∀ n, 0 ≤ a n) (h1 : ∀ n, a n ≤ 1)
    (h : ∀ᶠ n : ℕ in atTop, (99 / 100 : ℝ) / Real.sqrt (n : ℝ) ≤ a n) :
    ∀ᶠ q in 𝓝[<] (1 : ℝ), (99 / 40 : ℝ) < abel a q := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let g (q : ℝ) := (99 / 100 : ℝ) * Real.sqrt (2 * Real.pi * q) -
    (1 - q) * (2 * (99 / 100 : ℝ) + N)
  have hg : ContinuousAt g 1 := by unfold g; fun_prop
  have hg1 : (99 / 40 : ℝ) < g 1 := by
    have hsq : (5 / 2 : ℝ) < Real.sqrt (2 * Real.pi) := by
      have h := Real.pi_gt_d2
      have hs := Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)
      nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
    simpa [g] using (show (99 / 40 : ℝ) < 99 / 100 * Real.sqrt (2 * Real.pi) by linarith)
  have ht : ∀ᶠ q in 𝓝[<] (1 : ℝ), (99 / 40 : ℝ) < g q :=
    (hg.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hg1)
  have hq0 : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 < q :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds zero_lt_one)
  filter_upwards [ht, hq0, self_mem_nhdsWithin] with q hA hB hC
  exact hA.trans_le (abel_coefficient_lower (c := 99 / 100) hB hC (by norm_num) (by norm_num) h0 h1 N hN)


private theorem altitude_succ {n : ℕ} (s : ℤ) (w : Fin n → Bool) (i : Fin n) :
    altitude s w (i.val + 1) = altitude s w i.val + signStep (w i) := by
  have h : altitude s w (i.val + 1) - altitude s w i.val = signStep (w i) := by
    unfold altitude
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : j.val ≠ i.val := fun e => hji (Fin.ext e)
      by_cases hj : j.val < i.val
      · simp [hj, show j.val < i.val + 1 by omega]
      · simp [hj, show ¬j.val < i.val + 1 by omega]
    · simp
  omega

private theorem altitude_of_true_prefix {n : ℕ} {w : Fin n → Bool} {r : ℕ}
    (hr : r ≤ n) (hp : ∀ i : Fin n, i.val < r → w i = true) :
    altitude 0 w r = r := by
  induction r with
  | zero => simp [altitude_zero]
  | succ r ih =>
    let i : Fin n := ⟨r, by omega⟩
    have hi := hp i (by simp [i])
    have hh := ih (by omega) (fun j hj => hp j (by omega))
    have hs := altitude_succ 0 w i
    change altitude 0 w (r + 1) = altitude 0 w r + signStep (w i) at hs
    rw [hs, hh, hi]
    simp [signStep]

private def wordSuffix {n : ℕ} (w : Fin n → Bool) (l : ℕ) : Fin (n - l) → Bool :=
  fun i => w ⟨l + i.val, by omega⟩

private theorem altitude_suffix {n : ℕ} (s : ℤ) (w : Fin n → Bool) {l : ℕ}
    (hl : l ≤ n) {i : ℕ} (hi : i ≤ n - l) :
    altitude (altitude s w l) (wordSuffix w l) i = altitude s w (l + i) := by
  induction i with
  | zero => simp [altitude_zero]
  | succ i ih =>
    let j : Fin (n - l) := ⟨i, by omega⟩
    let k : Fin n := ⟨l + i, by omega⟩
    have hL := altitude_succ (altitude s w l) (wordSuffix w l) j
    have hR := altitude_succ s w k
    change altitude (altitude s w l) (wordSuffix w l) (i + 1) =
      altitude (altitude s w l) (wordSuffix w l) i + signStep (w k) at hL
    change altitude s w (l + i + 1) = altitude s w (l + i) + signStep (w k) at hR
    rw [hL, ih (by omega), ← hR, Nat.add_assoc]

private theorem word_flip_balanced {n : ℕ} (w : Fin n → Bool) :
    balancedWord (fun i => !w i) ↔ balancedWord w := by
  have hmin : walkMin (fun i => !w i) = - walkMax w := by
    have h := walkMax_flip (fun i => !w i)
    have he : (fun i : Fin n => !((fun j => !w j) i)) = w := by
      funext i
      simp
    rw [he] at h
    omega
  unfold balancedWord
  rw [altitude_flip, walkMax_flip, hmin]
  omega

-- An extra tie has a fixed initial run followed by a walk starting at the strip boundary.
set_option maxHeartbeats 1200000 in
private theorem exceptional_word {n : ℕ} (w : Fin n → Bool)
    (ha : 1 ∈ fromWord w) (hb : (deck n \ fromWord w).Nonempty)
    (htie : inactive (fromWord w) (deck n \ fromWord w) =
      inactive (deck n \ fromWord w) (fromWord w)) (hbare : ¬balancedWord w) :
    ∃ j d : ℕ, j + 2 ≤ n ∧ d ≤ n ∧
      (∀ i : Fin n, i.val < j + 1 → w i = true) ∧
      (∀ i : Fin n, i.val = j + 1 → w i = false) ∧
      insideStrip ((j + d : ℕ) : ℤ) j (j + d : ℕ) (wordSuffix w (j + 2)) := by
  classical
  let a := fromWord w
  let b := deck n \ a
  have hna : a.Nonempty := ⟨1, ha⟩
  have hamin : a.min' hna = 1 := by
    apply le_antisymm (Finset.min'_le _ _ ha)
    exact (Finset.mem_Icc.mp (fromWord_subset w (Finset.min'_mem _ _))).1
  let y := b.min' hb
  have hyb : y ∈ b := Finset.min'_mem _ _
  have hydeck : y ∈ deck n := (Finset.mem_sdiff.mp hyb).1
  have hy1 : 1 < y := by
    have hy0 := (Finset.mem_Icc.mp hydeck).1
    have hne : y ≠ 1 := fun e => (Finset.mem_sdiff.mp hyb).2 (e.symm ▸ ha)
    omega
  have hyn : y ≤ n := (Finset.mem_Icc.mp hydeck).2
  let j := y - 2
  have hy : y = j + 2 := by dsimp [j]; omega
  have hjn : j + 2 ≤ n := by omega
  have hprefix (i : Fin n) (hi : i.val < j + 1) : w i = true := by
    apply (fromWord_mem w i).mp
    by_contra h
    have hmem : i.val + 1 ∈ b := Finset.mem_sdiff.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h⟩
    have hle := Finset.min'_le b (i.val + 1) hmem
    change y ≤ _ at hle
    omega
  have hfirst (i : Fin n) (hi : i.val = j + 1) : w i = false := by
    have hn : w i ≠ true := by
      intro hc
      have h := (fromWord_mem w i).mpr hc
      exact (Finset.mem_sdiff.mp hyb).2 (show y ∈ a by
        rw [show y = i.val + 1 by omega]
        exact h)
    cases h : w i <;> simp_all
  have hpref := altitude_of_true_prefix (w := w) (r := j + 1) (by omega) hprefix
  have hstart : altitude 0 w (j + 2) = (j : ℤ) := by
    let i : Fin n := ⟨j + 1, by omega⟩
    have h := altitude_succ 0 w i
    change altitude 0 w (j + 1 + 1) = altitude 0 w (j + 1) + signStep (w i) at h
    rw [h, hpref, hfirst i rfl]
    simp [signStep]
  have hd : Disjoint a b :=
    Finset.disjoint_left.mpr (fun _ h h' => (Finset.mem_sdiff.mp h').2 h)
  have hpeakA : peak a b = walkMax w := peak_eq_walkMax w
  have hpeakB : peak b a = -walkMin w := by
    dsimp only [a, b]
    rw [← fromWord_complement, ← walkMax_flip]
    rw [← peak_eq_walkMax, fromWord_complement, complement_complement (fromWord_subset w)]
  have htrimA := peak_trim_right_checked hd hb
  have htrimB := peak_trim_right_checked hd.symm hna
  let PA : Prop := ∃ t, y < t ∧ prefixBalance a b t = peak a b
  let PB : Prop := ∃ t, 1 < t ∧ prefixBalance b a t = peak b a
  rw [hamin] at htrimB
  change peak a (trim b) = peak a b + (if PA then 1 else 0) at htrimA
  change peak b (trim a) = peak b a + (if PB then 1 else 0) at htrimB
  have hEnd := tie_iff_peak_difference.mp htie
  change (a.card : ℤ) - b.card = _ at hEnd
  rw [← altitude_end w, htrimA, htrimB, hpeakA, hpeakB] at hEnd
  have hlow : walkMin w ≤ 0 := (walkMin_spec w).2 ⟨0, by simp [altitude_zero]⟩
  have hHi (i : Fin (n + 1)) : altitude 0 w i.val ≤ walkMax w :=
    (walkMax_spec w).2 ⟨i, rfl⟩
  have hLo (i : Fin (n + 1)) : walkMin w ≤ altitude 0 w i.val :=
    (walkMin_spec w).2 ⟨i, rfl⟩
  have hPB : ¬ PB → walkMin w = 0 := by
    intro hn
    by_contra hne
    obtain ⟨i, hi⟩ := (walkMin_spec w).1
    change altitude 0 w i.val = walkMin w at hi
    have hi0 : 0 < i.val := by
      by_contra hn0
      have e : i.val = 0 := by omega
      rw [e, altitude_zero] at hi
      omega
    apply hn
    refine ⟨i.val + 1, by omega, ?_⟩
    rw [balance_swap, ← altitude_prefix w, hi, hpeakB]
  have he : ¬ PA ∧ PB := by
    by_cases hA : PA <;> by_cases hB : PB
    · rw [if_pos hA, if_pos hB] at hEnd
      exact False.elim (hbare (by unfold balancedWord; omega))
    · rw [if_pos hA, if_neg hB] at hEnd
      have hm := hPB hB
      have hh := hHi (Fin.last n)
      exact False.elim (by simp only [Fin.val_last] at hh; omega)
    · exact ⟨hA, hB⟩
    · rw [if_neg hA, if_neg hB] at hEnd
      exact False.elim (hbare (by unfold balancedWord; omega))
  rw [if_neg he.1, if_pos he.2] at hEnd
  have hsuffix_max (i : Fin (n + 1)) (hi : j + 2 ≤ i.val) :
      altitude 0 w i.val < walkMax w := by
    refine lt_of_le_of_ne (hHi i) (fun hh => he.1 ⟨i.val + 1, by omega, ?_⟩)
    rw [← altitude_prefix w, hpeakA, hh]
  have hmax : walkMax w = (j : ℤ) + 1 := by
    obtain ⟨i, hi⟩ := (walkMax_spec w).1
    change altitude 0 w i.val = walkMax w at hi
    have hib : i.val ≤ j + 1 := by
      by_contra h
      have hh := hsuffix_max i (by omega)
      omega
    have hupper := altitude_of_true_prefix (w := w) (r := i.val) (by omega)
      (fun u hu => hprefix u (by omega))
    have hLower := hHi ⟨j + 1, by omega⟩
    change altitude 0 w (j + 1) ≤ _ at hLower
    rw [hpref] at hLower
    omega
  let d := (-walkMin w).toNat
  have hdcast : (d : ℤ) = -walkMin w := Int.toNat_of_nonneg (by omega)
  have hdn : d ≤ n := by
    obtain ⟨i, hi⟩ := (walkMin_spec w).1
    change altitude 0 w i.val = walkMin w at hi
    have hh := (abs_le.mp (altitude_abs_le w i.val)).1
    have hib := i.isLt
    omega
  refine ⟨j, d, hjn, hdn, hprefix, hfirst, ?_, ?_⟩
  · have hs := altitude_suffix 0 w hjn (i := n - (j + 2)) le_rfl
    rw [Nat.add_sub_of_le hjn, hstart] at hs
    rw [show ((j + d : ℕ) : ℤ) = (j : ℤ) + d by push_cast; rfl, altitude_shift, hs]
    omega
  · intro i
    have hi : i.val ≤ n - (j + 2) := by omega
    let k : Fin (n + 1) := ⟨j + 2 + i.val, by omega⟩
    have hs := altitude_suffix 0 w hjn hi
    rw [hstart] at hs
    have hl := hLo k
    have hu := hsuffix_max k (by dsimp [k]; omega)
    change _ ≤ altitude 0 w (j + 2 + i.val) at hl
    change altitude 0 w (j + 2 + i.val) < _ at hu
    rw [show ((j + d : ℕ) : ℤ) = (j : ℤ) + d by push_cast; rfl, altitude_shift, hs]
    omega

private def rebuildWord (n j : ℕ) (v : Fin (n - (j + 2)) → Bool) (i : Fin n) : Bool :=
  if h : j + 2 ≤ i.val then v ⟨i.val - (j + 2), by omega⟩
  else decide (i.val < j + 1)

private theorem rebuildWord_suffix {n j : ℕ} {w : Fin n → Bool}
    (hT : ∀ i : Fin n, i.val < j + 1 → w i = true)
    (hF : ∀ i : Fin n, i.val = j + 1 → w i = false) :
    rebuildWord n j (wordSuffix w (j + 2)) = w := by
  funext i
  unfold rebuildWord
  split
  · rename_i hi
    apply congrArg w
    apply Fin.ext
    change j + 2 + (i.val - (j + 2)) = i.val
    omega
  · rename_i hi
    by_cases hh : i.val < j + 1
    · simpa only [decide_eq_true hh] using (hT i hh).symm
    · simpa only [decide_eq_false hh] using (hF i (by omega)).symm

private def exceptionIndices (n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (n - 1) ×ˢ Finset.range (n + 1)

private def suffixChoices (n : ℕ) (p : ℕ × ℕ) : Finset (Fin (n - (p.1 + 2)) → Bool) :=
  Finset.univ.filter (insideStrip ((p.1 + p.2 : ℕ) : ℤ) p.1 (p.1 + p.2 : ℕ))

private def exceptionWords (n : ℕ) : Finset (Fin n → Bool) :=
  ((exceptionIndices n).sigma (suffixChoices n)).image (fun v => rebuildWord n v.1.1 v.2)

private def exceptionCount (n : ℕ) : ℕ :=
  ∑ p ∈ exceptionIndices n, stripCount ((p.1 + p.2 : ℕ) : ℤ) p.1 (n - (p.1 + 2)) (p.1 + p.2 : ℕ)

private theorem exceptionWords_card_le (n : ℕ) : (exceptionWords n).card ≤ exceptionCount n := by
  unfold exceptionWords exceptionCount
  refine Finset.card_image_le.trans_eq ?_
  rw [Finset.card_sigma]
  simp_rw [suffixChoices, ← stripCount_counts]

private theorem mem_exceptionWords {n : ℕ} {w : Fin n → Bool}
    (ha : 1 ∈ fromWord w) (hb : (deck n \ fromWord w).Nonempty)
    (htie : inactive (fromWord w) (deck n \ fromWord w) =
      inactive (deck n \ fromWord w) (fromWord w)) (hbare : ¬balancedWord w) :
    w ∈ exceptionWords n := by
  obtain ⟨j, d, hj, hd, hT, hF, hS⟩ := exceptional_word w ha hb htie hbare
  apply Finset.mem_image.mpr
  refine ⟨⟨(j, d), wordSuffix w (j + 2)⟩, ?_, rebuildWord_suffix hT hF⟩
  apply Finset.mem_sigma.mpr
  have hJ : j ∈ Finset.range (n - 1) := Finset.mem_range.mpr (by omega)
  have hD : d ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  refine ⟨Finset.mem_product.mpr ⟨hJ, hD⟩, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩

private theorem tie_count_le (n : ℕ) : (ties n).card ≤ bareCount n + 2 * exceptionCount n := by
  classical
  let regular := Finset.univ.filter (balancedWord (n := n))
  let E := exceptionWords n
  let flip (w : Fin n → Bool) : Fin n → Bool := fun i => !w i
  let candidates := regular ∪ (E ∪ E.image flip)
  have hsub : ties n ⊆ candidates.image fromWord := by
    intro a ha
    have ht := Finset.mem_filter.mp ha
    obtain ⟨hs, hAn, hBn⟩ := mem_deals.mp ht.1
    obtain ⟨w, hw⟩ := fromWord_surjective_onto_deck hs
    subst a
    apply Finset.mem_image.mpr
    refine ⟨w, ?_, rfl⟩
    by_cases hW : balancedWord w
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩)
    apply Finset.mem_union_right
    by_cases hA : 1 ∈ fromWord w
    · exact Finset.mem_union_left _ (mem_exceptionWords hA hBn ht.2 hW)
    have hDeck : 1 ∈ deck n := by
      obtain ⟨x, hx⟩ := hAn
      have hh := Finset.mem_Icc.mp (hs hx)
      exact Finset.mem_Icc.mpr ⟨le_rfl, hh.1.trans hh.2⟩
    have hB : 1 ∈ fromWord (flip w) := by
      change 1 ∈ fromWord (fun i => !w i)
      rw [fromWord_complement]
      exact Finset.mem_sdiff.mpr ⟨hDeck, hA⟩
    have hFlip := fromWord_complement w
    change fromWord (flip w) = _ at hFlip
    have hFlip' : deck n \ fromWord (flip w) = fromWord w := by
      rw [hFlip, complement_complement hs]
    have hE : flip w ∈ E := mem_exceptionWords hB
      (hFlip'.symm ▸ hAn) (by rw [hFlip', hFlip]; exact ht.2.symm)
      (fun hh => hW ((word_flip_balanced w).mp hh))
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨flip w, hE, by funext i; simp [flip]⟩
  calc
    _ ≤ (candidates.image fromWord).card := Finset.card_le_card hsub
    _ ≤ candidates.card := Finset.card_image_le
    _ ≤ regular.card + (E ∪ E.image flip).card := Finset.card_union_le _ _
    _ ≤ bareCount n + (E.card + (E.image flip).card) :=
      Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ _ := by
      have hE := exceptionWords_card_le n
      have hF := Finset.card_image_le (s := E) (f := flip)
      change E.card ≤ _ at hE
      omega

-- Sum the exceptional suffixes by prefix length, strip width, and suffix length.
set_option maxHeartbeats 1200000 in
private theorem error_series_bound {q : ℝ} (hq : 1 / 2 ≤ q) (hq1 : q < 1) :
    Summable (fun n => (1 - q) * (exceptionCount n : ℝ) * weight q ^ n) ∧
    (∑' n, (1 - q) * (exceptionCount n : ℝ) * weight q ^ n) ≤ ∑' p, errorTerm q p := by
  have hq0 : 0 < q := by linarith
  have hw := (weight_pos hq0).le
  have hqN := sub_nonneg.mpr hq1.le
  let f (p : ℕ × ℕ) (n : ℕ) : ℝ :=
    if p.1 + 2 ≤ n then
      (1 - q) * (stripCount ((p.1 + p.2 : ℕ) : ℤ) p.1 (n - (p.1 + 2)) (p.1 + p.2 : ℕ) : ℝ) *
        weight q ^ n
    else 0
  have hf (p : ℕ × ℕ) (n : ℕ) : 0 ≤ f p n := by
    unfold f
    split <;> positivity
  have hcol (p : ℕ × ℕ) : HasSum (f p) (errorTerm q p) := by
    let c := weight q ^ (p.1 + 2) * (1 - q)
    have h := (stripCount_summable hq0 hq1 ((p.1 + p.2 : ℕ) : ℤ) p.1
      (p.1 + p.2 : ℕ)).hasSum.mul_left c
    have hfun : (fun n : ℕ => c * ((stripCount ((p.1 + p.2 : ℕ) : ℤ) p.1 n
        (p.1 + p.2 : ℕ) : ℝ) * weight q ^ n)) =
        fun n => f p (n + (p.1 + 2)) := by
      funext n
      unfold f c
      rw [if_pos (by omega), Nat.add_sub_cancel, pow_add]
      ring
    rw [hfun] at h
    have hh := h.sum_range_add
    have hz : ∑ i ∈ Finset.range (p.1 + 2), f p i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact if_neg (not_le_of_gt (Finset.mem_range.mp hi))
    rw [hz, zero_add] at hh
    simpa only [c, errorTerm, stripGF, mul_assoc] using hh
  have hErr : Summable (errorTerm q) :=
    errorMajorant_summable.of_nonneg_of_le (errorTerm_nonneg hq0 hq1) (errorTerm_le hq hq1)
  have hp : Summable (fun x : (ℕ × ℕ) × ℕ => f x.1 x.2) := by
    apply (summable_prod_of_nonneg (fun x => hf x.1 x.2)).mpr
    exact ⟨fun p => (hcol p).summable, by simpa only [funext fun p => (hcol p).tsum_eq] using hErr⟩
  have hn : Summable (fun x : ℕ × (ℕ × ℕ) => f x.2 x.1) :=
    (Equiv.prodComm ℕ (ℕ × ℕ)).summable_iff.mpr hp
  obtain ⟨hrows, hN⟩ := (summable_prod_of_nonneg (fun x : ℕ × (ℕ × ℕ) => hf x.2 x.1)).mp hn
  have hcount (n : ℕ) : (1 - q) * (exceptionCount n : ℝ) * weight q ^ n ≤ ∑' p, f p n := by
    calc
      _ = ∑ p ∈ exceptionIndices n, f p n := by
        unfold exceptionCount
        rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p hp
        have hp' := Finset.mem_range.mp (Finset.mem_product.mp hp).1
        exact (if_pos (show p.1 + 2 ≤ n by omega)).symm
      _ ≤ _ := (hrows n).sum_le_tsum _ (fun p _ => hf p n)
  have hsum := hN.of_nonneg_of_le (fun n => by positivity) hcount
  refine ⟨hsum, (hsum.tsum_le_tsum hcount hN).trans_eq ?_⟩
  rw [← hn.tsum_prod' hrows]
  have he := (Equiv.prodComm ℕ (ℕ × ℕ)).tsum_eq (fun x : (ℕ × ℕ) × ℕ => f x.1 x.2)
  change (∑' x : ℕ × (ℕ × ℕ), f x.2 x.1) = ∑' x : (ℕ × ℕ) × ℕ, f x.1 x.2 at he
  rw [he, hp.tsum_prod' (fun p => (hcol p).summable)]
  simp only [(hcol _).tsum_eq]

private theorem count_series_summable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a : ℕ → ℕ} (ha : ∀ n, a n ≤ 2 ^ n) :
    Summable (fun n => (1 - q) * (a n : ℝ) * weight q ^ n) := by
  have hw := (weight_pos hq0).le
  have hqN := sub_nonneg.mpr hq1.le
  have hg := (summable_geometric_of_lt_one (show 0 ≤ 2 * weight q by positivity)
    (weight_lt_half (q := q) hq1)).mul_left (1 - q)
  apply hg.of_nonneg_of_le
  · intro n
    positivity
  · intro n
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast ha n) hqN) (by positivity)

private theorem tie_card_le_pow (n : ℕ) : (ties n).card ≤ 2 ^ n := by
  have h := tieProbability_le_one n
  unfold tieProbability at h
  have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp h
  rw [one_mul] at hh
  exact_mod_cast hh

private theorem tie_abel_comparison {q : ℝ} (hq : 1 / 2 ≤ q) (hq1 : q < 1) :
    abel tieProbability q ≤ (1 - q) * (∑' k, exactTrace q k) + 2 * (∑' p, errorTerm q p) := by
  have hq0 : 0 < q := by linarith
  have hw := (weight_pos hq0).le
  have hqN := sub_nonneg.mpr hq1.le
  let f (n : ℕ) := (1 - q) * ((ties n).card : ℝ) * weight q ^ n
  let g (n : ℕ) := (1 - q) * (bareCount n : ℝ) * weight q ^ n
  let e (n : ℕ) := (1 - q) * (exceptionCount n : ℝ) * weight q ^ n
  have hf : Summable f := count_series_summable hq0 hq1 tie_card_le_pow
  have hg : Summable g := count_series_summable hq0 hq1 bareCount_le
  have he : Summable e := (error_series_bound hq hq1).1
  have hle (n : ℕ) : f n ≤ g n + 2 * e n := by
    have h : ((ties n).card : ℝ) ≤ (bareCount n : ℝ) + 2 * (exceptionCount n : ℝ) := by
      exact_mod_cast tie_count_le n
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hqN)
      (pow_nonneg hw n)
    dsimp [f, g, e]
    linarith only [hh]
  have h := hf.tsum_le_tsum hle (hg.add (he.mul_left 2))
  rw [hg.tsum_add (he.mul_left 2), tsum_mul_left] at h
  have hf' : abel tieProbability q = ∑' n, f n := by
    unfold abel
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp [tieProbability, f]
    rw [mul_pow]
    field_simp
  have hg' : (∑' n, g n) = (1 - q) * (∑' k, exactTrace q k) := by
    rw [exactTrace_counting hq0 hq1, ← tsum_mul_left]
    apply tsum_congr
    intro n
    exact mul_assoc _ _ _
  rw [hf', ← hg']
  have heBound : (∑' n, e n) ≤ ∑' p, errorTerm q p := (error_series_bound hq hq1).2
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left heBound
    (by norm_num : (0 : ℝ) ≤ 2)))

private theorem tie_abel_upper :
    ∀ᶠ q in 𝓝[<] (1 : ℝ), abel tieProbability q ≤ 99 / 40 := by
  have hq : ∀ᶠ q : ℝ in 𝓝[<] 1, 1 / 2 < q :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (by norm_num))
  filter_upwards [unadjusted_eventually_bound, errorTerm_eventually_small, hq,
    self_mem_nhdsWithin] with q hu he hq0 hq1
  have h := tie_abel_comparison hq0.le hq1
  linarith only [hu, he, h]

end OMA.P_mo_456035

open Filter in
open scoped Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456035.main) := by
  intro h
  have hlower := OMA.P_mo_456035.abel_eventually_gt
    OMA.P_mo_456035.tieProbability_nonneg OMA.P_mo_456035.tieProbability_le_one
    (OMA.P_mo_456035.main_implies_tie_lower h)
  have hfalse : ∀ᶠ _q : ℝ in 𝓝[<] (1 : ℝ), False := by
    filter_upwards [OMA.P_mo_456035.tie_abel_upper, hlower] with q hu hl
    exact (not_lt_of_ge hu) hl
  exact hfalse.exists.choose_spec
