import OMAStatements.S_oeis_a293823
import Mathlib

/-! Proof for OEIS A293823: Burnside's lemma for the rotation group `ℤ/6`. The identity fixes
`C(n-1, 5) - 6 C(⌊n/2⌋, 5)` hexagons (compositions of `n` into 6 parts, minus those with a side
`≥ n/2`; at most one side can be that long); the rotations by `1` and `5` fix only the regular
hexagon when `6 ∣ n`; the rotations by `2` and `4` fix the `n/3 - 1` sequences `abab ab` when
`3 ∣ n`; the rotation by `3` fixes the `C(n/2 - 1, 2)` sequences `abcabc` when `2 ∣ n`.
The denominator is `(1 - x^2)^4 (1 - x^3) (1 - x^6)`; coefficients are compared directly for
`n < 23` and by cases on `n mod 6` beyond.
Credit: James East -/

namespace OMA.P293823
open OMA.S_oeis_a293823 Finset

lemma six {P : Fin 6 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

lemma mem_Q {n : ℕ} {v : Fin 6 → ℕ} :
    v ∈ Q n ↔ (∀ i, 0 < v i ∧ 2 * v i < n) ∧ v 0 + v 1 + v 2 + v 3 + v 4 + v 5 = n := by
  simp only [Q, mem_filter, Fintype.mem_piFinset, mem_range, Fin.sum_univ_six]
  constructor
  · exact fun h => h.2
  · intro h; refine ⟨fun i => ?_, h⟩
    have := h.1 i; omega

abbrev G := Multiplicative (Fin 6)
abbrev X (n : ℕ) := {v : Fin 6 → ℕ // v ∈ Q n}

lemma rot_mem {n : ℕ} (k : Fin 6) {v : Fin 6 → ℕ} (hv : v ∈ Q n) : (fun i => v (i + k)) ∈ Q n := by
  simp only [Q, Finset.mem_filter, Fintype.mem_piFinset] at hv ⊢
  refine ⟨fun i => hv.1 _, fun i => hv.2.1 _, ?_⟩
  rw [← hv.2.2]; exact Equiv.sum_comp (Equiv.addRight k) v

instance act (n : ℕ) : MulAction G (X n) where
  smul g x := ⟨fun i => x.1 (i + Multiplicative.toAdd g), rot_mem _ x.2⟩
  one_smul x := by
    apply Subtype.ext; funext i
    show x.1 (i + Multiplicative.toAdd 1) = _
    simp
  mul_smul g h x := by
    apply Subtype.ext; funext i
    show x.1 (i + Multiplicative.toAdd (g * h)) = x.1 (i + Multiplicative.toAdd g + Multiplicative.toAdd h)
    rw [toAdd_mul, add_assoc]

open Classical in
noncomputable def cls (n : ℕ) (v : Fin 6 → ℕ) : Finset (Fin 6 → ℕ) :=
  (Q n).filter (fun w => ∃ k : Fin 6, w = fun i => v (i + k))

lemma cls_rot (n : ℕ) (v : Fin 6 → ℕ) (g : Fin 6) : cls n (fun i => v (i + g)) = cls n v := by
  ext w
  simp only [cls, Finset.mem_filter]
  constructor
  · rintro ⟨hw, k, rfl⟩
    exact ⟨hw, k + g, by funext i; simp [add_assoc]⟩
  · rintro ⟨hw, k, rfl⟩
    exact ⟨hw, k - g, by funext i; simp [add_assoc]⟩

open Classical in
lemma a_eq (n : ℕ) : a n = Fintype.card (MulAction.orbitRel.Quotient G (X n)) := by
  let F : MulAction.orbitRel.Quotient G (X n) → Finset (Fin 6 → ℕ) :=
    Quotient.lift (fun x : X n => cls n x.1) (fun x y hxy => by
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 hxy
      exact cls_rot n y.1 (Multiplicative.toAdd g))
  have hF : Function.Injective F := by
    intro x y hxy
    induction x using Quotient.inductionOn with | h x => ?_
    induction y using Quotient.inductionOn with | h y => ?_
    have hx : x.1 ∈ cls n x.1 := by
      simp only [cls, Finset.mem_filter]; exact ⟨x.2, 0, by funext i; simp⟩
    have hxy' : cls n x.1 = cls n y.1 := hxy
    rw [hxy'] at hx
    simp only [cls, Finset.mem_filter] at hx
    obtain ⟨-, k, hk⟩ := hx
    apply Quotient.sound
    show x ∈ MulAction.orbit G y
    exact ⟨Multiplicative.ofAdd k, Subtype.ext (by rw [hk]; rfl)⟩
  have : (Q n).image (fun v => (Q n).filter (fun w => ∃ k : Fin 6, w = fun i => v (i + k))) =
      Finset.univ.image F := by
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨Quotient.mk _ ⟨v, hv⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      induction x using Quotient.inductionOn with
      | h x => exact ⟨x.1, x.2, rfl⟩
  unfold a
  rw [this, Finset.card_image_of_injective _ hF, Finset.card_univ]

open Classical in
noncomputable def fixCount (n : ℕ) (g : G) : ℕ :=
  (Finset.univ.filter (fun x : X n => g • x = x)).card

lemma fix_iff {n : ℕ} (k : Fin 6) (x : X n) :
    (Multiplicative.ofAdd k : G) • x = x ↔ ∀ i, x.1 (i + k) = x.1 i := by
  constructor
  · intro h i; exact congrArg (fun y : X n => y.1 i) h
  · intro h; exact Subtype.ext (funext h)

open Classical in
lemma fix_eq (n : ℕ) (k : Fin 6) : fixCount n (Multiplicative.ofAdd k) =
    ((Q n).filter (fun v => ∀ i, v (i + k) = v i)).card := by
  unfold fixCount
  apply Finset.card_bij (fun x _ => x.1)
  · intro x hx
    rw [mem_filter, fix_iff] at hx
    exact mem_filter.2 ⟨x.2, hx.2⟩
  · intro x _ y _ h; exact Subtype.ext h
  · intro v hv
    rw [mem_filter] at hv
    exact ⟨⟨v, hv.1⟩, by rw [mem_filter, fix_iff]; exact ⟨mem_univ _, hv.2⟩, rfl⟩

lemma per1 (v : Fin 6 → ℕ) (k : Fin 6) (hk : k = 1 ∨ k = 5) (h : ∀ i, v (i + k) = v i) :
    ∀ i, v i = v 0 := by
  simp only [six, true_and] at h ⊢
  rcases hk with rfl | rfl <;> simp only [Fin.isValue, Fin.reduceAdd] at h <;> omega

lemma per2 (v : Fin 6 → ℕ) (k : Fin 6) (hk : k = 2 ∨ k = 4) :
    (∀ i, v (i + k) = v i) ↔ (v 2 = v 0 ∧ v 4 = v 0 ∧ v 3 = v 1 ∧ v 5 = v 1) := by
  simp only [six]
  rcases hk with rfl | rfl <;> simp only [Fin.isValue, Fin.reduceAdd] <;>
    constructor <;> intro h <;> omega

lemma per3 (v : Fin 6 → ℕ) :
    (∀ i, v (i + 3) = v i) ↔ (v 3 = v 0 ∧ v 4 = v 1 ∧ v 5 = v 2) := by
  simp only [six]
  simp only [Fin.isValue, Fin.reduceAdd]
  constructor <;> intro h <;> omega

lemma fix15 (n : ℕ) (hn : 1 ≤ n) (k : Fin 6) (hk : k = 1 ∨ k = 5) :
    fixCount n (Multiplicative.ofAdd k) = if 6 ∣ n then 1 else 0 := by
  rw [fix_eq]
  have key : ∀ v ∈ Q n, (∀ i, v (i + k) = v i) → ∀ i, 6 * v i = n := by
    intro v hv h i
    have hc := per1 v k hk h
    have hs := (mem_Q.1 hv).2
    rw [hc 1, hc 2, hc 3, hc 4, hc 5] at hs
    rw [hc i]; omega
  split_ifs with h6
  · obtain ⟨q, rfl⟩ := h6
    have hq : 0 < q := by omega
    rw [card_eq_one]
    have hm : (fun _ : Fin 6 => q) ∈ Q (6 * q) := by
      rw [mem_Q]; exact ⟨fun i => ⟨hq, by omega⟩, by ring⟩
    refine ⟨fun _ => q, ?_⟩
    ext v; simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hv, h⟩; funext i; have := key v hv h i; omega
    · rintro rfl; exact ⟨hm, fun i => rfl⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro v hv h
    exact h6 ⟨v 0, (key v hv h 0).symm⟩

lemma fix24 (n : ℕ) (k : Fin 6) (hk : k = 2 ∨ k = 4) :
    fixCount n (Multiplicative.ofAdd k) = if 3 ∣ n then n / 3 - 1 else 0 := by
  rw [fix_eq, filter_congr (fun v _ => per2 v k hk)]
  split_ifs with h3
  · rw [← Nat.card_Ico 1 (n / 3)]
    apply card_nbij' (fun v => v 0) (fun a => ![a, n / 3 - a, a, n / 3 - a, a, n / 3 - a])
    · intro v hv
      rw [mem_coe, mem_filter, mem_Q] at hv
      obtain ⟨⟨hp, hs⟩, h2, h4, h3', h5⟩ := hv
      have := hp 0; have := hp 1
      simp only [mem_coe, mem_Ico]; omega
    · intro x hx
      rw [mem_coe, mem_Ico] at hx
      rw [mem_coe, mem_filter, mem_Q]
      refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
      · fin_cases i <;> simp <;> omega
      · simp; omega
      · simp
    · intro v hv
      rw [mem_coe, mem_filter, mem_Q] at hv
      obtain ⟨⟨hp, hs⟩, h2, h4, h3', h5⟩ := hv
      have := hp 0; have := hp 1
      funext i; fin_cases i <;> simp <;> omega
    · intro x _; simp
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro v hv h
    rw [mem_Q] at hv
    exact h3 ⟨v 0 + v 1, by omega⟩

lemma card_filter_prod {α β : Type*} (A : Finset α) (B : Finset β) (P : α × β → Prop)
    [DecidablePred P] : ((A ×ˢ B).filter P).card = ∑ a ∈ A, (B.filter (fun b => P (a, b))).card := by
  rw [card_filter, sum_product]
  simp only [card_filter]

lemma SC (t : ℕ) : 2 * ∑ j ∈ range (t + 1), (j + 1) = (t + 1) * (t + 2) := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ, mul_add, ih]; ring

lemma SD (s : ℕ) : 3 * ∑ j ∈ range (s + 1), ((j + 1) * (j + 2)) = (s + 1) * (s + 2) * (s + 3) := by
  induction s with
  | zero => simp
  | succ s ih => rw [sum_range_succ, mul_add, ih]; ring

lemma SE (s : ℕ) : 4 * ∑ j ∈ range (s + 1), ((j + 1) * (j + 2) * (j + 3)) =
    (s + 1) * (s + 2) * (s + 3) * (s + 4) := by
  induction s with
  | zero => simp
  | succ s ih => rw [sum_range_succ, mul_add, ih]; ring

lemma SF (s : ℕ) : 5 * ∑ j ∈ range (s + 1), ((j + 1) * (j + 2) * (j + 3) * (j + 4)) =
    (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) := by
  induction s with
  | zero => simp
  | succ s ih => rw [sum_range_succ, mul_add, ih]; ring

lemma D2N (s t : ℕ) (ht : t ≤ s) :
    2 * ((range (s + 1) ×ˢ range (s + 1)).filter (fun p : ℕ × ℕ => p.1 + p.2 ≤ t)).card =
      (t + 1) * (t + 2) := by
  rw [card_filter_prod]
  have hc : ∀ b ∈ range (s + 1), ((range (s + 1)).filter (fun c => (b, c).1 + (b, c).2 ≤ t)).card =
      if b ≤ t then t - b + 1 else 0 := by
    intro b _
    split_ifs with hb
    · rw [show (range (s + 1)).filter (fun c => (b, c).1 + (b, c).2 ≤ t) = range (t - b + 1) by
        ext c; simp only [mem_filter, mem_range]; omega, card_range]
    · rw [card_eq_zero, filter_eq_empty_iff]; intro c _; simp only; omega
  rw [sum_congr rfl hc, ← sum_subset (s₁ := range (t + 1)) (fun b hb => by
      simp only [mem_range] at hb ⊢; omega) (fun b _ hb => by
      simp only [mem_range] at hb; rw [if_neg (by omega)])]
  rw [sum_congr rfl (fun b hb => by simp only [mem_range] at hb; rw [if_pos (by omega)])]
  have := sum_range_reflect (fun j => j + 1) (t + 1)
  simp only [show t + 1 - 1 = t by omega] at this
  rw [this]; exact SC t

lemma D3B (s t : ℕ) (ht : t ≤ s) :
    6 * ((range (s + 1) ×ˢ range (s + 1) ×ˢ range (s + 1)).filter
      (fun q : ℕ × ℕ × ℕ => q.1 + q.2.1 + q.2.2 ≤ t)).card = (t + 1) * (t + 2) * (t + 3) := by
  rw [card_filter_prod]
  have hc : ∀ a ∈ range (s + 1), 2 * ((range (s + 1) ×ˢ range (s + 1)).filter
      (fun q : ℕ × ℕ => (a, q).1 + (a, q).2.1 + (a, q).2.2 ≤ t)).card =
      if a ≤ t then (t - a + 1) * (t - a + 2) else 0 := by
    intro a ha
    split_ifs with h
    · rw [← D2N s (t - a) (by omega)]
      congr 2; apply filter_congr; intro q _; simp only; omega
    · rw [show ((range (s + 1) ×ˢ range (s + 1)).filter
          (fun q : ℕ × ℕ => (a, q).1 + (a, q).2.1 + (a, q).2.2 ≤ t)) = ∅ by
        rw [filter_eq_empty_iff]; intro q _; simp only; omega]; rfl
  rw [show 6 = 3 * 2 by rfl, mul_assoc, mul_sum, sum_congr rfl hc,
    ← sum_subset (s₁ := range (t + 1)) (fun b hb => by simp only [mem_range] at hb ⊢; omega)
      (fun b _ hb => by simp only [mem_range] at hb; rw [if_neg (by omega)])]
  rw [sum_congr rfl (fun b hb => by simp only [mem_range] at hb; rw [if_pos (by omega)])]
  have := sum_range_reflect (fun j => (j + 1) * (j + 2)) (t + 1)
  simp only [show t + 1 - 1 = t by omega] at this
  rw [this]; exact SD t

lemma D4B (s t : ℕ) (ht : t ≤ s) :
    24 * ((range (s + 1) ×ˢ range (s + 1) ×ˢ range (s + 1) ×ˢ range (s + 1)).filter
      (fun q : ℕ × ℕ × ℕ × ℕ => q.1 + q.2.1 + q.2.2.1 + q.2.2.2 ≤ t)).card =
      (t + 1) * (t + 2) * (t + 3) * (t + 4) := by
  rw [card_filter_prod]
  have hc : ∀ a ∈ range (s + 1), 6 * ((range (s + 1) ×ˢ range (s + 1) ×ˢ range (s + 1)).filter
      (fun q : ℕ × ℕ × ℕ => (a, q).1 + (a, q).2.1 + (a, q).2.2.1 + (a, q).2.2.2 ≤ t)).card =
      if a ≤ t then (t - a + 1) * (t - a + 2) * (t - a + 3) else 0 := by
    intro a ha
    split_ifs with h
    · rw [← D3B s (t - a) (by omega)]
      congr 2; apply filter_congr; intro q _; simp only; omega
    · rw [show ((range (s + 1) ×ˢ range (s + 1) ×ˢ range (s + 1)).filter
          (fun q : ℕ × ℕ × ℕ => (a, q).1 + (a, q).2.1 + (a, q).2.2.1 + (a, q).2.2.2 ≤ t)) = ∅ by
        rw [filter_eq_empty_iff]; intro q _; simp only; omega]; rfl
  rw [show 24 = 4 * 6 by rfl, mul_assoc, mul_sum, sum_congr rfl hc,
    ← sum_subset (s₁ := range (t + 1)) (fun b hb => by simp only [mem_range] at hb ⊢; omega)
      (fun b _ hb => by simp only [mem_range] at hb; rw [if_neg (by omega)])]
  rw [sum_congr rfl (fun b hb => by simp only [mem_range] at hb; rw [if_pos (by omega)])]
  have := sum_range_reflect (fun j => (j + 1) * (j + 2) * (j + 3)) (t + 1)
  simp only [show t + 1 - 1 = t by omega] at this
  rw [this]; exact SE t

def D5N (s : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (range (s + 1) ×ˢ range (s + 1) ×ˢ range (s + 1) ×ˢ range (s + 1) ×ˢ range (s + 1)).filter
    (fun t => t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 ≤ s)

lemma card_D5N (s : ℕ) : 120 * (D5N s).card = (s + 1) * (s + 2) * (s + 3) * (s + 4) * (s + 5) := by
  unfold D5N
  rw [card_filter_prod]
  have hc : ∀ a ∈ range (s + 1), 24 * ((range (s + 1) ×ˢ range (s + 1) ×ˢ range (s + 1) ×ˢ
      range (s + 1)).filter (fun q : ℕ × ℕ × ℕ × ℕ => (a, q).1 + (a, q).2.1 + (a, q).2.2.1 +
        (a, q).2.2.2.1 + (a, q).2.2.2.2 ≤ s)).card =
      (s - a + 1) * (s - a + 2) * (s - a + 3) * (s - a + 4) := by
    intro a ha
    simp only [mem_range] at ha
    rw [← D4B s (s - a) (by omega)]
    congr 2; apply filter_congr; intro q _; simp only; omega
  rw [show 120 = 5 * 24 by rfl, mul_assoc, mul_sum, sum_congr rfl hc]
  have := sum_range_reflect (fun j => (j + 1) * (j + 2) * (j + 3) * (j + 4)) (s + 1)
  simp only [show s + 1 - 1 = s by omega] at this
  rw [this]; exact SF s

lemma fix3 (n : ℕ) (hn : 6 ≤ n) :
    2 * fixCount n (Multiplicative.ofAdd 3) = if 2 ∣ n then (n / 2 - 1) * (n / 2 - 2) else 0 := by
  rw [fix_eq, filter_congr (fun v _ => per3 v)]
  split_ifs with h2
  · have hcard : ((Q n).filter (fun v => v 3 = v 0 ∧ v 4 = v 1 ∧ v 5 = v 2)).card =
        ((range (n + 1) ×ˢ range (n + 1)).filter (fun p : ℕ × ℕ => p.1 + p.2 ≤ n / 2 - 3)).card := by
      apply card_nbij' (fun v => (v 0 - 1, v 1 - 1))
        (fun p => ![p.1 + 1, p.2 + 1, n / 2 - 2 - p.1 - p.2, p.1 + 1, p.2 + 1, n / 2 - 2 - p.1 - p.2])
      · intro v hv
        rw [mem_coe, mem_filter, mem_Q] at hv
        obtain ⟨⟨hp, hs⟩, h3, h4, h5⟩ := hv
        have := hp 0; have := hp 1; have := hp 2
        simp only [mem_coe, mem_filter, mem_product, mem_range]; omega
      · intro x hx
        simp only [mem_coe, mem_filter, mem_product, mem_range] at hx
        rw [mem_coe, mem_filter, mem_Q]
        refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
        · fin_cases i <;> simp <;> omega
        · simp; omega
        · simp
      · intro v hv
        rw [mem_coe, mem_filter, mem_Q] at hv
        obtain ⟨⟨hp, hs⟩, h3, h4, h5⟩ := hv
        have := hp 0; have := hp 1; have := hp 2
        funext i; fin_cases i <;> simp <;> omega
      · intro x _; simp
    rw [hcard, D2N n (n / 2 - 3) (by omega)]
    obtain ⟨q, hq⟩ : ∃ q, n / 2 = q + 3 := ⟨n / 2 - 3, by omega⟩
    rw [hq, show q + 3 - 3 = q by omega, show q + 3 - 1 = q + 2 by omega,
      show q + 3 - 2 = q + 1 by omega]
    ring
  · rw [show ((Q n).filter (fun v => v 3 = v 0 ∧ v 4 = v 1 ∧ v 5 = v 2)) = ∅ by
      rw [filter_eq_empty_iff]
      intro v hv h
      rw [mem_Q] at hv
      exact h2 ⟨v 0 + v 1 + v 2, by omega⟩]
    rfl

open Classical in
lemma fix_zero_eq (n : ℕ) : fixCount n (Multiplicative.ofAdd 0) = (Q n).card := by
  unfold fixCount
  rw [Finset.filter_true_of_mem (fun x _ => (fix_iff 0 x).2 (fun i => by simp)),
    Finset.card_univ, Fintype.card_coe]

/-! ## Counting hexagons -/

def comp (n : ℕ) : Finset (Fin 6 → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (n + 1)).filter (fun v => (∀ i, 0 < v i) ∧ ∑ i, v i = n)

lemma mem_comp {n : ℕ} {v : Fin 6 → ℕ} :
    v ∈ comp n ↔ (∀ i, 0 < v i) ∧ v 0 + v 1 + v 2 + v 3 + v 4 + v 5 = n := by
  simp only [comp, mem_filter, Fintype.mem_piFinset, mem_range, Fin.sum_univ_six]
  constructor
  · exact fun h => h.2
  · intro h; refine ⟨fun i => ?_, h⟩
    have := h.1 0; have := h.1 1; have := h.1 2; have := h.1 3; have := h.1 4; have := h.1 5
    fin_cases i <;> simp <;> omega

lemma card_comp (n : ℕ) (hn : 6 ≤ n) : (comp n).card = (D5N (n - 6)).card := by
  apply card_nbij' (fun v => (v 0 - 1, v 1 - 1, v 2 - 1, v 3 - 1, v 4 - 1))
    (fun t => ![t.1 + 1, t.2.1 + 1, t.2.2.1 + 1, t.2.2.2.1 + 1, t.2.2.2.2 + 1,
      n - 5 - t.1 - t.2.1 - t.2.2.1 - t.2.2.2.1 - t.2.2.2.2])
  · intro v hv
    rw [mem_coe, mem_comp] at hv
    have := hv.1 0; have := hv.1 1; have := hv.1 2; have := hv.1 3; have := hv.1 4; have := hv.1 5
    simp only [mem_coe, D5N, mem_filter, mem_product, mem_range]; omega
  · intro t ht
    simp only [mem_coe, D5N, mem_filter, mem_product, mem_range] at ht
    rw [mem_coe, mem_comp]
    refine ⟨fun i => ?_, by simp; omega⟩
    fin_cases i <;> simp <;> omega
  · intro v hv
    rw [mem_coe, mem_comp] at hv
    have := hv.1 0; have := hv.1 1; have := hv.1 2; have := hv.1 3; have := hv.1 4; have := hv.1 5
    funext i; fin_cases i <;> simp <;> omega
  · intro t _; simp

def E (n : ℕ) (k : Fin 6) : Finset (Fin 6 → ℕ) := (comp n).filter (fun v => n ≤ 2 * v k)

lemma card_E0 (n : ℕ) :
    120 * (E n 0).card = (n / 2) * (n / 2 - 1) * (n / 2 - 2) * (n / 2 - 3) * (n / 2 - 4) := by
  rcases Nat.lt_or_ge (n / 2) 5 with h | h
  · rw [show (E n 0).card = 0 by
      rw [card_eq_zero, E, filter_eq_empty_iff]
      intro v hv h'
      rw [mem_comp] at hv
      have := hv.1 1; have := hv.1 2; have := hv.1 3; have := hv.1 4; have := hv.1 5; omega]
    interval_cases (n / 2) <;> rfl
  · rw [show (E n 0).card = (D5N (n / 2 - 5)).card by
      apply card_nbij' (fun v => (v 1 - 1, v 2 - 1, v 3 - 1, v 4 - 1, v 5 - 1))
        (fun t => ![n - 5 - t.1 - t.2.1 - t.2.2.1 - t.2.2.2.1 - t.2.2.2.2, t.1 + 1, t.2.1 + 1,
          t.2.2.1 + 1, t.2.2.2.1 + 1, t.2.2.2.2 + 1])
      · intro v hv
        simp only [mem_coe, E, mem_filter, mem_comp] at hv
        have := hv.1.1 0; have := hv.1.1 1; have := hv.1.1 2; have := hv.1.1 3; have := hv.1.1 4
        have := hv.1.1 5
        simp only [mem_coe, D5N, mem_filter, mem_product, mem_range]; omega
      · intro t ht
        simp only [mem_coe, D5N, mem_filter, mem_product, mem_range] at ht
        simp only [mem_coe, E, mem_filter, mem_comp]
        refine ⟨⟨fun i => ?_, by simp; omega⟩, by simp; omega⟩
        fin_cases i <;> simp <;> omega
      · intro v hv
        simp only [mem_coe, E, mem_filter, mem_comp] at hv
        have := hv.1.1 0; have := hv.1.1 1; have := hv.1.1 2; have := hv.1.1 3; have := hv.1.1 4
        have := hv.1.1 5
        funext i; fin_cases i <;> simp <;> omega
      · intro t _; simp]
    rw [card_D5N]
    obtain ⟨m, hm⟩ : ∃ m, n / 2 = m + 5 := ⟨n / 2 - 5, by omega⟩
    rw [hm, show m + 5 - 5 = m by omega, show m + 5 - 1 = m + 4 by omega,
      show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega,
      show m + 5 - 4 = m + 1 by omega]
    ring

lemma rot_comp {n : ℕ} (k : Fin 6) {v : Fin 6 → ℕ} (hv : v ∈ comp n) :
    (fun i => v (i + k)) ∈ comp n := by
  simp only [comp, Finset.mem_filter, Fintype.mem_piFinset] at hv ⊢
  refine ⟨fun i => hv.1 _, fun i => hv.2.1 _, ?_⟩
  rw [← hv.2.2]; exact Equiv.sum_comp (Equiv.addRight k) v

lemma card_Ek (n : ℕ) (k : Fin 6) : (E n k).card = (E n 0).card := by
  apply card_nbij' (fun v => fun i => v (i + k)) (fun v => fun i => v (i - k))
  · intro v hv
    simp only [mem_coe, E, mem_filter] at hv ⊢
    exact ⟨rot_comp k hv.1, by simpa using hv.2⟩
  · intro v hv
    simp only [mem_coe, E, mem_filter] at hv ⊢
    exact ⟨by simpa [sub_eq_add_neg] using rot_comp (-k) hv.1, by simpa using hv.2⟩
  · intro v _; funext i; simp
  · intro v _; funext i; simp

/-- at most one side can be `≥ n / 2`. -/
lemma two_big {n : ℕ} {v : Fin 6 → ℕ} (hv : v ∈ comp n) {i j : Fin 6} (hij : i ≠ j)
    (hi : n ≤ 2 * v i) (hj : n ≤ 2 * v j) : False := by
  rw [mem_comp] at hv
  have := hv.1 0; have := hv.1 1; have := hv.1 2; have := hv.1 3; have := hv.1 4; have := hv.1 5
  fin_cases i <;> fin_cases j <;> simp at hij hi hj <;> omega

lemma split (n : ℕ) : (comp n).card = (Q n).card + 6 * (E n 0).card := by
  have hQ : (comp n).filter (fun v => ∀ i, ¬ n ≤ 2 * v i) = Q n := by
    ext v; simp only [mem_filter, mem_comp, mem_Q, not_le]
    constructor
    · rintro ⟨⟨h, hs⟩, h'⟩; exact ⟨fun i => ⟨h i, h' i⟩, hs⟩
    · rintro ⟨h, hs⟩; exact ⟨⟨fun i => (h i).1, hs⟩, fun i => (h i).2⟩
  have hU : (comp n).filter (fun v => ¬ ∀ i, ¬ n ≤ 2 * v i) =
      (univ : Finset (Fin 6)).biUnion (fun k => E n k) := by
    ext v; simp only [mem_filter, mem_biUnion, mem_univ, true_and, E, not_forall, not_not]
    constructor
    · rintro ⟨hv, k, hk⟩; exact ⟨k, hv, hk⟩
    · rintro ⟨k, hv, hk⟩; exact ⟨hv, k, hk⟩
  have hd : ((univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint (fun k => E n k) := by
    intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro v hvi hvj
    simp only [E, mem_filter] at hvi hvj
    exact two_big hvi.1 hij hvi.2 hvj.2
  have s0 := card_filter_add_card_filter_not (s := comp n) (fun v => ∀ i, ¬ n ≤ 2 * v i)
  rw [hQ, hU, card_biUnion hd] at s0
  simp only [card_Ek n] at s0
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at s0
  omega

open Classical in
lemma burnside (n : ℕ) (hn : 6 ≤ n) : Fintype.card (MulAction.orbitRel.Quotient G (X n)) * 6 =
    (Q n).card + 2 * (if 6 ∣ n then 1 else 0) + 2 * (if 3 ∣ n then n / 3 - 1 else 0) +
      fixCount n (Multiplicative.ofAdd 3) := by
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (X n)
  have hG : Fintype.card G = 6 := by simp
  have hfix : ∀ g : G, Fintype.card (MulAction.fixedBy (X n) g) = fixCount n g := by
    intro g
    unfold fixCount
    rw [← Fintype.card_subtype]; rfl
  have hsum : (∑ g : G, fixCount n g) = ∑ k : Fin 6, fixCount n (Multiplicative.ofAdd k) :=
    (Fintype.sum_equiv Multiplicative.ofAdd _ _ (fun _ => rfl)).symm
  rw [hG] at hb
  simp only [hfix] at hb
  rw [hsum, Fin.sum_univ_six, fix_zero_eq, fix15 n (by omega) 1 (Or.inl rfl),
    fix24 n 2 (Or.inl rfl), fix24 n 4 (Or.inr rfl), fix15 n (by omega) 5 (Or.inr rfl)] at hb
  change _ = Fintype.card (MulAction.orbitRel.Quotient G (X n)) * 6 at hb
  omega

lemma a_small (N : ℕ) (hN : N < 6) : a N = 0 := by
  have : Q N = ∅ := by
    rw [Q, filter_eq_empty_iff]
    intro v _ hv
    rw [Fin.sum_univ_six] at hv
    have := (hv.1 0).1; have := (hv.1 1).1; have := (hv.1 2).1; have := (hv.1 3).1
    have := (hv.1 4).1; have := (hv.1 5).1
    omega
  unfold a; rw [this]; simp

/-- the closed form, over `ℚ`. -/
noncomputable def F (N : ℕ) : ℚ :=
  if N < 6 then 0 else
    ((((N : ℚ) - 1) * (N - 2) * (N - 3) * (N - 4) * (N - 5)
      - 6 * (((N / 2 : ℕ) : ℚ) * ((N / 2 : ℕ) - 1) * ((N / 2 : ℕ) - 2) * ((N / 2 : ℕ) - 3) *
        ((N / 2 : ℕ) - 4))) / 120
      + 2 * (if 6 ∣ N then 1 else 0) + 2 * (if 3 ∣ N then (N : ℚ) / 3 - 1 else 0)
      + (if 2 ∣ N then ((N : ℚ) / 2 - 1) * ((N : ℚ) / 2 - 2) / 2 else 0)) / 6

lemma a_eq_F (N : ℕ) : (a N : ℚ) = F N := by
  unfold F
  by_cases h : N < 6
  · rw [if_pos h, a_small N h]; simp
  · rw [if_neg h]
    have hN : 6 ≤ N := by omega
    have hb := burnside N hN
    rw [← a_eq] at hb
    have hb' : ((a N * 6 : ℕ) : ℚ) = (((Q N).card + 2 * (if 6 ∣ N then 1 else 0) +
        2 * (if 3 ∣ N then N / 3 - 1 else 0) + fixCount N (Multiplicative.ofAdd 3) : ℕ) : ℚ) := by
      rw [hb]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hb'
    have hs := split N
    have hs' : ((comp N).card : ℚ) = (Q N).card + 6 * (E N 0).card := by exact_mod_cast hs
    have hc : 120 * ((comp N).card : ℚ) = ((N : ℚ) - 1) * (N - 2) * (N - 3) * (N - 4) * (N - 5) := by
      have h5 := card_D5N (N - 6)
      rw [← card_comp N hN, show N - 6 + 1 = N - 5 by omega, show N - 6 + 2 = N - 4 by omega,
        show N - 6 + 3 = N - 3 by omega, show N - 6 + 4 = N - 2 by omega,
        show N - 6 + 5 = N - 1 by omega] at h5
      have h5' : ((120 * (comp N).card : ℕ) : ℚ) =
          (((N - 5) * (N - 4) * (N - 3) * (N - 2) * (N - 1) : ℕ) : ℚ) := by rw [h5]
      push_cast [Nat.cast_sub (show 5 ≤ N by omega), Nat.cast_sub (show 4 ≤ N by omega),
        Nat.cast_sub (show 3 ≤ N by omega), Nat.cast_sub (show 2 ≤ N by omega),
        Nat.cast_sub (show 1 ≤ N by omega)] at h5'
      linear_combination h5'
    have hE : 120 * ((E N 0).card : ℚ) = ((N / 2 : ℕ) : ℚ) * ((N / 2 : ℕ) - 1) * ((N / 2 : ℕ) - 2) *
        ((N / 2 : ℕ) - 3) * ((N / 2 : ℕ) - 4) := by
      have h0 := card_E0 N
      have h0' : ((120 * (E N 0).card : ℕ) : ℚ) =
          (((N / 2) * (N / 2 - 1) * (N / 2 - 2) * (N / 2 - 3) * (N / 2 - 4) : ℕ) : ℚ) := by rw [h0]
      rw [show (120 : ℚ) * ((E N 0).card : ℚ) = ((120 * (E N 0).card : ℕ) : ℚ) by push_cast; ring, h0']
      rcases Nat.lt_or_ge (N / 2) 5 with hm | hm
      · interval_cases (N / 2) <;> norm_num
      · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
          Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        simp
    have hI1 : ((if 6 ∣ N then 1 else 0 : ℕ) : ℚ) = if 6 ∣ N then 1 else 0 := by
      split_ifs <;> simp
    have hI2 : ((if 3 ∣ N then N / 3 - 1 else 0 : ℕ) : ℚ) = if 3 ∣ N then (N : ℚ) / 3 - 1 else 0 := by
      split_ifs with h3
      · obtain ⟨q, rfl⟩ := h3
        rw [show 3 * q / 3 = q by omega, Nat.cast_sub (by omega)]
        push_cast; ring
      · simp
    have hI3 : (fixCount N (Multiplicative.ofAdd 3) : ℚ) =
        if 2 ∣ N then ((N : ℚ) / 2 - 1) * ((N : ℚ) / 2 - 2) / 2 else 0 := by
      have h3 := fix3 N hN
      split_ifs at h3 ⊢ with h2
      · obtain ⟨q, rfl⟩ := h2
        rw [show 2 * q / 2 = q by omega] at h3
        have h3' : ((2 * fixCount (2 * q) (Multiplicative.ofAdd 3) : ℕ) : ℚ) =
            (((q - 1) * (q - 2) : ℕ) : ℚ) := by rw [h3]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h3'
        push_cast at h3' ⊢
        linear_combination h3' / 2
      · have : fixCount N (Multiplicative.ofAdd 3) = 0 := by omega
        rw [this]; simp
    linear_combination (hb' + 2 * hI1 + 2 * hI2 + hI3 + hc / 120 - hE / 20 - hs') / 6

lemma F_val (p c : ℕ) (hc : 6 ≤ c) : F (6 * p + c) =
    (((((6 * p + c : ℕ) : ℚ) - 1) * ((6 * p + c : ℕ) - 2) * ((6 * p + c : ℕ) - 3) *
        ((6 * p + c : ℕ) - 4) * ((6 * p + c : ℕ) - 5)
      - 6 * (((3 * p + c / 2 : ℕ) : ℚ) * ((3 * p + c / 2 : ℕ) - 1) * ((3 * p + c / 2 : ℕ) - 2) *
        ((3 * p + c / 2 : ℕ) - 3) * ((3 * p + c / 2 : ℕ) - 4))) / 120
      + 2 * (if 6 ∣ 6 * p + c then 1 else 0)
      + 2 * (if 3 ∣ 6 * p + c then ((6 * p + c : ℕ) : ℚ) / 3 - 1 else 0)
      + (if 2 ∣ 6 * p + c then (((6 * p + c : ℕ) : ℚ) / 2 - 1) * (((6 * p + c : ℕ) : ℚ) / 2 - 2) / 2
        else 0)) / 6 := by
  unfold F
  rw [if_neg (by omega), show (6 * p + c) / 2 = 3 * p + c / 2 by omega]

lemma F0 : F 0 = 0 := by norm_num [F]
lemma F1 : F 1 = 0 := by norm_num [F]
lemma F2 : F 2 = 0 := by norm_num [F]
lemma F3 : F 3 = 0 := by norm_num [F]
lemma F4 : F 4 = 0 := by norm_num [F]
lemma F5 : F 5 = 0 := by norm_num [F]
lemma F6 : F 6 = 1 := by norm_num [F]
lemma F7 : F 7 = 1 := by norm_num [F]
lemma F8 : F 8 = 4 := by norm_num [F]
lemma F9 : F 9 = 10 := by norm_num [F]
lemma F10 : F 10 = 21 := by norm_num [F]
lemma F11 : F 11 = 41 := by norm_num [F]
lemma F12 : F 12 = 74 := by norm_num [F]
lemma F13 : F 13 = 126 := by norm_num [F]
lemma F14 : F 14 = 196 := by norm_num [F]
lemma F15 : F 15 = 314 := by norm_num [F]
lemma F16 : F 16 = 448 := by norm_num [F]
lemma F17 : F 17 = 672 := by norm_num [F]
lemma F18 : F 18 = 912 := by norm_num [F]
lemma F19 : F 19 = 1302 := by norm_num [F]
lemma F20 : F 20 = 1692 := by norm_num [F]
lemma F21 : F 21 = 2334 := by norm_num [F]
lemma F22 : F 22 = 2937 := by norm_num [F]

lemma d2 (p k : ℕ) : (2 ∣ 6 * p + k) ↔ 2 ∣ k := by
  rw [Nat.add_comm, ← Nat.dvd_add_iff_left (show 2 ∣ 6 * p from ⟨3 * p, by ring⟩)]

lemma d3 (p k : ℕ) : (3 ∣ 6 * p + k) ↔ 3 ∣ k := by
  rw [Nat.add_comm, ← Nat.dvd_add_iff_left (show 3 ∣ 6 * p from ⟨2 * p, by ring⟩)]

lemma d6 (p k : ℕ) : (6 ∣ 6 * p + k) ↔ 6 ∣ k := by
  rw [Nat.add_comm, ← Nat.dvd_add_iff_left (show 6 ∣ 6 * p from ⟨p, by ring⟩)]

lemma rec23 (p : ℕ) : F (6 * p + 23) - 4 * F (6 * p + 21) - F (6 * p + 20) + 6 * F (6 * p + 19) + 4 * F (6 * p + 18) - 5 * F (6 * p + 17) - 6 * F (6 * p + 16) + 5 * F (6 * p + 15) + 5 * F (6 * p + 14) - 6 * F (6 * p + 13) - 5 * F (6 * p + 12) + 4 * F (6 * p + 11) + 6 * F (6 * p + 10) - F (6 * p + 9) - 4 * F (6 * p + 8) + F (6 * p + 6) = 0 := by
  rw [F_val p 23 (by norm_num), F_val p 21 (by norm_num), F_val p 20 (by norm_num), F_val p 19 (by norm_num), F_val p 18 (by norm_num), F_val p 17 (by norm_num), F_val p 16 (by norm_num), F_val p 15 (by norm_num), F_val p 14 (by norm_num), F_val p 13 (by norm_num), F_val p 12 (by norm_num), F_val p 11 (by norm_num), F_val p 10 (by norm_num), F_val p 9 (by norm_num), F_val p 8 (by norm_num), F_val p 6 (by norm_num)]
  simp only [d2, d3, d6, Nat.reduceDiv]
  push_cast
  ring

lemma rec24 (p : ℕ) : F (6 * p + 24) - 4 * F (6 * p + 22) - F (6 * p + 21) + 6 * F (6 * p + 20) + 4 * F (6 * p + 19) - 5 * F (6 * p + 18) - 6 * F (6 * p + 17) + 5 * F (6 * p + 16) + 5 * F (6 * p + 15) - 6 * F (6 * p + 14) - 5 * F (6 * p + 13) + 4 * F (6 * p + 12) + 6 * F (6 * p + 11) - F (6 * p + 10) - 4 * F (6 * p + 9) + F (6 * p + 7) = 0 := by
  rw [F_val p 24 (by norm_num), F_val p 22 (by norm_num), F_val p 21 (by norm_num), F_val p 20 (by norm_num), F_val p 19 (by norm_num), F_val p 18 (by norm_num), F_val p 17 (by norm_num), F_val p 16 (by norm_num), F_val p 15 (by norm_num), F_val p 14 (by norm_num), F_val p 13 (by norm_num), F_val p 12 (by norm_num), F_val p 11 (by norm_num), F_val p 10 (by norm_num), F_val p 9 (by norm_num), F_val p 7 (by norm_num)]
  simp only [d2, d3, d6, Nat.reduceDiv]
  push_cast
  ring

lemma rec25 (p : ℕ) : F (6 * p + 25) - 4 * F (6 * p + 23) - F (6 * p + 22) + 6 * F (6 * p + 21) + 4 * F (6 * p + 20) - 5 * F (6 * p + 19) - 6 * F (6 * p + 18) + 5 * F (6 * p + 17) + 5 * F (6 * p + 16) - 6 * F (6 * p + 15) - 5 * F (6 * p + 14) + 4 * F (6 * p + 13) + 6 * F (6 * p + 12) - F (6 * p + 11) - 4 * F (6 * p + 10) + F (6 * p + 8) = 0 := by
  rw [F_val p 25 (by norm_num), F_val p 23 (by norm_num), F_val p 22 (by norm_num), F_val p 21 (by norm_num), F_val p 20 (by norm_num), F_val p 19 (by norm_num), F_val p 18 (by norm_num), F_val p 17 (by norm_num), F_val p 16 (by norm_num), F_val p 15 (by norm_num), F_val p 14 (by norm_num), F_val p 13 (by norm_num), F_val p 12 (by norm_num), F_val p 11 (by norm_num), F_val p 10 (by norm_num), F_val p 8 (by norm_num)]
  simp only [d2, d3, d6, Nat.reduceDiv]
  push_cast
  ring

lemma rec26 (p : ℕ) : F (6 * p + 26) - 4 * F (6 * p + 24) - F (6 * p + 23) + 6 * F (6 * p + 22) + 4 * F (6 * p + 21) - 5 * F (6 * p + 20) - 6 * F (6 * p + 19) + 5 * F (6 * p + 18) + 5 * F (6 * p + 17) - 6 * F (6 * p + 16) - 5 * F (6 * p + 15) + 4 * F (6 * p + 14) + 6 * F (6 * p + 13) - F (6 * p + 12) - 4 * F (6 * p + 11) + F (6 * p + 9) = 0 := by
  rw [F_val p 26 (by norm_num), F_val p 24 (by norm_num), F_val p 23 (by norm_num), F_val p 22 (by norm_num), F_val p 21 (by norm_num), F_val p 20 (by norm_num), F_val p 19 (by norm_num), F_val p 18 (by norm_num), F_val p 17 (by norm_num), F_val p 16 (by norm_num), F_val p 15 (by norm_num), F_val p 14 (by norm_num), F_val p 13 (by norm_num), F_val p 12 (by norm_num), F_val p 11 (by norm_num), F_val p 9 (by norm_num)]
  simp only [d2, d3, d6, Nat.reduceDiv]
  push_cast
  ring

lemma rec27 (p : ℕ) : F (6 * p + 27) - 4 * F (6 * p + 25) - F (6 * p + 24) + 6 * F (6 * p + 23) + 4 * F (6 * p + 22) - 5 * F (6 * p + 21) - 6 * F (6 * p + 20) + 5 * F (6 * p + 19) + 5 * F (6 * p + 18) - 6 * F (6 * p + 17) - 5 * F (6 * p + 16) + 4 * F (6 * p + 15) + 6 * F (6 * p + 14) - F (6 * p + 13) - 4 * F (6 * p + 12) + F (6 * p + 10) = 0 := by
  rw [F_val p 27 (by norm_num), F_val p 25 (by norm_num), F_val p 24 (by norm_num), F_val p 23 (by norm_num), F_val p 22 (by norm_num), F_val p 21 (by norm_num), F_val p 20 (by norm_num), F_val p 19 (by norm_num), F_val p 18 (by norm_num), F_val p 17 (by norm_num), F_val p 16 (by norm_num), F_val p 15 (by norm_num), F_val p 14 (by norm_num), F_val p 13 (by norm_num), F_val p 12 (by norm_num), F_val p 10 (by norm_num)]
  simp only [d2, d3, d6, Nat.reduceDiv]
  push_cast
  ring

lemma rec28 (p : ℕ) : F (6 * p + 28) - 4 * F (6 * p + 26) - F (6 * p + 25) + 6 * F (6 * p + 24) + 4 * F (6 * p + 23) - 5 * F (6 * p + 22) - 6 * F (6 * p + 21) + 5 * F (6 * p + 20) + 5 * F (6 * p + 19) - 6 * F (6 * p + 18) - 5 * F (6 * p + 17) + 4 * F (6 * p + 16) + 6 * F (6 * p + 15) - F (6 * p + 14) - 4 * F (6 * p + 13) + F (6 * p + 11) = 0 := by
  rw [F_val p 28 (by norm_num), F_val p 26 (by norm_num), F_val p 25 (by norm_num), F_val p 24 (by norm_num), F_val p 23 (by norm_num), F_val p 22 (by norm_num), F_val p 21 (by norm_num), F_val p 20 (by norm_num), F_val p 19 (by norm_num), F_val p 18 (by norm_num), F_val p 17 (by norm_num), F_val p 16 (by norm_num), F_val p 15 (by norm_num), F_val p 14 (by norm_num), F_val p 13 (by norm_num), F_val p 11 (by norm_num)]
  simp only [d2, d3, d6, Nat.reduceDiv]
  push_cast
  ring

lemma rec_all (m : ℕ) (hm : 23 ≤ m) : F (m) - 4 * F (m - 2) - F (m - 3) + 6 * F (m - 4) + 4 * F (m - 5) - 5 * F (m - 6) - 6 * F (m - 7) + 5 * F (m - 8) + 5 * F (m - 9) - 6 * F (m - 10) - 5 * F (m - 11) + 4 * F (m - 12) + 6 * F (m - 13) - F (m - 14) - 4 * F (m - 15) + F (m - 17) = 0 := by
  obtain ⟨p, c, hc1, hc2, rfl⟩ : ∃ p c, 23 ≤ c ∧ c < 29 ∧ m = 6 * p + c :=
    ⟨(m - 23) / 6, (m - 23) % 6 + 23, by omega, by omega, by omega⟩
  interval_cases c
  · rw [show 6 * p + 23 - 2 = 6 * p + 21 by omega, show 6 * p + 23 - 3 = 6 * p + 20 by omega, show 6 * p + 23 - 4 = 6 * p + 19 by omega, show 6 * p + 23 - 5 = 6 * p + 18 by omega, show 6 * p + 23 - 6 = 6 * p + 17 by omega, show 6 * p + 23 - 7 = 6 * p + 16 by omega, show 6 * p + 23 - 8 = 6 * p + 15 by omega, show 6 * p + 23 - 9 = 6 * p + 14 by omega, show 6 * p + 23 - 10 = 6 * p + 13 by omega, show 6 * p + 23 - 11 = 6 * p + 12 by omega, show 6 * p + 23 - 12 = 6 * p + 11 by omega, show 6 * p + 23 - 13 = 6 * p + 10 by omega, show 6 * p + 23 - 14 = 6 * p + 9 by omega, show 6 * p + 23 - 15 = 6 * p + 8 by omega, show 6 * p + 23 - 17 = 6 * p + 6 by omega]
    linear_combination rec23 p
  · rw [show 6 * p + 24 - 2 = 6 * p + 22 by omega, show 6 * p + 24 - 3 = 6 * p + 21 by omega, show 6 * p + 24 - 4 = 6 * p + 20 by omega, show 6 * p + 24 - 5 = 6 * p + 19 by omega, show 6 * p + 24 - 6 = 6 * p + 18 by omega, show 6 * p + 24 - 7 = 6 * p + 17 by omega, show 6 * p + 24 - 8 = 6 * p + 16 by omega, show 6 * p + 24 - 9 = 6 * p + 15 by omega, show 6 * p + 24 - 10 = 6 * p + 14 by omega, show 6 * p + 24 - 11 = 6 * p + 13 by omega, show 6 * p + 24 - 12 = 6 * p + 12 by omega, show 6 * p + 24 - 13 = 6 * p + 11 by omega, show 6 * p + 24 - 14 = 6 * p + 10 by omega, show 6 * p + 24 - 15 = 6 * p + 9 by omega, show 6 * p + 24 - 17 = 6 * p + 7 by omega]
    linear_combination rec24 p
  · rw [show 6 * p + 25 - 2 = 6 * p + 23 by omega, show 6 * p + 25 - 3 = 6 * p + 22 by omega, show 6 * p + 25 - 4 = 6 * p + 21 by omega, show 6 * p + 25 - 5 = 6 * p + 20 by omega, show 6 * p + 25 - 6 = 6 * p + 19 by omega, show 6 * p + 25 - 7 = 6 * p + 18 by omega, show 6 * p + 25 - 8 = 6 * p + 17 by omega, show 6 * p + 25 - 9 = 6 * p + 16 by omega, show 6 * p + 25 - 10 = 6 * p + 15 by omega, show 6 * p + 25 - 11 = 6 * p + 14 by omega, show 6 * p + 25 - 12 = 6 * p + 13 by omega, show 6 * p + 25 - 13 = 6 * p + 12 by omega, show 6 * p + 25 - 14 = 6 * p + 11 by omega, show 6 * p + 25 - 15 = 6 * p + 10 by omega, show 6 * p + 25 - 17 = 6 * p + 8 by omega]
    linear_combination rec25 p
  · rw [show 6 * p + 26 - 2 = 6 * p + 24 by omega, show 6 * p + 26 - 3 = 6 * p + 23 by omega, show 6 * p + 26 - 4 = 6 * p + 22 by omega, show 6 * p + 26 - 5 = 6 * p + 21 by omega, show 6 * p + 26 - 6 = 6 * p + 20 by omega, show 6 * p + 26 - 7 = 6 * p + 19 by omega, show 6 * p + 26 - 8 = 6 * p + 18 by omega, show 6 * p + 26 - 9 = 6 * p + 17 by omega, show 6 * p + 26 - 10 = 6 * p + 16 by omega, show 6 * p + 26 - 11 = 6 * p + 15 by omega, show 6 * p + 26 - 12 = 6 * p + 14 by omega, show 6 * p + 26 - 13 = 6 * p + 13 by omega, show 6 * p + 26 - 14 = 6 * p + 12 by omega, show 6 * p + 26 - 15 = 6 * p + 11 by omega, show 6 * p + 26 - 17 = 6 * p + 9 by omega]
    linear_combination rec26 p
  · rw [show 6 * p + 27 - 2 = 6 * p + 25 by omega, show 6 * p + 27 - 3 = 6 * p + 24 by omega, show 6 * p + 27 - 4 = 6 * p + 23 by omega, show 6 * p + 27 - 5 = 6 * p + 22 by omega, show 6 * p + 27 - 6 = 6 * p + 21 by omega, show 6 * p + 27 - 7 = 6 * p + 20 by omega, show 6 * p + 27 - 8 = 6 * p + 19 by omega, show 6 * p + 27 - 9 = 6 * p + 18 by omega, show 6 * p + 27 - 10 = 6 * p + 17 by omega, show 6 * p + 27 - 11 = 6 * p + 16 by omega, show 6 * p + 27 - 12 = 6 * p + 15 by omega, show 6 * p + 27 - 13 = 6 * p + 14 by omega, show 6 * p + 27 - 14 = 6 * p + 13 by omega, show 6 * p + 27 - 15 = 6 * p + 12 by omega, show 6 * p + 27 - 17 = 6 * p + 10 by omega]
    linear_combination rec27 p
  · rw [show 6 * p + 28 - 2 = 6 * p + 26 by omega, show 6 * p + 28 - 3 = 6 * p + 25 by omega, show 6 * p + 28 - 4 = 6 * p + 24 by omega, show 6 * p + 28 - 5 = 6 * p + 23 by omega, show 6 * p + 28 - 6 = 6 * p + 22 by omega, show 6 * p + 28 - 7 = 6 * p + 21 by omega, show 6 * p + 28 - 8 = 6 * p + 20 by omega, show 6 * p + 28 - 9 = 6 * p + 19 by omega, show 6 * p + 28 - 10 = 6 * p + 18 by omega, show 6 * p + 28 - 11 = 6 * p + 17 by omega, show 6 * p + 28 - 12 = 6 * p + 16 by omega, show 6 * p + 28 - 13 = 6 * p + 15 by omega, show 6 * p + 28 - 14 = 6 * p + 14 by omega, show 6 * p + 28 - 15 = 6 * p + 13 by omega, show 6 * p + 28 - 17 = 6 * p + 11 by omega]
    linear_combination rec28 p

end OMA.P293823

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a293823.main := by
  have hA : (PowerSeries.mk fun n => (OMA.S_oeis_a293823.a n : ℚ)) = PowerSeries.mk OMA.P293823.F := by
    ext n; simp [OMA.P293823.a_eq_F]
  rw [hA]
  have hD : ((1 - X) ^ 6 * (1 + X) ^ 5 * (1 - X + X ^ 2) * (1 + X + X ^ 2) ^ 2 : PowerSeries ℚ) =
      1 - C (4 : ℚ) * X ^ 2 - X ^ 3 + C (6 : ℚ) * X ^ 4 + C (4 : ℚ) * X ^ 5 - C (5 : ℚ) * X ^ 6 - C (6 : ℚ) * X ^ 7 + C (5 : ℚ) * X ^ 8 + C (5 : ℚ) * X ^ 9 - C (6 : ℚ) * X ^ 10 - C (5 : ℚ) * X ^ 11 + C (4 : ℚ) * X ^ 12 + C (6 : ℚ) * X ^ 13 - X ^ 14 - C (4 : ℚ) * X ^ 15 + X ^ 17 := by
    simp only [map_ofNat]; ring
  have hN : (X ^ 6 * (1 + X + 5 * X ^ 3 + 10 * X ^ 4 + 7 * X ^ 5 + 3 * X ^ 6 + 6 * X ^ 7 + 4 * X ^ 8 +
        2 * X ^ 9) : PowerSeries ℚ) =
      X ^ 6 + X ^ 7 + C (5 : ℚ) * X ^ 9 + C (10 : ℚ) * X ^ 10 + C (7 : ℚ) * X ^ 11 + C (3 : ℚ) * X ^ 12 +
        C (6 : ℚ) * X ^ 13 + C (4 : ℚ) * X ^ 14 + C (2 : ℚ) * X ^ 15 := by
    simp only [map_ofNat]; ring
  rw [hD, hN]
  ext m
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mk, mul_left_comm _ (C _),
    coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_C]
  rcases Nat.lt_or_ge m 23 with hm | hm
  · interval_cases m <;> norm_num [OMA.P293823.F0, OMA.P293823.F1, OMA.P293823.F2, OMA.P293823.F3, OMA.P293823.F4, OMA.P293823.F5, OMA.P293823.F6, OMA.P293823.F7, OMA.P293823.F8, OMA.P293823.F9, OMA.P293823.F10, OMA.P293823.F11, OMA.P293823.F12, OMA.P293823.F13, OMA.P293823.F14, OMA.P293823.F15, OMA.P293823.F16, OMA.P293823.F17, OMA.P293823.F18, OMA.P293823.F19, OMA.P293823.F20, OMA.P293823.F21, OMA.P293823.F22]
  · simp only [if_pos (show 2 ≤ m by omega), if_pos (show 3 ≤ m by omega), if_pos (show 4 ≤ m by omega), if_pos (show 5 ≤ m by omega), if_pos (show 6 ≤ m by omega), if_pos (show 7 ≤ m by omega), if_pos (show 8 ≤ m by omega), if_pos (show 9 ≤ m by omega), if_pos (show 10 ≤ m by omega), if_pos (show 11 ≤ m by omega), if_pos (show 12 ≤ m by omega), if_pos (show 13 ≤ m by omega), if_pos (show 14 ≤ m by omega), if_pos (show 15 ≤ m by omega), if_pos (show 17 ≤ m by omega)]
    simp only [if_neg (show ¬ (m = 6) by omega), if_neg (show ¬ (m = 7) by omega), if_neg (show ¬ (m - 9 = 0) by omega), if_neg (show ¬ (m - 10 = 0) by omega), if_neg (show ¬ (m - 11 = 0) by omega), if_neg (show ¬ (m - 12 = 0) by omega), if_neg (show ¬ (m - 13 = 0) by omega), if_neg (show ¬ (m - 14 = 0) by omega), if_neg (show ¬ (m - 15 = 0) by omega)]
    linear_combination OMA.P293823.rec_all m hm
