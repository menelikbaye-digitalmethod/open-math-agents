import OMAReductions.R_Green23_green_23_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Bochner.Basic

-- Multiplicative correspondence for a finite coloring, as in Section 2.1 of
-- Frantzikinakis, Klurman and Moreira (arXiv:2309.10636). Finite prime-exponent
-- tori carry Fourier probability measures from the color indicators. A weak
-- limit on the product of circles preserves the trivial atom and the
-- nonnegative correlations. The proportion of exponent wraparounds tends to
-- zero, so a positive limiting correlation forces a same-color pair.

section

/-! Prime-factorization model of a finite multiplicative color space. -/

namespace Green23Spectral

open Filter
open scoped BigOperators Topology

abbrev Torus (m : ℕ) := Fin m → ZMod m

def translation (m r : ℕ) : Torus m :=
  fun i => (r.factorization i.val : ZMod m)

noncomputable def decode (m : ℕ) (x : Torus m) : ℕ :=
  ∏ i : Fin m, if i.val.Prime then i.val ^ (x i).val else 1

@[simp] theorem translation_one (m : ℕ) : translation m 1 = 0 := by
  funext i
  simp [translation]

theorem translation_mul (m : ℕ) {r s : ℕ} (hr : r ≠ 0) (hs : s ≠ 0) :
    translation m (r * s) = translation m r + translation m s := by
  funext i
  simp [translation, Nat.factorization_mul hr hs]

theorem decode_pos (m : ℕ) (x : Torus m) : 0 < decode m x := by
  unfold decode
  apply Finset.prod_pos
  intro i hi
  split_ifs with hp
  · exact pow_pos hp.pos _
  · exact Nat.one_pos

private theorem factorization_range {m r : ℕ} (hr : 0 < r) (hm : r < m) :
    (∏ i : Fin m, if i.val.Prime then i.val ^ (r.factorization i.val) else 1) = r := by
  rw [Fin.prod_univ_eq_prod_range
    (fun p : ℕ => if p.Prime then p ^ r.factorization p else 1) m]
  have hsupport : r.factorization.support ⊆ Finset.range m := by
    intro p hp
    have hp' := Nat.dvd_of_factorization_pos (Finsupp.mem_support_iff.mp hp)
    exact Finset.mem_range.mpr ((Nat.le_of_dvd hr hp').trans_lt hm)
  calc
    (∏ p ∈ Finset.range m, if p.Prime then p ^ r.factorization p else 1)
        = ∏ p ∈ Finset.range m, p ^ r.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      by_cases h : p.Prime
      · simp [h]
      · simp [h, Nat.factorization_eq_zero_of_not_prime r h]
    _ = r := by
      rw [← r.factorization.prod_of_support_subset hsupport (fun p k => p ^ k)
        (fun p _ => pow_zero p), Nat.prod_factorization_pow_eq_self hr.ne']

theorem decode_add_translation {m r : ℕ} [NeZero m] (x : Torus m)
    (hr : 0 < r) (hm : r < m)
    (hw : ∀ i : Fin m, (x i).val + r.factorization i.val < m) :
    decode m (x + translation m r) = decode m x * r := by
  have hval (i : Fin m) :
      ((x + translation m r) i).val = (x i).val + r.factorization i.val := by
    have hlt : r.factorization i.val < m := by have := hw i; omega
    change (x i + (r.factorization i.val : ZMod m)).val = _
    rw [ZMod.val_add, ZMod.val_natCast_of_lt hlt, Nat.mod_eq_of_lt (hw i)]
  calc
    decode m (x + translation m r) =
        ∏ i : Fin m,
          (if i.val.Prime then i.val ^ (x i).val else 1) *
          (if i.val.Prime then i.val ^ r.factorization i.val else 1) := by
      unfold decode
      apply Finset.prod_congr rfl
      intro i hi
      by_cases hp : i.val.Prime
      · simp only [hp, if_true]
        rw [hval i, pow_add]
      · simp [hp]
    _ = decode m x * r := by
      rw [Finset.prod_mul_distrib, factorization_range hr hm]
      rfl

noncomputable def coincidences {α : Type*} (c : ℕ → α)
    (m : ℕ) [NeZero m] (r s : ℕ) : Finset (Torus m) := by
  classical
  exact Finset.univ.filter fun x =>
    c (decode m (x + translation m r)) = c (decode m (x + translation m s))

noncomputable def overlapRatio {α : Type*} (c : ℕ → α) (m r s : ℕ) : ℝ :=
  if hm : m = 0 then 0 else
    letI : NeZero m := ⟨hm⟩
    ((coincidences c m r s).card : ℝ) / Fintype.card (Torus m)

theorem overlapRatio_eq {α : Type*} (c : ℕ → α) (m r s : ℕ) [NeZero m] :
    overlapRatio c m r s = ((coincidences c m r s).card : ℝ) / Fintype.card (Torus m) := by
  simp [overlapRatio, NeZero.ne m]

theorem overlapRatio_nonneg {α : Type*} (c : ℕ → α) (m r s : ℕ) :
    0 ≤ overlapRatio c m r s := by
  by_cases hm : m = 0
  · simp [overlapRatio, hm]
  · let _ : NeZero m := ⟨hm⟩
    rw [overlapRatio_eq]
    positivity

def wrapBudget (r s : ℕ) : ℕ :=
  ∑ p ∈ Finset.range (max r s + 1), (r.factorization p + s.factorization p)

private theorem wrapBudget_eq {m r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hm : max r s < m) :
    (∑ i : Fin m, (r.factorization i.val + s.factorization i.val)) = wrapBudget r s := by
  rw [Fin.sum_univ_eq_sum_range
    (fun p : ℕ => r.factorization p + s.factorization p) m, wrapBudget]
  symm
  apply Finset.sum_subset (Finset.range_mono hm)
  intro p hp hnot
  have hmp : max r s < p := by
    have : ¬ p < max r s + 1 := fun h => hnot (Finset.mem_range.mpr h)
    omega
  have hzero (t : ℕ) (ht : 0 < t) (hlt : t < p) : t.factorization p = 0 := by
    by_contra hn
    exact (not_le_of_gt hlt) (Nat.le_of_dvd ht (Nat.dvd_of_factorization_pos hn))
  rw [hzero r hr ((le_max_left r s).trans_lt hmp),
    hzero s hs ((le_max_right r s).trans_lt hmp), Nat.add_zero]

private def wrapAt (m : ℕ) [NeZero m] (i : Fin m) (e : ℕ) : Finset (Torus m) :=
  Finset.univ.filter fun x => m ≤ (x i).val + e

private theorem card_wrapAt_le {m : ℕ} [NeZero m] (i : Fin m) (e : ℕ) :
    (wrapAt m i e).card ≤ e * m ^ (m - 1) := by
  classical
  let B : Finset (ZMod m) := Finset.univ.filter fun z => m ≤ z.val + e
  have hB : B.card ≤ e := by
    rw [← Finset.card_range e]
    apply Finset.card_le_card_of_injOn (fun z : ZMod m => m - 1 - z.val)
    · intro z hz
      have hz' : m ≤ z.val + e := (Finset.mem_filter.mp hz).2
      apply Finset.mem_range.mpr
      change m - 1 - z.val < e
      have := ZMod.val_lt z
      omega
    · intro z hz w hw he
      apply ZMod.val_injective m
      change m - 1 - z.val = m - 1 - w.val at he
      have hz' := ZMod.val_lt z
      have hw' := ZMod.val_lt w
      omega
  let C : Fin m → Finset (ZMod m) := fun j => if j = i then B else Finset.univ
  have hC : wrapAt m i e = Fintype.piFinset C := by
    ext x
    rw [Fintype.mem_piFinset]
    constructor
    · intro hx j
      by_cases hj : j = i
      · subst j
        simpa [C, B, wrapAt] using hx
      · simp [C, hj]
    · intro hx
      have hi := hx i
      simpa [C, B, wrapAt] using hi
  have hprod : (∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, (C j).card) =
      m ^ (m - 1) := by
    calc
      _ = ∏ _ ∈ (Finset.univ : Finset (Fin m)).erase i, m := by
        apply Finset.prod_congr rfl
        intro j hj
        simp [C, (Finset.mem_erase.mp hj).1]
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  rw [hC, Fintype.card_piFinset,
    ← Finset.mul_prod_erase Finset.univ (fun j => (C j).card) (Finset.mem_univ i), hprod]
  simpa [C] using Nat.mul_le_mul_right (m ^ (m - 1)) hB

theorem overlap_le {α : Type*} (c : ℕ → α) {r s m : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hm : max r s < m)
    (h : ∀ d, 0 < d → c (d * r) ≠ c (d * s)) :
    overlapRatio c m r s ≤ (wrapBudget r s : ℝ) / m := by
  classical
  have hm0 : 0 < m := by omega
  let _ : NeZero m := ⟨hm0.ne'⟩
  let e : Fin m → ℕ := fun i => r.factorization i.val + s.factorization i.val
  have hsub : coincidences c m r s ⊆ Finset.univ.biUnion (fun i => wrapAt m i (e i)) := by
    intro x hx
    by_contra hn
    have hgood (i : Fin m) : (x i).val + e i < m := by
      by_contra! hi
      exact hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hi⟩⟩)
    have hwr (i : Fin m) : (x i).val + r.factorization i.val < m := by
      have hi := hgood i
      dsimp [e] at hi
      omega
    have hws (i : Fin m) : (x i).val + s.factorization i.val < m := by
      have hi := hgood i
      dsimp [e] at hi
      omega
    have heq := (Finset.mem_filter.mp hx).2
    rw [decode_add_translation x hr ((le_max_left r s).trans_lt hm) hwr,
      decode_add_translation x hs ((le_max_right r s).trans_lt hm) hws] at heq
    exact h (decode m x) (decode_pos m x) heq
  have hcard : (coincidences c m r s).card ≤ wrapBudget r s * m ^ (m - 1) := by
    calc
      _ ≤ (Finset.univ.biUnion (fun i => wrapAt m i (e i))).card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin m, (wrapAt m i (e i)).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin m, e i * m ^ (m - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        exact card_wrapAt_le i (e i)
      _ = _ := by rw [← Finset.sum_mul, wrapBudget_eq hr hs hm]
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm0
  have hpR : 0 < (m : ℝ) ^ (m - 1) := pow_pos hmR _
  have hexp : (m : ℝ) ^ m = (m : ℝ) ^ (m - 1) * m := by
    have hpow := pow_succ (m : ℝ) (m - 1)
    rwa [show (m - 1) + 1 = m by omega] at hpow
  have hcast : ((coincidences c m r s).card : ℝ) ≤
      (wrapBudget r s : ℝ) * (m : ℝ) ^ (m - 1) := by exact_mod_cast hcard
  rw [overlapRatio_eq, Fintype.card_pi_const, ZMod.card, Nat.cast_pow, hexp]
  calc
    _ ≤ ((wrapBudget r s : ℝ) * (m : ℝ) ^ (m - 1)) /
        ((m : ℝ) ^ (m - 1) * m) := div_le_div_of_nonneg_right hcast (mul_pos hpR hmR).le
    _ = _ := by field_simp [hpR.ne', hmR.ne']

theorem overlap_tendsto_zero {α : Type*} (c : ℕ → α) {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) (h : ∀ d, 0 < d → c (d * r) ≠ c (d * s)) :
    Tendsto (fun n : ℕ => overlapRatio c (n + 2) r s) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun n : ℕ => (wrapBudget r s : ℝ) / (n + 2 : ℕ))
    (Eventually.of_forall fun n => overlapRatio_nonneg c (n+2) r s) ?_ ?_
  · filter_upwards [eventually_ge_atTop (max r s)] with n hn
    exact overlap_le c hr hs (by omega) h
  · exact (tendsto_const_div_atTop_nhds_zero_nat (wrapBudget r s : ℝ)).comp
      (tendsto_add_atTop_nat 2)

end Green23Spectral

end

section

/-!
The prime coordinates of a finite torus character determine its completely
multiplicative extension. Each evaluation of the extension is continuous in
the product topology on the prime coordinates.
-/

namespace Green23Spectral

open scoped BigOperators

noncomputable section

/-- The value of the finite torus character on each prime generator. -/
def characterPoint (m : ℕ) [NeZero m] (χ : AddChar (Torus m) ℂ) : ℕ → Circle :=
  fun p => ⟨χ (translation m p), mem_sphere_zero_iff_norm.2 (χ.norm_apply _)⟩

/-- Extend values on the primes by multiplying over the prime factorization. -/
def extendCharacter (θ : ℕ → Circle) (r : ℕ) : ℂ :=
  r.factorization.prod (fun p e => (θ p : ℂ) ^ e)

theorem characterPoint_one (m : ℕ) [NeZero m] :
    characterPoint m 1 = fun _ => 1 := by
  funext p
  apply Circle.ext
  change (1 : AddChar (Torus m) ℂ) (translation m p) = 1
  exact AddChar.one_apply _

theorem extendCharacter_one : extendCharacter (fun _ => 1) = fun _ => 1 := by
  funext r
  simp [extendCharacter, Finsupp.prod]

theorem extendCharacter_norm (θ : ℕ → Circle) (r : ℕ) (_hr : 0 < r) :
    ‖extendCharacter θ r‖ = 1 := by
  rw [extendCharacter, Finsupp.prod, Complex.norm_prod]
  simp only [norm_pow, Circle.norm_coe, one_pow, Finset.prod_const_one]

theorem extendCharacter_mul (θ : ℕ → Circle) (r s : ℕ)
    (hr : 0 < r) (hs : 0 < s) :
    extendCharacter θ (r * s) = extendCharacter θ r * extendCharacter θ s := by
  simp only [extendCharacter, Nat.factorization_mul hr.ne' hs.ne']
  exact Finsupp.prod_add_index' (fun p => pow_zero (θ p : ℂ))
    (fun p e f => pow_add (θ p : ℂ) e f)

private theorem extendCharacter_prime (θ : ℕ → Circle) {p : ℕ} (hp : p.Prime) :
    extendCharacter θ p = (θ p : ℂ) := by
  rw [extendCharacter, hp.factorization]
  simpa only [pow_one] using
    (Finsupp.prod_single_index (a := p) (b := (1 : ℕ))
      (h := fun q e => (θ q : ℂ) ^ e) (pow_zero _))

theorem extend_characterPoint (m : ℕ) [NeZero m] (χ : AddChar (Torus m) ℂ)
    (r : ℕ) (hr : 0 < r) :
    extendCharacter (characterPoint m χ) r = χ (translation m r) := by
  revert hr
  induction r using Nat.recOnMul with
  | zero =>
      intro hr
      exact (Nat.lt_irrefl _ hr).elim
  | one =>
      intro _
      have hz : translation m 1 = 0 := by
        funext i
        simp [translation]
      simp [extendCharacter, hz]
  | prime p hp =>
      intro _
      exact extendCharacter_prime _ hp
  | mul a b ha hb =>
      intro hab
      have ha0 : 0 < a := Nat.pos_of_ne_zero (left_ne_zero_of_mul hab.ne')
      have hb0 : 0 < b := Nat.pos_of_ne_zero (right_ne_zero_of_mul hab.ne')
      rw [extendCharacter_mul _ _ _ ha0 hb0, ha ha0, hb hb0,
        translation_mul m ha0.ne' hb0.ne', AddChar.map_add_eq_mul]

theorem continuous_extendCharacter : Continuous extendCharacter := by
  refine continuous_pi fun r => ?_
  change Continuous (fun θ : ℕ → Circle =>
    ∏ p ∈ r.factorization.support, (θ p : ℂ) ^ r.factorization p)
  exact continuous_finsetProd _ fun p _ =>
    ((continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ))).comp
      (continuous_apply p)).pow _

end

end Green23Spectral

end

section

open scoped BigOperators

namespace Green23Spectral

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ}

private noncomputable def amplitude (b : G → Fin k) (a : Fin k) (ψ : AddChar G ℂ) : ℂ :=
  ∑ x, if b x = a then ψ x else 0

/-- The spectral energy of all color indicators at one character. -/
noncomputable def spectralWeight (b : G → Fin k) (ψ : AddChar G ℂ) : ℝ :=
  (∑ a, Complex.normSq (amplitude b a ψ)) / (Fintype.card G : ℝ)^2

lemma spectralWeight_nonneg (b : G → Fin k) (ψ : AddChar G ℂ) :
    0 ≤ spectralWeight b ψ :=
  div_nonneg (sum_nonneg fun _ _ => Complex.normSq_nonneg _) (sq_nonneg _)

/-- Normalized torus overlap after the two translations. -/
noncomputable def finiteOverlap (b : G → Fin k) (u v : G) : ℝ :=
  ((univ.filter fun x => b (x+u) = b (x+v)).card : ℝ) / Fintype.card G

private lemma star_char (ψ : AddChar G ℂ) (x : G) : star (ψ x) = ψ (-x) :=
  (ψ.map_neg_eq_conj x).symm

private lemma mul_star_char (ψ : AddChar G ℂ) (x y : G) :
    ψ x * star (ψ y) = ψ (x-y) := by
  rw [star_char, sub_eq_add_neg, AddChar.map_add_eq_mul]

private lemma spectralWeight_complex (b : G → Fin k) (ψ : AddChar G ℂ) :
    (spectralWeight b ψ : ℂ) =
      (∑ x : G, ∑ y : G, if b x = b y then ψ (x-y) else 0) / (Fintype.card G : ℂ)^2 := by
  classical
  have hproduct (a : Fin k) :
      (Complex.normSq (amplitude b a ψ) : ℂ) =
        ∑ x : G, ∑ y : G, if b x = a ∧ b y = a then ψ (x-y) else 0 := by
    rw [← Complex.mul_conj]
    change amplitude b a ψ * star (amplitude b a ψ) = _
    unfold amplitude
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : b x = a <;> by_cases hy : b y = a <;>
      simp [hx, hy]
    exact mul_star_char ψ x y
  unfold spectralWeight
  push_cast
  simp_rw [hproduct]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : b x = b y
  · simp [h]
  · have ha (a : Fin k) : ¬(b x = a ∧ b y = a) := fun ha => h (ha.1.trans ha.2.symm)
    simp [ha, h]

/-- Fourier orthogonality turns spectral energy into a color-overlap count. -/
lemma spectralWeight_correlation (b : G → Fin k) (u v : G) :
    (∑ ψ : AddChar G ℂ, (spectralWeight b ψ : ℂ) * (ψ u * star (ψ v))) =
      (finiteOverlap b u v : ℂ) := by
  classical
  let N : ℂ := Fintype.card G
  have hN : N ≠ 0 := by
    dsimp [N]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ = (∑ ψ : AddChar G ℂ, ∑ x : G, ∑ y : G,
        if b x = b y then ψ (x-y+(u-v)) else 0) / N^2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [spectralWeight_complex, mul_star_char, div_mul_eq_mul_div, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : b x = b y <;> simp [h, AddChar.map_add_eq_mul]
    _ = (∑ x : G, ∑ y : G, if b x = b y ∧ y = x + (u-v) then N else 0) / N^2 := by
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hz : x-y+(u-v) = 0 ↔ y = x+(u-v) := by
        rw [show x-y+(u-v) = x+(u-v)-y by abel, sub_eq_zero, eq_comm]
      by_cases h : b x = b y <;> simp [h, AddChar.sum_apply_eq_ite, hz, N]
    _ = (∑ x : G, if b x = b (x+(u-v)) then N else 0) / N^2 := by
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (x+(u-v))]
      · simp
      · intro y _ hy
        simp [hy]
      · simp
    _ = (∑ x : G, if b (x+u) = b (x+v) then N else 0) / N^2 := by
      congr 1
      rw [← (Equiv.addRight v).sum_comp Finset.univ
        (fun x : G => if b x = b (x+(u-v)) then N else 0) (by intro x _; exact Finset.mem_univ x)]
      refine Finset.sum_congr rfl fun x _ => ?_
      change (if b (x+v) = b (x+v+(u-v)) then N else 0) = _
      rw [show x+v+(u-v) = x+u by abel]
      by_cases h : b (x+v) = b (x+u)
      · simp only [if_pos h, if_pos h.symm]
      · simp only [if_neg h, if_neg (Ne.symm h)]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, finiteOverlap, Complex.ofReal_div,
        Complex.ofReal_natCast]
      change _ * N / N^2 = _ / N
      field_simp

lemma spectralWeight_sum (b : G → Fin k) : (∑ ψ, spectralWeight b ψ) = 1 := by
  apply Complex.ofReal_injective
  push_cast
  have hN : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa [finiteOverlap, hN] using spectralWeight_correlation b 0 0

lemma spectralWeight_one_ge (b : G → Fin k) (hk : 0 < k) :
    1 / (k : ℝ) ≤ spectralWeight b 1 := by
  classical
  let B (a : Fin k) := (univ.filter fun x => b x = a).card
  have hamp (a : Fin k) : amplitude b a 1 = (B a : ℂ) := by
    simp only [amplitude, AddChar.one_apply]
    rw [← Finset.sum_filter]
    simp [B]
  have hB : (∑ a, (B a : ℝ)) = Fintype.card G := by
    have hB' : (∑ a, B a) = Fintype.card G := by
      simp only [B, Finset.card_filter]
      rw [Finset.sum_comm]
      simp
    exact_mod_cast hB'
  have hCS :=
    Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin k)) (fun _ => (1 : ℝ)) (fun a => (B a : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_fin, hB] at hCS
  unfold spectralWeight
  simp_rw [hamp, Complex.normSq_natCast, ← pow_two]
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hNr : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  apply (div_le_div_iff₀ hkr (sq_pos_of_pos hNr)).2
  linarith

end Green23Spectral

end

section

open scoped BigOperators Topology ENNReal

namespace Green23Spectral

noncomputable section

open Filter Finset MeasureTheory Set

private noncomputable def spectralLaw {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (b : G → Fin k) {X : Type*} [MeasurableSpace X]
    (point : AddChar G ℂ → X) : ProbabilityMeasure X :=
  ⟨∑ ψ, ENNReal.ofReal (spectralWeight b ψ) • Measure.dirac (point ψ), ⟨by
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ψ _ => spectralWeight_nonneg b ψ),
      spectralWeight_sum, ENNReal.ofReal_one]⟩⟩

private lemma spectralLaw_atom {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (b : G → Fin k) (hk : 0 < k) {X : Type*} [MeasurableSpace X]
    (point : AddChar G ℂ → X) (x : X) (hx : point 1 = x) :
    ENNReal.ofReal (1 / (k : ℝ)) ≤ (spectralLaw b point : Measure X) {x} := by
  refine (ENNReal.ofReal_le_ofReal (spectralWeight_one_ge b hk)).trans ?_
  change _ ≤ (∑ ψ, ENNReal.ofReal (spectralWeight b ψ) • Measure.dirac (point ψ)) {x}
  rw [Measure.finsetSum_apply]
  calc
    _ = (ENNReal.ofReal (spectralWeight b 1) • Measure.dirac (point 1)) {x} := by
      simp [Measure.smul_apply, hx, Measure.dirac_apply_of_mem]
    _ ≤ _ := Finset.single_le_sum
      (f := fun ψ : AddChar G ℂ =>
        (ENNReal.ofReal (spectralWeight b ψ) • Measure.dirac (point ψ)) {x})
      (fun _ _ => by positivity) (Finset.mem_univ 1)

private lemma spectralLaw_integral {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (b : G → Fin k) {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (point : AddChar G ℂ → X) (F : X → ℂ) :
    (∫ θ, F θ ∂(spectralLaw b point : Measure X)) =
      ∑ ψ, (spectralWeight b ψ : ℂ) * F (point ψ) := by
  change (∫ θ, F θ ∂(∑ ψ, ENNReal.ofReal (spectralWeight b ψ) • Measure.dirac (point ψ))) = _
  rw [integral_finsetSum_measure (fun ψ _ =>
    (integrable_dirac (a := point ψ) (f := F) (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (spectralWeight_nonneg b ψ)]
  exact Complex.real_smul

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

private abbrev Space := ℕ → Circle

private noncomputable def law {k : ℕ} (c : ℕ → Fin k) (i : ℕ) : ProbabilityMeasure Space :=
  let m := i+2
  letI : NeZero m := ⟨by omega⟩
  spectralLaw (fun x : Torus m => c (decode m x)) (characterPoint m)

private lemma law_atom {k : ℕ} (c : ℕ → Fin k) (hk : 0 < k) (i : ℕ) :
    ENNReal.ofReal (1 / (k : ℝ)) ≤ (law c i : Measure Space) {fun _ => 1} := by
  let _ : NeZero (i+2) := ⟨by omega⟩
  exact spectralLaw_atom (fun x : Torus (i+2) => c (decode (i+2) x)) hk
    (characterPoint (i+2)) (fun _ => 1) (characterPoint_one (i+2))

private noncomputable def correlation (r s : ℕ) (θ : Space) : ℂ :=
  extendCharacter θ r * star (extendCharacter θ s)

private lemma continuous_correlation (r s : ℕ) : Continuous (correlation r s) :=
  ((continuous_apply r).comp continuous_extendCharacter).mul
    ((continuous_apply s).comp continuous_extendCharacter).star

private noncomputable def correlationTest (r s : ℕ) (hr : 0 < r) (hs : 0 < s) : BoundedContinuousFunction Space ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (correlation r s) (continuous_correlation r s) 1 (fun θ => by
      rw [correlation, norm_mul, norm_star, extendCharacter_norm θ r hr,
        extendCharacter_norm θ s hs, one_mul])

private lemma law_correlation {k : ℕ} (c : ℕ → Fin k) (i r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    (∫ θ, correlation r s θ ∂(law c i : Measure Space)) =
      (overlapRatio c (i+2) r s : ℂ) := by
  let _ : NeZero (i+2) := ⟨by omega⟩
  change (∫ θ, correlation r s θ ∂
    (spectralLaw (fun x : Torus (i+2) => c (decode (i+2) x)) (characterPoint (i+2)) :
      Measure Space)) = _
  rw [spectralLaw_integral]
  simp_rw [correlation, extend_characterPoint (i+2) _ r hr, extend_characterPoint (i+2) _ s hs]
  rw [spectralWeight_correlation, finiteOverlap, overlapRatio_eq, coincidences]
  apply congrArg Complex.ofReal
  refine congrArg (fun S : Finset (Torus (i+2)) =>
    (S.card : ℝ) / Fintype.card (Torus (i+2))) ?_
  ext x
  simp

theorem spectral_correspondence : OMA.R_Green23_green_23_R1.H1 := by
  classical
  intro k c
  have hk : 0 < k := Nat.zero_lt_of_lt (c 0).isLt
  let L := Ultrafilter.of (atTop : Filter ℕ)
  have hL : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨μ, -, hμ⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (ProbabilityMeasure Space))).ultrafilter_le_nhds
      (Ultrafilter.map (law c) L) (by simp)
  have hlimit : Tendsto (law c) (L : Filter ℕ) (𝓝 μ) := by
    simpa only [Ultrafilter.coe_map, Filter.Tendsto] using hμ
  have hatom : ENNReal.ofReal (1/(k : ℝ)) ≤ (μ : Measure Space) {fun _ => 1} :=
    (le_limsup_of_frequently_le' (Frequently.of_forall (law_atom c hk))).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlimit isClosed_singleton)
  let σ := (μ : Measure Space).map extendCharacter
  have finite : IsFiniteMeasure σ := (μ : Measure Space).isFiniteMeasure_map extendCharacter
  have μpos : 0 < (μ : Measure Space) {fun _ => 1} :=
    (ENNReal.ofReal_pos.mpr (one_div_pos.mpr (by exact_mod_cast hk))).trans_le hatom
  have σpos : 0 < σ {fun _ => (1 : ℂ)} := by
    dsimp only [σ]
    rw [Measure.map_apply continuous_extendCharacter.measurable (measurableSet_singleton _)]
    exact μpos.trans_le (measure_mono (by
      rw [Set.singleton_subset_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact extendCharacter_one))
  have chars : ∀ᵐ f ∂σ, (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
      ∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s := by
    have hclosed : IsClosed (Set.range extendCharacter) :=
      (isCompact_range continuous_extendCharacter).isClosed
    filter_upwards [ae_map_mem_range extendCharacter hclosed.measurableSet (μ : Measure Space)]
      with f hf
    obtain ⟨θ, rfl⟩ := hf
    exact ⟨extendCharacter_norm θ, extendCharacter_mul θ⟩
  let K (r s : ℕ) := (∫ θ, correlation r s θ ∂(μ : Measure Space)).re
  have limit (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
      Tendsto (fun i : ℕ => (overlapRatio c (i+2) r s : ℂ)) (L : Filter ℕ)
        (𝓝 (∫ θ, correlation r s θ ∂(μ : Measure Space))) := by
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
      hlimit (correlationTest r s hr hs)
    change Tendsto (fun i : ℕ => ∫ θ, correlation r s θ ∂(law c i : Measure Space))
      (L : Filter ℕ) (𝓝 (∫ θ, correlation r s θ ∂(μ : Measure Space))) at h
    simpa only [law_correlation c _ r s hr hs] using h
  have realLimit (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
      Tendsto (fun i : ℕ => overlapRatio c (i+2) r s) (L : Filter ℕ) (𝓝 (K r s)) := by
    simpa only [K, Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.continuousAt.tendsto.comp (limit r s hr hs)
  refine ⟨σ, finite, σpos, chars, K, ?_, ?_⟩
  · intro r s hr hs
    refine ⟨?_, ge_of_tendsto (realLimit r s hr hs) (Eventually.of_forall fun i =>
      overlapRatio_nonneg c (i+2) r s)⟩
    have hfun : Continuous (fun f : ℕ → ℂ => f r * star (f s)) :=
      (continuous_apply r).mul (continuous_apply s).star
    dsimp only [σ]
    rw [integral_map_of_stronglyMeasurable continuous_extendCharacter.measurable
      hfun.stronglyMeasurable]
    apply Complex.ext
    · simp [correlation, K]
    · apply (isClosed_eq Complex.continuous_im continuous_const).mem_of_tendsto (limit r s hr hs)
      exact Eventually.of_forall fun i => by simp
  · intro r s hr hs hK
    by_contra! hnone
    have hvanish := (overlap_tendsto_zero c hr hs hnone).mono_left hL
    exact (ne_of_gt hK) (tendsto_nhds_unique (realLimit r s hr hs) hvanish)

end

end Green23Spectral

theorem OMA.solution : OMA.R_Green23_green_23_R1.H1 :=
  Green23Spectral.spectral_correspondence

end
