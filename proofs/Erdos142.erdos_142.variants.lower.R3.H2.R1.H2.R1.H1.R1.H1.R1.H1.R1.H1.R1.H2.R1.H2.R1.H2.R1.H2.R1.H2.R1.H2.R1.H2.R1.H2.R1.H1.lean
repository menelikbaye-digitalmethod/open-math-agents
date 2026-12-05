import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open scoped BigOperators
namespace Erdos142Periods
def Input : Prop :=
 ∀ (X : Type) (A : Finset X) (n m : ℕ), let S := Fintype.piFinset (fun _ : Fin n => A)
 ∀ f : X → ℝ, m ≠ 0 → (∀ i, ∑ a ∈ S, f (a i) = 0) →
 ∑ a ∈ S, |∑ i, f (a i)|^(2*m) ≤ (8*(m:ℝ))^m*n^(m-1)*∑ a ∈ S, ∑ i, |f (a i)|^(2*m)
end Erdos142Periods

/- Published progression mathematics by OpenAI. Registry port and source extraction
by Thomas Fredrickson with Codex. Registry reduction R3 by @mucoucah. -/

section
namespace OAI

section

namespace Erdos3.CyclicCrootSisask

def samplingMomentCost (m k : ℕ) : ℝ :=
  2 * ((8 * (m : ℝ)) ^ m * (k : ℝ) ^ (m - 1) * k * 2 ^ (2 * m))

theorem samplingMomentCost_nonneg (m k : ℕ) : 0 ≤ samplingMomentCost m k := by
  unfold samplingMomentCost
  positivity

theorem samplingMomentCost_error {m k : ℕ} (hm : 0 < m) {epsilon : ℝ}
    (hsize : 256 * (m : ℝ) ≤ epsilon ^ 2 * k) :
    2 ^ (2 * m) * samplingMomentCost m k ≤ (k : ℝ) ^ (2 * m) * epsilon ^ (2 * m) := by
  have hkpow : (k : ℝ) ^ (m - 1) * k = (k : ℝ) ^ m := pow_sub_one_mul hm.ne' _
  have hcoeff : (2 : ℝ) ^ (2 * m) * 2 ^ (2 * m) * (8 * (m : ℝ)) ^ m =
      (128 * (m : ℝ)) ^ m := by
    rw [pow_mul, ← mul_pow, ← mul_pow]
    congr 1
    ring
  have hidentity : (2 : ℝ) ^ (2 * m) * samplingMomentCost m k =
      2 * (128 * (m : ℝ)) ^ m * (k : ℝ) ^ m := by
    unfold samplingMomentCost
    calc
      _ = 2 * ((2 : ℝ) ^ (2 * m) * 2 ^ (2 * m) * (8 * (m : ℝ)) ^ m) *
          ((k : ℝ) ^ (m - 1) * k) := by ring
      _ = _ := by rw [hcoeff, hkpow]
  have htwo : (2 : ℝ) ≤ 2 ^ m := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show 1 ≤ m by omega)
  have hbase : 2 * (128 * (m : ℝ)) ≤ epsilon ^ 2 * k := by linarith
  have hpower := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * (128 * (m : ℝ))) hbase m
  have hnum : 2 * (128 * (m : ℝ)) ^ m ≤ epsilon ^ (2 * m) * (k : ℝ) ^ m := by
    calc
      _ ≤ 2 ^ m * (128 * (m : ℝ)) ^ m := mul_le_mul_of_nonneg_right htwo (by positivity)
      _ ≤ (epsilon ^ 2 * k) ^ m := by simpa only [mul_pow] using hpower
      _ = _ := by rw [mul_pow, ← pow_mul]
  rw [hidentity]
  calc
    _ ≤ (epsilon ^ (2 * m) * (k : ℝ) ^ m) * (k : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = _ := by rw [pow_mul]; ring

noncomputable def crootSisaskSampleSize (m : ℕ) (epsilon : ℝ) : ℕ :=
  ⌈256 * (m : ℝ) / epsilon ^ 2⌉₊

theorem crootSisaskSampleSize_pos {m : ℕ} (hm : 0 < m) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    0 < crootSisaskSampleSize m epsilon := by
  apply Nat.ceil_pos.mpr
  positivity

theorem crootSisaskSampleSize_bound (m : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    256 * (m : ℝ) ≤ epsilon ^ 2 * crootSisaskSampleSize m epsilon := by
  have h := Nat.le_ceil (256 * (m : ℝ) / epsilon ^ 2)
  have h' := (div_le_iff₀ (sq_pos_of_pos hepsilon)).mp h
  simpa only [crootSisaskSampleSize, mul_comm] using h'

end Erdos3.CyclicCrootSisask

end

end OAI
end

section

end

section
namespace OAI

section

namespace Erdos3

open Finset Fintype
open scoped BigOperators Pointwise

namespace CyclicCrootSisask

variable {N k m : ℕ} [NeZero N]

noncomputable def setAverageTranslate
    (A : Finset (ZMod N)) (f : ZMod N → ℝ) (x : ZMod N) : ℝ :=
  (∑ a ∈ A, f (x - a)) / A.card

noncomputable def centeredTranslate
    (A : Finset (ZMod N)) (f : ZMod N → ℝ) (x a : ZMod N) : ℝ :=
  f (x - a) - setAverageTranslate A f x

noncomputable def sampleDeviation
    (A : Finset (ZMod N)) (f : ZMod N → ℝ)
    (a : Fin k → ZMod N) (x : ZMod N) : ℝ :=
  ∑ i, centeredTranslate A f x (a i)

omit [NeZero N] in
lemma sum_centeredTranslate_eq_zero
    {A : Finset (ZMod N)} (hA : A.Nonempty) (f : ZMod N → ℝ) (x : ZMod N) :
    ∑ a ∈ A, centeredTranslate A f x a = 0 := by
  have hcard : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hA
  unfold centeredTranslate setAverageTranslate
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

omit [NeZero N] in

theorem pointwise_sampleDeviation_moment (sample : Erdos142Periods.Input)
    {A : Finset (ZMod N)} (hA : A.Nonempty) (f : ZMod N → ℝ)
    (hm : m ≠ 0) (x : ZMod N) :
    ∑ a ∈ (Fintype.piFinset fun _ : Fin k => A), |sampleDeviation A f a x| ^ (2 * m) ≤
      (8 * m) ^ m * k ^ (m - 1) *
        ∑ a ∈ (Fintype.piFinset fun _ : Fin k => A), ∑ i,
          |centeredTranslate A f x (a i)| ^ (2 * m) := by
  let g : ZMod N → ℝ := centeredTranslate A f x
  have hg : ∀ i, ∑ a ∈ (Fintype.piFinset fun _ : Fin k => A), g (a i) = 0 := by
    intro i
    rw [Fintype.sum_piFinset_apply]
    rw [show ∑ b ∈ A, g b = 0 by
      simpa [g] using sum_centeredTranslate_eq_zero hA f x]
    simp
  have h := sample (ZMod N) A k m g hm hg
  simpa only [Real.norm_eq_abs, sampleDeviation, g] using h

theorem global_sampleDeviation_moment (sample : Erdos142Periods.Input)
    {A : Finset (ZMod N)} (hA : A.Nonempty) (f : ZMod N → ℝ)
    (hm : m ≠ 0) :
    ∑ a ∈ (Fintype.piFinset fun _ : Fin k => A), ∑ x : ZMod N, |sampleDeviation A f a x| ^ (2 * m) ≤
      (8 * m) ^ m * k ^ (m - 1) *
        ∑ a ∈ (Fintype.piFinset fun _ : Fin k => A), ∑ x : ZMod N, ∑ i,
          |centeredTranslate A f x (a i)| ^ (2 * m) := by
  rw [Finset.sum_comm]
  calc
    ∑ x : ZMod N, ∑ a ∈ (Fintype.piFinset fun _ : Fin k => A), |sampleDeviation A f a x| ^ (2 * m) ≤
        ∑ x : ZMod N, (8 * m) ^ m * k ^ (m - 1) *
          ∑ a ∈ (Fintype.piFinset fun _ : Fin k => A), ∑ i,
            |centeredTranslate A f x (a i)| ^ (2 * m) := by
      exact Finset.sum_le_sum fun x _ ↦ (pointwise_sampleDeviation_moment sample) hA f hm x
    _ = (8 * m) ^ m * k ^ (m - 1) *
        ∑ a ∈ (Fintype.piFinset fun _ : Fin k => A), ∑ x : ZMod N, ∑ i,
          |centeredTranslate A f x (a i)| ^ (2 * m) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]

omit [NeZero N] in

lemma abs_setAverageTranslate_le
    {A : Finset (ZMod N)} (hA : A.Nonempty) (f : ZMod N → ℝ)
    {M : ℝ} (_ : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) (x : ZMod N) :
    |setAverageTranslate A f x| ≤ M := by
  have hcard : (0 : ℝ) < A.card := by
    exact_mod_cast Finset.card_pos.mpr hA
  have hsum : ∑ a ∈ A, |f (x - a)| ≤ ∑ _a ∈ A, M := by
    exact Finset.sum_le_sum fun a _ ↦ hf (x - a)
  unfold setAverageTranslate
  calc
    |(∑ a ∈ A, f (x - a)) / (A.card : ℝ)| =
        |∑ a ∈ A, f (x - a)| / (A.card : ℝ) := by
      rw [abs_div, abs_of_pos hcard]
    _ ≤ (∑ a ∈ A, |f (x - a)|) / (A.card : ℝ) := by
      gcongr
      exact abs_sum_le_sum_abs _ _
    _ ≤ (∑ _a ∈ A, M) / (A.card : ℝ) := by gcongr
    _ = M := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp

lemma markov_card_good
    {ι : Type*} {S : Finset ι} {g : ι → ℝ} {c ε : ℝ}
    (hc : 0 < c) (hg : ∀ a ∈ S, 0 ≤ g a)
    (h : ∑ a ∈ S, g a ≤ ε * c * S.card) :
    (1 - ε) * S.card ≤ (S.filter fun a ↦ g a ≤ c).card := by
  classical
  have hbad := h.trans'
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun a ↦ ¬g a ≤ c) S) fun i hi _ ↦ hg i hi)
  have hcount :=
    (Finset.card_nsmul_le_sum (S.filter fun a ↦ ¬g a ≤ c) g c
      (by simp +contextual [le_of_lt])).trans hbad
  rw [nsmul_eq_mul, mul_right_comm] at hcount
  have hcount' := le_of_mul_le_mul_right hcount hc
  rw [Finset.filter_not, Finset.cast_card_sdiff (Finset.filter_subset _ _)] at hcount'
  linarith

noncomputable def goodSamples
    (A : Finset (ZMod N)) (f : ZMod N → ℝ) (k m : ℕ) (C : ℝ) :
    Finset (Fin k → ZMod N) :=
  ((Fintype.piFinset fun _ : Fin k => A)).filter fun a ↦
    (∑ x : ZMod N, |sampleDeviation A f a x| ^ (2 * m)) ≤ C

lemma mem_goodSamples
    {A : Finset (ZMod N)} {f : ZMod N → ℝ} {C : ℝ}
    {a : Fin k → ZMod N} :
    a ∈ goodSamples A f k m C ↔
      a ∈ (Fintype.piFinset fun _ : Fin k => A) ∧
        (∑ x : ZMod N, |sampleDeviation A f a x| ^ (2 * m)) ≤ C := by
  simp [goodSamples]

omit [NeZero N] in
lemma sampleDeviation_sub_const_identity
    (A : Finset (ZMod N)) (f : ZMod N → ℝ)
    (a : Fin k → ZMod N) (t x : ZMod N) :
    sampleDeviation A f (a - fun _ ↦ t) x -
        sampleDeviation A f a (x + t) =
      (k : ℝ) *
        (setAverageTranslate A f (x + t) - setAverageTranslate A f x) := by
  unfold sampleDeviation centeredTranslate
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul]
  have harg (i : Fin k) : x - (a i - t) = x + t - a i := by abel
  simp_rw [harg]
  simp only [Finset.card_univ, Fintype.card_fin]
  ring

theorem goodSamples_give_almost_period
    {A : Finset (ZMod N)} {f : ZMod N → ℝ} {C : ℝ}
    {a : Fin k → ZMod N} {t : ZMod N}
    (ha : a ∈ goodSamples A f k m C)
    (hat : (a - fun _ ↦ t) ∈ goodSamples A f k m C) :
    (k : ℝ) ^ (2 * m) *
        ∑ x : ZMod N,
          |setAverageTranslate A f (x + t) - setAverageTranslate A f x| ^ (2 * m) ≤
      2 ^ (2 * m) * C := by
  have haMoment := (mem_goodSamples (N := N) (k := k) (m := m)).1 ha |>.2
  have hatMoment := (mem_goodSamples (N := N) (k := k) (m := m)).1 hat |>.2
  have hshift :
      (∑ x : ZMod N, |sampleDeviation A f a (x + t)| ^ (2 * m)) =
        ∑ x : ZMod N, |sampleDeviation A f a x| ^ (2 * m) := by
    exact Fintype.sum_equiv (Equiv.addRight t) _ _ fun _ ↦ rfl
  by_cases hm : m = 0
  · subst m
    simpa using haMoment
  have hpne : 2 * m ≠ 0 := mul_ne_zero two_ne_zero hm
  calc
    (k : ℝ) ^ (2 * m) *
        ∑ x : ZMod N,
          |setAverageTranslate A f (x + t) - setAverageTranslate A f x| ^ (2 * m) =
      ∑ x : ZMod N,
        ((k : ℝ) ^ (2 * m) *
          |setAverageTranslate A f (x + t) - setAverageTranslate A f x| ^ (2 * m)) := by
      rw [Finset.mul_sum]
    _ = ∑ x : ZMod N,
        |sampleDeviation A f (a - fun _ ↦ t) x -
          sampleDeviation A f a (x + t)| ^ (2 * m) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_pow]
      have hkabs : |(k : ℝ)| = k := abs_of_nonneg (Nat.cast_nonneg k)
      rw [← hkabs, ← abs_mul, ← sampleDeviation_sub_const_identity]
    _ ≤ ∑ x : ZMod N, 2 ^ (2 * m - 1) *
        (|sampleDeviation A f (a - fun _ ↦ t) x| ^ (2 * m) +
          |sampleDeviation A f a (x + t)| ^ (2 * m)) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      calc
        |sampleDeviation A f (a - fun _ ↦ t) x -
            sampleDeviation A f a (x + t)| ^ (2 * m) ≤
          (|sampleDeviation A f (a - fun _ ↦ t) x| +
            |sampleDeviation A f a (x + t)|) ^ (2 * m) := by
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_sub _ _)
            _
        _ ≤ _ := add_pow_le (abs_nonneg _) (abs_nonneg _) _
    _ = 2 ^ (2 * m - 1) *
        ((∑ x : ZMod N,
            |sampleDeviation A f (a - fun _ ↦ t) x| ^ (2 * m)) +
          ∑ x : ZMod N, |sampleDeviation A f a (x + t)| ^ (2 * m)) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 ^ (2 * m - 1) * (C + C) := by
      apply mul_le_mul_of_nonneg_left
      · exact add_le_add hatMoment (by rwa [hshift])
      · positivity
    _ = 2 ^ (2 * m) * C := by
      conv_rhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_add, pow_one]
      ring

end CyclicCrootSisask
end Erdos3

end

section

namespace Erdos3.CyclicCrootSisask

open Finset
open scoped BigOperators Pointwise

theorem exists_local_shift_fiber {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A S : Finset G} (hA : A.Nonempty) (hS : S.Nonempty) {k : ℕ}
    (L : Finset (Fin k → G)) (hL : L.Nonempty) (hLA : L ⊆ (Fintype.piFinset fun _ : Fin k => A)) :
    ∃ (x : Fin k → G) (T : Finset G), T ⊆ S ∧ T.Nonempty ∧
      ((L.card : ℝ) * S.card) / ((A + S).card : ℝ) ^ k ≤ T.card ∧
      ∀ t ∈ T, (x - fun _ => t) ∈ L := by
  classical
  let P := L ×ˢ S
  let X := (Fintype.piFinset fun _ : Fin k => (A + S))
  let φ : ((Fin k → G) × G) → (Fin k → G) := fun z => z.1 + fun _ => z.2
  have hX : X.Nonempty := (hA.add hS).piFinset_const
  have hmap : ∀ z ∈ P, φ z ∈ X := by
    rintro ⟨a, t⟩ hat
    obtain ⟨ha, ht⟩ := Finset.mem_product.mp hat
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.add_mem_add (Fintype.mem_piFinset.mp (hLA ha) i) ht
  have hXcard : (X.card : ℝ) = ((A + S).card : ℝ) ^ k := by
    simp [X]
  have hXne : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_ne_zero
  have hpigeon : ∃ x ∈ X, ((L.card : ℝ) * S.card) / X.card ≤
      ∑ z ∈ P with φ z = x, (1 : ℝ) := by
    apply Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmap hX
    simp only [nsmul_eq_mul, sum_const, P, card_product, Nat.cast_mul]
    rw [mul_comm (X.card : ℝ), div_mul_cancel₀ _ hXne, mul_one]
  obtain ⟨x, _hx, hx⟩ := hpigeon
  let Q := P.filter (fun z => φ z = x)
  let T := Q.image Prod.snd
  have hQcard : (Q.card : ℝ) = ∑ z ∈ P with φ z = x, (1 : ℝ) := by simp [Q]
  have hinj : _root_.Set.InjOn Prod.snd (Q : _root_.Set ((Fin k → G) × G)) := by
    rintro ⟨a, s⟩ has ⟨b, t⟩ hbt hst
    have hab : a + (fun _ => s) = b + fun _ => t :=
      (Finset.mem_filter.mp has).2.trans (Finset.mem_filter.mp hbt).2.symm
    cases hst
    apply Prod.ext
    · funext i
      exact add_right_cancel (congrFun hab i)
    · rfl
  have hTcard : T.card = Q.card := Finset.card_image_iff.mpr hinj
  have hQpos : (0 : ℝ) < Q.card := by
    have hratio : 0 < ((L.card : ℝ) * S.card) / X.card := by
      apply div_pos
      · exact mul_pos (by exact_mod_cast hL.card_pos) (by exact_mod_cast hS.card_pos)
      · exact_mod_cast hX.card_pos
    exact hratio.trans_le (by simpa only [← hQcard] using hx)
  have hT : T.Nonempty := by
    rw [← Finset.card_pos, hTcard]
    exact_mod_cast hQpos
  refine ⟨x, T, ?_, hT, ?_, ?_⟩
  · intro t ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2
  · rw [← hXcard, hTcard, hQcard]
    exact hx
  · intro t ht
    obtain ⟨⟨a, s⟩, has, hst⟩ := Finset.mem_image.mp ht
    have hax := (Finset.mem_filter.mp has).2
    have ha := (Finset.mem_product.mp (Finset.mem_filter.mp has).1).1
    have heq : (x - fun _ => t) = a := by
      funext i
      have h := congrFun hax i
      change a i + s = x i at h
      change s = t at hst
      simp only [Pi.sub_apply]
      rw [← h, hst, add_sub_cancel_right]
    rw [heq]
    exact ha

end Erdos3.CyclicCrootSisask

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CyclicCrootSisask

open Finset
open scoped BigOperators

variable {N k m : ℕ} [NeZero N]

theorem sum_setAverageTranslate_pow_le {A : Finset (ZMod N)} (hA : A.Nonempty)
    (f : ZMod N → ℝ) (n : ℕ) :
    ∑ x, |setAverageTranslate A f x| ^ n ≤ ∑ x, |f x| ^ n := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  cases n with
  | zero => simp
  | succ n =>
    have hpoint (x : ZMod N) : |setAverageTranslate A f x| ^ (n + 1) ≤
        (∑ a ∈ A, |f (x - a)| ^ (n + 1)) / A.card := by
      have habs : |setAverageTranslate A f x| ≤ (∑ a ∈ A, |f (x - a)|) / A.card := by
        rw [setAverageTranslate, abs_div, abs_of_pos hc]
        exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hc.le
      have hj := pow_sum_div_card_le_sum_pow (s := A)
        (fun a _ => abs_nonneg (f (x - a))) n
      calc
        _ ≤ ((∑ a ∈ A, |f (x - a)|) / A.card) ^ (n + 1) :=
          pow_le_pow_left₀ (abs_nonneg _) habs _
        _ = (∑ a ∈ A, |f (x - a)|) ^ (n + 1) / (A.card : ℝ) ^ n / A.card := by
          rw [div_pow, pow_succ (A.card : ℝ) n, div_mul_eq_div_div]
        _ ≤ _ := div_le_div_of_nonneg_right hj hc.le
    calc
      _ ≤ ∑ x, (∑ a ∈ A, |f (x - a)| ^ (n + 1)) / A.card :=
        Finset.sum_le_sum (fun x _ => hpoint x)
      _ = (∑ a ∈ A, ∑ x, |f (x - a)| ^ (n + 1)) / A.card := by
        rw [← Finset.sum_div, Finset.sum_comm]
      _ = (∑ _a ∈ A, ∑ x, |f x| ^ (n + 1)) / A.card := by
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        exact Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)
      _ = _ := by simp [hc.ne']

theorem sum_centeredTranslate_pow_le {A : Finset (ZMod N)} (hA : A.Nonempty)
    (f : ZMod N → ℝ) (a : ZMod N) (hm : m ≠ 0) :
    ∑ x, |centeredTranslate A f x a| ^ (2 * m) ≤
      2 ^ (2 * m) * ∑ x, |f x| ^ (2 * m) := by
  have hpoint (x : ZMod N) : |centeredTranslate A f x a| ^ (2 * m) ≤
      2 ^ (2 * m - 1) * (|f (x - a)| ^ (2 * m) + |setAverageTranslate A f x| ^ (2 * m)) := by
    apply (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) _).trans
    exact add_pow_le (abs_nonneg _) (abs_nonneg _) _
  have hshift : (∑ x, |f (x - a)| ^ (2 * m)) = ∑ x, |f x| ^ (2 * m) :=
    Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)
  calc
    _ ≤ ∑ x, 2 ^ (2 * m - 1) *
        (|f (x - a)| ^ (2 * m) + |setAverageTranslate A f x| ^ (2 * m)) :=
      Finset.sum_le_sum (fun x _ => hpoint x)
    _ = 2 ^ (2 * m - 1) * ((∑ x, |f x| ^ (2 * m)) +
        ∑ x, |setAverageTranslate A f x| ^ (2 * m)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hshift]
    _ ≤ 2 ^ (2 * m - 1) * ((∑ x, |f x| ^ (2 * m)) + ∑ x, |f x| ^ (2 * m)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (sum_setAverageTranslate_pow_le hA f _)) (by positivity)
    _ = _ := by
      rw [← pow_sub_one_mul (show 2 * m ≠ 0 by omega) (2 : ℝ)]
      ring

theorem global_sampleDeviation_input_moment (sample : Erdos142Periods.Input) {A : Finset (ZMod N)} (hA : A.Nonempty)
    (f : ZMod N → ℝ) (hm : m ≠ 0) :
    ∑ a ∈ (Fintype.piFinset fun _ : Fin k => A), ∑ x, |sampleDeviation A f a x| ^ (2 * m) ≤
      (8 * m) ^ m * k ^ (m - 1) * (A.card : ℝ) ^ k * k *
        (2 ^ (2 * m) * ∑ x, |f x| ^ (2 * m)) := by
  apply ((global_sampleDeviation_moment (k := k) sample) hA f hm).trans
  have hsum (a : Fin k → ZMod N) :
      ∑ x, ∑ i, |centeredTranslate A f x (a i)| ^ (2 * m) ≤
        k * (2 ^ (2 * m) * ∑ x, |f x| ^ (2 * m)) := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ i : Fin k, 2 ^ (2 * m) * ∑ x, |f x| ^ (2 * m) :=
        Finset.sum_le_sum (fun i _ => sum_centeredTranslate_pow_le hA f (a i) hm)
      _ = _ := by simp
  calc
    _ ≤ (8 * m) ^ m * k ^ (m - 1) *
        ∑ _a ∈ (Fintype.piFinset fun _ : Fin k => A), k * (2 ^ (2 * m) * ∑ x, |f x| ^ (2 * m)) := by
      apply mul_le_mul_of_nonneg_left
      · exact Finset.sum_le_sum (fun a _ => hsum a)
      · positivity
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset_const, Nat.cast_pow]
      ring

end Erdos3.CyclicCrootSisask

end

end OAI
end

section
namespace OAI

section

namespace Erdos3.CyclicCrootSisask

open Finset
open scoped BigOperators

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem setAverageTranslate_sub (A : Finset (ZMod N)) (f g : ZMod N → ℝ) (x : ZMod N) :
    setAverageTranslate A (fun y => f y - g y) x =
      setAverageTranslate A f x - setAverageTranslate A g x := by
  simp only [setAverageTranslate, Finset.sum_sub_distrib, sub_div]

omit [NeZero N] in
theorem setAverageTranslate_rightTranslate (A : Finset (ZMod N)) (f : ZMod N → ℝ) (x t : ZMod N) :
    setAverageTranslate A (fun y => f (y + t)) x = setAverageTranslate A f (x + t) := by
  unfold setAverageTranslate
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  change f (x - a + t) = f (x + t - a)
  rw [show x - a + t = x + t - a by abel]

omit [NeZero N] in
theorem setAverageTranslate_abs_pow_le {A : Finset (ZMod N)} (hA : A.Nonempty)
    (f : ZMod N → ℝ) (x : ZMod N) (n : ℕ) :
    |setAverageTranslate A f x| ^ n ≤ (∑ a ∈ A, |f (x - a)| ^ n) / A.card := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  cases n with
  | zero => simp [hc.ne']
  | succ n =>
    have habs : |setAverageTranslate A f x| ≤ (∑ a ∈ A, |f (x - a)|) / A.card := by
      rw [setAverageTranslate, abs_div, abs_of_pos hc]
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hc.le
    have hj := pow_sum_div_card_le_sum_pow (s := A) (fun a _ => abs_nonneg (f (x - a))) n
    calc
      _ ≤ ((∑ a ∈ A, |f (x - a)|) / A.card) ^ (n + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) habs _
      _ = (∑ a ∈ A, |f (x - a)|) ^ (n + 1) / (A.card : ℝ) ^ n / A.card := by
        rw [div_pow, pow_succ (A.card : ℝ) n, div_mul_eq_div_div]
      _ ≤ _ := div_le_div_of_nonneg_right hj hc.le

theorem setAverageTranslate_abs_pow_le_total {A : Finset (ZMod N)} (hA : A.Nonempty)
    (f : ZMod N → ℝ) (x : ZMod N) (n : ℕ) :
    |setAverageTranslate A f x| ^ n ≤ (∑ y, |f y| ^ n) / A.card := by
  apply (setAverageTranslate_abs_pow_le hA f x n).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ y, |f (x - y)| ^ n := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ A) (fun _ _ _ => by positivity)
    _ = _ := Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)

theorem convolution_period_moment_bound {L : Finset (ZMod N)} (hL : L.Nonempty)
    (u : ZMod N → ℝ) (t x : ZMod N) (n : ℕ) {E : ℝ}
    (hperiod : ∑ y, |u (y + t) - u y| ^ n ≤ E) :
    |setAverageTranslate L u (x + t) - setAverageTranslate L u x| ^ n ≤ E / L.card := by
  have h := setAverageTranslate_abs_pow_le_total hL (fun y => u (y + t) - u y) x n
  rw [setAverageTranslate_sub, setAverageTranslate_rightTranslate] at h
  exact h.trans (div_le_div_of_nonneg_right hperiod (Nat.cast_nonneg _))

def realSetIndicator (M : Finset (ZMod N)) (x : ZMod N) : ℝ := if x ∈ M then 1 else 0

theorem sum_realSetIndicator_moment (M : Finset (ZMod N)) {n : ℕ} (hn : n ≠ 0) :
    (∑ x, |realSetIndicator M x| ^ n) = (M.card : ℝ) := by
  have hp (x : ZMod N) : |realSetIndicator M x| ^ n = if x ∈ M then 1 else 0 := by
    by_cases hx : x ∈ M <;> simp [realSetIndicator, hx, hn]
  simp only [hp]
  simp

theorem triple_period_moment_bound {L : Finset (ZMod N)} (hL : L.Nonempty)
    (A M : Finset (ZMod N)) (t x : ZMod N) {n : ℕ} (hn : n ≠ 0) {epsilon : ℝ}
    (hperiod : ∑ y,
      |setAverageTranslate A (realSetIndicator M) (y + t) -
        setAverageTranslate A (realSetIndicator M) y| ^ n ≤
          epsilon ^ n * ∑ y, |realSetIndicator M y| ^ n) :
    |setAverageTranslate L (setAverageTranslate A (realSetIndicator M)) (x + t) -
      setAverageTranslate L (setAverageTranslate A (realSetIndicator M)) x| ^ n ≤
        epsilon ^ n * ((M.card : ℝ) / L.card) := by
  have h := convolution_period_moment_bound hL
    (setAverageTranslate A (realSetIndicator M)) t x n hperiod
  simpa only [sum_realSetIndicator_moment M hn, mul_div_assoc] using h

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3.CyclicCrootSisask

open Finset
open scoped BigOperators

theorem half_card_le_filter_of_sum_le {ι : Type*} (S : Finset ι) (g : ι → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ a ∈ S, 0 ≤ g a)
    (htotal : ∑ a ∈ S, g a ≤ (1 / 2 : ℝ) * C * S.card) :
    (S.card : ℝ) / 2 ≤ (S.filter (fun a => g a ≤ C)).card := by
  classical
  by_cases hpos : 0 < C
  · have h := markov_card_good hpos hg htotal
    norm_num at h
    simpa only [div_eq_mul_inv, mul_comm, one_mul] using h
  · have hzero : C = 0 := le_antisymm (not_lt.mp hpos) hC
    have hsum : ∑ a ∈ S, g a = 0 := by
      apply le_antisymm
      · simpa only [hzero, mul_zero, zero_mul] using htotal
      · exact Finset.sum_nonneg hg
    have hpoint := (Finset.sum_eq_zero_iff_of_nonneg hg).mp hsum
    have hfilter : S.filter (fun a => g a ≤ C) = S := by
      apply Finset.filter_eq_self.mpr
      intro a ha
      rw [hpoint a ha, hzero]
    rw [hfilter]
    have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    linarith

variable {N k m : ℕ} [NeZero N]

theorem half_samples_good_input_moment (sample : Erdos142Periods.Input) {A : Finset (ZMod N)} (hA : A.Nonempty)
    (f : ZMod N → ℝ) (hm : m ≠ 0) :
    (A.card : ℝ) ^ k / 2 ≤
      (goodSamples A f k m (samplingMomentCost m k * ∑ x, |f x| ^ (2 * m))).card := by
  let C := samplingMomentCost m k * ∑ x, |f x| ^ (2 * m)
  have hC : 0 ≤ C := mul_nonneg (samplingMomentCost_nonneg _ _)
    (Finset.sum_nonneg (fun _ _ => by positivity))
  have htotal : ∑ a ∈ (Fintype.piFinset fun _ : Fin k => A), ∑ x, |sampleDeviation A f a x| ^ (2 * m) ≤
      (1 / 2 : ℝ) * C * ((Fintype.piFinset fun _ : Fin k => A)).card := by
    apply ((global_sampleDeviation_input_moment (k := k) sample) hA f hm).trans_eq
    simp only [C, samplingMomentCost, Fintype.card_piFinset_const, Nat.cast_pow]
    ring
  have h := half_card_le_filter_of_sum_le ((Fintype.piFinset fun _ : Fin k => A))
    (fun a => ∑ x, |sampleDeviation A f a x| ^ (2 * m)) hC
    (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) htotal
  simpa only [goodSamples, C, Fintype.card_piFinset_const, Nat.cast_pow] using h

theorem goodSamples_relative_moment_bound {A : Finset (ZMod N)} {f : ZMod N → ℝ}
    (hm : 0 < m) (hk : 0 < k) {epsilon : ℝ}
    (hsize : 256 * (m : ℝ) ≤ epsilon ^ 2 * k)
    {a : Fin k → ZMod N} {t : ZMod N}
    (ha : a ∈ goodSamples A f k m (samplingMomentCost m k * ∑ x, |f x| ^ (2 * m)))
    (hat : (a - fun _ => t) ∈
      goodSamples A f k m (samplingMomentCost m k * ∑ x, |f x| ^ (2 * m))) :
    ∑ x, |setAverageTranslate A f (x + t) - setAverageTranslate A f x| ^ (2 * m) ≤
      epsilon ^ (2 * m) * ∑ x, |f x| ^ (2 * m) := by
  have hraw := goodSamples_give_almost_period ha hat
  have hbudget := samplingMomentCost_error hm hsize
  have hS : (0 : ℝ) ≤ ∑ x, |f x| ^ (2 * m) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hupper := mul_le_mul_of_nonneg_right hbudget hS
  have hfinal : (k : ℝ) ^ (2 * m) *
      (∑ x, |setAverageTranslate A f (x + t) - setAverageTranslate A f x| ^ (2 * m)) ≤
        (k : ℝ) ^ (2 * m) * (epsilon ^ (2 * m) * ∑ x, |f x| ^ (2 * m)) := by
    apply hraw.trans
    simpa only [mul_assoc] using hupper
  exact le_of_mul_le_mul_left hfinal (pow_pos (by exact_mod_cast hk) _)

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3.CyclicCrootSisask

variable {N : ℕ}

noncomputable def convolutionMomentOrder (M L : Finset (ZMod N)) : ℕ :=
  ⌈1 + Real.log (max 1 ((M.card : ℝ) / L.card))⌉₊

theorem convolutionMomentOrder_pos (M L : Finset (ZMod N)) :
    0 < convolutionMomentOrder M L := by
  apply Nat.ceil_pos.mpr
  have h := Real.log_nonneg (le_max_left 1 ((M.card : ℝ) / L.card))
  linarith

theorem cardinal_ratio_le_exp_momentOrder (M L : Finset (ZMod N)) :
    (M.card : ℝ) / L.card ≤ Real.exp (2 * (convolutionMomentOrder M L : ℝ)) := by
  let R : ℝ := max 1 ((M.card : ℝ) / L.card)
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hceil : 1 + Real.log R ≤ (convolutionMomentOrder M L : ℝ) := Nat.le_ceil _
  have hm : (0 : ℝ) ≤ convolutionMomentOrder M L := Nat.cast_nonneg _
  calc
    _ ≤ R := le_max_right _ _
    _ = Real.exp (Real.log R) := (Real.exp_log hR).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem convolution_moment_to_pointwise (M L : Finset (ZMod N)) {delta z : ℝ}
    (hdelta : 0 < delta)
    (hz : |z| ^ (2 * convolutionMomentOrder M L) ≤
      (delta / Real.exp 1) ^ (2 * convolutionMomentOrder M L) * ((M.card : ℝ) / L.card)) :
    |z| ≤ delta := by
  let m := convolutionMomentOrder M L
  have hm : 0 < m := convolutionMomentOrder_pos M L
  have hexp : Real.exp (2 * (m : ℝ)) = Real.exp 1 ^ (2 * m) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 (2 * m)
  apply le_of_pow_le_pow_left₀ (show 2 * m ≠ 0 by omega) hdelta.le
  calc
    _ ≤ (delta / Real.exp 1) ^ (2 * m) * ((M.card : ℝ) / L.card) := hz
    _ ≤ (delta / Real.exp 1) ^ (2 * m) * Real.exp (2 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left (cardinal_ratio_le_exp_momentOrder M L) (by positivity)
    _ = delta ^ (2 * m) := by
      rw [hexp, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (Real.exp_ne_zero _))]

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3.CyclicCrootSisask

open Finset
open scoped BigOperators

variable {N : ℕ}

theorem setAverageTranslate_approx_of_shifts {A : Finset (ZMod N)} (hA : A.Nonempty)
    (u : ZMod N → ℝ) {delta : ℝ}
    (hshift : ∀ t ∈ A, ∀ x, |u (x + t) - u x| ≤ delta) (x : ZMod N) :
    |setAverageTranslate A u x - u x| ≤ delta := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have heq : setAverageTranslate A u x - u x =
      (∑ t ∈ A, (u (x - t) - u x)) / A.card := by
    rw [setAverageTranslate, Finset.sum_sub_distrib, sub_div]
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hpoint (t : ZMod N) (ht : t ∈ A) : |u (x - t) - u x| ≤ delta := by
    have h := hshift t ht (x - t)
    simpa only [sub_add_cancel, abs_sub_comm] using h
  rw [heq, abs_div, abs_of_pos hc]
  calc
    _ ≤ (∑ t ∈ A, |u (x - t) - u x|) / A.card :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hc.le
    _ ≤ (∑ _t ∈ A, delta) / A.card :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum hpoint) hc.le
    _ = delta := by simp [hc.ne']

noncomputable def iteratedSetAverage (A : Finset (ZMod N)) (u : ZMod N → ℝ) :
    ℕ → ZMod N → ℝ
  | 0 => u
  | n + 1 => setAverageTranslate A (iteratedSetAverage A u n)

theorem iteratedSetAverage_uniform_error {A : Finset (ZMod N)} (hA : A.Nonempty)
    (u : ZMod N → ℝ) {delta : ℝ} (hdelta : 0 ≤ delta)
    (hstep : ∀ x, |setAverageTranslate A u x - u x| ≤ delta) (n : ℕ) :
    ∀ x, |iteratedSetAverage A u n x - u x| ≤ n * delta := by
  induction n with
  | zero => intro x; simp [iteratedSetAverage]
  | succ n ih =>
    intro x
    change |setAverageTranslate A (iteratedSetAverage A u n) x - u x| ≤ _
    have herror : |setAverageTranslate A (iteratedSetAverage A u n) x - setAverageTranslate A u x| ≤
        n * delta := by
      rw [← setAverageTranslate_sub]
      exact abs_setAverageTranslate_le hA (fun y => iteratedSetAverage A u n y - u y)
        (mul_nonneg (Nat.cast_nonneg _) hdelta) ih x
    calc
      _ = |(setAverageTranslate A (iteratedSetAverage A u n) x - setAverageTranslate A u x) +
          (setAverageTranslate A u x - u x)| := by congr 1; ring
      _ ≤ |setAverageTranslate A (iteratedSetAverage A u n) x - setAverageTranslate A u x| +
          |setAverageTranslate A u x - u x| := abs_add_le _ _
      _ ≤ n * delta + delta := add_le_add herror (hstep x)
      _ = _ := by push_cast; ring

theorem iteratedSetAverage_approx_of_shifts {A : Finset (ZMod N)} (hA : A.Nonempty)
    (u : ZMod N → ℝ) {delta : ℝ} (hdelta : 0 ≤ delta)
    (hshift : ∀ t ∈ A, ∀ x, |u (x + t) - u x| ≤ delta) (n : ℕ) (x : ZMod N) :
    |iteratedSetAverage A u n x - u x| ≤ n * delta :=
  iteratedSetAverage_uniform_error hA u hdelta (setAverageTranslate_approx_of_shifts hA u hshift) n x

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3.CyclicCrootSisask

open Finset
open scoped BigOperators Pointwise

variable {N : ℕ} [NeZero N]

theorem exists_local_almostPeriods (sample : Erdos142Periods.Input) {A S : Finset (ZMod N)}
    (hA : A.Nonempty) (hS : S.Nonempty) (f : ZMod N → ℝ)
    {m : ℕ} (hm : 0 < m) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    let k := crootSisaskSampleSize m epsilon
    ∃ T : Finset (ZMod N), T ⊆ S ∧ T.Nonempty ∧
      (((A.card : ℝ) ^ k / 2 * S.card) / ((A + S).card : ℝ) ^ k ≤ T.card) ∧
      ∀ s ∈ T, ∀ t ∈ T,
        ∑ x, |setAverageTranslate A f (x + (t - s)) - setAverageTranslate A f x| ^ (2 * m) ≤
          epsilon ^ (2 * m) * ∑ x, |f x| ^ (2 * m) := by
  classical
  intro k
  let C := samplingMomentCost m k * ∑ x, |f x| ^ (2 * m)
  let L := goodSamples A f k m C
  have hhalf : (A.card : ℝ) ^ k / 2 ≤ L.card := (half_samples_good_input_moment sample) hA f hm.ne'
  have hLpos : (0 : ℝ) < L.card :=
    (div_pos (pow_pos (by exact_mod_cast hA.card_pos) _) (by norm_num)).trans_le hhalf
  have hL : L.Nonempty := Finset.card_pos.mp (by exact_mod_cast hLpos)
  have hLA : L ⊆ (Fintype.piFinset fun _ : Fin k => A) := Finset.filter_subset _ _
  obtain ⟨x, T, hTS, hT, hcount, hgood⟩ := exists_local_shift_fiber hA hS L hL hLA
  refine ⟨T, hTS, hT, ?_, ?_⟩
  · apply le_trans _ hcount
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)) (by positivity)
  · intro s hs t ht
    have hbase : (x - fun _ => s) ∈ goodSamples A f k m C := hgood s hs
    have hshift : ((x - fun _ => s) - fun _ => t - s) ∈ goodSamples A f k m C := by
      have heq : ((x - fun _ => s) - fun _ => t - s) = x - fun _ => t := by
        funext i
        simp only [Pi.sub_apply]
        abel
      rw [heq]
      exact hgood t ht
    exact goodSamples_relative_moment_bound hm (crootSisaskSampleSize_pos hm hepsilon)
      (crootSisaskSampleSize_bound m hepsilon) hbase hshift

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3.CyclicCrootSisask

open scoped BigOperators Pointwise

variable {N : ℕ} [NeZero N]

theorem exists_local_triple_almostPeriods (sample : Erdos142Periods.Input) {A S L : Finset (ZMod N)}
    (hA : A.Nonempty) (hS : S.Nonempty) (hL : L.Nonempty)
    (M : Finset (ZMod N)) {delta : ℝ} (hdelta : 0 < delta) :
    let m := convolutionMomentOrder M L
    let k := crootSisaskSampleSize m (delta / Real.exp 1)
    ∃ T : Finset (ZMod N), T ⊆ S ∧ T.Nonempty ∧
      (((A.card : ℝ) ^ k / 2 * S.card) / ((A + S).card : ℝ) ^ k ≤ T.card) ∧
      ∀ s ∈ T, ∀ t ∈ T, ∀ x : ZMod N,
        |setAverageTranslate L (setAverageTranslate A (realSetIndicator M)) (x + (t - s)) -
          setAverageTranslate L (setAverageTranslate A (realSetIndicator M)) x| ≤ delta := by
  intro m k
  obtain ⟨T, hTS, hT, hcount, hperiod⟩ := (exists_local_almostPeriods sample) hA hS (realSetIndicator M)
    (convolutionMomentOrder_pos M L) (div_pos hdelta (Real.exp_pos _))
  refine ⟨T, hTS, hT, hcount, ?_⟩
  intro s hs t ht x
  apply convolution_moment_to_pointwise M L hdelta
  exact triple_period_moment_bound hL A M (t - s) x
    (show 2 * m ≠ 0 by have := convolutionMomentOrder_pos M L; dsimp only [m]; omega)
    (hperiod s hs t ht)

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3.CyclicCrootSisask

open Finset
open scoped BigOperators Pointwise

variable {N : ℕ} [NeZero N]

theorem exists_local_boosted_triple_almostPeriods (sample : Erdos142Periods.Input) {A S L : Finset (ZMod N)}
    (hA : A.Nonempty) (hS : S.Nonempty) (hL : L.Nonempty)
    (M : Finset (ZMod N)) (q : ℕ) (hq : 0 < q) {delta : ℝ} (hdelta : 0 < delta) :
    let m := convolutionMomentOrder M L
    let k := crootSisaskSampleSize m ((delta / q) / Real.exp 1)
    let u := setAverageTranslate L (setAverageTranslate A (realSetIndicator M))
    ∃ (T X : Finset (ZMod N)) (z : ZMod N), T ⊆ S ∧ z ∈ T ∧
      X = T.map (Equiv.subRight z).toEmbedding ∧ 0 ∈ X ∧ X ⊆ S - S ∧
      (((A.card : ℝ) ^ k / 2 * S.card) / ((A + S).card : ℝ) ^ k ≤ T.card) ∧
      ∀ x, |iteratedSetAverage X u q x - u x| ≤ delta := by
  intro m k u
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hdeltaq : 0 < delta / (q : ℝ) := div_pos hdelta hqR
  obtain ⟨T, hTS, hT, hcount, hperiod⟩ := (exists_local_triple_almostPeriods sample) hA hS hL M hdeltaq
  obtain ⟨z, hz⟩ := hT
  let X := T.map (Equiv.subRight z).toEmbedding
  have hzero : (0 : ZMod N) ∈ X := by
    apply Finset.mem_map.mpr
    exact ⟨z, hz, sub_self z⟩
  have hXS : X ⊆ S - S := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    exact Finset.sub_mem_sub (hTS ha) (hTS hz)
  refine ⟨T, X, z, hTS, hz, rfl, hzero, hXS, hcount, ?_⟩
  have hshift : ∀ t ∈ X, ∀ x, |u (x + t) - u x| ≤ delta / (q : ℝ) := by
    intro t ht x
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    exact hperiod z hz a ha x
  intro x
  have h := iteratedSetAverage_approx_of_shifts (show X.Nonempty from ⟨0, hzero⟩)
    u hdeltaq.le hshift q x
  have hcancel : (q : ℝ) * (delta / q) = delta := by field_simp
  exact h.trans_eq hcancel

end Erdos3.CyclicCrootSisask

end

end OAI
end

open Real OAI.Erdos3.CyclicCrootSisask
open scoped BigOperators Pointwise

private theorem iterate_average {N : ℕ} (X : Finset (ZMod N)) (u : ZMod N → ℝ) (q : ℕ) :
    (setAverageTranslate X)^[q] u = iteratedSetAverage X u q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro sample N _ A S L M hA hS hL q hq e he m k a u
  obtain ⟨T,X,z,hTS,hz,rfl,_,_,hcount,good⟩ :=
    exists_local_boosted_triple_almostPeriods sample hA hS hL M q hq he
  refine ⟨T,hTS,z,hz,hcount,?_⟩
  intro x
  change |((setAverageTranslate (T.map (Equiv.subRight z).toEmbedding))^[q] u) x - u x| ≤ e
  rw [iterate_average]
  exact good x
