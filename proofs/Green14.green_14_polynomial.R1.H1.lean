import OMAReductions.R_Green14_green_14_polynomial_R1
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

namespace OMA.Hunter

open Finset BigOperators Filter Set Topology
open scoped Classical Matrix

/-! ## Section 1: Distance to integers and finite prime-grid embeddings -/

noncomputable def tdist (r : ℝ) : ℝ := |r - (round r : ℝ)|

lemma tdist_le_abs_sub_int (r : ℝ) (m : ℤ) : tdist r ≤ |r - (m : ℝ)| := by
  unfold tdist
  by_cases h : round r = m
  · rw [h]
  · have h1 : (1 : ℤ) ≤ |round r - m| := by rw [le_abs]; omega
    have h2 : (1 : ℝ) ≤ |(round r : ℝ) - (m : ℝ)| := by exact_mod_cast h1
    have h3 : |r - (round r : ℝ)| ≤ 1 / 2 := abs_sub_round r
    have h4 : |(round r : ℝ) - (m : ℝ)| ≤ |r - (round r : ℝ)| + |r - (m : ℝ)| := by
      have eq : (round r : ℝ) - (m : ℝ) = ((round r : ℝ) - r) + (r - (m : ℝ)) := by ring
      rw [eq]
      calc |((round r : ℝ) - r) + (r - (m : ℝ))|
          ≤ |(round r : ℝ) - r| + |r - (m : ℝ)| := abs_add_le _ _
        _ = |r - (round r : ℝ)| + |r - (m : ℝ)| := by rw [abs_sub_comm]
    linarith

lemma tdist_le_abs (r : ℝ) : tdist r ≤ |r| := by
  simpa using tdist_le_abs_sub_int r 0

lemma tdist_add_int (r : ℝ) (m : ℤ) : tdist (r + (m : ℝ)) = tdist r := by
  apply le_antisymm
  · have h := tdist_le_abs_sub_int (r + (m : ℝ)) (round r + m)
    simpa [tdist, Int.cast_add, add_sub_add_right_eq_sub] using h
  · have h := tdist_le_abs_sub_int r (round (r + (m : ℝ)) - m)
    have eq : r - ((round (r + (m : ℝ)) - m : ℤ) : ℝ) =
        (r + (m : ℝ)) - (round (r + (m : ℝ)) : ℝ) := by push_cast; ring
    rw [eq] at h
    exact h

lemma tdist_eq_of_sub_int {x y : ℝ} (m : ℤ) (h : x - y = (m : ℝ)) : tdist x = tdist y := by
  have : x = y + (m : ℝ) := by linarith
  rw [this, tdist_add_int]

lemma tdist_add_le (x y : ℝ) : tdist (x + y) ≤ tdist x + tdist y := by
  have h := tdist_le_abs_sub_int (x + y) (round x + round y)
  have eq : x + y - ((round x + round y : ℤ) : ℝ) =
      (x - (round x : ℝ)) + (y - (round y : ℝ)) := by push_cast; ring
  rw [eq] at h
  exact h.trans (abs_add_le _ _)

lemma tdist_int_mul_le (n : ℤ) (x : ℝ) : tdist ((n : ℝ) * x) ≤ |(n : ℝ)| * tdist x := by
  have h := tdist_le_abs_sub_int ((n : ℝ) * x) (n * round x)
  have eq : (n : ℝ) * x - ((n * round x : ℤ) : ℝ) = (n : ℝ) * (x - (round x : ℝ)) := by
    push_cast; ring
  rw [eq, abs_mul] at h
  exact h

lemma tdist_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    tdist (∑ i ∈ s, f i) ≤ ∑ i ∈ s, tdist (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [tdist]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (tdist_add_le _ _).trans (add_le_add le_rfl ih)

lemma tdist_eq_abs_of_le_half {r : ℝ} (h : |r| ≤ 1 / 2) : tdist r = |r| := by
  apply le_antisymm (tdist_le_abs r)
  unfold tdist
  by_cases hr : round r = 0
  · simp [hr]
  · have h1 : (1 : ℤ) ≤ |round r| := by rw [le_abs]; omega
    have h2 : (1 : ℝ) ≤ |(round r : ℝ)| := by exact_mod_cast h1
    have h3 : |(round r : ℝ)| ≤ |r - (round r : ℝ)| + |r| := by
      have eq : (round r : ℝ) = ((round r : ℝ) - r) + r := by ring
      calc |(round r : ℝ)| = |((round r : ℝ) - r) + r| := by congr 1
        _ ≤ |(round r : ℝ) - r| + |r| := abs_add_le _ _
        _ = |r - (round r : ℝ)| + |r| := by rw [abs_sub_comm]
    linarith

lemma tdist_fract_lt_of_same_interval {a b c δ : ℝ}
    (ha1 : c ≤ Int.fract a) (ha2 : Int.fract a < c + δ)
    (hb1 : c ≤ Int.fract b) (hb2 : Int.fract b < c + δ) :
    tdist (a - b) < δ := by
  have hsub : (a - b) - (Int.fract a - Int.fract b) = ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) := by
    simp only [Int.fract, Int.cast_sub]; ring
  rw [tdist_eq_of_sub_int (⌊a⌋ - ⌊b⌋) hsub]
  refine (tdist_le_abs _).trans_lt ?_
  rw [abs_lt]; constructor <;> linarith

noncomputable def embed (P : ℕ) (a : ZMod P) : ℝ := (a.val : ℝ) / (P : ℝ)

lemma embed_intCast_sub {P : ℕ} [NeZero P] (n : ℤ) :
    ∃ m : ℤ, embed P (n : ZMod P) - (n : ℝ) / (P : ℝ) = (m : ℝ) := by
  have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  have hmod : ((n : ZMod P).val : ℤ) = n % (P : ℤ) := ZMod.val_intCast n
  refine ⟨-(n / (P : ℤ)), ?_⟩
  unfold embed
  have hdiv : (P : ℤ) * (n / (P : ℤ)) + n % (P : ℤ) = n := Int.mul_ediv_add_emod n (P : ℤ)
  have hdivR : (P : ℝ) * ((n / (P : ℤ) : ℤ) : ℝ) + ((n % (P : ℤ) : ℤ) : ℝ) = (n : ℝ) := by
    exact_mod_cast hdiv
  have hvalR : ((n : ZMod P).val : ℝ) = ((n % (P : ℤ) : ℤ) : ℝ) := by exact_mod_cast hmod
  rw [hvalR]
  field_simp [hP]
  push_cast
  linarith

lemma embed_add_sub {P : ℕ} [NeZero P] (a b : ZMod P) :
    ∃ m : ℤ, embed P (a + b) - (embed P a + embed P b) = (m : ℝ) := by
  have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  have hval : (a + b).val = (a.val + b.val) % P := ZMod.val_add a b
  let q : ℕ := (a.val + b.val) / P
  refine ⟨-(q : ℤ), ?_⟩
  unfold embed
  rw [hval]
  have hdiv : P * q + (a.val + b.val) % P = a.val + b.val := by
    dsimp only [q]; linarith [Nat.div_add_mod (a.val + b.val) P]
  have hdivR : (P : ℝ) * (q : ℝ) + (((a.val + b.val) % P : ℕ) : ℝ) =
      (a.val : ℝ) + (b.val : ℝ) := by exact_mod_cast hdiv
  field_simp [hP]
  rw [Int.cast_neg, Int.cast_natCast]
  linarith

lemma embed_int_mul_sub {P : ℕ} [NeZero P] (c : ℤ) (a : ZMod P) :
    ∃ m : ℤ, embed P ((c : ZMod P) * a) - (c : ℝ) * embed P a = (m : ℝ) := by
  have heq : (c : ZMod P) * a = ((c * (a.val : ℤ) : ℤ) : ZMod P) := by
    simp [Int.cast_mul]
  rw [heq]
  obtain ⟨m, hm⟩ := embed_intCast_sub (P := P) (c * (a.val : ℤ))
  refine ⟨m, ?_⟩
  unfold embed at hm ⊢
  have hr : ((c * (a.val : ℤ) : ℤ) : ℝ) / (P : ℝ) = (c : ℝ) * ((a.val : ℝ) / (P : ℝ)) := by
    push_cast; ring
  rw [← hr]
  exact hm

lemma embed_sum_int_mul_sub {P : ℕ} [NeZero P] {ι : Type*} (s : Finset ι)
    (c : ι → ℤ) (x : ι → ZMod P) :
    ∃ m : ℤ, embed P (∑ i ∈ s, (c i : ZMod P) * x i) - ∑ i ∈ s, (c i : ℝ) * embed P (x i) = (m : ℝ) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [embed]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    obtain ⟨m1, hm1⟩ := embed_add_sub (P := P) ((c a : ZMod P) * x a) (∑ i ∈ s, (c i : ZMod P) * x i)
    obtain ⟨m2, hm2⟩ := embed_int_mul_sub (P := P) (c a) (x a)
    obtain ⟨m3, hm3⟩ := ih
    exact ⟨m1 + m2 + m3, by push_cast; linarith⟩

lemma card_zmod_tdist_le {P : ℕ} [NeZero P] {τ : ℝ} (_hτ : 0 ≤ τ) :
    (Finset.univ.filter (fun a : ZMod P => tdist (embed P a) ≤ τ)).card ≤
      2 * Nat.floor (τ * P) + 1 := by
  have hPpos : 0 < P := NeZero.pos P
  have hP : (0 : ℝ) < P := by exact_mod_cast hPpos
  let L := Nat.floor (τ * P)
  let S : Finset (ZMod P) :=
    (Finset.range (L + 1)).image (fun k : ℕ => (k : ZMod P)) ∪
    (Finset.Icc 1 L).image (fun k : ℕ => ((P - k : ℕ) : ZMod P))
  have hsub : Finset.univ.filter (fun a : ZMod P => tdist (embed P a) ≤ τ) ⊆ S := by
    intro a ha
    have htd : tdist (embed P a) ≤ τ := (Finset.mem_filter.mp ha).2
    have hval_lt : a.val < P := ZMod.val_lt a
    have h0 : 0 ≤ (a.val : ℝ) / (P : ℝ) := div_nonneg (Nat.cast_nonneg _) hP.le
    have h1 : (a.val : ℝ) / (P : ℝ) < 1 := (div_lt_one hP).mpr (by exact_mod_cast hval_lt)
    rw [Finset.mem_union]
    by_cases hhalf : (a.val : ℝ) / (P : ℝ) ≤ 1 / 2
    · left
      have hteq : tdist (embed P a) = (a.val : ℝ) / (P : ℝ) := by
        unfold embed
        rw [tdist_eq_abs_of_le_half (by rw [abs_of_nonneg h0]; exact hhalf), abs_of_nonneg h0]
      rw [hteq] at htd
      have hle : (a.val : ℝ) ≤ τ * P := (div_le_iff₀ hP).mp htd
      exact Finset.mem_image.mpr ⟨a.val, Finset.mem_range.mpr (by have := Nat.le_floor hle; omega),
        ZMod.natCast_zmod_val a⟩
    · right
      push Not at hhalf
      have hneg_le : |((a.val : ℝ) / (P : ℝ) - 1)| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith
      have hteq : tdist (embed P a) = 1 - (a.val : ℝ) / (P : ℝ) := by
        have hs := tdist_eq_of_sub_int (x := embed P a) (y := embed P a - 1) 1 (by ring)
        rw [hs, tdist_eq_abs_of_le_half (by simpa [embed] using hneg_le)]
        unfold embed
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [hteq] at htd
      have hle : ((P - a.val : ℕ) : ℝ) ≤ τ * P := by
        rw [Nat.cast_sub hval_lt.le]
        have := mul_le_mul_of_nonneg_right htd hP.le
        field_simp [hP.ne'] at this
        linarith
      refine Finset.mem_image.mpr ⟨P - a.val, Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hle⟩, ?_⟩
      have hsub_eq : P - (P - a.val) = a.val := by omega
      rw [hsub_eq, ZMod.natCast_zmod_val a]
  calc (Finset.univ.filter (fun a : ZMod P => tdist (embed P a) ≤ τ)).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ ((Finset.range (L + 1)).image (fun k : ℕ => (k : ZMod P))).card +
        ((Finset.Icc 1 L).image (fun k : ℕ => ((P - k : ℕ) : ZMod P))).card :=
          Finset.card_union_le _ _
    _ ≤ (Finset.range (L + 1)).card + (Finset.Icc 1 L).card :=
          add_le_add Finset.card_image_le Finset.card_image_le
    _ = (L + 1) + L := by simp
    _ = 2 * L + 1 := by omega

lemma card_zmod_fract_in_interval {P G : ℕ} [NeZero P] (hG : 1 ≤ G) (hPG : G ≤ P)
    (k : Fin G) (β : ℝ) :
    P / G ≤ (Finset.univ.filter (fun a : ZMod P =>
      ((k : ℕ) : ℝ) / (G : ℝ) ≤ Int.fract (embed P a + β) ∧
      Int.fract (embed P a + β) < (((k : ℕ) + 1 : ℕ) : ℝ) / (G : ℝ))).card := by
  have hPpos : 0 < P := NeZero.pos P
  have hP : (0 : ℝ) < P := by exact_mod_cast hPpos
  have hGpos : (0 : ℝ) < G := by exact_mod_cast (show 0 < G by omega)
  let L := P / G
  have hLP : L ≤ P := Nat.div_le_self P G
  let c : ℝ := ((k : ℕ) : ℝ) / (G : ℝ)
  have hc0 : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) hGpos.le
  have hc1 : c + 1 / (G : ℝ) ≤ 1 := by
    dsimp only [c]
    rw [← add_div, div_le_one hGpos]
    have : (k : ℕ) + 1 ≤ G := k.isLt
    exact_mod_cast this
  let m0 : ℤ := ⌈(P : ℝ) * (c - β)⌉
  let f : Fin L → ZMod P := fun r => ((m0 + (r : ℕ) : ℤ) : ZMod P)
  have hf_inj : Function.Injective f := by
    intro r1 r2 hr
    dsimp only [f] at hr
    have hdiff : ((((r1 : ℕ) : ℤ) - ((r2 : ℕ) : ℤ) : ℤ) : ZMod P) = 0 := by
      have hsub : ((m0 + (r1 : ℕ) : ℤ) : ZMod P) - ((m0 + (r2 : ℕ) : ℤ) : ZMod P) = 0 :=
        sub_eq_zero.mpr hr
      have heq : (m0 + (r1 : ℕ) : ℤ) - (m0 + (r2 : ℕ) : ℤ) = ((r1 : ℕ) : ℤ) - ((r2 : ℕ) : ℤ) := by ring
      rw [← heq, Int.cast_sub]
      exact hsub
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hdiff
    obtain ⟨q, hq⟩ := hdiff
    have h1 := r1.isLt
    have h2 := r2.isLt
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    apply Fin.ext
    omega
  have hf_mem : ∀ r : Fin L,
      c ≤ Int.fract (embed P (f r) + β) ∧ Int.fract (embed P (f r) + β) < c + 1 / (G : ℝ) := by
    intro r
    obtain ⟨m, hm⟩ := embed_intCast_sub (P := P) (m0 + (r : ℕ))
    have hfr_eq : Int.fract (embed P (f r) + β) =
        Int.fract (((m0 + (r : ℕ) : ℤ) : ℝ) / (P : ℝ) + β) := by
      have hadd : embed P (f r) + β = (((m0 + (r : ℕ) : ℤ) : ℝ) / (P : ℝ) + β) + (m : ℝ) := by
        dsimp only [f]; linarith
      rw [hadd, Int.fract_add_intCast]
    rw [hfr_eq]
    have hm0_ge : (P : ℝ) * (c - β) ≤ (m0 : ℝ) := Int.le_ceil _
    have hm0_lt : (m0 : ℝ) < (P : ℝ) * (c - β) + 1 := Int.ceil_lt_add_one _
    have hr_lt : ((r : ℕ) + 1 : ℝ) ≤ (L : ℝ) := by
      have : (r : ℕ) + 1 ≤ L := r.isLt; exact_mod_cast this
    have hLP_le : (L : ℝ) / (P : ℝ) ≤ 1 / (G : ℝ) := by
      rw [div_le_div_iff₀ hP hGpos]
      have : (L : ℝ) * (G : ℝ) ≤ (P : ℝ) := by exact_mod_cast Nat.div_mul_le_self P G
      linarith
    have hlo : c ≤ ((m0 + (r : ℕ) : ℤ) : ℝ) / (P : ℝ) + β := by
      rw [← sub_le_iff_le_add, le_div_iff₀ hP]
      push_cast
      have hr0 : (0 : ℝ) ≤ (r : ℕ) := Nat.cast_nonneg _
      nlinarith
    have hhi : ((m0 + (r : ℕ) : ℤ) : ℝ) / (P : ℝ) + β < c + 1 / (G : ℝ) := by
      have hstep1 : ((m0 + (r : ℕ) : ℤ) : ℝ) / (P : ℝ) + β < c + ((r : ℕ) + 1 : ℝ) / (P : ℝ) := by
        have : ((m0 + (r : ℕ) : ℤ) : ℝ) + β * (P : ℝ) < c * (P : ℝ) + ((r : ℕ) + 1 : ℝ) := by
          push_cast; linarith
        have := div_lt_div_of_pos_right this hP
        field_simp [hP.ne'] at this ⊢
        linarith
      have hstep2 : ((r : ℕ) + 1 : ℝ) / (P : ℝ) ≤ (L : ℝ) / (P : ℝ) :=
        div_le_div_of_nonneg_right hr_lt hP.le
      linarith
    rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    exact ⟨hlo, hhi⟩
  have hsub : Finset.univ.image f ⊆ Finset.univ.filter (fun a : ZMod P =>
      ((k : ℕ) : ℝ) / (G : ℝ) ≤ Int.fract (embed P a + β) ∧
      Int.fract (embed P a + β) < (((k : ℕ) + 1 : ℕ) : ℝ) / (G : ℝ)) := by
    intro a ha
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcast : (((k : ℕ) + 1 : ℕ) : ℝ) / (G : ℝ) = c + 1 / (G : ℝ) := by
      dsimp only [c]; push_cast; ring
    rw [hcast]
    exact hf_mem r
  calc L = (Finset.univ : Finset (Fin L)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ _ := Finset.card_le_card hsub

/- ## Section 2: Finite-field linear surjectivity and Mahler/Cassels short basis -/

lemma card_preimage_of_surjective_linearMap {K : Type*} [Field K] [Fintype K]
    {V W : Type*} [AddCommGroup V] [Module K V] [Fintype V]
    [AddCommGroup W] [Module K W] [Fintype W]
    (f : V →ₗ[K] W) (hsurj : Function.Surjective f) (s : Finset W) :
    (Finset.univ.filter (fun v : V => f v ∈ s)).card * Fintype.card W =
      s.card * Fintype.card V := by
  have hfib : ∀ w : W, (Finset.univ.filter (fun v : V => f v = w)).card =
      (Finset.univ.filter (fun v : V => f v = 0)).card := by
    intro w
    obtain ⟨v0, rfl⟩ := hsurj w
    refine Finset.card_bij (fun v _ => v - v0) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [map_sub, hv, sub_self]
    · intro v1 _ v2 _ h; exact sub_left_inj.mp h
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨u + v0, by simp [map_add, hu], add_sub_cancel_right u v0⟩
  have hpart : ∀ t : Finset W, (Finset.univ.filter (fun v : V => f v ∈ t)).card =
      t.card * (Finset.univ.filter (fun v : V => f v = 0)).card := by
    intro t
    have hbi : Finset.univ.filter (fun v : V => f v ∈ t) =
        t.biUnion (fun w => Finset.univ.filter (fun v : V => f v = w)) := by
      ext v; simp
    rw [hbi, Finset.card_biUnion]
    · simp [hfib]
    · intro w1 _ w2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      exact hne (hv1.symm.trans hv2)
  have htot := hpart Finset.univ
  have huniv : Finset.univ.filter (fun v : V => f v ∈ (Finset.univ : Finset W)) = Finset.univ := by
    ext v; simp
  rw [huniv, Finset.card_univ, Finset.card_univ] at htot
  rw [hpart s, htot]
  ring

lemma abs_det_le_factorial_mul_pow {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (B : ℕ)
    (hB : ∀ i j, |M i j| ≤ (B : ℤ)) :
    |M.det| ≤ (m.factorial : ℤ) * (B : ℤ) ^ m := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin m, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin m), |(Equiv.Perm.sign σ : ℤ) * ∏ i : Fin m, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), (B : ℤ) ^ m := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [abs_mul]
        have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        calc ∏ i : Fin m, |M (σ i) i|
            ≤ ∏ _i : Fin m, (B : ℤ) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hB (σ i) i)
          _ = (B : ℤ) ^ m := by simp
    _ = (m.factorial : ℤ) * (B : ℤ) ^ m := by simp [Fintype.card_perm, Fintype.card_fin]

lemma exists_invertible_minor_of_linearIndependent {m D : ℕ}
    (v : Fin m → Fin D → ℤ)
    (hind : LinearIndependent ℚ (fun i b => (v i b : ℚ))) :
    ∃ cols : Fin m → Fin D,
      (Matrix.of (fun i j : Fin m => v i (cols j))).det ≠ 0 := by
  let A : Matrix (Fin m) (Fin D) ℚ := Matrix.of (fun i j => (v i j : ℚ))
  have hrank : A.rank = m := by
    have hrow : LinearIndependent ℚ A.row := hind
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hrow, Fintype.card_fin]
  have hcol_span : Submodule.span ℚ (Set.range (fun j : Fin D => fun i : Fin m => A i j)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun j : Fin D => fun i : Fin m => A i j))) =
        A.rank := by rw [Matrix.rank_eq_finrank_span_cols]; rfl
    rw [h1, hrank, Module.finrank_fin_fun]
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent ℚ
    (Set.range (fun j : Fin D => fun i : Fin m => A i j))
  rw [hcol_span] at hs_span
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  let : Fintype s := hs_fin.fintype
  have hcard_eq : Fintype.card s = m := by
    have hfr := finrank_span_eq_card hs_ind
    rw [Subtype.range_coe, hs_span, finrank_top, Module.finrank_fin_fun] at hfr
    exact hfr.symm
  let e : Fin m ≃ s := (Fintype.equivFinOfCardEq hcard_eq).symm
  have hmem : ∀ j : Fin m, (e j : Fin m → ℚ) ∈ Set.range (fun col : Fin D => fun i : Fin m => A i col) :=
    fun j => hs_sub (e j).2
  choose cols hcols using hmem
  refine ⟨cols, ?_⟩
  intro hdet0
  let B : Matrix (Fin m) (Fin m) ℚ := Matrix.of (fun i j => (v i (cols j) : ℚ))
  have hBdet : B.det = 0 := by
    change ((Int.castRingHom ℚ).mapMatrix (Matrix.of (fun i j : Fin m => v i (cols j)))).det = 0
    rw [← RingHom.map_det, hdet0, map_zero]
  have hcol_ind : LinearIndependent ℚ (fun j : Fin m => fun i : Fin m => B i j) := by
    have hcomp : (fun j : Fin m => fun i : Fin m => B i j) = (fun x : s => (x : Fin m → ℚ)) ∘ e := by
      funext j i
      have h := congrFun (hcols j) i
      simpa [B, A] using h
    rw [hcomp]
    exact hs_ind.comp e e.injective
  have hBunit : IsUnit B.det := by
    rw [← Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det Bᵀ).mp ((Matrix.linearIndependent_rows_iff_isUnit (A := Bᵀ)).mp hcol_ind)
  exact hBunit.ne_zero hBdet

lemma surjective_dot_map_zmod {m D P : ℕ} [Fact P.Prime]
    (v : Fin m → Fin D → ℤ) (B : ℕ)
    (hB : ∀ i b, |v i b| ≤ (B : ℤ))
    (hind : LinearIndependent ℚ (fun i b => (v i b : ℚ)))
    (hP : m.factorial * B ^ m < P) :
    Function.Surjective (fun (x : Fin D → ZMod P) (i : Fin m) =>
      ∑ b : Fin D, (v i b : ZMod P) * x b) := by
  obtain ⟨cols, hdet_ne⟩ := exists_invertible_minor_of_linearIndependent v hind
  let M : Matrix (Fin m) (Fin m) ℤ := Matrix.of (fun i j => v i (cols j))
  have hdet_bd : |M.det| ≤ (m.factorial : ℤ) * (B : ℤ) ^ m :=
    abs_det_le_factorial_mul_pow M B (fun i j => hB i (cols j))
  have hdet_lt : |M.det| < (P : ℤ) := lt_of_le_of_lt hdet_bd (by exact_mod_cast hP)
  have hdet_nz_mod : (M.det : ZMod P) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hdvd : (P : ℤ) ∣ |M.det| := by
      rcases le_or_gt 0 M.det with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_neg h]; exact dvd_neg.mpr h0
    have hle : (P : ℤ) ≤ |M.det| := Int.le_of_dvd (abs_pos.mpr hdet_ne) hdvd
    omega
  have hcols_inj : Function.Injective cols := by
    intro j1 j2 hjeq
    by_contra hne
    exact hdet_ne (Matrix.det_zero_of_column_eq hne (fun i => by simp [hjeq]))
  let Mp : Matrix (Fin m) (Fin m) (ZMod P) := M.map (Int.castRingHom (ZMod P))
  have hMp_det : Mp.det ≠ 0 := by
    change ((Int.castRingHom (ZMod P)).mapMatrix M).det ≠ 0
    rw [← RingHom.map_det]
    exact hdet_nz_mod
  let : Invertible Mp := Matrix.invertibleOfIsUnitDet Mp (isUnit_iff_ne_zero.mpr hMp_det)
  intro y
  let z : Fin m → ZMod P := (⅟ Mp).mulVec y
  let x : Fin D → ZMod P := fun b =>
    if h : ∃ j : Fin m, cols j = b then z h.choose else 0
  refine ⟨x, funext fun i => ?_⟩
  have hsupp : ∀ b : Fin D, b ∉ Finset.univ.image cols → (v i b : ZMod P) * x b = 0 := by
    intro b hb
    have hni : ¬ ∃ j : Fin m, cols j = b := by
      rintro ⟨j, rfl⟩
      exact hb (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    simp [x, dif_neg hni]
  dsimp only
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image cols)) (fun b _ hb => hsupp b hb)]
  rw [Finset.sum_image (fun j1 _ j2 _ h => hcols_inj h)]
  have hterm : ∀ j : Fin m, (v i (cols j) : ZMod P) * x (cols j) = Mp i j * z j := by
    intro j
    have hex : ∃ j' : Fin m, cols j' = cols j := ⟨j, rfl⟩
    have hch : hex.choose = j := hcols_inj hex.choose_spec
    simp [x, dif_pos hex, hch, Mp, M]
  simp_rw [hterm]
  have hmul : (Mp.mulVec z) i = y i := by
    have : Mp.mulVec ((⅟ Mp).mulVec y) = y := by
      rw [Matrix.mulVec_mulVec, mul_invOf_self, Matrix.one_mulVec]
    exact congrFun this i
  simpa [Matrix.mulVec, dotProduct] using hmul

set_option maxHeartbeats 800000 in
/-- Mahler-Cassels short integral basis + Cramer coefficient bound. -/
lemma mahler_short_basis {m D Q : ℕ} (hm : 1 ≤ m) (hQ : 1 ≤ Q)
    (v : Fin m → Fin D → ℤ)
    (hv_bd : ∀ i b, |v i b| ≤ (Q : ℤ))
    (hind : LinearIndependent ℚ (fun i b => (v i b : ℚ))) :
    ∃ w : Fin m → Fin D → ℤ,
      LinearIndependent ℚ (fun i b => (w i b : ℚ)) ∧
      (∀ i b, |w i b| ≤ (m : ℤ) * (Q : ℤ)) ∧
      (Submodule.span ℚ (Set.range (fun i b => (w i b : ℚ))) =
        Submodule.span ℚ (Set.range (fun i b => (v i b : ℚ)))) ∧
      (∀ ξ : Fin D → ℤ,
        (fun b => (ξ b : ℚ)) ∈ Submodule.span ℚ (Set.range (fun i b => (v i b : ℚ))) →
        (∀ b, |ξ b| ≤ (Q : ℤ)) →
        ∃ n : Fin m → ℤ,
          (∀ b, ξ b = ∑ i : Fin m, n i * w i b) ∧
          (∀ i, |n i| ≤ ((m + 1).factorial : ℤ) * ((m : ℤ) * (Q : ℤ)) ^ (m + 1))) := by
  let V : Submodule ℚ (Fin D → ℚ) := Submodule.span ℚ (Set.range (fun i b => (v i b : ℚ)))
  let vQ : Fin m → V := fun i => ⟨fun b => (v i b : ℚ), Submodule.subset_span ⟨i, rfl⟩⟩
  have hvQ_ind : LinearIndependent ℚ vQ := by
    rw [linearIndependent_iff'] at hind ⊢
    intro s g hg i hi
    exact hind s g (by simpa [vQ] using congrArg Subtype.val hg) i hi
  have hvQ_span : Submodule.span ℚ (Set.range vQ) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact Submodule.subset_span ⟨i, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
    | smul a _ _ ih => exact Submodule.smul_mem _ a ih
  let bas : Module.Basis (Fin m) ℚ V := Module.Basis.mk hvQ_ind (by rw [hvQ_span])
  obtain ⟨cols, hdet_ne⟩ := exists_invertible_minor_of_linearIndependent v hind
  let M : Matrix (Fin m) (Fin m) ℤ := Matrix.of (fun i j => v i (cols j))
  let Δ : ℕ := M.det.natAbs
  have hΔ_pos : 0 < Δ := Int.natAbs_pos.mpr hdet_ne
  have hcoord_den : ∀ z : Fin D → ℤ, (hz : (fun b => (z b : ℚ)) ∈ V) →
      ∀ j : Fin m, ∃ t : ℤ, (Δ : ℚ) * bas.repr ⟨fun b => (z b : ℚ), hz⟩ j = (t : ℚ) := by
    intro z hz j
    let c : Fin m → ℚ := fun i => bas.repr ⟨fun b => (z b : ℚ), hz⟩ i
    have hlin : ∀ b : Fin D, (z b : ℚ) = ∑ i : Fin m, c i * (v i b : ℚ) := by
      intro b
      have hval := congrFun (congrArg Subtype.val (bas.sum_repr ⟨fun b => (z b : ℚ), hz⟩)) b
      simpa [c, bas, vQ, Finset.sum_apply] using hval.symm
    let Mq : Matrix (Fin m) (Fin m) ℚ := M.map (Int.castRingHom ℚ)
    let zsub : Fin m → ℚ := fun r => (z (cols r) : ℚ)
    have hvec : Mqᵀ.mulVec c = zsub := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Mq, M, Matrix.map_apply,
        Matrix.of_apply, zsub, eq_intCast]
      rw [hlin (cols r)]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hadj := congrArg (fun u => Mqᵀ.adjugate.mulVec u) hvec
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.det_transpose] at hadj
    have hcomp := congrFun hadj j
    have hMqdet : Mq.det = (M.det : ℚ) := by
      change ((Int.castRingHom ℚ).mapMatrix M).det = _
      rw [← RingHom.map_det]; rfl
    have hadj_int : ∀ r : Fin m, Mqᵀ.adjugate j r = ((Mᵀ.adjugate j r : ℤ) : ℚ) := by
      intro r
      have h1 : Mqᵀ = Mᵀ.map (Int.castRingHom ℚ) := by ext a b; simp [Mq]
      rw [h1]
      exact (congrFun (congrFun (RingHom.map_adjugate (Int.castRingHom ℚ) Mᵀ) j) r).symm
    have hval_int : (M.det : ℚ) * c j =
        ((∑ r : Fin m, Mᵀ.adjugate j r * z (cols r) : ℤ) : ℚ) := by
      rw [← hMqdet]
      simpa [Matrix.mulVec, dotProduct, hadj_int, zsub, Int.cast_sum, Int.cast_mul] using hcomp
    rcases Int.natAbs_eq M.det with hpos | hneg
    · refine ⟨∑ r : Fin m, Mᵀ.adjugate j r * z (cols r), ?_⟩
      have hcast : (Δ : ℚ) = (M.det : ℚ) := by dsimp only [Δ]; rw [← Int.cast_natCast, ← hpos]
      rw [hcast]; exact hval_int
    · refine ⟨-(∑ r : Fin m, Mᵀ.adjugate j r * z (cols r)), ?_⟩
      have hcast : (Δ : ℚ) = -(M.det : ℚ) := by
        dsimp only [Δ]
        have : (M.det : ℚ) = -(M.det.natAbs : ℚ) := by exact_mod_cast hneg
        linarith
      rw [hcast, neg_mul, hval_int, Int.cast_neg]
  let IsGood (k : Fin m) (a : ℕ) : Prop :=
    0 < a ∧ ∃ z : Fin D → ℤ, ∃ hz : (fun b => (z b : ℚ)) ∈ V,
      (∀ j : Fin m, k < j → bas.repr ⟨fun b => (z b : ℚ), hz⟩ j = 0) ∧
      (Δ : ℚ) * bas.repr ⟨fun b => (z b : ℚ), hz⟩ k = (a : ℚ)
  have hex_good : ∀ k : Fin m, ∃ a, IsGood k a := by
    intro k
    refine ⟨Δ, hΔ_pos, v k, Submodule.subset_span ⟨k, rfl⟩, ?_, ?_⟩
    · intro j hj
      have hrepr : bas.repr (vQ k) = Finsupp.single k 1 := by simpa [bas] using bas.repr_self k
      have h1 : bas.repr (vQ k) j = (Finsupp.single k (1 : ℚ)) j := congrFun (congrArg DFunLike.coe hrepr) j
      rw [Finsupp.single_apply, if_neg (ne_of_lt hj)] at h1
      exact h1
    · have hrepr : bas.repr (vQ k) = Finsupp.single k 1 := by simpa [bas] using bas.repr_self k
      have h1 : bas.repr (vQ k) k = 1 := by
        have := congrFun (congrArg DFunLike.coe hrepr) k
        simpa using this
      change (Δ : ℚ) * bas.repr (vQ k) k = (Δ : ℚ)
      rw [h1, mul_one]
  let amin (k : Fin m) : ℕ := Nat.find (hex_good k)
  have hamin_spec (k : Fin m) : IsGood k (amin k) := Nat.find_spec (hex_good k)
  have hamin_min (k : Fin m) {a : ℕ} (ha : IsGood k a) : amin k ≤ a := Nat.find_min' (hex_good k) ha
  have hamin_le_Δ (k : Fin m) : amin k ≤ Δ := by
    apply hamin_min k
    refine ⟨hΔ_pos, v k, Submodule.subset_span ⟨k, rfl⟩, ?_, ?_⟩
    · intro j hj
      have hrepr : bas.repr (vQ k) = Finsupp.single k 1 := by simpa [bas] using bas.repr_self k
      have h1 : bas.repr (vQ k) j = (Finsupp.single k (1 : ℚ)) j := congrFun (congrArg DFunLike.coe hrepr) j
      rw [Finsupp.single_apply, if_neg (ne_of_lt hj)] at h1
      exact h1
    · have hrepr : bas.repr (vQ k) = Finsupp.single k 1 := by simpa [bas] using bas.repr_self k
      have h1 : bas.repr (vQ k) k = 1 := by
        have := congrFun (congrArg DFunLike.coe hrepr) k
        simpa using this
      change (Δ : ℚ) * bas.repr (vQ k) k = (Δ : ℚ)
      rw [h1, mul_one]
  choose zraw hzraw_mem hzraw_hi hzraw_k using fun k => (hamin_spec k).2
  let w : Fin m → Fin D → ℤ := fun k b =>
    zraw k b - ∑ j ∈ Finset.univ.filter (· < k),
      round (bas.repr ⟨fun b => (zraw k b : ℚ), hzraw_mem k⟩ j) * v j b
  have hw_mem : ∀ k : Fin m, (fun b => (w k b : ℚ)) ∈ V := by
    intro k
    have hsub : (fun b => (w k b : ℚ)) = (fun b => (zraw k b : ℚ)) -
        ∑ j ∈ Finset.univ.filter (· < k),
          ((round (bas.repr ⟨fun b => (zraw k b : ℚ), hzraw_mem k⟩ j) : ℤ) : ℚ) •
            (fun b => (v j b : ℚ)) := by
      ext b; simp [w, Finset.sum_apply]
    rw [hsub]
    exact V.sub_mem (hzraw_mem k)
      (V.sum_mem fun j _ => V.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))
  have hw_repr : ∀ k j : Fin m,
      bas.repr ⟨fun b => (w k b : ℚ), hw_mem k⟩ j =
        if j < k then
          bas.repr ⟨fun b => (zraw k b : ℚ), hzraw_mem k⟩ j -
            (round (bas.repr ⟨fun b => (zraw k b : ℚ), hzraw_mem k⟩ j) : ℚ)
        else bas.repr ⟨fun b => (zraw k b : ℚ), hzraw_mem k⟩ j := by
    intro k j
    have heq : (⟨fun b => (w k b : ℚ), hw_mem k⟩ : V) =
        ⟨fun b => (zraw k b : ℚ), hzraw_mem k⟩ -
          ∑ i ∈ Finset.univ.filter (· < k),
            ((round (bas.repr ⟨fun b => (zraw k b : ℚ), hzraw_mem k⟩ i) : ℤ) : ℚ) • vQ i := by
      apply Subtype.ext; ext b; simp [w, vQ, Finset.sum_apply]
    rw [heq, map_sub, map_sum, Finsupp.sub_apply, Finsupp.finsetSum_apply]
    have hterm : ∀ i : Fin m,
        (bas.repr (((round (bas.repr ⟨fun b => (zraw k b : ℚ), hzraw_mem k⟩ i) : ℤ) : ℚ) • vQ i)) j =
        if i = j then (round (bas.repr ⟨fun b => (zraw k b : ℚ), hzraw_mem k⟩ i) : ℚ) else 0 := by
      intro i
      rw [map_smul, Finsupp.smul_apply]
      have hr : bas.repr (vQ i) j = if i = j then 1 else 0 := by
        have h1 : bas.repr (vQ i) = Finsupp.single i 1 := by simpa [bas] using bas.repr_self i
        rw [h1, Finsupp.single_apply]
      rw [hr]; split_ifs <;> simp
    simp_rw [hterm]
    by_cases hjk : j < k
    · rw [if_pos hjk, Finset.sum_ite_eq']; simp [hjk]
    · rw [if_neg hjk, Finset.sum_ite_eq']; simp [hjk]
  have hw_hi : ∀ k j : Fin m, k < j → bas.repr ⟨fun b => (w k b : ℚ), hw_mem k⟩ j = 0 := by
    intro k j hkj
    rw [hw_repr k j, if_neg (not_lt.mpr hkj.le)]
    exact hzraw_hi k j hkj
  have hw_diag : ∀ k : Fin m,
      (Δ : ℚ) * bas.repr ⟨fun b => (w k b : ℚ), hw_mem k⟩ k = (amin k : ℚ) := by
    intro k
    rw [hw_repr k k, if_neg (lt_irrefl k)]
    exact hzraw_k k
  have hw_diag_pos : ∀ k : Fin m, 0 < bas.repr ⟨fun b => (w k b : ℚ), hw_mem k⟩ k := by
    intro k
    have h1 := hw_diag k
    have h2 : (0 : ℚ) < (amin k : ℚ) := by exact_mod_cast (hamin_spec k).1
    have h3 : (0 : ℚ) < (Δ : ℚ) := by exact_mod_cast hΔ_pos
    nlinarith
  have hw_diag_le_one : ∀ k : Fin m, bas.repr ⟨fun b => (w k b : ℚ), hw_mem k⟩ k ≤ 1 := by
    intro k
    have h1 := hw_diag k
    have h2 : (amin k : ℚ) ≤ (Δ : ℚ) := by exact_mod_cast hamin_le_Δ k
    have h3 : (0 : ℚ) < (Δ : ℚ) := by exact_mod_cast hΔ_pos
    nlinarith
  have hw_ind : LinearIndependent ℚ (fun k b => (w k b : ℚ)) := by
    rw [linearIndependent_iff']
    intro s g hg
    suffices hdesc : ∀ r : ℕ, ∀ k ∈ s, m - r ≤ k.val → g k = 0 by
      intro k hk; exact hdesc m k hk (by omega)
    intro r
    induction r with
    | zero => intro k _ hk; omega
    | succ r ih =>
      intro k hks hk
      by_cases hgt : m - r ≤ k.val
      · exact ih k hks hgt
      · have hVsum : ∑ i ∈ s, g i • (⟨fun b => (w i b : ℚ), hw_mem i⟩ : V) = 0 := by
          apply Subtype.ext; ext b
          simpa [Finset.sum_apply] using congrFun hg b
        have hcomp := congrArg (fun x => bas.repr x k) hVsum
        rw [map_sum, map_zero, Finsupp.finsetSum_apply, Finsupp.zero_apply] at hcomp
        have hzero : ∀ i ∈ s, i ≠ k →
            (bas.repr (g i • ⟨fun b => (w i b : ℚ), hw_mem i⟩)) k = 0 := by
          intro i his hik
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
          rcases lt_or_gt_of_ne hik with hlt | hgt'
          · rw [hw_hi i k hlt, mul_zero]
          · have hi0 : g i = 0 := ih i his (by change k.val < i.val at hgt'; omega)
            rw [hi0, zero_mul]
        rw [Finset.sum_eq_single k (fun i hi hik => hzero i hi hik) (fun h => absurd hks h),
          map_smul, Finsupp.smul_apply, smul_eq_mul] at hcomp
        exact (mul_eq_zero.mp hcomp).resolve_right (hw_diag_pos k).ne'
  have hw_bd : ∀ k b, |w k b| ≤ (m : ℤ) * (Q : ℤ) := by
    intro k b
    have hlin : (w k b : ℚ) = ∑ j : Fin m, bas.repr ⟨fun b => (w k b : ℚ), hw_mem k⟩ j * (v j b : ℚ) := by
      have hval := congrFun (congrArg Subtype.val (bas.sum_repr ⟨fun b => (w k b : ℚ), hw_mem k⟩)) b
      simpa [bas, vQ, Finset.sum_apply] using hval.symm
    have hq : |(w k b : ℚ)| ≤ (m : ℚ) * (Q : ℚ) := by
      rw [hlin]
      calc |∑ j : Fin m, bas.repr ⟨fun b => (w k b : ℚ), hw_mem k⟩ j * (v j b : ℚ)|
          ≤ ∑ j : Fin m, |bas.repr ⟨fun b => (w k b : ℚ), hw_mem k⟩ j * (v j b : ℚ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin m, (Q : ℚ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have hc1 : |bas.repr ⟨fun b => (w k b : ℚ), hw_mem k⟩ j| ≤ 1 := by
              rcases lt_trichotomy j k with hlt | rfl | hgt
              · rw [hw_repr k j, if_pos hlt]
                exact (abs_sub_round _).trans (by norm_num)
              · rw [abs_of_pos (hw_diag_pos j)]
                exact hw_diag_le_one j
              · rw [hw_hi k j hgt, abs_zero]; norm_num
            have hv1 : |(v j b : ℚ)| ≤ (Q : ℚ) := by exact_mod_cast hv_bd j b
            calc |bas.repr ⟨fun b => (w k b : ℚ), hw_mem k⟩ j| * |(v j b : ℚ)|
                ≤ 1 * (Q : ℚ) := mul_le_mul hc1 hv1 (abs_nonneg _) zero_le_one
              _ = (Q : ℚ) := one_mul _
        _ = (m : ℚ) * (Q : ℚ) := by simp
    exact_mod_cast hq
  have hw_span : Submodule.span ℚ (Set.range (fun i b => (w i b : ℚ))) = V := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hw_mem i
    · rw [finrank_span_eq_card hw_ind, finrank_span_eq_card hind]
  -- Integral generation by induction on the highest nonzero coordinate
  have hz_gen : ∀ r : ℕ, r ≤ m → ∀ ξ : Fin D → ℤ, (hξ : (fun b => (ξ b : ℚ)) ∈ V) →
      (∀ j : Fin m, r ≤ j.val → bas.repr ⟨fun b => (ξ b : ℚ), hξ⟩ j = 0) →
      ∃ n : Fin m → ℤ, ∀ b, ξ b = ∑ i : Fin m, n i * w i b := by
    intro r
    induction r with
    | zero =>
      intro _ ξ hξ hzero
      refine ⟨0, fun b => ?_⟩
      have hrepr0 : bas.repr ⟨fun b => (ξ b : ℚ), hξ⟩ = 0 := by
        ext j; exact hzero j (Nat.zero_le _)
      have hξ0 : (⟨fun b => (ξ b : ℚ), hξ⟩ : V) = 0 := bas.repr.injective (by simpa using hrepr0)
      have hb0 : (ξ b : ℚ) = 0 := congrFun (congrArg Subtype.val hξ0) b
      simpa using (show ξ b = 0 by exact_mod_cast hb0)
    | succ r ih =>
      intro hr ξ hξ hzero
      let k : Fin m := ⟨r, by omega⟩
      obtain ⟨t, ht⟩ := hcoord_den ξ hξ k
      let a := amin k
      have ha_pos : (0 : ℤ) < (a : ℤ) := by exact_mod_cast (hamin_spec k).1
      let q : ℤ := t / (a : ℤ)
      let rem : ℤ := t % (a : ℤ)
      have hdiv : (a : ℤ) * q + rem = t := Int.mul_ediv_add_emod t (a : ℤ)
      have hrem0 : 0 ≤ rem := Int.emod_nonneg t ha_pos.ne'
      have hrem_lt : rem < (a : ℤ) := Int.emod_lt_of_pos t ha_pos
      let ξ' : Fin D → ℤ := fun b => ξ b - q * w k b
      have hξ'_mem : (fun b => (ξ' b : ℚ)) ∈ V := by
        have : (fun b => (ξ' b : ℚ)) = (fun b => (ξ b : ℚ)) - (q : ℚ) • (fun b => (w k b : ℚ)) := by
          ext b; simp [ξ']
        rw [this]
        exact V.sub_mem hξ (V.smul_mem _ (hw_mem k))
      have hξ'_repr : ∀ j : Fin m,
          bas.repr ⟨fun b => (ξ' b : ℚ), hξ'_mem⟩ j =
            bas.repr ⟨fun b => (ξ b : ℚ), hξ⟩ j - (q : ℚ) * bas.repr ⟨fun b => (w k b : ℚ), hw_mem k⟩ j := by
        intro j
        have heq : (⟨fun b => (ξ' b : ℚ), hξ'_mem⟩ : V) =
            ⟨fun b => (ξ b : ℚ), hξ⟩ - (q : ℚ) • ⟨fun b => (w k b : ℚ), hw_mem k⟩ := by
          apply Subtype.ext; ext b; simp [ξ']
        rw [heq, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      have hξ'_hi : ∀ j : Fin m, k < j → bas.repr ⟨fun b => (ξ' b : ℚ), hξ'_mem⟩ j = 0 := by
        intro j hj
        rw [hξ'_repr j, hzero j (by change r < j.val at hj; omega), hw_hi k j hj, mul_zero, sub_zero]
      have hξ'_k : (Δ : ℚ) * bas.repr ⟨fun b => (ξ' b : ℚ), hξ'_mem⟩ k = (rem : ℚ) := by
        rw [hξ'_repr k, mul_sub, ht, ← mul_assoc, mul_comm (Δ : ℚ) (q : ℚ), mul_assoc, hw_diag k]
        have hdivQ : ((a : ℤ) : ℚ) * (q : ℚ) + (rem : ℚ) = (t : ℚ) := by exact_mod_cast hdiv
        push_cast at hdivQ ⊢
        linarith
      have hrem_eq0 : rem = 0 := by
        by_contra hne
        have hrem_pos : 0 < rem.toNat := by omega
        have hgood : IsGood k rem.toNat := by
          refine ⟨hrem_pos, ξ', hξ'_mem, hξ'_hi, ?_⟩
          rw [hξ'_k]
          have : ((rem.toNat : ℕ) : ℚ) = (rem : ℚ) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hrem0]
          exact this.symm
        have hle := hamin_min k hgood
        omega
      have hξ'_r : ∀ j : Fin m, r ≤ j.val → bas.repr ⟨fun b => (ξ' b : ℚ), hξ'_mem⟩ j = 0 := by
        intro j hj
        by_cases hjk : j = k
        · subst hjk
          rw [hrem_eq0, Int.cast_zero] at hξ'_k
          have hΔne : (Δ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hΔ_pos.ne'
          exact (mul_eq_zero.mp hξ'_k).resolve_left hΔne
        · exact hξ'_hi j (by change r < j.val; have : j.val ≠ r := fun h => hjk (Fin.ext h); omega)
      obtain ⟨n', hn'⟩ := ih (by omega) ξ' hξ'_mem hξ'_r
      refine ⟨fun i => n' i + if i = k then q else 0, fun b => ?_⟩
      have hsum : ∑ i : Fin m, (n' i + if i = k then q else 0) * w i b =
          (∑ i : Fin m, n' i * w i b) + q * w k b := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        simp [ite_mul]
      rw [hsum, ← hn' b]
      dsimp only [ξ']; ring
  refine ⟨w, hw_ind, hw_bd, hw_span, ?_⟩
  intro ξ hξ hξ_bd
  obtain ⟨n, hn⟩ := hz_gen m (le_refl m) ξ hξ (fun j hj => by have := j.isLt; omega)
  -- Cramer's rule bound on |n i|
  obtain ⟨cols2, hdet2_ne⟩ := exists_invertible_minor_of_linearIndependent w hw_ind
  let W : Matrix (Fin m) (Fin m) ℤ := Matrix.of (fun i j => w i (cols2 j))
  have hW_bd : ∀ i j, |W i j| ≤ (m : ℤ) * (Q : ℤ) := fun i j => hw_bd i (cols2 j)
  have hvec : Wᵀ.mulVec n = fun r => ξ (cols2 r) := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, W, Matrix.of_apply]
    rw [hn (cols2 r)]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hadj := congrArg (fun u => Wᵀ.adjugate.mulVec u) hvec
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.det_transpose] at hadj
  refine ⟨n, hn, fun i => ?_⟩
  have hcomp := congrFun hadj i
  have hdet_ge1 : (1 : ℤ) ≤ |W.det| := by
    have : 0 < |W.det| := abs_pos.mpr hdet2_ne; omega
  have hni_le : |n i| ≤ |W.det * n i| := by
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) hdet_ge1
  have hadj_bd : ∀ r : Fin m, |Wᵀ.adjugate i r| ≤ (m.factorial : ℤ) * ((m : ℤ) * (Q : ℤ)) ^ m := by
    intro r
    rw [Matrix.adjugate_apply]
    have hupd_bd : ∀ a b : Fin m, |(Wᵀ.updateRow r (Pi.single i 1)) a b| ≤ (m : ℤ) * (Q : ℤ) := by
      intro a b
      by_cases har : a = r
      · subst har
        rw [Matrix.updateRow_self]
        by_cases hbi : b = i
        · subst hbi; simp only [Pi.single_eq_same, abs_one]
          have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
          have : (1 : ℤ) ≤ (Q : ℤ) := by exact_mod_cast hQ
          nlinarith
        · simp only [Pi.single_eq_of_ne hbi, abs_zero]
          positivity
      · rw [Matrix.updateRow_ne har]
        exact hW_bd b a
    have hcast : ((m * Q : ℕ) : ℤ) = (m : ℤ) * (Q : ℤ) := by push_cast; rfl
    rw [← hcast]
    exact abs_det_le_factorial_mul_pow _ (m * Q) (fun a b => by rw [hcast]; exact hupd_bd a b)
  have hmul_eq : W.det * n i = ∑ r : Fin m, Wᵀ.adjugate i r * ξ (cols2 r) := by
    simpa [Matrix.mulVec, dotProduct] using hcomp
  have hQ_le_mQ : (Q : ℤ) ≤ (m : ℤ) * (Q : ℤ) := by
    have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have : (0 : ℤ) ≤ (Q : ℤ) := by positivity
    nlinarith
  calc |n i| ≤ |W.det * n i| := hni_le
    _ = |∑ r : Fin m, Wᵀ.adjugate i r * ξ (cols2 r)| := by rw [hmul_eq]
    _ ≤ ∑ r : Fin m, |Wᵀ.adjugate i r * ξ (cols2 r)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin m, ((m.factorial : ℤ) * ((m : ℤ) * (Q : ℤ)) ^ m) * ((m : ℤ) * (Q : ℤ)) := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hadj_bd r) ((hξ_bd (cols2 r)).trans hQ_le_mQ) (abs_nonneg _) (by positivity)
    _ = (m : ℤ) * ((m.factorial : ℤ) * ((m : ℤ) * (Q : ℤ)) ^ (m + 1)) := by
        simp [pow_succ, mul_assoc]
    _ ≤ ((m + 1 : ℕ) : ℤ) * ((m.factorial : ℤ) * ((m : ℤ) * (Q : ℤ)) ^ (m + 1)) := by
        have h1 : (m : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by omega
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ((m + 1).factorial : ℤ) * ((m : ℤ) * (Q : ℤ)) ^ (m + 1) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; ring

/- ## Section 3: Pillar 1 — Well-distributed centers on the finite prime grid -/

set_option maxHeartbeats 1600000 in
lemma hunter_H1 (t : ℕ) (ht : 300 ≤ t) :
    let D := 200 * t
    let ρ : ℝ := ((D : ℝ) ^ 4)⁻¹
    let M := D ^ (208 * t)
    let Y := D ^ (8 * t)
    ∃ x : Fin M → Fin D → ℝ,
      (∀ i₁ i₂ i₃ : Fin M, ¬ (i₁ = i₂ ∧ i₂ = i₃) →
        ∃ b : Fin D, 10 * ρ < tdist (x i₁ b - 2 * x i₂ b + x i₃ b)) ∧
      (∀ (S0 : Set (Fin D → ℤ)),
        Module.finrank ℚ (Submodule.span ℚ ((fun (ξ : Fin D → ℤ) (b : Fin D) => (ξ b : ℚ)) '' S0)) ≤ 2 * t →
        ∀ xstar : Fin D → ℝ,
        ∃ (j : Fin Y → Fin M) (u : Fin Y → Fin D → ℝ),
          Function.Injective j ∧
          (∀ k : Fin Y, ∑ b : Fin D, (u k b) ^ 2 < (ρ / 10) ^ 2) ∧
          (∀ k : Fin Y, ∀ ξ ∈ S0, (∀ b : Fin D, |ξ b| ≤ (D : ℤ) ^ 12) →
            tdist (∑ b : Fin D, (ξ b : ℝ) * (x (j k) b + u k b - xstar b)) < 1 / 100)) := by
  intro D ρ M Y
  have hD_ge : 60000 ≤ D := by dsimp only [D]; omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hρ_pos : 0 < ρ := inv_pos.mpr (pow_pos hD_pos 4)
  -- Choose a huge prime P
  let Pbound : ℕ := max 1000 (max ((2 * t).factorial * (D ^ 13) ^ (2 * t) + 1) (4 * D ^ (72 * t) + D ^ 10))
  obtain ⟨P, hP_ge, hP_prime⟩ := Nat.exists_infinite_primes Pbound
  have : Fact P.Prime := ⟨hP_prime⟩
  have hP_pos : 0 < P := hP_prime.pos
  have hP_gt2 : 2 < P := by
    have : 1000 ≤ P := le_trans (le_max_left _ _) hP_ge; omega
  have hP_R : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
  -- Type of all center configurations: Ω = Fin M → Fin D → ZMod P
  let Ω := Fin M → Fin D → ZMod P
  have hΩ_card : Fintype.card Ω = P ^ (D * M) := by
    simp [Ω, ZMod.card, pow_mul]
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  -- Helper: real embedding of ω : Ω
  let toR (ω : Ω) (i : Fin M) (b : Fin D) : ℝ := embed P (ω i b)
  -- Bad Event F1: some non-constant triple has tdist ≤ 10 ρ in all coords
  let triples : Finset (Fin M × Fin M × Fin M) :=
    Finset.univ.filter (fun p => ¬ (p.1 = p.2.1 ∧ p.2.1 = p.2.2))
  let bad1Of (p : Fin M × Fin M × Fin M) : Finset Ω :=
    Finset.univ.filter (fun ω => ∀ b : Fin D, tdist (toR ω p.1 b - 2 * toR ω p.2.1 b + toR ω p.2.2 b) ≤ 10 * ρ)
  let F1 : Finset Ω := triples.biUnion bad1Of
  have hbad1_card : ∀ p ∈ triples, ((bad1Of p).card : ℝ) ≤ (21 * ρ) ^ D * (Fintype.card Ω : ℝ) := by
    intro p hp
    have hne : ¬ (p.1 = p.2.1 ∧ p.2.1 = p.2.2) := (Finset.mem_filter.mp hp).2
    -- Define the linear map L : Ω → (Fin D → ZMod P) sending ω ↦ ω p.1 - 2 ω p.2.1 + ω p.2.2
    let L : Ω →ₗ[ZMod P] (Fin D → ZMod P) :=
      { toFun := fun ω b => ω p.1 b - 2 * ω p.2.1 b + ω p.2.2 b
        map_add' := fun ω₁ ω₂ => by ext b; dsimp only [Ω]; simp only [Pi.add_apply]; ring
        map_smul' := fun c ω => by ext b; dsimp only [Ω]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hL_surj : Function.Surjective L := by
      have htwo_ne : (2 : ZMod P) ≠ 0 := by
        intro h2
        have hdvd : P ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P).mp (by simpa using h2)
        have := Nat.le_of_dvd (by omega) hdvd; omega
      intro y
      by_cases h12 : p.1 = p.2.1
      · have h23 : p.2.1 ≠ p.2.2 := fun h => hne ⟨h12, h⟩
        refine ⟨fun i b => if i = p.2.2 then y b else 0, funext fun b => ?_⟩
        simp [L, h12, h23]
      · by_cases h13 : p.1 = p.2.2
        · refine ⟨fun i b => if i = p.2.1 then -(2 : ZMod P)⁻¹ * y b else 0, funext fun b => ?_⟩
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk, h13.symm, h12, ↓reduceIte, zero_sub,
            add_zero]
          rw [← mul_assoc, mul_neg, neg_mul, neg_neg, mul_inv_cancel₀ htwo_ne, one_mul]
        · refine ⟨fun i b => if i = p.1 then y b else 0, funext fun b => ?_⟩
          simp [L, Ne.symm h12, Ne.symm h13]
    let smallVecs : Finset (Fin D → ZMod P) :=
      Fintype.piFinset (fun _ : Fin D => Finset.univ.filter (fun a : ZMod P => tdist (embed P a) ≤ 10 * ρ))
    have hsub : bad1Of p ⊆ Finset.univ.filter (fun ω : Ω => L ω ∈ smallVecs) := by
      intro ω hω
      simp only [bad1Of, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      rw [Fintype.mem_piFinset]
      intro b
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      -- Show L ω b has same tdist as toR ω p.1 b - 2 * toR ω p.2.1 b + toR ω p.2.2 b
      obtain ⟨m1, hm1⟩ := embed_add_sub (P := P) (ω p.1 b) (-(2 : ZMod P) * ω p.2.1 b + ω p.2.2 b)
      obtain ⟨m2, hm2⟩ := embed_add_sub (P := P) (-(2 : ZMod P) * ω p.2.1 b) (ω p.2.2 b)
      obtain ⟨m3, hm3⟩ := embed_int_mul_sub (P := P) (-2) (ω p.2.1 b)
      have hLeq : L ω b = ω p.1 b + ((-(2 : ℤ) : ZMod P) * ω p.2.1 b + ω p.2.2 b) := by
        change ω p.1 b - 2 * ω p.2.1 b + ω p.2.2 b = _; push_cast; ring
      have hdiff : embed P (L ω b) - (toR ω p.1 b - 2 * toR ω p.2.1 b + toR ω p.2.2 b) =
          ((m1 + m2 + m3 : ℤ) : ℝ) := by
        rw [hLeq]
        have hm1' : embed P (ω p.1 b + ((-(2 : ℤ) : ZMod P) * ω p.2.1 b + ω p.2.2 b)) -
            (embed P (ω p.1 b) + embed P ((-(2 : ℤ) : ZMod P) * ω p.2.1 b + ω p.2.2 b)) = (m1 : ℝ) := by
          simpa using hm1
        have hm2' : embed P ((-(2 : ℤ) : ZMod P) * ω p.2.1 b + ω p.2.2 b) -
            (embed P ((-(2 : ℤ) : ZMod P) * ω p.2.1 b) + embed P (ω p.2.2 b)) = (m2 : ℝ) := by
          simpa using hm2
        dsimp only [toR]
        push_cast at hm3 ⊢
        linarith
      rw [tdist_eq_of_sub_int (m1 + m2 + m3) hdiff]
      exact hω b
    have hpre := card_preimage_of_surjective_linearMap L hL_surj smallVecs
    have hWcard : Fintype.card (Fin D → ZMod P) = P ^ D := by simp [ZMod.card]
    have hsmall_card : (smallVecs.card : ℝ) ≤ (21 * ρ * P) ^ D := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
      have h1 : ((Finset.univ.filter (fun a : ZMod P => tdist (embed P a) ≤ 10 * ρ)).card : ℝ) ≤
          21 * ρ * P := by
        have hc : ((Finset.univ.filter (fun a : ZMod P => tdist (embed P a) ≤ 10 * ρ)).card : ℝ) ≤
            2 * (Nat.floor (10 * ρ * P) : ℝ) + 1 := by
          exact_mod_cast card_zmod_tdist_le (P := P) (τ := 10 * ρ) (by positivity)
        have hfl : (Nat.floor (10 * ρ * P) : ℝ) ≤ 10 * ρ * P := Nat.floor_le (by positivity)
        have hP_big : (D : ℝ) ^ 4 ≤ (P : ℝ) := by
          have : D ^ 10 ≤ P := by
            have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hP_ge); omega
          have : D ^ 4 ≤ D ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
          exact_mod_cast le_trans this (by omega)
        have hρP : 1 ≤ ρ * P := by
          dsimp only [ρ]
          rw [inv_mul_eq_div, one_le_div (pow_pos hD_pos 4)]
          exact hP_big
        linarith
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 D
    have hpreR : ((Finset.univ.filter (fun ω : Ω => L ω ∈ smallVecs)).card : ℝ) * (P : ℝ) ^ D =
        (smallVecs.card : ℝ) * (Fintype.card Ω : ℝ) := by
      have hpre_nat : (Finset.univ.filter (fun ω : Ω => L ω ∈ smallVecs)).card * P ^ D =
          smallVecs.card * Fintype.card Ω := by rw [← hWcard]; convert hpre
      exact_mod_cast hpre_nat
    have hcard_le : ((bad1Of p).card : ℝ) ≤
        ((Finset.univ.filter (fun ω : Ω => L ω ∈ smallVecs)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hPD_pos : (0 : ℝ) < (P : ℝ) ^ D := pow_pos hP_R D
    have hfinal : ((bad1Of p).card : ℝ) * (P : ℝ) ^ D ≤ (21 * ρ * P) ^ D * (Fintype.card Ω : ℝ) := by
      calc ((bad1Of p).card : ℝ) * (P : ℝ) ^ D
          ≤ ((Finset.univ.filter (fun ω : Ω => L ω ∈ smallVecs)).card : ℝ) * (P : ℝ) ^ D :=
            mul_le_mul_of_nonneg_right hcard_le hPD_pos.le
        _ = (smallVecs.card : ℝ) * (Fintype.card Ω : ℝ) := hpreR
        _ ≤ (21 * ρ * P) ^ D * (Fintype.card Ω : ℝ) :=
            mul_le_mul_of_nonneg_right hsmall_card hΩ_pos.le
    rw [mul_pow] at hfinal
    nlinarith [hPD_pos]
  have hF1_lt : (F1.card : ℝ) < (1 / 4 : ℝ) * (Fintype.card Ω : ℝ) := by
    have hbi : (F1.card : ℝ) ≤ (M : ℝ) ^ 3 * ((21 * ρ) ^ D * (Fintype.card Ω : ℝ)) := by
      have h1 : F1.card ≤ ∑ p ∈ triples, (bad1Of p).card := Finset.card_biUnion_le
      have h1R : (F1.card : ℝ) ≤ ∑ p ∈ triples, ((bad1Of p).card : ℝ) := by exact_mod_cast h1
      have htri_card : (triples.card : ℝ) ≤ (M : ℝ) ^ 3 := by
        have : triples.card ≤ Fintype.card (Fin M × Fin M × Fin M) := Finset.card_le_univ _
        have : triples.card ≤ M ^ 3 := by simpa [pow_succ, mul_assoc] using this
        exact_mod_cast this
      calc (F1.card : ℝ) ≤ ∑ p ∈ triples, ((bad1Of p).card : ℝ) := h1R
        _ ≤ ∑ _p ∈ triples, ((21 * ρ) ^ D * (Fintype.card Ω : ℝ)) :=
            Finset.sum_le_sum fun p hp => hbad1_card p hp
        _ = (triples.card : ℝ) * ((21 * ρ) ^ D * (Fintype.card Ω : ℝ)) := by simp
        _ ≤ (M : ℝ) ^ 3 * ((21 * ρ) ^ D * (Fintype.card Ω : ℝ)) :=
            mul_le_mul_of_nonneg_right htri_card (by positivity)
    have hfactor : (M : ℝ) ^ 3 * (21 * ρ) ^ D < 1 / 4 := by
      have h21 : (21 : ℝ) ^ 2 ≤ (D : ℝ) := by
        have : (60000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge
        linarith
      have h21D : (21 : ℝ) ^ D ≤ (D : ℝ) ^ (100 * t) := by
        calc (21 : ℝ) ^ D = ((21 : ℝ) ^ 2) ^ (100 * t) := by
              rw [← pow_mul]; dsimp only [D]; congr 1; omega
          _ ≤ (D : ℝ) ^ (100 * t) := pow_le_pow_left₀ (by norm_num) h21 _
      have hM3 : (M : ℝ) ^ 3 = (D : ℝ) ^ (624 * t) := by
        dsimp only [M]; rw [Nat.cast_pow, ← pow_mul]; congr 1; ring
      have hρD : ρ ^ D = ((D : ℝ) ^ (800 * t))⁻¹ := by
        dsimp only [ρ, D]; rw [inv_pow, ← pow_mul]; congr 2; ring
      rw [hM3, mul_pow, hρD]
      have hle : (D : ℝ) ^ (624 * t) * ((21 : ℝ) ^ D * ((D : ℝ) ^ (800 * t))⁻¹) ≤
          ((D : ℝ) ^ (76 * t))⁻¹ := by
        have hnum : (D : ℝ) ^ (624 * t) * (21 : ℝ) ^ D ≤ (D : ℝ) ^ (724 * t) := by
          calc (D : ℝ) ^ (624 * t) * (21 : ℝ) ^ D
              ≤ (D : ℝ) ^ (624 * t) * (D : ℝ) ^ (100 * t) :=
                mul_le_mul_of_nonneg_left h21D (by positivity)
            _ = (D : ℝ) ^ (724 * t) := by rw [← pow_add]; congr 1; omega
        rw [← mul_assoc]
        calc (D : ℝ) ^ (624 * t) * (21 : ℝ) ^ D * ((D : ℝ) ^ (800 * t))⁻¹
            ≤ (D : ℝ) ^ (724 * t) * ((D : ℝ) ^ (800 * t))⁻¹ :=
              mul_le_mul_of_nonneg_right hnum (by positivity)
          _ = ((D : ℝ) ^ (76 * t))⁻¹ := by
              have h800 : (D : ℝ) ^ (800 * t) = (D : ℝ) ^ (724 * t) * (D : ℝ) ^ (76 * t) := by
                rw [← pow_add]; congr 1; omega
              rw [h800, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hD_pos.ne'), one_mul]
      have hD76 : (4 : ℝ) < (D : ℝ) ^ (76 * t) := by
        have h1 : (4 : ℝ) < (D : ℝ) := by
          have : (60000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge
          linarith
        calc (4 : ℝ) < (D : ℝ) := h1
          _ = (D : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (D : ℝ) ^ (76 * t) := pow_le_pow_right₀ (by linarith) (by omega)
      calc (D : ℝ) ^ (624 * t) * ((21 : ℝ) ^ D * ((D : ℝ) ^ (800 * t))⁻¹)
          ≤ ((D : ℝ) ^ (76 * t))⁻¹ := hle
        _ < (4 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hD76
        _ = 1 / 4 := by norm_num
    nlinarith [hbi, hfactor, hΩ_pos]
  -- Bad Event F2: partition Fin M into Y blocks of size S = D ^ (200 * t)
  let S : ℕ := D ^ (200 * t)
  have hMSY : Y * S = M := by dsimp only [Y, S, M]; rw [← pow_add]; congr 1; omega
  let blockIdx (y : Fin Y) (s : Fin S) : Fin M :=
    ⟨y.val * S + s.val, by
      have hy := y.isLt; have hs := s.isLt
      have h1 : (y.val + 1) * S ≤ Y * S := Nat.mul_le_mul_right S hy
      have h2 : (y.val + 1) * S = y.val * S + S := by rw [Nat.add_mul, one_mul]
      omega⟩
  have hblockIdx_inj : Function.Injective (fun p : Fin Y × Fin S => blockIdx p.1 p.2) := by
    intro ⟨y1, s1⟩ ⟨y2, s2⟩ h
    have hv : y1.val * S + s1.val = y2.val * S + s2.val := congrArg Fin.val h
    have hs1 := s1.isLt; have hs2 := s2.isLt
    have hq : y1.val = y2.val := by
      have h1 := congrArg (· / S) hv
      have hSpos : 0 < S := Nat.pow_pos (by omega)
      rw [mul_comm y1.val S, mul_comm y2.val S, Nat.mul_add_div hSpos, Nat.mul_add_div hSpos,
        Nat.div_eq_of_lt hs1, Nat.div_eq_of_lt hs2] at h1
      simpa using h1
    have hr : s1.val = s2.val := by rw [hq] at hv; omega
    exact Prod.ext (Fin.ext hq) (Fin.ext hr)
  -- Index all m ∈ [1, 2t] and bounded linearly independent m-tuples in [-D^12, D^12]^D
  let Q : ℕ := D ^ 12
  let BndVec := Fin D → Finset.Icc (-(Q : ℤ)) (Q : ℤ)
  -- For each valid (m, v) with 1 ≤ m ≤ 2t and v linearly independent, choose Mahler short basis w!
  let wOf (m : Fin (2 * t)) (v : Fin (m.val + 1) → BndVec)
      (hind : LinearIndependent ℚ (fun i b => ((v i b).1 : ℚ))) : Fin (m.val + 1) → Fin D → ℤ :=
    (mahler_short_basis (m := m.val + 1) (D := D) (Q := Q) (by omega) (Nat.pow_pos (by omega))
      (fun i b => (v i b).1) (fun i b => abs_le.mpr (Finset.mem_Icc.mp (v i b).2)) hind).choose
  let BadPairOf (y : Fin Y) (m : Fin (2 * t)) (v : Fin (m.val + 1) → BndVec)
      (hind : LinearIndependent ℚ (fun i b => ((v i b).1 : ℚ))) : Finset Ω :=
    @Finset.filter Ω (fun ω : Ω =>
      ∃ k : Fin (m.val + 1) → Fin (2 * D ^ (36 * (m.val + 1))),
        ∀ (s : Fin S) (u : Fin D → ℝ),
          (∑ b : Fin D, (u b) ^ 2 < (ρ / 10) ^ 2) →
          ¬ ∀ i : Fin (m.val + 1),
            ((k i : ℕ) : ℝ) / ((2 * D ^ (36 * (m.val + 1)) : ℕ) : ℝ) ≤
              Int.fract (∑ b : Fin D, (wOf m v hind i b : ℝ) * (toR ω (blockIdx y s) b + u b)) ∧
            Int.fract (∑ b : Fin D, (wOf m v hind i b : ℝ) * (toR ω (blockIdx y s) b + u b)) <
              (((k i : ℕ) + 1 : ℕ) : ℝ) / ((2 * D ^ (36 * (m.val + 1)) : ℕ) : ℝ))
      (Classical.decPred _) Finset.univ
  let BadPair (y : Fin Y) (m : Fin (2 * t)) (v : Fin (m.val + 1) → BndVec) : Finset Ω :=
    if hind : LinearIndependent ℚ (fun i b => ((v i b).1 : ℚ)) then BadPairOf y m v hind else ∅
  have hmem_BadPair : ∀ (y : Fin Y) (m : Fin (2 * t)) (v : Fin (m.val + 1) → BndVec)
      (hind : LinearIndependent ℚ (fun i b => ((v i b).1 : ℚ))) (ω : Ω),
      (∃ k : Fin (m.val + 1) → Fin (2 * D ^ (36 * (m.val + 1))),
        ∀ (s : Fin S) (u : Fin D → ℝ),
          (∑ b : Fin D, (u b) ^ 2 < (ρ / 10) ^ 2) →
          ¬ ∀ i : Fin (m.val + 1),
            ((k i : ℕ) : ℝ) / ((2 * D ^ (36 * (m.val + 1)) : ℕ) : ℝ) ≤
              Int.fract (∑ b : Fin D, (wOf m v hind i b : ℝ) * (toR ω (blockIdx y s) b + u b)) ∧
            Int.fract (∑ b : Fin D, (wOf m v hind i b : ℝ) * (toR ω (blockIdx y s) b + u b)) <
              (((k i : ℕ) + 1 : ℕ) : ℝ) / ((2 * D ^ (36 * (m.val + 1)) : ℕ) : ℝ)) →
      ω ∈ BadPair y m v := by
    intro y m v hind ω hex
    dsimp only [BadPair]
    split_ifs with h
    dsimp only [BadPairOf]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hex
  -- Bound the cardinality of BadPair y m v!
  have hBadPair_card : ∀ (y : Fin Y) (m : Fin (2 * t)) (v : Fin (m.val + 1) → BndVec),
      ((BadPair y m v).card : ℝ) ≤
        ((2 * D ^ (36 * (m.val + 1)) : ℕ) : ℝ) ^ (m.val + 1) *
          Real.exp (-((D : ℝ) ^ (138 * t))) * (Fintype.card Ω : ℝ) := by
    intro y m v
    dsimp only [BadPair]
    split_ifs with hind
    · dsimp only [BadPairOf]
      let m' := m.val + 1
      have hm'_ge : 1 ≤ m' := by omega
      have hm'_le : m' ≤ 2 * t := by have := m.isLt; omega
      have hspec := (mahler_short_basis (m := m.val + 1) (D := D) (Q := Q) (by omega) (Nat.pow_pos (by omega))
        (fun i b => (v i b).1) (fun i b => abs_le.mpr (Finset.mem_Icc.mp (v i b).2)) hind).choose_spec
      let w : Fin m' → Fin D → ℤ := wOf m v hind
      obtain ⟨hw_ind, hw_bd, -, -⟩ := hspec
      set G : ℕ := 2 * D ^ (36 * m')
      have hG_pos : 1 ≤ G := by dsimp only [G]; have := Nat.pow_pos (show 0 < D by omega) (n := 36 * m'); omega
      have hG_R : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG_pos
      have h2G_le_P : 2 * G ≤ P := by
        have h1 : 36 * m' ≤ 72 * t := by omega
        have h2 : D ^ (36 * m') ≤ D ^ (72 * t) := Nat.pow_le_pow_right (by omega) h1
        have h3 : 4 * D ^ (72 * t) ≤ P := by
          have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hP_ge); omega
        dsimp only [G]; omega
      -- Linear map φ : (Fin D → ZMod P) →ₗ[ZMod P] (Fin m' → ZMod P)
      let φ : (Fin D → ZMod P) →ₗ[ZMod P] (Fin m' → ZMod P) :=
        { toFun := fun z i => ∑ b : Fin D, (w i b : ZMod P) * z b
          map_add' := fun z1 z2 => by ext i; simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c z => by
            ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring }
      have hφ_surj : Function.Surjective φ := by
        apply surjective_dot_map_zmod w (D ^ 13)
        · intro i b
          have h1 := hw_bd i b
          have hmD : (m' : ℤ) ≤ (D : ℤ) := by exact_mod_cast (show m' ≤ D by dsimp only [D]; omega)
          have h2 : (m' : ℤ) * (Q : ℤ) ≤ (D : ℤ) ^ 13 := by
            dsimp only [Q]; push_cast
            calc (m' : ℤ) * (D : ℤ) ^ 12 ≤ (D : ℤ) * (D : ℤ) ^ 12 :=
                  mul_le_mul_of_nonneg_right hmD (by positivity)
              _ = (D : ℤ) ^ 13 := by ring
          exact h1.trans h2
        · exact hw_ind
        · have hfac : m'.factorial ≤ (2 * t).factorial := Nat.factorial_le hm'_le
          have hpow : (D ^ 13) ^ m' ≤ (D ^ 13) ^ (2 * t) :=
            Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hm'_le
          have hP1 : (2 * t).factorial * (D ^ 13) ^ (2 * t) < P := by
            have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hP_ge); omega
          exact lt_of_le_of_lt (Nat.mul_le_mul hfac hpow) hP1
      -- Construct the finite set U of well-spaced shifts u ∈ B_{ρ/10}(0)
      let Nstep : ℕ := D ^ (36 * m' - 30)
      let uOf (c : Fin m' → Fin Nstep) : Fin D → ℝ :=
        fun b => (∑ i : Fin m', ((c i : ℕ) : ℝ) * (w i b : ℝ)) / (G : ℝ)
      have hw_bd_D13 : ∀ i b, |(w i b : ℝ)| ≤ (D : ℝ) ^ 13 := by
        intro i b
        have h1 : |(w i b : ℝ)| ≤ (m' : ℝ) * (Q : ℝ) := by exact_mod_cast hw_bd i b
        have hmD : (m' : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show m' ≤ D by dsimp only [D]; omega)
        calc |(w i b : ℝ)| ≤ (m' : ℝ) * (D : ℝ) ^ 12 := by simpa [Q] using h1
          _ ≤ (D : ℝ) * (D : ℝ) ^ 12 := mul_le_mul_of_nonneg_right hmD (by positivity)
          _ = (D : ℝ) ^ 13 := by ring
      have hu_inf : ∀ c : Fin m' → Fin Nstep, ∀ b : Fin D, |uOf c b| ≤ 1 / (4 * (D : ℝ) ^ 15) := by
        intro c b
        dsimp only [uOf]
        rw [abs_div, abs_of_pos hG_R, div_le_div_iff₀ hG_R (by positivity)]
        have hsum : |∑ i : Fin m', ((c i : ℕ) : ℝ) * (w i b : ℝ)| ≤
            (m' : ℝ) * (Nstep : ℝ) * (D : ℝ) ^ 13 := by
          calc |∑ i : Fin m', ((c i : ℕ) : ℝ) * (w i b : ℝ)|
              ≤ ∑ i : Fin m', |((c i : ℕ) : ℝ) * (w i b : ℝ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin m', (Nstep : ℝ) * (D : ℝ) ^ 13 := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                exact mul_le_mul (by exact_mod_cast (c i).isLt.le) (hw_bd_D13 i b)
                  (abs_nonneg _) (Nat.cast_nonneg _)
            _ = (m' : ℝ) * (Nstep : ℝ) * (D : ℝ) ^ 13 := by simp [mul_assoc]
        have hG_eq : (G : ℝ) = 2 * (D : ℝ) ^ (36 * m') := by dsimp only [G]; push_cast; rfl
        have hN_eq : (Nstep : ℝ) = (D : ℝ) ^ (36 * m' - 30) := by dsimp only [Nstep]; push_cast; rfl
        have hmD : 2 * (m' : ℝ) ≤ (D : ℝ) ^ 2 := by
          have : 2 * m' ≤ D := by dsimp only [D]; omega
          have h1 : (2 * m' : ℝ) ≤ (D : ℝ) := by exact_mod_cast this
          have h2 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
          nlinarith
        rw [hN_eq] at hsum
        rw [hG_eq]
        have hexp : 36 * m' - 30 + 13 + 15 + 2 = 36 * m' := by omega
        calc |∑ i : Fin m', ((c i : ℕ) : ℝ) * (w i b : ℝ)| * (4 * (D : ℝ) ^ 15)
            ≤ ((m' : ℝ) * (D : ℝ) ^ (36 * m' - 30) * (D : ℝ) ^ 13) * (4 * (D : ℝ) ^ 15) :=
              mul_le_mul_of_nonneg_right hsum (by positivity)
          _ = 2 * (2 * (m' : ℝ)) * (D : ℝ) ^ (36 * m' - 30 + 13 + 15) := by
              rw [pow_add, pow_add]; ring
          _ ≤ 2 * (D : ℝ) ^ 2 * (D : ℝ) ^ (36 * m' - 30 + 13 + 15) := by
              have : (0 : ℝ) ≤ (D : ℝ) ^ (36 * m' - 30 + 13 + 15) := by positivity
              nlinarith
          _ = 2 * (D : ℝ) ^ (36 * m') := by
              rw [mul_assoc, ← pow_add, show 2 + (36 * m' - 30 + 13 + 15) = 36 * m' by omega]
          _ = 1 * (2 * (D : ℝ) ^ (36 * m')) := (one_mul _).symm
      have hu_norm : ∀ c : Fin m' → Fin Nstep, ∑ b : Fin D, (uOf c b) ^ 2 < (ρ / 10) ^ 2 := by
        intro c
        calc ∑ b : Fin D, (uOf c b) ^ 2
            ≤ ∑ _b : Fin D, (1 / (4 * (D : ℝ) ^ 15)) ^ 2 := by
              refine Finset.sum_le_sum fun b _ => ?_
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hu_inf c b) 2
          _ = (D : ℝ) / (16 * (D : ℝ) ^ 30) := by simp [mul_pow, ← pow_mul]; ring
          _ < (ρ / 10) ^ 2 := by
              dsimp only [ρ]
              rw [div_pow, inv_pow, ← pow_mul, inv_eq_one_div, div_div]
              rw [div_lt_div_iff₀ (by positivity) (by positivity)]
              have hD10 : (100 : ℝ) < (D : ℝ) ^ 21 := by
                have hD2 : (60000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge
                calc (100 : ℝ) < (D : ℝ) := by linarith
                  _ = (D : ℝ) ^ 1 := (pow_one _).symm
                  _ ≤ (D : ℝ) ^ 21 := pow_le_pow_right₀ (by linarith) (by omega)
              have hpow : (D : ℝ) ^ 30 = (D : ℝ) ^ 9 * (D : ℝ) ^ 21 := by rw [← pow_add]
              have hD9 : (D : ℝ) * (D : ℝ) ^ (4 * 2) = (D : ℝ) ^ 9 := by ring
              nlinarith [pow_pos hD_pos 9, hD10, hpow, hD9]
      -- For fixed box k : Fin m' → Fin G, bound the single-vector hit count!
      have hsingle_hit : ∀ k : Fin m' → Fin G,
          let hitSet := Finset.univ.filter (fun z : Fin D → ZMod P =>
            ∃ c : Fin m' → Fin Nstep, ∀ i : Fin m',
              ((k i : ℕ) : ℝ) / (G : ℝ) ≤ Int.fract (∑ b : Fin D, (w i b : ℝ) * (embed P (z b) + uOf c b)) ∧
              Int.fract (∑ b : Fin D, (w i b : ℝ) * (embed P (z b) + uOf c b)) <
                (((k i : ℕ) + 1 : ℕ) : ℝ) / (G : ℝ))
          ((D : ℝ) ^ (62 * t))⁻¹ * (P : ℝ) ^ D ≤ (hitSet.card : ℝ) := by
        intro k
        dsimp only
        let hitOf (c : Fin m' → Fin Nstep) : Finset (Fin D → ZMod P) :=
          Finset.univ.filter (fun z => ∀ i : Fin m',
            ((k i : ℕ) : ℝ) / (G : ℝ) ≤ Int.fract (∑ b : Fin D, (w i b : ℝ) * (embed P (z b) + uOf c b)) ∧
            Int.fract (∑ b : Fin D, (w i b : ℝ) * (embed P (z b) + uOf c b)) <
              (((k i : ℕ) + 1 : ℕ) : ℝ) / (G : ℝ))
        -- Distinct c1 ≠ c2 give DISJOINT hitOf c1 and hitOf c2!
        have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m' → Fin Nstep)) hitOf := by
          intro c1 _ c2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [hitOf, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
          let η : Fin D → ℤ := fun b => ∑ i : Fin m', (((c1 i : ℕ) : ℤ) - ((c2 i : ℕ) : ℤ)) * w i b
          have hη_ne : ∃ b : Fin D, η b ≠ 0 := by
            by_contra hall; push Not at hall
            have hlin : ∑ i : Fin m', ((((c1 i : ℕ) : ℤ) - ((c2 i : ℕ) : ℤ) : ℤ) : ℚ) •
                (fun b => (w i b : ℚ)) = 0 := by
              ext b; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
              have : (η b : ℚ) = 0 := by rw [hall b]; simp
              simpa [η] using this
            have hcoeff := (linearIndependent_iff'.mp hw_ind) Finset.univ _ hlin
            apply hne; funext i
            have hi0 : ((((c1 i : ℕ) : ℤ) - ((c2 i : ℕ) : ℤ) : ℤ) : ℚ) = 0 := hcoeff i (Finset.mem_univ i)
            have : ((c1 i : ℕ) : ℤ) - ((c2 i : ℕ) : ℤ) = 0 := by exact_mod_cast hi0
            exact Fin.ext (by omega)
          -- Since η ≠ 0 and η = ∑ d_i w_i, ∑ d_i (w_i · η) = ∑ (η b)^2 > 0, so some w_i · η ≠ 0!
          have hdot_ne : ∃ i : Fin m', ∑ b : Fin D, w i b * η b ≠ 0 := by
            by_contra hall; push Not at hall
            have hsq0 : ∑ b : Fin D, (η b) ^ 2 = 0 := by
              calc ∑ b : Fin D, (η b) ^ 2 = ∑ b : Fin D, η b * η b := by simp [sq]
                _ = ∑ b : Fin D, (∑ i : Fin m', (((c1 i : ℕ) : ℤ) - ((c2 i : ℕ) : ℤ)) * w i b) * η b := rfl
                _ = ∑ i : Fin m', (((c1 i : ℕ) : ℤ) - ((c2 i : ℕ) : ℤ)) * ∑ b : Fin D, w i b * η b := by
                    simp_rw [Finset.sum_mul, mul_assoc, Finset.mul_sum]; rw [Finset.sum_comm]
                _ = 0 := by simp [hall]
            obtain ⟨b0, hb0⟩ := hη_ne
            have hpos : 0 < (η b0) ^ 2 := sq_pos_of_ne_zero hb0
            have hle : (η b0) ^ 2 ≤ ∑ b : Fin D, (η b) ^ 2 :=
              Finset.single_le_sum (fun b _ => sq_nonneg _) (Finset.mem_univ b0)
            omega
          obtain ⟨i, hi_ne⟩ := hdot_ne
          -- Compute diff = ∑ w i b * (uOf c1 b - uOf c2 b) = (∑ w i b * η b) / G
          let diff := (∑ b : Fin D, (w i b : ℝ) * (embed P (z b) + uOf c1 b)) -
                      (∑ b : Fin D, (w i b : ℝ) * (embed P (z b) + uOf c2 b))
          have hdiff_eq : diff = ((∑ b : Fin D, w i b * η b : ℤ) : ℝ) / (G : ℝ) := by
            dsimp only [diff, uOf, η]
            rw [← Finset.sum_sub_distrib, Int.cast_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun b _ => ?_
            push_cast
            field_simp [hG_R.ne']
            congr 1
            rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          have hdiff_lt_half : |diff| < 1 / 2 := by
            have hdiff_u : diff = ∑ b : Fin D, (w i b : ℝ) * (uOf c1 b - uOf c2 b) := by
              dsimp only [diff]; rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun b _ => by ring
            rw [hdiff_u]
            calc |∑ b : Fin D, (w i b : ℝ) * (uOf c1 b - uOf c2 b)|
                ≤ ∑ b : Fin D, |(w i b : ℝ) * (uOf c1 b - uOf c2 b)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _b : Fin D, (D : ℝ) ^ 13 * (2 / (4 * (D : ℝ) ^ 15)) := by
                  refine Finset.sum_le_sum fun b _ => ?_
                  rw [abs_mul]
                  have hu12 : |uOf c1 b - uOf c2 b| ≤ 2 / (4 * (D : ℝ) ^ 15) := by
                    calc |uOf c1 b - uOf c2 b| ≤ |uOf c1 b| + |uOf c2 b| := abs_sub _ _
                      _ ≤ 1 / (4 * (D : ℝ) ^ 15) + 1 / (4 * (D : ℝ) ^ 15) :=
                          add_le_add (hu_inf c1 b) (hu_inf c2 b)
                      _ = 2 / (4 * (D : ℝ) ^ 15) := by ring
                  exact mul_le_mul (hw_bd_D13 i b) hu12 (abs_nonneg _) (by positivity)
              _ = 1 / (2 * (D : ℝ)) := by simp; field_simp [hD_pos.ne']; ring
              _ < 1 / 2 := by
                  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
                  have : (60000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge
                  linarith
          have htd_ge : 1 / (G : ℝ) ≤ tdist diff := by
            rw [tdist_eq_abs_of_le_half hdiff_lt_half.le, hdiff_eq, abs_div, abs_of_pos hG_R]
            apply div_le_div_of_nonneg_right _ hG_R.le
            have : (1 : ℤ) ≤ |∑ b : Fin D, w i b * η b| := by
              have := abs_pos.mpr hi_ne; omega
            exact_mod_cast this
          have htd_lt : tdist diff < 1 / (G : ℝ) := by
            have hki := hz1 i
            have hki2 := hz2 i
            have hcast : (((k i : ℕ) + 1 : ℕ) : ℝ) / (G : ℝ) = ((k i : ℕ) : ℝ) / (G : ℝ) + 1 / (G : ℝ) := by
              push_cast; ring
            rw [hcast] at hki hki2
            exact tdist_fract_lt_of_same_interval hki.1 hki.2 hki2.1 hki2.2
          linarith
        -- Lower bound each |hitOf c| via surjective linear map φ!
        have hhitOf_lb : ∀ c : Fin m' → Fin Nstep,
            (P : ℝ) ^ D / ((4 : ℝ) ^ m' * ((D : ℝ) ^ (36 * m')) ^ m') ≤ ((hitOf c).card : ℝ) := by
          intro c
          let β : Fin m' → ℝ := fun i => ∑ b : Fin D, (w i b : ℝ) * uOf c b
          let targetBox : Finset (Fin m' → ZMod P) :=
            Fintype.piFinset (fun i : Fin m' =>
              Finset.univ.filter (fun a : ZMod P =>
                ((k i : ℕ) : ℝ) / (G : ℝ) ≤ Int.fract (embed P a + β i) ∧
                Int.fract (embed P a + β i) < (((k i : ℕ) + 1 : ℕ) : ℝ) / (G : ℝ)))
          have hsub : Finset.univ.filter (fun z => φ z ∈ targetBox) ⊆ hitOf c := by
            intro z hz
            simp only [targetBox, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, hitOf] at hz ⊢
            intro i
            have hi := hz i
            obtain ⟨m_int, hm_int⟩ := embed_sum_int_mul_sub (P := P) Finset.univ (w i) z
            have hsum_eq : ∑ b : Fin D, (w i b : ℝ) * (embed P (z b) + uOf c b) =
                (embed P (φ z i) + β i) + (-(m_int : ℝ)) := by
              change ∑ b : Fin D, (w i b : ℝ) * (embed P (z b) + uOf c b) =
                (embed P (∑ b : Fin D, (w i b : ZMod P) * z b) + ∑ b : Fin D, (w i b : ℝ) * uOf c b) + (-(m_int : ℝ))
              simp_rw [mul_add, Finset.sum_add_distrib]
              linarith
            rw [hsum_eq, ← Int.cast_neg, Int.fract_add_intCast]
            exact hi
          have hpre := card_preimage_of_surjective_linearMap φ hφ_surj targetBox
          have hbox_lb : (P / G) ^ m' ≤ targetBox.card := by
            rw [Fintype.card_piFinset]
            calc (P / G) ^ m' = ∏ _i : Fin m', (P / G) := by simp
              _ ≤ ∏ i : Fin m', _ := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
                  (fun i _ => card_zmod_fract_in_interval hG_pos (by omega) (k i) (β i))
          have hPG_lb : (P : ℝ) / (2 * (G : ℝ)) ≤ ((P / G : ℕ) : ℝ) := by
            have hdiv : P < (P / G + 1) * G := by
              have := Nat.lt_div_mul_add (a := P) (b := G) (by omega); linarith
            have hPG2 : 2 * G ≤ P := h2G_le_P
            have h1 : 1 ≤ P / G := Nat.div_pos (by omega) (by omega)
            have h2 : P ≤ 2 * (P / G) * G := by nlinarith
            have h2R : (P : ℝ) ≤ 2 * ((P / G : ℕ) : ℝ) * (G : ℝ) := by exact_mod_cast h2
            rw [div_le_iff₀ (by positivity)]
            linarith
          have hpreR : ((Finset.univ.filter (fun z => φ z ∈ targetBox)).card : ℝ) * (P : ℝ) ^ m' =
              (targetBox.card : ℝ) * (P : ℝ) ^ D := by
            have hpre_nat : (Finset.univ.filter (fun z => φ z ∈ targetBox)).card * P ^ m' =
                targetBox.card * P ^ D := by
              rw [Fintype.card_fun, ZMod.card, Fintype.card_fin,
                  Fintype.card_fun, ZMod.card, Fintype.card_fin] at hpre
              convert hpre
            exact_mod_cast hpre_nat
          have hboxR : ((P : ℝ) / (2 * (G : ℝ))) ^ m' ≤ (targetBox.card : ℝ) := by
            calc ((P : ℝ) / (2 * (G : ℝ))) ^ m' ≤ ((P / G : ℕ) : ℝ) ^ m' :=
                  pow_le_pow_left₀ (by positivity) hPG_lb m'
              _ ≤ (targetBox.card : ℝ) := by exact_mod_cast hbox_lb
          have h2G : 2 * (G : ℝ) = 4 * (D : ℝ) ^ (36 * m') := by dsimp only [G]; push_cast; ring
          have hcard_ge : ((Finset.univ.filter (fun z => φ z ∈ targetBox)).card : ℝ) ≤ ((hitOf c).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          have hPm_pos : (0 : ℝ) < (P : ℝ) ^ m' := pow_pos hP_R m'
          have hstep : (P : ℝ) ^ D / ((4 : ℝ) ^ m' * ((D : ℝ) ^ (36 * m')) ^ m') * (P : ℝ) ^ m' ≤
              ((hitOf c).card : ℝ) * (P : ℝ) ^ m' := by
            calc (P : ℝ) ^ D / ((4 : ℝ) ^ m' * ((D : ℝ) ^ (36 * m')) ^ m') * (P : ℝ) ^ m'
                = ((P : ℝ) / (2 * (G : ℝ))) ^ m' * (P : ℝ) ^ D := by
                  rw [h2G, div_pow, mul_pow]; field_simp [hD_pos.ne']
              _ ≤ (targetBox.card : ℝ) * (P : ℝ) ^ D :=
                  mul_le_mul_of_nonneg_right hboxR (by positivity)
              _ = ((Finset.univ.filter (fun z => φ z ∈ targetBox)).card : ℝ) * (P : ℝ) ^ m' := hpreR.symm
              _ ≤ ((hitOf c).card : ℝ) * (P : ℝ) ^ m' := mul_le_mul_of_nonneg_right hcard_ge hPm_pos.le
          exact le_of_mul_le_mul_right hstep hPm_pos
        -- Sum over all c : Fin m' → Fin Nstep using disjointness
        have hbi_sub : (Finset.univ : Finset (Fin m' → Fin Nstep)).biUnion hitOf ⊆
            Finset.univ.filter (fun z : Fin D → ZMod P =>
              ∃ c : Fin m' → Fin Nstep, ∀ i : Fin m',
                ((k i : ℕ) : ℝ) / (G : ℝ) ≤ Int.fract (∑ b : Fin D, (w i b : ℝ) * (embed P (z b) + uOf c b)) ∧
                Int.fract (∑ b : Fin D, (w i b : ℝ) * (embed P (z b) + uOf c b)) <
                  (((k i : ℕ) + 1 : ℕ) : ℝ) / (G : ℝ)) := by
          intro z hz
          obtain ⟨c, -, hzc⟩ := Finset.mem_biUnion.mp hz
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, c, (Finset.mem_filter.mp hzc).2⟩
        have hbi_eq := Finset.card_biUnion hdisj
        have hsum_lb : (Nstep : ℝ) ^ m' * ((P : ℝ) ^ D / ((4 : ℝ) ^ m' * ((D : ℝ) ^ (36 * m')) ^ m')) ≤
            ((Finset.univ.biUnion hitOf).card : ℝ) := by
          rw [hbi_eq, Nat.cast_sum]
          calc (Nstep : ℝ) ^ m' * ((P : ℝ) ^ D / ((4 : ℝ) ^ m' * ((D : ℝ) ^ (36 * m')) ^ m'))
              = ∑ _c : Fin m' → Fin Nstep, ((P : ℝ) ^ D / ((4 : ℝ) ^ m' * ((D : ℝ) ^ (36 * m')) ^ m')) := by
                simp
            _ ≤ ∑ c : Fin m' → Fin Nstep, ((hitOf c).card : ℝ) :=
                Finset.sum_le_sum fun c _ => hhitOf_lb c
        have hratio : ((D : ℝ) ^ (62 * t))⁻¹ * (P : ℝ) ^ D ≤
            (Nstep : ℝ) ^ m' * ((P : ℝ) ^ D / ((4 : ℝ) ^ m' * ((D : ℝ) ^ (36 * m')) ^ m')) := by
          have hN_eq : (Nstep : ℝ) ^ m' = ((D : ℝ) ^ (36 * m')) ^ m' / ((D : ℝ) ^ 30) ^ m' := by
            dsimp only [Nstep]
            rw [Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_mul, eq_div_iff (pow_ne_zero _ hD_pos.ne'),
              ← pow_add]
            congr 1; have : 30 * m' ≤ 36 * m' * m' := by nlinarith
            have hsub : (36 * m' - 30) * m' + 30 * m' = 36 * m' * m' := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            exact hsub
          rw [hN_eq]
          have hcancel : ((D : ℝ) ^ (36 * m')) ^ m' / ((D : ℝ) ^ 30) ^ m' *
              ((P : ℝ) ^ D / ((4 : ℝ) ^ m' * ((D : ℝ) ^ (36 * m')) ^ m')) =
              ((4 : ℝ) ^ m' * ((D : ℝ) ^ 30) ^ m')⁻¹ * (P : ℝ) ^ D := by
            field_simp [hD_pos.ne']
          rw [hcancel]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [inv_le_inv₀ (by positivity) (by positivity)]
          have h4D : (4 : ℝ) ≤ (D : ℝ) := by
            have : (60000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge
            linarith
          calc (4 : ℝ) ^ m' * ((D : ℝ) ^ 30) ^ m'
              ≤ (D : ℝ) ^ m' * (D : ℝ) ^ (30 * m') := by
                rw [← pow_mul]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h4D m') (by positivity)
            _ = (D : ℝ) ^ (31 * m') := by rw [← pow_add]; congr 1; omega
            _ ≤ (D : ℝ) ^ (62 * t) := pow_le_pow_right₀ (by linarith) (by omega)
        exact le_trans hratio (le_trans hsum_lb (by exact_mod_cast Finset.card_le_card hbi_sub))
      -- Now for fixed k, bound the number of ω ∈ Ω where ALL s ∈ Fin S miss hitSet!
      let badForBox (k : Fin m' → Fin G) : Finset Ω :=
        Finset.univ.filter (fun ω =>
          ∀ (s : Fin S) (u : Fin D → ℝ),
            (∑ b : Fin D, (u b) ^ 2 < (ρ / 10) ^ 2) →
            ¬ ∀ i : Fin m',
              ((k i : ℕ) : ℝ) / (G : ℝ) ≤ Int.fract (∑ b : Fin D, (w i b : ℝ) * (toR ω (blockIdx y s) b + u b)) ∧
              Int.fract (∑ b : Fin D, (w i b : ℝ) * (toR ω (blockIdx y s) b + u b)) <
                (((k i : ℕ) + 1 : ℕ) : ℝ) / (G : ℝ))
      have hbadBox_card : ∀ k : Fin m' → Fin G,
          ((badForBox k).card : ℝ) ≤ Real.exp (-((D : ℝ) ^ (138 * t))) * (Fintype.card Ω : ℝ) := by
        intro k
        let hitSet := Finset.univ.filter (fun z : Fin D → ZMod P =>
          ∃ c : Fin m' → Fin Nstep, ∀ i : Fin m',
            ((k i : ℕ) : ℝ) / (G : ℝ) ≤ Int.fract (∑ b : Fin D, (w i b : ℝ) * (embed P (z b) + uOf c b)) ∧
            Int.fract (∑ b : Fin D, (w i b : ℝ) * (embed P (z b) + uOf c b)) <
              (((k i : ℕ) + 1 : ℕ) : ℝ) / (G : ℝ))
        let blockSet : Finset (Fin M) := Finset.univ.image (fun s : Fin S => blockIdx y s)
        have hblock_card : blockSet.card = S := by
          rw [Finset.card_image_of_injective]
          · simp
          · intro s1 s2 hs; exact (Prod.mk.inj (hblockIdx_inj hs)).2
        let allowed : Fin M → Finset (Fin D → ZMod P) := fun i =>
          if i ∈ blockSet then hitSetᶜ else Finset.univ
        have hsub : badForBox k ⊆ Fintype.piFinset allowed := by
          intro ω hω
          rw [Fintype.mem_piFinset]
          intro i
          dsimp only [allowed]
          split_ifs with hi
          · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hi
            rw [Finset.mem_compl]
            intro hmem
            obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hmem).2
            exact (Finset.mem_filter.mp hω).2 s (uOf c) (hu_norm c) hc
          · exact Finset.mem_univ _
        have hpi_card : (Fintype.piFinset allowed).card =
            (hitSetᶜ.card) ^ S * (P ^ D) ^ (M - S) := by
          rw [Fintype.card_piFinset, ← Finset.prod_mul_prod_compl blockSet]
          have h1 : ∏ i ∈ blockSet, (allowed i).card = (hitSetᶜ.card) ^ S := by
            have : ∀ i ∈ blockSet, (allowed i).card = hitSetᶜ.card := fun i hi => by
              dsimp only [allowed]; rw [if_pos hi]
            rw [Finset.prod_congr rfl this, Finset.prod_const, hblock_card]
          have h2 : ∏ i ∈ blockSetᶜ, (allowed i).card = (P ^ D) ^ (M - S) := by
            have : ∀ i ∈ blockSetᶜ, (allowed i).card = P ^ D := fun i hi => by
              dsimp only [allowed]; rw [if_neg (Finset.mem_compl.mp hi)]; simp [ZMod.card]
            have hcpl : blockSetᶜ.card = M - S := by
              have := Finset.card_add_card_compl blockSet
              rw [Fintype.card_fin, hblock_card] at this; omega
            rw [Finset.prod_congr rfl this, Finset.prod_const, hcpl]
          rw [h1, h2]
        have hmiss_le : (hitSetᶜ.card : ℝ) ≤ (1 - ((D : ℝ) ^ (62 * t))⁻¹) * (P : ℝ) ^ D := by
          have htot : hitSet.card + hitSetᶜ.card = P ^ D := by
            rw [Finset.card_add_card_compl]
            simp [ZMod.card]
          have htotR : (hitSet.card : ℝ) + (hitSetᶜ.card : ℝ) = (P : ℝ) ^ D := by exact_mod_cast htot
          have hlb := hsingle_hit k
          linarith
        have hS_le_M : S ≤ M := by rw [← hMSY]; exact Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega))
        have h1mp_exp : (1 - ((D : ℝ) ^ (62 * t))⁻¹) ^ S ≤ Real.exp (-((D : ℝ) ^ (138 * t))) := by
          have hstep : 1 - ((D : ℝ) ^ (62 * t))⁻¹ ≤ Real.exp (-((D : ℝ) ^ (62 * t))⁻¹) := by
            linarith [Real.add_one_le_exp (-((D : ℝ) ^ (62 * t))⁻¹)]
          have hnn : 0 ≤ 1 - ((D : ℝ) ^ (62 * t))⁻¹ := by
            have : (1 : ℝ) ≤ (D : ℝ) ^ (62 * t) := one_le_pow₀ (by exact_mod_cast (show 1 ≤ D by omega))
            have : ((D : ℝ) ^ (62 * t))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
            linarith
          calc (1 - ((D : ℝ) ^ (62 * t))⁻¹) ^ S
              ≤ (Real.exp (-((D : ℝ) ^ (62 * t))⁻¹)) ^ S := pow_le_pow_left₀ hnn hstep S
            _ = Real.exp ((S : ℝ) * (-((D : ℝ) ^ (62 * t))⁻¹)) := by rw [← Real.exp_nat_mul]
            _ = Real.exp (-((D : ℝ) ^ (138 * t))) := by
                congr 1
                dsimp only [S]
                rw [Nat.cast_pow, mul_neg, neg_inj, ← div_eq_mul_inv,
                  div_eq_iff (pow_ne_zero _ hD_pos.ne'), ← pow_add]
                congr 1; omega
        calc ((badForBox k).card : ℝ)
            ≤ ((Fintype.piFinset allowed).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          _ = (hitSetᶜ.card : ℝ) ^ S * ((P : ℝ) ^ D) ^ (M - S) := by
              rw [hpi_card]; push_cast; rfl
          _ ≤ ((1 - ((D : ℝ) ^ (62 * t))⁻¹) * (P : ℝ) ^ D) ^ S * ((P : ℝ) ^ D) ^ (M - S) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hmiss_le S) (by positivity)
          _ = (1 - ((D : ℝ) ^ (62 * t))⁻¹) ^ S * (Fintype.card Ω : ℝ) := by
              rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hS_le_M, hΩ_card, Nat.cast_pow,
                ← pow_mul]
          _ ≤ Real.exp (-((D : ℝ) ^ (138 * t))) * (Fintype.card Ω : ℝ) :=
              mul_le_mul_of_nonneg_right h1mp_exp hΩ_pos.le
      have hbi_sub : Finset.univ.filter (fun ω => ∃ k : Fin m' → Fin G, ω ∈ badForBox k) ⊆
          (Finset.univ : Finset (Fin m' → Fin G)).biUnion badForBox := by
        intro ω hω
        obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hω).2
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hk⟩
      have hcard_filt :
          (@Finset.filter Ω (fun ω : Ω =>
            ∃ k : Fin (m.val + 1) → Fin (2 * D ^ (36 * (m.val + 1))),
              ∀ (s : Fin S) (u : Fin D → ℝ),
                (∑ b : Fin D, (u b) ^ 2 < (ρ / 10) ^ 2) →
                ¬ ∀ i : Fin (m.val + 1),
                  ((k i : ℕ) : ℝ) / ((2 * D ^ (36 * (m.val + 1)) : ℕ) : ℝ) ≤
                    Int.fract (∑ b : Fin D, (w i b : ℝ) * (toR ω (blockIdx y s) b + u b)) ∧
                  Int.fract (∑ b : Fin D, (w i b : ℝ) * (toR ω (blockIdx y s) b + u b)) <
                    (((k i : ℕ) + 1 : ℕ) : ℝ) / ((2 * D ^ (36 * (m.val + 1)) : ℕ) : ℝ))
            (Classical.decPred _) Finset.univ).card =
          (Finset.univ.filter (fun ω => ∃ k : Fin m' → Fin G, ω ∈ badForBox k)).card := by
        congr 1; ext ω; simp [badForBox, G, m']
      rw [hcard_filt]
      calc ((Finset.univ.filter (fun ω => ∃ k : Fin m' → Fin G, ω ∈ badForBox k)).card : ℝ)
          ≤ (((Finset.univ : Finset (Fin m' → Fin G)).biUnion badForBox).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hbi_sub
        _ ≤ ∑ k : Fin m' → Fin G, ((badForBox k).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _k : Fin m' → Fin G, (Real.exp (-((D : ℝ) ^ (138 * t))) * (Fintype.card Ω : ℝ)) :=
            Finset.sum_le_sum fun k _ => hbadBox_card k
        _ = ((G : ℝ) ^ m') * Real.exp (-((D : ℝ) ^ (138 * t))) * (Fintype.card Ω : ℝ) := by
            simp [mul_assoc]
    · simp; positivity
  -- Union bound over all y ∈ Fin Y, m ∈ Fin (2 * t), v : Fin (m + 1) → BndVec!
  let F2 : Finset Ω :=
    (Finset.univ : Finset (Fin Y)).biUnion fun y =>
      (Finset.univ : Finset (Fin (2 * t))).biUnion fun m =>
        (Finset.univ : Finset (Fin (m.val + 1) → BndVec)).biUnion fun v =>
          BadPair y m v
  have hF2_lt : (F2.card : ℝ) < (1 / 4 : ℝ) * (Fintype.card Ω : ℝ) := by
    have hBnd_card : Fintype.card BndVec ≤ D ^ (13 * D) := by
      have hIcc : (Finset.Icc (-(Q : ℤ)) (Q : ℤ)).card ≤ D ^ 13 := by
        rw [Int.card_Icc]
        have h1 : (Q : ℤ) + 1 - -(Q : ℤ) = 2 * (Q : ℤ) + 1 := by ring
        rw [h1]
        have h2 : (2 * (Q : ℤ) + 1).toNat = 2 * Q + 1 := by omega
        rw [h2]
        dsimp only [Q]
        have : 2 * D ^ 12 + 1 ≤ D * D ^ 12 := by
          have : 3 ≤ D := by omega
          have : 1 ≤ D ^ 12 := Nat.pow_pos (by omega)
          nlinarith
        calc 2 * D ^ 12 + 1 ≤ D * D ^ 12 := this
          _ = D ^ 13 := by ring
      calc Fintype.card BndVec = ((Finset.Icc (-(Q : ℤ)) (Q : ℤ)).card) ^ D := by
            dsimp only [BndVec]; rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
        _ ≤ (D ^ 13) ^ D := Nat.pow_le_pow_left hIcc D
        _ = D ^ (13 * D) := by rw [← pow_mul]
    have hsum_le : (F2.card : ℝ) ≤ (D : ℝ) ^ (5400 * t ^ 2) *
        Real.exp (-((D : ℝ) ^ (138 * t))) * (Fintype.card Ω : ℝ) := by
      have h1 : (F2.card : ℝ) ≤ ∑ y : Fin Y, ∑ m : Fin (2 * t), ∑ v : Fin (m.val + 1) → BndVec,
          ((BadPair y m v).card : ℝ) := by
        have hnat : F2.card ≤ ∑ y : Fin Y, ∑ m : Fin (2 * t), ∑ v : Fin (m.val + 1) → BndVec,
            (BadPair y m v).card := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun y _ => ?_)
          exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun m _ => Finset.card_biUnion_le)
        exact_mod_cast hnat
      have hinner : ∀ (y : Fin Y) (m : Fin (2 * t)),
          ∑ v : Fin (m.val + 1) → BndVec, ((BadPair y m v).card : ℝ) ≤
            (D : ℝ) ^ (5350 * t ^ 2) * Real.exp (-((D : ℝ) ^ (138 * t))) * (Fintype.card Ω : ℝ) := by
        intro y m
        have hm_le : m.val + 1 ≤ 2 * t := by have := m.isLt; omega
        have hG_bd : ((2 * D ^ (36 * (m.val + 1)) : ℕ) : ℝ) ^ (m.val + 1) ≤ (D : ℝ) ^ (150 * t ^ 2) := by
          have h2leD : 2 ≤ D := by omega
          have hbase : (2 * D ^ (36 * (m.val + 1)) : ℕ) ≤ D ^ (37 * (m.val + 1)) := by
            calc 2 * D ^ (36 * (m.val + 1))
                ≤ D ^ (m.val + 1) * D ^ (36 * (m.val + 1)) :=
                  Nat.mul_le_mul_right _ (le_trans h2leD (Nat.le_self_pow (by omega) D))
              _ = D ^ (37 * (m.val + 1)) := by rw [← pow_add]; congr 1; omega
          have hpow : (2 * D ^ (36 * (m.val + 1))) ^ (m.val + 1) ≤ D ^ (150 * t ^ 2) := by
            calc (2 * D ^ (36 * (m.val + 1))) ^ (m.val + 1)
                ≤ (D ^ (37 * (m.val + 1))) ^ (m.val + 1) := Nat.pow_le_pow_left hbase _
              _ = D ^ (37 * (m.val + 1) * (m.val + 1)) := by rw [← pow_mul]
              _ ≤ D ^ (150 * t ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
          exact_mod_cast hpow
        have hv_card : (Fintype.card (Fin (m.val + 1) → BndVec) : ℝ) ≤ (D : ℝ) ^ (5200 * t ^ 2) := by
          have hnat : Fintype.card (Fin (m.val + 1) → BndVec) ≤ D ^ (5200 * t ^ 2) := by
            calc Fintype.card (Fin (m.val + 1) → BndVec)
                = (Fintype.card BndVec) ^ (m.val + 1) := by rw [Fintype.card_fun, Fintype.card_fin]
              _ ≤ (D ^ (13 * D)) ^ (m.val + 1) := Nat.pow_le_pow_left hBnd_card _
              _ = D ^ (13 * D * (m.val + 1)) := by rw [← pow_mul]
              _ ≤ D ^ (5200 * t ^ 2) := Nat.pow_le_pow_right (by omega) (by dsimp only [D]; nlinarith)
          exact_mod_cast hnat
        calc ∑ v : Fin (m.val + 1) → BndVec, ((BadPair y m v).card : ℝ)
            ≤ ∑ _v : Fin (m.val + 1) → BndVec,
                ((D : ℝ) ^ (150 * t ^ 2) * Real.exp (-((D : ℝ) ^ (138 * t))) * (Fintype.card Ω : ℝ)) := by
              refine Finset.sum_le_sum fun v _ => (hBadPair_card y m v).trans ?_
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG_bd (Real.exp_pos _).le) hΩ_pos.le
          _ = (Fintype.card (Fin (m.val + 1) → BndVec) : ℝ) *
                ((D : ℝ) ^ (150 * t ^ 2) * Real.exp (-((D : ℝ) ^ (138 * t))) * (Fintype.card Ω : ℝ)) := by simp
          _ ≤ (D : ℝ) ^ (5200 * t ^ 2) *
                ((D : ℝ) ^ (150 * t ^ 2) * Real.exp (-((D : ℝ) ^ (138 * t))) * (Fintype.card Ω : ℝ)) :=
              mul_le_mul_of_nonneg_right hv_card (by positivity)
          _ = (D : ℝ) ^ (5350 * t ^ 2) * Real.exp (-((D : ℝ) ^ (138 * t))) * (Fintype.card Ω : ℝ) := by
              rw [← mul_assoc, ← mul_assoc, ← pow_add]; congr 3; ring
      calc (F2.card : ℝ)
          ≤ ∑ _y : Fin Y, ∑ _m : Fin (2 * t),
              ((D : ℝ) ^ (5350 * t ^ 2) * Real.exp (-((D : ℝ) ^ (138 * t))) * (Fintype.card Ω : ℝ)) :=
            h1.trans (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun m _ => hinner y m)
        _ = (Y : ℝ) * ((2 * t : ℕ) : ℝ) *
              ((D : ℝ) ^ (5350 * t ^ 2) * Real.exp (-((D : ℝ) ^ (138 * t))) * (Fintype.card Ω : ℝ)) := by
            simp [mul_assoc]
        _ ≤ (D : ℝ) ^ (50 * t ^ 2) *
              ((D : ℝ) ^ (5350 * t ^ 2) * Real.exp (-((D : ℝ) ^ (138 * t))) * (Fintype.card Ω : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hnat : Y * (2 * t) ≤ D ^ (50 * t ^ 2) := by
              have h2tD : 2 * t ≤ D := by dsimp only [D]; omega
              calc Y * (2 * t) ≤ D ^ (8 * t) * D := Nat.mul_le_mul_left _ h2tD
                _ = D ^ (8 * t + 1) := by rw [pow_succ]
                _ ≤ D ^ (50 * t ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
            exact_mod_cast hnat
        _ = (D : ℝ) ^ (5400 * t ^ 2) * Real.exp (-((D : ℝ) ^ (138 * t))) * (Fintype.card Ω : ℝ) := by
            rw [← mul_assoc, ← mul_assoc, ← pow_add]; congr 3; ring
    have hexp_win : (D : ℝ) ^ (5400 * t ^ 2) * Real.exp (-((D : ℝ) ^ (138 * t))) < 1 / 4 := by
      have hlog : Real.log (D : ℝ) ≤ (D : ℝ) := (Real.log_le_sub_one_of_pos hD_pos).trans (by linarith)
      have hpow_exp : (D : ℝ) ^ (5400 * t ^ 2) = Real.exp ((5400 * t ^ 2 : ℕ) * Real.log (D : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log hD_pos]
      rw [hpow_exp, ← Real.exp_add]
      have hneg_lt : ((5400 * t ^ 2 : ℕ) : ℝ) * Real.log (D : ℝ) + -((D : ℝ) ^ (138 * t)) < -2 := by
        have h1 : ((5400 * t ^ 2 : ℕ) : ℝ) * Real.log (D : ℝ) ≤ (D : ℝ) ^ 4 := by
          have h5400 : (5400 * t ^ 2 : ℕ) ≤ D ^ 3 := by dsimp only [D]; nlinarith
          have h5400R : ((5400 * t ^ 2 : ℕ) : ℝ) ≤ (D : ℝ) ^ 3 := by exact_mod_cast h5400
          calc ((5400 * t ^ 2 : ℕ) : ℝ) * Real.log (D : ℝ)
              ≤ (D : ℝ) ^ 3 * (D : ℝ) := mul_le_mul h5400R hlog
                (Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))) (by positivity)
            _ = (D : ℝ) ^ 4 := by ring
        have h2 : (D : ℝ) ^ 4 + 2 < (D : ℝ) ^ (138 * t) := by
          have hD5 : (D : ℝ) ^ 5 ≤ (D : ℝ) ^ (138 * t) :=
            pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ D by omega)) (by omega)
          have hD4_pos : (2 : ℝ) < (D : ℝ) ^ 4 := by
            have hD6 : (60000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge
            have hD2 : (60000 : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by nlinarith
            nlinarith
          have : (60000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge
          nlinarith [hD5, hD4_pos, show (D : ℝ) ^ 5 = (D : ℝ) ^ 4 * (D : ℝ) by ring]
        linarith
      have h4e : Real.exp (-2 : ℝ) < 1 / 4 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
        have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1, Real.exp_one_gt_d9]
      exact (Real.exp_lt_exp.mpr hneg_lt).trans h4e
    nlinarith [hsum_le, hexp_win, hΩ_pos]
  -- Pick ω ∈ Ω \ (F1 ∪ F2)!
  have hex_ω : ∃ ω : Ω, ω ∉ F1 ∧ ω ∉ F2 := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset Ω) ⊆ F1 ∪ F2 := fun ω _ => by
      by_cases h1 : ω ∈ F1
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (hall ω h1)
    have hle : (Fintype.card Ω : ℝ) ≤ (F1.card : ℝ) + (F2.card : ℝ) := by
      have : Fintype.card Ω ≤ F1.card + F2.card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le F1 F2)
      exact_mod_cast this
    linarith
  obtain ⟨ω, hω1, hω2⟩ := hex_ω
  refine ⟨toR ω, ?_, ?_⟩
  · -- Condition 1
    intro i1 i2 i3 hne
    by_contra hall; push Not at hall
    apply hω1
    exact Finset.mem_biUnion.mpr ⟨(i1, i2, i3), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩⟩
  · -- Condition 2
    intro S0 hdim xstar
    let S0' : Set (Fin D → ℤ) := {ξ ∈ S0 | ∀ b : Fin D, |ξ b| ≤ (D : ℤ) ^ 12}
    let V0 : Submodule ℚ (Fin D → ℚ) :=
      Submodule.span ℚ ((fun (ξ : Fin D → ℤ) (b : Fin D) => (ξ b : ℚ)) '' S0')
    have hV0_le : V0 ≤ Submodule.span ℚ ((fun (ξ : Fin D → ℤ) (b : Fin D) => (ξ b : ℚ)) '' S0) :=
      Submodule.span_mono (Set.image_mono fun _ h => h.1)
    have hdim0 : Module.finrank ℚ V0 ≤ 2 * t :=
      (Submodule.finrank_mono hV0_le).trans hdim
    by_cases hm0 : Module.finrank ℚ V0 = 0
    · -- Trivial subspace: all ξ ∈ S0' are 0!
      have hS0'_zero : ∀ ξ ∈ S0', ξ = 0 := by
        intro ξ hξ
        have hmem : (fun b => (ξ b : ℚ)) ∈ V0 := Submodule.subset_span ⟨ξ, hξ, rfl⟩
        have hbot : V0 = ⊥ := Submodule.finrank_eq_zero.mp hm0
        rw [hbot, Submodule.mem_bot] at hmem
        ext b
        have hb : (ξ b : ℚ) = 0 := congrFun hmem b
        exact_mod_cast hb
      refine ⟨fun k => blockIdx k ⟨0, Nat.pow_pos (by omega)⟩, fun _ _ => 0, ?_, ?_, ?_⟩
      · intro k1 k2 hk; exact (Prod.mk.inj (hblockIdx_inj hk)).1
      · intro k; simp; positivity
      · intro k ξ hξ hbd
        have h0 := hS0'_zero ξ ⟨hξ, hbd⟩
        rw [h0]; simp [tdist]
    · -- Nonzero subspace: dimension m' ∈ [1, 2t]
      set m' := Module.finrank ℚ V0
      have hm'_pos : 1 ≤ m' := by omega
      have hm'_lt : m' - 1 < 2 * t := by omega
      let mIdx : Fin (2 * t) := ⟨m' - 1, hm'_lt⟩
      have hmIdx_eq : mIdx.val + 1 = m' := by dsimp only [mIdx]; omega
      -- Extract a basis of m' elements from S0'!
      obtain ⟨bs, hbs_sub, hbs_span, hbs_ind⟩ := exists_linearIndependent ℚ
        ((fun (ξ : Fin D → ℤ) (b : Fin D) => (ξ b : ℚ)) '' S0')
      have hS0'_fin : S0'.Finite :=
        (Finset.finite_toSet (Fintype.piFinset fun _ : Fin D => Finset.Icc (-(Q : ℤ)) (Q : ℤ))).subset
          fun ξ hξ => Fintype.mem_piFinset.mpr fun b => Finset.mem_Icc.mpr (abs_le.mp (hξ.2 b))
      have hbs_fin : bs.Finite := (hS0'_fin.image _).subset hbs_sub
      let : Fintype bs := hbs_fin.fintype
      have hbs_card : Fintype.card bs = mIdx.val + 1 := by
        have hfr := finrank_span_eq_card hbs_ind
        rw [Subtype.range_coe, hbs_span] at hfr
        change m' = Fintype.card bs at hfr
        omega
      let ebs : Fin (mIdx.val + 1) ≃ bs := (Fintype.equivFinOfCardEq hbs_card).symm
      have hbs_ex : ∀ i : Fin (mIdx.val + 1), ∃ ξ ∈ S0', (fun b => (ξ b : ℚ)) = (ebs i : Fin D → ℚ) :=
        fun i => hbs_sub (ebs i).2
      choose vraw hvraw_mem hvraw_eq using hbs_ex
      let v : Fin (mIdx.val + 1) → BndVec := fun i b =>
        ⟨vraw i b, Finset.mem_Icc.mpr (abs_le.mp ((hvraw_mem i).2 b))⟩
      have hv_ind : LinearIndependent ℚ (fun i b => ((v i b).1 : ℚ)) := by
        have hcomp : (fun i b => ((v i b).1 : ℚ)) = (fun x : bs => (x : Fin D → ℚ)) ∘ ebs := by
          funext i b; exact congrFun (hvraw_eq i) b
        rw [hcomp]
        exact hbs_ind.comp ebs ebs.injective
      have hv_span : Submodule.span ℚ (Set.range (fun i b => ((v i b).1 : ℚ))) = V0 := by
        have hrg : Set.range (fun i b => ((v i b).1 : ℚ)) = bs := by
          ext x; constructor
          · rintro ⟨i, rfl⟩
            have h1 : (fun b => ((v i b).1 : ℚ)) = (ebs i : Fin D → ℚ) := funext fun b => congrFun (hvraw_eq i) b
            dsimp only
            rw [h1]; exact (ebs i).2
          · intro hx
            refine ⟨ebs.symm ⟨x, hx⟩, ?_⟩
            funext b
            have := congrFun (hvraw_eq (ebs.symm ⟨x, hx⟩)) b
            simpa [v] using this
        rw [hrg, hbs_span]
      -- Extract Mahler short basis w for v!
      have hspec := (mahler_short_basis (m := mIdx.val + 1) (D := D) (Q := Q) (by omega)
        (Nat.pow_pos (by omega)) (fun i b => (v i b).1)
        (fun i b => abs_le.mpr (Finset.mem_Icc.mp (v i b).2)) hv_ind).choose_spec
      let w : Fin (mIdx.val + 1) → Fin D → ℤ := wOf mIdx v hv_ind
      obtain ⟨-, -, -, hw_gen⟩ := hspec
      let G : ℕ := 2 * D ^ (36 * (mIdx.val + 1))
      have hG_pos : (0 : ℝ) < (G : ℝ) := by
        dsimp only [G]; positivity
      -- Locate xstar in a cube kstar : Fin (mIdx.val + 1) → Fin G!
      let kstar : Fin (mIdx.val + 1) → Fin G := fun i =>
        ⟨Nat.floor (Int.fract (∑ b : Fin D, (w i b : ℝ) * xstar b) * (G : ℝ)), by
          rw [Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hG_pos.le)]
          have hlt1 : Int.fract (∑ b : Fin D, (w i b : ℝ) * xstar b) < 1 := Int.fract_lt_one _
          nlinarith⟩
      have hkstar_mem : ∀ i : Fin (mIdx.val + 1),
          ((kstar i : ℕ) : ℝ) / (G : ℝ) ≤ Int.fract (∑ b : Fin D, (w i b : ℝ) * xstar b) ∧
          Int.fract (∑ b : Fin D, (w i b : ℝ) * xstar b) < (((kstar i : ℕ) + 1 : ℕ) : ℝ) / (G : ℝ) := by
        intro i
        constructor
        · rw [div_le_iff₀ hG_pos]
          exact Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hG_pos.le)
        · rw [lt_div_iff₀ hG_pos]
          simpa [kstar] using Nat.lt_floor_add_one (Int.fract (∑ b : Fin D, (w i b : ℝ) * xstar b) * (G : ℝ))
      -- Since ω ∉ F2, for EVERY y : Fin Y, ω ∉ BadPair y mIdx v, giving s_y and u_y!
      have hex_y : ∀ y : Fin Y, ∃ (s : Fin S) (u : Fin D → ℝ),
          (∑ b : Fin D, (u b) ^ 2 < (ρ / 10) ^ 2) ∧
          (∀ i : Fin (mIdx.val + 1),
            ((kstar i : ℕ) : ℝ) / (G : ℝ) ≤ Int.fract (∑ b : Fin D, (w i b : ℝ) * (toR ω (blockIdx y s) b + u b)) ∧
            Int.fract (∑ b : Fin D, (w i b : ℝ) * (toR ω (blockIdx y s) b + u b)) <
              (((kstar i : ℕ) + 1 : ℕ) : ℝ) / (G : ℝ)) := by
        intro y
        have hnot : ω ∉ BadPair y mIdx v := fun hm =>
          hω2 (Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨mIdx, Finset.mem_univ _,
              Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hm⟩⟩⟩)
        have hnot' : ¬ (∃ k : Fin (mIdx.val + 1) → Fin G,
            ∀ (s : Fin S) (u : Fin D → ℝ),
              (∑ b : Fin D, (u b) ^ 2 < (ρ / 10) ^ 2) →
              ¬ ∀ i : Fin (mIdx.val + 1),
                ((k i : ℕ) : ℝ) / (G : ℝ) ≤ Int.fract (∑ b : Fin D, (w i b : ℝ) * (toR ω (blockIdx y s) b + u b)) ∧
                Int.fract (∑ b : Fin D, (w i b : ℝ) * (toR ω (blockIdx y s) b + u b)) <
                  (((k i : ℕ) + 1 : ℕ) : ℝ) / (G : ℝ)) := by
          intro hex
          exact hnot (hmem_BadPair y mIdx v hv_ind ω hex)
        push Not at hnot'
        exact hnot' kstar
      choose s_of u_of hu_norm hu_box using hex_y
      refine ⟨fun y => blockIdx y (s_of y), u_of, ?_, hu_norm, ?_⟩
      · intro y1 y2 hy; exact (Prod.mk.inj (hblockIdx_inj hy)).1
      · intro y ξ hξ hbd
        have hξ_mem : (fun b => (ξ b : ℚ)) ∈ Submodule.span ℚ (Set.range (fun i b => ((v i b).1 : ℚ))) := by
          rw [hv_span]
          exact Submodule.subset_span ⟨ξ, ⟨hξ, hbd⟩, rfl⟩
        obtain ⟨n, hn_eq, hn_bd⟩ := hw_gen ξ hξ_mem hbd
        have hlin : ∑ b : Fin D, (ξ b : ℝ) * (toR ω (blockIdx y (s_of y)) b + u_of y b - xstar b) =
            ∑ i : Fin (mIdx.val + 1), (n i : ℝ) *
              ((∑ b : Fin D, (w i b : ℝ) * (toR ω (blockIdx y (s_of y)) b + u_of y b)) -
               (∑ b : Fin D, (w i b : ℝ) * xstar b)) := by
          have h1 : ∀ b : Fin D, (ξ b : ℝ) = ∑ i : Fin (mIdx.val + 1), (n i : ℝ) * (w i b : ℝ) := by
            intro b; exact_mod_cast hn_eq b
          simp_rw [h1, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [hlin]
        have htd_each : ∀ i : Fin (mIdx.val + 1),
            tdist ((∑ b : Fin D, (w i b : ℝ) * (toR ω (blockIdx y (s_of y)) b + u_of y b)) -
                   (∑ b : Fin D, (w i b : ℝ) * xstar b)) < 1 / (G : ℝ) := by
          intro i
          have h1 := hu_box y i
          have h2 := hkstar_mem i
          have hcast : (((kstar i : ℕ) + 1 : ℕ) : ℝ) / (G : ℝ) = ((kstar i : ℕ) : ℝ) / (G : ℝ) + 1 / (G : ℝ) := by
            push_cast; ring
          rw [hcast] at h1 h2
          exact tdist_fract_lt_of_same_interval h1.1 h1.2 h2.1 h2.2
        have hm1_le_D : mIdx.val + 1 + 1 ≤ D := by
          have := mIdx.isLt; dsimp only [D]; omega
        have hn_D28 : ∀ i : Fin (mIdx.val + 1), |(n i : ℝ)| ≤ (D : ℝ) ^ (28 * (mIdx.val + 1)) := by
          intro i
          have h1 : |(n i : ℝ)| ≤ (((mIdx.val + 1 + 1).factorial : ℕ) : ℝ) *
              (((mIdx.val + 1 : ℕ) : ℝ) * (Q : ℝ)) ^ (mIdx.val + 1 + 1) := by
            exact_mod_cast hn_bd i
          have hfac : (mIdx.val + 1 + 1).factorial ≤ D ^ (mIdx.val + 1 + 1) := by
            calc (mIdx.val + 1 + 1).factorial ≤ (mIdx.val + 1 + 1) ^ (mIdx.val + 1 + 1) :=
                  Nat.factorial_le_pow _
              _ ≤ D ^ (mIdx.val + 1 + 1) := Nat.pow_le_pow_left hm1_le_D _
          have hmQ : (mIdx.val + 1) * Q ≤ D ^ 13 := by
            dsimp only [Q]
            calc (mIdx.val + 1) * D ^ 12 ≤ D * D ^ 12 := Nat.mul_le_mul_right _ (by omega)
              _ = D ^ 13 := by ring
          have hprod : (mIdx.val + 1 + 1).factorial * ((mIdx.val + 1) * Q) ^ (mIdx.val + 1 + 1) ≤
              D ^ (28 * (mIdx.val + 1)) := by
            calc (mIdx.val + 1 + 1).factorial * ((mIdx.val + 1) * Q) ^ (mIdx.val + 1 + 1)
                ≤ D ^ (mIdx.val + 1 + 1) * (D ^ 13) ^ (mIdx.val + 1 + 1) :=
                  Nat.mul_le_mul hfac (Nat.pow_le_pow_left hmQ _)
              _ = D ^ (14 * (mIdx.val + 1 + 1)) := by
                  rw [← pow_mul, ← pow_add]; congr 1; ring
              _ ≤ D ^ (28 * (mIdx.val + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
          exact h1.trans (by exact_mod_cast hprod)
        calc tdist (∑ i : Fin (mIdx.val + 1), (n i : ℝ) *
              ((∑ b : Fin D, (w i b : ℝ) * (toR ω (blockIdx y (s_of y)) b + u_of y b)) -
               (∑ b : Fin D, (w i b : ℝ) * xstar b)))
            ≤ ∑ i : Fin (mIdx.val + 1), tdist ((n i : ℝ) *
              ((∑ b : Fin D, (w i b : ℝ) * (toR ω (blockIdx y (s_of y)) b + u_of y b)) -
               (∑ b : Fin D, (w i b : ℝ) * xstar b))) := tdist_sum_le _ _
          _ ≤ ∑ i : Fin (mIdx.val + 1), |(n i : ℝ)| * (1 / (G : ℝ)) := by
              refine Finset.sum_le_sum fun i _ => (tdist_int_mul_le _ _).trans ?_
              exact mul_le_mul_of_nonneg_left (htd_each i).le (abs_nonneg _)
          _ ≤ ∑ _i : Fin (mIdx.val + 1), (D : ℝ) ^ (28 * (mIdx.val + 1)) * (1 / (G : ℝ)) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hn_D28 i) (by positivity)
          _ = ((mIdx.val + 1 : ℕ) : ℝ) * (D : ℝ) ^ (28 * (mIdx.val + 1)) / (2 * (D : ℝ) ^ (36 * (mIdx.val + 1))) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp only [G]; push_cast; ring
          _ < 1 / 100 := by
              rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
              have hmD : ((mIdx.val + 1 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show mIdx.val + 1 ≤ D by omega)
              have hD8 : 100 * (D : ℝ) < 2 * (D : ℝ) ^ (8 * (mIdx.val + 1)) := by
                have h1 : (D : ℝ) ^ 2 ≤ (D : ℝ) ^ (8 * (mIdx.val + 1)) :=
                  pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ D by omega)) (by omega)
                have hDbig : (60000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge
                nlinarith [h1, hDbig]
              have h36 : (D : ℝ) ^ (36 * (mIdx.val + 1)) =
                  (D : ℝ) ^ (28 * (mIdx.val + 1)) * (D : ℝ) ^ (8 * (mIdx.val + 1)) := by
                rw [← pow_add]; congr 1; omega
              rw [h36]
              nlinarith [pow_pos hD_pos (28 * (mIdx.val + 1)), hmD, hD8]

/- ## Section 4: Pillar 2 — Diophantine rotation on the finite prime grid -/

/- ## Section 5: Pillar 3 — Fourier hitting lemma via finite grid orthogonality -/

/- ## Section 6: Combine Pillars 1, 2, 3 into Zach Hunter's 2-coloring theorem -/

/- ## Section 7: Bridge to `Green14.W` and Hunter's asymptotic bound -/

end OMA.Hunter

open Filter Topology

theorem OMA.solution : OMA.R_Green14_green_14_polynomial_R1.H1 := by
  refine ⟨300, ?_⟩
  intro t ht
  simpa [OMA.Hunter.tdist] using OMA.Hunter.hunter_H1 t ht
