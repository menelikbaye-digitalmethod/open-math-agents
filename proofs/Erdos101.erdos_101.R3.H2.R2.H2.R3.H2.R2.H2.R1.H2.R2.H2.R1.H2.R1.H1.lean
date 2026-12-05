import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Finite anchor sampling and two-line recovery

New proof of the complete reduction step listed below.

Sources and attribution, all from merged upstream main:
* The subset-count argument generalizes hB_cnt in namespace Scratch42120H1,
  proofs/Erdos101.erdos_101.R1.H2.R4.H1.lean,
  by the contributors to lefttosolve2/open-math-agents. That source file
  contains no individual credit line.
* The affine-line equality argument follows @weed1231,
  proofs/Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1.R2.H1.lean,
  which attributes its line lemma to the upstream Erdos211 line_pair_eq.

Both sources were verified on main commit
97716dcfbdc5f533b0b99c78eac14e7586b338ec.
Source repository: https://github.com/lefttosolve2/open-math-agents
Licence: Apache License 2.0; see the accompanying LICENSE and NOTICE.
-/



namespace E101Selection
open Finset
open scoped BigOperators

lemma exists_three {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f g h : Ω → ℝ) (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hf : ∑ x, f x ≤ (Fintype.card Ω : ℝ) * a)
    (hg : ∑ x, g x ≤ (Fintype.card Ω : ℝ) * b)
    (hh : ∑ x, h x ≤ (Fintype.card Ω : ℝ) * c) :
    ∃ x, f x ≤ 3 * a ∧ g x ≤ 3 * b ∧ h x ≤ 6 * c := by
  classical
  by_contra hn
  push_neg at hn
  let F : Ω → ℝ := fun x => f x / (3 * a) + g x / (3 * b) + h x / (6 * c)
  have hp : ∀ x, 1 < F x := by
    intro x
    have hfa : 0 ≤ f x / (3 * a) := div_nonneg (hf0 x) (by positivity)
    have hgb : 0 ≤ g x / (3 * b) := div_nonneg (hg0 x) (by positivity)
    have hhc : 0 ≤ h x / (6 * c) := div_nonneg (hh0 x) (by positivity)
    dsimp [F]
    by_cases hx : f x ≤ 3 * a
    · by_cases hy : g x ≤ 3 * b
      · have hlast : 1 < h x / (6 * c) :=
          (lt_div_iff₀ (by positivity)).2 (by simpa using hn x hx hy)
        linarith
      · have hmid : 1 < g x / (3 * b) :=
          (lt_div_iff₀ (by positivity)).2 (by simpa using lt_of_not_ge hy)
        linarith
    · have hfirst : 1 < f x / (3 * a) :=
        (lt_div_iff₀ (by positivity)).2 (by simpa using lt_of_not_ge hx)
      linarith
  have hs : (Fintype.card Ω : ℝ) < ∑ x, F x := by
    calc (Fintype.card Ω : ℝ) = ∑ _x : Ω, (1 : ℝ) := by simp
      _ < ∑ x : Ω, F x := by
        exact sum_lt_sum (fun x _ => (hp x).le)
          ⟨Classical.arbitrary Ω, mem_univ _, hp _⟩
  have hfa : (∑ x, f x) / (3 * a) ≤ (Fintype.card Ω : ℝ) / 3 := by
    calc (∑ x, f x) / (3 * a) ≤ ((Fintype.card Ω : ℝ) * a) / (3 * a) :=
      div_le_div_of_nonneg_right hf (by positivity)
    _ = (Fintype.card Ω : ℝ) / 3 := by field_simp
  have hgb : (∑ x, g x) / (3 * b) ≤ (Fintype.card Ω : ℝ) / 3 := by
    calc (∑ x, g x) / (3 * b) ≤ ((Fintype.card Ω : ℝ) * b) / (3 * b) :=
      div_le_div_of_nonneg_right hg (by positivity)
    _ = (Fintype.card Ω : ℝ) / 3 := by field_simp
  have hhc : (∑ x, h x) / (6 * c) ≤ (Fintype.card Ω : ℝ) / 6 := by
    calc (∑ x, h x) / (6 * c) ≤ ((Fintype.card Ω : ℝ) * c) / (6 * c) :=
      div_le_div_of_nonneg_right hh (by positivity)
    _ = (Fintype.card Ω : ℝ) / 6 := by field_simp
  have he : ∑ x, F x = (∑ x, f x) / (3 * a) + (∑ x, g x) / (3 * b) +
      (∑ x, h x) / (6 * c) := by simp [F, sum_add_distrib, sum_div]
  have hn0 : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [he] at hs
  linarith

end E101Selection



/-!
Finite normalized sampling helpers for the E101 two-round extraction attempt.
The subset-count proof below generalizes the hB_cnt argument in the merged file
proofs/Erdos101.erdos_101.R1.H2.R4.H1.lean, namespace Scratch42120H1,
lefttosolve2/open-math-agents, Apache-2.0.
Read from main snapshot 4a975fc68a3f7023e0d388874f41bdcae76d168c.
-/

namespace NormalizedSampling
open Finset
open scoped Classical BigOperators

lemma subset_count {α : Type*} [DecidableEq α] (U : Finset α) {q : ℕ} (hq : 0 < q) :
    let Ω := ↥U → Fin q
    let B (f : Ω) : Finset α := U.filter (fun u => ∃ h : u ∈ U, f ⟨u, h⟩ = ⟨0, hq⟩)
    ∀ R : Finset α, R ⊆ U →
      q ^ R.card * (Finset.univ.filter (fun f : Ω => R ⊆ B f)).card = Fintype.card Ω := by
  intro Ω B
  intro R hRU
  let ι : (↥(U \ R) → Fin q) → Ω := fun g x =>
    if hx : (x : α) ∈ R then ⟨0, hq⟩
    else g ⟨x, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
  have hinj : Function.Injective ι := by
    intro g₁ g₂ h
    funext y
    have hy := Finset.mem_sdiff.mp y.2
    have hx := congr_fun h ⟨y.1, hy.1⟩
    simp only [ι, dif_neg hy.2] at hx
    exact hx
  have himg : Finset.univ.image ι = Finset.univ.filter (fun f : Ω => R ⊆ B f) := by
    ext f
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨g, rfl⟩ u huR
      refine Finset.mem_filter.mpr ⟨hRU huR, hRU huR, ?_⟩
      simp only [ι, dif_pos huR]
    · intro hRB
      refine ⟨fun y => f ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩, ?_⟩
      funext x
      by_cases hxR : (x : α) ∈ R
      · simp only [ι, dif_pos hxR]
        have hmem := Finset.mem_filter.mp (hRB hxR)
        exact hmem.2.2.symm
      · simp only [ι, dif_neg hxR]
  have hcard_f : (Finset.univ.filter (fun f : Ω => R ⊆ B f)).card = q ^ (U \ R).card := by
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ]
    simp [Fintype.card_fin]
  have hadd : R.card + (U \ R).card = U.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card hRU
  rw [hcard_f, ← pow_add, hadd]
  simp [Ω, Fintype.card_fin]

noncomputable def sample {α : Type*} [DecidableEq α] (U : Finset α) {q : ℕ} (hq : 0 < q)
    (f : ↥U → Fin q) : Finset α :=
  U.filter (fun u => ∃ h : u ∈ U, f ⟨u, h⟩ = ⟨0, hq⟩)

noncomputable def Z {α : Type*} [DecidableEq α] (U : Finset α) {q : ℕ} (hq : 0 < q)
    (R : Finset α) (f : ↥U → Fin q) : ℝ :=
  if R ⊆ sample U hq f then (q : ℝ) ^ R.card else 0

lemma sample_mean {α : Type*} [DecidableEq α] (U : Finset α) {q : ℕ} (hq : 0 < q)
    (R : Finset α) (hR : R ⊆ U) :
    ∑ f : ↥U → Fin q, Z U hq R f = (Fintype.card (↥U → Fin q) : ℝ) := by
  classical
  have he : ∑ f : ↥U → Fin q, Z U hq R f =
      (q : ℝ) ^ R.card * ((univ.filter (fun f : ↥U → Fin q => R ⊆ sample U hq f)).card : ℝ) := by
    dsimp only [Z]
    rw [← sum_filter]
    simp [mul_comm]
  rw [he]
  exact_mod_cast subset_count U hq R hR

lemma sample_cross {α : Type*} [DecidableEq α] (U : Finset α) {q : ℕ} (hq : 0 < q)
    (R S : Finset α) (hR : R ⊆ U) (hS : S ⊆ U) :
    ∑ f : ↥U → Fin q, Z U hq R f * Z U hq S f =
      (Fintype.card (↥U → Fin q) : ℝ) * (q : ℝ) ^ (R ∩ S).card := by
  classical
  have hf (f : ↥U → Fin q) : Z U hq R f * Z U hq S f =
      if R ∪ S ⊆ sample U hq f then (q : ℝ) ^ R.card * (q : ℝ) ^ S.card else 0 := by
    dsimp only [Z]
    simp only [union_subset_iff]
    split_ifs <;> simp_all
  simp_rw [hf]
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul]
  have hcnt : (q : ℝ) ^ (R ∪ S).card *
      ((univ.filter (fun f : ↥U → Fin q => R ∪ S ⊆ sample U hq f)).card : ℝ) =
        (Fintype.card (↥U → Fin q) : ℝ) := by
    exact_mod_cast subset_count U hq (R ∪ S) (union_subset hR hS)
  have he : (q : ℝ) ^ R.card * (q : ℝ) ^ S.card =
      (q : ℝ) ^ (R ∪ S).card * (q : ℝ) ^ (R ∩ S).card := by
    rw [← pow_add, ← pow_add, card_union_add_card_inter]
  rw [he, ← hcnt]
  ring

lemma power_row_bound {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (I : Finset ι) (H : ι → Finset α) (q b : ℕ) (hq : 0 < q)
    (hcard : ∀ i ∈ I, (H i).card ≤ 8)
    (hlow : ∀ i ∈ I,
      (I.filter (fun j => 0 < (H i ∩ H j).card ∧ (H i ∩ H j).card ≤ 4)).card ≤ 16 * b)
    (hhigh : ∀ i ∈ I,
      (I.filter (fun j => 5 ≤ (H i ∩ H j).card)).card ≤ 64) :
    ∀ i ∈ I, ∑ j ∈ I, q ^ (H i ∩ H j).card ≤
      I.card + 16 * b * q ^ 4 + 64 * q ^ 8 := by
  classical
  intro i hi
  have hc (j : ι) : (H i ∩ H j).card ≤ 8 :=
    (card_le_card inter_subset_left).trans (hcard i hi)
  calc ∑ j ∈ I, q ^ (H i ∩ H j).card
      ≤ ∑ j ∈ I, (1 + (if 0 < (H i ∩ H j).card ∧ (H i ∩ H j).card ≤ 4 then q ^ 4 else 0) +
        (if 5 ≤ (H i ∩ H j).card then q ^ 8 else 0)) := by
        apply sum_le_sum
        intro j hj
        by_cases hz : (H i ∩ H j).card = 0
        · simp [hz]
        · have hp : 0 < (H i ∩ H j).card := Nat.pos_of_ne_zero hz
          by_cases h4 : (H i ∩ H j).card ≤ 4
          · simp only [hp, h4, and_self, ↓reduceIte]
            have h5 : ¬ 5 ≤ (H i ∩ H j).card := by omega
            rw [if_neg h5, add_zero]
            have h := Nat.pow_le_pow_right hq h4
            omega
          · have h5 : 5 ≤ (H i ∩ H j).card := by omega
            simp only [h4, and_false, ↓reduceIte, h5, add_zero]
            have h := Nat.pow_le_pow_right hq (hc j)
            omega
    _ = I.card +
        (I.filter (fun j => 0 < (H i ∩ H j).card ∧ (H i ∩ H j).card ≤ 4)).card * q ^ 4 +
        (I.filter (fun j => 5 ≤ (H i ∩ H j).card)).card * q ^ 8 := by
      rw [sum_add_distrib, sum_add_distrib]
      simp only [sum_const, nsmul_eq_mul, Nat.mul_one]
      rw [← sum_filter, ← sum_filter]
      simp
    _ ≤ _ := by gcongr <;> first | exact hlow i hi | exact hhigh i hi

lemma chebyshev_count {Ω : Type*} [Fintype Ω] (X : Ω → ℝ)
    (d Q V : ℝ) (hd : 0 < d) (hQ : 2 * Q ≤ d)
    (hvar : ∑ f : Ω, (X f - d) ^ 2 ≤ (Fintype.card Ω : ℝ) * d * V) :
    d * ((univ.filter (fun f : Ω => X f ≤ Q)).card : ℝ) ≤
      (Fintype.card Ω : ℝ) * (4 * V) := by
  classical
  let Bad := univ.filter (fun f : Ω => X f ≤ Q)
  have hb : (Bad.card : ℝ) * (d / 2) ^ 2 ≤ ∑ f : Ω, (X f - d) ^ 2 := by
    calc (Bad.card : ℝ) * (d / 2) ^ 2
        = ∑ _f ∈ Bad, (d / 2) ^ 2 := by simp
      _ ≤ ∑ f ∈ Bad, (X f - d) ^ 2 := by
        apply sum_le_sum
        intro f hf
        have hx := (mem_filter.mp hf).2
        have he : d / 2 ≤ d - X f := by linarith
        have hp := sq_le_sq₀ (by positivity : 0 ≤ d / 2) (by linarith : 0 ≤ d - X f)
        have hs := hp.mpr he
        nlinarith
      _ ≤ ∑ f : Ω, (X f - d) ^ 2 :=
        sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  have hmul : d * ((Bad.card : ℝ) * d) ≤
      d * ((Fintype.card Ω : ℝ) * (4 * V)) := by
    nlinarith [hb.trans hvar]
  have h := (mul_le_mul_iff_right₀ hd).mp hmul
  simpa [Bad, mul_comm] using h

lemma variance_of_moments {Ω : Type*} [Fintype Ω] (X : Ω → ℝ) (d V : ℝ)
    (hmean : ∑ f : Ω, X f = (Fintype.card Ω : ℝ) * d)
    (hsecond : ∑ f : Ω, (X f) ^ 2 ≤ (Fintype.card Ω : ℝ) * (d ^ 2 + d * V)) :
    ∑ f : Ω, (X f - d) ^ 2 ≤ (Fintype.card Ω : ℝ) * d * V := by
  have he : ∑ f : Ω, (X f - d) ^ 2 =
      (∑ f : Ω, (X f) ^ 2) - 2 * d * (∑ f : Ω, X f) +
        (Fintype.card Ω : ℝ) * d ^ 2 := by
    simp_rw [show ∀ f : Ω, (X f - d) ^ 2 = (X f) ^ 2 - (2 * d) * X f + d ^ 2 by
      intro f; ring]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    simp
  rw [he, hmean]
  nlinarith

lemma sampled_few {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (U : Finset α) (I : Finset ι) (H : ι → Finset α) (q b m : ℕ) (hq : 0 < q)
    (hsub : ∀ i ∈ I, H i ⊆ U)
    (hcard : ∀ i ∈ I, (H i).card ≤ 8)
    (hlow : ∀ i ∈ I,
      (I.filter (fun j => 0 < (H i ∩ H j).card ∧ (H i ∩ H j).card ≤ 4)).card ≤ 16 * b)
    (hhigh : ∀ i ∈ I,
      (I.filter (fun j => 5 ≤ (H i ∩ H j).card)).card ≤ 64)
    (hdegree : 2 * m ≤ I.card) :
    m * (univ.filter (fun f : ↥U → Fin q =>
      (I.filter (fun i => H i ⊆ sample U hq f)).card < 2)).card ≤
        Fintype.card (↥U → Fin q) * (32 * b * q ^ 4 + 128 * q ^ 8) := by
  classical
  let Ω := ↥U → Fin q
  let Bad := univ.filter (fun f : Ω => (I.filter (fun i => H i ⊆ sample U hq f)).card < 2)
  change m * Bad.card ≤ _
  by_cases large : 2 * q ^ 8 ≤ I.card
  · let X (f : Ω) : ℝ := ∑ i ∈ I, Z U hq (H i) f
    let V : ℝ := (16 * b * q ^ 4 + 64 * q ^ 8 : ℕ)
    have hd : 0 < (I.card : ℝ) := by
      exact_mod_cast (show 0 < I.card by have hp : 0 < q ^ 8 := pow_pos hq _; omega)
    have hmean : ∑ f : Ω, X f = (Fintype.card Ω : ℝ) * (I.card : ℝ) := by
      dsimp only [X]
      rw [sum_comm]
      rw [sum_congr rfl (fun i hi => sample_mean U hq (H i) (hsub i hi))]
      simp only [sum_const, nsmul_eq_mul]
      exact mul_comm _ _
    have hsecond : ∑ f : Ω, (X f) ^ 2 ≤
        (Fintype.card Ω : ℝ) * ((I.card : ℝ) ^ 2 + (I.card : ℝ) * V) := by
      have expand : ∑ f : Ω, (X f) ^ 2 =
          ∑ i ∈ I, ∑ j ∈ I, ∑ f : Ω, Z U hq (H i) f * Z U hq (H j) f := by
        simp only [X, sq, sum_mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i hi
        exact sum_comm
      rw [expand]
      have hi (i : ι) (hi : i ∈ I) :
          ∑ j ∈ I, ∑ f : Ω, Z U hq (H i) f * Z U hq (H j) f ≤
            (Fintype.card Ω : ℝ) * ((I.card : ℝ) + V) := by
        rw [sum_congr rfl (fun j hj => sample_cross U hq (H i) (H j) (hsub i hi) (hsub j hj)), ← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have row := power_row_bound I H q b hq hcard hlow hhigh i hi
        have rowR : ∑ j ∈ I, (q : ℝ) ^ (H i ∩ H j).card ≤
            (I.card : ℝ) + (16 * b * q ^ 4 : ℕ) + (64 * q ^ 8 : ℕ) := by
          exact_mod_cast row
        simpa only [V, Nat.cast_add, add_assoc] using rowR
      calc ∑ i ∈ I, ∑ j ∈ I, ∑ f : Ω, Z U hq (H i) f * Z U hq (H j) f
          ≤ ∑ _i ∈ I, (Fintype.card Ω : ℝ) * ((I.card : ℝ) + V) := sum_le_sum hi
        _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
    have hvar := variance_of_moments X (I.card : ℝ) V hmean hsecond
    have hbad : Bad ⊆ univ.filter (fun f : Ω => X f ≤ (q : ℝ) ^ 8) := by
      intro f hf
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      let J := I.filter (fun i => H i ⊆ sample U hq f)
      have hJ : J.card ≤ 1 := by
        have h : J.card < 2 := (mem_filter.mp hf).2
        omega
      have hX : X f = ∑ i ∈ J, (q : ℝ) ^ (H i).card := by simp [X, Z, J, sum_filter]
      rw [hX]
      calc ∑ i ∈ J, (q : ℝ) ^ (H i).card
          ≤ ∑ _i ∈ J, (q : ℝ) ^ 8 := by
            apply sum_le_sum
            intro i hi
            exact_mod_cast Nat.pow_le_pow_right hq (hcard i (mem_filter.mp hi).1)
        _ ≤ (q : ℝ) ^ 8 := by
          simp only [sum_const, nsmul_eq_mul]
          have hJr : (J.card : ℝ) ≤ 1 := by exact_mod_cast hJ
          nlinarith [show 0 ≤ (q : ℝ) ^ 8 by positivity]
    have hcheb := chebyshev_count X (I.card : ℝ) ((q : ℝ) ^ 8) V hd
      (by exact_mod_cast large) hvar
    have hbadR : (Bad.card : ℝ) ≤ ((univ.filter (fun f : Ω => X f ≤ (q : ℝ) ^ 8)).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card hbad)
    have hmR : 2 * (m : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hdegree
    have hest : (m : ℝ) * (Bad.card : ℝ) ≤ (Fintype.card Ω : ℝ) * (2 * V) := by
      have hb0 : (0 : ℝ) ≤ Bad.card := Nat.cast_nonneg _
      have h1 := mul_le_mul_of_nonneg_left hbadR hd.le
      have h2 := mul_le_mul_of_nonneg_right hmR hb0
      nlinarith
    have he : (2 * V) = ((32 * b * q ^ 4 + 128 * q ^ 8 : ℕ) : ℝ) := by
      dsimp [V]
      push_cast
      ring
    rw [he] at hest
    exact_mod_cast hest
  · have hm : m ≤ q ^ 8 := by omega
    have hbad := card_le_univ Bad
    calc m * Bad.card ≤ q ^ 8 * Fintype.card Ω := Nat.mul_le_mul hm hbad
      _ ≤ Fintype.card Ω * (32 * b * q ^ 4 + 128 * q ^ 8) := by
        rw [mul_comm (q ^ 8)]
        apply Nat.mul_le_mul_left
        omega

end NormalizedSampling

namespace NormalizedSampling
open Finset
open scoped Classical BigOperators

lemma fixed_support_sum {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (U : Finset α) (I : Finset ι) (H : ι → Finset α) {q r : ℕ} (hq : 0 < q)
    (hsub : ∀ i ∈ I, H i ⊆ U) (hcard : ∀ i ∈ I, (H i).card = r) :
    q ^ r * (∑ f : ↥U → Fin q, (I.filter (fun i => H i ⊆ sample U hq f)).card) =
      Fintype.card (↥U → Fin q) * I.card := by
  classical
  have hswap : (∑ f : ↥U → Fin q, (I.filter (fun i => H i ⊆ sample U hq f)).card) =
      ∑ i ∈ I, (univ.filter (fun f : ↥U → Fin q => H i ⊆ sample U hq f)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (f : ↥U → Fin q) (i : ι) => H i ⊆ sample U hq f)
  rw [hswap, mul_sum]
  have he (i : ι) (hi : i ∈ I) :
      q ^ r * (univ.filter (fun f : ↥U → Fin q => H i ⊆ sample U hq f)).card =
        Fintype.card (↥U → Fin q) := by
    have hm := sample_mean U hq (H i) (hsub i hi)
    have heq : (∑ f : ↥U → Fin q, Z U hq (H i) f) =
        (q : ℝ) ^ r *
          ((univ.filter (fun f : ↥U → Fin q => H i ⊆ sample U hq f)).card : ℝ) := by
      dsimp only [Z]
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul, hcard i hi]
      ring
    rw [heq] at hm
    exact_mod_cast hm
  rw [sum_congr rfl he]
  simp [mul_comm]

lemma bad_total_count {α Ω : Type*} [DecidableEq α] [Fintype Ω]
    (T : Finset α) (bad : α → Ω → Prop) (m K : ℕ)
    (hbad : ∀ x ∈ T, m * (univ.filter (bad x)).card ≤ Fintype.card Ω * K) :
    m * (∑ f : Ω, (T.filter (fun x => bad x f)).card) ≤
      Fintype.card Ω * T.card * K := by
  classical
  have hswap : (∑ f : Ω, (T.filter (fun x => bad x f)).card) =
      ∑ x ∈ T, (univ.filter (bad x)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (f : Ω) (x : α) => bad x f)
  rw [hswap, mul_sum]
  calc ∑ x ∈ T, m * (univ.filter (bad x)).card
      ≤ ∑ _x ∈ T, Fintype.card Ω * K := sum_le_sum hbad
    _ = _ := by simp; ring

end NormalizedSampling


/-! Finite incidence pruning and a pencil bound for determined lines.
Original proof for the current task; no external proof code is reproduced. -/

open scoped Classical
open Finset EuclideanGeometry

namespace E101Pruning

lemma prune_incidence {α β : Type*} (T : Finset α) (A : Finset β)
    (D M : Finset α) (m : ℕ) (I : α → β → Prop) (P : α → Prop)
    (degree : ∀ x, (A.filter (I x)).card ≤ T.card)
    (recover : ∀ x ∈ T, 2 * m ≤ (A.filter (I x)).card → x ∉ D → P x) :
    ∃ A' ⊆ A,
      A.card ≤ A'.card + T.card * (2 * m) + D.card * T.card + M.card * T.card ∧
      ∀ L ∈ A', ∀ x ∈ T, I x L → x ∉ M ∧ P x := by
  let low := T.biUnion (fun x => if (A.filter (I x)).card < 2 * m then A.filter (I x) else ∅)
  let hitD := D.biUnion (fun x => A.filter (I x))
  let hitM := M.biUnion (fun x => A.filter (I x))
  let bad := low ∪ hitD ∪ hitM
  let A' := A \ bad
  have low_bound : low.card ≤ T.card * (2 * m) := by
    apply (Finset.card_biUnion_le).trans
    calc
      (∑ x ∈ T, (if (A.filter (I x)).card < 2 * m then A.filter (I x) else ∅).card)
          ≤ ∑ _x ∈ T, 2 * m := by
            apply Finset.sum_le_sum
            intro x _
            split_ifs with h
            · exact h.le
            · simp
      _ = T.card * (2 * m) := by simp
  have hitD_bound : hitD.card ≤ D.card * T.card := by
    apply (Finset.card_biUnion_le).trans
    calc
      (∑ x ∈ D, (A.filter (I x)).card) ≤ ∑ _x ∈ D, T.card :=
        Finset.sum_le_sum (fun x _ => degree x)
      _ = D.card * T.card := by simp
  have hitM_bound : hitM.card ≤ M.card * T.card := by
    apply (Finset.card_biUnion_le).trans
    calc
      (∑ x ∈ M, (A.filter (I x)).card) ≤ ∑ _x ∈ M, T.card :=
        Finset.sum_le_sum (fun x _ => degree x)
      _ = M.card * T.card := by simp
  have bad_bound : bad.card ≤ low.card + hitD.card + hitM.card :=
    (Finset.card_union_le (low ∪ hitD) hitM).trans
      (Nat.add_le_add_right (Finset.card_union_le low hitD) hitM.card)
  refine ⟨A', Finset.sdiff_subset, ?_, ?_⟩
  · have hcov : A ⊆ A' ∪ bad := by
      intro L hL
      by_cases hLb : L ∈ bad
      · exact Finset.mem_union_right _ hLb
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hL, hLb⟩)
    have hcard := (Finset.card_le_card hcov).trans (Finset.card_union_le A' bad)
    omega
  · intro L hL x hx hxL
    obtain ⟨hLA, hLbad⟩ := Finset.mem_sdiff.mp hL
    have hLlow : L ∉ low := fun h => hLbad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hLD : L ∉ hitD := fun h => hLbad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hLM : L ∉ hitM := fun h => hLbad (Finset.mem_union_right _ h)
    have hhigh : 2 * m ≤ (A.filter (I x)).card := by
      by_contra hn
      have hlo : (A.filter (I x)).card < 2 * m := Nat.lt_of_not_ge hn
      apply hLlow
      apply Finset.mem_biUnion.mpr
      exact ⟨x, hx, by simp only [if_pos hlo]; exact Finset.mem_filter.mpr ⟨hLA, hxL⟩⟩
    have hxD : x ∉ D := fun h => hLD (Finset.mem_biUnion.mpr
      ⟨x, h, Finset.mem_filter.mpr ⟨hLA, hxL⟩⟩)
    have hxM : x ∉ M := fun h => hLM (Finset.mem_biUnion.mpr
      ⟨x, h, Finset.mem_filter.mpr ⟨hLA, hxL⟩⟩)
    exact ⟨hxM, recover x hx hhigh hxD⟩

lemma pencil_le (T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ line[ℝ, a, b] = L)
    (p : ℝ²) : (A.filter (fun L => p ∈ L)).card ≤ T.card := by
  let F := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (T.filter (fun q => q ∈ L)).erase p
  have hnonempty : ∀ L ∈ F, (others L).Nonempty := by
    intro L hL
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨a, ha, b, hb, hab, heq⟩ := hA L hLA
    have haL : a ∈ L := heq ▸ left_mem_affineSpan_pair ℝ a b
    have hbL : b ∈ L := heq ▸ right_mem_affineSpan_pair ℝ a b
    by_cases hap : a = p
    · refine ⟨b, Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hb, hbL⟩⟩⟩
      exact fun hbp => hab (hap.trans hbp.symm)
    · exact ⟨a, Finset.mem_erase.mpr ⟨hap, Finset.mem_filter.mpr ⟨ha, haL⟩⟩⟩
  have hdisj : (F : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL K hK hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hKA, hpK⟩ := Finset.mem_filter.mp hK
    obtain ⟨a, _, b, _, _, heqL⟩ := hA L hLA
    obtain ⟨c, _, d, _, _, heqK⟩ := hA K hKA
    apply Finset.disjoint_left.mpr
    intro q hqL hqK
    obtain ⟨hqp, hqLmem⟩ := Finset.mem_erase.mp hqL
    have hqL : q ∈ L := (Finset.mem_filter.mp hqLmem).2
    have hqK : q ∈ K := (Finset.mem_filter.mp (Finset.mem_erase.mp hqK).2).2
    apply hne
    have eqL : line[ℝ, p, q] = L :=
      (affineSpan_pair_eq_of_mem_of_mem_of_ne (heqL.symm ▸ hpL)
        (heqL.symm ▸ hqL) hqp.symm).trans heqL
    have eqK : line[ℝ, p, q] = K :=
      (affineSpan_pair_eq_of_mem_of_mem_of_ne (heqK.symm ▸ hpK)
        (heqK.symm ▸ hqK) hqp.symm).trans heqK
    exact eqL.symm.trans eqK
  have hsub : F.biUnion others ⊆ T := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp (Finset.mem_erase.mp hqL).2).1
  calc
    F.card = ∑ _L ∈ F, 1 := by simp
    _ ≤ ∑ L ∈ F, (others L).card := Finset.sum_le_sum (fun L hL =>
      Nat.succ_le_of_lt (Finset.card_pos.mpr (hnonempty L hL)))
    _ = (F.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ T.card := Finset.card_le_card hsub

lemma prune_lines (T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (D M : Finset ℝ²) (m : ℕ) (P : ℝ² → Prop)
    (hA : ∀ L ∈ A, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ line[ℝ, a, b] = L)
    (recover : ∀ x ∈ T, 2 * m ≤ (A.filter (fun L => x ∈ L)).card → x ∉ D → P x) :
    ∃ A' ⊆ A,
      A.card ≤ A'.card + T.card * (2 * m) + D.card * T.card + M.card * T.card ∧
      ∀ L ∈ A', ∀ x ∈ T, x ∈ L → x ∉ M ∧ P x :=
  prune_incidence T A D M m (fun x L => x ∈ L) P (pencil_le T A hA) recover

end E101Pruning


open EuclideanGeometry Finset
open scoped Classical

namespace E101Sampling

lemma line_cap {T : Finset ℝ²} (hT : NonCollinearFor 5 (T : Set ℝ²))
    (a b : ℝ²) : (T.filter (fun z => z ∈ line[ℝ,a,b])).card ≤ 4 := by
  by_contra! hh
  obtain ⟨E,hE,hcard⟩ := exists_subset_card_eq (show 5 ≤ (T.filter (fun z => z ∈ line[ℝ,a,b])).card by omega)
  apply hT E (fun z hz => (mem_filter.mp (hE hz)).1) E.finite_toSet
    (by simpa using hcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a,b -ᵥ a,?_⟩
  intro z hz
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp (hE hz)).2
  exact ⟨t,by simpa [AffineMap.lineMap_apply] using ht.symm⟩

lemma anchor_line_cap {T B : Finset ℝ²} (hT : NonCollinearFor 5 (T : Set ℝ²))
    (hBT : B ⊆ T) {a b : ℝ²} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
    ((T \ B).filter (fun z => z ∈ line[ℝ,a,b])).card ≤ 2 := by
  let S := (T \ B).filter (fun z => z ∈ line[ℝ,a,b])
  have haS : a ∉ S := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 ha
  have hbS : b ∉ S := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hb
  have sub : insert a (insert b S) ⊆ T.filter (fun z => z ∈ line[ℝ,a,b]) := by
    intro z hz
    rcases mem_insert.mp hz with hza | hz
    · subst z
      exact mem_filter.mpr ⟨hBT ha,left_mem_affineSpan_pair ℝ a b⟩
    rcases mem_insert.mp hz with hzb | hz
    · subst z
      exact mem_filter.mpr ⟨hBT hb,right_mem_affineSpan_pair ℝ a b⟩
    obtain ⟨hz,hl⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hl⟩
  have hc := (card_le_card sub).trans (line_cap hT a b)
  rw [card_insert_of_notMem (by simp [haS,hab]),card_insert_of_notMem hbS] at hc
  change S.card ≤ 2
  omega

lemma witness_anchor {z a b c d u : ℝ²} (hab : a ≠ b) (hcd : c ≠ d)
    (hzab : z ∈ line[ℝ,a,b]) (hzcd : z ∈ line[ℝ,c,d])
    (hu : u ∈ ({a,b,c,d} : Finset ℝ²)) :
    ∃ v ∈ ({a,b,c,d} : Finset ℝ²), u ≠ v ∧ z ∈ line[ℝ,u,v] := by
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact ⟨b,by simp,hab,hzab⟩
  · exact ⟨a,by simp,hab.symm,by simpa [Set.pair_comm] using hzab⟩
  · exact ⟨d,by simp,hcd,hzcd⟩
  · exact ⟨c,by simp,hcd.symm,by simpa [Set.pair_comm] using hzcd⟩

set_option maxHeartbeats 1000000 in
lemma witness_three {z a b c d : ℝ²} (H : Finset ℝ²)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hzab : z ∈ line[ℝ,a,b]) (hzcd : z ∈ line[ℝ,c,d])
    (hh : 3 ≤ (({a,b,c,d} : Finset ℝ²) ∩ H).card) :
    ∃ u ∈ H, ∃ v ∈ H, u ≠ v ∧ z ∈ line[ℝ,u,v] := by
  by_cases h1 : a ∈ H ∧ b ∈ H
  · exact ⟨a,h1.1,b,h1.2,hab,hzab⟩
  by_cases h2 : c ∈ H ∧ d ∈ H
  · exact ⟨c,h2.1,d,h2.2,hcd,hzcd⟩
  have hpair {a b : ℝ²} (h : ¬(a ∈ H ∧ b ∈ H)) :
      (({a,b} : Finset ℝ²) ∩ H).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hxH⟩ := mem_inter.mp hx
    obtain ⟨hy,hyH⟩ := mem_inter.mp hy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with hxa | hxb <;> rcases hy with hya | hyb
    · exact hxa.trans hya.symm
    · exact False.elim (h ⟨hxa ▸ hxH,hyb ▸ hyH⟩)
    · exact False.elim (h ⟨hya ▸ hyH,hxb ▸ hxH⟩)
    · exact hxb.trans hyb.symm
  have heq : (({a,b,c,d} : Finset ℝ²) ∩ H) = ({a,b} ∩ H) ∪ ({c,d} ∩ H) := by
    apply Finset.ext
    intro x
    simp only [mem_inter,mem_union,mem_insert,mem_singleton]
    tauto
  rw [heq] at hh
  have hu := card_union_le ({a,b} ∩ H) ({c,d} ∩ H)
  have h11 := hpair h1
  have h22 := hpair h2
  omega

lemma anchor_fiber {T B : Finset ℝ²} (hT : NonCollinearFor 5 (T : Set ℝ²))
    (hBT : B ⊆ T) (W : ℝ² → Finset ℝ²)
    (hW : ∀ z ∈ T \ B, ∀ u ∈ W z, ∃ v ∈ B, u ≠ v ∧ z ∈ line[ℝ,u,v])
    {u : ℝ²} (hu : u ∈ B) :
    ((T \ B).filter (fun z => u ∈ W z)).card ≤ 2 * B.card := by
  let f := fun v => (T \ B).filter (fun z => z ∈ line[ℝ,u,v])
  have sub : (T \ B).filter (fun z => u ∈ W z) ⊆ (B.erase u).biUnion f := by
    intro z hz
    obtain ⟨hz,huW⟩ := mem_filter.mp hz
    obtain ⟨v,hv,huv,hzuv⟩ := hW z hz u huW
    exact mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨huv.symm,hv⟩,mem_filter.mpr ⟨hz,hzuv⟩⟩
  have hf : ∀ v ∈ B.erase u, (f v).card ≤ 2 := by
    intro v hv
    exact anchor_line_cap hT hBT hu (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm
  calc _ ≤ ((B.erase u).biUnion f).card := card_le_card sub
    _ ≤ (B.erase u).card * 2 := card_biUnion_le_card_mul _ _ _ hf
    _ ≤ B.card * 2 := Nat.mul_le_mul_right 2 (card_le_card (erase_subset u B))
    _ = 2 * B.card := by omega

lemma high_anchor_fiber {T B : Finset ℝ²} (hT : NonCollinearFor 5 (T : Set ℝ²))
    (hBT : B ⊆ T) (W : ℝ² → Finset ℝ²)
    (hW : ∀ z ∈ T \ B, ∀ H : Finset ℝ², 3 ≤ (W z ∩ H).card →
      ∃ u ∈ H, ∃ v ∈ H, u ≠ v ∧ z ∈ line[ℝ,u,v])
    (H : Finset ℝ²) (hHB : H ⊆ B) :
    ((T \ B).filter (fun z => 3 ≤ (W z ∩ H).card)).card ≤ H.card ^ 2 := by
  let pts (E : Finset ℝ²) := (T \ B).filter (fun z => z ∈ affineSpan ℝ (E : Set ℝ²))
  have sub : (T \ B).filter (fun z => 3 ≤ (W z ∩ H).card) ⊆ (H.powersetCard 2).biUnion pts := by
    intro z hz
    obtain ⟨hz,hhigh⟩ := mem_filter.mp hz
    obtain ⟨u,hu,v,hv,huv,hzuv⟩ := hW z hz H hhigh
    refine mem_biUnion.mpr ⟨{u,v},mem_powersetCard.mpr ⟨?_,by simp [huv]⟩,?_⟩
    · intro w hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    · exact mem_filter.mpr ⟨hz,by simpa using hzuv⟩
  have hpts : ∀ E ∈ H.powersetCard 2, (pts E).card ≤ 2 := by
    intro E hE
    obtain ⟨hEH,hEc⟩ := mem_powersetCard.mp hE
    obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp hEc
    have huH : u ∈ H := hEH (by simp)
    have hvH : v ∈ H := hEH (by simp)
    simpa [pts] using anchor_line_cap hT hBT (hHB huH) (hHB hvH) huv
  calc _ ≤ ((H.powersetCard 2).biUnion pts).card := card_le_card sub
    _ ≤ (H.powersetCard 2).card * 2 := card_biUnion_le_card_mul _ _ _ hpts
    _ = H.card.choose 2 * 2 := by rw [card_powersetCard]
    _ ≤ H.card * (H.card - 1) := by rw [Nat.choose_two_right]; exact Nat.div_mul_le_self _ _
    _ ≤ H.card ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

lemma disjoint_witness_bound {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I J : Finset ι) (P : ι → Finset α) (Z : Finset α)
    (hJI : J ⊆ I) (hP : (I : Set ι).PairwiseDisjoint P)
    (hZ : ∀ i ∈ J, ∃ z ∈ P i, z ∈ Z) : J.card ≤ Z.card := by
  choose f hfP hfZ using (fun i : J => hZ i i.2)
  let g : J → Z := fun i => ⟨f i,hfZ i⟩
  have hg : Function.Injective g := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have hd := hP (hJI i.2) (hJI j.2) hne
    have he : f i = f j := congrArg Subtype.val hij
    exact disjoint_left.mp hd (hfP i) (he.symm ▸ hfP j)
  simpa using Fintype.card_le_of_injective g hg

lemma low_support_overlap {ι : Type*} [DecidableEq ι]
    (T B : Finset ℝ²) (I : Finset ι) (P : ι → Finset ℝ²)
    (W : ℝ² → Finset ℝ²)
    (hPsub : ∀ i ∈ I, P i ⊆ T \ B)
    (hPdisj : (I : Set ι).PairwiseDisjoint P)
    (hW : ∀ b ∈ B, ((T \ B).filter (fun z => b ∈ W z)).card ≤ 2 * B.card)
    (H : Finset ℝ²) (hHB : H ⊆ B) (hH : H.card ≤ 8) :
    (I.filter (fun j => 0 < (H ∩ (P j).biUnion W).card ∧
      (H ∩ (P j).biUnion W).card ≤ 4)).card ≤ 16 * B.card := by
  let J := I.filter (fun j => 0 < (H ∩ (P j).biUnion W).card ∧
      (H ∩ (P j).biUnion W).card ≤ 4)
  let Z := (T \ B).filter (fun z => (W z ∩ H).Nonempty)
  have hJZ : J.card ≤ Z.card := by
    apply disjoint_witness_bound I J P Z (filter_subset _ I) hPdisj
    intro j hj
    obtain ⟨hjI,hpos,_⟩ := mem_filter.mp hj
    obtain ⟨b,hb⟩ := card_pos.mp hpos
    obtain ⟨hbH,hbU⟩ := mem_inter.mp hb
    obtain ⟨z,hzP,hbW⟩ := mem_biUnion.mp hbU
    exact ⟨z,hzP,mem_filter.mpr ⟨hPsub j hjI hzP,⟨b,mem_inter.mpr ⟨hbW,hbH⟩⟩⟩⟩
  have hZsub : Z ⊆ H.biUnion (fun b => (T \ B).filter (fun z => b ∈ W z)) := by
    intro z hz
    obtain ⟨hzT,b,hb⟩ := mem_filter.mp hz
    obtain ⟨hbW,hbH⟩ := mem_inter.mp hb
    exact mem_biUnion.mpr ⟨b,hbH,mem_filter.mpr ⟨hzT,hbW⟩⟩
  have hZ : Z.card ≤ H.card * (2 * B.card) :=
    (card_le_card hZsub).trans (card_biUnion_le_card_mul _ _ _ (fun b hb => hW b (hHB hb)))
  exact hJZ.trans (hZ.trans (by nlinarith))

lemma high_support_overlap {ι : Type*} [DecidableEq ι]
    (T B : Finset ℝ²) (I : Finset ι) (P : ι → Finset ℝ²)
    (W : ℝ² → Finset ℝ²)
    (hPsub : ∀ i ∈ I, P i ⊆ T \ B)
    (hPcard : ∀ i ∈ I, (P i).card = 2)
    (hPdisj : (I : Set ι).PairwiseDisjoint P)
    (hW : ∀ H : Finset ℝ², H ⊆ B →
      ((T \ B).filter (fun z => 3 ≤ (W z ∩ H).card)).card ≤ H.card ^ 2)
    (H : Finset ℝ²) (hHB : H ⊆ B) (hH : H.card ≤ 8) :
    (I.filter (fun j => 5 ≤ (H ∩ (P j).biUnion W).card)).card ≤ 64 := by
  let J := I.filter (fun j => 5 ≤ (H ∩ (P j).biUnion W).card)
  let Z := (T \ B).filter (fun z => 3 ≤ (W z ∩ H).card)
  have hJZ : J.card ≤ Z.card := by
    apply disjoint_witness_bound I J P Z (filter_subset _ I) hPdisj
    intro j hj
    obtain ⟨hjI,hlarge⟩ := mem_filter.mp hj
    have hex : ∃ z ∈ P j, 3 ≤ (W z ∩ H).card := by
      by_contra! hn
      have hs : H ∩ (P j).biUnion W ⊆ (P j).biUnion (fun z => W z ∩ H) := by
        intro b hb
        obtain ⟨hbH,hb⟩ := mem_inter.mp hb
        obtain ⟨z,hz,hbz⟩ := mem_biUnion.mp hb
        exact mem_biUnion.mpr ⟨z,hz,mem_inter.mpr ⟨hbz,hbH⟩⟩
      have hc : (H ∩ (P j).biUnion W).card ≤ (P j).card * 2 :=
        (card_le_card hs).trans (card_biUnion_le_card_mul _ _ _ (fun z hz => by have := hn z hz; omega))
      rw [hPcard j hjI] at hc
      omega
    obtain ⟨z,hzP,hzcard⟩ := hex
    exact ⟨z,hzP,mem_filter.mpr ⟨hPsub j hjI hzP,hzcard⟩⟩
  have hc := hJZ.trans (hW H hHB)
  have hs : H.card ^ 2 ≤ 8 ^ 2 := Nat.pow_le_pow_left hH 2
  exact hc.trans hs

end E101Sampling

namespace E101Sampling

-- The short affine-line equality proof follows @weed1231's merged main file
-- proofs/Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1.R2.H1.lean.
lemma pair_eq {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ line[ℝ,a,b]) (hq : q ∈ line[ℝ,a,b]) :
    line[ℝ,p,q] = line[ℝ,a,b] := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ p q) hp).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hp hq)
  · rw [direction_affineSpan, vectorSpan_pair, direction_affineSpan, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hpq), finrank_span_singleton (vsub_ne_zero.mpr hab)]

lemma unique_intersection {a b c d p q : ℝ²} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : line[ℝ,a,b] ≠ line[ℝ,c,d])
    (hp1 : p ∈ line[ℝ,a,b]) (hp2 : p ∈ line[ℝ,c,d])
    (hq1 : q ∈ line[ℝ,a,b]) (hq2 : q ∈ line[ℝ,c,d]) : p = q := by
  by_contra hpq
  exact hne ((pair_eq hab hpq hp1 hq1).symm.trans (pair_eq hcd hpq hp2 hq2))

lemma witness_card {B : Finset ℝ²} {z a b c d : ℝ²}
    (hz : z ∉ B) (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)
    (hab : a ≠ b) (hcd : c ≠ d) (hne : line[ℝ,a,b] ≠ line[ℝ,c,d])
    (hzab : z ∈ line[ℝ,a,b]) (hzcd : z ∈ line[ℝ,c,d]) :
    ({a,b,c,d} : Finset ℝ²).card = 4 := by
  have hdisj : Disjoint ({a,b} : Finset ℝ²) {c,d} := by
    rw [disjoint_left]
    intro u hu1 hu2
    have huB : u ∈ B := by
      simp only [mem_insert,mem_singleton] at hu1
      rcases hu1 with rfl | rfl <;> assumption
    have huab : u ∈ line[ℝ,a,b] := by
      simp only [mem_insert,mem_singleton] at hu1
      rcases hu1 with hua | hub
      · rw [hua]
        exact left_mem_affineSpan_pair ℝ a b
      · rw [hub]
        exact right_mem_affineSpan_pair ℝ a b
    have hucd : u ∈ line[ℝ,c,d] := by
      simp only [mem_insert,mem_singleton] at hu2
      rcases hu2 with huc | hud
      · rw [huc]
        exact left_mem_affineSpan_pair ℝ c d
      · rw [hud]
        exact right_mem_affineSpan_pair ℝ c d
    have he := unique_intersection hab hcd hne hzab hzcd huab hucd
    exact hz (he.symm ▸ huB)
  have heq : ({a,b,c,d} : Finset ℝ²) = {a,b} ∪ {c,d} := by
    ext z
    simp only [mem_insert,mem_singleton,mem_union]
    tauto
  rw [heq,card_union_of_disjoint hdisj]
  simp [hab,hcd]

lemma choose_witnesses (T B : Finset ℝ²)
    (hgen : ∀ z ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      z ∈ line[ℝ,a,b] ∧ z ∈ line[ℝ,c,d]) :
    ∃ W : ℝ² → Finset ℝ², (∀ z, W z ⊆ B) ∧
      (∀ z ∈ T \ B, (W z).card = 4 ∧
        ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
          W z = {a,b,c,d} ∧ a ≠ b ∧ c ≠ d ∧
          line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ z ∈ line[ℝ,a,b] ∧ z ∈ line[ℝ,c,d]) := by
  have hex (z : ↥(T \ B)) : ∃ E : Finset ℝ², E ⊆ B ∧ E.card = 4 ∧
        ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
          E = {a,b,c,d} ∧ a ≠ b ∧ c ≠ d ∧
          line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ (z : ℝ²) ∈ line[ℝ,a,b] ∧ (z : ℝ²) ∈ line[ℝ,c,d] := by
    obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,hne,hzab,hzcd⟩ := hgen z z.2
    refine ⟨{a,b,c,d},?_,witness_card (mem_sdiff.mp z.2).2 ha hb hc hd hab hcd hne hzab hzcd,
      a,ha,b,hb,c,hc,d,hd,rfl,hab,hcd,hne,hzab,hzcd⟩
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  choose E hEsub hEcard hE using hex
  let W : ℝ² → Finset ℝ² := fun z => if hz : z ∈ T \ B then E ⟨z,hz⟩ else ∅
  refine ⟨W,?_,?_⟩
  · intro z
    by_cases hz : z ∈ T \ B
    · simpa only [W,dif_pos hz] using hEsub ⟨z,hz⟩
    · simp only [W,dif_neg hz,empty_subset]
  · intro z hz
    simpa only [W,dif_pos hz] using And.intro (hEcard ⟨z,hz⟩) (hE ⟨z,hz⟩)

end E101Sampling

namespace E101Sampling

lemma line_pair_eq {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {x y : ℝ²} (hxy : x ≠ y) (hx : x ∈ L) (hy : y ∈ L) : line[ℝ,x,y] = L := by
  obtain ⟨⟨a,ha,b,hb,hab,rfl⟩,hcard⟩ := hL
  exact pair_eq hab hxy hx hy

lemma points_on_four_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun y => y ∈ L)).card = 4 := by
  have he : ((S.filter (fun y => y ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext y
    simp [and_comm]
  have hc := hL.2
  rw [← he, Set.ncard_coe_finset] at hc
  exact hc

lemma choose_line_pairs (T B : Finset ℝ²) (x : ℝ²)
    (I : Finset (AffineSubspace ℝ ℝ²))
    (hI : ∀ L ∈ I, L ∈ linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²) ∧ x ∈ L) :
    ∃ P : AffineSubspace ℝ ℝ² → Finset ℝ²,
      (∀ L ∈ I, P L ⊆ T \ B) ∧ (∀ L ∈ I, (P L).card = 2) ∧
      (I : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint P ∧
      (∀ L ∈ I, ∀ y ∈ P L, y ∈ L ∧ y ≠ x) := by
  have hex (L : I) : ∃ E : Finset ℝ²,
      E ⊆ (((T \ B).filter (fun y => y ∈ (L : AffineSubspace ℝ ℝ²))).erase x) ∧ E.card = 2 := by
    have hc := points_on_four_line (hI L L.2).1
    have htwo : 2 ≤ (((T \ B).filter (fun y => y ∈ (L : AffineSubspace ℝ ℝ²))).erase x).card := by
      by_cases hx : x ∈ (T \ B).filter (fun y => y ∈ (L : AffineSubspace ℝ ℝ²))
      · rw [card_erase_of_mem hx,hc]
        omega
      · rw [erase_eq_of_notMem hx,hc]
        omega
    exact exists_subset_card_eq htwo
  choose E hEsub hEcard using hex
  let P : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => if hL : L ∈ I then E ⟨L,hL⟩ else ∅
  have hsub : ∀ L ∈ I, P L ⊆ T \ B := by
    intro L hL y hy
    have hyE : y ∈ E ⟨L,hL⟩ := by simpa [P,hL] using hy
    exact (mem_filter.mp (mem_erase.mp (hEsub ⟨L,hL⟩ hyE)).2).1
  have hcard : ∀ L ∈ I, (P L).card = 2 := by
    intro L hL
    simpa [P,hL] using hEcard ⟨L,hL⟩
  have hloc : ∀ L ∈ I, ∀ y ∈ P L, y ∈ L ∧ y ≠ x := by
    intro L hL y hy
    have hyE : y ∈ E ⟨L,hL⟩ := by simpa [P,hL] using hy
    obtain ⟨hyx,hy⟩ := mem_erase.mp (hEsub ⟨L,hL⟩ hyE)
    exact ⟨(mem_filter.mp hy).2,hyx⟩
  refine ⟨P,hsub,hcard,?_,hloc⟩
  intro L hL K hK hLK
  change Disjoint (P L) (P K)
  rw [disjoint_left]
  intro y hyL hyK
  have hy1 := hloc L hL y hyL
  have hy2 := hloc K hK y hyK
  have e1 := line_pair_eq (hI L hL).1 hy1.2.symm (hI L hL).2 hy1.1
  have e2 := line_pair_eq (hI K hK).1 hy2.2.symm (hI K hK).2 hy2.1
  exact hLK (e1.symm.trans e2)

lemma support_subset {ι : Type*} (P : ι → Finset ℝ²) (W : ℝ² → Finset ℝ²)
    {B : Finset ℝ²} (hW : ∀ z, W z ⊆ B) (i : ι) :
    (P i).biUnion W ⊆ B := by
  intro b hb
  obtain ⟨z,hz,hbW⟩ := mem_biUnion.mp hb
  exact hW z hbW

lemma support_card {ι : Type*} (T B : Finset ℝ²)
    (P : ι → Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (hW : ∀ z ∈ T \ B, (W z).card = 4)
    (i : ι) (hPsub : P i ⊆ T \ B) (hPcard : (P i).card = 2) :
    ((P i).biUnion W).card ≤ 8 := by
  have hc := card_biUnion_le_card_mul (P i) W 4 (fun z hz => (hW z (hPsub hz)).le)
  rw [hPcard] at hc
  exact hc

lemma support_secant {P : Finset ℝ²} {W : ℝ² → Finset ℝ²} {G M : Finset ℝ²}
    {L : AffineSubspace ℝ ℝ²} (hPcard : P.card = 2)
    (hPline : ∀ z ∈ P, z ∈ L)
    (hM : ∀ z ∈ P, W z ⊆ G → z ∈ M)
    (hG : P.biUnion W ⊆ G) :
    ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ y ∈ L ∧ z ∈ L := by
  obtain ⟨y,z,hyz,hP⟩ := card_eq_two.mp hPcard
  have hyP : y ∈ P := by rw [hP]; simp
  have hzP : z ∈ P := by rw [hP]; simp
  have hPG : ∀ w ∈ P, W w ⊆ G := by
    intro w hw u hu
    exact hG (mem_biUnion.mpr ⟨w,hw,hu⟩)
  exact ⟨y,hM y hyP (hPG y hyP),z,hM z hzP (hPG z hzP),hyz,hPline y hyP,hPline z hzP⟩

end E101Sampling

namespace E101Sampling

lemma witness_fiber_bounds {T B : Finset ℝ²} (hT : NonCollinearFor 5 (T : Set ℝ²))
    (hBT : B ⊆ T) (W : ℝ² → Finset ℝ²) (hWsub : ∀ z, W z ⊆ B)
    (hW : ∀ z ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      W z = {a,b,c,d} ∧ a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      z ∈ line[ℝ,a,b] ∧ z ∈ line[ℝ,c,d]) :
    (∀ b ∈ B, ((T \ B).filter (fun z => b ∈ W z)).card ≤ 2 * B.card) ∧
    (∀ H : Finset ℝ², H ⊆ B →
      ((T \ B).filter (fun z => 3 ≤ (W z ∩ H).card)).card ≤ H.card ^ 2) := by
  constructor
  · intro b hb
    apply anchor_fiber hT hBT W ?_ hb
    intro z hz u hu
    obtain ⟨a,ha,b,hb,c,hc,d,hd,he,hab,hcd,hne,hzab,hzcd⟩ := hW z hz
    have hu' : u ∈ ({a,b,c,d} : Finset ℝ²) := by rwa [← he]
    obtain ⟨v,hv,huv,hzuv⟩ := witness_anchor hab hcd hzab hzcd hu'
    exact ⟨v,hWsub z (by rwa [he]),huv,hzuv⟩
  · intro H hHB
    apply high_anchor_fiber hT hBT W ?_ H hHB
    intro z hz H hhigh
    obtain ⟨a,ha,b,hb,c,hc,d,hd,he,hab,hcd,hne,hzab,hzcd⟩ := hW z hz
    rw [he] at hhigh
    exact witness_three H hab hcd hzab hzcd hhigh

end E101Sampling

namespace E101Selection

open Finset
open scoped Classical BigOperators

lemma choose_sample {α : Type*} [DecidableEq α]
    (B T U : Finset α) (hUT : U ⊆ T) (hB : B.Nonempty) (hT : T.Nonempty)
    (q m K : ℕ) (hq : 0 < q) (_hm : 0 < m) (hK : 0 < K)
    (W : α → Finset α)
    (hWsub : ∀ z ∈ U, W z ⊆ B) (hWcard : ∀ z ∈ U, (W z).card = 4)
    (bad : α → (↥B → Fin q) → Prop)
    (hbad : ∀ x ∈ T,
      m * (univ.filter (bad x)).card ≤ Fintype.card (↥B → Fin q) * K) :
    ∃ f : ↥B → Fin q,
      (NormalizedSampling.sample B hq f).card * q ≤ 3 * B.card ∧
      (U.filter (fun z => W z ⊆ NormalizedSampling.sample B hq f)).card * q ^ 4
        ≤ 3 * T.card ∧
      (T.filter (fun x => bad x f)).card * m ≤ 6 * T.card * K := by
  classical
  let Ω := ↥B → Fin q
  letI : Nonempty Ω := ⟨fun _ => ⟨0, hq⟩⟩
  have hsample (f : Ω) :
      B.filter (fun z => ({z} : Finset α) ⊆ NormalizedSampling.sample B hq f) =
        NormalizedSampling.sample B hq f := by
    ext z
    simp [NormalizedSampling.sample]
  have hGnat : q * (∑ f : Ω, (NormalizedSampling.sample B hq f).card) =
      Fintype.card Ω * B.card := by
    have h := NormalizedSampling.fixed_support_sum B B (fun z => ({z} : Finset α))
      (q := q) (r := 1) hq
      (fun z hz => Finset.singleton_subset_iff.mpr hz)
      (fun z _ => Finset.card_singleton z)
    simpa only [pow_one, hsample] using h
  have hMnat :
      q ^ 4 * (∑ f : Ω,
        (U.filter (fun z => W z ⊆ NormalizedSampling.sample B hq f)).card) =
      Fintype.card Ω * U.card :=
    NormalizedSampling.fixed_support_sum B U W hq hWsub hWcard
  have hDnat :
      m * (∑ f : Ω, (T.filter (fun x => bad x f)).card) ≤
        Fintype.card Ω * T.card * K :=
    NormalizedSampling.bad_total_count T bad m K hbad
  have hGsum :
      (∑ f : Ω, (NormalizedSampling.sample B hq f).card * q) ≤
        Fintype.card Ω * B.card := by
    calc (∑ f : Ω, (NormalizedSampling.sample B hq f).card * q)
        = q * (∑ f : Ω, (NormalizedSampling.sample B hq f).card) := by
          rw [← Finset.sum_mul, Nat.mul_comm]
      _ = Fintype.card Ω * B.card := hGnat
      _ ≤ Fintype.card Ω * B.card := le_rfl
  have hMsum :
      (∑ f : Ω,
        (U.filter (fun z => W z ⊆ NormalizedSampling.sample B hq f)).card * q ^ 4) ≤
        Fintype.card Ω * T.card := by
    calc (∑ f : Ω,
        (U.filter (fun z => W z ⊆ NormalizedSampling.sample B hq f)).card * q ^ 4)
        = q ^ 4 * (∑ f : Ω,
          (U.filter (fun z => W z ⊆ NormalizedSampling.sample B hq f)).card) := by
            rw [← Finset.sum_mul, Nat.mul_comm]
      _ = Fintype.card Ω * U.card := hMnat
      _ ≤ Fintype.card Ω * T.card := Nat.mul_le_mul_left _ (Finset.card_le_card hUT)
  have hDsum :
      (∑ f : Ω, (T.filter (fun x => bad x f)).card * m) ≤
        Fintype.card Ω * (T.card * K) := by
    calc (∑ f : Ω, (T.filter (fun x => bad x f)).card * m)
        = m * (∑ f : Ω, (T.filter (fun x => bad x f)).card) := by
          rw [← Finset.sum_mul, Nat.mul_comm]
      _ ≤ Fintype.card Ω * T.card * K := hDnat
      _ = Fintype.card Ω * (T.card * K) := Nat.mul_assoc _ _ _
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr hT
  have hTKpos : (0 : ℝ) < (T.card * K : ℕ) := by
    exact_mod_cast Nat.mul_pos (Finset.card_pos.mpr hT) hK
  obtain ⟨f, hG, hM, hD⟩ := exists_three
    (fun f : Ω => (((NormalizedSampling.sample B hq f).card * q : ℕ) : ℝ))
    (fun f : Ω =>
      (((U.filter (fun z => W z ⊆ NormalizedSampling.sample B hq f)).card * q ^ 4 : ℕ) : ℝ))
    (fun f : Ω => (((T.filter (fun x => bad x f)).card * m : ℕ) : ℝ))
    (B.card : ℝ) (T.card : ℝ) ((T.card * K : ℕ) : ℝ)
    hBpos hTpos hTKpos
    (fun _ => by positivity) (fun _ => by positivity) (fun _ => by positivity)
    (by exact_mod_cast hGsum) (by exact_mod_cast hMsum) (by exact_mod_cast hDsum)
  refine ⟨f, ?_, ?_, ?_⟩
  · exact_mod_cast hG
  · exact_mod_cast hM
  · have hD' : (T.filter (fun x => bad x f)).card * m ≤ 6 * (T.card * K) := by
      exact_mod_cast hD
    simpa only [Nat.mul_assoc] using hD'

end E101Selection

open EuclideanGeometry Finset
open scoped Classical

set_option maxHeartbeats 1000000 in
theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  classical
  dsimp only [OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1.H1]
  intro T B A q m hq hm hB hT hBT hgen hA havoid
  obtain ⟨W, hWsub, hW⟩ := E101Sampling.choose_witnesses T B hgen
  have hWcard : ∀ z ∈ T \ B, (W z).card = 4 := fun z hz => (hW z hz).1
  obtain ⟨hfiber, hhighfiber⟩ := E101Sampling.witness_fiber_bounds hT hBT W hWsub
    (fun z hz => (hW z hz).2)
  let I (x : ℝ²) := A.filter (fun L => x ∈ L)
  have hI (x : ℝ²) : ∀ L ∈ I x,
      L ∈ linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²) ∧ x ∈ L := by
    intro L hL
    exact ⟨hA L (mem_filter.mp hL).1, (mem_filter.mp hL).2⟩
  choose P hPsub hPcard hPdisj hPloc using
    (fun x : ℝ² => E101Sampling.choose_line_pairs T B x (I x) (hI x))
  let H (x : ℝ²) (L : AffineSubspace ℝ ℝ²) := (P x L).biUnion W
  have hHsub (x : ℝ²) (L : AffineSubspace ℝ ℝ²) : H x L ⊆ B :=
    E101Sampling.support_subset (P x) W hWsub L
  have hHcard (x : ℝ²) (L : AffineSubspace ℝ ℝ²) (hL : L ∈ I x) :
      (H x L).card ≤ 8 :=
    E101Sampling.support_card T B (P x) W hWcard L (hPsub x L hL) (hPcard x L hL)
  let K := 32 * B.card * q ^ 4 + 128 * q ^ 8
  let bad (x : ℝ²) (f : ↥B → Fin q) :=
    2 * m ≤ (I x).card ∧
      ((I x).filter (fun L => H x L ⊆ NormalizedSampling.sample B hq f)).card < 2
  have hbad (x : ℝ²) (_hx : x ∈ T) :
      m * (univ.filter (bad x)).card ≤ Fintype.card (↥B → Fin q) * K := by
    by_cases hd : 2 * m ≤ (I x).card
    · have hl : ∀ L ∈ I x,
          ((I x).filter (fun J => 0 < (H x L ∩ H x J).card ∧
            (H x L ∩ H x J).card ≤ 4)).card ≤ 16 * B.card := by
        intro L hL
        exact E101Sampling.low_support_overlap T B (I x) (P x) W (hPsub x)
          (hPdisj x) hfiber (H x L) (hHsub x L) (hHcard x L hL)
      have hh : ∀ L ∈ I x,
          ((I x).filter (fun J => 5 ≤ (H x L ∩ H x J).card)).card ≤ 64 := by
        intro L hL
        exact E101Sampling.high_support_overlap T B (I x) (P x) W (hPsub x)
          (hPcard x) (hPdisj x) hhighfiber (H x L) (hHsub x L) (hHcard x L hL)
      have he := NormalizedSampling.sampled_few B (I x) (H x) q B.card m hq
        (fun L _ => hHsub x L) (hHcard x) hl hh hd
      simpa only [bad, hd, true_and, K] using he
    · simp [bad, hd]
  have hTnonempty : T.Nonempty := hB.mono hBT
  have hK : 0 < K := by
    dsimp [K]
    have : 0 < q ^ 8 := pow_pos hq _
    omega
  obtain ⟨f, hGsize, hMsize, hDsize⟩ :=
    E101Selection.choose_sample B T (T \ B) sdiff_subset hB hTnonempty q m K hq hm hK W
      (fun z _ => hWsub z) hWcard bad
      (fun x hx => by convert hbad x hx using 1 <;> congr)
  let G := NormalizedSampling.sample B hq f
  let M := (T \ B).filter (fun z => W z ⊆ G)
  let D := T.filter (fun x => bad x f)
  have hDsize' : D.card * m ≤ 6 * T.card * K := by
    dsimp only [D]
    convert hDsize using 1 <;> congr
  let R (x : ℝ²) := ∃ L ∈ A, ∃ J ∈ A, L ≠ J ∧ x ∈ L ∧ x ∈ J ∧
    (∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ y ∈ L ∧ z ∈ L) ∧
    (∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ y ∈ J ∧ z ∈ J)
  have hAtwo : ∀ L ∈ A, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ line[ℝ, a, b] = L := by
    intro L hL
    obtain ⟨⟨a, ha, b, hb, hab, heq⟩, _⟩ := hA L hL
    exact ⟨a, (mem_sdiff.mp ha).1, b, (mem_sdiff.mp hb).1, hab, heq⟩
  have recover (x : ℝ²) (hx : x ∈ T)
      (hd : 2 * m ≤ (A.filter (fun L => x ∈ L)).card) (hxD : x ∉ D) : R x := by
    have hnot : ¬ bad x f := fun h => hxD (mem_filter.mpr ⟨hx, h⟩)
    have hs : 2 ≤ ((I x).filter (fun L => H x L ⊆ G)).card := by
      by_contra hn
      exact hnot ⟨hd, Nat.lt_of_not_ge hn⟩
    obtain ⟨L, hL, J, hJ, hLJ⟩ := one_lt_card.mp (show 1 <
      ((I x).filter (fun L => H x L ⊆ G)).card by omega)
    obtain ⟨hLI, hLG⟩ := mem_filter.mp hL
    obtain ⟨hJI, hJG⟩ := mem_filter.mp hJ
    have hsec (Q : AffineSubspace ℝ ℝ²) (hQI : Q ∈ I x) (hQG : H x Q ⊆ G) :
        ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ y ∈ Q ∧ z ∈ Q := by
      exact E101Sampling.support_secant (hPcard x Q hQI)
        (fun z hz => (hPloc x Q hQI z hz).1)
        (fun z hz hzg => mem_filter.mpr ⟨hPsub x Q hQI hz, hzg⟩) hQG
    exact ⟨L, (mem_filter.mp hLI).1, J, (mem_filter.mp hJI).1, hLJ,
      (mem_filter.mp hLI).2, (mem_filter.mp hJI).2, hsec L hLI hLG, hsec J hJI hJG⟩
  obtain ⟨A', hA'sub, hcount, hgood⟩ := E101Pruning.prune_lines T A D M m R hAtwo recover
  refine ⟨G, filter_subset _ B, M, filter_subset _ (T \ B), A', hA'sub, D,
    hGsize, hMsize, hDsize', hcount, ?_, hgood⟩
  intro z hz
  obtain ⟨hzU, hzG⟩ := mem_filter.mp hz
  obtain ⟨a, ha, b, hb, c, hc, d, hd, he, hab, hcd, hne, hzab, hzcd⟩ := (hW z hzU).2
  have hmem : ∀ u ∈ ({a,b,c,d} : Finset ℝ²), u ∈ G := by
    intro u hu
    exact hzG (by rwa [he])
  exact ⟨a, hmem a (by simp), b, hmem b (by simp), c, hmem c (by simp),
    d, hmem d (by simp), hab, hcd, hne, hzab, hzcd⟩
