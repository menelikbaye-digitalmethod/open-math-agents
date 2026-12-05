import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2

/-! Divergence of the reciprocals gives arbitrarily late slices denser than
the summable square-series benchmark. Thanks to @titoreinaldo (#41595)
for this slice decomposition. For each target point, counting the tuples
of shifts that miss it gives a cover as in @midnitefox (#40447),
@596050 (#37537), @0xa2d (#38387), @npnelson (#36899), @weizj99 (#32350)
and @Salofe (#5279). -/
namespace Dot142Blocks
open Finset

noncomputable def slices (A : Set ℕ) (j : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 (4^j)).filter (fun b => 4*4^j+b ∈ A)

lemma slices_spec {A : Set ℕ} {j b : ℕ} :
    b ∈ slices A j ↔ 1 ≤ b ∧ b ≤ 4^j ∧ 4*4^j+b ∈ A := by
  classical
  simp [slices, and_assoc]

theorem reciprocalSummable (A : Set ℕ)
    (cover : ∀ x ∈ A, ∃ j : ℕ, 4*4^j < x ∧ x ≤ 5*4^j)
    (hs : Summable (fun j : ℕ => ((slices A j).card : ℝ)/(4:ℝ)^j)) :
    Summable (A.indicator (fun n : ℕ => (n:ℝ)⁻¹)) := by
  classical
  let P := (j : ℕ) × ↥(slices A j)
  let e (p : P) : ℕ := 4*4^p.1+p.2.val
  have lift (x : A) : ∃ p : P, e p = x := by
    obtain ⟨j, l, u⟩ := cover x x.property
    let b := x.val-4*4^j
    have h : 4*4^j+b=x.val := by dsimp [b]; omega
    exact ⟨⟨j, b, slices_spec.2 ⟨by dsimp [b]; omega, by dsimp [b]; omega,
      h ▸ x.property⟩⟩, h⟩
  let pick (x : A) := (lift x).choose
  have hp (x : A) : e (pick x) = x.val := (lift x).choose_spec
  have hi : Function.Injective pick := fun x y E => Subtype.ext (by rw [← hp x, ← hp y, E])
  have hsum : Summable (fun p : P => ((4:ℝ)^p.1)⁻¹) := by
    refine (summable_sigma_of_nonneg (fun _ => by positivity)).2 ⟨fun _ => Summable.of_finite, ?_⟩
    simpa [tsum_fintype, div_eq_mul_inv] using hs
  have hrec : Summable (fun p : P => (e p : ℝ)⁻¹) := by
    refine hsum.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_)
    apply inv_anti₀ (by positivity)
    exact_mod_cast (show 4^p.1 ≤ e p from by dsimp [e]; omega)
  exact summable_subtype_iff_indicator.1 ((hrec.comp_injective hi).congr (fun x => by simp [hp]))

theorem denseBlocks (A : Set ℕ)
    (cover : ∀ x ∈ A, ∃ j : ℕ, 4*4^j < x ∧ x ≤ 5*4^j)
    (diverges : ¬ Summable (A.indicator (fun n : ℕ => (n:ℝ)⁻¹))) (J : ℕ) :
    ∃ j : ℕ, J ≤ j ∧ 1 / ((j:ℝ)+1)^2 < ((slices A j).card:ℝ) / (4:ℝ)^j := by
  by_contra! h
  apply diverges (reciprocalSummable A cover _)
  rw [← summable_nat_add_iff J]
  have hsum := (summable_nat_add_iff (J+1)).2
    (Real.summable_one_div_nat_pow.2 (show 1 < (2:ℕ) by decide))
  refine hsum.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_)
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h (i+J) (by omega)

lemma enoughShifts (j s : ℕ)
    (h : 1 / ((j : ℝ) + 1)^2 < (s : ℝ) / (4 : ℝ)^j) :
    2 * ((4 : ℕ)^j : ℝ) * Real.log ((4 : ℕ)^j) <
      ((⌈Real.log ((4 : ℕ)^j)⌉₊ + 1)^4 : ℕ) * (s : ℝ) := by
  push_cast
  let l := Real.log ((4 : ℝ)^j)
  let z := (⌈l⌉₊ : ℝ) + 1
  change 2 * (4 : ℝ)^j * l < z^4 * s
  have hjl : (j : ℝ) ≤ l := by
    have h4 : 1 ≤ Real.log 4 := by
      rw [Real.log_four_eq]
      linarith [Real.log_two_gt_d9]
    simpa [l, Real.log_pow] using mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg j)
  have hlz : l + 1 ≤ z := add_le_add_left (Nat.le_ceil l) 1
  have hjz : (j : ℝ) + 1 ≤ z := by linarith only [hjl, hlz]
  have hz : 0 < z := by dsimp [z]; positivity
  have hquad : 2 * l ≤ z^2 := by nlinarith only [sq_nonneg (z - 1), hlz]
  have hd := (div_lt_div_iff₀ (by positivity : 0 < ((j : ℝ)+1)^2)
    (by positivity : 0 < (4 : ℝ)^j)).1 h
  calc
    _ = (2 * l) * (4 : ℝ)^j := by ring
    _ ≤ z^2 * (4 : ℝ)^j := mul_le_mul_of_nonneg_right hquad (by positivity)
    _ < z^2 * ((s : ℝ) * ((j : ℝ) + 1)^2) :=
      mul_lt_mul_of_pos_left (by linarith only [hd]) (by positivity)
    _ ≤ z^2 * ((s : ℝ) * z^2) := by gcongr
    _ = _ := by ring

end Dot142Blocks

open Finset Real in
private theorem coverSmall :
    ∀ (N q : ℕ) (S : Finset ℕ), 0 < N → 0 < q → S ⊆ Icc 1 N →
    2 * (N : ℝ) * log N < (q : ℝ) * S.card →
    ∃ shifts : Fin q → ℕ, ∀ x ∈ Icc 1 N, ∃ t : Fin q, ∃ b ∈ S, x + N = shifts t + b := by
  intro N q S hN _ hS h
  have hs : S.card ≤ N := by simpa using card_le_card hS
  have hlt : N * (2 * N - S.card) ^ q < (2 * N) ^ q := by
    have hsr : (S.card : ℝ) ≤ N := by exact_mod_cast hs
    have hm : (0 : ℝ) < 2 * N := by positivity
    have hd : (0 : ℝ) < 2 * N - S.card := by linarith
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast [Nat.cast_sub (by omega : S.card ≤ 2*N)]
    apply (log_lt_log_iff (by positivity) (by positivity)).1
    rw [log_mul (by exact_mod_cast hN : (0 : ℝ) < N).ne' (pow_pos hd q).ne', log_pow, log_pow]
    apply (mul_lt_mul_iff_right₀ hm).1
    have hb := log_le_sub_one_of_pos (div_pos hd hm)
    rw [log_div hd.ne' hm.ne', le_sub_iff_add_le, le_div_iff₀ hm] at hb
    nlinarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg q)]
  let A x := range (2 * N) \ S.image (x + N - ·)
  let P (B : Finset ℕ) := Fintype.piFinset fun _ : Fin q => B
  have hU : ((Icc 1 N).biUnion (P ∘ A)).card < (P (range (2 * N))).card := calc
    _ ≤ (Icc 1 N).card * (2 * N - S.card) ^ q :=
      card_biUnion_le_card_mul _ _ _ fun x hx => by
        have hsub : S.image (x + N - ·) ⊆ range (2 * N) := by grind
        have hcard : (S.image (x + N - ·)).card = S.card :=
          card_image_of_injOn fun b hb b' hb' e => by grind
        simp [P, A, card_sdiff_of_subset hsub, hcard]
    _ < _ := by simpa [P] using hlt
  obtain ⟨f, hf, hfu⟩ := exists_mem_notMem_of_card_lt_card hU
  refine ⟨f, fun x hx => ?_⟩
  simp [P, A] at hf hfu
  grind [mem_Icc]

open Dot142Blocks in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2.H1 := by
  classical
  intro A hA hsum J
  obtain ⟨j, hj, hlarge⟩ := denseBlocks A hA hsum J
  refine ⟨j,hj,?_⟩
  obtain ⟨f,hf⟩ := coverSmall (4^j) ((⌈Real.log ((4^j:ℕ):ℝ)⌉₊+1)^4)
    (slices A j) (by positivity) (by positivity)
    (fun b hb => Finset.mem_Icc.2 ⟨(slices_spec.1 hb).1,(slices_spec.1 hb).2.1⟩)
    (by simpa only [Nat.cast_pow] using enoughShifts j _ hlarge)
  refine ⟨f,fun x hx => ?_⟩
  obtain ⟨t,b,hb,he⟩ := hf x hx
  have ⟨l,u,m⟩ := slices_spec.1 hb
  exact ⟨t,b,Finset.mem_Icc.2 ⟨l,u⟩,m,he⟩
