import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1
import Mathlib

/-!
# Covering almost all of ZMod p by boundedly many translates of a dense set

Step H1 of reduction R3.H2.R15.H2.R1 of Erdős 142 (reduction by @Jakeybakeypants): for α, δ > 0
there is t > 0 such that for every prime p and every E ⊆ ZMod p with |E| ≥ α p, some t translates
of E cover a set B with |B| ≥ (1 - δ) p. This is the standard greedy covering lemma.

Proof. For any U ⊆ ZMod p the translates of E meet U in |U| |E| points in total, so some
translate meets U in at least |U| |E| / p points (`avg`). Choosing translates greedily,
after n steps at most p (1 - |E|/p)^n points are uncovered (`greedy`). With β = min α 1 and
n chosen so that (1 - β)^n < δ, the n + 1 greedy translates leave at most δ p points
uncovered (`dense`), independently of p.
-/


namespace OMACover

open Finset

variable {p : ℕ} [NeZero p]

/-- Some translate of E meets U in at least |U| |E| / p points. -/
theorem avg (E U : Finset (ZMod p)) :
    ∃ t : ZMod p, U.card * E.card ≤ (U.filter (fun x => x - t ∈ E)).card * p := by
  by_contra h
  push Not at h
  have hsum : ∑ t : ZMod p, (U.filter (fun x => x - t ∈ E)).card = U.card * E.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hx : ∀ x ∈ U, ∑ t : ZMod p, (if x - t ∈ E then 1 else 0) = E.card := by
      intro x _
      rw [← Finset.card_filter]
      apply Finset.card_bij (fun t _ => x - t)
      · intro t ht
        exact (Finset.mem_filter.mp ht).2
      · intro a _ b _ hab
        exact sub_right_injective hab
      · intro e he
        exact ⟨x - e, by simp [he], by simp⟩
    rw [Finset.sum_congr rfl hx]
    simp
  have hlt : ∑ t : ZMod p, (U.filter (fun x => x - t ∈ E)).card * p
      < ∑ _t : ZMod p, U.card * E.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => h t)
  rw [← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
    mul_comm] at hlt
  exact lt_irrefl _ hlt

/-- Greedy choice of n translates leaves at most p (1 - |E|/p)^n points uncovered. -/
theorem greedy (hp : 0 < p) (E : Finset (ZMod p)) : ∀ n : ℕ, ∃ t : Fin n → ZMod p,
    (((Finset.univ : Finset (ZMod p)).filter (fun x => ∀ i, x - t i ∉ E)).card : ℝ)
      ≤ p * (1 - (E.card : ℝ) / p) ^ n := by
  intro n
  induction n with
  | zero => exact ⟨Fin.elim0, by simp [ZMod.card]⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨U, hU⟩ : ∃ U : Finset (ZMod p),
        U = (Finset.univ : Finset (ZMod p)).filter (fun x => ∀ i, x - t i ∉ E) := ⟨_, rfl⟩
    rw [← hU] at ht
    obtain ⟨t0, ht0⟩ := avg E U
    refine ⟨Fin.cons t0 t, ?_⟩
    have hset : (Finset.univ : Finset (ZMod p)).filter
        (fun x => ∀ i : Fin (n + 1), x - (Fin.cons t0 t : Fin (n + 1) → ZMod p) i ∉ E)
        = U.filter (fun x => ¬ (x - t0 ∈ E)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hU, Fin.forall_fin_succ,
        Fin.cons_zero, Fin.cons_succ]
      tauto
    rw [hset]
    have hsplit := Finset.card_filter_add_card_filter_not (s := U) (fun x => x - t0 ∈ E)
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    have h1 : (U.card : ℝ) * E.card ≤ ((U.filter (fun x => x - t0 ∈ E)).card : ℝ) * p := by
      exact_mod_cast ht0
    have h2 : ((U.filter (fun x => x - t0 ∈ E)).card : ℝ)
        + ((U.filter (fun x => ¬ (x - t0 ∈ E))).card : ℝ) = U.card := by
      exact_mod_cast hsplit
    have hle : (E.card : ℝ) ≤ p := by
      have := Finset.card_le_univ E
      rw [ZMod.card] at this
      exact_mod_cast this
    have hr0 : 0 ≤ 1 - (E.card : ℝ) / p := by
      rw [sub_nonneg, div_le_one hpR]
      exact hle
    have h3 : ((U.filter (fun x => ¬ (x - t0 ∈ E))).card : ℝ)
        ≤ U.card * (1 - (E.card : ℝ) / p) := by
      have h4 : (U.card : ℝ) * E.card / p ≤ ((U.filter (fun x => x - t0 ∈ E)).card : ℝ) := by
        rw [div_le_iff₀ hpR]
        exact h1
      have h5 : (U.card : ℝ) * (1 - (E.card : ℝ) / p) = U.card - U.card * E.card / p := by ring
      linarith
    calc ((U.filter (fun x => ¬ (x - t0 ∈ E))).card : ℝ)
        ≤ U.card * (1 - (E.card : ℝ) / p) := h3
      _ ≤ (p * (1 - (E.card : ℝ) / p) ^ n) * (1 - (E.card : ℝ) / p) :=
          mul_le_mul_of_nonneg_right ht hr0
      _ = p * (1 - (E.card : ℝ) / p) ^ (n + 1) := by ring

end OMACover

namespace OMACoverDense

open Finset

/-- A bounded number of translates of a set of density at least α in ZMod p covers all but
δ p points: take n with (1 - min α 1)^n < δ and n + 1 greedy translates. -/
theorem dense (α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ) : ∃ t : ℕ, 0 < t ∧
    ∀ p : ℕ, p.Prime → ∀ E : Finset (ZMod p), α * (p : ℝ) ≤ (E.card : ℝ) →
      ∃ v : Fin t → ZMod p, ∃ B : Finset (ZMod p),
        (1 - δ) * (p : ℝ) ≤ (B.card : ℝ) ∧
        ∀ x ∈ B, ∃ j : Fin t, x - v j ∈ E := by
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = min α 1 := ⟨_, rfl⟩
  have hβ0 : 0 < β := by
    rw [hβ]
    exact lt_min hα one_pos
  have hβ1 : β ≤ 1 := by
    rw [hβ]
    exact min_le_right _ _
  have hβα : β ≤ α := by
    rw [hβ]
    exact min_le_left _ _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (show 1 - β < 1 by linarith)
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  intro p hp E hE
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨v, hv⟩ := OMACover.greedy hp.pos E (n + 1)
  refine ⟨v, (Finset.univ : Finset (ZMod p)).filter (fun x => ¬ ∀ i, x - v i ∉ E), ?_, ?_⟩
  · have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ZMod p))) (fun x => ∀ i, x - v i ∉ E)
    rw [Finset.card_univ, ZMod.card] at hsum
    have hsumR : (((Finset.univ : Finset (ZMod p)).filter (fun x => ∀ i, x - v i ∉ E)).card : ℝ)
        + (((Finset.univ : Finset (ZMod p)).filter (fun x => ¬ ∀ i, x - v i ∉ E)).card : ℝ)
        = p := by
      exact_mod_cast hsum
    have hEp : (E.card : ℝ) ≤ p := by
      have h := Finset.card_le_univ E
      rw [ZMod.card] at h
      exact_mod_cast h
    have hq : β ≤ (E.card : ℝ) / p := by
      rw [le_div_iff₀ hpR]
      exact le_trans (mul_le_mul_of_nonneg_right hβα hpR.le) hE
    have hr0 : 0 ≤ 1 - (E.card : ℝ) / p := by
      have h : (E.card : ℝ) / p ≤ 1 := (div_le_one hpR).mpr hEp
      linarith
    have h1 : (1 - (E.card : ℝ) / p) ^ (n + 1) ≤ (1 - β) ^ (n + 1) :=
      pow_le_pow_left₀ hr0 (by linarith) _
    have h2 : (1 - β) ^ (n + 1) ≤ (1 - β) ^ n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (by linarith) n) (by linarith)
    have h3 : (p : ℝ) * (1 - (E.card : ℝ) / p) ^ (n + 1) ≤ p * δ :=
      mul_le_mul_of_nonneg_left (by linarith) hpR.le
    linarith
  · intro x hx
    rw [Finset.mem_filter] at hx
    have h := hx.2
    push Not at h
    exact h

end OMACoverDense

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1.H1 :=
  fun α δ hα hδ => OMACoverDense.dense α δ hα hδ
