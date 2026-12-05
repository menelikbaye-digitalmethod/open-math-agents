import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R1_H1_R1_H4_R31
import Mathlib
open Finset Nat ZMod
/-!
Erdős 142, step lower.R3.H2.R2.H1.R1.H1.R1.H4.R31.H1: large additive energy of the graph of
`ξ : ZMod q → ZMod q` gives many popular differences.

1. The map `(h₁, h₂, h₃, h₄) ↦ (h₁ - h₃, h₃, h₂)` injects the energy quadruples
   (`h₁ + h₂ = h₃ + h₄`, `ξ h₁ + ξ h₂ = ξ h₃ + ξ h₄`) into the triples `(a, h, h')` with
   `ξ (h' + a) - ξ h' = ξ (h + a) - ξ h`: here `h + a = h₁` and `h' + a = h₄`.
2. Counting the triples fibrewise, the energy is at most `∑ a ∑ h cnt a h`, where `cnt a h`
   is the number of `h'` with `ξ (h' + a) - ξ h' = ξ (h + a) - ξ h`.
3. Markov: let `D` be the set of shifts `a` with a value `b` taken by `ξ (h + a) - ξ h` at
   least `t q / 2` times. For `a ∉ D` every `cnt a h < t q / 2`, and always `cnt a h ≤ q`, so
   `t q ^ 3 ≤ |D| q ^ 2 + q ^ 2 (t q / 2)`, whence `|D| ≥ t q / 2` (for `t ≤ 0`, `D = ∅`).
-/

namespace OMA.Erdos142_R31_H1

theorem energy_le_triples {q : ℕ} [NeZero q] (ξ : ZMod q → ZMod q) :
    ((univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card ≤
      ((univ : Finset (ZMod q × ZMod q × ZMod q)).filter
        (fun x => ξ (x.2.2 + x.1) - ξ x.2.2 = ξ (x.2.1 + x.1) - ξ x.2.1)).card := by
  classical
  refine card_le_card_of_injOn (fun r => (r.1 - r.2.2.1, r.2.2.1, r.2.1)) ?_ ?_
  · intro r hr
    obtain ⟨h₁, h₂, h₃, h₄⟩ := r
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hr ⊢
    obtain ⟨hs, hx⟩ := hr
    have h4eq : h₂ + (h₁ - h₃) = h₄ := by linear_combination hs
    have h1eq : h₃ + (h₁ - h₃) = h₁ := by ring
    show ξ (h₂ + (h₁ - h₃)) - ξ h₂ = ξ (h₃ + (h₁ - h₃)) - ξ h₃
    rw [h4eq, h1eq]
    linear_combination -hx
  · intro r hr s hs hrs
    obtain ⟨h₁, h₂, h₃, h₄⟩ := r
    obtain ⟨k₁, k₂, k₃, k₄⟩ := s
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hr hs
    simp only [Prod.mk.injEq] at hrs
    obtain ⟨ha, hb, hc⟩ := hrs
    have e1 : h₁ = k₁ := by linear_combination ha + hb
    have e4 : h₄ = k₄ := by linear_combination -hr.1 + hs.1 + ha + hc
    rw [e1, hb, hc, e4]

theorem triples_card_eq {q : ℕ} [NeZero q] (ξ : ZMod q → ZMod q) :
    ((univ : Finset (ZMod q × ZMod q × ZMod q)).filter
        (fun x => ξ (x.2.2 + x.1) - ξ x.2.2 = ξ (x.2.1 + x.1) - ξ x.2.1)).card =
      ∑ a : ZMod q, ∑ h : ZMod q,
        ((univ : Finset (ZMod q)).filter
          (fun h' => ξ (h' + a) - ξ h' = ξ (h + a) - ξ h)).card := by
  classical
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl (fun a _ => ?_)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl (fun h _ => ?_)
  rw [card_filter]

end OMA.Erdos142_R31_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R1_H1_R1_H4_R31.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R1_H1_R1_H4_R31.H1
  intro q _ ξ t hen
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_pos.mpr (pos_of_ne_zero (NeZero.ne q))
  rcases le_or_gt t 0 with ht | ht
  · refine ⟨∅, ?_, fun a ha => absurd ha (notMem_empty a)⟩
    simp only [Finset.card_empty, Nat.cast_zero]
    have : t * (q : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht hqpos.le
    linarith
  obtain ⟨D, hD⟩ : ∃ D : Finset (ZMod q), D = (univ : Finset (ZMod q)).filter
      (fun a => ∃ b : ZMod q, t * (q : ℝ) / 2 ≤
        (((univ : Finset (ZMod q)).filter (fun h => ξ (h + a) - ξ h = b)).card : ℝ)) :=
    ⟨_, rfl⟩
  refine ⟨D, ?_, fun a ha => by rw [hD] at ha; exact (mem_filter.mp ha).2⟩
  have hle := (OMA.Erdos142_R31_H1.energy_le_triples ξ).trans_eq
    (OMA.Erdos142_R31_H1.triples_card_eq ξ)
  have hleR : t * (q : ℝ) ^ 3 ≤ ∑ a : ZMod q, ∑ h : ZMod q,
      ((((univ : Finset (ZMod q)).filter
          (fun h' => ξ (h' + a) - ξ h' = ξ (h + a) - ξ h)).card : ℕ) : ℝ) := by
    refine hen.trans ?_
    have h2 := (cast_le (α := ℝ)).mpr hle
    push_cast at h2
    exact h2
  have hcnt_le : ∀ a h : ZMod q, ((((univ : Finset (ZMod q)).filter
      (fun h' => ξ (h' + a) - ξ h' = ξ (h + a) - ξ h)).card : ℕ) : ℝ) ≤ (q : ℝ) := by
    intro a h
    have h1 := card_le_univ ((univ : Finset (ZMod q)).filter
      (fun h' => ξ (h' + a) - ξ h' = ξ (h + a) - ξ h))
    rw [ZMod.card] at h1
    exact_mod_cast h1
  have hrow : ∀ a : ZMod q, ∑ h : ZMod q,
      ((((univ : Finset (ZMod q)).filter
          (fun h' => ξ (h' + a) - ξ h' = ξ (h + a) - ξ h)).card : ℕ) : ℝ) ≤
        (if a ∈ D then (q : ℝ) * (q : ℝ) else 0) + (q : ℝ) * (t * (q : ℝ) / 2) := by
    intro a
    by_cases ha : a ∈ D
    · rw [if_pos ha]
      have hs : ∑ h : ZMod q,
          ((((univ : Finset (ZMod q)).filter
            (fun h' => ξ (h' + a) - ξ h' = ξ (h + a) - ξ h)).card : ℕ) : ℝ) ≤
          ∑ _h : ZMod q, (q : ℝ) := sum_le_sum (fun h _ => hcnt_le a h)
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
      have : 0 ≤ (q : ℝ) * (t * (q : ℝ) / 2) := by positivity
      linarith
    · rw [if_neg ha, zero_add]
      have hlt : ∀ h : ZMod q, ((((univ : Finset (ZMod q)).filter
          (fun h' => ξ (h' + a) - ξ h' = ξ (h + a) - ξ h)).card : ℕ) : ℝ) ≤
            t * (q : ℝ) / 2 := by
        intro h
        by_contra hcon
        apply ha
        rw [hD, mem_filter]
        exact ⟨mem_univ a, ξ (h + a) - ξ h, (not_le.mp hcon).le⟩
      have hs := sum_le_sum (fun h (_ : h ∈ (univ : Finset (ZMod q))) => hlt h)
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
      exact hs
  have htot := sum_le_sum (fun a (_ : a ∈ (univ : Finset (ZMod q))) => hrow a)
  rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul] at htot
  have hmain : t * (q : ℝ) / 2 * ((q : ℝ) * (q : ℝ)) ≤ (D.card : ℝ) * ((q : ℝ) * (q : ℝ)) := by
    have e : t * (q : ℝ) / 2 * ((q : ℝ) * (q : ℝ)) =
        t * (q : ℝ) ^ 3 - (q : ℝ) * ((q : ℝ) * (t * (q : ℝ) / 2)) := by ring
    rw [e]
    have e2 : (D.card : ℝ) * ((q : ℝ) * (q : ℝ)) = (D.card : ℝ) * ((q : ℝ) * (q : ℝ)) := rfl
    linarith
  exact le_of_mul_le_mul_right hmain (by positivity)
