import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2
import Mathlib

namespace E142P52726H1
open Finset

lemma shift_grid_card {Q q : ℕ} {G : Finset ℕ} (hq0 : 0 < q) (hG : G ⊆ range q) :
    (Q / q) * G.card ≤ ((Icc 1 Q).filter (fun d => (d - 1) % q ∈ G)).card := by
  classical
  let φ : ℕ × ℕ → ℕ := fun kg => kg.1 * q + kg.2 + 1
  have hcard : (range (Q / q) ×ˢ G).card ≤
      ((Icc 1 Q).filter (fun d => (d - 1) % q ∈ G)).card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · rintro ⟨k, g⟩ hkg
      rcases Finset.mem_product.mp hkg with ⟨hk, hg⟩
      have hk_lt : k < Q / q := Finset.mem_range.mp hk
      have hg_lt : g < q := Finset.mem_range.mp (hG hg)
      have hkq : (k + 1) * q ≤ Q :=
        (Nat.mul_le_mul_right q (by omega : k + 1 ≤ Q / q)).trans (Nat.div_mul_le_self Q q)
      have hhi : k * q + g + 1 ≤ Q := by
        have h1 : k * q + g + 1 ≤ (k + 1) * q := by
          rw [Nat.add_mul, one_mul]
          omega
        exact h1.trans hkq
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [φ]; omega, hhi⟩, ?_⟩
      dsimp [φ]
      rw [Nat.add_comm (k * q) g, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg_lt]
      exact hg
    · rintro ⟨k₁, g₁⟩ h₁ ⟨k₂, g₂⟩ h₂ heq
      have hg₁ : g₁ < q := Finset.mem_range.mp (hG (Finset.mem_product.mp h₁).2)
      have hg₂ : g₂ < q := Finset.mem_range.mp (hG (Finset.mem_product.mp h₂).2)
      dsimp [φ] at heq
      have hsum : k₁ * q + g₁ = k₂ * q + g₂ := by omega
      have hmod := congrArg (· % q) hsum
      rw [Nat.add_comm (k₁ * q) g₁, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg₁,
        Nat.add_comm (k₂ * q) g₂, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg₂] at hmod
      subst hmod
      have hmul : k₁ * q = k₂ * q := by omega
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hq0 hmul) rfl
  simpa [Finset.card_product] using hcard

lemma sum_shifts_two_mul_le_sq (B D : Finset ℕ) (hD_pos : ∀ d ∈ D, 0 < d) :
    2 * ∑ d ∈ D, (B.filter (fun x => x + d ∈ B)).card ≤ B.card ^ 2 := by
  classical
  let P₁ := (B ×ˢ B).filter (fun xy => xy.1 < xy.2)
  let P₂ := (B ×ˢ B).filter (fun xy => xy.2 < xy.1)
  have hdisj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro xy h1 h2
    have l1 := (Finset.mem_filter.mp h1).2
    have l2 := (Finset.mem_filter.mp h2).2
    omega
  have hswap : P₁.card = P₂.card := by
    refine Finset.card_bij (fun xy _ => (xy.2, xy.1)) ?_ ?_ ?_
    · intro xy hxy
      rcases Finset.mem_filter.mp hxy with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨hx, hy⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hlt⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · rintro ⟨a, b⟩ hab
      rcases Finset.mem_filter.mp hab with ⟨hprod, hlt⟩
      rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
      exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hlt⟩, rfl⟩
  have hP₁_two : 2 * P₁.card ≤ B.card ^ 2 := by
    have hunion : (P₁ ∪ P₂).card ≤ (B ×ˢ B).card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    rw [Finset.card_union_of_disjoint hdisj, ← hswap, Finset.card_product, ← sq] at hunion
    omega
  let S_sig := D.sigma (fun d => B.filter (fun x => x + d ∈ B))
  have hsig_le : S_sig.card ≤ P₁.card := by
    refine Finset.card_le_card_of_injOn (fun dx => (dx.2, dx.2 + dx.1)) ?_ ?_
    · intro dx hdx
      rcases Finset.mem_sigma.mp hdx with ⟨hd, hx_filt⟩
      rcases Finset.mem_filter.mp hx_filt with ⟨hxB, hxdB⟩
      have hd0 := hD_pos dx.1 hd
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, hxdB⟩, ?_⟩
      dsimp only
      omega
    · rintro ⟨d₁, x₁⟩ _ ⟨d₂, x₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, hsum⟩
      have hd_eq : d₁ = d₂ := by omega
      subst hd_eq
      rfl
  rw [Finset.card_sigma] at hsig_le
  exact (Nat.mul_le_mul_left 2 hsig_le).trans hP₁_two

end E142P52726H1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2.H1 := by
  classical
  intro A Q Z
  dsimp only
  rintro ⟨q, G, S, R, hq0, hqQ, hG, hGne, hZ1, hS_bd, hgap, hunmod⟩
  let T : ℕ → Finset ℕ := fun s => A.filter (fun x => x + s ∈ A ∧ x + 2 * s ∈ A)
  let O : ℕ → ℕ → Finset ℕ := fun s d =>
    A.filter (fun x => x + s ∈ A ∧ x + 2 * s ∈ A ∧ x + d ∈ A ∧ x + d + s ∈ A ∧ x + d + 2 * s ∈ A)
  have hO_eq : ∀ s d : ℕ, O s d = (T s).filter (fun x => x + d ∈ T s) := by
    intro s d
    ext x
    simp only [O, T, Finset.mem_filter]
    tauto
  let D : Finset ℕ := (Finset.Icc 1 Q).filter (fun d => (d - 1) % q ∈ G)
  have hD_card : (Q / q) * G.card ≤ D.card := E142P52726H1.shift_grid_card hq0 hG
  have hD_ne : D.Nonempty := by
    have hq_div : 1 ≤ Q / q := Nat.div_pos hqQ hq0
    have hG_pos : 0 < G.card := Finset.card_pos.mpr hGne
    exact Finset.card_pos.mp (lt_of_lt_of_le (Nat.mul_pos hq_div hG_pos) hD_card)
  let U : Finset ℕ := Finset.Icc 1 4 \ S
  let cost : ℕ → ℕ := fun d => ∑ s ∈ U, (O s d).card
  obtain ⟨d₀, hd₀D, hd₀_min⟩ := Finset.exists_min_image D cost hD_ne
  have hd₀_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd₀D).1
  have hcost_le : (cost d₀ : ℝ) ≤ Z - 1 := by
    have hD_pos : ∀ d ∈ D, 0 < d := fun d hd => (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hsum_nat : 2 * ∑ d ∈ D, cost d ≤ ∑ s ∈ U, (T s).card ^ 2 := by
      dsimp only [cost]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      simp_rw [hO_eq]
      exact E142P52726H1.sum_shifts_two_mul_le_sq (T s) D hD_pos
    have hmin_nat : D.card * cost d₀ ≤ ∑ d ∈ D, cost d := by
      calc D.card * cost d₀
          = ∑ _d ∈ D, cost d₀ := by simp
        _ ≤ ∑ d ∈ D, cost d := Finset.sum_le_sum fun d hd => hd₀_min d hd
    have hcomb_nat : 2 * (D.card * cost d₀) ≤ ∑ s ∈ U, (T s).card ^ 2 :=
      (Nat.mul_le_mul_left 2 hmin_nat).trans hsum_nat
    have hcomb_R : 2 * (D.card : ℝ) * (cost d₀ : ℝ) ≤ ∑ s ∈ U, (((T s).card ^ 2 : ℕ) : ℝ) := by
      have hcast : 2 * ((D.card : ℝ) * (cost d₀ : ℝ)) ≤ ((∑ s ∈ U, (T s).card ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hcomb_nat
      rw [Nat.cast_sum U (fun s => (T s).card ^ 2)] at hcast
      linarith
    have hD_card_R : (((Q / q) * G.card : ℕ) : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hD_card
    have hrhs_le : 2 * (((Q / q) * G.card : ℕ) : ℝ) * (Z - 1) ≤ 2 * (D.card : ℝ) * (Z - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD_card_R (by positivity)) (by linarith)
    have hD_posR : (0 : ℝ) < 2 * (D.card : ℝ) := by
      have : 0 < D.card := Finset.card_pos.mpr hD_ne
      positivity
    exact le_of_mul_le_mul_left (hcomb_R.trans (hunmod.trans hrhs_le)) hD_posR
  refine ⟨d₀, hd₀_Icc.1, hd₀_Icc.2, fun s hs1 hs4 => ?_⟩
  change 1 + ((O s d₀).card : ℝ) ≤ Z
  by_cases hsS : s ∈ S
  · let B_out := (T s).filter (fun x => x % q ∉ R s)
    have hpart := (Finset.card_filter_add_card_filter_not (fun x => x % q ∈ R s) (s := O s d₀)).symm
    have h_notR : ((O s d₀).filter (fun x => ¬ x % q ∈ R s)).card ≤ B_out.card := by
      refine Finset.card_le_card fun x hx => ?_
      rcases Finset.mem_filter.mp hx with ⟨hxO, hxnot⟩
      rw [hO_eq] at hxO
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxO).1, hxnot⟩
    have h_inR : ((O s d₀).filter (fun x => x % q ∈ R s)).card ≤ B_out.card := by
      refine Finset.card_le_card_of_injOn (fun x => x + d₀) ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxO, hxR⟩
        rw [hO_eq] at hxO
        have hxdT : x + d₀ ∈ T s := (Finset.mem_filter.mp hxO).2
        have hxd_notR : (x + d₀) % q ∉ R s := by
          have h1 := hgap d₀ hd₀D s hsS (x % q) hxR
          rwa [Nat.mod_add_mod] at h1
        exact Finset.mem_filter.mpr ⟨hxdT, hxd_notR⟩
      · intro x₁ _ x₂ _ heq
        exact Nat.add_right_cancel heq
    have hcard_le : (O s d₀).card ≤ 2 * B_out.card := by omega
    have hcard_R : (1 + ((O s d₀).card : ℝ)) ≤ (1 + (2 * B_out.card : ℕ) : ℝ) := by
      have : ((O s d₀).card : ℝ) ≤ ((2 * B_out.card : ℕ) : ℝ) := by exact_mod_cast hcard_le
      push_cast at this ⊢
      linarith
    exact hcard_R.trans (hS_bd s hsS)
  · have hsU : s ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, hs4⟩, hsS⟩
    have hsingle : (O s d₀).card ≤ cost d₀ := by
      dsimp only [cost]
      exact Finset.single_le_sum (f := fun x => (O x d₀).card) (fun _ _ => Nat.zero_le _) hsU
    have hsingle_R : ((O s d₀).card : ℝ) ≤ (cost d₀ : ℝ) := by exact_mod_cast hsingle
    linarith
