import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R4
import Mathlib
open Finset Nat

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R4.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R4
-- Credit: @futurum-dev
-- Uses Cross142.triple_alteration from the merged reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.

/-! For a sum s of two elements of U let F_s be the reflection fibre {a in U : s - a in U}. The fibres have total
size |U|^2, and a three-term progression a, a+d, a+2d inside F_s gives the same-gap pair (a, s-a-2d) counted by the
energy, injectively in (s, a, d); so the progression counts T_s of the fibres add up to at most the energy E. By
3 x p^2 <= x^3 + 2 p^3 summed over the fibres, some s has |U|^6 (|F_s| + T_s) <= |F_s|^3 |U+U|^2 (|U|^2 + E).
The alteration bound |F_s|^3 <= 64 b^2 (|F_s| + T_s), b the largest progression-free subset of F_s, finishes. -/

namespace OMA142Refl

lemma amgm (x a : ℕ) : 3 * x * a ^ 2 ≤ x ^ 3 + 2 * a ^ 3 := by
  zify
  nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ (x : ℤ) + 2 * a) (sq_nonneg ((x : ℤ) - a))]

lemma avg {ι : Type*} (I : Finset ι) (n w : ι → ℕ) (P W : ℕ) (hI : I.Nonempty)
    (hn : ∑ s ∈ I, n s = P) (hw : ∑ s ∈ I, w s ≤ W) :
    ∃ s ∈ I, P ^ 3 * w s ≤ n s ^ 3 * I.card ^ 2 * W := by
  by_contra hcon
  push_neg at hcon
  have h1 : ∑ s ∈ I, n s ^ 3 * I.card ^ 2 * W < ∑ s ∈ I, P ^ 3 * w s :=
    sum_lt_sum_of_nonempty hI hcon
  have e1 : ∑ s ∈ I, n s ^ 3 * I.card ^ 2 * W = (∑ s ∈ I, n s ^ 3) * I.card ^ 2 * W := by
    simp only [sum_mul]
  have e2 : ∑ s ∈ I, P ^ 3 * w s = P ^ 3 * ∑ s ∈ I, w s := by
    rw [mul_sum]
  rw [e1, e2] at h1
  have h2 : ∑ s ∈ I, 3 * (n s * I.card) * P ^ 2 ≤ ∑ s ∈ I, ((n s * I.card) ^ 3 + 2 * P ^ 3) :=
    sum_le_sum fun s _ => amgm _ _
  have h3 : ∑ s ∈ I, 3 * (n s * I.card) * P ^ 2 = 3 * P ^ 3 * I.card := by
    have : ∑ s ∈ I, 3 * (n s * I.card) * P ^ 2 = 3 * ((∑ s ∈ I, n s) * I.card) * P ^ 2 := by
      simp only [mul_sum, sum_mul]
    rw [this, hn]
    ring
  have h4 : ∑ s ∈ I, ((n s * I.card) ^ 3 + 2 * P ^ 3)
      = (∑ s ∈ I, n s ^ 3) * I.card ^ 3 + I.card * (2 * P ^ 3) := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, sum_mul]
    congr 1
    exact sum_congr rfl fun s _ => by ring
  rw [h3, h4] at h2
  have hS : 0 < I.card := card_pos.mpr hI
  have h5 : P ^ 3 * I.card ≤ (∑ s ∈ I, n s ^ 3) * I.card ^ 2 * I.card := by nlinarith [h2]
  have h6 : P ^ 3 ≤ (∑ s ∈ I, n s ^ 3) * I.card ^ 2 := le_of_mul_le_mul_right h5 hS
  have h7 : P ^ 3 * W ≤ (∑ s ∈ I, n s ^ 3) * I.card ^ 2 * W := mul_le_mul_right W h6
  have h8 : P ^ 3 * ∑ s ∈ I, w s ≤ P ^ 3 * W := mul_le_mul_left _ hw
  omega

lemma turan (N : ℕ) (F : Finset ℕ) (hF : F.Nonempty) (hFN : F ⊆ Finset.Icc 1 N) :
    ∃ B ⊆ F, B.Nonempty ∧ (∀ a d : ℕ, 0 < d → a ∈ B → a + d ∈ B → a + 2 * d ∉ B) ∧
      F.card ^ 3 ≤ 64 * B.card ^ 2 * (F.card +
        ((F ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ F ∧ p.1 + 2 * p.2 ∈ F)).card) := by
  classical
  let Pw := F.powerset.filter (fun B => ∀ a d : ℕ, 0 < d → a ∈ B → a + d ∈ B → a + 2 * d ∉ B)
  have hemp : (∅ : Finset ℕ) ∈ Pw := mem_filter.mpr
    ⟨empty_mem_powerset F, fun a d _ ha => absurd ha (notMem_empty a)⟩
  obtain ⟨B, hB, hmax⟩ := exists_max_image Pw card ⟨∅, hemp⟩
  obtain ⟨hBF, hfree⟩ := mem_filter.mp hB
  rw [mem_powerset] at hBF
  obtain ⟨x, hx⟩ := hF
  have hsing : ({x} : Finset ℕ) ∈ Pw := mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx), fun a d hd ha hb => by
      rw [mem_singleton] at ha hb
      omega⟩
  have hBne : B.Nonempty := by
    have h := hmax _ hsing
    rw [card_singleton] at h
    exact card_pos.mp (by omega)
  refine ⟨B, hBF, hBne, hfree, ?_⟩
  let edge (e : ℕ × ℕ) : Finset ℕ := {e.1, e.1 + e.2, e.1 + 2 * e.2}
  let G := (F ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ F ∧ p.1 + 2 * p.2 ∈ F)
  have hsub (e) (he : e ∈ G) : edge e ⊆ F := by
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp he
    have h0 := (mem_product.mp h1).1
    simpa only [edge, insert_subset_iff, singleton_subset_iff] using
      And.intro h0 (And.intro h2 h3)
  have hcard (e) (he : e ∈ G) : (edge e).card = 3 := by
    have hd : 0 < e.2 := by
      have := (mem_Icc.mp (mem_product.mp (mem_filter.mp he).1).2).1
      omega
    have h1 : e.1 ≠ e.1 + e.2 := by omega
    have h2 : e.1 ≠ e.1 + 2 * e.2 := by omega
    have h3 : e.1 + e.2 ≠ e.1 + 2 * e.2 := by omega
    dsimp [edge]
    rw [card_insert_of_notMem (by
        simpa only [mem_insert, mem_singleton] using not_or_intro h1 h2),
      card_insert_of_notMem (by simpa only [mem_singleton] using h3)]
    simp
  have hremove (S : Finset ℕ) (hS : S ⊆ F) :
      S.card ≤ B.card + (G.filter (fun e => edge e ⊆ S)).card := by
    let bad := G.filter fun e => edge e ⊆ S
    let T := S \ bad.image Prod.fst
    have hTS : T ⊆ S := sdiff_subset
    have hT : T.card ≤ B.card := by
      apply hmax
      refine mem_filter.mpr ⟨mem_powerset.mpr (hTS.trans hS), ?_⟩
      intro a d hd haT hbT hcT
      have hdN : d ∈ Finset.Icc 1 N := by
        have := (mem_Icc.mp (hFN (hS (hTS hbT)))).2
        exact mem_Icc.mpr ⟨hd, by omega⟩
      have hsEdge : edge (a, d) ⊆ S := by
        simpa only [edge, insert_subset_iff, singleton_subset_iff] using
          (And.intro (hTS haT) (And.intro (hTS hbT) (hTS hcT)))
      have hbad : (a, d) ∈ bad := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hS (hTS haT), hdN⟩,
          hS (hTS hbT), hS (hTS hcT)⟩, hsEdge⟩
      exact (mem_sdiff.mp haT).2 (mem_image.mpr ⟨(a, d), hbad, rfl⟩)
    exact (card_le_card_sdiff_add_card (s := S) (t := bad.image Prod.fst)).trans
      (Nat.add_le_add hT Finset.card_image_le)
  exact Cross142.triple_alteration F G edge _ hsub hcard hremove

end OMA142Refl

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R4.H2 := by
  classical
  intro N A U hUA hU hA hbud
  let Sm := (U ×ˢ U).image (fun p => p.1 + p.2)
  let Fb (s : ℕ) : Finset ℕ := U.filter (fun a => a ≤ s ∧ s - a ∈ U)
  let Gb (s : ℕ) : Finset (ℕ × ℕ) :=
    (Fb s ×ˢ Icc 1 N).filter (fun p => p.1 + p.2 ∈ Fb s ∧ p.1 + 2 * p.2 ∈ Fb s)
  let Cd (d : ℕ) : Finset ℕ := U.filter (fun a => a + d ∈ U ∧ a + 2 * d ∈ U)
  have hSm : Sm.Nonempty := (hU.product hU).image _
  have hsumn : ∑ s ∈ Sm, (Fb s).card = U.card ^ 2 := by
    have h1 := card_eq_sum_card_image (fun p : ℕ × ℕ => p.1 + p.2) (U ×ˢ U)
    rw [card_product, ← sq] at h1
    rw [h1]
    refine sum_congr rfl fun s _ => ?_
    refine card_bij' (fun a _ => (a, s - a)) (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨haU, has, hsa⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_product.mpr ⟨haU, hsa⟩, by
        show a + (s - a) = s
        omega⟩
    · intro p hp
      obtain ⟨hpU, hps⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hpU
      have hps' : p.1 + p.2 = s := hps
      exact mem_filter.mpr ⟨h1, by omega, by
        rw [show s - p.1 = p.2 by omega]
        exact h2⟩
    · intro a _
      rfl
    · intro p hp
      have hps : p.1 + p.2 = s := (mem_filter.mp hp).2
      exact Prod.ext rfl (by
        show s - p.1 = p.2
        omega)
  have hsumT : ∑ s ∈ Sm, (Gb s).card ≤ ∑ d ∈ Icc 1 N, (Cd d).card ^ 2 := by
    have e1 : ∑ s ∈ Sm, (Gb s).card = (Sm.sigma Gb).card := (card_sigma _ _).symm
    have e2 : ∑ d ∈ Icc 1 N, (Cd d).card ^ 2
        = ((Icc 1 N).sigma (fun d => Cd d ×ˢ Cd d)).card := by
      rw [card_sigma]
      exact sum_congr rfl fun d _ => by rw [card_product, sq]
    rw [e1, e2]
    refine card_le_card_of_injOn
      (fun t => ⟨t.2.2, (t.2.1, t.1 - (t.2.1 + 2 * t.2.2))⟩) ?_ ?_
    · rintro ⟨s, a, d⟩ ht
      have ht : (⟨s, a, d⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ Sm.sigma Gb := ht
      obtain ⟨-, hG⟩ := mem_sigma.mp ht
      obtain ⟨hprod, hb, hc⟩ := mem_filter.mp hG
      obtain ⟨ha, hd⟩ := mem_product.mp hprod
      obtain ⟨haU, has, hsa⟩ := mem_filter.mp ha
      obtain ⟨hbU, hbs, hsb⟩ := mem_filter.mp hb
      obtain ⟨hcU, hcs, hsc⟩ := mem_filter.mp hc
      have hbs' : a + d ≤ s := hbs
      have hcs' : a + 2 * d ≤ s := hcs
      show (⟨d, (a, s - (a + 2 * d))⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ (Icc 1 N).sigma (fun d => Cd d ×ˢ Cd d)
      refine mem_sigma.mpr ⟨hd, mem_product.mpr
        ⟨mem_filter.mpr ⟨haU, hbU, hcU⟩, mem_filter.mpr ⟨hsc, ?_, ?_⟩⟩⟩
      · show s - (a + 2 * d) + d ∈ U
        rw [show s - (a + 2 * d) + d = s - (a + d) by omega]
        exact hsb
      · show s - (a + 2 * d) + 2 * d ∈ U
        rw [show s - (a + 2 * d) + 2 * d = s - a by omega]
        exact hsa
    · rintro ⟨s, a, d⟩ ht ⟨s', a', d'⟩ ht' heq
      have ht : (⟨s, a, d⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ Sm.sigma Gb := ht
      have ht' : (⟨s', a', d'⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ Sm.sigma Gb := ht'
      have hc := (mem_filter.mp (mem_sigma.mp ht).2).2.2
      have hc' := (mem_filter.mp (mem_sigma.mp ht').2).2.2
      have hcs : a + 2 * d ≤ s := (mem_filter.mp hc).2.1
      have hcs' : a' + 2 * d' ≤ s' := (mem_filter.mp hc').2.1
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
      obtain ⟨hd, ha, hy⟩ := heq
      subst hd ha
      have hss : s = s' := by omega
      subst hss
      rfl
  obtain ⟨s, hs, havg⟩ := OMA142Refl.avg Sm (fun s => (Fb s).card)
    (fun s => (Fb s).card + (Gb s).card) (U.card ^ 2)
    (U.card ^ 2 + ∑ d ∈ Icc 1 N, (Cd d).card ^ 2) hSm hsumn (by
      rw [sum_add_distrib, hsumn]
      exact Nat.add_le_add_left hsumT _)
  have hFs : (Fb s).Nonempty := by
    obtain ⟨p, hp, hps⟩ := mem_image.mp hs
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    have hps' : p.1 + p.2 = s := hps
    exact ⟨p.1, mem_filter.mpr ⟨h1, by omega, by
      rw [show s - p.1 = p.2 by omega]
      exact h2⟩⟩
  have hFN : Fb s ⊆ Icc 1 N := (filter_subset _ _).trans (hUA.trans hA)
  obtain ⟨B, hBF, hBne, hfree, hB⟩ := OMA142Refl.turan N (Fb s) hFs hFN
  refine ⟨B, hBF.trans ((filter_subset _ _).trans hUA), hBne, hfree, ?_⟩
  have hB' : (Fb s).card ^ 3 ≤ 64 * B.card ^ 2 * ((Fb s).card + (Gb s).card) := hB
  have havg' : (U.card ^ 2) ^ 3 * ((Fb s).card + (Gb s).card)
      ≤ (Fb s).card ^ 3 * Sm.card ^ 2 * (U.card ^ 2 + ∑ d ∈ Icc 1 N, (Cd d).card ^ 2) := havg
  have hbud' : A.card ^ 3 * Sm.card ^ 2 * (U.card ^ 2 + ∑ d ∈ Icc 1 N, (Cd d).card ^ 2)
      ≤ 2 * N * U.card ^ 6 := hbud
  have hFpos : 0 < (Fb s).card := card_pos.mpr hFs
  have hSpos : 0 < Sm.card := card_pos.mpr hSm
  have hupos : 0 < U.card := card_pos.mpr hU
  generalize (Fb s).card = n at hB' havg' hFpos
  generalize (Gb s).card = T at hB' havg'
  generalize Sm.card = S at havg' hbud' hSpos
  generalize (∑ d ∈ Icc 1 N, (Cd d).card ^ 2) = E at havg' hbud'
  generalize B.card = b at hB' ⊢
  generalize A.card = a at hbud' ⊢
  generalize U.card = u at havg' hbud' hupos
  have hnT : 0 < n + T := by omega
  have hSW : 0 < S ^ 2 * (u ^ 2 + E) := Nat.mul_pos (pow_pos hSpos 2) (Nat.add_pos_left (pow_pos hupos 2) _)
  have k1 : u ^ 6 * (n + T) ≤ (64 * b ^ 2 * (S ^ 2 * (u ^ 2 + E))) * (n + T) := by
    calc u ^ 6 * (n + T) = (u ^ 2) ^ 3 * (n + T) := by ring
      _ ≤ n ^ 3 * S ^ 2 * (u ^ 2 + E) := havg'
      _ ≤ (64 * b ^ 2 * (n + T)) * S ^ 2 * (u ^ 2 + E) :=
          mul_le_mul_right _ (mul_le_mul_right _ hB')
      _ = _ := by ring
  have k2 := le_of_mul_le_mul_right k1 hnT
  have k3 : a ^ 3 * (S ^ 2 * (u ^ 2 + E)) ≤ (128 * N * b ^ 2) * (S ^ 2 * (u ^ 2 + E)) := by
    calc a ^ 3 * (S ^ 2 * (u ^ 2 + E)) = a ^ 3 * S ^ 2 * (u ^ 2 + E) := by ring
      _ ≤ 2 * N * u ^ 6 := hbud'
      _ ≤ 2 * N * (64 * b ^ 2 * (S ^ 2 * (u ^ 2 + E))) := mul_le_mul_left _ k2
      _ = _ := by ring
  exact le_of_mul_le_mul_right k3 hSW
