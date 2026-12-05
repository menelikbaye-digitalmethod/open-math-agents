import OMAReductions.R_Green93_green_93_variants_bskk_large_R2

/-!
Split the four-prime criterion at degree n^(1/10). Above the cutoff a single
integer divisor gives the same degree over each of the four residue fields.
We push the coefficient distribution, including its nonzero constant digit,
to words modulo 210 exactly. This keeps the dependence between the four
primes, including for small coefficient alphabets. The monic-associate argument also appears in the
merged sibling Green93.green_93.variants.bskk_large.R1.H2.R1.
-/

namespace OMA.R_Green93_green_93_variants_bskk_large_R2_H2_R1

open Polynomial Finset
open scoped Classical
open OMA.R_Green93_green_93_variants_bskk_large_R2

/-- The low-degree integer-factor estimate. -/
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ M n : ℕ, 1 ≤ M → N ≤ n →
    (Real.log (M : ℝ)) ^ 3 ≤ n → (∀ Q R l : ℕ, Q * R = 210 → 1 < Q → l < R →
    (∑ k ∈ range Q, ‖(∑ j ∈ range (M + 1),
      (Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ)) ^ (k * R + l * Q)) ^ j) /
        ((M + 1 : ℕ) : ℂ)‖) / Real.sqrt Q ≤ 1 - (n : ℝ) ^ (-(1 / 10 : ℝ))) →
    let E := univ.filter fun a : Fin n → Fin (M + 1) =>
      (Green93.monicPoly fun i => (a i : ℕ)).coeff 0 ≠ 0
    let A := E.filter fun a => ∃ g : ℤ[X], g ∣ Green93.monicPoly (fun i => (a i : ℕ)) ∧
      0 < g.natDegree ∧ (g.natDegree : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ)
    (A.card : ℝ) ≤ (n : ℝ) ^ (-c) / 2 * E.card

/-- The four-prime simultaneous-degree estimate for the exact distribution
of the coefficient residues, conditioned on a nonzero constant digit. -/
def H2 : Prop := ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ M n : ℕ, 1 ≤ M → N ≤ n →
    (Real.log (M : ℝ)) ^ 3 ≤ n → (∀ Q R l : ℕ, Q * R = 210 → 1 < Q → l < R →
    (∑ k ∈ range Q, ‖(∑ j ∈ range (M + 1),
      (Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ)) ^ (k * R + l * Q)) ^ j) /
        ((M + 1 : ℕ) : ℂ)‖) / Real.sqrt Q ≤ 1 - (n : ℝ) ^ (-(1 / 10 : ℝ))) →
    let D : Fin n → Finset (Fin (M+1)) := fun i => univ.filter fun x : Fin (M+1) => i.val = 0 → x.val ≠ 0
    let w : (Fin n → ZMod 210) → ℕ := fun b => ∏ i, ((D i).filter fun x => (x.val : ZMod 210) = b i).card
    let S := univ.filter fun b : Fin n → ZMod 210 => ∃ d : ℕ,
      (n : ℝ) ^ (1 / 10 : ℝ) < d ∧ 2 * d ≤ n ∧
      ∀ p : ℕ, p.Prime → ∀ hp : p ∣ 210, ∃ g : (ZMod p)[X],
        g.Monic ∧ g.natDegree = d ∧ g ∣ X ^ n +
          ∑ i : Fin n, C (ZMod.castHom hp (ZMod p) (b i)) * X ^ (i : ℕ)
    ((∑ b ∈ S, w b : ℕ) : ℝ) ≤
      (n : ℝ) ^ (-c) / 2 * ((∑ b : Fin n → ZMod 210, w b : ℕ) : ℝ)

section Counting

/-- Exact pushforward of a product of finite digit sets through a coordinatewise map. -/
lemma count_residues {ι α β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (D : ι → Finset α) (r : α → β) (S : Finset (ι → β)) :
    ((Fintype.piFinset D).filter fun a => (fun i => r (a i)) ∈ S).card =
      ∑ b ∈ S, ∏ i, ((D i).filter fun x => r x = b i).card := by
  classical
  let A := (Fintype.piFinset D).filter fun a => (fun i => r (a i)) ∈ S
  have hmaps : ∀ a ∈ A, (fun i => r (a i)) ∈ S := fun _ h => (mem_filter.mp h).2
  calc A.card = ∑ b ∈ S, (A.filter fun a => (fun i => r (a i)) = b).card :=
      card_eq_sum_card_fiberwise hmaps
    _ = _ := by
      refine sum_congr rfl fun b hb => ?_
      have he : (A.filter fun a => (fun i => r (a i)) = b) =
          Fintype.piFinset (fun i => (D i).filter fun x => r x = b i) := by
        ext a
        simp only [A, mem_filter, Fintype.mem_piFinset]
        constructor
        · rintro ⟨⟨ha, _⟩, heq⟩ i
          exact ⟨ha i, congrFun heq i⟩
        · intro h
          have heq : (fun i => r (a i)) = b := funext fun i => (h i).2
          exact ⟨⟨fun i => (h i).1, heq ▸ hb⟩, heq⟩
      rw [he, Fintype.card_piFinset]

private lemma project_factor {M n : ℕ} (a : Fin n → Fin (M + 1)) (g : ℤ[X])
    (hdvd : g ∣ Green93.monicPoly (fun i => (a i : ℕ))) (p : ℕ) (hprime : p.Prime)
    (hp : p ∣ 210) : ∃ q : (ZMod p)[X], q.Monic ∧ q.natDegree = g.natDegree ∧
      q ∣ X ^ n + ∑ i : Fin n, C (ZMod.castHom hp (ZMod p) ((a i).val : ZMod 210)) * X ^ (i : ℕ) := by
  let _ : Fact p.Prime := ⟨hprime⟩
  let f := Green93.monicPoly (fun i => (a i : ℕ))
  have hf : f.Monic := (green93_monic_of_degree (fun i => (a i : ℕ))).monic
  obtain ⟨h, hmul⟩ := hdvd
  have hunit : g.leadingCoeff * h.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hmul]
    exact hf.leadingCoeff
  obtain ⟨g', hmon, hdeg, hdiv⟩ : ∃ g' : ℤ[X], g'.Monic ∧ g'.natDegree = g.natDegree ∧ g' ∣ f := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hunit with ⟨hg, _⟩ | ⟨hg, _⟩
    · exact ⟨g, hg, rfl, h, hmul⟩
    · refine ⟨-g, ?_, Polynomial.natDegree_neg g, -h, ?_⟩
      · show (-g).leadingCoeff = 1
        rw [Polynomial.leadingCoeff_neg, hg, neg_neg]
      · simpa only [neg_mul_neg] using hmul
  let φ := Int.castRingHom (ZMod p)
  refine ⟨g'.map φ, hmon.map _, (hmon.natDegree_map _).trans hdeg, ?_⟩
  have he : f.map φ = X ^ n + ∑ i : Fin n,
      C (ZMod.castHom hp (ZMod p) ((a i).val : ZMod 210)) * X ^ (i : ℕ) := by
    simp [f, φ, Green93.monicPoly, Polynomial.map_sum]
  rw [← he]
  exact map_dvd (Polynomial.mapRingHom φ) hdiv

end Counting

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Green93_green_93_variants_bskk_large_R2.H2 := by
  rintro ⟨c₁, hc₁, N₁, h₁⟩ ⟨c₂, hc₂, N₂, h₂⟩
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max 1 (max N₁ N₂), ?_⟩
  intro M n hM hn hlog hgap
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn0 : 0 < n := by omega
  have hn1' : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlow := h₁ M n hM (by omega) hlog hgap
  have hhigh := h₂ M n hM (by omega) hlog hgap
  let E := univ.filter fun a : Fin n → Fin (M + 1) =>
      (Green93.monicPoly fun i => (a i : ℕ)).coeff 0 ≠ 0
  let D : Fin n → Finset (Fin (M+1)) := fun i => univ.filter fun x : Fin (M+1) => i.val = 0 → x.val ≠ 0
  let w : (Fin n → ZMod 210) → ℕ := fun b => ∏ i, ((D i).filter fun x => (x.val : ZMod 210) = b i).card
  let S := univ.filter fun b : Fin n → ZMod 210 => ∃ d : ℕ,
      (n : ℝ) ^ (1 / 10 : ℝ) < d ∧ 2 * d ≤ n ∧
      ∀ p : ℕ, p.Prime → ∀ hp : p ∣ 210, ∃ g : (ZMod p)[X],
        g.Monic ∧ g.natDegree = d ∧ g ∣ X ^ n +
          ∑ i : Fin n, C (ZMod.castHom hp (ZMod p) (b i)) * X ^ (i : ℕ)
  let small := E.filter fun a => ∃ g : ℤ[X], g ∣ Green93.monicPoly (fun i => (a i : ℕ)) ∧
      0 < g.natDegree ∧ (g.natDegree : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ)
  let r (x : Fin (M + 1)) : ZMod 210 := x.val
  let res (a : Fin n → Fin (M+1)) := fun i => r (a i)
  have hEprod : E = Fintype.piFinset D := by
    ext a
    let z : Fin n := ⟨0, hn0⟩
    have hcoeff : (Green93.monicPoly fun i => (a i : ℕ)).coeff 0 = ((a z).val : ℤ) :=
      green93_coeff_below (fun i => (a i : ℕ)) z
    simp only [E, D, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, hcoeff,
      ne_eq, Nat.cast_eq_zero]
    constructor
    · intro h i hi
      have hiz : i = z := Fin.ext hi
      simpa only [hiz] using h
    · exact fun h => h z rfl
  let A := E.filter fun a => ∃ g : ℤ[X], g ∣ Green93.monicPoly (fun i => (a i : ℕ)) ∧
    0 < g.natDegree ∧ 2 * g.natDegree ≤ n
  let B := E.filter fun a => res a ∈ S
  have hsub : A ⊆ small ∪ B := by
    intro a ha
    obtain ⟨haE, g, hdvd, hpos, hhalf⟩ := mem_filter.mp ha
    by_cases hsmall : (g.natDegree : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ)
    · exact mem_union_left _ (mem_filter.mpr ⟨haE, g, hdvd, hpos, hsmall⟩)
    · apply mem_union_right
      refine mem_filter.mpr ⟨haE, mem_filter.mpr ⟨mem_univ _, g.natDegree,
        lt_of_not_ge hsmall, hhalf, ?_⟩⟩
      exact project_factor a g hdvd
  have hbcount : B.card = ∑ b ∈ S, w b := by
    change (E.filter fun a => res a ∈ S).card = _
    rw [hEprod]
    simpa only [res, w, r] using (count_residues D r S)
  have hetotal : E.card = ∑ b : Fin n → ZMod 210, w b := by
    rw [hEprod]
    simpa only [w, r, mem_univ, filter_true] using (count_residues D r (univ : Finset (Fin n → ZMod 210)))
  change ((∑ b ∈ S, w b : ℕ) : ℝ) ≤
    (n : ℝ) ^ (-c₂) / 2 * ((∑ b : Fin n → ZMod 210, w b : ℕ) : ℝ) at hhigh
  rw [← hbcount, ← hetotal] at hhigh
  change (A.card : ℝ) ≤ (n : ℝ) ^ (-min c₁ c₂) * E.card
  have hsum : (A.card : ℝ) ≤ small.card + (B.card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le small B)
  have hE : (0 : ℝ) ≤ E.card := by positivity
  have hscale (c : ℝ) (hc : min c₁ c₂ ≤ c) :
      (n : ℝ) ^ (-c) / 2 * E.card ≤ (n : ℝ) ^ (-min c₁ c₂) / 2 * E.card :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hn1' (neg_le_neg hc)) (by norm_num)) hE
  change (small.card : ℝ) ≤ (n : ℝ) ^ (-c₁) / 2 * E.card at hlow
  linarith [hscale c₁ (min_le_left _ _), hscale c₂ (min_le_right _ _)]

end OMA.R_Green93_green_93_variants_bskk_large_R2_H2_R1
