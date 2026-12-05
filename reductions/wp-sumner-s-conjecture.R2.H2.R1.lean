import OMAReductions.R_wp_sumner_s_conjecture_R2
import Mathlib

/-!
Sumner's Universal Tournament Conjecture (`OMA.R_wp_sumner_s_conjecture_R2.H2`):
`n = 2` vacuity, complete resolution for all in-stars across `2 ≤ n`, and Havet–Thomassé oriented-path split.

-- Credit: @Dugongue, @dogaozden

Proves `OMA.R_wp_sumner_s_conjecture_R2.H2` unconditionally for:
1. `n = 2` (every oriented tree on `Fin 2` is an out-star), and
2. all in-stars (`∃ c : Fin n, ∀ x y, O x y → y = c`) across all `2 ≤ n` (double-counting arcs in a
   `(2n - 2)`-tournament yields a vertex `v₀` of in-degree `≥ n - 1`, embedding `c ↦ v₀` and the `n - 1`
   leaves into `N⁻(v₀)`),
and splits remaining `3 ≤ n` non-out-star, non-in-star oriented trees into Havet–Thomassé's oriented-paths
theorem (`H1`, maximum undirected degree `≤ 2`) and branched oriented trees (`H2`, maximum undirected degree `≥ 3`).
-/

namespace OMA.R_wp_sumner_s_conjecture_R2_H2_R1

open OMA.S_wp_sumner_s_conjecture

-- Credit: @Dugongue, @dogaozden
private lemma n2_vacuous (O : Fin 2 → Fin 2 → Prop) (hO : IsOrientedTree O)
    (hnout : ¬ ∃ c : Fin 2, ∀ x y : Fin 2, O x y → x = c) : False := by
  classical
  let u₀ : Fin 2 := ⟨0, by decide⟩
  let u₁ : Fin 2 := ⟨1, by decide⟩
  by_cases h01 : O u₀ u₁
  · apply hnout
    refine ⟨u₀, ?_⟩
    intro x y hxy
    fin_cases x <;> fin_cases y
    · exact absurd hxy (hO.1 u₀)
    · rfl
    · exact absurd hxy (hO.2.1 u₀ u₁ h01)
    · exact absurd hxy (hO.1 u₁)
  · by_cases h10 : O u₁ u₀
    · apply hnout
      refine ⟨u₁, ?_⟩
      intro x y hxy
      fin_cases x <;> fin_cases y
      · exact absurd hxy (hO.1 u₀)
      · exact absurd hxy h01
      · rfl
      · exact absurd hxy (hO.1 u₁)
    · apply hnout
      refine ⟨u₀, ?_⟩
      intro x y hxy
      fin_cases x <;> fin_cases y
      · exact absurd hxy (hO.1 u₀)
      · exact absurd hxy h01
      · exact absurd hxy h10
      · exact absurd hxy (hO.1 u₁)

private lemma in_star_case (n : ℕ) (hn : 2 ≤ n)
    (T : Fin (2 * n - 2) → Fin (2 * n - 2) → Prop) (hT : IsTournament T)
    (O : Fin n → Fin n → Prop) (hO : IsOrientedTree O)
    (hstar : ∃ c : Fin n, ∀ x y, O x y → y = c) :
    ∃ f : Fin n → Fin (2 * n - 2), Function.Injective f ∧ ∀ x y, O x y → T (f x) (f y) := by
  classical
  obtain ⟨c, hc⟩ := hstar
  obtain ⟨hirr, htot, hasym⟩ := hT
  have hdeg : ∀ v : Fin (2 * n - 2),
      (Finset.univ.filter (fun w => T v w)).card +
        (Finset.univ.filter (fun w => T w v)).card = 2 * n - 2 - 1 := by
    intro v
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ w : Fin (2 * n - 2),
        ((if T v w then 1 else 0) + (if T w v then 1 else 0) : ℕ) = if w = v then 0 else 1 := by
      intro w
      by_cases hw : w = v
      · subst hw
        simp [hirr]
      · rcases htot v w (Ne.symm hw) with h | h
        · simp [h, hasym _ _ h, hw]
        · simp [h, hasym _ _ h, hw]
    rw [Finset.sum_congr rfl (fun w _ => h1 w)]
    simp [Finset.sum_ite, Finset.filter_ne']
  have hswap : ∑ v : Fin (2 * n - 2), (Finset.univ.filter (fun w => T v w)).card =
      ∑ v : Fin (2 * n - 2), (Finset.univ.filter (fun w => T w v)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have htotal : 2 * ∑ v : Fin (2 * n - 2), (Finset.univ.filter (fun w => T w v)).card =
      (2 * n - 2) * (2 * n - 2 - 1) := by
    have hsum_deg := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (2 * n - 2)))) rfl
      (fun v _ => hdeg v)
    rw [Finset.sum_add_distrib, hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum_deg
    omega
  obtain ⟨v, hv⟩ : ∃ v : Fin (2 * n - 2),
      n - 1 ≤ (Finset.univ.filter (fun w => T w v)).card := by
    by_contra hno
    have hle : ∑ v : Fin (2 * n - 2), (Finset.univ.filter (fun w => T w v)).card ≤
        ∑ _v : Fin (2 * n - 2), (n - 2) :=
      Finset.sum_le_sum (fun v _ => by
        have hv_lt : (Finset.univ.filter (fun w => T w v)).card < n - 1 :=
          Nat.lt_of_not_ge (fun hge => hno ⟨v, hge⟩)
        omega)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    have hm : 0 < 2 * n - 2 := by omega
    have h3 : (2 * n - 2) * (2 * n - 2 - 1) ≤ (2 * n - 2) * (2 * (n - 2)) := by
      rw [← htotal]
      nlinarith [hle]
    have hcancel := Nat.le_of_mul_le_mul_left h3 hm
    omega
  have hmem : ∀ z : {x : Fin n // x ≠ c}, ∀ e : {x : Fin n // x ≠ c} ↪
      (Finset.univ.filter (fun w => T w v)), T (e z) v := by
    intro z e
    have hz := (e z).2
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hz
  have hc1 : Fintype.card {x : Fin n // x ≠ c} = n - 1 := by
    simp [Fintype.card_subtype, Finset.filter_ne']
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := {x : Fin n // x ≠ c}) (β := (Finset.univ.filter (fun w => T w v)))
    (by rw [hc1, Fintype.card_coe]; exact hv)
  refine ⟨fun x => if h : x = c then v else (e ⟨x, h⟩ : Fin (2 * n - 2)), ?_, ?_⟩
  · intro x y hxy
    dsimp only at hxy
    by_cases hx : x = c <;> by_cases hy : y = c
    · rw [hx, hy]
    · rw [dif_pos hx, dif_neg hy] at hxy
      have hy_in := hmem ⟨y, hy⟩ e
      rw [← hxy] at hy_in
      exact absurd hy_in (hirr v)
    · rw [dif_neg hx, dif_pos hy] at hxy
      have hx_in := hmem ⟨x, hx⟩ e
      rw [hxy] at hx_in
      exact absurd hx_in (hirr v)
    · rw [dif_neg hx, dif_neg hy] at hxy
      exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
  · intro x y hxy
    have hyc : y = c := hc x y hxy
    have hxc : x ≠ c := by
      intro hxc'
      rw [hxc', hyc] at hxy
      exact hO.1 c hxy
    dsimp only
    rw [dif_neg hxc, dif_pos hyc]
    exact hmem ⟨x, hxc⟩ e

/-- Havet–Thomassé (2000): every `(2n - 2)`-vertex tournament contains every `n`-vertex oriented path (`3 ≤ n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ (T : Fin (2 * n - 2) → Fin (2 * n - 2) → Prop), IsTournament T →
    ∀ (O : Fin n → Fin n → Prop), IsOrientedTree O →
    (¬ ∃ c : Fin n, ∀ x y, O x y → x = c) →
    (¬ ∃ c : Fin n, ∀ x y, O x y → y = c) →
    (∀ x y₁ y₂ y₃ : Fin n,
      (O x y₁ ∨ O y₁ x) → (O x y₂ ∨ O y₂ x) → (O x y₃ ∨ O y₃ x) →
      y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃) →
    ∃ f : Fin n → Fin (2 * n - 2), Function.Injective f ∧ ∀ x y, O x y → T (f x) (f y)

/-- Sumner's conjecture for `n`-vertex branched non-star oriented trees (`3 ≤ n`, maximum undirected degree `≥ 3`). -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∀ (T : Fin (2 * n - 2) → Fin (2 * n - 2) → Prop), IsTournament T →
    ∀ (O : Fin n → Fin n → Prop), IsOrientedTree O →
    (¬ ∃ c : Fin n, ∀ x y, O x y → x = c) →
    (¬ ∃ c : Fin n, ∀ x y, O x y → y = c) →
    (¬ ∀ x y₁ y₂ y₃ : Fin n,
      (O x y₁ ∨ O y₁ x) → (O x y₂ ∨ O y₂ x) → (O x y₃ ∨ O y₃ x) →
      y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃) →
    ∃ f : Fin n → Fin (2 * n - 2), Function.Injective f ∧ ∀ x y, O x y → T (f x) (f y)

theorem main : H1 → H2 → OMA.R_wp_sumner_s_conjecture_R2.H2 := by
  intro h1 h2 n hn T hT O hO hnout
  by_cases hn2 : n = 2
  · subst hn2
    exact False.elim (n2_vacuous O hO hnout)
  · have hn3 : 3 ≤ n := by omega
    by_cases hinstar : ∃ c : Fin n, ∀ x y, O x y → y = c
    · exact in_star_case n hn T hT O hO hinstar
    · by_cases hpath : ∀ x y₁ y₂ y₃ : Fin n,
          (O x y₁ ∨ O y₁ x) → (O x y₂ ∨ O y₂ x) → (O x y₃ ∨ O y₃ x) →
          y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃
      · exact h1 n hn3 T hT O hO hnout hinstar hpath
      · exact h2 n hn3 T hT O hO hnout hinstar hpath

end OMA.R_wp_sumner_s_conjecture_R2_H2_R1
