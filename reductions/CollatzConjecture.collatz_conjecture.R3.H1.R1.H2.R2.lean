import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R1
import Mathlib

-- Reduction CollatzConjecture.collatz_conjecture.R3.H1.R1.H2.R2 of step CollatzConjecture.collatz_conjecture.R3.H1.R1.H2
-- Credit: @gmarisi
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# 2-adic Syracuse fiber reduction (`u % 6 ∈ {1, 5}`) and Korec `n^(4/5)` split

Starting from `R3.H1.R1.H2` (upper natural density `0` of odd `m >= 50000` failing to reach `1`),
`main` proves directly inside Lean:

1. **Unconditional elimination of all multiples of `3` (`m % 6 = 3`)**: for every odd `m`, writing
   `3 * m + 1 = 2 ^ v * u` (`v >= 1`, `u` odd) gives `collatzStep^[v + 1] m = u` and `u % 6 ∈ {1, 5}`.
   Each fixed valuation fiber `v < V` (`V = 288 * d`) maps injectively into `[0, 3 * Y / 2 ^ v + 1)`,
   while the high-valuation tail `2 ^ V ∣ 3 * m + 1` has size at most `3 * Y / 2 ^ V + 1`.
2. **Exact integer dyadic division bound**: `∑ v ∈ Ico 1 (k + 1), a / 2 ^ v ≤ a` in pure `ℕ`,
   combined with unconditional absorption of the finite range `u < 100000` into `M`.
3. **Korec (1994) power-law contraction split on `u >= 100000`, `u % 6 ∈ {1, 5}`**:
   - `H1` (**Korec 1994, provable unconditionally**): odd `u >= 100000` prime to `3` whose orbit
     never drops strictly below `u^(4/5)` (`u ^ 4 ≤ (collatzStep^[i] u) ^ 5`) have density `0`.
   - `H2` (**sharpened post-Korec open core**): odd `u >= 100000` prime to `3` whose orbit drops
     strictly below `u^(4/5)` yet still fails to reach `1` have density `0`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R2

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1
open Classical

/-- Korec (1994) power-law contraction on `u >= 100000`, `u % 6 ∈ {1, 5}`: integers whose orbit
never drops strictly below `u^(4/5)` have natural density `0`. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ M : ℕ, ∀ Z : ℕ, M ≤ Z →
    d * ((Finset.range Z).filter (fun u =>
      100000 ≤ u ∧ (u % 6 = 1 ∨ u % 6 = 5) ∧
      ∀ i : ℕ, u ^ 4 ≤ (collatzStep^[i] u) ^ 5)).card ≤ Z

/-- Sharpened post-Korec open core on `u >= 100000`, `u % 6 ∈ {1, 5}`: integers whose orbit drops
strictly below `u^(4/5)` yet still fails to reach `1` have natural density `0`. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ M : ℕ, ∀ Z : ℕ, M ≤ Z →
    d * ((Finset.range Z).filter (fun u =>
      100000 ≤ u ∧ (u % 6 = 1 ∨ u % 6 = 5) ∧
      (∃ i : ℕ, (collatzStep^[i] u) ^ 5 < u ^ 4) ∧
      ¬ ∃ t : ℕ, collatzStep^[t] u = 1)).card ≤ Z

lemma sum_div_pow_two_le (k : ℕ) :
    ∀ a : ℕ, ∑ v ∈ Finset.Ico 1 (k + 1), a / 2 ^ v ≤ a := by
  induction k with
  | zero =>
    intro a
    simp
  | succ k ih =>
    intro a
    have hsplit : Finset.Ico 1 (k + 2) = insert 1 (Finset.Ico 2 (k + 2)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hshift :
        ∑ v ∈ Finset.Ico 2 (k + 2), a / 2 ^ v =
        ∑ v ∈ Finset.Ico 1 (k + 1), (a / 2) / 2 ^ v := by
      refine Finset.sum_bij (fun v _ => v - 1) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_Ico] at hv ⊢
        omega
      · intro v₁ hv₁ v₂ hv₂ heq
        simp only [Finset.mem_Ico] at hv₁ hv₂
        omega
      · intro w hw
        simp only [Finset.mem_Ico] at hw
        exact ⟨w + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro v hv
        simp only [Finset.mem_Ico] at hv
        have hv1 : v = (v - 1) + 1 := by omega
        conv_lhs => rw [hv1, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hshift]
    have hih := ih (a / 2)
    omega

lemma collatz_syracuse_step {m v u : ℕ} (hm : m % 2 = 1) (heq : 3 * m + 1 = 2 ^ v * u) :
    collatzStep^[v + 1] m = u := by
  rw [Function.iterate_succ_apply]
  have hodd : ¬ Even m := by
    rw [Nat.even_iff]
    omega
  have hstep : collatzStep m = 3 * m + 1 := by simp [collatzStep, hodd]
  rw [hstep, heq]
  exact collatz_two_pow_mul u v

lemma card_tail_le (Y V : ℕ) :
    ((Finset.range Y).filter (fun m => 2 ^ V ∣ 3 * m + 1)).card ≤ 3 * Y / 2 ^ V + 1 := by
  let T := (Finset.range Y).filter (fun m => 2 ^ V ∣ 3 * m + 1)
  have hinj : Set.InjOn (fun m => (3 * m + 1) / 2 ^ V) (T : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 := (Finset.mem_filter.mp hm₁).2
    have h2 := (Finset.mem_filter.mp hm₂).2
    have hm1 : 2 ^ V * ((3 * m₁ + 1) / 2 ^ V) = 3 * m₁ + 1 := Nat.mul_div_cancel' h1
    have hm2 : 2 ^ V * ((3 * m₂ + 1) / 2 ^ V) = 3 * m₂ + 1 := Nat.mul_div_cancel' h2
    dsimp only at heq
    rw [heq] at hm1
    omega
  have hmaps : T.image (fun m => (3 * m + 1) / 2 ^ V) ⊆ Finset.range (3 * Y / 2 ^ V + 1) := by
    intro q hq
    obtain ⟨m, hmT, rfl⟩ := Finset.mem_image.mp hq
    have hmY : m < Y := Finset.mem_range.mp (Finset.mem_filter.mp hmT).1
    have hlt : 3 * m + 1 ≤ 3 * Y := by omega
    have hdiv : (3 * m + 1) / 2 ^ V ≤ 3 * Y / 2 ^ V := Nat.div_le_div_right hlt
    exact Finset.mem_range.mpr (by omega)
  calc T.card
      = (T.image (fun m => (3 * m + 1) / 2 ^ V)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (3 * Y / 2 ^ V + 1)).card := Finset.card_le_card hmaps
    _ = 3 * Y / 2 ^ V + 1 := Finset.card_range _

lemma card_fiber_le (Y v : ℕ) :
    ((Finset.range Y).filter (fun m =>
      m % 2 = 1 ∧ (¬ ∃ t : ℕ, collatzStep^[t] m = 1) ∧
      ∃ u : ℕ, 3 * m + 1 = 2 ^ v * u ∧ u % 2 = 1)).card ≤
    ((Finset.range (3 * Y / 2 ^ v + 1)).filter (fun u =>
      (u % 6 = 1 ∨ u % 6 = 5) ∧ ¬ ∃ t : ℕ, collatzStep^[t] u = 1)).card := by
  let F := (Finset.range Y).filter (fun m =>
    m % 2 = 1 ∧ (¬ ∃ t : ℕ, collatzStep^[t] m = 1) ∧
    ∃ u : ℕ, 3 * m + 1 = 2 ^ v * u ∧ u % 2 = 1)
  let G := (Finset.range (3 * Y / 2 ^ v + 1)).filter (fun u =>
    (u % 6 = 1 ∨ u % 6 = 5) ∧ ¬ ∃ t : ℕ, collatzStep^[t] u = 1)
  have hinj : Set.InjOn (fun m => (3 * m + 1) / 2 ^ v) (F : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    obtain ⟨_, _, _, u₁, hu₁, _⟩ := Finset.mem_filter.mp hm₁
    obtain ⟨_, _, _, u₂, hu₂, _⟩ := Finset.mem_filter.mp hm₂
    have h1 : (3 * m₁ + 1) / 2 ^ v = u₁ := by
      rw [hu₁, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))]
    have h2 : (3 * m₂ + 1) / 2 ^ v = u₂ := by
      rw [hu₂, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))]
    dsimp only at heq
    have hu : u₁ = u₂ := by omega
    rw [hu] at hu₁
    omega
  have hmaps : F.image (fun m => (3 * m + 1) / 2 ^ v) ⊆ G := by
    intro q hq
    obtain ⟨m, hmF, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hmY, hmod, hnbad, u, hu, huodd⟩ := Finset.mem_filter.mp hmF
    have hq_eq : (3 * m + 1) / 2 ^ v = u := by
      rw [hu, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))]
    rw [hq_eq]
    have hm_lt : m < Y := Finset.mem_range.mp hmY
    have hu_lt : u < 3 * Y / 2 ^ v + 1 := by
      have hle : 2 ^ v * u ≤ 3 * Y := by omega
      have hdiv : u ≤ 3 * Y / 2 ^ v := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr
        (by rw [mul_comm]; exact hle)
      omega
    have hu3 : ¬ 3 ∣ u := by
      intro h3
      obtain ⟨r, hr⟩ := h3
      have : 3 ∣ 3 * m + 1 := ⟨2 ^ v * r, by rw [hu, hr]; ring⟩
      omega
    have hu6 : u % 6 = 1 ∨ u % 6 = 5 := by omega
    have hubad : ¬ ∃ t : ℕ, collatzStep^[t] u = 1 := by
      rintro ⟨t, ht⟩
      apply hnbad
      refine ⟨t + (v + 1), ?_⟩
      rw [Function.iterate_add_apply, collatz_syracuse_step hmod hu, ht]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, hu6, hubad⟩
  calc F.card
      = (F.image (fun m => (3 * m + 1) / 2 ^ v)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ G.card := Finset.card_le_card hmaps

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1.H2 := by
  intro h1 h2 d hd
  obtain ⟨M1, hM1⟩ := h1 (144 * d) (by omega)
  obtain ⟨M2, hM2⟩ := h2 (144 * d) (by omega)
  let M0 := max (max M1 M2) (144 * d * 100000)
  let V := 288 * d
  have hVpos : 1 ≤ V := by dsimp [V]; omega
  have hVpow : 288 * d ≤ 2 ^ V := le_of_lt (nat_lt_two_pow V)
  refine ⟨max (2 ^ V * M0) (48 * d + V), ?_⟩
  intro Y hY
  have hYM0 : 2 ^ V * M0 ≤ Y := le_trans (le_max_left _ _) hY
  have hYlin : 48 * d + V ≤ Y := le_trans (le_max_right _ _) hY
  have hBad15 : ∀ Z : ℕ, M0 ≤ Z →
      48 * d * ((Finset.range Z).filter (fun u =>
        (u % 6 = 1 ∨ u % 6 = 5) ∧ ¬ ∃ t : ℕ, collatzStep^[t] u = 1)).card ≤ Z := by
    intro Z hZ
    have hZM1 : M1 ≤ Z := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hZ
    have hZM2 : M2 ≤ Z := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hZ
    have hZfin : 144 * d * 100000 ≤ Z := le_trans (le_max_right _ _) hZ
    let U := (Finset.range Z).filter (fun u =>
      (u % 6 = 1 ∨ u % 6 = 5) ∧ ¬ ∃ t : ℕ, collatzStep^[t] u = 1)
    let Usmall := (Finset.range Z).filter (fun u => u < 100000)
    let UA := (Finset.range Z).filter (fun u =>
      100000 ≤ u ∧ (u % 6 = 1 ∨ u % 6 = 5) ∧ ∀ i : ℕ, u ^ 4 ≤ (collatzStep^[i] u) ^ 5)
    let UB := (Finset.range Z).filter (fun u =>
      100000 ≤ u ∧ (u % 6 = 1 ∨ u % 6 = 5) ∧
      (∃ i : ℕ, (collatzStep^[i] u) ^ 5 < u ^ 4) ∧ ¬ ∃ t : ℕ, collatzStep^[t] u = 1)
    have hsub : U ⊆ (Usmall ∪ UA) ∪ UB := by
      intro u hu
      obtain ⟨huZ, hu6, hubad⟩ := Finset.mem_filter.mp hu
      by_cases hlt : u < 100000
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huZ, hlt⟩))
      · have hge : 100000 ≤ u := by omega
        by_cases hdrop : ∃ i : ℕ, (collatzStep^[i] u) ^ 5 < u ^ 4
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huZ, hge, hu6, hdrop, hubad⟩)
        · refine Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨huZ, hge, hu6, ?_⟩))
          intro i
          by_contra hlti
          exact hdrop ⟨i, by omega⟩
    have hcard_u : U.card ≤ Usmall.card + UA.card + UB.card := by
      calc U.card
          ≤ ((Usmall ∪ UA) ∪ UB).card := Finset.card_le_card hsub
        _ ≤ (Usmall ∪ UA).card + UB.card := Finset.card_union_le _ _
        _ ≤ Usmall.card + UA.card + UB.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hsmall_le : Usmall.card ≤ 100000 := by
      have hsub1 : Usmall ⊆ Finset.range 100000 := by
        intro u hu
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
      exact (Finset.card_le_card hsub1).trans_eq (Finset.card_range 100000)
    have hA_le := hM1 Z hZM1
    have hB_le := hM2 Z hZM2
    have h144_small : 144 * d * Usmall.card ≤ Z :=
      le_trans (Nat.mul_le_mul_left _ hsmall_le) hZfin
    have h144_tot : 144 * d * U.card ≤ 3 * Z := by
      have hmul := Nat.mul_le_mul_left (144 * d) hcard_u
      rw [mul_add, mul_add] at hmul
      change 144 * d * UA.card ≤ Z at hA_le
      change 144 * d * UB.card ≤ Z at hB_le
      omega
    have hrew : 144 * d * U.card = 3 * (48 * d * U.card) := by ring
    change 48 * d * U.card ≤ Z
    omega
  let S := (Finset.range Y).filter (fun m =>
    50000 ≤ m ∧ m % 2 = 1 ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
  let Tail := (Finset.range Y).filter (fun m => 2 ^ V ∣ 3 * m + 1)
  let Fib (v : ℕ) := (Finset.range Y).filter (fun m =>
    m % 2 = 1 ∧ (¬ ∃ t : ℕ, collatzStep^[t] m = 1) ∧
    ∃ u : ℕ, 3 * m + 1 = 2 ^ v * u ∧ u % 2 = 1)
  have hcov : S ⊆ Tail ∪ (Finset.Ico 1 V).biUnion Fib := by
    intro m hm
    obtain ⟨hmY, _, hmod, hnbad⟩ := Finset.mem_filter.mp hm
    obtain ⟨v, u, heq, huodd⟩ := exists_two_pow_mul_odd (3 * m + 1) (by omega)
    have hv1 : 1 ≤ v := by
      by_contra h0
      have hv0 : v = 0 := by omega
      subst hv0
      simp only [pow_zero, one_mul] at heq
      omega
    by_cases hvV : v < V
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_Ico.mpr ⟨hv1, hvV⟩, ?_⟩)
      exact Finset.mem_filter.mpr ⟨hmY, hmod, hnbad, u, heq, huodd⟩
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmY, ?_⟩)
      have hpow_dvd : 2 ^ V ∣ 2 ^ v := Nat.pow_dvd_pow 2 (by omega)
      rw [heq]
      exact dvd_mul_of_dvd_left hpow_dvd u
  have hcard_S : S.card ≤ Tail.card + ∑ v ∈ Finset.Ico 1 V, (Fib v).card := by
    calc S.card
        ≤ (Tail ∪ (Finset.Ico 1 V).biUnion Fib).card := Finset.card_le_card hcov
      _ ≤ Tail.card + ((Finset.Ico 1 V).biUnion Fib).card := Finset.card_union_le _ _
      _ ≤ Tail.card + ∑ v ∈ Finset.Ico 1 V, (Fib v).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
  have htail_bound : 48 * d * Tail.card ≤ Y + 48 * d := by
    have ht1 : Tail.card ≤ 3 * Y / 2 ^ V + 1 := card_tail_le Y V
    have hmul_div : 2 ^ V * (3 * Y / 2 ^ V) ≤ 3 * Y := Nat.mul_div_le (3 * Y) (2 ^ V)
    have h288 : 288 * d * (3 * Y / 2 ^ V) ≤ 3 * Y :=
      le_trans (Nat.mul_le_mul_right _ hVpow) hmul_div
    have h48 : 48 * d * (3 * Y / 2 ^ V) ≤ Y := by
      have hrew : 288 * d * (3 * Y / 2 ^ V) = 6 * (48 * d * (3 * Y / 2 ^ V)) := by ring
      omega
    have h48t : 48 * d * Tail.card ≤ 48 * d * (3 * Y / 2 ^ V + 1) :=
      Nat.mul_le_mul_left _ ht1
    rw [mul_add, mul_one] at h48t
    omega
  have hfib_term : ∀ v ∈ Finset.Ico 1 V, 48 * d * (Fib v).card ≤ 3 * Y / 2 ^ v + 1 := by
    intro v hv
    have hvlt : v < V := (Finset.mem_Ico.mp hv).2
    have hpow_le : 2 ^ v ≤ 2 ^ V := Nat.pow_le_pow_right (by decide) hvlt.le
    have hZM0 : M0 ≤ 3 * Y / 2 ^ v + 1 := by
      have hmul : 2 ^ v * M0 ≤ 3 * Y := by
        calc 2 ^ v * M0 ≤ 2 ^ V * M0 := Nat.mul_le_mul_right M0 hpow_le
          _ ≤ Y := hYM0
          _ ≤ 3 * Y := by omega
      have hdiv : M0 ≤ 3 * Y / 2 ^ v :=
        (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr (by rw [mul_comm]; exact hmul)
      omega
    exact le_trans (Nat.mul_le_mul_left (48 * d) (card_fiber_le Y v)) (hBad15 _ hZM0)
  have hfib_sum : 48 * d * ∑ v ∈ Finset.Ico 1 V, (Fib v).card ≤ 3 * Y + V := by
    rw [Finset.mul_sum]
    calc ∑ v ∈ Finset.Ico 1 V, 48 * d * (Fib v).card
        ≤ ∑ v ∈ Finset.Ico 1 V, (3 * Y / 2 ^ v + 1) := Finset.sum_le_sum hfib_term
      _ = (∑ v ∈ Finset.Ico 1 V, 3 * Y / 2 ^ v) + (Finset.Ico 1 V).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ 3 * Y + V := by
          have hsubV : V = (V - 1) + 1 := by omega
          have hdivsum : ∑ v ∈ Finset.Ico 1 V, 3 * Y / 2 ^ v ≤ 3 * Y := by
            rw [hsubV]
            exact sum_div_pow_two_le (V - 1) (3 * Y)
          have hcardIco : (Finset.Ico 1 V).card ≤ V := by
            rw [Nat.card_Ico]
            omega
          omega
  have h48S : 48 * d * S.card ≤ 12 * Y := by
    have hmul := Nat.mul_le_mul_left (48 * d) hcard_S
    rw [mul_add] at hmul
    omega
  have hrewS : 48 * d * S.card = 12 * (4 * d * S.card) := by ring
  change 4 * d * S.card ≤ Y
  omega

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R2
