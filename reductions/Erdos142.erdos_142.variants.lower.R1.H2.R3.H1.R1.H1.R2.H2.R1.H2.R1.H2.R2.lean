import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R1.H2.R1.H2.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R1.H2.R1.H2
-- Credit: @drdedge

/-!
# Ternary three-block reduction for dyadic k-AP-free (k >= 6) density bound

Reduces the dyadic `k`-AP-free bound `r k (2 ^ m)` (`k >= 6`) (`m >= 1`) (`OMA.R_...R1_H2_R1.H2`)
to the ternary-scale bound on `r k (3 ^ n)` for `k >= 6` (`n >= 1`) (`H2`), paired with a proved
three-block interval submultiplicativity theorem `N <= 3 * M -> r k N <= 3 * r k M` (`H1`)
and explicit `N = 2` vs `3 <= N` base-change bridge.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H2_R2

open Erdos142 Real

/-- Three-block interval submultiplicativity of `r k` for `k >= 2`. -/
def H1 : Prop :=
  ∀ k M N : ℕ, 2 ≤ k → N ≤ 3 * M → r k N ≤ 3 * r k M

/-- Ternary-scale stretched-exponential bound on `r k (3 ^ n)` for `k >= 6` for `n >= 1` with reciprocal-integer exponent. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ (C c : ℝ) (D : ℕ), 0 < C ∧ 0 < c ∧ 0 < D ∧
    ∀ n : ℕ, 1 ≤ n →
      (r k (3 ^ n) : ℝ) ≤ C * ((3 ^ n : ℕ) : ℝ) * Real.exp (-c * (n : ℝ) ^ (1 / (D : ℝ)))

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he⟩

theorem prove_H1 : H1 := by
  intro k M N hk hN
  obtain ⟨S, hS, hSfree, hScard⟩ := exists_maximizer (k := k) (by omega) N
  let S₁ := S.filter (fun x => x ≤ M)
  let S₂ := S.filter (fun x => M < x ∧ x ≤ 2 * M)
  let S₃ := S.filter (fun x => 2 * M < x)
  have h12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have h13 : Disjoint S₁ S₃ := Finset.disjoint_filter.mpr fun _ _ h1 h3 => by omega
  have h23 : Disjoint S₂ S₃ := Finset.disjoint_filter.mpr fun _ _ h2 h3 => by omega
  have hpart : (S₁ ∪ S₂) ∪ S₃ = S := by
    ext x
    simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hx
      by_cases h1 : x ≤ M
      · left; left; exact ⟨hx, h1⟩
      · by_cases h2 : x ≤ 2 * M
        · left; right; exact ⟨hx, by omega, h2⟩
        · right; exact ⟨hx, by omega⟩
  have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_union_left.mpr ⟨h13, h23⟩
  have hsum : S₁.card + S₂.card + S₃.card = S.card := by
    rw [← Finset.card_union_of_disjoint h12, ← Finset.card_union_of_disjoint hdisj123, hpart]
  have hB₁_sub : S₁ ⊆ Finset.Icc 1 M := by
    intro x hx
    have hxS := Finset.filter_subset _ _ hx
    have hxM := (Finset.mem_filter.mp hx).2
    have hxI := Finset.mem_Icc.mp (hS hxS)
    exact Finset.mem_Icc.mpr ⟨hxI.1, hxM⟩
  have hB₁_free : (S₁ : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega : 1 < k)]
    rintro ⟨a, d, hd, hmem⟩
    exact (apFree_iff (by omega : 1 < k)).mp hSfree ⟨a, d, hd, fun i hi =>
      Finset.filter_subset _ _ (hmem i hi)⟩
  let B₂ := S₂.image (fun x => x - M)
  have hinj2 : Set.InjOn (fun x => x - M) (S₂ : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, S₂, Finset.mem_filter] at hx hy
    dsimp only at hxy
    omega
  have hB₂_card : B₂.card = S₂.card := Finset.card_image_of_injOn hinj2
  have hB₂_sub : B₂ ⊆ Finset.Icc 1 M := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxM := (Finset.mem_filter.mp hx).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hB₂_free : (B₂ : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega : 1 < k)]
    rintro ⟨a, d, hd, hmem⟩
    apply (apFree_iff (by omega : 1 < k)).mp hSfree
    refine ⟨a + M, d, hd, fun i hi => ?_⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp (hmem i hi)) with ⟨x, hx, hsub⟩
    have hxS := (Finset.mem_filter.mp hx).1
    have hxM := (Finset.mem_filter.mp hx).2
    have heq : a + M + i * d = x := by omega
    rwa [heq]
  let B₃ := S₃.image (fun x => x - 2 * M)
  have hinj3 : Set.InjOn (fun x => x - 2 * M) (S₃ : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, S₃, Finset.mem_filter] at hx hy
    dsimp only at hxy
    omega
  have hB₃_card : B₃.card = S₃.card := Finset.card_image_of_injOn hinj3
  have hB₃_sub : B₃ ⊆ Finset.Icc 1 M := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxS := (Finset.mem_filter.mp hx).1
    have hxM := (Finset.mem_filter.mp hx).2
    have hxI := Finset.mem_Icc.mp (hS hxS)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hB₃_free : (B₃ : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega : 1 < k)]
    rintro ⟨a, d, hd, hmem⟩
    apply (apFree_iff (by omega : 1 < k)).mp hSfree
    refine ⟨a + 2 * M, d, hd, fun i hi => ?_⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp (hmem i hi)) with ⟨x, hx, hsub⟩
    have hxS := (Finset.mem_filter.mp hx).1
    have hxM := (Finset.mem_filter.mp hx).2
    have heq : a + 2 * M + i * d = x := by omega
    rwa [heq]
  have h1_le : S₁.card ≤ r k M := card_le_r hB₁_sub hB₁_free
  have h2_le : B₂.card ≤ r k M := card_le_r hB₂_sub hB₂_free
  have h3_le : B₃.card ≤ r k M := card_le_r hB₃_sub hB₃_free
  omega

lemma dyadic_of_ternary (k : ℕ) (hk : 2 ≤ k) (h1 : H1)
    (ht : ∃ (C c : ℝ) (D : ℕ), 0 < C ∧ 0 < c ∧ 0 < D ∧
      ∀ n : ℕ, 1 ≤ n →
        (r k (3 ^ n) : ℝ) ≤ C * ((3 ^ n : ℕ) : ℝ) * Real.exp (-c * (n : ℝ) ^ (1 / (D : ℝ)))) :
    ∃ (C c : ℝ) (D : ℕ), 0 < C ∧ 0 < c ∧ 0 < D ∧
      ∀ m : ℕ, 1 ≤ m →
        (r k (2 ^ m) : ℝ) ≤ C * ((2 ^ m : ℕ) : ℝ) * Real.exp (-c * (m : ℝ) ^ (1 / (D : ℝ))) := by
  obtain ⟨C, c, D, hC, hc, hD, htern⟩ := ht
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  let e : ℝ := 1 / (D : ℝ)
  have hepos : 0 < e := one_div_pos.mpr hDpos
  let L : ℝ := 2 * Real.log 3
  have hLpos : 0 < L := mul_pos two_pos (Real.log_pos (by norm_num : (1 : ℝ) < 3))
  let c' : ℝ := c / L ^ e
  have hc' : 0 < c' := by positivity
  let C' : ℝ := max (3 * C) (2 * Real.exp (c' * Real.log 2 ^ e))
  have hC' : 0 < C' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hgen : ∀ N : ℕ, 2 ≤ N →
      (r k N : ℝ) ≤ C' * (N : ℝ) * Real.exp (-c' * Real.log (N : ℝ) ^ e) := by
    intro N hN
    by_cases hN3 : 3 ≤ N
    · let n : ℕ := Nat.log 3 N
      have hn1 : 1 ≤ n := Nat.le_log_of_pow_le (by norm_num : 1 < 3) (by simpa using hN3)
      have h3n_le : 3 ^ n ≤ N := Nat.pow_log_le_self 3 (by omega)
      have hN_lt : N < 3 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) N
      have hN_le : N ≤ 3 * 3 ^ n := by
        have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
        omega
      have hN_pow2 : N ≤ 3 ^ (2 * n) :=
        hN_lt.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hN_pow2R : (N : ℝ) ≤ (3 : ℝ) ^ (2 * n) := by exact_mod_cast hN_pow2
      have hlog_le : Real.log (N : ℝ) ≤ L * (n : ℝ) := by
        calc Real.log (N : ℝ) ≤ Real.log ((3 : ℝ) ^ (2 * n)) := Real.log_le_log hNposR hN_pow2R
          _ = ((2 * n : ℕ) : ℝ) * Real.log 3 := Real.log_pow _ _
          _ = L * (n : ℝ) := by push_cast; dsimp [L]; ring
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      have hrpow_le : Real.log (N : ℝ) ^ e ≤ L ^ e * (n : ℝ) ^ e := by
        have htmp := Real.rpow_le_rpow hlog_nn hlog_le hepos.le
        rwa [Real.mul_rpow hLpos.le (by positivity)] at htmp
      have hLe : L ^ e ≠ 0 := (Real.rpow_pos_of_pos hLpos e).ne'
      have hmul_le : c' * Real.log (N : ℝ) ^ e ≤ c * (n : ℝ) ^ e := by
        calc c' * Real.log (N : ℝ) ^ e
            ≤ c' * (L ^ e * (n : ℝ) ^ e) := mul_le_mul_of_nonneg_left hrpow_le hc'.le
          _ = c * (n : ℝ) ^ e := by dsimp [c']; field_simp
      have hexp_le : Real.exp (-c * (n : ℝ) ^ e) ≤ Real.exp (-c' * Real.log (N : ℝ) ^ e) :=
        Real.exp_le_exp.mpr (by linarith)
      have hr_sub : (r k N : ℝ) ≤ 3 * (r k (3 ^ n) : ℝ) := by
        exact_mod_cast h1 k (3 ^ n) N hk hN_le
      have hr_tern : (r k (3 ^ n) : ℝ) ≤ C * ((3 ^ n : ℕ) : ℝ) * Real.exp (-c * (n : ℝ) ^ e) :=
        htern n hn1
      have h3n_r : ((3 ^ n : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3n_le
      have h3C_le : 3 * C ≤ C' := le_max_left _ _
      calc (r k N : ℝ)
          ≤ 3 * (r k (3 ^ n) : ℝ) := hr_sub
        _ ≤ 3 * (C * ((3 ^ n : ℕ) : ℝ) * Real.exp (-c * (n : ℝ) ^ e)) := by gcongr
        _ = (3 * C) * ((3 ^ n : ℕ) : ℝ) * Real.exp (-c * (n : ℝ) ^ e) := by ring
        _ ≤ C' * (N : ℝ) * Real.exp (-c' * Real.log (N : ℝ) ^ e) := by gcongr
    · have hN2 : N = 2 := by omega
      subst hN2
      obtain ⟨S, hS, _, hScard⟩ := exists_maximizer (k := k) (by omega : 1 < k) 2
      have hle2 : r k 2 ≤ 2 := by
        have hcard : S.card ≤ (Finset.Icc 1 2).card := Finset.card_le_card hS
        rw [Nat.card_Icc] at hcard
        omega
      have hr_le : (r k 2 : ℝ) ≤ (2 : ℝ) := by exact_mod_cast hle2
      have hexp_ge : 2 * Real.exp (c' * Real.log (2 : ℝ) ^ e) ≤ C' := le_max_right _ _
      have h2_le : (2 : ℝ) ≤ C' * Real.exp (-c' * Real.log (2 : ℝ) ^ e) := by
        have hprod : Real.exp (c' * Real.log (2 : ℝ) ^ e) * Real.exp (-c' * Real.log (2 : ℝ) ^ e) = 1 := by
          rw [← Real.exp_add]
          simp
        calc (2 : ℝ)
            = (2 * Real.exp (c' * Real.log (2 : ℝ) ^ e)) * Real.exp (-c' * Real.log (2 : ℝ) ^ e) := by
                rw [mul_assoc, hprod, mul_one]
          _ ≤ C' * Real.exp (-c' * Real.log (2 : ℝ) ^ e) :=
              mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos _).le
      calc (r k 2 : ℝ)
          ≤ (2 : ℝ) := hr_le
        _ ≤ C' * Real.exp (-c' * Real.log (2 : ℝ) ^ e) := h2_le
        _ ≤ C' * (2 : ℝ) * Real.exp (-c' * Real.log (2 : ℝ) ^ e) := by
            have hexp_pos : 0 < Real.exp (-c' * Real.log (2 : ℝ) ^ e) := Real.exp_pos _
            nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let c'' : ℝ := c' * Real.log 2 ^ e
  have hc'' : 0 < c'' := mul_pos hc' (Real.rpow_pos_of_pos hlog2_pos e)
  refine ⟨C', c'', D, hC', hc'', hD, fun m hm => ?_⟩
  have h2m : 2 ≤ 2 ^ m := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hm)
  have hbm := hgen (2 ^ m) h2m
  have hlog_eq : Real.log ((2 ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
  have hrpow_eq : Real.log ((2 ^ m : ℕ) : ℝ) ^ e = (m : ℝ) ^ e * Real.log 2 ^ e := by
    rw [hlog_eq, Real.mul_rpow (Nat.cast_nonneg m) hlog2_pos.le]
  rw [hrpow_eq] at hbm
  have hexp_eq : -c' * ((m : ℝ) ^ e * Real.log 2 ^ e) = -c'' * (m : ℝ) ^ e := by
    dsimp [c'']
    ring
  simpa only [hexp_eq] using hbm

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1.H2 :=
  fun h1 h2 k hk => dyadic_of_ternary k (by omega) h1 (h2 k hk)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H2_R2
