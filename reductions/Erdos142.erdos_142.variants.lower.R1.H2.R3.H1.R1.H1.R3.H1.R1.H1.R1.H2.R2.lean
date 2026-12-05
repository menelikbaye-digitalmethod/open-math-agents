import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R3.H1.R1.H1.R1.H2.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R3.H1.R1.H1.R1.H2
-- Credit: @drdedge

/-!
# Shift-by-one and two-block dyadic reduction for 4-AP and tripling-free gap sets

Reduces the zero-based `[0, N]` `4`-AP-free and tripling-free gap bound (`OMA.R_...R1_H1_R1.H2`)
to the dyadic interval bound `r 4 (2 ^ m)` (`m >= 1`) (`H2`), paired with a proved
shift-to-`[1, N + 1]` and two-block interval submultiplicativity theorem `D.card <= 2 * r 4 M` (`H1`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R1_H2_R2

open Erdos142 Real Finset

/-- Shift-by-one lift from `[0, N]` to `[1, N + 1]` and two-block submultiplicativity `D.card <= 2 * r 4 M`. -/
def H1 : Prop :=
  ∀ (N M : ℕ) (D : Finset ℕ), D ⊆ Finset.Icc 0 N → N + 1 ≤ 2 * M →
    (∀ a h : ℕ, 0 < h → a ∈ D → a + h ∈ D → a + 2 * h ∈ D → a + 3 * h ∉ D) →
    D.card ≤ 2 * r 4 M

/-- Dyadic-scale stretched-exponential bound on `r 4 (2 ^ m)` for `m >= 1`. -/
def H2 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ m : ℕ, 1 ≤ m → (r 4 (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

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

lemma dyadic_submult (k M N : ℕ) (hk : 1 < k) (hN : N ≤ 2 * M) : r k N ≤ 2 * r k M := by
  obtain ⟨S, hS, hSfree, hScard⟩ := exists_maximizer (k := k) hk N
  let S₁ := S.filter (fun x => x ≤ M)
  let S₂ := S.filter (fun x => ¬ x ≤ M)
  have hpart : S₁ ∪ S₂ = S := by
    ext x
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter]
    tauto
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hsum : S₁.card + S₂.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart]
  have hB₁_sub : S₁ ⊆ Finset.Icc 1 M := by
    intro x hx
    have hxS := Finset.filter_subset _ _ hx
    have hxM := (Finset.mem_filter.mp hx).2
    have hxI := Finset.mem_Icc.mp (hS hxS)
    exact Finset.mem_Icc.mpr ⟨hxI.1, hxM⟩
  have hB₁_free : (S₁ : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff hk]
    rintro ⟨a, d, hd, hmem⟩
    exact (apFree_iff hk).mp hSfree ⟨a, d, hd, fun i hi =>
      Finset.filter_subset _ _ (hmem i hi)⟩
  let B₂ := S₂.image (fun x => x - M)
  have hinj : Set.InjOn (fun x => x - M) (S₂ : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, S₂, Finset.mem_filter] at hx hy
    dsimp only at hxy
    omega
  have hB₂_card : B₂.card = S₂.card := Finset.card_image_of_injOn hinj
  have hB₂_sub : B₂ ⊆ Finset.Icc 1 M := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxS := (Finset.mem_filter.mp hx).1
    have hxM := (Finset.mem_filter.mp hx).2
    have hxI := Finset.mem_Icc.mp (hS hxS)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hB₂_free : (B₂ : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff hk]
    rintro ⟨a, d, hd, hmem⟩
    apply (apFree_iff hk).mp hSfree
    refine ⟨a + M, d, hd, fun i hi => ?_⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp (hmem i hi)) with ⟨x, hx, hsub⟩
    have hxS := (Finset.mem_filter.mp hx).1
    have hxM := (Finset.mem_filter.mp hx).2
    have heq : a + M + i * d = x := by omega
    rwa [heq]
  have h1_le : S₁.card ≤ r k M := card_le_r hB₁_sub hB₁_free
  have h2_le : B₂.card ≤ r k M := card_le_r hB₂_sub hB₂_free
  omega

theorem prove_H1 : H1 := by
  intro N M D hDsub hNM hDfree
  let S : Finset ℕ := D.image (fun x => x + 1)
  have hScard : S.card = D.card :=
    Finset.card_image_of_injective D (fun _ _ h => Nat.succ.inj h)
  have hSsub : S ⊆ Finset.Icc 1 (N + 1) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxI := Finset.mem_Icc.mp (hDsub hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hSfree : (S : Set ℕ).IsAPOfLengthFree ((4 : ℕ) : ℕ∞) := by
    rw [apFree_iff (by decide : 1 < 4)]
    rintro ⟨a, d, hd, hmem⟩
    have h0 : a ∈ S := by simpa using hmem 0 (by decide)
    have h1' : a + d ∈ S := by simpa using hmem 1 (by decide)
    have h2' : a + 2 * d ∈ S := by simpa using hmem 2 (by decide)
    have h3' : a + 3 * d ∈ S := by simpa using hmem 3 (by decide)
    obtain ⟨x0, hx0, heq0⟩ := Finset.mem_image.mp h0
    obtain ⟨x1, hx1, heq1⟩ := Finset.mem_image.mp h1'
    obtain ⟨x2, hx2, heq2⟩ := Finset.mem_image.mp h2'
    obtain ⟨x3, hx3, heq3⟩ := Finset.mem_image.mp h3'
    have ha0 : a - 1 ∈ D := by
      have : x0 = a - 1 := by omega
      rwa [← this]
    have ha1 : (a - 1) + d ∈ D := by
      have : x1 = (a - 1) + d := by omega
      rwa [← this]
    have ha2 : (a - 1) + 2 * d ∈ D := by
      have : x2 = (a - 1) + 2 * d := by omega
      rwa [← this]
    have ha3 : (a - 1) + 3 * d ∈ D := by
      have : x3 = (a - 1) + 3 * d := by omega
      rwa [← this]
    exact hDfree (a - 1) d hd ha0 ha1 ha2 ha3
  have hSr : S.card ≤ r 4 (N + 1) := card_le_r hSsub (by simpa using hSfree)
  have hdy : r 4 (N + 1) ≤ 2 * r 4 M := dyadic_submult 4 M (N + 1) (by decide) hNM
  omega

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨C, c, ε, hC, hc, hε, hdy⟩ := h2
  let L : ℝ := 2 * Real.log 2
  have hLpos : 0 < L := mul_pos two_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  let c' : ℝ := c / L ^ ε
  have hc' : 0 < c' := by positivity
  refine ⟨4 * C, c', ε, by positivity, hc', hε, fun N hN D hDsub hD4 _ => ?_⟩
  let m : ℕ := Nat.log 2 (N + 1)
  have hm1 : 1 ≤ m := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega)
  have h2m_le : 2 ^ m ≤ N + 1 := Nat.pow_log_le_self 2 (by omega)
  have h2m_le_2N : 2 ^ m ≤ 2 * N := by omega
  have hN1_lt : N + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (N + 1)
  have hNM : N + 1 ≤ 2 * 2 ^ m := by
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega
  have hN_pow2 : N ≤ 2 ^ (2 * m) := by
    have : N + 1 ≤ 2 ^ (2 * m) :=
      hN1_lt.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_pow2R : (N : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by exact_mod_cast hN_pow2
  have hlog_le : Real.log (N : ℝ) ≤ L * (m : ℝ) := by
    calc Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 * m)) := Real.log_le_log hNposR hN_pow2R
      _ = ((2 * m : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
      _ = L * (m : ℝ) := by push_cast; dsimp [L]; ring
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hrpow_le : Real.log (N : ℝ) ^ ε ≤ L ^ ε * (m : ℝ) ^ ε := by
    have htmp := Real.rpow_le_rpow hlog_nn hlog_le hε.le
    rwa [Real.mul_rpow hLpos.le (by positivity)] at htmp
  have hLε : L ^ ε ≠ 0 := (Real.rpow_pos_of_pos hLpos ε).ne'
  have hmul_le : c' * Real.log (N : ℝ) ^ ε ≤ c * (m : ℝ) ^ ε := by
    calc c' * Real.log (N : ℝ) ^ ε
        ≤ c' * (L ^ ε * (m : ℝ) ^ ε) := mul_le_mul_of_nonneg_left hrpow_le hc'.le
      _ = c * (m : ℝ) ^ ε := by dsimp [c']; field_simp
  have hexp_le : Real.exp (-c * (m : ℝ) ^ ε) ≤ Real.exp (-c' * Real.log (N : ℝ) ^ ε) :=
    Real.exp_le_exp.mpr (by linarith)
  have hD_le : (D.card : ℝ) ≤ 2 * (r 4 (2 ^ m) : ℝ) := by
    exact_mod_cast h1 N (2 ^ m) D hDsub hNM hD4
  have hr_dy : (r 4 (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) :=
    hdy m hm1
  have h2m_R : (2 : ℝ) ^ m ≤ 2 * (N : ℝ) := by exact_mod_cast h2m_le_2N
  calc (D.card : ℝ)
      ≤ 2 * (r 4 (2 ^ m) : ℝ) := hD_le
    _ ≤ 2 * (C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)) := by gcongr
    _ = (2 * C) * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by ring
    _ ≤ (2 * C) * (2 * (N : ℝ)) * Real.exp (-c' * Real.log (N : ℝ) ^ ε) := by gcongr
    _ = (4 * C) * (N : ℝ) * Real.exp (-c' * Real.log (N : ℝ) ^ ε) := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R1_H2_R2
