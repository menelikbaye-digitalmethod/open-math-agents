import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21
import Mathlib
/-!
Erdős 142, step lower.R1.H2.R21.H1: the regularization iteration for `k`-AP-free sets.

Strong induction on `N`, generalizing the set `S ⊆ [1, N]`. If `S` is regular at scale `N`
(at most twice its average density on every progression `a + i q`, `i < M`, inside `[1, N]`
with `1 ≤ q ≤ Q` and `N ≤ Q M`), take `s = 0`, `N' = N`, `T = S`. Otherwise there is such a
progression with `2 M |S| < N c`, where `c` counts the indices `i < M` with `a + i q ∈ S`.
Since `c ≤ |S|` (the map `i ↦ a + i q` is injective) and `c ≤ M`, this forces `c > 0`, `M > 0`
and `2 M < N`. The pullback `T' = {i + 1 : i < M, a + i q ∈ S} ⊆ [1, M]` has `c` elements and
is `k`-AP-free: a progression `b + j d` in `T'` gives the progression
`a + (b - 1) q + j (d q)` in `S`. The induction hypothesis at `M < N` applied to `T'` gives
`s'`, `N''`, `T''`, and `s' + 1` works for `S` because `N ≤ Q M ≤ Q ^ (s' + 1) N''` and
`2 ^ (s' + 1) |S| N'' M ≤ 2 ^ s' N'' (N c) ≤ N |T''| M`.
-/

namespace OMA.Erdos142_R1_H2_R21_H1

theorem regularize (k Q N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ∃ (s N' : ℕ) (T : Finset ℕ), N' ≤ N ∧ T ⊆ Finset.Icc 1 N' ∧
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ T) ∧
      N ≤ Q ^ s * N' ∧ 2 ^ s * S.card * N' ≤ T.card * N ∧
      ∀ a q M : ℕ, 1 ≤ q → q ≤ Q → N' ≤ Q * M →
        (∀ i < M, a + i * q ∈ Finset.Icc 1 N') →
        N' * ((Finset.range M).filter (fun i ↦ a + i * q ∈ T)).card ≤ 2 * M * T.card := by
  induction N using Nat.strong_induction_on generalizing S with
  | _ N ih =>
  by_cases hreg : ∀ a q M : ℕ, 1 ≤ q → q ≤ Q → N ≤ Q * M →
      (∀ i < M, a + i * q ∈ Finset.Icc 1 N) →
      N * ((Finset.range M).filter (fun i ↦ a + i * q ∈ S)).card ≤ 2 * M * S.card
  · exact ⟨0, N, S, le_rfl, hS, hfree, by simp, by simp, hreg⟩
  · push Not at hreg
    obtain ⟨a, q, M, hq1, hqQ, hNM, hP, hgt⟩ := hreg
    obtain ⟨F, hF⟩ : ∃ F : Finset ℕ, F = (Finset.range M).filter (fun i ↦ a + i * q ∈ S) :=
      ⟨_, rfl⟩
    rw [← hF] at hgt
    have hcS : F.card ≤ S.card := by
      apply Finset.card_le_card_of_injOn (fun i => a + i * q)
      · intro i hi
        rw [Finset.mem_coe, hF, Finset.mem_filter] at hi
        exact Finset.mem_coe.mpr hi.2
      · intro i _ j _ hij
        have hij' : a + i * q = a + j * q := hij
        exact Nat.eq_of_mul_eq_mul_right hq1 (Nat.add_left_cancel hij')
    have hcM : F.card ≤ M := by
      rw [hF]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hc0 : 0 < F.card := by
      rcases Nat.eq_zero_or_pos F.card with h | h
      · rw [h, mul_zero] at hgt
        omega
      · exact h
    have hMpos : 0 < M := lt_of_lt_of_le hc0 hcM
    have hMN : M < N := by
      have h1 : 2 * M * F.card < N * F.card :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hcS) hgt
      have h2 : 2 * M < N := Nat.lt_of_mul_lt_mul_right h1
      omega
    obtain ⟨T', hT'⟩ : ∃ T' : Finset ℕ, T' = F.image (· + 1) := ⟨_, rfl⟩
    have hT'sub : T' ⊆ Finset.Icc 1 M := by
      intro x hx
      rw [hT'] at hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [hF, Finset.mem_filter, Finset.mem_range] at hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hT'card : T'.card = F.card := by
      rw [hT']
      exact Finset.card_image_of_injective _ (add_left_injective 1)
    have hT'free : ¬ ∃ b d : ℕ, 0 < d ∧ ∀ j < k, b + j * d ∈ T' := by
      rintro ⟨b, d, hd, hb⟩
      apply hfree
      rcases Nat.eq_zero_or_pos k with hk | hk
      · exact ⟨0, 1, one_pos, fun i hi => by omega⟩
      have hmemT (j : ℕ) (hj : j < k) : ∃ i, a + i * q ∈ S ∧ i + 1 = b + j * d := by
        have hx := hb j hj
        rw [hT'] at hx
        obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hx
        rw [hF, Finset.mem_filter] at hi
        exact ⟨i, hi.2, he⟩
      have hb1 : 1 ≤ b := by
        obtain ⟨i, -, he⟩ := hmemT 0 hk
        simp only [zero_mul, add_zero] at he
        omega
      refine ⟨a + (b - 1) * q, d * q, Nat.mul_pos hd hq1, fun j hj => ?_⟩
      obtain ⟨i, hiS, he⟩ := hmemT j hj
      have hi : i = (b - 1) + j * d := by omega
      have heq : a + (b - 1) * q + j * (d * q) = a + i * q := by
        rw [hi]
        ring
      rw [heq]
      exact hiS
    obtain ⟨s', N'', T'', hN''M, hT''sub, hT''free, hscale', hdens', hreg'⟩ :=
      ih M hMN T' hT'sub hT'free
    refine ⟨s' + 1, N'', T'', hN''M.trans hMN.le, hT''sub, hT''free, ?_, ?_, hreg'⟩
    · calc N ≤ Q * M := hNM
        _ ≤ Q * (Q ^ s' * N'') := Nat.mul_le_mul_left _ hscale'
        _ = Q ^ (s' + 1) * N'' := by ring
    · rw [hT'card] at hdens'
      apply Nat.le_of_mul_le_mul_right _ hMpos
      calc 2 ^ (s' + 1) * S.card * N'' * M = 2 ^ s' * N'' * (2 * M * S.card) := by ring
        _ ≤ 2 ^ s' * N'' * (N * F.card) := Nat.mul_le_mul_left _ hgt.le
        _ = N * (2 ^ s' * F.card * N'') := by ring
        _ ≤ N * (T''.card * M) := Nat.mul_le_mul_left _ hdens'
        _ = T''.card * N * M := by ring

end OMA.Erdos142_R1_H2_R21_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21.H1 :=
  fun k Q N S hS hfree => OMA.Erdos142_R1_H2_R21_H1.regularize k Q N S hS hfree
