import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R2

-- Reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R1.H2.R2.H1.R1 of step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R1.H2.R2.H1
-- Credit: @muhuuh

/-!
# Three-digit and four-digit sites, and the small cutoffs

The step asks that a fixed fraction of the windows have every qualifying site
(greatest prime factor `p > 17`, cutoff `N < p^k`) with `t < p^3`.

* Small cutoffs are free: a site `t < N` with `N < p^k` and `k ≤ e` has `t < p^e`, so only
  the windows `m ≥ N - 9` can fail, and the window `m = 9` (sites `1..18`, no prime above 17)
  always passes. This gives the factor `10` (`few_lost`, `cond_of_lt`, `cond_nine`). So the
  step holds outright for `k ≤ 3`, and `H2` holds outright for `k = 4` with `e = 4`.
* `H1` (`k ≥ 5`): a fixed fraction of the windows have no qualifying site with four or more
  base-`p` digits, that is every such site has `t < p^4`.
* `H2` (`k ≥ 4`): among those windows, a fixed fraction also have no qualifying site with
  exactly three digits (`p^3 ≤ t < p^4`).

`main` handles `k ≤ 3` and `k = 4` itself and chains the two fractions for `k ≥ 5`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1

open Finset

/-- For cutoffs k ≥ 5, a fixed fraction of the windows have every qualifying site with
at most three base-p digits: t < p^4. -/
def H1 : Prop := by
  classical
  exact ∃ D : ℕ, ∀ k : ℕ, 5 ≤ k → ∃ J : ℕ, ∀ N ≥ J,
    let S := (range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ 2*t)
    S.card ≤ D * (S.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^4)).card

/-- For cutoffs k ≥ 4, among the windows of `H1` a fixed fraction have no qualifying site
with exactly three base-p digits: every qualifying site has t < p^3. -/
def H2 : Prop := by
  classical
  exact ∃ D : ℕ, ∀ k : ℕ, 4 ≤ k → ∃ J : ℕ, ∀ N ≥ J,
    let S := (range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ 2*t)
    let U := S.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^4)
    U.card ≤ D * (U.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^3)).card

/-- If the only windows that can fail lie in the last nine, and the window `9` passes,
at least a tenth of the windows pass. -/
theorem few_lost {N : ℕ} (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hA : A ⊆ range N) (h9 : 9 ∈ A) (hP9 : P 9) (hP : ∀ m ∈ A, m + 9 < N → P m) :
    A.card ≤ 10 * (A.filter P).card := by
  have sub : A ⊆ A.filter P ∪ Ico (N - 9) N := by
    intro m hm
    by_cases h : m + 9 < N
    · exact mem_union_left _ (mem_filter.mpr ⟨hm, hP m hm h⟩)
    · apply mem_union_right
      have := mem_range.mp (hA hm)
      rw [mem_Ico]
      omega
  have h1 := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Ico] at h1
  have h2 : 0 < (A.filter P).card := card_pos.mpr ⟨9, mem_filter.mpr ⟨h9, hP9⟩⟩
  omega

/-- The window at `m = 9` has sites `1..18`, none with a prime factor above 17. -/
theorem no_big_prime_low {t p : ℕ} (ht : t ∈ Icc (9-8) (9+9)) (hp : p.Prime) (hpt : p ∣ t)
    (h17 : 17 < p) : False := by
  have hti := mem_Icc.mp ht
  have hle := Nat.le_of_dvd (by omega) hpt
  have h18 : p = 18 := by omega
  subst h18
  norm_num at hp

/-- Below the cutoff: a site t < N with N < p^k and k ≤ e has t < p^e. -/
theorem cond_of_lt {N k e m : ℕ} (hke : k ≤ e) (hm : m + 9 < N) :
    ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p → N < p^k →
      (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^e := by
  intro t ht p hp _ _ hcut _
  have hti := (mem_Icc.mp ht).2
  exact lt_of_lt_of_le (lt_trans (by omega : t < N) hcut) (Nat.pow_le_pow_right hp.pos hke)

/-- Every condition on qualifying sites holds vacuously at the window `m = 9`. -/
theorem cond_nine {N k e : ℕ} :
    ∀ t ∈ Icc (9-8) (9+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p → N < p^k →
      (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^e := by
  intro t ht p hp hpt h17 _ _
  exact (no_big_prime_low ht hp hpt h17).elim

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R2.H1 := by
  classical
  rintro ⟨D1, hD1⟩ ⟨D2, hD2⟩
  have hD : 10 ≤ 10 * (D1 + 1) * (D2 + 1) := by nlinarith
  have hD' : 10 * D2 ≤ 10 * (D1 + 1) * (D2 + 1) := by nlinarith
  have hD'' : D1 * D2 ≤ 10 * (D1 + 1) * (D2 + 1) := by nlinarith
  refine ⟨10 * (D1 + 1) * (D2 + 1), fun k hk => ?_⟩
  rcases Nat.lt_or_ge k 4 with hk3 | hk4
  · -- cutoffs k ≤ 3: only the last nine windows can fail
    refine ⟨10, fun N hN => ?_⟩
    let S := (range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ 2*t)
    let T := S.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^3)
    change S.card ≤ (10 * (D1 + 1) * (D2 + 1)) * T.card
    have h9 : 9 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), le_refl 9,
      fun t ht p hp hpt h17 _ => (no_big_prime_low ht hp hpt h17).elim⟩
    have h := few_lost (N := N) S (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^3)
      (filter_subset _ _) h9 cond_nine (fun m _ hm => cond_of_lt (by omega) hm)
    exact h.trans (Nat.mul_le_mul_right _ hD)
  rcases Nat.lt_or_ge k 5 with hk4' | hk5
  · -- cutoff k = 4: the four-digit condition is free, then `H2`
    obtain ⟨J2, hJ2⟩ := hD2 k hk4
    refine ⟨max 10 J2, fun N hN => ?_⟩
    let S := (range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ 2*t)
    let U := S.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^4)
    let V := U.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^3)
    let T := S.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^3)
    change S.card ≤ (10 * (D1 + 1) * (D2 + 1)) * T.card
    have h10 : 10 ≤ N := le_trans (le_max_left _ _) hN
    have h9 : 9 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), le_refl 9,
      fun t ht p hp hpt h17 _ => (no_big_prime_low ht hp hpt h17).elim⟩
    have hU : S.card ≤ 10 * U.card := few_lost (N := N) S (fun m : ℕ =>
        ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^4)
      (filter_subset _ _) h9 cond_nine (fun m _ hm => cond_of_lt (by omega) hm)
    have h2 := hJ2 N (le_trans (le_max_right _ _) hN)
    change U.card ≤ D2 * V.card at h2
    have sub : V ⊆ T := by
      intro m hm
      obtain ⟨hmU, h3⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨(mem_filter.mp hmU).1, h3⟩
    calc S.card ≤ 10 * U.card := hU
      _ ≤ 10 * (D2 * V.card) := Nat.mul_le_mul_left 10 h2
      _ ≤ 10 * (D2 * T.card) :=
          Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left D2 (card_le_card sub))
      _ = (10 * D2) * T.card := by ring
      _ ≤ (10 * (D1 + 1) * (D2 + 1)) * T.card := Nat.mul_le_mul_right _ hD'
  · -- cutoffs k ≥ 5: chain `H1` and `H2`
    obtain ⟨J1, hJ1⟩ := hD1 k hk5
    obtain ⟨J2, hJ2⟩ := hD2 k hk4
    refine ⟨max J1 J2, fun N hN => ?_⟩
    let S := (range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → p^2 ≤ 2*t)
    let U := S.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^4)
    let V := U.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^3)
    let T := S.filter (fun m : ℕ => ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ t → 17 < p → N < p^k →
        (∀ q : ℕ, q.Prime → q ∣ t → q ≤ p) → t < p^3)
    change S.card ≤ (10 * (D1 + 1) * (D2 + 1)) * T.card
    have h1 := hJ1 N (le_trans (le_max_left _ _) hN)
    change S.card ≤ D1 * U.card at h1
    have h2 := hJ2 N (le_trans (le_max_right _ _) hN)
    change U.card ≤ D2 * V.card at h2
    have sub : V ⊆ T := by
      intro m hm
      obtain ⟨hmU, h3⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨(mem_filter.mp hmU).1, h3⟩
    calc S.card ≤ D1 * U.card := h1
      _ ≤ D1 * (D2 * V.card) := Nat.mul_le_mul_left D1 h2
      _ ≤ D1 * (D2 * T.card) :=
          Nat.mul_le_mul_left D1 (Nat.mul_le_mul_left D2 (card_le_card sub))
      _ = (D1 * D2) * T.card := by ring
      _ ≤ (10 * (D1 + 1) * (D2 + 1)) * T.card := Nat.mul_le_mul_right _ hD''

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1
