import FormalConjectures.GreensOpenProblems.«2»

/-! For `I = [-a, b]` (`a = ⌊n/2⌋`, `b = n - 1 - a`), a restricted-sum-avoiding subset `S ⊆ I`
either has no element `> b/2` (so at most one element `≥ -a/2` plus elements in `[-a, -a/2)`) or
has an element `> b/2` (excluding `< -a/2`, leaving at most one element `≤ b/2` plus `(b/2, b]`). -/

open Finset

theorem OMA.solution : type_of% @Green2.green_2_upper_bound_erdos := by
  refine ⟨3, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  let a : ℕ := n / 2; let b : ℕ := n - 1 - n / 2
  let I := Icc (-(a : ℤ)) (b : ℤ)
  have hcard : I.card = n := by rw [Int.card_Icc]; omega
  refine ⟨I, hcard, ?_⟩
  have hM : Green2.maxRestrictedSumAvoidingSubsetSize I ≤ n / 4 + 2 := by
    refine Finset.sup_le fun S hS => ?_
    rw [mem_filter, mem_powerset] at hS
    have hin {x} (hx : x ∈ S) : -(a : ℤ) ≤ x ∧ x ≤ b := mem_Icc.mp (hS.1 hx)
    have hpair {x y} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
        x + y < -(a : ℤ) ∨ (b : ℤ) < x + y := by
      by_contra h; push Not at h
      exact disjoint_left.mp hS.2
        (mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩) (mem_Icc.mpr h)
    by_cases hP : ∃ p ∈ S, (b : ℤ) < 2 * p
    · obtain ⟨p, hp, hpb⟩ := hP
      have h1 : (S.filter (2 * · ≤ (b : ℤ))).card ≤ 1 := card_le_one.mpr fun x hx y hy => by
        rw [mem_filter] at hx hy; by_contra hxy
        have := hin hp; have := hin hx.1; have := hin hy.1
        have := hpair hx.1 hy.1 hxy
        have := hpair hp hx.1 (by omega); have := hpair hp hy.1 (by omega); omega
      have h2 : (S.filter (¬ 2 * · ≤ (b : ℤ))).card ≤ (Ioc ((b : ℤ) / 2) b).card :=
        card_le_card fun x hx => by
          rw [mem_filter] at hx; have := hin hx.1; rw [mem_Ioc]; omega
      have h3 := card_filter_add_card_filter_not (s := S) (p := (2 * · ≤ (b : ℤ)))
      rw [Int.card_Ioc] at h2; omega
    · push Not at hP
      have h1 : (S.filter (-(a : ℤ) ≤ 2 * ·)).card ≤ 1 := card_le_one.mpr fun x hx y hy => by
        rw [mem_filter] at hx hy; by_contra hxy
        have := hP x hx.1; have := hP y hy.1; have := hpair hx.1 hy.1 hxy; omega
      have h2 : (S.filter (¬ -(a : ℤ) ≤ 2 * ·)).card ≤ (Ico (-(a : ℤ)) (-((a : ℤ) / 2))).card :=
        card_le_card fun x hx => by
          rw [mem_filter] at hx; have := hin hx.1; rw [mem_Ico]; omega
      have h3 := card_filter_add_card_filter_not (s := S) (p := (-(a : ℤ) ≤ 2 * ·))
      rw [Int.card_Ico] at h2; omega
  rw [hcard]
  have : (4 : ℝ) * (Green2.maxRestrictedSumAvoidingSubsetSize I : ℝ) ≤ n + 8 := by
    exact_mod_cast (by omega : 4 * Green2.maxRestrictedSumAvoidingSubsetSize I ≤ n + 8)
  linarith [Nat.cast_nonneg (α := ℝ) n]
