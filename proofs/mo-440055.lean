import OMAStatements.S_mo_440055
import Mathlib

/-!
# Two distinct limit points of the fractional parts of `2^n √2`

Write `x n` for the fractional part of `2^n √2`. Then `0 < x n < 1` (irrationality), and
`x (n+1) = 2 x n` when `x n < 1/2`, `x (n+1) = 2 x n - 1` when `x n ≥ 1/2` (`step`).

* Infinitely often `x n ∈ [1/4, 3/4]`. Otherwise from some `N` on all terms are `< 1/4` or
  `> 3/4`; a term `< 1/4` forces the next to be its double and again `< 1/4`, so the terms
  double forever, which is impossible; similarly for `1 - x n` when a term is `> 3/4`.
* The pairs `(x n, x (n+1))` lie in the closed set `{(s, t) | t = 2s ∨ t = 2s - 1}` and are
  infinitely often in the compact set `[1/4, 3/4] × [0, 1]`, so they have a limit point `(c, c')`
  there, with `c' = 2c` or `c' = 2c - 1`. Both `c` and `c'` are limit points of `x`, and
  `c' = c` would force `c = 0` or `c = 1`.
-/

namespace OMA.B440055

open Filter

theorem x_pos (n : ℕ) : 0 < Int.fract ((2 : ℝ) ^ n * Real.sqrt 2) := by
  rcases (Int.fract_nonneg ((2 : ℝ) ^ n * Real.sqrt 2)).lt_or_eq with h | h
  · exact h
  · exfalso
    have hirr : Irrational ((2 : ℝ) ^ n * Real.sqrt 2) := by
      have h1 := irrational_sqrt_two.natCast_mul (m := 2 ^ n) (by positivity)
      have e : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
      rwa [e] at h1
    have h2 : (2 : ℝ) ^ n * Real.sqrt 2 = ⌊(2 : ℝ) ^ n * Real.sqrt 2⌋ := by
      have h3 := Int.self_sub_floor ((2 : ℝ) ^ n * Real.sqrt 2)
      linarith
    exact hirr.ne_int _ h2

theorem step (n : ℕ) :
    (Int.fract ((2 : ℝ) ^ n * Real.sqrt 2) < 1 / 2 →
      Int.fract ((2 : ℝ) ^ (n + 1) * Real.sqrt 2) =
        2 * Int.fract ((2 : ℝ) ^ n * Real.sqrt 2)) ∧
    (1 / 2 ≤ Int.fract ((2 : ℝ) ^ n * Real.sqrt 2) →
      Int.fract ((2 : ℝ) ^ (n + 1) * Real.sqrt 2) =
        2 * Int.fract ((2 : ℝ) ^ n * Real.sqrt 2) - 1) := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (2 : ℝ) ^ n * Real.sqrt 2 := ⟨_, rfl⟩
  have e : (2 : ℝ) ^ (n + 1) * Real.sqrt 2 = 2 * y := by
    rw [hy]
    ring
  rw [e, ← hy]
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  have hfl := Int.self_sub_floor y
  constructor
  · intro h
    rw [Int.fract_eq_iff]
    refine ⟨by linarith, by linarith, 2 * ⌊y⌋, ?_⟩
    push_cast
    linarith
  · intro h
    rw [Int.fract_eq_iff]
    refine ⟨by linarith, by linarith, 2 * ⌊y⌋ + 1, ?_⟩
    push_cast
    linarith

theorem freq (x : ℕ → ℝ) (hpos : ∀ n, 0 < x n) (hlt : ∀ n, x n < 1)
    (hs1 : ∀ n, x n < 1 / 2 → x (n + 1) = 2 * x n)
    (hs2 : ∀ n, 1 / 2 ≤ x n → x (n + 1) = 2 * x n - 1) :
    ∃ᶠ n in atTop, x n ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  rw [frequently_atTop]
  intro N
  by_contra hcon
  have hout : ∀ n, N ≤ n → x n < 1 / 4 ∨ 3 / 4 < x n := by
    intro n hn
    rcases lt_or_ge (x n) (1 / 4) with h1 | h1
    · exact Or.inl h1
    · rcases lt_or_ge (3 / 4) (x n) with h2 | h2
      · exact Or.inr h2
      · exact absurd ⟨n, hn, ⟨h1, h2⟩⟩ hcon
  rcases hout N le_rfl with h | h
  · have key : ∀ k, x (N + k) = 2 ^ k * x N ∧ x (N + k) < 1 / 4 := by
      intro k
      induction k with
      | zero => exact ⟨by simp, h⟩
      | succ k ih =>
        obtain ⟨ih1, ih2⟩ := ih
        have e : x (N + (k + 1)) = 2 * x (N + k) := hs1 (N + k) (by linarith)
        refine ⟨by rw [e, ih1]; ring, ?_⟩
        rcases hout (N + (k + 1)) (by omega) with h3 | h3
        · exact h3
        · linarith
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / x N) (by norm_num : (1 : ℝ) < 2)
    have h5 : 1 < 2 ^ k * x N := (div_lt_iff₀ (hpos N)).mp hk
    have h6 := (key k).2
    rw [(key k).1] at h6
    linarith
  · have hpos' : 0 < 1 - x N := by linarith [hlt N]
    have key : ∀ k, 1 - x (N + k) = 2 ^ k * (1 - x N) ∧ 3 / 4 < x (N + k) := by
      intro k
      induction k with
      | zero => exact ⟨by simp, h⟩
      | succ k ih =>
        obtain ⟨ih1, ih2⟩ := ih
        have e : x (N + (k + 1)) = 2 * x (N + k) - 1 := hs2 (N + k) (by linarith)
        have e2 : 1 - x (N + (k + 1)) = 2 * (1 - x (N + k)) := by
          rw [e]
          ring
        refine ⟨by rw [e2, ih1]; ring, ?_⟩
        rcases hout (N + (k + 1)) (by omega) with h3 | h3
        · linarith
        · exact h3
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (1 - x N)) (by norm_num : (1 : ℝ) < 2)
    have h5 : 1 < 2 ^ k * (1 - x N) := (div_lt_iff₀ hpos').mp hk
    have h6 := (key k).2
    have h7 := (key k).1
    linarith

theorem two_cluster (x : ℕ → ℝ) (hpos : ∀ n, 0 < x n) (hlt : ∀ n, x n < 1)
    (hs1 : ∀ n, x n < 1 / 2 → x (n + 1) = 2 * x n)
    (hs2 : ∀ n, 1 / 2 ≤ x n → x (n + 1) = 2 * x n - 1) :
    ∃ a b : ℝ, a ≠ b ∧ MapClusterPt a atTop x ∧ MapClusterPt b atTop x := by
  have hfreq := freq x hpos hlt hs1 hs2
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ × ℝ, g = fun n => (x n, x (n + 1)) := ⟨_, rfl⟩
  have hfreq2 : ∃ᶠ n in atTop, g n ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (0 : ℝ) 1 := by
    refine hfreq.mono (fun n hn => ?_)
    rw [hg]
    exact ⟨hn, (hpos (n + 1)).le, (hlt (n + 1)).le⟩
  have hK : IsCompact (Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨p, hpK, hp⟩ := hK.exists_mapClusterPt_of_frequently hfreq2
  obtain ⟨F, hFdef⟩ : ∃ F : Set (ℝ × ℝ),
      F = {q : ℝ × ℝ | q.2 = 2 * q.1} ∪ {q : ℝ × ℝ | q.2 = 2 * q.1 - 1} := ⟨_, rfl⟩
  have hF : IsClosed F := by
    rw [hFdef]
    exact (isClosed_eq continuous_snd (by fun_prop)).union
      (isClosed_eq continuous_snd (by fun_prop))
  have hgF : ∀ n, g n ∈ F := by
    intro n
    rw [hg, hFdef]
    rcases lt_or_ge (x n) (1 / 2) with h | h
    · exact Or.inl (hs1 n h)
    · exact Or.inr (hs2 n h)
  have hpF : p ∈ F := by
    by_contra hnot
    have hnhds : Fᶜ ∈ nhds p := hF.isOpen_compl.mem_nhds hnot
    obtain ⟨n, hn⟩ := ((mapClusterPt_iff_frequently.mp hp) _ hnhds).exists
    exact hn (hgF n)
  have hc1 : MapClusterPt p.1 atTop x := by
    rw [mapClusterPt_iff_frequently] at hp ⊢
    intro s hs
    have h := hp (Prod.fst ⁻¹' s) (continuous_fst.continuousAt.preimage_mem_nhds hs)
    refine h.mono (fun n hn => ?_)
    rw [hg] at hn
    exact hn
  have hc2 : MapClusterPt p.2 atTop x := by
    rw [mapClusterPt_iff_frequently] at hp ⊢
    intro s hs
    have h := hp (Prod.snd ⁻¹' s) (continuous_snd.continuousAt.preimage_mem_nhds hs)
    rw [frequently_atTop] at h ⊢
    intro N
    obtain ⟨n, hn, hmem⟩ := h N
    refine ⟨n + 1, by omega, ?_⟩
    rw [hg] at hmem
    exact hmem
  refine ⟨p.1, p.2, ?_, hc1, hc2⟩
  intro heq
  rw [hFdef] at hpF
  have h14 : 1 / 4 ≤ p.1 := hpK.1.1
  have h34 : p.1 ≤ 3 / 4 := hpK.1.2
  rcases hpF with h | h
  · have h' : p.2 = 2 * p.1 := h
    linarith
  · have h' : p.2 = 2 * p.1 - 1 := h
    linarith

end OMA.B440055

theorem OMA.solution : type_of% @OMA.S_mo_440055.main :=
  OMA.B440055.two_cluster (fun n : ℕ => Int.fract ((2 : ℝ) ^ n * Real.sqrt 2))
    (fun n => OMA.B440055.x_pos n) (fun n => Int.fract_lt_one _)
    (fun n => (OMA.B440055.step n).1) (fun n => (OMA.B440055.step n).2)
