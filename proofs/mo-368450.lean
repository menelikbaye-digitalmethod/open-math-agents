import OMAStatements.S_mo_368450
import Mathlib

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

theorem OMA.solution : type_of% @OMA.S_mo_368450.main := by
  classical
  intro p hp hs h₁
  let C : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, p k
  have hstep (n : ℕ) : C (n + 1) = C n + p n := by
    simp [C, Finset.sum_range_succ]
  have hz : C 0 = 0 := by simp [C]
  have hm : Monotone C := monotone_nat_of_le_succ (fun n => by
    rw [hstep]
    linarith [hp n])
  have hbound (n : ℕ) : C n ≤ 1 := by
    rw [← h₁]
    exact Summable.sum_le_tsum _ (fun i _ => hp i) hs
  have hlim : Tendsto C atTop (𝓝 1) := by
    simpa [C, h₁] using hs.hasSum.tendsto_sum_nat
  have he (u : Ico (0 : ℝ) 1) : ∃ n, (u : ℝ) < C (n + 1) := by
    have hev : ∀ᶠ n in atTop, (u : ℝ) < C n := hlim.eventually (lt_mem_nhds u.property.2)
    obtain ⟨n, hn⟩ := eventually_atTop.1 hev
    exact ⟨n, hn _ (Nat.le_succ n)⟩
  let sample (u : Ico (0 : ℝ) 1) := Nat.find (he u)
  have hspec (u : Ico (0 : ℝ) 1) : (u : ℝ) < C (sample u + 1) := by
    exact Nat.find_spec (he u)
  have hprev (u : Ico (0 : ℝ) 1) : C (sample u) ≤ (u : ℝ) := by
    cases hsamp : sample u with
    | zero => simpa [hz] using u.property.1
    | succ k =>
      have hn : ¬ (u : ℝ) < C (k + 1) := by
        apply Nat.find_min (he u)
        change k < sample u
        omega
      exact le_of_not_gt hn
  have hfiber (n : ℕ) : {x : ℝ | ∃ u : Ico (0 : ℝ) 1,
      (u : ℝ) = x ∧ sample u = n} = Ico (C n) (C (n + 1)) := by
    ext x
    constructor
    · rintro ⟨u, rfl, rfl⟩
      exact ⟨hprev u, hspec u⟩
    · intro hx
      have h0 : 0 ≤ x := by
        have hh := hm (Nat.zero_le n)
        rw [hz] at hh
        exact hh.trans hx.1
      have h1 : x < 1 := lt_of_lt_of_le hx.2 (hbound (n + 1))
      let u : Ico (0 : ℝ) 1 := ⟨x, h0, h1⟩
      refine ⟨u, rfl, ?_⟩
      rcases lt_trichotomy (sample u) n with h | h | h
      · have hle : C (sample u + 1) ≤ C n := hm (Nat.succ_le_of_lt h)
        exact False.elim ((not_lt_of_ge (hle.trans hx.1)) (hspec u))
      · exact h
      · have hle : C (n + 1) ≤ C (sample u) := hm (Nat.succ_le_of_lt h)
        exact False.elim ((not_lt_of_ge (hle.trans (hprev u))) hx.2)
  refine ⟨sample, ?_, ?_, ?_, ?_⟩
  · intro n
    simp
  · intro u
    constructor
    · simpa [C] using hspec u
    · intro m hm'
      simpa [C] using (Nat.find_min (he u) hm')
  · intro n
    simpa [C] using hfiber n
  · intro n
    rw [hfiber n, Real.volume_Ico, hstep]
    simp
