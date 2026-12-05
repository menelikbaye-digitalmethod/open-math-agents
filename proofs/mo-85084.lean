import OMAStatements.S_mo_85084
import Mathlib

open Filter Set
open scoped Topology

private def spike (k : ℕ) : ℕ → Bool := fun n => decide (n = k)

private theorem spike_limit : Tendsto spike atTop (𝓝 (fun _ : ℕ => false)) := by
  apply tendsto_pi_nhds.mpr
  intro n
  apply Tendsto.congr' _ tendsto_const_nhds
  apply eventually_atTop.mpr
  refine ⟨n + 1, fun k hk => ?_⟩
  change false = decide (n = k)
  simp [show n ≠ k by omega]

private theorem spike_search (k : ℕ) :
    ∃ h : ∃ n, spike k n = true, OMA.S_mo_85084.search (spike k) h = k := by
  refine ⟨⟨k, by simp [spike]⟩, ?_⟩
  unfold OMA.S_mo_85084.search
  have h := Nat.find_spec (show ∃ n, spike k n = true from ⟨k, by simp [spike]⟩)
  simpa [spike] using h

theorem OMA.solution : type_of% @OMA.S_mo_85084.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a h
    classical
    by_contra hn
    apply h
    intro n
    cases e : a n
    · rfl
    · exact (hn ⟨n, e⟩).elim
  · intro a h
    exact ⟨Nat.find_spec h, fun _ hm => Nat.find_min' h hm⟩
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro n
      exact (continuous_apply n : Continuous (fun a : ℕ → Bool => a n)).isOpen_preimage {true} (isOpen_discrete _)
    · intro a
      by_cases ha : ∃ n, a n = true
      · obtain ⟨n, hn⟩ := ha
        exact subset_closure (mem_iUnion.mpr ⟨n, hn⟩)
      · have e : a = fun _ => false := by
          funext n
          cases hm : a n
          · rfl
          · exact (ha ⟨n, hm⟩).elim
        rw [e]
        apply mem_closure_of_tendsto spike_limit
        exact Eventually.of_forall fun k => mem_iUnion.mpr ⟨k, by simp [spike]⟩
    · intro he
      have hm : (fun _ : ℕ => false) ∈ ⋃ n : ℕ, {a : ℕ → Bool | a n = true} := by
        rw [he]
        trivial
      simpa using hm
  · rintro ⟨F, hF, hs⟩
    have ht := (hF.tendsto (fun _ => false)).comp spike_limit
    have hnh : {F (fun _ : ℕ => false)} ∈ 𝓝 (F (fun _ => false)) :=
      IsOpen.mem_nhds (isOpen_discrete _) (by simp)
    have hh := ht.eventually hnh
    obtain ⟨k, hk⟩ := eventually_atTop.mp hh
    let m := max k (F (fun _ => false) + 1)
    obtain ⟨h, he⟩ := spike_search m
    have hmem := hk m (le_max_left _ _)
    change F (spike m) = F (fun _ => false) at hmem
    rw [hs _ h, he] at hmem
    have := le_max_right k (F (fun _ => false) + 1)
    omega
