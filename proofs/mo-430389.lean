import OMAStatements.S_mo_430389

open Filter Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_430389.main := by
  intro u f hcont hlim
  classical
  let U : ℕ → Set (OMA.S_mo_430389.I × OMA.S_mo_430389.I) := fun N =>
    {p | 0 < p.2.val ∧ ∃ m ≥ N, ∃ k ≥ N, p.2.val / 2 < dist (u m p.1) (u k p.1)}
  have hU_open : ∀ N, IsOpen (U N) := by
    intro N
    have h1 : IsOpen {p : OMA.S_mo_430389.I × OMA.S_mo_430389.I | (0 : ℝ) < p.2.val} :=
      isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
    have h2 : IsOpen {p : OMA.S_mo_430389.I × OMA.S_mo_430389.I |
        ∃ m ≥ N, ∃ k ≥ N, p.2.val / 2 < dist (u m p.1) (u k p.1)} := by
      have heq : {p : OMA.S_mo_430389.I × OMA.S_mo_430389.I |
          ∃ m ≥ N, ∃ k ≥ N, p.2.val / 2 < dist (u m p.1) (u k p.1)} =
          ⋃ (m : ℕ) (_ : m ≥ N) (k : ℕ) (_ : k ≥ N),
            {p : OMA.S_mo_430389.I × OMA.S_mo_430389.I |
              p.2.val / 2 < dist (u m p.1) (u k p.1)} := by
        ext p; simp
      rw [heq]
      refine isOpen_iUnion fun m => isOpen_iUnion fun _ =>
        isOpen_iUnion fun k => isOpen_iUnion fun _ => ?_
      exact isOpen_lt
        ((continuous_subtype_val.comp continuous_snd).div_const 2)
        (((hcont m).comp continuous_fst).dist ((hcont k).comp continuous_fst))
    exact h1.inter h2
  have hU_anti : ∀ {a b}, a ≤ b → U b ⊆ U a := by
    intro a b hab p ⟨hε, m, hm, k, hk, hlt⟩
    exact ⟨hε, m, le_trans hab hm, k, le_trans hab hk, hlt⟩
  have hex : ∀ p : OMA.S_mo_430389.I × OMA.S_mo_430389.I, ∃ N : ℕ, p ∉ U N := by
    rintro ⟨x, ε⟩
    by_cases hε : 0 < ε.val
    · have h4 : 0 < ε.val / 4 := by linarith
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim x) (ε.val / 4) h4
      refine ⟨N, ?_⟩
      rintro ⟨_, m, hm, k, hk, hlt⟩
      have h1 : dist (u m x) (f x) < ε.val / 4 := hN m hm
      have h2 : dist (u k x) (f x) < ε.val / 4 := hN k hk
      have htri : dist (u m x) (u k x) ≤ dist (u m x) (f x) + dist (f x) (u k x) :=
        dist_triangle _ _ _
      rw [dist_comm (f x) (u k x)] at htri
      linarith
    · exact ⟨0, fun h => hε h.1⟩
  let Ψ : OMA.S_mo_430389.I × OMA.S_mo_430389.I → ℕ := fun p => Nat.find (hex p)
  refine ⟨Ψ, ?_, ?_⟩
  · rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro n
    have hpre : Ψ ⁻¹' Set.Ioi n = U n := by
      ext p
      simp only [Set.mem_preimage, Set.mem_Ioi, Ψ]
      constructor
      · intro hlt
        exact not_not.mp (Nat.find_min (hex p) hlt)
      · intro hpU
        by_contra hle
        push Not at hle
        have hnotU : p ∉ U (Nat.find (hex p)) := Nat.find_spec (hex p)
        exact hnotU (hU_anti hle hpU)
    rw [hpre]
    exact hU_open n
  · intro x ε hε m hm
    have hnotU : (x, ε) ∉ U (Ψ (x, ε)) := Nat.find_spec (hex (x, ε))
    have hle : ∀ k ≥ Ψ (x, ε), dist (u m x) (u k x) ≤ ε.val / 2 := by
      intro k hk
      by_contra hlt
      push Not at hlt
      exact hnotU ⟨hε, m, hm, k, hk, hlt⟩
    have hdist_lim : Tendsto (fun k => dist (u m x) (u k x)) atTop (nhds (dist (u m x) (f x))) :=
      tendsto_const_nhds.dist (hlim x)
    have hfinal : dist (u m x) (f x) ≤ ε.val / 2 :=
      le_of_tendsto hdist_lim (Filter.eventually_atTop.mpr ⟨Ψ (x, ε), hle⟩)
    linarith
