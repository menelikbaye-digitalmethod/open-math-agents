import OMAStatements.S_mo_291208

open OMA.S_mo_291208

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291208.main) := by
  classical
  intro h
  let a : ℝ × ℝ := (5, 0)
  let b : ℝ × ℝ := (3, 4)
  let c : ℝ × ℝ := (3, -4)
  let P : Finset (ℝ × ℝ) := {a, b, c}
  have sites : ∀ q ∈ P, sqd 0 q = 25 ∧ 3 ≤ q.1 := by
    simp only [P, Finset.mem_insert, Finset.mem_singleton]
    rintro q (rfl | rfl | rfl) <;> norm_num [a, b, c, sqd]
  have vertex : IsVoronoiVertex P 0 := by
    refine ⟨a, by simp [P], b, by simp [P], c, by simp [P], ?_, ?_, ?_, ?_, ?_,
      fun q hq => ((sites a (by simp [P])).1.trans (sites q hq).1.symm).le⟩ <;>
      norm_num [a, b, c, sqd, Prod.ext_iff]
  have hs : (P : Set (ℝ × ℝ)) ⊆ (LinearMap.fst ℝ ℝ ℝ) ⁻¹' Set.Ici 3 :=
    fun q hq => (sites q hq).2
  have hc := convexHull_min hs ((convex_Ici (3 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ))
    (h P 0 vertex)
  exact (by norm_num : ¬ (3 : ℝ) ≤ 0) hc
