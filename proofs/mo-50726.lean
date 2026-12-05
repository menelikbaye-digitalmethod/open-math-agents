import OMAStatements.S_mo_50726

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_50726

private theorem closed_second {K : Type*} [Field K] [CharZero K]
    (c : L K) (hc : ∀ n, D c n = 0) : c.2 = 0 := by
  classical
  by_contra hn
  have hs : c.2.support.Nonempty := Finsupp.support_nonempty_iff.mpr hn
  let m := c.2.support.max' hs
  have hm : m ∈ c.2.support := Finset.max'_mem _ _
  have beyond : c.2 (m + 2) = 0 := by
    by_contra h
    have := Finset.le_max' _ (m + 2) (Finsupp.mem_support_iff.mpr h)
    change m + 2 ≤ m at this
    omega
  have eq := congrArg Prod.fst (hc (m + 2))
  simp [D, beyond] at eq
  have nz : ((2 * m + 3 : ℤ) : K) ≠ 0 := by
    exact_mod_cast (show 2 * m + 3 ≠ 0 by omega)
  push_cast at nz
  apply nz
  have hm' := Finsupp.mem_support_iff.mp hm
  have factor := eq.resolve_right hm'
  linear_combination 2 * factor

theorem OMA.solution : type_of% @OMA.S_mo_50726.main := by
  intro K _ _ _ claimed
  let c : L K := (0, Finsupp.single (-1) 1)
  let u : L K := (Finsupp.single 1 (-(1/2)), 0)
  let v : L K := (Finsupp.single (-1) (1/2), 0)
  have cycle : Cyc u v c := by
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · intro n hn
      simp [u, show (1 : ℤ) ≠ n by omega]
    · intro n hn
      simp [v, show (-1 : ℤ) ≠ n by omega]
    · intro n _
      simp [v]
    · intro n
      by_cases h₁ : n = -1
      · subst n
        norm_num [D, c, u, v, Finsupp.single_apply]
      by_cases h₂ : n = 1
      · subst n
        norm_num [D, c, u, v, Finsupp.single_apply]
      simp [D, c, u, v, Ne.symm h₁, Ne.symm h₂,
        show (-1 : ℤ) ≠ n - 2 by omega]
  obtain ⟨_, _, c', a, b, _, hc, ha, hb, _, _, eq⟩ := claimed u v c cycle
  have coeff := congrArg (fun f : L K => f.2 (-1)) eq
  change c.2 (-1) - c'.2 (-1) = b.2 (-1) - a.2 (-1) at coeff
  have ha' := (ha (-1) (by decide)).2
  have hb' := hb.2 (-1) (by decide)
  simp [c, closed_second c' hc, ha', hb'] at coeff
