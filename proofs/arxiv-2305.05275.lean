import OMAStatements.S_arxiv_2305_05275

open OMA.S_arxiv_2305_05275

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

private theorem swap_pair {P : Set E} {Q : Set F} {x y : E × F}
    (h : IsEdge (P ×ˢ Q) x y ∨ HasWitnesses (P ×ˢ Q) x y) :
    IsEdge (Q ×ˢ P) x.swap y.swap ∨ HasWitnesses (Q ×ˢ P) x.swap y.swap := by
  rcases h with ⟨f, hEq, hStrict⟩ | ⟨a, ha, b, hb, hax, hay, hbx, hby, hSum⟩
  · left
    let swap := (LinearEquiv.prodComm ℝ F E).toLinearMap
    refine ⟨f.comp swap, ?_, ?_⟩
    · simpa [swap] using hEq
    · intro z hz hzx hzy
      have hzx' : z.swap ≠ x := fun he => hzx (by simpa using congrArg Prod.swap he)
      have hzy' : z.swap ≠ y := fun he => hzy (by simpa using congrArg Prod.swap he)
      have h := hStrict z.swap ⟨hz.2, hz.1⟩ hzx' hzy'
      simpa [swap] using h
  · right
    refine ⟨a.swap, ⟨ha.2, ha.1⟩, b.swap, ⟨hb.2, hb.1⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun h => hax (by simpa using congrArg Prod.swap h)
    · exact fun h => hay (by simpa using congrArg Prod.swap h)
    · exact fun h => hbx (by simpa using congrArg Prod.swap h)
    · exact fun h => hby (by simpa using congrArg Prod.swap h)
    · exact congrArg Prod.swap hSum

private theorem swap_criterion {P : Set E} {Q : Set F}
    (h : RhombusCriterion (P ×ˢ Q)) : RhombusCriterion (Q ×ˢ P) := by
  intro x hx y hy hxy
  have hxy' : x.swap ≠ y.swap := fun he => hxy (by simpa using congrArg Prod.swap he)
  simpa using swap_pair (h x.swap ⟨hx.2, hx.1⟩ y.swap ⟨hy.2, hy.1⟩ hxy')

private theorem edge_fixed {P : Set E} {Q : Set F} {x y : E} {z : F}
    (g : F →ₗ[ℝ] ℝ) (hz : z ∈ Q) (hG : ExposesVertex Q z g) :
    IsEdge (P ×ˢ Q) (x, z) (y, z) ↔ IsEdge P x y := by
  constructor
  · rintro ⟨l, hEq, hStrict⟩
    let f := l.comp (LinearMap.inl ℝ E F)
    have split (u : E) : l (u, z) = f u + l (0, z) := by
      change l (u, z) = l (u, 0) + l (0, z)
      rw [← map_add]
      simp
    refine ⟨f, ?_, ?_⟩
    · rw [split x, split y] at hEq
      linarith
    · intro u hu hux huy
      have h := hStrict (u, z) ⟨hu, hz⟩ (by simpa) (by simpa)
      rw [split u, split x] at h
      linarith
  · rintro ⟨f, hEq, hStrict⟩
    refine ⟨f.coprod g, by simpa [LinearMap.coprod_apply] using hEq, ?_⟩
    rintro ⟨u, v⟩ huv hux huy
    rcases huv with ⟨hu, hv⟩
    simp only [LinearMap.coprod_apply]
    by_cases hvz : v = z
    · subst v
      have h := hStrict u hu (by simpa using hux) (by simpa using huy)
      linarith
    · have hle : f u ≤ f x := by
        by_cases hux' : u = x
        · simp [hux']
        by_cases huy' : u = y
        · simp [huy', hEq]
        exact (hStrict u hu hux' huy').le
      exact add_lt_add_of_le_of_lt hle (hG v hv hvz)

private theorem coordinate_fixed {Q : Set F} {z a b : F}
    (ha : a ∈ Q) (hb : b ∈ Q) (hSum : z + z = a + b)
    {g : F →ₗ[ℝ] ℝ} (hG : ExposesVertex Q z g) : a = z ∧ b = z := by
  have le_max (u : F) (hu : u ∈ Q) : g u ≤ g z := by
    by_cases h : u = z
    · simp [h]
    · exact (hG u hu h).le
  have hg := congrArg g hSum
  simp only [map_add] at hg
  constructor
  · by_contra hn
    linarith [hG a ha hn, le_max b hb]
  · by_contra hn
    linarith [hG b hb hn, le_max a ha]

private theorem factor_criterion {P : Set E} {Q : Set F}
    (h : RhombusCriterion (P ×ˢ Q)) (hz : z ∈ Q) (g : F →ₗ[ℝ] ℝ)
    (hG : ExposesVertex Q z g) : RhombusCriterion P := by
  intro x hx y hy hxy
  rcases h (x, z) ⟨hx, hz⟩ (y, z) ⟨hy, hz⟩ (by simpa) with
    hEdge | ⟨⟨a, a'⟩, ha, ⟨b, b'⟩, hb, hax, hay, hbx, hby, hSum⟩
  · exact Or.inl ((edge_fixed g hz hG).mp hEdge)
  · have hs := coordinate_fixed ha.2 hb.2 (congrArg Prod.snd hSum) hG
    obtain ⟨rfl, rfl⟩ := hs
    exact Or.inr ⟨a, ha.1, b, hb.1, by simpa using hax, by simpa using hay,
      by simpa using hbx, by simpa using hby, congrArg Prod.fst hSum⟩

private theorem pair_fixed {P : Set E} {Q : Set F} {x y : E} {z : F}
    (h : RhombusCriterion P) (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y)
    (hz : z ∈ Q) (g : F →ₗ[ℝ] ℝ) (hG : ExposesVertex Q z g) :
    IsEdge (P ×ˢ Q) (x, z) (y, z) ∨ HasWitnesses (P ×ˢ Q) (x, z) (y, z) := by
  rcases h x hx y hy hxy with hEdge | ⟨a, ha, b, hb, hax, hay, hbx, hby, hSum⟩
  · exact Or.inl ((edge_fixed g hz hG).mpr hEdge)
  · right
    exact ⟨(a, z), ⟨ha, hz⟩, (b, z), ⟨hb, hz⟩, by simpa, by simpa, by simpa, by simpa,
      Prod.ext hSum rfl⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_05275.main := by
  intro m n P Q _ _ hP hQ hExposeP hExposeQ
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hP
    obtain ⟨b, hb⟩ := hQ
    obtain ⟨f, hf⟩ := hExposeP a ha
    obtain ⟨g, hg⟩ := hExposeQ b hb
    exact ⟨factor_criterion h hb g hg, factor_criterion (swap_criterion h) ha f hf⟩
  · rintro ⟨hCritP, hCritQ⟩ ⟨a, b⟩ ⟨ha, hb⟩ ⟨c, d⟩ ⟨hc, hd⟩ hNe
    by_cases hac : a = c
    · subst c
      obtain ⟨f, hf⟩ := hExposeP a ha
      have hbd : b ≠ d := by simpa using hNe
      simpa using swap_pair (pair_fixed hCritQ hb hd hbd ha f hf)
    · by_cases hbd : b = d
      · subst d
        obtain ⟨g, hg⟩ := hExposeQ b hb
        exact pair_fixed hCritP ha hc hac hb g hg
      · right
        refine ⟨(a, d), ⟨ha, hd⟩, (c, b), ⟨hc, hb⟩, ?_, ?_, ?_, ?_, ?_⟩
        · exact fun h => hbd (congrArg Prod.snd h).symm
        · exact fun h => hac (congrArg Prod.fst h)
        · exact fun h => hac (congrArg Prod.fst h).symm
        · exact fun h => hbd (congrArg Prod.snd h)
        · exact Prod.ext rfl (add_comm b d)
