import OMAStatements.S_mo_291783

/-!
# Counterexample disproving the limiting-halves property in `OMA.S_mo_291783.main`

We construct a connected metric subspace `X ⊆ ℝ × ℝ` and an open subset `U ⊆ X`
consisting of two open half-strips `{x ≥ 0, y > 1}` and `{x ≥ 0, y < -1}` joined
through an infinite ladder of horizontal-then-vertical segments `P m` (above `y = 0`)
and `Q m` (below `y = 0`) together with the ray `R = {x ≥ 0, y = 0}`.
In `layers U`, the upper half `{0} × (closure U ∩ {y > 0})` separates from the
lower half `{0} × (closure U ∩ {y < 0})` via a clopen set `targetA`.
-/

namespace Counterexample291783

open Set Topology

def U_A : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 1 < p.2}

def U_B : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.2 < -1}

def R_ray : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.2 = 0}

def P (m : ℕ) : Set (ℝ × ℝ) :=
  {p | (0 ≤ p.1 ∧ p.1 ≤ (m : ℝ) + 1 ∧ p.2 = (2 * ((m : ℝ) + 1))⁻¹) ∨
       (p.1 = (m : ℝ) + 1 ∧ (2 * ((m : ℝ) + 1))⁻¹ ≤ p.2 ∧ p.2 ≤ 1)}

def Q (m : ℕ) : Set (ℝ × ℝ) :=
  {p | (0 ≤ p.1 ∧ p.1 ≤ (m : ℝ) + 1 ∧ p.2 = -(2 * ((m : ℝ) + 1))⁻¹) ∨
       (p.1 = (m : ℝ) + 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ -(2 * ((m : ℝ) + 1))⁻¹)}

def X_set : Set (ℝ × ℝ) :=
  U_A ∪ U_B ∪ R_ray ∪ (⋃ m : ℕ, P m) ∪ (⋃ m : ℕ, Q m)

abbrev X : Type := ↥X_set

def U : Set X := {x | 1 < x.1.2 ∨ x.1.2 < -1}

lemma isOpen_U : IsOpen U := by
  have h1 : IsOpen {p : ℝ × ℝ | 1 < p.2} := isOpen_lt continuous_const continuous_snd
  have h2 : IsOpen {p : ℝ × ℝ | p.2 < -1} := isOpen_lt continuous_snd continuous_const
  exact (h1.union h2).preimage continuous_subtype_val

lemma mem_P_bounds {m : ℕ} {p : ℝ × ℝ} (hp : p ∈ P m) :
    0 ≤ p.1 ∧ p.1 ≤ (m : ℝ) + 1 ∧ (2 * ((m : ℝ) + 1))⁻¹ ≤ p.2 ∧ p.2 ≤ 1 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpos : (0 : ℝ) < (2 * ((m : ℝ) + 1))⁻¹ := by positivity
  have hhalf : (2 * ((m : ℝ) + 1))⁻¹ ≤ (2 : ℝ)⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by norm_num)]
    linarith
  rcases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine ⟨h1, h2, by linarith, by linarith⟩
  · refine ⟨by linarith, by linarith, h2, h3⟩

lemma mem_P_pos_y {m : ℕ} {p : ℝ × ℝ} (hp : p ∈ P m) : 0 < p.2 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpos : (0 : ℝ) < (2 * ((m : ℝ) + 1))⁻¹ := by positivity
  exact lt_of_lt_of_le hpos (mem_P_bounds hp).2.2.1

lemma mem_Q_neg_y {m : ℕ} {p : ℝ × ℝ} (hp : p ∈ Q m) : -1 ≤ p.2 ∧ p.2 < 0 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpos : (0 : ℝ) < (2 * ((m : ℝ) + 1))⁻¹ := by positivity
  have hhalf : (2 * ((m : ℝ) + 1))⁻¹ ≤ (2 : ℝ)⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by norm_num)]
    linarith
  rcases hp with ⟨_, _, h3⟩ | ⟨_, h2, h3⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨h2, by linarith⟩

lemma P_disjoint {m m' : ℕ} (hne : m ≠ m') : Disjoint (P m) (P m') := by
  rw [Set.disjoint_left]
  intro p hp hp'
  wlog hlt : m' < m generalizing m m'
  · have hlt' : m < m' := lt_of_le_of_ne (not_lt.mp hlt) hne
    exact this hne.symm hp' hp hlt'
  have h1 : (m' : ℝ) + 1 < (m : ℝ) + 1 := by
    have : (m' : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hlt
    linarith
  have h2 : (2 * ((m : ℝ) + 1))⁻¹ < (2 * ((m' : ℝ) + 1))⁻¹ := by
    rw [inv_lt_inv₀ (by positivity) (by positivity)]
    linarith
  rcases hp with ⟨_, _, hy⟩ | ⟨hx, _, _⟩
  · have := (mem_P_bounds hp').2.2.1
    linarith
  · have := (mem_P_bounds hp').2.1
    linarith

lemma R_ray_mem_X (t : ℝ) (ht : 0 ≤ t) : ((t, 0) : ℝ × ℝ) ∈ X_set :=
  Or.inl (Or.inl (Or.inr ⟨ht, rfl⟩))

lemma U_A_mem_X {p : ℝ × ℝ} (hp : p ∈ U_A) : p ∈ X_set :=
  Or.inl (Or.inl (Or.inl (Or.inl hp)))

lemma U_B_mem_X {p : ℝ × ℝ} (hp : p ∈ U_B) : p ∈ X_set :=
  Or.inl (Or.inl (Or.inl (Or.inr hp)))

lemma P_mem_X {m : ℕ} {p : ℝ × ℝ} (hp : p ∈ P m) : p ∈ X_set :=
  Or.inl (Or.inr (mem_iUnion.mpr ⟨m, hp⟩))

lemma Q_mem_X {m : ℕ} {p : ℝ × ℝ} (hp : p ∈ Q m) : p ∈ X_set :=
  Or.inr (mem_iUnion.mpr ⟨m, hp⟩)

lemma isPreconnected_U_A_sub : IsPreconnected {x : X | x.1 ∈ U_A} := by
  let S : Set (ℝ × ℝ) := Ici 0 ×ˢ Ioi 1
  have hS : IsPreconnected S := isPreconnected_Ici.prod isPreconnected_Ioi
  have hcont : Continuous (fun p : S =>
      (⟨p.1, U_A_mem_X ⟨p.2.1, p.2.2⟩⟩ : X)) :=
    continuous_subtype_val.subtype_mk _
  have himg : {x : X | x.1 ∈ U_A} =
      range (fun p : S => (⟨p.1, U_A_mem_X ⟨p.2.1, p.2.2⟩⟩ : X)) := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
    · rintro ⟨⟨p, hp⟩, rfl⟩
      exact hp
  rw [himg, ← image_univ]
  exact (isPreconnected_iff_preconnectedSpace.mp hS).isPreconnected_univ.image _ hcont.continuousOn

lemma isPreconnected_U_B_sub : IsPreconnected {x : X | x.1 ∈ U_B} := by
  let S : Set (ℝ × ℝ) := Ici 0 ×ˢ Iio (-1)
  have hS : IsPreconnected S := isPreconnected_Ici.prod isPreconnected_Iio
  have hcont : Continuous (fun p : S =>
      (⟨p.1, U_B_mem_X ⟨p.2.1, p.2.2⟩⟩ : X)) :=
    continuous_subtype_val.subtype_mk _
  have himg : {x : X | x.1 ∈ U_B} =
      range (fun p : S => (⟨p.1, U_B_mem_X ⟨p.2.1, p.2.2⟩⟩ : X)) := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
    · rintro ⟨⟨p, hp⟩, rfl⟩
      exact hp
  rw [himg, ← image_univ]
  exact (isPreconnected_iff_preconnectedSpace.mp hS).isPreconnected_univ.image _ hcont.continuousOn

lemma isPreconnected_R_sub : IsPreconnected {x : X | x.1 ∈ R_ray} := by
  have hcont : Continuous (fun t : Ici (0 : ℝ) =>
      (⟨(t.1, 0), R_ray_mem_X t.1 t.2⟩ : X)) :=
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have himg : {x : X | x.1 ∈ R_ray} =
      range (fun t : Ici (0 : ℝ) => (⟨(t.1, 0), R_ray_mem_X t.1 t.2⟩ : X)) := by
    ext x
    constructor
    · rintro ⟨hx1, hx2⟩
      refine ⟨⟨x.1.1, hx1⟩, Subtype.ext ?_⟩
      ext <;> simp [hx2]
    · rintro ⟨⟨t, ht⟩, rfl⟩
      exact ⟨ht, rfl⟩
  rw [himg, ← image_univ]
  exact (isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici).isPreconnected_univ.image
    _ hcont.continuousOn

lemma isPreconnected_P_sub (m : ℕ) : IsPreconnected {x : X | x.1 ∈ P m} := by
  let y₀ : ℝ := (2 * ((m : ℝ) + 1))⁻¹
  have hy₀ : y₀ ≤ 1 := by
    have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have : y₀ ≤ (2 : ℝ)⁻¹ := by
      dsimp [y₀]
      rw [inv_le_inv₀ (by positivity) (by norm_num)]
      linarith
    linarith
  let c : X := ⟨((m : ℝ) + 1, y₀), P_mem_X (Or.inl ⟨by positivity, le_rfl, rfl⟩)⟩
  let f : ℝ → ℝ × ℝ := fun t => (t, y₀)
  let g : ℝ → ℝ × ℝ := fun y => ((m : ℝ) + 1, y)
  let A₁ : Set X := (fun t : Icc (0 : ℝ) ((m : ℝ) + 1) =>
      (⟨f t.1, P_mem_X (Or.inl ⟨t.2.1, t.2.2, rfl⟩)⟩ : X)) '' univ
  let A₂ : Set X := (fun y : Icc y₀ (1 : ℝ) =>
      (⟨g y.1, P_mem_X (Or.inr ⟨rfl, y.2.1, y.2.2⟩)⟩ : X)) '' univ
  have hA₁ : IsPreconnected A₁ :=
    (isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc).isPreconnected_univ.image _
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).continuousOn
  have hA₂ : IsPreconnected A₂ :=
    (isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc).isPreconnected_univ.image _
      ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).continuousOn
  have hc₁ : c ∈ A₁ :=
    ⟨⟨(m : ℝ) + 1, ⟨by positivity, le_rfl⟩⟩, mem_univ _, Subtype.ext rfl⟩
  have hc₂ : c ∈ A₂ :=
    ⟨⟨y₀, ⟨le_rfl, hy₀⟩⟩, mem_univ _, Subtype.ext rfl⟩
  have hU : {x : X | x.1 ∈ P m} = A₁ ∪ A₂ := by
    ext x
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · left
        refine ⟨⟨x.1.1, h1, h2⟩, mem_univ _, Subtype.ext ?_⟩
        ext
        · rfl
        · exact h3.symm
      · right
        refine ⟨⟨x.1.2, h2, h3⟩, mem_univ _, Subtype.ext ?_⟩
        ext <;> simp [g, h1]
    · rintro (⟨⟨t, ht⟩, _, rfl⟩ | ⟨⟨y, hy⟩, _, rfl⟩)
      · exact Or.inl ⟨ht.1, ht.2, rfl⟩
      · exact Or.inr ⟨rfl, hy.1, hy.2⟩
  rw [hU]
  exact hA₁.union' ⟨c, hc₁, hc₂⟩ hA₂

lemma isPreconnected_Q_sub (m : ℕ) : IsPreconnected {x : X | x.1 ∈ Q m} := by
  let y₀ : ℝ := -(2 * ((m : ℝ) + 1))⁻¹
  have hy₀ : -1 ≤ y₀ := by
    have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have : (2 * ((m : ℝ) + 1))⁻¹ ≤ (2 : ℝ)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by norm_num)]
      linarith
    dsimp [y₀]; linarith
  let c : X := ⟨((m : ℝ) + 1, y₀), Q_mem_X (Or.inl ⟨by positivity, le_rfl, rfl⟩)⟩
  let f : ℝ → ℝ × ℝ := fun t => (t, y₀)
  let g : ℝ → ℝ × ℝ := fun y => ((m : ℝ) + 1, y)
  let A₁ : Set X := (fun t : Icc (0 : ℝ) ((m : ℝ) + 1) =>
      (⟨f t.1, Q_mem_X (Or.inl ⟨t.2.1, t.2.2, rfl⟩)⟩ : X)) '' univ
  let A₂ : Set X := (fun y : Icc (-1 : ℝ) y₀ =>
      (⟨g y.1, Q_mem_X (Or.inr ⟨rfl, y.2.1, y.2.2⟩)⟩ : X)) '' univ
  have hA₁ : IsPreconnected A₁ :=
    (isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc).isPreconnected_univ.image _
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).continuousOn
  have hA₂ : IsPreconnected A₂ :=
    (isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc).isPreconnected_univ.image _
      ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).continuousOn
  have hc₁ : c ∈ A₁ :=
    ⟨⟨(m : ℝ) + 1, ⟨by positivity, le_rfl⟩⟩, mem_univ _, Subtype.ext rfl⟩
  have hc₂ : c ∈ A₂ :=
    ⟨⟨y₀, ⟨hy₀, le_rfl⟩⟩, mem_univ _, Subtype.ext rfl⟩
  have hU : {x : X | x.1 ∈ Q m} = A₁ ∪ A₂ := by
    ext x
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · left
        refine ⟨⟨x.1.1, h1, h2⟩, mem_univ _, Subtype.ext ?_⟩
        ext
        · rfl
        · exact h3.symm
      · right
        refine ⟨⟨x.1.2, h2, h3⟩, mem_univ _, Subtype.ext ?_⟩
        ext <;> simp [g, h1]
    · rintro (⟨⟨t, ht⟩, _, rfl⟩ | ⟨⟨y, hy⟩, _, rfl⟩)
      · exact Or.inl ⟨ht.1, ht.2, rfl⟩
      · exact Or.inr ⟨rfl, hy.1, hy.2⟩
  rw [hU]
  exact hA₁.union' ⟨c, hc₁, hc₂⟩ hA₂

lemma top_P_mem_closure_U_A (m : ℕ) :
    (⟨((m : ℝ) + 1, 1), P_mem_X (Or.inr ⟨rfl, by
      have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h1 : (2 * ((m : ℝ) + 1))⁻¹ ≤ (1 : ℝ)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by norm_num)]
        linarith
      linarith, le_rfl⟩)⟩ : X) ∈ closure {x : X | x.1 ∈ U_A} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let y : ℝ := 1 + min (ε / 2) 1
  have hy1 : 1 < y := by dsimp [y]; linarith [lt_min (half_pos hε) one_pos]
  let z : X := ⟨((m : ℝ) + 1, y), U_A_mem_X ⟨by positivity, hy1⟩⟩
  refine ⟨z, ⟨by positivity, hy1⟩, ?_⟩
  change dist (((m : ℝ) + 1, 1) : ℝ × ℝ) ((m : ℝ) + 1, y) < ε
  rw [Prod.dist_eq, dist_self, Real.dist_eq]
  have hmin : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
  have hmin_pos : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  have hsub : |(1 : ℝ) - y| = min (ε / 2) 1 := by
    dsimp [y]
    rw [abs_of_neg (by linarith)]
    linarith
  rw [hsub, max_eq_right hmin_pos.le]
  linarith

lemma bot_Q_mem_closure_U_B (m : ℕ) :
    (⟨((m : ℝ) + 1, -1), Q_mem_X (Or.inr ⟨rfl, le_rfl, by
      have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have : (2 * ((m : ℝ) + 1))⁻¹ ≤ (1 : ℝ)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by norm_num)]
        linarith
      linarith⟩)⟩ : X) ∈ closure {x : X | x.1 ∈ U_B} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let y : ℝ := -1 - min (ε / 2) 1
  have hy1 : y < -1 := by dsimp [y]; linarith [lt_min (half_pos hε) one_pos]
  let z : X := ⟨((m : ℝ) + 1, y), U_B_mem_X ⟨by positivity, hy1⟩⟩
  refine ⟨z, ⟨by positivity, hy1⟩, ?_⟩
  change dist (((m : ℝ) + 1, -1) : ℝ × ℝ) ((m : ℝ) + 1, y) < ε
  rw [Prod.dist_eq, dist_self, Real.dist_eq]
  have hmin : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
  have hmin_pos : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  have hsub : |(-1 : ℝ) - y| = min (ε / 2) 1 := by
    dsimp [y]
    rw [abs_of_pos (by linarith)]
    linarith
  rw [hsub, max_eq_right hmin_pos.le]
  linarith

instance : ConnectedSpace X := by
  let UA_sub : Set X := {x : X | x.1 ∈ U_A}
  let UB_sub : Set X := {x : X | x.1 ∈ U_B}
  let R_sub : Set X := {x : X | x.1 ∈ R_ray}
  let A_side : Set X := closure UA_sub ∪ ⋃ m : ℕ, {x : X | x.1 ∈ P m}
  let B_side : Set X := closure UB_sub ∪ ⋃ m : ℕ, {x : X | x.1 ∈ Q m}
  have hA_side : IsPreconnected A_side := by
    have hcU : IsPreconnected (closure UA_sub) := isPreconnected_U_A_sub.closure
    let a₀ : X := ⟨(0, 2), U_A_mem_X ⟨le_rfl, by norm_num⟩⟩
    let T : ℕ → Set X := fun m => closure UA_sub ∪ {x : X | x.1 ∈ P m}
    have hS : A_side = ⋃₀ (range T) := by
      ext x
      simp only [A_side, T, mem_union, mem_iUnion, mem_sUnion, mem_range, exists_exists_eq_and]
      constructor
      · rintro (hx | ⟨m, hm⟩)
        · exact ⟨0, Or.inl hx⟩
        · exact ⟨m, Or.inr hm⟩
      · rintro ⟨m, hx | hm⟩
        · exact Or.inl hx
        · exact Or.inr ⟨m, hm⟩
    rw [hS]
    refine isPreconnected_sUnion a₀ (range T) ?_ ?_
    · rintro _ ⟨m, rfl⟩
      exact Or.inl (subset_closure ⟨le_rfl, by norm_num⟩)
    · rintro _ ⟨m, rfl⟩
      refine hcU.union' ⟨⟨((m : ℝ) + 1, 1), P_mem_X (Or.inr ⟨rfl, ?_, le_rfl⟩)⟩, ?_, ?_⟩
        (isPreconnected_P_sub m)
      · have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have : (2 * ((m : ℝ) + 1))⁻¹ ≤ (1 : ℝ)⁻¹ := by
          rw [inv_le_inv₀ (by positivity) (by norm_num)]; linarith
        linarith
      · exact top_P_mem_closure_U_A m
      · exact Or.inr ⟨rfl, by
          have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have : (2 * ((m : ℝ) + 1))⁻¹ ≤ (1 : ℝ)⁻¹ := by
            rw [inv_le_inv₀ (by positivity) (by norm_num)]; linarith
          linarith, le_rfl⟩
  have hB_side : IsPreconnected B_side := by
    have hcU : IsPreconnected (closure UB_sub) := isPreconnected_U_B_sub.closure
    let b₀ : X := ⟨(0, -2), U_B_mem_X ⟨le_rfl, by norm_num⟩⟩
    let T : ℕ → Set X := fun m => closure UB_sub ∪ {x : X | x.1 ∈ Q m}
    have hS : B_side = ⋃₀ (range T) := by
      ext x
      simp only [B_side, T, mem_union, mem_iUnion, mem_sUnion, mem_range, exists_exists_eq_and]
      constructor
      · rintro (hx | ⟨m, hm⟩)
        · exact ⟨0, Or.inl hx⟩
        · exact ⟨m, Or.inr hm⟩
      · rintro ⟨m, hx | hm⟩
        · exact Or.inl hx
        · exact Or.inr ⟨m, hm⟩
    rw [hS]
    refine isPreconnected_sUnion b₀ (range T) ?_ ?_
    · rintro _ ⟨m, rfl⟩
      exact Or.inl (subset_closure ⟨le_rfl, by norm_num⟩)
    · rintro _ ⟨m, rfl⟩
      refine hcU.union' ⟨⟨((m : ℝ) + 1, -1), Q_mem_X (Or.inr ⟨rfl, le_rfl, ?_⟩)⟩, ?_, ?_⟩
        (isPreconnected_Q_sub m)
      · have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have : (2 * ((m : ℝ) + 1))⁻¹ ≤ (1 : ℝ)⁻¹ := by
          rw [inv_le_inv₀ (by positivity) (by norm_num)]; linarith
        linarith
      · exact bot_Q_mem_closure_U_B m
      · exact Or.inr ⟨rfl, le_rfl, by
          have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have : (2 * ((m : ℝ) + 1))⁻¹ ≤ (1 : ℝ)⁻¹ := by
            rw [inv_le_inv₀ (by positivity) (by norm_num)]; linarith
          linarith⟩
  have hR_sub_cl : R_sub ⊆ closure A_side := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨m, hm₀⟩ : ∃ m : ℕ, max x.1.1 (ε⁻¹) ≤ (m : ℝ) :=
      exists_nat_ge (max x.1.1 (ε⁻¹))
    have hm : max x.1.1 (ε⁻¹) ≤ (m : ℝ) + 1 := hm₀.trans (by linarith)
    have hm1 : x.1.1 ≤ (m : ℝ) + 1 := (le_max_left _ _).trans hm
    have hm2 : ε⁻¹ ≤ (m : ℝ) + 1 := (le_max_right _ _).trans hm
    let y : ℝ := (2 * ((m : ℝ) + 1))⁻¹
    have hp : (x.1.1, y) ∈ P m := Or.inl ⟨hx.1, hm1, rfl⟩
    let z : X := ⟨(x.1.1, y), P_mem_X hp⟩
    refine ⟨z, Or.inr (mem_iUnion.mpr ⟨m, hp⟩), ?_⟩
    change dist x.1 (x.1.1, y) < ε
    rw [Prod.dist_eq, dist_self, Real.dist_eq, hx.2, zero_sub, abs_neg]
    have hy_pos : 0 < y := by dsimp [y]; positivity
    rw [abs_of_pos hy_pos, max_eq_right hy_pos.le]
    have hε_inv : (2 * ((m : ℝ) + 1))⁻¹ ≤ (2 * ε⁻¹)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      linarith
    have hε2 : (2 * ε⁻¹)⁻¹ = ε / 2 := by
      field_simp [hε.ne']
    linarith
  have hAR : IsPreconnected (A_side ∪ R_sub) := by
    have hsub : A_side ⊆ A_side ∪ R_sub := subset_union_left
    have hsup : A_side ∪ R_sub ⊆ closure A_side := union_subset subset_closure hR_sub_cl
    exact hA_side.subset_closure hsub hsup
  have h_univ : IsPreconnected (univ : Set X) := by
    have heq : (univ : Set X) = (A_side ∪ R_sub) ∪ B_side := by
      ext x
      refine ⟨fun _ => ?_, fun _ => mem_univ _⟩
      rcases x.2 with (((h | h) | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (subset_closure h)))
      · exact Or.inr (Or.inl (subset_closure h))
      · exact Or.inl (Or.inr h)
      · rcases mem_iUnion.mp h with ⟨m, hm⟩
        exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, hm⟩)))
      · rcases mem_iUnion.mp h with ⟨m, hm⟩
        exact Or.inr (Or.inr (mem_iUnion.mpr ⟨m, hm⟩))
    rw [heq]
    have hR_sub_clB : R_sub ⊆ closure B_side := by
      intro x hx
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨m, hm₀⟩ : ∃ m : ℕ, max x.1.1 (ε⁻¹) ≤ (m : ℝ) :=
        exists_nat_ge (max x.1.1 (ε⁻¹))
      have hm : max x.1.1 (ε⁻¹) ≤ (m : ℝ) + 1 := hm₀.trans (by linarith)
      have hm1 : x.1.1 ≤ (m : ℝ) + 1 := (le_max_left _ _).trans hm
      have hm2 : ε⁻¹ ≤ (m : ℝ) + 1 := (le_max_right _ _).trans hm
      let y : ℝ := -(2 * ((m : ℝ) + 1))⁻¹
      have hp : (x.1.1, y) ∈ Q m := Or.inl ⟨hx.1, hm1, rfl⟩
      let z : X := ⟨(x.1.1, y), Q_mem_X hp⟩
      refine ⟨z, Or.inr (mem_iUnion.mpr ⟨m, hp⟩), ?_⟩
      change dist x.1 (x.1.1, y) < ε
      rw [Prod.dist_eq, dist_self, Real.dist_eq, hx.2, zero_sub, neg_neg]
      have hy_pos : 0 < (2 * ((m : ℝ) + 1))⁻¹ := by positivity
      rw [abs_of_pos hy_pos, max_eq_right hy_pos.le]
      have hε_inv : (2 * ((m : ℝ) + 1))⁻¹ ≤ (2 * ε⁻¹)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        linarith
      have hε2 : (2 * ε⁻¹)⁻¹ = ε / 2 := by
        field_simp [hε.ne']
      linarith
    let r₀ : X := ⟨(0, 0), R_ray_mem_X 0 le_rfl⟩
    have hr₀A : r₀ ∈ A_side ∪ R_sub := Or.inr ⟨le_rfl, rfl⟩
    have hr₀B : r₀ ∈ B_side ∪ R_sub := Or.inr ⟨le_rfl, rfl⟩
    have hBR : IsPreconnected (B_side ∪ R_sub) :=
      hB_side.subset_closure subset_union_left (union_subset subset_closure hR_sub_clB)
    have hunion : (A_side ∪ R_sub) ∪ B_side = (A_side ∪ R_sub) ∪ (B_side ∪ R_sub) := by
      ext x; simp only [mem_union]; tauto
    rw [hunion]
    exact hAR.union' ⟨r₀, hr₀A, hr₀B⟩ hBR
  exact { isPreconnected_univ := h_univ, toNonempty := ⟨⟨(0, 0), R_ray_mem_X 0 le_rfl⟩⟩ }

lemma mem_closure_U_bounds {x : X} (hx : x ∈ closure U) : 1 ≤ x.1.2 ∨ x.1.2 ≤ -1 := by
  by_contra h
  push Not at h
  let S : Set X := {y : X | -1 < y.1.2 ∧ y.1.2 < 1}
  have hS_open : IsOpen S :=
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const)).preimage continuous_subtype_val
  have hS_disj : Disjoint S U := by
    rw [Set.disjoint_left]
    intro y hy hyU
    rcases hyU with h1 | h2 <;> linarith [hy.1, hy.2]
  have hnx : x ∉ closure U := by
    rw [mem_closure_iff]
    push Not
    exact ⟨S, hS_open, ⟨h.2, h.1⟩, hS_disj.inter_eq⟩
  exact hnx hx

lemma not_mem_U_bounds {x : X} (hx : x ∉ U) : -1 ≤ x.1.2 ∧ x.1.2 ≤ 1 := by
  dsimp [U] at hx
  push Not at hx
  exact ⟨hx.2, hx.1⟩

lemma not_mem_U_classify {x : X} (hx : x ∉ U) :
    x.1 ∈ R_ray ∨ (∃ m : ℕ, x.1 ∈ P m) ∨ (∃ m : ℕ, x.1 ∈ Q m) := by
  have hb := not_mem_U_bounds hx
  rcases x.2 with (((hA | hB) | hR) | hP) | hQ
  · exfalso; linarith [hA.2, hb.2]
  · exfalso; linarith [hB.2, hb.1]
  · exact Or.inl hR
  · exact Or.inr (Or.inl (mem_iUnion.mp hP))
  · exact Or.inr (Or.inr (mem_iUnion.mp hQ))

noncomputable def hiBound : ℕ → ℝ
  | 0 => 2
  | m + 1 => ((2 * ((m : ℝ) + 2))⁻¹ + (2 * ((m : ℝ) + 1))⁻¹) / 2

lemma hiBound_gt {m : ℕ} : (2 * ((m : ℝ) + 1))⁻¹ < hiBound m := by
  cases m with
  | zero =>
    dsimp [hiBound]
    norm_num
  | succ m =>
    dsimp [hiBound]
    push_cast
    have hlt : (2 * ((m : ℝ) + 1 + 1))⁻¹ < (2 * ((m : ℝ) + 1))⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) (by positivity)]
      linarith
    have heq : (2 * ((m : ℝ) + 2))⁻¹ = (2 * ((m : ℝ) + 1 + 1))⁻¹ := by ring_nf
    rw [heq]
    linarith

lemma hiBound_lt {m' m : ℕ} (hlt : m' < m) : hiBound m < (2 * ((m' : ℝ) + 1))⁻¹ := by
  cases m with
  | zero => omega
  | succ m =>
    dsimp [hiBound]
    have hm'm : (m' : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hlt)
    have h1 : (2 * ((m : ℝ) + 2))⁻¹ < (2 * ((m : ℝ) + 1))⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) (by positivity)]
      linarith
    have h2 : (2 * ((m : ℝ) + 1))⁻¹ ≤ (2 * ((m' : ℝ) + 1))⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      linarith
    linarith

def W (m : ℕ) : Set (ℝ × ℝ) :=
  {q | q.1 < (m : ℝ) + 3 / 2 ∧ (2 * ((m : ℝ) + 2))⁻¹ < q.2 ∧
       ((m : ℝ) + 1 / 2 < q.1 ∨ q.2 < hiBound m)}

lemma isOpen_W (m : ℕ) : IsOpen (W m) := by
  have h1 : IsOpen {q : ℝ × ℝ | q.1 < (m : ℝ) + 3 / 2} :=
    isOpen_lt continuous_fst continuous_const
  have h2 : IsOpen {q : ℝ × ℝ | (2 * ((m : ℝ) + 2))⁻¹ < q.2} :=
    isOpen_lt continuous_const continuous_snd
  have h3 : IsOpen {q : ℝ × ℝ | (m : ℝ) + 1 / 2 < q.1} :=
    isOpen_lt continuous_const continuous_fst
  have h4 : IsOpen {q : ℝ × ℝ | q.2 < hiBound m} :=
    isOpen_lt continuous_snd continuous_const
  exact h1.inter (h2.inter (h3.union h4))

lemma P_subset_W (m : ℕ) : P m ⊆ W m := by
  intro q hq
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hinv : (2 * ((m : ℝ) + 2))⁻¹ < (2 * ((m : ℝ) + 1))⁻¹ := by
    rw [inv_lt_inv₀ (by positivity) (by positivity)]
    linarith
  rcases hq with ⟨_, h1, h2⟩ | ⟨h1, h2, _⟩
  · refine ⟨by linarith, by linarith, Or.inr ?_⟩
    rw [h2]
    exact hiBound_gt
  · refine ⟨by linarith, by linarith, Or.inl (by linarith)⟩

lemma W_inter_X_not_U (m : ℕ) {x : X} (hxU : x ∉ U) (hxW : x.1 ∈ W m) : x.1 ∈ P m := by
  rcases not_mem_U_classify hxU with hR | ⟨m', hP'⟩ | ⟨m', hQ'⟩
  · exfalso
    have hpos : (0 : ℝ) < (2 * ((m : ℝ) + 2))⁻¹ := by positivity
    linarith [hR.2, hxW.2.1]
  · by_cases heq : m' = m
    · subst heq; exact hP'
    · exfalso
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hm' : (m' : ℝ) + 1 ≤ (m : ℝ) := by
          have : m' + 1 ≤ m := hlt
          exact_mod_cast this
        have hpb := mem_P_bounds hP'
        have hinv : (2 * ((m' : ℝ) + 1))⁻¹ ≥ (2 * ((m : ℝ) + 1))⁻¹ := by
          rw [ge_iff_le, inv_le_inv₀ (by positivity) (by positivity)]
          linarith
        rcases hxW.2.2 with hleft | hright
        · linarith [hpb.2.1]
        · have hhi := hiBound_lt hlt
          linarith [hpb.2.2.1]
      · have hm' : (m : ℝ) + 2 ≤ (m' : ℝ) + 1 := by
          have : m + 2 ≤ m' + 1 := Nat.succ_le_succ hgt
          exact_mod_cast this
        rcases hP' with ⟨_, _, hy⟩ | ⟨hx, _, _⟩
        · have hinv : (2 * ((m' : ℝ) + 1))⁻¹ ≤ (2 * ((m : ℝ) + 2))⁻¹ := by
            rw [inv_le_inv₀ (by positivity) (by positivity)]
            linarith
          linarith [hxW.2.1]
        · linarith [hxW.1]
  · exfalso
    have hq := mem_Q_neg_y hQ'
    have hpos : (0 : ℝ) < (2 * ((m : ℝ) + 2))⁻¹ := by positivity
    linarith [hq.2, hxW.2.1]

lemma layer_height_iso (k : ℕ) :
    IsOpen {w : OMA.S_mo_291783.layers U |
      ((k : ℝ) + 2)⁻¹ < w.1.1 ∧
      w.1.1 < (if k = 0 then (2 : ℝ) else ((k : ℝ))⁻¹)} := by
  have h1 : IsOpen {w : OMA.S_mo_291783.layers U | ((k : ℝ) + 2)⁻¹ < w.1.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
  have h2 : IsOpen {w : OMA.S_mo_291783.layers U |
      w.1.1 < (if k = 0 then (2 : ℝ) else ((k : ℝ))⁻¹)} :=
    isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
  exact h1.inter h2

lemma layer_height_mem (k : ℕ) :
    ((k : ℝ) + 2)⁻¹ < ((k : ℝ) + 1)⁻¹ ∧
    ((k : ℝ) + 1)⁻¹ < (if k = 0 then (2 : ℝ) else ((k : ℝ))⁻¹) := by
  constructor
  · rw [inv_lt_inv₀ (by positivity) (by positivity)]
    linarith
  · cases k with
    | zero => norm_num
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
        Nat.cast_one]
      rw [inv_lt_inv₀ (by positivity) (by positivity)]
      linarith

lemma layer_height_force {k : ℕ} {w : OMA.S_mo_291783.layers U}
    (h1 : ((k : ℝ) + 2)⁻¹ < w.1.1)
    (h2 : w.1.1 < (if k = 0 then (2 : ℝ) else ((k : ℝ))⁻¹)) :
    w.1.1 = ((k : ℝ) + 1)⁻¹ ∧ w.1.2 ∉ U := by
  rcases w.2 with ⟨hw0, _⟩ | ⟨⟨k', hk'⟩, hwU⟩
  · exfalso
    have hpos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
    linarith
  · rw [hk'] at h1 h2
    have hlt1 : (k' : ℝ) + 1 < (k : ℝ) + 2 := by
      rwa [inv_lt_inv₀ (by positivity) (by positivity)] at h1
    have hk'_le : k' ≤ k := by
      have hlt' : (k' : ℝ) < (k : ℝ) + 1 := by linarith
      exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp (by push_cast; exact hlt' : (k' : ℝ) < ((k + 1 : ℕ) : ℝ)))
    have hk_le : k ≤ k' := by
      cases k with
      | zero => exact Nat.zero_le _
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
          Nat.cast_one] at h2
        have hlt2 : (k : ℝ) + 1 < (k' : ℝ) + 1 := by
          rwa [inv_lt_inv₀ (by positivity) (by positivity)] at h2
        exact Nat.cast_lt.mp (by linarith : (k : ℝ) < (k' : ℝ))
    have heq : k' = k := le_antisymm hk'_le hk_le
    subst heq
    exact ⟨hk', hwU⟩

def targetA : Set (OMA.S_mo_291783.layers U) :=
  {z | (z.1.1 = 0 ∧ 0 < z.1.2.1.2) ∨
       (∃ k : ℕ, z.1.1 = ((k : ℝ) + 1)⁻¹ ∧ ∃ m ≤ k, z.1.2.1 ∈ P m)}

lemma isOpen_targetA : IsOpen targetA := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  rcases hz with ⟨hz0, hzy⟩ | ⟨k, hzk, m, hmk, hzm⟩
  · have hcl : z.1.2 ∈ closure U := by
      rcases z.2 with ⟨_, hc⟩ | ⟨⟨k, hk⟩, _⟩
      · exact hc
      · exfalso
        have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
        linarith
    have hy_ge1 : 1 ≤ z.1.2.1.2 := by
      rcases mem_closure_U_bounds hcl with h | h
      · exact h
      · exfalso; linarith
    rcases lt_or_eq_of_le hy_ge1 with hy_gt1 | hy_eq1
    · let S : Set (OMA.S_mo_291783.layers U) := {w | 1 < w.1.2.1.2}
      have hS_open : IsOpen S :=
        isOpen_lt continuous_const
          (continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
      refine mem_nhds_iff.mpr ⟨S, ?_, hS_open, hy_gt1⟩
      intro w hw
      have hwy : 1 < w.1.2.1.2 := hw
      have hwU : w.1.2 ∈ U := Or.inl hwy
      rcases w.2 with ⟨hw0, _⟩ | ⟨_, hwn⟩
      · exact Or.inl ⟨hw0, by linarith⟩
      · exact False.elim (hwn hwU)
    · have hz_not_U : z.1.2 ∉ U := by
        dsimp [U]; push Not; exact ⟨hy_eq1.symm.le, by linarith⟩
      obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, z.1.2.1 ∈ P m₀ := by
        rcases not_mem_U_classify hz_not_U with hR | hP | ⟨m', hQ⟩
        · exfalso; linarith [hR.2]
        · exact hP
        · exfalso; linarith [(mem_Q_neg_y hQ).2]
      have hzx : z.1.2.1.1 = (m₀ : ℝ) + 1 := by
        rcases hm₀ with ⟨_, _, hy⟩ | ⟨hx, _, _⟩
        · exfalso
          have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) + 1 := by positivity
          have : (2 * ((m₀ : ℝ) + 1))⁻¹ ≤ (2 : ℝ)⁻¹ := by
            rw [inv_le_inv₀ (by positivity) (by norm_num)]; linarith
          linarith
        · exact hx
      let S : Set (OMA.S_mo_291783.layers U) :=
        {w | w.1.1 < ((m₀ : ℝ) + 1 / 2)⁻¹ ∧
             |w.1.2.1.1 - ((m₀ : ℝ) + 1)| < 1 / 2 ∧
             (1 / 2 : ℝ) < w.1.2.1.2}
      have hS_open : IsOpen S := by
        have h1 : IsOpen {w : OMA.S_mo_291783.layers U | w.1.1 < ((m₀ : ℝ) + 1 / 2)⁻¹} :=
          isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
        have h2 : IsOpen {w : OMA.S_mo_291783.layers U |
            |w.1.2.1.1 - ((m₀ : ℝ) + 1)| < 1 / 2} := by
          have : {w : OMA.S_mo_291783.layers U | |w.1.2.1.1 - ((m₀ : ℝ) + 1)| < 1 / 2} =
              {w | ((m₀ : ℝ) + 1) - 1 / 2 < w.1.2.1.1 ∧
                   w.1.2.1.1 < ((m₀ : ℝ) + 1) + 1 / 2} := by
            ext w; simp only [mem_ofPred_eq, abs_sub_lt_iff]
            constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
          rw [this]
          exact (isOpen_lt continuous_const
            (continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))).inter
            (isOpen_lt
              (continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
              continuous_const)
        have h3 : IsOpen {w : OMA.S_mo_291783.layers U | (1 / 2 : ℝ) < w.1.2.1.2} :=
          isOpen_lt continuous_const
            (continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
        exact h1.inter (h2.inter h3)
      refine mem_nhds_iff.mpr ⟨S, ?_, hS_open, ?_⟩
      · intro w ⟨hw1, hw2, hw3⟩
        rcases w.2 with ⟨hw0, _⟩ | ⟨⟨k, hwk⟩, hwU⟩
        · exact Or.inl ⟨hw0, by linarith⟩
        · rw [hwk] at hw1
          have hmk' : m₀ ≤ k := by
            have hlt : (m₀ : ℝ) + 1 / 2 < (k : ℝ) + 1 := by
              rwa [inv_lt_inv₀ (by positivity) (by positivity)] at hw1
            have : (m₀ : ℝ) < (k : ℝ) + 1 / 2 := by linarith
            have : m₀ < k + 1 := by
              by_contra h
              push Not at h
              have : (k : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast h
              linarith
            omega
          have hwm' : ∃ m' : ℕ, w.1.2.1 ∈ P m' := by
            rcases not_mem_U_classify hwU with hR | hP | ⟨m', hQ⟩
            · exfalso; linarith [hR.2]
            · exact hP
            · exfalso; linarith [(mem_Q_neg_y hQ).2]
          rcases hwm' with ⟨m', hm'⟩
          have hwx : w.1.2.1.1 = (m' : ℝ) + 1 := by
            rcases hm' with ⟨_, _, hy⟩ | ⟨hx, _, _⟩
            · exfalso
              have hm'_pos : (0 : ℝ) < (m' : ℝ) + 1 := by positivity
              have : (2 * ((m' : ℝ) + 1))⁻¹ ≤ (2 : ℝ)⁻¹ := by
                rw [inv_le_inv₀ (by positivity) (by norm_num)]; linarith
              linarith
            · exact hx
          rw [hwx] at hw2
          have hm'_eq : m' = m₀ := by
            rw [abs_sub_lt_iff] at hw2
            have h1 : (m₀ : ℝ) - 1 / 2 < (m' : ℝ) := by linarith [hw2.2]
            have h2 : (m' : ℝ) < (m₀ : ℝ) + 1 / 2 := by linarith [hw2.1]
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (m' : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast hlt
              linarith
            · have : (m₀ : ℝ) + 1 ≤ (m' : ℝ) := by exact_mod_cast hgt
              linarith
          subst hm'_eq
          exact Or.inr ⟨k, hwk, m', hmk', hm'⟩
      · refine ⟨?_, ?_, ?_⟩
        · rw [hz0]; positivity
        · rw [hzx, sub_self, abs_zero]; norm_num
        · rw [← hy_eq1]; norm_num
  · let S : Set (OMA.S_mo_291783.layers U) :=
      {w | ((k : ℝ) + 2)⁻¹ < w.1.1 ∧
           w.1.1 < (if k = 0 then (2 : ℝ) else ((k : ℝ))⁻¹) ∧
           w.1.2.1 ∈ W m}
    have hS_open : IsOpen S := by
      have hW_sub : IsOpen {w : OMA.S_mo_291783.layers U | w.1.2.1 ∈ W m} :=
        (isOpen_W m).preimage (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
      have h1 : IsOpen {w : OMA.S_mo_291783.layers U | ((k : ℝ) + 2)⁻¹ < w.1.1} :=
        isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
      have h2 : IsOpen {w : OMA.S_mo_291783.layers U |
          w.1.1 < (if k = 0 then (2 : ℝ) else ((k : ℝ))⁻¹)} :=
        isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
      exact h1.inter (h2.inter hW_sub)
    refine mem_nhds_iff.mpr ⟨S, ?_, hS_open, ?_⟩
    · intro w ⟨hw1, hw2, hwW⟩
      obtain ⟨hwk, hwU⟩ := layer_height_force hw1 hw2
      exact Or.inr ⟨k, hwk, m, hmk, W_inter_X_not_U m hwU hwW⟩
    · have hm := layer_height_mem k
      rw [← hzk] at hm
      exact ⟨hm.1, hm.2, P_subset_W m hzm⟩

lemma isOpen_targetA_compl : IsOpen targetAᶜ := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  change z ∉ targetA at hz
  rcases z.2 with ⟨hz0, hcl⟩ | ⟨⟨k, hzk⟩, hzU⟩
  · have hzy : z.1.2.1.2 ≤ -1 := by
      rcases mem_closure_U_bounds hcl with h | h
      · exfalso
        exact hz (Or.inl ⟨hz0, by linarith⟩)
      · exact h
    let S : Set (OMA.S_mo_291783.layers U) := {w | w.1.2.1.2 < 0}
    have hS_open : IsOpen S :=
      isOpen_lt
        (continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
        continuous_const
    refine mem_nhds_iff.mpr ⟨S, ?_, hS_open, show z.1.2.1.2 < 0 by linarith⟩
    intro w hw hwA
    have hw' : w.1.2.1.2 < 0 := hw
    rcases hwA with ⟨_, hwy⟩ | ⟨_, _, m, _, hwm⟩
    · exact absurd hwy (not_lt.mpr hw'.le)
    · exact absurd (mem_P_pos_y hwm) (not_lt.mpr hw'.le)
  · have hno : ∀ m ≤ k, z.1.2.1 ∉ P m := fun m hm hzm => hz (Or.inr ⟨k, hzk, m, hm, hzm⟩)
    rcases not_mem_U_classify hzU with hR | ⟨m, hzm⟩ | ⟨m, hzm⟩
    · let S : Set (OMA.S_mo_291783.layers U) :=
        {w | ((k : ℝ) + 2)⁻¹ < w.1.1 ∧
             w.1.1 < (if k = 0 then (2 : ℝ) else ((k : ℝ))⁻¹) ∧
             w.1.2.1.2 < (2 * ((k : ℝ) + 1))⁻¹}
      have hS_open : IsOpen S := by
        have h1 : IsOpen {w : OMA.S_mo_291783.layers U | ((k : ℝ) + 2)⁻¹ < w.1.1} :=
          isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
        have h2 : IsOpen {w : OMA.S_mo_291783.layers U |
            w.1.1 < (if k = 0 then (2 : ℝ) else ((k : ℝ))⁻¹)} :=
          isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
        have h3 : IsOpen {w : OMA.S_mo_291783.layers U | w.1.2.1.2 < (2 * ((k : ℝ) + 1))⁻¹} :=
          isOpen_lt
            (continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
            continuous_const
        exact h1.inter (h2.inter h3)
      refine mem_nhds_iff.mpr ⟨S, ?_, hS_open, ?_⟩
      · intro w ⟨hw1, hw2, hw3⟩ hwA
        obtain ⟨hwk, _⟩ := layer_height_force hw1 hw2
        rcases hwA with ⟨hw0, _⟩ | ⟨k', hwk', m', hm'k', hwm'⟩
        · have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
          linarith
        · have hk_eq : k' = k :=
            Nat.cast_injective (by linarith [inv_injective (hwk.symm.trans hwk')] : (k' : ℝ) = (k : ℝ))
          have hm'k : m' ≤ k := hk_eq ▸ hm'k'
          have hlow := (mem_P_bounds hwm').2.2.1
          have hinv : (2 * ((k : ℝ) + 1))⁻¹ ≤ (2 * ((m' : ℝ) + 1))⁻¹ := by
            rw [inv_le_inv₀ (by positivity) (by positivity)]
            have : (m' : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hm'k
            linarith
          linarith
      · have hm := layer_height_mem k
        rw [← hzk] at hm
        exact ⟨hm.1, hm.2, by rw [hR.2]; positivity⟩
    · have hm_gt : k < m := by
        by_contra hle
        exact hno m (not_lt.mp hle) hzm
      let S : Set (OMA.S_mo_291783.layers U) :=
        {w | ((k : ℝ) + 2)⁻¹ < w.1.1 ∧
             w.1.1 < (if k = 0 then (2 : ℝ) else ((k : ℝ))⁻¹) ∧
             w.1.2.1 ∈ W m}
      have hS_open : IsOpen S := by
        have hW_sub : IsOpen {w : OMA.S_mo_291783.layers U | w.1.2.1 ∈ W m} :=
          (isOpen_W m).preimage (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
        have h1 : IsOpen {w : OMA.S_mo_291783.layers U | ((k : ℝ) + 2)⁻¹ < w.1.1} :=
          isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
        have h2 : IsOpen {w : OMA.S_mo_291783.layers U |
            w.1.1 < (if k = 0 then (2 : ℝ) else ((k : ℝ))⁻¹)} :=
          isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
        exact h1.inter (h2.inter hW_sub)
      refine mem_nhds_iff.mpr ⟨S, ?_, hS_open, ?_⟩
      · intro w ⟨hw1, hw2, hwW⟩ hwA
        obtain ⟨hwk, hwU⟩ := layer_height_force hw1 hw2
        have hwm : w.1.2.1 ∈ P m := W_inter_X_not_U m hwU hwW
        rcases hwA with ⟨hw0, _⟩ | ⟨k', hwk', m', hm'k', hwm'⟩
        · have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
          linarith
        · have hk_eq : k' = k :=
            Nat.cast_injective (by linarith [inv_injective (hwk.symm.trans hwk')] : (k' : ℝ) = (k : ℝ))
          subst hk_eq
          have hne : m ≠ m' := ne_of_gt (lt_of_le_of_lt hm'k' hm_gt)
          exact (P_disjoint hne).notMem_of_mem_left hwm hwm'
      · have hm := layer_height_mem k
        rw [← hzk] at hm
        exact ⟨hm.1, hm.2, P_subset_W m hzm⟩
    · let S : Set (OMA.S_mo_291783.layers U) :=
        {w | ((k : ℝ) + 2)⁻¹ < w.1.1 ∧
             w.1.1 < (if k = 0 then (2 : ℝ) else ((k : ℝ))⁻¹) ∧
             w.1.2.1.2 < (2 * ((k : ℝ) + 1))⁻¹}
      have hS_open : IsOpen S := by
        have h1 : IsOpen {w : OMA.S_mo_291783.layers U | ((k : ℝ) + 2)⁻¹ < w.1.1} :=
          isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
        have h2 : IsOpen {w : OMA.S_mo_291783.layers U |
            w.1.1 < (if k = 0 then (2 : ℝ) else ((k : ℝ))⁻¹)} :=
          isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
        have h3 : IsOpen {w : OMA.S_mo_291783.layers U | w.1.2.1.2 < (2 * ((k : ℝ) + 1))⁻¹} :=
          isOpen_lt
            (continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
            continuous_const
        exact h1.inter (h2.inter h3)
      refine mem_nhds_iff.mpr ⟨S, ?_, hS_open, ?_⟩
      · intro w ⟨hw1, hw2, hw3⟩ hwA
        obtain ⟨hwk, _⟩ := layer_height_force hw1 hw2
        rcases hwA with ⟨hw0, _⟩ | ⟨k', hwk', m', hm'k', hwm'⟩
        · have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
          linarith
        · have hk_eq : k' = k :=
            Nat.cast_injective (by linarith [inv_injective (hwk.symm.trans hwk')] : (k' : ℝ) = (k : ℝ))
          have hm'k : m' ≤ k := hk_eq ▸ hm'k'
          have hlow := (mem_P_bounds hwm').2.2.1
          have hinv : (2 * ((k : ℝ) + 1))⁻¹ ≤ (2 * ((m' : ℝ) + 1))⁻¹ := by
            rw [inv_le_inv₀ (by positivity) (by positivity)]
            have : (m' : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hm'k
            linarith
          linarith
      · have hm := layer_height_mem k
        rw [← hzk] at hm
        have hqy := (mem_Q_neg_y hzm).2
        have hkpos : (0 : ℝ) < (2 * ((k : ℝ) + 1))⁻¹ := by positivity
        exact ⟨hm.1, hm.2, by linarith⟩

lemma isClopen_targetA : IsClopen targetA :=
  ⟨isOpen_compl_iff.mp isOpen_targetA_compl, isOpen_targetA⟩

lemma targetA_inter_base_nonempty :
    (targetA ∩ OMA.S_mo_291783.base U).Nonempty := by
  let x₀ : X := ⟨(0, 2), U_A_mem_X ⟨le_rfl, by norm_num⟩⟩
  have hx₀U : x₀ ∈ closure U := subset_closure (Or.inl (by norm_num : (1 : ℝ) < 2))
  let z₀ : OMA.S_mo_291783.layers U := ⟨(0, x₀), Or.inl ⟨rfl, hx₀U⟩⟩
  refine ⟨z₀, Or.inl ⟨rfl, by norm_num⟩, rfl⟩

lemma not_base_subset_targetA : ¬ OMA.S_mo_291783.base U ⊆ targetA := by
  intro hsub
  let x₁ : X := ⟨(0, -2), U_B_mem_X ⟨le_rfl, by norm_num⟩⟩
  have hx₁U : x₁ ∈ closure U := subset_closure (Or.inr (by norm_num : (-2 : ℝ) < -1))
  let z₁ : OMA.S_mo_291783.layers U := ⟨(0, x₁), Or.inl ⟨rfl, hx₁U⟩⟩
  have hz₁ : z₁ ∈ targetA := hsub rfl
  rcases hz₁ with ⟨_, hpos⟩ | ⟨k, hk, _, _, _⟩
  · change (0 : ℝ) < (-2 : ℝ) at hpos
    linarith
  · have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    change (0 : ℝ) = ((k : ℝ) + 1)⁻¹ at hk
    linarith

end Counterexample291783

theorem OMA.solution : type_of% @OMA.S_mo_291783.main := by
  intro h
  have hsub := h Counterexample291783.X Counterexample291783.U Counterexample291783.isOpen_U
    Counterexample291783.targetA Counterexample291783.isClopen_targetA
    Counterexample291783.targetA_inter_base_nonempty
  exact Counterexample291783.not_base_subset_targetA hsub
