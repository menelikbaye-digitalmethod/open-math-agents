import OMAStatements.S_mo_173347

open OMA.S_mo_173347 MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace OMA.P_mo_173347

lemma isProb_unitSquare (i j : ℕ) : IsProbabilityMeasure (volume.restrict (unitSquare i j)) := by
  constructor
  rw [Measure.restrict_apply_univ, unitSquare, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc]
  norm_num

lemma isProb_gridMeasure (n : ℕ) : IsProbabilityMeasure (gridMeasure n) := by
  have : ∀ c : Fin n × Fin n, IsProbabilityMeasure (volume.restrict (unitSquare c.1 c.2)) :=
    fun c => isProb_unitSquare c.1 c.2
  constructor
  have hpi : (Set.univ.pi fun _ : Fin n × Fin n => (Set.univ : Set (ℝ × ℝ))) = Set.univ :=
    Set.pi_univ _
  rw [gridMeasure, ← hpi, Measure.pi_pi]
  simp

lemma gridMeasure_support (n : ℕ) :
    gridMeasure n (Set.univ.pi fun c : Fin n × Fin n => unitSquare c.1 c.2) = 1 := by
  have : ∀ c : Fin n × Fin n, IsProbabilityMeasure (volume.restrict (unitSquare c.1 c.2)) :=
    fun c => isProb_unitSquare c.1 c.2
  rw [gridMeasure, Measure.pi_pi]
  have h1 : ∀ c : Fin n × Fin n, (volume.restrict (unitSquare c.1 c.2)) (unitSquare c.1 c.2) = 1 := by
    intro c
    rw [unitSquare, Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc), Set.inter_self,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num
  simp [h1]

lemma connProb_eq_one_of_subset {n : ℕ} {r : ℝ}
    (h : Set.univ.pi (fun c : Fin n × Fin n => unitSquare c.1 c.2) ⊆
      {X | (connGraph X r).Connected}) :
    connProb n r = 1 := by
  have := isProb_gridMeasure n
  have h1 : (1 : ℝ≥0∞) ≤ gridMeasure n {X | (connGraph X r).Connected} := by
    calc (1 : ℝ≥0∞) = gridMeasure n (Set.univ.pi fun c => unitSquare c.1 c.2) :=
          (gridMeasure_support n).symm
      _ ≤ gridMeasure n {X | (connGraph X r).Connected} := measure_mono h
  have hle : gridMeasure n {X | (connGraph X r).Connected} ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have heq : gridMeasure n {X | (connGraph X r).Connected} = 1 := le_antisymm hle h1
  simp [connProb, Measure.real, heq]

lemma connProb_eq_zero_of_disjoint {n : ℕ} {r : ℝ}
    (h : Disjoint (Set.univ.pi (fun c : Fin n × Fin n => unitSquare c.1 c.2))
      {X | (connGraph X r).Connected}) :
    connProb n r = 0 := by
  have := isProb_gridMeasure n
  have hm : MeasurableSet (Set.univ.pi fun c : Fin n × Fin n => unitSquare c.1 c.2) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc.prod measurableSet_Icc
  have h0 : gridMeasure n {X | (connGraph X r).Connected} = 0 := by
    refine le_antisymm ?_ bot_le
    calc gridMeasure n {X | (connGraph X r).Connected}
        ≤ gridMeasure n (Set.univ.pi fun c => unitSquare c.1 c.2)ᶜ :=
          measure_mono h.subset_compl_left
      _ = 1 - gridMeasure n (Set.univ.pi fun c => unitSquare c.1 c.2) := prob_compl_eq_one_sub hm
      _ = 0 := by rw [gridMeasure_support]; simp
  simp [connProb, Measure.real, h0]

lemma euclidDist_comm (p q : ℝ × ℝ) : euclidDist p q = euclidDist q p := by
  unfold euclidDist
  congr 1
  ring

lemma abs_sub_le_euclidDist {p q : ℝ × ℝ} :
    |p.1 - q.1| ≤ euclidDist p q ∧ |p.2 - q.2| ≤ euclidDist p q := by
  unfold euclidDist
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

lemma euclidDist_le_sqrt5_of_adj {n : ℕ} {X : Fin n × Fin n → ℝ × ℝ}
    (hX : ∀ c, X c ∈ unitSquare c.1 c.2) {c₁ c₂ : Fin n × Fin n}
    (h1 : ((c₁.1 : ℤ) - c₂.1).natAbs + ((c₁.2 : ℤ) - c₂.2).natAbs = 1) :
    euclidDist (X c₁) (X c₂) ≤ Real.sqrt 5 := by
  have hx₁ := (hX c₁).1
  have hy₁ := (hX c₁).2
  have hx₂ := (hX c₂).1
  have hy₂ := (hX c₂).2
  simp only [Set.mem_Icc] at hx₁ hy₁ hx₂ hy₂
  unfold euclidDist
  apply Real.sqrt_le_sqrt
  have hcas : ((c₁.1 : ℕ) = c₂.1 + 1 ∧ c₁.2 = c₂.2) ∨ (c₁.1.1 + 1 = c₂.1.1 ∧ c₁.2 = c₂.2) ∨
      (c₁.1 = c₂.1 ∧ (c₁.2 : ℕ) = c₂.2 + 1) ∨ (c₁.1 = c₂.1 ∧ c₁.2.1 + 1 = c₂.2.1) := by
    rcases (by omega : (c₁.1 : ℤ) - c₂.1 = 1 ∧ c₁.2 = c₂.2 ∨
        (c₁.1 : ℤ) - c₂.1 = -1 ∧ c₁.2 = c₂.2 ∨
        c₁.1 = c₂.1 ∧ (c₁.2 : ℤ) - c₂.2 = 1 ∨
        c₁.1 = c₂.1 ∧ (c₁.2 : ℤ) - c₂.2 = -1) with h | h | h | h
    · left; exact ⟨by omega, h.2⟩
    · right; left; exact ⟨by omega, h.2⟩
    · right; right; left; exact ⟨h.1, by omega⟩
    · right; right; right; exact ⟨h.1, by omega⟩
  rcases hcas with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have ha' : (c₁.1 : ℝ) = (c₂.1 : ℝ) + 1 := by exact_mod_cast ha
    have hb' : (c₁.2 : ℝ) = (c₂.2 : ℝ) := by rw [hb]
    nlinarith
  · have ha' : (c₁.1 : ℝ) + 1 = (c₂.1 : ℝ) := by exact_mod_cast ha
    have hb' : (c₁.2 : ℝ) = (c₂.2 : ℝ) := by rw [hb]
    nlinarith
  · have ha' : (c₁.1 : ℝ) = (c₂.1 : ℝ) := by rw [ha]
    have hb' : (c₁.2 : ℝ) = (c₂.2 : ℝ) + 1 := by exact_mod_cast hb
    nlinarith
  · have ha' : (c₁.1 : ℝ) = (c₂.1 : ℝ) := by rw [ha]
    have hb' : (c₁.2 : ℝ) + 1 = (c₂.2 : ℝ) := by exact_mod_cast hb
    nlinarith

lemma connected_of_sqrt5_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : Real.sqrt 5 ≤ r)
    {X : Fin n × Fin n → ℝ × ℝ} (hX : ∀ c, X c ∈ unitSquare c.1 c.2) :
    (connGraph X r).Connected := by
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  let z₀ : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  have hcol : ∀ (i : ℕ) (hi : i < n) (j : Fin n),
      (connGraph X r).Reachable (⟨i, hi⟩, j) (⟨0, hn⟩, j) := by
    intro i
    induction i with
    | zero => intro hi j; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hi j
      have hk : k < n := Nat.lt_of_succ_lt hi
      have hadj : (connGraph X r).Adj (⟨k + 1, hi⟩, j) (⟨k, hk⟩, j) := by
        rw [connGraph, SimpleGraph.fromRel_adj]
        refine ⟨by intro h; have := congrArg (fun x => x.1.1) h; simp at this, Or.inl ?_⟩
        exact (euclidDist_le_sqrt5_of_adj hX (by simp)).trans hr
      exact hadj.reachable.trans (ih hk j)
  have hrow : ∀ (j : ℕ) (hj : j < n),
      (connGraph X r).Reachable (⟨0, hn⟩, ⟨j, hj⟩) z₀ := by
    intro j
    induction j with
    | zero => intro hj; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hj
      have hk : k < n := Nat.lt_of_succ_lt hj
      have hadj : (connGraph X r).Adj (⟨0, hn⟩, ⟨k + 1, hj⟩) (⟨0, hn⟩, ⟨k, hk⟩) := by
        rw [connGraph, SimpleGraph.fromRel_adj]
        refine ⟨by intro h; have := congrArg (fun x => x.2.1) h; simp at this, Or.inl ?_⟩
        exact (euclidDist_le_sqrt5_of_adj hX (by simp)).trans hr
      exact hadj.reachable.trans (ih hk)
  refine ⟨fun u v => ?_⟩
  have hu : (connGraph X r).Reachable u z₀ := (hcol u.1.1 u.1.2 u.2).trans (hrow u.2.1 u.2.2)
  have hv : (connGraph X r).Reachable v z₀ := (hcol v.1.1 v.1.2 v.2).trans (hrow v.2.1 v.2.2)
  exact hu.trans hv.symm

lemma adj_coord_bound {n : ℕ} {X : Fin n × Fin n → ℝ × ℝ} {r : ℝ}
    (hr : r < 1 / 3) (hX : ∀ c, X c ∈ unitSquare c.1 c.2)
    {a b : Fin n × Fin n} (hab : (connGraph X r).Adj a b) :
    ((a.1.1 ≤ b.1.1 + 1 ∧ b.1.1 ≤ a.1.1 + 1) ∧
      (b.1.1 = a.1.1 + 1 → |(X a).1 - ((a.1.1 : ℤ) + 1)| ≤ r) ∧
      (a.1.1 = b.1.1 + 1 → |(X a).1 - (a.1.1 : ℤ)| ≤ r)) ∧
    ((a.2.1 ≤ b.2.1 + 1 ∧ b.2.1 ≤ a.2.1 + 1) ∧
      (b.2.1 = a.2.1 + 1 → |(X a).2 - ((a.2.1 : ℤ) + 1)| ≤ r) ∧
      (a.2.1 = b.2.1 + 1 → |(X a).2 - (a.2.1 : ℤ)| ≤ r)) := by
  rw [connGraph, SimpleGraph.fromRel_adj] at hab
  have hdist : euclidDist (X a) (X b) ≤ r := by
    rcases hab.2 with h | h
    · exact h
    · rwa [euclidDist_comm] at h
  have hd1 := (abs_sub_le_euclidDist (p := X a) (q := X b)).1.trans hdist
  have hd2 := (abs_sub_le_euclidDist (p := X a) (q := X b)).2.trans hdist
  have hxa := (hX a).1; have hya := (hX a).2
  have hxb := (hX b).1; have hyb := (hX b).2
  simp only [Set.mem_Icc] at hxa hya hxb hyb
  rw [abs_le] at hd1 hd2
  constructor
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · by_contra hlt
      have hge : (b.1.1 : ℝ) + 2 ≤ a.1.1 := by exact_mod_cast (by omega : b.1.1 + 2 ≤ a.1.1)
      linarith
    · by_contra hlt
      have hge : (a.1.1 : ℝ) + 2 ≤ b.1.1 := by exact_mod_cast (by omega : a.1.1 + 2 ≤ b.1.1)
      linarith
    · intro h
      have h' : (b.1.1 : ℝ) = a.1.1 + 1 := by exact_mod_cast h
      rw [abs_le]; push_cast; constructor <;> linarith
    · intro h
      have h' : (a.1.1 : ℝ) = b.1.1 + 1 := by exact_mod_cast h
      rw [abs_le]; push_cast; constructor <;> linarith
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · by_contra hlt
      have hge : (b.2.1 : ℝ) + 2 ≤ a.2.1 := by exact_mod_cast (by omega : b.2.1 + 2 ≤ a.2.1)
      linarith
    · by_contra hlt
      have hge : (a.2.1 : ℝ) + 2 ≤ b.2.1 := by exact_mod_cast (by omega : a.2.1 + 2 ≤ b.2.1)
      linarith
    · intro h
      have h' : (b.2.1 : ℝ) = a.2.1 + 1 := by exact_mod_cast h
      rw [abs_le]; push_cast; constructor <;> linarith
    · intro h
      have h' : (a.2.1 : ℝ) = b.2.1 + 1 := by exact_mod_cast h
      rw [abs_le]; push_cast; constructor <;> linarith

lemma deg_ge_two_near_lattice {n : ℕ} {X : Fin n × Fin n → ℝ × ℝ} {r : ℝ}
    (hr : r < 1 / 3) (hX : ∀ c, X c ∈ unitSquare c.1 c.2)
    {a b c : Fin n × Fin n} (hab : (connGraph X r).Adj a b) (hac : (connGraph X r).Adj a c)
    (hbc : b ≠ c) :
    ∃ k l : ℤ, |(X a).1 - k| ≤ r ∧ |(X a).2 - l| ≤ r := by
  have hb := adj_coord_bound hr hX hab
  have hc := adj_coord_bound hr hX hac
  have h1 : b.1.1 ≠ a.1.1 ∨ c.1.1 ≠ a.1.1 := by
    by_contra h
    push Not at h
    have hb2 : b.2.1 ≠ a.2.1 := fun h2 => hab.ne (Prod.ext (Fin.ext h.1.symm) (Fin.ext h2.symm))
    have hc2 : c.2.1 ≠ a.2.1 := fun h2 => hac.ne (Prod.ext (Fin.ext h.2.symm) (Fin.ext h2.symm))
    have hbc2 : b.2.1 ≠ c.2.1 := fun h2 => hbc (Prod.ext (Fin.ext (h.1.trans h.2.symm)) (Fin.ext h2))
    have : (b.2.1 = a.2.1 + 1 ∧ a.2.1 = c.2.1 + 1) ∨ (c.2.1 = a.2.1 + 1 ∧ a.2.1 = b.2.1 + 1) := by
      omega
    rcases this with ⟨hba, hac'⟩ | ⟨hca, hab'⟩
    · have h1' := hb.2.2.1 hba; have h2' := hc.2.2.2 hac'
      rw [abs_le] at h1' h2'; push_cast at h1' h2'; linarith
    · have h1' := hc.2.2.1 hca; have h2' := hb.2.2.2 hab'
      rw [abs_le] at h1' h2'; push_cast at h1' h2'; linarith
  have h2 : b.2.1 ≠ a.2.1 ∨ c.2.1 ≠ a.2.1 := by
    by_contra h
    push Not at h
    have hb1 : b.1.1 ≠ a.1.1 := fun h1' => hab.ne (Prod.ext (Fin.ext h1'.symm) (Fin.ext h.1.symm))
    have hc1 : c.1.1 ≠ a.1.1 := fun h1' => hac.ne (Prod.ext (Fin.ext h1'.symm) (Fin.ext h.2.symm))
    have hbc1 : b.1.1 ≠ c.1.1 := fun h1' => hbc (Prod.ext (Fin.ext h1') (Fin.ext (h.1.trans h.2.symm)))
    have : (b.1.1 = a.1.1 + 1 ∧ a.1.1 = c.1.1 + 1) ∨ (c.1.1 = a.1.1 + 1 ∧ a.1.1 = b.1.1 + 1) := by
      omega
    rcases this with ⟨hba, hac'⟩ | ⟨hca, hab'⟩
    · have h1' := hb.1.2.1 hba; have h2' := hc.1.2.2 hac'
      rw [abs_le] at h1' h2'; push_cast at h1' h2'; linarith
    · have h1' := hc.1.2.1 hca; have h2' := hb.1.2.2 hab'
      rw [abs_le] at h1' h2'; push_cast at h1' h2'; linarith
  have hk : ∃ k : ℤ, |(X a).1 - k| ≤ r := by
    rcases h1 with hne | hne
    · rcases (by omega : b.1.1 = a.1.1 + 1 ∨ a.1.1 = b.1.1 + 1) with he | he
      · exact ⟨a.1.1 + 1, by simpa using hb.1.2.1 he⟩
      · exact ⟨a.1.1, hb.1.2.2 he⟩
    · rcases (by omega : c.1.1 = a.1.1 + 1 ∨ a.1.1 = c.1.1 + 1) with he | he
      · exact ⟨a.1.1 + 1, by simpa using hc.1.2.1 he⟩
      · exact ⟨a.1.1, hc.1.2.2 he⟩
  have hl : ∃ l : ℤ, |(X a).2 - l| ≤ r := by
    rcases h2 with hne | hne
    · rcases (by omega : b.2.1 = a.2.1 + 1 ∨ a.2.1 = b.2.1 + 1) with he | he
      · exact ⟨a.2.1 + 1, by simpa using hb.2.2.1 he⟩
      · exact ⟨a.2.1, hb.2.2.2 he⟩
    · rcases (by omega : c.2.1 = a.2.1 + 1 ∨ a.2.1 = c.2.1 + 1) with he | he
      · exact ⟨a.2.1 + 1, by simpa using hc.2.2.1 he⟩
      · exact ⟨a.2.1, hc.2.2.2 he⟩
  exact ⟨hk.choose, hl.choose, hk.choose_spec, hl.choose_spec⟩

lemma lattice_unique_of_adj {n : ℕ} {X : Fin n × Fin n → ℝ × ℝ} {r : ℝ}
    (hr : r < 1 / 3) {a b : Fin n × Fin n} (hab : (connGraph X r).Adj a b)
    {k₁ k₂ l₁ l₂ : ℤ}
    (ha : |(X a).1 - k₁| ≤ r ∧ |(X a).2 - l₁| ≤ r)
    (hb : |(X b).1 - k₂| ≤ r ∧ |(X b).2 - l₂| ≤ r) :
    k₁ = k₂ ∧ l₁ = l₂ := by
  rw [connGraph, SimpleGraph.fromRel_adj] at hab
  have hdist : euclidDist (X a) (X b) ≤ r := by
    rcases hab.2 with h | h
    · exact h
    · rwa [euclidDist_comm] at h
  have hd1 := (abs_sub_le_euclidDist (p := X a) (q := X b)).1.trans hdist
  have hd2 := (abs_sub_le_euclidDist (p := X a) (q := X b)).2.trans hdist
  constructor
  · have hlt : |(k₁ : ℝ) - k₂| < 1 := by
      have : |(k₁ : ℝ) - k₂| ≤ |(X a).1 - k₁| + |(X a).1 - (X b).1| + |(X b).1 - k₂| := by
        calc |(k₁ : ℝ) - k₂|
            = |((k₁ : ℝ) - (X a).1) + ((X a).1 - (X b).1) + ((X b).1 - k₂)| := by ring_nf
          _ ≤ |(k₁ : ℝ) - (X a).1| + |(X a).1 - (X b).1| + |(X b).1 - k₂| := by
              exact (abs_add_three _ _ _).trans_eq rfl
          _ = |(X a).1 - k₁| + |(X a).1 - (X b).1| + |(X b).1 - k₂| := by rw [abs_sub_comm]
      linarith
    rw [abs_lt] at hlt
    have : k₁ - k₂ = 0 := by
      have hlt' : (-1 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ) ∧ ((k₁ - k₂ : ℤ) : ℝ) < 1 := by
        push_cast; exact hlt
      have h1 : (-1 : ℤ) < k₁ - k₂ := by exact_mod_cast hlt'.1
      have h2 : k₁ - k₂ < (1 : ℤ) := by exact_mod_cast hlt'.2
      omega
    omega
  · have hlt : |(l₁ : ℝ) - l₂| < 1 := by
      have : |(l₁ : ℝ) - l₂| ≤ |(X a).2 - l₁| + |(X a).2 - (X b).2| + |(X b).2 - l₂| := by
        calc |(l₁ : ℝ) - l₂|
            = |((l₁ : ℝ) - (X a).2) + ((X a).2 - (X b).2) + ((X b).2 - l₂)| := by ring_nf
          _ ≤ |(l₁ : ℝ) - (X a).2| + |(X a).2 - (X b).2| + |(X b).2 - l₂| := by
              exact (abs_add_three _ _ _).trans_eq rfl
          _ = |(X a).2 - l₁| + |(X a).2 - (X b).2| + |(X b).2 - l₂| := by rw [abs_sub_comm]
      linarith
    rw [abs_lt] at hlt
    have : l₁ - l₂ = 0 := by
      have hlt' : (-1 : ℝ) < ((l₁ - l₂ : ℤ) : ℝ) ∧ ((l₁ - l₂ : ℤ) : ℝ) < 1 := by
        push_cast; exact hlt
      have h1 : (-1 : ℤ) < l₁ - l₂ := by exact_mod_cast hlt'.1
      have h2 : l₁ - l₂ < (1 : ℤ) := by exact_mod_cast hlt'.2
      omega
    omega

lemma isPath_near_lattice {n : ℕ} {X : Fin n × Fin n → ℝ × ℝ} {r : ℝ}
    (hr : r < 1 / 3) (hX : ∀ c, X c ∈ unitSquare c.1 c.2)
    {a b : Fin n × Fin n} (p : (connGraph X r).Walk a b) (hp : p.IsPath)
    {k l : ℤ} (hka : |(X a).1 - k| ≤ r ∧ |(X a).2 - l| ≤ r) :
    |(X b).1 - k| ≤ 2 * r ∧ |(X b).2 - l| ≤ 2 * r := by
  induction p with
  | nil =>
    have hr0 : 0 ≤ r := (abs_nonneg _).trans hka.1
    exact ⟨by linarith, by linarith⟩
  | @cons a v b h q ih =>
    cases q with
    | nil =>
      rw [connGraph, SimpleGraph.fromRel_adj] at h
      have hdist : euclidDist (X a) (X v) ≤ r := by
        rcases h.2 with hd | hd
        · exact hd
        · rwa [euclidDist_comm] at hd
      have hd1 := (abs_sub_le_euclidDist (p := X a) (q := X v)).1.trans hdist
      have hd2 := (abs_sub_le_euclidDist (p := X a) (q := X v)).2.trans hdist
      constructor
      · calc |(X v).1 - k| = |((X v).1 - (X a).1) + ((X a).1 - k)| := by ring_nf
          _ ≤ |(X v).1 - (X a).1| + |(X a).1 - k| := abs_add_le _ _
          _ = |(X a).1 - (X v).1| + |(X a).1 - k| := by rw [abs_sub_comm]
          _ ≤ r + r := add_le_add hd1 hka.1
          _ = 2 * r := by ring
      · calc |(X v).2 - l| = |((X v).2 - (X a).2) + ((X a).2 - l)| := by ring_nf
          _ ≤ |(X v).2 - (X a).2| + |(X a).2 - l| := abs_add_le _ _
          _ = |(X a).2 - (X v).2| + |(X a).2 - l| := by rw [abs_sub_comm]
          _ ≤ r + r := add_le_add hd2 hka.2
          _ = 2 * r := by ring
    | @cons _ w _ h₂ q₂ =>
      have haw : a ≠ w := by
        have hnd := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
        exact fun heq => hnd.1 (Or.inr (heq ▸ SimpleGraph.Walk.start_mem_support q₂))
      obtain ⟨k', l', hkl'⟩ := deg_ge_two_near_lattice hr hX h.symm h₂ haw
      obtain ⟨hk_eq, hl_eq⟩ := lattice_unique_of_adj hr h hka hkl'
      subst hk_eq hl_eq
      exact ih hp.of_cons hkl'

lemma component_encard_le_four {n : ℕ} {r : ℝ} (hr : r < 1 / 3)
    {X : Fin n × Fin n → ℝ × ℝ} (hX : ∀ c, X c ∈ unitSquare c.1 c.2) (c : Fin n × Fin n) :
    ({v | (connGraph X r).Reachable c v} : Set (Fin n × Fin n)).encard ≤ 4 := by
  let S : Set (Fin n × Fin n) := {v | (connGraph X r).Reachable c v}
  by_cases hdeg : ∃ a ∈ S, ∃ y z, y ≠ z ∧ (connGraph X r).Adj a y ∧ (connGraph X r).Adj a z
  · obtain ⟨a, ha, y, z, hyz, hay, haz⟩ := hdeg
    obtain ⟨k, l, hkl⟩ := deg_ge_two_near_lattice hr hX hay haz hyz
    let T : Finset (ℤ × ℤ) := ({k - 1, k} : Finset ℤ) ×ˢ ({l - 1, l} : Finset ℤ)
    have hT : (T : Set (ℤ × ℤ)).encard ≤ 4 := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      norm_cast
      exact (Finset.card_product _ _).trans_le (Nat.mul_le_mul Finset.card_le_two Finset.card_le_two)
    have hmap : Set.MapsTo (fun v : Fin n × Fin n => ((v.1.1 : ℤ), (v.2.1 : ℤ))) S (T : Set (ℤ × ℤ)) := by
      intro b hb
      have hreach : (connGraph X r).Reachable a b := ha.symm.trans hb
      obtain ⟨w⟩ := hreach
      have hb_near := isPath_near_lattice hr hX w.toPath.1 w.toPath.2 hkl
      have hxb := (hX b).1; have hyb := (hX b).2
      simp only [Set.mem_Icc] at hxb hyb
      rw [abs_le, abs_le] at hb_near
      have hx1 : (b.1.1 : ℤ) ∈ ({k - 1, k} : Finset ℤ) := by
        have hlt1 : (k : ℝ) - 2 < b.1.1 := by linarith
        have hlt2 : (b.1.1 : ℝ) < k + 1 := by linarith
        have hi1 : k - 2 < (b.1.1 : ℤ) := by exact_mod_cast hlt1
        have hi2 : (b.1.1 : ℤ) < k + 1 := by exact_mod_cast hlt2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hy1 : (b.2.1 : ℤ) ∈ ({l - 1, l} : Finset ℤ) := by
        have hlt1 : (l : ℝ) - 2 < b.2.1 := by linarith
        have hlt2 : (b.2.1 : ℝ) < l + 1 := by linarith
        have hi1 : l - 2 < (b.2.1 : ℤ) := by exact_mod_cast hlt1
        have hi2 : (b.2.1 : ℤ) < l + 1 := by exact_mod_cast hlt2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hx1, hy1⟩)
    have hinj : Set.InjOn (fun v : Fin n × Fin n => ((v.1.1 : ℤ), (v.2.1 : ℤ))) S := by
      intro u _ v _ huv
      simp only [Prod.mk.injEq, Int.natCast_inj] at huv
      exact Prod.ext (Fin.ext huv.1) (Fin.ext huv.2)
    exact (Set.encard_le_encard_of_injOn hmap hinj).trans hT
  · push Not at hdeg
    have hsub : S ⊆ insert c {v | (connGraph X r).Adj c v} := by
      intro b hb
      obtain ⟨w⟩ := hb
      have hw : ∀ {u v : Fin n × Fin n} (p : (connGraph X r).Walk u v), p.IsPath →
          u ∈ S → u = v ∨ (connGraph X r).Adj u v := by
        intro u v p hp hu
        cases p with
        | nil => exact Or.inl rfl
        | @cons _ x _ h₁ q₁ =>
          cases q₁ with
          | nil => exact Or.inr h₁
          | @cons _ y _ h₂ q₂ =>
            exfalso
            have hxS : x ∈ S := hu.trans h₁.reachable
            have huy : u ≠ y := by
              have hnd := hp.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
              exact fun heq => hnd.1 (Or.inr (heq ▸ SimpleGraph.Walk.start_mem_support q₂))
            exact hdeg x hxS u y huy h₁.symm h₂
      rcases hw w.toPath.1 w.toPath.2 (SimpleGraph.Reachable.refl c) with heq | hadj
      · exact Set.mem_insert_iff.mpr (Or.inl heq.symm)
      · exact Set.mem_insert_of_mem c hadj
    have hsub1 : ({v | (connGraph X r).Adj c v} : Set (Fin n × Fin n)).encard ≤ 1 := by
      by_cases hex : ∃ v₀, (connGraph X r).Adj c v₀
      · obtain ⟨v₀, hv₀⟩ := hex
        have hsubv : {v | (connGraph X r).Adj c v} ⊆ {v₀} := fun y hy => by
          by_contra hy0
          exact hdeg c (SimpleGraph.Reachable.refl c) y v₀ hy0 hy hv₀
        exact (Set.encard_le_encard hsubv).trans_eq (Set.encard_singleton v₀)
      · have hempty : {v | (connGraph X r).Adj c v} = ∅ := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun hv => hex ⟨v, hv⟩
        rw [hempty, Set.encard_empty]
        exact bot_le
    calc S.encard ≤ (insert c {v | (connGraph X r).Adj c v}).encard := Set.encard_le_encard hsub
      _ ≤ ({v | (connGraph X r).Adj c v} : Set (Fin n × Fin n)).encard + 1 := Set.encard_insert_le _ _
      _ ≤ 1 + 1 := add_le_add hsub1 le_rfl
      _ ≤ 4 := by norm_num

lemma not_connected_of_lt_third {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : r < 1 / 3)
    {X : Fin n × Fin n → ℝ × ℝ} (hX : ∀ c, X c ∈ unitSquare c.1 c.2) :
    ¬ (connGraph X r).Connected := by
  intro hconn
  let c₀ : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hle := component_encard_le_four hr hX c₀
  have huniv : {v | (connGraph X r).Reachable c₀ v} = (Set.univ : Set (Fin n × Fin n)) := by
    ext v; simp [hconn.preconnected c₀ v]
  rw [huniv, Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_prod, Nat.card_fin] at hle
  have h9 : (9 : ℕ∞) ≤ ((n * n : ℕ) : ℕ∞) := by
    exact_mod_cast show 9 ≤ n * n by nlinarith
  have : (9 : ℕ∞) ≤ 4 := h9.trans hle
  norm_num at this

noncomputable def blockCellBox (δ : ℝ) (c : Fin 6 × Fin 6) (i j : ℕ) : Set (ℝ × ℝ) :=
  let u := c.1.1
  let v := c.2.1
  let isInner := (u = 2 ∨ u = 3) ∧ (v = 2 ∨ v = 3)
  let xBox := if isInner then (if u < 3 then Icc ((i : ℝ) + 1 - δ) ((i : ℝ) + 1) else Icc (i : ℝ) ((i : ℝ) + δ))
              else (if u < 3 then Icc (i : ℝ) ((i : ℝ) + δ) else Icc ((i : ℝ) + 1 - δ) ((i : ℝ) + 1))
  let yBox := if isInner then (if v < 3 then Icc ((j : ℝ) + 1 - δ) ((j : ℝ) + 1) else Icc (j : ℝ) ((j : ℝ) + δ))
              else (if v < 3 then Icc (j : ℝ) ((j : ℝ) + δ) else Icc ((j : ℝ) + 1 - δ) ((j : ℝ) + 1))
  xBox ×ˢ yBox

lemma blockCellBox_subset {δ : ℝ} (_hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (c : Fin 6 × Fin 6) (i j : ℕ) :
    blockCellBox δ c i j ⊆ unitSquare i j := by
  intro p hp
  simp only [blockCellBox, unitSquare, Set.mem_prod] at hp ⊢
  constructor <;> split_ifs at hp <;> simp only [Set.mem_Icc] at hp ⊢ <;> constructor <;> linarith

lemma blockCellBox_measurable {δ : ℝ} (c : Fin 6 × Fin 6) (i j : ℕ) :
    MeasurableSet (blockCellBox δ c i j) := by
  simp only [blockCellBox]
  split_ifs <;> exact measurableSet_Icc.prod measurableSet_Icc

lemma volume_blockCellBox {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (c : Fin 6 × Fin 6) (i j : ℕ) :
    volume.restrict (unitSquare i j) (blockCellBox δ c i j) = ENNReal.ofReal (δ * δ) := by
  rw [Measure.restrict_apply (blockCellBox_measurable c i j),
    Set.inter_eq_left.mpr (blockCellBox_subset hδ0 hδ1 c i j)]
  simp only [blockCellBox]
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  split_ifs <;> simp only [Real.volume_Icc] <;> rw [← ENNReal.ofReal_mul (by linarith)] <;>
    congr 1 <;> ring

lemma abs_sub_ge_of_abs_le {x y c d δ : ℝ} (hx : |x - c| ≤ δ) (hy : d - δ ≤ |y - c|) :
    d - 2 * δ ≤ |x - y| := by
  have h1 := abs_sub_abs_le_abs_sub (y - c) (x - c)
  have h2 : |(y - c) - (x - c)| = |x - y| := by
    rw [sub_sub_sub_cancel_right, abs_sub_comm]
  linarith

lemma blockCellBox_inner_abs {δ : ℝ} (_hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1)
    {u v : Fin 6} (hu : u.1 = 2 ∨ u.1 = 3) (hv : v.1 = 2 ∨ v.1 = 3) (a b : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ blockCellBox δ (u, v) (6 * a + u.1) (6 * b + v.1)) :
    |p.1 - (6 * a + 3 : ℕ)| ≤ δ ∧ |p.2 - (6 * b + 3 : ℕ)| ≤ δ := by
  simp only [blockCellBox, hu, hv, and_self, ↓reduceIte, Set.mem_prod] at hp
  constructor
  · rcases hu with h | h <;>
      simp only [h, show (2 : ℕ) < 3 by norm_num, show ¬ ((3 : ℕ) < 3) by norm_num,
        ↓reduceIte, Set.mem_Icc] at hp
    · have : ((6 * a + 2 : ℕ) : ℝ) + 1 = ((6 * a + 3 : ℕ) : ℝ) := by push_cast; ring
      rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2]
    · rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2]
  · rcases hv with h | h <;>
      simp only [h, show (2 : ℕ) < 3 by norm_num, show ¬ ((3 : ℕ) < 3) by norm_num,
        ↓reduceIte, Set.mem_Icc] at hp
    · have : ((6 * b + 2 : ℕ) : ℝ) + 1 = ((6 * b + 3 : ℕ) : ℝ) := by push_cast; ring
      rw [abs_le]; constructor <;> linarith [hp.2.1, hp.2.2]
    · rw [abs_le]; constructor <;> linarith [hp.2.1, hp.2.2]

lemma blockCellBox_outer_abs {δ : ℝ} (_hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1)
    {u v : Fin 6} (hnot : ¬ ((u.1 = 2 ∨ u.1 = 3) ∧ (v.1 = 2 ∨ v.1 = 3))) (a b : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ blockCellBox δ (u, v) (6 * a + u.1) (6 * b + v.1)) :
    (1 - δ ≤ |p.1 - (6 * a + 3 : ℕ)| ∧ 1 - δ ≤ |p.2 - (6 * b + 3 : ℕ)|) ∧
    (2 - δ ≤ |p.1 - (6 * a + 3 : ℕ)| ∨ 2 - δ ≤ |p.2 - (6 * b + 3 : ℕ)|) := by
  simp only [blockCellBox, hnot, ↓reduceIte, Set.mem_prod] at hp
  have h1d : ∀ (w : Fin 6) (k : ℕ) (x : ℝ),
      x ∈ (if w.1 < 3 then Icc ((6 * k + w.1 : ℕ) : ℝ) ((6 * k + w.1 : ℕ) + δ)
           else Icc ((6 * k + w.1 : ℕ) + 1 - δ) ((6 * k + w.1 : ℕ) + 1)) →
      1 - δ ≤ |x - (6 * k + 3 : ℕ)| ∧ (w.1 < 2 ∨ 3 < w.1 → 2 - δ ≤ |x - (6 * k + 3 : ℕ)|) := by
    intro w k x hx
    split_ifs at hx with hw
    · simp only [Set.mem_Icc] at hx
      have hle : ((6 * k + w.1 : ℕ) : ℝ) + 1 ≤ ((6 * k + 3 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 6 * k + w.1 + 1 ≤ 6 * k + 3)
      refine ⟨by rw [le_abs]; right; linarith, fun _ => ?_⟩
      have hle2 : ((6 * k + w.1 : ℕ) : ℝ) + 2 ≤ ((6 * k + 3 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 6 * k + w.1 + 2 ≤ 6 * k + 3)
      rw [le_abs]; right; linarith
    · simp only [Set.mem_Icc] at hx
      have hle : ((6 * k + 3 : ℕ) : ℝ) ≤ ((6 * k + w.1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 6 * k + 3 ≤ 6 * k + w.1)
      refine ⟨by rw [le_abs]; left; linarith, fun _ => ?_⟩
      have hle2 : ((6 * k + 3 : ℕ) : ℝ) + 1 ≤ ((6 * k + w.1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 6 * k + 3 + 1 ≤ 6 * k + w.1)
      rw [le_abs]; left; linarith
  have hx := h1d u a p.1 hp.1
  have hy := h1d v b p.2 hp.2
  refine ⟨⟨hx.1, hy.1⟩, ?_⟩
  have hcases : u.1 < 2 ∨ 3 < u.1 ∨ v.1 < 2 ∨ 3 < v.1 := by omega
  rcases hcases with h | h | h | h
  · exact Or.inl (hx.2 (Or.inl h))
  · exact Or.inl (hx.2 (Or.inr h))
  · exact Or.inr (hy.2 (Or.inl h))
  · exact Or.inr (hy.2 (Or.inr h))

lemma unitSquare_outside_block {i j a b : ℕ} {q : ℝ × ℝ} (hq : q ∈ unitSquare i j)
    (hout : i < 6 * a ∨ 6 * a + 6 ≤ i ∨ j < 6 * b ∨ 6 * b + 6 ≤ j) :
    3 ≤ |q.1 - (6 * a + 3 : ℕ)| ∨ 3 ≤ |q.2 - (6 * b + 3 : ℕ)| := by
  simp only [unitSquare, Set.mem_prod, Set.mem_Icc] at hq
  rcases hout with h | h | h | h
  · left; have : (i : ℝ) + 1 ≤ (6 * a : ℕ) := by exact_mod_cast h
    have : ((6 * a + 3 : ℕ) : ℝ) = ((6 * a : ℕ) : ℝ) + 3 := by push_cast; ring
    rw [le_abs]; right; linarith
  · left; have : ((6 * a + 6 : ℕ) : ℝ) ≤ i := by exact_mod_cast h
    have : ((6 * a + 3 : ℕ) : ℝ) + 3 = ((6 * a + 6 : ℕ) : ℝ) := by push_cast; ring
    rw [le_abs]; left; linarith
  · right; have : (j : ℝ) + 1 ≤ (6 * b : ℕ) := by exact_mod_cast h
    have : ((6 * b + 3 : ℕ) : ℝ) = ((6 * b : ℕ) : ℝ) + 3 := by push_cast; ring
    rw [le_abs]; right; linarith
  · right; have : ((6 * b + 6 : ℕ) : ℝ) ≤ j := by exact_mod_cast h
    have : ((6 * b + 3 : ℕ) : ℝ) + 3 = ((6 * b + 6 : ℕ) : ℝ) := by push_cast; ring
    rw [le_abs]; left; linarith

lemma sq_add_sq_gt_of_sep {δ r cx cy : ℝ} {p q : ℝ × ℝ}
    (hδ0 : 0 < δ) (hδ10 : δ ≤ 1 / 10) (_hr0 : 0 ≤ r) (hδr : 12 * δ ≤ (5 - r ^ 2) / 2)
    (hpx : |p.1 - cx| ≤ δ) (hpy : |p.2 - cy| ≤ δ)
    (hq : ((1 - δ ≤ |q.1 - cx| ∧ 1 - δ ≤ |q.2 - cy|) ∧
            (2 - δ ≤ |q.1 - cx| ∨ 2 - δ ≤ |q.2 - cy|)) ∨
          (3 ≤ |q.1 - cx| ∨ 3 ≤ |q.2 - cy|)) :
    r ^ 2 < (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  have hr2 : r ^ 2 < 5 := by linarith
  rcases hq with ⟨⟨hq1, hq2⟩, hfar⟩ | hout
  · have hdx : 1 - 2 * δ ≤ |p.1 - q.1| := abs_sub_ge_of_abs_le hpx hq1
    have hdy : 1 - 2 * δ ≤ |p.2 - q.2| := abs_sub_ge_of_abs_le hpy hq2
    rcases hfar with hfx | hfy
    · have hdx2 : 2 - 2 * δ ≤ |p.1 - q.1| := abs_sub_ge_of_abs_le hpx hfx
      have hs1 : (2 - 2 * δ) ^ 2 ≤ (p.1 - q.1) ^ 2 := by
        rw [← sq_abs (p.1 - q.1)]; exact pow_le_pow_left₀ (by linarith) hdx2 2
      have hs2 : (1 - 2 * δ) ^ 2 ≤ (p.2 - q.2) ^ 2 := by
        rw [← sq_abs (p.2 - q.2)]; exact pow_le_pow_left₀ (by linarith) hdy 2
      nlinarith [sq_nonneg δ]
    · have hdy2 : 2 - 2 * δ ≤ |p.2 - q.2| := abs_sub_ge_of_abs_le hpy hfy
      have hs1 : (1 - 2 * δ) ^ 2 ≤ (p.1 - q.1) ^ 2 := by
        rw [← sq_abs (p.1 - q.1)]; exact pow_le_pow_left₀ (by linarith) hdx 2
      have hs2 : (2 - 2 * δ) ^ 2 ≤ (p.2 - q.2) ^ 2 := by
        rw [← sq_abs (p.2 - q.2)]; exact pow_le_pow_left₀ (by linarith) hdy2 2
      nlinarith [sq_nonneg δ]
  · rcases hout with hx3 | hy3
    · have hdx : 3 - δ ≤ |p.1 - q.1| := by
        have h1 := abs_sub_abs_le_abs_sub (q.1 - cx) (p.1 - cx)
        rw [sub_sub_sub_cancel_right] at h1
        rw [abs_sub_comm q.1 p.1] at h1
        linarith
      have hs1 : (3 - δ) ^ 2 ≤ (p.1 - q.1) ^ 2 := by
        rw [← sq_abs (p.1 - q.1)]; exact pow_le_pow_left₀ (by linarith) hdx 2
      nlinarith [sq_nonneg (p.2 - q.2)]
    · have hdy : 3 - δ ≤ |p.2 - q.2| := by
        have h1 := abs_sub_abs_le_abs_sub (q.2 - cy) (p.2 - cy)
        rw [sub_sub_sub_cancel_right] at h1
        rw [abs_sub_comm q.2 p.2] at h1
        linarith
      have hs2 : (3 - δ) ^ 2 ≤ (p.2 - q.2) ^ 2 := by
        rw [← sq_abs (p.2 - q.2)]; exact pow_le_pow_left₀ (by linarith) hdy 2
      nlinarith [sq_nonneg (p.1 - q.1)]

lemma prob_lt_sqrt5_bound {r : ℝ} (hr : r < Real.sqrt 5) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∀ n : ℕ, connProb n r ≤ (1 - p) ^ ((n / 6) ^ 2) := by
  have : ∀ n : ℕ, IsProbabilityMeasure (gridMeasure n) := isProb_gridMeasure
  by_cases hr0 : r < 0
  · refine ⟨1 / 2, by norm_num, by norm_num, fun n => ?_⟩
    by_cases hn : n < 2
    · have hm : n / 6 = 0 := Nat.div_eq_of_lt (by omega)
      rw [hm]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero]
      exact measureReal_le_one
    · have hn2 : 2 ≤ n := by omega
      have hdisj : Disjoint (Set.univ.pi fun c : Fin n × Fin n => unitSquare c.1 c.2)
          {X | (connGraph X r).Connected} := by
        rw [Set.disjoint_left]
        intro X _ hconn
        let c₀ : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
        let c₁ : Fin n × Fin n := (⟨1, by omega⟩, ⟨0, by omega⟩)
        have hne : c₀ ≠ c₁ := by intro h; have := congrArg (fun x => x.1.1) h; simp [c₀, c₁] at this
        have hadj_false : ∀ u v, ¬ (connGraph X r).Adj u v := by
          intro u v hadj
          rw [connGraph, SimpleGraph.fromRel_adj] at hadj
          have hle : euclidDist (X u) (X v) ≤ r := by
            rcases hadj.2 with h | h
            · exact h
            · rwa [euclidDist_comm] at h
          have : 0 ≤ euclidDist (X u) (X v) := Real.sqrt_nonneg _
          linarith
        have hwalk : ∀ {u v : Fin n × Fin n}, (connGraph X r).Walk u v → u ≠ v → False := by
          intro u v w huv
          cases w with
          | nil => exact huv rfl
          | cons hadj _ => exact hadj_false _ _ hadj
        obtain ⟨w⟩ := hconn.preconnected c₀ c₁
        exact hwalk w hne
      rw [connProb_eq_zero_of_disjoint hdisj]
      positivity
  · push Not at hr0
    have hr2 : r ^ 2 < 5 := by
      have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 5]
    let δ : ℝ := min (1 / 10 : ℝ) ((5 - r ^ 2) / 24)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ10 : δ ≤ 1 / 10 := min_le_left _ _
    have hδ1 : δ ≤ 1 := hδ10.trans (by norm_num)
    have hδr : 12 * δ ≤ (5 - r ^ 2) / 2 := by
      have := min_le_right (1 / 10 : ℝ) ((5 - r ^ 2) / 24)
      linarith
    let p : ℝ := δ ^ 72
    have hp0 : 0 < p := pow_pos hδ0 72
    have hp1 : p < 1 := pow_lt_one₀ hδ0.le (hδ10.trans_lt (by norm_num)) (by norm_num)
    refine ⟨p, hp0, hp1, fun n => ?_⟩
    by_cases hn6 : n < 6
    · have hm : n / 6 = 0 := Nat.div_eq_of_lt hn6
      rw [hm]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero]
      exact measureReal_le_one
    · let m := n / 6
      have hm1 : 1 ≤ m := Nat.div_pos (by omega) (by norm_num)
      let blockCell (ab : Fin m × Fin m) (uv : Fin 6 × Fin 6) : Fin n × Fin n :=
        (⟨6 * ab.1.1 + uv.1.1, by omega⟩, ⟨6 * ab.2.1 + uv.2.1, by omega⟩)
      have hcell_inj : ∀ ab, Function.Injective (blockCell ab) := by
        intro ab u v huv
        simp only [blockCell, Prod.mk.injEq, Fin.ext_iff] at huv
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      let blockCoords (ab : Fin m × Fin m) : Finset (Fin n × Fin n) :=
        Finset.univ.map ⟨blockCell ab, hcell_inj ab⟩
      have hdisj_coords : ∀ ab₁ ab₂, ab₁ ≠ ab₂ → Disjoint (blockCoords ab₁) (blockCoords ab₂) := by
        intro ab₁ ab₂ hne
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        simp only [blockCoords, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
          true_and, Prod.exists] at hc1 hc2
        rcases hc1 with ⟨u₁, v₁, rfl⟩
        rcases hc2 with ⟨u₂, v₂, hce⟩
        simp only [blockCell, Prod.mk.injEq, Fin.ext_iff] at hce
        exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      let badEvent (ab : Fin m × Fin m) : Set (Fin n × Fin n → ℝ × ℝ) :=
        Set.univ.pi fun c =>
          if h : c.1.1 / 6 = ab.1.1 ∧ c.2.1 / 6 = ab.2.1 then
            blockCellBox δ (⟨c.1.1 % 6, Nat.mod_lt _ (by norm_num)⟩,
              ⟨c.2.1 % 6, Nat.mod_lt _ (by norm_num)⟩) c.1.1 c.2.1
          else Set.univ
      have hbad_mem : ∀ ab X, X ∈ badEvent ab ↔
          ∀ uv : Fin 6 × Fin 6, X (blockCell ab uv) ∈
            blockCellBox δ uv (6 * ab.1.1 + uv.1.1) (6 * ab.2.1 + uv.2.1) := by
        intro ab X
        simp only [badEvent, Set.mem_pi, Set.mem_univ, forall_true_left]
        constructor
        · intro h uv
          have hc := h (blockCell ab uv)
          have hdiv : (blockCell ab uv).1.1 / 6 = ab.1.1 ∧ (blockCell ab uv).2.1 / 6 = ab.2.1 := by
            dsimp only [blockCell]; constructor <;> omega
          rw [dif_pos hdiv] at hc
          have hmod1 : (⟨(blockCell ab uv).1.1 % 6, Nat.mod_lt _ (by norm_num)⟩ : Fin 6) = uv.1 :=
            Fin.ext (by dsimp only [blockCell]; omega)
          have hmod2 : (⟨(blockCell ab uv).2.1 % 6, Nat.mod_lt _ (by norm_num)⟩ : Fin 6) = uv.2 :=
            Fin.ext (by dsimp only [blockCell]; omega)
          rw [hmod1, hmod2] at hc
          exact hc
        · intro h c
          split_ifs with hc
          · let uv : Fin 6 × Fin 6 :=
              (⟨c.1.1 % 6, Nat.mod_lt _ (by norm_num)⟩, ⟨c.2.1 % 6, Nat.mod_lt _ (by norm_num)⟩)
            have hce : blockCell ab uv = c := by
              ext <;> dsimp only [blockCell, uv] <;> omega
            have h1 := h uv
            rw [hce] at h1
            have hi1 : 6 * ab.1.1 + uv.1.1 = c.1.1 := by dsimp only [uv]; omega
            have hi2 : 6 * ab.2.1 + uv.2.1 = c.2.1 := by dsimp only [uv]; omega
            rw [hi1, hi2] at h1
            exact h1
          · exact Set.mem_univ _
      have hbad_meas : ∀ ab, MeasurableSet (badEvent ab) := by
        intro ab
        refine MeasurableSet.univ_pi fun c => ?_
        split_ifs
        · exact blockCellBox_measurable _ _ _
        · exact MeasurableSet.univ
      have hbad_vol : ∀ ab, gridMeasure n (badEvent ab) = ENNReal.ofReal p := by
        intro ab
        rw [gridMeasure, Measure.pi_pi]
        have hprod : (∏ c : Fin n × Fin n, (volume.restrict (unitSquare c.1 c.2))
            (if h : c.1.1 / 6 = ab.1.1 ∧ c.2.1 / 6 = ab.2.1 then
              blockCellBox δ (⟨c.1.1 % 6, Nat.mod_lt _ (by norm_num)⟩,
                ⟨c.2.1 % 6, Nat.mod_lt _ (by norm_num)⟩) c.1.1 c.2.1
            else Set.univ)) =
            ∏ c ∈ blockCoords ab, ENNReal.ofReal (δ * δ) := by
          rw [← Finset.prod_subset (Finset.subset_univ (blockCoords ab))]
          · refine Finset.prod_congr rfl fun c hc => ?_
            simp only [blockCoords, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
              true_and, Prod.exists] at hc
            rcases hc with ⟨u, v, rfl⟩
            have hdiv : (blockCell ab (u, v)).1.1 / 6 = ab.1.1 ∧
                (blockCell ab (u, v)).2.1 / 6 = ab.2.1 := by
              dsimp only [blockCell]; constructor <;> omega
            rw [dif_pos hdiv]
            exact volume_blockCellBox hδ0 hδ1 _ _ _
          · intro c _ hc
            have hndiv : ¬ (c.1.1 / 6 = ab.1.1 ∧ c.2.1 / 6 = ab.2.1) := by
              intro hdiv
              apply hc
              simp only [blockCoords, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
                true_and, Prod.exists]
              refine ⟨⟨c.1.1 % 6, Nat.mod_lt _ (by norm_num)⟩,
                ⟨c.2.1 % 6, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
              ext <;> dsimp only [blockCell] <;> omega
            rw [dif_neg hndiv]
            have := isProb_unitSquare c.1.1 c.2.1
            exact measure_univ
        rw [hprod, Finset.prod_const, Finset.card_map, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin]
        rw [← ENNReal.ofReal_pow (mul_nonneg hδ0.le hδ0.le)]
        congr 1
        show (δ * δ) ^ (6 * 6) = δ ^ 72
        ring
      have hbad_disc : ∀ ab X, (∀ c, X c ∈ unitSquare c.1 c.2) → X ∈ badEvent ab →
          ¬ (connGraph X r).Connected := by
        intro ab X hX hbad hconn
        let isIn (c : Fin n × Fin n) : Prop :=
          (c.1.1 = 6 * ab.1.1 + 2 ∨ c.1.1 = 6 * ab.1.1 + 3) ∧
          (c.2.1 = 6 * ab.2.1 + 2 ∨ c.2.1 = 6 * ab.2.1 + 3)
        let cin : Fin n × Fin n := (⟨6 * ab.1.1 + 2, by omega⟩, ⟨6 * ab.2.1 + 2, by omega⟩)
        let cout : Fin n × Fin n := (⟨6 * ab.1.1, by omega⟩, ⟨6 * ab.2.1, by omega⟩)
        have hno_cross : ∀ c₁ c₂, isIn c₁ → ¬ isIn c₂ → ¬ (connGraph X r).Adj c₁ c₂ := by
          intro c₁ c₂ hc1 hc2 hadj
          rw [connGraph, SimpleGraph.fromRel_adj] at hadj
          have hdist : euclidDist (X c₁) (X c₂) ≤ r := by
            rcases hadj.2 with h | h
            · exact h
            · rwa [euclidDist_comm] at h
          have h1_bad := (hbad_mem ab X).mp hbad
          let uv₁ : Fin 6 × Fin 6 :=
            (⟨c₁.1.1 - 6 * ab.1.1, by omega⟩, ⟨c₁.2.1 - 6 * ab.2.1, by omega⟩)
          have hce1 : blockCell ab uv₁ = c₁ := by ext <;> dsimp only [blockCell, uv₁] <;> omega
          have hbox1 := h1_bad uv₁
          rw [hce1] at hbox1
          have hc1_abs := blockCellBox_inner_abs hδ0.le hδ1 (by dsimp only [uv₁]; omega)
            (by dsimp only [uv₁]; omega) ab.1.1 ab.2.1 hbox1
          have hq_sep : ((1 - δ ≤ |(X c₂).1 - (6 * ab.1.1 + 3 : ℕ)| ∧
                1 - δ ≤ |(X c₂).2 - (6 * ab.2.1 + 3 : ℕ)|) ∧
                (2 - δ ≤ |(X c₂).1 - (6 * ab.1.1 + 3 : ℕ)| ∨
                2 - δ ≤ |(X c₂).2 - (6 * ab.2.1 + 3 : ℕ)|)) ∨
              (3 ≤ |(X c₂).1 - (6 * ab.1.1 + 3 : ℕ)| ∨
                3 ≤ |(X c₂).2 - (6 * ab.2.1 + 3 : ℕ)|) := by
            by_cases hinB : c₂.1.1 / 6 = ab.1.1 ∧ c₂.2.1 / 6 = ab.2.1
            · left
              let uv₂ : Fin 6 × Fin 6 :=
                (⟨c₂.1.1 - 6 * ab.1.1, by omega⟩, ⟨c₂.2.1 - 6 * ab.2.1, by omega⟩)
              have hce2 : blockCell ab uv₂ = c₂ := by ext <;> dsimp only [blockCell, uv₂] <;> omega
              have hbox2 := h1_bad uv₂
              rw [hce2] at hbox2
              have hnotIn : ¬ ((uv₂.1.1 = 2 ∨ uv₂.1.1 = 3) ∧ (uv₂.2.1 = 2 ∨ uv₂.2.1 = 3)) := by
                intro h; apply hc2; dsimp only [uv₂] at h; constructor <;> omega
              exact blockCellBox_outer_abs hδ0.le hδ1 hnotIn ab.1.1 ab.2.1 hbox2
            · right
              exact unitSquare_outside_block (hX c₂) (by omega)
          have hsq_gt := sq_add_sq_gt_of_sep hδ0 hδ10 hr0 hδr hc1_abs.1 hc1_abs.2 hq_sep
          have hle_sq : ((X c₁).1 - (X c₂).1) ^ 2 + ((X c₁).2 - (X c₂).2) ^ 2 ≤ r ^ 2 :=
            (Real.sqrt_le_iff.mp hdist).2
          linarith
        have hreach_stay : ∀ {u v}, (connGraph X r).Walk u v → isIn u → isIn v := by
          intro u v w hu
          induction w with
          | nil => exact hu
          | @cons u x v hadj q ih =>
            apply ih
            by_contra hnx
            exact hno_cross u x hu hnx hadj
        obtain ⟨w⟩ := hconn.preconnected cin cout
        have hcin : isIn cin := by simp [isIn, cin]
        have hcout : ¬ isIn cout := by simp only [isIn, cout]; omega
        exact hcout (hreach_stay w hcin)
      have : ∀ c : Fin n × Fin n, IsProbabilityMeasure (volume.restrict (unitSquare c.1 c.2)) :=
        fun c => isProb_unitSquare c.1 c.2
      have hcoord_indep : iIndepFun (fun c (X : Fin n × Fin n → ℝ × ℝ) => X c) (gridMeasure n) :=
        iIndepFun_pi fun _ => aemeasurable_id
      have hind_inter : ∀ S : Finset (Fin m × Fin m),
          gridMeasure n (⋂ ab ∈ S, (badEvent ab)ᶜ) = ∏ ab ∈ S, gridMeasure n (badEvent ab)ᶜ := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | @insert ab S habS ih =>
          rw [Finset.set_biInter_insert, Finset.prod_insert habS, ← ih]
          have hdisj : Disjoint (blockCoords ab) (S.biUnion blockCoords) := by
            rw [Finset.disjoint_biUnion_right]
            intro ab' hab'
            exact hdisj_coords ab ab' (fun heq => habS (heq ▸ hab'))
          have hind := hcoord_indep.indepFun_finset (blockCoords ab) (S.biUnion blockCoords)
            hdisj (fun c => measurable_pi_apply c)
          let f₁ : (Fin n × Fin n → ℝ × ℝ) → (blockCoords ab → ℝ × ℝ) :=
            fun X c => X c.1
          let f₂ : (Fin n × Fin n → ℝ × ℝ) → (S.biUnion blockCoords → ℝ × ℝ) :=
            fun X c => X c.1
          let A₁ : Set (blockCoords ab → ℝ × ℝ) :=
            Set.univ.pi fun c =>
              blockCellBox δ (⟨c.1.1.1 % 6, Nat.mod_lt _ (by norm_num)⟩,
                ⟨c.1.2.1 % 6, Nat.mod_lt _ (by norm_num)⟩) c.1.1.1 c.1.2.1
          let A₂ : Set (S.biUnion blockCoords → ℝ × ℝ) :=
            ⋂ ab' ∈ S, (Set.univ.pi fun c =>
              if h : c.1.1.1 / 6 = ab'.1.1 ∧ c.1.2.1 / 6 = ab'.2.1 then
                blockCellBox δ (⟨c.1.1.1 % 6, Nat.mod_lt _ (by norm_num)⟩,
                  ⟨c.1.2.1 % 6, Nat.mod_lt _ (by norm_num)⟩) c.1.1.1 c.1.2.1
              else Set.univ)ᶜ
          have hA₁m : MeasurableSet A₁ᶜ :=
            (MeasurableSet.univ_pi fun _ => blockCellBox_measurable _ _ _).compl
          have hA₂m : MeasurableSet A₂ := by
            refine MeasurableSet.biInter (Finset.countable_toSet S) fun ab' _ => ?_
            refine MeasurableSet.compl (MeasurableSet.univ_pi fun c => ?_)
            split_ifs
            · exact blockCellBox_measurable _ _ _
            · exact MeasurableSet.univ
          have hf₁ : f₁ ⁻¹' A₁ᶜ = (badEvent ab)ᶜ := by
            ext X
            simp only [Set.mem_preimage, Set.mem_compl_iff, A₁, f₁, badEvent, Set.mem_pi,
              Set.mem_univ, forall_true_left, not_forall]
            constructor
            · rintro ⟨c, hc⟩
              refine ⟨c.1, ?_⟩
              have hc_mem : c.1.1.1 / 6 = ab.1.1 ∧ c.1.2.1 / 6 = ab.2.1 := by
                have h2 := c.2
                simp only [blockCoords, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
                  true_and, Prod.exists] at h2
                rcases h2 with ⟨u, v, huv⟩
                rw [← huv]
                simp only [blockCell]; constructor <;> omega
              rwa [dif_pos hc_mem]
            · rintro ⟨c, hc⟩
              by_cases hdiv : c.1.1 / 6 = ab.1.1 ∧ c.2.1 / 6 = ab.2.1
              · rw [dif_pos hdiv] at hc
                have hc_mem : c ∈ blockCoords ab := by
                  simp only [blockCoords, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
                    true_and, Prod.exists]
                  refine ⟨⟨c.1.1 % 6, Nat.mod_lt _ (by norm_num)⟩,
                    ⟨c.2.1 % 6, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
                  ext <;> simp only [blockCell] <;> omega
                exact ⟨⟨c, hc_mem⟩, hc⟩
              · rw [dif_neg hdiv] at hc
                exact False.elim (hc (Set.mem_univ _))
          have hf₂ : f₂ ⁻¹' A₂ = ⋂ ab' ∈ S, (badEvent ab')ᶜ := by
            ext X
            simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_compl_iff, A₂, f₂, badEvent,
              Set.mem_pi, Set.mem_univ, forall_true_left, not_forall]
            refine forall₂_congr fun ab' hab' => ?_
            constructor
            · rintro ⟨c, hc⟩
              refine ⟨c.1, ?_⟩
              split_ifs at hc ⊢ <;> exact hc
            · rintro ⟨c, hc⟩
              by_cases hdiv : c.1.1 / 6 = ab'.1.1 ∧ c.2.1 / 6 = ab'.2.1
              · rw [dif_pos hdiv] at hc
                have hc_mem : c ∈ S.biUnion blockCoords := by
                  refine Finset.mem_biUnion.mpr ⟨ab', hab', ?_⟩
                  simp only [blockCoords, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
                    true_and, Prod.exists]
                  refine ⟨⟨c.1.1 % 6, Nat.mod_lt _ (by norm_num)⟩,
                    ⟨c.2.1 % 6, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
                  ext <;> simp only [blockCell] <;> omega
                refine ⟨⟨c, hc_mem⟩, ?_⟩
                rwa [dif_pos hdiv]
              · rw [dif_neg hdiv] at hc
                exact False.elim (hc (Set.mem_univ _))
          rw [← hf₁, ← hf₂]
          exact hind.measure_inter_preimage_eq_mul A₁ᶜ A₂ hA₁m hA₂m
      have hsub : {X | (connGraph X r).Connected} ∩
          (Set.univ.pi fun c : Fin n × Fin n => unitSquare c.1 c.2) ⊆
          ⋂ ab : Fin m × Fin m, (badEvent ab)ᶜ := by
        intro X ⟨hconn, hX⟩
        rw [Set.mem_iInter]
        intro ab hbad
        exact hbad_disc ab X (fun c => by simpa using hX c (Set.mem_univ c)) hbad hconn
      have hmeas_conn : gridMeasure n {X | (connGraph X r).Connected} ≤
          gridMeasure n (⋂ ab : Fin m × Fin m, (badEvent ab)ᶜ) := by
        have hm : MeasurableSet (Set.univ.pi fun c : Fin n × Fin n => unitSquare c.1 c.2) :=
          MeasurableSet.univ_pi fun _ => measurableSet_Icc.prod measurableSet_Icc
        have h1 : gridMeasure n {X | (connGraph X r).Connected} ≤
            gridMeasure n ({X | (connGraph X r).Connected} ∩
            (Set.univ.pi fun c : Fin n × Fin n => unitSquare c.1 c.2)) := by
          have hcompl : gridMeasure n (Set.univ.pi fun c : Fin n × Fin n => unitSquare c.1 c.2)ᶜ = 0 := by
            rw [prob_compl_eq_one_sub hm, gridMeasure_support]; simp
          calc gridMeasure n {X | (connGraph X r).Connected}
              ≤ gridMeasure n (({X | (connGraph X r).Connected} ∩
                  (Set.univ.pi fun c : Fin n × Fin n => unitSquare c.1 c.2)) ∪
                  (Set.univ.pi fun c : Fin n × Fin n => unitSquare c.1 c.2)ᶜ) :=
                measure_mono fun X hX => by
                  by_cases hmem : X ∈ Set.univ.pi fun c : Fin n × Fin n => unitSquare c.1 c.2
                  · exact Or.inl ⟨hX, hmem⟩
                  · exact Or.inr hmem
            _ ≤ gridMeasure n ({X | (connGraph X r).Connected} ∩
                  (Set.univ.pi fun c : Fin n × Fin n => unitSquare c.1 c.2)) +
                  gridMeasure n (Set.univ.pi fun c : Fin n × Fin n => unitSquare c.1 c.2)ᶜ :=
                measure_union_le _ _
            _ = gridMeasure n ({X | (connGraph X r).Connected} ∩
                  (Set.univ.pi fun c : Fin n × Fin n => unitSquare c.1 c.2)) := by
                rw [hcompl, add_zero]
        exact h1.trans (measure_mono hsub)
      have hprod_compl : gridMeasure n (⋂ ab : Fin m × Fin m, (badEvent ab)ᶜ) =
          ENNReal.ofReal ((1 - p) ^ (m ^ 2)) := by
        have hbi := hind_inter Finset.univ
        simp only [Finset.mem_univ, Set.iInter_true] at hbi
        rw [hbi]
        have heach : ∀ ab, gridMeasure n (badEvent ab)ᶜ = ENNReal.ofReal (1 - p) := by
          intro ab
          rw [prob_compl_eq_one_sub (hbad_meas ab), hbad_vol ab, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_sub 1 hp0.le]
        simp_rw [heach, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        rw [← ENNReal.ofReal_pow (by linarith)]
        congr 2
        ring
      have hle_enn : gridMeasure n {X | (connGraph X r).Connected} ≤
          ENNReal.ofReal ((1 - p) ^ ((n / 6) ^ 2)) :=
        hmeas_conn.trans_eq hprod_compl
      calc connProb n r = (gridMeasure n {X | (connGraph X r).Connected}).toReal := rfl
        _ ≤ (ENNReal.ofReal ((1 - p) ^ ((n / 6) ^ 2))).toReal :=
            ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hle_enn
        _ = (1 - p) ^ ((n / 6) ^ 2) := ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)

lemma tendsto_connProb_zero {r : ℝ} (hr : r < Real.sqrt 5) :
    Tendsto (fun n : ℕ => connProb n r) atTop (𝓝 0) := by
  obtain ⟨p, hp0, hp1, hbound⟩ := prob_lt_sqrt5_bound hr
  refine squeeze_zero (fun n => ENNReal.toReal_nonneg) hbound ?_
  have hbase : Tendsto (fun k : ℕ => (1 - p) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have hexp : Tendsto (fun n : ℕ => (n / 6) ^ 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨6 * (b + 1), fun n hn => ?_⟩
    have h1 : b + 1 ≤ n / 6 := Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by omega)
    calc b ≤ b + 1 := Nat.le_succ b
      _ ≤ n / 6 := h1
      _ ≤ (n / 6) ^ 2 := Nat.le_self_pow (by norm_num) _
  exact hbase.comp hexp

end OMA.P_mo_173347

theorem OMA.solution : type_of% @OMA.S_mo_173347.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn r hr
    refine ⟨fun X hX => OMA.P_mo_173347.connected_of_sqrt5_le hn hr hX, ?_⟩
    exact OMA.P_mo_173347.connProb_eq_one_of_subset fun X hX =>
      OMA.P_mo_173347.connected_of_sqrt5_le hn hr fun c => by simpa using hX c (Set.mem_univ c)
  · intro n r hr X hX c
    exact OMA.P_mo_173347.component_encard_le_four hr hX c
  · intro n hn r hr
    refine ⟨fun X hX => OMA.P_mo_173347.not_connected_of_lt_third hn hr hX, ?_⟩
    refine OMA.P_mo_173347.connProb_eq_zero_of_disjoint ?_
    rw [Set.disjoint_left]
    intro X hX hconn
    exact OMA.P_mo_173347.not_connected_of_lt_third hn hr
      (fun c => by simpa using hX c (Set.mem_univ c)) hconn
  · intro r hr
    exact ⟨OMA.P_mo_173347.prob_lt_sqrt5_bound hr, OMA.P_mo_173347.tendsto_connProb_zero hr⟩
