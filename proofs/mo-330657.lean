import OMAStatements.S_mo_330657

open Set Metric Filter
open scoped Topology NNReal ENNReal lp

private theorem separatedParts {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    {a : ℝ≥0∞} (ha : a < dimH (univ : Set X)) :
    ∃ (A B : Set X) (t : ℝ), 0 < t ∧ a < dimH A ∧ a < dimH B ∧
      ∀ x ∈ A, ∀ y ∈ B, t ≤ dist x y := by
  obtain ⟨p, _, hp⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH ha
  have hc : a < dimH ({p}ᶜ : Set X) := by
    simpa only [← union_compl_self ({p} : Set X), dimH_union, dimH_singleton,
      zero_le, max_eq_right] using ha
  obtain ⟨q, hq, hq'⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH hc
  have hd : 0 < dist q p := dist_pos.mpr (by simpa using hq)
  let r := dist q p / 4
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨ball p r, ball q r, r, hr, hp _ (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)),
    hq' _ (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)), ?_⟩
  intro x hx y hy
  have h1 := mem_ball.mp hx
  have h2 := mem_ball.mp hy
  have h3 := dist_triangle p x y
  have h4 := dist_triangle p y q
  rw [dist_comm p x] at h3
  rw [dist_comm p q] at h4
  dsimp [r] at *
  linarith

private theorem tinyCopy {Z : Type*} [MetricSpace Z] [CompactSpace Z] {r : ℝ} (hr : 0 < r) :
    ∃ K : Set (ℓ^∞(ℕ, ℝ)), IsCompact K ∧ K ⊆ closedBall 0 r ∧
      dimH K = dimH (univ : Set Z) := by
  let g := kuratowskiEmbedding Z
  have hi : Isometry g := kuratowskiEmbedding.isometry Z
  have hc : IsCompact (range g) := isCompact_range hi.continuous
  obtain ⟨b, hb, hB⟩ := hc.isBounded.subset_closedBall_lt 0 0
  let c := r / b
  have hpos : 0 < c := div_pos hr hb
  let K := (fun v : ℓ^∞(ℕ, ℝ) => c • v) '' range g
  refine ⟨K, hc.image (continuous_const_smul c), ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    have hnorm : ‖v‖ ≤ b := by simpa only [mem_closedBall, dist_zero_right] using hB hv
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    calc
      c * ‖v‖ ≤ c * b := mul_le_mul_of_nonneg_left hnorm hpos.le
      _ = r := div_mul_cancel₀ r hb.ne'
  · have hcancel : (fun v : ℓ^∞(ℕ, ℝ) => c⁻¹ • v) '' K = range g := by
      simp [K, image_image, smul_smul, hpos.ne']
    have heq : dimH K = dimH (range g) := le_antisymm
      ((lipschitzWith_smul c).dimH_image_le _) (by
        calc
          dimH (range g) = dimH ((fun v : ℓ^∞(ℕ, ℝ) => c⁻¹ • v) '' K) := by rw [hcancel]
          _ ≤ _ := (lipschitzWith_smul c⁻¹).dimH_image_le _)
    exact heq.trans (by simpa only [image_univ] using hi.dimH_image univ)

private theorem compactShrinkingUnion {E : Type*} [MetricSpace E] (z : E) (K : ℕ → Set E)
    (hc : ∀ j, IsCompact (K j))
    (hs : ∀ ε > 0, ∀ᶠ j in atTop, K j ⊆ ball z ε) :
    IsCompact ({z} ∪ ⋃ j, K j) := by
  classical
  apply isCompact_of_finite_subcover
  intro ι U hU hcover
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (Or.inl (mem_singleton z)))
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp (hU i) z hi
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hs ε he)
  let F := ⋃ j ∈ Finset.range n, K j
  have hF : IsCompact F := (Finset.range n).isCompact_biUnion fun j _ => hc j
  have hFK : F ⊆ ({z} ∪ ⋃ j, K j) := by
    intro x hx
    obtain ⟨j, _, hxj⟩ := mem_iUnion₂.mp hx
    exact Or.inr (mem_iUnion.mpr ⟨j, hxj⟩)
  obtain ⟨s, hsub⟩ := hF.elim_finite_subcover U hU (hFK.trans hcover)
  refine ⟨insert i s, ?_⟩
  intro x hx
  have addi : U i ⊆ ⋃ k ∈ insert i s, U k :=
    subset_iUnion₂_of_subset i (Finset.mem_insert_self _ _) Subset.rfl
  rcases hx with hx | hx
  · exact addi (mem_singleton_iff.mp hx ▸ hi)
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    by_cases hjn : j < n
    · obtain ⟨k, hk, hku⟩ := mem_iUnion₂.mp (hsub
        (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hjn, hj⟩))
      exact mem_iUnion₂.mpr ⟨k, Finset.mem_insert_of_mem hk, hku⟩
    · exact addi (hb (hn j (le_of_not_gt hjn) hj))

private theorem tailHit {X E : Type*} [MetricSpace X] [MetricSpace E] (z : E)
    (K : ℕ → Set E) (g : X → E) {L : ℝ≥0} (hg : AntilipschitzWith L g)
    (hm : ∀ x, g x ∈ ({z} ∪ ⋃ j, K j)) (a : ℕ → ℝ≥0∞) (ha : Monotone a)
    (hd : ∀ j, dimH (K j) = a j) (n : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (ht : ∀ j ≥ n, K j ⊆ closedBall z r)
    {A : Set X} (hA : a n < dimH A) : ∃ x ∈ A, g x ∈ closedBall z r := by
  by_contra! h
  have hsub : g '' A ⊆ ⋃ j ∈ Finset.range n, K j := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hm x with hz | hxK
    · exact ((h x hx) ((mem_singleton_iff.mp hz).symm ▸ mem_closedBall_self hr)).elim
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hxK
      by_cases hjn : j < n
      · exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hjn, hj⟩
      · exact ((h x hx) (ht j (le_of_not_gt hjn) hj)).elim
  have hdim : dimH (⋃ j ∈ Finset.range n, K j) ≤ a n := by
    rw [dimH_iUnion]
    refine iSup_le fun j => ?_
    rw [dimH_iUnion]
    exact iSup_le fun hj => (hd j).le.trans (ha (Finset.mem_range.mp hj).le)
  exact hA.not_ge ((hg.le_dimH_image A).trans ((dimH_mono hsub).trans hdim))

theorem OMA.solution : type_of% @OMA.S_mo_330657.main := by
  classical
  intro H
  obtain ⟨a, ha, ha01, haLim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ≥0)
  obtain ⟨X, mX, hX⟩ := H 1 zero_lt_one
  let : MetricSpace X := mX
  obtain ⟨hcX, hdX, hu⟩ := hX
  let : CompactSpace X := hcX
  have hparts (n : ℕ) := separatedParts (X := X) (a := (a n : ℝ≥0∞))
    (by rw [hdX]; exact_mod_cast (ha01 n).2)
  choose A B t ht hA hB hsep using hparts
  let b (n : ℕ) : ℝ := min (1 / ((n : ℝ) + 1)) (t n / (2 * ((n : ℝ) + 1)))
  have hb (n : ℕ) : 0 < b n := lt_min (by positivity) (div_pos (ht n) (by positivity))
  let r (j : ℕ) := (Finset.range (j+1)).inf' (Finset.nonempty_range_add_one) b
  have hr (j) : 0 < r j := by
    simp only [r, Finset.lt_inf'_iff]
    exact fun k _ => hb k
  have hrb {n j : ℕ} (hnj : n ≤ j) : r j ≤ b n :=
    Finset.inf'_le b (Finset.mem_range.mpr (by omega))
  have piece (j : ℕ) : ∃ K : Set (ℓ^∞(ℕ, ℝ)), IsCompact K ∧ K ⊆ closedBall 0 (r j) ∧
      dimH K = (a j : ℝ≥0∞) := by
    obtain ⟨Z, mZ, hZ⟩ := H (a j) (ha01 j).1
    let : MetricSpace Z := mZ
    obtain ⟨hcZ, hdZ, _⟩ := hZ
    let : CompactSpace Z := hcZ
    obtain ⟨K, hc, hs, hd⟩ := tinyCopy (Z := Z) (hr j)
    exact ⟨K, hc, hs, hd.trans hdZ⟩
  choose K hcK hsK hdK using piece
  let S := ({0} : Set (ℓ^∞(ℕ, ℝ))) ∪ ⋃ j, K j
  have hcS : IsCompact S := by
    apply compactShrinkingUnion 0 K hcK
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with j hj
    exact (hsK j).trans (closedBall_subset_ball
      (((hrb (le_refl j)).trans (min_le_left _ _)).trans_lt hj))
  have hdS : dimH S = 1 := by
    simp only [S, dimH_union, dimH_singleton, zero_le, max_eq_right, dimH_iUnion, hdK]
    apply le_antisymm
    · exact iSup_le fun j => by exact_mod_cast (ha01 j).2.le
    · have hm := ENNReal.continuous_coe.continuousAt.tendsto.comp haLim
      exact_mod_cast le_of_tendsto hm (Eventually.of_forall (fun j => le_iSup (fun j => (a j : ℝ≥0∞)) j))
  let : CompactSpace S := isCompact_iff_compactSpace.mp hcS
  let v := fun y : ULift S => (y.down : ℓ^∞(ℕ, ℝ))
  have hv : Isometry v := fun _ _ => rfl
  have him : v '' univ = S := by
    ext z
    constructor
    · rintro ⟨y, _, rfl⟩
      exact y.down.property
    · intro hz
      exact ⟨ULift.up ⟨z, hz⟩, mem_univ _, rfl⟩
  obtain ⟨f, C, L, _, hf⟩ := hu (ULift S) inferInstance inferInstance
    (by rw [← hv.dimH_image univ, him, hdS, ENNReal.coe_one])
  let g := v ∘ f
  have hg : AntilipschitzWith L g := by simpa [g] using hv.antilipschitz.comp hf
  have hm (x : X) : g x ∈ S := (f x).down.property
  obtain ⟨n, hn⟩ := exists_nat_gt (L : ℝ)
  let R := t n / (2 * ((n : ℝ) + 1))
  have hR : 0 < R := div_pos (ht n) (by positivity)
  have htail (j : ℕ) (hj : n ≤ j) : K j ⊆ closedBall 0 R :=
    (hsK j).trans (closedBall_subset_closedBall ((hrb hj).trans (min_le_right _ _)))
  have hit {D : Set X} (hD : (a n : ℝ≥0∞) < dimH D) : ∃ x ∈ D, g x ∈ closedBall 0 R :=
    tailHit 0 K g hg hm (fun i => (a i : ℝ≥0∞))
    (fun _ _ hij => ENNReal.coe_le_coe.mpr (ha.monotone hij)) hdK n R hR.le htail hD
  obtain ⟨x, hx, hxr⟩ := hit (hA n)
  obtain ⟨y, hy, hyr⟩ := hit (hB n)
  have hdist : dist (g x) (g y) ≤ R + R :=
    (dist_triangle_right _ _ 0).trans (add_le_add (mem_closedBall.mp hxr) (mem_closedBall.mp hyr))
  have hinv : dist x y ≤ (L : ℝ) * (R + R) := by
    have h := hg.le_mul_dist x y
    simpa using h.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
  have hlt : (L : ℝ) * (R + R) < t n := by
    calc
      (L : ℝ) * (R + R) < ((n : ℝ) + 1) * (R + R) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = t n := by
        have hden : (n : ℝ) + 1 ≠ 0 := by positivity
        dsimp [R]
        field_simp
        ring
  exact (hsep n x hx y hy).not_gt (hinv.trans_lt hlt)
