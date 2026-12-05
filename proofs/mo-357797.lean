import OMAStatements.S_mo_357797

/-!
Yes. Suppose `F n` does not converge uniformly to `f`: for some `ε > 0` and an unbounded set `S`
of indices there are points `x n` with `dist (f (x n)) (F n (x n)) ≥ ε`. Put `a n = F n (x n)` and
`b n = f (x n)`. The lemma `OMA.sep` (a form of Efremovich's lemma) gives a set `A` such that the
1-Lipschitz function `φ = infDist · A` has `|φ (b n) - φ (a n)| ≥ ε / 3` for unboundedly many
`n ∈ S`, so `φ ∘ F n` does not converge uniformly to `φ ∘ f`.
-/

theorem OMA.sep {X : Type} [MetricSpace X] (a b : ℕ → X) (S : Set ℕ)
    (hS : ∀ N, ∃ n ≥ N, n ∈ S) {ε : ℝ} (hε : 0 < ε) (hab : ∀ n ∈ S, ε ≤ dist (b n) (a n)) :
    ∃ φ : X → ℝ, UniformContinuous φ ∧
      ∀ N, ∃ n ≥ N, n ∈ S ∧ ε / 3 ≤ dist (φ (b n)) (φ (a n)) := by
  classical
  by_cases h1 : ∃ x₀, ∀ N, ∃ y ≥ N, y ∈ S ∧ dist (a y) (b x₀) < ε / 3
  · obtain ⟨x₀, hx⟩ := h1
    let A : Set X := {z | ∃ y ∈ S, dist (a y) (b x₀) < ε / 3 ∧ z = a y}
    refine ⟨fun x => Metric.infDist x A, (Metric.lipschitz_infDist_pt A).uniformContinuous,
      fun N => ?_⟩
    obtain ⟨y, hyN, hyS, hy⟩ := hx N
    refine ⟨y, hyN, hyS, ?_⟩
    have hmem : a y ∈ A := ⟨y, hyS, hy, rfl⟩
    have h0 : Metric.infDist (a y) A = 0 := Metric.infDist_zero_of_mem hmem
    have hb : ε / 3 ≤ Metric.infDist (b y) A := by
      rw [Metric.le_infDist ⟨_, hmem⟩]
      rintro z ⟨y', hy'S, hy', rfl⟩
      have t1 := hab y hyS
      have t2 : dist (b y) (a y) ≤ dist (b y) (a y') + dist (a y') (a y) := dist_triangle _ _ _
      have t3 : dist (a y') (a y) ≤ dist (a y') (b x₀) + dist (b x₀) (a y) := dist_triangle _ _ _
      rw [dist_comm (b x₀) (a y)] at t3
      linarith
    change ε / 3 ≤ dist (Metric.infDist (b y) A) (Metric.infDist (a y) A)
    rw [Real.dist_eq, h0, sub_zero]
    exact hb.trans (le_abs_self _)
  by_cases h2 : ∃ x₀, ∀ N, ∃ y ≥ N, y ∈ S ∧ dist (b y) (a x₀) < ε / 3
  · obtain ⟨x₀, hx⟩ := h2
    let A : Set X := {z | ∃ y ∈ S, dist (b y) (a x₀) < ε / 3 ∧ z = b y}
    refine ⟨fun x => Metric.infDist x A, (Metric.lipschitz_infDist_pt A).uniformContinuous,
      fun N => ?_⟩
    obtain ⟨y, hyN, hyS, hy⟩ := hx N
    refine ⟨y, hyN, hyS, ?_⟩
    have hmem : b y ∈ A := ⟨y, hyS, hy, rfl⟩
    have h0 : Metric.infDist (b y) A = 0 := Metric.infDist_zero_of_mem hmem
    have hb : ε / 3 ≤ Metric.infDist (a y) A := by
      rw [Metric.le_infDist ⟨_, hmem⟩]
      rintro z ⟨y', hy'S, hy', rfl⟩
      have t1 := hab y hyS
      have t2 : dist (b y) (a y) ≤ dist (b y) (b y') + dist (b y') (a y) := dist_triangle _ _ _
      have t3 : dist (b y) (b y') ≤ dist (b y) (a x₀) + dist (a x₀) (b y') := dist_triangle _ _ _
      rw [dist_comm (a x₀) (b y')] at t3
      rw [dist_comm (b y') (a y)] at t2
      linarith
    change ε / 3 ≤ dist (Metric.infDist (b y) A) (Metric.infDist (a y) A)
    rw [Real.dist_eq, h0, zero_sub, abs_neg]
    exact hb.trans (le_abs_self _)
  push_neg at h1 h2
  choose N1 hN1 using h1
  choose N2 hN2 using h2
  obtain ⟨g, hgS, hg⟩ := exists_seq_of_forall_finset_exists (fun n => n ∈ S)
    (fun x y => x < y ∧ ε / 3 ≤ dist (a y) (b x) ∧ ε / 3 ≤ dist (b y) (a x)) (by
      intro s _
      obtain ⟨y, hy, hyS⟩ := hS (s.sup (fun x => max (max (N1 x) (N2 x)) (x + 1)))
      refine ⟨y, hyS, fun x hx => ?_⟩
      have hle : max (max (N1 x) (N2 x)) (x + 1) ≤ y :=
        le_trans (Finset.le_sup (f := fun x => max (max (N1 x) (N2 x)) (x + 1)) hx) hy
      have h1' : N1 x ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hle
      have h2' : N2 x ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hle
      have h3' : x + 1 ≤ y := le_trans (le_max_right _ _) hle
      exact ⟨h3', hN1 x y h1' hyS, hN2 x y h2' hyS⟩)
  have hmono : StrictMono g :=
    strictMono_nat_of_lt_succ (fun n => (hg n (n + 1) (Nat.lt_succ_self n)).1)
  let A : Set X := Set.range (fun m => a (g m))
  refine ⟨fun x => Metric.infDist x A, (Metric.lipschitz_infDist_pt A).uniformContinuous,
    fun N => ?_⟩
  refine ⟨g N, hmono.le_apply, hgS N, ?_⟩
  have hmem : a (g N) ∈ A := ⟨N, rfl⟩
  have h0 : Metric.infDist (a (g N)) A = 0 := Metric.infDist_zero_of_mem hmem
  have hb : ε / 3 ≤ Metric.infDist (b (g N)) A := by
    rw [Metric.le_infDist ⟨_, hmem⟩]
    rintro z ⟨m, rfl⟩
    change ε / 3 ≤ dist (b (g N)) (a (g m))
    rcases lt_trichotomy m N with h | h | h
    · exact (hg m N h).2.2
    · subst h
      have := hab (g m) (hgS m)
      linarith
    · have := (hg N m h).2.1
      rwa [dist_comm]
  change ε / 3 ≤ dist (Metric.infDist (b (g N)) A) (Metric.infDist (a (g N)) A)
  rw [Real.dist_eq, h0, sub_zero]
  exact hb.trans (le_abs_self _)

theorem OMA.solution : type_of% @OMA.S_mo_357797.main := by
  intro X _ F f _ h
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  by_contra hcon
  rw [Filter.not_eventually, Filter.frequently_atTop] at hcon
  have hne : ∃ x₀ : X, True := by
    obtain ⟨n, -, hn⟩ := hcon 0
    by_contra hx
    exact hn (fun x => (hx ⟨x, trivial⟩).elim)
  obtain ⟨x₀, -⟩ := hne
  have hex : ∀ n, ∃ x, (¬ ∀ y, dist (f y) (F n y) < ε) → ε ≤ dist (f x) (F n x) := by
    intro n
    by_cases hn : ∀ y, dist (f y) (F n y) < ε
    · exact ⟨x₀, fun h' => (h' hn).elim⟩
    · push_neg at hn
      obtain ⟨x, hx⟩ := hn
      exact ⟨x, fun _ => hx⟩
  choose x hx using hex
  obtain ⟨φ, hφ, hφ2⟩ := OMA.sep (fun n => F n (x n)) (fun n => f (x n))
    {n | ¬ ∀ y, dist (f y) (F n y) < ε} hcon hε (fun n hn => hx n hn)
  have hu := h φ hφ
  rw [Metric.tendstoUniformly_iff] at hu
  have hev := hu (ε / 3) (by positivity)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨n, hn, -, hbig⟩ := hφ2 N
  have hsmall : dist (φ (f (x n))) (φ (F n (x n))) < ε / 3 := hN n hn (x n)
  have hbig' : ε / 3 ≤ dist (φ (f (x n))) (φ (F n (x n))) := hbig
  linarith
