import OMAStatements.S_mo_430097

open Set Filter
open scoped Topology

private theorem cofinite_of_continuous_at_infty {X : Type} [TopologicalSpace X]
    [DiscreteTopology X] {f : OnePoint X → ℝ} (hf : Continuous f)
    (h : (1 / 2 : ℝ) < f OnePoint.infty) :
    ∀ᶠ x : X in cofinite, (1 / 2 : ℝ) < f (x : OnePoint X) := by
  have ht := OnePoint.tendsto_coe_infty (X := X)
  rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite] at ht
  exact (hf.continuousAt.tendsto.comp ht).eventually (eventually_gt_nhds h)

theorem OMA.solution : type_of% @OMA.S_mo_430097.main := by
  classical
  intro universal
  let A := ULift.{0} ℝ
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  let K := OnePoint A × OnePoint ℕ
  let U : Set K := Prod.fst ⁻¹' range ((↑) : A → OnePoint A)
  let V : Set K := Prod.snd ⁻¹' range ((↑) : ℕ → OnePoint ℕ)
  have hU : IsOpen U := OnePoint.isOpen_range_coe.preimage continuous_fst
  have hV : IsOpen V := OnePoint.isOpen_range_coe.preimage continuous_snd
  -- The net reaches one at each point of the union by Urysohn's lemma.
  let I := { f : C(K, ℝ) // (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
    ∀ x, x ∉ U ∪ V → f x = 0 }
  letI : Nonempty I := ⟨⟨0, by simp⟩⟩
  letI : IsDirected I (· ≤ ·) := ⟨fun i j => by
    let k : I := ⟨i.val ⊔ j.val, by
      refine ⟨fun x => ?_, fun x hx => ?_⟩
      · change 0 ≤ max (i.val x) (j.val x) ∧ max (i.val x) (j.val x) ≤ 1
        exact ⟨(i.property.1 x).1.trans (le_max_left _ _),
          max_le (i.property.1 x).2 (j.property.1 x).2⟩
      · change max (i.val x) (j.val x) = 0
        rw [i.property.2 x hx, j.property.2 x hx, max_self]⟩
    refine ⟨k, ?_, ?_⟩
    · change i.val ≤ i.val ⊔ j.val
      exact le_sup_left
    · change j.val ≤ i.val ⊔ j.val
      exact le_sup_right⟩
  have hone (x : K) (hx : x ∈ U ∪ V) : ∃ i : I, i.val x = 1 := by
    have hd : Disjoint (U ∪ V)ᶜ {x} := by
      refine Set.disjoint_left.mpr ?_
      intro y hy hxy
      rw [Set.mem_singleton_iff.mp hxy] at hy
      exact hy hx
    obtain ⟨f, hz, ho, hb⟩ := exists_continuous_zero_one_of_isClosed
      (hU.union hV).isClosed_compl isClosed_singleton hd
    exact ⟨⟨f, hb, fun y hy => hz hy⟩, ho (Set.mem_singleton x)⟩
  obtain ⟨P, Q, _, _, g, h, _, _, _, _, _, _, _, _, hgU, hhV, hsum, hcover⟩ :=
    universal K U V hU hV I Subtype.val (fun _ _ h => h)
      (fun i => i.property.1) (fun i => i.property.2)
  have hr (n : ℕ) : ∃ q : Q, h q (OnePoint.infty, (n : OnePoint ℕ)) = 1 := by
    let z : K := (OnePoint.infty, (n : OnePoint ℕ))
    have hzV : z ∈ V := ⟨n, rfl⟩
    obtain ⟨i, hi⟩ := hone z (Or.inr hzV)
    obtain ⟨p, q, hpq⟩ := hcover i
    have hz : g p z = 0 := hgU p z OnePoint.infty_notMem_range_coe
    exact ⟨q, by change h q z = 1; linarith [hpq z, hsum p q z]⟩
  choose q hq using hr
  -- Each column excludes finitely many rows, so some row works for every column.
  let bad (n : ℕ) : Set A := {a | ¬ (1 / 2 : ℝ) < h (q n) ((a : OnePoint A), (n : OnePoint ℕ))}
  have hbad (n : ℕ) : (bad n).Finite := by
    apply eventually_cofinite.mp
    apply cofinite_of_continuous_at_infty
      ((h (q n)).continuous.comp (continuous_id.prodMk continuous_const))
    change (1 / 2 : ℝ) < h (q n) (OnePoint.infty, (n : OnePoint ℕ))
    rw [hq]
    norm_num
  have hcount : (⋃ n : ℕ, bad n).Countable := Set.countable_iUnion (fun n => (hbad n).countable)
  have hproper : (⋃ n : ℕ, bad n) ≠ (Set.univ : Set A) := by
    intro heq
    rw [heq] at hcount
    exact Set.not_countable_univ hcount
  have hex : ∃ a : A, a ∉ ⋃ n : ℕ, bad n := by
    by_contra! hall
    exact hproper (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨a, ha⟩ := hex
  let z : K := ((a : OnePoint A), OnePoint.infty)
  have hzU : z ∈ U := ⟨a, rfl⟩
  obtain ⟨i, hi⟩ := hone z (Or.inl hzU)
  obtain ⟨p, q₀, hpq⟩ := hcover i
  have hz : h q₀ z = 0 := hhV q₀ z OnePoint.infty_notMem_range_coe
  have hp : g p z = 1 := by linarith [hpq z, hsum p q₀ z]
  have he : ∀ᶠ n : ℕ in cofinite, (1 / 2 : ℝ) < g p ((a : OnePoint A), (n : OnePoint ℕ)) := by
    apply cofinite_of_continuous_at_infty
      ((g p).continuous.comp (continuous_const.prodMk continuous_id))
    change (1 / 2 : ℝ) < g p z
    rw [hp]
    norm_num
  obtain ⟨n, hn⟩ := he.exists
  have hh : (1 / 2 : ℝ) < h (q n) ((a : OnePoint A), (n : OnePoint ℕ)) := by
    by_contra hnot
    exact ha (Set.mem_iUnion_of_mem n hnot)
  linarith [hsum p (q n) ((a : OnePoint A), (n : OnePoint ℕ))]
