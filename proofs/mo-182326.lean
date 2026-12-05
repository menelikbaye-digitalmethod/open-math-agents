import OMAStatements.S_mo_182326

open Filter Topology
open scoped Topology

private abbrev Sequences := ℕ → ℤ

private def ZeroPrefix (n : ℕ) (x : Sequences) : Prop :=
  ∀ j < n, x j = 0

private def truncatedRecurrence (x : ℕ → Sequences) (c : ℕ → ℤ) :
    ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | length + 1, i, j =>
      x i j + c i * truncatedRecurrence x c length (i + 1) j

private theorem truncatedRecurrence_stable (x : ℕ → Sequences) (c : ℕ → ℤ)
    (hx : ∀ i, ZeroPrefix i (x i)) (length i j : ℕ) (hj : j < i + length) :
    truncatedRecurrence x c (length + 1) i j =
      truncatedRecurrence x c length i j := by
  induction length generalizing i with
  | zero =>
    simp [truncatedRecurrence, hx i j (by omega)]
  | succ length ih =>
    change x i j + c i * truncatedRecurrence x c (length + 1) (i + 1) j =
      x i j + c i * truncatedRecurrence x c length (i + 1) j
    rw [ih (i + 1) (by omega)]

private theorem no_integer_recurrence (a t : ℕ → ℤ) (ha : ∀ i, 0 < a i)
    (ht : ∀ i, t i = a i + (3 * a i) * t (i + 1)) : False := by
  apply not_strictAnti_of_wellFoundedLT (fun i => (t i).natAbs)
  apply strictAnti_nat_of_succ_lt
  intro i
  have heq : t i = a i * (1 + 3 * t (i + 1)) := by rw [ht i]; ring
  change (t (i + 1)).natAbs < (t i).natAbs
  rw [heq, Int.natAbs_mul]
  have hlt : (t (i + 1)).natAbs < (1 + 3 * t (i + 1)).natAbs := by omega
  have hpos : 0 < (a i).natAbs := by have := ha i; omega
  exact hlt.trans_le (Nat.le_mul_of_pos_left _ hpos)

-- A homomorphism which detects arbitrarily distant tails has a countable
-- obstruction to extending to a larger subgroup.
private theorem extension_obstruction {H : AddSubgroup Sequences} (f : H →+ ℤ)
    (hf : ¬ ∃ n, ∀ x : H, ZeroPrefix n x.val → f x = 0) :
    ∃ y : ℕ → Sequences, ∀ (K : AddSubgroup Sequences) (hHK : H ≤ K),
      (∀ i, y i ∈ K) → ∀ g : K →+ ℤ, g.comp (AddSubgroup.inclusion hHK) ≠ f := by
  classical
  push Not at hf
  choose u hu hfu using hf
  let x (i : ℕ) : H := f (u i) • u i
  let a (i : ℕ) : ℤ := f (x i)
  have ha (i : ℕ) : 0 < a i := by
    have h := hfu i
    dsimp [a, x]
    rw [map_zsmul, zsmul_eq_mul]
    exact mul_self_pos.mpr h
  have hx (i : ℕ) : ZeroPrefix i (x i).val := by
    intro j hj
    change f (u i) * (u i).val j = 0
    rw [hu i j hj, mul_zero]
  let y (i j : ℕ) : ℤ :=
    truncatedRecurrence (fun i => (x i).val) (fun i => 3 * a i) (j + 1) i j
  have hy (i : ℕ) : y i = (x i).val + (3 * a i) • y (i + 1) := by
    funext j
    change (x i).val j + (3 * a i) *
      truncatedRecurrence (fun k => (x k).val) (fun k => 3 * a k) j (i + 1) j =
        (x i).val j + (3 * a i) *
          truncatedRecurrence (fun k => (x k).val) (fun k => 3 * a k) (j + 1) (i + 1) j
    rw [truncatedRecurrence_stable _ _ hx j (i + 1) j (by omega)]
  refine ⟨y, ?_⟩
  intro K hHK hyK g hg
  let t (i : ℕ) := g ⟨y i, hyK i⟩
  refine no_integer_recurrence a t ha fun i => ?_
  have hy' : (⟨y i, hyK i⟩ : K) =
      AddSubgroup.inclusion hHK (x i) + (3 * a i) • (⟨y (i + 1), hyK (i + 1)⟩ : K) :=
    Subtype.ext (hy i)
  dsimp only [t]
  have hgi := DFunLike.congr_fun hg (x i)
  change g (AddSubgroup.inclusion hHK (x i)) = a i at hgi
  rw [hy']
  simp only [map_add, map_zsmul, hgi, zsmul_eq_mul, Int.cast_id]

private theorem finite_dependence (f : Sequences →+ ℤ) :
    ∃ n, ∀ x, ZeroPrefix n x → f x = 0 := by
  by_contra hn
  have hbad : ¬ ∃ n, ∀ x : (⊤ : AddSubgroup Sequences),
      ZeroPrefix n x.val → (f.comp (⊤ : AddSubgroup Sequences).subtype) x = 0 := by
    intro ⟨n, hn'⟩
    exact hn ⟨n, fun x hx => hn' ⟨x, AddSubgroup.mem_top x⟩ hx⟩
  obtain ⟨y, hy⟩ := extension_obstruction _ hbad
  exact hy ⊤ le_rfl (fun _ => AddSubgroup.mem_top _) (f.comp (⊤ : AddSubgroup Sequences).subtype)
    (AddMonoidHom.ext fun _ => rfl)

private def unitSequence (i : ℕ) : Sequences := Pi.single i 1

private def truncate (n : ℕ) (x : Sequences) : Sequences :=
  ∑ i : Fin n, (x i) • unitSequence i

private theorem truncate_apply (n : ℕ) (x : Sequences) (j : ℕ) :
    truncate n x j = if j < n then x j else 0 := by
  classical
  simp only [truncate, Finset.sum_apply, zsmul_eq_mul]
  split_ifs with hj
  · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin n)]
    · simp [unitSequence]
    · intro i _ hij
      have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      simp [unitSequence, Pi.single_eq_of_ne hne.symm]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    have hne : (i : ℕ) ≠ j := fun h => hj (h ▸ i.isLt)
    simp [unitSequence, Pi.single_eq_of_ne hne.symm]

private theorem dependent_formula (f : Sequences →+ ℤ) (n : ℕ)
    (hf : ∀ x, ZeroPrefix n x → f x = 0) (x : Sequences) :
    f x = ∑ i : Fin n, x i * f (unitSequence i) := by
  have hz := hf (x - truncate n x) fun j hj => by
    simp [truncate_apply, hj]
  rw [map_sub, sub_eq_zero] at hz
  rw [hz]
  change f (∑ i : Fin n, (x i) • unitSequence i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, zsmul_eq_mul, Int.cast_id]

private def prefixHom (n : ℕ) (coeff : Fin n → ℤ) : Sequences →+ ℤ where
  toFun x := ∑ i : Fin n, x i * coeff i
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

private theorem countable_homs : Countable (Sequences →+ ℤ) := by
  apply Function.Surjective.countable (f := fun s : Σ n : ℕ, Fin n → ℤ => prefixHom s.1 s.2)
  intro f
  obtain ⟨n, hn⟩ := finite_dependence f
  exact ⟨⟨n, fun i => f (unitSequence i)⟩, AddMonoidHom.ext fun x => (dependent_formula f n hn x).symm⟩

private theorem continuous_hom (g : Sequences →+ Sequences) : Continuous g := by
  apply continuous_pi
  intro j
  let f : Sequences →+ ℤ := ⟨⟨fun x => g x j, by simp⟩, fun x y => by simp⟩
  obtain ⟨n, hn⟩ := finite_dependence f
  change Continuous fun x => f x
  rw [show (fun x => f x) = fun x => ∑ i : Fin n, x i * f (unitSequence i) from
    funext (dependent_formula f n hn)]
  exact continuous_finsetSum _ fun i _ => (continuous_apply (i : ℕ)).mul continuous_const

private theorem tendsto_of_prefix {x : Sequences} {s : ℕ → Sequences}
    (hs : ∀ n j, j < n → s n j = x j) : Tendsto s atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_gt_atTop j] with n hn
  exact hs n j hn

private theorem tail_of_nonmeagre {H : AddSubgroup Sequences}
    (e : H ≃+ Sequences) (hH : ¬ IsMeagre (H : Set Sequences)) :
    ∃ n, ∀ x, ZeroPrefix n x → x ∈ H := by
  classical
  borelize Sequences
  let g := H.subtype.comp e.symm.toAddMonoidHom
  have hg : Function.Injective g := Subtype.val_injective.comp e.symm.injective
  have hrange : Set.range g = (H : Set Sequences) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ (e.symm y).property,
      fun hx => ⟨e ⟨x, hx⟩, by simp [g]⟩⟩
  have hmeas : MeasurableSet (H : Set Sequences) := by
    rw [← hrange]
    exact MeasureTheory.measurableSet_range_of_continuous_injective (continuous_hom g) hg
  obtain ⟨U, hUo, hU⟩ := hmeas.residualEq_isOpen
  have hne : U.Nonempty := by
    by_contra hn
    have he : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    apply hH
    change ∀ᶠ z in residual Sequences, z ∉ (H : Set Sequences)
    filter_upwards [hU] with z hz
    have hz' : z ∈ (H : Set Sequences) ↔ z ∈ U := Iff.of_eq hz
    simpa [he] using hz'
  obtain ⟨u, hu⟩ := hne
  have hopen : ∃ n, ∀ x : Sequences, (∀ j < n, x j = u j) → x ∈ U := by
    by_contra hn
    push Not at hn
    choose s hs hsU using hn
    exact ((tendsto_of_prefix hs).eventually (hUo.mem_nhds hu)).exists.elim
      (fun n hn => hsU n hn)
  obtain ⟨n, hn⟩ := hopen
  refine ⟨n, fun x hx => ?_⟩
  let shift := Homeomorph.addLeft x
  have hxu : shift u ∈ U := hn _ fun j hj => by
    change x j + u j = u j
    rw [hx j hj, zero_add]
  have hev : ∀ᶠ y in residual Sequences,
      (y ∈ (H : Set Sequences) ↔ y ∈ U) ∧
        (shift y ∈ (H : Set Sequences) ↔ shift y ∈ U) :=
    (hU.and ((tendsto_residual_of_isOpenMap shift.continuous shift.isOpenMap).eventually hU)).mono
      fun _ h => ⟨Iff.of_eq h.1, Iff.of_eq h.2⟩
  obtain ⟨y, hy, hy'⟩ := (dense_of_mem_residual hev).inter_open_nonempty
    (U ∩ shift ⁻¹' U) (hUo.inter (hUo.preimage shift.continuous)) ⟨u, hu, hxu⟩
  have hxy : x + y ∈ H := hy'.2.mpr hy.2
  have hyH : y ∈ H := hy'.1.mpr hy.1
  simpa using H.sub_mem hxy hyH

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182326.main) := by
  classical
  rintro ⟨C, hchain, hC, hcover⟩
  by_cases hb : ∀ s : Set Sequences, s.Countable → ∃ H ∈ C, s ⊆ (H : Set Sequences)
  · -- Capture the unit sequences and then all obstructions for the resulting subgroup.
    obtain ⟨H, hHC, hH⟩ := hb (Set.range unitSequence) (Set.countable_range _)
    obtain ⟨e⟩ := (hC H hHC).2
    have : Countable (Sequences →+ ℤ) := countable_homs
    have : Countable (H →+ ℤ) := Function.Injective.countable
      (f := fun f : H →+ ℤ => f.comp e.symm.toAddMonoidHom)
      (fun _ _ he => AddMonoidHom.ext fun x => by
        have hx := DFunLike.congr_fun he (e x)
        simpa using hx)
    have hwitness (f : H →+ ℤ) : ∃ y : ℕ → Sequences,
        (¬ ∃ n, ∀ x : H, ZeroPrefix n x.val → f x = 0) →
        ∀ (K : AddSubgroup Sequences) (hHK : H ≤ K),
          (∀ i, y i ∈ K) → ∀ g : K →+ ℤ, g.comp (AddSubgroup.inclusion hHK) ≠ f := by
      by_cases hf : ∃ n, ∀ x : H, ZeroPrefix n x.val → f x = 0
      · exact ⟨fun _ => 0, fun h => (h hf).elim⟩
      · obtain ⟨y, hy⟩ := extension_obstruction f hf
        exact ⟨y, fun _ => hy⟩
    choose y hy using hwitness
    have hs : (Set.range (fun p : (H →+ ℤ) × ℕ => y p.1 p.2)).Countable := Set.countable_range _
    obtain ⟨W, hWC, hW⟩ := hb _ hs
    have hK : ∃ K ∈ C, H ≤ K ∧ W ≤ K := by
      rcases hchain.total hHC hWC with h | h
      · exact ⟨W, hWC, h, le_rfl⟩
      · exact ⟨H, hHC, le_rfl, h⟩
    obtain ⟨K, hKC, hHK, hWK⟩ := hK
    obtain ⟨d⟩ := (hC K hKC).2
    let g (j : ℕ) : K →+ ℤ := ⟨⟨fun x => d x j, by simp⟩, fun x y => by simp⟩
    have hn (j : ℕ) : ∃ n, ∀ x : H, ZeroPrefix n x.val →
        g j (AddSubgroup.inclusion hHK x) = 0 := by
      let f := (g j).comp (AddSubgroup.inclusion hHK)
      by_contra h
      exact hy f h K hHK (fun i => hWK (hW ⟨(f, i), rfl⟩)) (g j) rfl
    choose bound hbound using hn
    apply (hC K hKC).1
    apply top_unique
    intro x _
    -- The truncations stabilize in each coordinate of the larger copy.
    let s (n : ℕ) : H :=
      ⟨truncate n x, H.sum_mem fun i _ => H.zsmul_mem (hH ⟨i, rfl⟩) _⟩
    let v (n : ℕ) := d (AddSubgroup.inclusion hHK (s n))
    let u (j : ℕ) : ℤ := v (bound j) j
    have hv : Tendsto v atTop (𝓝 u) := by
      apply tendsto_pi_nhds.mpr
      intro j
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [eventually_ge_atTop (bound j)] with n hn
      have hz := hbound j (s n - s (bound j)) fun k hk => by
        change truncate n x k - truncate (bound j) x k = 0
        simp [truncate_apply, hk, lt_of_lt_of_le hk hn]
      simpa [g, v, u, sub_eq_zero] using hz
    let G := K.subtype.comp d.symm.toAddMonoidHom
    have hg : Tendsto (fun n => truncate n x) atTop (𝓝 (G u)) := by
      convert (continuous_hom G).continuousAt.tendsto.comp hv using 1
      ext n j
      simp [G, v, s]
    have hx : Tendsto (fun n => truncate n x) atTop (𝓝 x) :=
      tendsto_of_prefix fun n j hj => by simp [truncate_apply, hj]
    exact (tendsto_nhds_unique hx hg).symm ▸ (d.symm u).property
  · -- An unbounded countable set yields a countable cofinal subchain.
    push Not at hb
    obtain ⟨s, hs, hsb⟩ := hb
    have : Countable s := hs.to_subtype
    choose D hDC hD using fun x : s => hcover x.val
    have hcofinal (K : AddSubgroup Sequences) (hKC : K ∈ C) : ∃ x : s, K ≤ D x := by
      by_contra! hn
      apply hsb K hKC
      intro x hx
      exact ((hchain.total (hDC ⟨x, hx⟩) hKC).resolve_right (hn ⟨x, hx⟩)) (hD ⟨x, hx⟩)
    have hunion : (⋃ x : s, (D x : Set Sequences)) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨K, hKC, hx⟩ := hcover x
      obtain ⟨a, hKa⟩ := hcofinal K hKC
      exact Set.mem_iUnion.mpr ⟨a, hKa hx⟩
    obtain ⟨a, ha⟩ : ∃ a : s, ¬ IsMeagre (D a : Set Sequences) := by
      by_contra! h
      have hmeagre := isMeagre_iUnion h
      rw [hunion] at hmeagre
      exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty hmeagre
    obtain ⟨e⟩ := (hC (D a) (hDC a)).2
    obtain ⟨n, hn⟩ := tail_of_nonmeagre e ha
    have hfinite : ∀ k : ℕ, ∃ K ∈ C, D a ≤ K ∧ ∀ i < k, unitSequence i ∈ K := by
      intro k
      induction k with
      | zero => exact ⟨D a, hDC a, le_rfl, by simp⟩
      | succ k ih =>
        obtain ⟨K, hKC, hak, hK⟩ := ih
        obtain ⟨J, hJC, hJ⟩ := hcover (unitSequence k)
        rcases hchain.total hKC hJC with hk | hj
        · exact ⟨J, hJC, hak.trans hk, fun i hi =>
            if h : i < k then hk (hK i h) else (show i = k by omega) ▸ hJ⟩
        · exact ⟨K, hKC, hak, fun i hi =>
            if h : i < k then hK i h else (show i = k by omega) ▸ hj hJ⟩
    obtain ⟨K, hKC, hAK, hunit⟩ := hfinite n
    apply (hC K hKC).1
    apply top_unique
    intro x _
    have hpre : truncate n x ∈ K := K.sum_mem fun i _ => K.zsmul_mem (hunit i i.isLt) _
    have htail : x - truncate n x ∈ K := hAK (hn _ fun j hj => by simp [truncate_apply, hj])
    simpa using K.add_mem htail hpre
