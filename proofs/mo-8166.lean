import OMAStatements.S_mo_8166

open OMA.S_mo_8166

/-- Running parity: `par o n` is the sum mod 2 of `o 0, ..., o n`. -/
def OMA.par8166 (o : ℕ → Bool) : ℕ → Bool
  | 0 => o 0
  | n + 1 => xor (OMA.par8166 o n) (o (n + 1))

/-- Flip coordinate `k`. -/
def OMA.flip8166 (k : ℕ) (o : ℕ → Bool) : ℕ → Bool := Function.update o k (!o k)

/-- Put `o` on the odd coordinates and its running parity, shifted by `b`, on the even ones. -/
def OMA.emb8166 (b : Bool) (o : ℕ → Bool) : ℕ → Bool :=
  fun i => if i % 2 = 1 then o (i / 2) else xor b (OMA.par8166 o (i / 2))

/-- The counterexample: the even coordinates are eventually the running parity of the odd ones. -/
def OMA.ctr8166 : Set (ℕ → Bool) :=
  {x | ∃ N, ∀ n, N ≤ n → x (2 * n) = OMA.par8166 (fun m => x (2 * m + 1)) n}

theorem OMA.parFlip8166 (k : ℕ) (o : ℕ → Bool) (n : ℕ) :
    OMA.par8166 (OMA.flip8166 k o) n = if k ≤ n then !(OMA.par8166 o n) else OMA.par8166 o n := by
  induction n with
  | zero =>
    by_cases hk : k = 0
    · subst hk
      simp [OMA.par8166, OMA.flip8166]
    · have h1 : ¬ k ≤ 0 := by omega
      simp [OMA.par8166, OMA.flip8166, Function.update_of_ne (Ne.symm hk), h1]
  | succ n ih =>
    rw [OMA.par8166, ih, OMA.par8166]
    by_cases h1 : k ≤ n
    · have h2 : k ≤ n + 1 := by omega
      have h3 : n + 1 ≠ k := by omega
      rw [if_pos h1, if_pos h2, OMA.flip8166, Function.update_of_ne h3]
      cases OMA.par8166 o n <;> cases o (n + 1) <;> rfl
    · by_cases h2 : k = n + 1
      · subst h2
        rw [if_neg h1, if_pos le_rfl, OMA.flip8166, Function.update_self]
        cases OMA.par8166 o n <;> cases o (n + 1) <;> rfl
      · have h3 : ¬ k ≤ n + 1 := by omega
        have h4 : n + 1 ≠ k := fun h => h2 h.symm
        rw [if_neg h1, if_neg h3, OMA.flip8166, Function.update_of_ne h4]

theorem OMA.flipFlip8166 (k : ℕ) (o : ℕ → Bool) : OMA.flip8166 k (OMA.flip8166 k o) = o := by
  funext i
  by_cases hi : i = k
  · subst hi
    simp [OMA.flip8166]
  · simp [OMA.flip8166, Function.update_of_ne hi]

theorem OMA.flipCont8166 (k : ℕ) : Continuous (OMA.flip8166 k) := by
  unfold OMA.flip8166
  fun_prop

theorem OMA.flipOpen8166 (k : ℕ) : IsOpenMap (OMA.flip8166 k) := by
  intro s hs
  rw [Set.image_eq_preimage_of_inverse (OMA.flipFlip8166 k) (OMA.flipFlip8166 k)]
  exact hs.preimage (OMA.flipCont8166 k)

theorem OMA.parMeas8166 (n : ℕ) : Measurable (fun o : ℕ → Bool => OMA.par8166 o n) := by
  induction n with
  | zero => exact measurable_pi_apply 0
  | succ n ih =>
    exact (Measurable.of_discrete (f := fun p : Bool × Bool => xor p.1 p.2)).comp
      (ih.prodMk (measurable_pi_apply (n + 1)))

theorem OMA.embMeas8166 (b : Bool) : Measurable (OMA.emb8166 b) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  by_cases hi : i % 2 = 1
  · simp only [OMA.emb8166, hi, if_true]
    exact measurable_pi_apply (i / 2)
  · simp only [OMA.emb8166, hi, if_false]
    exact (Measurable.of_discrete (f := fun c : Bool => xor b c)).comp (OMA.parMeas8166 (i / 2))

theorem OMA.embOdd8166 (b : Bool) (o : ℕ → Bool) (n : ℕ) : OMA.emb8166 b o (2 * n + 1) = o n := by
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [OMA.emb8166, h2]

theorem OMA.embEven8166 (b : Bool) (o : ℕ → Bool) (n : ℕ) :
    OMA.emb8166 b o (2 * n) = xor b (OMA.par8166 o n) := by
  have h2 : (2 * n) / 2 = n := by omega
  simp [OMA.emb8166, h2]

/-- After flipping one coordinate of `o`, the two embeddings swap up to finitely many places. -/
theorem OMA.embFlip8166 (k : ℕ) (o : ℕ → Bool) :
    {i | OMA.emb8166 false (OMA.flip8166 k o) i ≠ OMA.emb8166 true o i}.Finite := by
  refine (Set.finite_Iic (2 * k + 1)).subset (fun i hi => ?_)
  by_contra hlt
  apply hi
  have h1 : k ≤ i / 2 := by
    have : ¬ i ≤ 2 * k + 1 := hlt
    omega
  have h2 : i / 2 ≠ k := by
    have : ¬ i ≤ 2 * k + 1 := hlt
    omega
  simp only [OMA.emb8166, OMA.parFlip8166, if_pos h1]
  rw [OMA.flip8166, Function.update_of_ne h2]
  cases OMA.par8166 o (i / 2) <;> rfl

theorem OMA.ctrMeas8166 : MeasurableSet OMA.ctr8166 := by
  have h : OMA.ctr8166 = ⋃ N, ⋂ n, ⋂ (_ : N ≤ n),
      {x : ℕ → Bool | x (2 * n) = OMA.par8166 (fun m => x (2 * m + 1)) n} := by
    ext x
    simp [OMA.ctr8166]
  rw [h]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
  have h1 : Measurable (fun x : ℕ → Bool => OMA.par8166 (fun m => x (2 * m + 1)) n) :=
    (OMA.parMeas8166 n).comp (measurable_pi_lambda _ (fun m => measurable_pi_apply (2 * m + 1)))
  have h2 : Measurable (fun x : ℕ → Bool => (x (2 * n), OMA.par8166 (fun m => x (2 * m + 1)) n)) :=
    (measurable_pi_apply (2 * n)).prodMk h1
  exact h2 (MeasurableSet.of_discrete (s := {p : Bool × Bool | p.1 = p.2}))

theorem OMA.ctrInv8166 (x y : ℕ → Bool) (hx : x ∈ OMA.ctr8166)
    (hfin : Set.Finite {n : ℕ | x n ≠ y n}) (hev : ∀ n : ℕ, x n ≠ y n → Even n) :
    y ∈ OMA.ctr8166 := by
  obtain ⟨N, hN⟩ := hx
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have hodd : (fun m => y (2 * m + 1)) = fun m => x (2 * m + 1) := by
    funext m
    by_contra h
    have h1 := hev (2 * m + 1) (fun h' => h h'.symm)
    rw [Nat.even_add_one] at h1
    exact h1 (even_two_mul m)
  refine ⟨max N (B + 1), fun n hn => ?_⟩
  have h2 : y (2 * n) = x (2 * n) := by
    by_contra h
    have h3 : 2 * n ≤ B := hB (show x (2 * n) ≠ y (2 * n) from fun h' => h h'.symm)
    have h4 : B + 1 ≤ n := (le_max_right _ _).trans hn
    omega
  rw [h2, hodd]
  exact hN n ((le_max_left _ _).trans hn)

/-- A Borel set that is mapped to a set `V` by every coordinate flip exceeds `V` by a meagre set. -/
theorem OMA.zeroOne8166 (U V : Set (ℕ → Bool)) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (h : ∀ k o, OMA.flip8166 k o ∈ U → o ∈ V) : IsMeagre (U \ V) := by
  obtain ⟨O, hO, hWO⟩ := (hU.diff hV).residualEq_isOpen
  have hOW : IsMeagre (O \ (U \ V)) := by
    show (O \ (U \ V))ᶜ ∈ residual (ℕ → Bool)
    filter_upwards [hWO] with o ho
    intro hmem
    exact hmem.2 (ho.mpr hmem.1)
  by_cases hne : O.Nonempty
  · exfalso
    obtain ⟨x, hx⟩ := hne
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hO x hx
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset I
    have hCopen : IsOpen ((I : Set ℕ).pi u) :=
      isOpen_set_pi I.finite_toSet (fun a ha => (hu a ha).1)
    have hxC : x ∈ (I : Set ℕ).pi u := fun a ha => (hu a ha).2
    have hflipC : ∀ o, o ∈ (I : Set ℕ).pi u → OMA.flip8166 k o ∈ (I : Set ℕ).pi u := by
      intro o ho a ha
      have hak : a ≠ k := fun h' => hk (h' ▸ ha)
      rw [OMA.flip8166, Function.update_of_ne hak]
      exact ho a ha
    have hm1 : IsMeagre ((I : Set ℕ).pi u \ (U \ V)) :=
      hOW.mono (Set.sdiff_subset_sdiff_left hsub)
    have hm2 := hm1.preimage_of_isOpenMap (OMA.flipCont8166 k) (OMA.flipOpen8166 k)
    have hCsub : (I : Set ℕ).pi u ⊆ ((I : Set ℕ).pi u \ (U \ V))
        ∪ OMA.flip8166 k ⁻¹' ((I : Set ℕ).pi u \ (U \ V)) := by
      intro o ho
      by_cases hoW : o ∈ U \ V
      · exact Or.inr ⟨hflipC o ho, fun h1 => hoW.2 (h k o h1.1)⟩
      · exact Or.inl ⟨ho, hoW⟩
    exact not_isMeagre_of_isOpen hCopen ⟨x, hxC⟩ ((hm1.union hm2).mono hCsub)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    show (U \ V)ᶜ ∈ residual (ℕ → Bool)
    filter_upwards [hWO] with o ho
    intro hmem
    exact ho.mp hmem

/-- The sets on which the two embeddings disagree only on a meagre set form a sigma-algebra. -/
def OMA.meagreSigma8166 : MeasurableSpace (ℕ → Bool) where
  MeasurableSet' S := IsMeagre {o | ¬ (OMA.emb8166 false o ∈ S ↔ OMA.emb8166 true o ∈ S)}
  measurableSet_empty := by
    have h : {o : ℕ → Bool | ¬ (OMA.emb8166 false o ∈ (∅ : Set (ℕ → Bool)) ↔
        OMA.emb8166 true o ∈ (∅ : Set (ℕ → Bool)))} = ∅ := by
      ext o
      simp
    rw [h]
    exact IsMeagre.empty
  measurableSet_compl S hS := by
    refine hS.mono (fun o ho => ?_)
    intro h
    apply ho
    simp only [Set.mem_compl_iff]
    rw [h]
  measurableSet_iUnion f hf := by
    refine (isMeagre_iUnion hf).mono (fun o ho => ?_)
    rw [Set.mem_iUnion]
    by_contra hcon
    rw [not_exists] at hcon
    apply ho
    simp only [Set.mem_iUnion]
    exact exists_congr (fun i => not_not.mp (hcon i))

theorem OMA.tailInv8166 (S : Set (ℕ → Bool)) (hS : @MeasurableSet _ tailSigma S) :
    MeasurableSet S ∧ ∀ x y : ℕ → Bool, {n | x n ≠ y n}.Finite → (x ∈ S ↔ y ∈ S) := by
  have hall := MeasurableSpace.measurableSet_iInf.mp hS
  constructor
  · have hle : (⨆ k : ℕ, MeasurableSpace.comap (fun x : ℕ → Bool => x (0 + k)) inferInstance)
        ≤ MeasurableSpace.pi := iSup_le fun k => (measurable_pi_apply (0 + k)).comap_le
    exact hle S (hall 0)
  · intro x y hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    have hle : (⨆ k : ℕ, MeasurableSpace.comap (fun x : ℕ → Bool => x (B + 1 + k)) inferInstance)
        ≤ MeasurableSpace.comap (fun (x : ℕ → Bool) (k : ℕ) => x (B + 1 + k))
          MeasurableSpace.pi := iSup_le fun k => by
      rw [← measurable_iff_comap_le]
      exact (measurable_pi_apply k).comp
        (comap_measurable (fun (x : ℕ → Bool) (k : ℕ) => x (B + 1 + k)))
    obtain ⟨T, -, rfl⟩ := MeasurableSpace.measurableSet_comap.mp (hle S (hall (B + 1)))
    have hxy : (fun k => x (B + 1 + k)) = fun k => y (B + 1 + k) := by
      funext k
      by_contra h
      have := hB (show x (B + 1 + k) ≠ y (B + 1 + k) from h)
      omega
    simp only [Set.mem_preimage, hxy]

theorem OMA.solution : type_of% @OMA.S_mo_8166.main := by
  intro hall
  have hA := hall OMA.ctr8166 OMA.ctrMeas8166 OMA.ctrInv8166
  have hle : oddSigma ⊔ tailSigma ≤ OMA.meagreSigma8166 := by
    refine sup_le (iSup_le fun n => ?_) ?_
    · rintro S ⟨B, -, rfl⟩
      have h : {o : ℕ → Bool | ¬ (OMA.emb8166 false o ∈ (fun x : ℕ → Bool => x (2 * n + 1)) ⁻¹' B ↔
          OMA.emb8166 true o ∈ (fun x : ℕ → Bool => x (2 * n + 1)) ⁻¹' B)} = ∅ := by
        ext o
        simp [OMA.embOdd8166]
      show IsMeagre _
      rw [h]
      exact IsMeagre.empty
    · intro S hS
      obtain ⟨hSm, hSinv⟩ := OMA.tailInv8166 S hS
      have key : ∀ k o, OMA.emb8166 false (OMA.flip8166 k o) ∈ S ↔ OMA.emb8166 true o ∈ S :=
        fun k o => hSinv _ _ (OMA.embFlip8166 k o)
      have m1 := OMA.zeroOne8166 (OMA.emb8166 false ⁻¹' S) (OMA.emb8166 true ⁻¹' S)
        (OMA.embMeas8166 false hSm) (OMA.embMeas8166 true hSm) (fun k o h => (key k o).mp h)
      have m2 := OMA.zeroOne8166 (OMA.emb8166 true ⁻¹' S) (OMA.emb8166 false ⁻¹' S)
        (OMA.embMeas8166 true hSm) (OMA.embMeas8166 false hSm) (fun k o h => by
          have h1 := (key k (OMA.flip8166 k o)).mpr h
          rwa [OMA.flipFlip8166] at h1)
      refine (m1.union m2).mono (fun o ho => ?_)
      by_cases h0 : OMA.emb8166 false o ∈ S
      · exact Or.inl ⟨h0, fun h1 => ho ⟨fun _ => h1, fun _ => h0⟩⟩
      · by_cases h1 : OMA.emb8166 true o ∈ S
        · exact Or.inr ⟨h1, h0⟩
        · exact absurd ⟨fun h => absurd h h0, fun h => absurd h h1⟩ ho
  have hmeagre : IsMeagre {o : ℕ → Bool | ¬ (OMA.emb8166 false o ∈ OMA.ctr8166 ↔
      OMA.emb8166 true o ∈ OMA.ctr8166)} := hle _ hA
  have huniv : {o : ℕ → Bool | ¬ (OMA.emb8166 false o ∈ OMA.ctr8166 ↔
      OMA.emb8166 true o ∈ OMA.ctr8166)} = Set.univ := by
    ext o
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hin : OMA.emb8166 false o ∈ OMA.ctr8166 := by
      refine ⟨0, fun n _ => ?_⟩
      simp only [OMA.embOdd8166, OMA.embEven8166]
      exact Bool.false_xor _
    have hout : OMA.emb8166 true o ∉ OMA.ctr8166 := by
      rintro ⟨N, hN⟩
      have h1 := hN N le_rfl
      simp only [OMA.embOdd8166, OMA.embEven8166] at h1
      revert h1
      cases OMA.par8166 o N <;> simp
    exact fun h => hout (h.mp hin)
  rw [huniv] at hmeagre
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty hmeagre
