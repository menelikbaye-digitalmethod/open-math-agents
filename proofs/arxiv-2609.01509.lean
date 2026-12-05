import OMAStatements.S_arxiv_2609_01509

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_01509.main := by
  refine ⟨?_, ?_⟩
  · intro X Z _ _ _ _ f g E hf hg hE hsurj hcomm
    refine ⟨?_, ?_⟩
    · intro S hS
      ext z
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨f x, (Set.ext_iff.mp hS _).mp (Set.mem_image_of_mem f hx), hcomm x⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨y, hy, rfl⟩ := (Set.ext_iff.mp hS x).mpr hx
        exact ⟨E y, ⟨y, hy, rfl⟩, (hcomm y).symm⟩
    · intro S hS
      have hiter : ∀ (k : ℕ) (x : X), E (f^[k] x) = g^[k] (E x) := by
        intro k
        induction k with
        | zero => intro x; rfl
        | succ k ih =>
          intro x
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hcomm]
      have hgS : ∀ (k : ℕ) (z : Z), z ∈ S → g^[k] z ∈ S := by
        intro k
        induction k with
        | zero => intro z hz; exact hz
        | succ k ih =>
          intro z hz
          rw [Function.iterate_succ_apply]
          exact ih _ ((Set.ext_iff.mp hS _).mp (Set.mem_image_of_mem g hz))
      have key : ∀ s ∈ S, ∃ A : Set X, f '' A = A ∧ E '' A ⊆ S ∧ s ∈ E '' A := by
        intro s hs
        have hback : ∀ z : S, ∃ w : S, g w.1 = z.1 := by
          intro z
          obtain ⟨w, hw, hwz⟩ := (Set.ext_iff.mp hS z.1).mpr z.2
          exact ⟨⟨w, hw⟩, hwz⟩
        choose h hh using hback
        have hσ : ∀ n : ℕ, g (h^[n + 1] ⟨s, hs⟩).1 = (h^[n] ⟨s, hs⟩).1 := by
          intro n
          rw [Function.iterate_succ_apply']
          exact hh _
        have hσiter : ∀ j k : ℕ, g^[j] (h^[k + j] ⟨s, hs⟩).1 = (h^[k] ⟨s, hs⟩).1 := by
          intro j
          induction j with
          | zero => intro k; rfl
          | succ j ih =>
            intro k
            rw [Function.iterate_succ_apply, ← Nat.add_assoc, hσ, ih]
        let C : ℕ → Set (ℕ → X) := fun n =>
          (⋂ k, ⋂ (_ : k < n), {y | f (y (k + 1)) = y k}) ∩
            (⋂ k, ⋂ (_ : k ≤ n), {y | E (y k) = (h^[k] ⟨s, hs⟩).1})
        have hCmem : ∀ n y, y ∈ C n ↔ (∀ k < n, f (y (k + 1)) = y k) ∧
            ∀ k ≤ n, E (y k) = (h^[k] ⟨s, hs⟩).1 := by
          intro n y
          simp only [C, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        have hclosed : ∀ n, IsClosed (C n) := by
          intro n
          refine IsClosed.inter ?_ ?_
          · exact isClosed_iInter fun k => isClosed_iInter fun _ =>
              isClosed_eq (hf.comp (continuous_apply _)) (continuous_apply _)
          · exact isClosed_iInter fun k => isClosed_iInter fun _ =>
              isClosed_eq (hE.comp (continuous_apply _)) continuous_const
        have hne : ∀ n, (C n).Nonempty := by
          intro n
          obtain ⟨x, hx⟩ := hsurj (h^[n] ⟨s, hs⟩).1
          refine ⟨fun k => f^[n - k] x, (hCmem _ _).mpr ⟨?_, ?_⟩⟩
          · intro k hk
            show f (f^[n - (k + 1)] x) = f^[n - k] x
            rw [← Function.iterate_succ_apply' f]
            congr 1
            omega
          · intro k hk
            show E (f^[n - k] x) = _
            rw [hiter, hx]
            have := hσiter (n - k) k
            rwa [Nat.add_sub_cancel' hk] at this
        have hanti : ∀ n, C (n + 1) ⊆ C n := by
          intro n y hy
          rw [hCmem] at hy ⊢
          exact ⟨fun k hk => hy.1 k (by omega), fun k hk => hy.2 k (by omega)⟩
        obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          C hanti hne (hclosed 0).isCompact hclosed
        rw [Set.mem_iInter] at hy
        have hy1 : ∀ k, f (y (k + 1)) = y k := fun k =>
          ((hCmem _ _).mp (hy (k + 1))).1 k (Nat.lt_succ_self k)
        have hy2 : ∀ k, E (y k) = (h^[k] ⟨s, hs⟩).1 := fun k =>
          ((hCmem _ _).mp (hy k)).2 k le_rfl
        refine ⟨{x | ∃ k n : ℕ, f^[k] (y n) = x}, ?_, ?_, ?_⟩
        · ext x
          constructor
          · rintro ⟨_, ⟨k, n, rfl⟩, rfl⟩
            exact ⟨k + 1, n, Function.iterate_succ_apply' f k (y n)⟩
          · rintro ⟨k, n, rfl⟩
            cases k with
            | zero => exact ⟨y (n + 1), ⟨0, n + 1, rfl⟩, hy1 n⟩
            | succ k =>
              exact ⟨f^[k] (y n), ⟨k, n, rfl⟩, (Function.iterate_succ_apply' f k (y n)).symm⟩
        · rintro _ ⟨_, ⟨k, n, rfl⟩, rfl⟩
          rw [hiter, hy2]
          exact hgS k _ (h^[n] ⟨s, hs⟩).2
        · exact ⟨y 0, ⟨0, 0, rfl⟩, hy2 0⟩
      refine ⟨⋃₀ {A : Set X | f '' A = A ∧ E '' A ⊆ S}, ?_, ?_⟩
      · ext x
        constructor
        · rintro ⟨a, ⟨A, hA, haA⟩, rfl⟩
          exact ⟨A, hA, (Set.ext_iff.mp hA.1 _).mp (Set.mem_image_of_mem f haA)⟩
        · rintro ⟨A, hA, hx⟩
          obtain ⟨a, ha, rfl⟩ := (Set.ext_iff.mp hA.1 x).mpr hx
          exact ⟨a, ⟨A, hA, ha⟩, rfl⟩
      · ext z
        constructor
        · rintro ⟨a, ⟨A, hA, ha⟩, rfl⟩
          exact hA.2 ⟨a, ha, rfl⟩
        · intro hz
          obtain ⟨A, h1, h2, a, ha, rfl⟩ := key z hz
          exact ⟨a, ⟨A, ⟨h1, h2⟩, ha⟩, rfl⟩
  · intro X Z _ _ _ _ f g E N hf hg hE hN hres
    refine ⟨(hN.1.isClosed.preimage hE).isCompact, ?_⟩
    unfold OMA.S_arxiv_2609_01509.tolerance at hres
    obtain ⟨ν, hres⟩ := lt_iSup_iff.mp hres
    obtain ⟨hν, hres⟩ := lt_iSup_iff.mp hres
    obtain ⟨hsub, hres⟩ := lt_iSup_iff.mp hres
    have hint : Metric.thickening ν (g '' N) ⊆ interior N :=
      interior_maximal hsub Metric.isOpen_thickening
    rintro _ ⟨x, hx, rfl⟩
    apply preimage_interior_subset_interior_preimage hE
    apply hint
    rw [Metric.mem_thickening_iff]
    refine ⟨g (E x), Set.mem_image_of_mem g hx, ?_⟩
    have h1 : edist (g (E x)) (E (f x)) ≤ OMA.S_arxiv_2609_01509.residual f g E N :=
      le_iSup₂ (f := fun x (_ : x ∈ E ⁻¹' N) => edist (g (E x)) (E (f x))) x hx
    have h2 := lt_of_le_of_lt h1 hres
    rw [edist_lt_ofReal] at h2
    rwa [dist_comm]
