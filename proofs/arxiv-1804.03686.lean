import OMAStatements.S_arxiv_1804_03686

open OMA.S_arxiv_1804_03686

private theorem rev_left {n : ℕ} (i : Fin n) :
    (Fin.castAdd n i).rev = Fin.natAdd n i.rev := by
  apply Fin.ext
  simp [Fin.val_rev]
  omega

private theorem rev_right {n : ℕ} (i : Fin n) :
    (Fin.natAdd n i).rev = Fin.castAdd n i.rev := by
  apply Fin.ext
  simp [Fin.val_rev]
  omega

private theorem rc_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    reverseComplement σ i = (σ i.rev).rev := rfl

private theorem sum_left {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (i : Fin m) : directSum σ τ (Fin.castAdd n i) = Fin.castAdd n (σ i) := by
  simp [directSum, Equiv.sumCongr_apply]

private theorem sum_right {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (i : Fin n) : directSum σ τ (Fin.natAdd m i) = Fin.natAdd m (τ i) := by
  simp [directSum, Equiv.sumCongr_apply]

private theorem fixed {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    reverseComplement (directSum (reverseComplement σ) σ) =
      directSum (reverseComplement σ) σ := by
  apply Equiv.ext
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change reverseComplement _ (Fin.castAdd n j) = directSum _ _ (Fin.castAdd n j)
    rw [rc_apply, rev_left, sum_right, rev_right, sum_left, rc_apply]
  · change reverseComplement _ (Fin.natAdd n j) = directSum _ _ (Fin.natAdd n j)
    rw [rc_apply, rev_right, sum_left, rev_left, sum_right, rc_apply, Fin.rev_rev, Fin.rev_rev]

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_03686.main := by
  classical
  intro C hrev hsum
  refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n => ?_)
  apply ENNReal.rpow_le_rpow _ (by positivity)
  let embed (σ : C n) : {τ : Equiv.Perm (Fin (n + n)) |
      τ ∈ C (n + n) ∧ reverseComplement τ = τ} :=
    ⟨directSum (reverseComplement σ.val) σ.val,
      hsum n n _ _ (hrev n _ σ.property) σ.property, fixed σ.val⟩
  have hinj : Function.Injective embed := by
    intro s t he
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have hi := congrArg (fun f => f.val (Fin.natAdd n i)) he
    simpa only [embed, sum_right, Fin.natAdd_inj] using hi
  exact_mod_cast Nat.card_le_card_of_injective embed hinj
