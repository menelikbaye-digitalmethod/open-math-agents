import OMAStatements.S_mo_490697

open OMA.S_mo_490697

section

variable {F : Type*} [Field F]

private lemma span_of_image {U V : Type*} [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] (L : U →ₗ[F] V) (hL : Function.Surjective L)
    {S : Set U} {T : Set V} (hS : Submodule.span F S = ⊤) (hST : ∀ x ∈ S, L x ∈ T) :
    Submodule.span F T = ⊤ := by
  apply top_unique
  calc
    ⊤ = (Submodule.span F S).map L := by
      rw [hS, Submodule.map_top, LinearMap.range_eq_top.mpr hL]
    _ = Submodule.span F (L '' S) := Submodule.map_span L S
    _ ≤ Submodule.span F T := Submodule.span_mono (Set.image_subset_iff.mpr hST)

private lemma span_power (σ : F ≃+* F) (hσ : stronglyDifferenceClosed σ) (n : ℕ)
    (ι : Type) [Fintype ι] (C : (ι → F) ≃ₗ[F] (ι → F)) :
    Submodule.span F {v : ι → F | ∀ i, (σ ^ (n + 1)) (v i) = C v i} = ⊤ := by
  let J := Fin (n + 1)
  let V := ι → F
  let W := J → V
  let rot : W ≃ₗ[F] W :=
    { toFun := fun v k => v (finRotate (n + 1) k)
      invFun := fun v k => v ((finRotate (n + 1)).symm k)
      left_inv := by intro v; funext k; simp
      right_inv := by intro v; funext k; simp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  -- The rotation advances one block and applies C when it returns to block zero.
  let block (k : J) : V ≃ₗ[F] V :=
    if k = Fin.last n then C else LinearEquiv.refl F V
  let curry : ((Σ _ : J, ι) → F) ≃ₗ[F] W := LinearEquiv.piCurry F (fun _ _ => F)
  let B := curry.trans (rot.trans ((LinearEquiv.piCongrRight block).trans curry.symm))
  let project : ((Σ _ : J, ι) → F) →ₗ[F] V := (LinearMap.proj (0 : J)).comp curry.toLinearMap
  have hproject : Function.Surjective project :=
    fun v => ⟨fun i => v i.2, rfl⟩
  have hspan := hσ (Σ _ : J, ι) (LinearEquiv.refl F _) B
  refine span_of_image project hproject hspan ?_
  intro v hv
  change ∀ ki, σ (v ki) = B v ki at hv
  have hstep (k : J) (i : ι) :
      σ (v ⟨k, i⟩) = block k (fun j => v ⟨finRotate (n + 1) k, j⟩) i := hv ⟨k, i⟩
  have hwalk (k : ℕ) (hk : k < n + 1) (i : ι) :
      v ⟨⟨k, hk⟩, i⟩ = (σ ^ k) (v ⟨0, i⟩) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < n := by omega
      have hne : (⟨k, by omega⟩ : J) ≠ Fin.last n := by
        intro h
        have := congrArg Fin.val h
        change k = n at this
        omega
      have h := hstep ⟨k, by omega⟩ i
      rw [show block ⟨k, by omega⟩ = LinearEquiv.refl F V by simp [block, hne],
        finRotate_of_lt hk'] at h
      change σ (v ⟨⟨k, by omega⟩, i⟩) = v ⟨⟨k+1, hk⟩, i⟩ at h
      rw [← h, ih (by omega), pow_succ', RingAut.mul_apply]
  intro i
  have h := hstep (Fin.last n) i
  rw [finRotate_last, show block (Fin.last n) = C by simp [block]] at h
  change σ (v ⟨⟨n, by omega⟩, i⟩) = C (project v) i at h
  rw [hwalk n (by omega) i] at h
  change (σ ^ (n + 1)) (v ⟨0, i⟩) = C (project v) i
  rwa [pow_succ', RingAut.mul_apply]

private lemma strongly_positive (σ : F ≃+* F) (hσ : stronglyDifferenceClosed σ) (n : ℕ) :
    stronglyDifferenceClosed (σ ^ (n + 1)) := by
  intro ι _ A B
  have h := span_power σ hσ n ι (A.symm.trans B)
  refine span_of_image A.symm.toLinearMap A.symm.surjective h ?_
  intro v hv
  change ∀ i, (σ ^ (n + 1)) (v i) = B (A.symm v) i at hv
  intro i
  simpa using hv i

private lemma strongly_inverse (σ : F ≃+* F) (hσ : stronglyDifferenceClosed σ) :
    stronglyDifferenceClosed σ⁻¹ := by
  intro ι _ A B
  convert hσ ι B A using 2
  ext v
  change (∀ i, σ.symm (A v i) = B v i) ↔ (∀ i, σ (B v i) = A v i)
  constructor
  · intro h i
    simpa using (congrArg σ (h i)).symm
  · intro h i
    simpa using (congrArg σ.symm (h i)).symm

end

theorem OMA.solution : type_of% @OMA.S_mo_490697.main := by
  intro F _ φ hφ d hd
  cases d with
  | ofNat n =>
    cases n with
    | zero => exact (hd rfl).elim
    | succ n =>
      change stronglyDifferenceClosed (φ ^ (↑(n + 1) : ℤ))
      rw [zpow_natCast]
      exact strongly_positive φ hφ n
  | negSucc n =>
    have h : Int.negSucc n = -(↑(n + 1) : ℤ) := by omega
    rw [h, zpow_neg, zpow_natCast]
    exact strongly_inverse _ (strongly_positive φ hφ n)
