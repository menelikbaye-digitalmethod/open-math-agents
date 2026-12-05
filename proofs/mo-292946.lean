import OMAStatements.S_mo_292946

open Matrix Finset

namespace OMA.P_mo_292946

/-- The quadratic forms of two diagonal matrices related by `Yᴴ D_a Y = D_b` agree. -/
lemma quad {n p : ℕ} {a : Fin n → ℝ} {b : Fin p → ℝ} {Y : Matrix (Fin n) (Fin p) ℂ}
    (h : Yᴴ * diagonal (fun i => (a i : ℂ)) * Y = diagonal (fun j => (b j : ℂ)))
    (v : Fin p → ℂ) :
    ∑ j, b j * Complex.normSq (v j) = ∑ i, a i * Complex.normSq ((Y *ᵥ v) i) := by
  have e : star v ⬝ᵥ (diagonal (fun j => (b j : ℂ)) *ᵥ v) =
      star (Y *ᵥ v) ⬝ᵥ (diagonal (fun i => (a i : ℂ)) *ᵥ (Y *ᵥ v)) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h]
  have t : ∀ (r : ℝ) (z : ℂ), star z * ((r : ℂ) * z) = ((r * Complex.normSq z : ℝ) : ℂ) := by
    intro r z
    rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    ring
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, t] at e
  exact_mod_cast e

/-- Sylvester inertia inequality: `v ↦ ((Y v) on positive a, v off positive b)` is injective. -/
lemma count_le {n p : ℕ} {a : Fin n → ℝ} {b : Fin p → ℝ} {Y : Matrix (Fin n) (Fin p) ℂ}
    (h : Yᴴ * diagonal (fun i => (a i : ℂ)) * Y = diagonal (fun j => (b j : ℂ))) :
    (univ.filter fun j => 0 < b j).card ≤ (univ.filter fun i => 0 < a i).card := by
  let f : (Fin p → ℂ) →ₗ[ℂ] ({i // 0 < a i} → ℂ) × ({j // ¬ 0 < b j} → ℂ) :=
    ((LinearMap.funLeft ℂ ℂ Subtype.val).comp Y.mulVecLin).prod
      (LinearMap.funLeft ℂ ℂ Subtype.val)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : ∀ i, 0 < a i → (Y *ᵥ v) i = 0 := fun i hi =>
      congrFun (congrArg Prod.fst hv) ⟨i, hi⟩
    have h2 : ∀ j, ¬ 0 < b j → v j = 0 := fun j hj => congrFun (congrArg Prod.snd hv) ⟨j, hj⟩
    have hL : ∀ j ∈ univ, 0 ≤ b j * Complex.normSq (v j) := fun j _ => by
      by_cases hj : 0 < b j
      · exact mul_nonneg hj.le (Complex.normSq_nonneg _)
      · simp [h2 j hj]
    have hR : ∑ i, a i * Complex.normSq ((Y *ᵥ v) i) ≤ 0 := sum_nonpos fun i _ => by
      by_cases hi : 0 < a i
      · simp [h1 i hi]
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hi) (Complex.normSq_nonneg _)
    have z := (sum_eq_zero_iff_of_nonneg hL).1 (le_antisymm (quad h v ▸ hR) (sum_nonneg hL))
    funext j
    by_cases hj : 0 < b j
    · simpa [hj.ne'] using z j (mem_univ j)
    · exact h2 j hj
  have := LinearMap.finrank_le_finrank_of_injective hf
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Fintype.card_subtype] at this
  have e := card_filter_add_card_filter_not (s := (univ : Finset (Fin p)))
    (fun j => 0 < b j)
  rw [card_univ, Fintype.card_fin] at e
  omega

lemma count_neg {n p : ℕ} {a : Fin n → ℝ} {b : Fin p → ℝ} {Y : Matrix (Fin n) (Fin p) ℂ}
    (h : Yᴴ * diagonal (fun i => (a i : ℂ)) * Y = diagonal (fun j => (b j : ℂ))) :
    (univ.filter fun j => b j < 0).card ≤ (univ.filter fun i => a i < 0).card := by
  have h' : Yᴴ * diagonal (fun i => ((-a i : ℝ) : ℂ)) * Y =
      diagonal (fun j => ((-b j : ℝ) : ℂ)) := by
    have e : ∀ (m : ℕ) (d : Fin m → ℝ), diagonal (fun i => ((-d i : ℝ) : ℂ)) =
        -diagonal (fun i => (d i : ℂ)) := fun m d => by simp [← diagonal_neg]
    rw [e, e, Matrix.mul_neg, Matrix.neg_mul, h]
  simpa using count_le h'

/-- Match the positive entries of `b` injectively with positive entries of `a`. -/
lemma pick {n p : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (b : Fin p → ℝ)
    (h : (univ.filter fun j => 0 < b j).card ≤ (univ.filter fun i => 0 < a i).card) :
    ∃ τ : Fin p → Fin n, (∀ j, 0 < b j → 0 < a (τ j)) ∧
      ∀ j k, 0 < b j → 0 < b k → τ j = τ k → j = k := by
  obtain ⟨f⟩ : Nonempty ({j // 0 < b j} ↪ {i // 0 < a i}) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using h)
  refine ⟨fun j => if h : 0 < b j then (f ⟨j, h⟩).1 else ⟨0, hn⟩, fun j hj => ?_,
    fun j k hj hk e => ?_⟩
  · simpa [hj] using (f ⟨j, hj⟩).2
  · simp only [hj, hk, dite_true] at e
    exact congrArg Subtype.val (f.injective (Subtype.ext e))

/-- Diagonal case: a scaled partial permutation matrix `M` solves `Mᴴ D_a M = D_b`. -/
lemma exists_diag {n p : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (b : Fin p → ℝ)
    (h1 : (univ.filter fun j => 0 < b j).card ≤ (univ.filter fun i => 0 < a i).card)
    (h2 : (univ.filter fun j => b j < 0).card ≤ (univ.filter fun i => a i < 0).card) :
    ∃ M : Matrix (Fin n) (Fin p) ℂ,
      Mᴴ * diagonal (fun i => (a i : ℂ)) * M = diagonal (fun j => (b j : ℂ)) := by
  obtain ⟨s, hs, hsi⟩ := pick hn a b h1
  obtain ⟨t, ht, hti⟩ := pick hn (fun i => -a i) (fun j => -b j) (by simpa using h2)
  simp only [Left.neg_pos_iff] at ht hti
  let τ : Fin p → Fin n := fun j => if 0 < b j then s j else t j
  have hτ : ∀ j, b j ≠ 0 → 0 < b j / a (τ j) := fun j hj => by
    rcases lt_or_gt_of_ne hj with h | h
    · simpa [τ, not_lt.2 h.le] using div_pos_of_neg_of_neg h (ht j h)
    · simpa [τ, h] using div_pos h (hs j h)
  have hinj : ∀ j k, b j ≠ 0 → b k ≠ 0 → τ j = τ k → j = k := fun j k hj hk e => by
    have pj := hτ j hj
    have pk := hτ k hk
    rw [e] at pj
    rcases lt_or_gt_of_ne hj with h | h <;> rcases lt_or_gt_of_ne hk with h' | h'
    · exact hti j k h h' (by simpa [τ, not_lt.2 h.le, not_lt.2 h'.le] using e)
    · rcases div_pos_iff.1 pj with q | q <;> rcases div_pos_iff.1 pk with q' | q' <;> linarith
    · rcases div_pos_iff.1 pj with q | q <;> rcases div_pos_iff.1 pk with q' | q' <;> linarith
    · exact hsi j k h h' (by simpa [τ, h, h'] using e)
  have hc : ∀ j, Real.sqrt (b j / a (τ j)) * (a (τ j) * Real.sqrt (b j / a (τ j))) = b j :=
    fun j => by
      by_cases hj : b j = 0
      · simp [hj]
      · have := hτ j hj
        have ha : a (τ j) ≠ 0 := fun h0 => by simp [h0] at this
        rw [mul_left_comm, Real.mul_self_sqrt this.le]
        field_simp
  refine ⟨of fun i j => if i = τ j then ((Real.sqrt (b j / a (τ j)) : ℝ) : ℂ) else 0, ?_⟩
  rw [Matrix.mul_assoc]
  ext j k
  simp only [mul_apply, conjTranspose_apply, of_apply, diagonal_apply,
    apply_ite star, star_zero, ite_mul, zero_mul, sum_ite_eq', sum_ite_eq, mem_univ, if_true,
    Complex.star_def, Complex.conj_ofReal]
  by_cases hjk : j = k
  · subst hjk
    simp only [if_true]
    exact_mod_cast hc j
  · rw [if_neg hjk]
    split_ifs with e
    · have : b j = 0 ∨ b k = 0 := by
        by_contra hne
        rw [not_or] at hne
        exact hjk (hinj j k hne.1 hne.2 e)
      rcases this with z | z <;> simp [z]
    · simp

end OMA.P_mo_292946

theorem OMA.solution : type_of% @OMA.S_mo_292946.main := by
  intro n p hpn A B hA hB
  have eA : star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * A * hA.eigenvectorUnitary =
      diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    have := hA.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply] at this
  constructor
  · rintro ⟨X, rfl⟩
    have eB : star (hB.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) * (Xᴴ * A * X) *
        (hB.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) =
        diagonal (fun j => (hB.eigenvalues j : ℂ)) := by
      have := hB.conjStarAlgAut_star_eigenvectorUnitary
      rwa [Unitary.conjStarAlgAut_star_apply] at this
    have c1 : ∀ M : Matrix (Fin n) (Fin p) ℂ,
        (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
          ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ * M) = M := fun M => by
      rw [← Matrix.mul_assoc, ← star_eq_conjTranspose,
        mem_unitaryGroup_iff.1 hA.eigenvectorUnitary.2, Matrix.one_mul]
    have hY : (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * X *
        (hB.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ))ᴴ *
        diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * X *
        (hB.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ)) =
        diagonal (fun j => (hB.eigenvalues j : ℂ)) := by
      rw [← eA, ← eB]
      simp only [conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
        Matrix.mul_assoc, c1]
    exact ⟨OMA.P_mo_292946.count_le hY, OMA.P_mo_292946.count_neg hY⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨M, hM⟩ := OMA.P_mo_292946.exists_diag (Nat.zero_lt_of_lt hpn) _ _ h1 h2
    have eB : B = hB.eigenvectorUnitary * diagonal (fun j => (hB.eigenvalues j : ℂ)) *
        star (hB.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) := hB.spectral_theorem
    refine ⟨(hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * M *
      star (hB.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ), eq_comm.1 (eB.trans ?_)⟩
    rw [← hM, ← eA]
    simp only [conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
