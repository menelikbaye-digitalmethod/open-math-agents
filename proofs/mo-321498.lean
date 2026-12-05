import OMAStatements.S_mo_321498

/-!
# MathOverflow 321498: two-norm against nuclear norm on symmetric k-tensors

* `decomp`: every symmetric `T` is `(2^k k!)⁻¹ ∑_I ∑_ε T_I (∏ ε) (∑_j ε_j e_{I_j})^{⊗k}`
  (signs `ε ∈ {±1}^k`), by Glynn's polarization formula `glynn`; each atom has norm at
  most `k^k`, and Cauchy-Schwarz gives the cost `(k^k / k!) √(n^k) ‖T‖`.
* `lower`: for `T = Re (e_a + i e_b)^{⊗k}` one has `|⟪T, v^{⊗k}⟫| ≤ ‖v‖^k`, so every
  decomposition of `T` costs at least `‖T‖² = 2^(k-1) = 2^((k-1)/2) ‖T‖`.
-/

open OMA.S_mo_321498 Finset

namespace OMA.P321498

lemma norm_tpow (n k : ℕ) (v : EuclideanSpace ℝ (Fin n)) : ‖tpow n k v‖ = ‖v‖ ^ k := by
  have h : ‖tpow n k v‖ ^ 2 = (‖v‖ ^ k) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← pow_mul, mul_comm, pow_mul, EuclideanSpace.norm_sq_eq,
      Fintype.sum_pow]
    exact Finset.sum_congr rfl fun I _ => by simp [tpow, ← Finset.abs_prod, Finset.prod_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h

/-- Glynn's polarization formula: signed sums over `ε ∈ {±1}^k` pick out the permutations. -/
lemma glynn (k : ℕ) (a : Fin k → Fin k → ℝ) :
    ∑ ε : Fin k → ℤˣ, (((∏ j, ε j : ℤˣ) : ℤ) : ℝ) * ∏ m, ∑ j, ((ε j : ℤ) : ℝ) * a j m
      = 2 ^ k * ∑ σ : Equiv.Perm (Fin k), ∏ m, a (σ m) m := by
  have key : ∀ φ : Fin k → Fin k,
      ∑ ε : Fin k → ℤˣ, (((∏ j, ε j : ℤˣ) : ℤ) : ℝ) * ∏ m, ((ε (φ m) : ℤ) : ℝ)
        = if Function.Surjective φ then 2 ^ k else 0 := by
    intro φ
    have hF : ∀ ε : Fin k → ℤˣ, (((∏ j, ε j : ℤˣ) : ℤ) : ℝ) * ∏ m, ((ε (φ m) : ℤ) : ℝ)
        = ((((∏ j, ε j) * ∏ m, ε (φ m) : ℤˣ) : ℤ) : ℝ) := fun ε => by push_cast; rfl
    simp_rw [hF]
    split_ifs with h
    · have hb : Function.Bijective φ := ⟨Finite.injective_iff_surjective.2 h, h⟩
      simp [hb.prod_comp, Int.units_mul_self]
    · obtain ⟨j0, hj0⟩ := not_forall.1 h
      let δ : Fin k → ℤˣ := fun j => if j = j0 then -1 else 1
      have hδ1 : ∏ j, δ j = -1 := by simp [δ]
      have hδ2 : ∀ m, δ (φ m) = 1 := fun m => by simp [δ, not_exists.1 hj0 m]
      have hd := Fintype.sum_equiv (Equiv.mulRight δ)
        (fun ε : Fin k → ℤˣ => ((((∏ j, ε j) * ∏ m, ε (φ m) : ℤˣ) : ℤ) : ℝ))
        (fun ε => -((((∏ j, ε j) * ∏ m, ε (φ m) : ℤˣ) : ℤ) : ℝ))
        (fun ε => by simp [Finset.prod_mul_distrib, hδ1, hδ2])
      rw [Finset.sum_neg_distrib] at hd
      linarith
  simp_rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib, Finset.mul_sum,
    ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, key, ite_mul, zero_mul, ← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  exact (Finset.sum_bij (s := (univ : Finset (Equiv.Perm (Fin k))))
    (fun (σ : Equiv.Perm (Fin k)) _ => (σ : Fin k → Fin k)) (fun σ _ => by simp [σ.surjective])
    (fun _ _ _ _ h => DFunLike.coe_injective h)
    (fun φ hφ => ⟨Equiv.ofBijective φ ⟨Finite.injective_iff_surjective.2 (by simpa using hφ),
      by simpa using hφ⟩, mem_univ _, rfl⟩) (fun _ _ => rfl)).symm

lemma decomp (n k : ℕ) (T : EuclideanSpace ℝ (Fin k → Fin n))
    (hT : ∀ (σ : Equiv.Perm (Fin k)) (I : Fin k → Fin n), T (I ∘ σ) = T I) :
    ∃ s ∈ costs n k T, s ≤ (k : ℝ) ^ k / k.factorial * √((n : ℝ) ^ k) * ‖T‖ := by
  let u : (Fin k → Fin n) × (Fin k → ℤˣ) → EuclideanSpace ℝ (Fin n) := fun p =>
    ∑ j, ((p.2 j : ℤ) : ℝ) • EuclideanSpace.single (p.1 j) (1 : ℝ)
  let c : (Fin k → Fin n) × (Fin k → ℤˣ) → ℝ := fun p =>
    T p.1 / (2 ^ k * k.factorial) * (((∏ j, p.2 j : ℤˣ) : ℤ) : ℝ)
  have h1 : ∀ x : ℤˣ, |((x : ℤ) : ℝ)| = 1 := fun x => by
    rcases Int.units_eq_one_or x with h | h <;> simp [h]
  have hu : ∀ p, ‖u p‖ ≤ k := fun p =>
    (norm_sum_le _ _).trans (by simp [norm_smul, h1])
  have hdec : T = ∑ p, c p • tpow n k (u p) := by
    ext J
    have hJ : ∀ I : Fin k → Fin n, ∑ ε : Fin k → ℤˣ, c (I, ε) * ∏ m, u (I, ε) (J m)
        = T I / k.factorial * ∑ σ : Equiv.Perm (Fin k), if I ∘ σ = J then 1 else 0 := by
      intro I
      have hg := glynn k (fun j m => if I j = J m then 1 else 0)
      have hui : ∀ (ε : Fin k → ℤˣ) (i : Fin n),
          u (I, ε) i = ∑ j, ((ε j : ℤ) : ℝ) * (if I j = i then 1 else 0) := fun ε i => by
        simp [u, Pi.single_apply, eq_comm]
      simp_rw [hui, c, mul_assoc, ← Finset.mul_sum, hg, Finset.prod_boole, funext_iff,
        Function.comp_apply, mem_univ, true_imp_iff]
      field_simp
    have hσ : ∀ σ : Equiv.Perm (Fin k),
        ∑ I : Fin k → Fin n, T I / k.factorial * (if I ∘ σ = J then 1 else 0)
          = T J / k.factorial := by
      intro σ
      rw [Finset.sum_eq_single (J ∘ σ.symm)]
      · rw [← hT σ (J ∘ σ.symm)]; simp [Function.comp_assoc]
      · intro I _ hI
        rw [if_neg fun h => hI (by rw [← h]; simp [Function.comp_assoc]), mul_zero]
      · simp
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    simp only [tpow, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Fintype.sum_prod_type, hJ, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hc : ∀ p, ‖c p • tpow n k (u p)‖ ≤ |T p.1| * (k ^ k / (2 ^ k * k.factorial)) := fun p => by
    rw [norm_smul, norm_tpow, Real.norm_eq_abs, abs_mul, h1, mul_one, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k * k.factorial), div_mul_eq_mul_div,
      mul_div_assoc]
    gcongr
    exact hu p
  have hsq : ∑ I, |T I| ≤ √((n : ℝ) ^ k) * ‖T‖ := by
    have h := Real.sqrt_le_sqrt (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun I => |T I|))
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _),
      Real.sqrt_mul (Nat.cast_nonneg _),
      show ∑ I, |T I| ^ 2 = ‖T‖ ^ 2 by rw [EuclideanSpace.norm_sq_eq]; simp,
      Real.sqrt_sq (norm_nonneg _), Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_pow] at h
  have hcost : ∑ p, ‖c p • tpow n k (u p)‖ ≤ (k : ℝ) ^ k / k.factorial * √((n : ℝ) ^ k) * ‖T‖ :=
    calc ∑ p, ‖c p • tpow n k (u p)‖ ≤ ∑ p, |T p.1| * (k ^ k / (2 ^ k * k.factorial)) :=
          Finset.sum_le_sum fun p _ => hc p
      _ = (k : ℝ) ^ k / k.factorial * ∑ I, |T I| := by
          simp [Fintype.sum_prod_type, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by field_simp
      _ ≤ _ := by rw [mul_assoc]; gcongr
  let e := Fintype.equivFin ((Fin k → Fin n) × (Fin k → ℤˣ))
  refine ⟨_, ⟨_, c ∘ e.symm, u ∘ e.symm, ?_, rfl⟩, ?_⟩
  · rw [hdec]; exact (e.symm.sum_comp fun p => c p • tpow n k (u p)).symm
  · exact (e.symm.sum_comp fun p => ‖c p • tpow n k (u p)‖).trans_le hcost

lemma lower (n : ℕ) (hn : 2 ≤ n) : ¬ ∃ C : ℝ, ∀ k : ℕ, 3 ≤ k →
    ∀ T : EuclideanSpace ℝ (Fin k → Fin n),
      (∀ (σ : Equiv.Perm (Fin k)) (I : Fin k → Fin n), T (I ∘ σ) = T I) →
      sInf (costs n k T) ≤ C * ‖T‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin n, a ≠ b :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  let w : Fin n → ℂ := fun i => if i = a then 1 else if i = b then Complex.I else 0
  have hsum : ∀ g : Fin n → ℂ, (∀ i, w i = 0 → g i = 0) → ∑ i, g i = g a + g b := by
    intro g hg
    rw [← Finset.sum_pair hab]
    refine (Finset.sum_subset (subset_univ _) fun i _ hi => hg i ?_).symm
    simp only [mem_insert, mem_singleton, not_or] at hi
    simp [w, hi.1, hi.2]
  have hwa : w a = 1 := by simp [w]
  have hwb : w b = Complex.I := by simp [w, hab.symm]
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * m + 3 := ⟨_, rfl⟩
  let T : EuclideanSpace ℝ (Fin k → Fin n) := WithLp.toLp 2 fun I => (∏ j, w (I j)).re
  have hsym : ∀ (σ : Equiv.Perm (Fin k)) (I : Fin k → Fin n), T (I ∘ σ) = T I := fun σ I =>
    congrArg Complex.re (Equiv.prod_comp σ fun j => w (I j))
  have hnorm : ‖T‖ = 2 ^ (m + 1) := by
    have hre : ∀ z : ℂ, z.re ^ 2 = ((z ^ 2 + z * starRingEnd ℂ z) / 2).re := fun z => by
      simp [sq, Complex.mul_conj, Complex.normSq_apply]
    have e1 := Fintype.sum_pow (fun i => w i ^ 2) k
    have e2 := Fintype.sum_pow (fun i => w i * starRingEnd ℂ (w i)) k
    rw [hsum _ fun i hi => by simp [hi], hwa, hwb] at e1 e2
    have h : ‖T‖ ^ 2 = (2 ^ (m + 1)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [T, Real.norm_eq_abs, sq_abs, hre, ← Complex.re_sum, ← Finset.sum_div,
        Finset.sum_add_distrib, ← Finset.prod_pow, map_prod, ← Finset.prod_mul_distrib]
      rw [← e1, ← e2, show (1 ^ 2 + Complex.I ^ 2 : ℂ) = 0 by simp,
        show (1 * (starRingEnd ℂ) 1 + Complex.I * (starRingEnd ℂ) Complex.I : ℂ) = 2 by
          simp; norm_num,
        zero_pow (by omega), zero_add, hk,
        show (2 : ℂ) ^ (2 * m + 3) / 2 = (((2 : ℝ) ^ (m + 1)) ^ 2 : ℝ) by push_cast; ring,
        Complex.ofReal_re]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h
  have hspec : ∀ v : EuclideanSpace ℝ (Fin n), |inner ℝ T (tpow n k v)| ≤ ‖tpow n k v‖ := by
    intro v
    have e := Fintype.sum_pow (fun i => w i * (v i : ℂ)) k
    rw [hsum _ fun i hi => by simp [hi], hwa, hwb, one_mul, mul_comm] at e
    have h0 : inner ℝ T (tpow n k v) = ((v a + v b * Complex.I) ^ k).re := by
      rw [e]
      simp [T, tpow, PiLp.inner_apply, Finset.prod_mul_distrib, ← Complex.ofReal_prod]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [h0, norm_tpow]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_pow]
    gcongr
    rw [Complex.norm_add_mul_I, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    simp only [Real.norm_eq_abs, sq_abs]
    have h := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ {a, b})
      (f := fun i => v i ^ 2) fun _ _ _ => sq_nonneg _
    rwa [Finset.sum_pair hab] at h
  have hlow : ∀ s ∈ costs n k T, ‖T‖ ^ 2 ≤ s := by
    rintro s ⟨r, c, v, hdec, rfl⟩
    have h0 : ‖T‖ ^ 2 = inner ℝ T (∑ i, c i • tpow n k (v i)) := by
      rw [← hdec, real_inner_self_eq_norm_sq]
    rw [h0, inner_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [inner_smul_right, norm_smul, Real.norm_eq_abs]
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact hspec _)
  have h1 := hC k (by omega) T hsym
  have h2 : ‖T‖ ^ 2 ≤ sInf (costs n k T) :=
    le_csInf (let ⟨s, hs, _⟩ := decomp n k T hsym; ⟨s, hs⟩) hlow
  rw [hnorm] at h1 h2
  have h3 : (2 : ℝ) ^ (m + 1) ≤ C :=
    le_of_mul_le_mul_right (by rw [← sq]; exact h2.trans h1) (by positivity)
  linarith [pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (Nat.le_add_right m 1)]

end OMA.P321498

theorem OMA.solution : type_of% @OMA.S_mo_321498.main :=
  ⟨OMA.P321498.decomp, OMA.P321498.lower⟩
