import OMAReductions.R_wp_turan_s_brick_factory_problem_R1

-- Step H2 of reduction wp-turan-s-brick-factory-problem.R1 (reductions/wp-turan-s-brick-factory-problem.R1.lean)
-- Credit: @julianibarz

namespace OMA.H2Proof

open OMA.S_wp_turan_s_brick_factory_problem Set

/-- Embed the Euclidean plane `P` into `ℂ`. -/
noncomputable def toComplex (p : P) : ℂ :=
  (p.ofLp 0 : ℂ) + (p.ofLp 1 : ℂ) * Complex.I

lemma continuous_toComplex : Continuous toComplex := by
  have h0 : Continuous fun p : P => p.ofLp 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ).continuous
  have h1 : Continuous fun p : P => p.ofLp 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ).continuous
  exact (Complex.continuous_ofReal.comp h0).add
    ((Complex.continuous_ofReal.comp h1).mul continuous_const)

lemma toComplex_injective : Function.Injective toComplex := by
  intro p q h
  have hre : p.ofLp 0 = q.ofLp 0 := by
    have := congrArg Complex.re h
    simpa [toComplex] using this
  have him : p.ofLp 1 = q.ofLp 1 := by
    have := congrArg Complex.im h
    simpa [toComplex] using this
  ext k
  fin_cases k
  · exact hre
  · exact him

lemma exists_exp_lift_path (γ : C(unitInterval, ℂ)) (hγ : ∀ t, γ t ≠ 0) :
    ∃ Γ : C(unitInterval, ℂ), ∀ t, Complex.exp (Γ t) = γ t := by
  let γ' : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨γ t, hγ t⟩, γ.continuous.subtype_mk hγ⟩
  have h0 : γ' 0 = ⟨Complex.exp (Complex.log (γ 0)), Complex.exp_ne_zero _⟩ :=
    Subtype.ext (Complex.exp_log (hγ 0)).symm
  obtain ⟨Γ, hΓ, _⟩ := Complex.isCoveringMap_exp.exists_path_lifts γ' (Complex.log (γ 0)) h0
  refine ⟨Γ, fun t => ?_⟩
  exact congrArg Subtype.val (congrFun hΓ t)

lemma exists_exp_lift_square (F : C(unitInterval × unitInterval, ℂ)) (hF : ∀ p, F p ≠ 0) :
    ∃ Φ : C(unitInterval × unitInterval, ℂ), ∀ s t, Complex.exp (Φ (s, t)) = F (s, t) := by
  let F' : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨F p, hF p⟩, F.continuous.subtype_mk hF⟩
  let γ₀ : C(unitInterval, ℂ) :=
    ⟨fun t => F (0, t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨f, hf⟩ := exists_exp_lift_path γ₀ (fun t => hF (0, t))
  have h0 : ∀ t, F' (0, t) = ⟨Complex.exp (f t), Complex.exp_ne_zero _⟩ :=
    fun t => Subtype.ext (hf t).symm
  let Φ := Complex.isCoveringMap_exp.liftHomotopy F' f h0
  have hΦ := Complex.isCoveringMap_exp.liftHomotopy_lifts F' f h0
  refine ⟨Φ, fun s t => ?_⟩
  exact congrArg Subtype.val (congrFun hΦ (s, t))

lemma exp_lift_diff_eq (Γ₁ Γ₂ : C(unitInterval, ℂ))
    (h : ∀ t, Complex.exp (Γ₁ t) = Complex.exp (Γ₂ t)) :
    Γ₁ 1 - Γ₁ 0 = Γ₂ 1 - Γ₂ 0 := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h 0)
  let c : ℂ := (k : ℂ) * (2 * Real.pi * Complex.I)
  let Γ₂' : C(unitInterval, ℂ) := ⟨fun t => Γ₂ t + c, Γ₂.continuous.add continuous_const⟩
  have hcomp : (fun z : ℂ => (⟨Complex.exp z, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∘ Γ₁ =
      (fun z : ℂ => (⟨Complex.exp z, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∘ Γ₂' := by
    funext t
    apply Subtype.ext
    change Complex.exp (Γ₁ t) = Complex.exp (Γ₂ t + (k : ℂ) * (2 * Real.pi * Complex.I))
    rw [h t, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have heq : (Γ₁ : unitInterval → ℂ) = Γ₂' :=
    Complex.isCoveringMap_exp.eq_of_comp_eq Γ₁.continuous Γ₂'.continuous hcomp 0 hk
  have h1 : Γ₁ 1 = Γ₂ 1 + c := congrFun heq 1
  have h0 : Γ₁ 0 = Γ₂ 0 + c := congrFun heq 0
  rw [h1, h0]
  ring

/-- Total change of a continuous complex logarithm along a nonvanishing path. -/
noncomputable def logDelta (γ : C(unitInterval, ℂ)) (hγ : ∀ t, γ t ≠ 0) : ℂ :=
  let Γ := (exists_exp_lift_path γ hγ).choose
  Γ 1 - Γ 0

lemma logDelta_eq_of_lift (γ : C(unitInterval, ℂ)) (hγ : ∀ t, γ t ≠ 0)
    (Γ : C(unitInterval, ℂ)) (hΓ : ∀ t, Complex.exp (Γ t) = γ t) :
    logDelta γ hγ = Γ 1 - Γ 0 := by
  unfold logDelta
  exact exp_lift_diff_eq _ Γ (fun t => by
    rw [(exists_exp_lift_path γ hγ).choose_spec t, hΓ t])

lemma logDelta_congr {γ₁ γ₂ : C(unitInterval, ℂ)} (h₁ : ∀ t, γ₁ t ≠ 0) (h₂ : ∀ t, γ₂ t ≠ 0)
    (heq : ∀ t, γ₁ t = γ₂ t) : logDelta γ₁ h₁ = logDelta γ₂ h₂ := by
  obtain ⟨Γ, hΓ⟩ := exists_exp_lift_path γ₁ h₁
  rw [logDelta_eq_of_lift γ₁ h₁ Γ hΓ]
  rw [logDelta_eq_of_lift γ₂ h₂ Γ (fun t => (hΓ t).trans (heq t))]

lemma logDelta_neg (γ : C(unitInterval, ℂ)) (hγ : ∀ t, γ t ≠ 0) :
    logDelta ⟨fun t => -γ t, γ.continuous.neg⟩ (fun t => neg_ne_zero.mpr (hγ t)) =
      logDelta γ hγ := by
  obtain ⟨Γ, hΓ⟩ := exists_exp_lift_path γ hγ
  have h1 : logDelta γ hγ = Γ 1 - Γ 0 := logDelta_eq_of_lift γ hγ Γ hΓ
  let Γ' : C(unitInterval, ℂ) :=
    ⟨fun t => Γ t + Real.pi * Complex.I, Γ.continuous.add continuous_const⟩
  have hΓ' : ∀ t, Complex.exp (Γ' t) = -γ t := by
    intro t
    change Complex.exp (Γ t + Real.pi * Complex.I) = -γ t
    rw [Complex.exp_add, Complex.exp_pi_mul_I, hΓ t]
    ring
  have h2 := logDelta_eq_of_lift ⟨fun t => -γ t, γ.continuous.neg⟩
    (fun t => neg_ne_zero.mpr (hγ t)) Γ' hΓ'
  rw [h1, h2]
  change (Γ 1 + Real.pi * Complex.I) - (Γ 0 + Real.pi * Complex.I) = Γ 1 - Γ 0
  ring

lemma logDelta_square (F : C(unitInterval × unitInterval, ℂ)) (hF : ∀ p, F p ≠ 0) :
    logDelta ⟨fun s => F (s, 0), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
        (fun s => hF (s, 0)) +
    logDelta ⟨fun t => F (1, t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
        (fun t => hF (1, t)) -
    logDelta ⟨fun s => F (s, 1), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
        (fun s => hF (s, 1)) -
    logDelta ⟨fun t => F (0, t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
        (fun t => hF (0, t)) = 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_exp_lift_square F hF
  rw [logDelta_eq_of_lift _ _ ⟨fun s => Φ (s, 0), Φ.continuous.comp (continuous_id.prodMk continuous_const)⟩
        (fun s => hΦ s 0)]
  rw [logDelta_eq_of_lift _ _ ⟨fun t => Φ (1, t), Φ.continuous.comp (continuous_const.prodMk continuous_id)⟩
        (fun t => hΦ 1 t)]
  rw [logDelta_eq_of_lift _ _ ⟨fun s => Φ (s, 1), Φ.continuous.comp (continuous_id.prodMk continuous_const)⟩
        (fun s => hΦ s 1)]
  rw [logDelta_eq_of_lift _ _ ⟨fun t => Φ (0, t), Φ.continuous.comp (continuous_const.prodMk continuous_id)⟩
        (fun t => hΦ 0 t)]
  simp only [ContinuousMap.coe_mk]
  ring

lemma unitInterval_cases (t : unitInterval) :
    t = 0 ∨ t = 1 ∨ (t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le t.2.1 with h0 | h0
  · left; exact Subtype.ext h0.symm
  · rcases eq_or_lt_of_le t.2.2 with h1 | h1
    · right; left; exact Subtype.ext h1
    · right; right; exact ⟨h0, h1⟩

/-- Every drawing of `K_{3,3}` in the plane has at least one crossing (van Kampen / Gauss map proof). -/
lemma crossings_nonempty_K33 (D : Drawing (completeBipartiteGraph (Fin 3) (Fin 3))) :
    D.crossings.Nonempty := by
  by_contra hnot
  let G := completeBipartiteGraph (Fin 3) (Fin 3)
  let V := Fin 3 ⊕ Fin 3
  let p : V → ℂ := fun v => toComplex (D.pos v)
  have hp_inj : Function.Injective p := toComplex_injective.comp D.pos_inj
  let dart_ij : Fin 3 → Fin 3 → G.Dart := fun i j =>
    ⟨(Sum.inl i, Sum.inr j), by simp [G, completeBipartiteGraph]⟩
  let γ : Fin 3 → Fin 3 → C(unitInterval, ℂ) := fun i j =>
    ⟨fun s => toComplex (D.arc (dart_ij i j) s),
      continuous_toComplex.comp (D.arc (dart_ij i j)).continuous⟩
  have hγ0 : ∀ i j, γ i j 0 = p (Sum.inl i) := fun i j => by
    change toComplex (D.arc (dart_ij i j) 0) = toComplex (D.pos (Sum.inl i))
    rw [(D.arc (dart_ij i j)).source]
  have hγ1 : ∀ i j, γ i j 1 = p (Sum.inr j) := fun i j => by
    change toComplex (D.arc (dart_ij i j) 1) = toComplex (D.pos (Sum.inr j))
    rw [(D.arc (dart_ij i j)).target]
  have havoid : ∀ (i j : Fin 3) (v : V), v ≠ Sum.inl i → v ≠ Sum.inr j →
      ∀ s : unitInterval, γ i j s - p v ≠ 0 := by
    intro i j v hv1 hv2 s hsub
    have heq : D.arc (dart_ij i j) s = D.pos v :=
      toComplex_injective (sub_eq_zero.mp hsub)
    rcases unitInterval_cases s with rfl | rfl | hs
    · rw [(D.arc (dart_ij i j)).source] at heq
      exact hv1 (D.pos_inj heq.symm)
    · rw [(D.arc (dart_ij i j)).target] at heq
      exact hv2 (D.pos_inj heq.symm)
    · exact D.arc_avoids (dart_ij i j) s hs ⟨v, heq.symm⟩
  have hsep : ∀ (i i' j j' : Fin 3), i ≠ i' → j ≠ j' →
      ∀ q : unitInterval × unitInterval, γ i j q.1 - γ i' j' q.2 ≠ 0 := by
    intro i i' j j' hi hj ⟨s, t⟩ hsub
    have harc : D.arc (dart_ij i j) s = D.arc (dart_ij i' j') t :=
      toComplex_injective (sub_eq_zero.mp hsub)
    rcases unitInterval_cases s with rfl | rfl | hs
    · rw [(D.arc (dart_ij i j)).source] at harc
      have := havoid i' j' (Sum.inl i) (Sum.inl_injective.ne hi) (by simp) t
      exact this (sub_eq_zero.mpr (congrArg toComplex harc.symm))
    · rw [(D.arc (dart_ij i j)).target] at harc
      have := havoid i' j' (Sum.inr j) (by simp) (Sum.inr_injective.ne hj) t
      exact this (sub_eq_zero.mpr (congrArg toComplex harc.symm))
    · rcases unitInterval_cases t with rfl | rfl | ht
      · rw [(D.arc (dart_ij i' j')).source] at harc
        exact D.arc_avoids (dart_ij i j) s hs ⟨Sum.inl i', harc.symm⟩
      · rw [(D.arc (dart_ij i' j')).target] at harc
        exact D.arc_avoids (dart_ij i j) s hs ⟨Sum.inr j', harc.symm⟩
      · apply hnot
        refine ⟨((dart_ij i j).edge, (dart_ij i' j').edge, D.arc (dart_ij i j) s), ?_, ?_, ?_, ?_, ?_⟩
        · exact (dart_ij i j).edge_mem
        · exact (dart_ij i' j').edge_mem
        · intro he
          change s(Sum.inl i, Sum.inr j) = s(Sum.inl i', Sum.inr j') at he
          rw [Sym2.eq_iff] at he
          rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hi (Sum.inl.inj h1)
          · exact Sum.inl_ne_inr h1
        · simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq]
          exact ⟨dart_ij i j, rfl, s, hs, rfl⟩
        · simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq]
          exact ⟨dart_ij i' j', rfl, t, ht, harc.symm⟩
  let θ : V → V → ℂ := fun u v => Complex.log (p u - p v)
  have hexp_θ : ∀ {u v : V}, u ≠ v → Complex.exp (θ u v) = p u - p v := fun huv =>
    Complex.exp_log (sub_ne_zero.mpr (hp_inj.ne huv))
  have hex_d : ∀ u v : V, u ≠ v →
      ∃ k : ℤ, θ u v - θ v u = ((2 * k + 1 : ℤ) : ℂ) * (Real.pi * Complex.I) := by
    intro u v huv
    have hexp : Complex.exp (θ u v) = Complex.exp (θ v u + Real.pi * Complex.I) := by
      rw [hexp_θ huv, Complex.exp_add, hexp_θ huv.symm, Complex.exp_pi_mul_I]
      ring
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    refine ⟨k, ?_⟩
    push_cast
    linear_combination hk
  let d : V → V → ℤ := fun u v =>
    if h : u ≠ v then 2 * (hex_d u v h).choose + 1 else 0
  have hd_eq : ∀ {u v : V}, u ≠ v → θ u v - θ v u = (d u v : ℂ) * (Real.pi * Complex.I) := by
    intro u v huv
    simp only [d, dif_pos huv]
    exact (hex_d u v huv).choose_spec
  have hd_odd : ∀ {u v : V}, u ≠ v → d u v % 2 = 1 := by
    intro u v huv
    simp only [d, dif_pos huv]
    omega
  have hpiI_ne : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hd_antisymm : ∀ u v : V, d v u = -d u v := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp [d]
    · have h1 := hd_eq huv
      have h2 := hd_eq (Ne.symm huv)
      have hsum : ((d u v + d v u : ℤ) : ℂ) * (Real.pi * Complex.I) = 0 := by
        push_cast
        linear_combination -h1 - h2
      have h0 : ((d u v + d v u : ℤ) : ℂ) = 0 := (mul_eq_zero.mp hsum).resolve_right hpiI_ne
      have hint : d u v + d v u = 0 := Int.cast_eq_zero.mp h0
      omega
  let L : ∀ (i j : Fin 3) (v : V), v ≠ Sum.inl i → v ≠ Sum.inr j → ℂ :=
    fun i j v hv1 hv2 =>
      logDelta ⟨fun s => γ i j s - p v, (γ i j).continuous.sub continuous_const⟩
        (havoid i j v hv1 hv2)
  have hex_N : ∀ (i j : Fin 3) (v : V) (h : v ≠ Sum.inl i ∧ v ≠ Sum.inr j),
      ∃ n : ℤ, L i j v h.1 h.2 =
        θ (Sum.inr j) v - θ (Sum.inl i) v + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    intro i j v ⟨hv1, hv2⟩
    obtain ⟨Γ, hΓ⟩ := exists_exp_lift_path
      ⟨fun s => γ i j s - p v, (γ i j).continuous.sub continuous_const⟩ (havoid i j v hv1 hv2)
    have hL : L i j v hv1 hv2 = Γ 1 - Γ 0 := logDelta_eq_of_lift _ _ Γ hΓ
    have hΓ0 : Complex.exp (Γ 0) = p (Sum.inl i) - p v := by
      simpa [hγ0] using hΓ 0
    have hΓ1 : Complex.exp (Γ 1) = p (Sum.inr j) - p v := by
      simpa [hγ1] using hΓ 1
    have hexp : Complex.exp (Γ 1 - Γ 0) = Complex.exp (θ (Sum.inr j) v - θ (Sum.inl i) v) := by
      rw [Complex.exp_sub, Complex.exp_sub, hΓ1, hΓ0, hexp_θ hv2.symm, hexp_θ hv1.symm]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    exact ⟨n, hL.trans hn⟩
  let N : Fin 3 → Fin 3 → V → ℤ := fun i j v =>
    if h : v ≠ Sum.inl i ∧ v ≠ Sum.inr j then (hex_N i j v h).choose else 0
  have hL_eq : ∀ (i j : Fin 3) (v : V) (hv1 : v ≠ Sum.inl i) (hv2 : v ≠ Sum.inr j),
      L i j v hv1 hv2 = θ (Sum.inr j) v - θ (Sum.inl i) v + (N i j v : ℂ) * (2 * Real.pi * Complex.I) := by
    intro i j v hv1 hv2
    have h : v ≠ Sum.inl i ∧ v ≠ Sum.inr j := ⟨hv1, hv2⟩
    simp only [N, dif_pos h]
    exact (hex_N i j v h).choose_spec
  have hsq : ∀ (i i' j j' : Fin 3), i ≠ i' → j ≠ j' →
      d (Sum.inr j) (Sum.inl i') + d (Sum.inl i') (Sum.inl i) +
      d (Sum.inr j') (Sum.inr j) + d (Sum.inl i) (Sum.inr j') +
      2 * (N i j (Sum.inl i') + N i' j' (Sum.inr j) - N i j (Sum.inr j') - N i' j' (Sum.inl i)) = 0 := by
    intro i i' j j' hi hj
    let F : C(unitInterval × unitInterval, ℂ) :=
      ⟨fun q => γ i j q.1 - γ i' j' q.2,
        ((γ i j).continuous.comp continuous_fst).sub ((γ i' j').continuous.comp continuous_snd)⟩
    have hsq0 := logDelta_square F (hsep i i' j j' hi hj)
    have hside1 : logDelta ⟨fun s => F (s, 0), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
        (fun s => hsep i i' j j' hi hj (s, 0)) =
        L i j (Sum.inl i') (Sum.inl_injective.ne hi.symm) (by simp) := by
      apply logDelta_congr
      intro s
      change γ i j s - γ i' j' 0 = γ i j s - p (Sum.inl i')
      rw [hγ0]
    have hside2 : logDelta ⟨fun t => F (1, t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
        (fun t => hsep i i' j j' hi hj (1, t)) =
        L i' j' (Sum.inr j) (by simp) (Sum.inr_injective.ne hj) := by
      rw [← logDelta_neg]
      apply logDelta_congr
      intro t
      change -(γ i j 1 - γ i' j' t) = γ i' j' t - p (Sum.inr j)
      rw [hγ1]; ring
    have hside3 : logDelta ⟨fun s => F (s, 1), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
        (fun s => hsep i i' j j' hi hj (s, 1)) =
        L i j (Sum.inr j') (by simp) (Sum.inr_injective.ne hj.symm) := by
      apply logDelta_congr
      intro s
      change γ i j s - γ i' j' 1 = γ i j s - p (Sum.inr j')
      rw [hγ1]
    have hside4 : logDelta ⟨fun t => F (0, t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
        (fun t => hsep i i' j j' hi hj (0, t)) =
        L i' j' (Sum.inl i) (Sum.inl_injective.ne hi) (by simp) := by
      rw [← logDelta_neg]
      apply logDelta_congr
      intro t
      change -(γ i j 0 - γ i' j' t) = γ i' j' t - p (Sum.inl i)
      rw [hγ0]; ring
    rw [hside1, hside2, hside3, hside4] at hsq0
    rw [hL_eq i j (Sum.inl i') (Sum.inl_injective.ne hi.symm) (by simp),
        hL_eq i' j' (Sum.inr j) (by simp) (Sum.inr_injective.ne hj),
        hL_eq i j (Sum.inr j') (by simp) (Sum.inr_injective.ne hj.symm),
        hL_eq i' j' (Sum.inl i) (Sum.inl_injective.ne hi) (by simp)] at hsq0
    have hd1 := hd_eq (u := Sum.inr j) (v := Sum.inl i') (by simp)
    have hd2 := hd_eq (u := Sum.inl i') (v := Sum.inl i) (Sum.inl_injective.ne hi.symm)
    have hd3 := hd_eq (u := Sum.inr j') (v := Sum.inr j) (Sum.inr_injective.ne hj.symm)
    have hd4 := hd_eq (u := Sum.inl i) (v := Sum.inr j') (by simp)
    have hcomb : ((d (Sum.inr j) (Sum.inl i') + d (Sum.inl i') (Sum.inl i) +
        d (Sum.inr j') (Sum.inr j) + d (Sum.inl i) (Sum.inr j') +
        2 * (N i j (Sum.inl i') + N i' j' (Sum.inr j) - N i j (Sum.inr j') - N i' j' (Sum.inl i)) : ℤ) : ℂ) *
        (Real.pi * Complex.I) = 0 := by
      push_cast
      linear_combination hsq0 - hd1 - hd2 - hd3 - hd4
    exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right hpiI_ne)
  have h01 : (0 : Fin 3) ≠ 1 := by omega
  have h02 : (0 : Fin 3) ≠ 2 := by omega
  have h12 : (1 : Fin 3) ≠ 2 := by omega
  have e01_01 := hsq 0 1 0 1 h01 h01
  have e01_02 := hsq 0 1 0 2 h01 h02
  have e01_10 := hsq 0 1 1 0 h01 h01.symm
  have e01_12 := hsq 0 1 1 2 h01 h12
  have e01_20 := hsq 0 1 2 0 h01 h02.symm
  have e01_21 := hsq 0 1 2 1 h01 h12.symm
  have e02_01 := hsq 0 2 0 1 h02 h01
  have e02_02 := hsq 0 2 0 2 h02 h02
  have e02_10 := hsq 0 2 1 0 h02 h01.symm
  have e02_12 := hsq 0 2 1 2 h02 h12
  have e02_20 := hsq 0 2 2 0 h02 h02.symm
  have e02_21 := hsq 0 2 2 1 h02 h12.symm
  have e12_01 := hsq 1 2 0 1 h12 h01
  have e12_02 := hsq 1 2 0 2 h12 h02
  have e12_10 := hsq 1 2 1 0 h12 h01.symm
  have e12_12 := hsq 1 2 1 2 h12 h12
  have e12_20 := hsq 1 2 2 0 h12 h02.symm
  have e12_21 := hsq 1 2 2 1 h12 h12.symm
  have ha10 : d (Sum.inl 1) (Sum.inl 0) % 2 = 1 := hd_odd (Sum.inl_injective.ne h01.symm)
  have ha20 : d (Sum.inl 2) (Sum.inl 0) % 2 = 1 := hd_odd (Sum.inl_injective.ne h02.symm)
  have ha21 : d (Sum.inl 2) (Sum.inl 1) % 2 = 1 := hd_odd (Sum.inl_injective.ne h12.symm)
  have hs_b01 := hd_antisymm (Sum.inr 0) (Sum.inr 1)
  have hs_b02 := hd_antisymm (Sum.inr 0) (Sum.inr 2)
  have hs_b12 := hd_antisymm (Sum.inr 1) (Sum.inr 2)
  have hs_ab10 := hd_antisymm (Sum.inl 1) (Sum.inr 0)
  have hs_ab11 := hd_antisymm (Sum.inl 1) (Sum.inr 1)
  have hs_ab12 := hd_antisymm (Sum.inl 1) (Sum.inr 2)
  have hs_ab20 := hd_antisymm (Sum.inl 2) (Sum.inr 0)
  have hs_ab21 := hd_antisymm (Sum.inl 2) (Sum.inr 1)
  have hs_ab22 := hd_antisymm (Sum.inl 2) (Sum.inr 2)
  have hsum : 6 * (d (Sum.inl 1) (Sum.inl 0) + d (Sum.inl 2) (Sum.inl 0) + d (Sum.inl 2) (Sum.inl 1)) +
      4 * (d (Sum.inl 0) (Sum.inr 0) + d (Sum.inl 0) (Sum.inr 1) + d (Sum.inl 0) (Sum.inr 2) -
           d (Sum.inl 2) (Sum.inr 0) - d (Sum.inl 2) (Sum.inr 1) - d (Sum.inl 2) (Sum.inr 2) +
           N 0 0 (Sum.inl 1) + N 0 1 (Sum.inl 1) + N 0 2 (Sum.inl 1) +
           N 0 0 (Sum.inl 2) + N 0 1 (Sum.inl 2) + N 0 2 (Sum.inl 2) +
           N 1 0 (Sum.inl 2) + N 1 1 (Sum.inl 2) + N 1 2 (Sum.inl 2) -
           N 1 0 (Sum.inl 0) - N 1 1 (Sum.inl 0) - N 1 2 (Sum.inl 0) -
           N 2 0 (Sum.inl 0) - N 2 1 (Sum.inl 0) - N 2 2 (Sum.inl 0) -
           N 2 0 (Sum.inl 1) - N 2 1 (Sum.inl 1) - N 2 2 (Sum.inl 1) +
           N 2 0 (Sum.inr 1) + N 2 0 (Sum.inr 2) + N 2 1 (Sum.inr 0) +
           N 2 1 (Sum.inr 2) + N 2 2 (Sum.inr 0) + N 2 2 (Sum.inr 1) -
           N 0 0 (Sum.inr 1) - N 0 0 (Sum.inr 2) - N 0 1 (Sum.inr 0) -
           N 0 1 (Sum.inr 2) - N 0 2 (Sum.inr 0) - N 0 2 (Sum.inr 1)) = 0 := by
    linear_combination
      e01_01 + e01_02 + e01_10 + e01_12 + e01_20 + e01_21 +
      e02_01 + e02_02 + e02_10 + e02_12 + e02_20 + e02_21 +
      e12_01 + e12_02 + e12_10 + e12_12 + e12_20 + e12_21 -
      3 * hs_b01 - 3 * hs_b02 - 3 * hs_b12 -
      2 * hs_ab10 - 2 * hs_ab11 - 2 * hs_ab12 -
      4 * hs_ab20 - 4 * hs_ab21 - 4 * hs_ab22
  omega

/-- An explicit straight-line admissible drawing of `K_{3,3}` on the positive coordinate axes. -/
lemma exists_good_drawing_K33 :
    ∃ D : Drawing (completeBipartiteGraph (Fin 3) (Fin 3)), D.Good := by
  let pos : Fin 3 ⊕ Fin 3 → P := fun v =>
    match v with
    | Sum.inl i => WithLp.toLp 2 ![((i.val + 1 : ℕ) : ℝ), 0]
    | Sum.inr j => WithLp.toLp 2 ![0, ((j.val + 1 : ℕ) : ℝ)]
  have hpos_inj : Function.Injective pos := by
    intro v1 v2 h
    cases v1 with
    | inl i1 =>
      cases v2 with
      | inl i2 =>
        have h0 : ((i1.val + 1 : ℕ) : ℝ) = ((i2.val + 1 : ℕ) : ℝ) :=
          congrArg (fun p : P => p.ofLp 0) h
        have hnat : i1.val + 1 = i2.val + 1 := by exact_mod_cast h0
        exact congrArg Sum.inl (Fin.ext (by omega))
      | inr j2 =>
        have h0 : ((i1.val + 1 : ℕ) : ℝ) = 0 := congrArg (fun p : P => p.ofLp 0) h
        have : (0 : ℝ) < ((i1.val + 1 : ℕ) : ℝ) := by positivity
        linarith
    | inr j1 =>
      cases v2 with
      | inl i2 =>
        have h0 : (0 : ℝ) = ((i2.val + 1 : ℕ) : ℝ) := congrArg (fun p : P => p.ofLp 0) h
        have : (0 : ℝ) < ((i2.val + 1 : ℕ) : ℝ) := by positivity
        linarith
      | inr j2 =>
        have h1 : ((j1.val + 1 : ℕ) : ℝ) = ((j2.val + 1 : ℕ) : ℝ) :=
          congrArg (fun p : P => p.ofLp 1) h
        have hnat : j1.val + 1 = j2.val + 1 := by exact_mod_cast h1
        exact congrArg Sum.inr (Fin.ext (by omega))
  let D : Drawing (completeBipartiteGraph (Fin 3) (Fin 3)) := {
    pos := pos
    pos_inj := hpos_inj
    arc := fun d => {
      toFun := fun t => (1 - (t : ℝ)) • pos d.fst + (t : ℝ) • pos d.snd
      continuous_toFun := by
        refine Continuous.add ?_ ?_
        · exact (continuous_const.sub continuous_subtype_val).smul continuous_const
        · exact continuous_subtype_val.smul continuous_const
      source' := by simp
      target' := by simp
    }
    arc_inj := fun d t1 t2 heq => by
      have hne : pos d.snd - pos d.fst ≠ 0 := sub_ne_zero.mpr (hpos_inj.ne d.adj.ne.symm)
      have hsub : ((t1 : ℝ) - (t2 : ℝ)) • (pos d.snd - pos d.fst) = 0 := by
        have h1 : (1 - (t1 : ℝ)) • pos d.fst + (t1 : ℝ) • pos d.snd =
            pos d.fst + (t1 : ℝ) • (pos d.snd - pos d.fst) := by module
        have h2 : (1 - (t2 : ℝ)) • pos d.fst + (t2 : ℝ) • pos d.snd =
            pos d.fst + (t2 : ℝ) • (pos d.snd - pos d.fst) := by module
        dsimp only [Path.coe_mk_mk] at heq
        rw [h1, h2] at heq
        have h3 := add_left_cancel heq
        rw [sub_smul, h3, sub_self]
      have h0 : (t1 : ℝ) - (t2 : ℝ) = 0 := (smul_eq_zero.mp hsub).resolve_right hne
      exact Subtype.ext (sub_eq_zero.mp h0)
    arc_symm := fun d => by
      apply Path.ext
      funext t
      change (1 - (t : ℝ)) • pos d.snd + (t : ℝ) • pos d.fst =
        (1 - (1 - (t : ℝ))) • pos d.fst + (1 - (t : ℝ)) • pos d.snd
      module
    arc_avoids := fun d t ht hmem => by
      rcases ht with ⟨ht0, ht1⟩
      rcases hmem with ⟨v, hv⟩
      have hpos_coords : 0 < ((1 - (t : ℝ)) • pos d.fst + (t : ℝ) • pos d.snd).ofLp 0 ∧
          0 < ((1 - (t : ℝ)) • pos d.fst + (t : ℝ) • pos d.snd).ofLp 1 := by
        rcases d with ⟨⟨u, w⟩, hadj⟩
        cases u with
        | inl i =>
          cases w with
          | inl _ => simp [completeBipartiteGraph] at hadj
          | inr j =>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_zero,
              Matrix.cons_val_one, mul_zero, add_zero, zero_add]
            exact ⟨mul_pos (by linarith) (by positivity), mul_pos ht0 (by positivity)⟩
        | inr j =>
          cases w with
          | inl i =>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_zero,
              Matrix.cons_val_one, mul_zero, add_zero, zero_add]
            exact ⟨mul_pos ht0 (by positivity), mul_pos (by linarith) (by positivity)⟩
          | inr _ => simp [completeBipartiteGraph] at hadj
      cases v with
      | inl i =>
        have h1 : (0 : ℝ) = ((1 - (t : ℝ)) • pos d.fst + (t : ℝ) • pos d.snd).ofLp 1 :=
          congrArg (fun p : P => p.ofLp 1) hv
        linarith [hpos_coords.2]
      | inr j =>
        have h0 : (0 : ℝ) = ((1 - (t : ℝ)) • pos d.fst + (t : ℝ) • pos d.snd).ofLp 0 :=
          congrArg (fun p : P => p.ofLp 0) hv
        linarith [hpos_coords.1]
  }
  have hedge_form : ∀ e : Sym2 (Fin 3 ⊕ Fin 3),
      e ∈ (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet →
        ∃ i j : Fin 3, e = s(Sum.inl i, Sum.inr j) := by
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      cases u with
      | inl i =>
        cases w with
        | inl _ => simp [completeBipartiteGraph] at he
        | inr j => exact ⟨i, j, rfl⟩
      | inr j =>
        cases w with
        | inl i => exact ⟨i, j, Sym2.eq_swap⟩
        | inr _ => simp [completeBipartiteGraph] at he
  have hline : ∀ (i j : Fin 3) (p : P), p ∈ D.inner s(Sum.inl i, Sum.inr j) →
      p.ofLp 0 * ((j.val + 1 : ℕ) : ℝ) + p.ofLp 1 * ((i.val + 1 : ℕ) : ℝ) =
        ((i.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) := by
    intro i j p hp
    simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq] at hp
    rcases hp with ⟨d, hd, t, _, rfl⟩
    have hedge : s(d.fst, d.snd) = s(Sum.inl i, Sum.inr j) := hd
    rw [Sym2.eq_iff] at hedge
    rcases hedge with ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩
    · simp [D, pos, hfst, hsnd]; ring
    · simp [D, pos, hfst, hsnd]; ring
  let proj : Sym2 (Fin 3 ⊕ Fin 3) × Sym2 (Fin 3 ⊕ Fin 3) × P →
      Sym2 (Fin 3 ⊕ Fin 3) × Sym2 (Fin 3 ⊕ Fin 3) := fun q => (q.1, q.2.1)
  have hproj_inj : Set.InjOn proj D.crossings := by
    rintro ⟨e1, e2, p1⟩ hp1 ⟨e1', e2', p2⟩ hp2 heq
    simp only [proj, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    obtain ⟨i1, j1, rfl⟩ := hedge_form e1 hp1.1
    obtain ⟨i2, j2, rfl⟩ := hedge_form e2 hp1.2.1
    have h11 := hline i1 j1 p1 hp1.2.2.2.1
    have h12 := hline i2 j2 p1 hp1.2.2.2.2
    have h21 := hline i1 j1 p2 hp2.2.2.2.1
    have h22 := hline i2 j2 p2 hp2.2.2.2.2
    set x1 : ℝ := ((i1.val + 1 : ℕ) : ℝ)
    set y1 : ℝ := ((j1.val + 1 : ℕ) : ℝ)
    set x2 : ℝ := ((i2.val + 1 : ℕ) : ℝ)
    set y2 : ℝ := ((j2.val + 1 : ℕ) : ℝ)
    have hx1 : 0 < x1 := by positivity
    have hy1 : 0 < y1 := by positivity
    have hx2 : 0 < x2 := by positivity
    have hy2 : 0 < y2 := by positivity
    have hdet : y1 * x2 - y2 * x1 ≠ 0 := by
      intro h0
      have hprod : x1 * x2 * (y1 - y2) = 0 := by
        linear_combination -x2 * h11 + x1 * h12 + p1.ofLp 0 * h0
      have hy_eq : y1 = y2 := by
        have : y1 - y2 = 0 := (mul_eq_zero.mp hprod).resolve_left (by positivity)
        linarith
      have hx_eq : x1 = x2 := by
        have : y1 * (x2 - x1) = 0 := by linear_combination h0 - x1 * hy_eq
        have : x2 - x1 = 0 := (mul_eq_zero.mp this).resolve_left (ne_of_gt hy1)
        linarith
      have hi : i1 = i2 := Fin.ext (by
        have hx' : ((i1.val + 1 : ℕ) : ℝ) = ((i2.val + 1 : ℕ) : ℝ) := hx_eq
        have : i1.val + 1 = i2.val + 1 := by exact_mod_cast hx'
        omega)
      have hj : j1 = j2 := Fin.ext (by
        have hy' : ((j1.val + 1 : ℕ) : ℝ) = ((j2.val + 1 : ℕ) : ℝ) := hy_eq
        have : j1.val + 1 = j2.val + 1 := by exact_mod_cast hy'
        omega)
      exact hp1.2.2.1 (by rw [hi, hj])
    have hp0 : p1.ofLp 0 = p2.ofLp 0 := by
      have : (p1.ofLp 0 - p2.ofLp 0) * (y1 * x2 - y2 * x1) = 0 := by
        linear_combination x2 * (h11 - h21) - x1 * (h12 - h22)
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hdet)
    have hp1' : p1.ofLp 1 = p2.ofLp 1 := by
      have : (p1.ofLp 1 - p2.ofLp 1) * (y1 * x2 - y2 * x1) = 0 := by
        linear_combination y1 * (h12 - h22) - y2 * (h11 - h21)
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hdet)
    have hp : p1 = p2 := by
      ext k
      fin_cases k
      · exact hp0
      · exact hp1'
    rw [hp]
  exact ⟨D, (Set.toFinite (proj '' D.crossings)).of_finite_image hproj_inj⟩

end OMA.H2Proof

theorem OMA.solution : OMA.R_wp_turan_s_brick_factory_problem_R1.H2 := by
  unfold OMA.R_wp_turan_s_brick_factory_problem_R1.H2 OMA.S_wp_turan_s_brick_factory_problem.cr
  obtain ⟨D₀, hD₀⟩ := OMA.H2Proof.exists_good_drawing_K33
  refine le_csInf ⟨D₀.crossings.ncard / 2, D₀, hD₀, rfl⟩ ?_
  rintro n ⟨D, hD, rfl⟩
  obtain ⟨⟨e1, e2, p⟩, hmem⟩ := OMA.H2Proof.crossings_nonempty_K33 D
  have hmem' : (e2, e1, p) ∈ D.crossings :=
    ⟨hmem.2.1, hmem.1, hmem.2.2.1.symm, hmem.2.2.2.2, hmem.2.2.2.1⟩
  have hne : (e1, e2, p) ≠ (e2, e1, p) := fun h =>
    hmem.2.2.1 (congrArg Prod.fst h)
  have hsub : ({(e1, e2, p), (e2, e1, p)} : Set _) ⊆ D.crossings := by
    intro q hq
    rcases hq with rfl | rfl
    · exact hmem
    · exact hmem'
  have hcard : 2 ≤ D.crossings.ncard := by
    have hpair : ({(e1, e2, p), (e2, e1, p)} : Set _).ncard = 2 := Set.ncard_pair hne
    rw [← hpair]
    exact Set.ncard_le_ncard hsub hD
  omega
